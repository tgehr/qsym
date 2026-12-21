module qsym.polyspline;

import qsym.binding : BoundOp;
import qsym.collected : Collected, outcomeType;
import qsym.functional : FunctionResult;
import qsym.ir : Arena, Op, Rational, Sort;
import qsym.orbit : Reader;
import qsym.report : Report;
import std.algorithm : sort;
import std.array : join;
import std.conv : text;

@safe:

private alias Q = Rational;
private Q power(Q x, uint n) {
    Q y = Q(1);
    foreach (i; 0..n) y = y*x;
    return y;
}
private Q choose(uint n, uint k) {
    Q y = Q(1);
    foreach (i; 0..k) y = y*Q(n-i)/Q(i+1);
    return y;
}
private Q magnitude(Q x) { return x<Q(0) ? -x : x; }

private struct Window {
    Q lo, hi, slope, offset;
    uint degree;
    bool absolute, lower, upper;

    Q start() { return offset+slope*(slope<Q(0) ? hi : lo); }
    Q end() { return offset+slope*(slope<Q(0) ? lo : hi); }
    Q area() {
        auto n = degree+1;
        Q primitive(Q x) {
            auto v = power(x,n)/Q(n);
            return absolute && x<Q(0) ? -v : v;
        }
        return primitive(hi)-primitive(lo);
    }
    bool valid() {
        return lower && upper && lo<hi && !slope.zero && degree<=8 &&
            (degree%2==(absolute ? 1 : 0) || lo>=Q(0)) &&
            slope.words<=32 && offset.words<=32 && lo.words<=32 && hi.words<=32;
    }
}

private struct Jet {
    Q at;
    Q[] coefficients;
}

/// Taylor coefficients of the jump in the density at each endpoint,
/// expressed in the output coordinate. Reflection reverses the jumps.
private Jet[] jumps(Window w) {
    Jet[] result;
    void piece(Q lo, Q hi, int sign) {
        auto jac = magnitude(w.slope).inverse;
        if (w.slope<Q(0)) sign = -sign;
        foreach (x; [lo,hi]) {
            auto c = new Q[w.degree+1];
            foreach (i; 0..w.degree+1)
                c[i] = Q(sign)*jac*choose(w.degree,i)*power(x,w.degree-i)/power(w.slope,i);
            result ~= Jet(w.offset+w.slope*x,c);
            sign = -sign;
        }
    }
    if (w.absolute && w.lo<Q(0) && w.hi>Q(0)) {
        piece(w.lo,Q(0),-1);
        piece(Q(0),w.hi,1);
    } else piece(w.lo,w.hi,w.absolute && w.hi<=Q(0) ? -1 : 1);
    return result;
}

/// Convolution of two truncated powers of orders i and j starts at the
/// sum of the knots and has coefficient i! j! / (i+j+1)!.
private Jet[] convolve(Window left, Window right, Q divisor) {
    Jet[] result;
    auto other = jumps(right);
    foreach (x; jumps(left)) foreach (y; other) {
        auto k = x.at+y.at;
        if (k>=left.end+right.end) continue;
        size_t row;
        while (row<result.length && result[row].at!=k) row++;
        if (row==result.length) result ~= Jet(k,new Q[left.degree+right.degree+2]);
        auto c = result[row].coefficients;
        foreach (i; 0..left.degree+1) foreach (j; 0..right.degree+1) {
            auto n = i+j+1;
            c[n] = c[n]+x.coefficients[i]*y.coefficients[j]/Q(n)/choose(n-1,i)/divisor;
        }
    }
    result.sort!((x,y) => x.at<y.at);
    return result;
}

private string numeral(Q x) { return text("(",x,")"); }
private string polynomial(Jet row, bool lean) {
    string poly;
    auto k = row.at;
    auto v = lean ? "z" : "@axis@";
    auto s = k.zero ? v : text("(",v,k<Q(0)?"+":"-",magnitude(k),")");
    auto times = lean ? "*" : "·";
    foreach_reverse (i; 0..row.coefficients.length) {
        Q c = i ? row.coefficients[i] : -k*row.coefficients[1];
        if (c.zero) continue;
        poly ~= c<Q(0) ? "-" : poly.length ? "+" : "";
        auto q = magnitude(c);
        if (!i) poly ~= q.toString;
        else if (i==1) poly ~= v ~ (q.one ? "" : times ~ numeral(q));
        else poly ~= text(q.one ? "" : q.toString~times,s,"^",i);
    }
    return poly;
}

private bool read(Reader r, uint id, bool joint, ref Window[2] w, uint index=0, uint depth=0, bool guard=false) {
    if (depth>20) return false;
    auto n = r.node(id);
    uint slot(uint term) {
        auto u = r.node(term);
        if (u.op!=BoundOp.variable || u.data>(joint ? 1 : 0)) return uint.max;
        return joint ? 1-u.data : index;
    }
    bool next(uint term,bool test=false) {
        return read(r,term,joint,w,index,depth+1,test);
    }
    if (!guard && slot(id)<2) return ++w[slot(id)].degree<=8;
    if (n.op!=BoundOp.primitive) return false;
    auto op = r.a.view(r.a.at(n.data));
    if (guard) {
        if (op.op==Op.and_) return next(n.a,true) && next(n.b,true);
        if (op.op!=Op.le) return false;
        if (slot(n.b)<2) {
            auto i = slot(n.b);
            if (w[i].lower || !r.constant(n.a,w[i].lo)) return false;
            w[i].lower = true;
        } else {
            auto i = slot(n.a);
            if (i>=2 || w[i].upper || !r.constant(n.b,w[i].hi)) return false;
            w[i].upper = true;
        }
        return true;
    }
    if (op.op==Op.mask) return next(n.a,true) && next(n.b);
    if (op.op==Op.mul) return next(n.a) && next(n.b);
    auto i = slot(n.a);
    if (i>=2) return false;
    if (op.op==Op.abs) {
        w[i].absolute = !w[i].absolute;
        return ++w[i].degree<=8;
    }
    if (op.op!=Op.pow || op.value<0 || op.value>8) return false;
    w[i].degree += cast(uint)op.value;
    return w[i].degree<=8;
}

private string input(Window w) {
    return text("(PS.window ",numeral(w.lo)," ",numeral(w.hi)," (fun x => ",
        w.absolute ? "|x| * x^" : "x^",w.absolute ? w.degree-1 : w.degree,"))");
}

private struct Piece {
    Q lo,hi,shift,scale;
    uint degree;
    string value(string x) {
        return text("(",numeral(scale)," * (",x," - ",numeral(shift),")^",degree,")");
    }
    string term() {
        return text("(PS.window ",numeral(lo)," ",numeral(hi)," (fun x => ",value("x"),"))");
    }
}

private Piece[] pieces(Window w) {
    Piece[] result;
    auto scale = magnitude(w.slope).inverse/power(w.slope,w.degree);
    if (w.absolute && w.lo<Q(0) && w.hi>Q(0)) {
        if (w.slope<Q(0)) scale = -scale;
        result ~= Piece(w.start,w.offset,w.offset,-scale,w.degree);
        result ~= Piece(w.offset,w.end,w.offset,scale,w.degree);
    } else result ~= Piece(w.start,w.end,w.offset,
        w.absolute && w.hi<=Q(0) ? -scale : scale,w.degree);
    return result;
}

/// Expand only in the integration variable. The verifier integrates each
/// resulting monomial and compares the result on every cell of the support.
private string expansion(Piece p, Piece q) {
    assert(q.shift.zero); // The entire affine offset is carried by the first input.
    string[] terms;
    foreach (k; 0..p.degree+q.degree+1) {
        string[] coefficients;
        foreach (i; 0..p.degree+1) {
            if (i>k || k-i>q.degree) continue;
            auto j = k-i;
            auto c = p.scale*q.scale*choose(p.degree,i)*power(-p.shift,p.degree-i)*
                choose(q.degree,j)*(j%2 ? Q(-1) : Q(1));
            if (!c.zero) coefficients ~= text(numeral(c)," * z^",q.degree-j);
        }
        if (coefficients.length) terms ~= text("(",coefficients.join(" + "),") * x^",k);
    }
    return terms.join(" + ");
}

private string proof(Window[2] w, bool joint, bool normalize, Q mass) {
    import std.string : replace;
    import std.algorithm : uniq;
    auto u = pieces(w[0]), v = pieces(w[1]);
    auto args = text(input(w[0])," ",input(w[1])," ",numeral(w[0].slope)," ",
        numeral(w[1].slope)," ",numeral(w[0].offset));
    string[] steps = ["qsym_uniform_eval",normalize ?
        text("refine PS.condition ",args," ",numeral(mass)," ?_ (by norm_num) ?_ ?_") :
        text("refine PS.source ",args," ?_ ?_")];
    string weight(string intro, bool x, bool y) {
        string cases = intro;
        if (x) cases ~= text("; by_cases x₁ : ",w[0].lo," ≤ x <;> by_cases x₂ : x ≤ ",w[0].hi);
        if (y) cases ~= text(x ? " <;> " : "; ","by_cases y₁ : ",w[1].lo," ≤ y <;> by_cases y₂ : y ≤ ",w[1].hi);
        return cases ~ " <;> norm_num [PS.window, Set.indicator, Value.mask, Value.le, Value.and, Value.abs, " ~
            (x ? "x₁, x₂" : "") ~ (x && y ? ", " : "") ~ (y ? "y₁, y₂" : "") ~ "] <;> ring";
    }
    if (joint) {
        steps ~= "· apply PS.joint";
        steps ~= "  · apply PS.integrable; fun_prop";
        steps ~= "  · " ~ weight("intro x y",true,true);
        steps ~= "  · qsym_polynomial_joint";
    } else {
        steps ~= "· apply PS.equal; apply PS.independent";
        steps ~= "  · " ~ weight("intro x",true,false);
        steps ~= "  · " ~ weight("intro x y",false,true);
        steps ~= "  · intro x y; norm_num [Functions.castQR, Functions.castZQ, Functions.castNZ, Function1.apply] <;> ring";
    }
    if (normalize) {
        steps ~= "· refine PS.mass (PS.integrable _ _ (by fun_prop)) (PS.integrable _ _ (by fun_prop)) ?_";
        steps ~= "  rw [PS.area (by norm_num), PS.area (by norm_num)]";
        if (w[0].absolute || w[1].absolute) steps ~= "  simp only [PS.absoluteArea]";
        steps ~= "  norm_num [integral_pow, integral_id]";
    }
    string density(Piece[] parts) {
        if (parts.length==1) return parts[0].term();
        return text("(fun x => ",parts[0].term()," x + ",parts[1].term()," x)");
    }
    steps ~= text("refine PS.report ",density(u)," ",density(v)," ?_ ?_ ?_ ?_ ?_ ?_");
    steps ~= "· refine PS.transport (by norm_num) (by norm_num) ?_ ?_";
    steps ~= "  · qsym_polynomial_axis";
    steps ~= "  · qsym_polynomial_axis";
    foreach (mode; ["integrable","measurable"]) foreach (parts; [u,v]) {
        auto one = "PS." ~ mode ~ " _ _ (by fun_prop)";
        steps ~= parts.length==1 ? "· exact " ~ one : text("· exact (",one,").add (",one,")");
    }
    steps ~= "intro z";
    if (u.length*v.length>1) {
        steps ~= "simp only [add_mul, mul_add]";
        steps ~= "repeat' rw [PS.addConv (by repeat' first | apply MeasureTheory.Integrable.add | apply PS.pieceInt | fun_prop)" ~
            " (by repeat' first | apply MeasureTheory.Integrable.add | apply PS.pieceInt | fun_prop)]";
    }
    steps ~= "simp only [PS.overlap]";
    Q[] knots;
    uint n;
    foreach (p; u) foreach (q; v) {
        steps ~= text("have expand",n," : ∀ x : ℝ, ",p.value("x")," * ",q.value("(z-x)")," = ",expansion(p,q)," := by intro x; ring");
        steps ~= text("simp_rw [expand",n++,"]");
        knots ~= [p.lo+q.lo,p.lo+q.hi,p.hi+q.lo,p.hi+q.hi];
    }
    steps ~= "simp (disch := fun_prop) only [PS.addInterval, intervalIntegral.integral_const_mul, integral_pow]";
    n = 0;
    foreach (k; knots.sort.uniq) {
        steps ~= text("rcases ",k==knots[$-1] ? "le_or_gt" : "lt_or_ge"," z ",numeral(k)," with cell",n," | cell",n);
        steps ~= "· qsym_polynomial_cell";
        ++n;
    }
    steps ~= "qsym_polynomial_cell";
    return steps.join("\n  ").replace("PS.","Distribution.PolySpline.");
}

package Report polynomialImage(Arena a, FunctionResult result, bool normalize) {
    auto b = result.bindings;
    if (b is null || !b.integrateContinuous() ||
            outcomeType(result,false)!=b.scalarType(Sort.real_)) return Report.init;
    auto r = Reader(a,b);
    auto d = r.node(result.reduction.output.id);
    if (d.op!=BoundOp.distributionBind || r.node(d.b).op!=BoundOp.lambda) return Report.init;
    Window[2] w;
    Reader.AffineForm!2 form;
    bool joint = r.node(d.a).op==BoundOp.distributionBind;
    if (!joint) {
        foreach (i; 0..2u) {
            if (d.op!=BoundOp.distributionBind || r.node(d.b).op!=BoundOp.lambda) return Report.init;
            auto u = r.node(d.a);
            if (u.op!=BoundOp.distributionWeight || r.node(u.a).op!=BoundOp.lambda ||
                    r.node(u.b).op!=BoundOp.distributionLebesgue ||
                    !read(r,r.node(u.a).a,false,w,i)) return Report.init;
            d = r.node(r.node(d.b).a);
        }
        if (d.op!=BoundOp.distributionDirac || !r.affine(d.a,2,form)) return Report.init;
    } else {
        auto p = r.node(r.node(d.b).a);
        if (p.op!=BoundOp.distributionDirac) return Report.init;
        d = r.node(d.a);
        foreach (i; 0..2) {
            if (d.op!=BoundOp.distributionBind || r.node(d.b).op!=BoundOp.lambda ||
                    r.node(d.a).op!=BoundOp.distributionLebesgue) return Report.init;
            d = r.node(r.node(d.b).a);
        }
        if (d.op!=BoundOp.distributionScale || !read(r,d.a,true,w)) return Report.init;
        d = r.node(d.b);
        if (d.op!=BoundOp.distributionDirac) return Report.init;
        auto v = r.node(d.a);
        uint[2] coordinates;
        foreach (i; 0..2) {
            if (v.op!=BoundOp.vectorCons || r.node(v.a).op!=BoundOp.variable ||
                    r.node(v.a).data>1) return Report.init;
            coordinates[i] = r.node(v.a).data;
            v = r.node(v.b);
        }
        if (v.op!=BoundOp.vectorNil || !r.affine(p.a,2,form,false,(uint i) {
            auto n = r.node(i);
            Q pos;
            if (n.op!=BoundOp.get || !r.local(n.a) || !r.constant(n.b,pos)) return uint.max;
            return pos.zero ? coordinates[0] : pos.one ? coordinates[1] : uint.max;
        })) return Report.init;
    }
    w[0].offset = form.offset;
    w[0].slope = form.slope[1];
    w[1].slope = form.slope[0];
    if (!w[0].valid || !w[1].valid || w[0].degree+w[1].degree>10) return Report.init;
    auto mass = w[0].area*w[1].area;
    if (mass<=Q(0) || mass.words>128) return Report.init;
    auto stop = w[0].end+w[1].end;
    string[] visible, terms;
    foreach (row; convolve(w[0],w[1],normalize ? mass : Q(1))) {
        auto p = polynomial(row,false);
        if (!p.length) continue;
        visible ~= text("[",row.at,"≤@axis@∧@axis@≤",stop,"]·(",p,")");
        terms ~= text("(if ",row.at," ≤ z ∧ z ≤ ",stop," then ",polynomial(row,true)," else 0)");
    }
    if (!terms.length) return Report.init;
    auto pdf = "(" ~ visible.join("+") ~ ")";
    auto literal = "Distribution.Convolution.law (fun z => " ~ terms.join(" + ") ~ ")";
    auto law = Collected(pdf ~ "·λ[@axis@]","ℝ",literal,mass.toString,null,null,"0",mass.toString);
    law.density = pdf;
    return Report(law,normalize ? "BoundedNormalized" : "BoundedEq",
        proof(w,joint,normalize,mass),null,true);
}
