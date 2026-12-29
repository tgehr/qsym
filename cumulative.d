module qsym.cumulative;

import qsym.binding : BoundOp, BoundTerm;
import qsym.functional : FunctionResult, FunctionSyntax;
import qsym.ir : Arena, Builtin, Op, Rational, Sort, Term;
import std.array : join;
import std.conv : text;

@safe:

/// A scalar observation after integration. Every successful rewrite has
/// both a closed expression and a proof from the reduced projection.
struct Cumulative {
    string display, value, proof;
    /// A direct term composing with the projection, without CDF tactics.
    string term;
}

private alias Q = Rational;
private Q absQ(Q x) { return x < Q.init ? -x : x; }
private string signed(Q c, string monomial, bool lead) {
    auto sign = c < Q.init ? "-" : lead ? "" : "+";
    return sign ~ (absQ(c).one && monomial.length ? "" :
        absQ(c).toString ~ (monomial.length ? "·" : "")) ~ monomial;
}

private struct Affine {
    Q intercept, slope;
    Q at(Q t) { return intercept + slope*t; }
}
private struct Cut {
    Affine point;
    bool present, strict;
}
private struct Region {
    Cut left, right;
    bool insert(bool lower, Affine point, bool strict) {
        auto dest = lower ? &left : &right;
        if (dest.present && dest.point != point) return false;
        *dest = Cut(point,true,strict || dest.strict);
        return true;
    }
    bool contains(Q r) {
        if (left.present && (r < left.point.intercept || left.strict && r == left.point.intercept)) return false;
        if (right.present && (r > right.point.intercept || right.strict && r == right.point.intercept)) return false;
        return true;
    }
}

// Polynomials in the CDF variable, plus an optional affine shift in one
// external parameter. No interpolation or floating point comparisons.
private struct Poly {
    Q[7] coeff;
    Q shift;
    size_t degree() {
        foreach_reverse (i; 1 .. coeff.length) if (!coeff[i].zero) return i;
        return 0;
    }
    bool constant() { return shift.zero && !degree; }
    bool bounded() {
        if (shift.words > 192) return false;
        foreach (c; coeff) if (c.words > 192) return false;
        return true;
    }
    void add(Poly p, bool subtract=false) {
        foreach (i, ref c; coeff) c = subtract ? c-p.coeff[i] : c+p.coeff[i];
        shift = subtract ? shift-p.shift : shift+p.shift;
    }
    bool multiply(Poly p) {
        auto n=degree, m=p.degree;
        if (n+m >= coeff.length || !shift.zero && !p.constant || !p.shift.zero && !constant) return false;
        Poly product;
        product.shift=shift*p.coeff[0]+p.shift*coeff[0];
        foreach (i; 0 .. n+1) foreach (j; 0 .. m+1)
            product.coeff[i+j] = product.coeff[i+j]+coeff[i]*p.coeff[j];
        this=product;
        return bounded;
    }
    /// Coefficients about x = a obtained by a Horner shift.
    Poly about(Q a) {
        Poly r;
        foreach_reverse (i; 0 .. coeff.length) {
            foreach_reverse (j; 1 .. coeff.length)
                r.coeff[j]=r.coeff[j-1]+a*r.coeff[j];
            r.coeff[0]=coeff[i]+a*r.coeff[0];
        }
        return r;
    }
}

private struct Piece { Region axis, parameter; Poly p; }
private struct Ramp { Q weight; Affine lo, hi; }

private struct Cells {
    Arena a;
    uint axis, parameter=uint.max;
    uint fuel=640;
    Piece[] cells;

    bool castNumber(Term t) {
        auto n=a.view(t);
        if (n.op!=Op.builtin) return false;
        return n.value==Builtin.castNZ || n.value==Builtin.castZQ || n.value==Builtin.castQR;
    }
    bool poly(Term t, out Poly p) {
        if (!fuel) return false;
        --fuel;
        auto n=a.view(t);
        if (a.isNumber(t)) {
            auto v=a.number(t);
            if (!v.im.zero || v.words>32) return false;
            p.coeff[0]=v.re;
            return true;
        }
        if (castNumber(t)) return poly(a.at(n.a),p);
        if (n.op==Op.variable && n.sort==Sort.real_) {
            if (n.value==axis) p.coeff[1]=Q(1);
            else {
                if (parameter!=uint.max && parameter!=n.value) return false;
                parameter=cast(uint)n.value;
                p.shift=Q(1);
            }
            return true;
        }
        if (n.op==Op.pow && n.value>0 && n.value<p.coeff.length) {
            Poly q;
            if (!poly(a.at(n.a),q)) return false;
            p=q;
            foreach (i; 1 .. n.value) if (!p.multiply(q)) return false;
            return true;
        }
        if (n.op!=Op.mul && n.op!=Op.add) return false;
        Poly q;
        if (!poly(a.at(n.a),p) || !poly(a.at(n.b),q)) return false;
        if (n.op==Op.mul) return p.multiply(q);
        p.add(q);
        return p.bounded;
    }

    bool test(Term t, ref Piece piece) {
        if (!fuel) return false;
        --fuel;
        auto n=a.view(t);
        if (n.op==Op.and_) return test(a.at(n.a),piece) && test(a.at(n.b),piece);
        if (n.op!=Op.lt && n.op!=Op.le) return false;
        Poly p,q;
        if (!poly(a.at(n.a),p) || !poly(a.at(n.b),q)) return false;
        p.add(q,true);
        if (p.degree>1) return false;
        auto x=p.coeff[1];
        if (!x.zero) return piece.axis.insert(x<Q.init,Affine(-p.coeff[0]/x,-p.shift/x),n.op==Op.lt);
        return !p.shift.zero && piece.parameter.insert(p.shift<Q.init,Affine(-p.coeff[0]/p.shift),n.op==Op.lt);
    }

    bool read(Term t, Piece piece=Piece.init) {
        if (!fuel || cells.length>=24) return false;
        --fuel;
        auto n=a.view(t);
        if (castNumber(t)) return read(a.at(n.a),piece);
        if (n.op==Op.mask)
            return test(a.at(n.a),piece) && read(a.at(n.b),piece);
        auto saved=fuel;
        if (poly(t,piece.p)) { cells~=piece; return true; }
        // A sum of guarded polynomials can itself be masked.
        if (n.op!=Op.add) return false;
        fuel=saved;
        return read(a.at(n.a),piece) && read(a.at(n.b),piece);
    }

    static void insert(ref Q[] xs, Q c) {
        foreach (i,x; xs) {
            if (x==c) return;
            if (x>c) { xs=xs[0..i]~[c]~xs[i..$]; return; }
        }
        xs~=c;
    }
    Poly evaluated(Q r) {
        Poly p;
        foreach (cell; cells) if (cell.axis.contains(r)) p.add(cell.p);
        return p;
    }

    /// Replace disjoint cells by cumulative differences at each knot.
    /// Continuity includes the actual point value, even for a strict mask.
    Cumulative knots(string x) {
        Q[] cuts;
        foreach (cell; cells) foreach (c; [cell.axis.left,cell.axis.right])
            if (c.present) insert(cuts,c.point.intercept);
        if (cuts.length<3 || cuts.length>7) return Cumulative.init;
        auto last=cuts[$-1], end=evaluated(last+Q(1));
        if (!end.constant || end.coeff[0]<=Q.init) return Cumulative.init;
        auto prev=evaluated(cuts[0]-Q(1));
        if (!prev.constant || !prev.coeff[0].zero) return Cumulative.init;
        string[] plain,lean;
        auto z=text("(ξ.real ",axis,")");
        auto proof=text("  generalize ξ.real ",axis," = z\n");
        foreach (i,k; cuts) {
            auto next=i+1==cuts.length ? end : evaluated((k+cuts[i+1])/Q(2));
            auto diff=next;
            diff.add(prev,true);
            diff=diff.about(k);
            if (!diff.coeff[0].zero || evaluated(k).about(k).coeff[0]!=next.about(k).coeff[0])
                return Cumulative.init;
            proof~=text("  qsym_cdf_cut z (",k,")\n");
            prev=next;
            if (k==last || !diff.degree) continue;

            auto base=k.zero ? x : "("~x~signed(-k,"",false)~")";
            string body;
            string[] terms;
            foreach_reverse (j; 1 .. diff.coeff.length) {
                auto c=diff.coeff[j];
                if (c.zero) continue;
                body~=signed(c,base~(j==1?"":text("^",j)),!body.length);
                terms~=text("(",c,") * (",z," - (",k,")) ^ ",j);
            }
            plain~=text("[",k,"≤",x,"∧",x,"≤",last,"]·(",body,")");
            lean~=text("(if (",k,") ≤ ",z," ∧ ",z," ≤ (",last,") then ",terms.join(" + ")," else 0)");
        }
        if (plain.length<2) return Cumulative.init;
        plain~=signed(end.coeff[0],text("[",last,"<",x,"]"),true);
        lean~=text("(if (",last,") < ",z," then ",end.coeff[0]," else 0)");
        return Cumulative(plain.join("+"),lean.join(" + "),proof~"  qsym_cdf_poly");
    }

    // Reconstruct ramps independently of the order of summands. The
    // constant continuation past the upper cut must be present exactly
    // once. Values agree at either endpoint, regardless of strictness.
    bool rampsOn(Q t, out Ramp[] result) {
        bool[] used=new bool[cells.length];
        foreach (i,cell; cells) if (cell.parameter.contains(t) && cell.axis.right.present) {
            auto range=cell.axis;
            if (!range.left.present || cell.p.degree!=1) return false;
            auto l=range.left.point, u=range.right.point, w=cell.p.coeff[1];
            if (w<=Q.init || cell.p.coeff[0]!=-w*l.intercept || cell.p.shift!=-w*l.slope)
                return false;
            foreach (j,tail; cells) {
                if (used[j] || tail.axis.right.present || !tail.axis.left.present ||
                    !tail.parameter.contains(t) || tail.axis.left.point!=u ||
                    tail.axis.left.strict==range.right.strict || tail.p.degree ||
                    tail.p.coeff[0]!=w*(u.intercept-l.intercept) ||
                    tail.p.shift!=w*(u.slope-l.slope)) continue;
                used[i]=used[j]=true;
                result~=Ramp(w,l,u);
                break;
            }
            if (!used[i]) return false;
        }
        foreach (i,cell; cells) if (cell.parameter.contains(t)!=used[i]) return false;
        return true;
    }
    bool agrees(Ramp[] moving, Q parameterValue, Q sample) {
        Ramp[] edges;
        if (!rampsOn(sample,edges)) return false;
        foreach (m; moving) {
            auto l=m.lo.at(parameterValue), h=m.hi.at(parameterValue);
            if (l>h) return false;
            if (l==h) continue;
            bool found;
            foreach (i,edge; edges)
                if (edge.weight==m.weight && edge.lo.slope.zero && edge.hi.slope.zero &&
                    edge.lo.intercept==l && edge.hi.intercept==h) {
                    edges=edges[0..i]~edges[i+1..$];
                    found=true;
                    break;
                }
            if (!found) return false;
        }
        return !edges.length;
    }

    /// A clipped parameter is affine on its active band and fixed
    /// outside. Recover both endpoints of every moving interval from
    /// that band. Verify the two exterior presentations separately.
    Cumulative clipped(string x, string t) {
        Q[] cuts;
        foreach (cell; cells) foreach (c; [cell.parameter.left,cell.parameter.right])
            if (c.present) insert(cuts,c.point.intercept);
        if (cuts.length!=2) return Cumulative.init;
        auto l=cuts[0], h=cuts[1], width=h-l, unit=width.inverse;
        auto left=l-Q(1),mid=(l+h)/Q(2),right=h+Q(1);
        // At each boundary the active rows must coincide exactly with
        // one of its adjacent cells. No sampling assumption is needed.
        bool side(Q atQ, Q sample) {
            foreach (cell; cells)
                if (cell.parameter.contains(atQ)!=cell.parameter.contains(sample)) return false;
            return true;
        }
        Ramp[] moving;
        if ((!side(l,left) && !side(l,mid)) || (!side(h,right) && !side(h,mid)) ||
            !rampsOn(mid,moving) || !moving.length || moving.length>3 ||
            !agrees(moving,l,left) || !agrees(moving,h,right)) return Cumulative.init;
        import std.algorithm : sort;
        sort!((u,v) => u.lo.slope>v.lo.slope)(moving);
        auto norm=t~(unit.one?"":text("·(",unit,")"));
        if (!l.zero) norm~=signed(-l*unit,"",false);
        auto clip=text("max(0,min(1,",norm,"))");
        auto qclip=text("(max 0 (min 1 ((ξ.real ",parameter,") * (",unit,") + (",-l*unit,"))))");
        string endpoint(Affine f) {
            auto delta=f.slope*width, start=f.at(l);
            if (delta.zero) return start.toString;
            return signed(delta,clip,true)~(start.zero?"":signed(start,"",false));
        }
        string endpointValue(Affine f) {
            return text("((",f.slope*width,") * ",qclip," + (",f.at(l),"))");
        }
        string[] plain,lean;
        foreach (m; moving) {
            auto shift=m.lo.slope*width, start=m.lo.at(l);
            auto diff=text("min(",x,",",endpoint(m.hi),")");
            if (!shift.zero) diff~=signed(-shift,clip,false);
            if (!start.zero) diff~=signed(-start,"",false);
            plain~=signed(m.weight,"max(0,"~diff~")",true);
            lean~=text("(",m.weight,") * max 0 (min (ξ.real ",axis,") ",endpointValue(m.hi)," - ",endpointValue(m.lo),")");
        }
        return Cumulative(plain.join("+"),lean.join(" + "),text(
            "  generalize ξ.real ",axis," = z\n  generalize ξ.real ",parameter," = t\n  qsym_cdf_ramps t (",l,") (",h,")"));
    }
}

Cumulative simplifyCDF(Arena a, ref FunctionSyntax syntax, FunctionResult query, uint axis) {
    auto b=query.bindings;
    if (query.exhausted || b is null || query.reduction.output == BoundTerm.init ||
        axis>=syntax.scalar.variables.length) return Cumulative.init;
    auto n=b.node(query.reduction.output);
    if (n.op==BoundOp.distributionMass) {
        import qsym.studentratio : studentRatio;
        return studentRatio(a,b,n,axis,syntax.scalar.variables[axis].name);
    }
    if (n.op!=BoundOp.scalar) return Cumulative.init;
    auto cells=Cells(a,axis);
    if (!cells.read(a.at(n.data))) return Cumulative.init;
    auto x=syntax.scalar.variables[axis].name;
    if (cells.parameter==uint.max) return cells.knots(x);
    if (cells.parameter>=syntax.scalar.variables.length) return Cumulative.init;
    return cells.clipped(x,syntax.scalar.variables[cells.parameter].name);
}

unittest {
    import qsym.ir : Session;
    auto session=Session.open(), a=session.arena;
    auto x=a.variable(Sort.real_,0), zero=a.real_(0), one=a.real_(1), two=a.real_(2);
    // A linear segment continued by a quadratic. Both pieces have
    // value one at the interior knot, so omitting or repeating it is invalid.
    auto right=a.mask(a.and_(a.le(one,x),a.lt(x,two)),a.pow(x,2));
    auto tail=a.mask(a.le(two,x),a.real_(4));
    Cumulative spline(Term first, Term second) {
        auto c=Cells(a,0);
        assert(c.read(a.add(tail,a.add(second,first))));
        return c.knots("x");
    }
    auto left=a.mask(a.and_(a.le(zero,x),a.lt(x,one)),x);
    assert(spline(left,right).display=="[0≤x∧x≤2]·(x)+[1≤x∧x≤2]·((x-1)^2+(x-1))+4·[2<x]");
    assert(!spline(a.mask(a.and_(a.le(zero,x),a.le(x,one)),x),right).display.length);
    assert(!spline(left,a.mask(a.and_(a.lt(one,x),a.lt(x,two)),a.pow(x,2))).display.length);

    // min(x,clamp(t,0,2)) clipped from below at zero, with a fixed
    // saturation tail once the threshold exits the support.
    auto t=a.variable(Sort.real_,1);
    Term ramp(Term u, Term height) {
        return a.add(a.mask(a.and_(a.le(zero,x),a.lt(x,u)),x),a.mask(a.le(u,x),height));
    }
    Cumulative clipped(Term height) {
        auto c=Cells(a,0);
        assert(c.read(a.add(a.mask(a.lt(two,t),ramp(two,height)),
                            a.mask(a.and_(a.lt(zero,t),a.le(t,two)),ramp(t,t)))));
        return c.clipped("x","t");
    }
    assert(clipped(two).display=="max(0,min(x,2·max(0,min(1,t·(1/2)))))");
    assert(!clipped(one).display.length);
}
