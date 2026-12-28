module qsym.gaussianpolar;

import qsym.binding : BoundNode, BoundOp;
import qsym.collected : Collected, outcomeType;
import qsym.functional : FunctionResult;
import qsym.ir : Arena, Builtin, Op, Rational;
import qsym.openvalue : OpenEvaluation, OpenValue;
import qsym.orbit : Reader;
import qsym.realterm : Closed, RealTerms, RealForm;
import qsym.report : ObservedTerms, Report;
import qsym.types : TypeId, TypeKind;
import qsym.uniformreport : Interval, interval;
import std.array : split;
import std.conv : text;

@safe:

private alias Q = Rational;
private enum ns = "Distribution.Gaussian.Polar.";
private string lit(Q x) { return text("(",x,")"); }

/// An affine image of the two Cartesian coordinates. The input products and
/// sums need not be normalized: collect after replacing the radius and the
/// two trigonometric functions by three distinct atoms.
private struct Coordinates {
    Reader r;
    OpenEvaluation e;
    Q turns, scale;
    string phase;
    string radial = "(1 - u)";

    bool op(uint id, Op code) {
        auto n = r.node(id);
        return n.op == BoundOp.primitive && r.a.view(r.a.at(n.data)).op == code;
    }
    bool call(uint id, Builtin code) {
        return op(id,Op.builtin) && r.a.view(r.a.at(r.node(id).data)).value == code;
    }
    string angle() { return text("(((",turns," : ℤ) : ℝ) * (2 * Real.pi) * v + ",phase,")"); }

    /// The phase must traverse a whole number of turns. Check its expression
    /// as a polynomial, so constants can occur on either side of the draw.
    OpenValue circular(uint id, bool cosine) {
        auto x = e.term(id);
        if (!x.plain || !x.form.poly.known) return OpenValue.init;
        Q n, d, h;
        foreach (p; x.form.poly.parts) {
            if (p.factor.words > 16) return OpenValue.init;
            if (p.monomial.length == 2) n = p.factor/Q(2);
            else if (p.monomial.length == 1) d = p.factor;
            else if (!p.monomial.length) h = p.factor;
            else return OpenValue.init;
        }
        if (!n.integral || n.zero) return OpenValue.init;
        auto offset = text("(",lit(d)," * Real.pi + ",lit(h),")");
        if (!turns.zero && (turns != n || phase != offset)) return OpenValue.init;
        turns = n; phase = offset;
        auto t = e.reals.read(angle);
        if (!t.poly.known || t.poly.key != x.form.poly.key) return OpenValue.init;
        auto f = cosine ? "cos" : "sin";
        e.reals.atom(cosine ? "S" : "C",text("(Real.",cosine ? "sin" : "cos"," ",angle,")"),null);
        auto z = e.reals.atom(cosine ? "C" : "S","(Real." ~ f ~ " " ~ angle ~ ")",null);
        return OpenValue.number(OpenValue.Kind.real_,z,
            "(Known.apply Functions." ~ f ~ "R " ~ e.shown(x,t) ~ " trivial)");
    }
    string product(uint id) {
        if (!op(id,Op.mul)) return null;
        auto p = r.node(id);
        auto x = p.a, y = p.b;
        bool rev = call(x,Builtin.logR);
        if (rev) { x = p.b; y = p.a; }
        Q c;
        if (!r.constant(x,c) || c >= Q(0) || c.words > 16 ||
            !call(y,Builtin.logR) || !scale.zero && scale != -c) return null;
        scale = -c;
        auto u = e.term(r.node(y).a), k = e.term(x);
        auto t = e.reals.read(radial);
        if (!u.plain || !k.plain || !u.form.poly.known ||
            u.form.poly.key != t.poly.key) return null;
        auto hk = e.shown(k,e.reals.read("(-" ~ lit(scale) ~ ")"));
        auto hy = "(Known.apply Functions.logR " ~ e.shown(u,t) ~ " hu)";
        auto h = "(Known.mul " ~ (rev ? hy ~ " " ~ hk : hk ~ " " ~ hy) ~ ")";
        if (rev) h = "(" ~ h ~ ".trans (congrArg some (mul_comm _ _)))";
        return h;
    }
    OpenValue radius(uint id) {
        auto h = product(id);
        if (!h.length) return OpenValue.init;
        auto pos = Closed.positive(lit(scale));
        if (!pos.length) return OpenValue.init;
        auto z = e.reals.atom("R","(" ~ ns ~ "radius " ~ lit(scale) ~ " " ~ radial ~ ")",null);
        return OpenValue.number(OpenValue.Kind.real_,z,
            "(" ~ ns ~ "root " ~ pos ~ " hu hv " ~ h ~ ")");
    }
    OpenValue expression(uint id) {
        if (!r.budget) return OpenValue.init;
        --r.budget;
        auto p = r.node(id);
        if (p.op == BoundOp.scalar) return e.term(id);
        if (call(id,Builtin.cosR)) return circular(p.a,true);
        if (call(id,Builtin.sinR)) return circular(p.a,false);
        if (call(id,Builtin.sqrtR)) return radius(p.a);
        bool add = op(id,Op.add);
        if (!add && !op(id,Op.mul)) return OpenValue.init;
        auto x = expression(p.a);
        if (!x.plain) return OpenValue.init;
        auto y = expression(p.b);
        if (!y.plain) return OpenValue.init;
        auto f = add ? e.reals.added(x.form,y.form) : e.reals.multiplied(x.form,y.form);
        return OpenValue.number(OpenValue.Kind.real_,f,
            text("(Known.",add ? "add" : "mul"," ",x.proof," ",y.proof,")"));
    }

    string row(uint id, out Q a, out Q b, out Q p) {
        auto x = expression(id);
        if (!x.plain || !x.form.poly.known) return null;
        foreach (t; x.form.poly.parts) {
            if (t.factor.words > 16) return null;
            if (!t.monomial.length) { p = t.factor; continue; }
            if (t.monomial.length != 2) return null;
            bool c;
            foreach (v; t.monomial) if (e.reals.atoms[v.variable/2].expression == "(Real.cos " ~ angle ~ ")") c = true;
            if (c) a = t.factor; else b = t.factor;
        }
        auto t = e.reals.read(text("(",lit(a)," * (R * C) + ",lit(b)," * (R * S) + ",lit(p),")"));
        return t.poly.known && t.poly.key == x.form.poly.key ? e.shown(x,t) : null;
    }
}

private Q abs(Q x) { return x < Q(0) ? -x : x; }

private string linear(Q a, string x, Q b, string y, Q offset) {
    string s;
    void add(Q c, string variable) {
        if (c.zero) return;
        if (c < Q(0)) s ~= "-";
        else if (s.length) s ~= "+";
        s ~= !variable.length ? abs(c).toString : abs(c).one ? variable : text(abs(c),"·",variable);
    }
    add(a,x); add(b,y); add(offset,null);
    return s;
}

package Report gaussianPolar(Arena a, FunctionResult result, string axis) {
    auto b = result.bindings, ty = outcomeType(result,true);
    if (ty == TypeId.init || !b.integrateContinuous) return Report.init;
    auto t = b.typePool.view(ty);
    if (t.kind != TypeKind.vector || t.length != 2 || b.typePool.view(t.fields[0]).kind != TypeKind.real_)
        return Report.init;
    auto names = axis.split(",");
    if (names.length != 2) return Report.init;

    auto g = Coordinates(Reader(a,b,128),OpenEvaluation(a,b,new RealTerms,["u","v"]));
    BoundNode node(uint id) { return g.r.node(id); }
    auto d = b.node(result.reduction.output);
    bool packed = d.op == BoundOp.distributionBind && node(d.a).op == BoundOp.distributionBind;
    auto outer = d;
    if (packed) d = node(d.a);
    string[2] draws;
    foreach (i; 0..2) {
        Interval box;
        if (d.op != BoundOp.distributionBind || node(d.b).op != BoundOp.lambda ||
            !interval(a,b,d.a,box) || !box.lo.zero || !box.hi.one) return Report.init;
        draws[i] = g.e.uniform(node(node(d.a).a).a,box.lo,box.hi);
        if (!draws[i].length) return Report.init;
        d = node(node(d.b).a);
    }
    bool guard(BoundNode d) {
        return d.op == BoundOp.conditional && node(d.c).op == BoundOp.distributionDirac &&
            node(node(d.c).a).op == BoundOp.distributionZero;
    }
    if (packed) {
        // A pair can first be materialized as a marked row, then opened by
        // another kernel. Only eliminate the failure test on that Dirac.
        foreach (_; 0..2) {
            if (d.op != BoundOp.distributionDirac) return Report.init;
            d = node(d.a);
        }
        if (d.op != BoundOp.vectorCons || !g.r.local(d.a,1) ||
            node(d.b).op != BoundOp.vectorCons || !g.r.local(node(d.b).a,0) ||
            node(node(d.b).b).op != BoundOp.vectorNil || node(outer.b).op != BoundOp.lambda)
            return Report.init;
        d = node(node(outer.b).a);
        if (d.op != BoundOp.conditional || node(d.b).op != BoundOp.distributionDirac ||
            node(node(d.b).a).op != BoundOp.distributionZero || !g.op(d.a,Op.not_) ||
            !g.op(node(d.a).a,Op.nonzero)) return Report.init;
        auto m = node(node(node(d.a).a).a);
        if (m.op != BoundOp.distributionMass || !g.r.local(m.a)) return Report.init;
        d = node(d.c);
        if (d.op != BoundOp.distributionBind || !g.r.local(d.a) || node(d.b).op != BoundOp.lambda)
            return Report.init;
        d = node(node(d.b).a);
        auto entries = OpenValue.list(g.e.variables);
        entries.proof = "(rfl : some (![u,v] : Fin 2 → ℝ) = some ![u,v])";
        g.e.variables = [OpenValue.init,entries];
    }
    if (!guard(d) || !guard(node(d.b))) return Report.init;
    auto first = node(d.a), second = node(node(d.b).a);
    bool local(uint id) {
        if (!packed) return g.r.local(id,1);
        auto n = node(id);
        Q q;
        return n.op == BoundOp.get && g.r.local(n.a) && g.r.constant(n.b,q) && q.zero;
    }
    Q z, o;
    if (!g.op(d.a,Op.lt) || !g.op(node(d.b).a,Op.le)) return Report.init;
    bool rev = local(first.a);
    bool logGuard = !rev && !local(second.a);
    uint one = rev ? first.b : second.b, zero = rev ? second.a : first.a;
    if (!(rev ? local(second.b) : local(first.b)) ||
        !g.r.constant(zero,z) || !z.zero) return Report.init;
    string test;
    if (logGuard) {
        g.radial = "u";
        if (!g.r.constant(second.a,o) || !o.zero) return Report.init;
        auto h = g.product(second.b);
        if (!h.length) return Report.init;
        auto pos = Closed.positive(lit(g.scale));
        if (!pos.length) return Report.init;
        test = text(ns,"domain u ",pos," ",g.e.term(zero).proof," ",g.e.term(second.a).proof,
            " (fun hu => ",h,")");
    } else {
        if (!rev) g.radial = "u";
        if (!g.r.constant(one,o) || !o.one) return Report.init;
        auto h1 = g.e.term(one), h0 = g.e.term(zero);
        if (!h1.plain || !h0.plain) return Report.init;
        test = text(ns,rev ? "complement" : "direct"," u ",g.e.shown(h1,g.e.reals.read("1")),
            " ",g.e.shown(h0,g.e.reals.read("0")));
    }
    auto k = node(node(d.b).b);
    foreach (_; 0..2) {
        if (k.op != BoundOp.distributionDirac) return Report.init;
        k = node(k.a);
    }
    if (k.op != BoundOp.vectorCons || node(k.b).op != BoundOp.vectorCons ||
        node(node(k.b).b).op != BoundOp.vectorNil) return Report.init;
    Q A,B,C,D,P,H;
    auto x = g.row(k.a,A,B,P), y = g.row(node(k.b).a,C,D,H);
    auto det = A*D-B*C;
    if (!x.length || !y.length || det.zero || g.scale.zero || g.turns.zero) return Report.init;
    auto norm = A*A+B*B, slope = (A*C+B*D)/norm;
    auto w = g.scale*norm, v = g.scale*det*det/norm;
    auto left = linear(Q(1),names[0],Q(0),null,-P);
    auto right = linear(-slope,names[0],Q(1),names[1],slope*P-H);
    auto factor = (g.scale*abs(det)).inverse;
    auto display = text("(π⁻¹·",factor.one ? "" : lit(factor) ~ "·","exp(-",w.inverse,
        "·(",left,")^2-",v.inverse,"·(",right,")^2))·λ[",names[0],"]·λ[",names[1],"]");
    auto args = text(" ",lit(A)," ",lit(B)," ",lit(C)," ",lit(D)," ",lit(P)," ",lit(H));
    auto matrix = "(" ~ ns ~ "row" ~ args ~ ")";
    auto literal = ns ~ "gaussian " ~ lit(g.scale) ~ " " ~ matrix;
    auto law = Collected(display,"(Fin 2 → ℝ)",literal,"1",null,null,"0","1");
    auto report = Report(law,"MarkedImageEq");
    auto terms = new ObservedTerms;
    terms.value = text("(",ns,"model ",rev," ",lit(g.scale)," ",lit(g.turns)," ",g.phase," ",matrix,")");
    auto proof = text("(",test,
        " (fun hu hv => Known.dirac (Known.dirac (Known.cons ",x," (Known.cons ",y," Known.nil)))))");
    terms.evaluation = text("(Known.bindLaw (Known.density ",draws[0],") (fun u =>\n      ",
        "Known.bindLaw (Known.density ",draws[1],") (fun v =>\n      ",packed ? "rfl" : proof,")))");
    if (packed) terms.evaluation = text("(",ns,
        "through (fun z => Distribution.Presentation.dirac ![z.1,z.2]) ",terms.evaluation,
        " (fun u v => ",ns,"success (![u,v] : Fin 2 → ℝ) ",proof,"))");
    auto pos = Closed.positive(lit(g.scale));
    // The certificate records both the Gaussian image and the density in the
    // displayed coordinates. Verify the exponent after pulling it back to the
    // independent axes, and the squared determinant times the squared height.
    auto height = Closed.positive(lit(factor));
    if (!height.length) return Report.init;
    auto hJ = Closed.equal(text("((",lit(A)," * ",lit(D)," - ",lit(B)," * ",lit(C),
        ") * ",lit(factor),")^2"),text("(",lit(g.scale),"⁻¹)^2"));
    string exponent(string x, string y) {
        return text("(-",lit(w.inverse)," * (",x," - ",lit(P),")^2 - ",lit(v.inverse),
            " * (",lit(-slope)," * ",x," + ",y," + ",lit(slope*P-H),")^2)");
    }
    auto u = text("(",lit(A)," * x + ",lit(B)," * y + ",lit(P),")");
    auto m = text("(",lit(C)," * x + ",lit(D)," * y + ",lit(H),")");
    RealTerms e;
    auto lhs = e.read(exponent(u,m)), rhs = e.read(text("(-",lit(g.scale),"⁻¹ * (x^2 + y^2))"));
    if (!lhs.poly.known || !rhs.poly.known || lhs.poly.key != rhs.poly.key) return Report.init;
    terms.definitions = text("\ntheorem displayedDensity : ",ns,"HasDensity displayed\n    ",
        "(fun x y => Real.pi⁻¹ * ",lit(factor)," * Real.exp ",exponent("x","y"),") :=\n  ",
        ns,"affine_density ",lit(g.scale),args," ",lit(factor)," (fun x y => ",exponent("x","y"),")\n    ",
        pos," ",height," ",hJ,"\n    (fun x y => ",e.equal(lhs,rhs),")\n#qsym_check_axioms displayedDensity\n");
    terms.law = text("(",ns,"report (rev := ",rev,") (n := ",lit(g.turns),") (b := ",g.phase,") ",
        pos," (of_decide_eq_true rfl) (",ns,"row_measurable",args,"))");
    terms.unit = "(" ~ ns ~ "mass " ~ pos ~ " " ~ matrix ~ ")";
    report.terms = terms;
    return report;
}
