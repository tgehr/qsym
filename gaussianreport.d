module qsym.gaussianreport;

import qsym.binding : Bindings, BoundNode, BoundOp;
import qsym.collected : Collected;
import qsym.functional : FunctionResult;
import qsym.ir : Arena, Builtin, Number, Op, Rational, Sort;
import qsym.types : TypeKind;
import qsym.orbit : Reader;

@safe:

struct GaussianReport {
    Collected law;
    string tactic;
    string relation = "BoundedEq";
}

package struct Gaussian {
    Rational mean, variance;
}

/// Check a positive scalar monomial by its square q · π^k. This makes the
/// check independent of rationalization and extraction of square factors.
package bool square(Arena a, uint id, out Rational q, out int k, ref uint budget,
                    bool underRoot = false) {
    if (!budget) return false;
    --budget;
    auto t = a.at(id), n = a.view(t);
    if (n.sort != Sort.real_) return false;
    if (a.isNumber(t)) {
        auto x = a.number(t).re;
        if (x <= Rational(0) || x.words > 32) return false;
        q = underRoot ? x : x*x;
        return true;
    }
    if (n.op == Op.builtin && n.value == Builtin.pi) {
        k = underRoot ? 1 : 2;
        q = Rational(1);
        return true;
    }
    if (!underRoot && n.op == Op.builtin && n.value == Builtin.sqrtR)
        return square(a,n.a,q,k,budget,true);
    if (n.op != Op.inv && n.op != Op.mul) return false;
    if (!square(a,n.a,q,k,budget,underRoot)) return false;
    if (n.op == Op.inv) {
        q = q.inverse;
        k = -k;
        return true;
    }
    Rational r;
    int j;
    if (!square(a,n.b,r,j,budget,underRoot)) return false;
    q = q*r;
    k += j;
    return q.words <= 64;
}

package bool kernel(Arena a, Bindings b, BoundNode exponential, out Gaussian g,
                    uint dimensions = 1, Reader.Affine* center = null) {
    BoundNode node(uint i) { return b.node(b.at(i)); }
    bool primitive(BoundNode n, Op op) {
        if (n.op != BoundOp.primitive) return false;
        auto v = a.view(a.at(n.data));
        return v.op == op && v.sort == Sort.real_;
    }
    bool split(BoundNode n, Op op, out BoundNode scalar, out BoundNode other) {
        if (!primitive(n,op)) return false;
        scalar = node(n.a);
        other = node(n.b);
        if (other.op == BoundOp.scalar) {
            scalar = other;
            other = node(n.a);
        }
        return scalar.op == BoundOp.scalar && other.op != BoundOp.scalar;
    }
    bool literal(BoundNode scalar, out Rational x) {
        auto t = a.at(scalar.data);
        Number c;
        if (a.sort(t) != Sort.real_ || !b.literalNumber(t,c)) return false;
        x = c.re;
        return x.words <= 32;
    }

    // qsym may leave rational factors outside the scalar subterm.
    Rational q = Rational(1);
    int k;
    uint budget = 32;
    while (primitive(exponential,Op.mul)) {
        BoundNode factor, rest;
        if (!split(exponential,Op.mul,factor,rest)) return false;
        Rational r;
        int j;
        if (!square(a,factor.data,r,j,budget)) return false;
        q = q*r;
        k += j;
        exponential = rest;
    }
    if (!primitive(exponential,Op.builtin) || a.view(a.at(exponential.data)).value != Builtin.expR)
        return false;

    // Read c·(a·x+b)^2 through any chain of rational products and
    // translations. In particular this covers the inverse affine map in a
    // change of variables and the reflection x ↦ n−x in a likelihood.
    auto power = node(exponential.a);
    auto c = Rational(1);
    while (primitive(power,Op.mul)) {
        BoundNode scalar, rest;
        Rational r;
        if (!budget || !split(power,Op.mul,scalar,rest) || !literal(scalar,r)) return false;
        --budget;
        c = c*r;
        power = rest;
    }
    if (c >= Rational(0) || !primitive(power,Op.pow) || a.view(a.at(power.data)).value != 2)
        return false;
    // The current axis is the first variable. The mean can also read
    // earlier draws through an affine expression.
    Reader.Affine phase;
    auto reader = Reader(a,b);
    if (!dimensions || dimensions > phase.slope.length ||
        !reader.affine(power.a, dimensions, phase)) return false;
    auto slope = phase.slope[0];
    if (slope.zero) return false;
    c = c*slope*slope;
    g.mean = -phase.offset / slope;
    if (center !is null) {
        center.offset = g.mean;
        foreach (i; 1..dimensions) center.slope[i-1] = -phase.slope[i] / slope;
    }
    g.variance = Rational(-1) / (Rational(2)*c);

    // Do not silently normalize an arbitrary scaled or signed density.
    return k == -1 && q == -c;
}

package bool weight(Arena a, Bindings b, BoundNode d, out Gaussian g) {
    BoundNode node(uint i) { return b.node(b.at(i)); }
    return d.op == BoundOp.distributionWeight && node(d.b).op == BoundOp.distributionLebesgue &&
        node(d.a).op == BoundOp.lambda && kernel(a,b,node(node(d.a).a),g);
}

private bool draw(Arena a, Bindings b, ref uint id, out Gaussian g) {
    BoundNode node(uint i) { return b.node(b.at(i)); }
    auto bind = node(id);
    if (bind.op != BoundOp.distributionBind || node(bind.b).op != BoundOp.lambda ||
        !weight(a,b,node(bind.a),g)) return false;
    id = node(bind.b).a;
    return true;
}

/// A sum can be reassociated or reordered, but every draw must occur exactly
/// once. A strictness guard may only test the definedness of sampled values.
package bool returnsSum(Arena a, Bindings b, uint id, uint count = 2, bool checked = false) {
    if (count < 2 || count > 32) return false;
    BoundNode node(uint i) { return b.node(b.at(i)); }
    uint fuel = 256;
    bool guard(uint i) {
        if (!fuel) return false;
        --fuel;
        auto t = node(i);
        if (t.op == BoundOp.defined)
            return node(t.a).op == BoundOp.variable && node(t.a).data < count;
        return t.op == BoundOp.primitive && a.view(a.at(t.data)).op == Op.and_ &&
               guard(t.a) && guard(t.b);
    }
    uint seen;
    bool sum(uint i) {
        if (!fuel) return false;
        --fuel;
        auto t = node(i);
        if (t.op == BoundOp.variable && t.data < count) {
            auto bit = 1u << t.data;
            if (seen & bit) return false;
            seen |= bit;
            return true;
        }
        return t.op == BoundOp.primitive && a.view(a.at(t.data)).op == Op.add &&
               sum(t.a) && sum(t.b);
    }
    auto n = node(id);
    if (n.op == BoundOp.guard) {
        if (!guard(n.a)) return false;
        n = node(n.b);
    }
    if (checked && n.op == BoundOp.distributionDirac) n = node(n.a);
    return n.op == BoundOp.distributionDirac && sum(n.a) && seen == (1UL << count)-1;
}

private string density(Rational mean, Rational variance) {
    string z = "@axis@";
    if (!mean.zero)
        z = "(" ~ z ~ (mean < Rational(0) ? "+" ~ (-mean).toString : "-" ~ mean.toString) ~ ")";
    auto width = Rational(2)*variance;
    string factor = width.one ? "" : width.toString ~ "·";
    string coefficient = width.one ? "-" : "-" ~ width.inverse.toString ~ "·";
    return "(sqrt(" ~ factor ~ "π)⁻¹·exp(" ~ coefficient ~ z ~ "^2))";
}

/// Terminal bounded-measurable observation. Keep the original presentation
/// intact for partial tests and further bindings. The Lean tactic proves both
/// kernels equal to their claimed densities before applying convolution.
GaussianReport gaussianReport(Arena a, FunctionResult result) {
    auto b = result.bindings;
    if (b is null || result.scalarOnly || result.lowered || result.exhausted)
        return GaussianReport.init;
    auto d = result.reduction.output;
    auto ty = b.typePool.view(b.type(d));
    if (b.context(d) != b.empty() || ty.kind != TypeKind.distribution ||
        b.typePool.view(ty.fields[0]).kind != TypeKind.real_) return GaussianReport.init;
    string pair(Rational m, Rational v) { return " (" ~ m.toString ~ ") (" ~ v.toString ~ ")"; }
    Collected report(Rational m, Rational v, string mass = "1") {
        auto pdf = density(m,v);
        auto law = Collected(pdf ~ "·λ[@axis@]","ℝ",
            "Distribution.Convolution.law (Distribution.Gaussian.pdf" ~ pair(m,v) ~ ")",
            mass,"fun x => (x : ℝ)",m.toString,"0",mass);
        law.density = pdf;
        return law;
    }

    auto id = d.id;
    Gaussian x, y;
    if (weight(a,b,b.node(d),x))
        return GaussianReport(report(x.mean,x.variance),"qsym_gauss_draw (" ~ x.variance.toString ~ ")");
    if (!draw(a,b,id,x)) return GaussianReport.init;
    auto step = b.node(b.at(id));
    auto left = pair(x.mean,x.variance);
    if (step.op == BoundOp.distributionScale) {
        auto point = b.node(b.at(step.b));
        if (point.op != BoundOp.distributionDirac) return GaussianReport.init;
        auto value = b.node(b.at(point.a));
        if (value.op != BoundOp.variable || value.data != 0 ||
            !kernel(a,b,b.node(b.at(step.a)),y)) return GaussianReport.init;
        auto width = x.variance + y.variance;
        auto mean = (x.mean*y.variance + y.mean*x.variance) / width;
        auto variance = x.variance*y.variance / width;
        auto evidence = "Distribution.Gaussian.pdf" ~ pair(x.mean,width) ~ " (" ~ y.mean.toString ~ ")";
        return GaussianReport(report(mean,variance,evidence),
            "qsym_gauss_posterior" ~ left ~ pair(y.mean,y.variance),"Normalized");
    }
    if (!draw(a,b,id,y) || !returnsSum(a,b,id)) return GaussianReport.init;
    return GaussianReport(report(x.mean + y.mean,x.variance + y.variance),
        "qsym_gauss" ~ left ~ pair(y.mean,y.variance));
}

unittest {
    import qsym.functional : FunctionSyntax;
    import qsym.ir : Session;
    auto session = Session.open(), a = session.arena;
    GaussianReport sum(string left, string right, string output = "x+y") {
        FunctionSyntax syntax;
        auto source = "bindD(weightD(λ(t:ℝ)." ~ left ~ ",lebesgueD()),λ(x:ℝ)." ~
            "bindD(weightD(λ(t:ℝ)." ~ right ~ ",lebesgueD()),λ(y:ℝ).δ(" ~ output ~ ")))";
        return gaussianReport(a,syntax.run(a,source));
    }
    enum first = "exp(-(t-1)^2/4)/sqrt(4*π)";
    enum second = "exp(-(t-2)^2/6)/sqrt(6*π)";
    auto law = sum(first,second);
    assert(law.law.display == "(sqrt(10·π)⁻¹·exp(-1/10·(@axis@-3)^2))·λ[@axis@]");
    assert(law.law.literal == "Distribution.Convolution.law (Distribution.Gaussian.pdf (3) (5))");
    assert(law.law.mean == "3" && law.law.successMass == "1");
    assert(law.tactic == "qsym_gauss (1) (2) (2) (3)");
    assert(sum(first,second,"y+x").law.display == law.law.display);
    auto fractional = sum("exp(-(t+2)^2)/sqrt(π)", "exp(-(t-1/3)^2/3)/sqrt(3*π)");
    assert(fractional.law.display == "(sqrt(4·π)⁻¹·exp(-1/4·(@axis@+5/3)^2))·λ[@axis@]");
    assert(fractional.tactic == "qsym_gauss (-2) (1/2) (1/3) (3/2)");
    enum standard = "exp(-t^2/2)/sqrt(2*π)";
    assert(sum(standard,standard).law.display == "(sqrt(4·π)⁻¹·exp(-1/4·@axis@^2))·λ[@axis@]");

    // Dependence, a different output map and invalid weights must all fail closed.
    assert(!sum(first,"exp(-(t-x)^2/6)/sqrt(6*π)").tactic.length);
    assert(!sum(first,second,"x+x").tactic.length);
    assert(!sum(first,second,"x*y").tactic.length);
    assert(!sum(first,"exp(-(t-2)^2/6)/sqrt(2*π)").tactic.length);
    assert(!sum(first,"-" ~ second).tactic.length);
    assert(!sum(first,"exp(t^2/2)/sqrt(2*π)").tactic.length);
}

unittest {
    import qsym.functional : FunctionSyntax;
    import qsym.ir : Session;
    auto session = Session.open(), a = session.arena;
    GaussianReport check(string term) {
        FunctionSyntax syntax;
        return gaussianReport(a,syntax.run(a,term));
    }
    enum prior = "weightD(λ(t:ℝ).exp(-(t-1)^2/4)/sqrt(4*π),lebesgueD())";
    assert(check(prior).tactic == "qsym_gauss_draw (2)");
    auto shifted = check("bindD(" ~ prior ~ ",λ(x:ℝ).δ(2*x+3))");
    assert(shifted.law.literal == "Distribution.Convolution.law (Distribution.Gaussian.pdf (5) (8))");
    assert(shifted.law.mean == "5" && shifted.law.mass == "1");
    enum sample = "bindD(" ~ prior ~ ",λ(x:ℝ).scaleD(exp(-(4-x)^2/6)/sqrt(6*π),";
    auto posterior = check(sample ~ "δ(x)))");
    assert(posterior.relation == "Normalized");
    assert(posterior.law.literal ==
        "Distribution.Convolution.law (Distribution.Gaussian.pdf (11/5) (6/5))");
    assert(posterior.law.mean == "11/5");
    assert(posterior.law.mass == "Distribution.Gaussian.pdf (1) (5) (4)");
    assert(posterior.tactic == "qsym_gauss_posterior (1) (2) (4) (3)");
    assert(!check(sample ~ "δ(x^2)))").tactic.length);
    assert(!check("weightD(λ(t:ℝ).exp(-t^2)/sqrt(2*π),lebesgueD())").tactic.length);
}
