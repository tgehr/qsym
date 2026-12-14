module qsym.gaussianreport;

import qsym.binding : Bindings, BoundNode, BoundOp;
import qsym.collected : Collected;
import qsym.functional : FunctionResult;
import qsym.ir : Arena, Builtin, Op, Rational, Sort;
import qsym.types : TypeKind;

@safe:

struct GaussianReport {
    Collected law;
    string tactic;
}

private struct Gaussian {
    Rational mean, variance;
}

/// Check a positive scalar monomial by its square q · π^k. This makes the
/// check independent of rationalization and extraction of square factors.
private bool square(Arena a, uint id, out Rational q, out int k, ref uint budget,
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

private bool draw(Arena a, Bindings b, ref uint id, out Gaussian g) {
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
        if (!a.isNumber(t) || a.sort(t) != Sort.real_) return false;
        x = a.number(t).re;
        return x.words <= 32;
    }

    auto bind = node(id);
    if (bind.op != BoundOp.distributionBind || node(bind.b).op != BoundOp.lambda) return false;
    auto d = node(bind.a);
    if (d.op != BoundOp.distributionWeight || node(d.b).op != BoundOp.distributionLebesgue ||
        node(d.a).op != BoundOp.lambda) return false;
    // qsym may leave rational factors outside the scalar subterm.
    auto exponential = node(node(d.a).a);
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

    // Read exp(c·(x−m)^2), requiring x to be this weight's own parameter.
    BoundNode coefficient, power;
    Rational c;
    if (!split(node(exponential.a),Op.mul,coefficient,power) || !literal(coefficient,c) ||
        c >= Rational(0) || !primitive(power,Op.pow) || a.view(a.at(power.data)).value != 2)
        return false;
    auto x = node(power.a);
    if (x.op != BoundOp.variable) {
        BoundNode offset, variable;
        Rational shift;
        if (!split(x,Op.add,offset,variable) || !literal(offset,shift)) return false;
        g.mean = -shift;
        x = variable;
    }
    if (x.op != BoundOp.variable || x.data != 0) return false;
    g.variance = Rational(-1) / (Rational(2)*c);

    // Do not silently normalize an arbitrary scaled or signed density.
    if (k != -1 || q != -c) return false;
    id = node(bind.b).a;
    return true;
}

package bool returnsSum(Arena a, Bindings b, uint id) {
    BoundNode node(uint i) { return b.node(b.at(i)); }
    auto n = node(id);
    // A let-binding can leave a strict definedness guard on a sampled value.
    if (n.op == BoundOp.guard) {
        auto test = node(n.a);
        if (test.op != BoundOp.defined || node(test.a).op != BoundOp.variable) return false;
        n = node(n.b);
    }
    if (n.op != BoundOp.distributionDirac) return false;
    auto plus = node(n.a);
    if (plus.op != BoundOp.primitive || a.view(a.at(plus.data)).op != Op.add) return false;
    auto x = node(plus.a), y = node(plus.b);
    return x.op == BoundOp.variable && y.op == BoundOp.variable &&
           ((x.data == 0 && y.data == 1) || (x.data == 1 && y.data == 0));
}

private string density(Rational mean, Rational variance) {
    string z = "@axis@";
    if (!mean.zero)
        z = "(" ~ z ~ (mean < Rational(0) ? "+" ~ (-mean).toString : "-" ~ mean.toString) ~ ")";
    auto width = Rational(2)*variance;
    string factor = width.one ? "" : width.toString ~ "·";
    string coefficient = width.one ? "-" : "-" ~ width.inverse.toString ~ "·";
    return "(sqrt(" ~ factor ~ "π)⁻¹·exp(" ~ coefficient ~ z ~ "^2))·λ[@axis@]";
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
    auto id = d.id;
    Gaussian x, y;
    if (!draw(a,b,id,x) || !draw(a,b,id,y) || !returnsSum(a,b,id)) return GaussianReport.init;

    auto m = x.mean + y.mean, v = x.variance + y.variance;
    string pair(Rational m, Rational v) { return " (" ~ m.toString ~ ") (" ~ v.toString ~ ")"; }
    auto law = Collected(density(m,v),"ℝ",
        "Distribution.Convolution.law (Distribution.Gaussian.pdf" ~ pair(m,v) ~ ")",
        "1","fun x => (x : ℝ)",m.toString,"0","1");
    return GaussianReport(law,"qsym_gauss" ~ pair(x.mean,x.variance) ~ pair(y.mean,y.variance));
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
