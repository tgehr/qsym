module qsym.uniformreport;

import qsym.binding : Bindings, BoundNode, BoundOp;
import qsym.collected : Collected;
import qsym.functional : FunctionResult;
import qsym.gaussianreport : returnsSum;
import qsym.ir : Arena, Builtin, Number, Op, Rational, Sort;
import qsym.types : TypeKind;

@safe:

struct UniformReport {
    Collected law;
    string tactic, relation;
}

package struct Interval {
    Rational lo, hi;
    Rational width() const { return hi - lo; }
    string arguments() const { return " (" ~ lo.toString ~ ") (" ~ hi.toString ~ ")"; }
}

// Only accept an actual unit-mass law. In particular, each bound must be
// constant and the two comparisons must inspect the same local variable.
package bool interval(Arena a, Bindings b, uint id, out Interval bounds) {
    auto d = b.node(b.at(id));
    if (d.op != BoundOp.distributionWeight || b.node(b.at(d.b)).op != BoundOp.distributionLebesgue ||
        b.node(b.at(d.a)).op != BoundOp.lambda) return false;
    Rational height;
    return intervalMask(a,b,b.node(b.at(d.a)).a,bounds,height) &&
        bounds.lo < bounds.hi && height * bounds.width == Rational(1);
}

// Both counting and Lebesgue measures can carry a constant interval mask.
// Counting measures may embed the bound integer into ℝ for comparison.
package bool intervalMask(Arena a, Bindings b, uint id, out Interval bounds, out Rational height,
                          bool integer = false) {
    BoundNode node(uint i) { return b.node(b.at(i)); }
    bool primitive(BoundNode n, Op op) {
        return n.op == BoundOp.primitive && a.view(a.at(n.data)).op == op;
    }
    bool literal(uint i, out Rational q) {
        auto n = node(i);
        if (n.op != BoundOp.scalar) return false;
        auto t = a.at(n.data);
        Number v;
        if (integer) {
            if (!b.literalNumber(t,v) || !v.im.zero) return false;
            q = v.re;
        } else {
            if (!a.isNumber(t)) return false;
            q = a.number(t).re;
        }
        return q.words <= 32;
    }
    bool local(uint i) {
        auto n = node(i);
        if (integer) foreach (code; [Builtin.castQR, Builtin.castZQ])
            if (primitive(n,Op.builtin) && a.view(a.at(n.data)).value == code)
                n = node(n.a);
        return n.op == BoundOp.variable && n.data == 0;
    }
    auto weight = node(id);
    foreach (code; [Builtin.castQR, Builtin.castZQ, Builtin.castNZ])
        if (primitive(weight,Op.builtin) && a.view(a.at(weight.data)).value == code)
            weight = node(weight.a);
    BoundNode guard;
    if (integer && primitive(weight,Op.and_)) {
        guard = weight;
        height = Rational(1);
    } else {
        if (!primitive(weight,Op.mask) || !literal(weight.b,height)) return false;
        guard = node(weight.a);
    }
    if (!primitive(guard,Op.and_)) return false;
    auto lower = node(guard.a), upper = node(guard.b);
    bool comparison(BoundNode n) {
        return primitive(n,Op.le) || (integer && primitive(n,Op.builtin) &&
                                     a.view(a.at(n.data)).value == Builtin.leZ);
    }
    if (!comparison(lower) || !comparison(upper)) return false;
    if (local(lower.a)) {
        lower = node(guard.b);
        upper = node(guard.a);
    }
    return local(lower.b) && local(upper.a) &&
        literal(lower.a,bounds.lo) && literal(upper.b,bounds.hi);
}

private string density(Interval x) {
    string support = "[" ~ x.lo.toString ~ "≤@axis@∧@axis@≤" ~ x.hi.toString ~ "]";
    auto h = x.width.inverse;
    if (!h.one)
        support = "(" ~ support ~ "·" ~ (h.integral ? h.toString : "(" ~ h.toString ~ ")") ~ ")";
    return support;
}

package Collected uniformLaw(Interval x) {
    auto pdf = density(x);
    auto law = Collected(pdf ~ "·λ[@axis@]","ℝ",
        "Distribution.Convolution.law (Distribution.Uniform.pdf" ~ x.arguments ~ ")",
        "1","fun x => (x : ℝ)",((x.lo+x.hi)/Rational(2)).toString,"0","1");
    law.density = pdf;
    return law;
}

private string sumDensity(Interval x, Interval y) {
    string offset(Rational t) {
        if (t.zero) return "@axis@";
        return "@axis@" ~ (t < Rational(0) ? "+" ~ (-t).toString : "-" ~ t.toString);
    }
    auto overlap = "max(min(" ~ x.hi.toString ~ "," ~ offset(y.lo) ~ ")-max(" ~
                   x.lo.toString ~ "," ~ offset(y.hi) ~ "),0)";
    auto h = (x.width * y.width).inverse;
    if (!h.one) overlap = "(" ~ h.toString ~ "·" ~ overlap ~ ")";
    return overlap;
}

/// A single uniform weight is exactly the displayed presentation. The sum
/// of two independent uniforms agrees on bounded measurable observations.
/// Its density at z uses the intersection of [a,b] and [z-d,z-c].
UniformReport uniformReport(Arena a, FunctionResult result) {
    auto b = result.bindings;
    if (b is null || result.scalarOnly || result.lowered || result.exhausted)
        return UniformReport.init;
    auto d = result.reduction.output;
    auto ty = b.typePool.view(b.type(d));
    if (b.context(d) != b.empty() || ty.kind != TypeKind.distribution ||
        b.typePool.view(ty.fields[0]).kind != TypeKind.real_) return UniformReport.init;
    Interval x, y;
    Collected law;
    if (interval(a,b,d.id,x)) {
        law = uniformLaw(x);
        return UniformReport(law,"qsym_uniform" ~ x.arguments,"Normalized");
    }
    auto id = d.id;
    bool draw(out Interval v) {
        auto n = b.node(b.at(id));
        if (n.op != BoundOp.distributionBind || !interval(a,b,n.a,v)) return false;
        auto k = b.node(b.at(n.b));
        if (k.op != BoundOp.lambda) return false;
        id = k.a;
        return true;
    }
    if (!draw(x) || !draw(y) || !returnsSum(a,b,id)) return UniformReport.init;
    auto args = x.arguments ~ y.arguments;
    auto pdf = sumDensity(x,y);
    law = Collected(pdf ~ "·λ[@axis@]","ℝ",
        "Distribution.Convolution.law (Distribution.Uniform.sumPdf" ~ args ~ ")",
        "1","fun x => (x : ℝ)",((x.lo+x.hi+y.lo+y.hi)/Rational(2)).toString,"0","1");
    law.density = pdf;
    return UniformReport(law,"qsym_uniform_sum" ~ args,"BoundedEq");
}

unittest {
    import qsym.functional : FunctionSyntax;
    import qsym.ir : Session;
    auto session = Session.open(), a = session.arena;
    UniformReport report(string source) {
        FunctionSyntax syntax;
        return uniformReport(a,syntax.run(a,source));
    }
    string uniform(string bounds, string height) {
        return "weightD(λ(t:ℝ).[" ~ bounds ~ "]*" ~ height ~ ",lebesgueD())";
    }
    auto x = uniform("-1≤t∧t≤2","(1/3:ℝ)");
    auto y = uniform("0≤t∧t≤1","(1:ℝ)");
    UniformReport sum(string l, string r, string ret = "x+y") {
        return report("bindD(" ~ l ~ ",λ(x:ℝ).bindD(" ~ r ~ ",λ(y:ℝ).δ(" ~ ret ~ ")))");
    }
    auto simple = report(x);
    assert(simple.law.display == "([-1≤@axis@∧@axis@≤2]·(1/3))·λ[@axis@]");
    assert(simple.law.mean == "1/2" && simple.relation == "Normalized");
    assert(simple.tactic == "qsym_uniform (-1) (2)");
    auto pair = sum(y,x);
    assert(pair.law.display == "(1/3·max(min(1,@axis@+1)-max(0,@axis@-2),0))·λ[@axis@]");
    assert(pair.law.mean == "1" && pair.relation == "BoundedEq");
    assert(pair.tactic == "qsym_uniform_sum (0) (1) (-1) (2)");
    assert(sum(y,x,"y+x").law.display == pair.law.display);
    assert(!sum(y,x,"x*y").tactic.length);
    assert(!sum(y,x,"x+x").tactic.length);
    assert(!sum(y,uniform("x≤t∧t≤x+1","(1:ℝ)")).tactic.length);
    assert(!report(uniform("0≤t∧t≤1","(1/2:ℝ)")).tactic.length);
    assert(!report(uniform("0<t∧t≤1","(1:ℝ)")).tactic.length);
}
