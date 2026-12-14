module qsym.splinereport;

import qsym.binding : BoundOp;
import qsym.gaussianreport : returnsSum;
import qsym.collected : Collected;
import qsym.functional : FunctionResult;
import qsym.ir : Arena, Rational;
import qsym.types : TypeKind;
import qsym.uniformreport : Interval, interval;

@safe:

struct SplineReport {
    Collected law;
    string tactic;
}

private struct Knot { Rational x, coefficient; }

/// Apply each endpoint difference to a sorted list of translated powers.
/// Equal knots cancel immediately, so n identical uniforms need n+1 terms.
private string density(Interval[] boxes) {
    import std.conv : to;
    Knot[] knots = [Knot(Rational(0),Rational(1))];
    auto denominator = Rational(1);
    foreach (i, box; boxes) {
        denominator = denominator * box.width;
        if (i) denominator = denominator * Rational(cast(long)i);
        Knot[] next;
        size_t l, r;
        while (l < knots.length || r < knots.length) {
            if (next.length > 512) return null;
            if (r == knots.length || (l < knots.length && knots[l].x+box.lo < knots[r].x+box.hi)) {
                next ~= Knot(knots[l].x+box.lo,knots[l].coefficient);
                ++l;
            } else if (l == knots.length || knots[r].x+box.hi < knots[l].x+box.lo) {
                next ~= Knot(knots[r].x+box.hi,-knots[r].coefficient);
                ++r;
            } else {
                auto c = knots[l].coefficient - knots[r].coefficient;
                if (!c.zero) next ~= Knot(knots[l].x+box.lo,c);
                ++l;
                ++r;
            }
        }
        knots = next;
    }
    string text;
    auto upper = knots[$-1].x.toString;
    foreach (k; knots[0..$-1]) {
        auto c = k.coefficient / denominator;
        string z = "@axis@";
        if (!k.x.zero)
            z = "(" ~ z ~ (k.x < Rational(0) ? "+" ~ (-k.x).toString : "-" ~ k.x.toString) ~ ")";
        auto power = z ~ "^" ~ to!string(boxes.length-1);
        if (!c.one) power = "(" ~ c.toString ~ "·" ~ power ~ ")";
        if (text.length) text ~= "+";
        text ~= "[" ~ k.x.toString ~ "≤@axis@∧@axis@≤" ~ upper ~ "]·" ~ power;
    }
    return "(" ~ text ~ ")";
}

SplineReport splineReport(Arena a, FunctionResult result, bool checked = false) {
    import std.array : join;
    import qsym.collected : outcomeType;
    import qsym.types : TypeId;
    auto ty = outcomeType(result,checked);
    auto b = result.bindings;
    if (ty == TypeId.init || b.typePool.view(ty).kind != TypeKind.real_) return SplineReport.init;
    auto id = result.reduction.output.id;
    auto tactic = checked ? "qsym_marked_spline" : "qsym_spline";
    Interval[] boxes;
    string[] args;
    Rational mean;
    string steps;
    while (true) {
        auto n = b.node(b.at(id));
        Interval x;
        if (n.op != BoundOp.distributionBind || !interval(a,b,n.a,x)) break;
        auto k = b.node(b.at(n.b));
        if (k.op != BoundOp.lambda || boxes.length >= 32) return SplineReport.init;
        boxes ~= x;
        args ~= "(" ~ x.lo.toString ~ "," ~ x.hi.toString ~ ")";
        steps ~= "\n  " ~ tactic ~ "_draw" ~ x.arguments;
        mean = mean + (x.lo+x.hi)/Rational(2);
        id = k.a;
    }
    if (boxes.length < 3 || !returnsSum(a,b,id,cast(uint)boxes.length,checked)) return SplineReport.init;
    auto pdf = density(boxes);
    if (!pdf.length) return SplineReport.init;
    auto params = " [" ~ args[0..$-2].join(",") ~ "] " ~ args[$-2] ~ " " ~ args[$-1];
    auto law = Collected(pdf ~ "·λ[@axis@]","ℝ",
        "Distribution.Convolution.law (Distribution.Uniform.Spline.density" ~ params ~ ")",
        "1","fun x => (x : ℝ)",mean.toString,"0","1");
    law.density = pdf;
    return SplineReport(law,tactic ~ params ~ steps ~ "\n  " ~ tactic ~ "_done");
}

unittest {
    import qsym.functional : FunctionSyntax;
    import qsym.ir : Session;
    auto session = Session.open(), a = session.arena;
    string draw(string x, string hi, string then) {
        return "bindD(weightD(λ(t:ℝ).[0≤t∧t≤" ~ hi ~ "]*(1/" ~ hi ~ ":ℝ),lebesgueD()),λ(" ~
            x ~ ":ℝ)." ~ then ~ ")";
    }
    SplineReport sum(string output, string upper = "1") {
        FunctionSyntax syntax;
        auto term = draw("x","1",draw("y",upper,draw("z","1","δ(" ~ output ~ ")")));
        return splineReport(a,syntax.run(a,term));
    }
    auto r = sum("x+y+z");
    assert(r.law.mean == "3/2" && r.law.display == r.law.density ~ "·λ[@axis@]");
    assert(r.law.density == "([0≤@axis@∧@axis@≤3]·(1/2·@axis@^2)+" ~
        "[1≤@axis@∧@axis@≤3]·(-3/2·(@axis@-1)^2)+[2≤@axis@∧@axis@≤3]·(3/2·(@axis@-2)^2))");
    assert(sum("z+(y+x)").law.density == r.law.density);
    assert(sum("x+y+z","2").law.mean == "2");
    assert(!sum("x+z").tactic.length);
    assert(!sum("x+x+z").tactic.length);
    assert(!sum("x*y+z").tactic.length);

    FunctionSyntax syntax;
    auto marked = syntax.run(a,draw("x","1",draw("y","1",draw("z","1","δ(δ(x+y+z))"))));
    assert(!splineReport(a,marked).tactic.length);
    assert(splineReport(a,marked,true).law.density == r.law.density);
}
