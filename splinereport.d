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
    string massTactic = "qsym_spline_mass";
    Interval box; // exact support for a single affine image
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
        auto power = boxes.length == 2 ? z : z ~ "^" ~ to!string(boxes.length-1);
        if (!c.one) power = "(" ~ c.toString ~ "·" ~ power ~ ")";
        if (text.length) text ~= "+";
        text ~= "[" ~ k.x.toString ~ "≤@axis@∧@axis@≤" ~ upper ~ "]·" ~ power;
    }
    return "(" ~ text ~ ")";
}

SplineReport splineReport(Arena a, FunctionResult result, bool checked = false) {
    import std.array : join;
    import std.algorithm : min, max;
    import qsym.orbit : Reader;
    import qsym.collected : outcomeType;
    import qsym.types : TypeId;
    auto ty = outcomeType(result,checked);
    auto b = result.bindings;
    if (ty == TypeId.init || b.typePool.view(ty).kind != TypeKind.real_) return SplineReport.init;
    auto id = result.reduction.output.id;
    auto first = b.node(b.at(id));
    bool joined;
    if (!checked && first.op == BoundOp.distributionBind) {
        auto k = b.node(b.at(first.b));
        if (k.op == BoundOp.lambda) {
            auto body = b.node(b.at(k.a));
            joined = body.op == BoundOp.variable && body.data == 0;
        }
        if (joined) id = first.a;
    }
    auto marked = checked || joined;
    auto step = marked ? "qsym_marked_spline" : "qsym_spline";
    auto tactic = joined ? "qsym_affine_spline" : step;
    Interval[] boxes;
    string[] args, beforeDraw;
    bool composed;
    Rational mean;
    string steps = joined ? "\n  apply Distribution.Marks.projectReal" : "";
    while (true) {
        auto n = b.node(b.at(id));
        Interval x;
        if (n.op != BoundOp.distributionBind) break;
        auto k = b.node(b.at(n.b));
        if (k.op != BoundOp.lambda || boxes.length >= 32) return SplineReport.init;
        auto source = n.a;
        auto body = b.at(k.a);
        string[] images;
        // Compose only through invertible images of a real density.
        // Plain associativity would be unsound here: changing graph
        // coordinates can change the domain of a partial continuation.
        while (!interval(a,b,source,x)) {
            import qsym.binding : BoundTerm;
            auto src = b.node(b.at(source));
            if (marked || src.op != BoundOp.distributionBind) return SplineReport.init;
            auto h = b.node(b.at(src.b));
            if (h.op != BoundOp.lambda) return SplineReport.init;
            auto point = b.node(b.at(h.a));
            if (point.op != BoundOp.distributionDirac) return SplineReport.init;
            auto v = b.at(point.a);
            auto ctx = b.context(v);
            Reader.AffineForm!32 map;
            auto reader = Reader(a,b);
            if (ctx != b.context(body) ||
                !reader.affine(v.id,b.depth(ctx),map) || map.slope[0].zero)
                return SplineReport.init;
            images ~= "\n  qsym_affine_image (" ~ map.slope[0].toString ~ ")";
            BoundTerm[] values = [v];
            foreach (i; 1..b.depth(ctx)) values ~= b.variable(ctx,i);
            body = b.substitute(body,ctx,values);
            source = src.a;
        }
        string proof;
        foreach (i; 0..images.length)
            proof ~= images[i..$].join ~ "\n  qsym_regular_uniform" ~ x.arguments;
        beforeDraw ~= proof;
        composed |= images.length > 0;
        boxes ~= x;
        id = body.id;
    }
    if (!boxes.length || boxes.length == 1 && !checked) return SplineReport.init;

    // The variables are indexed from the innermost draw. Collect every
    // occurrence of a sample before transforming its interval. In particular
    // x+x-y uses two independent intervals and coefficients 2 and -1.
    const count = cast(uint)boxes.length;
    bool simple = count > 1 && returnsSum(a,b,id,count,marked);
    Reader.AffineForm!32 line;
    if (composed) tactic = "qsym_affine_spline";
    if (!simple) {
        if (count > line.slope.length) return SplineReport.init;
        auto reader = Reader(a,b);
        auto n = reader.node(id);
        if (marked) {
            if (n.op != BoundOp.distributionDirac) return SplineReport.init;
            n = reader.node(n.a);
        }
        if (n.op != BoundOp.distributionDirac || !reader.affine(n.a,count,line))
            return SplineReport.init;
        if (!checked) tactic = "qsym_affine_spline";
    }
    foreach (i, ref x; boxes) {
        steps ~= beforeDraw[i];
        if (simple) {
            if (composed) steps ~= "\n  qsym_spline_affine_draw" ~ x.arguments ~ " (1) (0)";
            else steps ~= "\n  " ~ step ~ "_draw" ~ x.arguments;
        } else {
            auto c = line.slope[count-i-1], d = i ? Rational(0) : line.offset;
            // Transport on the whole line requires a bijection. Even a
            // weight-zero region can contain an undefined continuation.
            if (c.zero) return SplineReport.init;
            steps ~= "\n  qsym_spline_affine_draw" ~ x.arguments ~
                     " (" ~ c.toString ~ ") (" ~ d.toString ~ ")";
            auto lo = c*x.lo+d, hi = c*x.hi+d;
            x = Interval(min(lo,hi),max(lo,hi));
        }
        args ~= "(" ~ x.lo.toString ~ "," ~ x.hi.toString ~ ")";
        mean = mean + (x.lo+x.hi)/Rational(2);
    }
    // The one-draw case is an affine image, with no convolution.
    // Use the same interval and change-of-variables witness as for sums.
    if (count == 1) {
        import qsym.uniformreport : uniformLaw;
        auto law = uniformLaw(boxes[0]);
        law.mean = law.score = null;
        return SplineReport(law, "qsym_uniform_eval\n  apply Distribution.MarkedBoundedEq.uniform" ~
            steps ~ "\n  qsym_spline_affine_done", "apply Distribution.Uniform.mass_one <;> norm_num",boxes[0]);
    }
    auto pdf = density(boxes);
    if (!pdf.length) return SplineReport.init;
    auto params = " [" ~ args[0..$-2].join(",") ~ "] " ~ args[$-2] ~ " " ~ args[$-1];
    auto law = Collected(pdf ~ "·λ[@axis@]","ℝ",
        "Distribution.Convolution.law (Distribution.Uniform.Spline.density" ~ params ~ ")",
        "1","fun x => (x : ℝ)",mean.toString,"0","1");
    law.density = pdf;
    auto done = composed ? "qsym_composed_spline_done" : simple ? step ~ "_done" : "qsym_spline_affine_done";
    return SplineReport(law,tactic ~ params ~ steps ~ "\n  " ~ done);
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
    auto affine = sum("x+x-y+z+1/2");
    assert(affine.law.mean == "3/2" && affine.tactic.length);
    assert(affine.law.density == sum("2*x+z-y+1/2").law.density);

    FunctionSyntax syntax;
    // A draw may be mapped several times before its value is passed on.
    // Each intermediate map must be invertible in the newest coordinate.
    SplineReport composed(string output) {
        auto inner = draw("y","1","δ(" ~ output ~ ")");
        auto middle = "bindD(" ~ inner ~ ",λ(t:ℝ).δ(t))";
        auto body = "bindD(" ~ middle ~ ",λ(d:ℝ)." ~ draw("z","1","δ(d+z)") ~ ")";
        return splineReport(a,syntax.run(a,draw("x","1",body)));
    }
    assert(composed("x+y").law.density == r.law.density);
    assert(composed("x-2*y").law.density == sum("x-2*y+z").law.density);
    assert(!composed("x").tactic.length);
    assert(!composed("x*y").tactic.length);
    assert(!composed("x+y*y").tactic.length);
    auto reflected = syntax.run(a,draw("x","1","δ(δ(2-3*x))"));
    auto single = splineReport(a,reflected,true);
    assert(single.box.lo == Rational(-1) && single.box.hi == Rational(2));
    assert(single.law.density == "([-1≤@axis@∧@axis@≤2]·(1/3))");
    assert(!splineReport(a,reflected).tactic.length);
    auto nonlinear = syntax.run(a,draw("x","1","δ(δ(x*x))"));
    assert(!splineReport(a,nonlinear,true).tactic.length);
    auto marked = syntax.run(a,draw("x","1",draw("y","1",draw("z","1","δ(δ(x+y+z))"))));
    assert(!splineReport(a,marked).tactic.length);
    assert(splineReport(a,marked,true).law.density == r.law.density);
    auto pair = syntax.run(a,draw("x","1",draw("y","1","δ(δ(x+x-y))")));
    auto image = splineReport(a,pair,true);
    assert(image.law.mean == "1/2");
    assert(image.law.density == "([-1≤@axis@∧@axis@≤2]·(1/2·(@axis@+1))+" ~
        "[0≤@axis@∧@axis@≤2]·(-1/2·@axis@)+[1≤@axis@∧@axis@≤2]·(-1/2·(@axis@-1)))");
    assert(!splineReport(a,pair).tactic.length);
    auto project = syntax.run(a,"bindD(" ~ draw("x","1",draw("y","1","δ(δ(x+x-y))")) ~
        ",λ(d:Distribution(ℝ)).d)");
    assert(splineReport(a,project).law.display == image.law.display);
}
