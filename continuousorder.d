module qsym.continuousorder;

import qsym.binding : BoundOp, Bindings;
import qsym.collected : Collected, outcomeType;
import qsym.functional : FunctionResult;
import qsym.gaussianreport : Gaussian, density, orderSelector;
import qsym.ir : Arena, Rational, Sort;
import qsym.mixedreport : GaussianPlan, affineBranch;
import qsym.orbit : Reader;
import qsym.report : Report;
import qsym.uniformreport : Interval, interval;
import std.string : replace;

@safe:

private enum x = "@axis@";
private enum ns = "Distribution.Selector.";

// Each marginal carries the proof of its own bounded observation.
// In particular an expression computing a normal does not have to be
// a primitive draw. The second computation must be valid at every
// value of the first and use the same law for each such value.
private struct Marginal {
    bool bounded;
    Interval box;
    Gaussian bell;
    string proof;

    bool read(Reader reader, FunctionResult result, uint id) {
        if (interval(reader.a,reader.b,id,box)) {
            bounded = true;
            proof = "apply " ~ ns ~ "weighted (Distribution.Uniform.pdf" ~ box.arguments ~ ")\n" ~
                "qsym_uniform_weight" ~ box.arguments;
            return true;
        }
        GaussianPlan plan;
        if (!affineBranch(reader.a,result,id,false,plan) || plan.singleton ||
            !plan.sampled || plan.image.variance <= Rational(0)) return false;
        bell = plan.image;
        proof = "apply Distribution.Gaussian.Affine.scalar (m := " ~ bell.mean.toString ~
            ") (v := " ~ bell.variance.toString ~ ") (by norm_num)\n" ~ plan.proof;
        return true;
    }

    string args() {
        return bounded ? box.arguments :
            " (" ~ bell.mean.toString ~ ") (" ~ bell.variance.toString ~ ")";
    }
    string profile() { return "(" ~ ns ~ (bounded ? "box" : "bell") ~ args ~ ")"; }
    string valid() { return "(" ~ ns ~ (bounded ? "boxValid" : "bellValid") ~ args ~ " (by norm_num))"; }
}

// Clip a uniform density against the other factor's CDF. On the overlap
// the CDF is affine. Outside it the CDF is either zero or one.
private string line(Interval b, bool upper, Rational height) {
    auto slope = height/b.width;
    auto offset = (upper ? -b.lo : b.hi)*slope;
    string term = (upper ? "" : "-") ~ x;
    if (!slope.one) term ~= "·(" ~ slope.toString ~ ")";
    if (!offset.zero) term ~= (offset < Rational(0) ? "" : "+") ~ offset.toString;
    return slope.one && offset.zero ? term : "(" ~ term ~ ")";
}

private string support(Interval u) {
    return "[" ~ u.lo.toString ~ "≤" ~ x ~ "∧" ~ x ~ "≤" ~ u.hi.toString ~ "]";
}

private string boxes(Interval u, Interval v, bool upper) {
    import std.algorithm : min, max;
    auto h = u.width.inverse;
    if (upper) u.lo = max(u.lo,v.lo);
    else u.hi = min(u.hi,v.hi);
    if (u.lo >= u.hi) return null;
    if (upper ? v.hi <= u.lo : u.hi <= v.lo)
        return support(u) ~ (h.one ? "" : "·(" ~ h.toString ~ ")");
    auto ramp = line(v,upper,h);
    if (upper ? u.hi <= v.hi : v.lo <= u.lo)
        return "[" ~ x ~ "≤" ~ u.hi.toString ~ "∧" ~ u.lo.toString ~ "≤" ~ x ~ "]·" ~ ramp;
    auto t = (upper ? v.hi : v.lo).toString;
    auto slope = upper ? x ~ "≤" ~ t : t ~ "≤" ~ x;
    auto flat = upper ? t ~ "<" ~ x : x ~ "<" ~ t;
    return support(u) ~ "·([" ~ slope ~ "]·" ~ ramp ~ "+[" ~ flat ~ "]" ~
        (h.one ? "" : "·(" ~ h.toString ~ ")") ~ ")";
}

private string normalChance(Gaussian g, bool upper) {
    auto w = Rational(2)*g.variance;
    string z = x;
    if (!g.mean.zero) z = "(" ~ z ~ (g.mean < Rational(0) ? "+" : "") ~ (-g.mean).toString ~ ")";
    if (!w.one) z ~= "·(" ~ w.inverse.toString ~ ")·sqrt(" ~ w.toString ~ ")";
    return "(" ~ (upper ? "" : "-") ~ "1/2·erf(" ~ z ~ ")+1/2)";
}

private string component(Marginal u, Marginal v, bool upper) {
    if (u.bounded && v.bounded) return boxes(u.box,v.box,upper);
    if (u.bounded) {
        auto height = u.box.width.inverse;
        return support(u.box) ~ (height.one ? "" : "·(" ~ height.toString ~ ")") ~
            "·" ~ normalChance(v.bell,upper);
    }
    auto p = density(u.bell.mean,u.bell.variance);
    if (!v.bounded) return normalChance(v.bell,upper) ~ "·" ~ p;
    auto lo = v.box.lo.toString, hi = v.box.hi.toString;
    auto guard = upper ? lo ~ "≤" ~ x : x ~ "≤" ~ hi;
    auto inside = upper ? x ~ "≤" ~ hi : lo ~ "≤" ~ x;
    auto outside = upper ? hi ~ "<" ~ x : x ~ "<" ~ lo;
    auto chance = "([" ~ inside ~ "]·" ~ line(v.box,upper,Rational(1)) ~ "+[" ~ outside ~ "])";
    return "[" ~ guard ~ "]·(" ~ chance ~ "·" ~ p[1..$-1] ~ ")";
}

package Report continuousOrder(Arena a, FunctionResult result) {
    auto b = result.bindings;
    if (b is null || result.scalarOnly || result.lowered || result.exhausted ||
        !b.integrateContinuous() || outcomeType(result,false) != b.scalarType(Sort.real_))
        return Report.init;
    auto d = result.reduction.output;
    if (b.context(d) != b.empty()) return Report.init;
    auto reader = Reader(a,b);
    auto root = reader.node(d.id);
    if (root.op != BoundOp.distributionBind || reader.node(root.b).op != BoundOp.lambda)
        return Report.init;
    foreach (packed; [false,true]) {
        auto first = packed ? reader.node(root.a) : root;
        if (first.op != BoundOp.distributionBind || reader.node(first.b).op != BoundOp.lambda)
            continue;
        auto second = reader.node(reader.node(first.b).a);
        if (second.op != BoundOp.distributionBind || reader.node(second.b).op != BoundOp.lambda)
            continue;
        bool upper;
        if (!orderSelector(reader,reader.node(second.b).a,
            packed ? reader.node(root.b).a : uint.max,upper)) continue;
        Marginal p,q;
        if (!p.read(reader,result,first.a) || !q.read(reader,result,second.a)) continue;
        auto left = component(p,q,upper), right = component(q,p,upper);
        if (!p.bounded && q.bounded || p.bounded && q.bounded &&
            (upper ? p.box.hi < q.box.hi : p.box.lo > q.box.lo)) {
            import std.algorithm : swap;
            swap(left,right);
        }
        auto pdf = "(" ~ left ~ (left.length && right.length ? "+" : "") ~ right ~ ")";
        auto args = (upper ? "true " : "false ") ~ p.profile ~ " " ~ q.profile;
        auto law = Collected(pdf ~ "·λ[@axis@]","ℝ",
            "Distribution.Convolution.law (" ~ ns ~ "density " ~ args ~ ")","1",null,null,"0","1");
        law.density = pdf;
        auto tactic = "qsym_uniform_eval\n  apply " ~ ns ~ "observe " ~ args ~ " " ~
            p.valid ~ " " ~ q.valid ~ "\n  apply " ~ ns ~ (packed ? "packed " : "direct ") ~ args ~ " " ~ q.valid ~
            "\n  · " ~ p.proof.replace("\n","\n    ") ~ "\n  · intro _\n    " ~
            q.proof.replace("\n","\n    ") ~ "\n  qsym_selector_point";
        return Report(law,"BoundedNormalized",tactic,null,true);
    }
    return Report.init;
}

unittest {
    import qsym.functional : FunctionSyntax;
    import qsym.ir : Session;
    auto session = Session.open(), a = session.arena;
    auto selection(string left, string right, string body) {
        FunctionSyntax syntax;
        string law(string p) { return "weightD(λ(t:ℝ)." ~ p ~ ",lebesgueD())"; }
        return continuousOrder(a,syntax.run(a,"bindD(" ~ law(left) ~
            ",λ(x:ℝ).bindD(" ~ law(right) ~ ",λ(y:ℝ)." ~ body ~ "))"));
    }
    enum unit = "[0≤t∧t≤1]";
    enum distant = "[2≤t∧t≤4]*(1/2:ℝ)";
    enum high = "if x<y then δ(y) else δ(x)";
    enum low = "if y≤x then δ(y) else δ(x)";
    auto lower = selection(unit,distant,low);
    auto upper = selection(distant,unit,high);
    assert(lower.law.density == "([0≤@axis@∧@axis@≤1])",lower.law.density);
    assert(upper.law.density == "([2≤@axis@∧@axis@≤4]·(1/2))",upper.law.density);
    assert(!selection(unit,"exp(-(t-x)^2/2)/sqrt(2*π)",high).law.literal.length);
    assert(!selection(unit,distant,"if x<y then δ(y) else δ(x+1)").law.literal.length);
    assert(!selection(unit,"[0≤t∧t≤x]",low).law.literal.length);
}

/// The selector reads the running state and a fresh draw. The ordered
/// path decomposition already checks the clock and the recursive call.
/// This rule additionally checks the seed and the singleton exit.
package Report countedOrder(Arena a, ref FunctionResult result, bool normalize) {
    import qsym.gaussianreport : selects;
    import qsym.orderedpath : CountedPath;
    import qsym.randomwalkchecked : Walk;
    import qsym.ir : Term;
    auto b = result.bindings;
    if (b is null || result.scalarOnly || result.lowered || result.exhausted ||
        !b.integrateContinuous() || outcomeType(result,false) != b.scalarType(Sort.real_))
        return Report.init;
    // Small counters may have been expanded to nested binds already.
    // Recover the same ranked path, including its proof, before matching
    // rows. Commit to this reduction only for a complete observation.
    auto trace = result.reduction;
    auto start = b.node(trace.output);
    if (start.op == BoundOp.distributionBind) {
        auto first = b.node(b.at(start.a));
        auto rest = b.node(b.at(start.b));
        if (first.op == BoundOp.distributionWeight && rest.op == BoundOp.lambda &&
            b.node(b.at(rest.a)).op == BoundOp.distributionBind)
            return expandedOrder(a,b,start.a,rest.a,normalize);
        if (first.op == BoundOp.distributionBind) {
            if (!normalize) return Report.init;
            if (!b.compactFiniteRows(trace,0,true)) return Report.init;
            trace = b.eliminatePaths(trace);
        }
    }
    auto d = trace.output;
    CountedPath path;
    if (b.context(d) != b.empty()) return Report.init;
    auto root = b.node(d);
    auto random = root.op == BoundOp.distributionBind;
    if (!random && !normalize) return Report.init;
    auto product = d.id;
    if (random) {
        auto kernel = b.node(b.at(root.b));
        if (kernel.op != BoundOp.lambda) return Report.init;
        product = kernel.a;
    }
    if (!path.readPath(a,b,product) ||
        !path.direct || path.count == Term.init || !a.isNumber(path.count)) return Report.init;
    auto count = a.number(path.count).re;
    if (count <= Rational(0)) return Report.init;
    auto w = Walk(a,b);
    if (!w.parameter(w.inside(path.stop,BoundOp.distributionDirac),0)) return Report.init;
    auto step = w.node(path.transition);
    if (step.op != BoundOp.distributionBind || w.node(step.b).op != BoundOp.lambda)
        return Report.init;
    int index(uint i) {
        return w.variable(i,0) ? 0 : w.parameter(i,1) ? 1 : -1;
    }
    auto r = Reader(a,b);
    bool upper;
    if (!selects(r,w.node(step.b).a,&index,upper)) return Report.init;
    // A random seed contributes one more draw only if the step is
    // independent of both the seed and state and uses the same law.
    Rational seed;
    Interval box;
    if (random) {
        if (!w.variable(path.initial,0)) return Report.init;
        import qsym.gaussianreport : weight;
        Gaussian p,q;
        if (weight(a,b,w.node(root.a),p) && weight(a,b,w.node(step.a),q) && p == q) {
            result.reduction = trace;
            return normalFold(p,upper,count,normalize);
        }
        Interval other;
        if (!interval(a,b,root.a,box) || !interval(a,b,step.a,other) ||
            box.lo != other.lo || box.hi != other.hi) return Report.init;
        count = count + Rational(1);
    } else if (!interval(a,b,step.a,box) || !r.constant(path.initial,seed) ||
        (upper ? seed > box.lo : seed < box.hi)) return Report.init;

    result.reduction = trace;
    return boxFold(box,upper,count,normalize,random,seed);
}

// A short fold may already have become a sequence of binds. Read the
// same invariant at each continuation, without guessing the old clock
// or requiring a particular source construct.
private Report expandedOrder(Arena a, Bindings b, uint seed, uint rest, bool normalize) {
    import qsym.gaussianreport : selects, weight;
    auto r = Reader(a,b);
    Gaussian bell;
    Interval box;
    bool uniform = interval(a,b,seed,box);
    if (!uniform && !weight(a,b,r.node(seed),bell)) return Report.init;
    int index(uint id) {
        return r.local(id) ? 0 : r.local(id,1) ? 1 : -1;
    }
    bool upper;
    uint count;
    auto row = r.node(rest);
    while (row.op == BoundOp.distributionBind) {
        auto step = r.node(row.a);
        if (step.op != BoundOp.distributionBind || r.node(step.b).op != BoundOp.lambda ||
            r.node(row.b).op != BoundOp.lambda || count >= 32) return Report.init;
        bool top;
        if (!selects(r,r.node(step.b).a,&index,top) || (count && top != upper)) return Report.init;
        if (uniform) {
            Interval term;
            if (!interval(a,b,step.a,term) || term.hi != box.hi || term.lo != box.lo)
                return Report.init;
        } else {
            Gaussian g;
            if (!weight(a,b,r.node(step.a),g) || g != bell) return Report.init;
        }
        upper = top;
        count++;
        row = r.node(r.node(row.b).a);
    }
    if (!count || row.op != BoundOp.distributionDirac || !r.local(row.a)) return Report.init;
    return uniform ? boxFold(box,upper,Rational(count+1),normalize,true,Rational(0)) :
        normalFold(bell,upper,Rational(count),normalize);
}

private Report boxFold(Interval box, bool upper, Rational count, bool normalize, bool random, Rational seed) {
    auto n = count - Rational(1);
    auto scale = count / box.width;
    auto gap = box.width / (count + Rational(1));
    auto mean = upper ? box.hi - gap : box.lo + gap;
    auto cdf = line(box,upper,Rational(1));
    if (!n.one && cdf[0] == '-') cdf = "(" ~ cdf ~ ")";
    string body = n.zero ? scale.toString :
        (scale.one ? "" : scale.toString ~ "·") ~ cdf ~ (n.one ? "" : "^" ~ n.toString);
    auto pdf = "(" ~ support(box) ~ "·(" ~ body ~ "))";
    auto shape = (upper ? "true" : "false") ~ box.arguments;
    auto folded = random ? "OrderFold.pdf " ~ (upper ? "true" : "false") ~
        " (Distribution.Selector.box" ~ box.arguments ~ ")" : "Uniform.Order.density " ~ shape;
    auto literal = "Distribution.Convolution.law (Distribution." ~ folded ~ " " ~ n.toString ~ ")";
    auto law = Collected(pdf ~ "·λ[@axis@]","ℝ",literal,"1","fun x => (x : ℝ)",mean.toString,"0","1");
    law.density = pdf;
    auto proof = random ? "qsym_box_fold " ~ shape ~ " " ~ (n-Rational(1)).toString :
        "qsym_uniform_order " ~ shape ~ " (" ~ seed.toString ~ ") " ~ n.toString;
    return Report(law,normalize ? "BoundedNormalized" : "BoundedEq",proof,proof,true);
}

// For k fresh draws after the seed, the density is (k+1) p F^k
// (using the survival function for minima). Only the moment needs
// a further integration, and its availability never limits the law.
private Report normalFold(Gaussian p, bool upper, Rational k, bool normalize) {
    import std.conv : text;
    auto dir = upper ? "true" : "false";
    auto params = text(" (",p.mean,") (",p.variance,")");
    auto args = dir ~ params ~ " " ~ (k-Rational(1)).toString;
    auto cdf = normalChance(p,upper);
    auto power = cdf ~ (k.one ? "" : "^" ~ k.toString);
    auto pdf = density(p.mean,p.variance,x,(k+Rational(1)).toString,power);
    auto literal = text("Distribution.Convolution.law (Distribution.OrderFold.pdf ",dir,
        " (Distribution.Selector.bell",params,") ",k,")");
    auto law = Collected(pdf ~ "·λ[@axis@]","ℝ",literal,"1",null,null,"0","1");
    law.density = pdf;
    auto proof = "qsym_bell_fold " ~ args;
    auto report = Report(law,normalize ? "BoundedNormalized" : "BoundedEq",proof,null,true);
    if (k.one || k == Rational(2)) {
        auto sign = upper ? "+" : "-";
        auto offset = p.mean.zero ? (upper ? "" : "-") : p.mean.toString ~ sign;
        report.law.score = "fun x => (x : ℝ)";
        report.law.mean = offset ~ (k.one ? "" : "3/2·") ~ "sqrt(" ~
            (p.variance.one ? "" : p.variance.toString ~ "·") ~ "π⁻¹)";
        report.leanMean = text("(",p.mean,")",sign,k.one ? "" : "(3/2)*",
            "Real.sqrt ((",p.variance,") / Real.pi)");
        report.meanTactic = proof;
    }
    return report;
}
