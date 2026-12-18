module qsym.finiteimages;

import qsym.binding : BoundOp;
import qsym.collected : Collected, outcomeType;
import qsym.functional : FunctionResult;
import qsym.intervalsweep : IntervalSweep;
import qsym.ir : Arena, Number, Rational, Sort;
import qsym.orbit : Reader;
import qsym.randomwalkchecked : Walk;
import qsym.report : Report;
import qsym.uniformreport : interval, Interval;
import std.algorithm : min, max;
import std.conv : text;
import std.string : replace;

@safe:

/// A discrete choice may depend on an earlier continuous draw. Keep the
/// integration order, then show each branch is integrable against every
/// bounded test before collecting its image. No partial continuation is
/// evaluated after this terminal observation.
package Report finiteImages(Arena a, FunctionResult result, bool checked, bool normalize) {
    auto b = result.bindings;
    if (b is null || !b.integrateContinuous() ||
        outcomeType(result,checked) != b.scalarType(Sort.real_)) return Report.init;
    if (checked && normalize) return Report.init;
    auto read = Reader(a,b), w = Walk(a,b);
    auto root = result.reduction.output.id;
    Rational shift, gain = Rational(1);
    uint input, body;
    auto bind = w.node(root);
    bool post = checked ? w.checkedBind(root,input,body) :
        bind.op == BoundOp.distributionBind && w.node(bind.a).op == BoundOp.distributionBind;
    if (post) {
        if (!checked) {
            input = bind.a;
            body = w.inside(bind.b,BoundOp.lambda);
        }
        auto y = checked ? w.success(body) : w.inside(body,BoundOp.distributionDirac);
        if (y == w.absent || !read.linear(y,shift,gain)) return Report.init;
        root = input;
    }
    auto n = w.node(root);
    Interval box;
    if (n.op != BoundOp.distributionBind || !interval(a,b,n.a,box)) return Report.init;
    auto k = w.inside(n.b,BoundOp.lambda);
    if (w.node(k).op != BoundOp.distributionAdd) return Report.init;

    enum sweepNS = "Distribution.IntervalSweep.";
    enum images = "Distribution.Uniform.Images.";
    IntervalSweep sweep;
    Rational mass;
    uint budget = 64;
    bool visit(uint id, Rational weight, out string law, out string proof) {
        if (!budget || weight.words > 64) return false;
        --budget;
        auto term = w.node(id);
        if (term.op == BoundOp.distributionAdd) {
            string left,right,l,r;
            if (!visit(term.a,weight,left,l) || !visit(term.b,weight,right,r)) return false;
            law = text("(",sweepNS,"add ",left," ",right,")");
            proof = "apply " ~ images ~ "add\n  · " ~ l.replace("\n","\n  ") ~ "\n  · " ~ r.replace("\n","\n  ");
            return true;
        }
        if (term.op == BoundOp.distributionScale) {
            auto value = w.node(term.a);
            Number q;
            if (value.op != BoundOp.scalar || !b.literalNumber(a.at(value.data),q) ||
                !q.im.zero || q.words > 64 || q.re < Rational(0)) return false;
            string child,step;
            if (!visit(term.b,weight*q.re,child,step)) return false;
            law = text("(",sweepNS,"scale (",q.re,") ",child,")");
            proof = text("apply ",images,"scale (",q.re,")\n  ",step);
            return true;
        }
        auto x = checked ? w.success(id) : w.inside(id,BoundOp.distributionDirac);
        Rational c,d;
        if (x == w.absent || !read.linear(x,d,c) || c.zero || gain.zero) return false;
        c = c*gain;
        d = d*gain + shift;
        auto u = c*box.lo+d, v = c*box.hi+d;
        auto range = Interval(min(u,v), max(u,v));
        sweep.add(range.lo,range.hi,weight/range.width);
        mass = mass + weight;
        law = text("(",sweepNS,"box",range.arguments," (by norm_num))");
        proof = text("apply ",images,"linear",box.arguments," (",c,") (",d,")",
            " (by norm_num) (by norm_num) (by norm_num [min_def]) (by norm_num [max_def])\n  ",
            "qsym_affine_choice_point");
        return true;
    }
    string law,steps;
    if (!visit(k,Rational(1),law,steps) || mass.words > 128 || mass <= Rational(0)) return Report.init;
    if (normalize) sweep.scale(mass.inverse);
    auto pdf = sweep.density("@axis@");
    if (!pdf.length) return Report.init;
    auto literal = "Distribution.Convolution.law " ~ sweep.literal();
    auto collected = Collected(pdf ~ "·λ[@axis@]","ℝ",literal,mass.toString,null,null,"0",mass.toString);
    collected.density = pdf;
    auto proof = "qsym_uniform_eval\n  ";
    if (checked) {
        proof ~= "refine " ~ sweepNS ~ "marked " ~ law ~ " ?_ ?_\n  · " ~
            sweep.proof().replace("\n","\n  ") ~ "\n  ";
    } else {
        proof ~= "refine " ~ sweepNS ~ (normalize ? "normalized" : "report") ~ " (" ~ sweepNS ~
            "of_eq ?_ " ~ law ~ ")" ~ (normalize ? " (by norm_num)" : "") ~ " ?_\n  ";
    }
    if (post) {
        if (checked) proof ~= "rw [Distribution.bindValue_assoc]\n  ";
        else proof ~= "apply " ~ images ~ "compose\n  · qsym_affine_choice_total\n  ";
        proof ~= "simp only [Distribution.bind_addValue, Distribution.bind_scaleValue]\n  ";
    }
    proof ~= "apply " ~ images ~ (checked ? "report" : "plain") ~ box.arguments ~
        "\n  · qsym_uniform_weight" ~ box.arguments ~
        "\n  try simp only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_one, Rat.cast_zero]\n  " ~ steps;
    if (!checked) proof ~= "\n  " ~ sweep.proof();
    return Report(collected,checked ? "MarkedBoundedEq" : normalize ? "BoundedNormalized" : "BoundedEq",proof,null,true);
}

@system unittest {
    import qsym.ir : Session;
    import qsym.functional : FunctionSyntax;
    auto session = Session.open(), a = session.arena;
    Report law(string x, string y, bool normalize = true) {
        FunctionSyntax syntax;
        auto expr = syntax.run(a,"bindD(weightD(λ(t:ℝ).[0≤t∧t≤1]*(1:ℝ),lebesgueD())," ~
            "λ(z:ℝ).addD(scaleD(1/4,δ(" ~ x ~ ")),scaleD(1/4,δ(" ~ y ~ "))))");
        return finiteImages(a,expr,false,normalize);
    }
    auto same = law("z","1-z");
    assert(same.measure("x") == "[0≤x∧x≤1]·λ[x]",same.measure("x"));
    auto raw = law("z","z+1",false);
    assert(raw.measure("x") == "1/4·([0≤x∧x≤2]+[x=1])·λ[x]",raw.measure("x"));
    assert(raw.law.mass == "1/2");
    assert(!law("z","z*z").available);
    assert(!law("z","(1:ℝ)").available);
    assert(!law("z","1/z").available);
}
