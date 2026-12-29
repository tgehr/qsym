module qsym.variancescale;

import qsym.binding : BoundOp;
import qsym.collected : Collected, outcomeType;
import qsym.conditionalvariance : VarianceKernel;
import qsym.functional : FunctionResult;
import qsym.gaussianreport : Gaussian, weight;
import qsym.ir : Arena, Rational;
import qsym.normalreport : Amount;
import qsym.openvalue : OpenEvaluation, OpenValue, gaussianWeight;
import qsym.orbit : Reader;
import qsym.randomwalkchecked : Walk;
import qsym.realterm : Closed, RealTerms;
import qsym.report : Report, ObservedTerms;
import qsym.types : TypeId, TypeKind;
import std.conv : text;

@safe:

private alias Q = Rational;
private enum vs = "Distribution.Gaussian.VarianceScale.";

/// A Gaussian prior and a checked Gaussian draw. The variance vanishes
/// at the prior mean, hence half the mass is a failure. The return may
/// apply any nonsingular affine map to the second draw.
private struct Scale {
    VarianceKernel row;
    alias row this;
    Gaussian prior;
    uint priorWeight, output;
    Q gain, center;

    bool read(uint id) {
        auto first = node(id);
        if (first.op != BoundOp.distributionBind || !weight(a,b,node(first.a),prior) ||
            prior.variance <= Q(0)) return false;
        priorWeight = density(first.a);
        uint draw, next;
        if (!checkedBind(lambda(first.b),draw,next) || !track(draw,1) ||
            !location.fixed() || slope.zero || !(offset + slope*prior.mean).zero) return false;
        output = success(next);
        Reader.Affine f;
        if (output == absent || !Reader(a,b).affine(output,3,f) ||
            !f.slope[1].zero || !f.slope[2].zero || f.slope[0].zero) return false;
        gain = f.slope[0];
        center = f.offset + gain*location.offset;
        foreach (v; [prior.mean,prior.variance,slope,location.offset,gain,center])
            if (v.words > 64) return false;
        return true;
    }

    // Work at the original binder depths. The intermediate distribution
    // variable is a marker, so it cannot be read as a real coordinate.
    string evaluation(string args) {
        auto first = gaussianWeight(a,b,priorWeight,0,prior.mean,prior.variance);
        auto variance = text("(",q(slope)," * (x - ",q(prior.mean),"))");
        auto mu = q(location.offset);
        auto second = drawProof(variance,mu,["x"],"Distribution.Gaussian.ExponentialVariance.choose");
        if (!first.length || !second.length) return null;
        auto e = OpenEvaluation(a,b,new RealTerms,null);
        e.variables = [e.realVariable("x"),OpenValue.init,e.realVariable("y")];
        auto point = at(e,output,text(q(gain)," * (y - ",mu,") + ",q(center)));
        if (!point.length) return null;
        return text("(",vs,"read ",args,"\n      ",first,"\n      (fun x => ",second,
            ")\n      (fun x => ",vs,"failed)\n      (fun x y => ",vs,
            "success y (Known.dirac (Known.dirac ",point,"))))");
    }

    // v = gain² |slope|. With z the translated threshold and
    // d = priorVariance * v² / 2, the argument is z⁴/(64d) and
    // the coefficient of z G is 1/(16 d^(1/4) π^(3/2)).
    string display(string axis) {
        auto v = gain*gain*(slope < Q(0) ? -slope : slope);
        auto d = prior.variance*v*v/Q(2);
        auto z = center.zero ? axis : text("(",axis,center < Q(0) ? "+" : "-",
                                         center < Q(0) ? -center : center,")");
        auto root = Amount.radical(d);
        auto coefficient = root.rational ? Amount.radical(root.value).times(Q(16)).display :
            text("16·(",d,")^(1/4)");
        auto divisor = Q(64)*d;
        auto arg = z ~ "^4";
        if (!divisor.one)
            arg ~= divisor.integral ? "/" ~ divisor.toString : "/(" ~ divisor.toString ~ ")";
        return text("1/4+",z,"·meijerG([3/4],[],[0,1/4,1/2],[-1/4],",arg,")/(",
                    coefficient == "1" ? "" : coefficient ~ "·","π^(3/2))");
    }
}

package Report varianceScale(Arena a, FunctionResult result, string axis) {
    auto b = result.bindings;
    if (b is null || !b.integrateContinuous() || result.exhausted || result.scalarOnly ||
        result.lowered) return Report.init;
    auto ty = outcomeType(result,true);
    if (ty == TypeId.init || b.typePool.view(ty).kind != TypeKind.real_) return Report.init;
    auto p = Scale(VarianceKernel(Walk(a,b)));
    if (!p.read(result.reduction.output.id)) return Report.init;
    auto m = p.q(p.prior.mean), w = p.q(p.prior.variance), s = p.q(p.slope);
    auto mu = p.q(p.location.offset), k = p.q(p.gain), c = p.q(p.center);
    auto hw = Closed.positive(w), hs = Closed.differ(s,"0"), hk = Closed.differ(k,"0");
    if (!hw.length || !hs.length || !hk.length) return Report.init;
    auto args = text(m," ",w," ",s," ",mu," ",k," ",c);
    auto proof = p.evaluation(args);
    if (!proof.length) return Report.init;
    auto all = text(args," ",hw," ",hs," ",hk);
    auto report = Report(Collected(null,"ℝ",null,"1",null,null,"1/2","1/2"),
                         "CDF",null,null,true);
    auto terms = report.terms = new ObservedTerms;
    terms.value = text("(",vs,"model ",args,")");
    terms.evaluation = proof;
    terms.lawClaim = "Distribution.FailureShare @d@ (Distribution.bindValue @d@ (some some)) (1/2) ∧ Distribution.massValue @d@ = some 1";
    terms.law = text("(And.intro (",vs,"failure ",all,") (",vs,"mass ",all,"))");
    report.lowerRay.display = p.display(axis);
    report.lowerRay.lean = text("(fun t : ℝ => ",vs,"closed ",w," (",k,"^2 * |",s,"|) (t - ",c,"))");
    report.lowerRay.proof = text("(",vs,"cumulative ",all," t)");
    return report;
}
