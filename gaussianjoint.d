module qsym.gaussianjoint;

import qsym.binding : BoundOp;
import qsym.collected : Collected, outcomeType;
import qsym.conditionalvariance : VarianceKernel;
import qsym.functional : FunctionResult;
import qsym.gaussianreport : Gaussian, weight;
import qsym.ir : Arena, Builtin, Rational, Session, Sort, Term;
import qsym.openvalue : gaussianWeight;
import qsym.randomwalkchecked : Walk;
import qsym.realterm : Closed;
import qsym.report : Report, ObservedTerms;
import qsym.simplify : simplify;
import qsym.spec : Parameter;
import qsym.text : Syntax;
import qsym.types : TypeId, TypeKind;
import std.array : join, split;
import std.conv : text;

@safe:

private alias Q = Rational;
private enum joint = "Distribution.Gaussian.JointTriple.";

/// Keep both Gaussian inputs when a checked draw depends on them.
/// Unlike a marginalization, observing the input controlling the
/// variance leaves the regular conditional density in the answer.
private struct Joint {
    VarianceKernel row;
    alias row this;
    Gaussian left, right;
    uint first, second;

    bool read(uint id) {
        auto l = node(id);
        if (l.op != BoundOp.distributionBind || !weight(a,b,node(l.a),left) ||
            left.variance <= Q(0)) return false;
        auto r = node(lambda(l.b));
        if (r.op != BoundOp.distributionBind || !weight(a,b,node(r.a),right) ||
            right.variance <= Q(0)) return false;
        first = density(l.a);
        second = density(r.a);
        uint draw, next;
        if (!checkedBind(lambda(r.b),draw,next) || !track(draw,2,1)) return false;
        auto point = node(success(next));
        // The immediately enclosing bind at index 1 carries a marker.
        foreach (i; [3u,2u,0u]) {
            if (point.op != BoundOp.vectorCons || !variable(point.a,i)) return false;
            point = node(point.b);
        }
        return point.op == BoundOp.vectorNil;
    }

    string proof(string args) {
        auto hp = gaussianWeight(a,b,first,0,left.mean,left.variance);
        auto hq = gaussianWeight(a,b,second,1,right.mean,right.variance);
        auto mu = text("(",q(location.slope[1])," * x + ",q(location.slope[0])," * y + ",q(location.offset),")");
        auto v = text("(",q(slope)," * y + ",q(offset),")");
        auto hk = drawProof(v,mu,["x","y"],"Distribution.Gaussian.ExponentialVariance.choose");
        if (!hp.length || !hq.length || !hk.length) return null;
        return text("(",joint,"read ",args,"\n      ",hp,"\n      (fun x => ",hq,
            ")\n      (fun x y => ",hk,")\n      (fun x y => ",joint,"failed)",
            "\n      (fun x y z => ",joint,"success z (Known.dirac (Known.dirac ",
            "(Known.cons rfl (Known.cons rfl (Known.cons rfl Known.nil)))))))");
    }

    bool display(ref Collected law, string[] names, bool normalize) {
        auto session = Session.open();
        auto s = session.arena;
        auto x = s.variable(Sort.real_,0), y = s.variable(Sort.real_,1), z = s.variable(Sort.real_,2);
        auto zero = s.real_(0), one = s.real_(1), two = s.real_(2);
        auto pi = s.call(Builtin.pi,[]);
        Term pdf(Term x, Term m, Term v) {
            auto d = s.mul(two,v);
            auto e = s.neg(s.div(s.pow(s.sub(x,m),2),d));
            return s.div(s.call(Builtin.expR,[e]),s.call(Builtin.sqrtR,[s.mul(pi,d)]));
        }
        Term mu(Term x, Term y) {
            return s.add(s.add(s.mul(s.real_(location.slope[1]),x),
                s.mul(s.real_(location.slope[0]),y)),s.real_(location.offset));
        }
        Parameter[] params;
        string[] measures;
        foreach (name; names) {
            params ~= Parameter(name,Sort.real_);
            measures ~= "λ[" ~ name ~ "]";
        }
        string render(Term t) {
            auto r = simplify(s,t);
            return r.exhausted ? null : Syntax(params).format(s,r.output);
        }
        auto m = s.real_(left.mean), u = s.real_(left.variance);
        auto n = s.real_(right.mean), v = s.real_(right.variance);
        auto width = s.add(s.mul(s.real_(slope),y),s.real_(offset));
        auto prior = s.mul(pdf(x,m,u),pdf(y,n,v));
        auto regular = render(s.mask(s.lt(zero,width),s.mul(prior,pdf(z,mu(x,y),width))));
        if (!regular.length) return false;
        law.display = "(" ~ regular ~ ")·" ~ measures.join("·");

        // The two tails have opposite corrections to the first moment.
        auto cut = s.real_(-offset/slope);
        auto d = slope > Q(0) ? s.sub(cut,n) : s.sub(n,cut);
        auto h = s.div(d,s.call(Builtin.sqrtR,[s.mul(two,v)]));
        auto tail = s.call(Builtin.erfR,[h]);
        auto keep = s.div(s.sub(one,tail),two);
        law.error = render(s.div(s.add(one,tail),two));
        law.successMass = render(keep);
        if (!law.error.length || !law.successMass.length) return false;
        auto shift = s.mul(v,pdf(cut,n,v));
        if (slope < Q(0)) shift = s.neg(shift);
        auto center = s.add(n,s.div(shift,keep));
        string[] values;
        foreach (value; [m,center,mu(m,center)]) {
            auto component = render(normalize ? value : s.mul(value,keep));
            if (!component.length) return false;
            values ~= component;
        }
        law.mean = "(" ~ values.join(",") ~ ")";
        return true;
    }
}

package Report gaussianJoint(Arena a, FunctionResult result, string axis, bool normalize) {
    auto b = result.bindings;
    if (b is null || !b.integrateContinuous() || result.exhausted || result.scalarOnly ||
        result.lowered) return Report.init;
    auto ty = outcomeType(result,true);
    if (ty == TypeId.init) return Report.init;
    auto t = b.typePool.view(ty);
    if (t.kind != TypeKind.vector || !t.dimension.constant || t.length != 3 ||
        b.typePool.view(t.fields[0]).kind != TypeKind.real_) return Report.init;
    auto names = axis.split(",");
    if (names.length != 3) return Report.init;
    auto p = Joint(VarianceKernel(Walk(a,b)));
    if (!p.read(result.reduction.output.id)) return Report.init;
    auto m = p.q(p.left.mean), u = p.q(p.left.variance);
    auto n = p.q(p.right.mean), v = p.q(p.right.variance);
    auto s = p.q(p.slope), k = p.q(p.offset);
    auto hu = Closed.positive(u), hv = Closed.positive(v), hs = Closed.differ(s,"0");
    if (!hu.length || !hv.length || !hs.length) return Report.init;
    auto affine = text(p.q(p.location.slope[1])," ",p.q(p.location.slope[0])," ",p.q(p.location.offset));
    auto args = text(m," ",u," ",n," ",v," ",affine," ",s," ",k);
    auto read = p.proof(args);
    if (!read.length) return Report.init;
    auto all = text(args," ",hu," ",hv," ",hs);
    auto terms = new ObservedTerms;
    terms.value = text("(",joint,"model ",args,")");
    terms.evaluation = read;
    terms.law = text("(",joint,"reported ",all,")");
    terms.failure = text("(",joint,normalize ? "failure " : "failureMass ",all,")");
    terms.mean = text("(",joint,normalize ? "expected " : "raw ",all,")");
    terms.meanClaim = "∀ i : Fin 3, Distribution." ~ (normalize ? "ConditionalMean" : "RawIntegral") ~
        " (Distribution.bindValue @d@ (some some)) (fun z => z i) (@mean@ i)";
    if (normalize)
        terms.unit = text("(",terms.law,".mass.symm.trans (",joint,"mass ",args," ",hu," ",hv,"))");
    auto law = Collected(null,"(Fin 3 → ℝ)",joint ~ "law " ~ args,"1");
    if (!p.display(law,names,normalize)) return Report.init;
    terms.averageType = law.leanType;
    auto report = Report(law,"MarkedImageEq",null,null,true);
    report.terms = terms;
    report.leanError = text(joint,"error ",n," ",v," ",s," ",k);
    auto avg = text(joint,"average ",m," ",n," ",v," ",affine," ",s," ",k);
    report.leanMean = normalize ? avg : text("fun i => (1 - ",report.leanError,") * ",avg," i");
    return report;
}
