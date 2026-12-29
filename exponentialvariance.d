module qsym.exponentialvariance;

import qsym.binding : BoundOp;
import qsym.collected : Collected, outcomeType;
import qsym.conditionalvariance : VarianceKernel;
import qsym.functional : FunctionResult;
import qsym.ir : Arena, Builtin, Op, Rational, Session, Sort;
import qsym.openvalue : OpenEvaluation;
import qsym.orbit : Reader;
import qsym.randomwalkchecked : Walk;
import qsym.realterm : Closed, RealTerms;
import qsym.report : Report, ObservedTerms;
import qsym.types : TypeId, TypeKind;
import std.conv : text;

@safe:
private alias Q = Rational;
private enum ev = "Distribution.Gaussian.ExponentialVariance.";
private enum nr = "Distribution.NullRows.";

/// Eliminate a positive exponential scale from a Gaussian kernel. Check
/// the outer weight, the conditional draw and the terminal filter
/// separately. In particular the exponent determines the rate, which
/// must also be the leading coefficient.
private struct Mixture {
    VarianceKernel kernel;
    alias kernel this;
    Q rate, bound;
    bool full, left, closed;
    uint predicate, exponential, coefficient = uint.max, threshold, tail = uint.max;
    bool reverse;

    bool prior(uint i) {
        if (!primitive(i,Op.mask)) return false;
        auto m = node(i);
        predicate = m.a;
        if (!primitive(predicate,Op.le) || !variable(node(predicate).b,0)) return false;
        auto r = Reader(a,b);
        Q zero;
        if (!r.constant(node(predicate).a,zero) || !zero.zero) return false;
        exponential = m.b;
        if (primitive(m.b,Op.mul)) {
            auto p = node(m.b);
            reverse = builtin(p.a,Builtin.expR);
            exponential = reverse ? p.a : p.b;
            coefficient = reverse ? p.b : p.a;
        }
        Reader.Affine exponent;
        if (!builtin(exponential,Builtin.expR) ||
            !r.affine(node(exponential).a,1,exponent) || !exponent.offset.zero) return false;
        rate = -exponent.slope[0];
        if (rate <= Q(0) || rate.words > 64) return false;
        if (coefficient == absent) return rate.one;
        Q factor;
        return r.constant(coefficient,factor) && rate == factor;
    }

    bool read(uint id) {
        auto d = node(id);
        auto r = Reader(a,b);
        if (d.op == BoundOp.distributionAdd) {
            tail = d.b;
            auto end = node(tail);
            Q zero, point;
            if (end.op != BoundOp.distributionScale || !r.constant(end.a,zero) || !zero.zero ||
                (node(end.b).op != BoundOp.distributionZero &&
                  (success(end.b) == absent || !r.constant(success(end.b),point)))) return false;
            d = node(d.a);
        }
        uint draw, next;
        if (d.op != BoundOp.distributionBind || !checkedBind(lambda(d.b),draw,next) ||
            !prior(density(d.a)) || !track(draw,1) || !location.fixed() ||
            !offset.zero || slope <= Q(0) || slope.words > 64) return false;
        if (variable(success(next),0)) {
            full = true;
            return true;
        }
        auto u = node(next), c = node(u.a);
        if (u.op != BoundOp.conditional || !variable(success(u.b),0) ||
            node(u.c).op != BoundOp.distributionZero) return false;
        closed = primitive(u.a,Op.le);
        if (!closed && !primitive(u.a,Op.lt)) return false;
        left = variable(c.a,0);
        threshold = left ? c.b : c.a;
        Reader.Affine cut;
        if (!variable(left ? c.a : c.b,0) || !r.affine(threshold,3,cut) ||
            !cut.fixed() || cut.offset.words > 64) return false;
        bound = cut.offset;
        return true;
    }

    string priorProof(string a0) {
        auto e = OpenEvaluation(a,b,new RealTerms,["t"]);
        auto p = at(e,node(predicate).a,"0");
        auto x = at(e,node(exponential).a,"-" ~ a0 ~ " * t");
        if (!p.length || !x.length) return null;
        auto exp = text("(Known.apply Functions.expR ",x," True.intro)");
        string term;
        if (coefficient == absent)
            term = text("(Eq.trans ",exp," (congrArg some (Eq.symm (one_mul _))))");
        else {
            auto c = at(e,coefficient,a0);
            if (!c.length) return null;
            term = reverse ? text("(Eq.trans (Known.mul ",exp," ",c,") (congrArg some (mul_comm _ _)))") :
                text("(Known.mul ",c," ",exp,")");
        }
        return text("(fun t => ",ev,"masked ",a0," t (",nr,"atMost ",p," rfl) ",term,")");
    }

    string proof(string a0, string v, string m, string cut, string hv) {
        auto prior = priorProof(a0);
        auto draw = drawProof("(" ~ v ~ " * t)",m,["t"],ev ~ "choose");
        if (!prior.length || !draw.length) return null;
        auto support = cut ~ ".support";
        auto accept = ev ~ "observeFull x";
        if (!full) {
            auto e = OpenEvaluation(a,b,new RealTerms,["t","y","x"]);
            auto point = at(e,threshold,q(bound));
            if (!point.length) return null;
            auto order = closed ? "atMost " : "less ";
            accept = text(ev,"observe ",support," x (",nr,order,
                left ? "rfl " ~ point : point ~ " rfl",")");
        }
        auto p = text("(",ev,"read ",a0," ",v," ",m," ",cut,"\n      ",prior,
            "\n      (fun t => ",ev,"step t ",m," ",hv," ",support,
            "\n        (",draw,")\n        (fun _ x => ",accept,")))");
        if (tail == absent) return "(" ~ nr ~ "Agree.exact " ~ p ~ ")";
        auto e = OpenEvaluation(a,b,new RealTerms,null);
        auto weight = at(e,node(tail).a,"0");
        if (!weight.length) return null;
        if (node(node(tail).b).op == BoundOp.distributionZero)
            return text("(",ev,"dropEmpty ",weight," ",p,")");
        auto point = e.term(success(node(tail).b));
        if (!point.plain || !point.proof.length) return null;
        return text("(",ev,"dropPoint ",weight," ",point.proof," ",p,")");
    }

    string display(string axis) {
        import qsym.simplify : simplify;
        import qsym.spec : Parameter;
        import qsym.text : Syntax;
        auto arena = Session.open();
        auto s = arena.arena;
        auto x = s.variable(Sort.real_,0), m = s.real_(location.offset);
        auto r = s.call(Builtin.sqrtR,[s.real_(Q(2)*rate/slope)]);
        auto c = s.real_(bound);
        auto distance = left ? location.offset-bound : bound-location.offset;
        auto dist = full || distance < Q(0) ? s.abs(s.sub(x,m)) :
            left ? s.sub(c,x) : s.sub(x,c);
        auto scale = full ? s.div(r,s.real_(2)) : r;
        // A cut on the far side of the mode retains the Laplace peak.
        // Otherwise the surviving exponential starts at the threshold.
        if (!full && distance < Q(0)) {
            auto opposite = s.call(Builtin.expR,[s.mul(r,s.real_(distance))]);
            scale = s.div(r,s.sub(s.real_(2),opposite));
        }
        auto pdf = s.mul(scale,s.call(Builtin.expR,[s.neg(s.mul(r,dist))]));
        if (!full) {
            auto u = left ? x : c, v = left ? c : x;
            pdf = s.mask(closed ? s.le(u,v) : s.lt(u,v),pdf);
        }
        auto result = simplify(s,pdf);
        if (result.exhausted) return null;
        auto syntax = Syntax([Parameter(axis,Sort.real_)]);
        return text("(",syntax.format(s,result.output),")·λ[",axis,"]");
    }
}

package Report exponentialVariance(Arena a, FunctionResult result, string axis) {
    auto b = result.bindings, ty = outcomeType(result,true);
    if (ty == TypeId.init || b.typePool.view(ty).kind != TypeKind.real_ || !b.integrateContinuous())
        return Report.init;
    auto p = Mixture(VarianceKernel(Walk(a,b)));
    if (!p.read(result.reduction.output.id)) return Report.init;
    auto a0 = p.q(p.rate), v = p.q(p.slope), m = p.q(p.location.offset);
    auto ha = Closed.positive(a0), hv = Closed.positive(v);
    if (!ha.length || !hv.length) return Report.init;
    auto side = p.full ? "full" : p.left ? "left" : "right";
    auto cut = text("(",ev,side,p.closed ? "Eq " : " ",m,p.full ? "" : " " ~ p.q(p.bound),")");
    auto proof = p.proof(a0,v,m,cut,hv), shown = p.display(axis);
    if (!proof.length || !shown.length) return Report.init;
    auto literal = text("Distribution.Convolution.law (",ev,"posterior ",a0," ",v," ",cut,")");
    auto law = Collected(shown,"ℝ",literal,"1",null,null,"0","1");
    auto report = Report(law,"MarkedBoundedNormalized",null,null,true);
    report.terms = new ObservedTerms;
    report.terms.claim = text(nr,"Agree ",nr,"markers @answer@ (",ev,"model ",a0," ",v," ",m," ",cut,".support)");
    report.terms.evaluation = proof;
    report.terms.law = text("((evaluated γ ξ ρ).normalized (",ev,"normalized ",ha," ",hv," ",cut,"))");
    return report;
}
