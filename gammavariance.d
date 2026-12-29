module qsym.gammavariance;

import qsym.binding : BoundOp;
import qsym.collected : Collected, outcomeType;
import qsym.conditionalvariance : VarianceKernel;
import qsym.exponentialvariance : Mixture;
import qsym.functional : FunctionResult;
import qsym.ir : Arena, Builtin, Op, Rational;
import qsym.normalreport : Amount;
import qsym.openvalue : OpenEvaluation, OpenValue;
import qsym.orbit : Reader;
import qsym.randomwalkchecked : Walk;
import qsym.realterm : Closed, RealTerms;
import qsym.report : Report, ObservedTerms;
import qsym.types : TypeId, TypeKind;
import std.conv : text;

@safe:
private alias Q = Rational;
private enum gv = "Distribution.Gaussian.GammaVariance.";
private enum ev = "Distribution.Gaussian.ExponentialVariance.";
private enum nr = "Distribution.NullRows.";
private enum factor = gv ~ "Factor.";

// Factor the positive half-line weight independently of the distribution
// which consumes it. Preserve bracketing for Lean; combine half-powers and
// the constant coefficient separately for display.
private struct Weight {
    VarianceKernel kernel;
    alias kernel this;
    Q decay;
    uint half, budget = 128;
    Amount amount;
    string positive, coefficient;

    string parts(uint id, ref OpenEvaluation e, out string c, out string hc) {
        if (!budget || id == absent) return null;
        --budget;
        auto d = node(id);
        c = "1";
        hc = "zero_lt_one";
        if (primitive(id,Op.mul)) {
            string u,w,hu,hw;
            auto l = parts(d.a,e,u,hu), r = parts(d.b,e,w,hw);
            if (!l.length || !r.length) return null;
            c = "(" ~ u ~ " * " ~ w ~ ")";
            hc = "(mul_pos " ~ hu ~ " " ~ hw ~ ")";
            return text("(",factor,"times ",l," ",r,")");
        }
        if (variable(id,0)) {
            half += 2;
            return text("(",factor,"variableAt a0 ht)");
        }
        if (builtin(id,Builtin.sqrtR) && variable(d.a,0)) {
            ++half;
            return text("(",factor,"root a0 ht)");
        }
        if (primitive(id,Op.pow) && variable(d.a,0)) {
            auto n = a.view(a.at(d.data)).value;
            if (n < 0 || n > 64) return null;
            half += cast(uint)(2*n);
            return text("(",factor,"power a0 ht ",n,")");
        }
        auto r = Reader(a,b);
        if (builtin(id,Builtin.powerR) && variable(d.a,0)) {
            Q x;
            if (!r.constant(d.b,x)) return null;
            x = x*Q(2);
            if (!x.integral || x <= Q(0) || x > Q(128)) return null;
            auto n = cast(uint)x.numerator.toLong;
            auto eq = at(e,d.b,text("(",n," / 2)"));
            if (!eq.length) return null;
            half += n;
            return text("(",factor,"halfPower a0 ht ",n," ",eq,")");
        }
        if (builtin(id,Builtin.expR)) {
            Reader.Affine x;
            if (!decay.zero || !r.affine(d.a,1,x) || !x.offset.zero ||
                x.slope[0] >= Q(0) || x.slope[0].words > 64) return null;
            decay = -x.slope[0];
            auto p = at(e,d.a,"-" ~ q(decay) ~ " * t");
            return p.length ? text("(",factor,"bell t a0 ",p,")") : null;
        }
        if (d.op != BoundOp.scalar) return null;
        auto fixed = OpenEvaluation(a,b,new RealTerms,null);
        auto k = fixed.term(id);
        Amount y;
        if (!k.plain || k.kind != OpenValue.Kind.real_ || !k.form.positive ||
            !Amount.product(*fixed.reals,k.form.poly,y)) return null;
        c = k.form.expression;
        hc = fixed.reals.positive(k.form);
        amount = amount.times(y);
        if (amount.words > 256) return null;
        return text("(",factor,"const t a0 ",k.proof,")");
    }

    string evaluation;
    bool read(uint id) {
        if (!primitive(id,Op.mask)) return false;
        auto d = node(id);
        if (!primitive(d.a,Op.le) || !variable(node(d.a).b,0)) return false;
        auto r = Reader(a,b);
        Q z;
        if (!r.constant(node(d.a).a,z) || !z.zero) return false;
        auto e = OpenEvaluation(a,b,new RealTerms,["t"]);
        auto start = at(e,node(d.a).a,"0");
        amount = Amount.number(Q(1));
        auto w = parts(d.b,e,coefficient,positive);
        if (!start.length || !w.length || !(half & 1) || half > 63 || decay.zero) return false;
        evaluation = text("(fun t => let a0 : ℝ := ",q(decay),"; ",factor,
            "masked t a0 ",coefficient," ",half/2," (",nr,"atMost ",start," rfl) (fun ht => ",w,"))");
        return true;
    }
}

private Amount power(Amount x, uint n) {
    auto y = Amount.number(Q(1));
    foreach (_; 0 .. n) y = y.times(x);
    return y;
}

private string times(Amount k, string x) {
    return k.isOne ? x : k.display ~ "·" ~ x;
}

private string argument(string x) {
    return x.length > 1 && x[0] == '(' ? x[1..$-1] : x;
}

private string shift(string x, Q m, bool left) {
    if (left) return m.zero ? "(-" ~ x ~ ")" : text("(",m,"-",x,")");
    return m.zero ? x : text("(",x,m < Q(0) ? "+" : "-",m < Q(0) ? -m : m,")");
}

private string offset(Amount center, bool left, string increase) {
    return (center.parts.length ? center.display : "") ~
        (left ? "-" : center.parts.length ? "+" : "") ~ increase;
}

// Each tail separates a mass and a centered first moment. On the
// opposite side of the mode, subtract the excluded mass and reverse
// the sign of its centered moment. At the mode use the Gaussian
// half-moment directly, so no special function is evaluated at a pole.
private struct Ray {
    bool left, near, central;
    string distance, sign, restriction, constructor;
    string g, k;
    Amount alpha, beta;

    bool read(ref Mixture p, uint n, Q rate2, Amount rate) {
        if (p.full) return true;
        left = p.left;
        auto delta = left ? p.location.offset-p.bound : p.bound-p.location.offset;
        near = delta < Q(0);
        central = delta.zero;
        auto m = p.q(p.location.offset), b = p.q(p.bound);
        bool low = left != near;
        distance = low ? "(" ~ m ~ " - " ~ b ~ ")" : "(" ~ b ~ " - " ~ m ~ ")";
        sign = left ? "(-1)" : "1";
        restriction = central ? Closed.equal(b,m) : low ? Closed.less(b,m) : Closed.less(m,b);
        if (!restriction.length) return false;
        constructor = (left ? "Left" : "Right") ~ (p.closed ? "Eq" : "");
        if (central) return true;
        auto d = near ? -delta : delta;
        auto r = Amount.radical(rate2.inverse);
        alpha = power(r,n+2).times(Q(1L<<n));
        beta = power(Amount.number(d),n+2).times(r);
        g = text("meijerG([],[1],[0,",2*n+3,"/2,1/2],[],",rate2*d*d/Q(4),")");
        k = text("besselK(",n+2,",",rate.times(d).display,")");
        return true;
    }

    string displayMean(ref Mixture p, ref Weight w, uint n, bool normalize,
                       Amount mass, Amount scale, ref string pdf) {
        auto center = p.location.offset;
        if (p.full) return (normalize ? Amount.number(center) : mass.times(center)).display;
        if (central) {
            auto half = mass.times(Q(1)/Q(2));
            auto delta = w.amount.times(Amount.radical(p.slope/Q(2),-1));
            foreach (i; 1 .. n+2) delta = delta.times(Q(i)/w.decay);
            delta = delta.times(w.decay.inverse);
            auto x = normalize ? delta.over(half.parts[0]) : delta;
            if (normalize) pdf = times(scale.over(half.parts[0]),pdf);
            auto mean = normalize ? Amount.number(center) : half.times(center);
            mean.add(left ? x.times(Q(-1)) : x);
            return mean.display;
        }
        if (near) {
            auto total = "(" ~ mass.display ~ "-" ~ times(scale.times(alpha),g) ~ ")";
            auto shift = times(scale.times(beta),k);
            if (normalize) {
                pdf = times(scale,pdf) ~ "/" ~ total;
                return offset(Amount.number(center),left,shift ~ "/" ~ total);
            }
            // m·(mass − removedMass) ± centeredMoment
            if (!center.zero) return times(Amount.number(center),total) ~ (left ? "-" : "+") ~ shift;
            return left ? "-" ~ shift : shift;
        }
        auto evidence = alpha.isOne ? g : "(" ~ times(alpha,g) ~ ")";
        auto moment = times(beta,k);
        if (normalize) {
            pdf ~= "/" ~ evidence;
            return offset(Amount.number(center),left,moment ~ "/" ~ evidence);
        }
        auto weighted = center.zero ? "" : times(alpha.times(center),g);
        auto expr = weighted ~ (left ? "-" : weighted.length ? "+" : "") ~ moment;
        return scale.isOne ? expr : times(scale,weighted.length || left ? "(" ~ expr ~ ")" : expr);
    }
}

package Report gammaVariance(Arena a, FunctionResult result, string axis, bool normalize) {
    auto b = result.bindings, ty = outcomeType(result,true);
    if (ty == TypeId.init || b.typePool.view(ty).kind != TypeKind.real_ || !b.integrateContinuous())
        return Report.init;
    auto p = Mixture(VarianceKernel(Walk(a,b)));
    auto w = Weight(p.kernel);
    if (!p.read(result.reduction.output.id,&w.read)) return Report.init;
    auto n = w.half/2;
    auto a0 = p.q(w.decay), v = p.q(p.slope), m = p.q(p.location.offset), b0 = p.q(p.bound);
    auto ha = Closed.positive(a0), hv = Closed.positive(v);
    if (!ha.length || !hv.length) return Report.init;
    auto side = p.full ? "full" : p.left ? "left" : "right";
    auto cut = text("(",ev,side,p.closed ? "Eq " : " ",m,p.full ? "" : " " ~ b0,")");
    auto s = cut ~ ".support";
    auto args = text(a0," ",w.coefficient," ",v," ",m," ",n);
    auto proof = p.evaluation(v,m,cut,hv,gv ~ "read " ~ args ~ " " ~ s,w.evaluation);
    if (!proof.length) return Report.init;

    auto rate2 = Q(2)*w.decay/p.slope;
    auto rate = Amount.radical(rate2);
    Ray ray;
    if (!ray.read(p,n,rate2,rate)) return Report.init;
    auto reciprocal = Amount.radical((Q(2)*p.slope*w.decay).inverse);
    auto normalizer = Amount.radical(w.decay,-1).times(Q(2)*w.decay);
    foreach (j; 1 .. n+1) normalizer = normalizer.times(Q(2)*w.decay/Q(2*j+1));
    auto mass = w.amount.over(normalizer.parts[0]);
    auto scale = (normalize && p.full ? normalizer : w.amount).times(Q(2)).peak(p.slope).times(power(reciprocal,n+1));
    auto x = shift(axis,p.location.offset,!p.full && !ray.near && p.left);
    if (p.full || ray.near) x = "abs(" ~ argument(x) ~ ")";
    auto pdf = text(x,n ? text("^",n+1) : "","·besselK(",n+1,",",rate.isOne ? argument(x) : times(rate,x),")");
    auto mean = ray.displayMean(p,w,n,normalize,mass,scale,pdf);
    if (!normalize || p.full) pdf = times(scale,pdf);
    if (!p.full) {
        auto test = text(p.left ? axis : p.bound.toString,p.closed ? "≤" : "<",p.left ? p.bound.toString : axis);
        pdf = "if " ~ test ~ " then " ~ pdf ~ " else 0";
    }

    auto claims = new ObservedTerms;
    claims.claim = text(nr,"Agree ",nr,"markers @answer@ (",gv,"model ",args," ",s,")");
    claims.evaluation = proof;
    auto hypotheses = text(m," ",n," ",ha," ",w.positive," ",hv);
    auto lift = nr ~ (normalize ? "mean" : "moment") ~ " (evaluated γ ξ ρ).successes ";
    auto column = text("Set.indicator ",s," (",gv,"marginal ",args,")");
    auto weight = text("(",gv,"mass ",a0," ",w.coefficient," ",n,")");
    string average;
    if (!normalize)
        claims.law = text("(",gv,"reported ",w.coefficient," ",m," ",n," ",ha," ",hv," ",cut,".measurable (evaluated γ ξ ρ))");
    if (p.full) {
        if (normalize) {
            column = text(gv,"density ",a0," ",v," ",m," ",n);
            claims.law = text("((evaluated γ ξ ρ).normalized (",gv,"normalized ",hypotheses,"))");
        }
        average = normalize ? m : text(weight," * ",m);
        claims.mean = text("(",lift,"(",gv,normalize ? "mean " : "rawMoment ",hypotheses,"))");
    } else if (!normalize && !ray.near && !ray.central) {
        average = text(gv,"tailMoment ",a0," ",w.coefficient," ",v," ",m," ",ray.distance," ",ray.sign," ",n);
        claims.mean = text("(",gv,"integral ",w.coefficient," ",m," ",n," ",ha," ",hv," ",cut,".measurable (evaluated γ ξ ρ) (",
            gv,"tail",ray.constructor," ",w.coefficient," ",m," ",b0," ",n," ",ha," ",hv," ",ray.restriction,"))");
    } else {
        auto theorem = ray.central ? "central" : ray.near ? "near" : "observed";
        auto obs = text("(",gv,theorem,ray.constructor," ",m," ",b0," ",n," ",ha," ",w.positive," ",hv," ",ray.restriction,")");
        if (normalize) claims.law = "((evaluated γ ξ ρ).normalized " ~ obs ~ ".normalized)";
        claims.mean = "(" ~ lift ~ obs ~ (normalize ? ".mean)" : ".raw)");
        if (ray.central || ray.near) {
            auto evidence = ray.central ? "(" ~ weight ~ " / 2)" :
                text("(",weight," - ",gv,"tailEvidence ",a0," ",w.coefficient," ",v," ",ray.distance," ",n,")");
            if (normalize) column = text(gv,"retained ",args," ",s," ",evidence);
            if (ray.central) {
                auto d = text("(",gv,"centralOffset ",a0," ",w.coefficient," ",v," ",n,")");
                average = normalize ? text(m," + ",ray.sign," * ",d," / ",evidence) :
                    text(evidence," * ",m," + ",ray.sign," * ",d);
            } else {
                auto raw = text("(",weight," * ",m," - ",gv,"tailMoment ",a0," ",w.coefficient," ",v," ",m,
                    " ",ray.distance," ",ray.left ? "1" : "(-1)"," ",n,")");
                average = normalize ? raw ~ " / " ~ evidence : raw;
            }
        } else {
            column = text(gv,"posterior ",a0," ",v," ",m," ",ray.distance," ",n," ",s);
            average = text(gv,"tailMean ",a0," ",v," ",m," ",ray.distance," ",ray.sign," ",n);
        }
    }
    auto law = Collected("(" ~ pdf ~ ")·λ[" ~ axis ~ "]","ℝ","Distribution.Convolution.law (" ~ column ~ ")",
        normalize ? "1" : null,"fun x => x",mean,"0",normalize ? "1" : null);
    auto report = Report(law,normalize ? "MarkedBoundedNormalized" : "MarkedBoundedEq",null,null,true);
    report.terms = claims;
    report.leanMean = average;
    return report;
}
