/// Project a Rayleigh radius along an independent arcsine coordinate.
/// All parameters and the terminal affine map are recovered from the
/// checked scalar terms. Zero-weight branches still need finite tests.
module qsym.radialprojection;

import qsym.binding : BoundOp;
import qsym.collected : Collected, outcomeType;
import qsym.functional : FunctionResult;
import qsym.gaussianreport : density;
import qsym.ir : Arena, Builtin, Op, Rational, Sort;
import qsym.openvalue : OpenEvaluation, OpenValue;
import qsym.randomwalkchecked : Walk;
import qsym.realterm : Closed, RealTerms, RealForm;
import qsym.report : Report, ObservedTerms;
import qsym.types : TypeId, TypeKind;
import std.conv : text;

@safe:

private alias Q = Rational;
private enum ns = "Distribution.Gaussian.RadialProjection.";
private enum nr = "Distribution.NullRows.";
private string lit(Q x) { return text("(",x,")"); }

private struct Projection {
    Walk w;
    alias w this;
    Q variance, slope, centre;

    uint weight(uint id) {
        auto d = node(id);
        if (d.op != BoundOp.distributionWeight || node(d.b).op != BoundOp.distributionLebesgue)
            return absent;
        auto c = inside(d.a,BoundOp.lambda);
        return primitive(c,Op.mask) ? c : absent;
    }

    string asValue(ref OpenEvaluation e, OpenValue x, RealForm y) {
        if (x.kind != OpenValue.Kind.real_ || !x.plain || !x.proof.length ||
            !x.form.poly.known || !y.poly.known || x.form.poly.key != y.poly.key) return null;
        return e.shown(x,y);
    }
    string at(ref OpenEvaluation e, uint id, string target) {
        if (id == absent) return null;
        auto t = e.reals.read(target);
        return asValue(e,e.term(id),t);
    }
    string comparison(ref OpenEvaluation e, uint id, bool strict, string lo, string hi) {
        if (!primitive(id,strict ? Op.lt : Op.le)) return null;
        auto x = at(e,node(id).a,lo), y = at(e,node(id).b,hi);
        return x.length && y.length ? text("(",nr,strict ? "less " : "atMost ",x," ",y,")") : null;
    }

    // Reassociate products after proving each factor on its own domain.
    // The exponential and the two inverse roots are atoms of this check.
    OpenValue factors(ref OpenEvaluation e, uint id, bool radial, uint depth=0) {
        if (depth > 32) return OpenValue.init;
        auto n = node(id);
        if (primitive(id,Op.mul)) {
            auto x = factors(e,n.a,radial,depth+1);
            if (!x.plain) return OpenValue.init;
            auto y = factors(e,n.b,radial,depth+1);
            if (!y.plain) return OpenValue.init;
            return OpenValue.number(OpenValue.Kind.real_,RealTerms.multiplied(x.form,y.form),
                text("(Known.mul ",x.proof," ",y.proof,")"));
        }
        if (radial && builtin(id,Builtin.expR)) {
            auto x = e.term(n.a);
            if (!x.plain || !x.form.poly.known || x.form.poly.parts.length != 1) return OpenValue.init;
            auto p = x.form.poly.parts[0];
            if (p.factor >= Q(0) || p.factor.words > 32) return OpenValue.init;
            auto v = -Q(1)/(Q(2)*p.factor);
            if (!variance.zero && variance != v) return OpenValue.init;
            variance = v;
            auto t = text("(-(2 * ",lit(variance),")⁻¹ * r ^ 2)");
            auto h = asValue(e,x,e.reals.read(t));
            if (!h.length) return OpenValue.init;
            return OpenValue.number(OpenValue.Kind.real_,e.reals.atom("E","(Real.exp " ~ t ~ ")",null),
                text("(Known.apply Functions.expR ",h," True.intro)"));
        }
        if (!radial && primitive(id,Op.inv) && builtin(n.a,Builtin.sqrtR)) {
            foreach (upper; [false,true]) {
                auto t = upper ? "(1 - t)" : "t", p = upper ? "hu" : "hl";
                auto h = at(e,node(n.a).a,t);
                if (!h.length) continue;
                auto f = e.reals.atom(upper ? "U" : "L","((Real.sqrt " ~ t ~ ")⁻¹)",null);
                return OpenValue.number(OpenValue.Kind.real_,f,text("(Known.inv (Known.apply Functions.sqrtR ",
                    h," (le_of_lt ",p,")) (Real.sqrt_pos.mpr ",p,").ne')"));
            }
            return OpenValue.init;
        }
        auto u = e.term(id);
        return u.kind == OpenValue.Kind.real_ && u.plain ? u : OpenValue.init;
    }

    string ray(uint id, string[] names=null) {
        auto c = node(weight(id));
        if (c.op != BoundOp.primitive) return null;
        auto e = OpenEvaluation(a,b,new RealTerms,names ~ "r");
        auto hp = comparison(e,c.a,false,"0","r");
        if (!hp.length) return null;
        auto x = factors(e,c.b,true);
        if (!x.plain || variance.zero) return null;
        auto v = lit(variance);
        auto h = asValue(e,x,e.reals.read(text("2 * (2 * ",v,")⁻¹ * r * E")));
        return h.length ? text("(fun r => ",ns,"ray_weight ",v," r ",hp," ",h,")") : null;
    }

    string arc(uint id, string[] names) {
        auto c = node(weight(id));
        if (c.op != BoundOp.primitive || !primitive(c.a,Op.and_)) return null;
        auto e = OpenEvaluation(a,b,new RealTerms,names ~ "t");
        auto guard = node(c.a);
        auto l = comparison(e,guard.a,true,"0","t"), h = comparison(e,guard.b,true,"t","1");
        if (!l.length || !h.length) return null;
        auto x = factors(e,c.b,false);
        if (!x.plain) return null;
        auto y = asValue(e,x,e.reals.read("L * (U * Real.pi⁻¹)"));
        return y.length ? text("(fun t => ",ns,"arc_weight t (",nr,"both ",l," ",h,") (fun hl hu => ",y,"))") : null;
    }

    // A zero coefficient does not excuse an undefined score.
    string tail(uint id, string[] names, string h, bool outer, bool reverse=false) {
        if (!h.length) return null;
        string open, close;
        while (node(id).op == BoundOp.distributionAdd) {
            auto n = node(id), q = node(n.b);
            if (q.op != BoundOp.distributionScale) return null;
            auto e = OpenEvaluation(a,b,new RealTerms,names);
            auto z = at(e,q.a,"0");
            if (!z.length) return null;
            auto y = success(q.b);
            string r;
            if (y != absent) {
                auto x = e.term(y);
                if (x.kind != OpenValue.Kind.real_ || !x.plain) return null;
                r = text("(",ns,"point ",x.proof,")");
            } else if (outer) r = inner(q.b,false,reverse);
            if (!r.length) return null;
            open ~= text("(",ns,"drop ",z," ");
            close = " " ~ r ~ ")" ~ close;
            id = n.a;
        }
        return open ~ h ~ close;
    }

    uint mainTerm(uint id) {
        while (node(id).op == BoundOp.distributionAdd) {
            auto n = node(id);
            if (node(n.b).op != BoundOp.distributionScale) return absent;
            id = n.a;
        }
        return id;
    }

    string inner(uint root, bool moving, bool reverse) {
        auto d = node(mainTerm(root));
        if (d.op != BoundOp.distributionBind) return null;
        auto y = success(inside(d.b,BoundOp.lambda));
        if (y == absent) return null;
        string[] names = moving ? [reverse ? "t" : "r"] : null;
        auto p = reverse ? ray(d.a,names) : arc(d.a,names);
        if (!p.length) return null;
        auto variable = reverse ? "r" : "t";
        auto e = OpenEvaluation(a,b,new RealTerms,names ~ variable);
        auto x = e.term(y);
        if (!x.plain || !x.form.poly.known) return null;
        Q s, m;
        foreach (part; x.form.poly.parts) {
            if (part.factor.words > 32) return null;
            if (!part.monomial.length) m = part.factor;
            else if (part.monomial.length == (moving ? 2 : 1)) s = !moving && reverse ? part.factor : part.factor/Q(2);
        }
        if (moving) { slope = s; centre = m; }
        auto c = moving ? "(" ~ lit(s) ~ (reverse ? " * (2 * t - 1))" : " * r)") : lit(s);
        auto t = e.reals.read(c ~ (reverse ? " * r + " : " * (2 * t - 1) + ") ~ lit(m));
        auto h = asValue(e,x,t);
        if (!h.length) return null;
        auto law = reverse ? "radius " ~ lit(variance) ~ " " : "angle ";
        auto pos = reverse ? Closed.positive(lit(variance)) ~ " " : "";
        auto step = text("(",ns,law,lit(m)," ",c," ",pos,p," (fun ",variable," => Known.dirac (Known.dirac ",h,")))");
        return tail(root,names,step,false);
    }
}

package Report radialProjection(Arena a, FunctionResult result, bool normalize) {
    auto b = result.bindings;
    if (b is null || result.exhausted || !b.integrateContinuous()) return Report.init;
    auto ty = outcomeType(result,true);
    if (ty == TypeId.init || b.typePool.view(ty).kind != TypeKind.real_) return Report.init;
    auto r = Projection(Walk(a,b));
    auto root = result.reduction.output.id, d = r.node(r.mainTerm(root));
    if (d.op != BoundOp.distributionBind || r.node(d.b).op != BoundOp.lambda) return Report.init;
    auto inner = r.node(d.b).a;
    if (r.node(r.mainTerm(inner)).op != BoundOp.distributionBind) return Report.init;
    auto prior = r.ray(d.a);
    bool reverse = !prior.length;
    if (reverse) prior = r.arc(d.a,null);
    if (!prior.length) return Report.init;
    auto step = r.inner(inner,true,reverse);
    if (!step.length || r.slope.zero) return Report.init;
    auto z = r.variance*r.slope*r.slope;
    auto v = lit(r.variance), s = lit(r.slope), m = lit(r.centre), w = lit(z);
    auto hv = Closed.positive(v), hs = Closed.differ(s,"0"), hz = Closed.positive(w);
    if (!hv.length || !hs.length || !hz.length) return Report.init;
    auto h = text("(",ns,reverse ? "project_reverse " : "project ",v," ",m," ",s," ",w," ",hv," ",hs," ",
        Closed.equal(s ~ " ^ 2 * " ~ v,w)," ",prior,reverse ? " (fun t => " : " (fun r => ",step,"))");
    h = r.tail(root,null,h,true,reverse);
    if (!h.length) return Report.init;
    auto pdf = density(r.centre,z);
    auto literal = text("Distribution.Convolution.law (Distribution.Gaussian.pdf ",m," ",w,")");
    auto law = Collected(pdf ~ "·λ[@axis@]","ℝ",literal,"1","fun x => (x : ℝ)",r.centre.toString,"0","1");
    law.density = pdf;
    auto terms = new ObservedTerms;
    terms.claim = text(ns,"Model @answer@ ",m," ",w);
    terms.evaluation = h;
    terms.law = text("(",ns,"report (evaluated γ ξ ρ))");
    terms.mean = text("(",ns,normalize ? "mean " : "moment ",hz," (evaluated γ ξ ρ))");
    // The raw query uses the proved first moment directly.
    if (normalize) terms.unit = text("(",ns,"unit ",m," ",hz,")");
    auto report = Report(law,"MarkedBoundedEq",null,null,true);
    report.terms = terms;
    return report;
}
