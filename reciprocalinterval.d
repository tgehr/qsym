module qsym.reciprocalinterval;

import qsym.binding : BoundOp, BoundNode;
import qsym.collected : Collected, outcomeType;
import qsym.functional : FunctionResult;
import qsym.ir : Arena, Builtin, Op, Rational, Sort;
import qsym.orbit : Reader;
import qsym.report : Report, ObservedTerms;
import qsym.openvalue : OpenEvaluation;
import qsym.evaluation : Evaluation, Evaluated;
import qsym.realterm : RealTerms, rationalForm, Closed;
import qsym.uniformreport : Interval, interval;
import std.conv : text;

@safe:
private alias Q = Rational;

// A homogeneous comparison has constant truth on each half-line and
// possibly another value at zero. Evaluate the three cases separately,
// including the part outside the prior. A partial score there is fatal.
private struct Rows {
    Reader r;
    Interval support;
    int sign;
    Q left, right;
    bool observed, casted;
    BoundNode node(uint i) { return r.node(i); }
    bool op(uint i, Op p) {
        auto n = node(i);
        return n.op == BoundOp.primitive && r.a.view(r.a.at(n.data)).op == p;
    }
    bool slope(uint i, out Q c) {
        Q z;
        return r.linear(i,z,c) && z.zero && c.words <= 32;
    }
    bool marked(uint id) {
        auto n = node(id);
        if (n.op != BoundOp.distributionBind || node(n.b).op != BoundOp.lambda) return false;
        auto p = node(node(n.b).a);
        return p.op == BoundOp.distributionDirac && node(p.a).op == BoundOp.distributionDirac &&
            r.local(node(p.a).a);
    }
    bool test(uint i, out bool result) {
        if (!r.budget) return false;
        --r.budget;
        auto n = node(i);
        if (n.op == BoundOp.defined && marked(n.a)) {
            auto d = node(n.a).a;
            if (!select(d)) return false;
            auto w = node(d);
            Q c;
            if (!(w.op == BoundOp.distributionWeight && node(w.a).op == BoundOp.lambda &&
                  node(w.b).op == BoundOp.distributionLebesgue ||
                  w.op == BoundOp.distributionDirac && slope(w.a,c))) return false;
            result = true;
            return true;
        }
        Q a,b;
        if (op(i,Op.le) || op(i,Op.lt)) {
            if (!slope(n.a,a) || !slope(n.b,b)) return false;
            if (op(i,Op.le) && a < b && !observed) { left = a; right = b; }
            auto v = (a-b)*Q(sign);
            result = op(i,Op.le) ? v <= Q(0) : v < Q(0);
        } else if (op(i,Op.nonzero)) {
            if (!slope(n.a,a)) return false;
            result = sign != 0 && !a.zero;
        } else if (op(i,Op.not_)) {
            if (!test(n.a,result)) return false;
            result = !result;
        } else if (op(i,Op.and_) || op(i,Op.or_)) {
            bool p,q;
            if (!test(n.a,p) || !test(n.b,q)) return false;
            result = op(i,Op.and_) ? p && q : p || q;
        } else return false;
        return true;
    }
    bool select(ref uint id) {
        while (node(id).op == BoundOp.conditional || node(id).op == BoundOp.guard) {
            auto n = node(id);
            bool yes;
            if (!test(n.a,yes) || !yes && n.op == BoundOp.guard) return false;
            id = yes ? n.b : n.c;
        }
        return true;
    }

    // Intersect affine inequalities after substituting the observation
    // coordinate. This can clip either end of the original interval.
    bool clip(uint i, Q target) {
        if (!r.budget) return false;
        --r.budget;
        auto n = node(i);
        if (op(i,Op.and_)) return clip(n.a,target) && clip(n.b,target);
        Reader.Affine a,b;
        if (!op(i,Op.le) || !r.affine(n.a,2,a) || !r.affine(n.b,2,b)) return false;
        auto m = a.slope[1]-b.slope[1], c = b.offset-a.offset+(b.slope[0]-a.slope[0])*target;
        if (m.zero) return c >= Q(0);
        if (m > Q(0) && c/m < support.hi) support.hi = c/m;
        if (m < Q(0) && c/m > support.lo) support.lo = c/m;
        return true;
    }

    // A projected draw with a weighted continuous carrier retains its
    // pointwise density. A projected atom instead checks for a collision.
    bool density(uint i, out Q coefficient) {
        auto n = node(i), p = node(n.a);
        Q y;
        if (!r.constant(n.b,y) || y.zero || p.op != BoundOp.distributionBind ||
            node(p.b).op != BoundOp.lambda || !r.local(node(p.b).a)) return false;
        auto id = p.a;
        if (!select(id)) return false;
        auto d = node(id);
        if (d.op == BoundOp.distributionDirac && node(d.a).op == BoundOp.distributionZero)
            return true;
        if (!marked(id)) return false;
        id = d.a;
        if (!select(id)) return false;
        auto w = node(id);
        Q c;
        if (w.op == BoundOp.distributionDirac)
            return slope(w.a,c) && (!sign || c.zero || (c*Q(sign))*y < Q(0));
        if (sign <= 0 || observed || w.op != BoundOp.distributionWeight ||
            node(w.b).op != BoundOp.distributionLebesgue || node(w.a).op != BoundOp.lambda) return false;
        auto mask = node(w.a).a;
        if (!op(mask,Op.mask) || !clip(node(mask).a,y)) return false;
        auto body = node(mask).b;
        Reader.Affine width;
        if (!op(body,Op.inv) || !r.affine(node(body).a,2,width) ||
            !width.offset.zero || !width.slope[0].zero || width.slope[1] <= Q(0)) return false;
        coefficient = width.slope[1].inverse;
        observed = true;
        return true;
    }

    // Reduce products, sums and masks independently of the draw. Only
    // combine like powers of the axis. Zero factors still require both
    // operands to be defined.
    struct Term { Q c; int power; bool restricted; }
    bool scalar(uint i, out Term t, uint depth=0) {
        if (!r.budget || depth > 48 || !select(i)) return false;
        --r.budget;
        auto n = node(i);
        // Natural indicators remain exact through the promotion chain.
        // Only accept the result with a proof of the original casts.
        if (op(i,Op.builtin)) {
            auto code = r.a.view(r.a.at(n.data)).value;
            if (code == Builtin.castNZ || code == Builtin.castZQ || code == Builtin.castQR) {
                casted = true;
                return scalar(n.a,t,depth+1);
            }
        }
        if (r.constant(i,t.c)) return true;
        if (slope(i,t.c)) {
            if (!sign) t.c = Q(0);
            t.power = 1;
            return true;
        }
        if (n.op == BoundOp.distributionDensityAt) {
            t.power = -1;
            t.restricted = true;
            return density(i,t.c);
        }
        if (op(i,Op.inv)) {
            Q a;
            if (!sign || !slope(n.a,a) || a.zero) return false;
            t = Term(a.inverse,-1);
            return true;
        }
        if (op(i,Op.mask)) {
            bool p;
            if (!test(n.a,p)) return false;
            if (!p) { t = Term.init; return true; }
            return scalar(n.b,t,depth+1);
        }
        if (!op(i,Op.add) && !op(i,Op.mul)) return false;
        Term a,b;
        if (!scalar(n.a,a,depth+1) || !scalar(n.b,b,depth+1)) return false;
        if (op(i,Op.mul)) t = Term(a.c*b.c,a.power+b.power,a.restricted || b.restricted);
        else if (a.c.zero) t = b;
        else if (b.c.zero) t = a;
        else if (a.power == b.power && a.restricted == b.restricted)
            t = Term(a.c+b.c,a.power,a.restricted);
        else return false;
        return t.c.words <= 64;
    }
    bool read(uint i, ref Q coefficient, Term scale = Term(Q(1),0), uint depth=0) {
        if (!r.budget || depth > 32 || !select(i)) return false;
        --r.budget;
        auto n = node(i);
        if (n.op == BoundOp.distributionAdd)
            return read(n.a,coefficient,scale,depth+1) && read(n.b,coefficient,scale,depth+1);
        if (n.op == BoundOp.distributionScale) {
            Term t;
            if (!scalar(n.a,t)) return false;
            Term product = Term(scale.c*t.c,scale.power+t.power,scale.restricted || t.restricted);
            return product.c.words <= 128 && read(n.b,coefficient,product,depth+1);
        }
        if (n.op != BoundOp.distributionDirac) return false;
        if (node(n.a).op == BoundOp.distributionZero) return sign < 0 || scale.c.zero;
        if (node(n.a).op != BoundOp.distributionDirac || !r.local(node(n.a).a)) return false;
        if (scale.c.zero) return true;
        if (sign <= 0 || !scale.restricted || scale.power != -1 || !coefficient.zero) return false;
        coefficient = scale.c;
        return true;
    }
    // Split a projected observation into the validity of its source,
    // the pointwise likelihood and the unmodified retained coordinate.
    // Keep the shape of the draw out of these tests.
    struct Projection { uint zero, draw, target; }
    bool projection(uint row, out Projection p) {
        auto g = node(row);
        if (g.op != BoundOp.guard || !op(g.a,Op.or_) || node(g.b).op != BoundOp.distributionAdd)
            return false;
        auto valid = node(g.a);
        if (!op(valid.a,Op.and_) || !op(valid.b,Op.lt)) return false;
        auto live = node(valid.a), miss = node(valid.b);
        if (!op(live.a,Op.le) || node(live.b).op != BoundOp.defined ||
            node(live.a).a != miss.b || !r.local(node(live.a).b) || !r.local(miss.a)) return false;
        auto add = node(g.b);
        auto fail = node(add.a), hit = node(add.b);
        if (fail.op != BoundOp.distributionScale || hit.op != BoundOp.distributionScale ||
            node(fail.b).op != BoundOp.distributionDirac || node(node(fail.b).a).op != BoundOp.distributionZero ||
            node(hit.b).op != BoundOp.distributionDirac ||
            node(node(hit.b).a).op != BoundOp.distributionDirac || !r.local(node(node(hit.b).a).a)) return false;
        auto v = fail.a;
        foreach (cast_;[Builtin.castQR,Builtin.castZQ,Builtin.castNZ]) {
            if (!op(v,Op.builtin) || r.a.view(r.a.at(node(v).data)).value != cast_) return false;
            v = node(v).a;
        }
        Q q;
        if (!op(v,Op.mask) || node(v).a != valid.b || !r.constant(node(v).b,q) || !q.one) return false;
        auto density = node(hit.a);
        if (density.op != BoundOp.distributionDensityAt) return false;
        auto projected = node(density.a);
        if (projected.op != BoundOp.distributionBind || node(projected.b).op != BoundOp.lambda ||
            !r.local(node(projected.b).a)) return false;
        auto branch = node(projected.a);
        if (branch.op != BoundOp.conditional || branch.a != live.a || branch.b != node(live.b).a ||
            branch.c != fail.b || !marked(branch.b)) return false;
        p = Projection(miss.b,node(branch.b).a,density.b);
        return true;
    }
    // Prove a literal or a multiple of the retained variable. The free
    // coordinate may occur below the binder for the projected coordinate.
    string value(uint id, Q q, int depth = -1) {
        auto reals = new RealTerms;
        auto e = Evaluation(r.a,r.b,reals);
        auto goal = rationalForm(q);
        if (depth >= 0) {
            auto x = reals.read("x");
            e.variable = (uint i) => i == depth ? Evaluated(x,"(rfl : some x = some (x : ℝ))") : Evaluated.init;
            goal = reals.multiplied(goal,x);
        }
        auto t = e.term(id);
        if (!t.isReal || !goal.poly.plus(t.real_.poly,Q(-1)).zero) return null;
        return e.convert(t,goal);
    }
    private string arg(Q q) { return text("(",q,")"); }
    string evidence(uint row, uint priorWeight, Interval prior, Q c, bool normalize) {
        Projection p;
        if (!projection(row,p)) return null;
        auto d = node(p.draw);
        if (d.op != BoundOp.conditional || !op(d.a,Op.not_) || !op(node(d.a).a,Op.nonzero) ||
            !r.local(node(node(d.a).a).a) || node(d.b).op != BoundOp.distributionDirac) return null;
        auto w = node(d.c);
        if (w.op != BoundOp.distributionWeight || node(w.b).op != BoundOp.distributionLebesgue ||
            node(w.a).op != BoundOp.lambda || !op(node(w.a).a,Op.mask)) return null;
        auto mask = node(node(w.a).a);
        if (!op(mask.a,Op.and_) || !op(mask.b,Op.inv)) return null;
        auto both = node(mask.a);
        if (!op(both.a,Op.le) || !op(both.b,Op.le)) return null;
        auto l = node(both.a), h = node(both.b);
        bool rev = r.local(l.a);
        if (rev) { auto tmp = l; l = h; h = tmp; }
        if (!r.local(l.b) || !r.local(h.a)) return null;
        Reader.Affine lo, hi;
        Q target;
        if (!r.affine(l.a,2,lo) || !r.affine(h.b,2,hi) || !r.constant(p.target,target) ||
            !lo.offset.zero || !hi.offset.zero || !lo.slope[0].zero || !hi.slope[0].zero ||
            target <= Q(0) || lo.slope[1] < Q(0) || hi.slope[1] <= lo.slope[1]) return null;
        auto a = lo.slope[1], b = hi.slope[1];
        auto A = arg(a), B = arg(b), D = arg(b-a), Y = arg(target), C = arg(c);
        auto L = arg(prior.lo), H = arg(prior.hi), S = arg(support.lo), T = arg(support.hi);
        auto castZero = value(p.zero,Q(0)), observation = value(p.target,target);
        auto point = value(node(d.b).a,a,0), lower = value(l.a,a,1), upper = value(h.b,b,1);
        auto width = value(node(mask.b).a,b-a,1);
        auto weight = OpenEvaluation(r.a,r.b,new RealTerms,null).uniform(priorWeight,prior.lo,prior.hi);
        auto diff = Closed.equal(B ~ " - " ~ A,D);
        auto hp = Closed.nonnegative(A), hab = Closed.less(A,B), hy = Closed.positive(Y);
        auto hl = Closed.nonnegative(L), hs = Closed.positive(S);
        auto he = Closed.equal("(" ~ H ~ " - " ~ L ~ ")*(" ~ B ~ " - " ~ A ~ ")*" ~ C,"1");
        // The active comparisons witness both inclusions of the intersection.
        string edge(string lhs, string rhs, string test, string bound, bool fixed, bool reverse) {
            auto first = Closed.atMost(lhs,rhs), second = Closed.atMost(test,bound);
            auto eq = fixed ? Closed.equal(lhs,rhs) : reverse ? Closed.equal(bound,test) : Closed.equal(test,bound);
            if (!first.length || !second.length || !eq.length) return null;
            return text("⟨",first,", ",second,", ",fixed ? "Or.inl " : "Or.inr ",eq,"⟩");
        }
        auto below = edge(L,S,Y,B ~ "*" ~ S,prior.lo == support.lo,true);
        auto above = edge(T,H,A ~ "*" ~ T,Y,prior.hi == support.hi,false);
        foreach (proof; [castZero,observation,point,lower,upper,width,weight,diff,hp,hab,hy,hl,hs,he,below,above])
            if (!proof.length) return null;
        enum ns = "Distribution.IntervalPosterior.";
        auto body = text("(",ns,"law",prior.arguments," ",A," ",B," ",Y,support.arguments," ",C,
            "\n      ",hp," ",hab," ",hy," ",hs,"\n      ⟨",below,", ",above,"⟩ ",he,
            "\n      ",weight,"\n      (fun x f => ",ns,"scaled x ",Y,prior.arguments," ",A," ",B," ",D,
            " f ",hl," ",hy," ",diff," ",hab,"\n        ",observation," ",castZero," rfl ",point,
            "\n        (fun hw t => ",ns,rev ? "weightRev" : "weight",
            " t (",A,"*x) (",B,"*x) (",D,"*x) ",lower," ",upper," ",width,
            " (",ns,"difference (a := ",A,") (b := ",B,") (d := ",D,") x ",diff,") hw)))");
        if (!normalize) return body;
        auto hc = Closed.positive(C), ht = Closed.less(S,T), hr = Closed.equal(T ~ "/" ~ S,arg(support.hi/support.lo));
        if (!hc.length || !ht.length || !hr.length) return null;
        return text("(Distribution.ReciprocalInterval.normalize ",C," ",hc," ",hs," ",ht," ",hr,
            "\n      ",body,")");
    }
}

package Report reciprocalInterval(Arena a, FunctionResult result, bool normalize) {
    auto b = result.bindings;
    if (b is null || result.exhausted || result.lowered || result.scalarOnly ||
        !b.integrateContinuous() || b.context(result.reduction.output) != b.empty() ||
        outcomeType(result,true) != b.scalarType(Sort.real_)) return Report.init;
    auto d = b.node(result.reduction.output);
    Interval prior;
    if (d.op != BoundOp.distributionBind || !interval(a,b,d.a,prior) || prior.lo < Q(0)) return Report.init;
    auto u = Rows(Reader(a,b),prior);
    if (u.node(d.b).op != BoundOp.lambda) return Report.init;
    auto row = u.node(d.b).a;
    Q c;
    foreach (s; [-1,0,1]) {
        u.sign = s;
        if (!u.read(row,c)) return Report.init;
    }
    auto l = u.support.lo, h = u.support.hi;
    if (!u.observed || c <= Q(0) || l <= Q(0) || h <= l) return Report.init;
    c = c/prior.width;
    auto k = normalize ? text("(Real.log (",h/l,"))⁻¹") : text("(",c,")");
    string weight = normalize ? text("@axis@⁻¹·log(",h/l,")⁻¹") :
        c.one ? "@axis@⁻¹" : text(c,"·@axis@⁻¹");
    auto pdf = text("([@axis@≤",h,"∧",l,"≤@axis@]·(",weight,"))");
    auto literal = "Distribution.Convolution.law (Distribution.ReciprocalInterval.pdf " ~ k ~ u.support.arguments ~ ")";
    auto law = Collected(pdf ~ "·λ[@axis@]","ℝ",literal,normalize?"1":null,null,null,"0",normalize?"1":null);
    law.density = pdf;
    if (u.casted) {
        auto proof = u.evidence(row,u.node(u.node(d.a).a).a,prior,c,normalize);
        if (!proof.length) return Report.init;
        auto report = Report(law,normalize ? "Normalized" : "TotalEq",null,null,true);
        report.terms = new ObservedTerms(proof);
        report.terms.program = true;
        return report;
    }
    auto tactic = text("qsym_reciprocal_interval (",c,") (",u.left,") (",u.right,")");
    return Report(law,normalize ? "Normalized" : "TotalEq",tactic,null,true);
}
