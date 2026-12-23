module qsym.reciprocalinterval;

import qsym.binding : BoundOp, BoundNode;
import qsym.collected : Collected, outcomeType;
import qsym.functional : FunctionResult;
import qsym.ir : Arena, Op, Rational, Sort;
import qsym.orbit : Reader;
import qsym.report : Report;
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
    bool observed;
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
    auto tactic = text("qsym_reciprocal_interval (",c,") (",u.left,") (",u.right,")");
    return Report(law,normalize ? "Normalized" : "TotalEq",tactic,null,true);
}
