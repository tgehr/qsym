module qsym.conditionaluniform;

import qsym.binding : BoundOp, BoundNode;
import qsym.collected : Collected, outcomeType;
import qsym.functional : FunctionResult;
import qsym.ir : Arena, Op, Rational;
import qsym.mellin : mellinDensity;
import qsym.orbit : Reader;
import qsym.report : Report;
import qsym.types : TypeKind, TypeId;
import qsym.uniformreport : Interval, interval;
import std.conv : text;

@safe:

// Read the checked draw and its continuation separately. The argument of
// the next draw is the new sample, never any older captured coordinate.
private struct Intervals {
    Reader r;
    BoundNode node(uint i) { return r.node(i); }
    bool op(uint i, Op p) {
        auto n = node(i);
        return n.op == BoundOp.primitive && r.a.view(r.a.at(n.data)).op == p;
    }
    bool zero(uint i) {
        Rational x,y;
        return r.linear(i,x,y) && x.zero && y.zero;
    }
    bool failure(uint i) {
        auto n = node(i);
        return n.op == BoundOp.distributionDirac && node(n.a).op == BoundOp.distributionZero;
    }
    bool isZero(uint i, out uint arg) {
        if (!op(i,Op.not_) || !op(node(i).a,Op.nonzero)) return false;
        arg = node(node(i).a).a;
        return true;
    }
    bool upper(uint i, Rational scale) {
        Reader.Affine form;
        return r.affine(i,2,form) && form.offset.zero && form.slope[0].zero && form.slope[1] == scale;
    }
    bool draw(uint id, out Rational scale) {
        auto d = node(id);
        if (d.op != BoundOp.conditional || !failure(d.c) || !op(d.a,Op.le)) return false;
        auto test = node(d.a);
        Rational z,p;
        if (!zero(test.a) || !r.linear(test.b,z,scale) || !z.zero || scale <= Rational(0)) return false;
        auto b = node(d.b);
        if (b.op != BoundOp.distributionBind || node(b.b).op != BoundOp.lambda) return false;
        auto point = node(node(b.b).a);
        if (point.op != BoundOp.distributionDirac || node(point.a).op != BoundOp.distributionDirac ||
            !r.local(node(point.a).a)) return false;
        auto c = node(b.a);
        uint val;
        if (c.op != BoundOp.conditional || !isZero(c.a,val) || !r.linear(val,z,p) ||
            !z.zero || p != -scale || node(c.b).op != BoundOp.distributionDirac || !zero(node(c.b).a))
            return false;
        auto w = node(c.c);
        if (w.op != BoundOp.distributionWeight || node(w.b).op != BoundOp.distributionLebesgue ||
            node(w.a).op != BoundOp.lambda) return false;
        auto f = node(w.a).a;
        if (!op(f,Op.mask)) return false;
        auto m = node(f);
        if (!op(m.b,Op.inv) || !upper(node(m.b).a,scale) || !op(m.a,Op.and_)) return false;
        auto and = node(m.a);
        if (!op(and.a,Op.le) || !op(and.b,Op.le)) return false;
        auto l = node(and.a), h = node(and.b);
        if (r.local(l.a)) { auto tmp = l; l = h; h = tmp; }
        return zero(l.a) && r.local(l.b) && r.local(h.a) && upper(h.b,scale);
    }
    bool rest(uint id, out uint next) {
        auto fn = node(id);
        if (fn.op != BoundOp.lambda) return false;
        auto c = node(fn.a);
        uint v;
        if (c.op != BoundOp.conditional || !failure(c.b) || !isZero(c.a,v) ||
            node(v).op != BoundOp.distributionMass || !r.local(node(v).a)) return false;
        auto b = node(c.c);
        if (b.op != BoundOp.distributionBind || !r.local(b.a) || node(b.b).op != BoundOp.lambda)
            return false;
        next = node(b.b).a;
        return true;
    }
}

package Report conditionalUniform(Arena a, FunctionResult result) {
    auto b = result.bindings;
    if (b is null || result.exhausted || result.lowered || result.scalarOnly ||
        !b.integrateContinuous() || b.context(result.reduction.output) != b.empty()) return Report.init;
    auto t = outcomeType(result,true);
    if (t == TypeId.init || b.typePool.view(t).kind != TypeKind.real_) return Report.init;
    auto u = Intervals(Reader(a,b));
    auto d = u.node(result.reduction.output.id);
    Interval box;
    if (d.op != BoundOp.distributionBind || !interval(a,b,d.a,box) ||
        !box.lo.zero || u.node(d.b).op != BoundOp.lambda) return Report.init;
    auto id = u.node(d.b).a;
    Rational[] factors;
    while (u.node(id).op == BoundOp.distributionBind) {
        auto row = u.node(id);
        Rational scale;
        if (!u.draw(row.a,scale) || !u.rest(row.b,id)) return Report.init;
        factors ~= scale;
    }
    Rational shift,c;
    if (!factors.length || !u.r.point(id,1,shift,c) || !shift.zero || c.zero) return Report.init;
    auto n = factors.length;
    string expr = text("(",c,")");
    string tail = text("\n  qsym_conditional_done ",expr," u",n);
    foreach_reverse (i, s; factors) {
        tail = text("\n  qsym_conditional_step ",n-i-1," ",expr," (",s,") u",i," u",i+1) ~ tail;
        c = c*s;
        if (c.words > 128) return Report.init;
        expr = text("(",expr,"*(",s,"))");
    }
    auto scale = c * box.hi;
    auto density = mellinDensity(scale,n);
    enum ns = "Distribution.Uniform.Mellin.";
    auto args = text(" ",n," (",scale,")");
    auto literal = text("Distribution.Convolution.law (",ns,"density",args,")");
    auto law = Collected(density ~ "·λ[@axis@]","ℝ",literal,"1",null,null,"0","1");
    law.density = density;
    auto proof = text("qsym_conditional_uniform ",n," ",expr," (",box.hi,") u0") ~ tail;
    auto mass = "unfold errorProbability\n  rw [Distribution.Marks.mass]\n  exact " ~ ns ~
        "density_mass" ~ args ~ " (by norm_num)";
    return Report(law,"MarkedBoundedEq",proof,null,true,mass);
}
