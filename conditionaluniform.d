module qsym.conditionaluniform;

import qsym.binding : BoundOp, BoundNode;
import qsym.collected : Collected, outcomeType;
import qsym.functional : FunctionResult;
import qsym.ir : Arena, Op, Rational;
import qsym.mellin : mellinDensity;
import qsym.orbit : Reader;
import qsym.report : Report, ObservedTerms;
import qsym.evaluation : Evaluation, Evaluated;
import qsym.openvalue : OpenEvaluation;
import qsym.realterm : RealTerms, Closed, rationalForm;
import qsym.types : TypeKind, TypeId;
import qsym.uniformreport : Interval, interval;
import std.conv : text;

@safe:

private string argument(Rational x) { return text("(",x,")"); }
private enum ns = "Distribution.Uniform.Mellin.";
private enum branch = ns ~ "Conditional.";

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
    // Prove a scaled input, or zero, under the requested number of binders.
    string value(uint id, string x, Rational coefficient, uint depth = 0) {
        auto reals = new RealTerms;
        auto e = Evaluation(r.a,r.b,reals);
        auto input = reals.read(x);
        e.variable = (uint i) => i == depth ?
            Evaluated(input,"(rfl : some " ~ x ~ " = some (" ~ x ~ " : ℝ))") : Evaluated.init;
        auto y = e.term(id);
        if (!y.isReal) return null;
        auto goal = rationalForm(coefficient);
        if (!coefficient.zero) goal = reals.multiplied(goal,input);
        if (!goal.poly.plus(y.real_.poly,Rational(-1)).zero) return null;
        return e.convert(y,goal);
    }
    // A sign or zero test can shed factors that the weight still needs.
    // Read the scale from the weight and check each guard independently.
    struct Draw {
        Rational scale;
        string positive, proof;
    }
    bool draw(uint id, string x, out Draw draw) {
        auto d = node(id);
        if (d.op != BoundOp.conditional || !failure(d.c) || !op(d.a,Op.le)) return false;
        auto test = node(d.a);
        Rational z,p,q;
        if (!zero(test.a) || !r.linear(test.b,z,q) || !z.zero || q <= Rational(0)) return false;
        auto b = node(d.b);
        if (b.op != BoundOp.distributionBind || node(b.b).op != BoundOp.lambda) return false;
        auto point = node(node(b.b).a);
        if (point.op != BoundOp.distributionDirac || node(point.a).op != BoundOp.distributionDirac ||
            !r.local(node(point.a).a)) return false;
        auto c = node(b.a);
        uint val;
        if (c.op != BoundOp.conditional || !isZero(c.a,val) || !r.linear(val,z,p) ||
            !z.zero || p.zero || node(c.b).op != BoundOp.distributionDirac || !zero(node(c.b).a))
            return false;
        auto w = node(c.c);
        if (w.op != BoundOp.distributionWeight || node(w.b).op != BoundOp.distributionLebesgue ||
            node(w.a).op != BoundOp.lambda) return false;
        auto f = node(w.a).a;
        if (!op(f,Op.mask)) return false;
        auto m = node(f);
        if (!op(m.b,Op.inv) || !op(m.a,Op.and_)) return false;
        Reader.Affine form;
        auto inv = node(m.b).a;
        if (!r.affine(inv,2,form) || !form.offset.zero || !form.slope[0].zero ||
            form.slope[1] <= Rational(0)) return false;
        draw.scale = form.slope[1];
        auto and = node(m.a);
        if (!op(and.a,Op.le) || !op(and.b,Op.le)) return false;
        auto l = node(and.a), h = node(and.b);
        bool reverse = r.local(l.a);
        if (reverse) { auto tmp = l; l = h; h = tmp; }
        if (!r.local(l.b) || !r.local(h.a)) return false;
        auto a = argument(draw.scale);
        draw.positive = Closed.positive(a);
        auto ok = Closed.positive(argument(q)), nz = Closed.differ(argument(p),"0");
        auto tl = value(test.a,x,z), th = value(test.b,x,q), tz = value(val,x,p);
        auto point0 = value(node(c.b).a,x,z);
        auto lo = value(l.a,x,z,1), hi = value(h.b,x,draw.scale,1), den = value(inv,x,draw.scale,1);
        foreach (proof; [draw.positive,ok,nz,tl,th,tz,point0,lo,hi,den])
            if (!proof.length) return false;
        draw.proof = text("(",branch,"sourceOf ",x," ",a," ",argument(q)," ",argument(p),
            "\n          ",draw.positive," ",ok," ",nz," ",tl," ",th," ",tz," ",point0,
            "\n          (fun hu t => ",branch,reverse ? "weightRev" : "weight",
            " t (",a,"*",x,") ",lo," ",hi," ",den," hu))");
        return true;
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
    Intervals.Draw[] factors;
    while (u.node(id).op == BoundOp.distributionBind) {
        auto row = u.node(id);
        Intervals.Draw factor;
        if (!u.draw(row.a,text("u",factors.length),factor) || !u.rest(row.b,id)) return Report.init;
        factors ~= factor;
    }
    Rational shift,c;
    if (!factors.length || !u.r.point(id,1,shift,c) || !shift.zero || c.zero) return Report.init;
    auto n = factors.length;
    string expr = argument(c);
    auto value = u.value(u.node(u.node(id).a).a,text("u",n),c);
    if (!value.length) return Report.init;
    string tail = text("(",branch,"result ",expr," u",n," ",value,")");
    foreach_reverse (i, f; factors) {
        auto s = argument(f.scale);
        tail = text("(",branch,"next ",n-i-1," ",expr," ",s," u",i," ",f.positive," ",
            f.proof,"\n        (fun u",i+1," => ",tail,"))");
        c = c*f.scale;
        if (c.words > 128) return Report.init;
        expr = text("(",expr,"*",s,")");
    }
    auto scale = c * box.hi;
    auto density = mellinDensity(scale,n);
    auto args = text(" ",n," (",scale,")");
    auto literal = text("Distribution.Convolution.law (",ns,"density",args,")");
    auto law = Collected(density ~ "·λ[@axis@]","ℝ",literal,"1",null,null,"0","1");
    law.density = density;
    auto weight = OpenEvaluation(a,b,new RealTerms,null).uniform(u.node(u.node(d.a).a).a,box.lo,box.hi,"t");
    auto s = argument(box.hi), v = argument(scale);
    auto positive = Closed.positive(s), nz = Closed.differ(v,"0"), same = Closed.equal(expr ~ "*" ~ s,v);
    if (!weight.length || !positive.length || !nz.length || !same.length) return Report.init;
    auto proof = text("(",branch,"law ",n," ",expr," ",s," ",positive," ",nz," ",same,
        "\n        ",weight,"\n        (fun u0 => ",tail,"))");
    auto report = Report(law,"MarkedBoundedEq",null,null,true);
    report.terms = new ObservedTerms(proof);
    report.terms.program = true;
    report.terms.unit = "(Distribution.Marks.mass.trans (" ~ ns ~ "density_mass" ~ args ~ " " ~ nz ~ "))";
    return report;
}
