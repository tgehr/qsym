module qsym.uniformproductspline;

import qsym.binding : BoundOp;
import qsym.collected : Collected, outcomeType;
import qsym.functional : FunctionResult;
import qsym.gaussianreport : returnsSum;
import qsym.ir : Arena, Op, Rational, Sort;
import qsym.report : Report;
import qsym.uniformreport : Interval, interval;
import std.conv : text;

@safe:

private enum ns = "Distribution.Uniform.ProductAverage.";

// Integrate each hinge from the moving cut to the upper endpoint.
// Coincident knots contribute their sum. The zero knot contributes
// only a linear term, so log is always evaluated at a positive point.
private string density(Rational s, Rational p, Rational q) {
    auto r = p+q;
    string t = s.one ? "@axis@" : text(s.inverse,"·@axis@");
    auto u = text("max(",t,",",p,")"), v = text("max(",t,",",q,")");
    string coefficient(Rational x) { return x.one ? "" : text(x,"·"); }
    auto body = "-"~t;
    if (!r.one) body ~= text("+",coefficient(r),"log(",r,")");
    if (p == q)
        body ~= text("-",coefficient(r),"log(",u,")+2·",u);
    else body ~= text("-",coefficient(p),"log(",u,")-",coefficient(q),"log(",v,")+",u,"+",v);
    return text("([0≤@axis@∧@axis@≤",s*r,"]·",coefficient((s*p*q).inverse),"(",body,"-",r,"))");
}

package Report productSpline(Arena a, FunctionResult result) {
    auto b = result.bindings;
    if (b is null || !b.integrateContinuous() || outcomeType(result,false) != b.scalarType(Sort.real_))
        return Report.init;
    auto node(uint i) { return b.node(b.at(i)); }
    bool draw(ref uint id, out uint source) {
        auto n = node(id);
        if (n.op != BoundOp.distributionBind || node(n.b).op != BoundOp.lambda) return false;
        source = n.a;
        id = node(n.b).a;
        return true;
    }
    bool variable(uint id, uint index) {
        auto n = node(id);
        return n.op == BoundOp.variable && n.data == index;
    }
    uint id = result.reduction.output.id;
    uint x, y, z, two;
    Interval outer, left, right;
    if (!draw(id,x) || !interval(a,b,x,outer) || !outer.lo.zero || !draw(id,two))
        return Report.init;
    // Keep the reduction order. A nested sum exposes its own two binders,
    // while a flat sequence has all three binders at the final product.
    bool flat = node(two).op != BoundOp.distributionBind;
    if (flat) {
        y = two;
        if (!draw(id,z)) return Report.init;
    } else if (!draw(two,y) || !draw(two,z) || !returnsSum(a,b,two))
        return Report.init;
    if (!interval(a,b,y,left) || !interval(a,b,z,right) || !(left.lo+right.lo).zero)
        return Report.init;
    auto point = node(id);
    if (point.op != BoundOp.distributionDirac) return Report.init;
    auto mul = node(point.a);
    bool pair(uint i, uint j) {
        return (variable(i,0) && variable(j,1)) || (variable(i,1) && variable(j,0));
    }
    bool sum(uint i) {
        auto n = node(i);
        return n.op == BoundOp.primitive && a.view(a.at(n.data)).op == Op.add && pair(n.a,n.b);
    }
    if (mul.op != BoundOp.primitive || a.view(a.at(mul.data)).op != Op.mul) return Report.init;
    if (flat) {
        if (!(variable(mul.a,2) && sum(mul.b)) && !(variable(mul.b,2) && sum(mul.a)))
            return Report.init;
    } else if (!pair(mul.a,mul.b)) return Report.init;
    auto s = outer.hi, p = left.width, q = right.width;
    auto args = text(" (",s,") (",p,") (",q,")");
    auto pdf = density(s,p,q);
    auto literal = text("Distribution.Convolution.law (",ns,"density",args,")");
    auto law = Collected(pdf~"·λ[@axis@]","ℝ",literal,"1",null,null,"0","1");
    law.density = pdf;
    auto proof = text("qsym_uniform_eval\n  apply ",ns,"report",args,
        " (by norm_num) (by norm_num) (by norm_num)\n  · qsym_uniform_weight",outer.arguments,
        "\n  intro x\n  apply ",ns,flat ? "flat" : "step"," (by norm_num) (by norm_num)",
        left.arguments,right.arguments," (by norm_num) (by norm_num) (by norm_num)");
    if (flat)
        proof ~= text("\n  · qsym_uniform_weight",left.arguments,
            "\n  · qsym_uniform_weight",right.arguments,
            "\n  · intro y z; first | rfl | simp [mul_comm, add_comm]");
    else
        proof ~= text("\n  · qsym_spline_draw",left.arguments,"\n    qsym_spline_draw",right.arguments,
            "\n    qsym_spline_done\n  · intro y; first | rfl | simp [mul_comm]");
    return Report(law,"BoundedEq",proof,null,true,
        "exact "~ns~"mass (by norm_num) (by norm_num) (by norm_num)");
}
