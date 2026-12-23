module qsym.gaussianradius;

import qsym.binding : BoundOp;
import qsym.collected : Collected, outcomeType;
import qsym.functional : FunctionResult;
import qsym.gaussianreport : Gaussian, weight;
import qsym.ir : Arena, Builtin, Op, Rational, Sort;
import qsym.orbit : Reader;
import qsym.quadraticform : Form, polynomial;
import qsym.report : Report;
import std.conv : text;

@safe:

private alias Q = Rational;
private enum ns = "Distribution.Gaussian.Radius.";

private struct Coordinate {
    Gaussian g;
    Form image;
    string map = "id";
    string proof = "apply " ~ ns ~ "draw; intro t; qsym_gauss_weight";
}

private bool coordinate(ref Reader r, uint id, uint axis, out Coordinate draw, uint depth = 0) {
    auto n = r.node(id);
    if (weight(r.a,r.b,n,draw.g)) {
        draw.image.constant = draw.g.mean;
        draw.image.linear[axis] = Q(1);
        return true;
    }
    if (depth >= 8 || n.op != BoundOp.distributionBind || r.node(n.b).op != BoundOp.lambda)
        return false;
    auto point = r.node(r.node(n.b).a);
    if (point.op != BoundOp.distributionDirac || !coordinate(r,n.a,axis,draw,depth+1))
        return false;
    string term;
    if (!polynomial(r,point.a,[draw.image],draw.image,term)) return false;
    auto f = "(fun x => " ~ term ~ ")";
    draw.proof = text("refine ",ns,"project (φ := ",draw.map,") ",f,
        " (by ",draw.proof,") (by intro t; qsym_radius_point)");
    draw.map = "(fun z => " ~ f ~ " (" ~ draw.map ~ " z))";
    return true;
}

package Report gaussianRadius(Arena a, FunctionResult result) {
    auto b = result.bindings;
    if (b is null || outcomeType(result,false) != b.scalarType(Sort.real_)) return Report.init;
    Reader r = Reader(a,b,128);
    auto d = b.node(result.reduction.output);
    Coordinate x,y;
    if (d.op != BoundOp.distributionBind || r.node(d.b).op != BoundOp.lambda ||
        !coordinate(r,d.a,0,x)) return Report.init;
    d = r.node(r.node(d.b).a);
    if (d.op != BoundOp.distributionBind || r.node(d.b).op != BoundOp.lambda ||
        !coordinate(r,d.a,1,y)) return Report.init;
    auto point = r.node(r.node(d.b).a);
    Coordinate z;
    bool plane = point.op == BoundOp.distributionBind;
    if (plane) {
        if (r.node(point.b).op != BoundOp.lambda || !coordinate(r,point.a,2,z) ||
            x.g.variance != y.g.variance || x.g.variance != z.g.variance) return Report.init;
        point = r.node(r.node(point.b).a);
    }
    Form p;
    string term;
    auto inputs = plane ? [z.image,y.image,x.image] : [y.image,x.image];
    if (point.op != BoundOp.distributionDirac || !polynomial(r,point.a,inputs,p,term) ||
        !p.constant.zero || !p.stationary) return Report.init;
    Q v;
    string proof;
    if (plane) {
        Q scale;
        Q[3] normal;
        if (!p.projection(scale,normal)) return Report.init;
        v = scale*x.g.variance;
        proof = text("qsym_uniform_eval\n  refine Distribution.Gaussian.Projection.report",
            " (φ := ",x.map,") (ψ := ",y.map,") (χ := ",z.map,")",
            " (",x.g.mean,") (",y.g.mean,") (",z.g.mean,") (",x.g.variance,")",
            " (",normal[0],") (",normal[1],") (",normal[2],") (fun x y z => ",term,")",
            " (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_",
            "\n  · ",x.proof,"\n  · intro a; ",y.proof,"\n  · intro a b; ",z.proof,
            "\n  · intro x y z; qsym_radius_point\n  · fun_prop\n  · fun_prop",
            "\n  · intro x; unfold Function.uncurry; fun_prop\n  · intro x y z; simp only [id_eq]; ring");
    } else {
        v = p.matrix[0][0]*x.g.variance;
        if (v <= Q(0) || !p.matrix[0][1].zero || v != p.matrix[1][1]*y.g.variance)
            return Report.init;
        proof = text("qsym_uniform_eval\n  refine ",ns,"report (φ := ",x.map,") (ψ := ",y.map,")",
            " (",x.g.mean,") (",x.g.variance,") (",y.g.mean,") (",y.g.variance,") (fun x y => ",term,")",
            " (by norm_num) (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_",
            "\n  · ",x.proof,"\n  · intro a; ",y.proof,
            "\n  · intro x y; qsym_radius_point\n  · fun_prop\n  · intro x; fun_prop",
            "\n  · intro x y; simp only [id_eq]; ring");
    }
    auto rate = (Q(2)*v).inverse;
    auto pdf = rate.one ? "([0<@axis@]·exp(-@axis@))" :
        text("([0<@axis@]·(",rate,"·exp(-@axis@·(",rate,"))))");
    auto literal = text("Distribution.Convolution.law (",ns,"density (",v,"))");
    auto law = Collected(pdf ~ "·λ[@axis@]","ℝ",literal,"1",null,null,"0","1");
    law.density = pdf;
    return Report(law,"BoundedEq",proof,null,true,"exact " ~ ns ~ "mass (by norm_num)");
}

/// Recover the normal coordinate of a centered rank-one quadratic form.
/// The reader works in original draw coordinates. No eigensystem or
/// rational square roots of coefficients are needed.
package Report gaussianFold(Arena a, FunctionResult result) {
    auto b = result.bindings;
    if (b is null || outcomeType(result,true) != b.scalarType(Sort.real_)) return Report.init;
    Reader r = Reader(a,b,128);
    auto d = b.node(result.reduction.output);
    Coordinate x,y;
    if (d.op != BoundOp.distributionBind || r.node(d.b).op != BoundOp.lambda ||
        !coordinate(r,d.a,0,x) || x.map != "id") return Report.init;
    d = r.node(r.node(d.b).a);
    if (d.op != BoundOp.distributionBind || r.node(d.b).op != BoundOp.lambda ||
        !coordinate(r,d.a,1,y) || y.map != "id") return Report.init;
    auto point = r.node(r.node(d.b).a);
    auto guard = uint.max;
    if (point.op == BoundOp.conditional) {
        auto test = r.node(point.a), failure = r.node(point.c);
        Q z;
        if (test.op != BoundOp.primitive || a.view(a.at(test.data)).op != Op.le ||
            !r.constant(test.a,z) || !z.zero || failure.op != BoundOp.distributionDirac ||
            r.node(failure.a).op != BoundOp.distributionZero) return Report.init;
        guard = test.b;
        point = r.node(point.b);
    }
    if (point.op != BoundOp.distributionDirac || r.node(point.a).op != BoundOp.distributionDirac)
        return Report.init;
    auto root = r.node(r.node(point.a).a);
    if (root.op != BoundOp.primitive || a.view(a.at(root.data)).op != Op.builtin ||
        a.view(a.at(root.data)).value != Builtin.sqrtR || guard != uint.max && guard != root.a)
        return Report.init;
    Form p;
    string term;
    if (!polynomial(r,root.a,[y.image,x.image],p,term) || !p.constant.zero || !p.stationary)
        return Report.init;
    auto scale = p.matrix[0][0];
    if (scale <= Q(0)) return Report.init;
    auto k = p.matrix[0][1]/scale;
    if (k.zero || p.matrix[1][1] != scale*k*k) return Report.init;
    auto v = scale*(x.g.variance + k*k*y.g.variance);
    auto width = Q(2)*v;
    auto pdf = text("([0≤@axis@]·(2·sqrt(",width,"·π)⁻¹·exp(-",width.inverse,"·@axis@^2)))");
    enum fold = "Distribution.Gaussian.Fold.";
    auto literal = text("Distribution.Convolution.law (",fold,"density (",v,"))");
    auto law = Collected(pdf ~ "·λ[@axis@]","ℝ",literal,"1","fun x => (x : ℝ)",
        text("sqrt(π)⁻¹·sqrt(",width,")"),"0","1");
    law.density = pdf;
    auto mass = "unfold errorProbability\n  rw [Distribution.Marks.mass]\n  exact " ~ fold ~ "mass (by norm_num)";
    auto tactic = text("qsym_gauss_fold (",x.g.mean,") (",x.g.variance,") (",y.g.mean,") (",
        y.g.variance,") (",scale,") (",k,") (",v,")");
    auto report = Report(law,"MarkedBoundedEq",tactic,tactic,true,mass);
    report.leanMean = text("(Real.sqrt Real.pi)⁻¹ * Real.sqrt (2 * (",v,"))");
    return report;
}
