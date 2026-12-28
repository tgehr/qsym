module qsym.gaussianradius;

import qsym.binding : BoundOp;
import qsym.collected : Collected, outcomeType;
import qsym.functional : FunctionResult;
import qsym.gaussianreport : Gaussian, weight;
import qsym.ir : Arena, Rational, Sort;
import qsym.openvalue : gaussianWeight, pointProof;
import qsym.orbit : Reader;
import qsym.quadraticform : Form, polynomial;
import qsym.realterm : Closed;
import qsym.report : Report, ObservedTerms;
import std.conv : text;

@safe:

private alias Q = Rational;
private enum ns = "Distribution.Gaussian.";

private string lit(Q x) { return text("(",x,")"); }

/// Compute the matrix in centered coordinates. Prove the resulting identity
/// independently on the original open term, in the original binder order.
package Report gaussianRadius(Arena a, FunctionResult result) {
    auto b = result.bindings;
    if (b is null || result.scalarOnly || outcomeType(result,false) != b.scalarType(Sort.real_))
        return Report.init;
    Reader r = Reader(a,b,192);
    auto d = b.node(result.reduction.output);
    Gaussian[3] g;
    Form[3] images;
    uint[3] weights;
    uint count, id;
    while (d.op == BoundOp.distributionBind) {
        if (count == 3 || r.node(d.b).op != BoundOp.lambda ||
            !weight(a,b,r.node(d.a),g[count])) return Report.init;
        weights[count] = r.node(r.node(d.a).a).a;
        images[count].constant = g[count].mean;
        images[count].linear[count] = Q(1);
        ++count;
        id = r.node(d.b).a;
        d = r.node(id);
    }
    if (count < 2 || d.op != BoundOp.distributionDirac) return Report.init;
    auto inputs = count == 2 ? [images[1],images[0]] : [images[2],images[1],images[0]];
    Form p;
    if (!polynomial(r,d.a,inputs,p) || !p.constant.zero || !p.stationary)
        return Report.init;

    auto s = g[0].variance, w = g[1].variance;
    auto m = lit(g[0].mean), n = lit(g[1].mean);
    auto x = "(x - " ~ m ~ ")", y = "(y - " ~ n ~ ")";
    Q v;
    string start, target;
    auto positive = Closed.positive(lit(s));
    if (!positive.length) return Report.init;
    if (count == 2) {
        v = p.matrix[0][0]*s;
        if (v <= Q(0) || !p.matrix[0][1].zero || v != p.matrix[1][1]*w)
            return Report.init;
        auto hw = Closed.positive(lit(w));
        if (!hw.length) return Report.init;
        start = text("radialPair ",lit(v)," ",m," ",lit(s)," ",n," ",lit(w)," ",
            Closed.positive(lit(v))," ",positive," ",hw);
        target = text(lit(v)," / ",lit(s)," * ",x,"^2 + ",lit(v)," / ",lit(w)," * ",y,"^2");
    } else {
        Q scale;
        Q[3] normal;
        if (s != w || s != g[2].variance || !p.projection(scale,normal)) return Report.init;
        v = scale*s;
        auto o = lit(g[2].mean), z = "(z - " ~ o ~ ")";
        auto u = lit(normal[0]), j = lit(normal[1]), k = lit(normal[2]);
        auto norm = text("(",u,"^2 + ",j,"^2 + ",k,"^2)");
        auto hu = Closed.nonnegative(u), hn = Closed.positive(norm);
        if (!hu.length || !hn.length) return Report.init;
        start = text("radialPlane ",lit(v)," ",m," ",n," ",o," ",lit(s)," ",u," ",j," ",k,
            " ",Closed.positive(lit(v))," ",positive," ",hu," ",hn);
        target = text(lit(v)," / ",lit(s)," * (",x,"^2 + ",y,"^2 + ",z,"^2 - (",
            u," * ",x," + ",j," * ",y," + ",k," * ",z,")^2 / ",norm,")");
    }

    auto hv = Closed.positive(lit(v));
    if (!hv.length) return Report.init;
    string proof = "(" ~ ns ~ start;
    foreach (i; 0..count) {
        auto hp = gaussianWeight(a,b,weights[i],i,g[i].mean,g[i].variance);
        if (!hp.length) return Report.init;
        auto image = "(" ~ ns ~ "Radius.draw " ~ hp ~ ")";
        proof ~= i ? (i == 1 ? " (fun _ => " : " (fun _ _ => ") ~ image ~ ")" : " " ~ image;
    }
    auto names = ["x","y","z"][0..count];
    auto hk = pointProof(a,b,id,names,target);
    if (!hk.length) return Report.init;
    proof ~= (count == 2 ? " (fun x y => " : " (fun x y z => ") ~ hk ~ "))";
    auto rate = (Q(2)*v).inverse;
    auto pdf = rate.one ? "([0<@axis@]·exp(-@axis@))" :
        text("([0<@axis@]·(",rate,"·exp(-@axis@·(",rate,"))))");
    auto literal = text("Distribution.Convolution.law (",ns,"Radius.density (",v,"))");
    auto law = Collected(pdf ~ "·λ[@axis@]","ℝ",literal,"1",null,null,"0","1");
    law.density = pdf;
    auto report = Report(law,"BoundedEq",null,null,true);
    report.terms = new ObservedTerms(proof);
    report.terms.program = true;
    report.terms.unit = "(" ~ ns ~ "Radius.mass " ~ hv ~ ")";
    return report;
}
