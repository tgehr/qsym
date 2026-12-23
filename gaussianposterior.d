module qsym.gaussianposterior;

import qsym.binding : BoundOp, BoundNode;
import qsym.collected : Collected, outcomeType;
import qsym.functional : FunctionResult;
import qsym.gaussianchain : Information, shape, present;
import qsym.gaussianreport : Gaussian, kernel, square;
import qsym.ir : Arena, Builtin, Op, Rational, Session;
import qsym.orbit : Reader;
import qsym.report : Report;
import qsym.types : TypeId, TypeKind;
import std.array : join, split;
import std.conv : text;

@safe:
private alias Form = Reader.AffineForm!0;
private enum ns = "Distribution.Gaussian.Posterior.";

/// An observation of a nonconstant affine image of a fresh normal
/// contributes one squared affine residual. Its Jacobian is constant
/// and strictly positive. The source witness retains that constant.
private bool sensor(ref Information info, BoundNode d, uint n) {
    auto r = info.r;
    auto p = r.node(d.a);
    if (p.op != BoundOp.distributionBind || r.node(p.b).op != BoundOp.lambda) return false;
    auto w = r.node(p.a), y = r.node(r.node(p.b).a);
    if (w.op != BoundOp.distributionWeight || r.node(w.b).op != BoundOp.distributionLebesgue ||
        r.node(w.a).op != BoundOp.lambda || y.op != BoundOp.distributionDirac) return false;
    Gaussian g;
    auto center = new Form;
    Form output, reading;
    if (!kernel(r.a,r.b,r.node(r.node(w.a).a),g,n+1,center) ||
        !r.affine(y.a,n+1,output) || output.slope[0].zero || !r.affine(d.b,n,reading)) return false;
    auto a = output.slope[0];
    Form residual;
    residual.offset = (reading.offset-output.offset)/a-center.offset;
    residual.slope = new Rational[n];
    foreach (i; 0..n)
        residual.slope[i] = (reading.slope[i]-output.slope[i+1])/a-center.slope[i];
    return info.product(residual,residual,-(Rational(2)*g.variance).inverse,n);
}

private bool positive(ref Reader r, uint id) {
    if (!r.budget) return false;
    --r.budget;
    auto a = r.a, t = a.view(a.at(id));
    if (t.op == Op.mul) return positive(r,t.a) && positive(r,t.b);
    if (t.op == Op.builtin && t.value == Builtin.expR) {
        auto x = a.at(t.a);
        return a.isNumber(x) && a.number(x).re.words <= 96;
    }
    Rational q; int k;
    return square(a,id,q,k,r.budget);
}

private bool weight(ref Information info, uint id, uint n) {
    if (!info.r.budget) return false;
    --info.r.budget;
    auto d = info.r.node(id);
    if (d.op == BoundOp.distributionDensityAt) return sensor(info,d,n);
    if (d.op == BoundOp.scalar) return positive(info.r,d.data);
    if (d.op == BoundOp.primitive && info.r.a.view(info.r.a.at(d.data)).op == Op.mul)
        return weight(info,d.a,n) && weight(info,d.b,n);
    return info.factor(id,n);
}

private bool nullFailure(ref Reader r, uint id) {
    auto a = r.node(id);
    Rational c;
    if (a.op != BoundOp.distributionScale || !r.constant(a.a,c) || !c.zero) return false;
    auto p = r.node(a.b);
    return p.op == BoundOp.distributionDirac && r.node(p.a).op == BoundOp.distributionZero;
}

private string affine(Rational offset, Rational[] slope) {
    string value = text("(",offset,")");
    foreach (i,c; slope) if (!c.zero) value ~= text(" + (",c,")*z",i);
    return value;
}

private string chain(ref Information info, string result) {
    auto t = text(ns,"point (",result,")");
    foreach_reverse (i; 0..info.linear.length)
        t = text(ns,"draw (",info.mean(cast(uint)i),") (",info.precision[i][i],") (fun z",i," => ",t,")");
    return t;
}

/// A linear observation of an ordered chain. Each innovation contributes
/// an outer product to the covariance. The witness folds the same scalar
/// projection through the original sequence of conditional means.
private struct Projection {
    Rational[] center;
    Rational[][] covariance;
    string witness, variance, steps;
}

private string dot(string[] values, bool scalar) {
    if (scalar) return values[0];
    string[] terms;
    foreach (i,s; values) if (s != "(0)") terms ~= text("t ",i,"*(",s,")");
    return terms.length ? terms.join(" + ") : "0";
}

private bool project(ref Information info, Form[] rows, bool scalar, out Projection result) {
    auto n = cast(uint)info.linear.length, d = rows.length;
    string[] points;
    foreach (ref r; rows) points ~= affine(r.offset,r.slope);
    result.witness = chain(info,scalar ? points[0] : "![" ~ points.join(", ") ~ "]");
    result.covariance = new Rational[][](d,d);
    result.variance = "0";
    string[] lines;
    lines.length = n;
    foreach_reverse (i; 0..n) {
        string[] a,b;
        foreach (ref r; rows) {
            a ~= text("(",r.slope[i],")");
            b ~= affine(r.offset,r.slope[0..i]);
        }
        auto slope = dot(a,scalar);
        lines[i] = text("qsym_posterior_line z",i," (",slope,") (",dot(b,scalar),") (",result.variance,")");
        auto v = info.precision[i][i];
        foreach (j,ref r; rows) {
            auto c = r.slope[i];
            r.offset = r.offset+c*info.linear[i];
            if (r.offset.words > 96) return false;
            foreach (k; 0..i) {
                r.slope[k] = r.slope[k]+c*info.precision[i][k];
                if (r.slope[k].words > 96) return false;
            }
            foreach (k,ref w; result.covariance[j]) {
                w = w+c*rows[k].slope[i]*v;
                if (w.words > 96) return false;
            }
        }
        if (scalar) result.variance = result.covariance[0][0].toString;
        else if (slope != "0") result.variance ~= text(" + (",slope,")^2*(",v,")");
    }
    foreach (ref r; rows) result.center ~= r.offset;
    result.steps = lines.join("\n") ~ "\nqsym_posterior_leaf";
    return true;
}

/// Factor the output covariance without a permutation. Strictly positive
/// pivots are required for a density. Back-substitution expresses each
/// conditional mean in terms of the preceding output coordinates.
private bool conditional(ref Projection p, out Information q) {
    auto d = p.center.length;
    q.linear = p.center.dup;
    q.precision = new Rational[][](d,d);
    auto l = new Rational[][](d,d);
    foreach (i; 0..d) {
        foreach (j; 0..i+1) {
            auto v = p.covariance[i][j];
            foreach (k; 0..j) v = v-l[i][k]*l[j][k]*q.precision[k][k];
            if (v.words > 96) return false;
            if (j == i) {
                if (v <= Rational(0)) return false;
                q.precision[i][i] = v;
            } else {
                l[i][j] = v/q.precision[j][j];
                if (l[i][j].words > 96) return false;
            }
        }
        foreach_reverse (j; 0..i) {
            auto c = l[i][j];
            foreach (k; j+1..i) c = c-q.precision[i][k]*l[k][j];
            q.precision[i][j] = c;
            q.linear[i] = q.linear[i]-c*p.center[j];
            if (c.words > 96 || q.linear[i].words > 96) return false;
        }
    }
    return true;
}

private Report observe(ref Information info, Form[] rows, bool scalar, string[] names, bool marked, string proof) {
    import std.array : replace;
    Projection source;
    Information target;
    if (!project(info,rows,scalar,source) || !conditional(source,target)) return Report.init;
    auto d = cast(uint)names.length;
    auto order = new uint[d];
    foreach (uint i; 0..d) order[i] = i;
    auto session = Session.open(), s = session.arena;
    auto density = target.density(s,order);
    string relation,literal,tactic;
    string[] center;
    foreach (m; source.center) center ~= m.toString;
    auto prefix = marked ? "Gaussian.Posterior." : "Gaussian.Posterior.Direct.";
    auto theorem = "Distribution." ~ prefix;
    if (scalar) {
        relation = text(prefix,"Scalar (",center[0],")");
        literal = text("Distribution.Convolution.law (Distribution.Gaussian.pdf (",
            center[0],") (",source.variance,"))");
        tactic = text("refine ",theorem,"scalar (",source.witness,") ?_ (by norm_num) ?_\n  · ",
            proof,"\n  ",source.steps.replace("\n","\n  "));
    } else {
        Form[] identity = new Form[d];
        foreach (i,ref f; identity) {
            f.slope = new Rational[d];
            f.slope[i] = Rational(1);
        }
        Projection image;
        if (!project(target,identity,false,image)) return Report.init;
        literal = image.witness;
        relation = text(prefix,"Joint (![",center.join(", "),"])");
        tactic = text("refine ",theorem,"joint (",source.witness,") ?_ ?_ ?_ ?_\n  · ",
            proof,"\n  · qsym_posterior_image\n  · qsym_posterior_image\n  intro t\n",
            "  refine ⟨",source.variance,", ?_, ?_⟩\n  · ",source.steps.replace("\n","\n    "),
            "\n  · ",image.steps.replace("\n","\n    "));
    }
    auto report = present(s,density,names,literal,tactic);
    if (!report.law.literal.length) return Report.init;
    if (scalar) report.law.leanType = "ℝ";
    else report.law.componentMeans = center;
    report.law.score = scalar ? "fun x => (x : ℝ)" : "fun x => x";
    report.law.mean = scalar ? center[0] : "(" ~ center.join(",") ~ (d == 1 ? ",)" : ")");
    report.law.error = "0";
    report.relation = relation;
    report.meanFromLaw = true;
    report.meanTactic = scalar ? "exact (reported γ ξ ρ).2" : "exact (reported γ ξ ρ).2 _";
    return report;
}

package Report gaussianPosterior(Arena a, FunctionResult result, string axis, bool marked) {
    auto b = result.bindings;
    if (b is null || result.scalarOnly || result.lowered || result.exhausted ||
        !b.integrateContinuous()) return Report.init;
    auto ty = outcomeType(result,marked);
    if (ty == TypeId.init) return Report.init;
    auto t = b.typePool.view(ty);
    auto scalar = t.kind == TypeKind.real_;
    if (!scalar && (t.kind != TypeKind.vector || !t.dimension.constant || !t.length ||
        t.length > 8 || b.typePool.view(t.fields[0]).kind != TypeKind.real_)) return Report.init;
    auto names = axis.split(",");
    if (names.length != (scalar ? 1 : t.length)) return Report.init;
    // Read the source in execution order. Keep all hidden coordinates
    // until after the likelihoods have been included.
    auto r = Reader(a,b);
    auto d = r.node(result.reduction.output.id);
    string[] proof = [marked ? "qsym_posterior" : "qsym_direct_posterior"];
    uint[] factors, depths;
    uint n;
    foreach (_; 0..96) {
        if (d.op == BoundOp.distributionAdd) {
            if (!marked) return Report.init;
            if (nullFailure(r,d.a)) { proof ~= "qsym_posterior_left"; d = r.node(d.b); }
            else if (nullFailure(r,d.b)) { proof ~= "qsym_posterior_right"; d = r.node(d.a); }
            else return Report.init;
        } else if (d.op == BoundOp.distributionScale) {
            proof ~= "qsym_posterior_factor";
            factors ~= d.a;
            depths ~= n;
            d = r.node(d.b);
        } else if (d.op == BoundOp.distributionBind) {
            auto p = r.node(d.a), k = r.node(d.b);
            if (n == 16 || p.op != BoundOp.distributionWeight ||
                r.node(p.b).op != BoundOp.distributionLebesgue ||
                r.node(p.a).op != BoundOp.lambda || k.op != BoundOp.lambda) return Report.init;
            proof ~= text("qsym_posterior_step z",n);
            factors ~= r.node(p.a).a;
            depths ~= ++n;
            d = r.node(k.a);
        } else break;
    }
    if (!n || d.op != BoundOp.distributionDirac ||
        (marked && r.node(d.a).op != BoundOp.distributionDirac)) return Report.init;
    auto info = shape(a,result,n);
    foreach (i,id; factors)
        if (!weight(info,id,depths[i])) return Report.init;
    if (!info.solve()) return Report.init;
    proof ~= "qsym_posterior_end";
    import std.algorithm : reverse;
    Form[] rows = new Form[names.length];
    auto tail = marked ? r.node(d.a).a : d.a;
    foreach (ref row; rows) {
        if (!scalar && r.node(tail).op != BoundOp.vectorCons) return Report.init;
        if (!r.affine(scalar ? tail : r.node(tail).a,n,row)) return Report.init;
        reverse(row.slope);
        if (!scalar) tail = r.node(tail).b;
    }
    if (!scalar && r.node(tail).op != BoundOp.vectorNil) return Report.init;
    return observe(info,rows,scalar,names,marked,proof.join("\n    "));
}
