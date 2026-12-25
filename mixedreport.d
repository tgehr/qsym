/// Loops and selections whose steps are linear images of normal draws.
module qsym.mixedreport;

import qsym.binding : BoundNode, BoundOp;
import qsym.functional : FunctionResult;
import qsym.gaussianreport : Gaussian, kernel;
import qsym.orbit : Reader;
import qsym.ir : Arena, Rational;
import qsym.types : TypeKind;

@safe:

private alias Affine = Reader.AffineForm!0;
private string literal(Rational x) { return "(" ~ x.toString ~ ")"; }
private string variable(uint depth) {
    import std.conv : to;
    return "u" ~ to!string(depth);
}
private string formula(Affine line, uint depth) {
    string term;
    foreach (i; 0..depth) if (!line.slope[i].zero)
        term ~= (term.length ? "+" : "") ~ literal(line.slope[i]) ~ "*" ~ variable(depth-i-1);
    if (!line.offset.zero || !term.length) term ~= (term.length ? "+" : "") ~ literal(line.offset);
    return "(" ~ term ~ ")";
}
// Coordinates are in reverse binder order. Preserve the input
// forms for printing the two proof terms independently.
private Affine combine(Affine outer, Affine inner, Rational scale = Rational(1)) {
    assert(outer.slope.length == inner.slope.length);
    auto result = Affine(outer.offset + inner.offset*scale, new Rational[outer.slope.length]);
    foreach (i, ref c; result.slope) c = outer.slope[i] + inner.slope[i]*scale;
    return result;
}
private Affine drop(Affine line) {
    return Affine(line.offset,line.slope[1..$]);
}

/// A linear image of conditionally Gaussian draws. Start with the actual
/// return form and eliminate draws in reverse binder order. Each earlier
/// variable keeps its coefficient, including every use through aliases.
package struct GaussianPlan {
    Gaussian image;
    string proof;
    bool sampled;
    Rational slope;
}

package bool affineBranch(Arena a, FunctionResult result, uint id, out GaussianPlan plan, bool state = false) {
    import qsym.randomwalkchecked : Walk;
    import std.string : replace;
    auto b = result.bindings;
    auto reader = Reader(a,b);
    BoundNode node(uint i) { return reader.node(i); }
    auto w = Walk(a,b);
    auto ns = state ? "Distribution.Gaussian.Walk." : "Distribution.Gaussian.Affine.";
    struct Row {
        Affine center;
        Rational variance;
        string proof;
        bool sampled;
    }
    bool visit(uint current, uint depth, out Row row) {
        // The state is an extra affine coordinate outside the local draws.
        // Its counter and recursive function are never affine coordinates.
        uint coordinate(uint i, uint live) {
            if (state && w.parameter(i,live)) return live;
            auto t = node(i);
            return t.op == BoundOp.variable && t.data < live ? t.data : uint.max;
        }
        uint valueSlot(uint i) { return coordinate(i,depth); }
        uint scoreSlot(uint i) { return coordinate(i,depth+1); }
        auto dimensions = depth + state;
        auto n = node(current);
        if (n.op == BoundOp.distributionWeight) {
            if (node(n.a).op != BoundOp.lambda || node(n.b).op != BoundOp.distributionLebesgue)
                return false;
            Gaussian g;
            auto center = new Affine;
            if (!kernel(a,b,node(node(n.a).a),g,dimensions+1,center,&scoreSlot)) return false;
            row = Row(*center,g.variance,"apply " ~ ns ~
                "normal (by norm_num)\nintro z\nqsym_gauss_weight",true);
            return true;
        }
        if (n.op == BoundOp.distributionDirac) {
            if (b.typePool.view(b.type(b.at(n.a))).kind != TypeKind.real_ ||
                !reader.affine(n.a,dimensions,row.center,false,&valueSlot)) return false;
            row.proof = "apply " ~ ns ~ "point\n" ~
                "norm_num [Functions.castQR, Functions.castZQ, Functions.castNZ, Function1.apply] <;> ring_nf <;> rfl";
            return true;
        }
        if (n.op != BoundOp.distributionBind || node(n.b).op != BoundOp.lambda) return false;
        Row draw, body;
        if (!visit(n.a,depth,draw) || !visit(node(n.b).a,depth+1,body)) return false;
        auto c = body.center.slope[0];
        auto offset = drop(body.center);
        row.proof = "refine " ~ ns ~ "realCompose " ~ formula(draw.center,dimensions) ~ " " ~ literal(draw.variance) ~
            " " ~ literal(c) ~ " " ~ formula(offset,dimensions) ~ " " ~ literal(body.variance) ~
            " (by norm_num) (by norm_num) (by ring) (by ring) ?_ ?_\n" ~
            "· " ~ draw.proof.replace("\n","\n  ") ~
            "\n· intro " ~ variable(dimensions) ~ "\n  " ~ body.proof.replace("\n","\n  ");
        row.center = combine(offset,draw.center,c);
        row.variance = body.variance + c*c*draw.variance;
        row.sampled = body.sampled || draw.sampled;
        return true;
    }
    Row row;
    if (!visit(id,0,row)) return false;
    plan = GaussianPlan(Gaussian(row.center.offset,row.variance),row.proof,row.sampled);
    if (state) {
        plan.slope = row.center.slope[0];
        plan.proof = row.proof.replace(variable(0),"x");
    }
    return true;
}

private auto gaussianBell(Arena s, Gaussian image) {
    import qsym.ir : Builtin, Sort;
    auto z = s.sub(s.variable(Sort.real_,0),s.real_(image.mean));
    auto width = s.real_(Rational(2)*image.variance);
    return s.call(Builtin.expR,[s.div(s.neg(s.pow(z,2)),width)]);
}

private auto gaussianRoot(Arena s, Rational variance) {
    import qsym.ir : Builtin;
    auto width = s.real_(Rational(2)*variance);
    return s.call(Builtin.sqrtR,[s.mul(width,s.call(Builtin.pi,[]))]);
}

/// Constant Gaussian parameters have the same presentation after
/// solving a recurrence as after reducing the finite bind tree.
package string gaussianDensity(Rational mean, Rational variance) {
    import qsym.gaussianreport : density;
    import qsym.ir : Session, Sort;
    import qsym.simplify : simplify;
    import qsym.spec : Parameter;
    import qsym.text : Syntax;
    auto image = Gaussian(mean,variance);
    auto session = Session.open(), s = session.arena;
    auto simplified = simplify(s,s.div(gaussianBell(s,image),gaussianRoot(s,variance)));
    if (simplified.exhausted) return density(mean,variance);
    auto syntax = Syntax([Parameter("@axis@",Sort.real_)]);
    return "(" ~ syntax.format(s,simplified.output) ~ ")";
}
