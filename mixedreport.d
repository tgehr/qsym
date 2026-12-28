/// Loops and selections whose steps are linear images of normal draws.
module qsym.mixedreport;

import qsym.binding : BoundNode, BoundOp;
import qsym.endpointprofile : Shape;
import qsym.uniformreport : Interval, interval;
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
}

private struct Shift {
    Interval range;
    Rational factor;
}

package bool affineBranch(Arena a, FunctionResult result, uint id, out GaussianPlan plan) {
    Shift[] unused;
    return affinePlan!false(a,result,id,plan,unused);
}

// The endpoint proposal and the Gaussian reader use the same affine
// composition. Only the latter needs the original Gaussian proof text.
private bool affinePlan(bool endpoints)(Arena a, FunctionResult result, uint id,
        out GaussianPlan plan, out Shift[] shifts) {
    import std.string : replace;
    auto b = result.bindings;
    auto reader = Reader(a,b);
    BoundNode node(uint i) { return reader.node(i); }
    enum ns = "Distribution.Gaussian.Affine.";
    struct Row {
        Affine center;
        Rational variance;
        string proof;
        bool sampled;
        Shift[] shifts;
    }
    bool visit(uint current, uint depth, out Row row) {
        auto n = node(current);
        static if (endpoints) {
            Interval box;
            if (interval(a,b,current,box)) {
                row.center.slope = new Rational[depth];
                row.shifts ~= Shift(box,Rational(1));
                return true;
            }
        }
        if (n.op == BoundOp.distributionWeight) {
            if (node(n.a).op != BoundOp.lambda || node(n.b).op != BoundOp.distributionLebesgue)
                return false;
            Gaussian g;
            auto center = new Affine;
            if (!kernel(a,b,node(node(n.a).a),g,depth+1,center)) return false;
            static if (endpoints) row = Row(*center,g.variance);
            else row = Row(*center,g.variance,"apply " ~ ns ~
                "normal (by norm_num)\nintro z\nqsym_gauss_weight",true);
            return true;
        }
        if (n.op == BoundOp.distributionDirac) {
            if (b.typePool.view(b.type(b.at(n.a))).kind != TypeKind.real_ ||
                !reader.affine(n.a,depth,row.center)) return false;
            static if (!endpoints) row.proof = "apply " ~ ns ~ "point\n" ~
                "norm_num [Functions.castQR, Functions.castZQ, Functions.castNZ, Function1.apply] <;> ring_nf <;> rfl";
            return true;
        }
        if (n.op != BoundOp.distributionBind || node(n.b).op != BoundOp.lambda) return false;
        Row draw, body;
        if (!visit(n.a,depth,draw) || !visit(node(n.b).a,depth+1,body)) return false;
        auto c = body.center.slope[0];
        auto offset = drop(body.center);
        static if (endpoints) {
            row.shifts = body.shifts;
            if (!c.zero) foreach (step; draw.shifts)
                row.shifts ~= Shift(step.range,c*step.factor);
        } else row.proof = "refine " ~ ns ~ "realCompose " ~ formula(draw.center,depth) ~ " " ~ literal(draw.variance) ~
            " " ~ literal(c) ~ " " ~ formula(offset,depth) ~ " " ~ literal(body.variance) ~
            " (by norm_num) (by norm_num) (by ring) (by ring) ?_ ?_\n" ~
            "· " ~ draw.proof.replace("\n","\n  ") ~
            "\n· intro " ~ variable(depth) ~ "\n  " ~ body.proof.replace("\n","\n  ");
        row.center = combine(offset,draw.center,c);
        row.variance = body.variance + c*c*draw.variance;
        row.sampled = body.sampled || draw.sampled;
        return true;
    }
    Row row;
    if (!visit(id,0,row)) return false;
    static if (endpoints) shifts = row.shifts;
    plan = GaussianPlan(Gaussian(row.center.offset,row.variance),row.proof,row.sampled);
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

/// Propose the finite difference of a Gaussian primitive. Repeated
/// widths can share a binomial sum. The cell checker verifies this proposal.
package Shape smoothEndpoints(Arena a, FunctionResult result, string axis) {
    GaussianPlan plan;
    Shift[] shifts;
    if (!affinePlan!true(a,result,result.reduction.output.id,plan,shifts) ||
        plan.image.variance.zero || shifts.length <= 2 || shifts.length > 6) return Shape.init;
    auto location = plan.image.mean, variance = plan.image.variance;
    import std.algorithm : min, max;
    Interval[] boxes;
    foreach (s; shifts) {
        auto left = s.factor*s.range.lo, b = s.factor*s.range.hi;
        boxes ~= Interval(min(left,b),max(left,b));
    }
    return smoothExpression(location,variance,boxes,axis,true);
}

/// The endpoint syntax is shared by the cell comparison and the direct
/// smooth convolution rule. The latter need not expand the vertices.
package Shape smoothExpression(Rational location, Rational variance, Interval[] boxes,
        string axis, bool expand = false) {
    import qsym.splinereport : vertexSum;
    import std.array : join;
    import std.conv : text;
    auto scale = Rational(1)/Rational(2);
    foreach (box; boxes) {
        location = location+box.lo;
        scale = scale/box.width;
    }
    auto width = Rational(2)*variance;
    auto order = boxes.length-1;
    foreach (i; 0..order/2) scale = scale*width;
    string root = width.one ? "" : text("sqrt(",width,")");
    string prefix = scale.one ? "" : text(scale,"·");
    if ((order % 2) && root.length) prefix ~= root ~ "·";

    // E₀ = erf(x), E₁ = x E₀ + exp(-x²)/√π.
    // k Eₖ = x Eₖ₋₁ + Eₖ₋₂/2.
    Rational[] coefficients(bool bell) {
        Rational[] prev = [Rational(!bell)];
        Rational[] cur = [Rational(bell),Rational(!bell)];
        foreach (k; 2..order+1) {
            auto next = new Rational[k+1];
            foreach (i,q; prev) next[i] = q/Rational(2);
            foreach (i,q; cur) next[i+1] = next[i+1]+q;
            foreach (ref q; next) q = q/Rational(cast(long)k);
            prev = cur;
            cur = next;
        }
        return order ? cur : prev;
    }
    string polynomial(Rational[] cs, string x) {
        string[] terms;
        foreach_reverse (i,c; cs) if (!c.zero) {
            auto power = i == 1 ? x : text(x,"^",i);
            terms ~= !i ? c.toString : c.one ? power : text(c,"·",power);
        }
        if (!terms.length) return "";
        auto sum = terms.length == 1 ? terms[0] : "(" ~ terms.join("+") ~ ")";
        return sum == "1" ? "" : sum ~ "·";
    }
    auto p = coefficients(false), q = coefficients(true);
    string primitive(string z) {
        auto arg = root.length ? "(" ~ z ~ ")/" ~ root : z;
        auto x = "(" ~ arg ~ ")";
        return "(" ~ polynomial(p,x) ~ "erf" ~ x ~ "+" ~
            polynomial(q,x) ~ "exp(-" ~ x ~ "^2)/sqrt(π))";
    }
    auto offset = location.zero ? "" : location < Rational(0) ?
        "+" ~ (-location).toString : "-" ~ location.toString;
    auto pdf = prefix ~ vertexSum("@axis@" ~ offset,boxes,axis,&primitive);
    if (!expand) return Shape("(" ~ pdf ~ ")·λ[@axis@]",pdf);
    import qsym.realdata : Data;
    import qsym.endpointprofile : endpointSum = differences;
    Data fn(string name, Data t) { return Data.of(".fn",Data(name),t); }
    auto radical = fn(".sqrt",Data.number(width));
    auto mult = Data.number(scale);
    if ((order % 2) && root.length) mult = mult.times(radical);
    auto arg = Data.atom(0);
    if (root.length) arg = arg.over(radical);
    Data poly(Rational[] cs) {
        Data value = Data(".zero");
        foreach_reverse (c; cs) value = value.times(arg).plus(Data.number(c));
        return value;
    }
    auto square = Data.of(".pow",arg,Data("2"));
    auto bell = fn(".exp",square.negated).over(fn(".sqrt",fn(".pi",Data(".zero"))));
    auto kernel = poly(p).times(fn(".erf",arg)).plus(poly(q).times(bell));
    Data[] ws;
    foreach (b; boxes) ws ~= Data.number(b.width);
    return endpointSum(pdf,mult,Data.atom(0).minus(Data.number(location)),kernel,ws);
}
