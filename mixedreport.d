module qsym.mixedreport;

import qsym.binding : BoundNode, BoundOp;
import qsym.collected : Collected;
import qsym.functional : FunctionResult;
import qsym.gaussianreport : Gaussian, returnsSum, weight, kernel;
import qsym.orbit : Reader;
import qsym.ir : Arena, Rational;
import qsym.types : TypeKind;
import qsym.uniformreport : Interval, interval;

@safe:

struct MixedReport {
    Collected law;
    string tactic;
}

private string density(Gaussian g, Interval u) {
    import qsym.ir : Builtin, Session, Sort;
    import qsym.simplify : simplify;
    import qsym.spec : Parameter;
    import qsym.text : Syntax;
    auto syntax = Syntax([Parameter("@axis@",Sort.real_)]);
    auto session = Session.open(), a = session.arena;
    auto z = a.variable(Sort.real_,0);
    auto height = a.real_((Rational(2)*u.width).inverse);
    auto width = a.call(Builtin.sqrtR,[a.real_(Rational(2)*g.variance)]);
    string endpoint(Rational t) {
        auto argument = a.div(a.sub(z,a.real_(g.mean+t)),width);
        auto value = a.mul(height,a.call(Builtin.erfR,[argument]));
        return syntax.format(a,simplify(a,value).output);
    }
    return "(" ~ endpoint(u.lo) ~ "-" ~ endpoint(u.hi) ~ ")";
}

/// Observe the sum in either sampling order. Only constant normalized
/// densities qualify, so the inner draw is independent of the outer draw.
MixedReport mixedReport(Arena a, FunctionResult result) {
    auto b = result.bindings;
    if (b is null || result.scalarOnly || result.lowered || result.exhausted)
        return MixedReport.init;
    auto d = result.reduction.output;
    auto ty = b.typePool.view(b.type(d));
    if (b.context(d) != b.empty() || ty.kind != TypeKind.distribution ||
        b.typePool.view(ty.fields[0]).kind != TypeKind.real_) return MixedReport.init;
    BoundNode node(uint id) { return b.node(b.at(id)); }
    auto first = b.node(d);
    if (first.op != BoundOp.distributionBind || node(first.b).op != BoundOp.lambda)
        return MixedReport.init;
    auto second = node(node(first.b).a);
    if (second.op != BoundOp.distributionBind || node(second.b).op != BoundOp.lambda ||
        !returnsSum(a,b,node(second.b).a)) return MixedReport.init;
    Gaussian g;
    Interval u;
    string tactic;
    if (weight(a,b,node(first.a),g) && interval(a,b,second.a,u))
        tactic = "qsym_gauss_uniform";
    else if (interval(a,b,first.a,u) && weight(a,b,node(second.a),g))
        tactic = "qsym_uniform_gauss";
    else return MixedReport.init;
    auto args = " (" ~ g.mean.toString ~ ") (" ~ g.variance.toString ~ ")" ~ u.arguments;
    auto pdf = density(g,u);
    auto law = Collected(pdf ~ "·λ[@axis@]","ℝ",
        "Distribution.Convolution.law (Distribution.Mixed.sumPdf" ~ args ~ ")",
        "1","fun x => (x : ℝ)",(g.mean+(u.lo+u.hi)/Rational(2)).toString,"0","1");
    law.density = pdf;
    return MixedReport(law,tactic ~ args);
}

private struct Shift {
    Interval range;
    Rational factor;
}

private struct Family {
    Rational variance;
    Shift[] shifts;
    string lean() {
        auto p = "(Distribution.Smooth.normal (" ~ variance.toString ~ ") (by norm_num))";
        foreach (step; shifts)
            p = "(Distribution.Smooth.slide " ~ p ~ step.range.arguments ~ " (" ~
                step.factor.toString ~ ") (by norm_num) (by norm_num))";
        return p;
    }
    /// Repeated endpoint differences of the normal CDF. The scalar
    /// simplifier collects duplicate endpoints and common scale factors.
    string density(Rational location) {
        import qsym.ir : Builtin, Session, Sort, Term;
        import qsym.simplify : simplify;
        import qsym.spec : Parameter;
        import qsym.text : Syntax;
        auto syntax = Syntax([Parameter("@axis@",Sort.real_)]);
        auto session = Session.open(), a = session.arena;
        auto width = a.call(Builtin.sqrtR,[a.real_(Rational(2)*variance)]);
        auto half = a.real_(Rational(1)/Rational(2));
        auto circle = a.call(Builtin.sqrtR,[a.call(Builtin.pi,[])]);
        Term primitive(Term z, uint order) {
            auto x = a.div(z,width);
            auto prev = a.call(Builtin.erfR,[x]);
            if (order == 1) return a.mul(half,prev);
            auto bell = a.div(a.call(Builtin.expR,[a.neg(a.pow(x,2))]),circle);
            auto cur = a.add(a.mul(x,prev),bell);
            foreach (k; 2..order) {
                auto next = a.div(a.add(a.mul(x,cur),a.mul(half,prev)),a.real_(k));
                prev = cur;
                cur = next;
            }
            return a.mul(half,a.mul(a.pow(width,order-1),cur));
        }
        auto axis = a.variable(Sort.real_,0);
        Term window(uint i, Rational offset) {
            if (!i) return primitive(a.sub(axis,a.real_(offset)),cast(uint)shifts.length);
            auto s = shifts[i-1];
            auto x = window(i-1,offset + s.factor*s.range.lo);
            auto y = window(i-1,offset + s.factor*s.range.hi);
            return a.div(a.sub(x,y),a.real_(s.factor*s.range.width));
        }
        auto value = simplify(a,window(cast(uint)shifts.length,location));
        return value.exhausted ? null : syntax.format(a,value.output);
    }
}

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

private struct Derivation {
    Affine location;
    Family family;
    string proof;
}

/// Read the actual bind tree without reassociating the probabilistic
/// program. A draw either supplies the density or translates a later one.
/// Both operations retain their own proof against the original bind.
MixedReport smoothReport(Arena a, FunctionResult result) {
    import std.string : replace;
    auto b = result.bindings;
    if (b is null || result.scalarOnly || result.lowered || result.exhausted)
        return MixedReport.init;
    auto d = result.reduction.output;
    auto ty = b.typePool.view(b.type(d));
    if (b.context(d) != b.empty() || ty.kind != TypeKind.distribution ||
        b.typePool.view(ty.fields[0]).kind != TypeKind.real_) return MixedReport.init;
    auto reader = Reader(a,b);
    BoundNode node(uint id) { return reader.node(id); }
    bool isReal(uint id) { return b.typePool.view(b.type(b.at(id))).kind == TypeKind.real_; }
    string nested(string body) { return body.replace("\n","\n  "); }
    enum ns = "Distribution.Smooth.";
    uint work = 64;
    bool derive(uint id, uint depth, Rational slope, Family input, out Derivation out_) {
        if (!work) return false;
        --work;
        auto n = node(id);
        auto shift = !slope.zero;
        if (shift) {
            out_.family = input;
            if (n.op == BoundOp.distributionDirac && isReal(n.a)) {
                if (!reader.affine(n.a,depth,out_.location)) return false;
                out_.location.offset = out_.location.offset*slope;
                foreach (ref q; out_.location.slope) q = q*slope;
                out_.proof = "apply " ~ ns ~ "Shifts.point\nring";
                return true;
            }
            Interval box;
            if (interval(a,b,id,box)) {
                // Each averaging step doubles the endpoint count.
                if (input.shifts.length >= 6) return false;
                out_.location.slope = new Rational[depth];
                out_.family.shifts ~= Shift(box,slope);
                out_.proof = "apply " ~ ns ~ "Shifts.uniform" ~ box.arguments ~ " " ~ literal(slope) ~
                    " (by norm_num) (by norm_num)\nqsym_uniform_weight" ~ box.arguments;
                return true;
            }
        } else if (n.op == BoundOp.distributionWeight &&
                   node(n.b).op == BoundOp.distributionLebesgue && node(n.a).op == BoundOp.lambda) {
            Gaussian g;
            if (!kernel(a,b,node(node(n.a).a),g,depth+1,&out_.location)) return false;
            out_.family.variance = g.variance;
            out_.proof = "apply " ~ ns ~ "HasLaw.normal " ~ literal(g.variance) ~
                " (by norm_num)\nintro z\nqsym_gauss_weight";
            return true;
        }
        if (n.op != BoundOp.distributionBind || node(n.b).op != BoundOp.lambda ||
            b.typePool.view(b.typePool.view(b.type(b.at(n.a))).fields[0]).kind != TypeKind.real_)
            return false;
        auto body = node(n.b).a;
        Derivation outer,inner;
        if (!shift && node(body).op == BoundOp.distributionDirac) {
            auto y = node(body).a;
            Affine map;
            if (!isReal(y) || !reader.affine(y,depth+1,map) || !map.slope[0].one ||
                !derive(n.a,depth,slope,input,outer)) return false;
            out_.family = outer.family;
            auto offset = drop(map);
            out_.location = combine(outer.location,offset);
            out_.proof = "refine " ~ ns ~ "HasLaw.translate " ~ formula(offset,depth) ~ " " ~
                formula(outer.location,depth) ~ " (by ring) ?_ ?_\n· " ~ nested(outer.proof) ~
                "\n· intro z\n  norm_num [Functions.castQR, Functions.castZQ, Functions.castNZ," ~
                " Function1.apply, Option.map] <;> ring";
            return true;
        }
        if (!derive(body,depth+1,slope,input,inner)) return false;
        auto factor = inner.location.slope[0];
        if (factor.zero || !derive(n.a,depth,factor,inner.family,outer)) return false;
        auto offset = drop(inner.location);
        out_.family = outer.family;
        out_.location = combine(outer.location,offset);
        auto rule = shift ? "Shifts.bind (q := " : "HasLaw.bind (p := ";
        out_.proof = "refine " ~ ns ~ rule ~ inner.family.lean ~ ") " ~ literal(factor) ~ " " ~
            formula(offset,depth) ~ " " ~ formula(outer.location,depth) ~ " (by ring) ?_ ?_\n· " ~
            nested(outer.proof) ~ "\n· intro " ~ variable(depth) ~ "\n  " ~ nested(inner.proof);
        return true;
    }
    Derivation law;
    if (!derive(d.id,0,Rational(0),Family.init,law) || !law.family.shifts.length)
        return MixedReport.init;
    auto pdf = law.family.density(law.location.offset);
    if (!pdf.length) return MixedReport.init;
    auto literalLaw = "Distribution.Smooth.law " ~ law.family.lean ~ " " ~ literal(law.location.offset);
    auto output = Collected("(" ~ pdf ~ ")·λ[@axis@]","ℝ",literalLaw,"1",null,null,"0","1");
    output.density = pdf;
    return MixedReport(output,nested("qsym_uniform_eval\napply " ~ ns ~ "report\n" ~ law.proof));
}

/// A linear image of conditionally Gaussian draws. Start with the actual
/// return form and eliminate draws in reverse binder order. Each earlier
/// variable keeps its coefficient, including every use through aliases.
package MixedReport affineGaussian(Arena a, FunctionResult result, bool checked, out bool singleton) {
    import qsym.ir : Builtin, Session, Sort;
    import qsym.simplify : simplify;
    import qsym.spec : Parameter;
    import qsym.text : Syntax;
    import std.string : replace;
    auto b = result.bindings;
    if (b is null || result.scalarOnly || result.lowered || result.exhausted ||
        b.context(result.reduction.output) != b.empty()) return MixedReport.init;
    auto reader = Reader(a,b);
    BoundNode node(uint i) { return reader.node(i); }
    struct Draw { Affine center; Rational variance; }
    Draw[] draws;
    auto n = b.node(result.reduction.output);
    while (n.op == BoundOp.distributionBind) {
        auto x = node(n.a), k = node(n.b);
        if (x.op != BoundOp.distributionWeight || k.op != BoundOp.lambda ||
            node(x.a).op != BoundOp.lambda || node(x.b).op != BoundOp.distributionLebesgue) return MixedReport.init;
        Gaussian g;
        auto center = new Affine;
        if (!kernel(a,b,node(node(x.a).a),g,cast(uint)draws.length+1,center)) return MixedReport.init;
        draws ~= Draw(*center,g.variance);
        n = node(k.a);
    }
    if (!draws.length || n.op != BoundOp.distributionDirac) return MixedReport.init;
    uint value = n.a;
    auto returned = node(value);
    if (checked) {
        if (returned.op != BoundOp.distributionDirac) return MixedReport.init;
        value = returned.a;
    } else if (returned.op == BoundOp.vectorCons && node(returned.b).op == BoundOp.vectorNil) {
        singleton = true;
        value = returned.a;
    }
    Affine form;
    if (b.typePool.view(b.type(b.at(value))).kind != TypeKind.real_ ||
        !reader.affine(value,cast(uint)draws.length,form)) return MixedReport.init;

    enum ns = "Distribution.Gaussian.Affine.";
    auto rule = checked || singleton ? "step " : "realStep ";
    string proof = "apply " ~ ns ~ "point\n" ~
        "norm_num [Functions.castQR, Functions.castZQ, Functions.castNZ, Function1.apply," ~
        " Tensor.consValue, Tensor.nilValue, Distribution.ImageEq.singleton, Option.map] <;> ring_nf <;> rfl";
    Rational variance;
    foreach_reverse (index, draw; draws) {
        auto i = cast(uint)index;
        auto c = form.slope[0];
        auto offset = drop(form);
        proof = "refine " ~ ns ~ rule ~ formula(draw.center,i) ~ " " ~ literal(draw.variance) ~ " " ~
            literal(c) ~ " " ~ formula(offset,i) ~ " " ~ literal(variance) ~
            " (by norm_num) (by norm_num) (by ring) (by ring) ?_ ?_\n" ~
            "· intro z\n  qsym_gauss_weight\n" ~
            "· intro " ~ variable(i) ~ "\n  " ~ proof.replace("\n","\n  ");
        form = combine(offset,draw.center,c);
        variance = variance + c*c*draw.variance;
        if (variance.words > 128 || form.offset.words > 128) return MixedReport.init;
    }
    if (variance.zero) return MixedReport.init;
    auto mode = checked ? "marked" : singleton ? "singleton" : "scalar";
    proof = (singleton ? "simp only [Readable.vector]\n  " : "") ~ "qsym_uniform_eval\n  apply " ~ ns ~ mode ~ " (by norm_num)\n  " ~
        proof.replace("\n","\n  ");

    auto session = Session.open(), s = session.arena;
    auto z = s.sub(s.variable(Sort.real_,0),s.real_(form.offset));
    auto width = s.real_(Rational(2)*variance);
    auto bell = s.call(Builtin.expR,[s.div(s.neg(s.pow(z,2)),width)]);
    auto root = s.call(Builtin.sqrtR,[s.mul(width,s.call(Builtin.pi,[]))]);
    auto simplified = simplify(s,s.div(bell,root));
    if (simplified.exhausted) return MixedReport.init;
    auto syntax = Syntax([Parameter("@axis@",Sort.real_)]);
    auto pdf = "(" ~ syntax.format(s,simplified.output) ~ ")";
    auto density = "Distribution.Convolution.law (Distribution.Gaussian.pdf " ~
        literal(form.offset) ~ " " ~ literal(variance) ~ ")";
    if (singleton) density = "Distribution.ImageEq.image Distribution.ImageEq.singleton (" ~ density ~ ")";
    auto law = Collected(pdf ~ "·λ[@axis@]",singleton ? "(Fin 1 → ℝ)" : "ℝ",
        density,"1",null,null,"0","1");
    if (!singleton) law.density = pdf;
    return MixedReport(law,proof);
}

unittest {
    import qsym.functional : FunctionSyntax;
    import qsym.ir : Session;
    auto session = Session.open(), a = session.arena;
    MixedReport sum(string left, string right, string output = "x+y") {
        FunctionSyntax syntax;
        string draw(string f) { return "weightD(λ(t:ℝ)." ~ f ~ ",lebesgueD())"; }
        auto input = "bindD(" ~ draw(left) ~ ",λ(x:ℝ).bindD(" ~ draw(right) ~
            ",λ(y:ℝ).δ(" ~ output ~ ")))";
        return mixedReport(a,syntax.run(a,input));
    }
    enum normal = "exp(-(t-1)^2/4)/sqrt(4*π)";
    enum uniform = "[-1≤t∧t≤2]*(1/3:ℝ)";
    auto forward = sum(normal,uniform);
    auto reverse = sum(uniform,normal,"y+x");
    assert(forward.tactic == "qsym_gauss_uniform (1) (2) (-1) (2)");
    assert(reverse.tactic == "qsym_uniform_gauss (1) (2) (-1) (2)");
    assert(forward.law.display == reverse.law.display && forward.law.mean == "3/2");
    assert(forward.law.display == "(1/6·erf(@axis@·(1/2))-1/6·erf(@axis@·(1/2)-3/2))·λ[@axis@]");
    assert(!sum(normal,uniform,"x+x").tactic.length);
    assert(!sum(normal,uniform,"x*y").tactic.length);
    assert(!sum(normal,"[x≤t∧t≤x+1]*(1:ℝ)").tactic.length);
    assert(!sum(uniform,"exp(-(t-x)^2/4)/sqrt(4*π)").tactic.length);
    assert(!sum(normal,"[-1≤t∧t≤2]*(1/2:ℝ)").tactic.length);
    assert(!sum("exp(-(t-1)^2/4)/sqrt(2*π)",uniform).tactic.length);

    // Conditional Gaussian means may refer to several earlier draws, but
    // neither nonlinear phases nor arbitrary rescalings are probability laws
    // covered by this proof.
    MixedReport smooth(string mean, string normalizer = "sqrt(4*π)") {
        FunctionSyntax syntax;
        auto draw = "weightD(λ(t:ℝ)." ~ uniform ~ ",lebesgueD())";
        auto kernel = "weightD(λ(t:ℝ).exp(-(t-(" ~ mean ~ "))^2/4)/" ~ normalizer ~ ",lebesgueD())";
        auto input = "bindD(" ~ draw ~ ",λ(x:ℝ).bindD(" ~ draw ~ ",λ(y:ℝ)." ~ kernel ~ "))";
        return smoothReport(a,syntax.run(a,input));
    }
    auto shifted = smooth("3*x-2*y+1");
    assert(shifted.tactic.length && shifted.law.mass == "1");
    assert(!smooth("x*y").tactic.length);
    assert(!smooth("x+y", "sqrt(2*π)").tactic.length);
}

unittest {
    import qsym.functional : FunctionSyntax;
    import qsym.ir : Session;
    import std.conv : text;
    auto session = Session.open(), a = session.arena;
    MixedReport regression(string phase) {
        // Both the oldest and newest coordinates enter the conditional
        // mean. The covariance from using x0 twice must be retained.
        auto body = "δ(x0+x9)";
        foreach_reverse (i; 0..10) {
            auto mean = i == 9 ? phase : "1";
            body = text("bindD(weightD(λ(t:ℝ).exp(-(t-(",mean,"))^2/4)/sqrt(4*π),",
                "lebesgueD()),λ(x",i,":ℝ).",body,")");
        }
        FunctionSyntax syntax;
        bool singleton;
        return affineGaussian(a,syntax.run(a,body),false,singleton);
    }
    auto law = regression("2*x0-x8+3");
    assert(law.law.literal == "Distribution.Convolution.law (Distribution.Gaussian.pdf (5) (22))");
    assert(!regression("x0*x8").tactic.length);
}
