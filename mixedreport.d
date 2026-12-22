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
    string massTactic;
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
    /// errorPair in DistributionErrorIntegral builds consecutive
    /// primitives of erf. Keep its coefficients in the two bases erf(x)
    /// and exp(-x²)/√π to avoid duplicating either previous expression.
    private string differences(Rational location, string axis, out string grouped) {
        import qsym.splinereport : vertexSum;
        import std.algorithm : min, max;
        import std.array : join;
        import std.conv : text;
        Interval[] boxes;
        auto scale = Rational(1)/Rational(2);
        foreach (s; shifts) {
            auto a = s.factor*s.range.lo, b = s.factor*s.range.hi;
            auto box = Interval(min(a,b),max(a,b));
            location = location+box.lo;
            boxes ~= box;
            scale = scale/box.width;
        }
        import std.algorithm : all;
        auto step = boxes[0].width;
        if (boxes.all!(w => w.width == step))
            grouped = text("Distribution.Smooth.groupLaw (",variance,") ",boxes.length,
                           " (",step,") (",location,")");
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
        return prefix ~ vertexSum("@axis@" ~ offset,boxes,axis,&primitive);
    }

    /// Repeated endpoint differences of the normal CDF. The scalar
    /// simplifier collects duplicate endpoints and common scale factors.
    string density(Rational location, string used, out string grouped) {
        // Only the two initial primitives have no recurrence. Keep the
        // direct scalar simplifier for those, the finite sum otherwise.
        if (shifts.length > 2) return differences(location,used,grouped);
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
MixedReport smoothReport(Arena a, FunctionResult result, string axis = null) {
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
    bool derive(uint id, uint depth, Rational slope, Family input, out Derivation out_) {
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
    string grouped;
    auto pdf = law.family.density(law.location.offset,axis,grouped);
    if (!pdf.length) return MixedReport.init;
    auto profile = law.family.lean ~ " " ~ literal(law.location.offset);
    auto literalLaw = grouped.length ? grouped : ns ~ "law " ~ profile;
    auto expand = grouped.length ? "qsym_shift_group " ~ profile ~ "\n" : "";
    auto output = Collected("(" ~ pdf ~ ")·λ[@axis@]","ℝ",literalLaw,"1",null,null,"0","1");
    output.density = pdf;
    return MixedReport(output,nested(expand ~ "qsym_uniform_eval\napply " ~ ns ~ "report\n" ~ law.proof),
                       nested(expand ~ "apply " ~ ns ~ "conserved"));
}

/// A linear image of conditionally Gaussian draws. Start with the actual
/// return form and eliminate draws in reverse binder order. Each earlier
/// variable keeps its coefficient, including every use through aliases.
package struct GaussianPlan {
    Gaussian image;
    string proof;
    bool singleton;
    bool sampled;
    Rational slope;
}

package bool affineBranch(Arena a, FunctionResult result, uint id, bool checked,
                          out GaussianPlan plan, bool state = false) {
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
    bool singleton;
    bool visit(uint current, uint depth, bool output, out Row row) {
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
        if (n.op == BoundOp.distributionWeight && !(output && checked)) {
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
            uint value = n.a;
            auto returned = node(value);
            if (output && checked) {
                if (returned.op != BoundOp.distributionDirac) return false;
                value = returned.a;
            } else if (output && returned.op == BoundOp.vectorCons && node(returned.b).op == BoundOp.vectorNil) {
                singleton = true;
                value = returned.a;
            }
            if (b.typePool.view(b.type(b.at(value))).kind != TypeKind.real_ ||
                !reader.affine(value,dimensions,row.center,false,&valueSlot)) return false;
            row.proof = "apply " ~ ns ~ "point\n" ~
                "norm_num [Functions.castQR, Functions.castZQ, Functions.castNZ, Function1.apply," ~
                " Tensor.consValue, Tensor.nilValue, Distribution.ImageEq.singleton, Option.map] <;> ring_nf <;> rfl";
            return true;
        }
        if (n.op != BoundOp.distributionBind || node(n.b).op != BoundOp.lambda) return false;
        Row draw, body;
        if (!visit(n.a,depth,false,draw) || !visit(node(n.b).a,depth+1,output,body)) return false;
        auto c = body.center.slope[0];
        auto offset = drop(body.center);
        auto rule = output && (checked || singleton) ? "compose " : "realCompose ";
        row.proof = "refine " ~ ns ~ rule ~ formula(draw.center,dimensions) ~ " " ~ literal(draw.variance) ~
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
    if (!visit(id,0,true,row)) return false;
    plan = GaussianPlan(Gaussian(row.center.offset,row.variance),row.proof,singleton,row.sampled);
    if (state) {
        plan.slope = row.center.slope[0];
        plan.proof = row.proof.replace(variable(0),"x");
    }
    return true;
}

private string gaussianLiteral(Gaussian image) {
    return "Distribution.Convolution.law (Distribution.Gaussian.pdf " ~
        literal(image.mean) ~ " " ~ literal(image.variance) ~ ")";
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

/// Keep the proof in the original order, but collect equal components and
/// common density factors for display. A zero coefficient in the affine map
/// produces an atom, not a zero-variance Gaussian density.
private MixedReport gaussianMixture(Arena a, FunctionResult result) {
    import qsym.ir : Session, Sort, Term;
    import qsym.realchoice : splitRealChoice;
    import qsym.simplify : simplify;
    import qsym.spec : Parameter;
    import qsym.text : Syntax;
    import std.string : replace;

    auto b = result.bindings;
    auto root = result.reduction.output;
    auto ty = b.typePool.view(b.type(root));
    if (ty.kind != TypeKind.distribution || b.typePool.view(ty.fields[0]).kind != TypeKind.real_)
        return MixedReport.init;
    struct Component { Gaussian image; Rational weight; }
    Component[] pieces;
    string proof;
    Rational mass;
    bool sampled;
    enum ns = "Distribution.BoundedModel.";
    string visit(uint id, Rational factor) {
        uint left, right;
        Rational c;
        if (splitRealChoice(a,b,id,left,right,c)) {
            if (right == uint.max) {
                proof ~= "\n  qsym_bounded_factor";
                auto law = visit(left,c*factor);
                if (!law.length) return null;
                return "(Distribution.scaleValue (some " ~ literal(c) ~ ") " ~ law ~ ")";
            }
            proof ~= "\n  qsym_bounded_join";
            auto l = visit(left,factor);
            if (!l.length) return null;
            auto r = visit(right,factor);
            if (!r.length) return null;
            return "(Distribution.addValue " ~ l ~ " " ~ r ~ ")";
        }
        GaussianPlan plan;
        if (!affineBranch(a,result,id,false,plan) || plan.singleton) return null;
        auto image = plan.image;
        sampled |= plan.sampled;
        proof ~= "\n  apply " ~ ns ~ (image.variance.zero ? "point" : "normal (by norm_num)") ~
            "\n  " ~ plan.proof.replace("\n","\n  ");
        mass = mass + factor;
        foreach (ref piece; pieces) if (piece.image == image) {
            piece.weight = piece.weight + factor;
            factor = Rational(0);
            break;
        }
        if (!factor.zero) pieces ~= Component(image,factor);
        if (image.variance.zero) return "(Distribution.diracValue (some " ~ literal(image.mean) ~ "))";
        return "(" ~ gaussianLiteral(image) ~ ")";
    }
    auto law = visit(root.id,Rational(1));
    if (!law.length || !sampled || !mass.one) return MixedReport.init;
    auto session = Session.open(), s = session.arena;
    struct Group { Rational variance; Term sum; }
    Group[] groups;
    string atoms, pdf;
    foreach (piece; pieces) {
        if (piece.image.variance.zero) {
            if (atoms.length) atoms ~= "+";
            if (!piece.weight.one) atoms ~= piece.weight.toString ~ "·";
            atoms ~= "δ" ~ literal(piece.image.mean) ~ "[@axis@]";
            continue;
        }
        auto term = s.mul(s.real_(piece.weight),gaussianBell(s,piece.image));
        bool found;
        foreach (ref group; groups) if (group.variance == piece.image.variance) {
            group.sum = s.add(group.sum,term);
            found = true;
            break;
        }
        if (!found) groups ~= Group(piece.image.variance,term);
    }
    auto display = atoms;
    if (groups.length) {
        auto value = s.real_(0);
        foreach (group; groups)
            value = s.add(value,s.div(group.sum,gaussianRoot(s,group.variance)));
        auto simplified = simplify(s,value);
        if (simplified.exhausted) return MixedReport.init;
        auto syntax = Syntax([Parameter("@axis@",Sort.real_)]);
        pdf = "(" ~ syntax.format(s,simplified.output) ~ ")";
        if (atoms.length) display ~= "+";
        display ~= pdf ~ "·λ[@axis@]";
    }
    auto output = Collected(display,"ℝ",law,"1",null,null,"0","1");
    if (!atoms.length) output.density = pdf;
    return MixedReport(output,"qsym_uniform_eval\n  apply " ~ ns ~ "sound" ~ proof,
                       "qsym_gaussian_mixture_mass");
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

package MixedReport affineGaussian(Arena a, FunctionResult result, bool checked, out bool singleton) {
    import std.string : replace;
    auto b = result.bindings;
    if (b is null || result.scalarOnly || result.lowered || result.exhausted ||
        b.context(result.reduction.output) != b.empty()) return MixedReport.init;
    GaussianPlan plan;
    if (!affineBranch(a,result,result.reduction.output.id,checked,plan)) {
        if (checked) return MixedReport.init;
        return gaussianMixture(a,result);
    }
    if (plan.image.variance.zero) {
        if (checked || plan.singleton || !plan.sampled) return MixedReport.init;
        return gaussianMixture(a,result);
    }
    singleton = plan.singleton;
    enum ns = "Distribution.Gaussian.Affine.";
    auto mode = checked ? "marked" : singleton ? "singleton" : "scalar";
    auto proof = (singleton ? "simp only [Readable.vector]\n  " : "") ~ "qsym_uniform_eval\n  apply " ~
        ns ~ mode ~ " (by norm_num)\n  " ~ plan.proof.replace("\n","\n  ");

    auto pdf = gaussianDensity(plan.image.mean,plan.image.variance);
    auto density = gaussianLiteral(plan.image);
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
        syntax.unfinished = true;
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

    // The signed sum is polynomial in the number of equal intervals.
    // The output coordinate must stay free under the new sum.
    import std.string : indexOf;
    foreach (n; [7, 70]) {
        string body, mean;
        foreach (i; 0..n) {
            import std.conv : text;
            mean ~= (i ? "+" : "") ~ text("u",i);
        }
        body = "weightD(λ(t:ℝ).exp(-(t-(" ~ mean ~ "))^2/4)/sqrt(4*π),lebesgueD())";
        foreach_reverse (i; 0..n) {
            import std.conv : text;
            body = text("bindD(weightD(λ(t:ℝ).[0≤t∧t≤1],lebesgueD()),λ(u",i,":ℝ).",body,")");
        }
        FunctionSyntax syntax;
        syntax.unfinished = true;
        auto r = smoothReport(a,syntax.run(a,body),"k");
        assert(r.law.literal.indexOf("groupLaw") >= 0);
        assert(r.law.density.indexOf("choose(") >= 0 && r.law.density.indexOf("k'") >= 0);
    }

    // Conditional Gaussian means may refer to several earlier draws, but
    // neither nonlinear phases nor arbitrary rescalings are probability laws
    // covered by this proof.
    MixedReport smooth(string mean, string normalizer = "sqrt(4*π)") {
        FunctionSyntax syntax;
        syntax.unfinished = true;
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
        syntax.unfinished = true;
        bool singleton;
        return affineGaussian(a,syntax.run(a,body),false,singleton);
    }
    auto law = regression("2*x0-x8+3");
    assert(law.law.literal == "Distribution.Convolution.law (Distribution.Gaussian.pdf (5) (22))");
    assert(!regression("x0*x8").tactic.length);
}

unittest {
    import qsym.functional : FunctionSyntax;
    import qsym.ir : Session;
    import std.algorithm : canFind;
    auto session = Session.open(), a = session.arena;
    enum prior = "weightD(λ(t:ℝ).exp(-(t-1)^2/4)/sqrt(4*π),lebesgueD())";
    MixedReport check(string branch, string factor = "1/3") {
        FunctionSyntax syntax;
        syntax.unfinished = true;
        bool singleton;
        auto term = "bindD(" ~ prior ~ ",λ(x:ℝ).addD(scaleD(" ~ factor ~ "," ~ branch ~
            "),scaleD(2/3,δ(x))))";
        return affineGaussian(a,syntax.run(a,term),false,singleton);
    }
    auto atom = check("δ((0:ℝ))");
    assert(atom.law.display.canFind("1/3·δ(0)[@axis@]") && !atom.law.density.length);
    auto conditional = check("weightD(λ(t:ℝ).exp(-(t-(2*x+1))^2/2)/sqrt(2*π),lebesgueD())");
    assert(conditional.law.literal.canFind("Distribution.Gaussian.pdf (3) (9)"));
    assert(conditional.law.density.length && conditional.massTactic.length);
    // An integrated source can itself be an affine image. The source's
    // variance and its dependence on earlier draws are both retained.
    auto nested = check("bindD(bindD(" ~ prior ~ ",λ(y:ℝ).δ(2*y+x)),λ(z:ℝ).δ(z-x))");
    assert(nested.law.literal.canFind("Distribution.Gaussian.pdf (2) (8)"));
    // A nonlinear return, missing mass or misnormalized draw cannot be
    // certified by the affine unit-mass rule.
    assert(!check("δ(x*x)").tactic.length);
    assert(!check("δ(2*x)","1/2").tactic.length);
    assert(!check("weightD(λ(t:ℝ).exp(-(t-x)^2/2)/sqrt(4*π),lebesgueD())").tactic.length);
}
