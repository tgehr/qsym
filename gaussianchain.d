module qsym.gaussianchain;

import qsym.binding : BoundOp;
import qsym.collected : Collected, outcomeType;
import qsym.functional : FunctionResult;
import qsym.gaussianreport : square;
import qsym.ir : Arena, Builtin, Op, Rational, Session, Sort, Term;
import qsym.orbit : Reader;
import qsym.report : Report;
import qsym.types : TypeId, TypeKind;
import std.array : join, split;
import std.conv : text;

@safe:

/// Sum the quadratic forms from the draw kernels and likelihoods. All
/// constant multipliers must be strictly positive. The final normalizer
/// is checked in Lean by comparing the source and target at the origin.
package struct Information {
    Reader r;
    Rational[][] precision;
    Rational[] linear;

    bool factor(uint id, uint depth, uint limit = 64) {
        if (!limit || !r.budget) return false;
        --r.budget;
        auto n = r.node(id);
        if (n.op == BoundOp.scalar) {
            Rational q; int k;
            return square(r.a,n.data,q,k,r.budget);
        }
        if (n.op != BoundOp.primitive) return false;
        auto op = r.a.view(r.a.at(n.data));
        if (op.op == Op.mul)
            return factor(n.a,depth,limit-1) && factor(n.b,depth,limit-1);
        if (op.op != Op.builtin || op.value != Builtin.expR) return false;
        return exponent(n.a,depth,Rational(1),limit-1);
    }

    bool exponent(uint id, uint depth, Rational c, uint limit) {
        if (!limit || !r.budget || c.words > 96) return false;
        --r.budget;
        auto n = r.node(id);
        // Keep both linear and cross terms when the exponent is
        // expanded. A product contributes the symmetric part of the
        // outer product to the precision matrix.
        Reader.AffineForm!0 f, g;
        if (n.op == BoundOp.primitive && r.a.view(r.a.at(n.data)).op == Op.add)
            return exponent(n.a,depth,c,limit-1) && exponent(n.b,depth,c,limit-1);
        if (n.op == BoundOp.primitive && r.a.view(r.a.at(n.data)).op == Op.mul) {
            Rational d;
            if (r.constant(n.b,d)) return exponent(n.a,depth,c*d,limit-1);
            if (r.constant(n.a,d)) return exponent(n.b,depth,c*d,limit-1);
            if (!r.affine(n.a,depth,f) || !r.affine(n.b,depth,g)) return false;
        } else if (n.op == BoundOp.primitive && r.a.view(r.a.at(n.data)).op == Op.pow) {
            if (r.a.view(r.a.at(n.data)).value != 2 || !r.affine(n.a,depth,f)) return false;
            g = f;
        } else {
            if (!r.affine(id,depth,f)) return false;
            g.offset = Rational(1);
            g.slope = new Rational[depth];
        }
        return product(f,g,c,depth);
    }

    bool product(ref Reader.AffineForm!0 f, ref Reader.AffineForm!0 g, Rational c, uint depth) {
        foreach (uint i; 0..depth) {
            auto a = c*f.slope[depth-1-i], b = c*g.slope[depth-1-i];
            linear[i] = linear[i]+a*g.offset+b*f.offset;
            if (linear[i].words > 96) return false;
            foreach (uint j; 0..depth) {
                precision[i][j] = precision[i][j]-a*g.slope[depth-1-j]-b*f.slope[depth-1-j];
                if (precision[i][j].words > 96) return false;
            }
        }
        return true;
    }

    // Complete squares from the innermost integral out. A positive
    // precision pivot is necessary and sufficient at each step. Store
    // the resulting conditional coefficients in the lower triangle.
    bool solve() {
        foreach_reverse (i; 0..precision.length) {
            auto p = precision[i][i];
            if (p <= Rational(0)) return false;
            linear[i] = linear[i]/p;
            precision[i][i] = p.inverse;
            foreach (j; 0..i) {
                auto slope = -precision[i][j]/p;
                if (slope.words > 96) return false;
                linear[j] = linear[j]-precision[j][i]*linear[i];
                precision[i][j] = slope;
                foreach (k; 0..i) {
                    precision[k][j] = precision[k][j]+precision[k][i]*slope;
                    if (precision[k][j].words > 96) return false;
                }
            }
            if (linear[i].words > 96) return false;
        }
        return true;
    }

    Term density(Arena s, uint[] order) {
        auto scale = s.real_(1), exponent = s.real_(0), pi = s.call(Builtin.pi,[]);
        foreach (i,j0; order) {
            auto residual = s.variable(Sort.real_,j0);
            foreach (j; 0..i) if (!precision[i][j].zero)
                residual = s.sub(residual,s.mul(s.real_(precision[i][j]),s.variable(Sort.real_,order[j])));
            residual = s.sub(residual,s.real_(linear[i]));
            auto width = s.real_(Rational(2)*precision[i][i]);
            scale = s.div(scale,s.call(Builtin.sqrtR,[s.mul(width,pi)]));
            exponent = s.sub(exponent,s.div(s.pow(residual,2),width));
        }
        return s.mul(scale,s.call(Builtin.expR,[exponent]));
    }

    string mean(uint i) {
        auto center = linear[i].toString;
        foreach (j; 0..i) if (!precision[i][j].zero)
            center ~= text(" + (",precision[i][j],")*z",j);
        return center;
    }

    string draw(uint i, string body) {
        return text("Distribution.bindValue (Distribution.Convolution.law (Distribution.Gaussian.pdf (",
            mean(i),") (",precision[i][i],"))) (some fun z",i," => ",body,")");
    }

    // The return value must contain all coordinates exactly once.
    string point(uint id, out uint[] order) {
        auto row = r.node(id);
        auto n = cast(uint)linear.length;
        order = new uint[n];
        order[] = uint.max;
        string[] points;
        foreach (uint i; 0..n) {
            if (row.op != BoundOp.vectorCons) return null;
            auto x = r.node(row.a);
            if (x.op != BoundOp.variable || x.data >= n) return null;
            auto j = n-1-x.data;
            if (order[j] != uint.max) return null;
            order[j] = i;
            points ~= text("z",j);
            row = r.node(row.b);
        }
        if (row.op != BoundOp.vectorNil) return null;
        return text("some (Distribution.Presentation.dirac ![",points.join(", "),"])");
    }
}

package Report present(Arena s, Term pdf, string[] names, string literal, string proof) {
    import qsym.simplify : simplify;
    import qsym.spec : Parameter;
    import qsym.text : Syntax;
    Parameter[] params;
    string[] measures;
    foreach (name; names) {
        params ~= Parameter(name,Sort.real_);
        measures ~= "λ[" ~ name ~ "]";
    }
    auto simplified = simplify(s,pdf);
    if (simplified.exhausted) return Report.init;
    Collected law;
    law.leanType = text("(Fin ",names.length," → ℝ)");
    law.literal = literal;
    law.display = "(" ~ Syntax(params).format(s,simplified.output) ~ ")·" ~ measures.join("·");
    return Report(law,"Normalized",proof);
}

package Information shape(Arena a, FunctionResult result, uint count) {
    Information info;
    info.r = Reader(a,result.bindings);
    info.linear = new Rational[count];
    info.precision = new Rational[][](count,count);
    return info;
}

/// A choice can occur after any prefix of the chain. Resolve the
/// conditional means in the original scope. Branches retain the shared
/// draws in both the proof and the literal. Only the printed density
/// collects repeated summands and their constant coefficients.
private Report mixture(Arena a, FunctionResult result, string[] names) {
    import qsym.gaussianreport : Gaussian, kernel;
    import std.array : replace;
    auto n = cast(uint)names.length;
    auto info = shape(a,result,n);
    auto session = Session.open(), s = session.arena;
    struct Part { Term pdf; Rational weight; }
    Part[] parts;
    struct Answer { string literal, proof; Rational mass; }
    uint fuel = 256;
    bool branched;
    bool visit(uint id, uint i, Rational weight, uint depth, out Answer out_) {
        if (!fuel || depth > 64 || weight.words > 96) return false;
        --fuel;
        auto d = info.r.node(id);
        Answer left,right;
        if (d.op == BoundOp.distributionAdd) {
            branched = true;
            if (!visit(d.a,i,weight,depth+1,left) || !visit(d.b,i,weight,depth+1,right)) return false;
            out_.mass = left.mass+right.mass;
            out_.literal = text("Distribution.addValue (",left.literal,") (",right.literal,")");
            out_.proof = text("apply Distribution.Gaussian.Chain.branch (",left.mass,") (",right.mass,") (by norm_num)",
                "\n· ",left.proof.replace("\n","\n  "),"\n· ",right.proof.replace("\n","\n  "));
        } else if (d.op == BoundOp.distributionScale) {
            Rational c;
            if (!info.r.constant(d.a,c) || c <= Rational(0) ||
                !visit(d.b,i,weight*c,depth+1,left)) return false;
            out_.mass = left.mass*c;
            out_.literal = text("Distribution.scaleValue (some (",c,")) (",left.literal,")");
            out_.proof = text("apply Distribution.Gaussian.Chain.choose (",left.mass,") (by qsym_chain_simp) (by norm_num)\n",left.proof);
        } else if (d.op == BoundOp.distributionBind) {
            auto p = info.r.node(d.a), k = info.r.node(d.b);
            Gaussian g;
            auto center = new Reader.AffineForm!0;
            if (i >= n || p.op != BoundOp.distributionWeight ||
                info.r.node(p.b).op != BoundOp.distributionLebesgue ||
                info.r.node(p.a).op != BoundOp.lambda || k.op != BoundOp.lambda ||
                !kernel(a,result.bindings,info.r.node(info.r.node(p.a).a),g,i+1,center)) return false;
            info.linear[i] = center.offset;
            info.precision[i][i] = g.variance;
            foreach (j; 0..i) info.precision[i][j] = center.slope[i-1-j];
            if (!visit(k.a,i+1,weight,depth+1,left)) return false;
            out_.mass = left.mass;
            out_.literal = info.draw(i,left.literal);
            out_.proof = text("qsym_chain_draw z",i,"\n",left.proof);
        } else {
            if (d.op != BoundOp.distributionDirac || i != n) return false;
            out_.mass = Rational(1);
            out_.proof = "qsym_chain_leaf";
            uint[] order;
            out_.literal = info.point(d.a,order);
            if (!out_.literal.length) return false;
            auto term = info.density(s,order);
            foreach (ref p; parts) if (p.pdf == term) {
                p.weight = p.weight+weight;
                return p.weight.words <= 96;
            }
            parts ~= Part(term,weight);
        }
        return out_.mass.words <= 96;
    }
    Answer output;
    if (!visit(result.reduction.output.id,0,Rational(1),0,output) || !branched || !output.mass.one)
        return Report.init;
    auto density = s.real_(0);
    foreach (p; parts) density = s.add(density,s.mul(s.real_(p.weight),p.pdf));
    return present(s,density,names,output.literal,"qsym_chain_mixture\n  " ~ output.proof.replace("\n","\n  "));

}

/// A normalized triangular Gaussian density. Each row can use earlier
/// coordinates in its mean and in any number of noisy observations.
/// A permutation of the returned coordinates only renames the axes.
package Report gaussianChain(Arena a, FunctionResult result, string axis) {
    auto b = result.bindings;
    auto ty = outcomeType(result,false);
    if (ty == TypeId.init || !b.integrateContinuous()) return Report.init;
    auto t = b.typePool.view(ty);
    if (t.kind != TypeKind.vector || !t.dimension.constant || t.length < 2 || t.length > 32 ||
        b.typePool.view(t.fields[0]).kind != TypeKind.real_) return Report.init;
    auto names = axis.split(",");
    auto count = cast(uint)t.length;
    if (names.length != count) return Report.init;
    auto info = shape(a,result,count);
    auto d = b.node(result.reduction.output);
    uint n;
    string[] proof = ["qsym_chain"];
    while (d.op == BoundOp.distributionBind || d.op == BoundOp.distributionScale) {
        if (d.op == BoundOp.distributionScale) {
            if (!info.factor(d.a,n)) return Report.init;
            d = info.r.node(d.b);
            proof ~= "qsym_chain_factor";
        } else {
            auto p = info.r.node(d.a), k = info.r.node(d.b);
            if (n == count || p.op != BoundOp.distributionWeight ||
                info.r.node(p.b).op != BoundOp.distributionLebesgue ||
                info.r.node(p.a).op != BoundOp.lambda || k.op != BoundOp.lambda ||
                !info.factor(info.r.node(p.a).a,n+1)) return Report.init;
            proof ~= text("qsym_chain_step z",n);
            ++n;
            d = info.r.node(k.a);
        }
    }
    if (d.op == BoundOp.distributionAdd) return mixture(a,result,names);
    if (d.op != BoundOp.distributionDirac || n != count || !info.solve()) return Report.init;
    uint[] order;
    auto literal = info.point(d.a,order);
    if (!literal.length) return Report.init;
    foreach_reverse (i; 0..count) literal = info.draw(i,literal);
    proof ~= "qsym_chain_point";
    auto session = Session.open();
    return present(session.arena,info.density(session.arena,order),names,literal,proof.join("\n  "));
}

unittest {
    import qsym.functional : FunctionSyntax;
    auto session = Session.open(), a = session.arena;
    Report conditional(string weight, string result = "(y,x)") {
        FunctionSyntax syntax;
        auto expr = "bindD(weightD(λ(t:ℝ).exp(-t^2/2)/sqrt(2*π),lebesgueD()),λ(x:ℝ)." ~
            "bindD(weightD(λ(t:ℝ).exp(-(t-x)^2/2)/sqrt(2*π),lebesgueD()),λ(y:ℝ)." ~
            "scaleD(" ~ weight ~ ",δ(" ~ result ~ "))))";
        return gaussianChain(a,syntax.run(a,expr),"y,x");
    }
    auto posterior = conditional("exp(-(y-3)^2/2)");
    assert(posterior.law.display ==
        "(sqrt(3·π)⁻¹·sqrt(π)⁻¹·(3/2)·exp(-3/4·(x-1)^2-(y-x·(1/2)-3/2)^2))·λ[y]·λ[x]",
        posterior.law.display);
    assert(conditional("exp(3*y-y^2/2)").law.literal == posterior.law.literal);
    assert(conditional("exp(-x*y)").law.literal.length);
    assert(!conditional("exp((x-y)^2/2)").law.literal.length);
    assert(!conditional("exp(-(x*y)^2)").law.literal.length);
    assert(!conditional("exp(-y^2)","(x,x)").law.literal.length);
}
