/// Pointwise evidence for the exact partial function of a density. The
/// coefficient, centre and exponent are compared by RealTerm, independently
/// of the order of products and additions in the evaluated draw.
module qsym.rowdensityproof;

import qsym.binding : Bindings, BoundOp;
import qsym.gaussianreport : Gaussian, weight, exponentialDensity;
import qsym.ir : Arena, Builtin, Op, Rational;
import qsym.openvalue : OpenEvaluation, OpenValue;
import qsym.realdata : Data, spelled;
import qsym.realterm : Polynomial, RealTerms;
import std.conv : text;

@safe:

private struct Reading {
    Data value;
    string proof;
}

private struct Kernel {
    OpenEvaluation e;
    Data root, center, phase;
    bool gaussian;
    private uint budget = 128;

    /// Affine and polynomial terms in the argument of the density.
    private Reading polynomial(uint id) {
        auto v = e.term(id);
        if (!v.plain || v.kind != OpenValue.Kind.real_) return Reading.init;
        auto x = Data.read(v.form.term);
        if (!x.reads(i => i == 0) || !x.polynomial.known) return Reading.init;
        return Reading(x,v.proof);
    }

    /// In an exponent the atom is the variable or its shifted absolute
    /// value. Outside it is the exponential, preceded by the normalizing
    /// square root for a Gaussian.
    Reading factors(uint id, bool exponent = false) {
        if (!budget) return Reading.init;
        --budget;
        auto b = e.b, node = b.node(b.at(id));
        if (node.op == BoundOp.primitive) {
            auto op = e.a.view(e.a.at(node.data));
            if (op.op == Op.mul) {
                auto l = factors(node.a,exponent), r = factors(node.b,exponent);
                if (!l.value.known || !r.value.known) return Reading.init;
                return Reading(Data.of(".mul",l.value,r.value),"(Known.mul " ~ l.proof ~ " " ~ r.proof ~ ")");
            }
            if (!exponent && op.op == Op.builtin && op.value == Builtin.expR && !phase.known) {
                auto p = factors(node.a,true);
                if (!p.value.known) return Reading.init;
                phase = p.value;
                return Reading(Data.atom(gaussian ? 1 : 0),"(Known.apply Functions.expR " ~ p.proof ~ " True.intro)");
            }
            if (exponent && op.op == Op.abs && !center.known) {
                auto x = polynomial(node.a);
                if (!x.value.known) return Reading.init;
                center = x.value;
                return Reading(Data.atom(0),"(Known.abs " ~ x.proof ~ ")");
            }
        }
        if (exponent) return polynomial(id);
        auto v = e.term(id);
        if (!v.plain || v.kind != OpenValue.Kind.real_) return Reading.init;
        auto x = Data.read(v.form.term).put((i) {
            auto a = spelled(e.reals.atoms[i]);
            if (!gaussian || a.head != ".fn" || a.args[0].head != ".sqrt") return Data.init;
            auto radicand = a.args[1].put((j) {
                auto p = spelled(e.reals.atoms[j]);
                return p.head == ".fn" && p.args[0].head == ".pi" ? Data.atom(0) : Data.init;
            });
            if (!radicand.known || root.known && root != radicand) return Data.init;
            root = radicand;
            return Data.atom(0);
        });
        return Reading(x,v.proof);
    }
}

package struct RealDensityEvidence {
    string kernel, proof;
    string average, leanMean, integral;
}

package RealDensityEvidence densityProof(Arena a, Bindings b, uint id, string n) {
    auto source = b.node(b.at(id));
    Gaussian g;
    Rational m, rate;
    bool bilateral;
    auto normal = weight(a,b,source,g);
    if (!normal && !exponentialDensity(a,b,source,m,rate,bilateral)) return RealDensityEvidence.init;
    Kernel k;
    k.e = OpenEvaluation(a,b,new RealTerms,["t"]);
    k.e.functions = true;
    k.gaussian = normal;
    auto density = b.node(b.at(source.a)).a;
    auto support = b.node(b.at(density)).a;
    if (!normal && !bilateral) density = b.node(b.at(density)).b;
    auto z = k.factors(density);
    if (!z.value.known || !k.phase.known) return RealDensityEvidence.init;

    string castReal(Rational x) { return text(" ((",x," : ℚ) : ℝ)"); }
    string arg(Rational x) { return text(" (",x,")"); }
    enum ip = "Distribution.IndependentProduct.";
    string proof, pdf, coordinate;
    Rational mean;
    auto x = Polynomial.variable(0);
    // Match the same normal forms checked by the Lean lemmas before
    // offering their evidence. A valid law can use another factorization.
    if (!normal && (k.phase.polynomial != x.scaled(-rate) ||
            z.value.polynomial != x.scaled(bilateral ? rate/Rational(2) : rate))) return RealDensityEvidence.init;
    if (normal) {
        auto scalar = z.value.polynomial;
        if (!k.root.known || !scalar.known || scalar.parts.length != 1) return RealDensityEvidence.init;
        auto c = scalar.parts[0].factor;
        auto center = x.plus(Polynomial.number(-g.mean));
        if (c <= Rational(0) || scalar != x.inverse.times(Polynomial.variable(2)).scaled(c) ||
            k.root.polynomial != x.scaled(Rational(2)*g.variance*c*c) ||
            k.phase.polynomial != center.power(2).scaled(Rational(-1)/(Rational(2)*g.variance)))
            return RealDensityEvidence.init;
        proof = "gaussianFactors " ~ n ~ arg(g.mean) ~ arg(g.variance) ~ arg(c) ~ " " ~ k.root.toString;
        coordinate = "gaussianCoordinate " ~ n ~ arg(g.mean) ~ arg(g.variance);
        mean = g.mean;
        pdf = "Distribution.Gaussian.pdf" ~ castReal(g.mean) ~ castReal(g.variance);
    } else if (bilateral) {
        if (!k.center.known || k.center.polynomial != x.plus(Polynomial.number(-m))) return RealDensityEvidence.init;
        proof = "laplaceFactors " ~ n ~ arg(m) ~ arg(rate) ~ " " ~ k.center.toString;
        coordinate = "laplaceCoordinate " ~ n ~ arg(m) ~ arg(rate);
        mean = m;
        pdf = ip ~ "laplace" ~ castReal(m) ~ castReal(rate);
    } else {
        auto lower = k.polynomial(b.node(b.at(support)).a);
        if (!lower.value.known || !lower.value.polynomial.zero) return RealDensityEvidence.init;
        proof = "exponentialFactors " ~ n ~ arg(rate) ~ " " ~ lower.value.toString;
        coordinate = "exponentialCoordinate " ~ n ~ arg(rate);
        mean = rate.inverse;
        pdf = ip ~ "exponential" ~ castReal(rate);
        z.proof = "(Known.masked (Known.le " ~ lower.proof ~ " (rfl : some t = some t)) (fun _ => " ~ z.proof ~ "))";
    }
    auto kernel = "(fun _ => " ~ ip ~ "realFactor (" ~ pdf ~ "))";
    auto reading = proof ~ " " ~ k.phase.toString ~ " " ~ z.value.toString ~ " rfl (fun t => " ~ z.proof ~ ")";
    auto expectation = normal || bilateral ? castReal(mean) : text(" (((",rate," : ℚ)⁻¹ : ℚ) : ℝ)");
    return RealDensityEvidence(kernel,reading,mean.toString,"(fun _ : ℕ =>" ~ expectation ~ ")",
        ip ~ "StagedRow." ~ coordinate ~ " rfl i");
}


@system unittest {
    import qsym.functional : FunctionSyntax;
    import qsym.ir : Session;
    auto session = Session.open(), a = session.arena;
    RealDensityEvidence check(string pdf) {
        FunctionSyntax syntax;
        auto r = syntax.run(a,"weightD(λ(t:ℝ)." ~ pdf ~ ",lebesgueD())");
        return densityProof(a,r.bindings,r.reduction.output.id,"n");
    }
    assert(check("exp(-(t-1)^2/4)/sqrt(4*π)").average == "1");
    assert(check("[0≤t]*(2*exp(-2*t))").average == "1/2");
    assert(check("exp(-abs(t-3)/2)/4").average == "3");
    assert(!check("exp(-(t-1)^2/4)").proof.length);
    assert(!check("[0≤t]*(2*exp(-t))").proof.length);
    assert(!check("2*exp(-2*t)").proof.length);
    assert(!check("exp(-abs(t-3)/2)/3").proof.length);
}
