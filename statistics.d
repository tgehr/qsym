module qsym.statistics;

import qsym.binding : BindingResult, Bindings, BoundOp, BoundTerm;
import qsym.collected : outcomeType;
import qsym.functional : FunctionResult;
import qsym.ir : Arena, Number, Rational, Sort, Term;
import qsym.types : TypeId;

@safe:

/// Each scalar result has its own reduction from a mass query on the
/// simplified distribution. Do not equate a solved moment with a solved law.
struct Statistics {
    BindingResult total, success, integral;
    Rational evidence, surviving, moment;
    bool marked;
    // A raw score may have a closed integral even when total mass
    // is transcendental. In this case there is no evidence certificate.
    bool integralOnly;
    BindingResult[] projections;
    Rational[] moments;
    // A nonliteral moment is usable only with an independent proof that
    // its reported real value is defined.
    BindingResult division, domain;
    bool symbolic;
    import qsym.eventlaw : GuardedEvent;
    GuardedEvent* guardedEvent;
}

/// Real score in the scope of a single outcome, with Booleans scored as indicators.
package BoundTerm numericScore(Arena a, Bindings b, TypeId ty, Sort sort) {
    auto inner = b.push(b.empty(),ty);
    auto x = b.variable(inner,0);
    return liftScore(a,b,x,sort);
}

private BoundTerm liftScore(Arena a, Bindings b, BoundTerm x, Sort sort) {
    auto inner = b.context(x);
    if (sort == Sort.boolean)
        x = b.primitive(a.mask(a.boolean(true),a.real_(1)),[x,b.scalar(inner,a.real_(1))]);
    else if (sort != Sort.real_) {
        // Lift the scalar language's canonical embedding under the
        // score binder. Keep each partial operation in the proof.
        auto v = a.variable(sort,0);
        BoundTerm lift(Term t) {
            if (t == v) return x;
            return b.primitive(t,[lift(a.viewChild(t,0))]);
        }
        x = lift(a.castTo(v,Sort.real_));
    }
    return x;
}

/// Replace each numeric leaf of a product with an observation of the
/// original joint measure. The callback sees a real score under one
/// binder for the *whole* outcome. Never multiply separate marginals.
package BoundTerm mapScores(Arena a, Bindings b, TypeId ty,
                            scope BoundTerm delegate(BoundTerm) @safe observe) {
    import qsym.types : TypeKind;
    auto ctx = b.empty(), inner = b.push(ctx,ty);
    uint budget = 512;
    BoundTerm visit(BoundTerm x) {
        if (!budget) return BoundTerm.init;
        --budget;
        auto t = b.type(x), v = b.typePool.view(t);
        Sort sort;
        if (b.typePool.scalarSort(t,sort) && sort != Sort.complex)
            return observe(liftScore(a,b,x,sort));
        if (v.kind != TypeKind.tuple && (v.kind != TypeKind.vector || !v.dimension.constant))
            return BoundTerm.init;
        auto count = v.kind == TypeKind.tuple ? v.fields.length : v.length;
        if (!count || count > 256 || count > budget) return BoundTerm.init;
        BoundTerm[] fields;
        foreach (i; 0 .. count) {
            auto field = visit(b.get(x,b.scalar(inner,a.natural_(i))));
            if (field == BoundTerm.init) return BoundTerm.init;
            fields ~= field;
        }
        return b.tuple(ctx,fields);
    }
    return visit(b.variable(inner,0));
}

Statistics* statistics(Arena a, FunctionResult result, bool marked, bool mean, bool normalize = true,
                       bool allowIntegralOnly = false) {
    Statistics* attempted;
    return tryStatistics(a,result,marked,mean,normalize,allowIntegralOnly,attempted);
}

// A later observation can need one of the same exact reductions even if
// another component, or the test for a literal result, failed. A BoundTerm
// includes its owning binder arena, so equal indices alone do not suffice.
package BindingResult massReduction(Bindings b, BoundTerm d, Statistics* attempted = null) {
    auto query = b.distribution(b.empty(),BoundOp.distributionMass,[d]);
    if (attempted !is null) {
        if (attempted.total.input == query) return attempted.total;
        if (attempted.success.input == query) return attempted.success;
        if (attempted.integral.input == query) return attempted.integral;
    }
    return b.normalize(query,4096,true);
}

// Only the returned pointer denotes successful statistics. The out
// parameter keeps partial reductions for the next observation to inspect.
package Statistics* tryStatistics(Arena a, FunctionResult result, bool marked, bool mean, bool normalize,
                                  bool allowIntegralOnly, out Statistics* attempted) {
    auto ty = outcomeType(result,marked);
    if (ty == TypeId.init) return null;
    auto b = result.bindings, ctx = b.empty(), original = result.reduction.output;
    if (!b.integrateDiscrete()) return null;
    Sort sort;
    bool scalarMean = b.typePool.scalarSort(ty,sort) && sort != Sort.complex;
    auto stats = new Statistics;
    attempted = stats;
    stats.marked = marked;
    bool mass(BoundTerm d, ref BindingResult proof, ref Rational value) {
        proof = massReduction(b,d);
        auto end = b.node(proof.output);
        Number scalar;
        if (proof.exhausted || end.op != BoundOp.scalar ||
            !b.literalNumber(a.at(end.data),scalar) || scalar.words > 256) return false;
        value = scalar.re;
        return true;
    }

    if (!mass(original,stats.total,stats.evidence)) {
        // Checked observations can also request the missing error mass.
        // Boolean reconstruction and conditional means need the divisor.
        if (!allowIntegralOnly || marked || !mean || normalize) return null;
        stats.total = BindingResult.init;
        stats.integralOnly = true;
    } else if (stats.evidence < Rational(0)) return null;
    auto successes = original;
    if (marked) {
        auto inner = b.push(ctx,b.typePool.distribution(ty));
        successes = b.distribution(ctx,BoundOp.distributionBind,[original,b.lambda(b.variable(inner,0))]);
        if (!mass(successes,stats.success,stats.surviving) ||
            stats.surviving < Rational(0) || stats.surviving > stats.evidence) return null;
    } else stats.surviving = stats.evidence;
    if (mean && !scalarMean) {
        auto shape = mapScores(a,b,ty,(score) {
            auto weighted = b.distribution(ctx,BoundOp.distributionWeight,[b.lambda(score),successes]);
            Rational moment;
            BindingResult proof;
            if (!mass(weighted,proof,moment)) return BoundTerm.init;
            stats.projections ~= proof;
            stats.moments ~= moment;
            return proof.output;
        });
        if (shape == BoundTerm.init) return null;
    } else if (mean) {
        // Zero surviving mass still permits an unnormalized integral.
        auto score = numericScore(a,b,ty,sort);
        auto weighted = b.distribution(ctx,BoundOp.distributionWeight,[b.lambda(score),successes]);
        if (!mass(weighted,stats.integral,stats.moment)) {
            auto raw = stats.integral.output;
            if (stats.integral.exhausted || b.node(raw).op != BoundOp.scalar ||
                normalize && stats.surviving.zero) return null;
            auto factor = normalize ? Rational(1) / stats.surviving : Rational(1);
            auto product = b.primitive(a.mul(a.real_(1),a.real_(1),true),[raw,b.scalar(ctx,a.real_(factor))]);
            stats.division = b.normalize(product,4096,true);
            auto value = stats.division.output;
            if (stats.division.exhausted || b.node(value).op != BoundOp.scalar) return null;
            stats.domain = b.normalize(b.defined(value),4096,true);
            if (stats.domain.exhausted || stats.domain.output != b.scalar(ctx,a.boolean(true))) return null;
            stats.symbolic = true;
        }
    }
    return stats;
}

unittest {
    import qsym.functional : FunctionSyntax;
    import qsym.ir : Session;
    auto session = Session.open(), a = session.arena;
    FunctionSyntax syntax;
    auto result = syntax.run(a,"addD(δ(zeroD(ℕ)),sumD(λ(i:ℕ).scaleD((1/2)^i,δ(δ(i)))))");
    // One unit of failure and two units of success. Only the latter
    // contribute to the numerator and denominator of the mean.
    auto r = statistics(a,result,true,true);
    assert(r !is null && r.evidence == Rational(3) && r.surviving == Rational(2));
    assert(r.moment == Rational(2));
    // The mass lookup cannot leak across different questions or owners.
    auto b = result.bindings;
    auto same = massReduction(b,result.reduction.output,r);
    assert(same.input == r.total.input && same.output == r.total.output);
    auto zero = b.distribution(b.empty(),BoundOp.distributionZero,[],b.scalarType(Sort.real_));
    assert(massReduction(b,zero,r).output != r.total.output);
    auto another = syntax.run(a,"δ(δ(1))");
    auto other = massReduction(another.bindings,another.reduction.output,r);
    assert(other.input != r.total.input && other.output != r.total.output);
    auto failed = syntax.run(a,"sumD(λ(i:ℕ).scaleD((1/2)^i,δ(zeroD(ℕ))))");
    auto empty = statistics(a,failed,true,true);
    assert(empty !is null && empty.evidence == Rational(2));
    assert(empty.surviving.zero && empty.moment.zero);
}
