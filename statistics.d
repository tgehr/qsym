module qsym.statistics;

import qsym.binding : BindingResult, BoundOp, BoundTerm;
import qsym.collected : outcomeType;
import qsym.functional : FunctionResult;
import qsym.ir : Arena, Number, Rational, Sort;
import qsym.types : TypeId, TypeKind;

@safe:

/// Each scalar result has its own reduction from a mass query on the
/// simplified distribution. Do not equate a solved moment with a solved law.
struct Statistics {
    BindingResult total, success, integral;
    Rational evidence, surviving, moment;
    bool marked;
}

Statistics* statistics(Arena a, FunctionResult result, bool marked, bool mean) {
    auto ty = outcomeType(result,marked);
    if (ty == TypeId.init) return null;
    auto b = result.bindings, ctx = b.empty(), original = result.reduction.output;
    if (!b.integrateDiscrete()) return null;
    auto kind = b.typePool.view(ty).kind;
    if (mean && kind != TypeKind.real_ && kind != TypeKind.boolean) return null;
    auto stats = new Statistics;
    stats.marked = marked;
    bool mass(BoundTerm d, ref BindingResult proof, ref Rational value) {
        auto query = b.distribution(ctx,BoundOp.distributionMass,[d]);
        proof = b.normalize(query,4096,true);
        auto end = b.node(proof.output);
        Number scalar;
        if (proof.exhausted || end.op != BoundOp.scalar ||
            !b.literalNumber(a.at(end.data),scalar) || scalar.words > 256) return false;
        value = scalar.re;
        return true;
    }

    if (!mass(original,stats.total,stats.evidence) || stats.evidence < Rational(0)) return null;
    auto successes = original;
    if (marked) {
        auto inner = b.push(ctx,b.typePool.distribution(ty));
        successes = b.distribution(ctx,BoundOp.distributionBind,[original,b.lambda(b.variable(inner,0))]);
        if (!mass(successes,stats.success,stats.surviving) ||
            stats.surviving < Rational(0) || stats.surviving > stats.evidence) return null;
    } else stats.surviving = stats.evidence;
    if (mean) {
        if (stats.surviving.zero) return null;
        auto inner = b.push(ctx,ty);
        auto x = b.variable(inner,0);
        if (kind == TypeKind.boolean)
            x = b.primitive(a.mask(a.boolean(true),a.real_(1)),[x,b.scalar(inner,a.real_(1))]);
        auto weighted = b.distribution(ctx,BoundOp.distributionWeight,[b.lambda(x),successes]);
        if (!mass(weighted,stats.integral,stats.moment)) return null;
    }
    return stats;
}
