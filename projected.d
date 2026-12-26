/// A question of psi about a report on rows.
module qsym.projected;

import qsym.binding : BoundOp;
import qsym.collected : outcomeType;
import qsym.functional : FunctionResult;
import qsym.ir : Arena, Rational, Sort;
import qsym.prefixloop : PrefixLoop;
import qsym.randomwalkchecked : Walk;
import qsym.report : Report;
import qsym.types : TypeId, TypeKind;

@safe:

/// Whether the ordinary translation of a short loop can have a stronger report
/// than a law that is given by factors: all rows have a fixed length and real
/// entries, and there are at most eight draws.
bool retryProjection(Arena a, FunctionResult result, Report rows) {
    auto b = result.bindings;
    if (rows.relation != "Factored" || b is null) return false;
    auto ty = outcomeType(result,true);
    if (ty == TypeId.init) return false;
    auto t = b.typePool.view(ty), real_ = b.scalarType(Sort.real_);
    if (t.kind != TypeKind.vector || !t.dimension.constant || t.length > 8 || t.fields[0] != real_) return false;
    auto w = Walk(a,b);
    auto left = Rational(8);
    bool found;
    for (auto id = result.reduction.output.id; id != w.absent;) {
        auto d = w.node(id);
        if (d.op == BoundOp.apply) {
            auto loop = PrefixLoop(w);
            if (!loop.read(id) || b.type(b.at(loop.initialValue)) != real_ || !a.isNumber(loop.count)) return false;
            auto n = a.number(loop.count).re;
            if (n <= Rational(0) || n > left) return false;
            left = left-n;
            id = loop.exitId;
            found = true;
        } else if (d.op == BoundOp.distributionBind && !left.zero) {
            left = left-Rational(1);
            id = w.inside(d.b,BoundOp.lambda);
        } else break;
    }
    return found;
}
