module qsym.nested;

import qsym.binding : BoundOp;
import qsym.collected : Collected, collected;
import qsym.functional : FunctionResult;
import qsym.ir : Arena, Number, Rational;
import qsym.types : TypeKind;
import std.string : startsWith;

@safe:

/// Report a distribution-valued point at the terminal boundary. The inner
/// law is collected independently on each distinct path. Only the outer
/// mass is normalized. The proof uses NestedNormalized and qsym_nested.
Collected nestedCollected(Arena a, FunctionResult result) {
    auto b = result.bindings;
    if (b is null || result.scalarOnly || result.lowered || result.exhausted) return Collected.init;
    auto d = result.reduction.output;
    auto ty = b.typePool.view(b.type(d));
    if (b.context(d) != b.empty() || ty.kind != TypeKind.distribution ||
            b.typePool.view(ty.fields[0]).kind != TypeKind.distribution) return Collected.init;

    Collected inner;
    bool[uint] checked;
    uint budget = 512;
    bool visit(uint id, out Rational mass) {
        if (!budget) return false;
        --budget;
        auto n = b.node(b.at(id));
        switch (n.op) {
            case BoundOp.distributionZero: return true;
            case BoundOp.distributionDirac:
                mass = Rational(1);
                if (n.a in checked) return true;
                auto payload = result;
                payload.reduction.output = b.at(n.a);
                auto point = collected(a,payload);
                if (!point.literal.startsWith("some ")) return false;
                if (inner.literal.length && (inner.literal != point.literal || inner.mass != point.mass))
                    return false;
                inner = point;
                checked[n.a] = true;
                return true;
            case BoundOp.distributionScale:
                auto w = b.node(b.at(n.a));
                Number q;
                if (w.op != BoundOp.scalar || !b.literalNumber(a.at(w.data),q) ||
                        q.re < Rational(0) || q.words > 512 || !visit(n.b,mass)) return false;
                mass = q.re * mass;
                break;
            case BoundOp.distributionAdd:
                Rational right;
                if (!visit(n.a,mass) || !visit(n.b,right)) return false;
                mass = mass + right;
                break;
            default: return false;
        }
        return mass.words <= 512;
    }
    Rational mass;
    if (!visit(d.id,mass) || mass.zero || !inner.literal.length) return Collected.init;
    auto value = inner.literal["some ".length .. $];
    auto shown = inner.display;
    if (inner.mass != "1") {
        // collected() divided by this factor. The returned value must
        // retain its original mass, even for a subprobability measure.
        value = "((" ~ inner.mass ~ ") •ᵐ " ~ value ~ ")";
        shown = inner.mass ~ "·(" ~ shown ~ ")";
    }
    return Collected("δ(" ~ shown ~ ")", "(Distribution.D " ~ inner.leanType ~ ")",
                     "some (δᵐ " ~ value ~ ")", mass.toString);
}

unittest {
    import qsym.functional : FunctionSyntax;
    import qsym.ir : Session;
    auto session = Session.open(), a = session.arena;
    Collected nested(string term) {
        FunctionSyntax syntax;
        return nestedCollected(a,syntax.run(a,term));
    }
    auto copies = nested("addD(scaleD(1/3,δ(δ(1))),scaleD(1/6,δ(addD(scaleD(1/2,δ(1)),scaleD(1/2,δ(1))))))");
    assert(copies.display == "δ(δ(1))" && copies.mass == "1/2");
    assert(copies.literal == "some (δᵐ (δᵐ (1)))");
    auto sub = nested("scaleD(1/5,δ(scaleD(1/3,δ(true))))");
    assert(sub.display == "δ(1/3·(δ(true)))" && sub.mass == "1/5");
    assert(!nested("δ(1)").literal.length);
    assert(!nested("δ(lebesgueD())").literal.length);
    assert(!nested("addD(δ(δ(1)),δ(δ(2)))").literal.length);
    assert(!nested("addD(δ(δ(1)),δ(scaleD(2,δ(1))))").literal.length);
    assert(!nested("scaleD(-1,δ(δ(1)))").literal.length);
}
