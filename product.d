module qsym.product;

import qsym.binding : Bindings, BoundOp;
import qsym.collected : Collected, Points, literalAtoms, outcomeType, scalarCarrier;
import qsym.finite : WeightedAtom;
import qsym.productmean : ProductMoments;
import qsym.functional : FunctionResult;
import qsym.ir : Arena, Number, Op, Rational;
import qsym.types : TypeId, TypeKind;
import std.array : join;
import std.conv : text;

@safe:

/// A product is observed jointly, never as a product of marginal laws.
/// Lean's ![a,b,...] denotes the corresponding finite function. Mixed
/// tuples use products with the same homogeneous suffix as Binding.Ty.
Collected productCollected(Arena a, FunctionResult result, bool markers = false, bool normalize = true) {
    auto ty = outcomeType(result,markers);
    if (ty == TypeId.init) return Collected.init;
    auto b = result.bindings;
    auto kind = b.typePool.view(ty).kind;
    if (kind != TypeKind.unit && kind != TypeKind.tuple && kind != TypeKind.vector)
        return Collected.init;
    auto printer = ProductPrinter(a,b);
    auto type = printer.carrier(ty);
    if (!type.length) return Collected.init;
    WeightedAtom[] atoms;
    Rational mass, failure;
    if (!literalAtoms(a,result,markers,atoms,mass,failure)) return Collected.init;
    Points points;
    ProductMoments moments;
    foreach (atom; atoms) {
        string shown, value;
        Rational[] coordinates;
        if (!printer.point(b.node(atom.dirac).a,shown,value,coordinates)) return Collected.init;
        moments.add(atom.weight,coordinates);
        if (kind == TypeKind.vector) value = "(" ~ value ~ ")";
        points.add(shown,value,atom.weight,b.node(atom.dirac).a);
    }
    auto law = points.render(type,mass,failure,normalize);
    moments.finish(law,b.typePool,ty,normalize ? mass - failure : Rational(1));
    return law;
}

package string productCarrier(Arena a, Bindings b, TypeId ty) {
    auto printer = ProductPrinter(a,b);
    return printer.carrier(ty);
}

package struct ProductPrinter {
    Arena a;
    Bindings b;
    // Shared types and terms can expand exponentially when written out.
    uint budget = 32768;

    string carrier(TypeId t, uint depth = 0) {
        if (!budget || depth > 256) return null;
        --budget;
        auto p = b.typePool, v = p.view(t);
        if (v.kind == TypeKind.unit) return "Unit";
        if (v.kind == TypeKind.vector) {
            if (!v.dimension.constant) return null;
            auto elem = carrier(v.fields[0],depth+1);
            return elem.length ? text("(Fin ",v.length," → ",elem,")") : null;
        }
        if (v.kind == TypeKind.tuple) {
            auto head = carrier(v.fields[0],depth+1);
            auto tail = carrier(p.tuple(v.fields[1..$]),depth+1);
            return head.length && tail.length ? "(" ~ head ~ " × " ~ tail ~ ")" : null;
        }
        return scalarCarrier(v.kind);
    }

    bool point(uint id, out string shown, out string value, ref Rational[] coordinates) {
        if (!budget) return false;
        --budget;
        auto n = b.node(b.at(id));
        if (n.op == BoundOp.unit) {
            shown = value = "()";
            return true;
        }
        if (n.op == BoundOp.scalar) {
            auto term = a.at(n.data);
            if (a.view(term).op == Op.boolLit) {
                coordinates ~= Rational(a.view(term).value);
                shown = value = a.view(term).value ? "true" : "false";
            } else {
                Number q;
                if (!b.literalNumber(term,q) || q.words > 512) return false;
                coordinates ~= q.re;
                shown = value = q.re.toString;
            }
            return true;
        }
        string[] parts, literals;
        size_t pairs;
        while (n.op == BoundOp.pair || n.op == BoundOp.vectorCons) {
            string field, literal;
            if (!point(n.a,field,literal,coordinates)) return false;
            parts ~= field;
            literals ~= literal;
            if (n.op == BoundOp.pair) ++pairs;
            n = b.node(b.at(n.b));
        }
        if (n.op != BoundOp.vectorNil) return false;
        shown = "(" ~ parts.join(",") ~ (parts.length == 1 ? ",)" : ")");
        value = "![" ~ literals[pairs..$].join(", ") ~ "]";
        foreach_reverse (head; literals[0..pairs]) value = "(" ~ head ~ ", " ~ value ~ ")";
        return true;
    }
}

unittest {
    import qsym.functional : FunctionSyntax;
    import qsym.ir : Session;
    auto session = Session.open(), a = session.arena;
    Collected law(string term, bool markers = false, bool normalize = true) {
        FunctionSyntax syntax;
        return productCollected(a,syntax.run(a,term),markers,normalize);
    }
    auto empty = law("δ(())");
    assert(empty.leanType == "Unit" && empty.literal == "some (δᵐ ())");
    auto pair = law("addD(scaleD(1/4,δ((true,false))),scaleD(1/2,δ((false,true))))");
    assert(pair.mass == "3/4" && pair.display == "1/3·δ(true,false)+2/3·δ(false,true)");
    assert(pair.leanType == "(Fin 2 → Bool)" && pair.mean == "(1/3,2/3)");
    auto raw = law("addD(scaleD(1/4,δ((true,false))),scaleD(1/2,δ((false,true))))",false,false);
    assert(raw.mean == "(1/4,1/2)");
    auto mixed = law("δ((true,(2:ℕ),(3:ℕ)))");
    assert(mixed.leanType == "(Bool × (Fin 2 → ℕ))" && mixed.literal == "some (δᵐ (true, ![2, 3]))");
    assert(mixed.mean == "(1,2,3)");
    auto nested = law("δ(((false,),((2:ℕ),(3:ℕ))))");
    assert(nested.display == "δ((false,),(2,3))");
    assert(nested.mean == "((0,),(2,3))");
    auto casts = law("addD(δ(((3:ℝ),)),δ((((3:ℕ):ℝ),)))");
    assert(casts.mass == "2" && casts.display == "δ(3,)");
    auto marked = law("addD(δ(δ((true,false))),δ(zeroD(𝔹^2)))",true);
    assert(marked.mass == "2" && marked.successMass == "1" && marked.error == "1/2");
    assert(marked.display == "1/2·δ(true,false)");
    assert(marked.mean == "(1,0)");
    assert(!law("δ(zeroD(𝔹^2))",true).mean.length);
    assert(law("δ(zeroD(𝔹^2))",true,false).mean == "(0,0)");
    assert(!law("δ((false,()))").mean.length);
    assert(!law("δ(true)").literal.length);
    assert(!law("δ((true,δ(false)))").literal.length);
    assert(!law("scaleD(-1,δ((true,false)))").literal.length);
}
