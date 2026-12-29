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

/// Render an already collected finite law as a product when every joint
/// weight agrees with the product of its marginals. The support must fill
/// the entire Cartesian grid. Pairwise independence alone would accept
/// parity constraints. The exported law retains the original joint atoms.
string factoredProduct(Arena a, FunctionResult result, bool markers, bool normalize,
                       string[] names, bool pmf = false, bool cdf = false) {
    if (names.length < 2 || outcomeType(result,markers) == TypeId.init) return null;
    WeightedAtom[] atoms;
    Rational mass, failure;
    if (!literalAtoms(a,result,markers,atoms,mass,failure) || atoms.length < 16) return null;
    auto success = mass - failure;
    if (success.zero || success.words > 512) return null;

    struct Point {
        string[] values;
        Rational weight;
    }
    auto b = result.bindings;
    auto axes = new Marginal[names.length];
    Point[string] points;
    uint budget = 32768;
    foreach (atom; atoms) {
        auto tail = b.node(b.at(b.node(atom.dirac).a));
        string[] values;
        foreach (ref axis; axes) {
            if (!budget || tail.op != BoundOp.pair && tail.op != BoundOp.vectorCons) return null;
            --budget;
            auto field = b.node(b.at(tail.a));
            if (field.op != BoundOp.scalar) return null;
            auto t = a.at(field.data);
            Number q;
            if (a.view(t).op == Op.boolLit) q = Number(a.view(t).value);
            else if (!b.literalNumber(t,q) || !q.im.zero || q.words > 512) return null;
            auto x = q.re.toString;
            values ~= x;
            if (x !in axis.weights) axis.values ~= x;
            axis.weights[x] = axis.weights.get(x,Rational(0)) + atom.weight;
            if (axis.weights[x].words > 512) return null;
            tail = b.node(b.at(tail.b));
        }
        if (tail.op != BoundOp.vectorNil) return null;
        // Numeric keys use canonical reduced fractions, also for casts.
        auto key = values.join(",");
        if (auto point = key in points) point.weight = point.weight + atom.weight;
        else points[key] = Point(values,atom.weight);
    }
    if (points.length < 16) return null;
    size_t count = 1;
    foreach (ref axis; axes) {
        count *= axis.values.length;
        if (count > points.length) return null;
        foreach (ref w; axis.weights) w = w / success;
    }
    if (count != points.length) return null;
    foreach (ref point; points) {
        auto expected = success;
        foreach (i,x; point.values) {
            expected = expected * axes[i].weights[x];
            if (expected.words > 512) return null;
        }
        if (expected != point.weight) return null;
    }

    return renderProduct(axes,names,normalize ? success / mass : success,pmf,cdf);
}

package struct Marginal {
    string[] values;
    Rational[string] weights;
}

/// Shared by the enumerated independence test and products whose
/// independence follows directly from the binding structure.
package string renderProduct(Marginal[] axes, string[] names, Rational scale,
                              bool pmf = false, bool cdf = false) {
    if (axes.length != names.length) return null;
    string factor(Rational w) { return w.one ? "" : w.toString ~ "·"; }
    string[] parts;
    foreach (i,ref axis; axes) {
        auto common = axis.weights[axis.values[0]];
        foreach (w; axis.weights) if (w != common) common = Rational(1);
        scale = scale * common;
        string[] terms;
        foreach (x; axis.values) {
            auto atom = cdf ? "[" ~ x ~ "≤" ~ names[i] ~ "]" :
                        pmf ? "[" ~ names[i] ~ "=" ~ x ~ "]" : "δ(" ~ x ~ ")[" ~ names[i] ~ "]";
            terms ~= factor(axis.weights[x] / common) ~ atom;
        }
        parts ~= terms.length == 1 ? terms[0] : "(" ~ terms.join("+") ~ ")";
    }
    return factor(scale) ~ parts.join("·");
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

unittest {
    import qsym.functional : FunctionSyntax;
    import qsym.ir : Session;
    auto session = Session.open(), a = session.arena;
    auto axes = ["w","x","y","z"];
    string coins(string[] names, bool biased = false, bool parity = false, bool marked = false,
                 bool normalize = true, bool pmf = false) {
        string sum;
        foreach (i; 0 .. 16) {
            auto bits = text(i/8,",",i/4%2,",",i/2%2,",",i%2);
            auto odd = i/8 ^ i/4%2 ^ i/2%2 ^ i%2;
            if (parity && names.length == 5) bits ~= text(",",odd);
            auto point = "δ((" ~ bits ~ "))";
            if (marked) point = "δ(" ~ point ~ ")";
            if (biased && i >= 8) point = "scaleD(2," ~ point ~ ")";
            if (parity && names.length == 4 && odd)
                point = "scaleD(1000000000000000001/1000000000000000000," ~ point ~ ")";
            sum = sum.length ? "addD(" ~ sum ~ "," ~ point ~ ")" : point;
        }
        if (marked) sum = "addD(" ~ sum ~ ",scaleD(16,δ(zeroD(ℕ^4))))";
        FunctionSyntax syntax;
        return factoredProduct(a,syntax.run(a,sum),marked,normalize,names,pmf);
    }
    auto rest = "(δ(0)[x]+δ(1)[x])·(δ(0)[y]+δ(1)[y])·(δ(0)[z]+δ(1)[z])";
    auto all = "(δ(0)[w]+δ(1)[w])·" ~ rest;
    assert(coins(axes) == "1/16·" ~ all);
    assert(coins(axes,true) == "1/8·(1/3·δ(0)[w]+2/3·δ(1)[w])·" ~ rest);
    assert(coins(axes,false,false,true) == "1/32·" ~ all);
    assert(coins(axes,false,false,true,false) == all);
    assert(coins(axes,false,false,false,true,true) ==
        "1/16·([w=0]+[w=1])·([x=0]+[x=1])·([y=0]+[y=1])·([z=0]+[z=1])");
    // Every pair has independent marginals in both examples. One omits
    // half the grid and the other perturbs all odd-parity weights.
    assert(!coins(axes ~ "p",false,true).length);
    assert(!coins(axes,false,true).length);
    assert(!coins(axes[0..3]).length);
}
