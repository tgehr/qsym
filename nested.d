module qsym.nested;

import qsym.binding : BoundOp;
import qsym.collected : Collected, Points, outcomeType, scalarCarrier;
import qsym.functional : FunctionResult, FunctionSyntax;
import qsym.ir : Arena, Number, Op, Rational, Sort;
import qsym.types : TypeId, TypeKind;
import std.array : join;
import std.conv : text;

@safe:

package struct NestedObservation {
    Collected law;
    string key;
    bool symbolic;
    string leanMean;
    uint layers;             // of the laws that are returned
    string leaf;             // the type of the outcomes of the innermost laws
    string[uint] literals;   // of all outcomes, by their nodes
}

// A finite scalar observation can include parameters. Integrate their
// coefficients on successful paths, separately from the law's total mass.
private struct LinearMoment {
    Rational constant;
    Rational[string] coefficients;
    string[string] names;
    string[] variables;

    void add(string variable, string name, Rational weight) {
        if (variable !in coefficients) {
            variables ~= variable;
            names[variable] = name;
        }
        coefficients[variable] = coefficients.get(variable,Rational(0)) + weight;
    }

    string finish(ref Collected law, Rational divisor) {
        if (!law.literal.length || divisor.zero || constant.words > 512) return null;
        bool bit = law.leanType == "Bool";
        string[] shown, lean;
        foreach (variable; variables) {
            auto w = coefficients[variable] / divisor;
            if (w.words > 512) return null;
            if (w.zero) continue;
            auto name = names[variable];
            shown ~= (w.one ? "" : w.toString ~ "·") ~ (bit ? "[" ~ name ~ "]" : name);
            lean ~= (w.one ? "" : "(" ~ w.toString ~ ") * ") ~
                "(" ~ variable ~ (bit ? ".toNat" : "") ~ " : ℝ)";
        }
        auto c = constant / divisor;
        auto display = shown.join("+");
        if (!c.zero || !display.length) {
            display ~= (!display.length || c < Rational(0) ? "" : "+") ~ c.toString;
            lean ~= "(" ~ c.toString ~ ")";
        }
        law.mean = display;
        // Keep a symbolic Boolean as an indicator while normalizing the
        // polynomial. Distributing factors into conditionals obscures sums.
        law.score = bit ? "fun x => (x.toNat : ℝ)" : "fun x => (x : ℝ)";
        return lean.join(" + ");
    }
}

/// Observe a finite tree of measures. Each returned measure is itself a
/// value, even if its mass is zero. Only the outer computation is normalized.
/// A checked frontend may specify that every returned measure also carries
/// markers. Hide a layer of such markers only when all its paths succeed.
package NestedObservation observeNested(Arena a, FunctionResult result, bool markers,
        bool nestedMarkers, bool normalize, FunctionSyntax* syntax = null) {
    auto ty = outcomeType(result,markers);
    if (ty == TypeId.init) return NestedObservation.init;
    auto b = result.bindings, pool = b.typePool;
    uint layers;
    while (pool.view(ty).kind == TypeKind.distribution) {
        if (++layers > 32) return NestedObservation.init;
        ty = pool.view(ty).fields[0];
    }
    auto leaf = scalarCarrier(pool.view(ty).kind);
    if (pool.view(ty).kind == TypeKind.empty) leaf = "Empty";
    if (layers && pool.view(ty).kind == TypeKind.unit) leaf = "Unit";
    // Ordinary closed scalar laws already have a direct numeric observer.
    if (!layers && leaf != "Empty" && (syntax is null || !syntax.scalar.variables.length) || !leaf.length ||
            nestedMarkers && (!markers || layers % 2))
        return NestedObservation.init;
    // Bound the expanded tree, including occurrences shared in the DAG.
    uint fuel = 512;
    bool symbolic;
    LinearMoment moment;
    string leanMean;
    string[uint] literals;
    FunctionSyntax types;
    types.pool = pool;
    string carrier(uint depth) {
        string name = leaf;
        foreach (_; 0 .. depth) name = "(Distribution.D " ~ name ~ ")";
        return name;
    }
    bool scalar(uint id, Rational weight, out string shown, out string literal) {
        auto n = b.node(b.at(id));
        if (n.op == BoundOp.unit) {
            shown = literal = "()";
            return true;
        }
        if (n.op != BoundOp.scalar) return false;
        auto t = a.at(n.data), v = a.view(t);
        if (v.op == Op.variable && syntax !is null) {
            string field;
            switch (v.sort) {
                case Sort.natural: field = "natural"; break;
                case Sort.integer: field = "integer"; break;
                case Sort.rational: field = "rational"; break;
                case Sort.real_: field = "real"; break;
                case Sort.boolean: field = "bool"; break;
                default: return false;
            }
            symbolic = true;
            literal = text("(ξ.",field," ",v.value,")");
            auto name = syntax.scalar.format(a,t);
            shown = "(" ~ name ~ ")";
            if (!layers) moment.add(literal,name,weight);
        } else {
            Number q;
            if (v.op == Op.boolLit) {
                shown = v.value ? "(true)" : "(false)";
                q = Number(v.value);
            }
            else if (b.literalNumber(t,q) && q.words <= 512) shown = "(" ~ q.re.toString ~ ")";
            else return false;
            if (!layers) moment.constant = moment.constant + q.re * weight;
            literal = shown;
        }
        return true;
    }
    Collected measure(uint root, uint depth, bool outer) @safe {
        auto tagged = outer ? markers : nestedMarkers;
        auto atomType = pool.view(b.type(b.at(root))).fields[0];
        if (tagged) atomType = pool.view(atomType).fields[0];
        Rational total, failure;
        Points values, marked;
        bool visit(uint id, Rational weight) @safe {
            if (!fuel || weight.words > 512) return false;
            --fuel;
            auto n = b.node(b.at(id));
            switch (n.op) {
                case BoundOp.distributionZero: return true;
                case BoundOp.distributionAdd: return visit(n.a,weight) && visit(n.b,weight);
                case BoundOp.distributionScale:
                    auto w = b.node(b.at(n.a));
                    Number q;
                    return w.op == BoundOp.scalar && b.literalNumber(a.at(w.data),q) &&
                        q.words <= 512 && q.re >= Rational(0) && visit(n.b,weight*q.re);
                case BoundOp.distributionDirac: break;
                default: return false;
            }
            total = total + weight;
            if (total.words > 512) return false;
            uint point = n.a;
            if (tagged) {
                auto m = b.node(b.at(point));
                if (m.op == BoundOp.distributionZero) {
                    failure = failure + weight;
                    if (!outer && !weight.zero)
                        marked.add("(Λ(x:" ~ types.typeName(atomType) ~ "). 0)","(.zero)",weight);
                    return true;
                }
                if (m.op != BoundOp.distributionDirac) return false;
                point = m.a;
            }
            // Validate even zero-weight points. Evaluation of a presentation
            // is strict and discarding an undefined payload would be unsound.
            string shown, literal;
            if (!depth) {
                if (!scalar(point,weight,shown,literal)) return false;
            } else {
                auto inner = measure(point,depth - (nestedMarkers ? 2 : 1),false);
                if (!inner.literal.length) return false;
                shown = "(" ~ inner.display ~ ")";
                literal = inner.literal["some ".length .. $];
            }
            literals[point] = literal;
            if (!weight.zero) {
                values.add(shown,literal,weight);
                if (tagged && !outer) marked.add("(δ" ~ shown ~ ")","(δᵐ " ~ literal ~ ")",weight);
            }
            return true;
        }
        if (!visit(root,Rational(1))) return Collected.init;
        if (!outer && tagged && !failure.zero)
            return marked.render(carrier(depth+1),total,Rational(0),false);
        auto law = values.render(carrier(depth),total,failure,outer && normalize);
        // A point at the zero measure is different from a point at the
        // number zero. Keep the carrier visible when printing a value.
        if (!outer && law.display == "0")
            law.display = "Λ(x:" ~ types.typeName(atomType) ~ "). 0";
        if (!layers && symbolic)
            leanMean = moment.finish(law,normalize ? total - failure : Rational(1));
        if (!outer && tagged && law.literal.length)
            law.literal = "some (Distribution.successes " ~ law.literal["some ".length .. $] ~ ")";
        return law;
    }
    auto law = measure(result.reduction.output.id,layers,true);
    if (!layers && leaf != "Empty" && !symbolic) return NestedObservation.init;
    string key = "id";
    if (layers) foreach (_; 0 .. layers + cast(uint)markers) key = "(Distribution.lawView " ~ key ~ ")";
    return NestedObservation(law,key,symbolic,leanMean,layers,leaf,literals);
}

Collected nestedCollected(Arena a, FunctionResult result) {
    return observeNested(a,result,false,false,true).law;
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
    assert(sub.display == "δ(1/3·δ(true))" && sub.mass == "1/5");
    assert(nested("δ(zeroD(ℕ))").display == "δ(Λ(x:ℕ). 0)");
    assert(nested("δ(δ(()))").display == "δ(δ())");
    assert(nested("δ(zeroD(Empty))").display == "δ(Λ(x:Empty). 0)");
    assert(!nested("δ(1)").literal.length);
    assert(!nested("δ(lebesgueD())").literal.length);
    assert(nested("addD(δ(δ(1)),δ(δ(2)))").display == "1/2·δ(δ(1))+1/2·δ(δ(2))");
    assert(nested("addD(δ(δ(1)),δ(scaleD(2,δ(1))))").display == "1/2·δ(δ(1))+1/2·δ(2·δ(1))");
    assert(!nested("scaleD(-1,δ(δ(1)))").literal.length);
}

unittest {
    import qsym.ir : Session;
    auto session = Session.open(), a = session.arena;
    NestedObservation read(string term, bool recursive) {
        auto syntax = new FunctionSyntax;
        syntax.declare("x:ℝ");
        auto result = syntax.run(a,term);
        return observeNested(a,result,true,recursive,true,syntax);
    }
    auto value = "δ(δ(scaleD(1,δ(δ(x)))))";
    assert(read(value,false).law.display == "δ(δ(δ(x)))");
    auto tagged = read(value,true);
    assert(tagged.symbolic && tagged.law.display == "δ(δ(x))");
    assert(tagged.law.literal == "some (δᵐ (Distribution.successes (δᵐ (ξ.real 0))))");
    auto failure = read("δ(δ(addD(scaleD(1/4,δ(zeroD(ℕ))),scaleD(3/4,δ(δ(8))))))",true);
    assert(failure.law.display == "δ(1/4·δ(Λ(x:ℕ). 0)+3/4·δ(δ(8)))");
    assert(failure.law.error == "0");
    assert(!read("δ(δ(δ(scaleD(2,δ(2)))))",true).law.literal.length);
    assert(!read("δ(δ(δ(δ(1/x))))",true).law.literal.length);
    assert(!read("δ(δ(δ(δ(1/x))))",false).law.literal.length);
    assert(!read("δ(δ(δ(δ(x))+(-1)·δ(δ(x))))",true).law.literal.length);
    assert(!read("δ(δ(δ(δ(x))+0·δ(scaleD(2,δ(x)))))",true).law.literal.length);

    auto mixture = read("1/3·δ(δ(x))+1/3·δ(zeroD(ℝ))+1/6·δ(δ(x))+1/6·δ(δ((3:ℝ)))",true);
    assert(mixture.law.display == "1/2·δ(x)+1/6·δ(3)" && mixture.law.error == "1/3");
    assert(mixture.law.mean == "3/4·x+3/4");
    assert(!read("δ(scaleD(1,δ(x)))",false).law.literal.length);
    assert(!read("δ(δ(1/x))",true).law.literal.length);
}

unittest {
    import qsym.ir : Session;
    auto session = Session.open(), a = session.arena;
    auto syntax = new FunctionSyntax;
    syntax.declare("u:𝔹");
    auto result = syntax.run(a,"1/4·δ(δ(u))+1/4·δ(zeroD(𝔹))+1/2·δ(δ(true))");
    auto conditioned = observeNested(a,result,true,false,true,syntax);
    auto raw = observeNested(a,result,true,false,false,syntax);
    assert(conditioned.law.mean == "1/3·[u]+2/3");
    assert(raw.law.mean == "1/4·[u]+1/2");
}
