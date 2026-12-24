module qsym.collected;

import qsym.binding : Bindings, BoundOp;
import qsym.finite : WeightedAtom, finiteSupport, functionSupport, observedSupport;
import qsym.functional : FunctionResult;
import qsym.ir : Arena, Number, Op, Rational, Sort;
import qsym.types : TypeId, TypeKind;
import std.array : join;

@safe:

/// Observe one layer of outcomes. An empty inner marker denotes failure,
/// a Dirac marker a success. A distribution returned as a value stays intact.
private bool splitMarkers(Bindings b, bool tagged, ref WeightedAtom[] support,
                          out Rational total, out Rational failure) {
    size_t count;
    foreach (atom; support) {
        total = total + atom.weight;
        if (tagged) {
            atom.dirac = b.at(b.node(atom.dirac).a);
            if (b.node(atom.dirac).op == BoundOp.distributionZero) {
                failure = failure + atom.weight;
                continue;
            }
            if (b.node(atom.dirac).op != BoundOp.distributionDirac) return false;
        }
        support[count++] = atom;
    }
    support = support[0 .. count];
    return true;
}

/// Return the unnormalized success atoms, total mass and failure mass.
/// The function-support view retains closures without applying them.
bool observedAtoms(Arena a, FunctionResult law, bool tagged,
                   out WeightedAtom[] support, out Rational total, out Rational failure,
                   bool functions = false) {
    auto b = law.bindings;
    if (b is null || law.exhausted || law.scalarOnly || law.lowered) return false;
    auto points = law.reduction.output;
    bool found = functions ? functionSupport(a,b,points,support)
                           : observedSupport(a,b,points,support);
    return found && splitMarkers(b,tagged,support,total,failure);
}

/// Raw masses and first moment for a scalar-valued observation. The caller
/// chooses the interpretation of zero denominators and discarded paths.
struct FiniteStatistics {
    Rational success, failure, moment;

    Rational total() const { return success + failure; }
    Rational failureShare() const { return failure / total; }
    Rational conditionalMean() const { return moment / success; }
}

// Share numeric interpretation and accumulation between the general observer
// and certificate export. Only the latter needs the individual scalar points.
private bool statistics(Arena a, Bindings b, WeightedAtom[] atoms, Rational total, Rational failure,
                        out FiniteStatistics stats,
                        scope void delegate(Rational, Rational) @safe emit = null) {
    stats = FiniteStatistics(total - failure,failure);
    foreach (atom; atoms) {
        auto point = b.node(b.at(b.node(atom.dirac).a));
        if (point.op != BoundOp.scalar) return false;
        auto t = a.at(point.data);
        Rational x;
        if (a.view(t).op == Op.boolLit) x = Rational(a.view(t).value);
        else {
            Number q;
            if (a.sort(t) == Sort.complex || !b.literalNumber(t,q)) return false;
            x = q.re;
        }
        stats.moment = stats.moment + x * atom.weight;
        if (emit) emit(x,atom.weight);
    }
    return true;
}

/// Integrate the identity score (the indicator of true for a Boolean) over
/// successes, preserving the separate mass of any explicit failure outcomes.
bool finiteStatistics(Arena a, FunctionResult law, bool tagged, out FiniteStatistics stats) {
    WeightedAtom[] support;
    Rational total, failure;
    if (!observedAtoms(a,law,tagged,support,total,failure)) return false;
    return statistics(a,law.bindings,support,total,failure,stats);
}

/// Coordinates of a single joint point for consumers with named fields.
struct PointDisplay {
    string factor;
    uint value;
}

/// A terminal law and its mass before normalization. The Lean literal
/// is of type Option (Distribution.D leanType). Report supplies the precise
/// relation and tactic for this observation.
struct Collected {
    string display;
    string leanType;
    string literal;
    string mass;
    string score;  // Lean scalar score or vector of coordinate scores
    string mean;   // Conditional mean or raw integral, in output shape
    string error;  // Reported failure probability
    string successMass;  // Original mass of successes
    PointDisplay[] coordinates;
    string[] atoms;      // Individual weighted points, before labeling the output axis
    string[] factors, values; // Point tests share the weights of these same atoms
    string latticePMF;
    string density;
    string scalarPMF;  // qsym scalar syntax for external language printers
    string[] componentMeans; // Leaf order of a numeric product, for Lean projections
    string leanError;  // The failure probability as Lean writes it, unless it is a rational number
}

/// Collect at the very end of a query. The original binding result remains
/// unchanged: a partial observer could tell that a zero-weight point vanished.
Collected collected(Arena a, FunctionResult result, bool normalize = true) {
    return collect(a,result,false,normalize);
}

/// For checked outcomes, a successful result has an inner Dirac marker
/// and a failure an empty marker. Normalize both by their joint mass.
/// A zero mass is reported separately: it cannot justify Normalized.
Collected checkedCollected(Arena a, FunctionResult result, bool normalize = true) {
    return collect(a,result,true,normalize);
}

package string scalarCarrier(TypeKind kind) {
    switch (kind) {
        case TypeKind.boolean: return "Bool";
        case TypeKind.natural: return "ℕ";
        case TypeKind.integer: return "ℤ";
        case TypeKind.rational: return "ℚ";
        case TypeKind.real_: return "ℝ";
        default: return null;
    }
}

/// Inspect the carrier before enumerating any points.
package TypeId outcomeType(FunctionResult result, bool checked) {
    auto b = result.bindings;
    if (b is null || result.scalarOnly || result.lowered || result.exhausted) return TypeId.init;
    auto d = result.reduction.output;
    auto ty = b.typePool.view(b.type(d));
    if (b.context(d) != b.empty() || ty.kind != TypeKind.distribution) return TypeId.init;
    if (checked) {
        ty = b.typePool.view(ty.fields[0]);
        if (ty.kind != TypeKind.distribution) return TypeId.init;
    }
    return ty.fields[0];
}

/// A terminal observation may solve an implicit finite law, but the
/// collection proof needs a literal tree as its input.
package bool literalAtoms(Arena a, FunctionResult result, bool checked,
                          out WeightedAtom[] atoms, out Rational mass, out Rational failure) {
    return literalAtoms(a,result,checked,atoms,mass,failure,false);
}

package bool literalAtoms(Arena a, FunctionResult result, bool checked,
                          out WeightedAtom[] atoms, out Rational mass, out Rational failure, bool functions) {
    auto b = result.bindings;
    auto d = result.reduction.output;
    // Sharing is preserved by both finiteSupport and the terminal Lean
    // proof. Charge a sublaw once, but check every distinct scale even if
    // negative weights would cancel at the end.
    bool[uint] visited;
    bool eligible(uint id) {
        if (id in visited) return true;
        if (visited.length >= 2048) return false;
        visited[id] = true;
        auto n = b.node(b.at(id));
        switch (n.op) {
            case BoundOp.distributionDirac, BoundOp.distributionZero: return true;
            case BoundOp.distributionAdd: return eligible(n.a) && eligible(n.b);
            case BoundOp.distributionScale:
                auto w = b.node(b.at(n.a));
                Number q;
                return w.op == BoundOp.scalar && b.literalNumber(a.at(w.data),q) &&
                    q.re >= Rational(0) && eligible(n.b);
            default: return false;
        }
    }
    // A literal zero or a tree of zero-weight points has empty support.
    // Keep the proof of the empty law even though it cannot be normalized.
    bool definedScalar(uint id) {
        string shown, literal;
        return closedRealPoint(a,b,id,shown,literal);
    }
    return eligible(d.id) && (functions ? functionSupport(a,b,d,atoms) : finiteSupport(a,b,d,atoms,&definedScalar)) &&
        splitMarkers(b,checked,atoms,mass,failure) && mass.words <= 512;
}

/// Different cast chains can represent the same point. Preserve traversal
/// order and merge by the canonical Lean literal in the known carrier.
package struct Points {
    private string[] display, literal;
    private uint[] pointIds;
    private Rational[] weights;
    private size_t[string] indices;

    void add(string shown, string value, Rational weight, uint valueId = uint.max) {
        if (auto i = value in indices) weights[*i] = weights[*i] + weight;
        else {
            indices[value] = literal.length;
            display ~= shown;
            pointIds ~= valueId;
            literal ~= value;
            weights ~= weight;
        }
    }

    Collected render(string type, Rational mass, Rational failure, bool normalize) {
        auto success = mass - failure;
        if (success.words > 512) return Collected.init;
        auto error = normalize ? (mass.zero ? "1" : (failure / mass).toString) : failure.toString;
        if (success.zero)
            return Collected("0",type,"some .zero",mass.toString,null,null,error,"0");
        string[] shown, proof, factors;
        PointDisplay[] coordinates;
        foreach (i,x; literal) {
            auto weight = normalize ? weights[i] / mass : weights[i];
            auto w = weight.toString;
            auto factor = weight.one ? "" : w ~ "·";
            shown ~= factor ~ "δ" ~ display[i];
            factors ~= factor;
            if (pointIds[i] != uint.max) coordinates ~= PointDisplay(factor,pointIds[i]);
            proof ~= (weight.one ? "" : "(" ~ w ~ ") •ᵐ ") ~ "δᵐ " ~ x;
        }
        return Collected(shown.join("+"),type,"some (" ~ proof.join(" +ᵐ ") ~ ")",
                         mass.toString,null,null,error,success.toString,coordinates,shown,factors,display);
    }
}

/// Closed real points need not be rational. Build a literal for a
/// total expression only. In particular, evaluating log or a square
/// root at an out-of-domain argument must not erase a failing path.
package bool closedRealPoint(Arena a, Bindings b, uint id, out string shown, out string literal) {
    import qsym.ir : Builtin;
    import qsym.text : Syntax;
    auto n = b.node(b.at(id));
    if (n.op != BoundOp.scalar || a.sort(a.at(n.data)) != Sort.real_) return false;
    uint budget = 256;
    string encode(uint i, uint depth) {
        if (!budget || depth > 32) return null;
        --budget;
        auto t = a.at(i), v = a.view(t);
        Number x;
        if (b.literalNumber(t,x)) return x.re.words <= 64 ? "(" ~ x.re.toString ~ " : ℝ)" : null;
        if (v.op == Op.add || v.op == Op.mul) {
            auto l = encode(v.a,depth+1), r = encode(v.b,depth+1);
            if (l.length && r.length) return "(" ~ l ~ (v.op == Op.add ? " + " : " * ") ~ r ~ ")";
        }
        if (v.op != Op.builtin) return null;
        if (v.value == Builtin.pi) return "Real.pi";
        if (v.value == Builtin.expR) {
            auto arg = encode(v.a,depth+1);
            if (arg.length) return "(Real.exp " ~ arg ~ ")";
        }
        if ((v.value == Builtin.logR || v.value == Builtin.sqrtR) &&
            b.literalNumber(a.at(v.a),x) && x.re.words <= 64 && x.re > Rational(0))
            return (v.value == Builtin.logR ? "(Real.log (" : "(Real.sqrt (") ~ x.re.toString ~ "))";
        return null;
    }
    literal = encode(n.data,0);
    if (!literal.length) return false;
    Syntax syntax;
    shown = "(" ~ syntax.format(a,a.at(n.data)) ~ ")";
    return true;
}

private Collected collect(Arena a, FunctionResult result, bool checked, bool normalize = true) {
    auto ty = outcomeType(result,checked);
    if (ty == TypeId.init) return Collected.init;
    auto b = result.bindings, type = scalarCarrier(b.typePool.view(ty).kind);
    if (!type.length) return Collected.init;
    Points points;
    void emit(Rational x, Rational weight) {
        auto value = "(" ~ (type == "Bool" ? (x.one ? "true" : "false") : x.toString) ~ ")";
        points.add(value,value,weight);
    }
    WeightedAtom[] atoms;
    Rational mass, failure;
    FiniteStatistics stats;
    if (!literalAtoms(a,result,checked,atoms,mass,failure)) return Collected.init;
    if (!statistics(a,b,atoms,mass,failure,stats,&emit)) {
        if (type != "ℝ") return Collected.init;
        Points realPoints;
        foreach (atom; atoms) {
            string shown, literal;
            if (!closedRealPoint(a,b,b.node(atom.dirac).a,shown,literal)) return Collected.init;
            realPoints.add(shown,literal,atom.weight);
        }
        return realPoints.render(type,mass,failure,normalize);
    }
    if (stats.moment.words > 512) return Collected.init;
    auto law = points.render(type,mass,failure,normalize);
    if (law.literal.length && (!normalize || !stats.success.zero)) {
        law.score = type == "Bool" ? "fun x => if x then 1 else 0" : "fun x => (x : ℝ)";
        law.mean = (normalize ? stats.conditionalMean : stats.moment).toString;
    }
    return law;
}

unittest {
    import qsym.functional : FunctionSyntax;
    import qsym.ir : Session;
    auto session = Session.open(), a = session.arena;
    Collected law(string term) {
        FunctionSyntax syntax;
        return collected(a,syntax.run(a,term));
    }
    auto coins = law("addD(scaleD(1/4,δ((0:ℕ))),addD(scaleD(1/8,δ((1:ℕ))),scaleD(1/8,δ((1:ℕ)))))");
    assert(coins.mass == "1/2" && coins.leanType == "ℕ");
    assert(coins.display == "1/2·δ(0)+1/2·δ(1)");
    assert(coins.mean == "1/2");
    assert(law("addD(scaleD(1/4,δ(false)),scaleD(1/8,δ(true)))").mean == "1/3");
    assert(law("addD(scaleD(1/4,δ((-2:ℤ))),scaleD(1/8,δ((3:ℤ))))").mean == "-1/3");
    auto rejected = law("addD(zeroD(𝔹),scaleD(2/3,δ(true)))");
    assert(rejected.mass == "2/3" && rejected.literal == "some (δᵐ (true))");
    auto casts = law("addD(scaleD(1/4,δ((3:ℝ))),scaleD(1/3,δ((3:ℕ):ℝ)))");
    assert(casts.display == "δ(3)" && casts.mass == "7/12");
    assert(!law("addD(scaleD(-1,δ(true)),scaleD(2,δ(true)))").literal.length);
    auto zero = law("zeroD(ℕ)");
    assert(zero.literal == "some .zero" && zero.mass == "0" && zero.successMass == "0");
    assert(zero.display == "0" && zero.error == "1" && !zero.mean.length);
    assert(law("scaleD(0,δ(true))").literal == zero.literal);
    assert(!law("δ(δ(true))").literal.length);
    assert(!law("lebesgueD()").literal.length);
    Collected markers(string term) {
        FunctionSyntax syntax;
        return checkedCollected(a,syntax.run(a,term));
    }
    auto mixed = markers("addD(scaleD(1/4,δ(δ((5:ℝ)))),scaleD(1/2,δ(zeroD(ℝ))))");
    assert(mixed.mass == "3/4" && mixed.successMass == "1/4" && mixed.mean == "5");
    assert(mixed.display == "1/3·δ(5)" && mixed.error == "2/3");
    auto empty = markers("zeroD(Distribution(ℕ))");
    assert(empty.mass == "0" && empty.display == "0" && empty.error == "1" && !empty.mean.length);
    auto fault = markers("δ(zeroD(ℕ))");
    assert(fault.mass == "1" && fault.error == "1" && !fault.mean.length);
    assert(!markers("δ(addD(δ(true),δ(false)))").literal.length);
}

unittest {
    import qsym.functional : FunctionSyntax;
    import qsym.ir : Session;
    auto session = Session.open(), a = session.arena;
    FunctionResult run(string term) {
        FunctionSyntax syntax;
        return syntax.run(a,term);
    }

    FiniteStatistics stats;
    auto mixed = run("addD(scaleD(1/4,δ(δ((5:ℝ)))),scaleD(1/2,δ(zeroD(ℝ))))");
    assert(finiteStatistics(a,mixed,true,stats));
    assert(stats.total.toString == "3/4" && stats.failureShare.toString == "2/3");
    assert(stats.moment.toString == "5/4" && stats.conditionalMean == Rational(5));
    assert(finiteStatistics(a,run("zeroD(ℤ)"),false,stats) && stats.total.zero && stats.moment.zero);
    assert(!finiteStatistics(a,run("δ((2:ℂ))"),false,stats));

    // A solved observation need not be a literal presentation.
    auto retry = run("μ(d:Distribution(ℕ)). 1/2·δ(1)+1/4·δ(2)+1/4·d");
    assert(finiteStatistics(a,retry,false,stats) && stats.moment.toString == "4/3");
    assert(!collected(a,retry).literal.length);

    WeightedAtom[] support;
    Rational total, failure;
    auto nested = run("δ(δ(δ(true)))");
    assert(observedAtoms(a,nested,true,support,total,failure) && support.length == 1);
    auto b = nested.bindings;
    assert(b.node(b.at(b.node(support[0].dirac).a)).op == BoundOp.distributionDirac);
    auto lookup = run("δ(((2:ℕ),λ(i:ℕ).if i<2 then i else undefined(ℕ)))");
    assert(!observedAtoms(a,lookup,false,support,total,failure));
    assert(observedAtoms(a,lookup,false,support,total,failure,true) && support.length == 1);
}
