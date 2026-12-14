module qsym.factorialreport;

import qsym.binding : BoundNode, BoundOp;
import qsym.collected : Collected, outcomeType;
import qsym.functional : FunctionResult;
import qsym.ir : Arena, Builtin, Number, Op, Rational, Sort;
import qsym.types : TypeId;
import qsym.orbit : Reader, LatticeLaw;

@safe:

struct FactorialReport {
    Collected law;
    string tactic, meanTactic;
    bool indexed;
}

/// Normalize the exponential generating weights c·exp(t)·q^n/n! on ℕ
/// and transport the result through a natural affine map.
/// The initial multiplier may be unrelated to q. All factors are strict,
/// including those at an index where the numerator happens to vanish.
FactorialReport factorialReport(Arena a, FunctionResult result, bool markers, string axis) {
    auto ty = outcomeType(result,markers);
    auto b = result.bindings;
    if (ty == TypeId.init || ty != b.scalarType(Sort.natural)) return FactorialReport.init;
    auto d = b.node(result.reduction.output);
    if (d.op != BoundOp.distributionSum) return FactorialReport.init;
    auto k = b.node(b.at(d.a));
    if (k.op != BoundOp.lambda || b.typePool.view(b.type(b.at(d.a))).fields[0] != ty)
        return FactorialReport.init;
    auto row = b.node(b.at(k.a));
    if (row.op != BoundOp.distributionScale) return FactorialReport.init;
    auto reader = Reader(a,b);
    Rational origin, stride;
    if (!reader.point(row.b,markers ? 1 : 0,origin,stride) ||
        !origin.integral || !stride.integral || origin < Rational(0) || stride <= Rational(0))
        return FactorialReport.init;
    bool index(uint id) {
        auto n = b.node(b.at(id));
        return n.op == BoundOp.variable && n.data == 0;
    }

    bool builtin(BoundNode n, Builtin f) {
        if (n.op != BoundOp.primitive) return false;
        auto op = a.view(a.at(n.data));
        return op.op == Op.builtin && op.value == f;
    }
    bool one(uint id) {
        auto n = b.node(b.at(id));
        Number v;
        return n.op == BoundOp.scalar && b.literalNumber(a.at(n.data),v) && v.one;
    }
    bool factorial(uint id) {
        auto n = b.node(b.at(id));
        foreach (f; [Builtin.gammaR, Builtin.castQR, Builtin.castZQ, Builtin.castNZ]) {
            if (!builtin(n,f)) return false;
            n = b.node(b.at(n.a));
        }
        return builtin(n,Builtin.addN) && (index(n.a) && one(n.b) || one(n.a) && index(n.b));
    }

    Rational multiplier = Rational(1), rate, exponent;
    bool denominator, power, exponential;
    uint fuel = 32;
    bool factors(uint id) {
        if (!fuel) return false;
        --fuel;
        auto n = b.node(b.at(id));
        Number v;
        if (n.op == BoundOp.scalar) {
            auto t = a.at(n.data), op = a.view(t);
            if (!exponential && op.op == Op.builtin && op.value == Builtin.expR &&
                b.literalNumber(a.viewChild(t,0),v) && v.words <= 512) {
                exponential = true;
                exponent = v.re;
                return true;
            }
            if (!b.literalNumber(t,v) || v.words > 512 || v.re <= Rational(0)) return false;
            multiplier = multiplier * v.re;
            return multiplier.words <= 512;
        }
        if (n.op != BoundOp.primitive) return false;
        auto op = a.view(a.at(n.data));
        if (op.op == Op.mul) return factors(n.a) && factors(n.b);
        if (!denominator && op.op == Op.inv && factorial(n.a)) {
            denominator = true;
            return true;
        }
        if (!power && builtin(n,Builtin.powRN) && index(n.b)) {
            auto x = b.node(b.at(n.a));
            if (x.op != BoundOp.scalar || !b.literalNumber(a.at(x.data),v) ||
                v.words > 512 || v.re < Rational(0)) return false;
            power = true;
            rate = v.re;
            return true;
        }
        return false;
    }
    if (!factors(row.a) || !power || !denominator) return FactorialReport.init;

    auto q = rate.toString;
    auto p = multiplier.toString;
    if (exponential) p = "(" ~ p ~ ") * Real.exp (" ~ exponent.toString ~ ")";
    auto point = (origin.zero ? "" : origin.toString ~ " + ") ~
        (stride.one ? "i" : stride.toString ~ " * i");
    auto args = " (" ~ p ~ ") (" ~ q ~ ") (fun i : ℕ => " ~ point ~ ")";
    auto mass = multiplier.toString;
    if (!(rate + exponent).zero) mass = "(" ~ mass ~ ") * Real.exp (" ~ (rate + exponent).toString ~ ")";
    auto lattice = LatticeLaw(origin,stride,Rational(1),rate,0,1,true);
    auto law = Collected(lattice.measure(axis,true),"ℕ",null,mass,
        "fun x => (x : ℝ)",lattice.moment.toString,"0",mass);
    if (rate.zero) {
        law.literal = "some (δᵐ (" ~ origin.toString ~ " : ℕ))";
        law.atoms = ["δ(" ~ origin.toString ~ ")"];
        law.factors = [""];
        law.values = ["(" ~ origin.toString ~ ")"];
    } else {
        law.latticePMF = lattice.pmf(axis,true);
        auto z = origin.zero ? axis : "(" ~ axis ~ "-" ~ origin.toString ~ ")";
        if (!stride.one) z ~= "/" ~ stride.toString;
        auto n = "floorN(" ~ z ~ ")";
        auto base = rate.integral ? q : "(" ~ q ~ ")";
        law.scalarPMF = "[" ~ z ~ "=" ~ n ~ "]·exp(-" ~ q ~ ")·" ~ base ~ "^" ~ n ~
            "/tgamma(1+" ~ n ~ ")";
        law.literal = "Distribution.seriesD (fun i => (Real.exp (-(" ~ q ~ ")) * (" ~ q ~
            ")^i / (i.factorial : ℝ)) •ᵐ δᵐ (" ~ point ~ "))";
    }
    auto meanArgs = args ~ " " ~ origin.toString ~ " " ~ stride.toString;
    return FactorialReport(law,"qsym_factorial" ~ args,"qsym_factorial_mean" ~ meanArgs,!rate.zero);
}

unittest {
    import qsym.functional : FunctionSyntax;
    import qsym.ir : Session;
    auto session = Session.open(), a = session.arena;
    FactorialReport report(string source, bool markers=false, string axis="i") {
        FunctionSyntax syntax;
        return factorialReport(a,syntax.run(a,source),markers,axis);
    }
    auto scaled = report("sumD(λ(n:ℕ).scaleD(3*(1/2)^n/tgamma(n+1),δ(n)))");
    assert(scaled.law.display == "∑(i':ℕ). exp(-1/2)·(1/2)^i'/i'!·δ(i')[i]");
    assert(scaled.law.mean == "1/2" && scaled.law.mass == "(3) * Real.exp (1/2)");
    auto batches = report("sumD(λ(n:ℕ).scaleD(4^n/tgamma(1+n),δ(δ(3*n+5))))",true,"x");
    assert(batches.law.display == "∑(i:ℕ). exp(-4)·4^i/i!·δ(5+3·i)[x]");
    assert(batches.law.mean == "17");
    auto zero = report("sumD(λ(n:ℕ).scaleD(0^n/tgamma(1+n),δ(n)))");
    assert(!zero.indexed && zero.law.display == "δ(0)[i]" && zero.law.mean == "0");
    assert(!report("sumD(λ(n:ℕ).scaleD((-2)^n/tgamma(1+n),δ(n)))").tactic.length);
    assert(!report("sumD(λ(n:ℕ).scaleD(2^n/tgamma(2+n),δ(n)))").tactic.length);
    assert(!report("sumD(λ(n:ℕ).scaleD(2^n/tgamma(1+n),δ(n*n)))").tactic.length);
}
