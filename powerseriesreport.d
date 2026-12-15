module qsym.powerseriesreport;

import std.conv : to;
import qsym.binding : BoundNode, BoundOp;
import qsym.collected : Collected, outcomeType;
import qsym.functional : FunctionResult;
import qsym.ir : Arena, Builtin, Number, Op, Rational, Sort;
import qsym.types : TypeId;
import qsym.orbit : Reader, LatticeLaw, power;

@safe:

struct PowerSeriesReport {
    Collected law;
    string tactic, meanTactic;
    bool indexed;
}

/// Normalize W·q^n, W·q^n/n! and W·binom(n+k,k)·q^n on ℕ and transport the result
/// through a natural affine map. A geometric series requires q < 1.
/// The initial multiplier may be unrelated to q. All factors are strict,
/// including those at an index where the numerator happens to vanish.
PowerSeriesReport powerSeriesReport(Arena a, FunctionResult result, bool markers, string axis) {
    auto ty = outcomeType(result,markers);
    auto b = result.bindings;
    if (ty == TypeId.init || ty != b.scalarType(Sort.natural)) return PowerSeriesReport.init;
    auto d = b.node(result.reduction.output);
    if (d.op != BoundOp.distributionSum) return PowerSeriesReport.init;
    auto k = b.node(b.at(d.a));
    if (k.op != BoundOp.lambda || b.typePool.view(b.type(b.at(d.a))).fields[0] != ty)
        return PowerSeriesReport.init;
    auto row = b.node(b.at(k.a));
    if (row.op != BoundOp.distributionScale) return PowerSeriesReport.init;
    auto reader = Reader(a,b);
    Rational origin, stride;
    if (!reader.point(row.b,markers ? 1 : 0,origin,stride) ||
        !origin.integral || !stride.integral || origin < Rational(0) || stride <= Rational(0))
        return PowerSeriesReport.init;
    bool index(uint id) {
        auto n = b.node(b.at(id));
        return n.op == BoundOp.variable && n.data == 0;
    }

    bool builtin(BoundNode n, Builtin f) {
        if (n.op != BoundOp.primitive) return false;
        auto op = a.view(a.at(n.data));
        return op.op == Op.builtin && op.value == f;
    }
    // A natural factorial and its positive integral shifts can be
    // written with the addition either before or after the cast to ℝ.
    uint gammaShift(uint id) {
        auto gamma = b.node(b.at(id));
        if (!builtin(gamma,Builtin.gammaR)) return 0;
        auto n = b.node(b.at(gamma.a));
        if (builtin(n,Builtin.castQR)) {
            foreach (f; [Builtin.castQR,Builtin.castZQ,Builtin.castNZ]) {
                if (!builtin(n,f)) return 0;
                n = b.node(b.at(n.a));
            }
        }
        auto natural = builtin(n,Builtin.addN);
        if (!natural && (n.op != BoundOp.primitive || a.view(a.at(n.data)).op != Op.add)) return 0;
        bool variable(uint i) {
            if (!natural) foreach (f; [Builtin.castQR,Builtin.castZQ,Builtin.castNZ]) {
                auto c = b.node(b.at(i));
                if (!builtin(c,f)) return false;
                i = c.a;
            }
            return index(i);
        }
        if (!variable(n.a) && !variable(n.b)) return 0;
        auto scalar = b.node(b.at(variable(n.a) ? n.b : n.a));
        Number v;
        if (scalar.op != BoundOp.scalar || !b.literalNumber(a.at(scalar.data),v) ||
            !v.re.small || v.re.integer < 1 || v.re.integer > 64) return 0;
        return cast(uint)v.re.integer;
    }

    Rational multiplier = Rational(1), rate, exponent;
    bool denominator, powerSeen, exponential;
    uint shift;
    uint fuel = 32;
    bool factors(uint id, bool inverse = false) {
        if (!fuel) return false;
        --fuel;
        auto n = b.node(b.at(id));
        Number v;
        if (n.op == BoundOp.scalar) {
            auto t = a.at(n.data), op = a.view(t);
            if (!inverse && !exponential && op.op == Op.builtin && op.value == Builtin.expR &&
                b.literalNumber(a.viewChild(t,0),v) && v.words <= 512) {
                exponential = true;
                exponent = v.re;
                return true;
            }
            if (!b.literalNumber(t,v) || v.words > 512 || v.re <= Rational(0)) return false;
            multiplier = multiplier * (inverse ? v.re.inverse : v.re);
            return multiplier.words <= 512;
        }
        if (n.op != BoundOp.primitive) return false;
        auto op = a.view(a.at(n.data));
        if (op.op == Op.mul) return factors(n.a,inverse) && factors(n.b,inverse);
        if (op.op == Op.inv && !inverse) return factors(n.a,true);
        if (inverse) {
            if (denominator || gammaShift(id) != 1) return false;
            denominator = true;
            return true;
        }
        if (!shift && (shift = gammaShift(id)) != 0) return true;
        if (!powerSeen && builtin(n,Builtin.powRN) && index(n.b)) {
            auto x = b.node(b.at(n.a));
            if (x.op != BoundOp.scalar || !b.literalNumber(a.at(x.data),v) ||
                v.words > 512 || v.re < Rational(0)) return false;
            powerSeen = true;
            rate = v.re;
            return true;
        }
        return false;
    }
    if (!factors(row.a) || !powerSeen || (shift && (!denominator || rate.words*shift > 4096)) ||
        ((!denominator || shift) && rate >= Rational(1)))
        return PowerSeriesReport.init;

    // Γ(i+s)/Γ(i+1) = (s-1)! · binom(i+s-1,s-1).
    if (shift) foreach (j; 1 .. shift) multiplier = multiplier * Rational(j);
    auto q = rate.toString;
    auto p = multiplier.toString;
    if (exponential) p = "(" ~ p ~ ") * Real.exp (" ~ exponent.toString ~ ")";
    auto point = (origin.zero ? "" : origin.toString ~ " + ") ~
        (stride.one ? "i" : stride.toString ~ " * i");
    auto args = " (" ~ p ~ ") (" ~ q ~ ") (fun i : ℕ => " ~ point ~ ")";
    auto poisson = denominator && !shift;
    auto initial = poisson ? Rational(1) : power(Rational(1) - rate,shift ? shift : 1);
    auto mass = (multiplier / initial).toString;
    auto extra = poisson ? rate + exponent : exponent;
    if (!extra.zero) mass = "(" ~ mass ~ ") * Real.exp (" ~ extra.toString ~ ")";
    auto lattice = LatticeLaw(origin,stride,initial,rate,0,shift ? shift : 1,poisson);
    auto law = Collected(lattice.measure(axis,true),"ℕ",null,mass,
        "fun x => (x : ℝ)",lattice.moment.toString,"0",mass);
    if (rate.zero) {
        law.literal = "some (δᵐ (" ~ origin.toString ~ " : ℕ))";
        law.atoms = ["δ(" ~ origin.toString ~ ")"];
        law.factors = [""];
        law.values = ["(" ~ origin.toString ~ ")"];
    } else {
        law.latticePMF = lattice.pmf(axis,true);
        string weight;
        if (poisson || shift) {
            auto z = origin.zero ? axis : "(" ~ axis ~ "-" ~ origin.toString ~ ")";
            if (!stride.one) z ~= "/" ~ stride.toString;
            auto n = "floorN(" ~ z ~ ")";
            auto base = rate.integral ? q : "(" ~ q ~ ")";
            auto factor = poisson ? "exp(-" ~ q ~ ")" : "(" ~ initial.toString ~ ")·tgamma(" ~
                n ~ "+" ~ shift.to!string ~ ")/tgamma(" ~ shift.to!string ~ ")";
            law.scalarPMF = "[" ~ z ~ "=" ~ n ~ "]·" ~ factor ~ "·" ~ base ~ "^" ~ n ~
                "/tgamma(1+" ~ n ~ ")";
            weight = poisson ? "Real.exp (-(" ~ q ~ ")) * (" ~ q ~ ")^i / (i.factorial : ℝ)"
                : "(1 - (" ~ q ~ "))^" ~ shift.to!string ~ " * ((i+" ~ (shift-1).to!string ~
                    ").choose " ~ (shift-1).to!string ~ " : ℝ) * (" ~ q ~ ")^i";
        } else {
            law.scalarPMF = lattice.pmf(axis,true,true);
            weight = "(1 - (" ~ q ~ ")) * (" ~ q ~ ")^i";
        }
        law.literal = "Distribution.seriesD (fun i => (" ~ weight ~ ") •ᵐ δᵐ (" ~ point ~ "))";
    }
    auto tactic = shift ? "qsym_pascal" : poisson ? "qsym_factorial" : "qsym_geometric_rows";
    if (shift) args = " " ~ (shift-1).to!string ~ args;
    auto meanArgs = args ~ " " ~ origin.toString ~ " " ~ stride.toString;
    return PowerSeriesReport(law,tactic ~ args,tactic ~ "_mean" ~ meanArgs,!rate.zero);
}

unittest {
    import qsym.functional : FunctionSyntax;
    import qsym.ir : Session;
    auto session = Session.open(), a = session.arena;
    PowerSeriesReport report(string source, bool markers=false, string axis="i") {
        FunctionSyntax syntax;
        return powerSeriesReport(a,syntax.run(a,source),markers,axis);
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

    auto pascal = report("sumD(λ(n:ℕ).scaleD(3*(1/2)^n*tgamma(n+3)/tgamma(1+n),δ(2+4*n)))");
    assert(pascal.law.display == "∑(i':ℕ). 1/8·binom(i'+2,2)·(1/2)^i'·δ(2+4·i')[i]");
    assert(pascal.law.mean == "14" && pascal.law.mass == "48");
    assert(!report("sumD(λ(n:ℕ).scaleD((1/2)^n*tgamma(n+3),δ(n)))").tactic.length);
    assert(!report("sumD(λ(n:ℕ).scaleD(2^n*tgamma(n+3)/tgamma(1+n),δ(n)))").tactic.length);
    assert(!report("sumD(λ(n:ℕ).scaleD((1/2)^n*tgamma(n+3)/tgamma(2+n),δ(n)))").tactic.length);

    auto fair = report("sumD(λ(n:ℕ).scaleD(1/2*(1/2)^n,δ(δ(n))))",true,"r");
    assert(fair.law.display == "∑(i:ℕ). (1/2)^(i+1)·δ(i)[r]");
    assert(fair.law.latticePMF == "[r∈ℕ]·(1/2)^(r+1)");
    assert(fair.law.mean == "1" && fair.law.mass == "1");
    auto stride = report("sumD(λ(n:ℕ).scaleD(5*(2/3)^n,δ(1+2*n)))");
    assert(stride.law.mean == "5" && stride.law.mass == "15");
    auto first = report("sumD(λ(n:ℕ).scaleD((0:ℝ)^n,δ(δ(n+7))))",true,"x");
    assert(first.law.display == "δ(7)[x]" && first.law.mean == "7");
    assert(!report("sumD(λ(n:ℕ).scaleD((1:ℝ)^n,δ(n)))").tactic.length);
    assert(!report("sumD(λ(n:ℕ).scaleD((3/2)^n,δ(n)))").tactic.length);
    assert(!report("sumD(λ(n:ℕ).scaleD((-1/2)^n,δ(n)))").tactic.length);
}
