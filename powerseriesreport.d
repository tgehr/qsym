module qsym.powerseriesreport;

import std.conv : text, to;
import qsym.binding : BoundNode, BoundOp;
import qsym.collected : Collected, outcomeType;
import qsym.functional : FunctionResult, FunctionSyntax;
import qsym.ir : Arena, Builtin, Number, Op, Rational, Sort, Term;
import qsym.types : TypeId;
import qsym.orbit : Reader, LatticeLaw, power;

@safe:

struct PowerSeriesReport {
    Collected law;
    string tactic, meanTactic;
    bool indexed;
    string leanError, leanMean;
}

/// Normalize W·q^n, W·q^n/n! and W·binom(n+k,k)·q^n on ℕ and transport the result
/// through a natural affine map. A geometric series requires q < 1.
/// The initial multiplier may be unrelated to q. All factors are strict,
/// including those at an index where the numerator happens to vanish.
PowerSeriesReport powerSeriesReport(Arena a, FunctionResult result, bool markers, string axis,
                                     FunctionSyntax* syntax = null) {
    auto ty = outcomeType(result,markers);
    auto b = result.bindings;
    if (ty == TypeId.init || ty != b.scalarType(Sort.natural)) return PowerSeriesReport.init;
    auto d = b.node(result.reduction.output);
    auto outer = d;
    bool checked = d.op == BoundOp.conditional;
    if (checked) {
        if (!markers || syntax is null || b.node(b.at(d.a)).op != BoundOp.scalar) return PowerSeriesReport.init;
        auto bad = b.node(b.at(d.c));
        if (bad.op != BoundOp.distributionDirac || b.node(b.at(bad.a)).op != BoundOp.distributionZero)
            return PowerSeriesReport.init;
        d = b.node(b.at(d.b));
    }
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

    Term parameter, logWeight;
    Rational multiplier = Rational(1), rate, exponent;
    bool denominator, powerSeen, exponential, pascal;
    uint shift;
    Rational shape;
    string radical;
    uint fuel = 32;
    bool prefactor(uint id, bool inverse) {
        if (!fuel) return false;
        --fuel;
        Number v;
        auto t = a.at(id), op = a.view(t);
        if (op.op == Op.mul) return prefactor(op.a,inverse) && prefactor(op.b,inverse);
        if (!inverse && !exponential && op.op == Op.builtin && op.value == Builtin.expR) {
            exponential = true;
            if (checked) logWeight = a.viewChild(t,0);
            else {
                if (!b.literalNumber(a.viewChild(t,0),v) || v.words > 512) return false;
                exponent = v.re;
            }
            return true;
        }
        // A positive real prefactor cancels under normalization.
        // Keep it in the mass and in the checked source equality.
        if (!inverse && !radical && op.op == Op.builtin &&
            (op.value == Builtin.sqrtR || op.value == Builtin.powerR) &&
            b.literalNumber(a.viewChild(t,0),v) && v.words <= 512 && v.re > Rational(0)) {
            auto base = "(" ~ v.re.toString ~ " : ℝ)";
            if (op.value == Builtin.sqrtR) radical = "Real.sqrt " ~ base;
            else {
                if (!b.literalNumber(a.viewChild(t,1),v) || v.words > 512) return false;
                radical = base ~ " ^ (" ~ v.re.toString ~ " : ℝ)";
            }
            return true;
        }
        if (!b.literalNumber(t,v) || v.words > 512 || v.re <= Rational(0)) return false;
        multiplier = multiplier * (inverse ? v.re.inverse : v.re);
        return multiplier.words <= 512;
    }
    bool factors(uint id, bool inverse = false) {
        if (!fuel) return false;
        --fuel;
        auto n = b.node(b.at(id));
        Number v;
        if (n.op == BoundOp.scalar) return prefactor(n.data,inverse);
        if (!inverse && !shift && !denominator &&
            (reader.pascalColumn(id,shift) || reader.risingProduct(id,shape))) {
            if (!shift && shape.small && shape.integer <= 4096) shift = cast(uint)shape.integer;
            pascal = denominator = true;
            return true;
        }
        if (n.op != BoundOp.primitive) return false;
        auto op = a.view(a.at(n.data));
        if (op.op == Op.mul) return factors(n.a,inverse) && factors(n.b,inverse);
        if (op.op == Op.inv && !inverse) return factors(n.a,true);
        if (inverse) {
            if (denominator || (gammaShift(id) != 1 && !reader.factorialProduct(id))) return false;
            denominator = true;
            return true;
        }
        if (!pascal && !shift && (shift = gammaShift(id)) != 0) return true;
        if (!powerSeen && builtin(n,Builtin.powRN) && index(n.b)) {
            auto x = b.node(b.at(n.a));
            if (checked) {
                if (x.op != BoundOp.scalar) return false;
                parameter = a.at(x.data);
                powerSeen = true;
                return a.view(parameter).op == Op.variable && a.sort(parameter) == Sort.real_;
            }
            if (x.op != BoundOp.scalar || !b.literalNumber(a.at(x.data),v) ||
                v.words > 512 || v.re < Rational(0)) return false;
            powerSeen = true;
            rate = v.re;
            return true;
        }
        return false;
    }
    if (!factors(row.a) || !powerSeen) return PowerSeriesReport.init;
    if (checked) {
        auto slot = a.view(parameter).value;
        auto vars = syntax.scalar.variables;
        if (!denominator || shift || pascal || radical || !multiplier.one || !exponential ||
            logWeight != a.neg(parameter) ||
            slot >= vars.length || a.at(b.node(b.at(outer.a)).data) != a.le(a.real_(0),parameter))
            return PowerSeriesReport.init;
        return checkedSeries(axis,vars[slot].name,text("(ξ.real ",slot,")"),origin,stride);
    }
    if ((shift && (!denominator || rate.words*shift > 4096)) ||
        ((!denominator || shift || pascal) && rate >= Rational(1)) ||
        (radical && (!pascal || shift)))
        return PowerSeriesReport.init;

    // Γ(i+s)/Γ(i+1) = (s-1)! · binom(i+s-1,s-1).
    if (shift && !pascal) foreach (j; 1 .. shift) multiplier = multiplier * Rational(j);
    auto q = rate.toString;
    auto p = multiplier.toString;
    if (exponential) p = "(" ~ p ~ ") * Real.exp (" ~ exponent.toString ~ ")";
    auto point = (origin.zero ? "" : origin.toString ~ " + ") ~
        (stride.one ? "i" : stride.toString ~ " * i");
    auto args = " (" ~ p ~ ") (" ~ q ~ ") (fun i : ℕ => " ~ point ~ ")";
    if (pascal && !shift) {
        if (radical) p = "(" ~ p ~ ") * " ~ radical;
        return risingSeries(shape,rate,p,origin,stride,point,axis);
    }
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
        law.scalarPMF = lattice.pmf(axis,true,true);
        string weight;
        if (poisson || shift) {
            weight = poisson ? "Real.exp (-(" ~ q ~ ")) * (" ~ q ~ ")^i / (i.factorial : ℝ)"
                : "(1 - (" ~ q ~ "))^" ~ shift.to!string ~ " * ((i+" ~ (shift-1).to!string ~
                    ").choose i : ℝ) * (" ~ q ~ ")^i";
        } else {
            weight = "(1 - (" ~ q ~ ")) * (" ~ q ~ ")^i";
        }
        law.literal = "Distribution.seriesD (fun i => (" ~ weight ~ ") •ᵐ δᵐ (" ~ point ~ "))";
    }
    auto tactic = shift ? "qsym_pascal" : poisson ? "qsym_factorial" : "qsym_geometric_rows";
    if (shift) args = " " ~ (shift-1).to!string ~ args;
    auto meanArgs = args ~ " " ~ origin.toString ~ " " ~ stride.toString;
    return PowerSeriesReport(law,tactic ~ args,tactic ~ "_mean" ~ meanArgs,!rate.zero);
}

/// A generalized Pascal coefficient. Its complement power is real even
/// when r is a literal positive integer too large to expand economically.
private PowerSeriesReport risingSeries(Rational shape, Rational rate, string p,
        Rational origin, Rational stride, string point, string axis) {
    auto r = shape.toString, q = rate.toString, stop = Rational(1) - rate;
    auto n = axis == "i" ? "i'" : "i";
    auto j = axis == "j" ? "j'" : "j";
    string weight(string i) {
        return "(" ~ stop.toString ~ ")^(" ~ r ~ ")·(" ~ q ~ ")^" ~ i ~
            "·(∏(" ~ j ~ "<" ~ i ~ "). (" ~ r ~ "+" ~ j ~ ")/(1+" ~ j ~ "))";
    }
    auto output = (origin.zero ? "" : origin.toString ~ "+") ~
        (stride.one ? "" : stride.toString ~ "·") ~ n;
    auto display = "∑(" ~ n ~ ":ℕ). " ~ weight(n) ~ "·δ(" ~ output ~ ")[" ~ axis ~ "]";
    auto initial = "(1 - (" ~ q ~ ")) ^ (" ~ r ~ " : ℝ)";
    auto mass = "(" ~ p ~ ") / (" ~ initial ~ ")";
    auto mean = (origin + stride*shape*rate/stop).toString;
    auto literal = "Distribution.seriesD (fun i => ((" ~ initial ~ ") * " ~
        "Distribution.Rising.coeff (" ~ r ~ ") i * (" ~ q ~ ")^i) •ᵐ δᵐ (" ~ point ~ "))";
    auto law = Collected(display,"ℕ",literal,mass,"fun x => (x : ℝ)",mean,"0",mass);
    auto index = origin.zero ? axis : "(" ~ axis ~ "-" ~ origin.toString ~ ")";
    if (!stride.one) index = "(" ~ index ~ "/" ~ stride.toString ~ ")";
    law.latticePMF = "[" ~ index ~ "∈ℕ]·" ~ weight(index);
    auto args = " (" ~ r ~ ") (" ~ p ~ ") (" ~ q ~ ") (fun i : ℕ => " ~ point ~ ")";
    return PowerSeriesReport(law,"qsym_rising" ~ args,
        "qsym_rising_mean" ~ args ~ " " ~ origin.toString ~ " " ~ stride.toString,true);
}

/// A checked Poisson rate retains the failed-check outcome. Use a
/// separate certificate for the unbounded identity test.
private PowerSeriesReport checkedSeries(string axis, string q, string Q,
                                        Rational origin, Rational stride) {
    auto valid = "0≤" ~ q;
    auto guard = "[" ~ valid ~ "]";
    auto ok = "0 ≤ " ~ Q;
    string i = "i";
    while (i == q || i == axis) i ~= "₁";
    auto start = origin.zero ? "" : origin.toString ~ "+";
    auto step = stride.one ? "" : stride.toString ~ "·";
    auto point = start ~ step ~ i;
    string weight(string n) { return "exp(-" ~ q ~ ")·" ~ q ~ "^" ~ n ~ "/" ~ n ~ "!"; }
    auto display = text(guard,"·∑(",i,":ℕ). ",weight(i),"·δ(",point,")[@axis@]");
    auto image = text(origin.toString," + ",stride.toString," * i");
    auto x = text("(fun i : ℕ => ",image,")");
    auto literal = text("if ",ok," then Distribution.seriesD (fun i =>\n    (Real.exp (-",Q,
        ") * ",Q,"^i / (i.factorial : ℝ)) •ᵐ δᵐ (",image,")) else Distribution.zeroValue");
    auto mean = text("if ",valid," then ",start,step,q," else ⊥");
    auto law = Collected(display,"ℕ",literal,"1","fun x : ℕ => (x : ℝ)",mean,"[" ~ q ~ "<0]",guard);
    auto index = origin.zero ? axis : axis ~ "-" ~ origin.toString;
    if (!stride.one) index = (origin.zero ? index : "(" ~ index ~ ")") ~ "/" ~ stride.toString;
    auto n = stride.one && origin.zero ? index : "(" ~ index ~ ")";
    law.latticePMF = text(guard,"·[",index,"∈ℕ]·",weight(n));
    auto tactic = "qsym_checked_factorial " ~ Q ~ " " ~ x;
    auto moment = text("intro h\n  refine Distribution.BinaryWalk.projectedMean (reported γ ξ ρ) h ?_\n  ",
        "unfold errorProbability at h\n  unfold displayed average\n  split_ifs at * <;> try norm_num at h\n  ",
        "exact Distribution.factorialFirst ",Q," ",origin.toString," ",stride.toString," ",x," (fun _ => rfl)");
    return PowerSeriesReport(law,tactic,moment,true,
        "if " ~ ok ~ " then 0 else 1",text("((",origin.toString,":ℕ):ℝ)+((",stride.toString,":ℕ):ℝ)*",Q));
}

unittest {
    import qsym.functional : FunctionSyntax;
    import qsym.ir : Session;
    auto session = Session.open(), a = session.arena;
    PowerSeriesReport report(string source, bool markers=false, string axis="i") {
        FunctionSyntax syntax;
        syntax.unfinished = true;
        return powerSeriesReport(a,syntax.run(a,source),markers,axis);
    }
    PowerSeriesReport checked(string condition = "0≤l", string weight = "exp(-l)*l^n",
                              string point = "n", string fallback = "δ(zeroD(ℕ))") {
        auto syntax = new FunctionSyntax;
        syntax.unfinished = true;
        syntax.declare("l:ℝ");
        syntax.declare("p:ℝ");
        auto source = "if " ~ condition ~ " then sumD(λ(n:ℕ).scaleD(" ~ weight ~
            "/(prodN(n,λ(j:ℕ).j+1):ℝ),δ(δ(" ~ point ~ ")))) else " ~ fallback;
        auto result = syntax.run(a,source);
        return powerSeriesReport(a,result,true,"r",syntax);
    }
    auto variable = checked();
    assert(variable.law.latticePMF == "[0≤l]·[r∈ℕ]·exp(-l)·l^r/r!");
    assert(variable.law.mean == "if 0≤l then l else ⊥");
    assert(checked("0≤l","exp(-l)*l^n","5+3*n").law.mean == "if 0≤l then 5+3·l else ⊥");
    assert(!checked("0≤p").tactic.length);
    assert(!checked("0≤l","exp(-p)*l^n").tactic.length);
    assert(!checked("0≤l","2*exp(-l)*l^n").tactic.length);
    assert(!checked("0≤l","exp(-l)*l^n","n","δ(δ(0))").tactic.length);
    auto scaled = report("sumD(λ(n:ℕ).scaleD(3*(1/2)^n/tgamma(n+1),δ(n)))");
    assert(scaled.law.display == "∑(i':ℕ). exp(-1/2)·(1/2)^i'/i'!·δ(i')[i]");
    assert(scaled.law.mean == "1/2" && scaled.law.mass == "(3) * Real.exp (1/2)");
    PowerSeriesReport product(string g, string count = "n") {
        return report("sumD(λ(n:ℕ).scaleD(3*(1/2)^n/(prodN(" ~ count ~ ",λ(j:ℕ)." ~ g ~ "):ℝ),δ(n)))");
    }
    assert(product("1+j").law.display == scaled.law.display);
    assert(product("j+1").law.mean == scaled.law.mean);
    assert(!product("j+2").tactic.length);
    assert(!product("1+n").tactic.length);
    assert(!product("1+j","1+n").tactic.length);
    auto batches = report("sumD(λ(n:ℕ).scaleD(4^n/tgamma(1+n),δ(δ(3*n+5))))",true,"x");
    assert(batches.law.display == "∑(i:ℕ). exp(-4)·4^i/i!·δ(5+3·i)[x]");
    assert(batches.law.mean == "17");
    auto zero = report("sumD(λ(n:ℕ).scaleD(0^n/tgamma(1+n),δ(n)))");
    assert(!zero.indexed && zero.law.display == "δ(0)[i]" && zero.law.mean == "0");
    assert(!report("sumD(λ(n:ℕ).scaleD((-2)^n/tgamma(1+n),δ(n)))").tactic.length);
    assert(!report("sumD(λ(n:ℕ).scaleD(2^n/tgamma(2+n),δ(n)))").tactic.length);
    assert(!report("sumD(λ(n:ℕ).scaleD(2^n/tgamma(1+n),δ(n*n)))").tactic.length);

    auto pascal = report("sumD(λ(n:ℕ).scaleD(3*(1/2)^n*tgamma(n+3)/tgamma(1+n),δ(2+4*n)))");
    assert(pascal.law.display == "∑(i':ℕ). 1/8·choose(i'+2,i')·(1/2)^i'·δ(2+4·i')[i]");
    assert(pascal.law.mean == "14" && pascal.law.mass == "48");
    assert(!report("sumD(λ(n:ℕ).scaleD((1/2)^n*tgamma(n+3),δ(n)))").tactic.length);
    assert(!report("sumD(λ(n:ℕ).scaleD(2^n*tgamma(n+3)/tgamma(1+n),δ(n)))").tactic.length);
    assert(!report("sumD(λ(n:ℕ).scaleD((1/2)^n*tgamma(n+3)/tgamma(2+n),δ(n)))").tactic.length);

    PowerSeriesReport column(string top, string lower) {
        return report("sumD(λ(n:ℕ).scaleD((1/2)^n*(choose(" ~ top ~ "," ~ lower ~ "):ℝ),δ(n)))");
    }
    foreach (k; ["3", "n"]) {
        auto r = column("n+3",k);
        assert(r.law.mean == "4" && r.law.mass == "16");
    }
    assert(column("n+1","1").law.mean == "2");
    assert(!column("n+3","2").tactic.length);
    assert(!column("2*n+3","3").tactic.length);
    assert(!column("n+3","n+1").tactic.length);

    PowerSeriesReport rising(string shape, string divisor = "1+j", string n = "n",
                             string rate = "1/2", string prefactor = "6") {
        auto ratio = "prodN(" ~ n ~ ",λ(j:ℕ).(" ~ shape ~ "+j)/((" ~ divisor ~ "):ℝ))";
        return report("sumD(λ(n:ℕ).scaleD(" ~ prefactor ~ "*(" ~ rate ~ ")^n*" ~ ratio ~ ",δ(2+4*n)))");
    }
    assert(rising("(3:ℝ)").law.display == pascal.law.display);
    assert(rising("(3:ℝ)").law.mass == "48");
    assert(rising("(3/2:ℝ)").law.mean == "8");
    assert(rising("(3/2:ℝ)","1+j","n","1/2","sqrt(2)/2").law.mean == "8");
    assert(!rising("(3:ℝ)","2+j").tactic.length);
    assert(!rising("(3:ℝ)","j").tactic.length);
    assert(!rising("(3:ℝ)","1+j","1+n").tactic.length);
    assert(!rising("(3:ℝ)","1+j","n","1").tactic.length);
    assert(!rising("(n:ℝ)").tactic.length);
    assert(!rising("(-2:ℝ)").tactic.length);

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
