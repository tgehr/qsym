module qsym.parametric;

import qsym.binding : BoundOp;
import qsym.collected : Collected, outcomeType;
import qsym.functional : FunctionResult, FunctionSyntax;
import qsym.ir : Arena, Builtin, Number, Op, Rational, Sort, Term;
import qsym.orbit : LatticeCDF;
import qsym.randomwalkchecked : Walk;
import qsym.report : Report;
import qsym.rowkernel : Coordinate;
import std.conv : text;

@safe:

// Read a checked draw whose domain splits into failure, a point mass
// and a density. Only the density computation depends on the family.
// The boundary test, point, weight and any extra guard must agree.
private struct CheckedDraw {
    Walk w;
    alias w this;
    Term left, right, atom, reciprocal, coordinate;
    bool strict, gaussian;
    Term[] locals;

    // Only use exact scalar identities here. General simplification can
    // extend a partial domain, which cannot establish a guard or a mass.
    uint budget = 768;
    Term reduce(Term t) {
        if (t == Term.init || !budget) return Term.init;
        --budget;
        auto n = a.view(t);
        Number value;
        if (n.sort == Sort.real_ && b.literalNumber(t,value))
            return value.words <= 32 ? a.real_(value.re) : Term.init;
        if (!n.arity) return t;
        Term[] args;
        foreach (i; [n.a,n.b]) if (i != absent) {
            auto x = reduce(a.at(i));
            if (x == Term.init) return x;
            args ~= x;
        }
        if (n.op == Op.mul && n.sort == Sort.real_ && a.isNumber(args[0]) && a.isNumber(args[1])) {
            auto product = a.number(args[0]).re * a.number(args[1]).re;
            return product.words <= 32 ? a.real_(product) : Term.init;
        }
        return a.viewRebuild(t,args);
    }

    Term expression(uint id, bool weight = false) {
        auto c = Coordinate(w);
        return reduce(c.read(id,weight ? [coordinate] ~ locals : locals));
    }

    bool parameterOrNumber(Term t) {
        return t != Term.init && a.sort(t) == Sort.real_ &&
            (a.view(t).op == Op.variable || a.isNumber(t) && a.number(t).re.words <= 32);
    }

    // At a positive width both equality guards and the guard on the
    // partial inverse are discharged. An unrelated guard must survive.
    bool domain(Term g) {
        if (g == Term.init) return false;
        auto nz = a.nonzero(a.sub(right,left));
        if (g == reduce(a.lt(left,right)) || g == reduce(nz)) return true;
        if (g == reduce(a.or_(a.lt(coordinate,left),a.or_(a.lt(right,coordinate),nz))))
            return true;
        return left == a.real_(0) && g == reduce(a.or_(a.nonzero(coordinate),nz));
    }

    bool density(uint id) {
        auto d = node(id);
        if (d.op != BoundOp.distributionWeight || node(d.b).op != BoundOp.distributionLebesgue)
            return false;
        auto body = inside(d.a,BoundOp.lambda);
        if (node(body).op == BoundOp.guard) {
            if (!domain(expression(node(body).a,true))) return false;
            body = node(body).b;
        }
        auto weight = expression(body,true);
        if (weight == Term.init) return false;
        if (atom == left) {
            auto valid = a.and_(a.le(left,coordinate),a.le(coordinate,right));
            if (weight == reduce(a.mask(valid,a.inv(a.sub(right,left))))) return true;
        }
        if (left != a.real_(0) || reciprocal != Term.init) return false;
        auto pi = a.call(Builtin.pi,[]);
        auto root = a.call(Builtin.sqrtR,[a.mul(a.mul(a.real_(2),pi),right)]);
        auto phase = a.mul(a.pow(a.sub(coordinate,atom),2),
            a.mul(a.real_(Rational(-1)/Rational(2)),a.inv(right)));
        gaussian = weight == reduce(a.mul(a.inv(root),a.call(Builtin.expR,[phase])));
        return gaussian;
    }

    bool read(uint root) {
        coordinate = a.variable(Sort.real_,b.freshScalarIndex(root));
        uint source, body;
        if (checkedBind(root,source,body) && variable(success(body),0)) root = source;
        // A partial scalar binding is allowed only when its failed test
        // reaches the original failure marker before any sample.
        if (checkedBind(root,source,body)) {
            auto check = node(source);
            if (check.op != BoundOp.conditional || !failure(check.c)) return false;
            auto value = expression(success(check.b));
            if (value == Term.init || a.view(value).op != Op.inv) return false;
            reciprocal = a.at(a.view(value).a);
            if (!parameterOrNumber(reciprocal) || a.isNumber(reciprocal) ||
                expression(check.a) != a.nonzero(reciprocal)) return false;
            locals = [value,Term.init];
            root = body;
        }
        auto check = node(root);
        if (check.op != BoundOp.conditional || !failure(check.c)) return false;
        Term extra;
        if (node(check.b).op == BoundOp.conditional && failure(node(check.b).c)) {
            extra = expression(check.a);
            if (extra == Term.init) return false;
            check = node(check.b);
        }
        auto domain = expression(check.a);
        if (domain == Term.init || a.view(domain).op != Op.le) return false;
        left = a.at(a.view(domain).a);
        right = a.at(a.view(domain).b);
        if (reciprocal != Term.init) {
            if (left != a.real_(0) || right != a.inv(reciprocal) || extra != Term.init) return false;
            strict = true;
        } else {
            if (!parameterOrNumber(left) || !parameterOrNumber(right) ||
                a.isNumber(left) && a.isNumber(right)) return false;
            strict = extra != Term.init;
            if (strict && extra != a.lt(left,right)) return false;
        }
        auto draw = node(check.b);
        if (draw.op != BoundOp.distributionBind ||
            !variable(success(inside(draw.b,BoundOp.lambda)),0)) return false;
        auto split = node(draw.a);
        if (split.op != BoundOp.conditional) return false;
        auto degenerate = expression(split.a);
        if (degenerate == Term.init || degenerate != reduce(a.equal(left,right)) &&
            degenerate != reduce(a.equal(right,left))) return false;
        atom = expression(inside(split.b,BoundOp.distributionDirac));
        return parameterOrNumber(atom) && density(split.c);
    }
}

Report parametric(Arena a, ref FunctionSyntax syntax, FunctionResult r, string axis) {
    auto b = r.bindings;
    if (b is null || r.exhausted || r.lowered || r.scalarOnly || !b.integrateContinuous() ||
        outcomeType(r,true) != b.scalarType(Sort.real_)) return Report.init;
    auto k = CheckedDraw(Walk(a,b));
    import qsym.strictdraw : strictDraw;
    auto direct = strictDraw(k.w,r.reduction.output.id);
    if (direct.proof.length) {
        k.left = k.atom = direct.lower;
        k.right = direct.upper;
        k.strict = true;
    } else if (!k.read(r.reduction.output.id)) return Report.init;
    auto variables = syntax.scalar.variables;
    bool valid = true;
    string render(Term t, bool lean) {
        if (a.isNumber(t)) {
            auto q = a.number(t).re;
            if (q.integral && q >= Rational(0)) return q.toString;
            return "(" ~ q.toString ~ ")";
        }
        auto n = a.view(t);
        if (direct.proof.length && n.op != Op.variable) {
            auto rendered = lean ? (t == k.left ? direct.lo : direct.hi) : syntax.scalar.format(a,t);
            return "(" ~ rendered ~ ")";
        }
        if (n.op == Op.inv) return "(" ~ render(a.at(n.a),lean) ~ "⁻¹)";
        if (n.op != Op.variable || n.value < 0 || n.value >= variables.length ||
            variables[n.value].sort != Sort.real_) {
            valid = false;
            return null;
        }
        return lean ? text("(ξ.real ",n.value,")") : variables[n.value].name;
    }
    auto inverse = k.reciprocal != Term.init;
    auto lo = render(k.left,false), hi = render(k.right,false), point = render(k.atom,false);
    auto L = render(k.left,true), H = render(k.right,true), P = render(k.atom,true);
    auto limit = inverse ? render(k.reciprocal,false) : hi;
    auto B = inverse ? render(k.reciprocal,true) : H;
    if (!valid) return Report.init;
    if (inverse) hi = limit ~ "⁻¹";
    auto ok = lo ~ (k.strict ? "<" : "≤") ~ limit;
    auto good = L ~ (k.strict ? " < " : " ≤ ") ~ B;
    auto error = "[" ~ limit ~ (k.strict ? "≤" : "<") ~ lo ~ "]";
    string density, kernel, mean, average, cumulative, cdf, tactic;
    enum ns = "Distribution.";
    if (k.gaussian) {
        auto args = P ~ " " ~ H;
        kernel = ns ~ "Gaussian.pdf " ~ args;
        density = "sqrt(2·π·" ~ hi ~ ")⁻¹·exp(-(@axis@-" ~ point ~ ")^2/(2·" ~ hi ~ "))";
        mean = point;
        average = P;
        cdf = ns ~ "Gaussian.Partition.cdf " ~ args;
        cumulative = "1/2+1/2·erf((" ~ axis ~ "-" ~ point ~ ")/sqrt(2·" ~ hi ~ "))";
        tactic = "qsym_parametric_gaussian " ~ args;
    } else {
        auto args = L ~ " " ~ H;
        kernel = ns ~ "Uniform.pdf " ~ args;
        auto height = inverse ? limit : (lo == "0" ? hi : "(" ~ hi ~ "-" ~ lo ~ ")") ~ "⁻¹";
        density = "[" ~ lo ~ "≤@axis@∧@axis@≤" ~ hi ~ "]·" ~ height;
        mean = (lo == "0" ? hi : "(" ~ lo ~ "+" ~ hi ~ ")") ~ "·(1/2)";
        average = "(" ~ L ~ "+" ~ H ~ ")/2";
        cdf = ns ~ "Parametric.uniformCDF " ~ args;
        cumulative = "max(min(" ~ axis ~ "," ~ hi ~ ")-" ~ lo ~ ",0)·" ~ height;
        tactic = inverse ? "qsym_parametric_inverse " ~ B : "qsym_parametric_uniform " ~ args;
    }
    auto display = "(" ~ density ~ ")·λ[@axis@]";
    auto literal = ns ~ "Convolution.law (" ~ kernel ~ ")";
    if (!k.strict) {
        auto test = "if " ~ hi ~ "=" ~ lo ~ " then ";
        auto same = "if " ~ (k.gaussian ? H ~ " = " ~ L : L ~ " = " ~ H) ~ " then ";
        display = test ~ "δ(" ~ point ~ ")[@axis@] else " ~ display;
        literal = same ~ "some (δᵐ " ~ P ~ ") else " ~ literal;
        cumulative = test ~ "[" ~ point ~ "≤" ~ axis ~ "] else " ~ cumulative;
        cdf = same ~ "(fun t => if " ~ P ~ " ≤ t then 1 else 0) else " ~ cdf;
    }
    auto active = "if " ~ ok ~ " then ", live = "if " ~ good ~ " then ";
    auto law = Collected(active ~ display ~ " else 0","ℝ",live ~ literal ~ " else Distribution.zeroValue",
        "1","fun x : ℝ => x",active ~ mean ~ " else 0",error,"[" ~ ok ~ "]");
    average = live ~ average ~ " else 0";
    cdf = "(" ~ live ~ cdf ~ " else (fun _ => 0))";
    auto relation = "Parametric.Observed (errorProbability ξ) (" ~ average ~ ") " ~ cdf;
    auto report = Report(law,relation,"qsym_parametric_eval\n  " ~ tactic,
        "exact (reported γ ξ ρ).1.2.2.1",true);
    report.meanFromLaw = report.symbolicLaw = true;
    report.leanMean = average;
    report.leanError = live ~ "0 else 1";
    report.lowerRay = LatticeCDF(active ~ cumulative ~ " else 0",cdf,
        "have h := (reported γ ξ ρ).1.2.2.2 t\n  rw [sourceSound γ ξ ρ] at h\n  exact h",false);
    if (direct.proof.length) {
        import qsym.report : ObservedTerms;
        report.tactic = report.meanTactic = report.lowerRay.tactic = null;
        report.terms = new ObservedTerms(direct.proof,
            "(reported γ ξ ρ).1.2.2.1", "(reported γ ξ ρ).2.2");
        report.lowerRay.proof = "(reported γ ξ ρ).1.2.2.2 t";
    }
    return report;
}
