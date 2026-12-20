module qsym.symmetric;

import qsym.binding : Bindings, BoundNode, BoundOp;
import qsym.collected : Collected;
import qsym.functional : FunctionResult, FunctionSyntax;
import qsym.ir : Arena, Builtin, Number, Op, Rational, Sort, Term;
import qsym.report : Report;
import std.array : join;
import std.conv : text;

@safe:

// On an open parameter domain, normalize a sum of points sharing a
// positive likelihood. A support test may make the ENTIRE law empty.
// A missing value outside the open domain must not become zero evidence.
private struct FiniteBranch {
    Arena a;
    Bindings b;
    Term parameter, extent;
    uint fuel = 1024;
    struct Atom {
        Term value;
        string lean;
        Rational weight;
    }
    Atom[] atoms;
    Term[] common;
    uint[] maps;
    Rational total;

    BoundNode node(uint id) { return b.node(b.at(id)); }
    Term scalar(uint id) {
        auto n = node(id);
        return n.op == BoundOp.scalar ? a.at(n.data) : Term.init;
    }

    // Positions need only be defined. Reciprocals, radicals, and the
    // likelihood we divide out need a stronger local sign certificate.
    string realTerm(Term t, bool positive = false) {
        if (!fuel || t == Term.init || a.sort(t) != Sort.real_) return null;
        --fuel;
        auto n = a.view(t);
        if (n.op == Op.variable)
            return !positive || t == parameter ? text("(ξ.real ",n.value,")") : null;
        Number r;
        if (b.literalNumber(t,r) && r.re.words <= 64)
            return !positive || r.re > Rational(0) ? "(" ~ r.re.toString ~ ")" : null;
        auto f = n.op == Op.builtin ? cast(Builtin)n.value : Builtin.invalid;
        if (f == Builtin.pi) return "Real.pi";
        if (f == Builtin.expR || f == Builtin.sqrtR || n.op == Op.inv) {
            auto x = realTerm(a.at(n.a),f != Builtin.expR);
            if (!x.length) return null;
            if (n.op == Op.inv) return "(" ~ x ~ ")⁻¹";
            return (f == Builtin.expR ? "(Real.exp " : "(Real.sqrt ") ~ x ~ ")";
        }
        if (n.op == Op.pow) {
            auto x = realTerm(a.at(n.a),positive);
            return x.length ? text("(",x," ^ (",n.value," : ℕ))") : null;
        }
        if (n.op != Op.mul && n.op != Op.add) return null;
        auto x = realTerm(a.at(n.a),positive), y = realTerm(a.at(n.b),positive);
        return x.length && y.length ? "(" ~ x ~ (n.op == Op.mul ? " * " : " + ") ~ y ~ ")" : null;
    }

    bool comparison(uint id, Op op, Term x, Term y) {
        auto p = scalar(id);
        if (p == Term.init) return false;
        auto test = a.view(p);
        return test.op == op && a.at(test.a) == x && a.at(test.b) == y;
    }

    uint openGuard(uint id) {
        auto item = node(id);
        if (item.op == BoundOp.guard && comparison(item.a,Op.le,a.real_(0),parameter))
            return item.b;
        return id;
    }

    // A deterministic continuation may sit outside the entire case split.
    // Substitute each atom at the binder and re-check every intermediate
    // map. Even a discarded partial argument would invalidate the bind.
    Term applyMap(uint id, Term value) {
        if (!fuel) return Term.init;
        --fuel;
        auto n = node(id);
        if (n.op == BoundOp.variable && n.data == 0) return value;
        if (n.op == BoundOp.scalar) return a.at(n.data);
        if (n.op != BoundOp.primitive || n.c != uint.max) return Term.init;
        Term[] children;
        foreach (j; [n.a,n.b]) if (j != uint.max) {
            auto operand = applyMap(j,value);
            if (operand == Term.init) return Term.init;
            children ~= operand;
        }
        return a.viewRebuild(a.at(n.data),children,true);
    }

    bool collect(uint id, Term[] factors, Rational weight, Term support) {
        if (!fuel || atoms.length >= 16) return false;
        --fuel;
        auto n = node(openGuard(id));
        if (n.op == BoundOp.distributionAdd)
            return collect(n.a,factors,weight,support) && collect(n.b,factors,weight,support);
        if (n.op == BoundOp.distributionScale) {
            auto k = openGuard(n.a), factor = node(k);
            if (factor.op == BoundOp.primitive && a.view(a.at(factor.data)).op == Op.mask) {
                auto p = scalar(openGuard(factor.a));
                if (p == Term.init) return false;
                if (p != a.boolean(true)) {
                    if (support != Term.init && p != support) return false;
                    support = p;
                }
                k = openGuard(factor.b);
            }
            auto t = scalar(k);
            if (!realTerm(t,true).length) return false;
            Number r;
            if (b.literalNumber(t,r)) weight = weight * r.re;
            else factors = factors ~ t;
            return collect(n.b,factors,weight,support);
        }
        if (n.op != BoundOp.distributionDirac) return false;
        auto t = scalar(openGuard(n.a)), value = realTerm(t);
        if (!value.length) return false;
        foreach_reverse (k; maps) {
            t = applyMap(k,t);
            value = realTerm(t);
            if (!value.length) return false;
        }
        if (!atoms.length) {
            common = factors;
            extent = support;
        } else if (factors != common || extent != support) return false;
        atoms ~= Atom(t,value,weight);
        total = total + weight;
        return total.words <= 256;
    }

    bool read(uint root) {
        auto branch = node(root);
        while (branch.op == BoundOp.distributionBind) {
            auto f = node(branch.b);
            if (!fuel || f.op != BoundOp.lambda || node(f.a).op != BoundOp.distributionDirac) return false;
            --fuel;
            maps ~= node(f.a).a;
            branch = node(branch.a);
        }
        if (branch.op != BoundOp.conditional) return false;
        auto test = scalar(branch.a);
        if (test == Term.init) return false;
        auto p = a.view(test);
        if (p.op != Op.lt || a.at(p.a) != a.real_(0)) return false;
        parameter = a.at(p.b);
        if (a.view(parameter).op != Op.variable) return false;
        auto empty = node(branch.c);
        if (empty.op != BoundOp.guard || !comparison(empty.a,Op.lt,parameter,a.real_(0)) ||
            node(empty.b).op != BoundOp.distributionZero) return false;
        return collect(branch.b,null,Rational(1),Term.init);
    }

    bool opposite(Term x, Term y) {
        auto p = a.view(x);
        return p.op == Op.mul && (a.at(p.a) == y && a.at(p.b) == a.real_(-1) ||
                                  a.at(p.b) == y && a.at(p.a) == a.real_(-1));
    }

    Report render(string axis, ref FunctionSyntax syntax) {
        auto p = syntax.scalar.format(a,parameter), c = realTerm(parameter);
        if (!c.length || !atoms.length) return Report.init;
        string live = "0<" ~ p, dead = p ~ "≤0", support = "True";
        if (extent != Term.init) {
            auto cut = a.view(extent);
            if (cut.op != Op.le && cut.op != Op.lt) return Report.init;
            auto x = a.at(cut.a), y = a.at(cut.b);
            auto l = realTerm(x), r = realTerm(y);
            if (!l.length || !r.length) return Report.init;
            support = l ~ (cut.op == Op.le ? " ≤ " : " < ") ~ r;
            live ~= "∧" ~ syntax.scalar.format(a,extent);
            dead ~= "∨" ~ syntax.scalar.format(a,cut.op == Op.le ? a.lt(y,x) : a.le(y,x));
        }
        auto domain = "guard(" ~ p ~ "≠0,";
        auto legal = "if " ~ c ~ " ≠ 0 then ";
        auto enabled = "if 0 < " ~ c ~ " ∧ " ~ support ~ " then ";
        string view(string x) { return domain ~ "if " ~ live ~ " then " ~ x ~ " else 0)"; }
        string score(string x) { return legal ~ "some (" ~ enabled ~ x ~ " else 0) else none"; }
        string[] points, proof, cdf, ray, pmf, mean, average;
        foreach (atom; atoms) {
            auto x = syntax.scalar.format(a,atom.value), y = atom.lean;
            auto weight = (atom.weight / total).toString;
            auto k = weight == "1" ? "" : weight ~ "·";
            auto q = "(" ~ weight ~ ") ";
            points ~= k ~ "δ(" ~ x ~ ")[@axis@]";
            proof ~= q ~ "•ᵐ δᵐ " ~ y;
            pmf ~= k ~ "[" ~ axis ~ "=" ~ x ~ "]";
            cdf ~= k ~ "[" ~ x ~ "≤" ~ axis ~ "]";
            ray ~= q ~ "* (if " ~ y ~ " ≤ t then 1 else 0)";
            mean ~= k ~ "(" ~ x ~ ")";
            average ~= q ~ "* " ~ y;
        }
        string display = view(points.join("+"));
        string literal = legal ~ "(" ~ enabled ~ "some (" ~ proof.join(" +ᵐ ") ~
            ") else Distribution.zeroValue) else none";
        bool centered = atoms.length == 2 && atoms[0].weight == atoms[1].weight &&
            (opposite(atoms[0].value,atoms[1].value) || opposite(atoms[1].value,atoms[0].value));
        auto law = Collected(display,"ℝ",literal);
        law.latticePMF = view(pmf.join("+"));
        law.error = domain ~ "[" ~ dead ~ "])";
        law.mean = centered ? domain ~ "0)" : view(mean.join("+"));
        auto report = Report(law,"PartialLaw","qsym_partial_law " ~ c ~ " (" ~ support ~ ")",
            "qsym_partial_score",true);
        report.symbolicLaw = true;
        report.leanError = legal ~ "some (" ~ enabled ~ "0 else 1) else none";
        report.leanMean = centered ? legal ~ "some 0 else none" : score(average.join(" + "));
        report.lowerRay.display = view(cdf.join("+"));
        report.lowerRay.lean = score(ray.join(" + "));
        report.lowerRay.tactic = "qsym_partial_score";
        return report;
    }
}

package Report symmetricLaw(Arena a, FunctionResult result, string axis, ref FunctionSyntax syntax) {
    if (result.bindings is null || result.exhausted || result.lowered || result.scalarOnly)
        return Report.init;
    auto branch = FiniteBranch(a,result.bindings);
    if (!branch.read(result.reduction.output.id)) return Report.init;
    return branch.render(axis,syntax);
}

unittest {
    import qsym.ir : Session;
    auto session = Session.open(), a = session.arena;
    FunctionSyntax syntax;
    syntax.declare("t:ℝ");
    syntax.declare("z:ℝ");
    Report law(string terms, string inactive = "guard(t<0,zeroD(ℝ))") {
        auto result = syntax.run(a,"if 0<t then " ~ terms ~ " else " ~ inactive);
        return symmetricLaw(a,result,"u",syntax);
    }

    // A common scale can multiply a sum of points with unequal weights.
    auto d = law("scaleD(exp(z),addD(δ(t),scaleD(3,δ(z))))");
    assert(d.law.display == "guard(t≠0,if 0<t then 1/4·δ(t)[@axis@]+3/4·δ(z)[@axis@] else 0)");
    assert(d.law.error == "guard(t≠0,[t≤0])");
    assert(law("addD(δ(1/t),addD(δ(t),δ(z)))").law.literal.length);
    assert(!law("scaleD(z,δ(t))").law.literal.length);
    assert(!law("addD(scaleD(t,δ(t)),scaleD(exp(z),δ(z)))").law.literal.length);
    assert(!law("δ(1/z)").law.literal.length);
    assert(!law("δ(t)","guard(t<0,δ(z))").law.literal.length);
}
