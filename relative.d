module qsym.relative;

import qsym.binding : Bindings, BoundOp;
import qsym.budget : Budget, Limit;
import qsym.collected : Collected, outcomeType, scalarCarrier;
import qsym.elementary : Elementary;
import qsym.factorreport : positive;
import qsym.functional : FunctionResult;
import qsym.gaussianreport : square;
import qsym.ir : Arena, Builtin, Number, Op, Rational;
import qsym.report : Report;
import qsym.types : TypeId;
import std.algorithm : sort;
import std.array : join;
import std.conv : text;

@safe:

// Record the original product as well as its proposed normal form.
// A closed positive scale is q · sqrt(r · π^k) · exp(t). Each factor
// must pass domain checks even when the incoming path has zero weight.
private struct Likelihood {
    Rational q = Rational(1), r = Rational(1), t;
    int k;
    string[] factors, exponents;

    bool multiply(Arena a, Bindings b, uint id, ref uint budget) {
        if (!budget) return false;
        --budget;
        auto x = a.at(id), n = a.view(x);
        if (n.op == Op.mul)
            return multiply(a,b,n.a,budget) && multiply(a,b,n.b,budget);
        Number v;
        if (b.literalNumber(x,v)) {
            if (v.re < Rational(0) || v.words > 32) return false;
            q = q*v.re;
            return q.words <= 64;
        }
        if (n.op == Op.builtin && n.value == Builtin.expR) {
            if (!b.literalNumber(a.at(n.a),v) || v.words > 32) return false;
            t = t+v.re;
            exponents = exponents ~ ("Real.exp (" ~ v.re.toString ~ ")");
            return t.words <= 64;
        }
        Rational sq;
        int power;
        if (!square(a,id,sq,power,budget)) return false;
        auto factor = positive(a,b,id,budget);
        if (!factor.length) return false;
        factors = factors ~ factor;
        r = r*sq;
        k += power;
        return r.words <= 64 && -16 <= k && k <= 16;
    }

    string raw() {
        string[] pieces = ["(" ~ q.toString ~ " : ℝ)"];
        pieces ~= factors;
        if (exponents.length) pieces ~= "(" ~ exponents.join(" * ") ~ ")";
        return "(" ~ pieces.join(" * ") ~ ")";
    }
}

private struct Leaf {
    Likelihood weight;
    Rational point;
    string literal;
    Rational coefficient, radicand;
    int residual;
    string name;

    string value(bool lean, bool factor = false) {
        string[] pieces;
        if (!coefficient.one) pieces ~= "(" ~ coefficient.toString ~ ")";
        if (!radicand.one) pieces ~= (lean ? "Real.sqrt (" : "sqrt(") ~ radicand.toString ~ ")";
        foreach (j; 0 .. (residual < 0 ? -residual : residual)) {
            auto term = lean ? "Real.sqrt Real.pi" : "sqrt(π)";
            pieces ~= residual < 0 ? (lean ? "(" ~ term ~ ")⁻¹" : term ~ "⁻¹") : term;
        }
        if (!weight.t.zero)
            pieces ~= (lean ? "Real.exp (" : "exp(") ~ weight.t.toString ~ ")";
        if (!pieces.length) return "1";
        if (!lean && !factor && !coefficient.one) pieces[0] = coefficient.toString;
        return pieces.join(lean ? " * " : "·");
    }
}

// A score-independent projection of a finite tree. We require a
// positive normalizer and explicit success atoms. The original tree
// and all of its zero paths remain in the proof of each pairing.
package Report relativeWeights(Arena a, FunctionResult result, bool checked) {
    auto ty = outcomeType(result,checked);
    if (ty == TypeId.init) return Report.init;
    auto b = result.bindings, type = scalarCarrier(b.typePool.view(ty).kind);
    if (!type.length) return Report.init;

    Leaf[] leaves;
    uint budget = 512;
    bool walk(uint id, Likelihood w) {
        if (!budget || leaves.length >= 24) return false;
        --budget;
        auto n = b.node(b.at(id));
        switch (n.op) {
            case BoundOp.distributionScale:
                auto s = b.node(b.at(n.a));
                return s.op == BoundOp.scalar && w.multiply(a,b,s.data,budget) && walk(n.b,w);
            case BoundOp.distributionAdd:
                return walk(n.a,w) && walk(n.b,w);
            case BoundOp.distributionZero: return true;
            case BoundOp.distributionDirac:
                if (checked) {
                    n = b.node(b.at(n.a));
                    if (n.op == BoundOp.distributionZero) return w.q.zero;
                    if (n.op != BoundOp.distributionDirac) return false;
                }
                auto atom = b.node(b.at(n.a));
                if (atom.op != BoundOp.scalar) return false;
                auto x = a.at(atom.data);
                Rational p;
                if (a.view(x).op == Op.boolLit) p = Rational(a.view(x).value);
                else {
                    Number v;
                    if (!b.literalNumber(x,v) || v.words > 32) return false;
                    p = v.re;
                }
                if (w.q.zero) return true;
                auto literal = "(" ~ (type == "Bool" ? (p.one ? "true" : "false") : p.toString) ~ ")";
                leaves ~= Leaf(w,p,literal);
                return true;
            default: return false;
        }
    }
    if (!walk(result.reduction.output.id,Likelihood.init) || !leaves.length) return Report.init;

    // Choosing the largest rational coefficient as the unit keeps
    // each scaled rational coefficient at most one before extracting
    // the radicals. A common power of π cancels at the same time.
    auto pivot = leaves[0].weight.q;
    auto k = leaves[0].weight.k;
    bool transcendental;
    foreach (ref leaf; leaves) {
        auto w = leaf.weight;
        // Mixed powers remain visible on their own paths.
        if (w.k != k) k = 0;
        if (w.q > pivot) pivot = w.q;
        transcendental |= w.factors.length != 0 || w.exponents.length != 0;
    }
    if (!transcendental) return Report.init;
    auto root = new Elementary(a,new Budget(100_000,8,128));
    string common = "(" ~ pivot.toString ~ " : ℝ)";
    foreach (j; 0 .. (k<0 ? -k : k))
        common ~= k<0 ? " * (Real.sqrt Real.pi)⁻¹" : " * Real.sqrt Real.pi";
    common = "(" ~ common ~ ")";

    // Build the certificate against each original path, before
    // combining contributions to identical outcomes or moments.
    string local;
    foreach (i,ref leaf; leaves) {
        Rational scale = Rational(1), rad = leaf.weight.r;
        try {
            if (!rad.one) root.extract(leaf.weight.r,2,scale,rad);
        } catch (Limit) { return Report.init; }
        leaf.coefficient = (leaf.weight.q/pivot)*scale;
        leaf.radicand = rad;
        leaf.residual = leaf.weight.k-k;
        leaf.name = text("weight",i);
        local ~= "have " ~ leaf.name ~ " : " ~ leaf.weight.raw ~ " = " ~ common ~ " * (" ~
                 leaf.value(true) ~ ") := by qsym_relative_weight\n  ";
    }

    // Add like radical-exponential terms in both the mass and the
    // numerator. Nothing in this step depends on the sampler or label.
    struct Series {
        Leaf[] terms;
        void add(Leaf x) {
            if (x.coefficient.zero) return;
            foreach (ref y; terms)
                if (x.radicand == y.radicand && x.weight.t == y.weight.t && x.residual == y.residual) {
                    y.coefficient = y.coefficient+x.coefficient;
                    return;
                }
            terms ~= x;
        }
        string render(bool lean, bool inside = false) {
            auto order = terms.dup;
            sort!((u,v) => u.weight.t < v.weight.t || u.weight.t == v.weight.t &&
                (u.radicand > v.radicand || u.radicand == v.radicand && u.residual > v.residual))(order);
            string[] pieces;
            foreach (ref x; order) {
                if (x.coefficient.zero) continue;
                auto y = x;
                if (x.coefficient < Rational(0)) y.coefficient = -x.coefficient;
                auto value = y.value(lean,inside && order.length == 1);
                if (x.coefficient < Rational(0)) value = "-" ~ value;
                else if (pieces.length) value = "+" ~ value;
                pieces ~= value;
            }
            if (!pieces.length) return "0";
            auto answer = pieces.join;
            return inside && (pieces.length>1 || answer[0]=='-') ? "(" ~ answer ~ ")" : answer;
        }
    }
    Series mass, moment;
    Series[string] atoms;
    string[] labels;
    foreach (x; leaves) {
        mass.add(x);
        if (x.literal !in atoms) labels ~= x.literal;
        atoms.require(x.literal,Series.init).add(x);
        x.coefficient = x.coefficient*x.point;
        moment.add(x);
    }
    auto denominator = mass.render(false), z = "(" ~ mass.render(true) ~ ")";
    auto rawMass = "(" ~ common ~ " * " ~ z ~ ")";
    string normalized(string numerator) {
        if (numerator == "0") return "0";
        auto inverse = "(" ~ denominator ~ ")⁻¹";
        return numerator == "1" ? inverse : inverse ~ "·" ~ numerator;
    }
    auto ratio = z ~ "⁻¹ * ";
    Collected law;
    law.leanType = type;
    law.mass = law.successMass = rawMass;
    law.error = "0";
    law.score = type == "Bool" ? "fun x => if x then 1 else 0" : "fun x => (x : ℝ)";
    string[] points;
    foreach (key; labels) {
        auto atom = atoms[key];
        auto factor = labels.length == 1 ? "" : "(" ~ normalized(atom.render(false,true)) ~ ")·";
        law.values ~= key;
        law.factors ~= factor;
        law.atoms ~= factor ~ "δ" ~ key;
        points ~= (labels.length == 1 ? "" : "(" ~ ratio ~ atom.render(true,true) ~ ") •ᵐ ") ~ "δᵐ " ~ key;
    }
    law.display = law.atoms.join("+");
    law.literal = "some (" ~ points.join(" +ᵐ ") ~ ")";
    auto m = moment.render(false,true);
    law.mean = labels.length == 1 ? leaves[0].point.toString : normalized(m);

    string pair(bool score, bool point) {
        string[] summands, scaled;
        string transport;
        foreach (ref x; leaves) {
            string factor;
            if (score) factor = "(" ~ x.point.toString ~ " : ℝ)";
            if (point) factor = "f " ~ (checked ? "(Distribution.Presentation.dirac " ~ x.literal ~ ")" : x.literal);
            auto suffix = factor.length ? " * " ~ factor : "";
            summands ~= x.weight.raw ~ suffix;
            scaled ~= common ~ " * (" ~ x.value(true) ~ ")" ~ suffix;
            // Congruence changes one scalar occurrence at a time. A
            // coinciding coefficient elsewhere (even in an exponent)
            // must not be replaced by a global rewrite.
            auto equality = factor.length ? "(congrArg (fun w : ℝ => w * " ~ factor ~ ") " ~ x.name ~ ")" : x.name;
            transport = transport.length ? "(congrArg₂ (· + ·) " ~ transport ~ " " ~ equality ~ ")" : equality;
        }
        return (point ? "intro f\n    " : "") ~ "qsym_relative_sum\n    calc\n      _ = " ~
            summands.join(" + ") ~ " := by norm_num <;> ring!\n      _ = " ~
            scaled.join(" + ") ~ " := " ~ transport ~ "\n      _ = _ := by " ~
            (score || point ? "field_simp <;> ring" : "ring");
    }
    auto start = local ~ "qsym_eval_factor\n  ";
    auto tactic = start ~ "refine Distribution.normalize_common " ~ rawMass ~ " (by positivity) ?_ ?_\n  · " ~
        pair(false,false) ~ "\n  · " ~ pair(false,true);
    auto meanTactic = start ~ "refine ⟨" ~ rawMass ~ ", by positivity, ?_, ?_⟩\n  · " ~
        pair(false,false) ~ "\n  · " ~ pair(true,false);
    auto report = Report(law,"Normalized",tactic,meanTactic);
    report.leanMean = labels.length == 1 ? leaves[0].point.toString :
                      m == "0" ? "0" : ratio ~ moment.render(true,true);
    return report;
}

unittest {
    import qsym.functional : FunctionSyntax;
    import qsym.ir : Session;
    auto session = Session.open(), a = session.arena;
    Report law(string term, bool checked = false) {
        FunctionSyntax syntax;
        return relativeWeights(a,syntax.run(a,term),checked);
    }
    auto repeated = law("addD(scaleD(exp(-1/2),δ((3:ℕ))),scaleD(exp(-1/3),δ((3:ℕ))))");
    assert(repeated.law.display == "δ(3)" && repeated.law.mean == "3");
    auto integer = law("addD(scaleD(exp(-1/2),δ((-2:ℤ))),scaleD(exp(1/3),δ((4:ℤ))))");
    assert(integer.law.mean == "(exp(-1/2)+exp(1/3))⁻¹·(-2·exp(-1/2)+4·exp(1/3))",integer.law.mean);
    auto mixed = law("addD(scaleD(sqrt(π),δ(false)),δ(true))");
    assert(mixed.law.mean == "(sqrt(π)+1)⁻¹",mixed.law.mean);
    auto constant = "scaleD(exp(-1),δ(false))";
    assert(!law("addD(" ~ constant ~ ",scaleD(-1,δ(true)))").law.literal.length);
    assert(!law("addD(" ~ constant ~ ",scaleD(0,scaleD(1/0,δ(true))))").law.literal.length);
    assert(!law("addD(scaleD(exp(-1),δ(δ(true))),δ(zeroD(𝔹)))",true).law.literal.length);
}
