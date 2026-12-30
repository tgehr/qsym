/// Terminal observations of a finite range of weighted atoms. The
/// presentation still matters inside the program, including zero weights.
module qsym.weightedrange;

import qsym.binding : BoundNode, BoundOp, Bindings;
import qsym.collected : Collected, outcomeType;
import qsym.functional : FunctionResult;
import qsym.ir : Arena, Rational, Sort;
import qsym.openvalue : OpenEvaluation, OpenValue;
import qsym.orbit : Reader;
import qsym.realdata : Data, parameter, spelled;
import qsym.realterm : RealForm, RealTerms, rationalForm;
import qsym.report : Report, ObservedTerms;
import qsym.shownterm : Shown;
import qsym.spec : Parameter;
import std.conv : text;

@safe:
private alias Q = Rational;
private enum ns = "Distribution.WeightedRange.";

/// Replace atoms by expressions in the range index. A free parameter
/// without a representation, or an operation with no spelling, stops
/// the report. Keep the exact casts in the proof.
private Data indexForm(RealTerms* r, RealForm x) {
    Data[] atoms = [Data.atom(0)];
    foreach (i; 1 .. r.atoms.length) {
        auto y = spelled(r.atoms[i]);
        auto z = y.put((j) => j < i ? atoms[j] : Data.init);
        if (z.size > 256) return Data.init;
        atoms ~= z;
    }
    auto out_ = Data.read(x.term).put((i) => atoms[i]);
    return out_.size <= 512 ? out_ : Data.init;
}

private string show(Arena a, Bindings b, Data x, string name) {
    Data fractions(Data t) {
        if (t.head == ".int" || t.head == ".rat") return Data.number(t.numeral);
        auto y = Data(t.head);
        foreach (child; t.args) y.args ~= fractions(child);
        return y;
    }
    auto shown = Shown(a,b,[a.variable(Sort.real_,0)],[Parameter(name,Sort.real_)]);
    return shown.number(fractions(x).put((i) => Data.of(".fn",Data(parameter(0)),Data(".zero"))));
}

/// The reflection can act below a common function, e.g. a likelihood
/// depending on a squared distance. Check both identities on polynomials.
private string reflected(Data w, Data x, Q last, out Q average) {
    auto flip = Data.of(".sub",Data.of(".nat",Data(last.toString)),Data.atom(0));
    Data mirror(Data y) { return y.put((i) => flip); }
    auto total = x.plus(mirror(x));
    auto p = total.polynomial;
    if (!p.known || p.parts.length > 1 || p.parts.length && p.parts[0].monomial.length) return null;
    average = p.parts.length ? p.parts[0].factor/Q(2) : Q(0);
    auto twice = Data.of(".mul",Data.number(Q(2)),Data.number(average));
    string congruence;
    if (w.head == ".fn" && w.args[0].head == ".exp") {
        congruence = "congrArg Real.exp ";
        w = w.args[1];
    }
    auto back = mirror(w);
    if (!w.polynomial.known || !back.polynomial.known || w.polynomial.key != back.polynomial.key) return null;
    return text("(",ns,"reflected (last := ",last,") (W := fun t : ℝ => ",
        congruence.length ? "Real.exp (" ~ w.written(["t"]) ~ ")" : w.written(["t"]),
        ") (U := fun t : ℝ => ",x.written(["t"]),") (m := (",average,"))\n        ",
        "(fun t => ",congruence,"(RealTerm.equal [t] ",back," ",w," rfl))\n        ",
        "(fun t => RealTerm.equal [t] ",total," ",twice," rfl))");
}

package Report weightedRange(Arena a, FunctionResult result, bool marked, string axis) {
    auto b = result.bindings;
    if (b is null || result.exhausted || result.scalarOnly || result.lowered ||
        outcomeType(result,marked) != b.scalarType(Sort.real_)) return Report.init;
    auto reader = Reader(a,b);
    BoundNode node(uint id) { return b.node(b.at(id)); }
    auto root = b.node(result.reduction.output);
    bool pad, left;
    string zero;
    if (marked && root.op == BoundOp.distributionAdd) {
        left = node(root.b).op == BoundOp.distributionRange;
        auto side = node(left ? root.a : root.b);
        if (side.op != BoundOp.distributionScale || node(side.b).op != BoundOp.distributionDirac ||
            node(node(side.b).a).op != BoundOp.distributionZero) return Report.init;
        auto closed = OpenEvaluation(a,b,new RealTerms,null);
        auto q = closed.term(side.a);
        if (!q.plain || !q.form.number || !q.form.value.zero) return Report.init;
        zero = "(" ~ ns ~ "emptyTag " ~ closed.shown(q,rationalForm(Q(0))) ~ ")";
        root = node(left ? root.b : root.a);
        pad = true;
    }
    Q count;
    if (root.op != BoundOp.distributionRange || node(root.b).op != BoundOp.lambda ||
        !reader.constant(root.a,count) || !count.small || count.integer < 1) return Report.init;
    auto row = node(node(root.b).a);
    auto r = new RealTerms;
    auto e = OpenEvaluation(a,b,r,null);
    e.variables = [e.exactVariable("k",Sort.natural)];
    OpenValue[] weights;
    while (row.op == BoundOp.distributionScale) {
        auto value = e.term(row.a);
        if (!value.plain || !value.form.poly.known) return Report.init;
        weights ~= value;
        row = node(row.b);
    }
    if (!weights.length || row.op != BoundOp.distributionDirac) return Report.init;
    if (marked) {
        row = node(row.a);
        if (row.op != BoundOp.distributionDirac) return Report.init;
    }
    auto x = e.term(row.a);
    if (!x.plain || x.kind != OpenValue.Kind.real_ || !x.form.poly.known) return Report.init;
    auto location = indexForm(r,x.form);
    if (!location.known || location.closed) return Report.init;
    auto raw = rationalForm(Q(1));
    auto h = "(" ~ ns ~ (marked ? "Row.tag" : "Row.point") ~ " (Known.of " ~ x.proof ~ " rfl))";
    foreach_reverse (v; weights) {
        raw = r.multiplied(v.form,raw);
        h = "(" ~ ns ~ "Row.scale (Known.of " ~ v.proof ~ " rfl)\n        " ~ h ~ ")";
    }
    if (!raw.poly.known) return Report.init;
    // Pull all index-independent factors out of a product. Cancellation
    // requires strict positivity, as does every normalized weight.
    auto common = rationalForm(Q(1)), changing = raw;
    if (raw.monomial) {
        common = rationalForm(raw.poly.parts[0].factor);
        changing = rationalForm(Q(1));
        foreach (m; raw.poly.parts[0].monomial) {
            auto t = r.atomForm(m.variable/2);
            auto d = indexForm(r,t);
            if (!d.known || m.exponent > 256) return Report.init;
            if (m.exponent > 1) t = r.raised(t,m.exponent);
            if (m.variable & 1) t = r.inverted(t);
            if (d.closed) common = r.multiplied(common,t);
            else changing = changing.number && changing.value.one ? t : r.multiplied(changing,t);
        }
    }
    auto weight = indexForm(r,changing);
    if (!weight.known || weight.closed) return Report.init;
    auto hc = r.above(common), hw = r.above(changing);
    if (!hc.length || !hw.length) return Report.init;
    auto n = count.toString;
    auto W = "(fun k : ℕ => " ~ weight.written(["((k : ℕ) : ℝ)"]) ~ ")";
    auto U = "(fun k : ℕ => " ~ location.written(["((k : ℕ) : ℝ)"]) ~ ")";
    auto support = marked ? "(fun k : ℕ => Distribution.Presentation.dirac (" ~ U ~ " k))" : U;
    h = "(" ~ ns ~ "Grid.ofRows (fun k => " ~ ns ~ "Row.change\n        " ~ h ~
        "\n        " ~ r.equal(raw,r.multiplied(common,changing)) ~ "))";
    if (pad) h = "(" ~ ns ~ (left ? "Grid.padLeft " ~ zero ~ " " ~ h : "Grid.padRight " ~ h ~ " " ~ zero) ~ ")";
    auto terms = new ObservedTerms;
    terms.claim = ns ~ "PositiveGrid @answer@ " ~ (marked ? "(some .zero)" : "none") ~ " " ~ n ~
        " (" ~ common.expression ~ ")\n      " ~ W ~ " " ~ support;
    terms.evaluation = "⟨" ~ h ~ ",\n    of_decide_eq_true rfl, (fun k : ℕ => " ~ hc ~
        ") 0,\n    fun k => " ~ hw ~ "⟩";
    auto known = "(evaluated γ ξ ρ)";
    auto points = marked ? " (u := " ~ U ~ ")" : "";
    terms.law = "(" ~ ns ~ (marked ? "marked" ~ points : "PositiveGrid.normalized") ~ " " ~ known ~ ")";
    auto k = axis == "k" ? "k₁" : "k";
    auto j = axis == "j" ? "j₁" : "j";
    string factorAt(string i) {
        // The renderer may remove a multiplication by one and expose a sum.
        import qsym.cylinder : grouped;
        return grouped(show(a,b,weight,i));
    }
    auto v = show(a,b,location,k), w = factorAt(k);
    string sum(string i, string value) { return "∑(" ~ i ~ ":ℕ). [" ~ i ~ "<" ~ n ~ "]·" ~ value; }
    auto inv = "(" ~ sum(j,factorAt(j)) ~ ")⁻¹";
    auto factor = sum(k,w ~ "·" ~ inv ~ "·");
    auto literal = ns ~ "law " ~ n ~ " " ~ W ~ " " ~ U;
    auto law = Collected(factor ~ "δ(" ~ v ~ ")[@axis@]","ℝ",literal,null,"id",null,"0");
    law.latticePMF = factor ~ "[@axis@=" ~ v ~ "]";
    auto result_ = Report(law,"Normalized",null,null,true);
    result_.terms = terms;
    Q mean;
    auto avg = reflected(weight,location,count-Q(1),mean);
    if (avg.length) {
        result_.law.mean = mean.toString;
        result_.leanMean = "(" ~ mean.toString ~ ")";
    } else {
        result_.law.mean = "(" ~ sum(k,w ~ "·(" ~ v ~ ")") ~ ")·" ~ inv;
        result_.leanMean = "(Finset.sum (Finset.range " ~ n ~ ") (fun k => " ~ W ~ " k * " ~ U ~ " k)) * " ~
            "(Finset.sum (Finset.range " ~ n ~ ") " ~ W ~ ")⁻¹";
        avg = "(" ~ ns ~ "ratio (u := " ~ U ~ ") " ~ known ~ " rfl)";
    }
    terms.mean = "(" ~ ns ~ (marked ? "markedMean" ~ points : "mean") ~ " " ~ known ~ "\n      " ~ avg ~ ")";
    return result_;
}
