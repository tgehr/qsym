module qsym.countingreport;

import qsym.binding : BoundOp;
import qsym.collected : outcomeType;
import qsym.functional : FunctionResult, FunctionSyntax;
import qsym.ir : Arena, Rational, Sort;
import qsym.openvalue : OpenEvaluation, OpenValue;
import qsym.realterm : RealForm, RealTerms, rationalForm;
import qsym.report : ObservedTerms, Report;
import qsym.seriesreport : Around, Mixture, Rows, Transfer, Weight, written;
import qsym.types : TypeId, TypeKind;
import std.array : join;
import std.conv : text;

@safe:

private enum names = "Distribution.Count.";

/// Programs that draw several independent indices, each with the weights of a
/// power series, and return a point that is affine in their sum. The law is that
/// of one index. Its weights are found from the kinds of the series:
///
///   - for Poisson weights the rates add up
///   - inverse powers of 1-q for one rate have the sum of their orders
///   - a sum of geometric draws with several rates has one power for each
///
/// The program is data (`Count.run`), and the relation to the law says that it
/// has the same value for every test that the law integrates.
package Report countingReport(Arena a, FunctionResult result, bool markers, bool normalize, string axis) {
    auto b = result.bindings;
    auto ty = outcomeType(result,markers);
    if (b is null || ty == TypeId.init || !b.integrateDiscrete()) return Report.init;
    auto carrier = b.typePool.view(ty).kind;
    if (carrier != TypeKind.natural && carrier != TypeKind.integer && carrier != TypeKind.rational && carrier != TypeKind.real_) return Report.init;
    auto rows = Rows(a,b);
    Around around;
    if (!Around.read(rows.e,result.reduction.output.id,around)) return Report.init;
    uint[] ids;
    auto inner = around.inside;
    for (;;) {
        auto sum = b.node(b.at(inner));
        if (sum.op != BoundOp.distributionSum) break;
        auto k = b.node(b.at(sum.a));
        if (k.op != BoundOp.lambda) return Report.init;
        auto row = b.node(b.at(k.a));
        if (row.op != BoundOp.distributionScale || ids.length == 32) return Report.init;
        ids ~= row.a;
        inner = row.b;
    }
    if (ids.length < 2) return Report.init;

    // The weights, with the proofs for the rows.
    rows.start(ids);
    Weight[] weights;
    string[] proofs;
    foreach (i, id; ids) {
        rows.begin(i+1);
        if (!rows.read(id) || !rows.weight.q.number || rows.weight.q.value.zero) return Report.init;
        weights ~= rows.weight;
        proofs ~= "(fun i => " ~ rows.proof ~ ") (fun i => " ~ rows.rate ~ ")";
    }
    Rows.Point line;
    auto point = sumPoint(rows,inner,ids.length,markers ? 1 : 0,line);
    if (!point.length) return Report.init;

    string draw(ref Weight w) { return "⟨" ~ w.lean ~ ", " ~ w.p.expression ~ ", " ~ w.q.expression ~ "⟩"; }
    string[] draws;
    foreach (ref w; weights) draws ~= draw(w);
    auto x = "(fun i : ℕ => " ~ (markers ? "Distribution.Presentation.dirac (" ~ line.value ~ ")" : line.value) ~ ")";
    auto list = "[" ~ draws[0 .. $-1].join(", ") ~ "]";
    auto program = "(" ~ names ~ "run " ~ draws[$-1] ~ " " ~ list ~ "\n      " ~ x ~ ")";
    auto evaluated = "(" ~ names ~ "inner " ~ proofs[$-1] ~ "\n      (fun " ~ index(ids.length-1) ~ " => " ~ point ~ "))";
    foreach_reverse (i; 0 .. ids.length-1) evaluated = "(" ~ names ~ "outer " ~ proofs[i] ~ "\n      (fun " ~ index(i) ~ " => " ~ evaluated ~ "))";

    Weight w;
    auto related = combined(weights,w,"(last := " ~ draws[$-1] ~ ") (ds := " ~ list ~ ")");
    if (!related.length) return Report.init;
    enum known = "(evaluated γ ξ ρ)";
    auto terms = new ObservedTerms;
    if (w.mixture !is null) terms.definitions = w.mixture.definitions;
    if (around.plain) {
        terms.value = program;
        terms.evaluation = "Known.same " ~ evaluated ~ " rfl";
    } else {
        string claim(string d) { return "Distribution.Series.Around " ~ around.factor.expression ~ " " ~ d ~ " " ~ program; }
        terms.claim = claim("@answer@");
        terms.evaluation = "Known.reported (P := fun d => " ~ claim("d") ~ ")\n    " ~ around.proof.replaced(evaluated) ~ " rfl rfl";
        around.proof = known;
        related = around.taken("Distribution.Series.Around.extends","",w,related);
        if (!related.length) return Report.init;
    }
    auto report = written(w,line.origin,line.stride,line.value,line.embedding,carrier,markers,normalize,axis,terms,
        Transfer(related,markers ? related ~ ".successes" : null,true));
    return report;
}

private string replaced(string proof, string program) {
    import std.string : replace;
    return proof.replace(Around.core,program);
}
private string index(size_t i) { return text("i",i+1); }

/// The proof that the innermost point is the one that the sum of the indices
/// selects on a line.
private string sumPoint(ref Rows rows, uint id, size_t count, uint wrappers, out Rows.Point line) {
    auto b = rows.b;
    foreach (_; 0 .. wrappers+1) {
        auto n = b.node(b.at(id));
        if (n.op != BoundOp.distributionDirac) return null;
        id = n.a;
    }
    auto reals = new RealTerms;
    auto e = OpenEvaluation(rows.a,b,reals,null);
    foreach (i; 0 .. count) e.variables ~= e.exactVariable(index(i),Sort.natural);
    auto x = e.term(id);
    if (!x.numeric || !x.plain || !x.form.poly.known || !b.typePool.scalarSort(b.type(b.at(id)),line.sort)) return null;
    // The same multiple of every index, and a constant.
    size_t indices;
    foreach (p; x.form.poly.parts) {
        auto m = p.monomial;
        if (!m.length) { line.origin = p.factor; continue; }
        if (m.length > 1 || m[0].exponent != 1 || m[0].variable & 1 || reals.atoms[m[0].variable/2].name != "index") return null;
        if (indices++ && p.factor != line.stride) return null;
        line.stride = p.factor;
    }
    if (indices != count) return null;
    auto alone = OpenEvaluation(rows.a,b,new RealTerms,null);
    if (!line.on(alone)) return null;

    auto n = reals.index(index(count-1));
    string cast_ = "rfl";
    foreach_reverse (i; 0 .. count-1) {
        n = RealTerms.added(reals.index(index(i)),n);
        cast_ = "(" ~ names ~ "plus " ~ index(i) ~ " " ~ cast_ ~ ")";
    }
    auto s = line.sort;
    auto origin = rationalForm(line.origin), stride = rationalForm(line.stride);
    auto injective = s == Sort.natural ? "Nat.cast_injective" : s == Sort.integer ? "Int.cast_injective" : s == Sort.rational ? "Rat.cast_injective" : "Function.injective_id";
    auto proof = "(" ~ names ~ "point (x := fun i : ℕ => " ~ line.value ~ ") " ~ injective ~ " (a := " ~ origin.expression ~ ") (s := " ~ stride.expression ~ ") (fun i : ℕ => " ~
        line.embedding ~ ") " ~ cast_ ~ " " ~ (x.kind == OpenValue.Kind.real_ ? "⟨_, " ~ x.proof ~ ", rfl⟩" : x.proof) ~ " " ~
        reals.equal(x.form,RealTerms.added(origin,RealTerms.multiplied(stride,n))) ~ ")";
    foreach (_; 0 .. wrappers+1) proof = "(Known.dirac " ~ proof ~ ")";
    return proof;
}

/// The weights of the sum, and the proof that the series with these weights
/// has the integrals of the program, which `draws` names.
private string combined(Weight[] weights, out Weight w, string draws) {
    RealForm product = weights[$-1].p;
    foreach_reverse (ref x; weights[0 .. $-1]) product = RealTerms.multiplied(x.p,product);
    w.constants = weights[0].constants.dup;
    bool poisson = true, shaped = true, whole = true, one_ = true;
    foreach (ref x; weights) {
        poisson &= x.poisson;
        shaped &= !x.poisson;
        whole &= x.kind == Weight.Kind.geometric || x.kind == Weight.Kind.next || x.kind == Weight.Kind.pascal;
        one_ &= x.q.value == weights[0].q.value;
        if (x.q.value.words > 128) return null;
    }
    string all(string delegate(ref Weight) @safe each) {
        string proof = each(weights[$-1]);
        foreach_reverse (ref x; weights[0 .. $-1]) proof = "(And.intro " ~ each(x) ~ " " ~ proof ~ ")";
        return proof;
    }
    string positive(ref Weight x) { return x.constants.positive(x.p); }
    string rate(ref Weight x) { return "(RealTerm.less [] .zero " ~ x.q.term ~ " rfl)"; }
    if (poisson) {
        w.kind = Weight.Kind.factorial;
        auto sum = weights[$-1].q;
        foreach_reverse (ref x; weights[0 .. $-1]) sum = RealTerms.added(x.q,sum);
        w.q = rationalForm(sum.value);
        auto factor = w.factored(product);
        return !factor.length ? null : "(" ~ names ~ "poisson " ~ draws ~ " (P := " ~ w.p.expression ~ ") (Q := " ~ w.q.expression ~ ") " ~ all((ref x) => "(And.intro rfl (And.intro " ~ positive(x) ~ " " ~ rate(x) ~ "))") ~ " " ~
            factor ~ " (RealTerm.equal [] " ~ sum.term ~ " " ~ w.q.term ~ " rfl) _)";
    }
    if (!shaped) return null;
    if (!one_) {
        if (!whole) return null;
        Rational[] rates;
        foreach (ref x; weights) foreach (_; 0 .. cast(size_t)x.shape.integer) {
            if (rates.length == 32) return null;
            rates ~= x.q.value;
        }
        auto m = Mixture.of(rates);
        if (m is null) return null;
        w.kind = Weight.Kind.mixture;
        w.mixture = m;
        w.q = rationalForm(Rational(1));
        auto factor = w.factored(product,m.gap);
        return !factor.length ? null : "(" ~ names ~ "mixed " ~ draws ~ " (qs := rates) (steps := steps) (P := " ~ w.p.expression ~ ") " ~ all((ref x) => "(And.intro trivial (And.intro " ~ positive(x) ~ " " ~ rate(x) ~ "))") ~ " rfl rfl " ~ factor ~ " _)";
    }
    // The orders with one rate.
    string order(ref Weight x) {
        final switch (x.kind) {
            case Weight.Kind.geometric: return ".one";
            case Weight.Kind.next: return "(.nat 2)";
            case Weight.Kind.pascal: return text("(.add (.nat ",x.column,") .one)");
            case Weight.Kind.rising: return rationalForm(x.order).term;
            case Weight.Kind.factorial, Weight.Kind.cut, Weight.Kind.mixture: assert(0);
        }
    }
    auto sum = order(weights[$-1]);
    auto total = weights[$-1].shape;
    foreach_reverse (ref x; weights[0 .. $-1]) {
        sum = "(.add " ~ order(x) ~ " " ~ sum ~ ")";
        total = x.shape+total;
    }
    w.q = weights[0].q;
    bool small = total.integral && total <= Rational(4096);
    w.kind = !small ? Weight.Kind.rising : total == Rational(1) ? Weight.Kind.geometric : total == Rational(2) ? Weight.Kind.next : Weight.Kind.pascal;
    w.order = total;
    if (w.kind == Weight.Kind.pascal) w.column = cast(uint)total.integer-1;
    auto factor = w.factored(product);
    string shape(ref Weight x) { return x.kind == Weight.Kind.rising ? "(RealTerm.less [] .zero " ~ order(x) ~ " rfl)" : "trivial"; }
    return !factor.length ? null : "(" ~ names ~ "rising " ~ draws ~ " (w := " ~ w.lean ~ ") (P := " ~ w.p.expression ~ ") " ~ shape(w) ~ " " ~ rate(w) ~ " " ~
        all((ref x) => "(And.intro rfl (And.intro " ~ shape(x) ~ " " ~ positive(x) ~ "))") ~ " " ~ factor ~ " (RealTerm.equal [] " ~ sum ~ " " ~ order(w) ~ " rfl) _)";
}

@system unittest {
    import qsym.ir : Session;
    import std.algorithm.searching : canFind;
    auto session = Session.open(), a = session.arena;
    Report report(string source, bool markers = false, bool normalize = true) {
        FunctionSyntax syntax;
        syntax.unfinished = true;
        return countingReport(a,syntax.run(a,source),markers,normalize,"r");
    }
    Report two(string point, string ratio = "2/3", string initial = "1/3") {
        return report("sumD(λ(i:ℕ).scaleD(1/2*(1/2)^i,sumD(λ(j:ℕ).scaleD(" ~ initial ~ "*(" ~ ratio ~ ")^j,δ(δ(" ~ point ~ "))))))",true);
    }
    auto mixed = two("i+j");
    assert(mixed.law.display == "∑(i:ℕ). ((2/3)^(i+1)-(1/2)^(i+1))·δ(i)[r]");
    assert(mixed.law.mean == "3");
    assert(mixed.lowerRay.display == "if r<0 then 0 else 1-2·(2/3)^(⌊r⌋+1)+(1/2)^(⌊r⌋+1)");
    auto equal = two("5+3*(i+j)","1/2","1/2");
    assert(equal.law.display == "∑(i:ℕ). 1/4·(i+1)·(1/2)^i·δ(5+3·i)[r]");
    assert(equal.law.mean == "11");
    assert(equal.lowerRay.display == "if r<5 then 0 else 1-(1+1/2·(⌊(r-5)/3⌋+1))·(1/2)^(⌊(r-5)/3⌋+1)");
    assert(!two("i+2*j").available);
    assert(!two("i*j").available);
    // Other factors are the mass of the program.
    auto heavy = two("i+j","1/2","1/3");
    assert(heavy.law.display == "∑(i:ℕ). 1/4·(i+1)·(1/2)^i·δ(i)[r]" && heavy.law.mass == "2/3");

    // Any number of indices, in any order of the summands.
    Report many(string point, size_t count = 9) {
        string expression = "δ(" ~ point ~ ")";
        foreach_reverse (j; 0 .. count) expression = text("sumD(λ(x",j,":ℕ).scaleD(1/2*(1/2)^x",j,",",expression,"))");
        return report(expression);
    }
    auto repeated = many("x0+x1+x2+x3+x4+x5+x6+x7+x8");
    assert(repeated.law.mean == "9");
    assert(repeated.lowerRay.display.canFind("choose("));
    assert(!repeated.lowerRay.scalar.canFind("choose("));
    assert(equal.lowerRay.scalar.canFind("divN(floorN(r-5),3)"));
    FunctionSyntax external;
    external.declare("r:ℝ");
    auto curve = external.run(a,repeated.lowerRay.scalar);
    assert(!curve.exhausted && (curve.scalarOnly || curve.lowered));
    assert(!many("x0+x1+x2+x3+x4+x5+x6+x7+2*x8").available);

    Report counts(string x, string rate = "1", bool markers = true, string exp = "-1") {
        auto point = markers ? "δ(δ(" ~ x ~ "))" : "δ(" ~ x ~ ")";
        return report("sumD(λ(i:ℕ).scaleD(exp(" ~ exp ~ ")*(" ~ rate ~ ")^i/tgamma(1+i),sumD(λ(j:ℕ).scaleD(exp(-3)*3^j/tgamma(1+j)," ~ point ~ "))))",markers);
    }
    auto four = counts("i+j");
    assert(four.law.display == "∑(i:ℕ). exp(-4)·4^i/i!·δ(i)[r]");
    assert(four.law.mean == "4" && four.law.latticePMF == "[r∈ℕ]·exp(-4)·4^r/r!");
    auto batches = counts("3*j+2+i*3","1/2",false,"-1/2");
    assert(batches.law.display == "∑(i:ℕ). exp(-7/2)·(7/2)^i/i!·δ(2+3·i)[r]");
    assert(batches.law.mean == "25/2");
    assert(!counts("i+2*j").available);
    assert(!counts("i*j").available);
    assert(counts("i+j","2").law.mean == "5");
}
