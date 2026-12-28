/// Laws of programs whose results are truth values, numbers of exact sorts,
/// constants or tuples of these. There are finitely many of them, and each has
/// an integral of the weights that lead to it. `CellChoice.lean` has the theorems.
module qsym.choicereport;

import qsym.cellproof : Certificate, NumberProgram, Shares, quotient;
import qsym.binding : Bindings;
import qsym.collected : PointDisplay, outcomeType;
import qsym.cylinder : Reading, grouped;
import qsym.drawdata : Definitions;
import qsym.evidence : one, zero;
import qsym.formalsum : Sum, Sums;
import qsym.functional : FunctionResult;
import qsym.ir : Arena, Rational, Sort;
import qsym.openvalue : OpenValue;
import qsym.parameters : Cases;
import qsym.product : ProductPrinter;
import qsym.productmean : describeMeans;
import qsym.realdata : Bound, Data;
import qsym.report : ObservedTerms, Report;
import qsym.rowvalue : WrittenRows, carrierOf, hasRows, isRow, numericBits;
import qsym.shownterm : Shown;
import qsym.spec : Parameter;
import qsym.types : TypeId, TypeKind, TypePool;
import std.algorithm : SwapStrategy, all, any, canFind, endsWith, sort;
import std.array : join;
import std.conv : text;
import std.range : retro;
import std.string : indexOf;

@safe:

private alias Q = Rational;
private enum ns = "Distribution.Cells.";

/// The sorts of the coordinates of a value.
private void coordinates(TypePool types, TypeId t, ref TypeKind[] all) {
    auto v = types.view(t);
    if (v.kind == TypeKind.vector) foreach (_; 0 .. v.length) coordinates(types,v.fields[0],all);
    else if (v.kind == TypeKind.tuple) foreach (f; v.fields) coordinates(types,f,all);
    else all ~= v.kind;
}
/// A result as it is shown and as Lean writes it, with the real numbers that
/// are the scores of its coordinates.
private struct Point {
    string shown, value;
    Data[] scores;
    string[] readings; // the proofs that they are the coordinates

    static Point of(OpenValue x, Shown formula, const string[] parameters) {
        with (OpenValue.Kind) switch (x.kind) {
            case truth:
                if (!x.holds && !x.fails) return Point(formula.condition(Data.read(x.data)),x.value,[Data.init],[null]); // It depends on parameters.
                return Point(x.value,x.value,[x.holds ? one : zero],["rfl"]);
            case real_:
                auto t = Data.read(x.data);
                return Point(formula.number(t),t.written(null,parameters),[t],["rfl"]);
            case exact:
                if (x.data.length) {
                    // One that depends on parameters.
                    auto t = Data.read(x.data);
                    return Point(formula.number(t),x.value,[t],[x.reading.length ? x.reading : "rfl"]);
                }
                auto q = x.form.value.toString, natural = x.value.endsWith(" : ℕ)"), whole = x.value.endsWith(" : ℤ)");
                return Point(q,q,[Data.of(natural ? ".nat" : whole ? ".int" : ".rat",Data(q))],["rfl"]);
            default: break;
        }
        if (x.kind == OpenValue.Kind.spread) {
            auto p = of(x.parts[0],formula,parameters);
            return Point("([" ~ numericBits(p.shown) ~ " for i in 0.." ~ x.data ~ "])",x.value,p.scores,p.readings);
        }
        // The last part of a tuple is a vector.
        string[] shown, pairs, row;
        Data[] scores;
        string[] readings;
        string add(OpenValue y) {
            auto p = of(y,formula,parameters);
            shown ~= x.kind == OpenValue.Kind.list ? numericBits(p.shown) : p.shown;
            scores ~= p.scores;
            readings ~= p.readings;
            return p.value;
        }
        for (; x.kind == OpenValue.Kind.pair; x = x.parts[1]) pairs ~= add(x.parts[0]);
        foreach (y; x.parts) row ~= add(y);
        auto value = "![" ~ row.join(", ") ~ "]";
        foreach_reverse (y; pairs) value = "(" ~ y ~ ", " ~ value ~ ")";
        if (x.kind == OpenValue.Kind.list) value = x.value;
        return Point("(" ~ shown.join(",") ~ (shown.length == 1 ? ",)" : ")"),value,scores,readings);
    }
}

/// The parts of a tuple with their names. The tuple stands in this many pairs
/// with a tag.
package struct Columns { uint tags; const(string)[] names; }

/// The report on a program with finitely many results, or on one whose
/// successes and failures are marked. Laws of real numbers have others, too,
/// that come before this one.
Report choiceReport(Arena a, FunctionResult result, bool markers, bool normalize, const(Parameter)[] variables = null, bool mean = false, bool numbers = false, Columns columns = Columns.init) {
    NumberProgram p;
    OpenValue[string] values;
    Reading reading;
    auto b = result.bindings;
    if (b is null) return Report.init;
    auto type = outcomeType(result,markers);
    // Rows have different lengths. So the results are listed.
    auto rows = type != TypeId.init && hasRows(b,type) ? new WrittenRows(a,b,variables) : null;
    TypeId entry;
    if (rows !is null && !isRow(b,type,entry) && !columns.names.length) return Report.init; // The parts have names.
    Definitions definitions;
    if (!NumberProgram.finite(a,result,markers,p,values,reading,definitions,rows)) { debug(cells) { import std.stdio : stderr; () @trusted { stderr.writeln("choice: no finite program"); }(); } return Report.init; }
    if (type == b.scalarType(Sort.real_) && !numbers) return Report.init;
    debug(cells) { import std.stdio : stderr; () @trusted { stderr.writeln("choice: ",p.parameters," ",values.length," ",reading.constants.length," ",ProductPrinter(a,b).carrier(type)); }(); }
    // Numbers that depend on the parameters are listed, too.
    if (rows is null && p.parameters.length && reading.constants.any!(t => t.written(null,p.parameters).canFind("ξ"))) {
        rows = new WrittenRows(a,b,variables);
        if (!NumberProgram.finite(a,result,markers,p,values,reading,definitions,rows)) return Report.init;
    }
    string carrier, listed;
    if (rows !is null) {
        carrier = carrierOf(a,b,type);
        if (!carrier.length) return Report.init;
        listed = "\nnoncomputable def making (ξ : Env) : Distribution.Cylinder.Label → " ~ carrier ~ " :=\n  " ~ p.making ~ "\n";
        p.making = "(making ξ)";
        p.make = "(fun v _ => (making ξ) v)";
    } else if (p.parameters.length) {
        carrier = ProductPrinter(a,b).carrier(type);
        if (!carrier.length) return Report.init;
        p.make = maker(definitions,reading,values,carrier);
    }
    auto r = Cases.of(a,b,p,variables,normalize,(q,ref e,ref formula) => choiceOf(a,b,q,values,reading,type,normalize,e,formula,false,columns),carrier,definitions,mean);
    if (rows !is null && r.available) {
        r.scalarParameters ~= rows.lengths;
        r.terms.definitions = listed ~ r.terms.definitions;
    }
    return r;
}

// The parts of a tuple as points with their names.
private string named(OpenValue x, Columns columns, scope string delegate(OpenValue) @safe shown) {
    foreach (_; 0 .. columns.tags) {
        if (x.kind != OpenValue.Kind.pair || x.parts[1].kind != OpenValue.Kind.row || !x.parts[1].parts.length) return null;
        x = x.parts[1].parts[0];
    }
    OpenValue[] parts;
    for (; x.kind == OpenValue.Kind.pair; x = x.parts[1]) parts ~= x.parts[0];
    if (x.kind != OpenValue.Kind.row) return null;
    parts ~= x.parts;
    if (parts.length != columns.names.length) return null;
    string[] all;
    foreach (i, y; parts) {
        auto s = numericBits(shown(y));
        all ~= "δ" ~ (s.length && s[0] == '(' ? s : "(" ~ s ~ ")") ~ "[" ~ columns.names[i] ~ "]";
    }
    return all.join("·");
}
// The function that gives the results for their labels.
private string maker(ref Definitions definitions, ref Reading reading, OpenValue[string] values, string type) {
    uint digit;
    return "(fun v _ => " ~ definitions.add("make","Distribution.Cylinder.Label → " ~ type,"(fun v => " ~ reading.made(values.byValue.front,digit) ~ ")",!reading.constants.length) ~ " v)";
}

/// The same for the parts of a program that are reached in a case of the parameters.
/// Truth values that are shown as numbers have their order.
package Report choiceOf(Arena a, Bindings b, NumberProgram p, OpenValue[string] values, ref Reading reading, TypeId type, bool normalize, ref Certificate e, ref Shown formula, bool numbers = false,
                        Columns columns = Columns.init) {
    auto markers = p.markers;
    auto s = e.a;
    Report none() { debug(cells) { import std.stdio : stderr; () @trusted { stderr.writeln("choice: ",e.failure,e.closed.failure); }(); } return Report.init; }
    Shares shares;
    if (!Shares.of(e,p,normalize,shares)) return none;
    auto unitNames = normalize ? shares.unit(e) : null;

    // The results in order, and the failures at the end.
    static struct Choice { string label; size_t[] leaves; Sum mass; Data weight; string term, factor; }
    Choice[] all;
    foreach (n, l; p.leaves) {
        auto label = l.label.join(", ");
        size_t i;
        while (i < all.length && all[i].label != label) ++i;
        if (i == all.length) all ~= Choice(label);
        all[i].leaves ~= n;
    }
    all.sort!((x,y) => y.label.length ? x.label.length && Reading.order(values[x.label],values[y.label],(t) => s.value(s.read(t,0)),numbers) < 0 : x.label.length != 0,SwapStrategy.stable);
    if (markers && (!all.length || all[$-1].label.length)) all ~= Choice.init;
    Certificate.Total lost;
    string lostNames;
    bool symbolicMass;
    foreach (ref x; all) {
        Certificate.Total t;
        string names;
        scope(exit) { lost = t; lostNames = names; } // The failures are the last ones.
        if (!shares.part(e,x.leaves,t)) return none;
        x.mass = t.value;
        x.weight = shares.share(e,t,names);
        x.term = "⟨" ~ x.weight.toString ~ ", [" ~ x.label ~ "], [" ~ t.trees.join(", ") ~ "], " ~ names ~ "⟩";
        Q q;
        if (x.weight != one) {
            bool rational = s.read(x.weight,0).number(q);
            symbolicMass |= !rational;
            x.factor = (rational ? q.toString : grouped(formula.number(x.weight))) ~ "·";
        }
    }
    if (e.closed.failure.length) return none;
    auto failure = markers ? all[$-1] : Choice.init;
    if (markers) all = all[0 .. $-1];

    Report report;
    report.relation = normalize ? "Normalized" : "TotalEq";
    auto law = &report.law;
    law.leanType = carrierOf(a,b,type);
    if (!law.leanType.length) return none;
    auto rows = hasRows(b,type), kind = b.typePool.view(type).kind;
    auto tuple = kind == TypeKind.tuple || kind == TypeKind.vector;
    Point[] points;
    string[] literals, terms_;
    foreach (x; all) {
        terms_ ~= x.term;
        auto y = Point.of(values[x.label],formula,p.parameters);
        points ~= y;
        if (x.weight.head == ".zero") continue;
        auto shown = tuple ? y.shown : "(" ~ y.shown ~ ")";
        // The brackets of a tuple stay in a test for the value.
        law.values ~= rows && values[x.label].kind != OpenValue.Kind.spread ? "(" ~ shown ~ ")" : shown;
        law.factors ~= x.factor;
        law.atoms ~= x.factor ~ "δ" ~ shown;
        if (tuple && !rows) law.coordinates ~= PointDisplay(x.factor,reading.literal(type,values[x.label],(t) => formula.simple(t,b.empty(),0)).id);
        literals ~= (x.weight == one ? "" : "(" ~ x.weight.written(null,p.parameters) ~ ") •ᵐ ") ~ "δᵐ (" ~ y.value ~ ")";
    }
    law.display = law.atoms.length ? law.atoms.join("+") : "0";
    // formatOutcomes can spell out rational atoms directly. For symbolic
    // weights keep the closed measure computed here. The binder supplies
    // the numeric carrier even when all the atoms are integer literals.
    if (!markers && !normalize && !p.parameters.length && symbolicMass &&
            (kind == TypeKind.real_ || kind == TypeKind.rational ||
             kind == TypeKind.integer || kind == TypeKind.natural))
        report.successView = "Λ(x:" ~ law.leanType ~ "). " ~ report.measure("x");
    if (columns.names.length) {
        // One factor for every part.
        string[] terms;
        foreach (i, x; all) if (x.weight.head != ".zero") {
            auto parts = named(values[x.label],columns,(OpenValue y) => Point.of(y,formula,p.parameters).shown);
            if (!parts.length) return none;
            terms ~= x.factor ~ parts;
        }
        law.display = terms.length ? terms.join("+") : "0";
        report.indexed = true;
    }
    law.literal = literals.length ? "some (" ~ literals.join(" +ᵐ ") ~ ")" : "some .zero";
    if (rows && law.literal.canFind("ξ")) report.symbolicLaw = true; // a length
    law.mass = law.successMass = shares.M.written(null,p.parameters);
    law.error = markers ? formula.number(failure.weight) : "0";
    if (markers) law.leanError = failure.weight.written(null,p.parameters);

    // The means of the coordinates, or of the entry at a place of rows that have the same length.
    TypeKind[] kinds;
    TypeId entry;
    string size, places;
    if (!rows) {
        if (points.all!(x => x.scores.all!(y => y.known))) coordinates(b.typePool,type,kinds);
    }
    else if (isRow(b,type,entry) && all.length) {
        auto first = values[all[0].label];
        auto item = b.typePool.view(entry).kind;
        Sort sort;
        if (all.all!(x => values[x.label].kind == OpenValue.Kind.list && !values[x.label].parts.length)) {
            // There is no place.
            report.indexedMean("0","0","i","0","(fun _ : ℕ => 0)");
            law.mean = "[]";
        } else if (first.kind == OpenValue.Kind.spread && all.all!(x => values[x.label].kind == first.kind && values[x.label].data == first.data) &&
            (item == TypeKind.boolean || b.typePool.scalarSort(entry,sort))) {
            kinds = [item];
            size = first.data;
            places = first.value["(Distribution.Rows.spread ".length .. $-1];
            places = places[0 .. places.canFind(" (fun _ => ") ? places.indexOf(" (fun _ => ") : 0];
        }
    }
    Data kept;
    string keptNames;
    auto divisor = shares.all.value;
    if (markers && normalize) {
        // The part of the successes.
        auto raw = zero;
        divisor = Sum.init;
        foreach_reverse (x; all) { raw = x.weight.plus(raw); divisor = s.add(divisor,x.mass); }
        kept = quotient(s,divisor,shares.all.value);
        keptNames = e.same(raw,kept);
    }
    static struct Mean { Data value; string scores, evidence, read; }
    Mean[] means;
    auto positive = !normalize || e.closed.tries(Bound.above,shares.M) && (!markers || e.closed.tries(Bound.above,kept));
    if (positive && kinds.length) foreach (i; 0 .. kinds.length) {
        Mean m;
        auto raw = zero;
        auto sum = Sum.init;
        string[] scores;
        foreach_reverse (n, x; all) {
            auto y = points[n].scores[i];
            raw = x.weight.times(y).plus(raw);
            sum = s.add(sum,s.mul(x.mass,s.read(y,0)));
            scores = y.toString ~ scores;
        }
        m.scores = "[" ~ scores.join(", ") ~ "]";
        m.read = "rfl";
        foreach_reverse (n, x; all) {
            auto read = points[n].readings[i];
            if (size.length) read = "((Distribution.Rows.place_spread _ _ i.isLt).trans " ~ read ~ ")";
            if (read != "rfl" || m.read != "rfl") m.read = "(congrArg₂ List.cons " ~ read ~ " " ~ m.read ~ ")";
        }
        m.value = normalize ? quotient(s,sum,divisor) : s.data(sum,0);
        if (kept.known) {
            auto w = quotient(s,sum,shares.all.value);
            m.evidence = "(K := " ~ kept.toString ~ ") (w := " ~ w.toString ~ ") (N₁ := " ~ keptNames ~ ") (N₂ := " ~ e.same(raw,w) ~ ") (v := " ~ m.value.toString ~ ") (N' := " ~
                (m.value == Data.of(".div",w,kept) ? "none" : e.same(kept.times(m.value),w)) ~ ")";
        } else m.evidence = "(v := " ~ m.value.toString ~ ") (N' := " ~ e.same(raw,m.value) ~ ")";
        means ~= m;
    }
    if (e.closed.failure.length) return none;

    // The certificate.
    p.make = p.making.length ? "(fun v _ => " ~ p.making ~ " v)" : maker(e.definitions,reading,values,law.leanType);
    auto made = p.make["(fun v _ => ".length .. $-" v)".length];
    auto program = e.definitions.add("program","Distribution.Cylinder.Program",p.term);
    auto shown = e.definitions.add("shares","List " ~ ns ~ "Share","[" ~ terms_.join(",\n    ") ~ "]");
    auto facts = shares.massive(e);
    scope(exit) if (report.terms !is null) report.terms.massive = facts;
    auto claimed = e.definitions.claim("found",ns ~ "shared (" ~ shares.facts(e) ~ ") " ~ shares.c.toString ~ " " ~ program ~ ".leaves " ~ (markers ? "(" ~ shown ~ " ++ [" ~ failure.term ~ "])" : shown) ~ " = true");
    auto rule = "(" ~ ns ~ (markers ? "marked_" : "") ~ "choice";
    auto given = " (make := " ~ made ~ ")" ~ (normalize ? " (c := " ~ shares.c.toString ~ ")" : "") ~ " (M := " ~ shares.M.toString ~ ") (ss := " ~ shown ~ ")" ~
        (markers ? " (f := " ~ failure.term ~ ")" : "") ~ (normalize ? " (N := " ~ unitNames ~ ")" : "");
    auto proof = "\n    " ~ facts ~ "\n    " ~ e.reads ~ " " ~ (markers ? "rfl " : "") ~ claimed ~ (normalize ? " rfl rfl" : "");
    auto terms = report.terms = new ObservedTerms;
    p.evaluated(terms,program);
    terms.definitions = e.definitions.code;
    terms.law = rule ~ (normalize ? "" : "_raw") ~ given ~ proof ~ ")";
    string mean(string score, Mean m) {
        return rule ~ (normalize ? "_mean" : "_moment") ~ given ~ " (score := (fun (x : " ~ law.leanType ~ ") => " ~ score ~ ")) (xs := " ~ m.scores ~ ") " ~ m.evidence ~ proof ~ " " ~ m.read ~ " rfl" ~
            (kept.known ? " rfl" : "") ~ ")";
    }
    if (p.parameters.length && markers) shares.failures(e,failure.weight,lost,lostNames,unitNames,p,report);
    if (law.mean == "[]") {
        terms.meanClaim = "∀ i : Fin 0, Distribution." ~ (normalize ? "ConditionalMean " : "RawIntegral ") ~ (markers ? "(Distribution.bindValue @d@ (some some))" : "@d@") ~ " (fun _ => (0 : ℝ)) (@mean@ i)";
        terms.mean = "(fun i => i.elim0)";
    }
    if (!means.length) return report;
    if (size.length) {
        auto score = "(fun x => " ~ (kinds[0] == TypeKind.boolean ? "if x then 1 else 0" : "(x : ℝ)") ~ ")";
        auto place = "Distribution.Rows.place (β := " ~ carrierOf(a,b,entry) ~ ") " ~ score ~ " i.val";
        report.indexedMean(size,places,"i",formula.number(means[0].value),"(fun _ : ℕ => " ~ means[0].value.written(null,p.parameters) ~ ")");
        report.meanFromLaw = false;
        terms.meanClaim = "∀ i : Fin " ~ places ~ ", Distribution." ~ (normalize ? "ConditionalMean " : "RawIntegral ") ~ (markers ? "(Distribution.bindValue @d@ (some some))" : "@d@") ~ " (" ~ place ~ ") (@mean@ i)";
        terms.mean = "(fun i => " ~ mean(place ~ " x",means[0]) ~ ")";
        return report;
    }
    if (kind == TypeKind.tuple || kind == TypeKind.vector) {
        describeMeans(*law,b.typePool,type,(size_t i, out string shown) { shown = formula.number(means[i].value); return means[i].value.written(null,p.parameters); });
        terms.mean = "Known.forall_nil";
        foreach_reverse (i, m; means) {
            string index = "0";
            foreach (_; 0 .. i) index = "(Fin.succ " ~ index ~ ")";
            terms.mean = "(Known.forall_cons " ~ mean("scores x " ~ index,m) ~ " " ~ terms.mean ~ ")";
        }
    } else {
        auto body = kind == TypeKind.boolean ? "if x then 1 else 0" : "(x : ℝ)";
        law.score = "fun x => " ~ body;
        law.mean = formula.number(means[0].value);
        report.leanMean = means[0].value.written(null,p.parameters);
        terms.mean = mean(body,means[0]);
    }
    return report;
}

@system unittest {
    import core.exception : AssertError;
    import qsym.functional : FunctionSyntax;
    import qsym.ir : Session;
    auto session = Session.open(), a = session.arena;
    enum unit = "[0≤t∧t≤1]", normal = "exp(-t^2/2)/sqrt(2*π)", rate = "[0≤t]*exp(-t)";
    string draw(string x, string body, string weight = unit) { return "bindD(weightD(λ(t:ℝ)." ~ weight ~ ",lebesgueD()),λ(" ~ x ~ ":ℝ)." ~ body ~ ")"; }
    Report law(string term, bool markers = false, bool normalize = true) {
        FunctionSyntax syntax;
        syntax.unfinished = true;
        return choiceReport(a,syntax.run(a,term),markers,normalize,null,false,true);
    }
    void check(string term, string shown, string mean, bool markers = false, bool normalize = true, string error = "0", size_t line = __LINE__) {
        auto r = law(term,markers,normalize);
        if (r.law.display != shown || r.law.mean != mean || r.law.error != error)
            throw new AssertError(r.law.display ~ " with mean " ~ r.law.mean ~ " and error " ~ r.law.error,__FILE__,line);
    }
    // Truth values of comparisons.
    check(draw("x",draw("y","δ(x<y)",normal),normal),"1/2·δ(true)+1/2·δ(false)","1/2");
    check(draw("x",draw("y","δ(x<y)",normal),rate),"(1/2·exp(1/2)·erf(sqrt(2)⁻¹)-1/2·exp(1/2)+1/2)·δ(true)+(-1/2·exp(1/2)·erf(sqrt(2)⁻¹)+1/2·exp(1/2)+1/2)·δ(false)","1/2·exp(1/2)·erf(sqrt(2)⁻¹)-1/2·exp(1/2)+1/2");
    check(draw("x",draw("y","δ(x*y<1/2)")),"(1/2·log(2)+1/2)·δ(true)+(-1/2·log(2)+1/2)·δ(false)","1/2·log(2)+1/2");
    check(draw("x",draw("y",draw("w","δ(x^2+y^2+w^2≤1)"))),"(1/6·π)·δ(true)+(-1/6·π+1)·δ(false)","1/6·π");
    // Ranges that end where the condition is not on both sides, and regions around zero.
    check(draw("x",draw("y","δ((x-1/2)^2+(y-1/2)^2≤1/4)")),"(1/4·π)·δ(true)+(-1/4·π+1)·δ(false)","1/4·π");
    enum both = "[-1≤t∧t≤1]*(1/2)";
    check(draw("x",draw("y","δ(x^2+y^2≤1)",both),both),"(1/4·π)·δ(true)+(-1/4·π+1)·δ(false)","1/4·π");
    check(draw("x",draw("y","δ(x*y<1/4)",both),both),"(1/4·log(2)+5/8)·δ(true)+(-1/4·log(2)+3/8)·δ(false)","1/4·log(2)+5/8");
    check(draw("x",draw("y",draw("w","δ(y^2-4*x*w≥0)",both),both),both),"(1/12·log(2)+41/72)·δ(true)+(-1/12·log(2)+31/72)·δ(false)","1/12·log(2)+41/72");
    // Sectors, and a condition on a square.
    check(draw("x",draw("y","δ(0<x∧x<2*y)",normal),normal),"(-π⁻¹·(1/2)·atan(1/2)+1/4)·δ(true)+(π⁻¹·(1/2)·atan(1/2)+3/4)·δ(false)","-π⁻¹·(1/2)·atan(1/2)+1/4");
    check(draw("x",draw("y","δ(1<x∧x-1<2*(y+3))","exp(-(t+3)^2/2)/sqrt(2*π)"),"exp(-(t-1)^2/2)/sqrt(2*π)"),"(-π⁻¹·(1/2)·atan(1/2)+1/4)·δ(true)+(π⁻¹·(1/2)·atan(1/2)+3/4)·δ(false)","-π⁻¹·(1/2)·atan(1/2)+1/4");
    check(draw("x",draw("y",draw("w","δ(x<y∧x<2*w)",normal),normal),normal),"(π⁻¹·(1/2)·atan(1/3)+1/4)·δ(true)+(-π⁻¹·(1/2)·atan(1/3)+3/4)·δ(false)","π⁻¹·(1/2)·atan(1/3)+1/4");
    check(draw("x",draw("y","δ(y^2<x)",normal),rate),"sqrt(3)⁻¹·δ(true)+(1-sqrt(3)⁻¹)·δ(false)","sqrt(3)⁻¹");
    // Angles with tangents that are roots.
    check(draw("x",draw("y","δ(x*x+x*y+y*y<1)")),"(3·sqrt(3))⁻¹·π·δ(true)+(1-sqrt(3)⁻¹·(1/3)·π)·δ(false)","(3·sqrt(3))⁻¹·π");
    check(draw("x","δ(x<-sqrt(3))","((1+t^2)*π)⁻¹"),"1/6·δ(true)+5/6·δ(false)","1/6");
    // Numbers of exact sorts, from below, and tuples.
    check(draw("x","if x<1 then δ(3:ℚ) else δ(1/2:ℚ)",normal),"(-1/2·erf(sqrt(2)⁻¹)+1/2)·δ(1/2)+(1/2·erf(sqrt(2)⁻¹)+1/2)·δ(3)","5/4·erf(sqrt(2)⁻¹)+7/4");
    check(draw("x","δ(([x<0]:ℤ)-3)",normal),"1/2·δ(-3)+1/2·δ(-2)","-5/2");
    check(draw("x",draw("y","δ((x<y,0<x))",normal),normal),"1/8·δ(true,true)+3/8·δ(true,false)+3/8·δ(false,true)+1/8·δ(false,false)","(1/2,1/2)");
    check(draw("x","δ((x<1,(2:ℕ)))",rate),"(-exp(-1)+1)·δ(true,2)+exp(-1)·δ(false,2)","(-exp(-1)+1,2)");
    // Constants, which have an order as numbers.
    check(draw("x",draw("y","δ([x*y<1/2])")),"(-1/2·log(2)+1/2)·δ(0)+(1/2·log(2)+1/2)·δ(1)","1/2·log(2)+1/2");
    check(draw("x","if x<1 then δ(π) else if x<2 then δ(-π) else δ(sqrt(2))",rate),"(-exp(-2)+exp(-1))·δ(-π)+exp(-2)·δ(sqrt(2))+(-exp(-1)+1)·δ(π)","sqrt(2)·exp(-2)+exp(-2)·π-2·exp(-1)·π+π");
    check(draw("x","δ((x<1,if x<2 then sqrt(2) else 3))",rate),"(-exp(-1)+1)·δ(true,sqrt(2))+(-exp(-2)+exp(-1))·δ(false,sqrt(2))+exp(-2)·δ(false,3)","(-exp(-1)+1,-sqrt(2)·exp(-2)+sqrt(2)+3·exp(-2))");
    check(draw("x","if x<1 then δ(zeroD(ℝ)) else δ(δ([x<2]))",rate),"exp(-2)·δ(0)+(-exp(-2)+exp(-1))·δ(1)","-exp(-1)+1",true,true,"-exp(-1)+1");
    // Paths that are lost or fail. The parts are divided by the mass, exactly if possible.
    check(draw("x",draw("y","if x<1 then δ(x<y) else zeroD(𝔹)",rate),rate),"(1/2·exp(-1)+1/2)·δ(true)+(-1/2·exp(-1)+1/2)·δ(false)","1/2·exp(-1)+1/2");
    check(draw("x",draw("y","if x<1 then δ(x<y) else zeroD(𝔹)",rate),rate),"(-1/2·exp(-2)+1/2)·δ(true)+(1/2·exp(-2)-exp(-1)+1/2)·δ(false)","-1/2·exp(-2)+1/2",false,false);
    check(draw("x","if x<1 then δ(zeroD(ℕ)) else δ(δ([x<2]:ℕ))",rate),"exp(-2)·δ(0)+(-exp(-2)+exp(-1))·δ(1)","-exp(-1)+1",true,true,"-exp(-1)+1");
    check(draw("x","if x<1 then δ(zeroD(ℕ)) else δ(δ([x<2]:ℕ))",rate),"exp(-2)·δ(0)+(-exp(-2)+exp(-1))·δ(1)","-exp(-2)+exp(-1)",true,false,"-exp(-1)+1");
    check(draw("x","δ(δ(x<1))",rate),"(-exp(-1)+1)·δ(true)+exp(-1)·δ(false)","-exp(-1)+1",true);
    // Results that have no weight are not shown.
    check(draw("x",draw("y","δ(x+y<0)")),"δ(false)","0");
    check(draw("x",draw("y","if x+y<0 then δ(1:ℕ) else zeroD(ℕ)")),"0","0",false,false);
    // The integral is not elementary, the mass is zero, or the condition is not defined everywhere.
    assert(!law(draw("x",draw("y","δ(x*y<1)",normal),normal)).available);
    assert(!law(draw("x",draw("y","if x+y<0 then δ(1:ℕ) else zeroD(ℕ)"))).available);
    assert(!law(draw("x",draw("y","δ(sqrt(x)<y)"))).available);
}
