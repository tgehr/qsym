module qsym.finiteproof;

import qsym.binding : Bindings, BoundOp, BoundTerm;
import qsym.collected : Collected, closedRealPoint, outcomeType;
import qsym.evaluation : Evaluated, Evaluation;
import qsym.functional : FunctionResult;
import qsym.ir : Arena, Op, Rational, Sort;
import qsym.leantext : LeanTerm, readLean;
import qsym.nested : NestedObservation;
import qsym.product : ProductPrinter;
import qsym.realterm : RealForm, RealTerms, grouped;
import qsym.report : ObservedTerms;
import qsym.scoreprobe : ObservationProbe;
import qsym.types : TypeId, TypeKind;
import std.array : join;
import std.conv : text;
import std.exception : enforce;
import std.string : startsWith;

@safe:

/// A closed finite law as data of `FiniteLaw`: its weights over a list of
/// atoms, and its points by their number in another list. The evidence is a
/// theorem that the answer evaluates to it, and one computation compares it
/// with the law that is shown.
struct FiniteEvidence {
    bool tested; // a finite remainder agrees on total tests only
    string declarations; // the data and the theorem `evaluated`
    string law;          // the reported relation of the evaluated law
    string mean;         // that of its mean, for every coordinate
    string failure;      // that its whole mass succeeds, for a law without markers
}

/// The propositions are those of `observationCertificate`. Nothing is
/// returned for a law whose weights or points are not read here.
FiniteEvidence* finiteEvidence(Arena a, FunctionResult result, Collected law, bool checked, bool normalize, string pruning = null) {
    enum prefix = "some ", ns = "Distribution.FiniteLaw.";
    if (!law.literal.startsWith(prefix)) return null;
    auto writer = Writer(a,result.bindings,checked,law.leanType);
    writer.reals = new RealTerms;
    auto evidence = new FiniteEvidence;
    try {
        auto r = writer.reals;
        writer.shownLaw(readLean(law.literal[prefix.length .. $]));
        // The shown expressions come first, and name the atoms.
        auto mass = r.read(law.mass), success = r.read(law.successMass);
        auto share = checked ? r.read(law.error) : RealForm.init;
        bool empty = law.mass == "0";
        auto tree = writer.source(result.reduction.output.id);
        if (!tree.length) return null;
        auto data = declare(writer,tree,*evidence,pruning);
        auto atoms = data.atoms, values_ = data.points, rows = data.rows;
        // With markers the remainder has the same successes, too.
        string lift(string name, string term, string part = "total") {
            return !pruning.length ? term : "(Distribution.NullRows." ~ name ~ " (evaluated γ ξ ρ)" ~ (checked ? "." ~ part : "") ~ " " ~ term ~ ")";
        }
        string positive(RealForm x, string shown) {
            if (x.positive) return r.positive(x);
            import qsym.realterm : Closed;
            auto proof = Closed.positive(shown);
            enforce(proof.length,"no positivity witness for the mass");
            return proof;
        }
        // Without evidence, the conditioned law is zero by convention.
        auto shown = empty && normalize ? ".zero" : checked ? writer.markedLaw(share) : writer.shown;
        auto common = atoms ~ " " ~ rows ~ " " ~ rows ~ " rfl lawData " ~ shown;
        if (empty || !normalize) evidence.law = "(" ~ ns ~ "totalEq " ~ common ~ " rfl)";
        else evidence.law = "(" ~ ns ~ "normalized " ~ common ~ " " ~ mass.term ~ " " ~ positive(mass,law.mass) ~ " rfl)";
        auto whole = " " ~ atoms ~ " " ~ rows ~ " lawData ";
        evidence.failure = "(" ~ ns ~ (!normalize ? "failureMass" ~ whole ~ mass.term ~ " " ~ (empty ? "le_rfl" : positive(mass,law.mass) ~ ".le") :
            empty ? "failureShare_empty" ~ whole : "failureShare" ~ whole ~ mass.term ~ " " ~ positive(mass,law.mass)) ~ " rfl)";
        evidence.law = lift(empty || !normalize ? "raw" : "normalized",evidence.law);
        evidence.failure = lift(normalize ? "failureShare" : "failureMass",evidence.failure);
        if (law.mean.length) evidence.mean = writer.means(law,outcomeType(result,checked),(score,values,v) =>
            lift(normalize ? "mean" : "moment","(" ~ ns ~ (normalize ? "conditionalMean" : "rawIntegral") ~ (checked ? "_live" : "") ~ " " ~ atoms ~ " " ~ values_ ~ " " ~ score ~ " " ~
            values ~ " rfl lawData " ~ (normalize ? success.term ~ " " : "") ~ v ~ " " ~ (normalize ? positive(success,law.successMass) ~ " " : "") ~ "rfl)","successes"));
        return evidence;
    } catch (Exception) return null;
}

// The data of the evaluated answer as definitions, and the theorem on them.
// They take the free variables where points or atoms refer to these.
private struct Data { string atoms, points, rows; }
private Data declare(ref Writer writer, string tree, ref FiniteEvidence evidence, string pruning = null) {
    import std.algorithm.searching : canFind;
    enum ns = "Distribution.FiniteLaw.";
    auto list = writer.reals.list, outcomes = "[" ~ writer.points.join(", ") ~ "]";
    auto data = "[" ~ writer.weightForms.join(", ") ~ "] [" ~ writer.pointPlaces.join(", ") ~ "]";
    bool symbolic = list.canFind("ξ.") || outcomes.canFind("ξ.");
    auto environment = symbolic ? " (ξ : Env)" : "", at = (string name) => symbolic ? "(" ~ name ~ " ξ)" : name;
    auto atoms = at("realAtoms"), points = at("lawPoints");
    auto rows = writer.markers ? "(" ~ ns ~ "markers " ~ points ~ ")" : points;
    auto answer = "((answer γ).evalDirect ξ ρ)", value = "(some (lawData.denote " ~ atoms ~ " " ~ rows ~ "))";
    evidence.declarations = "\n/- The answer as data: weights over `realAtoms`, points as indices of `lawPoints`. -/\n" ~
        "noncomputable def realAtoms" ~ environment ~ " : List ℝ := " ~ list ~ "\n" ~
        "noncomputable def lawPoints" ~ environment ~ " : List " ~ writer.carrier ~ " := " ~ outcomes ~ "\n" ~
        "def lawData : Distribution.FiniteLaw :=\n  " ~ ns ~ "known " ~ data ~ "\n    " ~ tree ~ "\n\n" ~
        // Compare binds structurally. Unfolding one can expand the
        // representation of a whole integral during unification.
        (pruning.length ? "attribute [local irreducible] Distribution.bindValue Distribution.GraphFibre.realBindValue in\n" : "") ~
        "theorem evaluated (γ : Binding.Globals) (ξ : Env) (ρ : Binding.Env []) :\n    " ~
        (!pruning.length ? "(answer γ).evalDirect ξ ρ = some (lawData.denote " ~ atoms ~ " " ~ rows ~ ") :=\n  Known.of (" :
            writer.markers ? "Distribution.NullRows.Agree Distribution.NullRows.markers " ~ answer ~ " " ~ value ~ " :=\n" ~
                "  Distribution.NullRows.evaluateMarkers " ~ pruning ~ "\n    (" :
            "Distribution.TotalEq " ~ answer ~ " " ~ value ~ " :=\n  Distribution.NullRows.evaluate " ~ pruning ~ "\n    (") ~
        ns ~ "evaluate_known " ~ atoms ~ " " ~ data ~ " " ~ rows ~ "\n    " ~
        chain(writer.weightProofs) ~ "\n    " ~ chain(writer.pointProofs) ~ "\n    " ~ tree ~ " rfl) rfl\n";
    evidence.tested = pruning.length != 0;
    return Data(atoms,points,rows);
}

/// A finite law whose weights are products of radicals and exponentials. Its
/// mass is `common` times the sum `sum` of the numerators, by which the
/// weights that are shown and the mean are quotients.
struct RadicalLaw {
    string common, sum;
    string[] points, numerators;
    string moment;
}

/// The same evidence for such a law. A single point is shown without weight.
FiniteEvidence* radicalEvidence(Arena a, FunctionResult result, Collected law, RadicalLaw shown, bool checked) {
    import qsym.radicals : Radicals;
    enum ns = "Distribution.FiniteLaw.";
    auto writer = Writer(a,result.bindings,checked,law.leanType);
    writer.reals = new RealTerms;
    auto evidence = new FiniteEvidence;
    try {
        auto r = writer.reals;
        auto c = r.read(shown.common), z = r.read(shown.sum), m = r.read(shown.moment);
        bool single = shown.points.length == 1;
        foreach (i, p; shown.points) {
            auto point = text("(.point ",writer.place(p),")");
            auto item = single ? point : "(.scale (.mul (.inv " ~ z.term ~ ") " ~ r.read(shown.numerators[i]).term ~ ") " ~ point ~ ")";
            writer.shown = i ? "(.add " ~ writer.shown ~ " " ~ item ~ ")" : item;
        }
        auto tree = writer.source(result.reduction.output.id);
        if (!tree.length || !c.positive || !z.positive) return null;
        auto e = checked ? writer.markedLaw(r.read("0")) : writer.shown;
        // The values of the score come before the list of atoms is written.
        auto rational = r.multiplied(c,z);
        bool ratio = !single && !(m.number && m.value.zero);
        auto kind = checked ? "_live " : " ";
        auto readings = writer.means(law,outcomeType(result,checked),(score,values,mean) => score ~ " " ~ values);
        auto data = declare(writer,tree,*evidence);
        auto rows = data.rows;
        auto arguments = Radicals.of(*r).arguments ~ " ";
        auto signs = r.positive(c) ~ " " ~ r.positive(z) ~ " ";
        evidence.law = "(" ~ ns ~ (single ? "normalized_radical " : "normalized_ratio ") ~ arguments ~ rows ~ " " ~ rows ~ " rfl lawData " ~ e ~ " " ~
            (single ? rational.term ~ " " ~ r.positive(rational) ~ " " : c.term ~ " " ~ z.term ~ " " ~ signs) ~ "rfl)";
        evidence.mean = "(" ~ ns ~ (ratio ? "conditionalMean_ratio" : "conditionalMean_radical") ~ kind ~ arguments ~ data.points ~ " " ~
            readings ~ " rfl lawData " ~
            (ratio ? c.term ~ " " ~ z.term ~ " " ~ m.term ~ " " ~ signs : rational.term ~ " " ~ m.term ~ " " ~ r.positive(rational) ~ " ") ~ "rfl)";
        evidence.failure = "(Distribution.Reported.noFailure (reported γ ξ ρ))";
        return evidence;
    } catch (Exception) return null;
}

/// That a finite law without mass vanishes on every test.
string vanishes(Arena a, FunctionResult result, Collected law, bool checked) {
    auto writer = Writer(a,result.bindings,checked,law.leanType);
    writer.reals = new RealTerms;
    try {
        auto tree = writer.source(result.reduction.output.id);
        return !tree.length ? null : "(Known.transport (P := fun (d : Option (Distribution.D " ~ writer.outcomes ~
            ")) => Distribution.TotalEq d Distribution.zeroValue) " ~ writer.evaluated(tree) ~ " (Distribution.FiniteLaw.totalEq " ~
            writer.reals.list ~ " " ~ writer.rows ~ " " ~ writer.rows ~ " rfl " ~ writer.known(tree) ~ " .zero rfl))";
    } catch (Exception) return null;
}

private string chain(const string[] proofs) {
    string all = "rfl";
    foreach_reverse (p; proofs) all = "(congrArg₂ List.cons " ~ p ~ " " ~ all ~ ")";
    return all;
}

private struct Writer {
    Arena a;
    Bindings b;
    bool markers;
    string carrier; // of the shown points
    RealTerms* reals;

    // The type of the outcomes, and the law as an expression over the lists
    // of its atoms and points, with a proof that the answer evaluates to it.
    string outcomes() const { return markers ? "(Distribution.D " ~ carrier ~ ")" : carrier; }
    string shownPoints() const { return "([" ~ points.join(", ") ~ "] : List " ~ carrier ~ ")"; }
    string rows() const { return markers ? "(Distribution.FiniteLaw.markers " ~ shownPoints ~ ")" : shownPoints; }
    private string data() const { return "[" ~ weightForms.join(", ") ~ "] [" ~ pointPlaces.join(", ") ~ "]"; }
    string known(string tree) const { return "(Distribution.FiniteLaw.known " ~ data ~ " " ~ tree ~ ")"; }
    // The lists of a law with such outcomes, which the lemmas `look` read.
    string looked(string key, string tree) const {
        string proofs = ".nil";
        foreach_reverse (p; pointProofs) proofs = "(.cons " ~ p ~ " " ~ proofs ~ ")";
        return key ~ " " ~ reals.list ~ " [" ~ weightForms.join(", ") ~ "] [" ~ pointPlaces.join(", ") ~ "] " ~ rows ~ " " ~
            chain(weightProofs) ~ " " ~ proofs ~ " " ~ tree;
    }
    string evaluated(string tree) const {
        return "(Distribution.FiniteLaw.evaluate_known " ~ reals.list ~ " " ~ data ~ " " ~ rows ~ " " ~ chain(weightProofs) ~ " " ~
            chain(pointProofs) ~ " " ~ tree ~ " rfl)";
    }

    // The shown points, and behind them those of weight zero. Of a marked
    // law these are the outcomes behind the markers.
    string[] points;
    private size_t[string] places;
    string shown; // the law that is shown, with the failures of a marked one

    private bool tagged; // the outcomes that are read have a success marker

    private size_t place(string literal) {
        auto key = readLean(literal).key;
        if (auto i = key in places) return *i;
        places[key] = points.length;
        points ~= literal;
        return points.length-1;
    }

    void shownLaw(LeanTerm t) {
        with (LeanTerm.Kind) switch (t.kind) {
            case sum:
                shownLaw(t.args[0]);
                auto left = shown;
                shownLaw(t.args[1]);
                shown = "(.add " ~ left ~ " " ~ shown ~ ")";
                return;
            case scale:
                auto weight = reals.read(t.args[0]);
                shownLaw(t.args[1]);
                shown = "(.scale " ~ weight.term ~ " " ~ shown ~ ")";
                return;
            case dirac:
                shown = text("(.point ",place(tagged ? "(δᵐ " ~ grouped(t.args[0].text) ~ ")" : t.args[0].text),")");
                return;
            case apply:
                if (t.args[0].token != "Distribution.successes" || tagged) goto default;
                tagged = true;
                scope(exit) tagged = false;
                shownLaw(t.args[1]);
                return;
            case name:
                if (t.token == ".zero") { shown = ".zero"; return; }
                goto default;
            default: throw new Exception("no finite law: " ~ t.text);
        }
    }

    /// The law with its markers. `withFailure` puts the failures behind the
    /// successes, and their empty marker is the last of the points.
    string markedLaw(RealForm share) const {
        return text("(.add ",shown," (.scale ",share.term," (.point ",points.length,")))");
    }

    // The literal of a point, as the collector writes it.
    private string literal(uint id) {
        auto n = b.node(b.at(id));
        string text_, value;
        if (n.op == BoundOp.scalar) {
            auto t = a.at(n.data);
            import qsym.ir : Number;
            Number q;
            if (a.view(t).op == Op.boolLit) return a.view(t).value ? "(true)" : "(false)";
            import qsym.scoreprobe : parameterPoint;
            auto symbolic = parameterPoint(a,b,id);
            if (symbolic.length) return symbolic;
            if (b.literalNumber(t,q) && q.im.zero) return "(" ~ q.re.toString ~ ")";
            return closedRealPoint(a,b,id,text_,value) ? value : null;
        }
        auto printer = ProductPrinter(a,b);
        Rational[] coordinates;
        return printer.point(id,text_,value,coordinates) ? value : null;
    }

    private Evaluation evaluation;
    private uint[uint] uses, pointIndex, weightIndex;
    private string[uint] names;
    private string[] declarations;
    string[] weightForms, weightProofs, pointPlaces, pointProofs;
    private uint fuel = 8192;

    private bool count(uint id) {
        if (!fuel) return false;
        --fuel;
        if (++uses[id] > 1) return true;
        auto n = b.node(b.at(id));
        if (n.op == BoundOp.distributionAdd) return count(n.a) && count(n.b);
        return n.op != BoundOp.distributionScale || count(n.b);
    }

    /// The tree of the evaluated answer, over the lists of its weights and
    /// points.
    string source(uint root) {
        evaluation = Evaluation(a,b,reals);
        if (!count(root)) return null;
        auto tree = law(root);
        if (!tree.length) return null;
        // Failures refer to the last point, behind all that have been met.
        foreach (ref p; pointPlaces) if (p == failure) p = text(points.length);
        return declarations.length ? "(" ~ declarations.join("; ") ~ "; " ~ tree ~ ")" : tree;
    }
    private enum failure = "failure";

    private string law(uint id) {
        if (auto name = id in names) return *name;
        auto n = b.node(b.at(id));
        string value;
        switch (n.op) {
            case BoundOp.distributionZero: return ".zero";
            case BoundOp.distributionAdd:
                auto x = law(n.a), y = x.length ? law(n.b) : null;
                if (!y.length) return null;
                value = "(.add " ~ x ~ " " ~ y ~ ")";
                break;
            case BoundOp.distributionScale:
                auto w = weight(n.a), d = w.length ? law(n.b) : null;
                if (!d.length) return null;
                value = "(.scale " ~ w ~ " " ~ d ~ ")";
                break;
            case BoundOp.distributionDirac: value = point(n.a); if (!value.length) return null; break;
            default: return null;
        }
        if (uses.get(id,0) < 2 || n.op == BoundOp.distributionDirac) return value;
        auto name = text("d",names.length+1);
        declarations ~= "let " ~ name ~ " : Distribution.FiniteLaw := " ~ value;
        return names[id] = name;
    }

    private string weight(uint id) {
        auto n = b.node(b.at(id));
        if (n.op != BoundOp.scalar) return null;
        auto t = a.at(n.data);
        auto v = a.view(t);
        if (v.op == Op.realLit) return text("(.int (",v.value,"))");
        if (v.op == Op.numberLit && v.sort == Sort.real_) return "(.rat (" ~ a.number(t).re.toString ~ "))";
        if (auto i = t.id in weightIndex) return text("(.atom ",*i,")");
        auto x = evaluation.scalar(t);
        if (!x.known) return null;
        weightIndex[t.id] = cast(uint)weightForms.length;
        weightForms ~= x.real_.term;
        weightProofs ~= x.proof;
        return text("(.atom ",weightForms.length-1,")");
    }

    /// Where outcomes are laws or functions again: the literal of one, and a
    /// proof that the key `seenKey` does not tell its value from that.
    Evaluated delegate(uint) @safe seen;
    string seenKey;

    private string point(uint id) {
        if (auto i = id in pointIndex) return text("(.point ",*i,")");
        auto outcome = id;
        Evaluated x;
        string where;
        if (markers) {
            auto m = b.node(b.at(id));
            if (m.op == BoundOp.distributionZero) {
                where = failure;
                x.proof = seen is null ? emptyMarker : "(rfl : (Distribution.zeroValue : Option (Distribution.D " ~ carrier ~
                    ")).map (Distribution.lawView " ~ seenKey ~ ") = some (Distribution.lawView " ~ seenKey ~ " .zero))";
            }
            else if (m.op != BoundOp.distributionDirac) return null;
            outcome = m.a;
        }
        if (!where.length && seen !is null) {
            x = seen(outcome);
            if (!x.known) return null;
            where = text(place(x.value));
            if (markers) x.proof = "(Distribution.FiniteLaw.Seen.point " ~ x.proof ~ ")";
        } else if (!where.length) {
            auto value = literal(outcome);
            if (!value.length) return null;
            auto i = place(value);
            x = evaluation.term(outcome);
            if (!x.known) return null;
            // The value in the form in which it is shown.
            if (x.isReal) x.proof = evaluation.convert(x,reals.read(points[i]));
            if (markers) x.proof = "(Known.dirac " ~ x.proof ~ ")";
            where = text(i);
        }
        pointIndex[id] = cast(uint)pointPlaces.length;
        pointPlaces ~= where;
        pointProofs ~= x.proof;
        return text("(.point ",pointPlaces.length-1,")");
    }

    // The scalar sorts in a type, in the order of the coordinates.
    private void leaves(TypeId t, ref TypeKind[] kinds) {
        auto v = b.typePool.view(t);
        if (v.kind == TypeKind.vector) foreach (_; 0 .. v.length) leaves(v.fields[0],kinds);
        else if (v.kind == TypeKind.tuple) foreach (f; v.fields) leaves(f,kinds);
        else kinds ~= v.kind;
    }
    private static void leaves(LeanTerm t, ref LeanTerm[] values) {
        if (t.kind == LeanTerm.Kind.row || t.kind == LeanTerm.Kind.tuple) foreach (x; t.args) leaves(x,values);
        else values ~= t;
    }

    // The real number that the score of a coordinate is. The score of a truth
    // value counts it, where a law has symbolic points.
    private string score(LeanTerm t, TypeKind kind, string rule) {
        import std.algorithm.searching : canFind;
        bool number = t.token == "true" || t.token == "false", counts = rule.canFind("toNat");
        if (kind == TypeKind.boolean && number) return t.token == "true" ? counts ? "(.nat 1)" : ".one" : counts ? "(.nat 0)" : ".zero";
        if (kind == TypeKind.boolean) return reals.read("(" ~ t.text ~ ".toNat : ℝ)").term;
        auto x = reals.read(t);
        if (kind == TypeKind.real_) return x.term;
        if (!x.number) return reals.read("(" ~ t.text ~ " : ℝ)").term;
        auto sort = kind == TypeKind.natural ? "nat" : kind == TypeKind.integer ? "int" : "rat";
        return "(." ~ sort ~ " (" ~ x.value.toString ~ "))";
    }

    /// Theorems on the means, one after the other, by a rule from the score,
    /// its values at the points, and the shown mean.
    string means(ref Collected law, TypeId type, scope string delegate(string, string, string) @safe rule) {
        TypeKind[] kinds;
        leaves(type,kinds);
        LeanTerm[][] rows;
        foreach (p; points) {
            LeanTerm[] row;
            leaves(readLean(p),row);
            enforce(row.length == kinds.length,"a score for every coordinate");
            rows ~= row;
        }
        string mean(string score_, size_t i, string value) {
            string[] values;
            foreach (row; rows) values ~= score(row[i],kinds[i],score_);
            // The type of the outcomes is not known where the score is read.
            import std.string : replace;
            return rule("(" ~ score_.replace("fun x =>","fun (x : " ~ carrier ~ ") =>") ~ ")","[" ~ values.join(", ") ~ "]",reals.read(value).term);
        }
        if (!law.componentMeans.length) return mean(law.score,0,law.mean);
        string all = "Known.forall_nil";
        foreach_reverse (i,value; law.componentMeans) {
            string index = "0";
            foreach (_; 0 .. i) index = "(Fin.succ " ~ index ~ ")";
            all = "(Known.forall_cons " ~ mean("fun x => scores x " ~ index,i,value) ~ " " ~ all ~ ")";
        }
        return all;
    }

    /// A point that a test is applied to, with its value in the shown form
    /// and its number, or that of the failures.
    private Evaluated tested(uint id, out size_t number) {
        if (markers) {
            auto m = b.node(b.at(id));
            if (m.op == BoundOp.distributionZero) {
                number = size_t.max;
                return Evaluated(".zero",emptyMarker);
            }
            if (m.op != BoundOp.distributionDirac) return Evaluated.init;
            id = m.a;
        }
        auto value = literal(id);
        if (!value.length) return Evaluated.init;
        number = place(value);
        auto x = Evaluation(a,b,reals).term(id);
        if (!x.known) return x;
        if (x.isReal) x.proof = Evaluation(a,b,reals).convert(x,reals.read(points[number]));
        else if (readLean(x.value).key != readLean(points[number]).key) return Evaluated.init;
        x.value = points[number];
        if (markers) x.proof = "(Known.dirac " ~ x.proof ~ ")";
        return x;
    }
    private string emptyMarker() const {
        return "(rfl : (Distribution.zeroValue : Option (Distribution.D " ~ carrier ~ ")) = some .zero)";
    }

    /// The number of a failure among the points of a marked law, and of the
    /// first of the tests among all atoms: known when all have been met.
    private enum testAtom = "@test";
    private string numbered(string s) {
        import std.string : replace;
        foreach_reverse (i; 0 .. points.length+1)
            s = s.replace(text(testAtom,i,"@"),text(reals.atoms.length+i)).replace(testAtom ~ "f@",text(reals.atoms.length+points.length));
        return s;
    }
}

/// Outcomes that are laws, or functions that return one law, read with what
/// `observeNested` shows of them.
private struct Outcomes {
    Arena a;
    Bindings b;
    NestedObservation observed;
    bool nestedMarkers;

    static string key(uint layers) {
        string k = "id";
        foreach (_; 0 .. layers) k = "(Distribution.lawView " ~ k ~ ")";
        return k;
    }
    string carrier(uint layers) const {
        string name = observed.leaf;
        foreach (_; 0 .. layers) name = "(Distribution.D " ~ name ~ ")";
        return name;
    }

    /// The shown form of an outcome below which there are so many layers of
    /// laws, and a proof that the key for them takes it for the value.
    Evaluated seen(uint id, uint layers) {
        auto literal = observed.literals.get(id,null);
        if (!literal.length && !layers) literal = Writer(a,b,false,carrier(0),new RealTerms).literal(id);
        if (!literal.length) return Evaluated.init;
        return layers ? law(id,literal,layers) : value(id,literal);
    }

    private Evaluated value(uint id, string literal) {
        auto reals = new RealTerms;
        auto x = Evaluation(a,b,reals).term(id);
        if (!x.known) return x;
        auto proof = x.isReal ? Evaluation(a,b,reals).convert(x,reals.read(literal)) : x.proof;
        return Evaluated(literal,"(congrArg (Option.map id) " ~ proof ~ ")");
    }

    Evaluated law(uint id, string literal, uint layers) {
        auto writer = Writer(a,b,false,carrier(layers-1));
        writer.reals = new RealTerms;
        writer.seenKey = key(layers-1);
        writer.seen = (uint point) {
            if (!nestedMarkers) return seen(point,layers-1);
            auto m = b.node(b.at(point));
            if (m.op == BoundOp.distributionZero)
                return Evaluated("(.zero)","(rfl : (Distribution.zeroValue : Option " ~ carrier(layers-1) ~ ").map " ~ key(layers-1) ~
                    " = some (" ~ key(layers-1) ~ " .zero))");
            if (m.op != BoundOp.distributionDirac) return Evaluated.init;
            auto x = seen(m.a,layers-2);
            return !x.known ? x : Evaluated("(δᵐ " ~ grouped(x.value) ~ ")","(Distribution.FiniteLaw.Seen.point " ~ x.proof ~ ")");
        };
        writer.shownLaw(readLean(literal));
        auto tree = writer.source(id);
        if (!tree.length) return Evaluated.init;
        return Evaluated(literal,"(Distribution.FiniteLaw.look " ~ writer.looked(writer.seenKey,tree) ~ " " ~ writer.shown ~ " rfl)");
    }
}

/// The law of a program that returns laws, up to the key of the observation.
ObservedTerms* nestedTerms(Arena a, FunctionResult result, NestedObservation observed, bool checked, bool nestedMarkers, bool normalize) {
    auto outcomes = Outcomes(a,result.bindings,observed,nestedMarkers);
    auto look = (uint id) => outcomes.seen(id,observed.layers);
    return seenTerms(a,result,observed.law,outcomes.carrier(observed.layers),outcomes.key(observed.layers),look,checked,normalize);
}

/// That of a point that is a function which returns the law `body`
/// everywhere, which `observed` reads in an empty context.
ObservedTerms* closureTerms(Arena a, FunctionResult result, BoundTerm body, NestedObservation observed, Collected shown,
                            bool checked, bool normalize) {
    auto b = result.bindings;
    auto outcomes = Outcomes(a,b,observed,false);
    enum prefix = "some ";
    auto literal = observed.law.literal[prefix.length .. $], layers = observed.layers+1;
    auto look = (uint id) {
        auto x = outcomes.law(body.id,literal,layers);
        return !x.known ? x : Evaluated("(fun _ => " ~ observed.law.literal ~ ")","(Distribution.FiniteLaw.Seen.kernel fun _ => " ~ x.proof ~ ")");
    };
    return seenTerms(a,result,shown,shown.leanType,"(Distribution.kernelView " ~ outcomes.key(observed.layers) ~ ")",look,checked,normalize);
}

private ObservedTerms* seenTerms(Arena a, FunctionResult result, Collected law, string carrier, string key,
                                 Evaluated delegate(uint) @safe look, bool checked, bool normalize) {
    enum prefix = "some ", ns = "Distribution.FiniteLaw.";
    if (!law.literal.startsWith(prefix)) return null;
    auto writer = Writer(a,result.bindings,checked,carrier);
    writer.reals = new RealTerms;
    writer.seenKey = key;
    writer.seen = look;
    try {
        auto parts = shownParts(writer,law);
        bool empty = law.mass == "0";
        auto tree = writer.source(result.reduction.output.id);
        if (!tree.length) return null;
        auto r = writer.reals;
        auto shown = checked ? writer.markedLaw(r.read(law.error)) : writer.shown;
        auto lists = writer.looked(checked ? "(Distribution.lawView " ~ key ~ ")" : key,tree);
        if (empty && normalize) return new ObservedTerms("(" ~ ns ~ "look_empty " ~ lists ~ " rfl)");
        if (!normalize) return new ObservedTerms("(" ~ ns ~ "look_total " ~ lists ~ " " ~ shown ~ " rfl)",null,
            "(" ~ ns ~ "wholeMass_view " ~ r.list ~ " " ~ writer.rows ~ " " ~ shown ~ " " ~ parts.mass.term ~ " " ~
            (empty ? "le_rfl" : r.positive(parts.mass) ~ ".le") ~ " (reported γ ξ ρ) rfl)");
        return new ObservedTerms("(" ~ ns ~ "look_normalized " ~ lists ~ " " ~ shown ~ " " ~ parts.mass.term ~ " " ~ r.positive(parts.mass) ~ " rfl)");
    } catch (Exception) return null;
}

/// The law that is shown, and its masses. Its expressions come first, and name
/// the atoms.
private struct Shown { string law; RealForm mass, success; }

private Shown shownParts(ref Writer writer, Collected law) {
    enum prefix = "some ";
    enforce(law.literal.startsWith(prefix),"a finite law");
    auto r = writer.reals;
    Shown s;
    writer.shownLaw(readLean(law.literal[prefix.length .. $]));
    s.mass = r.read(law.mass);
    s.success = r.read(law.successMass);
    if (writer.markers) r.read(law.error);
    if (law.componentMeans.length) foreach (m; law.componentMeans) r.read(m);
    else if (law.mean.length) r.read(law.mean);
    return s;
}

/// A law that is read from the integral of an arbitrary test, which is a
/// linear expression in the values of the test. With `flat` it is that of the
/// outcomes of a law of laws.
/// Where the test cannot leave an integral, the values are read from the
/// expression over them that takes its place, and `@coefficients@` is the
/// certified reduction of that.
ObservedTerms* probeTerms(Arena a, FunctionResult result, ObservationProbe* reduced, Collected law, bool checked,
                          bool normalize, bool flat) {
    import qsym.ir : Sort;
    auto b = result.bindings;
    auto arguments = reduced.arguments;
    auto probe = arguments.length ? reduced.coefficients.output : reduced.trace.output;
    auto writer = Writer(a,b,checked,law.leanType);
    writer.reals = new RealTerms;
    auto r = writer.reals;
    enum ns = "Distribution.Reported.";
    try {
        auto lambda = b.node(probe);
        enforce(lambda.op == BoundOp.lambda && !reduced.polynomial.length,"a linear probe");
        // Every point of the probe has a number before the lists are written.
        auto shown = shownParts(writer,law);
        bool empty = law.mass == "0", unit = normalize && !empty;
        Evaluated body(Evaluated delegate(uint) @safe test) {
            auto evaluation = Evaluation(a,b,r,test);
            auto x = evaluation.term(lambda.a);
            enforce(x.known && x.isReal,"a value of the probe");
            return x;
        }
        Evaluated applied(uint id) {
            size_t i;
            if (flat) {
                // The test is integrated against a returned law.
                auto m = b.node(b.at(id));
                if (m.op == BoundOp.distributionZero)
                    return Evaluated(RealForm.numeral("0",".zero",Rational(0)),"(Known.test_score_zero f " ~ writer.emptyMarker ~ ")");
                if (m.op != BoundOp.distributionDirac) return Evaluated.init;
                auto x = writer.tested(m.a,i);
                if (!x.known) return x;
                return Evaluated(RealForm("(f " ~ grouped(x.value) ~ ")",text("(.atom ",writer.testAtom,i,"@)")),
                                 "(Known.test_score f (Known.dirac " ~ x.proof ~ "))");
            }
            auto x = writer.tested(id,i);
            if (!x.known) return x;
            auto point = i == size_t.max ? ".zero" : checked ? "(.dirac " ~ grouped(x.value) ~ ")" : grouped(x.value);
            return Evaluated(RealForm("(f " ~ point ~ ")","(.atom " ~ writer.testAtom ~ (i == size_t.max ? "f" : text(i)) ~ "@)"),
                             "(Known.test f " ~ x.proof ~ ")");
        }
        // The value of one of the numbers, which are the outermost variables.
        Evaluated number(uint index) {
            auto shown = arguments[$-1-index];
            auto proof = "(rfl : some (" ~ shown ~ " : ℝ) = some (" ~ shown ~ "))";
            if (shown == "0") return Evaluated(RealForm.numeral("0",".zero",Rational(0)),proof);
            enum test_ = "f ", marker = "(.dirac ";
            auto point = shown[test_.length .. $];
            if (point == ".zero") return Evaluated(RealForm("(" ~ shown ~ ")","(.atom " ~ writer.testAtom ~ "f@)"),proof);
            if (point.startsWith(marker)) point = point[marker.length .. $-1];
            return Evaluated(RealForm("(" ~ shown ~ ")",text("(.atom ",writer.testAtom,writer.place(point),"@)")),proof);
        }
        Evaluated value;
        string proof;
        if (arguments.length) {
            auto inner = probe;
            foreach (_; arguments) inner = b.at(b.node(inner).a);
            auto evaluation = Evaluation(a,b,r);
            evaluation.variable = &number;
            value = evaluation.term(inner.id);
            enforce(value.known && value.isReal,"a value of the probe");
            // The expression is a function of the numbers, one after the other.
            string applied_ = "c", bound = "rfl";
            foreach (i, x; arguments) {
                applied_ = "(" ~ applied_ ~ ".bind fun g => g (" ~ x ~ "))";
                if (i) bound = "(Known.bound " ~ bound ~ " rfl)";
            }
            proof = "(Known.replayed (fun (c : Option (" ~ b.leanType(b.type(probe)) ~ " : Binding.Ty).denote) => " ~ applied_ ~
                ") @coefficients@ (Known.bound rfl " ~ reduced.replay ~ ") rfl (Known.bound " ~ bound ~ " " ~ value.proof ~ "))";
        } else {
            value = body(&applied);
            proof = "(Known.bound rfl " ~ value.proof ~ ")";
        }
        shown.law = !normalize || !empty ? (checked ? writer.markedLaw(r.read(law.error)) : writer.shown) : ".zero";
        auto rows = writer.rows;
        auto terms = new ObservedTerms;
        bool realChart = b.type(b.at(result.reduction.output.id)) == b.typePool.distribution(b.scalarType(Sort.real_));
        auto name = flat ? (unit ? "flat_normalized" : realChart ? "flat_total_real" : "flat_total") : unit ? "probe_normalized" : "probe_total";
        auto common = r.list ~ " " ~ rows ~ " ";
        terms.law = "(" ~ ns ~ name ~ " " ~ common ~ writer.numbered(value.real_.term) ~ " " ~ shown.law ~ " @probe@ " ~
            (unit ? shown.mass.term ~ " " ~ r.positive(shown.mass) ~ " " : "") ~ "(fun f => " ~ proof ~ ") rfl)";
        terms.failure = failureTerm(r,common,shown,normalize,empty);
        if (!law.mean.length || checked && arguments.length) return terms;
        if (!checked) {
            terms.mean = writer.means(law,outcomeType(result,checked),(score,values,v) => meanFromLaw(common,shown,score,values,v,normalize));
            return terms;
        }
        // The probe allows partial tests: here the mass of what is behind a
        // marker, and the integral of the score there.
        Evaluated masses(uint id) {
            size_t i;
            auto x = writer.tested(id,i);
            if (!x.known) return x;
            return i == size_t.max ? Evaluated(RealForm.numeral("0",".zero",Rational(0)),"(Known.test_mass_zero " ~ x.proof ~ ")") :
                Evaluated(RealForm.numeral("1",".one",Rational(1)),"(Known.test_mass " ~ x.proof ~ ")");
        }
        auto mass = body(&masses);
        terms.mean = writer.means(law,outcomeType(result,checked),(score,values,v) {
            auto known = values[1 .. $-1].splitValues;
            Evaluated scores(uint id) {
                size_t i;
                auto x = writer.tested(id,i);
                if (!x.known) return x;
                if (i == size_t.max) return Evaluated(RealForm.numeral("0",".zero",Rational(0)),"(Known.test_score_zero " ~ score ~ " " ~ x.proof ~ ")");
                return Evaluated(RealForm("(" ~ score ~ " " ~ grouped(x.value) ~ ")",known[i]),"(Known.test_score " ~ score ~ " " ~ x.proof ~ ")");
            }
            auto moment = body(&scores);
            if (!normalize) return "(" ~ ns ~ "probe_integral " ~ r.list ~ " " ~ moment.real_.term ~ " " ~ v ~ " @probe@ (Known.bound rfl " ~ moment.proof ~ ") rfl)";
            return "(" ~ ns ~ "probe_mean " ~ r.list ~ " " ~ shown.success.term ~ " " ~ mass.real_.term ~ " " ~ moment.real_.term ~ " " ~ v ~ " @probe@ " ~
                "(Known.bound rfl " ~ mass.proof ~ ") (Known.bound rfl " ~ moment.proof ~ ") " ~ r.positive(shown.success) ~ " rfl)";
        });
        return terms;
    } catch (Exception) return null;
}

// The values of a score, which are data without commas of their own.
private string[] splitValues(string list) {
    import std.array : split;
    return list.split(", ");
}

private string meanFromLaw(string common, ref Shown shown, string score, string values, string v, bool normalize) {
    auto integral = "(Distribution.FiniteLaw.rawIntegral " ~ common ~ score ~ " " ~ values ~ " rfl " ~ shown.law ~ " " ~ v ~ " rfl)";
    return normalize ? "((reported γ ξ ρ).mean _ _ " ~ integral ~ ")" : "((reported γ ξ ρ " ~ score ~ ").trans " ~ integral ~ ")";
}

private string failureTerm(RealTerms* r, string common, ref Shown shown, bool normalize, bool empty) {
    enum ns = "Distribution.Reported.";
    if (normalize) return empty ? "(" ~ ns ~ "allFailure (reported γ ξ ρ).1)" : "(" ~ ns ~ "noFailure (reported γ ξ ρ))";
    return "(" ~ ns ~ "noFailure_raw " ~ common ~ shown.law ~ " " ~ shown.mass.term ~ " " ~
        (empty ? "le_rfl" : r.positive(shown.mass) ~ ".le") ~ " (reported γ ξ ρ) rfl)";
}

/// The law behind a kernel that ignores its argument: that of the closed row,
/// times the mass before it, which is the certified reduction `source`.
ObservedTerms* constantTerms(Arena a, FunctionResult result, BoundTerm row, BoundTerm source, Collected law, bool checked, bool normalize) {
    import qsym.ir : Sort;
    auto b = result.bindings;
    auto writer = Writer(a,b,checked,law.leanType);
    writer.reals = new RealTerms;
    auto r = writer.reals;
    enum ns = "Distribution.Reported.";
    try {
        auto shown = shownParts(writer,law);
        bool empty = law.mass == "0", unit = normalize && !empty;
        auto mass = Evaluation(a,b,r).term(source.id);
        enforce(mass.known && mass.isReal,"a mass");
        auto tree = writer.source(row.id);
        if (!tree.length) return null;
        shown.law = !normalize || !empty ? (checked ? writer.markedLaw(r.read(law.error)) : writer.shown) : ".zero";
        auto outcomes = writer.shownPoints, rows = writer.rows, evaluated = writer.evaluated(tree), known = writer.known(tree);
        auto before = "(Known.trans @probe@ " ~ mass.proof ~ " rfl)";
        bool realChart = !checked && outcomeType(result,checked) == b.scalarType(Sort.real_);
        auto common = r.list ~ " " ~ rows ~ " ";
        auto terms = new ObservedTerms;
        terms.law = "(" ~ ns ~ (realChart ? "constant_real_" : "constant_") ~ (unit ? "normalized " : "total ") ~ common ~ known ~ " " ~ shown.law ~ " " ~
            mass.real_.term ~ " " ~ (unit ? shown.mass.term ~ " " ~ r.positive(shown.mass) ~ " " : "") ~ before ~ " " ~ evaluated ~ " rfl)";
        terms.failure = failureTerm(r,common,shown,normalize,empty);
        if (!law.mean.length) return terms;
        terms.mean = writer.means(law,outcomeType(result,checked),(score,values,v) => !checked ? meanFromLaw(common,shown,score,values,v,normalize) :
            "(" ~ ns ~ (normalize ? "constant_mean " : "constant_integral ") ~ r.list ~ " " ~ outcomes ~ " " ~ known ~ " " ~ mass.real_.term ~ " " ~
            before ~ " " ~ evaluated ~ " " ~ score ~ " " ~ values ~ " rfl " ~ (normalize ? shown.success.term ~ " " : "") ~ v ~ " " ~
            (normalize ? r.positive(shown.success) ~ " " : "") ~ "rfl)");
        return terms;
    } catch (Exception) return null;
}
