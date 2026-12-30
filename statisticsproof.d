module qsym.statisticsproof;

import qsym.binding : BindingResult, BoundOp, BoundTerm;
import qsym.collected : Collected, outcomeType;
import qsym.evaluation : Evaluated, Evaluation;
import qsym.functional : FunctionResult;
import qsym.ir : Arena, Term;
import qsym.leantext : LeanTerm, readLean;
import qsym.realterm : RealForm, RealTerms, grouped;
import qsym.types : TypeId, TypeKind;
import std.conv : text;
import std.exception : enforce;
import std.string : startsWith;

@safe:

/// A certified reduction of a mass or of a moment to a closed value.
struct Reading {
    string sound;     // its input evaluates as its output
    BoundTerm output;
    bool opCast(T : bool)() const { return sound.length != 0; }
}

/// Theorems on a program from the masses and moments of its answer, as terms.
/// A method returns nothing where a value is not read by `Evaluation`, and
/// the lemmas are those of `Distribution.Reported`.
struct StatisticsProofs {
    Arena a;
    FunctionResult result;
    string args, run; // the binders of the theorems, and the program
    bool checked, unnormalized;

    private enum ns = "Distribution.Reported.";

    /// The successful outcomes of a law.
    string success(string law) {
        import qsym.ir : Sort;
        if (!checked) return law;
        return "(" ~ (outcome == result.bindings.scalarType(Sort.real_) ? "Distribution.GraphFibre.realBindValue" : "Distribution.bindValue") ~
            " " ~ law ~ " (some some))";
    }
    private TypeId outcome() { return outcomeType(result,checked); }

    /// State what holds of the evaluated answer for the program.
    string theorem(string name, scope string delegate(string) @safe claim, string proof) {
        if (!proof.length) return null;
        auto type = result.bindings.leanType(result.bindings.type(result.reduction.output));
        return "\ntheorem " ~ name ~ args ~ " :\n    " ~ claim(run) ~ " :=\n  Known.transport (P := fun (d : Option (" ~ type ~
            " : Binding.Ty).denote) => " ~ claim("d") ~ ")\n    (sourceSound γ ξ ρ) " ~ proof ~ "\n#qsym_check_axioms " ~ name ~ "\n";
    }

    private Evaluation evaluation(ref RealTerms* reals) {
        if (reals is null) reals = new RealTerms;
        return Evaluation(a,result.bindings,reals);
    }

    /// The value of a reading, as a real expression over the atoms.
    Evaluated value(ref RealTerms* reals, Reading r) {
        auto x = evaluation(reals).term(r.output.id);
        if (!x.isReal || !x.known) return Evaluated.init;
        x.proof = "(Known.trans " ~ r.sound ~ " " ~ x.proof ~ " rfl)";
        return x;
    }

    /// The same for the integral of the score of a coordinate.
    private Evaluated moment(ref RealTerms* reals, Reading r, TypeKind kind) {
        auto x = evaluation(reals).term(r.output.id);
        if (!x.isReal || !x.known) return Evaluated.init;
        x.proof = scored(r.sound,kind,x.proof);
        return x;
    }
    private static string scored(string sound, TypeKind kind, string value) {
        auto cast_ = kind == TypeKind.natural ? "natural" : kind == TypeKind.integer ? "integer" :
            kind == TypeKind.rational ? "rational" : kind == TypeKind.boolean ? "truth" : null;
        if (value == "rfl") return !cast_.length ? sound : "(" ~ ns ~ "scored " ~ sound ~ " (fun _ => " ~ ns ~ cast_ ~ " _) rfl)";
        return !cast_.length ? "(Known.trans " ~ sound ~ " " ~ value ~ " rfl)" :
            "(" ~ ns ~ "scored " ~ sound ~ " (fun _ => " ~ ns ~ cast_ ~ " _) (Known.of " ~ value ~ " rfl))";
    }

    /// The integral of a scalar score, keeping the reduced expression itself.
    string scalarMoment(string sound) {
        return scored(sound,result.bindings.typePool.view(outcome).kind,"rfl");
    }

    /// The mass where an outcome is true is the output of the moment.
    static string truths(Reading moment) { return scored(moment.sound,TypeKind.boolean,"rfl"); }

    private static string nonnegative(RealTerms* reals, RealForm x) {
        auto proof = reals.positiveIfKnown(x);
        return proof.length ? proof ~ ".le" :
            x.number && x.value.zero ? "(RealTerm.atMost [] .zero " ~ x.term ~ " rfl)" : null;
    }

    /// The share, or the mass, of the failures.
    string failures(Reading all, Reading succeeded, string error) {
        RealTerms* reals = new RealTerms;
        auto p = reals.read(error);
        auto z = value(reals,all), s = z.known ? value(reals,succeeded) : z;
        if (!s.known) return null;
        auto least = nonnegative(reals,s.real_), order = reals.ordered(s.real_,z.real_,false);
        if (!least.length || !order.length) return null;
        auto common = reals.list ~ " " ~ z.real_.term ~ " " ~ s.real_.term ~ " " ~ p.term ~ " " ~ z.proof ~ " " ~ s.proof ~ " ";
        if (unnormalized) return "(" ~ ns ~ "failureMass " ~ common ~ least ~ " " ~ order ~ " rfl)";
        auto positive = reals.positiveIfKnown(z.real_);
        if (positive.length) return "(" ~ ns ~ "failureShare " ~ common ~ positive ~ " " ~ least ~ " " ~ order ~ " rfl)";
        if (!z.real_.number) return null;
        return "(" ~ ns ~ "failureShare_none " ~ zero(z) ~ " " ~ zero(s) ~ ")";
    }
    // A vanishing value as the literal zero.
    private static string zero(Evaluated x) {
        return "(Known.shown [] " ~ x.real_.term ~ " .zero " ~ x.proof ~ " rfl)";
    }

    // The scalar sorts of the outcomes, in the order of their coordinates.
    private void leaves(TypeId t, ref TypeKind[] kinds) {
        auto v = result.bindings.typePool.view(t);
        if (v.kind == TypeKind.vector) foreach (_; 0 .. v.length) leaves(v.fields[0],kinds);
        else if (v.kind == TypeKind.tuple) foreach (f; v.fields) leaves(f,kinds);
        else kinds ~= v.kind;
    }

    /// The relation of a mean, or of an integral, from its moment.
    private string mean(Reading succeeded, Reading moment_, TypeKind kind, string average) {
        RealTerms* reals = new RealTerms;
        auto v = reals.read(average);
        auto m = moment(reals,moment_,kind);
        if (!m.known) return null;
        if (unnormalized) return "(" ~ ns ~ "integral " ~ reals.list ~ " " ~ m.real_.term ~ " " ~ v.term ~ " " ~ m.proof ~ " rfl)";
        auto z = value(reals,succeeded);
        auto positive = z.known ? reals.positiveIfKnown(z.real_) : null;
        if (!positive.length) return null;
        return "(" ~ ns ~ "mean " ~ reals.list ~ " " ~ z.real_.term ~ " " ~ m.real_.term ~ " " ~ v.term ~ " " ~
            z.proof ~ " " ~ m.proof ~ " " ~ positive ~ " rfl)";
    }

    string mean(Reading succeeded, Reading moment_, string average) {
        TypeKind[] kinds;
        leaves(outcome,kinds);
        return kinds.length == 1 ? mean(succeeded,moment_,kinds[0],average) : null;
    }

    /// Those of all coordinates.
    string means(Reading succeeded, Reading[] moments, const(string)[] averages) {
        TypeKind[] kinds;
        leaves(outcome,kinds);
        if (kinds.length != moments.length || averages.length != moments.length) return null;
        string all = "Known.forall_nil";
        foreach_reverse (i, m; moments) {
            auto one = mean(succeeded,m,kinds[i],averages[i]);
            if (!one.length) return null;
            all = "(Known.forall_cons " ~ one ~ "\n      " ~ all ~ ")";
        }
        return all;
    }

    /// A mean that stays an expression of the language: the quotient `ratio`
    /// of the moment by the mass, where `domain` says that it is defined.
    string definedMean(Reading succeeded, Reading moment_, Reading domain, Reading division, BoundTerm factor) {
        TypeKind[] kinds;
        leaves(outcome,kinds);
        if (kinds.length != 1) return null;
        RealTerms* reals = new RealTerms;
        // The quotient refers to the moment itself.
        auto same = scored(moment_.sound,kinds[0],"rfl");
        auto k = evaluation(reals).term(factor.id);
        if (!k.isReal || !k.known) return null;
        if (unnormalized) return "(" ~ ns ~ "integral_defined " ~ domain.sound ~ " " ~ division.sound ~ " " ~ same ~
            " (Known.of (Known.shown [] " ~ k.real_.term ~ " .one " ~ k.proof ~ " rfl) rfl))";
        auto z = value(reals,succeeded);
        auto positive = z.known ? reals.positiveIfKnown(z.real_) : null;
        if (!positive.length) return null;
        return "(" ~ ns ~ "mean_defined " ~ grouped(z.value) ~ " " ~ domain.sound ~ " " ~ division.sound ~ " " ~ z.proof ~ " " ~ same ~
            "\n      (" ~ ns ~ "factor " ~ reals.list ~ " " ~ z.real_.term ~ " " ~ k.real_.term ~ " (Known.of " ~ k.proof ~ " rfl) " ~ positive ~
            " rfl) " ~ positive ~ ")";
    }

    /// A law on the truth values, or on one point, from its masses.
    string projection(Collected law, Reading all, Reading succeeded, Reading moment_, bool boolean) {
        enum prefix = "some ";
        if (!law.literal.startsWith(prefix)) return null;
        RealTerms* reals = new RealTerms;
        string shown(LeanTerm t) {
            with (LeanTerm.Kind) switch (t.kind) {
                case sum: auto x = shown(t.args[0]); return "(.add " ~ x ~ " " ~ shown(t.args[1]) ~ ")";
                case scale: auto w = reals.read(t.args[0]).term; return "(.scale " ~ w ~ " " ~ shown(t.args[1]) ~ ")";
                case dirac: return boolean && t.args[0].key == "true" ? "(.point 1)" : "(.point 0)";
                case name: enforce(t.token == ".zero","a finite law"); return ".zero";
                default: throw new Exception("no finite law: " ~ t.text);
            }
        }
        auto e = shown(readLean(law.literal[prefix.length .. $]));
        auto u = value(reals,succeeded);
        if (!u.known) return null;
        Evaluated m, z;
        if (boolean) {
            m = moment(reals,moment_,TypeKind.boolean);
            if (!m.known) return null;
        }
        string positive;
        if (!unnormalized) {
            z = value(reals,all);
            positive = z.known ? reals.positiveIfKnown(z.real_) : null;
            if (!positive.length) return null;
        }
        return "(" ~ ns ~ (boolean ? "boolean" : "single") ~ (unnormalized ? "_raw " : " ") ~ (boolean ? "" : "() ") ~ reals.list ~ " " ~
            (unnormalized ? "" : z.real_.term ~ " ") ~ u.real_.term ~ " " ~ (boolean ? m.real_.term ~ " " : "") ~ e ~ " " ~
            (unnormalized ? "" : z.proof ~ " ") ~ u.proof ~ " " ~ (boolean ? m.proof ~ " " : "") ~
            (unnormalized ? "" : positive ~ " ") ~ "rfl)";
    }

    /// The mass of the answer in the form that is asked for.
    string massAs(Reading r, string shown) {
        RealTerms* reals = new RealTerms;
        auto v = reals.read(shown);
        auto x = value(reals,r);
        return x.known ? evaluation(reals).convert(x,v) : null;
    }

    /// A closed term in the form that is asked for.
    string closed(BoundTerm t, string shown) {
        RealTerms* reals = new RealTerms;
        auto v = reals.read(shown);
        auto x = evaluation(reals).term(t.id);
        return x.known && x.isReal ? "(Known.of " ~ evaluation(reals).convert(x,v) ~ " rfl)" : null;
    }

    /// The same for a scalar term.
    string scalarAs(Term t, string shown) {
        RealTerms* reals = new RealTerms;
        auto v = reals.read(shown);
        auto x = evaluation(reals).scalar(t);
        return x.known && x.isReal ? "(Known.of " ~ evaluation(reals).convert(x,v) ~ " rfl)" : null;
    }

    /// The literal that stands for the reciprocal of a shown number.
    string reciprocal(string shown) {
        RealTerms reals;
        auto x = reals.read(shown);
        return x.number && !x.value.zero ? scalarAs(a.real_(x.value.inverse),"(" ~ shown ~ ")⁻¹") : null;
    }

    /// That an expression is positive, by its form.
    string positive(string shown) {
        RealTerms* reals = new RealTerms;
        auto x = reals.read(shown);
        return reals.positiveIfKnown(x);
    }
}
