module qsym.productmean;

import qsym.collected : Collected;
import qsym.ir : Rational;
import qsym.types : TypeId, TypeKind, TypePool;
import std.array : join;
import std.conv : text;
import std.string : replace;

@safe:

/// Integrate the projections of a numeric product against its joint measure.
/// The point printer already visits scalar leaves in tuple order. Keep the
/// moments in that same order, independently of duplicate point merging.
package struct ProductMoments {
    private Rational[] sums;
    private bool overflow;

    void add(Rational weight, Rational[] point) {
        if (overflow) return;
        if (!sums.length) sums.length = point.length;
        assert(sums.length == point.length);
        foreach (i, x; point) {
            sums[i] = sums[i] + weight * x;
            if (sums[i].words > 512) {
                overflow = true;
                return;
            }
        }
    }

    void finish(ref Collected law, TypePool types, TypeId ty, Rational divisor) {
        if (!law.literal.length || overflow) return;
        describeMoments(law,types,ty,divisor,sums);
    }
}

/// Format the same coordinates whether the moments came from enumeration
/// or from integrating projections of an otherwise unresolved kernel.
package void describeMoments(ref Collected law, TypePool types, TypeId ty, Rational divisor, Rational[] sums) {
    if (divisor.zero) return;
    describeMeans(law,types,ty,(size_t i, out string shown) {
        // No surviving atoms means each raw integral is zero.
        auto value = sums.length ? sums[i] / divisor : Rational(0);
        if (value.words <= 512) shown = value.toString;
        return shown;
    });
}

/// The mean of every coordinate is given as Lean writes it, and as it is shown.
package void describeMeans(ref Collected law, TypePool types, TypeId ty, scope string delegate(size_t, out string) @safe mean) {
    string[] scores, means;
    // The Lean type of a heterogeneous tuple is a right-associated
    // product whose homogeneous suffix is a finite function.
    uint remaining = 512;
    string visit(TypeId t, string x) {
        if (!remaining) return null;
        --remaining;
        auto view = types.view(t);
        if (view.kind == TypeKind.tuple || view.kind == TypeKind.vector) {
            string[] parts;
            while (view.kind == TypeKind.tuple) {
                auto head = visit(view.fields[0],x ~ ".1");
                if (!head.length) return null;
                parts ~= head;
                x ~= ".2";
                view = types.view(types.tuple(view.fields[1..$]));
            }
            if (!view.dimension.constant || view.length > remaining) return null;
            foreach (i; 0 .. view.length) {
                auto field = visit(view.fields[0],text("(",x," ⟨",i,", of_decide_eq_true rfl⟩)"));
                if (!field.length) return null;
                parts ~= field;
            }
            return "(" ~ parts.join(",") ~ (parts.length == 1 ? ",)" : ")");
        }
        if (view.kind == TypeKind.unit) return null;
        string shown;
        auto value = mean(means.length,shown);
        if (!value.length) return null;
        scores ~= view.kind == TypeKind.boolean ? "if " ~ x ~ " then 1 else 0" : "(" ~ x ~ " : ℝ)";
        means ~= value;
        return shown;
    }
    auto display = visit(ty,"x");
    if (!display.length || !means.length) return;
    law.mean = display;
    law.componentMeans = means;
    law.score = "fun x => ![" ~ scores.join(", ") ~ "]";
}

/// A single theorem covers every coordinate and uses the same scalar
/// conditioning or raw integral proof that a standalone score would use.
package string averageDefinition(ref Collected law, string parameterMean = null, bool partially = false) {
    if (parameterMean.length && law.componentMeans.length)
        return text("noncomputable def scores : ",law.leanType," → Fin ",law.componentMeans.length,
                    " → ℝ :=\n  ",law.score,"\nnoncomputable def average (ξ : Env) : ",partially ? "Option (" : "","Fin ",law.componentMeans.length,
                    " → ℝ",partially ? ")" : ""," := ",parameterMean,"\n");
    if (parameterMean.length)
        return "noncomputable def average (ξ : Env) : " ~ (partially ? "Option " : "") ~ "ℝ := " ~ parameterMean ~ "\n";
    if (!law.componentMeans.length) return "noncomputable def average : ℝ := " ~ law.mean ~ "\n";
    return text("noncomputable def scores : ",law.leanType," → Fin ",law.componentMeans.length,
                " → ℝ :=\n  ",law.score,"\nnoncomputable def average : Fin ",law.componentMeans.length," → ℝ := ![",
                law.componentMeans.join(", "),"]\n");
}

package string meanCertificate(ref Collected law, string relation, string success, string prepare, string tactic,
                               string average = "average", bool conditional = false) {
    if (!law.componentMeans.length)
        return "Distribution." ~ relation ~ " " ~ success ~ " (" ~ law.score ~ ") " ~ average ~
               " := by\n" ~ prepare ~ tactic;
    return text("∀ i : Fin ",law.componentMeans.length,", Distribution.",relation," ",success,
                "\n      (fun x => scores x i) (",average," i) := by\n  intro ",conditional ? "h i" : "i","\n  unfold scores\n",
                prepare,"fin_cases i\n  all_goals\n    ",tactic.replace("\n  ","\n    "));
}
