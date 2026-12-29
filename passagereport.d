module qsym.passagereport;

import qsym.number : Rational, BigInt;
import qsym.uniformpassage : Passage;
import std.conv : text;

@safe:

/// Work in units of the width. The offset is the first possible visit
/// count (ceil of the distance), even at an integral boundary.
struct PassageReport {
    Passage loop;
    Rational gap;
    BigInt offset;

    this(Passage p) {
        loop = p;
        gap = (p.ascending ? p.boundary - p.start : p.start - p.boundary) / p.width;
        offset = 1 + (gap.numerator - 1) / gap.denominator;
    }

    private string visits() {
        if (offset == 1) return text("exp(",gap,")");
        if (offset == 2) {
            auto rest = gap - Rational(1);
            return text("exp(",gap,")-",rest.one ? "" : text(rest,"·"),"exp(",rest,")");
        }
        return text("∑(k:ℕ). [k<",offset,"]·(-1)^k·(",gap,"-k)^k·exp(",gap,"-k)/k!");
    }

    string expectation() {
        if (!loop.cost.identity)
            return loop.cost.expectation(loop.initial,loop.stride,gap,offset);
        auto avg = visits();
        auto c = loop.initial, d = loop.stride;
        if (d == 0) return text(c);
        auto prefix = c == 0 ? "" : text(c,"+");
        if (d == 1) return prefix ~ avg;
        return text(prefix,d,"·",offset == 1 ? avg : "(" ~ avg ~ ")");
    }

    private string weight(string i, string k) {
        auto rest = Rational(offset,BigInt(1)) - gap;
        auto linear = rest.zero ? i : text("(",i,"+",rest,")");
        auto factorial = text("(",i,"+",offset,")!");
        if (offset == 1)
            return gap.one ? text(i,"/",factorial) :
                text("(",gap,")^",i,"·",linear,"/",factorial);
        if (offset == 2) {
            auto power = text("^(",i,"+1)");
            auto last = gap == Rational(2) ? "" : text("·(",gap-Rational(1),")",power);
            return text(linear,"·((",gap,")",power,"-(",i,"+2)",last,")/",factorial);
        }
        return text(linear,"·(∑(",k,":ℕ). [",k,"<",offset,"]·(-1)^",k,"·choose(",
            i,"+",offset,",",k,")·(",gap,"-",k,")^(",i,"+",offset-1,"))/",factorial);
    }

    string distribution(string axis) {
        auto i = axis == "i" ? "i'" : "i";
        auto k = axis == "k" ? "k'" : "k";
        auto c = loop.initial + loop.stride * offset;
        auto point = loop.cost.display(c,loop.stride,i);
        if (loop.cost.constant) return text("δ(",point,")[",axis,"]");
        return text("∑(",i,":ℕ). ",weight(i,k),"·δ(",point,")[",axis,"]");
    }

    // Include the actual weight and first moment in the certificate. Lean
    // compares them with the corresponding general reindexing theorem.
    string certificate(bool normalize) {
        auto layout = loop.realFirst ? "realFirst" : "countFirst";
        auto args = text(layout," ",loop.ascending," (",loop.start,") (",loop.boundary,
                         ") (",loop.width,") ",loop.initial," ",loop.stride," ",loop.left," reward.eval .",loop.route," ",loop.drawFirst);
        auto piece = offset == 1 ? "one" : offset == 2 ? "two" : text("many ",offset-1);
        auto weight = offset == 1 ? "x^i * (i + (1-x)) / (i+1).factorial" :
            offset == 2 ? "(i + (2-x)) * (x^(i+1) - (i + 2) * (x-1)^(i+1)) / (i+2).factorial" :
            text("let m := ",offset," + i\n  ((m : ℝ)-x) / m.factorial *\n",
                "    ∑ k ∈ Finset.range ",offset,", (-1 : ℝ)^k * (m.choose k : ℝ) * (x-k)^(m-1)");
        auto avg = offset == 1 ? "Real.exp x" :
            offset == 2 ? "Real.exp x - (x-1) * Real.exp (x-1)" : text("UniformExit.mean ",offset-1," x");
        auto params = text(loop.initial," ",loop.stride," ",offset-1," (",gap,")");
        auto display = text("(",piece," (x := (",gap,")) (of_decide_eq_true rfl) (of_decide_eq_true rfl))");
        string average, sum;
        if (loop.cost.identity) {
            average = text("((",loop.initial," : ℕ) : ℝ) + ((",loop.stride," : ℕ) : ℝ) * visits");
            sum = text("Layout.counter_sum (",gap,") ",loop.initial," ",loop.stride," ",display);
        } else {
            auto cs = loop.cost.coefficients(loop.initial,loop.stride,gap,offset);
            if (cs.length) {
                import std.array : join;
                string[] terms;
                foreach (q; cs) terms ~= text("(",q,")");
                auto vector = "[" ~ terms.join(", ") ~ "]";
                average = text("(reward.eval ",loop.initial," : ℝ) + Cost.expansion (",gap,") ",vector);
                sum = text("reward.expanded_sum ",params," (of_decide_eq_true rfl) ",vector," rfl");
            } else {
                average = text("reward.mean ",params);
                sum = text("reward.exit_sum ",params," (of_decide_eq_true rfl)");
            }
        }
        auto point = loop.cost.constant;
        auto answer = point ? "diracValue (some (outputAt 0))" : text("atoms ",offset," weight outputAt");
        auto law = point ? "certified.result.point (outputAt 0) (fun _ => rfl)" : "certified.result.law";
        return text(`
open Distribution Distribution.UniformExit

noncomputable def source := withOps .standard true
def reward : Cost := `,loop.cost.lean,`
def outputAt (i : ℕ) : ℕ := reward.eval (`,loop.initial," + ",loop.stride,` * i)

theorem original_eq : (withOps .standard false).run = Original.source.run := rfl
#qsym_check_axioms original_eq

theorem conversion : (fun mode => (withOps .reduce mode).run) =
    Layout.run `,args,` := rfl
#qsym_check_axioms conversion

noncomputable def weight (i : ℕ) : ℝ :=
  let x : ℝ := ((`,gap,` : ℚ) : ℝ)
  `,weight,`

noncomputable def visits : ℝ :=
  let x : ℝ := ((`,gap,` : ℚ) : ℝ)
  `,avg,`

noncomputable def average : ℝ := `,average,`

theorem certified : Solution (fun mode => (withOps .standard mode).run)
    `,offset,` weight visits outputAt average :=
  (Layout.atDistance `,args,` (`,gap,`) average
    (of_decide_eq_true rfl) (of_decide_eq_true rfl)
    `,display,`
    (`,sum,`)).transport
      ((congrArg (fun ops mode => (withOps ops mode).run) ClosedArithmetic.correct).trans conversion)
#qsym_check_axioms certified

theorem priorUndefined : Original.source.run = none :=
  original_eq.symm.trans certified.prior
#qsym_check_axioms priorUndefined

noncomputable def answer := `,answer,`

theorem sourceSound : TotalEq source.run answer := `,law,`
#qsym_check_axioms sourceSound

theorem conserved : massValue source.run = some 1 := certified.result.mass
#qsym_check_axioms conserved

theorem reported : `,normalize ? "Normalized source.run answer := sourceSound.normalized_of_mass_one (sourceSound.mass.symm.trans conserved)" :
                                      "TotalEq source.run answer := sourceSound",`
#qsym_check_axioms reported

theorem expected : `,normalize ?
    "ConditionalMean source.run (fun n => (n:ℝ)) average := certified.expectation" :
    "source.run.bind (fun d => integrate d (fun n => some (n:ℝ))) = some average := certified.moment",`
#qsym_check_axioms expected
end QSym.PSIProof
`);
    }
}
