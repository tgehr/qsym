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
        auto step = loop.stride == 1 ? i : text(loop.stride,"·",i);
        return text("∑(",i,":ℕ). ",weight(i,k),"·δ(",c,"+",step,")[",axis,"]");
    }

    // Include the actual weight and first moment in the certificate. Lean
    // compares them with the corresponding general reindexing theorem.
    string certificate(bool normalize) {
        auto layout = loop.realFirst ? "realFirst" : "countFirst";
        auto args = text(layout," ",loop.ascending," (",loop.start,") (",loop.boundary,
                         ") (",loop.width,") ",loop.initial," ",loop.stride);
        auto piece = offset == 1 ? "one" : offset == 2 ? "two" : text("many ",offset-1);
        auto weight = offset == 1 ? "x^i * (i + (1-x)) / (i+1).factorial" :
            offset == 2 ? "(i + (2-x)) * (x^(i+1) - (i + 2) * (x-1)^(i+1)) / (i+2).factorial" :
            text("let m := ",offset," + i\n  ((m : ℝ)-x) / m.factorial *\n",
                "    ∑ k ∈ Finset.range ",offset,", (-1 : ℝ)^k * (m.choose k : ℝ) * (x-k)^(m-1)");
        auto avg = offset == 1 ? "Real.exp x" :
            offset == 2 ? "Real.exp x - (x-1) * Real.exp (x-1)" : text("UniformExit.mean ",offset-1," x");
        return text(`
open Distribution Distribution.UniformExit

noncomputable def source := withOps .standard true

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

theorem certified : Solution (fun mode => (withOps .standard mode).run)
    `,offset,` weight visits `,loop.initial," ",loop.stride,` :=
  (Layout.atDistance `,args,` (`,gap,`) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
    (`,piece,` (of_decide_eq_true rfl) (of_decide_eq_true rfl))).transport
      ((congrArg (fun ops mode => (withOps ops mode).run) ClosedArithmetic.correct).trans conversion)
#qsym_check_axioms certified

theorem priorUndefined : Original.source.run = none :=
  original_eq.symm.trans certified.prior
#qsym_check_axioms priorUndefined

noncomputable def answer := atoms `,offset,` weight (fun i => `,loop.initial," + ",loop.stride,` * i)

theorem sourceSound : TotalEq source.run answer := certified.result.law
#qsym_check_axioms sourceSound

theorem conserved : massValue source.run = some 1 := certified.result.mass
#qsym_check_axioms conserved

theorem reported : `,normalize ? "Normalized source.run answer := certified.result.normalized" :
                                      "TotalEq source.run answer := sourceSound",`
#qsym_check_axioms reported

noncomputable def average : ℝ := ((`,loop.initial,` : ℕ) : ℝ) + ((`,loop.stride,` : ℕ) : ℝ) * visits
theorem expected : `,normalize ?
    "ConditionalMean source.run (fun n => (n:ℝ)) average := certified.expectation" :
    "source.run.bind (fun d => integrate d (fun n => some (n:ℝ))) = some average := certified.moment",`
#qsym_check_axioms expected
end QSym.PSIProof
`);
    }
}
