import QSym.SummationLinearity

noncomputable section
namespace QSym.SummationLinearity
open Summation

/-- An index-independent scalar can pass through a convergent series.
It need not be present or nonzero: an absent factor makes every row absent,
and at zero the hypothesis rules out cancelling a divergent series. -/
theorem factor_known {ι K : Type} [Nonempty ι] [NormedCommRing K]
    (op : Option K → Option K → Option K) (hop : op = Value.mul)
    (left : Bool) (c : Option K) (f : ι → Option K)
    (known : (value norm (some f)).isSome) :
    value norm (some (fun i => if left then op c (f i) else op (f i) c)) =
      op c (value norm (some f)) := by
  classical
  subst op
  have row (i : ι) : (if left then Value.mul c (f i) else Value.mul (f i) c) =
      Value.mul c (f i) := by
    cases left <;> cases c <;> cases f i <;> simp [Value.mul, mul_comm]
  rw [funext row]
  cases c with
  | none => exact undefined_term norm _ (Classical.arbitrary ι) rfl
  | some c =>
    have hf : (∀ i, (f i).isSome) ∧ Summable (fun i => ‖(f i).getD 0‖) ∧
        Summable (fun i => (f i).getD 0) := by
      by_contra h
      simp [value, h] at known
    have ht (i : ι) : (Value.mul (some c) (f i)).isSome = (f i).isSome := by
      cases f i <;> rfl
    have hv (i : ι) : (Value.mul (some c) (f i)).getD 0 = c * (f i).getD 0 := by
      cases f i <;> simp [Value.mul]
    have hn : Summable (fun i => ‖c * (f i).getD 0‖) :=
      (hf.2.1.mul_left ‖c‖).of_nonneg_of_le (fun _ => norm_nonneg _) (fun _ => norm_mul_le _ _)
    simp only [value, Option.bind, ht, hv, hf.1, hf.2.1, hf.2.2, hn, hf.2.2.mul_left c,
      implies_true, and_self, if_true, hf.2.2.tsum_mul_left c]
    rfl

end QSym.SummationLinearity
