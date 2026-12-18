import QSym.CountingConvolution
import QSym.BinaryWalk

/-! A checked countable law. The precondition is evaluated once, even for
    degenerate parameters. Its failure is a returned empty measure. -/
noncomputable section
namespace QSym.Distribution
open Atomic

/-- Preserve the conditional success law, the probability of failure
    and the normalization for any unit-mass series of marked atoms. -/
theorem markedSeries {α : Type} (ok : Prop) [Decidable ok] (w : ℕ → ℝ) (x : ℕ → α)
    (unit : HasSum w 1) :
    BinaryWalk.Marked (if ok then 0 else 1)
      (if ok then seriesD (fun i => w i •ᵐ δᵐ (δᵐ (x i))) else some (.dirac .zero))
      (if ok then seriesD (fun i => w i •ᵐ δᵐ (x i)) else zeroValue) := by
  by_cases h : ok
  · simp only [h, if_true]
    have total {β : Type} (y : ℕ → β) :
        massValue (seriesD fun i => w i •ᵐ δᵐ (y i)) = some 1 := by
      rw [seriesD, mass_sumNatValue]
      refine Summation.of_hasSum _ _ _ _ ?_ unit.summable.norm unit
      intro i
      change some (w i * 1) = _
      rw [mul_one]
    have projected :
        bindValue (seriesD fun i => w i •ᵐ δᵐ (δᵐ (x i))) (some some) =
          seriesD (fun i => w i •ᵐ δᵐ (x i)) := by
      unfold seriesD
      rw [bind_sumNatValue _ _ (fun _ => some some) (fun _ => rfl)]
      rfl
    refine ⟨BinaryWalk.normalize (series_marks w x) (total _), ?_, ?_⟩
    · rw [projected]
      exact fun _ => rfl
    · rw [projected]
      exact ⟨1, 1, total _, total _, zero_le_one, le_rfl, by norm_num⟩
  · simp only [h, if_false]
    refine ⟨BinaryWalk.normalize ?_ rfl, fun _ => rfl, 1, 0, rfl, rfl,
      le_rfl, zero_le_one, by norm_num⟩
    intro T
    simp [withFailure, zeroValue, bindValue, bind, addValue, integrate, Value.add, Value.mul]

theorem checkedFactorial (q : ℝ) (x : ℕ → ℕ) {d bad : Option (D (D ℕ))}
    (src : d = factorialSeries (Real.exp (-q)) q (fun i => δᵐ (x i)))
    (failure : bad = some (.dirac .zero)) :
    BinaryWalk.Marked (if 0 ≤ q then 0 else 1)
      (if 0 ≤ q then d else bad)
      (if 0 ≤ q then factorialSeries (Real.exp (-q)) q x else zeroValue) := by
  rw [src, failure]
  exact markedSeries _ (fun i => Real.exp (-q)*q^i / (i.factorial : ℝ)) x
    (by simpa using factorial_linear q 1 0)

theorem factorialFirst (q : ℝ) (a s : ℕ) (x : ℕ → ℕ) (hx : ∀ i, x i = a+s*i) :
    probe (factorialSeries (Real.exp (-q)) q x) (fun n => some (n : ℝ)) =
      some ((a:ℝ)+s*q) := by
  refine (Counting.singleton x (factorial_linear q)).affine _ a s ?_
  intro i
  rw [hx]
  simp only [Nat.cast_add, Nat.cast_mul]

theorem eval_checked_series {Γ α} (ξ : Env) (ρ : Binding.Env Γ) (slot : ℕ)
    (x y : Binding.Expr Γ α) :
    (Readable.choose (Readable.scalar (.leR (.real 0) (.varR slot))) x y).eval ξ ρ =
      if 0 ≤ ξ.real slot then x.eval ξ ρ else y.eval ξ ρ := by
  simp [Readable.choose, Readable.scalar, Binding.Expr.eval, Binding.conditionalValue, Expr.eval, Value.le]

macro "qsym_checked_factorial " q:term:arg x:term:arg : tactic => `(tactic| (
  simp only [Binding.Expr.evalDirect_eq, eval_checked_series]
  refine checkedFactorial $q $x ?_ rfl
  try simp only [Expr.productR, Region.fold, Positive.repeat, id]
  qsym_series_rows
))

#qsym_check_axioms checkedFactorial
#qsym_check_axioms factorialFirst
end QSym.Distribution
