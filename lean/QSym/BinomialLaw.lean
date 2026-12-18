import QSym.ChooseSupport
import QSym.ZeroDensity
import QSym.DegenerateWalk

/-! Identify finite, checked kernels with binary walks by comparing their
actions on tests. All row equations are local to the enumerated range.
In particular, subtraction in a row weight need not be total outside it. -/
noncomputable section
namespace QSym.Distribution.BinaryWalk
open Finset

theorem markRange (ok : Prop) [Decidable ok] (s m b : ℕ) (p : ℝ) (n : ℕ)
    {N : ℕ} {w : ℕ → ℝ} {v : ℕ → ℕ}
    (weights : ∀ t, moments s m b p n t = ∑ i ∈ range N, w i * t (v i))
    (k : ℕ → Option (D (D ℕ)))
    (hk : ∀ i, i < N → k i = some (.scale (w i) (.dirac (.dirac (v i))))) :
    Marked (if ok then 0 else 1)
      (if ok then rangeValue (some N) (some k) else some (.dirac .zero))
      (if ok then atoms N w v else zeroValue) := by
  generalize hd : (if ok then rangeValue (some N) (some k)
    else some (.dirac .zero)) = d
  have rep : Represents (fun x => if ok then .dirac x else .zero) d (moments s m b p n) := by
    intro T t h
    rw [← hd]
    by_cases ho : ok
    · simp only [ho, if_true] at h ⊢
      change (rangeRows k N).bind _ = _
      rw [pair_range, weights]
      have rows := Summation.finite_congr (range N)
        (f := fun i => (k i).bind (integrate · T))
        (g := fun i => some (w i * t (v i))) (by
          intro i hi
          simp [hk i (mem_range.mp hi), integrate, h, Value.mul])
      rw [rows]
      simp [Summation.finite]
    · simp only [ho, if_false] at h ⊢
      have ht : t = fun _ => t 0 := funext fun i => Option.some.inj ((h i).symm.trans (h 0))
      rw [ht, const_test]
      exact h 0
  cases d with
  | none => exact absurd (rep (fun _ => some 1) (fun _ => 1) (fun _ => rfl)) (by simp)
  | some d => exact markLaw ok s m b p n d weights rep

/-- A finite observation may collapse to a point even when its underlying
presentation includes other atoms with weight zero. -/
theorem markedPoint {s m b : ℕ} {p : ℝ} {n N x : ℕ} {w : ℕ → ℝ} {v : ℕ → ℕ}
    {d : Option (D (D ℕ))}
    (weights : ∀ t, moments s m b p n t = ∑ i ∈ range N, w i * t (v i))
    (point : ∀ t, moments s m b p n t = t x)
    (h : Marked 0 d (atoms N w v)) : Marked 0 d (some (.dirac x)) := by
  have eq : TotalEq (atoms N w v) (some (.dirac x)) := by
    intro t
    rw [pair_atoms, ← weights, point]
    rfl
  exact ⟨Automaton.report eq h.1, fun t => (h.2.1 t).trans (eq t), h.2.2⟩

macro "qsym_binomial_range " ok:term:max p:term:max n:term:max weights:term:max : tactic =>
  `(tactic| (
    qsym_walk_eval
    try simp only [Binding.conditionalValue, and_decisions, Value.le, Function2.apply,
      Functions.addN, Option.bind_eq_bind, Option.some_bind, pure, decide_eq_true_eq,
      if_true, Option.map_some, zeroValue, Int.cast_zero, Int.cast_one]
    refine markRange $ok 0 1 1 $p $n $weights _ ?_
    intro i hi
    have h : i ≤ $n := Nat.le_of_lt_succ hi
    norm_num [Function2.apply, Function1.apply, Functions.powRN, Functions.subN, h,
      Functions.castNZ, Functions.castZQ, Functions.castQR, Value.mul,
      Binding.chooseValue, scaleValue, diracValue, sub_eq_add_neg]
    try rw [mul_assoc, ← pow_add, Nat.add_sub_of_le h]
  ))

#qsym_check_axioms markRange
#qsym_check_axioms markedPoint
end QSym.Distribution.BinaryWalk
