import QSym.WalkWeights
import QSym.DivideConquer
import QSym.DistributionRange
import QSym.DistributionAtomicKernel
import QSym.RecursionPick
import QSym.UniformLaw
import QSym.IntegralEval
import QSym.Statistics

/-! Finite binary walks. The step kernel is checked on reachable markers only.
We prove stabilization of the actual operational presentation before using
a finite sum as a terminal observation. In particular, a failed flip cannot
erase an earlier failure or affect the zero-step program. -/
noncomputable section
namespace QSym.Distribution.IndependentProduct

/-- Expose total arithmetic when both arguments are available. This also
evaluates lengths in loop bounds and row lookups before checking a scan. -/
theorem addLength (i j : ℕ) : Functions.addN.apply (some i) (some j) = some (i+j) := by
  simp [Function2.apply, Functions.addN]

theorem mulLength (i j : ℕ) : Functions.mulN.apply (some i) (some j) = some (i*j) := by
  simp [Function2.apply, Functions.mulN]

theorem powLength (i j : ℕ) : Functions.powNN.apply (some i) (some j) = some (i^j) := by
  simp [Function2.apply, Functions.powNN]

theorem divLength (i j : ℕ) (h : j ≠ 0) :
    Functions.divN.apply (some i) (some j) = some (i / j) := by
  simp [Function2.apply, Functions.divN, h]
  rfl

#qsym_check_axioms divLength
#qsym_check_axioms addLength
#qsym_check_axioms mulLength
#qsym_check_axioms powLength

end QSym.Distribution.IndependentProduct

namespace QSym.Distribution.BinaryWalk
open IndependentProduct
open Finset

/-- Contribution of a fixed offset in each step x ↦ m*x + a + b*bit. -/
def shift (m a : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => m * shift m a i + a

theorem shift_eq (m a i : ℕ) :
    shift m a i = a * (∑ j ∈ Finset.range i, m ^ j) := by
  induction i with
  | zero => simp [shift]
  | succ i ih =>
    rw [shift, ih, Finset.sum_range_succ']
    simp only [pow_succ', pow_zero, ← Finset.mul_sum]
    ring

theorem shift_zero (m i : ℕ) : shift m 0 i = 0 := by simp [shift_eq]

#qsym_check_axioms shift_eq

/-- The current register includes the deterministic drift. The abstract
walk can therefore use the zero-offset recurrence at every prefix. -/
def walkValue (m a n x : ℕ) : ℕ := if a = 0 then x else shift m a n + x

theorem walkValue_eq (m a n x : ℕ) : walkValue m a n x = shift m a n + x := by
  by_cases h : a=0 <;> simp [walkValue, h, shift_zero]

def walkState (m a i x : ℕ) : ℤ × (Fin 1 → ℕ) := (i, Fin.cases (walkValue m a i x) Fin.elim0)

def atoms (N : ℕ) (w : ℕ → ℝ) (v : ℕ → ℕ) :=
  rangeRows (fun i => some (.scale (w i) (.dirac (v i)))) N

theorem pair_atoms (N : ℕ) (w : ℕ → ℝ) (v : ℕ → ℕ) (t : ℕ → ℝ) :
    (atoms N w v).bind (fun d => integrate d (fun x => some (t x))) =
      some (∑ k ∈ range N, w k * t (v k)) := by
  unfold atoms
  rw [pair_range]
  simp [Summation.finite, integrate, Value.mul]

theorem const_test (s m b : ℕ) (p : ℝ) (n : ℕ) (c : ℝ) :
    moments s m b p n (fun _ => c) = c := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [moments, show (1-p)*c+p*c = c by ring, ih]

/-- Peel the first transition of a walk. The defining equation for
`moments` peels the last one, as in a recursive call followed by a draw. -/
theorem moments_head (s m b : ℕ) (p : ℝ) (n : ℕ) (t : ℕ → ℝ) :
    moments s m b p (n+1) t =
      (1-p)*moments (m*s) m b p n t + p*moments (m*s+b) m b p n t := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih => rw [moments, ih]; rfl

variable {α ι : Type}
abbrev Body (ι α : Type) := (ι → Option (D α)) → Option (ι → Option (D α))

def Represents (mark : ℕ → α) (d : Option (D α)) (L : (ℕ → ℝ) → ℝ) : Prop :=
  ∀ (T : α → Option ℝ) (t : ℕ → ℝ), (∀ x, T (mark x) = some (t x)) →
    d.bind (fun a => integrate a T) = some (L t)

theorem normalize {d a : Option (D α)} (h : TotalEq d a)
    (one : massValue d = some 1) : Normalized d a := by
  refine ⟨1, one_pos, one, ?_⟩
  intro t
  rw [integrate_scaleValue, inv_one, h t]
  cases a.bind (fun d => integrate d (fun x => some (t x))) <;> simp [Value.mul]

def valid (p : ℝ) (n : ℕ) := n = 0 ∨ (0 ≤ p ∧ p ≤ 1)
instance (p : ℝ) (n : ℕ) : Decidable (valid p n) := by unfold valid; infer_instance
def marker (p : ℝ) (n x : ℕ) : D ℕ := if valid p n then .dirac x else .zero

/-- The marked and projected observations share one error probability.
The projection has a partial inner test, so it needs a separate argument. -/
def Marked {α : Type} (e : ℝ) (a : Option (D (D α))) (success : Option (D α)) :=
  Normalized a (withFailure success e) ∧ TotalEq (bindValue a (some some)) success ∧
    FailureShare a (bindValue a (some some)) e

/-- Mark a normalized binary walk with a single precondition. A walk checking
each flip uses `valid p n`; a checked kernel may also reject at length zero. -/
theorem markLawView (ok : Prop) [Decidable ok] (s m b : ℕ) (p : ℝ) (n : ℕ) (d : D (D ℕ)) (view : ℕ → ℕ)
    {N : ℕ} {w : ℕ → ℝ} {v : ℕ → ℕ}
    (weights : ∀ t, moments s m b p n t = ∑ k ∈ range N, w k * t (v k))
    (rep : Represents (fun x => if ok then .dirac (view x) else .zero) (some d) (moments s m b p n)) :
    Marked (if ok then 0 else 1) (some d)
      (if ok then atoms N w (fun k => view (v k)) else zeroValue) := by
  have total : massValue (some d) = some 1 := by
    unfold massValue
    rw [rep _ (fun _ => 1) (fun _ => rfl), const_test]
  have project : TotalEq (bindValue (some d) (some some))
      (if ok then atoms N w (fun k => view (v k)) else zeroValue) := by
    intro t
    change (bind d some).bind _ = _
    rw [integrate_bind]
    by_cases hv : ok
    · rw [if_pos hv, pair_atoms, ← weights (fun x => t (view x))]
      exact rep _ (fun x => t (view x)) (by intro x; simp [hv, integrate])
    · rw [if_neg hv]
      have h := rep (fun a => integrate a (fun x => some (t x))) (fun _ => 0)
        (by intro x; simp [hv, integrate])
      rw [const_test] at h
      exact h
  refine ⟨normalize ?_ total, project, ?_⟩
  · intro T
    rw [rep _ (fun x => T (if ok then .dirac (view x) else .zero)) (fun _ => rfl)]
    by_cases hv : ok
    · simp only [hv, if_true, withFailure, integrate_addValue, integrate_scaleValue]
      have h (a : Option (D ℕ)) :
          (bindValue a (some fun x => some (.dirac (.dirac x)))).bind
            (fun d => integrate d (fun x => some (T x))) =
          a.bind (fun d => integrate d (fun x => some (T (.dirac x)))) := by
        cases a with
        | none => rfl
        | some d => exact integrate_bind d _ _
      rw [h, pair_atoms, weights]
      simp [Value.add, Value.mul, integrate]
    · simp [hv, const_test, withFailure, zeroValue, bindValue, bind, addValue,
        integrate, Value.add, Value.mul]
  · unfold FailureShare
    rw [project.mass]
    split_ifs
    · refine ⟨1, 1, total, ?_, by norm_num, le_rfl, by norm_num⟩
      unfold massValue
      rw [pair_atoms, ← weights (fun _ => 1), const_test]
    · exact ⟨1, 0, total, rfl, by norm_num, by norm_num, by norm_num⟩

theorem markLaw (ok : Prop) [Decidable ok] (s m b : ℕ) (p : ℝ) (n : ℕ) (d : D (D ℕ))
    {N : ℕ} {w : ℕ → ℝ} {v : ℕ → ℕ}
    (weights : ∀ t, moments s m b p n t = ∑ k ∈ range N, w k * t (v k))
    (rep : Represents (fun x => if ok then .dirac x else .zero) (some d) (moments s m b p n)) :
    Marked (if ok then 0 else 1) (some d)
      (if ok then atoms N w v else zeroValue) :=
  markLawView ok s m b p n d id weights rep

theorem projectedMean {a : Option (D (D ℕ))} {e : ℝ} {law : Option (D ℕ)} {v : ℝ}
    (h : Marked e a law) (he : e = 0)
    (hm : (law.bind fun d => integrate d (fun x => some (x:ℝ))) = some v) :
    ConditionalMean (bindValue a (some some)) (fun x => (x:ℝ)) v := by
  have unit := h.1.mass_one
  unfold withFailure at unit
  rw [mass_addValue, mass_bind_test, mass_weight_test, he] at unit
  have inj : massValue law = some 1 := by
    simpa [massValue, integrate, Value.mul, Value.add_zero_right] using unit
  exact ⟨1, one_pos, h.2.1.mass.trans inj, by rw [one_mul]; exact (h.2.1 _).trans hm⟩

#qsym_check_axioms projectedMean

open scoped QSym.Readable
theorem point_bind {α β : Type} (x : α) (k : α → Option (D β)) :
    bindValue (some (.dirac x)) (some k) = k x := rfl

macro "qsym_walk_eval" : tactic => `(tactic| (
  simp only [Readable.vector, eval_addN, eval_mulN, Binding.Expr.evalDirect_eq, Binding.Expr.eval,
    Binding.Env.cons, Expr.eval]
  try qsym_uniform_eval
  try simp (disch := positivity) only [addLength, mulLength, powLength, divLength]
))

end QSym.Distribution.BinaryWalk
