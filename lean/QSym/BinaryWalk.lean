import QSym.WalkWeights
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
namespace QSym.Distribution.BinaryWalk
open Finset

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

variable {α ι : Type}
abbrev Body (ι α : Type) := (ι → Option (D α)) → Option (ι → Option (D α))

def Represents (mark : ℕ → α) (d : Option (D α)) (L : (ℕ → ℝ) → ℝ) : Prop :=
  ∀ (T : α → Option ℝ) (t : ℕ → ℝ), (∀ x, T (mark x) = some (t x)) →
    d.bind (fun a => integrate a T) = some (L t)

def Step (F : Body ι α) (σ : ℕ → ι) (mark : ℕ → ℕ → α)
    (m b : ℕ) (p : ℝ) (i : ℕ) : Prop :=
  ∃ k : α → Option (D α),
    (∀ g, (F g).bind (· (σ (i+1))) = bindValue (g (σ i)) (some k)) ∧
    ∀ x, Represents (mark (i+1)) (k (mark i x))
      (fun t => (1-p)*t (m*x) + p*t (m*x+b))

theorem stabilize (F : Body ι α) (σ : ℕ → ι) (mark : ℕ → ℕ → α)
    (s m b : ℕ) (p : ℝ) (n : ℕ)
    (start : ∀ g, (F g).bind (· (σ 0)) = some (.dirac (mark 0 s)))
    (step : ∀ i, Step F σ mark m b p i) :
    ∃ d, Represents (mark n) (some d) (moments s m b p n) ∧
      ∀ j, n < j → Recursion.iterate F j (σ n) = some d := by
  induction n with
  | zero =>
    refine ⟨.dirac (mark 0 s), fun _ _ h => h s, ?_⟩
    rintro (_|j) hj
    · omega
    exact start _
  | succ n ih =>
    obtain ⟨d, rep, after⟩ := ih
    obtain ⟨k, unfoldAt, points⟩ := step n
    have next : Represents (mark (n+1)) (bind d k) (moments s m b p (n+1)) := by
      intro T t ht
      rw [integrate_bind, moments]
      exact rep _ _ (fun x => points x T t ht)
    cases e : bind d k with
    | none =>
      have h := next (fun _ => some 0) (fun _ => 0) (fun _ => rfl)
      rw [e] at h
      contradiction
    | some y =>
      rw [e] at next
      refine ⟨y, next, ?_⟩
      rintro (_|j) hj
      · omega
      simp only [Recursion.iterate]
      rw [unfoldAt, after j (by omega)]
      exact e

theorem normalize {d a : Option (D α)} (h : TotalEq d a)
    (one : massValue d = some 1) : Normalized d a := by
  refine ⟨1, one_pos, one, ?_⟩
  intro t
  rw [integrate_scaleValue, inv_one, h t]
  cases a.bind (fun d => integrate d (fun x => some (t x))) <;> simp [Value.mul]

theorem fixed (s m b : ℕ) (p : ℝ) (n : ℕ) {F : Body ℕ ℕ}
    {N : ℕ} {w : ℕ → ℝ} {v : ℕ → ℕ}
    (weights : ∀ t, moments s m b p n t = ∑ k ∈ range N, w k * t (v k))
    (start : ∀ g, (F g).bind (· 0) = some (.dirac s))
    (step : ∀ i, Step F id (fun _ x => x) m b p i) :
    Normalized ((Recursion.fixedValue (some F)).bind (fun f => (some n).bind f)) (atoms N w v) := by
  obtain ⟨d, rep, after⟩ := stabilize F id (fun _ x => x) s m b p n start step
  change Normalized (Recursion.settle (fun j => Recursion.iterate F j (id n))) _
  rw [Recursion.settle_eq_some (n+1) after]
  apply normalize
  · intro t
    rw [pair_atoms, ← weights]
    exact rep _ t (fun _ => rfl)
  · unfold massValue
    rw [rep _ (fun _ => 1) (fun _ => rfl), const_test]

def valid (p : ℝ) (n : ℕ) := n = 0 ∨ (0 ≤ p ∧ p ≤ 1)
instance (p : ℝ) (n : ℕ) : Decidable (valid p n) := by unfold valid; infer_instance
def marker (p : ℝ) (n x : ℕ) : D ℕ := if valid p n then .dirac x else .zero

/-- The marked and projected observations share one error probability.
The projection has a partial inner test, so it needs a separate argument. -/
def Marked (e : ℝ) (a : Option (D (D ℕ))) (success : Option (D ℕ)) :=
  Normalized a (withFailure success e) ∧ TotalEq (bindValue a (some some)) success ∧
    FailureShare a (bindValue a (some some)) e

theorem checked (s m b : ℕ) (p : ℝ) (n : ℕ) (σ : ℕ → ι) {F : Body ι (D ℕ)}
    {N : ℕ} {w : ℕ → ℝ} {v : ℕ → ℕ}
    (weights : ∀ t, moments s m b p n t = ∑ k ∈ range N, w k * t (v k))
    (start : ∀ g, (F g).bind (· (σ 0)) = some (.dirac (.dirac s)))
    (step : ∀ i, Step F σ (marker p) m b p i) :
    Marked (if valid p n then 0 else 1)
      ((Atomic.functionValue (some F)).bind (fun f => (some (σ n)).bind f))
      (if valid p n then atoms N w v else zeroValue) := by
  obtain ⟨d, rep, after⟩ := stabilize F σ (marker p) s m b p n
    (by simpa [marker, valid] using start) step
  change Marked _ ((Recursion.settle (fun j => Recursion.iterate F j (σ n))).orElse
    (fun _ => Atomic.kernelValueAt (fun k y => (F k).bind (· y)) (σ n))) _
  rw [Recursion.settle_eq_some (n+1) after]
  change Marked _ (some d) _
  have total : massValue (some d) = some 1 := by
    unfold massValue
    rw [rep _ (fun _ => 1) (fun _ => rfl), const_test]
  have project : TotalEq (bindValue (some d) (some some))
      (if valid p n then atoms N w v else zeroValue) := by
    intro t
    change (bind d some).bind _ = _
    rw [integrate_bind]
    by_cases hv : valid p n
    · rw [if_pos hv, pair_atoms, ← weights]
      exact rep _ t (by intro x; simp [marker, hv, integrate])
    · rw [if_neg hv]
      have h := rep (fun a => integrate a (fun x => some (t x))) (fun _ => 0)
        (by intro x; simp [marker, hv, integrate])
      rw [const_test] at h
      exact h
  refine ⟨normalize ?_ total, project, ?_⟩
  · intro T
    rw [rep _ (fun x => T (marker p n x)) (fun _ => rfl)]
    by_cases hv : valid p n
    · simp only [hv, if_true, marker, withFailure, integrate_addValue, integrate_scaleValue]
      have h (a : Option (D ℕ)) :
          (bindValue a (some fun x => some (.dirac (.dirac x)))).bind
            (fun d => integrate d (fun x => some (T x))) =
          a.bind (fun d => integrate d (fun x => some (T (.dirac x)))) := by
        cases a with
        | none => rfl
        | some d => exact integrate_bind d _ _
      rw [h, pair_atoms, weights]
      simp [Value.add, Value.mul, integrate]
    · simp [hv, marker, const_test, withFailure, zeroValue, bindValue, bind, addValue,
        integrate, Value.add, Value.mul]
  · unfold FailureShare
    rw [project.mass]
    split_ifs
    · refine ⟨1, 1, total, ?_, by norm_num, le_rfl, by norm_num⟩
      unfold massValue
      rw [pair_atoms, ← weights (fun _ => 1), const_test]
    · exact ⟨1, 0, total, rfl, by norm_num, by norm_num, by norm_num⟩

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

#qsym_check_axioms fixed
#qsym_check_axioms checked
#qsym_check_axioms projectedMean


open scoped QSym.Readable
theorem point_bind {α β : Type} (x : α) (k : α → Option (D β)) :
    bindValue (some (.dirac x)) (some k) = k x := rfl

macro "qsym_walk_start" : tactic => `(tactic| (
  intro g
  simp [Function1.apply, Functions.nonzeroN, Value.not, Binding.conditionalValue]
))

macro "qsym_walk_eval" : tactic => `(tactic| (
  simp only [Readable.vector, eval_addN, eval_mulN, Binding.Expr.evalDirect_eq, Binding.Expr.eval,
    Binding.Env.cons, Expr.eval]
  try qsym_uniform_eval
))

macro "qsym_walk_step " i:ident : tactic => `(tactic| (
  intro $i:ident
  refine ⟨_, by
    intro g
    simp [Function1.apply, Functions.nonzeroN, Value.not, Binding.conditionalValue,
      Functions.subN, Functions.addN, Functions.mulN, Function2.apply, Tensor.getValue,
      Tensor.consValue, Tensor.nilValue, Tensor.pairValue, point_bind, Value.nonzero, massValue, integrate]
    all_goals first | rfl | rw [bindValue_assoc], ?_⟩
))

macro "qsym_walk " s:term:max m:term:max b:term:max p:term:max n:term:max weights:term:max : tactic =>
  `(tactic| (
    qsym_walk_eval
    refine fixed $s $m $b $p $n $weights (by qsym_walk_start) ?_
    qsym_walk_step i
    intro x T t h
    norm_num [bindValue, Distribution.bind, Value.add, Value.mul, integrate, h, addValue,
      scaleValue, one_div] <;> ring_nf <;> simp
  ))

macro "qsym_checked_walk " s:term:max m:term:max b:term:max p:term:max n:term:max weights:term:max : tactic =>
  `(tactic| (
    qsym_walk_eval
    refine checked $s $m $b $p $n
      (fun i => (i,Fin.cases (motive := fun _ : Fin 1 => ℝ) $p (Fin.elim0 : Fin 0 → ℝ)))
      $weights (by qsym_walk_start) ?_
    qsym_walk_step i
    intro x T t h
    by_cases hp : 0 ≤ $p ∧ $p ≤ 1
    · simp [marker, valid, hp, hp.1, hp.2] at h
      simp [bindValue, Distribution.bind, marker, valid, hp, hp.1, hp.2, Value.le, Value.and,
        integrate, addValue, scaleValue, Value.mul, Value.add, h, sub_eq_add_neg]
    · simp [marker, valid, hp] at h
      have same (z : ℕ) : t z = t 0 := Option.some.inj ((h z).symm.trans (h 0))
      dsimp only
      rw [same ($m*x), same ($m*x+$b), show (1-$p)*t 0+$p*t 0 = t 0 by ring]
      by_cases hz : i = 0 <;> by_cases hl : 0 ≤ $p <;>
        simp [bindValue, Distribution.bind, marker, valid, hp, hz, hl, Value.le, Value.and,
          integrate, zeroValue, h 0, show 0 ≤ $p → ¬ $p ≤ 1 from fun a b => hp ⟨a,b⟩]
  ))
end QSym.Distribution.BinaryWalk
