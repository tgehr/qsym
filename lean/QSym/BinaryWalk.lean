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

def Transition (F : Body ι α) (now previous : ι) (mark : ℕ → ℕ → α)
    (m b : ℕ) (p : ℝ) (i : ℕ) : Prop :=
  ∃ k : α → Option (D α),
    (∀ g, (F g).bind (· now) = bindValue (g previous) (some k)) ∧
    ∀ x, Represents (mark (i+1)) (k (mark i x))
      (fun t => (1-p)*t (m*x) + p*t (m*x+b))

def Step (F : Body ι α) (σ : ℕ → ι) (mark : ℕ → ℕ → α)
    (m b : ℕ) (p : ℝ) (i : ℕ) : Prop :=
  Transition F (σ (i+1)) (σ i) mark m b p i

variable {k : ℕ}

/-- Reindex the walk by the number of remaining draws. This works with
any decreasing schedule, including nonunit strides and quotient calls.
Only the number of draws indexes the marker for a failed probability. -/
theorem stabilizeAlong (a : DivideConquer.Descent k) (F : Body ι α) (σ : ℕ → ι)
    (mark : ℕ → ℕ → α) (s m b : ℕ) (p : ℝ) (n : ℕ)
    (start : ∀ i, i < k → ∀ g, (F g).bind (· (σ i)) = some (.dirac (mark 0 s)))
    (step : ∀ i, k ≤ i → Transition F (σ i) (σ (a.next i)) mark m b p (a.height (a.next i))) :
    ∃ d, Represents (mark (a.height n)) (some d) (moments s m b p (a.height n)) ∧
      ∀ j, a.height n < j → Recursion.iterate F j (σ n) = some d := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases stop : n < k
    · rw [a.stop _ stop]
      refine ⟨.dirac (mark 0 s), fun _ _ h => h s, ?_⟩
      rintro (_|j) hj
      · omega
      exact start n stop _
    have hn := Nat.le_of_not_gt stop
    obtain ⟨d, rep, after⟩ := ih _ (a.smaller n hn)
    obtain ⟨k, unfoldAt, points⟩ := step n hn
    rw [a.descend n hn]
    let i := a.height (a.next n)
    have next : Represents (mark (i+1)) (bind d k) (moments s m b p (i+1)) := by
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

theorem fixedAlong (a : DivideConquer.Descent k) (s m b : ℕ) (p : ℝ)
    (n : ℕ) (view : ℕ → ℕ → ℕ) (count : ℕ) (hc : a.height n = count) {F : Body ℕ ℕ}
    {N : ℕ} {w : ℕ → ℝ} {v : ℕ → ℕ}
    (weights : ∀ t, moments s m b p count t = ∑ k ∈ range N, w k * t (v k))
    (start : ∀ i, i < k → ∀ g, (F g).bind (· i) = some (.dirac (view 0 s)))
    (step : ∀ i, k ≤ i → Transition F i (a.next i) view m b p (a.height (a.next i))) :
    Normalized ((Recursion.fixedValue (some F)).bind (fun f => (some n).bind f)) (atoms N w (fun k => view count (v k))) := by
  subst count
  obtain ⟨d, rep, after⟩ := stabilizeAlong a F id view s m b p n start step
  change Normalized (Recursion.settle (fun j => Recursion.iterate F j (id n))) _
  rw [Recursion.settle_eq_some (a.height n+1) after]
  apply normalize
  · intro t
    rw [pair_atoms, rep _ (fun x => t (view (a.height n) x)) (fun _ => rfl), weights]
  · unfold massValue
    rw [rep _ (fun _ => 1) (fun _ => rfl), const_test]

def unitPlan : DivideConquer.Descent 1 where
  next n := n-1
  height n := n
  arg n j := n-j
  smaller := by intros; omega
  stop := by intros; omega
  descend := by intros; omega
  start := by intros; omega
  advance := by intros; omega

theorem stabilize (F : Body ι α) (σ : ℕ → ι) (mark : ℕ → ℕ → α)
    (s m b : ℕ) (p : ℝ) (n : ℕ)
    (start : ∀ g, (F g).bind (· (σ 0)) = some (.dirac (mark 0 s)))
    (step : ∀ i, Step F σ mark m b p i) :
    ∃ d, Represents (mark n) (some d) (moments s m b p n) ∧
      ∀ j, n < j → Recursion.iterate F j (σ n) = some d := by
  refine stabilizeAlong unitPlan F σ mark s m b p n ?_ ?_
  · rintro (_|i) hi
    · exact start
    · omega
  · rintro (_|i) hi
    · omega
    · exact step i

theorem fixedView (s m b : ℕ) (p : ℝ) (n : ℕ) (view : ℕ → ℕ → ℕ) {F : Body ℕ ℕ}
    {N : ℕ} {w : ℕ → ℝ} {v : ℕ → ℕ}
    (weights : ∀ t, moments s m b p n t = ∑ k ∈ range N, w k * t (v k))
    (start : ∀ g, (F g).bind (· 0) = some (.dirac (view 0 s)))
    (step : ∀ i, Step F id view m b p i) :
    Normalized ((Recursion.fixedValue (some F)).bind (fun f => (some n).bind f)) (atoms N w (fun k => view n (v k))) := by
  refine fixedAlong unitPlan s m b p n view n rfl weights ?_ ?_
  · rintro (_|i) hi
    · exact start
    · omega
  · rintro (_|i) hi
    · omega
    · exact step i

theorem fixed (s m b : ℕ) (p : ℝ) (n : ℕ) {F : Body ℕ ℕ}
    {N : ℕ} {w : ℕ → ℝ} {v : ℕ → ℕ}
    (weights : ∀ t, moments s m b p n t = ∑ k ∈ range N, w k * t (v k))
    (start : ∀ g, (F g).bind (· 0) = some (.dirac s))
    (step : ∀ i, Step F id (fun _ x => x) m b p i) :
    Normalized ((Recursion.fixedValue (some F)).bind (fun f => (some n).bind f)) (atoms N w v) :=
  fixedView s m b p n (fun _ x => x) weights start step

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

theorem checkedAlong (a : DivideConquer.Descent k) (s m b : ℕ) (p : ℝ)
    (n : ℕ) (σ : ℕ → ι) (count : ℕ) (hc : a.height n = count) {F : Body ι (D ℕ)}
    {N : ℕ} {w : ℕ → ℝ} {v : ℕ → ℕ}
    (weights : ∀ t, moments s m b p count t = ∑ k ∈ range N, w k * t (v k))
    (start : ∀ i, i < k → ∀ g, (F g).bind (· (σ i)) = some (.dirac (.dirac s)))
    (step : ∀ i, k ≤ i → Transition F (σ i) (σ (a.next i)) (marker p) m b p (a.height (a.next i))) :
    Marked (if n < k ∨ 0 ≤ p ∧ p ≤ 1 then 0 else 1)
      ((Atomic.functionValue (some F)).bind (fun f => (some (σ n)).bind f))
      (if n < k ∨ 0 ≤ p ∧ p ≤ 1 then atoms N w v else zeroValue) := by
  subst count
  obtain ⟨d, rep, after⟩ := stabilizeAlong a F σ (marker p) s m b p n
    (by simpa [marker, valid] using start) step
  change Marked _ ((Recursion.settle (fun j => Recursion.iterate F j (σ n))).orElse
    (fun _ => Atomic.kernelValueAt (fun k y => (F k).bind (· y)) (σ n))) _
  rw [Recursion.settle_eq_some (a.height n+1) after]
  change Marked _ (some d) _
  have zero : a.height n = 0 ↔ n < k := by
    refine ⟨fun hz => ?_, a.stop n⟩
    by_contra! ge
    have := a.descend n ge
    omega
  simpa only [valid, zero] using markLaw (valid p (a.height n)) s m b p (a.height n) d weights rep

theorem checked (s m b : ℕ) (p : ℝ) (n : ℕ) (σ : ℕ → ι) {F : Body ι (D ℕ)}
    {N : ℕ} {w : ℕ → ℝ} {v : ℕ → ℕ}
    (weights : ∀ t, moments s m b p n t = ∑ k ∈ range N, w k * t (v k))
    (start : ∀ g, (F g).bind (· (σ 0)) = some (.dirac (.dirac s)))
    (step : ∀ i, Step F σ (marker p) m b p i) :
    Marked (if valid p n then 0 else 1)
      ((Atomic.functionValue (some F)).bind (fun f => (some (σ n)).bind f))
      (if valid p n then atoms N w v else zeroValue) := by
  suffices h : Marked (if n < 1 ∨ 0 ≤ p ∧ p ≤ 1 then 0 else 1)
      ((Atomic.functionValue (some F)).bind (fun f => (some (σ n)).bind f))
      (if n < 1 ∨ 0 ≤ p ∧ p ≤ 1 then atoms N w v else zeroValue) by
    simpa only [valid, Nat.lt_one_iff] using h
  refine checkedAlong unitPlan s m b p n σ n rfl weights ?_ ?_
  · rintro (_|i) hi
    · exact start
    · omega
  · rintro (_|i) hi
    · omega
    · exact step i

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

#qsym_check_axioms fixedAlong
#qsym_check_axioms checkedAlong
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
  try simp (disch := positivity) only [addLength, mulLength, powLength, divLength]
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

macro "qsym_walk_points " m:term:max b:term:max : tactic =>
  `(tactic| (
    intro x T t h
    have hlo := h ($m*x)
    have hhi := h ($m*x+$b)
    norm_num [walkValue_eq, shift] at hlo hhi
    ring_nf at hlo hhi
    norm_num [walkValue_eq, shift, bindValue, Distribution.bind, Value.add, Value.mul, integrate, addValue,
      scaleValue, one_div] <;> ring_nf <;> simp [hlo, hhi, Value.add, Value.mul] <;> ring_nf
  ))

macro "qsym_checked_points " m:term:max b:term:max p:term:max i:term:max : tactic =>
  `(tactic| (
    intro x T t h
    by_cases hp : 0 ≤ $p ∧ $p ≤ 1
    · simp [marker, valid, hp, hp.1, hp.2] at h
      simp [bindValue, Distribution.bind, marker, valid, hp, hp.1, hp.2, Value.le, Value.and,
        integrate, addValue, scaleValue, Value.mul, Value.add, h, sub_eq_add_neg]
    · simp [marker, valid, hp] at h
      have same (z : ℕ) : t z = t 0 := Option.some.inj ((h z).symm.trans (h 0))
      dsimp only
      rw [same ($m*x), same ($m*x+$b), show (1-$p)*t 0+$p*t 0 = t 0 by ring]
      by_cases hz : $i = 0 <;> by_cases hl : 0 ≤ $p <;>
        simp [bindValue, Distribution.bind, marker, valid, hp, hz, hl, Value.le, Value.and,
          integrate, zeroValue, h 0, show 0 ≤ $p → ¬ $p ≤ 1 from fun a b => hp ⟨a,b⟩]
  ))

macro "qsym_walk_using " s:term:max m:term:max a:term:max b:term:max p:term:max n:term:max weights:term:max : tactic =>
  `(tactic| (
    qsym_walk_eval
    refine fixedView $s $m $b $p $n (walkValue $m $a) $weights
      (by qsym_walk_start <;> rfl) ?_
    qsym_walk_step i
    qsym_walk_points $m $b
  ))

macro "qsym_walk " s:term:max m:term:max b:term:max p:term:max n:term:max weights:term:max : tactic =>
  `(tactic| qsym_walk_using $s $m 0 $b $p $n $weights)

macro "qsym_checked_walk " s:term:max m:term:max b:term:max p:term:max n:term:max weights:term:max : tactic =>
  `(tactic| (
    qsym_walk_eval
    refine checked $s $m $b $p $n
      (fun i => (i,Fin.cases (motive := fun _ : Fin 1 => ℝ) $p (Fin.elim0 : Fin 0 → ℝ)))
      $weights (by qsym_walk_start) ?_
    qsym_walk_step i
    qsym_checked_points $m $b $p i
  ))

/-- A ranked walk checks the stopping predicate, the argument passed to
the recursive call and any subtraction domain guard on the active branch.
The two affine outcomes have the same obligations as a unit countdown. -/
macro "qsym_rank_eval" : tactic => `(tactic| (
  simp [Function1.apply, Function2.apply, Functions.nonzeroN,
    Functions.leN, Functions.ltN, Functions.subN, Functions.divN, Functions.addN, Functions.mulN,
    Value.not, Binding.conditionalValue, Tensor.getValue, Tensor.consValue, Tensor.nilValue,
    Tensor.pairValue, point_bind, Value.nonzero, massValue, integrate, unitPlan, DivideConquer.stridePlan,
    DivideConquer.floorPlan, DivideConquer.shiftPlan, Nat.add_comm]
  all_goals try simp (disch := omega) only [if_pos, if_neg, Option.bind_some, Option.some_bind]
  all_goals try simp [point_bind, integrate]
  all_goals try (intro h; omega)
))

macro "qsym_rank_step " i:ident : tactic => `(tactic| (
  intro $i:ident hi
  refine ⟨_, by
    intro g
    qsym_rank_eval
    all_goals first | rfl | rw [bindValue_assoc], ?_⟩
))

/-- Kernel recursion agrees with ordinary recursion once the iterates
settle to a value of positive mass. No fallback kernel is used. -/
theorem normalizedKernel {F : Body ℕ ℕ} {n : ℕ} {law : Option (D ℕ)}
    (h : Normalized ((Recursion.fixedValue (some F)).bind (fun f => (some n).bind f)) law) :
    Normalized ((Atomic.functionValue (some F)).bind (fun f => (some n).bind f)) law := by
  change Normalized (Recursion.settle (fun j => Recursion.iterate F j n)) _ at h
  change Normalized ((Recursion.settle (fun j => Recursion.iterate F j n)).orElse
    (fun _ => Atomic.kernelValueAt (fun k y => (F k).bind (· y)) n)) _
  cases hval : Recursion.settle (fun j => Recursion.iterate F j n) with
  | none =>
    rw [hval] at h
    obtain ⟨_, _, mass, _⟩ := h
    cases mass
  | some d =>
    rw [hval] at h
    exact h

theorem normalizedPoint {d : Option (D ℕ)} {x : ℕ}
    (h : Normalized d (atoms 1 (fun _ => 1) (fun _ => x))) :
    Normalized d (some (.dirac x)) := by
  obtain ⟨z,hz,mass,e⟩ := h
  refine ⟨z,hz,mass,?_⟩
  intro t
  rw [e t,pair_atoms]
  simp [integrate]

#qsym_check_axioms normalizedKernel
#qsym_check_axioms normalizedPoint

macro "qsym_rank_point " a:term:max n:term:max hc:term:max
    s:term:max m:term:max b:term:max p:term:max count:term:max point:term:max : tactic =>
  `(tactic| (
    qsym_walk_eval
    try apply normalizedKernel
    apply normalizedPoint
    refine fixedAlong $a $s $m $b $p $n (fun _ x => x) $count $hc
      (v := fun _ => _) (by intro t; simp [($point)]) (by intro i hi g; qsym_rank_eval <;> rfl) ?_
    qsym_rank_step i
    intro x T t h
    norm_num [bindValue, Distribution.bind, Value.add, Value.mul, integrate, h, addValue,
      scaleValue, one_div] <;> ring_nf <;> simp
  ))

macro "qsym_rank_walk " a:term:max n:term:max hc:term:max
    s:term:max m:term:max r:term:max b:term:max p:term:max count:term:max weights:term:max : tactic =>
  `(tactic| (
    qsym_walk_eval
    try apply normalizedKernel
    refine fixedAlong $a $s $m $b $p $n (walkValue $m $r) $count $hc $weights
      (by intro i hi g; qsym_rank_eval <;> rfl) ?_
    qsym_rank_step i
    qsym_walk_points $m $b
  ))

macro "qsym_rank_checked " a:term:max n:term:max hc:term:max
    s:term:max m:term:max b:term:max p:term:max count:term:max weights:term:max : tactic =>
  `(tactic| (
    qsym_walk_eval
    refine checkedAlong $a $s $m $b $p $n
      (fun i => (i,Fin.cases (motive := fun _ : Fin 1 => ℝ) $p (Fin.elim0 : Fin 0 → ℝ)))
      $count $hc $weights (by intro i hi g; qsym_rank_eval) ?_
    qsym_rank_step i
    qsym_checked_points $m $b $p (($a).height (($a).next i))
  ))

/-- The two summands of a presentation cannot be swapped by definitional
equality. Retain their order until the test has been integrated. -/
def orderedAdd (flip : Bool) (u v : Option (D α)) :=
  if flip then addValue v u else addValue u v

/-- A tail call performs the random update *before* passing the new state
along. The index and payload can be encoded together in any state space.
Only the rows up to the stop index need to satisfy the transition law. -/
private theorem forwardRep (s m b : ℕ) (p : ℝ) (n : ℕ) (σ : ℕ → ℕ → ι)
    (mark : ℕ → α) (flip : Bool) {F : Body ι α}
    (finish : ∀ g x, (F g).bind (· (σ n x)) = some (.dirac (mark x)))
    (step : ∀ g i x, i < n → (F g).bind (· (σ i x)) = orderedAdd flip
      (scaleValue (some (1-p)) (g (σ (i+1) (m*x))))
      (scaleValue (some p) (g (σ (i+1) (m*x+b))))) :
    ∃ d, ((Atomic.functionValue (some F)).bind (fun f => (some (σ 0 s)).bind f)) = some d ∧
      Represents mark (some d) (moments s m b p n) := by
  have stable (r i x : ℕ) (len : i+r = n) :
      ∃ d : D α, (∀ j, r < j → Recursion.iterate F j (σ i x) = some d) ∧
        Represents mark (some d) (moments x m b p r) := by
    induction r generalizing i x with
    | zero =>
      refine ⟨.dirac (mark x), ?_, fun _ _ ht => ht x⟩
      have : i = n := by omega
      subst i
      rintro (_|j) hj
      · omega
      exact finish _ x
    | succ r ih =>
      obtain ⟨u, hu, tu⟩ := ih (i+1) (m*x) (by omega)
      obtain ⟨v, hv, tv⟩ := ih (i+1) (m*x+b) (by omega)
      let a := Presentation.scale (1-p) u
      let c := Presentation.scale p v
      refine ⟨if flip then .add c a else .add a c, ?_, ?_⟩
      · rintro (_|j) hj
        · omega
        simp only [Recursion.iterate]
        rw [step _ _ _ (by omega), hu j (by omega), hv j (by omega)]
        cases flip <;> rfl
      · intro T t ht
        rw [moments_head]
        have hu : integrate u T = _ := tu T t ht
        have hv : integrate v T = _ := tv T t ht
        cases flip <;> simp [a, c, integrate, hu, hv, Value.add, Value.mul, add_comm]
  obtain ⟨d, after, rep⟩ := stable n 0 s (by simp)
  refine ⟨d, ?_, rep⟩
  change (Recursion.settle (fun j => Recursion.iterate F j (σ 0 s))).orElse
    (fun _ => Atomic.kernelValueAt (fun k y => (F k).bind (· y)) (σ 0 s)) = _
  rw [Recursion.settle_eq_some (n+1) after]
  rfl

theorem forward (s m b : ℕ) (p : ℝ) (n : ℕ) (σ : ℕ → ℕ → ι)
    (view : ℕ → ℕ) (flip : Bool) {F : Body ι ℕ}
    {N : ℕ} {w : ℕ → ℝ} {v : ℕ → ℕ}
    (weights : ∀ t, moments s m b p n t = ∑ k ∈ range N, w k * t (v k))
    (finish : ∀ g x, (F g).bind (· (σ n x)) = some (.dirac (view x)))
    (step : ∀ g i x, i < n → (F g).bind (· (σ i x)) = orderedAdd flip
      (scaleValue (some (1-p)) (g (σ (i+1) (m*x))))
      (scaleValue (some p) (g (σ (i+1) (m*x+b))))) :
    Normalized ((Atomic.functionValue (some F)).bind (fun f => (some (σ 0 s)).bind f))
      (atoms N w (fun k => view (v k))) := by
  obtain ⟨d, eq, rep⟩ := forwardRep s m b p n σ view flip finish step
  rw [eq]
  apply normalize
  · intro t
    rw [pair_atoms, rep _ (fun x => t (view x)) (fun _ => rfl), weights]
  · unfold massValue
    rw [rep _ (fun _ => 1) (fun _ => rfl), const_test]

/-- If a transition fails its probability check, the nonempty walk fails
at its first step. With no steps the seed is returned unconditionally. -/
theorem checkedForward (s m b : ℕ) (p : ℝ) (n : ℕ) (σ : ℕ → ℕ → ι)
    (view : ℕ → ℕ) (flip : Bool) {F : Body ι (D ℕ)}
    {N : ℕ} {w : ℕ → ℝ} {v : ℕ → ℕ}
    (weights : ∀ t, moments s m b p n t = ∑ k ∈ range N, w k * t (v k))
    (finish : ∀ g x, (F g).bind (· (σ n x)) = some (.dirac (.dirac (view x))))
    (step : ∀ g i x, i < n → (F g).bind (· (σ i x)) =
      if 0 ≤ p ∧ p ≤ 1 then orderedAdd flip
        (scaleValue (some (1-p)) (g (σ (i+1) (m*x))))
        (scaleValue (some p) (g (σ (i+1) (m*x+b))))
      else some (.dirac .zero)) :
    Marked (if valid p n then 0 else 1)
      ((Atomic.functionValue (some F)).bind (fun f => (some (σ 0 s)).bind f))
      (if valid p n then atoms N w (fun k => view (v k)) else zeroValue) := by
  by_cases h : valid p n
  · obtain ⟨d, eq, rep⟩ := forwardRep s m b p n σ (fun x => marker p n (view x)) flip (F := F)
      (by simpa [marker, h] using finish)
      (by
        intro g i x hi
        rw [step g i x hi, if_pos (h.resolve_left (by omega))])
    rw [eq]
    exact markLawView (valid p n) s m b p n d view weights rep
  · have bad : ¬(0 ≤ p ∧ p ≤ 1) := fun hp => h (.inr hp)
    have pos : 0 < n := Nat.pos_of_ne_zero (fun hz => h (.inl hz))
    have after (j : ℕ) (hj : 1 ≤ j) : Recursion.iterate F j (σ 0 s) = some (.dirac .zero) := by
      cases j with
      | zero => omega
      | succ j =>
        simp only [Recursion.iterate]
        rw [step _ _ _ pos, if_neg bad]
    change Marked _ ((Recursion.settle (fun j => Recursion.iterate F j (σ 0 s))).orElse
      (fun _ => Atomic.kernelValueAt (fun k y => (F k).bind (· y)) (σ 0 s))) _
    rw [Recursion.settle_eq_some 1 after]
    refine markLawView (valid p n) s m b p n (.dirac .zero) view weights ?_
    intro T t ht
    have same : t = fun _ => t 0 := by
      funext x
      apply Option.some.inj
      rw [← ht x, ← ht 0]
      simp [marker,h]
    rw [same, const_test]
    simpa [marker,h,integrate] using ht 0

#qsym_check_axioms forward
#qsym_check_axioms checkedForward

end QSym.Distribution.BinaryWalk
