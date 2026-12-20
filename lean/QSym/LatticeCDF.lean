import QSym.CountingConvolution
import QSym.GeometricImage

/-! Cumulative probabilities on arithmetic progressions. Only the initial
value and first difference of a candidate prefix are trusted after checking.
The proof applies independently of how the coefficients were obtained. -/
noncomputable section
namespace QSym.Distribution
open Atomic

namespace Counting

def lowerRay (a k : ℝ) (partialSum : ℕ → ℝ) (t : ℝ) : ℝ :=
  if t < a then 0 else partialSum (⌊(t-a)/k⌋₊ + 1)

theorem Law.lower {d : Option (D α)} {x w m} (h : Law d x w m)
    (a k : ℝ) (partialSum : ℕ → ℝ) (t : ℝ) (hk : 0 < k)
    (initial : partialSum 0 = 0) (step : ∀ n, partialSum (n+1) - partialSum n = w n)
    (f : α → Option ℝ) (row : ∀ i : ℕ, f (x i) = some (if a+k*i ≤ t then 1 else 0)) :
    probe d f = some (lowerRay a k partialSum t) := by
  rw [h.testOn f _ row ⟨1, fun i => by split <;> norm_num⟩]
  apply congrArg some
  unfold lowerRay
  split
  next ht =>
    have miss (i : ℕ) : ¬ a+k*i ≤ t :=
      not_le.mpr (ht.trans_le (le_add_of_nonneg_right (by positivity)))
    simp [miss]
  next ht =>
    have nonneg : 0 ≤ (t-a)/k := div_nonneg (sub_nonneg.mpr (le_of_not_gt ht)) hk.le
    have inside (i : ℕ) : a+k*i ≤ t ↔ i ∈ Finset.range (⌊(t-a)/k⌋₊ + 1) := by
      rw [Finset.mem_range, Nat.lt_succ_iff, Nat.le_floor_iff nonneg, le_div_iff₀ hk]
      rw [mul_comm (i:ℝ)]
      constructor <;> intro h <;> linarith
    have prefix_sum (n : ℕ) : ∑ i ∈ Finset.range n, w i = partialSum n := by
      induction n with
      | zero => simp [initial]
      | succ n ih =>
        rw [Finset.sum_range_succ, ih, ← step n]
        ring
    rw [tsum_eq_sum (s := Finset.range (⌊(t-a)/k⌋₊ + 1)) (fun i hi => by
      simp [inside, hi]), ← prefix_sum]
    exact Finset.sum_congr rfl (fun i hi => by simp [inside, hi])

theorem natural_lower {d : Option (D ℕ)} (a k : ℕ) (w : ℕ → ℝ) (m : ℝ)
    (partialSum : ℕ → ℝ) (t : ℝ) (hk : 0 < (k:ℝ))
    (initial : partialSum 0 = 0) (step : ∀ n, partialSum (n+1) - partialSum n = w n)
    (h : Law d (fun i => a+k*i) w m) :
    RawIntegral d (fun i => if (i:ℝ) ≤ t then 1 else 0) (lowerRay a k partialSum t) :=
  h.lower a k partialSum t hk initial step _ (fun i => by simp)

theorem marked_lower {d : Option (D (D ℕ))} (a k : ℕ) (w : ℕ → ℝ) (m : ℝ)
    (partialSum : ℕ → ℝ) (t : ℝ) (hk : 0 < (k:ℝ))
    (initial : partialSum 0 = 0) (step : ∀ n, partialSum (n+1) - partialSum n = w n)
    (h : Law d (fun i => δᵐ (a+k*i)) w m) :
    RawIntegral (bindValue d (some some)) (fun i => if (i:ℝ) ≤ t then 1 else 0)
      (lowerRay a k partialSum t) := by
  have project (f : ℕ → Option ℝ) :
      probe (bindValue d (some some)) f = probe d (fun x => integrate x f) := by
    cases d with
    | none => rfl
    | some d => exact integrate_bind d some f
  refine (project (fun i => some (if (i:ℝ) ≤ t then 1 else 0))).trans ?_
  exact h.lower a k partialSum t hk initial step _ (fun i => by simp [integrate])

macro "qsym_count_ray " a:term:arg k:term:arg w:term:arg m:term:arg
    c:term:arg t:term:arg : tactic => `(tactic| (
  first
  | refine marked_lower $a $k $w $m $c $t (by norm_num) (by norm_num) ?_ ?_
  | refine natural_lower $a $k $w $m $c $t (by norm_num) (by norm_num) ?_ ?_
  · intro n
    simp only [pow_succ, Nat.cast_add, Nat.cast_one]
    ring1
))

macro "qsym_count_lower " a:term:arg k:term:arg w:term:arg m:term:arg
    c:term:arg t:term:arg : tactic => `(tactic| (
  qsym_count_ray $a $k $w $m $c $t
  qsym_count_eval
))

end Counting

theorem GeometricImage.line_lower {α : Type} {v : OrbitView α}
    {d : Option (D α)} {p q : ℝ} (a k t : ℝ)
    (h : GeometricImage d v (fun i => a + k*i) p q)
    (hp : 0 < p) (hq : 0 ≤ q) (hc : q < 1) (hk : 0 < k) :
    ConditionalMean d (fun x => if v.embed x ≤ t then 1 else 0)
      (Counting.lowerRay a k (fun n => 1-q^n) t) := by
  apply (geometric_normalize h.law hp hq hc).mean
  have law := Counting.one (1-q) q (fun i => v.read (a+k*i)) rfl hq hc
  refine law.lower a k _ t hk (by simp) (fun i => by rw [pow_succ]; ring) _ ?_
  intro i
  simp [h.exactOn i]

macro "qsym_geometric_lower " mode:ident v:term:arg p:term:arg q:term:arg
    a:term:arg k:term:arg t:term:arg : tactic => `(tactic| (
  qsym_orbit_eval $mode
  exact GeometricImage.line_lower $a $k $t
    (qsym_orbit_law $mode $v (fun i : ℕ => ($a : ℝ)+$k*i) $p $q (1))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
))

#qsym_check_axioms Counting.natural_lower
#qsym_check_axioms Counting.marked_lower
#qsym_check_axioms GeometricImage.line_lower

end QSym.Distribution
