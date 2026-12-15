import QSym.FactorialLaw
import QSym.RawObservation

/-! Convolution of countable laws at a terminal observation.
A coefficient sequence is certified by its initial value and a recurrence.
This avoids invoking a symbolic partial-fraction algorithm in the kernel.
Reindexing is justified for bounded tests by absolute summability. Affine
first moments are proved separately in the original order of evaluation. -/
noncomputable section
namespace QSym.Distribution
open Atomic

/-- Equality on every bounded test, including indicators of all subsets
of a countable space, together with conservation of mass. -/
structure CountableEq (d b : Option (D α)) : Prop where
  unit : massValue b = some 1
  test : ∀ f : α → ℝ, (∃ C, ∀ x, ‖f x‖ ≤ C) →
    probe d (fun x => some (f x)) = probe b (fun x => some (f x))

theorem CountableEq.mass {d b : Option (D α)} (h : CountableEq d b) :
    massValue d = massValue b := h.test (fun _ => 1) ⟨‖(1:ℝ)‖, fun _ => le_rfl⟩

namespace Counting

/-- A countable family of points, with a first moment in the index.
Tests for moments need be defined only on that family. -/
structure Law (d : Option (D α)) (x : ℕ → α) (w : ℕ → ℝ) (m : ℝ) : Prop where
  summable : Summable w
  test : ∀ f : α → ℝ, (∃ C, ∀ y, ‖f y‖ ≤ C) →
    probe d (fun y => some (f y)) = some (∑' i, w i * f (x i))
  affine : ∀ (f : α → Option ℝ) (a b : ℝ),
    (∀ i, f (x i) = some (a + b*i)) → probe d f = some (a + b*m)

private theorem bounded {u : ι → ℝ} (h : Summable u) (f : α → ℝ)
    (hf : ∃ C, ∀ y, ‖f y‖ ≤ C) (x : ι → α) : Summable fun i => u i * f (x i) := by
  obtain ⟨C,hC⟩ := hf
  refine Summable.of_norm_bounded _ (h.norm.mul_right C) ?_
  intro i
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _)

private theorem linear (p q a b : ℝ) (hp : p = 1-q) (hq : 0 ≤ q) (hc : q < 1) :
    HasSum (fun i : ℕ => p*q^i * (a + b*i)) (a + b*(q/(1-q))) := by
  subst p
  have lt : ‖q‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_nonneg hq]
  have h := ((hasSum_geometric_of_norm_lt_one lt).mul_left ((1-q)*a)).add
    ((hasSum_coe_mul_geometric_of_norm_lt_one lt).mul_left ((1-q)*b))
  have gap := sub_pos.mpr hc
  rw [show a + b*(q/(1-q)) =
    (1-q)*a*(1-q)⁻¹ + (1-q)*b*(q/(1-q)^2) by field_simp; ring]
  refine h.congr_fun ?_
  intro i
  ring

theorem one (p q : ℝ) (x : ℕ → α) (hp : p = 1-q) (hq : 0 ≤ q) (hc : q < 1) :
    Law (seriesD fun i => (p*q^i) •ᵐ δᵐ (x i)) x (fun i => p*q^i) (q/(1-q)) := by
  have hs := ((hasSum_geometric_of_lt_one hq hc).mul_left p).summable
  refine ⟨hs, ?_, ?_⟩
  · intro f hf
    rw [seriesD, probe_nat_sum]
    have h := bounded hs f hf x
    exact Summation.of_hasSum _ _ _ _ (fun _ => rfl) h.norm h.hasSum
  · intro f a b hf
    rw [seriesD, probe_nat_sum]
    have h := linear p q a b hp hq hc
    refine Summation.of_hasSum _ _ _ _ ?_ h.summable.norm h
    intro i
    change Value.mul (some (p*q^i)) (f (x i)) = _
    rw [hf]
    rfl

open Finset in
private theorem diagonals {h : ℕ × ℕ → ℝ} (hs : Summable h) :
    HasSum (fun n => ∑ ij ∈ antidiagonal n, h ij) (∑' ij, h ij) := by
  rw [← sigmaAntidiagonalEquivProd.tsum_eq h]
  apply ((sigmaAntidiagonalEquivProd.summable_iff.mpr hs).hasSum).sigma
  intro n
  rw [← sum_finset_coe]
  exact hasSum_fintype _

open Finset in
private theorem coefficients {p q : ℝ} {w v : ℕ → ℝ}
    (h0 : v 0 = p * w 0) (step : ∀ n, v (n+1) = q*v n + p*w (n+1)) (n : ℕ) :
    (∑ ij ∈ antidiagonal n, p*q^ij.1 * w ij.2) = v n := by
  rw [Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => p*q^i*w j)]
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    rw [Finset.sum_range_succ', step, ← ih, Finset.mul_sum]
    simp only [pow_zero, mul_one, Nat.sub_zero, Nat.succ_sub_succ_eq_sub]
    congr 1
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [pow_succ]
    ring

theorem prepend (p q : ℝ) (w v : ℕ → ℝ) (m : ℝ) (x : ℕ → α)
    {d : ℕ → Option (D α)}
    (hp : p = 1-q) (hq : 0 ≤ q) (hc : q < 1)
    (h0 : v 0 = p * w 0) (step : ∀ n, v (n+1) = q*v n + p*w (n+1))
    (rest : ∀ i, Law (d i) (fun j => x (i+j)) w m) :
    Law (sumNatValue (some fun i => scaleValue (some (p*q^i)) (d i))) x v (q/(1-q)+m) := by
  have hu := ((hasSum_geometric_of_lt_one hq hc).mul_left p).summable
  have hs : Summable (fun ij : ℕ × ℕ => p*q^ij.1 * w ij.2) :=
    summable_mul_of_summable_norm hu.norm (rest 0).summable.norm
  refine ⟨?_, ?_, ?_⟩
  · exact (diagonals hs).summable.congr (coefficients h0 step)
  · intro f hf
    let h := fun ij : ℕ × ℕ => p*q^ij.1 * w ij.2 * f (x (ij.1 + ij.2))
    have ht : Summable h := bounded hs f hf (fun ij => x (ij.1+ij.2))
    have hd : HasSum (fun n => v n * f (x n)) (∑' ij, h ij) := by
      refine (diagonals ht).congr_fun ?_
      intro n
      rw [← coefficients h0 step n, Finset.sum_mul]
      refine Finset.sum_congr rfl ?_
      intro ij hij
      simp only [h, Finset.mem_antidiagonal.mp hij]
    rw [probe_nat_sum, hd.tsum_eq]
    have hh := ht.hasSum.prod_fiberwise (fun i => (ht.prod_factor i).hasSum)
    refine Summation.of_hasSum _ _ _ _ ?_ hh.summable.norm hh
    intro i
    rw [probe_scale, (rest i).test f hf]
    change some (p*q^i * ∑' j, w j * f (x (i+j))) = _
    simp only [h, mul_assoc, tsum_mul_left]
  · intro f a b hf
    rw [probe_nat_sum, show a+b*(q/(1-q)+m) = a+b*m+b*(q/(1-q)) by ring]
    have h := linear p q (a+b*m) b hp hq hc
    refine Summation.of_hasSum _ _ _ _ ?_ h.summable.norm h
    intro i
    rw [probe_scale, (rest i).affine f (a+b*i) b (by
      intro j
      rw [hf, Nat.cast_add]
      congr 1
      ring)]
    change some (p*q^i * (a+b*i+b*m)) = _
    congr 1
    ring

theorem Law.unit {d : Option (D α)} {x w m} (h : Law d x w m) : massValue d = some 1 := by
  exact (h.affine (fun _ => some 1) 1 0 (by simp)).trans (by simp)

theorem report {d b : Option (D α)} (x : ℕ → α) (w : ℕ → ℝ) (m : ℝ)
    (out : TotalEq (seriesD fun i => w i •ᵐ δᵐ (x i)) b) (h : Law d x w m) :
    CountableEq d b := by
  have eq (f : α → ℝ) (hf : ∃ C, ∀ y, ‖f y‖ ≤ C) :
      probe d (fun y => some (f y)) = probe b (fun y => some (f y)) := by
    refine (h.test f hf).trans (Eq.trans ?_ (out f))
    symm
    change probe _ _ = _
    rw [seriesD, probe_nat_sum]
    have hs := bounded h.summable f hf x
    exact Summation.of_hasSum _ _ _ _ (fun _ => rfl) hs.norm hs.hasSum
  exact ⟨(eq (fun _ => 1) ⟨‖(1:ℝ)‖, fun _ => le_rfl⟩).symm.trans h.unit, eq⟩

theorem plain {d : Option (D ℕ)} (x : ℕ → ℕ) (w : ℕ → ℝ) (m : ℝ)
    (h : Law d x w m) : CountableEq d (seriesD fun i => w i •ᵐ δᵐ (x i)) :=
  report x w m (fun _ => rfl) h

theorem marked {d : Option (D (D ℕ))} (x : ℕ → ℕ) (w : ℕ → ℝ) (m : ℝ)
    (h : Law d (fun i => δᵐ (x i)) w m) :
    CountableEq d (withFailure (seriesD fun i => w i •ᵐ δᵐ (x i)) 0) :=
  report _ _ m (series_marks w x) h

structure Moment (d : Option (D ℕ)) (v : ℝ) : Prop where
  mass : massValue d = some 1
  value : probe d (fun i => some (i:ℝ)) = some v

theorem Moment.mean {d v} (h : Moment d v) : ConditionalMean d (fun i => (i:ℝ)) v :=
  ⟨1, zero_lt_one, h.mass, by rw [one_mul]; exact h.value⟩

theorem Moment.raw {d v} (h : Moment d v) : RawIntegral d (fun i => (i:ℝ)) v := h.value

theorem moment {d : Option (D ℕ)} (a k : ℕ) (w : ℕ → ℝ) (m : ℝ) {v : ℝ}
    (hv : (a:ℝ)+k*m = v) (h : Law d (fun i => a+k*i) w m) : Moment d v := by
  subst v
  exact ⟨h.unit, h.affine _ a k (by intro i; simp)⟩

theorem marked_moment {d : Option (D (D ℕ))} (a k : ℕ) (w : ℕ → ℝ) (m : ℝ) {v : ℝ}
    (hv : (a:ℝ)+k*m = v) (h : Law d (fun i => δᵐ (a+k*i)) w m) :
    Moment (bindValue d (some some)) v := by
  subst v
  have project (f : ℕ → Option ℝ) :
      probe (bindValue d (some some)) f = probe d (fun x => integrate x f) := by
    cases d with
    | none => rfl
    | some d => exact integrate_bind d some f
  constructor
  · refine (project (fun _ => some 1)).trans ?_
    exact (h.affine (fun x => integrate x (fun _ => some 1)) 1 0 (by simp [integrate])).trans (by simp)
  · rw [project]
    exact h.affine _ a k (by intro i; simp [integrate])

macro "qsym_count_report " a:term:arg k:term:arg w:term:arg m:term:arg : tactic =>
  `(tactic| (
    first
    | refine marked _ $w $m ?_
    | refine plain _ $w $m ?_
    | apply Moment.mean
      first | refine marked_moment $a $k $w $m (by norm_num) ?_
            | refine moment $a $k $w $m (by norm_num) ?_
    | apply Moment.raw
      first | refine marked_moment $a $k $w $m (by norm_num) ?_
            | refine moment $a $k $w $m (by norm_num) ?_
    simp only [Binding.Expr.evalDirect_eq, Readable.sumNatD, Readable.lam, Readable.δ,
      Readable.useVar, Readable.scaleD, Readable.scaleRatD, Readable.unary, Readable.binary,
      Readable.scalar, Readable.natR, Readable.intR, Readable.fracR, Readable.ratR, Readable.real,
      Readable.nat, evalProbeMul, factorial_nat_add, factorial_nat_mul, Binding.Expr.eval,
      Binding.Env.cons, Expr.eval, Functions.castQR, Functions.castNZ, Functions.castZQ,
      Functions.addN, Functions.mulN, Functions.powRN, Function2.apply, Function1.apply,
      if_true, Option.some_bind, Option.bind_some, Rat.cast_div, Rat.cast_ofNat, Rat.cast_one,
      Value.mul, Option.map, Bind.bind, Pure.pure]
  ))

macro "qsym_count_step " p:term:arg q:term:arg w:term:arg m:term:arg : tactic =>
  `(tactic| (
    refine prepend $p $q $w _ $m _ (by norm_num) (by norm_num) (by norm_num) ?_ ?_ ?_
    · norm_num
    · intro n
      simp only [pow_succ, Nat.cast_add, Nat.cast_one]
      ring1
    intro i
  ))

theorem last {d : Option (D α)} (p q : ℝ) {x : ℕ → α}
    (hp : p = 1-q) (hq : 0 ≤ q) (hc : q < 1)
    (eq : d = seriesD fun i => (p*q^i) •ᵐ δᵐ (x i)) :
    Law d x (fun i => p*q^i) (q/(1-q)) := eq.symm ▸ one p q x hp hq hc

macro "qsym_count_last " p:term:arg q:term:arg : tactic =>
  `(tactic| (
    refine last $p $q (by norm_num) (by norm_num) (by norm_num) ?_
    unfold seriesD
    apply congrArg sumNatValue
    apply congrArg Option.some
    funext i
    norm_num [diracValue, scaleValue]
    all_goals repeat' first | ring1 | congr 1
  ))

end Counting
end QSym.Distribution
