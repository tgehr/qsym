import QSym.GeometricGrid
import QSym.SummationTails

/-! Restrict a geometric series of point masses to an interval of indices.
A lower bound shifts the origin and initial weight. A finite upper bound
removes a shifted tail from the mass and first moment. -/
noncomputable section
namespace QSym.Distribution.GeometricWindow
open Atomic

/-- As in LatticeLaw, n = 0 denotes an unbounded interval. -/
def selected (p q : ℝ) (lo n : ℕ) (x : ℕ → α) : Option (D α) :=
  sumNatValue (some fun i => scaleValue (some (p*q^i))
    (if lo ≤ i ∧ (n = 0 ∨ i < lo+n) then some (δᵐ (x i)) else some .zero))

def weight (n : ℕ) (p q : ℝ) (i : ℕ) :=
  if n = 0 ∨ i < n then p*q^i else 0

def affine (p q : ℝ) (n : ℕ) (a b : ℝ) :=
  p / (1-q) * (a + b * (q / (1-q))) -
    if n = 0 then 0 else p*q^n / (1-q) * (a + b*n + b * (q / (1-q)))

private theorem all_terms (p q a b : ℝ) (hq : 0 ≤ q) (hc : q < 1) :
    HasSum (fun i : ℕ => p*q^i * (a + b*i)) (p/(1-q) * (a+b*(q/(1-q)))) := by
  have lt : ‖q‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_nonneg hq]
  have h := ((hasSum_geometric_of_norm_lt_one lt).mul_left (p*a)).add
    ((hasSum_coe_mul_geometric_of_norm_lt_one lt).mul_left (p*b))
  have gap := sub_pos.mpr hc
  rw [show p/(1-q) * (a+b*(q/(1-q))) =
    p*a*(1-q)⁻¹ + p*b*(q/(1-q)^2) by field_simp; ring]
  refine h.congr_fun ?_
  intro i
  ring

theorem moments (p q : ℝ) (n : ℕ) (a b : ℝ) (hq : 0 ≤ q) (hc : q < 1) :
    HasSum (fun i => weight n p q i * (a+b*i)) (affine p q n a b) := by
  have h := all_terms p q a b hq hc
  by_cases hz : n = 0
  · simpa [weight, affine, hz] using h
  have tail : HasSum (fun i : ℕ => if i < n then 0 else p*q^i * (a+b*i))
      (p*q^n / (1-q) * (a + b*n + b * (q / (1-q)))) := by
    rw [← hasSum_nat_add_iff' n, Finset.sum_eq_zero (by
      intro i hi
      simp [Finset.mem_range.mp hi]), sub_zero]
    refine (all_terms (p*q^n) q (a+b*n) b hq hc).congr_fun ?_
    intro i
    rw [if_neg (Nat.not_lt.mpr (Nat.le_add_left n i)), pow_add, Nat.cast_add]
    ring
  unfold affine
  rw [if_neg hz]
  refine (h.sub tail).congr_fun ?_
  intro i
  by_cases hi : i < n <;> simp [weight,hz,hi]

/-- Reindex without any summability assumption on the arbitrary test.
All discarded terms are explicit zeros in the original presentation. -/
theorem pairing (p q : ℝ) (lo n : ℕ) (x : ℕ → α)
    (f : α → Option ℝ) (g : ℕ → ℝ) (hg : ∀ i, f (x (lo+i)) = some (g i)) :
    probe (selected p q lo n x) f = Summation.value norm
      (some fun i => some (weight n (p*q^lo) q i * g i)) := by
  rw [selected, probe_nat_sum]
  let e : ℕ ↪ ℕ := ⟨fun i => lo+i, fun _ _ h => Nat.add_left_cancel h⟩
  rw [SummationTails.reindex norm (norm_zero) e _ (by
    intro i hi
    have hl : ¬lo ≤ i := fun h => hi ⟨i-lo, Nat.add_sub_of_le h⟩
    simp [hl, scaleValue, probe, integrate, Value.mul])]
  congr 2
  funext i
  simp only [e, Function.Embedding.coeFn_mk, Nat.le_add_right, true_and,
    Nat.add_lt_add_iff_left, probe_scale]
  by_cases hi : n = 0 ∨ i < n
  · rw [if_pos hi]
    change Value.mul _ (f (x (lo+i))) = _
    rw [hg, weight, if_pos hi, pow_add, ← mul_assoc]
    rfl
  · rw [if_neg hi, weight, if_neg hi]
    simp [probe, integrate, Value.mul]

theorem integral (p q : ℝ) (lo n : ℕ) (x : ℕ → α)
    (f : α → Option ℝ) (a b : ℝ) (hq : 0 ≤ q) (hc : q < 1)
    (hf : ∀ i, f (x (lo+i)) = some (a+b*i)) :
    probe (selected p q lo n x) f = some (affine (p*q^lo) q n a b) := by
  rw [pairing p q lo n x f _ hf]
  have h := moments (p*q^lo) q n a b hq hc
  exact Summation.of_hasSum _ _ _ _ (fun i => rfl) h.summable.norm h

theorem observe {d b : Option (D α)} (p q : ℝ) (lo n : ℕ) (x y : ℕ → α) (z w : ℝ)
    (hz : 0 < z) (hw : w = z⁻¹*(p*q^lo)) (hxy : ∀ i, x (lo+i) = y i)
    (out : TotalEq (seriesD fun i => weight n w q i •ᵐ δᵐ (y i)) b)
    (src : d = selected p q lo n x) :
    TotalEq (scaleValue (some z⁻¹) d) b := by
  subst d
  intro f
  refine Eq.trans ?_ (out f)
  change probe _ _ = probe _ _
  rw [probe_scale, pairing p q lo n x _ (fun i => f (y i)) (by intro i; rw [hxy]),
    ← SummationLinearity.scale_nonzero _ (inv_ne_zero hz.ne'), seriesD, probe_nat_sum]
  congr 2
  funext i
  change some (z⁻¹*(weight n (p*q^lo) q i * f (y i))) = some (weight n w q i * f (y i))
  by_cases h : n = 0 ∨ i < n <;> simp [weight, h, hw, mul_assoc]

theorem normalize {d b : Option (D α)} (p q : ℝ) (lo n : ℕ) (x y : ℕ → α) (z w : ℝ)
    (hq : 0 ≤ q) (hc : q < 1) (hz : 0 < z) (hm : affine (p*q^lo) q n 1 0 = z)
    (hw : w = z⁻¹*(p*q^lo)) (hxy : ∀ i, x (lo+i) = y i)
    (out : TotalEq (seriesD fun i => weight n w q i •ᵐ δᵐ (y i)) b)
    (src : d = selected p q lo n x) : Normalized d b := by
  refine ⟨z,hz,?_,observe p q lo n x y z w hz hw hxy out src⟩
  rw [src, ← hm]
  exact integral p q lo n x (fun _ => some 1) 1 0 hq hc (by simp)

theorem raw {d b : Option (D α)} (p q : ℝ) (lo n : ℕ) (x y : ℕ → α) (w : ℝ)
    (hw : w = p*q^lo) (hxy : ∀ i, x (lo+i) = y i)
    (out : TotalEq (seriesD fun i => weight n w q i •ᵐ δᵐ (y i)) b)
    (src : d = selected p q lo n x) : TotalEq d b := by
  intro f
  refine Eq.trans ?_ (observe p q lo n x y 1 w zero_lt_one (by simpa) hxy out src f)
  change probe _ _ = probe _ _
  rw [probe_scale, inv_one, Value.mul_one_left]


theorem compute {d : Option (D α)} {f : α → Option ℝ} {z : ℝ}
    (p q : ℝ) (lo n : ℕ) (x : ℕ → α) (a b : ℝ)
    (hq : 0 ≤ q) (hc : q < 1) (hv : affine (p*q^lo) q n a b = z)
    (hf : ∀ i, f (x (lo+i)) = some (a+b*i))
    (src : d = selected p q lo n x) : probe d f = some z := by
  subst d
  rw [← hv]
  exact integral p q lo n x f a b hq hc hf

theorem constant {d : Option (D α)} {f : α → Option ℝ} {z : ℝ}
    (p q : ℝ) (lo n : ℕ) (x : α) (hq : 0 ≤ q) (hc : q < 1)
    (hv : Value.mul (some (affine (p*q^lo) q n 1 0)) (f x) = some z)
    (src : d = selected p q lo n (fun _ => x)) : probe d f = some z := by
  cases he : f x with
  | none => simp [he, Value.mul] at hv
  | some y =>
    refine compute p q lo n (fun _ => x) y 0 hq hc ?_ (by simp [he]) src
    rw [he] at hv
    change some (affine (p*q^lo) q n 1 0 * y) = some z at hv
    rw [← Option.some.inj hv]
    unfold affine
    split_ifs <;> ring

macro "qsym_window_source" : tactic => `(tactic| (
  unfold selected
  try simp only [Readable.vector, Readable.consV, Readable.nilV, Readable.pair]
  qsym_grid_syntax
  apply congrArg sumNatValue
  apply congrArg Option.some
  funext i
  norm_num [Value.not, GeometricGrid.and_some, GeometricGrid.or_some, Binding.conditionalValue,
    zeroValue, diracValue]
  all_goals try simp only [GeometricGrid.decision]
  all_goals split_ifs <;> first | omega | rfl | (simp [scaleValue] <;> ring1)
))

macro "qsym_window " p:term:arg q:term:arg lo:term:arg n:term:arg
    x:term:arg y:term:arg z:term:arg w:term:arg : tactic => `(tactic| (
  first
  | refine normalize $p $q $lo $n $x $y $z $w
      (by norm_num) (by norm_num) (by norm_num) (by norm_num [affine]) (by norm_num) ?_ ?_ ?_
  | refine raw $p $q $lo $n $x $y $w (by norm_num) ?_ ?_ ?_
  · intro i
    simp <;> ring1
  · norm_num [weight]
    first | exact fun _ => rfl | apply series_marks
  · qsym_window_source
))

macro "qsym_window_integral " p:term:arg q:term:arg lo:term:arg n:term:arg
    x:term:arg a:term:arg b:term:arg : tactic => `(tactic| (
  try rw [GeometricGrid.project]
  refine compute $p $q $lo $n $x $a $b (by norm_num) (by norm_num) ?_ ?_ ?_
  · norm_num [affine]
  · intro i
    norm_num [integrate] <;> ring1
  · qsym_window_source
))

macro "qsym_window_mean " p:term:arg q:term:arg lo:term:arg n:term:arg
    x:term:arg a:term:arg b:term:arg z:term:arg : tactic => `(tactic| (
  first
  | refine ⟨$z, by norm_num, ?_, ?_⟩
    · change probe _ (fun _ => some 1) = _
      qsym_window_integral $p $q $lo $n $x 1 0
  | unfold RawIntegral
  change probe _ _ = _
  qsym_window_integral $p $q $lo $n $x $a $b
))

/-- A constant image leaves only the evidence. The score need not be
defined anywhere except at the retained point. -/
macro "qsym_window_point " p:term:arg q:term:arg lo:term:arg n:term:arg
    x:term:arg z:term:arg : tactic => `(tactic| (
  try refine GeometricGrid.normalize $z (by norm_num) (by qsym_collect_pairing) ?_
  intro f
  change probe _ (fun y => some (f y)) = _
  refine Eq.trans (compute $p $q $lo $n (fun _ => $x) (f $x) 0
    (by norm_num) (by norm_num) rfl (by simp) ?_) ?_
  · qsym_window_source
  · unfold affine
    qsym_collect_pairing
))

macro "qsym_window_point_mean " p:term:arg q:term:arg lo:term:arg n:term:arg
    x:term:arg z:term:arg : tactic => `(tactic| (
  first
  | refine ⟨$z, by norm_num, ?_, ?_⟩
    · change probe _ (fun _ => some 1) = _
      qsym_window_integral $p $q $lo $n (fun _ => $x) 1 0
  | unfold RawIntegral
  change probe _ _ = _
  try rw [GeometricGrid.project]
  refine constant $p $q $lo $n $x (by norm_num) (by norm_num) ?_ ?_
  · unfold affine
    qsym_collect_pairing
  · qsym_window_source
))

/-- An absent upper endpoint has no tail. Leave powers symbolic, even
when the number of discarded terms is far larger than the source. -/
def tail (q : ℝ) (n : ℕ) : ℝ := if n = 0 then 0 else q^n

def evidence (p q : ℝ) (lo n : ℕ) := p*q^lo/(1-q)*(1-tail q n)

def center (q : ℝ) (n : ℕ) (a b : ℝ) :=
  a+b*q/(1-q) - b*n*tail q n/(1-tail q n)

theorem tail_lt {q : ℝ} (hq : 0 < q) (hc : q < 1) (n : ℕ) : tail q n < 1 := by
  unfold tail
  split
  · exact zero_lt_one
  · exact pow_lt_one₀ hq.le hc (by assumption)

theorem evidence_pos {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (hc : q < 1) (lo n : ℕ) :
    0 < evidence p q lo n := by
  have := sub_pos.mpr (tail_lt hq hc n)
  have := sub_pos.mpr hc
  unfold evidence
  positivity

theorem recenter (p : ℝ) {q : ℝ} (hq : 0 < q) (hc : q < 1) (lo n : ℕ) (a b : ℝ) :
    affine (p*q^lo) q n a b = evidence p q lo n * center q n a b := by
  have ht := (sub_pos.mpr (tail_lt hq hc n)).ne'
  have he : affine (p*q^lo) q n a b =
      p*q^lo/(1-q) * (a+b*(q/(1-q))) -
        p*q^lo*tail q n/(1-q) * (a+b*n+b*(q/(1-q))) := by
    by_cases h : n = 0 <;> simp [affine, tail, h]
  rw [he, evidence, center]
  have := (sub_pos.mpr hc).ne'
  field_simp
  ring

theorem compact {d v : Option (D α)} (p q : ℝ) (lo n : ℕ) (x y : ℕ → α)
    (hp : 0 < p) (hq : 0 < q) (hc : q < 1)
    (hxy : ∀ i, x (lo+i) = y i)
    (out : TotalEq (seriesD fun i => weight n ((1-q)/(1-tail q n)) q i •ᵐ δᵐ (y i)) v)
    (src : d = selected p q lo n x) : Normalized d v := by
  refine normalize p q lo n x y (evidence p q lo n) _ hq.le hc
    (evidence_pos hp hq hc lo n) ?_ ?_ hxy out src
  · rw [recenter _ hq hc]
    simp [center]
  · have ht := (sub_pos.mpr (tail_lt hq hc n)).ne'
    have := (sub_pos.mpr hc).ne'
    rw [evidence]
    field_simp
    ring

#qsym_check_axioms compact

macro "qsym_compact_window " p:term:arg q:term:arg lo:term:arg n:term:arg
    x:term:arg y:term:arg : tactic => `(tactic| (
  first
  | refine compact $p $q $lo $n $x $y (by norm_num) (by norm_num) (by norm_num) ?_ ?_ ?_
  | refine raw $p $q $lo $n $x $y _ rfl ?_ ?_ ?_
  · intro i
    simp <;> ring1
  · simp only [weight, tail, if_pos, if_neg, Nat.succ_ne_zero, true_or, false_or,
      sub_zero, div_one]
    first | exact fun _ => rfl | apply series_marks
  · qsym_window_source
))

macro "qsym_compact_window_mean " p:term:arg q:term:arg lo:term:arg n:term:arg
    x:term:arg a:term:arg b:term:arg : tactic => `(tactic| (
  have hq : 0 < ($q : ℝ) := by norm_num
  have hc : ($q : ℝ) < 1 := by norm_num
  first
  | refine ⟨evidence $p $q $lo $n, evidence_pos (by norm_num) hq hc _ _, ?_, ?_⟩
    · change probe _ (fun _ => some 1) = _
      try rw [GeometricGrid.project]
      refine compute $p $q $lo $n $x 1 0 hq.le hc ?_ (by simp [integrate]) (by qsym_window_source)
      rw [recenter _ hq hc]
      simp [center]
  | unfold RawIntegral
  change probe _ _ = _
  try rw [GeometricGrid.project]
  refine compute $p $q $lo $n $x $a $b hq.le hc ?_ ?_ ?_
  · rw [recenter _ hq hc]
  · intro i
    norm_num [integrate] <;> ring1
  · qsym_window_source
))

theorem constantEvidence {d : Option (D α)} {f : α → Option ℝ} {z : ℝ}
    (p q : ℝ) (lo n : ℕ) (x : α) (hq : 0 < q) (hc : q < 1)
    (hv : Value.mul (some (evidence p q lo n)) (f x) = some z)
    (src : d = selected p q lo n (fun _ => x)) : probe d f = some z := by
  refine constant p q lo n x hq.le hc ?_ src
  rw [recenter _ hq hc]
  simpa [center] using hv

macro "qsym_compact_point " p:term:arg q:term:arg lo:term:arg n:term:arg
    x:term:arg : tactic => `(tactic| (
  have hq : 0 < ($q : ℝ) := by norm_num
  have hc : ($q : ℝ) < 1 := by norm_num
  have hz := evidence_pos (show 0 < ($p : ℝ) by norm_num) hq hc $lo $n
  try refine GeometricGrid.normalize _ hz (by qsym_collect_pairing) ?_
  intro f
  change probe _ (fun y => some (f y)) = _
  refine Eq.trans (constantEvidence $p $q $lo $n $x hq hc
    (z := (evidence $p $q $lo $n) * f $x) rfl ?_) ?_
  · qsym_window_source
  · qsym_collect_pairing
))

macro "qsym_compact_point_mean " p:term:arg q:term:arg lo:term:arg n:term:arg
    x:term:arg : tactic => `(tactic| (
  have hq : 0 < ($q : ℝ) := by norm_num
  have hc : ($q : ℝ) < 1 := by norm_num
  have hz := evidence_pos (show 0 < ($p : ℝ) by norm_num) hq hc $lo $n
  first
  | refine ⟨_, hz, ?_, ?_⟩
    · change probe _ (fun _ => some 1) = _
      try rw [GeometricGrid.project]
      refine constantEvidence $p $q $lo $n $x hq hc ?_ (by qsym_window_source)
      simp [integrate, Value.mul]
  | unfold RawIntegral
  change probe _ _ = _
  try rw [GeometricGrid.project]
  refine constantEvidence $p $q $lo $n $x hq hc ?_ (by qsym_window_source)
  qsym_collect_pairing
))

end QSym.Distribution.GeometricWindow
