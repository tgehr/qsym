import QSym.BinaryWalk
import QSym.RawObservation
import QSym.GaussianPartition

/-! Checked real-valued kernels whose parameter domain splits into a
failure, a Dirac and a continuous branch.  Certify the surviving measure,
its first moment and all inclusive lower rays on the same domain. -/
noncomputable section
namespace QSym.Distribution.Parametric
open MeasureTheory Set

def Observed (e m : ℝ) (cdf : ℝ → ℝ) (a : Option (D (D ℝ))) (d : Option (D ℝ)) : Prop :=
  (Normalized a (withFailure d e) ∧
    RawIntegral (bindValue a (some some)) id m ∧
    (e = 0 → ConditionalMean (bindValue a (some some)) id m) ∧
    ∀ t, RawIntegral (bindValue a (some some)) (fun x => if x ≤ t then 1 else 0) (cdf t)) ∧
  TotalEq (bindValue a (some some)) d ∧ FailureShare a (bindValue a (some some)) e

variable {a : Option (D (D ℝ))} {d : Option (D ℝ)} {m : ℝ} {cdf : ℝ → ℝ}

/-- Passing a marked draw through a checked identity continuation preserves
every test at successful points. The continuation is inspected only at
actual Dirac markers. -/
theorem pass {k : D ℝ → Option (D (D ℝ))} (h : Marks a d)
    (hk : ∀ x, k (.dirac x) = some (.dirac (.dirac x))) :
    Marks (bindValue a (some k)) d := by
  intro f g hg
  cases a with
  | none => exact h f g hg
  | some p =>
    change (bind p k).bind _ = _
    rw [integrate_bind]
    apply h _ g
    intro x
    rw [hk x]
    exact hg x

theorem draw {p : ℝ → Option ℝ} {q : ℝ → ℝ} (hp : ∀ x, p x = some (q x)) :
    Marks (bindValue (weightValue (some p) lebesgueValue)
      (some fun x => some (.dirac (.dirac x)))) (Convolution.law q) := by
  rw [Convolution.weight_law hp]
  intro f g hg
  change partialIntegral volume (fun x => Value.mul (some (q x)) (f (.dirac x))) = _
  simp_rw [hg]
  rfl

theorem accept (h : Marks a d) (mass : massValue d = some 1)
    (mean : RawIntegral d id m)
    (lower : ∀ t, RawIntegral d (fun x => if x ≤ t then 1 else 0) (cdf t)) :
    Observed 0 m cdf a d := by
  have marked : TotalEq a (withFailure d 0) := by
    intro f
    rw [Marks.with_failure_zero]
    exact h _ _ (fun _ => rfl)
  have unit := h.project.mass.trans mass
  have moment := (h.project id).trans mean
  refine ⟨⟨marked.normalized_of_mass_one (Marks.mass.trans mass), moment, ?_, ?_⟩,
    h.project, ⟨1, 1, marked.mass.trans (Marks.mass.trans mass), unit, zero_le_one, le_rfl, by norm_num⟩⟩
  · exact fun _ => ⟨1, one_pos, unit, by rw [one_mul]; exact moment⟩
  · exact fun t => (h.project _).trans (lower t)

theorem reject (h : a = some (.dirac .zero)) :
    Observed 1 0 (fun _ => 0) a zeroValue := by
  subst a
  refine ⟨⟨?_, rfl, by norm_num, fun _ => rfl⟩, fun _ => rfl,
    ⟨1, 0, rfl, rfl, le_rfl, zero_le_one, by norm_num⟩⟩
  refine ⟨1, one_pos, rfl, ?_⟩
  intro f
  simp [scaleValue, withFailure, bindValue, bind, zeroValue, addValue, integrate, Value.mul, Value.add]

theorem atom (x : ℝ) (h : a = some (.dirac (.dirac x))) :
    Observed 0 x (fun t => if x ≤ t then 1 else 0) a (some (.dirac x)) := by
  subst a
  exact accept (Marks.point _) rfl rfl (fun _ => rfl)

theorem ray {q : ℝ → ℝ} (hq : Integrable q) (t : ℝ) :
    RawIntegral (Convolution.law q) (fun x => if x ≤ t then 1 else 0) (∫ x in Iic t, q x) := by
  change partialIntegral volume (fun x => some (q x * if x ≤ t then 1 else 0)) = _
  have eq : (fun x => q x * if x ≤ t then 1 else 0) = (Iic t).indicator q := by
    funext x
    by_cases hx : x ≤ t <;> simp [indicator, hx]
  simp_rw [congrFun eq]
  rw [Convolution.partial_of_integrable (hq.indicator measurableSet_Iic), integral_indicator measurableSet_Iic]

def uniformCDF (l u t : ℝ) := max (min t u - l) 0 * (u-l)⁻¹

theorem uniform (l u : ℝ) (hu : l < u) (hm : (l+u)/2 = m) (h : Marks a (Convolution.law (Uniform.pdf l u))) :
    Observed 0 m (uniformCDF l u) a (Convolution.law (Uniform.pdf l u)) := by
  subst m
  refine accept h (Uniform.mass_one hu) ?_ ?_
  · simpa only [add_zero] using Uniform.shift_mean hu 0
  intro t
  have val : (∫ x in Iic t, Uniform.pdf l u x) = uniformCDF l u t := by
    rw [← integral_indicator measurableSet_Iic, Uniform.pdf, indicator_indicator,
      show Iic t ∩ Icc l u = Icc l (min t u) by
        ext x; simp only [mem_inter_iff, mem_Iic, mem_Icc, le_min_iff]; tauto,
      integral_indicator measurableSet_Icc, setIntegral_const, Real.volume_real_Icc, smul_eq_mul, uniformCDF]
  rw [← val]
  exact ray (Uniform.integrable _ _) t

theorem gaussian (m v : ℝ) (hv : 0 < v) (h : Marks a (Convolution.law (Gaussian.pdf m v))) :
    Observed 0 m (Gaussian.Partition.cdf m v) a (Convolution.law (Gaussian.pdf m v)) := by
  refine accept h (Gaussian.mass_one m hv) ?_ ?_
  · simpa only [add_zero] using Gaussian.shift_mean m hv 0
  intro t
  rw [← Gaussian.Partition.lower m hv t]
  exact ray (Gaussian.integrable m hv) t

theorem marker {α β : Type} (x : α) (k : α → Option (D β)) :
    bindValue (some (.dirac x)) (some k) = k x := rfl

macro "qsym_parametric_eval" : tactic => `(tactic| (
  qsym_uniform_eval
  norm_num [Functions.castQR, Functions.castZQ, Functions.castNZ, Function1.apply,
    Value.le, Value.lt, Value.not, Value.nonzero,
    Binding.conditionalValue, ← sub_eq_add_neg, sub_eq_zero]
))

macro "qsym_parametric_return" : tactic => `(tactic| (
  norm_num [bindValue, bind, massValue, integrate, zeroValue]
))

macro "qsym_parametric_draw" : tactic => `(tactic| (
  first | apply draw | (refine pass ?_ (by intro x; qsym_parametric_return); apply draw)
))

macro "qsym_parametric_uniform " l:term:arg u:term:arg : tactic => `(tactic| (
  rcases lt_trichotomy ($l : ℝ) ($u : ℝ) with h | e | h
  · have hn := h.ne
    have hr := h.ne'
    have hp := h.le
    have hd := sub_ne_zero.mpr hr
    simp [*, sub_eq_zero]
    refine uniform $l $u h (by ring) ?_
    qsym_parametric_draw
    intro x
    by_cases hx : ($l : ℝ) ≤ x <;> by_cases hy : x ≤ ($u : ℝ) <;>
      norm_num [Value.mask, Value.inv, hx, hy, hd, hr, Uniform.pdf, indicator]
  · first
    | solve | simp [← e, add_self_div_two]; first | (apply atom; qsym_parametric_return) | (apply reject; qsym_parametric_return)
    | simp [e, add_self_div_two]; first | (apply atom; qsym_parametric_return) | (apply reject; qsym_parametric_return)
  · have hn := not_le.mpr h
    have hr := not_lt.mpr h.le
    simp [*]
    apply reject
    qsym_parametric_return
))

macro "qsym_parametric_gaussian " m:term:arg v:term:arg : tactic => `(tactic| (
  rcases lt_trichotomy 0 ($v : ℝ) with h | e | h
  · have hn := h.ne'
    have hp := h.le
    simp [*]
    apply gaussian $m $v h
    qsym_parametric_draw
    intro x
    have hs : 0 < 2 * Real.pi * ($v : ℝ) := by positivity
    have hr := (Real.sqrt_pos.mpr hs).ne'
    norm_num [Functions.sqrtR, Functions.expR, Functions.pi, Value.inv,
      Value.mul, Gaussian.pdf, hn, hs.le, hr]
    try ring_nf
  · simp [← e]
    first | (apply atom; qsym_parametric_return) | (apply reject; qsym_parametric_return)
  · have hn := not_le.mpr h
    have hr := not_lt.mpr h.le
    simp [*]
    apply reject
    qsym_parametric_return
))

/-- A checked evaluation of the upper endpoint can fail before the
interval is constructed. Keep that branch separate from the zero atom. -/
macro "qsym_parametric_inverse " v:term:arg : tactic => `(tactic| (
  by_cases he : $v = 0
  · simp [he]
    apply Parametric.reject
    qsym_parametric_return
  have hl : (0 : ℝ) < $v ↔ 0 ≤ ($v)⁻¹ := by
    rw [inv_nonneg]
    exact ⟨fun h => h.le, fun h => h.lt_of_ne (Ne.symm he)⟩
  simp [he, Value.inv, Parametric.marker, massValue, integrate, hl]
  by_cases h : 0 ≤ $v
  · simp only [if_pos h]
    refine Parametric.uniform 0 ($v)⁻¹ (inv_pos.mpr (h.lt_of_ne (Ne.symm he))) (by ring) ?_
    qsym_parametric_draw
    intro x
    by_cases hx : 0 ≤ x <;> by_cases hy : x ≤ ($v)⁻¹ <;>
      norm_num [hx, hy, Uniform.pdf, Set.indicator]
  · simp [h]
    apply Parametric.reject
    qsym_parametric_return
))

end QSym.Distribution.Parametric
