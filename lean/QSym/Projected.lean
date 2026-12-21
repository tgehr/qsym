import QSym.JointRegion
import QSym.GaussianPartition
import QSym.DistributionRatio

/-! Coordinate projections of restricted independent draws. We keep the
original order of all integrations, so a test need not be bounded or
measurable. An omitted coordinate is integrated at its original position.
A failed guard is a zero measure even when the remaining test is partial. -/
noncomputable section
namespace QSym.Distribution.Projected
open MeasureTheory Set

variable {α β : Type}

def pair (d : Option (D α)) (f : α → ℝ) :=
  d.bind (fun a => integrate a (fun x => some (f x)))

def scaled (c : ℝ) (v : Option ℝ) := if c = 0 then some 0 else Value.mul (some c) v

def Model (e : β → α) (d : Option (D α)) (g : Option (D β)) (c : ℝ) :=
  ∀ f : α → ℝ, pair d f = scaled c (pair g (f ∘ e))

variable {e : β → α} {c : ℝ} {d : Option (D α)} {g : Option (D β)}
  {p : ℝ → Option ℝ} {k : ℝ → Option (D α)} {l : ℝ → Option (D β)}

private theorem mark (g : Option (D β)) (f : D β → ℝ) :
    pair (withFailure g 0) f = pair g (f ∘ Presentation.dirac) := by
  unfold pair withFailure
  rw [integrate_addValue]
  change Value.add _ (some (0 * f .zero)) = _
  rw [zero_mul, Value.add_zero_right]
  cases g with
  | none => rfl
  | some z => exact integrate_bind z (fun x => some (.dirac (.dirac x))) (fun x => some (f x))

theorem raw {g : Option (D α)} (c : ℝ) (hc : c ≠ 0) (h : Model id d g c) :
    TotalEq d (scaleValue (some c) g) := by
  intro f
  rw [integrate_scaleValue]
  simpa only [scaled, if_neg hc, pair, Function.comp_id] using h f

theorem checked (c : ℝ) (hc : c ≠ 0) {m : Option (D (D β))} (h : Model Presentation.dirac m g c) :
    TotalEq m (withFailure (scaleValue (some c) g) 0) := by
  intro f
  change pair m f = pair _ _
  rw [h f, mark, scaled, if_neg hc]
  exact (integrate_scaleValue _ _ _).symm

theorem rescale {a b : Option (D α)} (c : ℝ) (h : TotalEq a b) :
    TotalEq (scaleValue (some c) a) (scaleValue (some c) b) := by
  intro f
  rw [integrate_scaleValue, integrate_scaleValue, h f]

theorem checkedRescale {a : Option (D (D β))} {b : Option (D β)} (c : ℝ)
    (h : TotalEq a (withFailure b 0)) :
    TotalEq (scaleValue (some c) a) (withFailure (scaleValue (some c) b) 0) := by
  intro f
  rw [integrate_scaleValue, h f]
  change Value.mul _ (pair _ f) = pair _ f
  rw [mark, mark]
  exact (integrate_scaleValue _ _ _).symm

def avg (p : ℝ → ℝ) (t : ℝ → Option ℝ) :=
  partialIntegral volume (fun x => Value.mul (some (p x)) (t x))

theorem pairing (q : ℝ → ℝ) (k : ℝ → Option (D α)) (f : α → ℝ) :
    pair (bindValue (Convolution.law q) (some k)) f = avg q (fun x => pair (k x) f) := by
  exact integrate_bind (.density (fun x => some (q x)) some) k (fun x => some (f x))

private theorem avg_zero (q : ℝ → ℝ) : avg q (fun _ => some 0) = some 0 := by
  simp [avg, partialIntegral, Value.mul, Value.Defined]

private theorem commute (q : ℝ → ℝ) (t : ℝ → Option ℝ) (c : ℝ) :
    avg q (fun x => scaled c (t x)) = scaled c (avg q t) := by
  by_cases hc : c = 0
  · simp [hc, scaled, avg_zero]
  simp only [avg, scaled, if_neg hc]
  rw [← StepSource.partialIntegral_const_mul hc]
  apply congrArg (partialIntegral volume)
  funext x
  cases t x <;> simp [Value.mul, mul_left_comm]

theorem draw (q r : ℝ → ℝ) (a b : ℝ)
    (axis : ∀ t, avg q (fun x => t (a*x+b)) = avg r t)
    (hp : ∀ x, p x = some (q x))
    (hk : ∀ x, Model e (k x) (l (a*x+b)) c) :
    Model e (bindValue (weightValue (some p) lebesgueValue) (some k))
      (bindValue (Convolution.law r) (some l)) c := by
  intro f
  rw [Convolution.weight_law hp, pairing, pairing]
  simp_rw [fun x => hk x f]
  rw [commute, axis (fun y => pair (l y) (f ∘ e))]

theorem gaussian (m v a b u w : ℝ) (hv : 0 < v) (ha : a ≠ 0)
    (hu : u = a*m+b) (hw : w = a^2*v) (t : ℝ → Option ℝ) :
    avg (Gaussian.pdf m v) (fun x => t (a*x+b)) = avg (Gaussian.pdf u w) t := by
  subst u w
  exact Gaussian.Affine.change_axis m b hv ha t

theorem uniform (i j a b u w : ℝ) (ha : a ≠ 0)
    (width : w-u = |a| *(j-i))
    (support : ∀ x, x ∈ Icc i j ↔ a*x+b ∈ Icc u w) (t : ℝ → Option ℝ) :
    avg (Uniform.pdf i j) (fun x => t (a*x+b)) = avg (Uniform.pdf u w) t := by
  have density (x : ℝ) : Uniform.pdf i j x = |a| * Uniform.pdf u w (a*x+b) := by
    by_cases h : x ∈ Icc i j
    · simp only [Uniform.pdf, indicator_of_mem h, indicator_of_mem ((support x).mp h), width]
      rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ (abs_ne_zero.mpr ha), one_mul]
    · simp [Uniform.pdf, indicator_of_not_mem h, indicator_of_not_mem (mt (support x).mpr h)]
  unfold avg
  rw [← StepSource.partialIntegral_scaled ha (-b/a)
      (fun y => Value.mul (some (Uniform.pdf u w y)) (t y))]
  apply congrArg (partialIntegral volume)
  funext x
  rw [density, show a * (x - -b / a) = a*x+b by field_simp; ring]
  cases ht : t (a*x+b) <;> simp [ht, Value.mul, mul_assoc]

theorem discard (q : ℝ → ℝ) (s : Set ℝ) (m : ℝ)
    (hi : Integrable (s.indicator q)) (hm : ∫ x, s.indicator q x = m) (h : m ≠ 0)
    (hp : ∀ x, p x = some (q x))
    (hk : ∀ x, Model e (k x) g (s.indicator (fun _ => c/m) x)) :
    Model e (bindValue (weightValue (some p) lebesgueValue) (some k)) g c := by
  intro f
  rw [Convolution.weight_law hp, pairing]
  simp_rw [fun x => hk x f]
  by_cases hc : c = 0
  · simp [hc, scaled, avg_zero]
  have nz := div_ne_zero hc h
  cases ht : pair g (f ∘ e) with
  | none =>
    have live : s.Nonempty := by
      by_contra hn
      rw [not_nonempty_iff_eq_empty.mp hn] at hm
      simp at hm
      exact h hm.symm
    obtain ⟨x, hx⟩ := live
    unfold avg partialIntegral
    rw [if_neg]
    · simp [scaled, hc, Value.mul]
    · intro bad
      have fail := bad.1 x
      simp [indicator_of_mem hx, scaled, nz, Value.Defined, Value.mul] at fail
  | some y =>
    have eq : (fun x => Value.mul (some (q x)) (scaled (s.indicator (fun _ => c/m) x) (some y))) =
        fun x => some (s.indicator q x * (c/m*y)) := by
      funext x
      by_cases hx : x ∈ s <;> simp [hx, scaled, nz, Value.mul]
    unfold avg
    rw [eq, Convolution.partial_of_integrable (hi.mul_const _), integral_mul_const, hm]
    simp only [scaled, if_neg hc, Value.mul, Option.map_some, Option.some_bind]
    congr 1
    field_simp


/-- Push a preceding cut down to the next continuation when the
density is total. A rejected path contributes a zero integral, even if
the test on the next output would be undefined. -/
theorem push (q : ℝ → ℝ) {u : Option Bool}
    (hp : ∀ x, p x = some (q x))
    (h : Model e (bindValue (weightValue (some p) lebesgueValue)
      (some fun x => Binding.conditionalValue u (k x) zeroValue)) g c) :
    Model e (Binding.conditionalValue u (bindValue (weightValue (some p) lebesgueValue)
      (some k)) zeroValue) g c := by
  intro f
  rw [← h f, Convolution.weight_law hp, pairing]
  cases u with
  | none =>
    change none = avg q (fun _ => none)
    simp [avg, partialIntegral, Value.mul, Value.Defined]
  | some u =>
    cases u with
    | false => exact (avg_zero q).symm
    | true => exact pairing _ _ _

theorem merge (p q : Option Bool) (d : Option (D α)) :
    Binding.conditionalValue p (Binding.conditionalValue q d zeroValue) zeroValue =
    Binding.conditionalValue (Binding.conditionalValue p q (some false)) d zeroValue := by
  cases p with
  | none => rfl
  | some p => cases p <;> rfl

abbrev Conditional (a b : Option (D α)) := Normalized a b

theorem clip (a b l r m : ℝ) (s : Set ℝ) (hlr : l < r)
    (hm : (b-a)⁻¹ * (r-l) = m)
    (hs : ∀ x, x ≠ l → x ≠ r → (x ∈ Icc a b ∧ x ∈ s ↔ x ∈ Icc l r)) :
    ∫ x, s.indicator (Uniform.pdf a b) x = m := by
  have outside (y : ℝ) : ∀ᵐ x ∂volume, x ≠ y := by rw [ae_iff]; simp
  have eq : s.indicator (Uniform.pdf a b) =ᵐ[volume]
      (Icc l r).indicator (fun _ => (b-a)⁻¹) := by
    filter_upwards [outside l, outside r] with x hl hr
    have h := hs x hl hr
    by_cases hx : x ∈ Icc a b <;> by_cases hy : x ∈ s <;>
      simp [Uniform.pdf, indicator, ← h, hx, hy]
  rw [integral_congr_ae eq, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hlr.le, intervalIntegral.integral_const, smul_eq_mul, mul_comm, hm]

macro "qsym_project_eval" : tactic => `(tactic| (
  qsym_uniform_eval
  try simp only [Readable.vector, Readable.consV, Readable.nilV, Binding.Expr.eval, Expr.eval,
    Binding.Env.cons, Functions.castQR, Functions.castZQ, Functions.castNZ, Function1.apply,
    Value.mul, Value.add, Option.map_some, Option.some_bind, if_true]
  try qsym_uniform_eval
))

macro "qsym_project_gaussian " x:ident m:term:max v:term:max a:term:max b:term:max
    u:term:max w:term:max : tactic => `(tactic| (
  try (
    try simp only [merge]
    apply push (Gaussian.pdf $m $v)
    · intro y; qsym_gauss_weight)
  apply draw _ _ _ _ (gaussian $m $v $a $b $u $w (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  · intro y; qsym_gauss_weight
  intro $x:ident
))

macro "qsym_project_uniform " x:ident i:term:max j:term:max a:term:max b:term:max
    u:term:max w:term:max : tactic => `(tactic| (
  try (
    try simp only [merge]
    apply push (Uniform.pdf $i $j)
    · qsym_uniform_weight $i $j)
  apply draw _ _ _ _ (uniform $i $j $a $b $u $w (by norm_num) (by norm_num) (by
    intro y
    simp only [mem_Icc]
    constructor <;> intro h <;> constructor <;> linarith))
  · qsym_uniform_weight $i $j
  intro $x:ident
))

macro "qsym_project_drop_gaussian " x:ident m:term:max v:term:max s:term:max t:term:max :
    tactic => `(tactic| (
  try (
    try simp only [merge]
    apply push (Gaussian.pdf $m $v)
    · intro y; qsym_gauss_weight)
  apply discard (Gaussian.pdf $m $v) $s $t
  · exact (Gaussian.integrable _ (by norm_num)).indicator (by measurability)
  · rw [integral_indicator (by measurability)]
    first
    | rw [← integral_Iic_eq_integral_Iio, Gaussian.Partition.lower _ (by norm_num)]
    | rw [Gaussian.Partition.lower _ (by norm_num)]
    | rw [integral_Ici_eq_integral_Ioi, Gaussian.Partition.upper _ (by norm_num)]
    | rw [Gaussian.Partition.upper _ (by norm_num)]
    | rw [Measure.restrict_univ, Gaussian.integral _ (by norm_num)]
    norm_num
  · norm_num
  · intro y; qsym_gauss_weight
  intro $x:ident
))

macro "qsym_project_drop_uniform " x:ident i:term:max j:term:max l:term:max r:term:max
    s:term:max t:term:max : tactic => `(tactic| (
  try (
    try simp only [merge]
    apply push (Uniform.pdf $i $j)
    · qsym_uniform_weight $i $j)
  apply discard (Uniform.pdf $i $j) $s $t
  · exact (Uniform.integrable _ _).indicator (by measurability)
  · apply clip $i $j $l $r $t $s (by norm_num) (by norm_num)
    intro y yl yr
    simp only [mem_Icc, mem_Ico, mem_Ioc, mem_Ioo, mem_Ici, mem_Iic, mem_Iio, mem_Ioi, mem_univ]
    constructor <;> intro <;> repeat' apply And.intro
    all_goals first | trivial | linarith (config := {splitNe := true})
  · norm_num
  · qsym_uniform_weight $i $j
  intro $x:ident
))

macro "qsym_project_point" : tactic => `(tactic| (
  intro f
  norm_num [pair, scaled, Tensor.consValue, Tensor.nilValue, Binding.conditionalValue, Functions.castQR,
    Functions.castNZ, Functions.castZQ, Function1.apply, Value.lt, Value.le, Value.and, Value.add, Value.mul,
    Set.indicator, zeroValue, integrate, diracValue]
  try split_ifs
  all_goals first
    | rfl
    | exfalso
      try simp only [not_and_or, not_le, not_lt] at *
      repeat' first | cases ‹_ ∨ _› | cases ‹_ ∧ _›
      all_goals linarith (config := {splitNe := true})
    | norm_num [pair, scaled, zeroValue, integrate, Value.mul, diracValue]
      all_goals first
        | rfl
        | congr 3 <;> funext i <;> fin_cases i <;> norm_num [JointRegion.third_cons] <;> first | rfl | (ring_nf <;> rfl)
        | congr 2 <;> funext i <;> fin_cases i <;> norm_num [JointRegion.third_cons] <;> first | rfl | (ring_nf <;> rfl)
))
end QSym.Distribution.Projected
