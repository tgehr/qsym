import QSym.JointAffine

/-! A terminal change of variables under a measurable restriction. The
model keeps the program's actual comparisons, including strict tests.
Discarded coordinates are integrated at their original position. -/
noncomputable section
namespace QSym.Distribution
open MeasureTheory Set
open JointAffine (V cube cube_mass)

def JointRegionDensity {n : ℕ} (z : ℝ) (d : Option (D (V n))) (p : V n → ℝ) : Prop :=
  ∀ f : V n → ℝ, Measurable f → (∃ C, ∀ x, ‖f x‖ ≤ C) →
    (d.bind fun m => integrate m (fun x => some (f x))) = some (z * ∫ x, p x * f x)

def JointRegionConditional {n : ℕ} (d : Option (D (V n))) (p : V n → ℝ) : Prop :=
  ∃ z, 0 < z ∧ massValue d = some z ∧ JointRegionDensity z d p

namespace JointRegion
variable {n : ℕ} {α : Type} [MeasurableSpace α]

/-- A unit box integration with a constant multiplier and a measurable guard. -/
def Model (d : Option (D α)) (g : V n → α) (s : Set (V n)) (c : ℝ) : Prop :=
  Measurable g → MeasurableSet s → ∀ f : α → ℝ, Measurable f → (∃ C, ∀ x, ‖f x‖ ≤ C) →
    (d.bind fun m => integrate m (fun x => some (f x))) =
      some (c * ∫ x, s.indicator (f ∘ g) x ∂cube n)

open scoped Classical in
theorem point {d : Option (D α)} {g : V 0 → α} {s : Set (V 0)} {c : ℝ}
    (hc : c = 0 ∨ c = 1)
    (h : d = if 0 ∈ s ∧ c = 1 then some (.dirac (g 0)) else zeroValue) :
    Model d g s c := by
  classical
  intro _ _ f _ _
  have eq : (fun x => s.indicator (f ∘ g) x) = fun _ => s.indicator (f ∘ g) 0 := by
    funext v
    rw [Subsingleton.elim v (0 : V 0)]
  rw [h, eq, integral_const, Measure.real, cube_mass, ENNReal.toReal_one, one_smul]
  by_cases hs : 0 ∈ s <;> rcases hc with hc|hc <;>
    simp [hs, hc, indicator, zeroValue, integrate] <;> split <;> rfl

theorem identity {d : Option (D α)} {g : V n → α} {s : Set (V n)} {c : ℝ}
    (h : Model d g s c) :
    Model (bindValue d (some fun x => some (.dirac x))) g s c := by
  intro mg ms f mf bf
  refine Eq.trans ?_ (h mg ms f mf bf)
  cases d with
  | none => rfl
  | some d => exact integrate_bind d (fun x => some (.dirac x)) (fun x => some (f x))

theorem draw (a b : ℝ) (hab : a < b)
    {p : ℝ → Option ℝ} {k : ℝ → Option (D α)} {g : V (n+1) → α} {s : Set (V (n+1))} {c : ℝ}
    (hp : ∀ x, p x = some (Uniform.pdf a b x))
    (hk : ∀ x, Model (k x) (fun y => g (Fin.cons ((x-a)/(b-a)) y))
      ((fun y => Fin.cons ((x-a)/(b-a)) y) ⁻¹' s) c) :
    Model (bindValue (weightValue (some p) lebesgueValue) (some k)) g s c := by
  intro mg ms f mf bf
  let F (x : V (n+1)) := c * s.indicator (f ∘ g) x
  have bd : ∃ C, ∀ x, ‖F x‖ ≤ C := by
    obtain ⟨C,hC⟩ := bf
    refine ⟨‖c‖ * C, fun x => ?_⟩
    unfold F
    rw [norm_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    exact (norm_indicator_le_norm_self _ _).trans (hC _)
  rw [← integral_const_mul]
  refine JointAffine.score_draw a b hab f F (measurable_const.mul ((mf.comp mg).indicator ms)) bd hp ?_
  intro x
  have mc : Measurable (fun y : V n => (Fin.cons ((x-a)/(b-a)) y : V (n+1))) := by
    apply measurable_pi_lambda; intro i; cases i using Fin.cases with
    | zero => simp only [Fin.cons_zero]; fun_prop
    | succ i => simp only [Fin.cons_succ]; fun_prop
  rw [hk x (mg.comp mc) (mc ms) f mf bf, ← integral_const_mul]
  rfl

/-- Drop an independently restricted axis. The guard need only be
equivalent to its clipped interval within the input support, away from
the two endpoints. -/
theorem discard (a b l r : ℝ) (h : Set ℝ) (hab : a < b) (hlr : l < r)
    (clip : ∀ x : ℝ, x ≠ l → x ≠ r → (x ∈ Icc a b ∧ x ∈ h ↔ x ∈ Icc l r))
    {p : ℝ → Option ℝ} {k : ℝ → Option (D α)} {g : V n → α} {s : Set (V n)} {c : ℝ}
    (hp : ∀ x, p x = some (Uniform.pdf a b x))
    (hk : ∀ x, Model (k x) g s (h.indicator (fun _ => c / ((r-l)/(b-a))) x)) :
    Model (bindValue (weightValue (some p) lebesgueValue) (some k)) g s c := by
  rw [Convolution.weight_law hp]
  intro mg ms f mf bf
  let I := ∫ y, s.indicator (f ∘ g) y ∂cube n
  have step (x : ℝ) := hk x mg ms f mf bf
  change ((Distribution.bind (.density (fun x => some (Uniform.pdf a b x)) some) k).bind _) = _
  rw [integrate_bind]
  simp_rw [step]
  let G (x : ℝ) := Uniform.pdf a b x * (h.indicator (fun _ => c / ((r-l)/(b-a))) x * I)
  have outside (y : ℝ) : ∀ᵐ x ∂volume, x ≠ y := by
    rw [ae_iff]
    simp
  have eq : G =ᵐ[volume] fun x => Uniform.pdf l r x * (c * I) := by
    filter_upwards [outside l, outside r] with x hl hr
    have hh := clip x hl hr
    by_cases covered : x ∈ Icc l r
    · have hx := hh.mpr covered
      simp only [G, Uniform.pdf, indicator_of_mem covered, indicator_of_mem hx.1, indicator_of_mem hx.2]
      field_simp [sub_ne_zero.mpr hab.ne', sub_ne_zero.mpr hlr.ne']
      ring
    · have hn := mt hh.mp covered
      by_cases hx : x ∈ Icc a b
      · have hx' : x ∉ h := fun hx' => hn ⟨hx,hx'⟩
        simp [G, Uniform.pdf, indicator_of_not_mem hx', indicator_of_not_mem covered]
      · simp [G, Uniform.pdf, indicator_of_not_mem hx, indicator_of_not_mem covered]
  change partialIntegral volume (fun x => some (G x)) = some (c * I)
  rw [Convolution.partial_of_integrable (((Uniform.integrable l r).mul_const (c * I)).congr eq.symm),
      integral_congr_ae eq, Uniform.pairing hlr.le, intervalIntegral.integral_const, smul_eq_mul,
      ← mul_assoc, inv_mul_cancel₀ (sub_ne_zero.mpr hlr.ne'), one_mul]

theorem off_face (v : V n → ℝ) (p : V n)
    (ne : v p ≠ 0) (aff : ∀ (a : ℝ) (x y z : V n),
      v (a • (x-y) + z) = a * (v x - v y) + v z) :
    ∀ᵐ x ∂volume, v x ≠ 0 := by
  let s : AffineSubspace ℝ (V n) := ⟨{x | v x = 0}, by
    intro c x y z hx hy hz
    change v x = 0 at hx
    change v y = 0 at hy
    change v z = 0 at hz
    change v (c • (x -ᵥ y : V n) +ᵥ z) = 0
    simp [vsub_eq_sub, vadd_eq_add, aff, hx, hy, hz]⟩
  have ns : s ≠ ⊤ := by
    intro e
    have : p ∈ s := by rw [e]; simp
    exact ne this
  rw [ae_iff]
  simpa only [ne_eq, not_not] using Measure.addHaar_affineSubspace volume s ns

theorem report (M : Matrix (Fin n) (Fin n) ℝ) (t : V n) (s : Set (V n))
    (c z : ℝ) {d : Option (D (V n))} {q : ℝ} {T : Set (V n)}
    (det : M.det ≠ 0) (weight : c * |M.det⁻¹| = z * q) (ms : MeasurableSet s) (mt : MeasurableSet T)
    (support : ∀ᵐ x ∂volume, x ∈ Icc (0 : V n) 1 ∧ x ∈ s ↔ M.mulVec x + t ∈ T)
    (source : Model d (fun x => M.mulVec x + t) s c) :
    JointRegionDensity z d (T.indicator (fun _ => q)) := by
  let g : V n → V n := fun x => M.mulVec x + t
  have m : Measurable g :=
    ((Matrix.toLin' M).continuous_of_finiteDimensional.measurable).add measurable_const
  have hmap : Measure.map g volume = ENNReal.ofReal |M.det⁻¹| • volume := by
    have h : g = (fun x => x + t) ∘ Matrix.toLin' M := rfl
    rw [h, ← Measure.map_map (show Measurable (fun x : V n => x + t) from measurable_id.add measurable_const)
      (Matrix.toLin' M).continuous_of_finiteDimensional.measurable,
      Real.map_matrix_volume_pi_eq_smul_volume_pi det, Measure.map_smul, map_add_right_eq_self]
  have hc : cube n = volume.restrict (Icc 0 1 : Set (V n)) := by
    rw [volume_pi, ← Set.pi_univ_Icc, Measure.restrict_pi_pi]
    rfl
  intro f mf bf
  have eq : (Icc 0 1).indicator (s.indicator (f ∘ g)) =ᵐ[volume] (T.indicator f) ∘ g := by
    filter_upwards [support] with x hx
    change _ ↔ g x ∈ T at hx
    simp only [indicator, Function.comp_apply]
    split_ifs <;> tauto
  rw [source m ms f mf bf, hc, ← integral_indicator measurableSet_Icc, integral_congr_ae eq]
  simp only [Function.comp_apply]
  rw [
    ← integral_map (μ := volume) m.aemeasurable (mf.indicator mt).aestronglyMeasurable, hmap, integral_smul_measure,
    ENNReal.toReal_ofReal (abs_nonneg _), smul_eq_mul, ← mul_assoc, weight, mul_assoc]
  simp_rw [← indicator_mul_left]
  rw [integral_indicator mt, integral_indicator mt, integral_const_mul]

end JointRegion
end QSym.Distribution

namespace QSym.Distribution.JointRegion
open JointAffine (third)
open MeasureTheory Set

macro "qsym_region_set" : tactic => `(tactic| (
  try simp only [Set.setOf_and]
  repeat' first
    | apply MeasurableSet.inter
    | apply measurableSet_le <;> fun_prop
    | apply measurableSet_lt <;> fun_prop
    | exact MeasurableSet.univ
))

macro "qsym_region " m:term:max t:term:max s:term:max c:term:max z:term:max : tactic => `(tactic| (
  qsym_uniform_eval
  try simp only [Readable.vector, Readable.consV, Readable.nilV, Binding.Expr.eval, Expr.eval,
    Binding.Env.cons, Functions.castQR, Functions.castZQ, Functions.castNZ, Function1.apply,
    Value.mul, Value.add, Option.map_some, Option.some_bind, if_true]
  try qsym_uniform_eval
  try simp only [Functions.castQR, Functions.castNZ, Functions.castZQ, Function1.apply,
    if_true, Option.some_bind, Option.map_some]
  apply report $m $t $s $c $z
  · norm_num [third, Matrix.det_fin_two, Matrix.det_fin_three]
  · norm_num [third, Matrix.det_fin_two, Matrix.det_fin_three, abs_of_neg, abs_of_nonneg]
  · qsym_region_set
  · qsym_region_set
))

macro "qsym_region_face " f:term:max x:term:max : term =>
  `(off_face $f $x (by norm_num [third])
    (by intro a u v w; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring))

macro "qsym_region_support" : tactic => `(tactic| (
  norm_num [third, Matrix.mulVec, dotProduct, Fin.sum_univ_succ,
    Set.mem_Icc, Pi.le_def, Fin.forall_fin_succ] at *
  constructor <;> intro <;> repeat' apply And.intro
  all_goals linarith (config := {splitNe := true})
))

macro "qsym_region_draw " x:ident a:term:max b:term:max : tactic => `(tactic| (
  apply draw $a $b (by norm_num)
  · qsym_uniform_weight $a $b
  intro $x:ident
))

macro "qsym_region_discard " x:ident a:term:max b:term:max l:term:max r:term:max s:term:max : tactic =>
  `(tactic| (
    apply discard $a $b $l $r $s (by norm_num) (by norm_num)
    · intro y yl yr
      simp only [Set.mem_Icc, Set.mem_setOf_eq, Set.mem_univ]
      constructor <;> intro <;> repeat' apply And.intro
      all_goals first | trivial | linarith (config := {splitNe := true})
    · qsym_uniform_weight $a $b
    intro $x:ident
  ))

theorem third_cons (x : ℝ) (xs : Fin 2 → ℝ) : Fin.cons (α := fun _ : Fin 3 => ℝ) x xs (2 : Fin 3) = xs 1 := rfl

macro "qsym_region_point" : tactic => `(tactic| (
  apply point
  · try simp only [Set.indicator]
    try split_ifs
    all_goals norm_num
  norm_num [third, third_cons, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Tensor.consValue, Tensor.nilValue,
    Binding.conditionalValue, Functions.castQR, Functions.castNZ, Functions.castZQ, Function1.apply,
    Value.lt, Value.le, Value.and, Value.add, Value.mul, Set.indicator]
  all_goals try split_ifs
  all_goals first
    | rfl
    | exfalso
      try simp only [not_and_or, not_le, not_lt] at *
      repeat' first | cases ‹_ ∨ _› | cases ‹_ ∧ _›
      all_goals linarith (config := {splitNe := true})
    | congr 2; funext i; fin_cases i <;> norm_num [third] <;> first | rfl | (ring_nf <;> rfl)
))

end QSym.Distribution.JointRegion
