import QSym.UniformLaw
import QSym.DistributionBindObservation

/-! Change of variables for independent uniform coordinates. This is a
terminal result on bounded measurable probes. The order of integrations
in a partial source program is unchanged. -/
noncomputable section
namespace QSym.Distribution
open MeasureTheory Set

/-- A normalized density with respect to joint Lebesgue measure. -/
def JointDensity {n : ℕ} (d : Option (D (Fin n → ℝ))) (p : (Fin n → ℝ) → ℝ) : Prop :=
  massValue d = some 1 ∧
  ∀ f : (Fin n → ℝ) → ℝ, Measurable f → (∃ C, ∀ x, ‖f x‖ ≤ C) →
    (d.bind fun m => integrate m (fun x => some (f x))) = some (∫ x, p x * f x)

namespace JointAffine

abbrev V (n : ℕ) := Fin n → ℝ
abbrev unit := (volume : Measure ℝ).restrict (Icc 0 1)
abbrev cube (n : ℕ) := Measure.pi fun _ : Fin n => unit

theorem unit_mass : unit univ = 1 := by simp [unit]
theorem cube_mass (n : ℕ) : cube n univ = 1 := by
  simp [cube, Measure.pi_univ, unit_mass]

variable {n : ℕ} {α : Type} [MeasurableSpace α]

def Model (d : Option (D α)) (g : V n → α) : Prop :=
  Measurable g → ∀ f : α → ℝ, Measurable f → (∃ C, ∀ x, ‖f x‖ ≤ C) →
    (d.bind fun m => integrate m (fun x => some (f x))) = some (∫ x, f (g x) ∂cube n)

theorem point {x : α} {g : V 0 → α} (h : x = g 0) :
    Model (some (.dirac x)) g := by
  intro _ f _ _
  have eq : (fun v => f (g v)) = fun _ => f x := by
    funext v
    rw [Subsingleton.elim v (0 : V 0), h]
  rw [eq, integral_const, Measure.real, cube_mass, ENNReal.toReal_one, one_smul]
  rfl

theorem identity {d : Option (D α)} {g : V n → α} (h : Model d g) :
    Model (bindValue d (some fun x => some (.dirac x))) g := by
  intro mg f mf bf
  refine Eq.trans ?_ (h mg f mf bf)
  cases d with
  | none => rfl
  | some d => exact integrate_bind d (fun x => some (.dirac x)) (fun x => some (f x))

private theorem split (F : V (n+1) → ℝ) (m : Measurable F)
    (b : ∃ C, ∀ x, ‖F x‖ ≤ C) :
    (∫ v, F v ∂cube (n+1)) = ∫ x, ∫ y, F (Fin.cons x y) ∂cube n ∂unit := by
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0).symm
  have p : MeasurePreserving e (unit.prod (cube n)) (cube (n+1)) :=
    (measurePreserving_piFinSuccAbove (α := fun _ : Fin (n+1) => ℝ) (fun _ => unit) 0).symm
  have hi : Integrable (fun z => F (e z)) (unit.prod (cube n)) := by
    obtain ⟨C,hC⟩ := b
    exact (integrable_const C).mono' (m.comp e.measurable).aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => hC _)
  rw [← p.integral_comp' F, integral_prod _ hi]
  simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Fin.insertNth_zero]

theorem score_draw (a b : ℝ) (hab : a < b)
    {p : ℝ → Option ℝ} {k : ℝ → Option (D α)} (f : α → ℝ)
    (F : V (n+1) → ℝ) (m : Measurable F) (bd : ∃ C, ∀ x, ‖F x‖ ≤ C)
    (hp : ∀ x, p x = some (Uniform.pdf a b x))
    (step : ∀ x, ((k x).bind fun d => integrate d (fun z => some (f z))) =
      some (∫ y, F (Fin.cons ((x-a)/(b-a)) y) ∂cube n)) :
    ((bindValue (weightValue (some p) lebesgueValue) (some k)).bind fun d =>
      integrate d (fun z => some (f z))) = some (∫ x, F x ∂cube (n+1)) := by
  rw [Convolution.weight_law hp]
  let G (x : ℝ) (y : V n) := F (Fin.cons ((x-a)/(b-a)) y)
  let H (x : ℝ) := ∫ y, G x y ∂cube n
  have mc : Measurable (fun z : ℝ × V n => (Fin.cons ((z.1-a)/(b-a)) z.2 : V (n+1))) := by
    apply measurable_pi_lambda
    intro i
    cases i using Fin.cases with
    | zero => simp only [Fin.cons_zero]; fun_prop
    | succ i => simp only [Fin.cons_succ]; fun_prop
  have mG : Measurable (Function.uncurry G) := m.comp mc
  have mH : Measurable H := mG.stronglyMeasurable.integral_prod_right.measurable
  have iH : Integrable (fun x => Uniform.pdf a b x * H x) := by
    obtain ⟨C,hC⟩ := bd
    have h : ∀ x, ‖H x‖ ≤ C := by
      intro x
      have t := norm_integral_le_of_norm_le_const (μ := cube n) (f := G x)
        (Filter.Eventually.of_forall fun y => hC _)
      simpa [H, Measure.real, cube_mass] using t
    exact ((Uniform.integrable a b).bdd_mul mH.aestronglyMeasurable ⟨C,h⟩).congr
      (Filter.Eventually.of_forall fun x => mul_comm _ _)
  change ((Distribution.bind (.density (fun x => some (Uniform.pdf a b x)) some) k).bind _) = _
  rw [integrate_bind]
  have eq (x : ℝ) : ((k x).bind fun d => integrate d (fun z => some (f z))) = some (H x) := step x
  simp_rw [eq]
  change partialIntegral volume (fun x => some (Uniform.pdf a b x * H x)) = _
  rw [Convolution.partial_of_integrable iH, Uniform.pairing hab.le,
      split F m bd]
  have nz := sub_ne_zero.mpr hab.ne'
  have e := intervalIntegral.integral_comp_mul_add (a:=0) (b:=1) H nz a
  simp only [mul_zero, zero_add, mul_one, sub_add_cancel, smul_eq_mul] at e
  rw [← e, intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
  congr 1
  unfold H G unit
  simp only [add_sub_cancel_right, mul_div_cancel_left₀ _ nz]


theorem draw (a b : ℝ) (hab : a < b)
    {p : ℝ → Option ℝ} {k : ℝ → Option (D α)} {g : V (n+1) → α}
    (hp : ∀ x, p x = some (Uniform.pdf a b x))
    (hk : ∀ x, Model (k x) (fun y => g (Fin.cons ((x-a)/(b-a)) y))) :
    Model (bindValue (weightValue (some p) lebesgueValue) (some k)) g := by
  intro mg f mf bf
  refine score_draw a b hab f (fun x => f (g x)) (mf.comp mg)
    (by obtain ⟨C,hC⟩ := bf; exact ⟨C,fun _ => hC _⟩) hp ?_
  have mc : Measurable (fun z : ℝ × V n => (Fin.cons ((z.1-a)/(b-a)) z.2 : V (n+1))) := by
    apply measurable_pi_lambda
    intro i
    cases i using Fin.cases with
    | zero => simp only [Fin.cons_zero]; fun_prop
    | succ i => simp only [Fin.cons_succ]; fun_prop
  intro x
  exact hk x (mg.comp (mc.comp (measurable_const.prodMk measurable_id))) f mf bf

/-- The certificate supplies an inverse and a determinant calculation.
The image can be translated, reflected and sheared. -/
theorem report (M : Matrix (Fin n) (Fin n) ℝ) (t : V n) (r : V n → V n)
    (c : ℝ) {d : Option (D (V n))}
    (det : M.det ≠ 0) (weight : |M.det⁻¹| = c) (mr : Measurable r)
    (back : ∀ x, r (M.mulVec x + t) = x)
    (source : Model d (fun x => M.mulVec x + t)) :
    JointDensity d ((r ⁻¹' Icc 0 1).indicator (fun _ => c)) := by
  let g : V n → V n := fun x => M.mulVec x + t
  have m : Measurable g :=
    ((Matrix.toLin' M).continuous_of_finiteDimensional.measurable).add measurable_const
  constructor
  · have h := source m (fun _ => 1) measurable_const ⟨1,fun _ => by simp⟩
    simpa only [integral_const, Measure.real, cube_mass, ENNReal.toReal_one, one_smul] using h
  intro f mf bf
  have hmap : Measure.map g volume = ENNReal.ofReal c • volume := by
    have h : g = (fun x => x + t) ∘ Matrix.toLin' M := rfl
    rw [h, ← Measure.map_map (show Measurable (fun x : V n => x + t) from measurable_id.add measurable_const)
      (Matrix.toLin' M).continuous_of_finiteDimensional.measurable,
      Real.map_matrix_volume_pi_eq_smul_volume_pi det, Measure.map_smul,
      map_add_right_eq_self, weight]
  have hset : g ⁻¹' (r ⁻¹' Icc 0 1) = (Icc 0 1 : Set (V n)) := by
    ext x
    simp only [mem_preimage, g, back]
  have hc : cube n = volume.restrict (Icc 0 1 : Set (V n)) := by
    rw [volume_pi, ← Set.pi_univ_Icc, Measure.restrict_pi_pi]
    rfl
  have ms : MeasurableSet (r ⁻¹' Icc 0 1) := mr measurableSet_Icc
  rw [source m f mf bf, hc, ← hset, ← setIntegral_map ms mf.aestronglyMeasurable m.aemeasurable,
    hmap, Measure.restrict_smul, integral_smul_measure, ENNReal.toReal_ofReal
      (show 0 ≤ c from weight ▸ abs_nonneg _), smul_eq_mul]
  simp_rw [← indicator_mul_left]
  rw [hset, integral_indicator ms, integral_const_mul]

end JointAffine
end QSym.Distribution

namespace QSym.Distribution.JointAffine
open Uniform MeasureTheory

theorem third {α : Type} (x : α) (xs : Fin 2 → α) :
    Matrix.vecCons x xs (2 : Fin 3) = xs 1 := rfl

macro "qsym_joint_affine " m:term:max t:term:max r:term:max c:term:max : tactic => `(tactic| (
  qsym_uniform_eval
  try simp only [Readable.vector, Readable.consV, Readable.nilV, Binding.Expr.eval, Expr.eval, Binding.Env.cons, Functions.castQR, Functions.castZQ, Functions.castNZ, Function1.apply, Value.mul, Value.add, Option.map_some, Option.some_bind, if_true]
  try qsym_uniform_eval
  try simp only [Functions.castQR, Functions.castNZ, Functions.castZQ, Function1.apply, if_true, Option.some_bind, Option.map_some]
  apply report $m $t $r $c
  · norm_num [third, Matrix.det_fin_two, Matrix.det_fin_three]
  · norm_num [third, Matrix.det_fin_two, Matrix.det_fin_three, abs_of_neg]
  · apply measurable_pi_lambda; intro i; fin_cases i <;> simp <;> fun_prop
  · intro x; funext i; fin_cases i <;>
      norm_num [third, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] <;> ring!
))

macro "qsym_joint_draw " x:ident a:term:max b:term:max : tactic => `(tactic| (
  apply draw $a $b (by norm_num)
  · qsym_uniform_weight $a $b
  intro $x:ident
))

macro "qsym_joint_point" : tactic => `(tactic| (
  try simp only [Tensor.consValue, Tensor.nilValue, Option.bind_some, Option.some_bind, Option.map_some]
  apply point
  funext i
  fin_cases i <;>
    norm_num [third, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Functions.castQR, Functions.castNZ,
      Functions.castZQ, Function1.apply, Tensor.consValue, Tensor.nilValue] <;> first | rfl | (ring! <;> rfl)
))

end QSym.Distribution.JointAffine
