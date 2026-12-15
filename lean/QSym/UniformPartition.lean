import QSym.UniformLaw

/-! Integrating a piecewise affine image of a uniform draw. We require the
kernel to be defined *everywhere*, including the cut points. We may ignore
the endpoints of a segment only after reducing to ordinary real integrals. -/
namespace QSym.Distribution

/-- Conditional law tested against all bounded measurable observations.
The positive evidence is the mass of the original, unconditioned law. -/
def BoundedNormalized (a b : Option (D ℝ)) : Prop :=
  ∃ z : ℝ, 0 < z ∧ massValue a = some z ∧ BoundedEq (scaleValue (some z⁻¹) a) b

namespace Uniform.Partition
noncomputable section
open MeasureTheory Set

variable {α : Type}

def test (k : ℝ → Option (D α)) (f : α → ℝ) (x : ℝ) : ℝ :=
  ((k x).bind fun d => integrate d (fun y => some (f y))).getD 0

/-- The density before the map is w on this interval. -/
def Piece (k : ℝ → Option (D α)) (f : α → ℝ) (w a b : ℝ) (d : D α) : Prop :=
  IntervalIntegrable (test k f) volume a b ∧
    integrate d (fun y => some (f y)) = some (w * ∫ x in a..b, test k f x)

def atom (p : ℝ) (x : α) : D α := .scale p (.dirac x)
def slab (p a b : ℝ) : D ℝ := .scale p (.density (fun x => some (pdf a b x)) some)

def Probe (f : ℝ → ℝ) : Prop := ∀ a b, IntervalIntegrable f volume a b

theorem bounded {f : ℝ → ℝ} (hf : Measurable f) (hb : ∃ C, ∀ x, ‖f x‖ ≤ C) :
    Probe f := by
  obtain ⟨C,hC⟩ := hb
  intro a b
  rw [intervalIntegrable_iff']
  exact Measure.integrableOn_of_bounded measure_Icc_lt_top.ne hf.aestronglyMeasurable
    (Filter.Eventually.of_forall hC)

theorem pdf_int {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ} (hi : IntervalIntegrable f volume a b) :
    Integrable (fun x => pdf a b x * f x) := by
  rw [intervalIntegrable_iff', uIcc_of_le hab] at hi
  unfold pdf
  simp_rw [← indicator_mul_left]
  exact (integrable_indicator_iff measurableSet_Icc).mpr (hi.const_mul _)

theorem slab_pair {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ} (hf : Probe f) (p : ℝ) :
    integrate (slab p a b) (fun y => some (f y)) =
      some (p * (b-a)⁻¹ * ∫ y in a..b, f y) := by
  change Value.mul (some p) (partialIntegral volume (fun x => some (pdf a b x * f x))) = _
  rw [Convolution.partial_of_integrable (pdf_int hab (hf a b)), pairing hab, mul_assoc]
  rfl

variable {k : ℝ → Option (D α)} {f : α → ℝ} {w a b : ℝ}

theorem join (t : ℝ) {d e : D α} (hd : Piece k f w a t d) (he : Piece k f w t b e) :
    Piece k f w a b (.add d e) := by
  refine ⟨hd.1.trans he.1, ?_⟩
  rw [integrate, hd.2, he.2,
    ← intervalIntegral.integral_add_adjacent_intervals hd.1 he.1, mul_add]
  rfl

theorem segment (hab : a ≤ b) {g : ℝ → α}
    (hk : ∀ x, a < x → x < b → k x = some (.dirac (g x)))
    (hi : IntervalIntegrable (fun x => f (g x)) volume a b)
    {d : D α} (hd : integrate d (fun y => some (f y)) = some (w * ∫ x in a..b, f (g x))) :
    Piece k f w a b d := by
  have he : EqOn (test k f) (fun x => f (g x)) (Ioo a b) := by
    intro x hx
    unfold test
    rw [hk x hx.1 hx.2]
    rfl
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hab] at hi
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioo_of_le hab).mpr
    (hi.congr_fun he.symm measurableSet_Ioo), ?_⟩
  rw [hd, intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo, setIntegral_congr_fun measurableSet_Ioo he]

theorem point {p : ℝ} {y : α} (hab : a ≤ b) (hp : p = w * (b-a))
    (hk : ∀ x, a < x → x < b → k x = some (.dirac y)) :
    Piece k f w a b (atom p y) := by
  apply segment (g := fun _ => y) hab hk intervalIntegrable_const
  rw [intervalIntegral.integral_const, smul_eq_mul, ← mul_assoc, ← hp]
  rfl

theorem affine (c d : ℝ) {p u v : ℝ} {k : ℝ → Option (D ℝ)} {f : ℝ → ℝ}
    (hf : Probe f) (hab : a ≤ b) (hc : c ≠ 0) (huv : u ≤ v)
    (image : (u = c*a+d ∧ v = c*b+d ∧ p * (v-u)⁻¹ = w * c⁻¹) ∨
             (v = c*a+d ∧ u = c*b+d ∧ p * (v-u)⁻¹ = -(w * c⁻¹)))
    (hk : ∀ x, a < x → x < b → k x = some (.dirac (c*x+d))) :
    Piece k f w a b (slab p u v) := by
  apply segment (g := fun x => c*x+d) hab hk
  · have hi := ((hf (c*a+d) (c*b+d)).comp_add_right d).comp_mul_left c
    simpa only [add_sub_cancel_right, mul_div_cancel_left₀ _ hc] using hi
  rw [slab_pair huv hf, intervalIntegral.integral_comp_mul_add f hc d, smul_eq_mul, ← mul_assoc]
  rcases image with ⟨hu,hv,hp⟩ | ⟨hv,hu,hp⟩
  · rw [hp, hu, hv]
  · rw [hp, hu, hv, intervalIntegral.integral_symm (c*b+d) (c*a+d), neg_mul, mul_neg]

theorem reject {f : α → ℝ} (hab : a ≤ b)
    (hk : ∀ x, a < x → x < b → k x = some .zero) :
    Piece k f w a b .zero := by
  have he : EqOn (test k f) (fun _ => (0 : ℝ)) (Ioo a b) := by
    intro x hx
    unfold test
    rw [hk x hx.1 hx.2]
    rfl
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioo_of_le hab).mpr
    ((integrableOn_const.mpr (Or.inl rfl)).congr_fun he.symm measurableSet_Ioo), ?_⟩
  rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo,
    setIntegral_congr_fun measurableSet_Ioo he]
  simp [integrate]

def Outcome (v : Option (D α)) : Prop := v = some .zero ∨ ∃ y, v = some (.dirac y)

def Total (k : ℝ → Option (D α)) : Prop := ∀ x, Outcome (k x)

theorem evaluate {q : ℝ → Option ℝ} {z : ℝ} (hz : 0 < z) (hab : a < b)
    (hp : ∀ x, q x = some (pdf a b x)) (hk : Total k) {d : D α}
    (piece : Piece k f (z⁻¹ * (b-a)⁻¹) a b d) :
    ((bindValue (weightValue (some q) lebesgueValue) (some k)).bind
      fun t => integrate t (fun x => some (f x))) =
      Value.mul (some z) (integrate d (fun x => some (f x))) := by
  rw [Convolution.weight_law hp, piece.2]
  change _ = some (z * (z⁻¹ * (b-a)⁻¹ * _))
  rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hz.ne', one_mul, ← pairing hab.le,
    ← Convolution.partial_of_integrable (pdf_int hab.le piece.1)]
  change partialIntegral volume (fun x =>
    integrate ((scaleValue (some (pdf a b x)) (k x)).getD .invalid) (fun y => some (f y))) = _
  apply congrArg (partialIntegral volume)
  funext x
  unfold test
  rcases hk x with h | ⟨y,h⟩ <;> rw [h] <;> rfl

theorem normalize (z : ℝ) (hz : 0 < z) (x y : Option ℝ)
    (h : x = Value.mul (some z) y) : Value.mul (some z⁻¹) x = y := by
  rw [h]
  cases y <;> simp [Value.mul, hz.ne']

theorem report (a b z : ℝ) {p : ℝ → Option ℝ} {k : ℝ → Option (D ℝ)} {d : D ℝ}
    (hz : 0 < z) (hab : a < b) (hp : ∀ x, p x = some (pdf a b x)) (hk : Total k)
    (pieces : ∀ f, Probe f → Piece k f (z⁻¹ * (b-a)⁻¹) a b d)
    (hm : integrate d (fun _ => some 1) = some 1) :
    BoundedNormalized (GraphFibre.realBindValue (weightValue (some p) lebesgueValue) (some k)) (some d) := by
  refine ⟨z, hz, ?_, ?_⟩
  · unfold massValue
    rw [GraphFibre.realBind_total, evaluate hz hab hp hk (pieces (fun _ => 1)
      (continuous_const.intervalIntegrable (μ := volume))), hm]
    simp [Value.mul]
  · intro f hf hb
    change Value.mul (some z⁻¹) _ = _
    exact normalize z hz _ _
      ((GraphFibre.realBind_total (weightValue (some p) lebesgueValue) (some k) f).trans
        (evaluate hz hab hp hk (pieces f (bounded hf hb))))

theorem report_mean (a b z : ℝ) {p : ℝ → Option ℝ} {k : ℝ → Option (D ℝ)} (d : D ℝ) {v : ℝ}
    (hz : 0 < z) (hab : a < b) (hp : ∀ x, p x = some (pdf a b x)) (hk : Total k)
    (pieces : ∀ f, Probe f → Piece k f (z⁻¹ * (b-a)⁻¹) a b d)
    (hm : integrate d (fun _ => some 1) = some 1)
    (hv : integrate d (fun x => some x) = some v) :
    ConditionalMean (GraphFibre.realBindValue (weightValue (some p) lebesgueValue) (some k))
      (fun x => x) v := by
  refine ⟨z, hz, ?_, ?_⟩
  · unfold massValue
    rw [GraphFibre.realBind_total, evaluate hz hab hp hk (pieces (fun _ => 1)
      (continuous_const.intervalIntegrable (μ := volume))), hm]
    simp [Value.mul]
  · rw [GraphFibre.realBind_total, evaluate hz hab hp hk (pieces (fun x => x)
      (continuous_id.intervalIntegrable (μ := volume))), hv]
    rfl

theorem discrete (a b z : ℝ) {p : ℝ → Option ℝ} {k : ℝ → Option (D α)} {d : D α}
    (hz : 0 < z) (hab : a < b) (hp : ∀ x, p x = some (pdf a b x)) (hk : Total k)
    (pieces : ∀ f, Piece k f (z⁻¹ * (b-a)⁻¹) a b d)
    (hm : integrate d (fun _ => some 1) = some 1) :
    Normalized (bindValue (weightValue (some p) lebesgueValue) (some k)) (some d) := by
  refine ⟨z, hz, ?_, ?_⟩
  · unfold massValue
    rw [evaluate hz hab hp hk (pieces (fun _ => 1)), hm]
    simp [Value.mul]
  intro f
  change Value.mul (some z⁻¹) _ = _
  exact normalize z hz _ _ (evaluate hz hab hp hk (pieces f))

theorem both (a b : Bool) : Value.and (some a) (some b) = some (a && b) := by
  cases a <;> rfl

theorem either (a b : Bool) : Value.or (some a) (some b) = some (a || b) := by
  cases a <;> rfl

theorem slab_mass (a b p : ℝ) (hab : a < b) :
    integrate (slab p a b) (fun _ => some 1) = some p := by
  change Value.mul (some p) (massValue (Convolution.law (pdf a b))) = _
  rw [mass_one hab]
  simp [Value.mul]

theorem slab_moment (a b p : ℝ) (hab : a < b) :
    integrate (slab p a b) (fun x => some x) = some (p * ((a+b)/2)) := by
  rw [slab_pair (f := fun y => y) hab.le (continuous_id.intervalIntegrable (μ := volume)), integral_id]
  congr 1
  have := sub_ne_zero.mpr hab.ne'
  field_simp
  ring

theorem integrate_zero (f : α → Option ℝ) : integrate .zero f = some 0 := rfl

theorem integrate_add (f : α → Option ℝ) (d e : D α) :
    integrate (.add d e) f = Value.add (integrate d f) (integrate e f) := rfl

theorem integrate_atom (f : α → Option ℝ) (p : ℝ) (y : α) :
    integrate (atom p y) f = Value.mul (some p) (f y) := rfl

macro "qsym_partition_moment" : tactic => `(tactic| (
  simp (disch := norm_num) only [massValue, Option.some_bind, integrate_zero, integrate_add, integrate_atom,
    slab_mass, slab_moment, Value.add, Value.mul]
  all_goals norm_num
))

macro "qsym_partition_domain" : tactic => `(tactic| (
  intro x
  norm_num [zeroValue, Binding.conditionalValue, Functions.castQR, Functions.castZQ, Functions.castNZ,
    Function1.apply, Value.lt, Value.le, both, either, Value.not]
  all_goals try split_ifs
  all_goals first | exact Or.inl rfl | exact Or.inr ⟨_, rfl⟩
))

macro "qsym_partition_leaf" : tactic => `(tactic| (
  intro x hx hy
  norm_num [zeroValue, Binding.conditionalValue, Functions.castQR, Functions.castZQ, Functions.castNZ,
    Function1.apply, Value.lt, Value.le, both, either, Value.not]
  all_goals try split_ifs
  all_goals first
    | (intros; linarith)
    | (simp; intros; linarith)
    | (constructor <;> linarith)
    | (left; linarith)
    | (right; linarith)
))

macro "qsym_partition_reject" : tactic => `(tactic| (
  apply reject (by norm_num)
  focus qsym_partition_leaf
))

macro "qsym_partition_point" : tactic => `(tactic| (
  apply point (by norm_num) (by norm_num)
  focus qsym_partition_leaf
))

macro "qsym_partition_affine " c:term:max d:term:max : tactic => `(tactic| (
  apply affine $c $d (by assumption) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  focus qsym_partition_leaf
))

macro "qsym_partition_join " t:term:max : tactic => `(tactic| apply join $t)

macro "qsym_partition " a:term:max b:term:max z:term:max d:term:max : tactic => `(tactic| (
  qsym_uniform_eval
  first
  | refine report $a $b $z (by norm_num) (by norm_num) ?_ ?_ ?_ (by qsym_partition_moment)
  | refine report_mean $a $b $z $d (by norm_num) (by norm_num) ?_ ?_ ?_ (by qsym_partition_moment) (by qsym_partition_moment)
  · qsym_uniform_weight $a $b
  · qsym_partition_domain
  intro f hf
))

macro "qsym_partition_discrete " a:term:max b:term:max z:term:max d:term:max : tactic => `(tactic| (
  qsym_uniform_eval
  first
  | refine discrete $a $b $z (by norm_num) (by norm_num) ?_ ?_ ?_ (by qsym_partition_moment)
  | refine Normalized.mean (b := some $d) (discrete $a $b $z (by norm_num) (by norm_num) ?_ ?_ ?_
      (by qsym_partition_moment)) _ _ (by qsym_partition_moment)
  · qsym_uniform_weight $a $b
  · qsym_partition_domain
  intro f
))

end
end Uniform.Partition
end QSym.Distribution
