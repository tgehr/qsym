import QSym.UniformLaw
import QSym.MarkedSpline
import QSym.DistributionWeightedSquare
import QSym.DistributionRatio

/-! Integrating affine, squared and rounded images of a uniform draw. The
kernel must be defined *everywhere*, including the cut points. We may ignore
the endpoints of a segment only after reducing to ordinary real integrals. -/
namespace QSym.Distribution

/-- Conditional law tested against all bounded measurable observations.
The positive evidence is the mass of the original, unconditioned law. -/
def BoundedNormalized (a b : Option (D ℝ)) : Prop :=
  ∃ z : ℝ, 0 < z ∧ massValue a = some z ∧ BoundedEq (scaleValue (some z⁻¹) a) b

def MarkedBoundedNormalized (a b : Option (D (D ℝ))) : Prop :=
  ∃ z : ℝ, 0 < z ∧ massValue a = some z ∧ MarkedBoundedEq (scaleValue (some z⁻¹) a) b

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

theorem on_interval (hab : a ≤ b) {g : ℝ → ℝ}
    (he : EqOn (test k f) g (Ioo a b)) (hi : IntervalIntegrable g volume a b)
    {d : D α} (hd : integrate d (fun y => some (f y)) = some (w * ∫ x in a..b, g x)) :
    Piece k f w a b d := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hab] at hi
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioo_of_le hab).mpr
    (hi.congr_fun he.symm measurableSet_Ioo), ?_⟩
  rw [hd, intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo, setIntegral_congr_fun measurableSet_Ioo he]

def unscale : Option (D α) → Option (D α)
  | some (.scale _ d) => some d
  | _ => none

/-- A constant likelihood on a cell moves into the source weight. The
inner rule still checks the actual image on the entire open interval. -/
theorem weight (r : ℝ) (hab : a ≤ b) {d : D α}
    (hk : ∀ x, a < x → x < b → ∃ y, k x = some (.scale r (.dirac y)))
    (piece : Piece (fun x => unscale (k x)) f (w*r) a b d) : Piece k f w a b d := by
  refine on_interval hab ?_ (piece.1.const_mul r) ?_
  · intro x hx
    obtain ⟨y,hy⟩ := hk x hx.1 hx.2
    unfold test
    dsimp only
    rw [hy]
    rfl
  · rw [piece.2, intervalIntegral.integral_const_mul, mul_assoc]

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
  exact on_interval hab he hi hd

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

def Outcome (v : Option (D α)) : Prop :=
  v = some .zero ∨ (∃ y, v = some (.dirac y)) ∨ ∃ r y, v = some (.scale r (.dirac y))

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
  rcases hk x with h | ⟨y,h⟩ | ⟨r,y,h⟩ <;> rw [h] <;> rfl

theorem normalize (z : ℝ) (hz : 0 < z) (x y : Option ℝ)
    (h : x = Value.mul (some z) y) : Value.mul (some z⁻¹) x = y := by
  rw [h]
  cases y <;> simp [Value.mul, hz.ne']

theorem report (a b z : ℝ) {p : ℝ → Option ℝ} {k : ℝ → Option (D ℝ)} {d : D ℝ}
    (hz : 0 < z) (hab : a < b) (hp : ∀ x, p x = some (pdf a b x)) (hk : Total k)
    (pieces : ∀ f, Probe f → (∀ s : ℝ, Probe (fun x => f (GraphFibre.square x+s))) →
      Piece k f (z⁻¹ * (b-a)⁻¹) a b d)
    (hm : integrate d (fun _ => some 1) = some 1) :
    BoundedNormalized (GraphFibre.realBindValue (weightValue (some p) lebesgueValue) (some k)) (some d) := by
  refine ⟨z, hz, ?_, ?_⟩
  · unfold massValue
    rw [GraphFibre.realBind_total, evaluate hz hab hp hk (pieces (fun _ => 1)
      (continuous_const.intervalIntegrable (μ := volume))
      (fun _ => continuous_const.intervalIntegrable (μ := volume))), hm]
    simp [Value.mul]
  · intro f hf hb
    change Value.mul (some z⁻¹) _ = _
    exact normalize z hz _ _
      ((GraphFibre.realBind_total (weightValue (some p) lebesgueValue) (some k) f).trans
        (evaluate hz hab hp hk (pieces f (bounded hf hb)
          (fun s => bounded (hf.comp ((measurable_id.pow_const 2).add measurable_const)) (by
            obtain ⟨C,hC⟩ := hb
            exact ⟨C,fun x => hC _⟩)))))

theorem report_mean (a b z : ℝ) {p : ℝ → Option ℝ} {k : ℝ → Option (D ℝ)} (d : D ℝ) {v : ℝ}
    (hz : 0 < z) (hab : a < b) (hp : ∀ x, p x = some (pdf a b x)) (hk : Total k)
    (pieces : ∀ f, Probe f → (∀ s : ℝ, Probe (fun x => f (GraphFibre.square x+s))) →
      Piece k f (z⁻¹ * (b-a)⁻¹) a b d)
    (hm : integrate d (fun _ => some 1) = some 1)
    (hv : integrate d (fun x => some x) = some v) :
    ConditionalMean (GraphFibre.realBindValue (weightValue (some p) lebesgueValue) (some k))
      (fun x => x) v := by
  refine ⟨z, hz, ?_, ?_⟩
  · unfold massValue
    rw [GraphFibre.realBind_total, evaluate hz hab hp hk (pieces (fun _ => 1)
      (continuous_const.intervalIntegrable (μ := volume))
      (fun _ => continuous_const.intervalIntegrable (μ := volume))), hm]
    simp [Value.mul]
  · rw [GraphFibre.realBind_total, evaluate hz hab hp hk (pieces (fun x => x)
      (continuous_id.intervalIntegrable (μ := volume))
      (fun s => ((continuous_id.pow 2).add continuous_const).intervalIntegrable (μ := volume))), hv]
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


/-- Successful markers are total single points. Excluding zero markers
here is essential since the error probability in this report is zero. -/
def Success (m : Option (D (D α))) : Prop := ∃ y, m = some (.dirac (.dirac y))

def project : Option (D (D α)) → Option (D α)
  | some (.dirac d) => some d
  | _ => none

private theorem pairing {β : Type} (d : Option (D α)) (p : α → Option (D β))
    (f : β → Option ℝ) :
    ((bindValue d (some p)).bind fun a => integrate a f) =
      (d.bind fun a => integrate a (fun x => (p x).bind fun b => integrate b f)) := by
  cases d with
  | none => rfl
  | some d => exact integrate_bind d p f

variable {m : ℝ → Option (D (D α))} {r : Option (D ℝ)}

theorem observe (hm : ∀ x, Success (m x)) (f : D α → Option ℝ) (g : α → ℝ)
    (hfg : ∀ y, f (.dirac y) = some (g y)) :
    ((bindValue r (some m)).bind fun a => integrate a f) =
      ((bindValue r (some fun x => project (m x))).bind
        fun a => integrate a (fun y => some (g y))) := by
  rw [pairing, pairing]
  congr 1
  funext a
  congr 1
  funext x
  obtain ⟨y,hy⟩ := hm x
  rw [hy]
  exact hfg y

theorem checked {e : Option (D α)} (hm : ∀ x, Success (m x))
    (he : Normalized (bindValue r (some fun x => project (m x))) e) :
    Normalized (bindValue r (some m)) (withFailure e 0) := by
  obtain ⟨z,hz,ht,h⟩ := he
  refine ⟨z,hz,(observe hm _ (fun _ => 1) (fun _ => rfl)).trans ht,?_⟩
  intro f
  rw [integrate_scaleValue, observe hm _ (fun x => f (.dirac x)) (fun _ => rfl),
      withFailure, integrate_addValue, pairing e]
  have hp := h (fun x => f (.dirac x))
  rw [integrate_scaleValue] at hp
  rw [hp]
  change _ = Value.add _ (some (0 * f .zero))
  rw [zero_mul, Value.add_zero_right]
  rfl

theorem checked_mean {g : α → ℝ} {v : ℝ} (hm : ∀ x, Success (m x))
    (he : ConditionalMean (bindValue r (some fun x => project (m x))) g v) :
    ConditionalMean (bindValue (bindValue r (some m)) (some some)) g v := by
  have h (f : α → ℝ) :
      ((bindValue (bindValue r (some m)) (some some)).bind
        fun d => integrate d (fun x => some (f x))) =
      ((bindValue r (some fun x => project (m x))).bind
        fun d => integrate d (fun x => some (f x))) := by
    rw [pairing]
    exact observe hm _ f (fun _ => rfl)
  obtain ⟨z,hz,ht,hg⟩ := he
  exact ⟨z,hz,(h (fun _ => 1)).trans ht, (h g).trans hg⟩

theorem marks {m : ℝ → Option (D (D ℝ))} (hm : ∀ x, Success (m x)) :
    Marks (bindValue r (some m)) (GraphFibre.realBindValue r (some fun x => project (m x))) := by
  apply Marks.step
  intro x
  obtain ⟨y,hy⟩ := hm x
  rw [hy]
  exact Marks.point y

theorem checked_real {m : ℝ → Option (D (D ℝ))} {e : Option (D ℝ)} (hm : ∀ x, Success (m x))
    (he : BoundedNormalized (GraphFibre.realBindValue r (some fun x => project (m x))) e) :
    MarkedBoundedNormalized (bindValue r (some m)) (withFailure e 0) := by
  have hm' := marks (r := r) hm
  obtain ⟨z,hz,ht,h⟩ := he
  refine ⟨z,hz,(hm' _ (fun _ => 1) (fun _ => rfl)).trans ht,?_⟩
  intro f hf hb
  rw [integrate_scaleValue, hm' _ (fun x => f (.dirac x)) (fun _ => rfl), Marks.with_failure_zero]
  have hp := h (fun x => f (.dirac x)) hf hb
  rw [integrate_scaleValue] at hp
  exact hp

theorem checked_real_mean {m : ℝ → Option (D (D ℝ))} {v : ℝ} (hm : ∀ x, Success (m x))
    (he : ConditionalMean (GraphFibre.realBindValue r (some fun x => project (m x))) (fun x => x) v) :
    ConditionalMean (bindValue (bindValue r (some m)) (some some)) (fun x => x) v :=
  (marks hm).mean he

theorem mask_value {β : Type} [Zero β] (b : Bool) (x : β) :
    Value.mask (some b) (some x) = some (if b then x else 0) := by
  cases b <;> rfl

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


/-- A squared affine coordinate has one or two regular inverse sheets.
The value of the density at the critical point is immaterial to total
terminal tests. This is not a rewrite of the source's densityAt node. -/
def shiftedSquare (p a b s : ℝ) : D ℝ :=
  .scale p (.density (fun y => some (GraphFibre.weightedSquareDensity (pdf a b) (y-s))) some)

abbrev squared (p a b : ℝ) : D ℝ := shiftedSquare p a b 0

theorem squared_pair {u v s : ℝ} (huv : u ≤ v) (p : ℝ) (f : ℝ → ℝ) :
    integrate (shiftedSquare p u v s) (fun y => some (f y)) =
      integrate (slab p u v) (fun y => some (f (GraphFibre.square y+s))) := by
  have hn (x : ℝ) : 0 ≤ pdf u v x := by
    by_cases hx : x ∈ Icc u v
    · simpa [pdf, hx] using inv_nonneg.mpr (sub_nonneg.mpr huv)
    · simp [pdf, hx]
  change Value.mul (some p) (partialIntegral volume (fun y =>
    some (GraphFibre.weightedSquareDensity (pdf u v) (y-s) * f y))) =
      Value.mul (some p) (partialIntegral volume (fun x =>
        some (pdf u v x * f (GraphFibre.square x+s))))
  have shift := StepSource.partialIntegral_translate s (fun y =>
    some (GraphFibre.weightedSquareDensity (pdf u v) (y-s) * f y))
  simp only [add_sub_cancel_right] at shift
  rw [GraphFibre.weighted_square_integral _ (measurable u v)
    (fun x => mul_nonneg (hn _) (hn _)) (fun x => f (x+s)), shift]

theorem affine_square (c d : ℝ) {p u v s : ℝ} {k : ℝ → Option (D ℝ)} {f : ℝ → ℝ}
    (hf : ∀ t : ℝ, Probe (fun x => f (GraphFibre.square x+t))) (hab : a ≤ b) (hc : c ≠ 0) (huv : u ≤ v)
    (image : (u = c*a+d ∧ v = c*b+d ∧ p * (v-u)⁻¹ = w * c⁻¹) ∨
             (v = c*a+d ∧ u = c*b+d ∧ p * (v-u)⁻¹ = -(w * c⁻¹)))
    (hk : ∀ x, a < x → x < b → k x = some (.dirac ((c*x+d)^2+s))) :
    Piece k f w a b (shiftedSquare p u v s) := by
  have h := affine (k := fun x => some (.dirac (c*x+d)))
    c d (hf s) hab hc huv image (fun _ _ _ => rfl)
  apply segment (g := fun x => (c*x+d)^2+s) hab hk h.1
  rw [squared_pair huv]
  exact h.2

theorem squared_mass (a b p s : ℝ) (hab : a < b) :
    integrate (shiftedSquare p a b s) (fun _ => some 1) = some p := by
  rw [squared_pair hab.le, slab_mass _ _ _ hab]

theorem squared_moment (a b p s : ℝ) (hab : a < b) :
    integrate (shiftedSquare p a b s) (fun x => some x) = some (p * ((a*a+a*b+b*b)/3+s)) := by
  rw [squared_pair (f := fun x => x) hab.le,
    slab_pair (f := fun x => GraphFibre.square x+s) hab.le
      (((continuous_id.pow 2).add continuous_const).intervalIntegrable (μ := volume))]
  simp only [GraphFibre.square]
  rw [intervalIntegral.integral_add (f := fun x : ℝ => x^2)
    ((continuous_id.pow 2).intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _),
    integral_pow, intervalIntegral.integral_const, smul_eq_mul]
  congr 1
  have := sub_ne_zero.mpr hab.ne'
  norm_num
  field_simp
  ring

theorem integrate_zero (f : α → Option ℝ) : integrate .zero f = some 0 := rfl

theorem integrate_add (f : α → Option ℝ) (d e : D α) :
    integrate (.add d e) f = Value.add (integrate d f) (integrate e f) := rfl

theorem integrate_atom (f : α → Option ℝ) (p : ℝ) (y : α) :
    integrate (atom p y) f = Value.mul (some p) (f y) := rfl

macro "qsym_partition_moment" : tactic => `(tactic| (
  simp (disch := norm_num) only [massValue, Option.some_bind, integrate_zero, integrate_add, integrate_atom,
    slab_mass, slab_moment, squared, squared_mass, squared_moment, Value.add, Value.mul]
  all_goals norm_num
))

macro "qsym_partition_domain" : tactic => `(tactic| (
  intro x
  norm_num [unscale, scaleValue, mask_value, Bool.cond_eq_ite, project, zeroValue, Functions.powRN, Function2.apply, Binding.conditionalValue, Functions.castQR, Functions.castZQ, Functions.castNZ,
    Functions.addZ, Functions.mulZ, Functions.floorR, Functions.ceilR, Function2.apply,
    Function1.apply, Value.lt, Value.le, both, either, Value.not, Value.nonzero,
    Tensor.pairValue, Tensor.consValue, Tensor.nilValue]
  all_goals try split_ifs
  all_goals first
    | exact Or.inl rfl
    | exact Or.inr (Or.inl ⟨_, rfl⟩)
    | exact Or.inr (Or.inr ⟨_, _, rfl⟩)
))

macro "qsym_partition_leaf" : tactic => `(tactic| (
  intro x hx hy
  norm_num [unscale, scaleValue, mask_value, Bool.cond_eq_ite, project, zeroValue, Functions.powRN, Function2.apply, Binding.conditionalValue, Functions.castQR, Functions.castZQ, Functions.castNZ,
    Function1.apply, Value.lt, Value.le, both, either, Value.not, Value.nonzero,
    Tensor.pairValue, Tensor.consValue, Tensor.nilValue]
  all_goals try split_ifs
  all_goals first
    | (intros; linarith)
    | (solve | ring)
    | (simp; solve | ring)
    | (simp; intros; linarith)
    | (constructor <;> linarith)
    | (left; linarith)
    -- A false interval mask on the inside of its open cell leaves
    -- the negation of a conjunction, not a single linear inequality.
    | (exfalso; rename_i h; exact h ⟨by linarith, by linarith⟩)
    | (right; linarith)
))

macro "qsym_partition_integer " x:ident : tactic => `(tactic| (
  apply point (by norm_num) (by norm_num)
  intro $x hx hy
  norm_num [unscale, scaleValue, mask_value, Bool.cond_eq_ite, project, Binding.conditionalValue, Functions.castQR, Functions.castZQ, Functions.castNZ,
    Functions.addZ, Functions.mulZ, Functions.floorR, Functions.ceilR, Function2.apply,
    Function1.apply, Value.lt, Value.le, both, either, Value.not, Value.nonzero,
    Tensor.pairValue, Tensor.consValue, Tensor.nilValue]
  try split_ifs
  all_goals try linarith
  all_goals ring_nf
))

macro "qsym_partition_floor " x:ident c:term:max d:term:max n:term:max : tactic => `(tactic| (
  have h : Int.floor (($c : ℝ) * $x + $d) = ($n : ℤ) := by
    apply Int.floor_eq_iff.mpr
    constructor <;> norm_num <;> linarith
  ring_nf at h
  try rewrite [h]
))

macro "qsym_partition_ceil " x:ident c:term:max d:term:max n:term:max : tactic => `(tactic| (
  have h : Int.ceil (($c : ℝ) * $x + $d) = ($n : ℤ) := by
    apply Int.ceil_eq_iff.mpr
    constructor <;> norm_num <;> linarith
  ring_nf at h
  try rewrite [h]
))

macro "qsym_partition_done" : tactic => `(tactic| (
  all_goals norm_num
  all_goals repeat' apply And.intro
  all_goals first
    | rfl
    | (solve | intros; linarith)
    | (funext i; fin_cases i <;> norm_num [Fin.cases, Fin.induction, Fin.induction.go] <;> intros <;> linarith)
))

macro "qsym_partition_weight " r:term:max : tactic => `(tactic| (
  apply weight $r (by norm_num)
  focus qsym_partition_leaf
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

macro "qsym_partition_square " c:term:max d:term:max : tactic => `(tactic| (
  apply affine_square $c $d (by assumption) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  focus qsym_partition_leaf
))

macro "qsym_partition_join " t:term:max : tactic => `(tactic| apply join $t)

macro "qsym_partition " a:term:max b:term:max z:term:max d:term:max : tactic => `(tactic| (
  qsym_uniform_eval
  try
    first | apply checked_real | apply checked_real_mean
    · intro x
      first
      | exact ⟨_, rfl⟩
      | unfold Success
        norm_num [Functions.castQR, Functions.castZQ, Functions.castNZ, Function1.apply]
  first
  | refine report $a $b $z (by norm_num) (by norm_num) ?_ ?_ ?_ (by qsym_partition_moment)
  | refine report_mean $a $b $z $d (by norm_num) (by norm_num) ?_ ?_ ?_ (by qsym_partition_moment) (by qsym_partition_moment)
  · qsym_uniform_weight $a $b
  · qsym_partition_domain
  intro f hf hs
))

open scoped QSym.Readable

theorem eval_mulZ {Γ} (ξ : Env) (ρ : Binding.Env Γ)
    (x y : Binding.Expr Γ (.scalar .integer)) :
    (x * y).eval ξ ρ = Functions.mulZ.apply (x.eval ξ ρ) (y.eval ξ ρ) := rfl

theorem eval_addZ {Γ} (ξ : Env) (ρ : Binding.Env Γ)
    (x y : Binding.Expr Γ (.scalar .integer)) :
    (x + y).eval ξ ρ = Functions.addZ.apply (x.eval ξ ρ) (y.eval ξ ρ) := rfl

macro "qsym_partition_discrete " a:term:max b:term:max z:term:max d:term:max : tactic => `(tactic| (
  qsym_uniform_eval
  try simp only [Readable.vector, Readable.nilV, Readable.consV, Readable.pair, eval_mulZ, eval_addZ, Binding.Expr.eval, Binding.Env.cons, Expr.eval,
    Convolution.eval_mul, Convolution.eval_add, Value.add, Value.mul]
  try
    first | refine checked (e := some $d) ?_ ?_ | refine checked_mean ?_ ?_
    · intro x
      norm_num [Functions.floorR, Functions.ceilR, Function1.apply, Functions.addZ, Functions.mulZ,
        Function2.apply, Functions.castQR, Functions.castZQ, Functions.castNZ]
      exact ⟨_, rfl⟩
  first
  | refine discrete $a $b $z (by norm_num) (by norm_num) ?_ ?_ ?_ (by qsym_partition_moment)
  | refine Normalized.mean (b := some $d) (discrete $a $b $z (by norm_num) (by norm_num) ?_ ?_ ?_
      (by qsym_partition_moment)) _ _ ?computed
    case computed => qsym_partition_moment
  · qsym_uniform_weight $a $b
  · qsym_partition_domain
  intro f
))

end
end Uniform.Partition
end QSym.Distribution
