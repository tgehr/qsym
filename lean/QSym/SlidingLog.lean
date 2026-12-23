import QSym.RecursionPick
import QSym.LogConvolution
import QSym.MixedConvolution

/-! A uniform summand averages a second density across a sliding interval.
A checked logarithm is a distinct terminal change of coordinates. -/
noncomputable section
namespace QSym.Distribution.SlidingLog
open MeasureTheory Set GraphFibre Convolution ImageDensity LogConvolution

def cumulative (a b x : ℝ) :=
  if Real.exp a < x then
    if x < Real.exp b then (Real.log x - a) / (b-a) else 1
  else 0

def lawPdf (l h a b : ℝ) := Uniform.average l h (cumulative a b)

theorem cdf {a b : ℝ} (hab : a < b) (z : ℝ) :
    (∫ x in Iic z, ray (Real.exp a) (Real.exp b) (b-a) x) = cumulative a b z := by
  have split : Iic z ∩ Icc (Real.exp a) (Real.exp b) = Icc (Real.exp a) (min z (Real.exp b)) := by
    ext x
    simp [le_min_iff, and_left_comm]
  simp only [ray, div_eq_mul_inv]
  rw [setIntegral_indicator measurableSet_Icc, split, integral_Icc_eq_integral_Ioc, cumulative]
  by_cases h : Real.exp a < z
  · have hh := lt_min h (Real.exp_lt_exp.mpr hab)
    rw [if_pos h, ← intervalIntegral.integral_of_le hh.le, intervalIntegral.integral_const_mul,
      integral_inv_of_pos (Real.exp_pos a) ((Real.exp_pos _).trans hh),
      Real.log_div ((Real.exp_pos _).trans hh).ne' (Real.exp_pos _).ne', Real.log_exp]
    by_cases h' : z < Real.exp b
    · rw [if_pos h', min_eq_left h'.le, div_eq_mul_inv, mul_comm]
    · rw [if_neg h', min_eq_right (not_lt.mp h'), Real.log_exp,
        inv_mul_cancel₀ (sub_pos.mpr hab).ne']
  · rw [if_neg h, Ioc_eq_empty (fun e => h (e.trans_le (min_le_left _ _))), setIntegral_empty]

theorem slide {l h a b : ℝ} (lh : l < h) (ab : a < b) (z : ℝ) :
    (∫ x, Uniform.pdf l h x * ray (Real.exp a) (Real.exp b) (b-a) (z-x)) = lawPdf l h a b z := by
  let p := ray (Real.exp a) (Real.exp b) (b-a)
  have hp := finite (Real.exp_pos a) (Real.exp b) (b-a)
  have hd : Disjoint (Iic (z-h)) (Ioc (z-h) (z-l)) :=
    Set.disjoint_left.mpr fun _ ha hb => (not_lt_of_ge ha) hb.1
  have he := setIntegral_union hd measurableSet_Ioc hp.integrableOn hp.integrableOn
  have le : z-h ≤ z-l := by linarith
  rw [Iic_union_Ioc_eq_Iic le, cdf ab, cdf ab] at he
  rw [Uniform.pairing lh.le (fun x => p (z-x)), intervalIntegral.integral_comp_sub_left,
    intervalIntegral.integral_of_le le, lawPdf, Uniform.average, he, add_sub_cancel_left]

theorem positive {l h a b : ℝ} (hl : 0 ≤ l) (lh : l < h) (x : ℝ) (hx : x ≤ 0) :
    lawPdf l h a b x = 0 := by
  have h₁ : ¬Real.exp a < x-l := by linarith [Real.exp_pos a]
  have h₂ : ¬Real.exp a < x-h := by linarith [Real.exp_pos a]
  simp [lawPdf, Uniform.average, cumulative, h₁, h₂]

theorem guarded {s : Option (D (D ℝ))} {d : Option (D ℝ)} {p : ℝ → ℝ}
    {k : D ℝ → Option (D (D ℝ))} (m : Marks s d) (rep : BoundedEq d (law p))
    (pos : ∀ x ≤ 0, p x = 0)
    (hk : ∀ x, k (.dirac x) = some (.dirac (if 0 < x then .dirac (Real.log x) else .zero))) :
    MarkedBoundedEq (bindValue s (some k)) (withFailure (law (logarithm p)) 0) := by
  intro f hf hb
  let t := fun x => f (if 0 < x then .dirac (Real.log x) else .zero)
  have mt : Measurable t := by
    unfold t
    simp_rw [apply_ite f]
    exact Measurable.ite measurableSet_Ioi (hf.comp Real.measurable_log) measurable_const
  have bt : ∃ C, ∀ x, ‖t x‖ ≤ C := by
    obtain ⟨C,hC⟩ := hb
    refine ⟨max C ‖f .zero‖, fun x => ?_⟩
    unfold t
    split
    · exact le_max_of_le_left (hC _)
    · exact le_max_right _ _
  have obs : ((bindValue s (some k)).bind fun a => integrate a (fun x => some (f x))) =
      (s.bind fun a => integrate a (fun y => (k y).bind fun e => integrate e (fun x => some (f x)))) := by
    cases s with
    | none => rfl
    | some d => exact integrate_bind d k _
  rw [Marks.with_failure_zero, obs]
  refine (m _ t (fun x => by rw [hk]; rfl)).trans ((rep t mt bt).trans ?_)
  refine Eq.trans ?_ (ImageDensity.log p (fun x hx => pos x hx.le) (fun x => f (.dirac x)))
  change pair p t = pair p _
  unfold pair
  apply congrArg (partialIntegral volume)
  funext x
  by_cases h : 0 < x
  · simp [t,h]
  · simp [pos x (not_lt.mp h)]

def shifted (a b : ℝ) := ray (Real.exp a) (Real.exp b) (b-a)

theorem box (l h : ℝ) {p : ℝ → Option ℝ} (lh : l < h)
    (hp : ∀ x, p x = some (Uniform.pdf l h x)) :
    Coordinate (weightValue (some p) lebesgueValue) id (Uniform.pdf l h) := by
  rw [weight_law hp]
  exact ⟨fun _ => rfl, Uniform.mass_one lh⟩

theorem convolve {l h a b : ℝ} (lh : l < h) (ab : a < b) :
    BoundedEq (sumLaw (Uniform.pdf l h) (shifted a b)) (law (lawPdf l h a b)) :=
  sum_eq_of_convolution (Uniform.integrable ..) (finite (Real.exp_pos _) _ _)
    (Uniform.measurable ..) (measurable ..) (slide lh ab)

theorem reverse {l h a b : ℝ} (lh : l < h) (ab : a < b) :
    BoundedEq (sumLaw (shifted a b) (Uniform.pdf l h)) (law (lawPdf l h a b)) :=
  sum_eq_of_convolution (finite (Real.exp_pos _) _ _) (Uniform.integrable ..)
    (measurable ..) (Uniform.measurable ..) (Convolution.swap (slide lh ab))

theorem unitRay {a b : ℝ} (ab : a < b) : massValue (law (shifted a b)) = some 1 := by
  exact (transport 1 0 ab one_ne_zero
    (by simpa using (min_eq_left ab.le).symm)
    (by simpa using (max_eq_right ab.le).symm)).unit (Uniform.mass_one ab)

theorem unit (l h a b : ℝ) (hl : 0 ≤ l) (lh : l < h) (ab : a < b) :
    massValue (law (logarithm (lawPdf l h a b))) = some 1 := by
  apply (ImageDensity.log _ (fun x hx => positive hl lh x hx.le)).unit
  rw [← (convolve lh ab).mass]
  exact sum_mass_one (Uniform.mass_one lh) (unitRay ab)

theorem checked (g j : ℝ → ℝ) (u v : ℝ → ℝ) {p q : Option (D ℝ)}
    {r : ℝ → ℝ} {row : ℝ → ℝ → Option (D (D ℝ))}
    {k : D ℝ → Option (D (D ℝ))} (pos : ∀ x ≤ 0, r x = 0)
    (left : Coordinate p g u) (right : Coordinate q j v) (hv : Integrable v)
    (conv : BoundedEq (sumLaw u v) (law r))
    (point : ∀ x y, row x y = some (.dirac (.dirac (g x + j y))))
    (hk : ∀ x, k (.dirac x) = some (.dirac (if 0 < x then .dirac (Real.log x) else .zero))) :
    MarkedBoundedEq (bindValue (bindValue p (some fun x =>
      bindValue q (some (row x)))) (some k))
      (withFailure (law (logarithm r)) 0) := by
  rw [show row = _ from funext (fun x => funext (point x))]
  have m := Marks.step p (fun x => Marks.step q (fun y => Marks.point (g x + j y)))
  exact guarded m (fun f hf hb => (independent left right hv f hf hb).trans (conv f hf hb))
    pos hk

def safe (x : ℝ) : Option (D (D ℝ)) :=
  some (.dirac (if 0 < x then .dirac (Real.log x) else .zero))

theorem inlined (g j : ℝ → ℝ) (u v : ℝ → ℝ) {p q : Option (D ℝ)}
    {r : ℝ → ℝ} {row : ℝ → ℝ → Option (D (D ℝ))}
    (pos : ∀ x ≤ 0, r x = 0)
    (left : Coordinate p g u) (right : Coordinate q j v) (hv : Integrable v)
    (conv : BoundedEq (sumLaw u v) (law r))
    (point : ∀ x y, row x y = safe (g x + j y)) :
    MarkedBoundedEq (bindValue p (some fun x => bindValue q (some (row x))))
      (withFailure (law (logarithm r)) 0) := by
  let k : D ℝ → Option (D (D ℝ)) := fun d => match d with
    | .dirac x => safe x
    | _ => some (.dirac .zero)
  have e := checked g j u v (k := k) pos left right hv conv
    (row := fun x y => some (.dirac (.dirac (g x + j y)))) (fun _ _ => rfl) (fun _ => rfl)
  simp_rw [bindValue_assoc] at e
  rw [show row = _ from funext (fun x => funext (point x))]
  exact e

macro "qsym_sliding_log " l:term:max h:term:max a:term:max b:term:max
    j:term:max : tactic => `(tactic| (
  qsym_uniform_eval
  first
  | refine checked id $j (Uniform.pdf $l $h) (shifted $a $b)
      (positive (l := $l) (h := $h) (a := $a) (b := $b) (by norm_num) (by norm_num))
      ?_ ?_ (finite (Real.exp_pos _) _ _) (convolve (by norm_num) (by norm_num)) ?_ ?_
  | refine inlined id $j (Uniform.pdf $l $h) (shifted $a $b)
      (positive (l := $l) (h := $h) (a := $a) (b := $b) (by norm_num) (by norm_num))
      ?_ ?_ (finite (Real.exp_pos _) _ _) (convolve (by norm_num) (by norm_num)) ?_
))

macro "qsym_sliding_reverse " l:term:max h:term:max a:term:max b:term:max
    g:term:max : tactic => `(tactic| (
  qsym_uniform_eval
  first
  | refine checked $g id (shifted $a $b) (Uniform.pdf $l $h)
      (positive (l := $l) (h := $h) (a := $a) (b := $b) (by norm_num) (by norm_num))
      ?_ ?_ (Uniform.integrable ..) (reverse (by norm_num) (by norm_num)) ?_ ?_
  | refine inlined $g id (shifted $a $b) (Uniform.pdf $l $h)
      (positive (l := $l) (h := $h) (a := $a) (b := $b) (by norm_num) (by norm_num))
      ?_ ?_ (Uniform.integrable ..) (reverse (by norm_num) (by norm_num)) ?_
))

macro "qsym_sliding_inline" : tactic => `(tactic| (
  intro x y
  norm_num [Functions.castQR, Functions.castZQ, Functions.castNZ, Function1.apply,
    Functions.logR, Functions.expR, Value.lt, Binding.conditionalValue, Value.add,
    Value.mul, safe, zeroValue]
  <;> ring_nf
  <;> split_ifs <;> simp_all
))

macro "qsym_sliding_box " l:term:max h:term:max : tactic => `(tactic| (
  refine box $l $h (by norm_num) ?_
  qsym_uniform_weight $l $h
))

macro "qsym_sliding_check" : tactic => `(tactic| (
  intro x
  by_cases h : 0 < x <;>
    norm_num [Functions.castQR, Functions.castZQ, Functions.castNZ, Function1.apply,
      Functions.logR, Value.lt, Binding.conditionalValue, Value.nonzero, Value.not,
      zeroValue, massValue, integrate, bindValue, Distribution.bind, h]
))

theorem nonpos {a b c d : ℝ} : ∀ x ≤ 0, LogConvolution.pdf a b c d x = 0 := by
  intro x hx
  have h : ¬(Real.exp a + Real.exp c < x ∧ x < Real.exp b + Real.exp d) :=
    fun t => (not_lt.mpr hx) ((add_pos (Real.exp_pos _) (Real.exp_pos _)).trans t.1)
  exact if_neg h

theorem pairLaw {a b c d : ℝ} (ab : a < b) (cd : c < d) :
    BoundedEq (sumLaw (shifted a b) (shifted c d)) (law (LogConvolution.pdf a b c d)) :=
  sum_eq_of_convolution (finite (Real.exp_pos _) _ _) (finite (Real.exp_pos _) _ _)
    (measurable ..) (measurable ..) (convolution (Real.exp_pos _) (Real.exp_lt_exp.mpr ab)
      (Real.exp_pos _) (Real.exp_lt_exp.mpr cd) (b-a) (d-c))

theorem outerUnit (a b c d : ℝ) (ab : a < b) (cd : c < d) :
    massValue (law (logarithm (LogConvolution.pdf a b c d))) = some 1 := by
  apply (ImageDensity.log _ (fun x hx => nonpos x hx.le)).unit
  rw [← (pairLaw ab cd).mass]
  exact sum_mass_one (unitRay ab) (unitRay cd)

macro "qsym_outer " a:term:max b:term:max c:term:max d:term:max g:term:max j:term:max :
    tactic => `(tactic| (
  qsym_uniform_eval
  first
  | refine checked $g $j (shifted $a $b) (shifted $c $d) nonpos ?_ ?_
      (finite (Real.exp_pos _) _ _) (pairLaw (by norm_num) (by norm_num)) ?_ ?_
  | refine inlined $g $j (shifted $a $b) (shifted $c $d) nonpos ?_ ?_
      (finite (Real.exp_pos _) _ _) (pairLaw (by norm_num) (by norm_num)) ?_
))

#qsym_check_axioms outerUnit
#qsym_check_axioms checked
#qsym_check_axioms unit
#qsym_check_axioms guarded

end QSym.Distribution.SlidingLog
