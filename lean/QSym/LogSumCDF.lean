import QSym.LogOverlap
import QSym.RawObservation

/-! A lower ray of a sum can be computed by conditioning on either summand.
When a checked logarithm follows the sum, first transport its domain check
and the requested ray together through the two input coordinates. -/
noncomputable section
namespace QSym.Distribution.LogConvolution
open MeasureTheory Set GraphFibre Convolution ImageDensity SlidingLog

private def below (z : ℝ) : ℝ → ℝ := (Iic z).indicator (fun _ => 1)

private theorem inside {a b : ℝ} (ab : a < b) (x : ℝ) :
    0 ≤ cumulative a b x ∧ cumulative a b x ≤ 1 := by
  unfold cumulative
  split
  · rename_i h
    split
    · rename_i h'
      have hx := (Real.exp_pos _).trans h
      have low := (Real.log_lt_log (Real.exp_pos _) h)
      have high := (Real.log_lt_log hx h')
      rw [Real.log_exp] at low high
      exact ⟨div_nonneg (sub_nonneg.mpr low.le) (sub_nonneg.mpr ab.le),
        (div_le_one (sub_pos.mpr ab)).mpr (by linarith)⟩
    · exact ⟨zero_le_one, le_rfl⟩
  · exact ⟨le_rfl, zero_le_one⟩

theorem integrable_cumulative {a b c d : ℝ} (cd : c < d) (z : ℝ) :
    Integrable (fun x => shifted a b x * cumulative c d (z-x)) := by
  have m : Measurable (fun x : ℝ => cumulative c d (z-x)) := by
    unfold cumulative
    apply Measurable.ite (measurableSet_lt measurable_const (measurable_const.sub measurable_id))
    · apply Measurable.ite (measurableSet_lt (measurable_const.sub measurable_id) measurable_const)
      · fun_prop
      · exact measurable_const
    · exact measurable_const
  refine ((finite (Real.exp_pos a) (Real.exp b) (b-a)).bdd_mul m.aestronglyMeasurable
    ⟨1,fun x => ?_⟩).congr (Filter.Eventually.of_forall fun x => mul_comm _ _)
  rw [Real.norm_eq_abs, abs_of_nonneg (inside cd _).1]
  exact (inside cd _).2

private theorem sumBelow {a b c d : ℝ} (cd : c < d) (z : ℝ) :
    RawIntegral (sumLaw (shifted a b) (shifted c d)) (below z)
      (∫ x, shifted a b x * cumulative c d (z-x)) := by
  have inner (x : ℝ) : ((realBindValue (law (shifted c d))
      (some fun y => some (.dirac (x+y)))).bind fun e => integrate e
      (fun y => some (below z y))) = some (cumulative c d (z-x)) := by
    rw [applyLaw]
    change partialIntegral volume (fun y => some (shifted c d y * below z (x+y))) = _
    have eq : (fun y => shifted c d y * below z (x+y)) = (Iic (z-x)).indicator (shifted c d) := by
      funext y
      simp [below, indicator, add_comm x y, le_sub_iff_add_le, mul_ite]
    change partialIntegral volume (some ∘ (fun y => shifted c d y * below z (x+y))) = _
    rw [eq]
    unfold Function.comp shifted
    rw [partial_of_integrable ((finite (Real.exp_pos _) _ _).indicator measurableSet_Iic),
      integral_indicator measurableSet_Iic, cdf cd]
  unfold RawIntegral sumLaw
  rw [applyLaw]
  simp_rw [inner]
  exact partial_of_integrable (integrable_cumulative cd z)

private theorem bindObs {α β : Type} (p : Option (D α)) (k : α → Option (D β))
    (f : β → Option ℝ) :
    ((bindValue p (some k)).bind fun a => integrate a f) =
      (p.bind fun a => integrate a (fun x => (k x).bind fun b => integrate b f)) := by
  cases p with
  | none => rfl
  | some d => exact integrate_bind d k f

private theorem positiveRay {a b c d : ℝ} (ab : a < b) (cd : c < d) (z : ℝ) :
    RawIntegral (sumLaw (shifted a b) (shifted c d)) ((Ioc 0 z).indicator (fun _ => 1))
      (∫ x, shifted a b x * cumulative c d (z-x)) := by
  refine ((pairLaw ab cd).event measurableSet_Ioc).trans ?_
  refine Eq.trans ?_ (((pairLaw ab cd).event (measurableSet_Iic (a:=z))).symm.trans (sumBelow cd z))
  change pair (pdf a b c d) _ = pair (pdf a b c d) _
  unfold pair
  apply congrArg (partialIntegral volume)
  funext x
  by_cases h : 0 < x
  · simp [indicator, h]
  · simp [nonpos x (not_lt.mp h)]


theorem checkedRay (g j : ℝ → ℝ) {a b c d : ℝ} (t : ℝ)
    {p q : Option (D ℝ)} {row : ℝ → ℝ → Option (D (D ℝ))}
    {k : D ℝ → Option (D (D ℝ))}
    (ab : a < b) (cd : c < d)
    (left : Coordinate p g (shifted a b)) (right : Coordinate q j (shifted c d))
    (point : ∀ x y, row x y = some (.dirac (.dirac (g x + j y))))
    (hk : ∀ x, k (.dirac x) = some (.dirac (if 0 < x then .dirac (Real.log x) else .zero))) :
    RawIntegral (bindValue (bindValue (bindValue p (some fun x =>
      bindValue q (some (row x)))) (some k)) (some some))
      (fun x => if x ≤ t then 1 else 0)
      (∫ x, shifted a b x * cumulative c d (Real.exp t-x)) := by
  rw [show row = _ from funext (fun x => funext (point x))]
  have m := Marks.step p (fun x => Marks.step q (fun y => Marks.point (g x + j y)))
  have h := independent left right (finite (Real.exp_pos _) _ _)
  unfold RawIntegral
  rw [bindObs, bindObs]
  refine (m _ ((Ioc 0 (Real.exp t)).indicator (fun _ => 1)) ?_).trans
    ((h.event measurableSet_Ioc).trans (positiveRay ab cd _))
  intro x
  rw [hk]
  by_cases hx : 0 < x
  · simp [hx, indicator, integrate, Real.log_le_iff_le_exp hx]
  · simp [hx, indicator, integrate]

theorem inlineRay (g j : ℝ → ℝ) {a b c d : ℝ} (t : ℝ)
    {p q : Option (D ℝ)} {row : ℝ → ℝ → Option (D (D ℝ))}
    (ab : a < b) (cd : c < d)
    (left : Coordinate p g (shifted a b)) (right : Coordinate q j (shifted c d))
    (point : ∀ x y, row x y = safe (g x + j y)) :
    RawIntegral (bindValue (bindValue p (some fun x =>
      bindValue q (some (row x)))) (some some))
      (fun x => if x ≤ t then 1 else 0)
      (∫ x, shifted a b x * cumulative c d (Real.exp t-x)) := by
  let k : D ℝ → Option (D (D ℝ)) := fun d => match d with
    | .dirac x => safe x
    | _ => some (.dirac .zero)
  have e := checkedRay g j t (k := k) ab cd left right
    (row := fun x y => some (.dirac (.dirac (g x + j y)))) (fun _ _ => rfl) (fun _ => rfl)

  simp_rw [bindValue_assoc] at e
  rw [show row = _ from funext (fun x => funext (point x))]
  simp_rw [bindValue_assoc]
  exact e

theorem directRay (g j : ℝ → ℝ) {a b c d : ℝ} (t : ℝ)
    {p q : Option (D ℝ)} {row : ℝ → ℝ → Option (D ℝ)}
    (cd : c < d)
    (left : Coordinate p g (shifted a b)) (right : Coordinate q j (shifted c d))
    (point : ∀ x y, row x y = some (.dirac (g x + j y))) :
    RawIntegral (realBindValue p (some fun x => realBindValue q (some (row x))))
      (fun x => if x ≤ t then 1 else 0)
      (∫ x, shifted a b x * cumulative c d (t-x)) := by
  rw [show row = _ from funext (fun x => funext (point x))]
  have h := independent left right (finite (Real.exp_pos _) _ _)
  simpa only [RawIntegral, below, indicator, mem_Iic] using
    (h.event (measurableSet_Iic (a:=t))).trans (sumBelow cd t)

macro "qsym_sum_ray " a:term:max b:term:max c:term:max d:term:max g:term:max j:term:max
    z:term:max : tactic => `(tactic| (
  qsym_uniform_eval
  rw [← overlap (a := $a) (b := $b) (c := $c) (d := $d) (by norm_num) (by norm_num)]
  refine directRay $g $j $z (by norm_num) ?_ ?_ ?_
))

macro "qsym_log_ray " a:term:max b:term:max c:term:max d:term:max g:term:max j:term:max
    z:term:max : tactic => `(tactic| (
  qsym_uniform_eval
  rw [← overlap (a := $a) (b := $b) (c := $c) (d := $d) (by norm_num) (by norm_num)]
  first
  | refine checkedRay $g $j $z (by norm_num) (by norm_num) ?_ ?_ ?_ ?_
  | refine inlineRay $g $j $z (by norm_num) (by norm_num) ?_ ?_ ?_
))

#qsym_check_axioms directRay
#qsym_check_axioms checkedRay
#qsym_check_axioms inlineRay
end QSym.Distribution.LogConvolution
