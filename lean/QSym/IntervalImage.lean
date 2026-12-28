import QSym.ImageDensity
import QSym.RawObservation

/-! A pushforward can be computed on adjacent source intervals and then
combined, even when their images overlap. Only bounded measurable tests
are compared. The source weights are determined by the split, independently
of the inverse or the orientation of any individual branch. -/
noncomputable section
namespace QSym.Distribution.ImageDensity
open MeasureTheory Set Convolution

structure Chart (a b : ℝ) (f q F : ℝ → ℝ) : Prop where
  lt : a < b
  tests : ∀ t : ℝ → ℝ, Measurable t → (∃ C, ∀ x, ‖t x‖ ≤ C) →
    ∃ v, pair (Uniform.pdf a b) (fun x => t (f x)) = some v ∧ pair q t = some v
  ray : ∀ z : ℝ, pair (Uniform.pdf a b) (fun x => if f x ≤ z then 1 else 0) = some (F z)

namespace Chart
variable {a b c : ℝ} {f p P q Q t : ℝ → ℝ}

theorem of_transport (h : a < b) (m : Measurable f)
    (tr : Transport (Uniform.pdf a b) f p)
    (ray : ∀ z : ℝ, pair (Uniform.pdf a b) (fun x => if f x ≤ z then 1 else 0) = some (P z)) :
    Chart a b f p P := by
  refine ⟨h, ?_, ray⟩
  rintro t mt ⟨C, ht⟩
  have i : Integrable (fun x => Uniform.pdf a b x * t (f x)) :=
    ((Uniform.integrable a b).bdd_mul (mt.comp m).aestronglyMeasurable
      ⟨C, fun x => ht (f x)⟩).congr (.of_forall fun x => mul_comm _ _)
  exact ⟨_, partial_of_integrable i, (tr t).symm.trans (partial_of_integrable i)⟩

def mix (a b c : ℝ) (p q : ℝ → ℝ) (y : ℝ) :=
  (b-a)/(c-a) * p y + (c-b)/(c-a) * q y

private theorem exists_integral {v : ℝ} (h : pair p t = some v) :
    Integrable (fun x => p x * t x) ∧ (∫ x, p x * t x) = v := by
  have i : Integrable (fun x => p x * t x) := by
    unfold pair partialIntegral at h
    split at h
    · next valid => exact valid.2
    · contradiction
  exact ⟨i, Option.some.inj ((partial_of_integrable i).symm.trans h)⟩

private theorem linear {v w : ℝ} (hp : pair p t = some v) (hq : pair q t = some w) :
    pair (mix a b c p q) t = some ((b-a)/(c-a)*v + (c-b)/(c-a)*w) := by
  obtain ⟨i, h⟩ := exists_integral hp
  obtain ⟨j, k⟩ := exists_integral hq
  unfold pair mix
  simp_rw [add_mul, mul_assoc]
  have both : Integrable (fun x => (b-a)/(c-a) * (p x*t x) + (c-b)/(c-a) * (q x*t x)) :=
    (i.const_mul _).add (j.const_mul _)
  rw [partial_of_integrable both,
    integral_add (i.const_mul _) (j.const_mul _), integral_const_mul, integral_const_mul, h, k]

private theorem joined {v w : ℝ} (hab : a < b) (hbc : b < c)
    (hp : pair (Uniform.pdf a b) t = some v) (hq : pair (Uniform.pdf b c) t = some w) :
    pair (Uniform.pdf a c) t = some ((b-a)/(c-a)*v + (c-b)/(c-a)*w) := by
  refine (pair_ae (q := mix a b c (Uniform.pdf a b) (Uniform.pdf b c)) (u := t) ?_).trans
    (linear hp hq)
  filter_upwards [show ∀ᵐ x : ℝ, x ≠ b by simp [ae_iff]] with x hx
  have ab := sub_ne_zero.mpr hab.ne'
  have bc := sub_ne_zero.mpr hbc.ne'
  have ac := sub_ne_zero.mpr (hab.trans hbc).ne'
  congr 1
  simp only [Uniform.pdf, mix, indicator, mem_Icc]
  rcases lt_or_gt_of_ne hx with h | h
  · simp [h.le, (h.trans hbc).le, not_le.mpr h]
    split <;> field_simp
  · simp [h.le, (hab.trans h).le, not_le.mpr h]
    split <;> field_simp

theorem join (l : Chart a b f p P) (r : Chart b c f q Q) :
    Chart a c f (mix a b c p q) (mix a b c P Q) := by
  refine ⟨l.lt.trans r.lt, ?_, fun z => joined l.lt r.lt (l.ray z) (r.ray z)⟩
  intro t mt ht
  obtain ⟨v, h, h'⟩ := l.tests t mt ht
  obtain ⟨w, k, k'⟩ := r.tests t mt ht
  exact ⟨_, joined l.lt r.lt h k, linear h' k'⟩

variable {w : ℝ → Option ℝ} {k : ℝ → Option (D ℝ)}
    (s : Chart a b f p P) (hw : ∀ x, w x = some (Uniform.pdf a b x))
    (hk : ∀ x, k x = some (.dirac (f x)))

include s in
theorem unit : massValue (law p) = some 1 := by
  obtain ⟨v,h,h'⟩ := s.tests (fun _ => 1) measurable_const ⟨1, fun _ => by simp⟩
  exact h'.trans (h.symm.trans (Uniform.mass_one s.lt))

include hw hk in
private theorem apply (u : ℝ → ℝ) :
    ((GraphFibre.realBindValue (weightValue (some w) lebesgueValue) (some k)).bind
      fun d => integrate d (fun x => some (u x))) =
    pair (Uniform.pdf a b) (fun x => u (f x)) := by
  rw [weight_law hw, applyLaw]
  simp_rw [hk]
  rfl

include s hw hk in
theorem report : BoundedEq
    (GraphFibre.realBindValue (weightValue (some w) lebesgueValue) (some k)) (law p) := by
  intro u m h
  obtain ⟨_, a, b⟩ := s.tests u m h
  exact (apply hw hk u).trans (a.trans b.symm)

include s hw hk in
theorem cumulative (z : ℝ) :
    RawIntegral (GraphFibre.realBindValue (weightValue (some w) lebesgueValue) (some k))
      (fun x => if x ≤ z then 1 else 0) (P z) :=
  (apply hw hk (fun x => if x ≤ z then 1 else 0)).trans (s.ray z)
#qsym_check_axioms join
#qsym_check_axioms report
#qsym_check_axioms cumulative
#qsym_check_axioms unit
end Chart
end QSym.Distribution.ImageDensity
