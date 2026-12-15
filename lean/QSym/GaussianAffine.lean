import QSym.BoundedImage
import QSym.MarkedSpline
import QSym.GaussianConvolution
import QSym.IntegrationAxisChange

/-!
Compute a Gaussian return by induction on the original order of its
independent draws. At every step the remaining center is an affine function
of the live variables. A zero coefficient still evaluates that draw and
keeps its test strict. A deterministic suffix has zero variance.
-/
noncomputable section
namespace QSym.Distribution.Gaussian.Affine
open MeasureTheory

private def expect (m v : ℝ) (t : ℝ → Option ℝ) :=
  partialIntegral volume (fun x => Value.mul (some (pdf m v x)) (t x))

private def predict (m v : ℝ) (t : ℝ → Option ℝ) :=
  if v = 0 then t m else expect m v t

private theorem change_axis (m b : ℝ) {v a : ℝ} (hv : 0 < v) (ha : a ≠ 0)
    (t : ℝ → Option ℝ) :
    expect m v (fun x => t (a*x+b)) = expect (a*m+b) (a^2*v) t := by
  have density (x : ℝ) : pdf m v x = |a| * pdf (a*m+b) (a^2*v) (a*x+b) := by
    unfold pdf
    rw [← mul_assoc |a|, show 2 * Real.pi * (a^2*v) = a^2 * (2 * Real.pi * v) by ring,
      Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq_eq_abs]
    congr 1
    · rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ (abs_ne_zero.mpr ha), one_mul]
    · congr 1
      field_simp
      ring
  unfold expect
  rw [← StepSource.partialIntegral_scaled ha (-b/a)
      (fun y => Value.mul (some (pdf (a*m+b) (a^2*v) y)) (t y))]
  apply congrArg (partialIntegral volume)
  funext x
  rw [density, show a * (x - -b / a) = a*x+b by field_simp; ring]
  cases ht : t (a*x+b) <;> simp [ht, Value.mul, mul_assoc]

private theorem constant (m : ℝ) {v : ℝ} (hv : 0 < v) (t : Option ℝ) :
    expect m v (fun _ => t) = t := by
  cases t with
  | none =>
    simp [expect, partialIntegral, Value.Defined, Value.mul]
  | some c =>
    change partialIntegral volume (fun x => some (pdf m v x * c)) = some c
    rw [Convolution.partial_of_integrable ((integrable m hv).mul_const c),
      integral_mul_const, integral m hv, one_mul]

private theorem fold (m a b : ℝ) {v w : ℝ} (hv : 0 < v) (hw : 0 ≤ w)
    (f : ℝ → ℝ) (hf : Measurable f) (hb : ∃ C, ∀ x, ‖f x‖ ≤ C) :
    expect m v (fun x => predict (a*x+b) w (some ∘ f)) =
      predict (a*m+b) (a^2*v+w) (some ∘ f) := by
  by_cases ha : a = 0
  · subst a; simp only [zero_mul, zero_add, zero_pow (by decide : (2:ℕ) ≠ 0)]
    exact constant m hv _
  have hp : 0 < a^2*v := by positivity
  rw [predict, if_neg (add_pos_of_pos_of_nonneg hp hw).ne']
  rcases hw.eq_or_lt with hw|hw
  · subst w
    simp only [predict, if_true, add_zero]
    exact change_axis m b hv ha _
  have h := Gaussian.sum (a*m) b hp hw f hf hb
  unfold Convolution.sumLaw at h
  simp_rw [Convolution.applyLaw] at h
  change expect (a*m) (a^2*v) (fun x => expect b w (fun y => some (f (x+y)))) =
    expect (a*m+b) (a^2*v+w) (some ∘ f) at h
  have scaled := change_axis m 0 hv ha (fun x => expect b w (fun y => some (f (x+y))))
  simp only [add_zero] at scaled
  rw [← h, ← scaled]
  apply congrArg (expect m v)
  funext x
  simp only [predict, if_neg hw.ne', add_zero]
  have step := change_axis b (a*x) hw (one_ne_zero : (1 : ℝ) ≠ 0) (some ∘ f)
  simpa [add_comm] using step.symm

variable {α : Type}

/-- The output coordinate can be embedded as a scalar, inside a row, or
inside the success injection used by checked probabilistic programs. -/
def Represents (d : Option (D α)) (embed : ℝ → α) (m v : ℝ) :=
  ∀ f : α → ℝ, Measurable (f ∘ embed) → (∃ C, ∀ x, ‖f (embed x)‖ ≤ C) →
    (d.bind fun a => integrate a (fun x => some (f x))) = predict m v (some ∘ (f ∘ embed))

theorem point {d : Option (D α)} {embed : ℝ → α} {m : ℝ} (h : d = some (.dirac (embed m))) :
    Represents d embed m 0 := by
  subst d
  intro f _ _
  rw [predict, if_pos rfl]
  rfl

theorem step {embed : ℝ → α} {m' v' : ℝ} {p : ℝ → Option ℝ} {k : ℝ → Option (D α)}
    (m v a b w : ℝ) (hv : 0 < v) (hw : 0 ≤ w) (hm : a*m+b = m') (hs : a^2*v+w = v')
    (hp : ∀ x, p x = some (pdf m v x))
    (hk : ∀ x, Represents (k x) embed (a*x+b) w) :
    Represents (bindValue (weightValue (some p) lebesgueValue) (some k)) embed m' v' := by
  subst m' v'
  intro f hf hb
  rw [Convolution.weight_law hp]
  change (bind _ _).bind _ = _
  rw [integrate_bind]
  simp_rw [fun x => hk x f hf hb]
  exact fold m a b hv hw (f ∘ embed) hf hb

theorem realStep {m' v' : ℝ} {p : ℝ → Option ℝ} {k : ℝ → Option (D ℝ)}
    (m v a b w : ℝ) (hv : 0 < v) (hw : 0 ≤ w) (hm : a*m+b = m') (hs : a^2*v+w = v')
    (hp : ∀ x, p x = some (pdf m v x))
    (hk : ∀ x, Represents (k x) id (a*x+b) w) :
    Represents (GraphFibre.realBindValue (weightValue (some p) lebesgueValue) (some k)) id m' v' := by
  intro f hf hb
  rw [GraphFibre.realBind_total]
  exact step m v a b w hv hw hm hs hp hk f hf hb

theorem scalar {d : Option (D ℝ)} {m v : ℝ} (hv : 0 < v) (h : Represents d id m v) :
    BoundedEq d (Convolution.law (pdf m v)) := by
  intro f hf hb
  have e := h f hf hb
  rw [predict, if_neg hv.ne'] at e
  exact e

theorem marked {d : Option (D (D ℝ))} {m v : ℝ} (hv : 0 < v)
    (h : Represents d Presentation.dirac m v) :
    MarkedBoundedEq d (withFailure (Convolution.law (pdf m v)) 0) := by
  intro f hf hb
  have e := h f hf hb
  rw [Marks.with_failure_zero]
  rw [predict, if_neg hv.ne'] at e
  exact e

theorem singleton {d : Option (D (Fin 1 → ℝ))} {m v : ℝ} (hv : 0 < v)
    (h : Represents d ImageEq.singleton m v) :
    ImageEq d (ImageEq.image ImageEq.singleton (Convolution.law (pdf m v))) := by
  intro f hf hb
  have me : Measurable (ImageEq.singleton (α := ℝ)) := by
    apply measurable_pi_lambda
    intro i
    fin_cases i
    exact measurable_id
  have e := h f (hf.comp me) (by obtain ⟨C,hC⟩ := hb; exact ⟨C, fun x => hC _⟩)
  rw [predict, if_neg hv.ne'] at e
  exact e

end QSym.Distribution.Gaussian.Affine
