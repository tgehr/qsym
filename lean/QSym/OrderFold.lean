import QSym.ContinuousOrder

/-! The largest or the smallest one of several numbers that are drawn. Its
density and the probability that it is below a bound are found together, one
number after the other. Nothing is asked of the common distribution function,
such as a derivative. -/
noncomputable section
namespace QSym.Distribution.OrderFold
open MeasureTheory Set Selector Gaussian.Order

variable {p : Profile} {top : Bool}

/-- The density after n further draws, with one random seed. -/
def pdf (top : Bool) (p : Profile) (n : ℕ) (x : ℝ) :=
  ((n:ℝ)+1) * p.pdf x * fraction top p x ^ n

structure Family (top : Bool) (p : Profile) : Prop extends Valid p where
  measurableFraction : Measurable (fraction top p)
  bounded : ∀ x, fraction top p x ∈ Icc (0:ℝ) 1

theorem weighted (h : Family top p) (n : ℕ) {f : ℝ → ℝ}
    (hf : Integrable (fun x => p.pdf x * f x)) :
    Integrable (fun x => pdf top p n x * f x) := by
  have bd : ∃ C, ∀ x, ‖fraction top p x ^ n‖ ≤ C := by
    refine ⟨1,fun x => ?_⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (h.bounded x).1 _)]
    exact pow_le_one₀ (h.bounded x).1 (h.bounded x).2
  refine ((hf.bdd_mul (h.measurableFraction.pow_const n).aestronglyMeasurable bd).const_mul
    ((n:ℝ)+1)).congr (Filter.Eventually.of_forall fun x => ?_)
  unfold pdf
  ring

theorem integrable (h : Family top p) (n : ℕ) : Integrable (pdf top p n) := by
  simpa using weighted h n (f := fun _ => 1) (h.integrable.mul_const 1)

def side (top : Bool) (z : ℝ) := if top then Iic z else Ici z

theorem side_set (top : Bool) (z : ℝ) : MeasurableSet (side top z) := by
  cases top
  · exact measurableSet_Ici
  · exact measurableSet_Iic

theorem base (h : Family top p) (z : ℝ) :
    (∫ x in side top z, p.pdf x) = fraction top p z := by
  cases top
  · change (∫ x in Ici z, p.pdf x) = 1-p.cdf z
    rw [integral_Ici_eq_integral_Ioi, h.upper]
  · exact h.lower z

def Step (top : Bool) (p : Profile) (n : ℕ) : Prop :=
  ∀ (f : ℝ → ℝ), Integrable (fun x => p.pdf x * f x) →
    draws p.pdf (pdf top p n) (rank top) f =
      some (∫ x, pdf top p (n+1) x * f x)

theorem next (h : Family top p) (n : ℕ)
    (tail : ∀ z, (∫ x in side top z, pdf top p n x) = fraction top p z ^ (n+1)) :
    Step top p n := by
  intro f hf
  rw [← Convolution.partial_of_integrable (weighted h _ hf)]
  have plus : pdf top p (n+1) = fun x =>
      p.pdf x * fraction top p x ^ (n+1) + pdf top p n x * fraction top p x := by
    funext x
    simp [pdf,pow_succ]
    ring
  rw [plus]
  cases top
  · refine integrateScore h.integrable (integrable h n)
      {z | z.1 < z.2} (measurableSet_lt measurable_fst measurable_snd)
      (fun x y t => min_eq_left (le_of_lt t)) (fun x y t => min_eq_right (le_of_not_gt t))
      ?_ ?_ f hf (weighted h _ hf)
    · intro x
      rw [← tail]
      exact integral_Ici_eq_integral_Ioi.symm
    · intro y
      simp only [mem_setOf_eq,not_lt]
      exact base h y
  · refine integrateScore h.integrable (integrable h n)
      {z | z.2 < z.1} (measurableSet_lt measurable_snd measurable_fst)
      (fun x y t => max_eq_left (le_of_lt t)) (fun x y t => max_eq_right (le_of_not_gt t))
      ?_ ?_ f hf (weighted h _ hf)
    · intro x
      rw [← tail]
      exact integral_Iic_eq_integral_Iio.symm
    · intro y
      simp only [mem_setOf_eq,not_lt]
      exact base h y

private theorem separate (h : Family top p) (n : ℕ) (step : Step top p n)
    (f : ℝ → ℝ) (hi : Integrable (fun x => p.pdf x * f x))
    (factor : ∀ x y, f (rank top x y) = f x * f y) :
    (∫ x, pdf top p (n+1) x * f x) =
      (∫ x, p.pdf x * f x) * (∫ x, pdf top p n x * f x) := by
  have e := step f hi
  have row (x : ℝ) : partialIntegral volume
      (fun y => some (pdf top p n y * f (rank top x y))) =
      some (f x * (∫ y, pdf top p n y * f y)) := by
    simp_rw [factor, mul_left_comm (pdf top p n _) (f x)]
    rw [Convolution.partial_of_integrable ((weighted h n hi).const_mul _), integral_const_mul]
  unfold draws at e
  simp only [row, Value.mul, ← mul_assoc] at e
  rw [Convolution.partial_of_integrable (hi.mul_const _), integral_mul_const] at e
  exact (Option.some.inj e).symm

theorem cumulative (h : Family top p) (n : ℕ) (z : ℝ) :
    (∫ x in side top z, pdf top p n x) = fraction top p z ^ (n+1) := by
  induction n generalizing z with
  | zero => simpa [show pdf top p 0 = p.pdf by funext x; simp [pdf]] using base h z
  | succ n ih =>
    have hi := h.integrable.indicator (side_set top z)
    let f := (side top z).indicator (fun _ => (1:ℝ))
    have ind (g : ℝ → ℝ) : (fun x => g x * f x) = (side top z).indicator g := by
      funext x
      simp [f,← indicator_mul_right]
    rw [← ind p.pdf] at hi
    have e := separate h n (next h n ih) f hi (by
      intro x y
      have eq : rank top x y ∈ side top z ↔ x ∈ side top z ∧ y ∈ side top z := by
        cases top <;> simp [side,rank,le_min_iff,max_le_iff]
      by_cases a : x ∈ side top z <;> by_cases b : y ∈ side top z <;>
        simp [f,indicator,eq,a,b])
    rw [ind, ind, ind, integral_indicator (side_set top z), integral_indicator (side_set top z),
        integral_indicator (side_set top z), base h, ih] at e
    rw [e,pow_succ _ (n+1),mul_comm]

theorem total (h : Family top p) (n : ℕ) : (∫ x, pdf top p n x) = 1 := by
  induction n with
  | zero => simpa [show pdf top p 0 = p.pdf by funext x; simp [pdf]] using h.mass
  | succ n ih =>
    simpa [h.mass,ih] using separate h n (next h n (cumulative h n))
      (fun _ => 1) (h.integrable.mul_const 1) (by simp)

end QSym.Distribution.OrderFold
