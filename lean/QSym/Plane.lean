import QSym.Convolution

/-! Separate deterministic partitions of a product measure from the
calculation of each branch's pushforward. All terminal observations here
use bounded measurable probes. Both draw orders are supported. -/
noncomputable section
namespace QSym.Distribution.Plane
open MeasureTheory Set Convolution GraphFibre

abbrev XY := ℝ × ℝ

def joint (p q : ℝ → ℝ) (w : XY) := p w.1 * q w.2

theorem test {α : Type} [MeasurableSpace α] {μ : Measure α} {p : α → ℝ}
    (hp : Integrable p μ) {g : α → ℝ} (hg : Measurable g) {f : ℝ → ℝ}
    (hf : Measurable f) (hb : ∃ C, ∀ x, ‖f x‖ ≤ C) :
    Integrable (fun x => p x * f (g x)) μ := by
  obtain ⟨C,hC⟩ := hb
  exact (hp.bdd_mul (hf.comp hg).aestronglyMeasurable ⟨C, fun x => hC (g x)⟩).congr
    (Filter.Eventually.of_forall fun x => mul_comm _ _)

variable {p q : ℝ → ℝ} {k : ℝ → ℝ → Option (D ℝ)}
  {s : Set XY} {d e : D ℝ}

/-- On each input cell the continuation is a total deterministic map.
Only the integral over that cell contributes to the given output law. -/
def Cell (p q : ℝ → ℝ) (k : ℝ → ℝ → Option (D ℝ)) (s : Set XY) (d : D ℝ) : Prop :=
  ∃ g : XY → ℝ, Measurable g ∧ (∀ x y, (x,y) ∈ s → k x y = some (.dirac (g (x,y)))) ∧
    ∀ f : ℝ → ℝ, Measurable f → (∃ C, ∀ x, ‖f x‖ ≤ C) →
    Integrable (s.indicator fun w => joint p q w * f (g w)) ∧
    integrate d (fun z => some (f z)) = some (∫ w, s.indicator (fun t => joint p q t * f (g t)) w)

theorem divide (t : Set XY) (ht : MeasurableSet t)
    (left : Cell p q k (s ∩ t) d) (right : Cell p q k (s ∩ tᶜ) e) :
    Cell p q k s (.add d e) := by
  classical
  obtain ⟨g,mg,kg,L⟩ := left
  obtain ⟨h,mh,kh,R⟩ := right
  refine ⟨t.piecewise g h, mg.piecewise ht mh, ?_, ?_⟩
  · intro x y hs
    by_cases hx : (x,y) ∈ t
    · rw [piecewise_eq_of_mem _ _ _ hx, kg x y ⟨hs,hx⟩]
    · rw [Set.piecewise, if_neg hx, kh x y ⟨hs,hx⟩]
  intro f hf hb
  obtain ⟨il,el⟩ := L f hf hb
  obtain ⟨ir,er⟩ := R f hf hb
  have eq : (s.indicator fun w => joint p q w * f (t.piecewise g h w)) =
      fun w => (s ∩ t).indicator (fun u => joint p q u * f (g u)) w +
        (s ∩ tᶜ).indicator (fun u => joint p q u * f (h u)) w := by
    funext w
    by_cases a : w ∈ s <;> by_cases b : w ∈ t <;> simp [a,b]
  rw [eq]
  exact ⟨il.add ir, by rw [integrate, el, er, integral_add il ir]; rfl⟩

def draws (p q : ℝ → ℝ) (k : ℝ → ℝ → Option (D ℝ)) :=
  realBindValue (law p) (some fun x => realBindValue (law q) (some (k x)))

theorem pair (hp : Integrable p) (hq : Integrable q)
    {g : XY → ℝ} (hg : Measurable g) (hk : ∀ x y, k x y = some (.dirac (g (x,y))))
    {f : ℝ → ℝ} (hf : Measurable f) (hb : ∃ C, ∀ x, ‖f x‖ ≤ C) :
    ((draws p q k).bind fun a => integrate a (fun y => some (f y))) =
      some (∫ w, joint p q w * f (g w)) := by
  have hj := test (hp.mul_prod hq) hg hf hb
  have row (x : ℝ) : ((realBindValue (law q) (some (k x))).bind fun a =>
      integrate a (fun z => some (f z))) = some (∫ y, q y * f (g (x,y))) := by
    rw [applyLaw]
    simp_rw [hk]
    exact partial_of_integrable (test hq (g := fun y => g (x,y)) (by fun_prop) hf hb)
  unfold draws joint
  rw [applyLaw, Measure.volume_eq_prod, integral_prod _ hj]
  simp_rw [row]
  have hi := partial_of_integrable hj.integral_prod_left
  simp only [joint, mul_assoc, integral_const_mul] at hi ⊢
  exact hi

theorem forward (hp : Integrable p) (hq : Integrable q)
    (h : Cell p q k univ d) : BoundedEq (draws p q k) (some d) := by
  obtain ⟨g,hg,hk,H⟩ := h
  intro f hf hb
  rw [pair hp hq hg (fun x y => hk x y trivial) hf hb]
  simpa only [indicator_univ] using (H f hf hb).2.symm

theorem backward (hp : Integrable p) (hq : Integrable q)
    (h : Cell p q (fun x y => k y x) univ d) :
    BoundedEq (draws q p k) (some d) := by
  obtain ⟨g,hg,hk,H⟩ := h
  intro f hf hb
  rw [pair hq hp (g := fun z => g z.swap) (by fun_prop)
    (fun x y => hk y x trivial) hf hb]
  have he := (H f hf hb).2
  simp only [indicator_univ] at he
  change _ = integrate d _
  rw [he, Measure.volume_eq_prod]
  unfold joint
  rw [
    integral_prod_symm _ (test (hq.mul_prod hp) (g := fun z => g z.swap) (by fun_prop) hf hb),
    integral_prod _ (test (hp.mul_prod hq) hg hf hb)]
  simp only [joint, Prod.swap_prod_mk, mul_comm]

theorem mass (hp : massValue (law p) = some 1) (hq : massValue (law q) = some 1)
    (hk : ∀ x y, ∃ z, k x y = some (.dirac z)) : massValue (draws p q k) = some 1 := by
  have row (x : ℝ) : massValue (realBindValue (law q) (some (k x))) = some 1 := by
    unfold massValue
    rw [applyLaw]
    have he (y : ℝ) : ((k x y).bind fun d => integrate d (fun _ => some 1)) = some 1 := by
      obtain ⟨z,hz⟩ := hk x y
      rw [hz]; rfl
    simp_rw [he]
    exact hq
  unfold draws massValue
  rw [applyLaw]
  change partialIntegral volume (fun x => Value.mul (some (p x))
    (massValue (realBindValue (law q) (some (k x))))) = _
  simp_rw [row]
  exact hp

end QSym.Distribution.Plane
