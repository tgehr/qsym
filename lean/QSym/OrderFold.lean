import QSym.ContinuousOrder
import QSym.OrderedPath
import QSym.CountedSpline
import QSym.RawObservation

/-! A fresh seed followed by an independent sequence of selectors.  The
density and its one-sided probabilities are advanced together, with no
differentiability assumption on the common distribution function. -/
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

def applyTest (d : Option (D ℝ)) (f : ℝ → ℝ) :=
  d.bind fun a => Distribution.integrate a (fun y => some (f y))

def draw (p : Profile) (k : ℝ → Option (D ℝ)) :=
  GraphFibre.realBindValue (Convolution.law p.pdf) (some k)

theorem row (p : Profile) (k : ℝ → Option (D ℝ)) (f g : ℝ → ℝ)
    (h : ∀ y, applyTest (k y) f = some (g y)) :
    applyTest (draw p k) f =
      partialIntegral volume (fun x => some (p.pdf x * g x)) := by
  unfold draw applyTest
  rw [Convolution.applyLaw]
  unfold applyTest at h
  simp_rw [h]
  rfl

variable {κ β : Type}

/-- The seed is an ordinary input. The step may be closure-converted and
carry a dependency on that input, but must keep the same conditional law. -/
structure Rows (top : Bool) (p : Profile) (F : OrderedPath.Body κ β ℝ)
    (clock : ℕ → κ) (σ : ℝ → β) : Prop where
  stop : ∀ g x, (F g).bind (· (clock 0,σ x)) = some (.dirac x)
  step : ∀ g i x, (F g).bind (· (clock (i+1),σ x)) =
    GraphFibre.realBindValue (draw p fun y => some (.dirac (rank top x y)))
      (some fun y => g (clock i,σ y))

private theorem stepTest (top : Bool) (p : Profile) (s : ℝ) (k : ℝ → Option (D ℝ))
    (f g : ℝ → ℝ) (h : ∀ y, applyTest (k y) f = some (g y)) :
    applyTest (GraphFibre.realBindValue
      (draw p fun y => some (.dirac (rank top s y))) (some k)) f =
      partialIntegral volume (fun x => some (p.pdf x * g (rank top s x))) := by
  apply Eq.trans _ (row p (fun y => some (.dirac (rank top s y))) g (fun x => g (rank top s x))
    (fun _ => rfl))
  unfold applyTest at *
  rw [GraphFibre.realBind_total]
  cases draw p (fun y => some (.dirac (rank top s y))) with
  | none => rfl
  | some d =>
    change (bind d k).bind _ = _
    rw [integrate_bind]
    simp_rw [h]
    rfl

variable {clock : ℕ → κ} {F : OrderedPath.Body κ β ℝ} {σ : ℝ → β}

def Fits (top : Bool) (p : Profile) (f : ℝ → ℝ) :=
  ∀ s, Integrable (fun x => p.pdf x * f (rank top s x))

/-- The expanded and ordered representations have the same induction
invariant. The last continuation need not expose a recursion counter. -/
theorem last (_h : Family top p) (s : ℝ) (f : ℝ → ℝ) (hf : Fits top p f)
    {d : Option (D ℝ)} {k : ℝ → Option (D ℝ)}
    (hd : d = draw p fun y => some (.dirac (rank top s y)))
    (hk : ∀ y, k y = some (.dirac y)) :
    applyTest (GraphFibre.realBindValue d (some k)) f =
      some (∫ y, pdf top p 0 y * f (rank top s y)) := by
  rw [hd,funext hk,stepTest top p s _ f f (fun _ => rfl)]
  simpa [pdf] using Convolution.partial_of_integrable (hf s)

theorem more (h : Family top p) (s : ℝ) (f : ℝ → ℝ) (hf : Fits top p f)
    (n : ℕ) {d : Option (D ℝ)} {k : ℝ → Option (D ℝ)}
    (hd : d = draw p fun y => some (.dirac (rank top s y)))
    (hk : ∀ z, applyTest (k z) f = some (∫ y, pdf top p n y * f (rank top z y))) :
    applyTest (GraphFibre.realBindValue d (some k)) f =
      some (∫ y, pdf top p (n+1) y * f (rank top s y)) := by
  rw [hd, stepTest top p s _ f _ hk]
  apply Eq.trans _ (next h n (cumulative h n) _ (hf s))
  unfold draws
  have assoc (x y : ℝ) : rank top s (rank top x y) = rank top (rank top s x) y := by
    cases top <;> simp [rank,min_assoc,max_assoc]
  simp_rw [assoc, fun x => Convolution.partial_of_integrable (weighted h n (hf (rank top s x)))]
  rfl

theorem probe (h : Family top p) (rows : Rows top p F clock σ) (f : ℝ → ℝ)
    (hf : Fits top p f) (n : ℕ) (s : ℝ) :
    applyTest (OrderedPath.product F clock (n+1) (σ s)) f =
      some (∫ x, pdf top p n x * f (rank top s x)) := by
  induction n generalizing s with
  | zero =>
    change applyTest ((F (fun y => OrderedPath.product F clock 0 y.2)).bind (· (clock (0+1),σ s))) f = _
    rw [rows.step]
    refine last h s f hf rfl ?_
    intro y
    change (F (fun _ => none)).bind (· (clock 0,σ y)) = _
    exact rows.stop _ y
  | succ n ih =>
    change applyTest ((F (fun y => OrderedPath.product F clock (n+1) y.2)).bind (· (clock ((n+1)+1),σ s))) f = _
    rw [rows.step]
    exact more h s f hf n rfl ih

def Starts (top : Bool) (p : Profile) (n : ℕ) (k : ℝ → Option (D ℝ)) : Prop :=
  ∀ (x : ℝ) (f : ℝ → ℝ), Fits top p f →
    applyTest (k x) f = some (∫ y, pdf top p n y * f (rank top x y))

theorem fold (h : Family top p) (n : ℕ) {k : ℝ → Option (D ℝ)}
    (hk : Starts top p n k) {f : ℝ → ℝ} (hf : Fits top p f)
    (hi : Integrable (fun x => p.pdf x * f x)) :
    applyTest (draw p k) f = some (∫ x, pdf top p (n+1) x * f x) := by
  rw [row p k f _ (fun y => hk y f hf)]
  apply Eq.trans _ (next h n (cumulative h n) f hi)
  unfold draws
  simp_rw [fun x => Convolution.partial_of_integrable (weighted h n (hf x))]
  rfl

theorem unit (h : Family top p) (n : ℕ) {k : ℝ → Option (D ℝ)}
    (hk : Starts top p n k) : massValue (draw p k) = some 1 := by
  simpa only [mul_one,total h] using fold h n hk (f := fun _ => 1)
    (fun _ => h.integrable.mul_const 1) (h.integrable.mul_const 1)

theorem report (top : Bool) (p : Profile) (n : ℕ) (h : Family top p)
    {q : ℝ → Option ℝ} {k : ℝ → Option (D ℝ)}
    (hq : ∀ x, q x = some (p.pdf x)) (hk : Starts top p n k) :
    massValue (GraphFibre.realBindValue (weightValue (some q) lebesgueValue) (some k)) = some 1 ∧
    BoundedEq (GraphFibre.realBindValue (weightValue (some q) lebesgueValue) (some k))
      (Convolution.law (pdf top p (n+1))) := by
  rw [Convolution.weight_law hq]
  refine ⟨unit h n hk,?_⟩
  intro f hf hb
  have hi (g : ℝ → ℝ) (hg : Measurable g) : Integrable (fun x => p.pdf x * f (g x)) := by
    obtain ⟨C,hC⟩ := hb
    exact (h.integrable.bdd_mul (hf.comp hg).aestronglyMeasurable
      ⟨C,fun _ => hC _⟩).congr (Filter.Eventually.of_forall fun _ => mul_comm _ _)
  have fit : Fits top p f := fun x =>
    hi (rank top x) (by cases top <;> unfold rank <;> simp <;> fun_prop)
  exact (fold h n hk fit (hi id measurable_id)).trans
    (Convolution.partial_of_integrable (weighted h _ (hi id measurable_id))).symm

theorem mean (top : Bool) (p : Profile) (n : ℕ) (h : Family top p)
    (first : Integrable (fun x => p.pdf x * x))
    {q : ℝ → Option ℝ} {k : ℝ → Option (D ℝ)} {v : ℝ}
    (ev : (∫ x, pdf top p (n+1) x * x) = v)
    (hq : ∀ x, q x = some (p.pdf x)) (hk : Starts top p n k) :
    massValue (GraphFibre.realBindValue (weightValue (some q) lebesgueValue) (some k)) = some 1 ∧
    RawIntegral (GraphFibre.realBindValue (weightValue (some q) lebesgueValue) (some k)) id v := by
  rw [Convolution.weight_law hq, ← ev]
  refine ⟨unit h n hk,fold h n hk (f := id) ?_ first⟩
  intro s
  have a := (h.integrable.mul_const s).indicator (measurableSet_le measurable_id
    (measurable_const (a := s)))
  have b := first.indicator (measurableSet_le measurable_id (measurable_const (a := s))).compl
  have c := first.indicator (measurableSet_le measurable_id (measurable_const (a := s)))
  have d := (h.integrable.mul_const s).indicator
    (measurableSet_le measurable_id (measurable_const (a := s))).compl
  cases top
  · refine (c.add d).congr (Filter.Eventually.of_forall fun x => ?_)
    by_cases hx : x ≤ s
    · simp [indicator,hx,rank,min_eq_right hx]
    · simp [indicator,hx,rank,min_eq_left (le_of_not_ge hx)]
  · refine (a.add b).congr (Filter.Eventually.of_forall fun x => ?_)
    by_cases hx : x ≤ s
    · simp [indicator,hx,rank,max_eq_left hx]
    · simp [indicator,hx,rank,max_eq_right (le_of_not_ge hx)]

theorem normalized {a b : Option (D ℝ)} (h : massValue a = some 1 ∧ BoundedEq a b) :
    BoundedNormalized a b := by
  refine ⟨1,one_pos,h.1,?_⟩
  intro f hf hb
  rw [integrate_scaleValue, inv_one, Value.mul_one_left]
  exact h.2 f hf hb

theorem conditional {a : Option (D ℝ)} {v : ℝ}
    (h : massValue a = some 1 ∧ RawIntegral a id v) : ConditionalMean a id v :=
  ⟨1,one_pos,h.1,by rw [one_mul]; exact h.2⟩

theorem step_eq (top : Bool) (p : Profile) (x : ℝ)
    {q : ℝ → Option ℝ} {k : ℝ → Option (D ℝ)}
    (hq : ∀ y, q y = some (p.pdf y)) (hk : ∀ y, k y = some (.dirac (rank top x y))) :
    GraphFibre.realBindValue (weightValue (some q) lebesgueValue) (some k) =
      draw p fun y => some (.dirac (rank top x y)) := by
  rw [Convolution.weight_law hq,funext hk]
  rfl

theorem down (h : Family top p) (n : ℕ) (σ : ℝ → β) {x : ℝ} {f : ℝ → ℝ}
    {F : OrderedPath.Body ℕ β ℝ} {seed : Option (ℕ × β)}
    (hf : Fits top p f) (init : seed = some (n+1,σ x)) (rows : Rows top p F id σ) :
    applyTest (OrderedPath.downValue (some F) seed) f =
      some (∫ y, pdf top p n y * f (rank top x y)) := by
  subst seed
  exact probe h rows f hf n x

theorem up (h : Family top p) (n : ℕ) (σ : ℝ → β) {x : ℝ} {f : ℝ → ℝ}
    {F : OrderedPath.Body ℤ β ℝ} {seed : Option (ℤ × β)}
    (hf : Fits top p f) (init : seed = some (((n+1:ℕ):ℤ),σ x))
    (rows : Rows top p F (fun i => ((n+1:ℕ):ℤ) - i) σ) :
    applyTest (OrderedPath.upValue (some F) seed) f =
      some (∫ y, pdf top p n y * f (rank top x y)) := by
  subst seed
  exact probe h rows f hf n x

end QSym.Distribution.OrderFold
