import QSym.ContinuousOrder
import QSym.OrderedPath
import QSym.CountedSpline

/-! A powered uniform CDF or survival function for an ordered path.
The induction carries the running extremum as an arbitrary real seed,
including values outside the support. -/
noncomputable section
namespace QSym.Distribution.Uniform.Order
open MeasureTheory Set Gaussian.Order

variable {l u : ℝ}

def coordinate (top : Bool) (l u x : ℝ) := (if top then x-l else u-x)/(u-l)
def slope (top : Bool) (l u : ℝ) (n : ℕ) (x : ℝ) :=
  ((n:ℝ)+1) * coordinate top l u x ^ n / (u-l)
def density (top : Bool) (l u : ℝ) (n : ℕ) :=
  (Icc l u).indicator (slope top l u n)

theorem zero (top : Bool) (l u : ℝ) : density top l u 0 = Uniform.pdf l u := by
  funext x
  by_cases hx : x ∈ Icc l u <;> simp [density,slope,Uniform.pdf,hx,one_div]

theorem continuous_slope (top : Bool) (l u : ℝ) (n : ℕ) :
    Continuous (slope top l u n) := by
  cases top <;> unfold slope coordinate <;> simp only [Bool.false_eq_true, if_true, if_false,div_eq_mul_inv] <;> fun_prop

theorem integrable (top : Bool) (l u : ℝ) (n : ℕ) : Integrable (density top l u n) :=
  (integrable_indicator_iff measurableSet_Icc).mpr (continuous_slope top l u n).integrableOn_Icc

private theorem interval (top : Bool) (h : l < u) (n : ℕ) {a b : ℝ} (hab : a ≤ b) :
    (∫ x in Icc a b, slope top l u n x) =
    (if top then (coordinate top l u b)^(n+1) - (coordinate top l u a)^(n+1)
      else (coordinate top l u a)^(n+1) - (coordinate top l u b)^(n+1)) := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
  have hi : IntervalIntegrable (slope top l u n) volume a b := (continuous_slope top l u n).intervalIntegrable _ _
  have h0 := sub_ne_zero.mpr h.ne'
  cases top
  · have hd (x : ℝ) :
        HasDerivAt (fun x : ℝ => -((u-x)/(u-l))^(n+1)) (slope false l u n x) x := by
      convert ((((hasDerivAt_id' x).const_sub u).div_const (u-l)).pow (n+1)).neg using 1
      norm_num [slope,coordinate]
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x) hi]
    simp [coordinate,sub_eq_add_neg,add_comm]
  · have hd (x : ℝ) :
        HasDerivAt (fun x : ℝ => ((x-l)/(u-l))^(n+1)) (slope true l u n x) x := by
      convert (((hasDerivAt_id' x).sub_const l).div_const (u-l)).pow (n+1) using 1
      norm_num [slope,coordinate]
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x) hi]
    rfl

theorem total (top : Bool) (h : l < u) (n : ℕ) :
    (∫ x, density top l u n x) = 1 := by
  rw [density,integral_indicator measurableSet_Icc,interval top h n h.le]
  cases top <;> simp [coordinate,div_self (sub_ne_zero.mpr h.ne')]

def ray (top : Bool) (p : ℝ → ℝ) (x : ℝ) :=
  if top then (∫ y in Iic x, p y) else (∫ y in Ici x, p y)

theorem ray_density (top : Bool) (h : l < u) (n : ℕ) {x : ℝ} (hx : x ∈ Icc l u) :
    ray top (density top l u n) x = (coordinate top l u x)^(n+1) := by
  cases top
  · change (∫ y in Ici x, density false l u n y) = _
    rw [density, setIntegral_indicator measurableSet_Icc,
      show Ici x ∩ Icc l u = Icc x u by
        ext y
        simp only [mem_inter_iff,mem_Ici,mem_Icc]
        have := hx.1
        constructor
        · exact fun t => ⟨t.1,t.2.2⟩
        · exact fun t => ⟨t.1,this.trans t.1,t.2⟩,
      interval false h n hx.2]
    simp [coordinate]
  · change (∫ y in Iic x, density true l u n y) = _
    rw [density, setIntegral_indicator measurableSet_Icc,
      show Iic x ∩ Icc l u = Icc l x by
        ext y
        simp only [mem_inter_iff,mem_Iic,mem_Icc]
        have := hx.2
        constructor
        · exact fun t => ⟨t.2.1,t.1⟩
        · exact fun t => ⟨t.2,t.1,t.2.trans this⟩,
      interval true h n hx.1]
    simp [coordinate]

theorem extend (top : Bool) (h : l < u) (n : ℕ) (f : ℝ → ℝ)
    (hi : ∀ i, Integrable (fun x => density top l u i x * f x)) :
    Selector.draws (density top l u 0) (density top l u n) (rank top) f =
      partialIntegral volume (fun x => some (density top l u (n+1) x * f x)) := by
  have combine (x : ℝ) : density top l u (n+1) x =
      density top l u 0 x * ray top (density top l u n) x +
      density top l u n x * ray top (density top l u 0) x := by
    by_cases hx : x ∈ Icc l u
    · rw [ray_density top h n hx,ray_density top h 0 hx]
      simp [density,hx,slope,pow_succ]
      ring
    · simp [density,hx]
  simp_rw [combine]
  cases top
  · refine Selector.integrateScore (integrable _ _ _ _) (integrable _ _ _ _)
      {z | z.1 < z.2} (measurableSet_lt measurable_fst measurable_snd)
      (fun x y t => min_eq_left (le_of_lt t)) (fun x y t => min_eq_right (le_of_not_gt t))
      ?_ ?_ f (hi 0) (hi n)
    · intro x
      exact integral_Ici_eq_integral_Ioi.symm
    · intro y
      simp only [mem_setOf_eq,not_lt]
      rfl
  · refine Selector.integrateScore (integrable _ _ _ _) (integrable _ _ _ _)
      {z | z.2 < z.1} (measurableSet_lt measurable_snd measurable_fst)
      (fun x y t => max_eq_left (le_of_lt t)) (fun x y t => max_eq_right (le_of_not_gt t))
      ?_ ?_ f (hi 0) (hi n)
    · intro x
      exact integral_Iic_eq_integral_Iio.symm
    · intro y
      simp only [mem_setOf_eq,not_lt]
      rfl

def average (top : Bool) (l u : ℝ) (n : ℕ) :=
  if top then u-(u-l)/((n:ℝ)+2) else l+(u-l)/((n:ℝ)+2)

theorem moment (top : Bool) (h : l < u) (n : ℕ) :
    (∫ x, density top l u n x * x) = average top l u n := by
  let a := if top then l else u
  let b := (if top then u-l else l-u)*((n:ℝ)+1)/((n:ℝ)+2)
  have d (x : ℝ) : density top l u n x * x =
      a * density top l u n x + b * density top l u (n+1) x := by
    by_cases hx : x ∈ Icc l u
    · have h0 := sub_ne_zero.mpr h.ne'
      have h1 : (n:ℝ)+1+1 ≠ 0 := by positivity
      cases top <;> simp [density,hx,slope,coordinate,pow_succ,a,b] <;>
        field_simp <;> ring
    · simp [density,hx]
  simp_rw [d]
  rw [integral_add ((integrable _ _ _ _).const_mul _) ((integrable _ _ _ _).const_mul _),
    integral_const_mul,integral_const_mul,total top h,total top h]
  cases top <;> simp [a,b,average] <;> field_simp <;> ring


def test (d : Option (D ℝ)) (f : ℝ → ℝ) :=
  d.bind fun a => integrate a (fun y => some (f y))

def draw (top : Bool) (l u s : ℝ) :=
  GraphFibre.realBindValue (Convolution.law (Uniform.pdf l u))
    (some fun y => some (.dirac (rank top s y)))

private theorem next (top : Bool) (l u s : ℝ) (prev : ℝ → Option (D ℝ)) (f g : ℝ → ℝ)
    (h : ∀ y, test (prev y) f = some (g y)) :
    test (GraphFibre.realBindValue (draw top l u s) (some prev)) f =
      partialIntegral volume (fun x => some (Uniform.pdf l u x * g (rank top s x))) := by
  unfold test at *
  rw [GraphFibre.realBind_total]
  have eq : ((bindValue (draw top l u s) (some prev)).bind fun d =>
      integrate d fun y => some (f y)) = test (draw top l u s) g := by
    unfold test
    cases draw top l u s with
    | none => rfl
    | some d =>
      change (bind d prev).bind _ = _
      rw [integrate_bind]
      simp_rw [h]
      rfl
  rw [eq]
  exact Convolution.applyLaw (Uniform.pdf l u) g (fun y => some (.dirac (rank top s y)))

def Fits (top : Bool) (l u : ℝ) (f : ℝ → ℝ) :=
  ∀ s : ℝ, ∀ i, Integrable (fun x => density top l u i x * f (rank top s x))

variable {κ β : Type} {clock : ℕ → κ} {F : OrderedPath.Body κ β ℝ} {σ : ℝ → β}

structure Rows (top : Bool) (l u : ℝ) (F : OrderedPath.Body κ β ℝ) (clock : ℕ → κ) (σ : ℝ → β) : Prop where
  stop : ∀ g x, (F g).bind (· (clock 0,σ x)) = some (.dirac x)
  step : ∀ g i x, (F g).bind (· (clock (i+1),σ x)) =
    GraphFibre.realBindValue (draw top l u x) (some fun y => g (clock i,σ y))

theorem probe (top : Bool) (h : l < u) (rows : Rows top l u F clock σ)
    (f : ℝ → ℝ) (hf : Fits top l u f) (n : ℕ) (s : ℝ) :
    test (OrderedPath.product F clock (n+1) (σ s)) f =
      some (∫ x, density top l u n x * f (rank top s x)) := by
  induction n generalizing s with
  | zero =>
    change test ((F (fun y => OrderedPath.product F clock 0 y.2)).bind (· (clock (0+1),σ s))) f = _
    rw [rows.step, next top l u s _ f f]
    · rw [← zero top]
      exact Convolution.partial_of_integrable (hf s 0)
    · intro y
      change test ((F (fun _ => none)).bind (· (clock 0,σ y))) f = _
      rw [rows.stop]
      rfl
  | succ n ih =>
    change test ((F (fun y => OrderedPath.product F clock (n+1) y.2)).bind (· (clock ((n+1)+1),σ s))) f = _
    rw [rows.step, next top l u s _ f _ ih, ← Convolution.partial_of_integrable (hf s (n+1))]
    apply Eq.trans _ (extend top h n _ (hf s))
    unfold Selector.draws
    rw [zero]
    have apply (x : ℝ) : partialIntegral volume
        (fun y => some (density top l u n y * f (rank top s (rank top x y)))) =
        some (∫ y, density top l u n y * f (rank top (rank top s x) y)) := by
      have assoc (y : ℝ) : rank top s (rank top x y) = rank top (rank top s x) y := by
        cases top <;> simp [rank,min_assoc,max_assoc]
      simp_rw [assoc]
      exact Convolution.partial_of_integrable (hf _ _)
    simp_rw [apply]
    rfl

def Neutral (top : Bool) (l u s : ℝ) := if top then s ≤ l else u ≤ s

theorem full (top : Bool) (h : l < u) (rows : Rows top l u F clock σ)
    (f : ℝ → ℝ) (hf : Fits top l u f) (n : ℕ) (s : ℝ) (hs : Neutral top l u s) :
    test (OrderedPath.product F clock (n+1) (σ s)) f =
      some (∫ x, density top l u n x * f x) := by
  rw [probe top h rows f hf]
  congr 1
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun x => ?_
  dsimp only
  by_cases hx : x ∈ Icc l u
  · cases top
    · change u ≤ s at hs
      rw [show rank false s x = x from min_eq_right (hx.2.trans hs)]
    · change s ≤ l at hs
      rw [show rank true s x = x from max_eq_right (hs.trans hx.1)]
  simp [density,hx]

theorem unit (top : Bool) (h : l < u) (rows : Rows top l u F clock σ)
    (n : ℕ) (s : ℝ) (hs : Neutral top l u s) :
    massValue (OrderedPath.product F clock (n+1) (σ s)) = some 1 := by
  have e := full top h rows (fun _ => 1) (fun _ i => (integrable _ _ _ i).mul_const 1) n s hs
  simpa only [mul_one,total top h] using e

theorem reportCore (top : Bool) (l u s : ℝ) (n : ℕ) (σ : ℝ → β) (h : l < u)
    (hs : Neutral top l u s)
    (rows : Rows top l u F clock σ) :
    BoundedNormalized (OrderedPath.product F clock (n+1) (σ s)) (Convolution.law (density top l u n)) := by
  refine ⟨1,one_pos,unit top h rows n s hs,?_⟩
  intro f hf hb
  rw [integrate_scaleValue, inv_one, Value.mul_one_left]
  have hi (g : ℝ → ℝ) (hg : Measurable g) (i : ℕ) :
      Integrable (fun x => density top l u i x * f (g x)) := by
    obtain ⟨C,hC⟩ := hb
    exact ((integrable _ _ _ _).bdd_mul (hf.comp hg).aestronglyMeasurable
      ⟨C,fun _ => hC _⟩).congr (Filter.Eventually.of_forall fun _ => mul_comm _ _)
  have fit : Fits top l u f := by
    intro x
    exact hi (rank top x) (by cases top <;> unfold rank <;> simp <;> fun_prop)
  exact (full top h rows f fit n s hs).trans (Convolution.partial_of_integrable (hi id measurable_id n)).symm

theorem meanCore (top : Bool) (l u s : ℝ) (n : ℕ) (σ : ℝ → β) (h : l < u)
    (hs : Neutral top l u s) {v : ℝ}
    (ev : average top l u n = v) (rows : Rows top l u F clock σ) :
    ConditionalMean (OrderedPath.product F clock (n+1) (σ s)) (fun x => x) v := by
  refine ⟨1,one_pos,unit top h rows n s hs,?_⟩
  have fit : Fits top l u id := by
    intro x i
    unfold density
    change Integrable (fun t => (Icc l u).indicator (slope top l u i) t * rank top x t)
    simp_rw [← indicator_mul_left]
    refine (integrable_indicator_iff measurableSet_Icc).mpr
      (((continuous_slope top l u i).mul ?_).integrableOn_Icc)
    change Continuous (rank top x)
    cases top <;> unfold rank <;> simp <;> fun_prop
  have e := full top h rows id fit n s hs
  simp only [id_eq,moment top h,ev] at e
  rw [one_mul]
  exact e


theorem report {F : OrderedPath.Body ℕ β ℝ} (top : Bool) (l u s : ℝ) (n : ℕ) (σ : ℝ → β) (h : l < u)
    (hs : Neutral top l u s) {seed : Option (ℕ × β)}
    (init : seed = some (n+1,σ s)) (rows : Rows top l u F id σ) :
    BoundedNormalized (OrderedPath.downValue (some F) seed) (Convolution.law (density top l u n)) := by
  subst seed
  exact reportCore top l u s n σ h hs rows

theorem reportUp {F : OrderedPath.Body ℤ β ℝ} (top : Bool) (l u s : ℝ) (n : ℕ) (σ : ℝ → β) (h : l < u)
    (hs : Neutral top l u s) {seed : Option (ℤ × β)}
    (init : seed = some (((n+1 : ℕ) : ℤ),σ s)) (rows : Rows top l u F (fun i => ((n+1 : ℕ) : ℤ) - i) σ) :
    BoundedNormalized (OrderedPath.upValue (some F) seed) (Convolution.law (density top l u n)) := by
  subst seed
  exact reportCore top l u s n σ h hs rows

theorem mean {F : OrderedPath.Body ℕ β ℝ} (top : Bool) (l u s : ℝ) (n : ℕ) (σ : ℝ → β) (h : l < u)
    (hs : Neutral top l u s) {seed : Option (ℕ × β)} {v : ℝ}
    (init : seed = some (n+1,σ s)) (ev : average top l u n = v) (rows : Rows top l u F id σ) :
    ConditionalMean (OrderedPath.downValue (some F) seed) (fun x => x) v := by
  subst seed
  exact meanCore top l u s n σ h hs ev rows

theorem meanUp {F : OrderedPath.Body ℤ β ℝ} (top : Bool) (l u s : ℝ) (n : ℕ) (σ : ℝ → β) (h : l < u)
    (hs : Neutral top l u s) {seed : Option (ℤ × β)} {v : ℝ}
    (init : seed = some (((n+1 : ℕ) : ℤ),σ s)) (ev : average top l u n = v) (rows : Rows top l u F (fun i => ((n+1 : ℕ) : ℤ) - i) σ) :
    ConditionalMean (OrderedPath.upValue (some F) seed) (fun x => x) v := by
  subst seed
  exact meanCore top l u s n σ h hs ev rows

theorem draw_eq (top : Bool) (l u x : ℝ) {q : ℝ → Option ℝ} {k : ℝ → Option (D ℝ)}
    (hq : ∀ y, q y = some (Uniform.pdf l u y)) (hk : ∀ y, k y = some (.dirac (rank top x y))) :
    GraphFibre.realBindValue (weightValue (some q) lebesgueValue) (some k) = draw top l u x := by
  rw [Convolution.weight_law hq, funext hk]
  rfl

macro "qsym_uniform_order " top:term:max l:term:max u:term:max s:term:max n:term:max : tactic => `(tactic| (
  qsym_loop_evaluate
  first
  | apply report $top $l $u $s $n ImageEq.singleton (by norm_num) (by norm_num [Neutral])
  | refine mean $top $l $u $s $n ImageEq.singleton (by norm_num) (by norm_num [Neutral]) ?_
      (by norm_num [average]) ?_
  | apply reportUp $top $l $u $s $n ImageEq.singleton (by norm_num) (by norm_num [Neutral])
  | refine meanUp $top $l $u $s $n ImageEq.singleton (by norm_num) (by norm_num [Neutral]) ?_
      (by norm_num [average]) ?_
  · norm_num [Functions.castQR, Functions.castZQ, Functions.castNZ, Function1.apply, Tensor.pairValue,
      Tensor.consValue, Tensor.nilValue, ImageEq.singleton] <;> rfl
  constructor
  · intro g x
    unfold ImageEq.singleton
    qsym_counted_simpa <;> rfl
  intro g i x
  unfold ImageEq.singleton
  qsym_counted_simpa
  apply congrArg (fun m => GraphFibre.realBindValue m _)
  apply draw_eq $top $l $u x
  · qsym_uniform_weight $l $u
  intro y
  norm_num [rank, max_def, min_def, Bool.cond_eq_ite, Binding.conditionalValue, Value.lt, Value.le, Value.not,
    diracValue]
  all_goals try split_ifs
  all_goals first | rfl | (simp <;> intros <;> linarith) | (intros; linarith)
))

end QSym.Distribution.Uniform.Order
