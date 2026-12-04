import QSym.DistributionGaussianInterval

/-! A polynomial in front of the exponential of a quadratic whose curvature is
a term that does not mention the axis, beyond a single bound.

With `Q = c₀ + c₁·x + c₂·x²` and `h = -1/(2·c₂)`, a polynomial `P` in the axis
is `κ + R' + Q'·R` for a constant `κ` and a polynomial `R` in the axis that are
both polynomials in `c₁` and in `h`: `h·P = h·κ + h·R' + (h·c₁ - x)·R`. Then
`R·exp(Q)` and `κ` times the antiderivative of the exponential are together an
antiderivative of `P·exp(Q)`. `κ` is the polynomial of the moments over the
whole line, a row for each power of `h`. `R` has no part without `h`: it is a
table for each power of `h` from the first on, and the rows of a table are
polynomials in the axis, one for each power of `c₁`. Where the exponent has no
linear part only the first row of each table stands.

As for a constant in front, the integrand is integrable beyond the bound
exactly where the curvature is negative, and the closed form is missing
exactly where it is positive, the root of a negative number: no guard is
needed where the curvature cannot vanish. -/

namespace QSym.Distribution.StepSource
open MeasureTheory Set Filter Topology QSym.Limit

/-- The value of a list of tables in the axis and the linear coefficient,
table `l` under `hˡ`. -/
def poly3Eval : List (List (List ℚ)) → ℝ → ℝ → ℝ → ℝ
  | [], _, _, _ => 0
  | R :: Rs, x, b, h => poly2Eval R x b + h * poly3Eval Rs x b h

/-- The derivative in the axis, row by row. -/
def poly3Derivative : List (List (List ℚ)) → List (List (List ℚ))
  | [] => []
  | R :: Rs => R.map polyDerivative :: poly3Derivative Rs

theorem poly3Eval_hasDerivAt (Rs : List (List (List ℚ))) (b h x : ℝ) :
    HasDerivAt (fun t : ℝ => poly3Eval Rs t b h) (poly3Eval (poly3Derivative Rs) x b h) x := by
  induction Rs with
  | nil => simpa [poly3Eval, poly3Derivative] using hasDerivAt_const x (0 : ℝ)
  | cons R Rs ih =>
    simp only [poly3Eval, poly3Derivative]
    exact (poly2Eval_hasDerivAt R b x).add (ih.const_mul h)

/-- A table times the exponential vanishes at both ends where the curvature
is negative. -/
theorem poly2_gaussian_vanishes {l : Filter ℝ} (hl : Infinite l) (c0 c1 : ℝ) {c2 : ℝ}
    (hc : c2 < 0) (b : ℝ) (K : List (List ℚ)) :
    Tendsto (fun x : ℝ => poly2Eval K x b * Real.exp (c0 + c1 * x + c2 * x ^ 2)) l (𝓝 0) := by
  induction K with
  | nil => simpa [poly2Eval] using (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0 : ℝ)) l (𝓝 0))
  | cons p K ih =>
    have h := (polynomial_gaussian_tendsto hl c0 c1 hc p).add (ih.const_mul b)
    simp only [mul_zero, add_zero] at h
    refine h.congr fun x => ?_
    simp only [poly2Eval]
    ring

/-- So does a list of tables. -/
theorem poly3_gaussian_vanishes {l : Filter ℝ} (hl : Infinite l) (c0 c1 : ℝ) {c2 : ℝ}
    (hc : c2 < 0) (b h : ℝ) (Rs : List (List (List ℚ))) :
    Tendsto (fun x : ℝ => poly3Eval Rs x b h * Real.exp (c0 + c1 * x + c2 * x ^ 2)) l (𝓝 0) := by
  induction Rs with
  | nil => simpa [poly3Eval] using (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0 : ℝ)) l (𝓝 0))
  | cons R Rs ih =>
    have h' := (poly2_gaussian_vanishes hl c0 c1 hc b R).add (ih.const_mul h)
    simp only [mul_zero, add_zero] at h'
    refine h'.congr fun x => ?_
    simp only [poly3Eval]
    ring

/-- The equation `h·P = h·κ + h·R' + (h·c₁ - x)·R` power by power of `h`, as
polynomials in the axis and in the linear coefficient. At the power of the
table `R` at the head, with `prev` the table before it and `first` the
polynomial `P` at the first power and nothing later:
`first + x·R = κ + prev' + c₁·prev`, where `κ` is the row of that power less
one. After the last table nothing stands for `R`, and no row of `κ` follows. -/
def curvatureRestCheck :
    List (List ℚ) → List (List ℚ) → List (List ℚ) → List (List (List ℚ)) → Bool
  | first, prev, K, [] =>
    poly2Zero (poly2Add first (poly2Scale (-1)
      (poly2Add (poly2Const (K.headD [])) (poly2Add (prev.map polyDerivative) ([] :: prev))))) &&
      poly2Zero K.tail
  | first, prev, K, R :: Rs =>
    poly2Zero (poly2Add (poly2Add first (poly2Shift R)) (poly2Scale (-1)
      (poly2Add (poly2Const (K.headD [])) (poly2Add (prev.map polyDerivative) ([] :: prev))))) &&
      curvatureRestCheck [] R K.tail Rs

private theorem poly2Eval_head (K : List (List ℚ)) (b h : ℝ) :
    poly2Eval K b h = polyEval (K.headD []) b + h * poly2Eval K.tail b h := by
  cases K <;> simp [poly2Eval, polyEval]

theorem curvatureRest_identity (x b h : ℝ) :
    ∀ (Rs : List (List (List ℚ))) (first prev K : List (List ℚ)),
      curvatureRestCheck first prev K Rs = true →
        poly2Eval first x b + x * poly3Eval Rs x b h =
          poly2Eval K b h + (poly2Eval (prev.map polyDerivative) x b +
            h * poly3Eval (poly3Derivative Rs) x b h) +
            b * (poly2Eval prev x b + h * poly3Eval Rs x b h) := by
  intro Rs
  induction Rs with
  | nil =>
    intro first prev K hc
    simp only [curvatureRestCheck, Bool.and_eq_true] at hc
    obtain ⟨h1, h2⟩ := hc
    have e1 := poly2Eval_zero h1 x b
    have e2 := poly2Eval_zero h2 b h
    simp only [poly2Eval_add, poly2Eval_scale, poly2Eval_const, poly2Eval, polyEval] at e1
    push_cast at e1
    rw [poly2Eval_head K b h]
    simp only [poly3Eval, poly3Derivative]
    linear_combination e1 - h * e2
  | cons R Rs ih =>
    intro first prev K hc
    simp only [curvatureRestCheck, Bool.and_eq_true] at hc
    obtain ⟨h1, h2⟩ := hc
    have e1 := poly2Eval_zero h1 x b
    have e2 := ih [] R K.tail h2
    simp only [poly2Eval_add, poly2Eval_scale, poly2Eval_const, poly2Eval_shift, poly2Eval,
      polyEval] at e1 e2
    push_cast at e1
    rw [poly2Eval_head K b h]
    simp only [poly3Eval, poly3Derivative]
    linear_combination e1 + h * e2

/-- The checks under a rational polynomial: it is not zero, and `κ` and the
tables of `R` satisfy that equation. -/
def curvaturePolynomialCheck (P : List ℚ) (K : List (List ℚ)) (Rs : List (List (List ℚ))) : Bool :=
  !polyZero P && curvatureRestCheck [P] [] K Rs

/-- The antiderivative of `(P - κ)·exp(Q)`: `R·exp(Q)`, with `R` as `h` times
the tables. -/
theorem curvatureRest_deriv {P : List ℚ} {K : List (List ℚ)} {Rs : List (List (List ℚ))}
    (hR : curvatureRestCheck [P] [] K Rs = true) (α β : ℝ) {c η : ℝ} (hη : η * (2 * c) = -1)
    (x : ℝ) :
    HasDerivAt (fun t : ℝ => η * poly3Eval Rs t β η * Real.exp (α + β * t + c * t ^ 2))
      ((polyEval P x - poly2Eval K β η) * Real.exp (α + β * x + c * x ^ 2)) x := by
  have hq : HasDerivAt (fun t : ℝ => α + β * t + c * t ^ 2) (β + 2 * c * x) x := by
    have h1 := ((hasDerivAt_id x).const_mul β).const_add α
    have h2 := (hasDerivAt_pow 2 x).const_mul c
    refine (h1.add h2).congr_deriv ?_
    simp
    ring
  have hid := curvatureRest_identity x β η Rs [P] [] K hR
  simp only [poly2Eval, List.map_nil, mul_zero, add_zero, zero_add] at hid
  refine (((poly3Eval_hasDerivAt Rs β η x).const_mul η).mul hq.exp).congr_deriv ?_
  linear_combination (-Real.exp (α + β * x + c * x ^ 2)) * hid +
    (Real.exp (α + β * x + c * x ^ 2) * x * poly3Eval Rs x β η) * hη

/-- With a positive curvature a polynomial that is not zero times the
exponential of a quadratic is not integrable above a bound: far enough the
polynomial stays away from zero and the exponential above a constant. -/
theorem poly_exp_quadratic_not_integrableOn_Ioi {P : List ℚ} (hP : polyZero P = false)
    (α β : ℝ) {c : ℝ} (hc : 0 < c) (l : ℝ) {k : ℝ} (hk : k ≠ 0) :
    ¬ IntegrableOn (fun x : ℝ => k * (polyEval P x * Real.exp (α + β * x + c * x ^ 2)))
      (Ioi l) volume := by
  intro hi
  obtain ⟨δ, hδ, hev⟩ := eval_eventually_away (QSym.Limit.toPoly_ne_zero hP)
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.1 hev
  have hs : IntegrableOn (fun _ : ℝ => |k| * (δ * Real.exp α))
      (Ioi (max (max M l) (max (-β / c) 0))) volume := by
    refine Integrable.mono' (hi.mono_set (Ioi_subset_Ioi
      (le_trans (le_max_right _ _) (le_max_left _ _)))).norm aestronglyMeasurable_const ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun x hx => ?_)
    have hx' : max (max M l) (max (-β / c) 0) < x := hx
    have hxM : M ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx'.le
    have h1 : -β / c < x := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hx'
    have h0 : 0 < x := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hx'
    have h2 : 0 ≤ β + c * x := by
      rw [div_lt_iff₀ hc] at h1
      linarith
    have hp := hM x hxM
    rw [QSym.Limit.eval_toPoly] at hp
    rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg k) (mul_nonneg hδ.le (Real.exp_pos _).le)),
      norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul_of_nonneg_left (mul_le_mul hp
      (Real.exp_le_exp.2 (by nlinarith [mul_nonneg h0.le h2]))
      (Real.exp_pos _).le (abs_nonneg _)) (abs_nonneg k)
  rw [integrableOn_const] at hs
  rcases hs with h0 | hfin
  · exact (mul_pos (abs_pos.2 hk) (mul_pos hδ (Real.exp_pos _))).ne' h0
  · rw [Real.volume_Ioi] at hfin
    exact lt_irrefl _ hfin

/-- Nor below one. -/
theorem poly_exp_quadratic_not_integrableOn_Iic {P : List ℚ} (hP : polyZero P = false)
    (α β : ℝ) {c : ℝ} (hc : 0 < c) (u : ℝ) {k : ℝ} (hk : k ≠ 0) :
    ¬ IntegrableOn (fun x : ℝ => k * (polyEval P x * Real.exp (α + β * x + c * x ^ 2)))
      (Iic u) volume := by
  intro hi
  have hq : (QSym.Limit.toPoly P).comp (-Polynomial.X) ≠ 0 := fun h0 =>
    QSym.Limit.toPoly_ne_zero hP (by
      have h1 := congrArg (fun r : Polynomial ℝ => r.comp (-Polynomial.X)) h0
      simpa [Polynomial.comp_assoc] using h1)
  obtain ⟨δ, hδ, hev⟩ := eval_eventually_away hq
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.1 hev
  have hs : IntegrableOn (fun _ : ℝ => |k| * (δ * Real.exp α))
      (Iic (min (min (-M) u) (min (-β / c) 0))) volume := by
    refine Integrable.mono' (hi.mono_set (Iic_subset_Iic.2
      (le_trans (min_le_left _ _) (min_le_right _ _)))).norm aestronglyMeasurable_const ?_
    refine (ae_restrict_iff' measurableSet_Iic).2 (Filter.Eventually.of_forall fun x hx => ?_)
    have hx' : x ≤ min (min (-M) u) (min (-β / c) 0) := hx
    have hxM : M ≤ -x := by
      linarith [le_trans hx' (le_trans (min_le_left _ _) (min_le_left _ _))]
    have h1 : x ≤ -β / c := le_trans hx' (le_trans (min_le_right _ _) (min_le_left _ _))
    have h0 : x ≤ 0 := le_trans hx' (le_trans (min_le_right _ _) (min_le_right _ _))
    have h2 : β + c * x ≤ 0 := by
      rw [le_div_iff₀ hc] at h1
      linarith
    have hp := hM (-x) hxM
    rw [Polynomial.eval_comp, Polynomial.eval_neg, Polynomial.eval_X, neg_neg,
      QSym.Limit.eval_toPoly] at hp
    rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg k) (mul_nonneg hδ.le (Real.exp_pos _).le)),
      norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul_of_nonneg_left (mul_le_mul hp
      (Real.exp_le_exp.2 (by nlinarith [mul_nonneg_of_nonpos_of_nonpos h0 h2]))
      (Real.exp_pos _).le (abs_nonneg _)) (abs_nonneg k)
  rw [integrableOn_const] at hs
  rcases hs with h0 | hfin
  · exact (mul_pos (abs_pos.2 hk) (mul_pos hδ (Real.exp_pos _))).ne' h0
  · rw [Real.volume_Iic] at hfin
    exact lt_irrefl _ hfin

/-- Without a curvature and without a linear coefficient the exponential is a
constant, and a polynomial that is not zero is not integrable above a bound:
far enough it stays away from zero. -/
theorem poly_exp_constant_not_integrableOn_Ioi {P : List ℚ} (hP : polyZero P = false)
    (α l : ℝ) {k : ℝ} (hk : k ≠ 0) :
    ¬ IntegrableOn (fun x : ℝ => k * (polyEval P x * Real.exp (α + 0 * x + 0 * x ^ 2)))
      (Ioi l) volume := by
  intro hi
  obtain ⟨δ, hδ, hev⟩ := eval_eventually_away (QSym.Limit.toPoly_ne_zero hP)
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.1 hev
  have hs : IntegrableOn (fun _ : ℝ => |k| * (δ * Real.exp α)) (Ioi (max M l)) volume := by
    refine Integrable.mono' (hi.mono_set (Ioi_subset_Ioi (le_max_right _ _))).norm
      aestronglyMeasurable_const ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun x hx => ?_)
    have hx' : max M l < x := hx
    have hp := hM x (le_trans (le_max_left _ _) hx'.le)
    rw [QSym.Limit.eval_toPoly] at hp
    rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg k) (mul_nonneg hδ.le (Real.exp_pos _).le)),
      norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul_of_nonneg_left (mul_le_mul hp (Real.exp_le_exp.2 (by simp))
      (Real.exp_pos _).le (abs_nonneg _)) (abs_nonneg k)
  rw [integrableOn_const] at hs
  rcases hs with h0 | hfin
  · exact (mul_pos (abs_pos.2 hk) (mul_pos hδ (Real.exp_pos _))).ne' h0
  · rw [Real.volume_Ioi] at hfin
    exact lt_irrefl _ hfin

/-- Nor below one. -/
theorem poly_exp_constant_not_integrableOn_Iic {P : List ℚ} (hP : polyZero P = false)
    (α u : ℝ) {k : ℝ} (hk : k ≠ 0) :
    ¬ IntegrableOn (fun x : ℝ => k * (polyEval P x * Real.exp (α + 0 * x + 0 * x ^ 2)))
      (Iic u) volume := by
  intro hi
  have hq : (QSym.Limit.toPoly P).comp (-Polynomial.X) ≠ 0 := fun h0 =>
    QSym.Limit.toPoly_ne_zero hP (by
      have h1 := congrArg (fun r : Polynomial ℝ => r.comp (-Polynomial.X)) h0
      simpa [Polynomial.comp_assoc] using h1)
  obtain ⟨δ, hδ, hev⟩ := eval_eventually_away hq
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.1 hev
  have hs : IntegrableOn (fun _ : ℝ => |k| * (δ * Real.exp α)) (Iic (min (-M) u)) volume := by
    refine Integrable.mono' (hi.mono_set (Iic_subset_Iic.2 (min_le_right _ _))).norm
      aestronglyMeasurable_const ?_
    refine (ae_restrict_iff' measurableSet_Iic).2 (Filter.Eventually.of_forall fun x hx => ?_)
    have hx' : x ≤ min (-M) u := hx
    have hxM : M ≤ -x := by linarith [le_trans hx' (min_le_left _ _)]
    have hp := hM (-x) hxM
    rw [Polynomial.eval_comp, Polynomial.eval_neg, Polynomial.eval_X, neg_neg,
      QSym.Limit.eval_toPoly] at hp
    rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg k) (mul_nonneg hδ.le (Real.exp_pos _).le)),
      norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul_of_nonneg_left (mul_le_mul hp (Real.exp_le_exp.2 (by simp))
      (Real.exp_pos _).le (abs_nonneg _)) (abs_nonneg k)
  rw [integrableOn_const] at hs
  rcases hs with h0 | hfin
  · exact (mul_pos (abs_pos.2 hk) (mul_pos hδ (Real.exp_pos _))).ne' h0
  · rw [Real.volume_Iic] at hfin
    exact lt_irrefl _ hfin

/-- The powers of `h` in front of the tables of the rest, from the first on. -/
def restCoefs (h : Option ℝ) : List (List (List ℚ)) → ℕ → List (Option (Option ℝ))
  | [], _ => []
  | _ :: Rs, l => some (curvaturePower h (l + 1)) :: restCoefs h Rs (l + 1)

theorem restCoefs_defined (h : ℝ) (Rs : List (List (List ℚ))) (l : ℕ) :
    some none ∉ restCoefs (some h) Rs l := by
  induction Rs generalizing l with
  | nil => simp [restCoefs]
  | cons R Rs ih =>
    simp only [restCoefs, List.mem_cons, not_or]
    exact ⟨by simp [curvaturePower_some], ih (l + 1)⟩

theorem momentValue2_rest (x b h : ℝ) (Rs : List (List (List ℚ))) (l : ℕ) :
    momentValue2 x b (restCoefs (some h) Rs l) Rs = h ^ (l + 1) * poly3Eval Rs x b h := by
  induction Rs generalizing l with
  | nil => simp [restCoefs, momentValue2, poly3Eval]
  | cons R Rs ih =>
    simp only [restCoefs, momentValue2, poly3Eval, ih (l + 1), curvaturePower_some, coefReal]
    ring

/-- Without a linear part the rows of the powers of `c₁` do not stand: each
table of the rest is its first row. -/
def centralRest (central : Bool) (Rs : List (List (List ℚ))) : List (List (List ℚ)) :=
  if central then Rs.map fun R => [R.headD []] else Rs

/-- At a linear coefficient that is zero they have the same value. -/
theorem poly3Eval_central (x h : ℝ) (Rs : List (List (List ℚ))) :
    poly3Eval (Rs.map fun R => [R.headD []]) x 0 h = poly3Eval Rs x 0 h := by
  induction Rs with
  | nil => rfl
  | cons R Rs ih =>
    simp only [List.map_cons, poly3Eval, ih]
    cases R <;> simp [poly2Eval, polyEval]

/-- The sum of the monomials of the tables of the rest at a bound: `R` there. -/
private theorem rest_sum {a c1 w k : Option ℝ} {Rs : List (List (List ℚ))}
    {ms : List (Option ℝ)}
    (hm : MomentTerms a (momentCoefs c1 (restCoefs w Rs 0) Rs) Rs.flatten ms) (hk : Sums ms k)
    (l β η : ℝ) (ha : a = some l) (hc : c1 = some β) (hw : w = some η) :
    k = some (η * poly3Eval Rs l β η) := by
  subst ha hc hw
  rw [hk.value, hm.value l rfl (momentCoefs_defined β _ Rs (restCoefs_defined η Rs 0)),
    momentValue_coefs l β _ Rs (restCoefs_defined η Rs 0), momentValue2_rest]
  simp

/-- The same over the tables that stand: all of them, or without a linear
part their first rows. -/
private theorem central_sum {a c1 w k : Option ℝ} {Rs : List (List (List ℚ))}
    {ms : List (Option ℝ)} (central : Bool)
    (hcen : central = true → c1 = some (Numeric.denote (s := .real) (0 : ℚ)))
    (hm : MomentTerms a (momentCoefs c1 (restCoefs w (centralRest central Rs) 0)
      (centralRest central Rs)) (centralRest central Rs).flatten ms) (hk : Sums ms k)
    (l β η : ℝ) (ha : a = some l) (hc : c1 = some β) (hw : w = some η) :
    k = some (η * poly3Eval Rs l β η) := by
  have h := rest_sum hm hk l β η ha hc hw
  cases central with
  | false => exact h
  | true =>
    have hβ : β = 0 := by
      have h0 := hcen rfl
      rw [hc] at h0
      simpa [Numeric.denote] using h0
    subst hβ
    rw [h]
    simp only [centralRest, if_true, poly3Eval_central]

/-- The sum of the monomials of the rows of the moments: `κ`. -/
private theorem moments_sum {c1 w k : Option ℝ} {K : List (List ℚ)} {ms : List (Option ℝ)}
    (hm : MomentTerms c1 (curvatureCoefs w K 0) K ms) (hk : Sums ms k) (β η : ℝ)
    (hc : c1 = some β) (hw : w = some η) : k = some (poly2Eval K β η) := by
  subst hc hw
  rw [hk.value, hm.value β rfl (curvatureCoefs_defined _ K 0), momentValue_curvature]
  simp

/-- The value below the mask: undefined everywhere where a coefficient or the
scale is, and the polynomial times the exponential under the scale otherwise. -/
private theorem curvaturePolynomial_value {v : ℝ → Option ℝ} {S : Option (Option ℝ)}
    {P : List ℚ} {E : ℝ → Option ℝ} {c0 c1 c2 : Option ℝ} (hv : Bell v S none P (some E))
    (hE : Quadratic E (some c0) (some c1) (some c2)) :
    ((S = some none ∨ c0 = none ∨ c1 = none ∨ c2 = none) → ∀ x, v x = none) ∧
      ∀ α β c : ℝ, S ≠ some none → c0 = some α → c1 = some β → c2 = some c →
        ∀ x, v x = some (scaleReal S * (polyEval P x * Real.exp (α + β * x + c * x ^ 2))) := by
  have hvx : ∀ x, v x = scaleBy S (Value.mul (some (polyEval P x)) (Functions.expR.apply (E x))) :=
    fun x => hv.plain x
  refine ⟨fun hm x => ?_, fun α β c hS h0 h1 h2 x => ?_⟩
  · rw [hvx]
    rcases hm with rfl | hm
    · rfl
    · rw [hE.missing hm x]
      rcases S with _ | _ | s <;> simp [scaleBy, Value.mul, Function1.apply]
  · subst h0 h1 h2
    have hEx : E x = some (α + β * x + c * x ^ 2) := by
      rw [hE.equation]
      show some (α + (β * x + c * x ^ 2)) = some (α + β * x + c * x ^ 2)
      congr 1
      ring
    rw [hvx, hEx]
    rcases S with _ | _ | s
    · simp [scaleBy, scaleReal, Value.mul, Function1.apply, Functions.expR]
    · exact absurd rfl hS
    · simp [scaleBy, scaleReal, Value.mul, Function1.apply, Functions.expR]

/-- Such a value is observed as undefined beyond a bound. -/
private theorem undefined_above (strict : Bool) (a : Option ℝ) {v : ℝ → Option ℝ}
    (hv : ∀ x, v x = none) :
    partialIntegral volume (fun x => Value.mask (compare strict a (some x)) (v x)) = none := by
  apply if_neg
  intro hd
  rcases compare_lower_cases strict a with ⟨y, hy⟩ | hn
  · obtain ⟨r, hr⟩ := hd.1 y
    simp only [hy, hv] at hr
    cases hr
  · obtain ⟨r, hr⟩ := hd.1 0
    simp only [hn] at hr
    cases hr

private theorem undefined_below (strict : Bool) (b : Option ℝ) {v : ℝ → Option ℝ}
    (hv : ∀ x, v x = none) :
    partialIntegral volume (fun x => Value.mask (compare strict (some x) b) (v x)) = none := by
  apply if_neg
  intro hd
  rcases compare_upper_cases strict b with ⟨y, hy⟩ | hn
  · obtain ⟨r, hr⟩ := hd.1 y
    simp only [hy, hv] at hr
    cases hr
  · obtain ⟨r, hr⟩ := hd.1 0
    simp only [hn] at hr
    cases hr

/-- The exponential of the quadratic at a bound is undefined where a
coefficient or the bound is. -/
private theorem quadraticExp_missing {c0 c1 c2 o : Option ℝ}
    (h : c0 = none ∨ c1 = none ∨ c2 = none ∨ o = none) : symErfExp c0 c1 c2 o = none := by
  unfold symErfExp
  rcases h with rfl | rfl | rfl | rfl
  · rfl
  · cases c0 <;> rfl
  · cases c0 <;> cases Value.mul c1 o <;> rfl
  · cases c0 <;> cases c1 <;> rfl

private theorem quadraticExp_some (α β c t : ℝ) :
    symErfExp (some α) (some β) (some c) (some t) = some (Real.exp (α + β * t + c * t ^ 2)) := by
  simp [symErfExp, Value.add, Value.mul, Function1.apply, Functions.expR]
  ring

/-- The constant in front of the complement of the error function, and the
root in its argument, at real coefficients with a negative curvature; with a
positive one the constant is undefined. -/
private theorem curvatureConstant_values (α β : ℝ) {c : ℝ} (hne : c ≠ 0) {half : ℚ}
    {k g m pi : Option ℝ} (hk : k = some (Numeric.denote (s := .real) half))
    (hg : g = some (Numeric.denote (s := .real) (-1 / 4 : ℚ)))
    (hm : m = some (Numeric.denote (s := .real) (-1 : ℚ))) (hpi : pi = some Functions.pi) :
    (c < 0 → curvatureConstant (some α) (some β) (some c) k g m pi =
        some ((half : ℝ) * (Real.exp (α + -1 / 4 * c⁻¹ * (β * β)) * √(Real.pi * (-1 * c⁻¹)))) ∧
      Functions.sqrtR.apply (Value.mul m (some c)) = some (√(-1 * c))) ∧
    (0 < c → curvatureConstant (some α) (some β) (some c) k g m pi = none) := by
  constructor
  · intro hc
    have hpos' : Real.pi * c⁻¹ ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos Real.pi_pos.le (inv_lt_zero.2 hc).le
    constructor
    · rw [curvatureConstant, hk, hg, hm, hpi]
      simp [Value.mul, Value.add, Value.inv, hne, Function1.apply, Functions.expR,
        Functions.sqrtR, Functions.pi, Numeric.denote, hpos']
    · rw [hm]
      have : (0 : ℝ) ≤ -c := by linarith
      simp [Value.mul, Function1.apply, Functions.sqrtR, Numeric.denote, this]
  · intro hc
    have hneg : ¬ Real.pi * c⁻¹ ≤ 0 := not_le.2 (mul_pos Real.pi_pos (inv_pos.2 hc))
    have hroot : Functions.sqrtR.apply (Value.mul pi (Value.mul m (Value.inv (some c)))) = none := by
      rw [hm, hpi]
      simp [Value.inv, hne, Value.mul, Function1.apply, Functions.sqrtR, Functions.pi,
        Numeric.denote, hneg]
    rw [curvatureConstant, hroot]
    cases k <;> cases Functions.expR.apply
      (Value.add (some α) (Value.mul (Value.mul g (Value.inv (some c))) (Value.mul (some β) (some β)))) <;> rfl

/-- Where a coefficient is undefined so is the constant. -/
private theorem curvatureConstant_undefined {c0 c1 c2 : Option ℝ} (k g m pi : Option ℝ)
    (h : c0 = none ∨ c1 = none ∨ c2 = none) : curvatureConstant c0 c1 c2 k g m pi = none := by
  have hexp : Functions.expR.apply
      (Value.add c0 (Value.mul (Value.mul g (Value.inv c2)) (Value.mul c1 c1))) = none := by
    rcases h with rfl | rfl | rfl
    · rfl
    · cases c0 <;> cases Value.mul g (Value.inv c2) <;> rfl
    · cases c0 <;> cases g <;> rfl
  rw [curvatureConstant, hexp]
  cases k <;> rfl

/-- The closed form above a bound `a`: `-R(a)·exp(Q(a))` plus `κ` times the
integral of the exponential there, with the complement of the error function.
`ka` is `R` at the bound and `kk` is `κ`. -/
noncomputable def curvatureAbove (c0 c1 c2 k g m h pi ka kk a : Option ℝ) : Option ℝ :=
  Value.add (Value.mul m (Value.mul ka (symErfExp c0 c1 c2 a)))
    (Value.mul kk (Value.mul (curvatureConstant c0 c1 c2 k g m pi)
      (Functions.erfcR.apply (Value.mul (Functions.sqrtR.apply (Value.mul m c2))
        (Value.add a (Value.mul (Value.mul h (Value.inv c2)) c1))))))

/-- Below a bound `b`: `R(b)·exp(Q(b))` plus `κ` times the integral of the
exponential there. -/
noncomputable def curvatureBelow (c0 c1 c2 k g m h pi kb kk b : Option ℝ) : Option ℝ :=
  Value.add (Value.mul kb (symErfExp c0 c1 c2 b))
    (Value.mul kk (Value.mul (curvatureConstant c0 c1 c2 k g m pi)
      (Functions.erfcR.apply (Value.mul (Functions.sqrtR.apply (Value.mul m c2))
        (Value.add (Value.mul (Value.mul h (Value.inv c2)) c1) (Value.mul m b))))))

private theorem curvatureAbove_exp {c0 c1 c2 a : Option ℝ} (k g m h pi ka kk : Option ℝ)
    (he : symErfExp c0 c1 c2 a = none) : curvatureAbove c0 c1 c2 k g m h pi ka kk a = none := by
  rw [curvatureAbove, he]
  cases m <;> cases ka <;> rfl

private theorem curvatureAbove_constant {c0 c1 c2 : Option ℝ} {k g m pi : Option ℝ}
    (h ka kk a : Option ℝ) (hc : curvatureConstant c0 c1 c2 k g m pi = none) :
    curvatureAbove c0 c1 c2 k g m h pi ka kk a = none := by
  rw [curvatureAbove, hc]
  cases Value.mul m (Value.mul ka (symErfExp c0 c1 c2 a)) <;> cases kk <;> rfl

private theorem curvatureBelow_exp {c0 c1 c2 b : Option ℝ} (k g m h pi kb kk : Option ℝ)
    (he : symErfExp c0 c1 c2 b = none) : curvatureBelow c0 c1 c2 k g m h pi kb kk b = none := by
  rw [curvatureBelow, he]
  cases kb <;> rfl

private theorem curvatureBelow_constant {c0 c1 c2 : Option ℝ} {k g m pi : Option ℝ}
    (h kb kk b : Option ℝ) (hc : curvatureConstant c0 c1 c2 k g m pi = none) :
    curvatureBelow c0 c1 c2 k g m h pi kb kk b = none := by
  rw [curvatureBelow, hc]
  cases Value.mul kb (symErfExp c0 c1 c2 b) <;> cases kk <;> rfl

/-- Above a bound, under the scale. -/
theorem curvature_above_polynomial (strict : Bool) {a : Option ℝ} {v : ℝ → Option ℝ}
    {S : Option (Option ℝ)} {P : List ℚ} {E : ℝ → Option ℝ} {c0 c1 c2 : Option ℝ}
    (central : Bool) (K : List (List ℚ)) (Rs : List (List (List ℚ)))
    (hv : Bell v S none P (some E)) (hE : Quadratic E (some c0) (some c1) (some c2))
    (hP : curvaturePolynomialCheck P K Rs = true)
    (hcen : central = true → c1 = some (Numeric.denote (s := .real) (0 : ℚ)))
    (hS : scaleNonvanishing S)
    (hN : Nonvanishing c2 ∨ c1 = some (Numeric.denote (s := .real) (0 : ℚ)))
    {k g m h u pi ka kk : Option ℝ} {msa msk : List (Option ℝ)}
    (hma : MomentTerms a (momentCoefs c1
      (restCoefs (Value.mul u (Value.inv c2)) (centralRest central Rs) 0) (centralRest central Rs))
      (centralRest central Rs).flatten msa) (hka : Sums msa ka)
    (hmk : MomentTerms c1 (curvatureCoefs (Value.mul u (Value.inv c2)) K 0) K msk)
    (hkk : Sums msk kk)
    (hk : k = some (Numeric.denote (s := .real) (1 / 2 : ℚ)))
    (hg : g = some (Numeric.denote (s := .real) (-1 / 4 : ℚ)))
    (hm : m = some (Numeric.denote (s := .real) (-1 : ℚ)))
    (hh : h = some (Numeric.denote (s := .real) (1 / 2 : ℚ)))
    (hu : u = some (Numeric.denote (s := .real) (-1 / 2 : ℚ))) (hpi : pi = some Functions.pi) :
    partialIntegral volume (fun x => Value.mask (compare strict a (some x)) (v x)) =
      scaleBy S (curvatureAbove c0 c1 c2 k g m h pi ka kk a) := by
  simp only [curvaturePolynomialCheck, Bool.and_eq_true, Bool.not_eq_true'] at hP
  obtain ⟨hPz, hR⟩ := hP
  obtain ⟨hmiss, hval⟩ := curvaturePolynomial_value hv hE
  have hnone : scaleBy S none = none := by
    rcases S with _ | _ | s <;> simp [scaleBy, Value.mul]
  by_cases hund : S = some none ∨ c0 = none ∨ c1 = none ∨ c2 = none
  · rw [undefined_above strict a (hmiss hund)]
    rcases hund with rfl | hund
    · rfl
    · rw [curvatureAbove_constant h ka kk a (curvatureConstant_undefined k g m pi hund)]
      exact hnone.symm
  simp only [not_or] at hund
  obtain ⟨hS', h0, h1, h2⟩ := hund
  obtain ⟨α, rfl⟩ := Option.ne_none_iff_exists'.1 h0
  obtain ⟨β, rfl⟩ := Option.ne_none_iff_exists'.1 h1
  obtain ⟨c, rfl⟩ := Option.ne_none_iff_exists'.1 h2
  have hg' := hval α β c hS' rfl rfl rfl
  have hσ : scaleReal S ≠ 0 := by
    rcases S with _ | _ | s
    · simp [scaleReal]
    · exact absurd rfl hS'
    · exact hS s rfl
  rcases a with _ | l
  · rw [show partialIntegral volume (fun x => Value.mask (compare strict none (some x)) (v x)) =
        none from if_neg fun hd => by
          obtain ⟨r, hr⟩ := hd.1 0
          cases strict <;> cases hr]
    rw [curvatureAbove_exp k g m h pi ka kk (quadraticExp_missing (Or.inr (Or.inr (Or.inr rfl))))]
    exact hnone.symm
  have hcmp : ∀ x : ℝ, l < x → compare strict (some l) (some x) = some true := fun x hx => by
    cases strict <;> simp [compare, Value.lt, Value.le, hx, hx.le]
  by_cases hne : c = 0
  · -- No curvature: then there is no linear coefficient, and a polynomial that
    -- is not zero is not integrable beyond a bound. The closed form has the
    -- inverse of the curvature.
    subst hne
    have hβ : β = 0 := by
      rcases hN with hN | hN
      · exact absurd rfl (hN 0 rfl)
      · simpa [Numeric.denote] using Option.some.inj hN
    subst hβ
    have hn : partialIntegral volume
        (fun x => Value.mask (compare strict (some l) (some x)) (v x)) = none := by
      apply if_neg
      rintro ⟨_, hint⟩
      have hon : IntegrableOn
          (fun x : ℝ => scaleReal S * (polyEval P x * Real.exp (α + 0 * x + 0 * x ^ 2)))
          (Ioi l) volume := by
        refine (hint.integrableOn (s := Ioi l)).congr_fun (fun x hx => ?_) measurableSet_Ioi
        show (Value.mask (compare strict (some l) (some x)) (v x)).getD 0 = _
        rw [hcmp x hx, hg']
        rfl
      exact poly_exp_constant_not_integrableOn_Ioi hPz α l hσ hon
    rw [hn, curvatureAbove_constant h ka kk (some l)
      (curvatureConstant_vanishing (some α) (some 0) k g m pi)]
    exact hnone.symm
  obtain ⟨hlit, hpos⟩ := curvatureConstant_values α β hne hk hg hm hpi
  rcases lt_or_gt_of_ne hne with hc | hc
  · obtain ⟨hK, hRt⟩ := hlit hc
    have hη : -1 / (2 * c) * (2 * c) = -1 := by field_simp
    have hw : Value.mul u (Value.inv (some c)) = some (-1 / (2 * c)) := by
      rw [hu]
      simp [Value.mul, Value.inv, hne, Numeric.denote]
      field_simp
    have hka' := central_sum central hcen hma hka l β (-1 / (2 * c)) rfl rfl hw
    have hkk' := moments_sum hmk hkk β (-1 / (2 * c)) rfl hw
    have hIe : IntegrableOn (fun x : ℝ => Real.exp (α + β * x + c * x ^ 2)) (Ioi l) volume :=
      (gaussian_integrable α β c hc).integrableOn
    have hIP : IntegrableOn (fun x : ℝ => polyEval P x * Real.exp (α + β * x + c * x ^ 2))
        (Ioi l) volume := (gaussian_moments2 α β hc P).1.integrableOn
    have hI' : IntegrableOn (fun x : ℝ => (polyEval P x - poly2Eval K β (-1 / (2 * c))) *
        Real.exp (α + β * x + c * x ^ 2)) (Ioi l) volume := by
      refine IntegrableOn.congr_fun (hIP.sub (hIe.const_mul (poly2Eval K β (-1 / (2 * c)))))
        (fun x _ => ?_) measurableSet_Ioi
      simp only [Pi.sub_apply]
      ring
    have hT : Tendsto (fun t : ℝ => -1 / (2 * c) * poly3Eval Rs t β (-1 / (2 * c)) *
        Real.exp (α + β * t + c * t ^ 2)) atTop (𝓝 0) := by
      have h3 := (poly3_gaussian_vanishes Infinite.top α β hc β (-1 / (2 * c)) Rs).const_mul
        (-1 / (2 * c))
      rw [mul_zero] at h3
      exact h3.congr fun x => by ring
    have hrest := integral_Ioi_of_hasDerivAt_of_tendsto'
      (fun x _ => curvatureRest_deriv hR α β hη x) hI' hT
    have hsplit : ∫ x in Ioi l, polyEval P x * Real.exp (α + β * x + c * x ^ 2) =
        poly2Eval K β (-1 / (2 * c)) * (∫ x in Ioi l, Real.exp (α + β * x + c * x ^ 2)) -
          -1 / (2 * c) * poly3Eval Rs l β (-1 / (2 * c)) * Real.exp (α + β * l + c * l ^ 2) := by
      have hfun : (fun x : ℝ => polyEval P x * Real.exp (α + β * x + c * x ^ 2)) = fun x =>
          (polyEval P x - poly2Eval K β (-1 / (2 * c))) * Real.exp (α + β * x + c * x ^ 2) +
            poly2Eval K β (-1 / (2 * c)) * Real.exp (α + β * x + c * x ^ 2) := by
        funext x
        ring
      rw [hfun, integral_add hI' (hIe.const_mul _), hrest, integral_const_mul]
      ring
    have hI : ∀ l' : ℝ, IntegrableOn
        (fun x : ℝ => scaleReal S * (polyEval P x * Real.exp (α + β * x + c * x ^ 2))) (Ioi l')
        volume := fun l' => (gaussian_moments2 α β hc P).1.integrableOn.const_mul _
    rw [halfline_integral strict (some l) (some (Numeric.denote (s := .real) (-1 : ℚ))) rfl
      ⟨fun _ => rfl⟩ (HalfLineTerms.value hg' hI (fun h => by cases h) fun l' hl => by
        cases hl
        rfl)]
    have hH : h = some ((1 / 2 : ℝ)) := by rw [hh]; simp [Numeric.denote]
    have hM : m = some (-1 : ℝ) := by rw [hm]; simp [Numeric.denote]
    have harg : Value.mul (some (√(-1 * c)))
        (Value.add (some l) (Value.mul (Value.mul (some (1 / 2 : ℝ)) (Value.inv (some c))) (some β))) =
        some (√(-1 * c) * (l + 1 / 2 * c⁻¹ * β)) := by
      simp [Value.mul, Value.add, Value.inv, hne]
    rw [integral_const_mul, hsplit, gauss_Ioi α β hc l, curvatureAbove, hK, hRt, hH, harg,
      erfc_apply, hka', hkk', quadraticExp_some, hM]
    rcases S with _ | _ | s
    · simp only [scaleBy, scaleReal, Value.add, Value.mul, Option.some.injEq]
      push_cast
      ring
    · exact absurd rfl hS'
    · simp only [scaleBy, scaleReal, Value.add, Value.mul, Option.some.injEq]
      push_cast
      ring
  · have hn : partialIntegral volume
        (fun x => Value.mask (compare strict (some l) (some x)) (v x)) = none := by
      apply if_neg
      rintro ⟨_, hint⟩
      have hon : IntegrableOn
          (fun x : ℝ => scaleReal S * (polyEval P x * Real.exp (α + β * x + c * x ^ 2)))
          (Ioi l) volume := by
        refine (hint.integrableOn (s := Ioi l)).congr_fun (fun x hx => ?_) measurableSet_Ioi
        show (Value.mask (compare strict (some l) (some x)) (v x)).getD 0 = _
        rw [hcmp x hx, hg']
        rfl
      exact poly_exp_quadratic_not_integrableOn_Ioi hPz α β hc l hσ hon
    rw [hn, curvatureAbove_constant h ka kk (some l) (hpos hc)]
    exact hnone.symm

/-- Below a bound, under the scale. -/
theorem curvature_below_polynomial (strict : Bool) {b : Option ℝ} {v : ℝ → Option ℝ}
    {S : Option (Option ℝ)} {P : List ℚ} {E : ℝ → Option ℝ} {c0 c1 c2 : Option ℝ}
    (central : Bool) (K : List (List ℚ)) (Rs : List (List (List ℚ)))
    (hv : Bell v S none P (some E)) (hE : Quadratic E (some c0) (some c1) (some c2))
    (hP : curvaturePolynomialCheck P K Rs = true)
    (hcen : central = true → c1 = some (Numeric.denote (s := .real) (0 : ℚ)))
    (hS : scaleNonvanishing S)
    (hN : Nonvanishing c2 ∨ c1 = some (Numeric.denote (s := .real) (0 : ℚ)))
    {k g m h u pi kb kk : Option ℝ} {msb msk : List (Option ℝ)}
    (hmb : MomentTerms b (momentCoefs c1
      (restCoefs (Value.mul u (Value.inv c2)) (centralRest central Rs) 0) (centralRest central Rs))
      (centralRest central Rs).flatten msb) (hkb : Sums msb kb)
    (hmk : MomentTerms c1 (curvatureCoefs (Value.mul u (Value.inv c2)) K 0) K msk)
    (hkk : Sums msk kk)
    (hk : k = some (Numeric.denote (s := .real) (1 / 2 : ℚ)))
    (hg : g = some (Numeric.denote (s := .real) (-1 / 4 : ℚ)))
    (hm : m = some (Numeric.denote (s := .real) (-1 : ℚ)))
    (hh : h = some (Numeric.denote (s := .real) (-1 / 2 : ℚ)))
    (hu : u = some (Numeric.denote (s := .real) (-1 / 2 : ℚ))) (hpi : pi = some Functions.pi) :
    partialIntegral volume (fun x => Value.mask (compare strict (some x) b) (v x)) =
      scaleBy S (curvatureBelow c0 c1 c2 k g m h pi kb kk b) := by
  simp only [curvaturePolynomialCheck, Bool.and_eq_true, Bool.not_eq_true'] at hP
  obtain ⟨hPz, hR⟩ := hP
  obtain ⟨hmiss, hval⟩ := curvaturePolynomial_value hv hE
  have hnone : scaleBy S none = none := by
    rcases S with _ | _ | s <;> simp [scaleBy, Value.mul]
  by_cases hund : S = some none ∨ c0 = none ∨ c1 = none ∨ c2 = none
  · rw [undefined_below strict b (hmiss hund)]
    rcases hund with rfl | hund
    · rfl
    · rw [curvatureBelow_constant h kb kk b (curvatureConstant_undefined k g m pi hund)]
      exact hnone.symm
  simp only [not_or] at hund
  obtain ⟨hS', h0, h1, h2⟩ := hund
  obtain ⟨α, rfl⟩ := Option.ne_none_iff_exists'.1 h0
  obtain ⟨β, rfl⟩ := Option.ne_none_iff_exists'.1 h1
  obtain ⟨c, rfl⟩ := Option.ne_none_iff_exists'.1 h2
  have hg' := hval α β c hS' rfl rfl rfl
  have hσ : scaleReal S ≠ 0 := by
    rcases S with _ | _ | s
    · simp [scaleReal]
    · exact absurd rfl hS'
    · exact hS s rfl
  rcases b with _ | t
  · rw [show partialIntegral volume (fun x => Value.mask (compare strict (some x) none) (v x)) =
        none from if_neg fun hd => by
          obtain ⟨r, hr⟩ := hd.1 0
          cases strict <;> cases hr]
    rw [curvatureBelow_exp k g m h pi kb kk (quadraticExp_missing (Or.inr (Or.inr (Or.inr rfl))))]
    exact hnone.symm
  have hcmp : ∀ x : ℝ, x < t → compare strict (some x) (some t) = some true := fun x hx => by
    cases strict <;> simp [compare, Value.lt, Value.le, hx, hx.le]
  by_cases hne : c = 0
  · -- No curvature: then there is no linear coefficient, and a polynomial that
    -- is not zero is not integrable beyond a bound. The closed form has the
    -- inverse of the curvature.
    subst hne
    have hβ : β = 0 := by
      rcases hN with hN | hN
      · exact absurd rfl (hN 0 rfl)
      · simpa [Numeric.denote] using Option.some.inj hN
    subst hβ
    have hn : partialIntegral volume
        (fun x => Value.mask (compare strict (some x) (some t)) (v x)) = none := by
      apply if_neg
      rintro ⟨_, hint⟩
      have hon : IntegrableOn
          (fun x : ℝ => scaleReal S * (polyEval P x * Real.exp (α + 0 * x + 0 * x ^ 2)))
          (Iio t) volume := by
        refine (hint.integrableOn (s := Iio t)).congr_fun (fun x hx => ?_) measurableSet_Iio
        show (Value.mask (compare strict (some x) (some t)) (v x)).getD 0 = _
        rw [hcmp x hx, hg']
        rfl
      exact poly_exp_constant_not_integrableOn_Iic hPz α t hσ
        (integrableOn_Iic_iff_integrableOn_Iio.2 hon)
    rw [hn, curvatureBelow_constant h kb kk (some t)
      (curvatureConstant_vanishing (some α) (some 0) k g m pi)]
    exact hnone.symm
  obtain ⟨hlit, hpos⟩ := curvatureConstant_values α β hne hk hg hm hpi
  rcases lt_or_gt_of_ne hne with hc | hc
  · obtain ⟨hK, hRt⟩ := hlit hc
    have hη : -1 / (2 * c) * (2 * c) = -1 := by field_simp
    have hw : Value.mul u (Value.inv (some c)) = some (-1 / (2 * c)) := by
      rw [hu]
      simp [Value.mul, Value.inv, hne, Numeric.denote]
      field_simp
    have hkb' := central_sum central hcen hmb hkb t β (-1 / (2 * c)) rfl rfl hw
    have hkk' := moments_sum hmk hkk β (-1 / (2 * c)) rfl hw
    have hIe : IntegrableOn (fun x : ℝ => Real.exp (α + β * x + c * x ^ 2)) (Iic t) volume :=
      (gaussian_integrable α β c hc).integrableOn
    have hIP : IntegrableOn (fun x : ℝ => polyEval P x * Real.exp (α + β * x + c * x ^ 2))
        (Iic t) volume := (gaussian_moments2 α β hc P).1.integrableOn
    have hI' : IntegrableOn (fun x : ℝ => (polyEval P x - poly2Eval K β (-1 / (2 * c))) *
        Real.exp (α + β * x + c * x ^ 2)) (Iic t) volume := by
      refine IntegrableOn.congr_fun (hIP.sub (hIe.const_mul (poly2Eval K β (-1 / (2 * c)))))
        (fun x _ => ?_) measurableSet_Iic
      simp only [Pi.sub_apply]
      ring
    have hT : Tendsto (fun t : ℝ => -1 / (2 * c) * poly3Eval Rs t β (-1 / (2 * c)) *
        Real.exp (α + β * t + c * t ^ 2)) atBot (𝓝 0) := by
      have h3 := (poly3_gaussian_vanishes Infinite.bottom α β hc β (-1 / (2 * c)) Rs).const_mul
        (-1 / (2 * c))
      rw [mul_zero] at h3
      exact h3.congr fun x => by ring
    have hrest := integral_Iic_of_hasDerivAt_of_tendsto'
      (fun x _ => curvatureRest_deriv hR α β hη x) hI' hT
    have hsplit : ∫ x in Iic t, polyEval P x * Real.exp (α + β * x + c * x ^ 2) =
        poly2Eval K β (-1 / (2 * c)) * (∫ x in Iic t, Real.exp (α + β * x + c * x ^ 2)) +
          -1 / (2 * c) * poly3Eval Rs t β (-1 / (2 * c)) * Real.exp (α + β * t + c * t ^ 2) := by
      have hfun : (fun x : ℝ => polyEval P x * Real.exp (α + β * x + c * x ^ 2)) = fun x =>
          (polyEval P x - poly2Eval K β (-1 / (2 * c))) * Real.exp (α + β * x + c * x ^ 2) +
            poly2Eval K β (-1 / (2 * c)) * Real.exp (α + β * x + c * x ^ 2) := by
        funext x
        ring
      rw [hfun, integral_add hI' (hIe.const_mul _), hrest, integral_const_mul]
      ring
    have hI : ∀ u' : ℝ, IntegrableOn
        (fun x : ℝ => scaleReal S * (polyEval P x * Real.exp (α + β * x + c * x ^ 2))) (Iic u')
        volume := fun u' => (gaussian_moments2 α β hc P).1.integrableOn.const_mul _
    rw [upper_integral strict (some t) ⟨fun _ => rfl⟩
      (UpperTerms.value hg' hI (fun h => by cases h) fun u' hu' => by
        cases hu'
        rfl)]
    have hH : h = some ((-1 / 2 : ℝ)) := by rw [hh]; simp [Numeric.denote]
    have hM : m = some (-1 : ℝ) := by rw [hm]; simp [Numeric.denote]
    have harg : Value.mul (some (√(-1 * c)))
        (Value.add (Value.mul (Value.mul (some (-1 / 2 : ℝ)) (Value.inv (some c))) (some β))
          (Value.mul (some (-1 : ℝ)) (some t))) = some (√(-1 * c) * (-1 / 2 * c⁻¹ * β + -1 * t)) := by
      simp [Value.mul, Value.add, Value.inv, hne]
    rw [integral_const_mul, hsplit, gauss_Iic α β hc t, curvatureBelow, hK, hRt, hH, hM, harg,
      erfc_apply, hkb', hkk', quadraticExp_some]
    rcases S with _ | _ | s
    · simp only [scaleBy, scaleReal, Value.add, Value.mul, Option.some.injEq]
      push_cast
      ring
    · exact absurd rfl hS'
    · simp only [scaleBy, scaleReal, Value.add, Value.mul, Option.some.injEq]
      push_cast
      ring
  · have hn : partialIntegral volume
        (fun x => Value.mask (compare strict (some x) (some t)) (v x)) = none := by
      apply if_neg
      rintro ⟨_, hint⟩
      have hon : IntegrableOn
          (fun x : ℝ => scaleReal S * (polyEval P x * Real.exp (α + β * x + c * x ^ 2)))
          (Iio t) volume := by
        refine (hint.integrableOn (s := Iio t)).congr_fun (fun x hx => ?_) measurableSet_Iio
        show (Value.mask (compare strict (some x) (some t)) (v x)).getD 0 = _
        rw [hcmp x hx, hg']
        rfl
      exact poly_exp_quadratic_not_integrableOn_Iic hPz α β hc t hσ
        (integrableOn_Iic_iff_integrableOn_Iio.2 hon)
    rw [hn, curvatureBelow_constant h kb kk (some t) (hpos hc)]
    exact hnone.symm

/-- The same under a scale that may vanish: zero where the scale is, under its
mask, after the scale, the bound and the coefficients of the exponent. -/
theorem curvature_above_polynomial_masked (strict : Bool) {a : Option ℝ} {v : ℝ → Option ℝ}
    {s : Option ℝ} {P : List ℚ} {E : ℝ → Option ℝ} {c0 c1 c2 : Option ℝ}
    (central : Bool) (K : List (List ℚ)) (Rs : List (List (List ℚ)))
    (hv : Bell v (some s) none P (some E)) (hE : Quadratic E (some c0) (some c1) (some c2))
    (hP : curvaturePolynomialCheck P K Rs = true)
    (hcen : central = true → c1 = some (Numeric.denote (s := .real) (0 : ℚ)))
    (hN : Nonvanishing c2 ∨ c1 = some (Numeric.denote (s := .real) (0 : ℚ)))
    {k g m h u pi ka kk : Option ℝ} {msa msk : List (Option ℝ)}
    (hma : MomentTerms a (momentCoefs c1
      (restCoefs (Value.mul u (Value.inv c2)) (centralRest central Rs) 0) (centralRest central Rs))
      (centralRest central Rs).flatten msa) (hka : Sums msa ka)
    (hmk : MomentTerms c1 (curvatureCoefs (Value.mul u (Value.inv c2)) K 0) K msk)
    (hkk : Sums msk kk)
    (hk : k = some (Numeric.denote (s := .real) (1 / 2 : ℚ)))
    (hg : g = some (Numeric.denote (s := .real) (-1 / 4 : ℚ)))
    (hm : m = some (Numeric.denote (s := .real) (-1 : ℚ)))
    (hh : h = some (Numeric.denote (s := .real) (1 / 2 : ℚ)))
    (hu : u = some (Numeric.denote (s := .real) (-1 / 2 : ℚ))) (hpi : pi = some Functions.pi) :
    partialIntegral volume (fun x => Value.mask (compare strict a (some x)) (v x)) =
      after [s, a, c0, c1, c2] (Value.mask (Value.nonzero s)
        (Value.mul s (curvatureAbove c0 c1 c2 k g m h pi ka kk a))) := by
  obtain ⟨hmiss, hval⟩ := curvaturePolynomial_value hv hE
  rcases s with _ | σ
  · rw [undefined_above strict a (hmiss (Or.inl rfl))]
    rfl
  rcases a with _ | l
  · rw [show partialIntegral volume (fun x => Value.mask (compare strict none (some x)) (v x)) =
        none from if_neg fun hd => by
          obtain ⟨r, hr⟩ := hd.1 0
          cases strict <;> cases hr]
    rfl
  rcases c0 with _ | α
  · rw [undefined_above strict (some l) (hmiss (Or.inr (Or.inl rfl)))]
    rfl
  rcases c1 with _ | β
  · rw [undefined_above strict (some l) (hmiss (Or.inr (Or.inr (Or.inl rfl))))]
    rfl
  rcases c2 with _ | c
  · rw [undefined_above strict (some l) (hmiss (Or.inr (Or.inr (Or.inr rfl))))]
    rfl
  show _ = Value.mask (Value.nonzero (some σ)) _
  by_cases hs : σ = 0
  · subst hs
    rw [partialIntegral_zero fun x => by
      rw [hval α β c (by simp) rfl rfl rfl x]
      cases hcmp : compare strict (some l) (some x) with
      | none => cases strict <;> simp [compare, Value.lt, Value.le] at hcmp
      | some t => cases t <;> simp [Value.mask, scaleReal]]
    simp [Value.nonzero, Value.mask]
  · rw [curvature_above_polynomial strict central K Rs hv hE hP hcen
      (fun t ht => by cases ht; exact hs) hN hma hka hmk hkk hk hg hm hh hu hpi]
    simp [Value.nonzero, hs, Value.mask, scaleBy]

theorem curvature_below_polynomial_masked (strict : Bool) {b : Option ℝ} {v : ℝ → Option ℝ}
    {s : Option ℝ} {P : List ℚ} {E : ℝ → Option ℝ} {c0 c1 c2 : Option ℝ}
    (central : Bool) (K : List (List ℚ)) (Rs : List (List (List ℚ)))
    (hv : Bell v (some s) none P (some E)) (hE : Quadratic E (some c0) (some c1) (some c2))
    (hP : curvaturePolynomialCheck P K Rs = true)
    (hcen : central = true → c1 = some (Numeric.denote (s := .real) (0 : ℚ)))
    (hN : Nonvanishing c2 ∨ c1 = some (Numeric.denote (s := .real) (0 : ℚ)))
    {k g m h u pi kb kk : Option ℝ} {msb msk : List (Option ℝ)}
    (hmb : MomentTerms b (momentCoefs c1
      (restCoefs (Value.mul u (Value.inv c2)) (centralRest central Rs) 0) (centralRest central Rs))
      (centralRest central Rs).flatten msb) (hkb : Sums msb kb)
    (hmk : MomentTerms c1 (curvatureCoefs (Value.mul u (Value.inv c2)) K 0) K msk)
    (hkk : Sums msk kk)
    (hk : k = some (Numeric.denote (s := .real) (1 / 2 : ℚ)))
    (hg : g = some (Numeric.denote (s := .real) (-1 / 4 : ℚ)))
    (hm : m = some (Numeric.denote (s := .real) (-1 : ℚ)))
    (hh : h = some (Numeric.denote (s := .real) (-1 / 2 : ℚ)))
    (hu : u = some (Numeric.denote (s := .real) (-1 / 2 : ℚ))) (hpi : pi = some Functions.pi) :
    partialIntegral volume (fun x => Value.mask (compare strict (some x) b) (v x)) =
      after [s, b, c0, c1, c2] (Value.mask (Value.nonzero s)
        (Value.mul s (curvatureBelow c0 c1 c2 k g m h pi kb kk b))) := by
  obtain ⟨hmiss, hval⟩ := curvaturePolynomial_value hv hE
  rcases s with _ | σ
  · rw [undefined_below strict b (hmiss (Or.inl rfl))]
    rfl
  rcases b with _ | t
  · rw [show partialIntegral volume (fun x => Value.mask (compare strict (some x) none) (v x)) =
        none from if_neg fun hd => by
          obtain ⟨r, hr⟩ := hd.1 0
          cases strict <;> cases hr]
    rfl
  rcases c0 with _ | α
  · rw [undefined_below strict (some t) (hmiss (Or.inr (Or.inl rfl)))]
    rfl
  rcases c1 with _ | β
  · rw [undefined_below strict (some t) (hmiss (Or.inr (Or.inr (Or.inl rfl))))]
    rfl
  rcases c2 with _ | c
  · rw [undefined_below strict (some t) (hmiss (Or.inr (Or.inr (Or.inr rfl))))]
    rfl
  show _ = Value.mask (Value.nonzero (some σ)) _
  by_cases hs : σ = 0
  · subst hs
    rw [partialIntegral_zero fun x => by
      rw [hval α β c (by simp) rfl rfl rfl x]
      cases hcmp : compare strict (some x) (some t) with
      | none => cases strict <;> simp [compare, Value.lt, Value.le] at hcmp
      | some r => cases r <;> simp [Value.mask, scaleReal]]
    simp [Value.nonzero, Value.mask]
  · rw [curvature_below_polynomial strict central K Rs hv hE hP hcen
      (fun r hr => by cases hr; exact hs) hN hmb hkb hmk hkk hk hg hm hh hu hpi]
    simp [Value.nonzero, hs, Value.mask, scaleBy]

/-- The closed forms under a polynomial exist only where their constant
does. -/
theorem curvatureAbove_defined {c0 c1 c2 k g m h pi ka kk a : Option ℝ}
    (hd : Value.Defined (curvatureAbove c0 c1 c2 k g m h pi ka kk a)) :
    Value.Defined (curvatureConstant c0 c1 c2 k g m pi) :=
  ((Value.defined_mul _ _).1 ((Value.defined_mul _ _).1 ((Value.defined_add _ _).1 hd).2).2).1

theorem curvatureBelow_defined {c0 c1 c2 k g m h pi kb kk b : Option ℝ}
    (hd : Value.Defined (curvatureBelow c0 c1 c2 k g m h pi kb kk b)) :
    Value.Defined (curvatureConstant c0 c1 c2 k g m pi) :=
  ((Value.defined_mul _ _).1 ((Value.defined_mul _ _).1 ((Value.defined_add _ _).1 hd).2).2).1

end QSym.Distribution.StepSource
