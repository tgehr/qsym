import QSym.DistributionCoordinateGrid

/-! Differentiation of partial real functions. Both the value at the
evaluation point and a whole neighbourhood must be available. -/
namespace QSym.Derivative
open Filter Topology Distribution.GraphFibre.Coordinates.Grid

noncomputable def atPoint (f : ℝ → Option ℝ) (x : ℝ) : Option ℝ := by
  classical
  let g := fun y => (f y).getD 0
  exact if (∀ᶠ y in 𝓝 x, (f y).isSome) ∧ DifferentiableAt ℝ g x
    then some (deriv g x) else none

noncomputable def value (f : Option (ℝ → Option ℝ)) : Option (ℝ → Option ℝ) :=
  f.map atPoint

theorem smooth {f d} (h : Slope f d) : value (some f) = some d := by
  obtain ⟨g, dg, _, hd, hf, he⟩ := h
  change some (atPoint f) = some d
  congr 1
  funext x
  have total : ∀ᶠ y in 𝓝 x, (f y).isSome := Eventually.of_forall (fun y => by rw [hf]; rfl)
  have eq : (fun y => (f y).getD 0) = g := funext (fun y => by rw [hf]; rfl)
  unfold atPoint
  rw [he]
  simp only [eq, total, (hd x).differentiableAt, and_self, if_true, (hd x).deriv]


open Set Distribution.StepSource Distribution.GraphFibre.Coordinates

private theorem joinCriterion {g : ℝ → ℝ} {p q : List ℚ} {x : ℝ}
    (left : g =ᶠ[𝓝[<] x] polyEval p) (right : g =ᶠ[𝓝[>] x] polyEval q) :
    DifferentiableAt ℝ g x ↔ g x = polyEval p x ∧ g x = polyEval q x ∧
      polyEval (polyDerivative p) x = polyEval (polyDerivative q) x := by
  have closeLeft (h : g x = polyEval p x) : g =ᶠ[𝓝[≤] x] polyEval p := by
    rw [← Iio_insert, nhdsWithin_insert]
    exact Filter.mem_sup.mpr ⟨h, left⟩
  have closeRight (h : g x = polyEval q x) : g =ᶠ[𝓝[≥] x] polyEval q := by
    rw [← Ioi_insert, nhdsWithin_insert]
    exact Filter.mem_sup.mpr ⟨h, right⟩
  constructor
  · intro h
    have hl := tendsto_nhds_unique (h.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (((polyEval_hasDerivAt p x).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' left.symm)
    have hr := tendsto_nhds_unique (h.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (((polyEval_hasDerivAt q x).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' right.symm)
    refine ⟨hl,hr,?_⟩
    have l := (polyEval_hasDerivAt p x).hasDerivWithinAt.congr_of_eventuallyEq (closeLeft hl) hl
    have r := (polyEval_hasDerivAt q x).hasDerivWithinAt.congr_of_eventuallyEq (closeRight hr) hr
    have ul := uniqueDiffOn_Iic x x right_mem_Iic
    have ur := uniqueDiffOn_Ici x x left_mem_Ici
    rw [← l.derivWithin ul, h.hasDerivAt.hasDerivWithinAt.derivWithin ul,
        ← r.derivWithin ur, h.hasDerivAt.hasDerivWithinAt.derivWithin ur]
  · rintro ⟨hl,hr,hd⟩
    apply (hasDerivAt_join (polyEval_hasDerivAt p) (polyEval_hasDerivAt q)
      (hl.symm.trans hr) hd x).differentiableAt.congr_of_eventuallyEq
    rw [← nhdsLT_sup_nhdsGE x]
    apply Filter.mem_sup.mpr
    constructor
    · filter_upwards [left, self_mem_nhdsWithin] with y h hy
      exact h.trans (if_pos (show y < x from hy)).symm
    · filter_upwards [closeRight hr, self_mem_nhdsWithin] with y h hy
      exact h.trans (if_neg (not_lt_of_ge (show x ≤ y from hy))).symm

/-- Two polynomial germs determine the derivative at a rational query.
    At a corner or jump the result is missing. A value assigned only at
    the query must also agree with both traces. -/
theorem localValue {lo hi} {a : ℚ} {f p q} (v : ℚ) {x : Option ℝ}
    (hx : x = some (a : ℝ))
    (hl : ordered lo a = true) (hr : orderedRight a hi = true)
    (l : PolynomialOn (leftCell lo a).contains f p)
    (r : PolynomialOn (rightCell a hi).contains f q)
    (hv : f a = some (v : ℝ)) :
    (value (some f)).bind (fun d => x.bind d) =
      if v = polyEvalQ p a ∧ v = polyEvalQ q a ∧
        polyEvalQ (polyDerivative p) a = polyEvalQ (polyDerivative q) a
      then some ((polyEvalQ (polyDerivative p) a : ℚ) : ℝ) else none := by
  classical
  have g := germs hl hr l r
  have near : ∀ᶠ y in 𝓝 (a:ℝ), (f y).isSome := by
    rw [← nhdsLT_sup_nhdsGE (a:ℝ), ← Ioi_insert, nhdsWithin_insert]
    refine Filter.mem_sup.mpr ⟨?_, Filter.mem_sup.mpr ⟨by simp [hv], ?_⟩⟩
    · have h : ∀ᶠ y in 𝓝[<] (a:ℝ), (leftCell lo a).contains y := by
        cases lo with
        | none => exact self_mem_nhdsWithin
        | some b =>
          have h : b < a := of_decide_eq_true hl
          exact inter_mem (mem_nhdsWithin_of_mem_nhds (lt_mem_nhds (Rat.cast_lt.mpr h : (b:ℝ) < a))) self_mem_nhdsWithin
      exact h.mono fun y hy => by simp [l.equation y hy]
    · have h : ∀ᶠ y in 𝓝[>] (a:ℝ), (rightCell a hi).contains y := by
        cases hi with
        | none => exact self_mem_nhdsWithin
        | some b =>
          have h : a < b := of_decide_eq_true hr
          exact inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (Rat.cast_lt.mpr h : (a:ℝ) < b)))
      exact h.mono fun y hy => by simp [r.equation y hy]
  have fv : coord f a = (v:ℝ) := by simp [coord,hv]
  have criterion := joinCriterion g.1 g.2
  rw [fv, ← polyEvalQ_cast, ← polyEvalQ_cast, ← polyEvalQ_cast, ← polyEvalQ_cast,
    Rat.cast_inj, Rat.cast_inj, Rat.cast_inj] at criterion
  subst x
  change atPoint f a = _
  unfold atPoint
  change (if (∀ᶠ y in 𝓝 (a:ℝ), (f y).isSome) ∧ DifferentiableAt ℝ (coord f) a
    then some (deriv (coord f) a) else none) = _
  by_cases diff : DifferentiableAt ℝ (coord f) a
  · rw [if_pos ⟨near,diff⟩, if_pos (criterion.mp diff), polyEvalQ_cast]
    have h := (criterion.mp diff).1
    have eq : coord f a = polyEval p a := by rw [fv,h,polyEvalQ_cast]
    have lft : coord f =ᶠ[𝓝[≤] (a:ℝ)] polyEval p := by
      rw [← Iio_insert, nhdsWithin_insert]
      exact Filter.mem_sup.mpr ⟨eq,g.1⟩
    have derivAt := (polyEval_hasDerivAt p (a:ℝ)).hasDerivWithinAt.congr_of_eventuallyEq lft eq
    have u := uniqueDiffOn_Iic (a:ℝ) a right_mem_Iic
    rw [← derivAt.derivWithin u, diff.hasDerivAt.hasDerivWithinAt.derivWithin u]
  · rw [if_neg (fun h => diff h.2), if_neg (mt criterion.mpr diff)]
end QSym.Derivative
