import QSym.AxiomCheck
import QSym.DistributionPolynomialFibre

/-! A piecewise affine observation can change branch at a jump or fold.
We check the value at the cut separately, then invert each open cell.
An excluded preimage still contributes its strict zero-weight test. -/
noncomputable section
namespace QSym.Distribution.GraphFibre.AffineCut
open StepSource Set MeasureTheory Filter Topology

private theorem piece {s : ℝ → Prop} {f : ℝ → Option ℝ} {p : List ℚ} {a b : ℚ}
    (h : PolynomialOn s f p)
    (check : polyZero (polyAdd p (polyScale (-1) [b,a])) = true) (x : ℝ) (hx : s x) :
    f x = some ((a:ℝ)*x+b) := by
  rw [h.equation x hx, RationalLevel.sameValues check]
  simp [polyEval, mul_comm, add_comm]

private theorem invert {a b t z : ℚ} (ha : a ≠ 0) (ht : a*t+b = z) (x : ℝ) :
    (a:ℝ)*x+b = z ↔ x = (t:ℝ) := by
  have ht' : (a:ℝ)*t+b = z := by exact_mod_cast ht
  rw [← ht', add_left_inj, mul_right_inj' (show (a:ℝ) ≠ 0 by exact_mod_cast ha)]

private theorem atRoot (pred : ℝ → Option Bool) {g : ℝ → ℝ} {x : ℝ} {a : ℚ}
    (ha : a ≠ 0) (h : HasStrictDerivAt g (a:ℝ) x)
    {j : Option ℝ} (hj : RationalLevel.Jacobian a j) :
    maskedAtom pred g x = (Value.mask (pred x) j).map (x, ·) := by
  have ne : (a:ℝ) ≠ 0 := by exact_mod_cast ha
  unfold RationalLevel.Jacobian at hj
  rw [← hj]
  cases he : pred x with
  | none => simp [maskedAtom, he, Value.mask]
  | some b => cases b <;> simp [maskedAtom, he, Value.mask, Value.inv, h.hasDerivAt.deriv, ne, h]

theorem masked {f : ℝ → Option ℝ} {s t : List ℚ} (pred : ℝ → Option Bool)
    (query : Option ℝ) (z k m a b c d l r : ℚ)
    (hq : query = some (z:ℝ)) (hk : f k = some (m:ℝ)) (miss : m ≠ z)
    (ha : a ≠ 0) (hc : c ≠ 0) (hl : a*l+b = z) (hr : c*r+d = z)
    (left : PolynomialOn (Region.contains (.before k)) f s)
    (cl : polyZero (polyAdd s (polyScale (-1) [b,a])) = true)
    (right : PolynomialOn (Region.contains (.after k)) f t)
    (cr : polyZero (polyAdd t (polyScale (-1) [d,c])) = true)
    (u v : Option ℝ) (hu : u = some (l:ℝ)) (hv : v = some (r:ℝ))
    {i j : Option ℝ} (hi : RationalLevel.Jacobian a i) (hj : RationalLevel.Jacobian c j) :
    ((maskedKernel (some pred) (some f)).bind fun h => query.bind h) =
    let neg := scaleValue (Value.mask (u.bind pred) i) (diracValue u)
    let pos := scaleValue (Value.mask (v.bind pred) j) (diracValue v)
    if l < k then if k < r then addValue neg pos else neg
    else if k < r then pos else zeroValue := by
  subst query u v
  let g := fun x : ℝ => if x < k then (a:ℝ)*x+b else if (k:ℝ) < x then (c:ℝ)*x+d else (m:ℝ)
  have eq : f = fun x => some (g x) := by
    funext x
    unfold g
    split
    · exact piece left cl x ‹_›
    split
    · exact piece right cr x ‹_›
    · rw [show x = (k:ℝ) by linarith]
      exact hk
  have hm : Measurable g := by
    unfold g
    exact Measurable.ite (measurableSet_lt measurable_id measurable_const) (by fun_prop)
      (Measurable.ite (measurableSet_lt measurable_const measurable_id) (by fun_prop) measurable_const)
  rw [eq, maskedKernel_total _ _ hm]
  simp only [Option.some_bind]
  have roots (x : ℝ) : g x = (z:ℝ) ↔ (x = l ∧ l < k) ∨ (x = r ∧ k < r) := by
    rw [show l < k ↔ (l:ℝ) < k from Rat.cast_lt.symm, show k < r ↔ (k:ℝ) < r from Rat.cast_lt.symm]
    have hne : (m:ℝ) ≠ z := by exact_mod_cast miss
    unfold g
    split
    · rw [invert ha hl]
      constructor
      · intro h; exact .inl ⟨h, by linarith⟩
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> linarith
    split
    · rw [invert hc hr]
      constructor
      · intro h; exact .inr ⟨h, by linarith⟩
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> linarith
    · rw [iff_false_intro hne]
      constructor
      · exact False.elim
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> linarith
  have L (h : l < k) : maskedAtom pred g l = (Value.mask (pred l) i).map ((l:ℝ), ·) := by
    apply atRoot pred ha _ hi
    apply (affine_derivative (a:ℝ) b l).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds (Rat.cast_lt (K := ℝ) |>.mpr h)] with x hx
    simp [g, hx]
  have R (h : k < r) : maskedAtom pred g r = (Value.mask (pred r) j).map ((r:ℝ), ·) := by
    apply atRoot pred hc _ hj
    apply (affine_derivative (c:ℝ) d r).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds (Rat.cast_lt (K := ℝ) |>.mpr h)] with x hx
    simp [g, not_lt_of_ge hx.le, hx]
  by_cases h : l < k <;> by_cases e : k < r <;> simp only [h, e, if_true, if_false]
  · have ord : (l:ℝ) < r := Rat.cast_lt.mpr (h.trans e)
    rw [maskedAtoms_of_roots pred (xs := [(l:ℝ), (r:ℝ)]) (by simp [List.Sorted, ord])
      (fun x => by simp [roots, h, e]), List.mapM_cons, List.mapM_cons, L h, R e]
    cases Value.mask (pred l) i <;> cases Value.mask (pred r) j <;> rfl
  · rw [maskedAtoms_of_roots pred (xs := [(l:ℝ)]) (by simp [List.Sorted])
      (fun x => by simp [roots, h, e]), List.mapM_cons, L h]
    cases Value.mask (pred l) i <;> rfl
  · rw [maskedAtoms_of_roots pred (xs := [(r:ℝ)]) (by simp [List.Sorted])
      (fun x => by simp [roots, h, e]), List.mapM_cons, R e]
    cases Value.mask (pred r) j <;> rfl
  · rw [maskedAtoms_of_roots pred (xs := []) (by simp [List.Sorted])
      (fun x => by simp [roots, h, e])]
    rfl

#qsym_check_axioms masked
end QSym.Distribution.GraphFibre.AffineCut
