import QSym.CellProduct
import QSym.Convolution

/-! A factor's displayed law may agree with its original presentation only
on bounded measurable tests. A rectangle event uses one measurable test per
coordinate, so these separate observations determine the product probability.
No integration order changes and no partial program contexts are rewritten. -/
noncomputable section
namespace QSym.Distribution.IndependentProduct
open scoped Classical
variable {α : Type}

/-- An indicator that also fails the test when a required lookup is missing. -/
def rectangle (n : ℕ) (s : ℕ → Set α) (row : PointRow α) : ℝ :=
  if ∀ i < n, ∃ x, row.2 0 i = some x ∧ x ∈ s i then 1 else 0

private theorem rectangle_append (s : ℕ → Set α) (xs : List α) (x : α) :
    rectangle (xs ++ [x]).length s (cellRow (xs ++ [x])) =
      rectangle xs.length s (cellRow xs) * (s xs.length).indicator (fun _ => (1 : ℝ)) x := by
  have split : (∀ i < (xs ++ [x]).length, ∃ y, (xs ++ [x])[i]? = some y ∧ y ∈ s i) ↔
      (∀ i < xs.length, ∃ y, xs[i]? = some y ∧ y ∈ s i) ∧ x ∈ s xs.length := by
    constructor
    · intro h
      refine ⟨fun i hi => ?_, ?_⟩
      · simpa only [List.getElem?_append_left hi] using h i (by simp; omega)
      · simpa using h xs.length (by simp)
    · rintro ⟨h,hx⟩ i hi
      simp only [List.length_append, List.length_singleton] at hi
      rcases (Nat.le_of_lt_succ hi).eq_or_lt with e|lt
      · subst i; simpa
      · rw [List.getElem?_append_left lt]
        exact h i lt
  unfold rectangle
  change (if ∀ i < (xs ++ [x]).length, ∃ y, (xs ++ [x])[i]? = some y ∧ y ∈ s i then 1 else 0) =
    (if ∀ i < xs.length, ∃ y, xs[i]? = some y ∧ y ∈ s i then 1 else 0) * _
  rw [if_congr split rfl rfl]
  by_cases hx : x ∈ s xs.length <;> simp [hx]

private theorem event_scale (d : D α) (f : α → ℝ) (p c : ℝ)
    (event : integrate d (fun x => some (f x)) = some p)
    (unit : integrate d (fun _ => some 1) = some 1) :
    integrate d (fun x => some (c * f x)) = some (c * p) := by
  by_cases hc : c = 0
  · subst c
    simp only [zero_mul]
    rw [integrate_constant_defined d 0 ⟨_,unit⟩, unit]
    simp [Value.mul]
  · exact (integrate_scale_test d c hc (fun x => some (f x))).trans
      (congrArg (Value.mul (some c)) event)

/-- Any carrier is allowed when the marginal event integrals are known. -/
theorem cell_rectangle (n : ℕ) (d : ℕ → Option (D α)) (s : ℕ → Set α) (p : ℕ → ℝ)
    (hp : ∀ j < n, RawIntegral (d j) ((s j).indicator (fun _ => (1:ℝ))) (p j))
    (unit : ∀ j < n, massValue (d j) = some 1) :
    RawIntegral (cellProduct n d) (rectangle n s) (∏ j ∈ Finset.range n, p j) := by
  let m (j : ℕ) := (d j).getD .invalid
  have aux (r : ℕ) (xs : List α) (len : xs.length + r = n) :
      RawIntegral (extend m cellRow r xs) (rectangle n s)
        (rectangle xs.length s (cellRow xs) * ∏ j ∈ Finset.range r, p (xs.length+j)) := by
    induction r generalizing xs with
    | zero =>
      simp only [Nat.add_zero] at len
      rw [Finset.range_zero, Finset.prod_empty, mul_one, ← len]
      rfl
    | succ r ih =>
      unfold RawIntegral at *
      rw [extend, integrate_bind]
      simp_rw [fun x => ih (xs ++ [x]) (by simp; omega), rectangle_append]
      have h : xs.length < n := by omega
      have ev : integrate (m xs.length)
          (fun x => some ((s xs.length).indicator (fun _ => (1:ℝ)) x)) = some (p xs.length) :=
        (integrate_getD (d xs.length) _).trans (hp _ h)
      have hu : integrate (m xs.length) (fun _ => some 1) = some 1 :=
        (integrate_getD (d xs.length) _).trans (unit _ h)
      rw [Finset.prod_range_succ']
      simp only [List.length_append, List.length_singleton, Nat.add_assoc, Nat.add_zero,
        Nat.add_comm 1, ← mul_assoc]
      refine Eq.trans ?_ (event_scale _ _ _ _ ev hu)
      apply congrArg (integrate (m xs.length))
      funext x
      congr 1
      ring
  simpa [cellProduct, independent, rectangle, m] using aux n [] (by simp)

/-- Measurable rectangles transfer from the displayed real marginals. -/
theorem cell_events (n : ℕ) (d e : ℕ → Option (D ℝ))
    (he : ∀ j < n, BoundedEq (d j) (e j)) (s : ℕ → Set ℝ)
    (hs : ∀ j < n, MeasurableSet (s j)) (p : ℕ → ℝ)
    (hp : ∀ j < n, RawIntegral (e j) ((s j).indicator (fun _ => (1:ℝ))) (p j))
    (unit : ∀ j < n, massValue (d j) = some 1) :
    RawIntegral (cellProduct n d) (rectangle n s) (∏ j ∈ Finset.range n, p j) :=
  cell_rectangle n d s p (fun j hj => ((he j hj).event (hs j hj)).trans (hp j hj)) unit

#qsym_check_axioms rectangle_append
#qsym_check_axioms event_scale
#qsym_check_axioms cell_rectangle
#qsym_check_axioms cell_events
end QSym.Distribution.IndependentProduct
