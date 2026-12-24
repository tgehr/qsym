import QSym.ShiftedMoment

/-! Bounds in the terms of a sum over the naturals that do not bound the index alone:
a test that does not read the index leaves the sum, and x+k≤m bounds k by m-x where
x≤m. -/
noncomputable section
namespace QSym.SummationOffset
open Summation

/-- A test that does not read the index, over a nonempty index type: the sum of zeros
is zero, and a missing test is missing on both sides. -/
theorem invariant_mask {ι α : Type} [AddCommMonoid α] [TopologicalSpace α] [T2Space α]
    (w : α → ℝ) (hw : w 0 = 0) (i : ι) (p : Option Bool) (f : ι → Option α) :
    value w (some (fun k => Value.mask p (f k))) = Value.mask p (value w (some f)) := by
  rcases p with _ | _ | _
  · rw [undefined_term w _ i (by rfl)]; rfl
  · have : (fun k => Value.mask (some false) (f k)) = fun _ : ι => some 0 := rfl
    rw [this]; simp [value, Value.mask, hw, summable_zero]
  · rfl

/-- The index of a sum with naturals beside it. -/
inductive Index where
  | index
  | left (p : Index) (q : Option ℕ)
  | right (q : Option ℕ) (p : Index)

namespace Index

def eval : Index → ℕ → Option ℕ
  | .index, i => some i
  | .left p q, i => Functions.addN.apply (p.eval i) q
  | .right q p, i => Functions.addN.apply q (p.eval i)

/-- What is beside the index. -/
def rest : Index → Option ℕ
  | .index => some 0
  | .left .index q => q
  | .left p q => Functions.addN.apply p.rest q
  | .right q .index => q
  | .right q p => Functions.addN.apply q p.rest

theorem eval_eq (p : Index) (i : ℕ) : p.eval i = p.rest.map (· + i) := by
  induction p with
  | index => simp [eval, rest]
  | left p q ih =>
    have step : ∀ r : Option ℕ, p.eval i = r.map (· + i) →
        (Index.left p q).eval i = (Functions.addN.apply r q).map (· + i) := by
      intro r h
      simp only [eval, h]
      cases r <;> cases q <;> simp [Functions.addN, Function2.apply]
      omega
    cases p with
    | index => rw [step (some 0) (by simp [eval])]; cases q <;> simp [Functions.addN, Function2.apply, rest]
    | left p' q' => exact step _ ih
    | right q' p' => exact step _ ih
  | right q p ih =>
    have step : ∀ r : Option ℕ, p.eval i = r.map (· + i) →
        (Index.right q p).eval i = (Functions.addN.apply q r).map (· + i) := by
      intro r h
      simp only [eval, h]
      cases r <;> cases q <;> simp [Functions.addN, Function2.apply]
      omega
    cases p with
    | index => rw [step (some 0) (by simp [eval])]; cases q <;> simp [Functions.addN, Function2.apply, rest]
    | left p' q' => exact step _ ih
    | right q' p' => exact step _ ih

/-- The same sum at an index that may be missing. -/
def read : Index → Option ℕ → Option ℕ
  | .index, i => i
  | .left p q, i => Functions.addN.apply (p.read i) q
  | .right q p, i => Functions.addN.apply q (p.read i)

/-- With the index in front, as the geometric series read an exponent. -/
theorem first (p : Index) (i : Option ℕ) : p.read i = Functions.addN.apply i p.rest := by
  cases i with
  | none =>
    have h : ∀ p : Index, p.read none = none := by
      intro p
      induction p with
      | index => rfl
      | left p q ih => simp [read, ih, Functions.addN, Function2.apply]
      | right q p ih => cases q <;> simp [read, ih, Functions.addN, Function2.apply]
    rw [h]; simp [Functions.addN, Function2.apply]
  | some i =>
    have h : ∀ p : Index, p.read (some i) = p.eval i := by
      intro p
      induction p with
      | index => rfl
      | left p q ih => simp only [read, eval, ih]
      | right q p ih => simp only [read, eval, ih]
    rw [h, p.eval_eq]
    cases p.rest <;> simp [Functions.addN, Function2.apply]
    omega

end Index

variable {α : Type}

theorem mask_le [Zero α] (p : Index) (b : Option ℕ) (i : ℕ) (x : Option α) :
    Value.mask (Functions.leN.apply (p.eval i) b) x =
      Value.mask (Functions.leN.apply p.rest b)
        (Value.mask (Functions.leN.apply (some i) (Functions.subN.apply b p.rest)) x) := by
  rw [p.eval_eq]
  cases p.rest with
  | none => cases b <;> simp [Functions.leN, Function2.apply, Value.mask]
  | some r =>
    cases b with
    | none => simp [Functions.leN, Function2.apply, Value.mask]
    | some b =>
      by_cases h : r ≤ b
      · have e : (r + i ≤ b) = (i ≤ b - r) := propext (by omega)
        simp [Functions.leN, Functions.subN, Function2.apply, Value.mask, h, e]
      · have e : ¬ r + i ≤ b := by omega
        simp [Functions.leN, Functions.subN, Function2.apply, Value.mask, h, e]

theorem mask_lt [Zero α] (p : Index) (b : Option ℕ) (i : ℕ) (x : Option α) :
    Value.mask (Functions.ltN.apply (p.eval i) b) x =
      Value.mask (Functions.leN.apply p.rest b)
        (Value.mask (Functions.ltN.apply (some i) (Functions.subN.apply b p.rest)) x) := by
  rw [p.eval_eq]
  cases p.rest with
  | none => cases b <;> simp [Functions.leN, Functions.ltN, Function2.apply, Value.mask]
  | some r =>
    cases b with
    | none => simp [Functions.leN, Functions.ltN, Function2.apply, Value.mask]
    | some b =>
      by_cases h : r ≤ b
      · have e : (r + i < b) = (i < b - r) := propext (by omega)
        simp [Functions.leN, Functions.ltN, Functions.subN, Function2.apply, Value.mask, h, e]
      · have e : ¬ r + i < b := by omega
        simp [Functions.leN, Functions.ltN, Functions.subN, Function2.apply, Value.mask, h, e]

/-- From below: every index where what is beside it is above the bound already. -/
theorem sum_ge [AddCommMonoid α] [TopologicalSpace α] [T2Space α] (w : α → ℝ) (p : Index) (b : Option ℕ)
    (f : ℕ → Option α) :
    value w (some (fun i => Value.mask (Functions.leN.apply b (p.eval i)) (f i))) =
      Binding.conditionalValue (Functions.leN.apply b p.rest) (value w (some f))
        (value w (some (fun i => Value.mask (Functions.leN.apply (Functions.subN.apply b p.rest) (some i)) (f i)))) := by
  simp only [p.eval_eq]
  cases p.rest with
  | none => rw [undefined_term w _ 0 (by cases b <;> simp [Functions.leN, Function2.apply, Value.mask])]; cases b <;> simp [Functions.leN, Function2.apply, Binding.conditionalValue]
  | some r =>
    cases b with
    | none => rw [undefined_term w _ 0 (by simp [Functions.leN, Function2.apply, Value.mask])]; simp [Functions.leN, Function2.apply, Binding.conditionalValue]
    | some b =>
      by_cases h : b ≤ r
      · have e : ∀ i, b ≤ r + i := fun i => by omega
        simp [Functions.leN, Function2.apply, Value.mask, Binding.conditionalValue, h, e]
      · have e : ∀ i, (b ≤ r + i) = (b - r ≤ i) := fun i => propext (by omega)
        have k : r ≤ b := by omega
        simp [Functions.leN, Functions.subN, Function2.apply, Value.mask, Binding.conditionalValue, h, k, e]

theorem sum_gt [AddCommMonoid α] [TopologicalSpace α] [T2Space α] (w : α → ℝ) (p : Index) (b : Option ℕ)
    (f : ℕ → Option α) :
    value w (some (fun i => Value.mask (Functions.ltN.apply b (p.eval i)) (f i))) =
      Binding.conditionalValue (Functions.ltN.apply b p.rest) (value w (some f))
        (value w (some (fun i => Value.mask (Functions.ltN.apply (Functions.subN.apply b p.rest) (some i)) (f i)))) := by
  simp only [p.eval_eq]
  cases p.rest with
  | none => rw [undefined_term w _ 0 (by cases b <;> simp [Functions.ltN, Function2.apply, Value.mask])]; cases b <;> simp [Functions.ltN, Function2.apply, Binding.conditionalValue]
  | some r =>
    cases b with
    | none => rw [undefined_term w _ 0 (by simp [Functions.ltN, Function2.apply, Value.mask])]; simp [Functions.ltN, Function2.apply, Binding.conditionalValue]
    | some b =>
      by_cases h : b < r
      · have e : ∀ i, b < r + i := fun i => by omega
        simp [Functions.ltN, Function2.apply, Value.mask, Binding.conditionalValue, h, e]
      · have e : ∀ i, (b < r + i) = (b - r < i) := fun i => propext (by omega)
        have k : r ≤ b := by omega
        simp [Functions.ltN, Functions.subN, Function2.apply, Value.mask, Binding.conditionalValue, h, k, e]

end QSym.SummationOffset
