import QSym.Readable
import QSym.Summation
import QSym.DistributionMixture

/-! A bounded choice is a finite presentation, including under a fixed
point. A countable series with a zero tail can have the same scalar
observations but is not a finite presentation. In particular no rewrite
identifies two presentations under an arbitrary higher-order function. -/
noncomputable section
namespace QSym.Distribution

def rangeRows {α : Type} (k : ℕ → Option (D α)) : ℕ → Option (D α)
  | 0 => zeroValue
  | 1 => k 0
  | n+2 => addValue (scaleValue (some ((1 : ℤ) : ℝ)) (rangeRows k (n+1))) (k (n+1))

def rangeValue {α : Type} (n : Option ℕ) (k : Option (ℕ → Option (D α))) : Option (D α) :=
  k.bind fun f => n.bind (rangeRows f)

theorem range_none_left {α : Type} (k : Option (ℕ → Option (D α))) :
    rangeValue none k = none := by cases k <;> rfl

theorem range_none_right {α : Type} (n : Option ℕ) :
    rangeValue n (none : Option (ℕ → Option (D α))) = none := rfl

/-- Observe a bounded choice with an arbitrary, possibly partial test.
Even a zero-weight contribution is evaluated at every included index. -/
theorem pair_range {α : Type} (k : ℕ → Option (D α)) (t : α → Option ℝ) (n : ℕ) :
    (rangeRows k n).bind (integrate · t) =
      Summation.finite (Finset.range n) (fun i => (k i).bind (integrate · t)) := by
  induction n with
  | zero => rw [Finset.range_zero, Summation.finite_empty]; rfl
  | succ n ih =>
    rw [Summation.range_succ, ← ih]
    cases n with
    | zero =>
      cases h : k 0 <;> simp [rangeRows, h, zeroValue, integrate]
    | succ n =>
      rw [rangeRows]
      cases h : rangeRows k (n+1) <;> cases hk : k (n+1) <;>
        simp [addValue, scaleValue, integrate, Value.add, Value.mul]
      rename_i a b
      cases integrate a t <;> cases integrate b t <;> simp

theorem mass_rangeValue {α : Type} (n : Option ℕ) (k : ℕ → Option (D α)) :
    massValue (rangeValue n (some k)) =
      Summation.rangeValue (some fun i => massValue (k i)) n := by
  cases n with
  | none => rfl
  | some n => exact pair_range k _ n


/-- A strict linear operation on presentations commutes with finite
choice. This includes both ordinary composition and real chart composition. -/
theorem range_map {α β : Type} (n : Option ℕ) (k : ℕ → Option (D α))
    (op : Option (D α) → Option (D β))
    (hm : op none = none) (hz : op zeroValue = zeroValue)
    (ha : ∀ x y, op (addValue x y) = addValue (op x) (op y))
    (hs : ∀ r x, op (scaleValue r x) = scaleValue r (op x)) :
    op (rangeValue n (some k)) = rangeValue n (some fun i => op (k i)) := by
  cases n with
  | none => exact hm
  | some n =>
    change op (rangeRows k n) = rangeRows (fun i => op (k i)) n
    induction n with
    | zero => exact hz
    | succ n ih =>
      cases n with
      | zero => rfl
      | succ n => rw [rangeRows, rangeRows, ha, hs, ih]

theorem weight_rangeValue {α : Type} (n : Option ℕ)
    (f : Option (α → Option ℝ)) (f' : ℕ → Option (α → Option ℝ))
    (k : ℕ → Option (D α)) (hf : ∀ i, f' i = f) :
    weightValue f (rangeValue n (some k)) =
      f.bind (fun _ => rangeValue n (some (fun i => weightValue (f' i) (k i)))) := by
  obtain rfl : f' = fun _ => f := funext hf
  cases f with
  | none => rfl
  | some g =>
    exact range_map n k (weightValue (some g)) rfl rfl
      (weight_addValue _) (weight_scaleValue _)

theorem bind_rangeValue {α β : Type} (n : Option ℕ) (k : ℕ → Option (D α))
    (g : Option (α → Option (D β))) (g' : ℕ → Option (α → Option (D β)))
    (hg : ∀ i, g' i = g) :
    bindValue (rangeValue n (some k)) g =
      g.bind (fun _ => rangeValue n (some (fun i => bindValue (k i) (g' i)))) := by
  obtain rfl : g' = fun _ => g := funext hg
  cases g with
  | none => exact bind_none_right _
  | some f =>
    exact range_map n k (fun d => bindValue d (some f)) rfl rfl
      (fun _ _ => bind_addValue _ _ _) (fun _ _ => bind_scaleValue _ _ _)

namespace GraphFibre
theorem realBind_rangeValue {α : Type} (n : Option ℕ) (k : ℕ → Option (D α))
    (g : Option (α → Option (D ℝ))) (g' : ℕ → Option (α → Option (D ℝ)))
    (hg : ∀ i, g' i = g) :
    realBindValue (rangeValue n (some k)) g =
      g.bind (fun _ => rangeValue n (some (fun i => realBindValue (k i) (g' i)))) := by
  obtain rfl : g' = fun _ => g := funext hg
  cases g with
  | none => exact realBind_none_right _
  | some f =>
    exact range_map n k (fun d => realBindValue d (some f)) rfl rfl
      (fun _ _ => realBind_addValue _ _ _) (fun _ _ => realBind_scaleValue _ _ _)
end GraphFibre

end QSym.Distribution

namespace QSym.Readable
abbrev rangeD {Γ : List Binding.Ty} {a : Binding.Ty} (n : Binding.Expr Γ (.scalar .natural))
    (f : Binding.Expr Γ (.arrow (.scalar .natural) (.distribution a))) :
    Binding.Expr Γ (.distribution a) := .binary Distribution.rangeValue n f
end QSym.Readable
