import QSym.Functions

/-!
Natural arguments in normal form.

Subtractions and additions of literals from a natural, one after the other,
are one subtraction or addition of a literal, and those of zero are none.
Each step keeps the partial value: `(n-1)-1` is `n-2` and is defined
exactly where `n-2` is, at `2 ≤ n`.
-/

namespace QSym
namespace NaturalArguments

theorem sub_sub (x a b c : Option ℕ) (i j k : ℕ) (ha : a = some i) (hb : b = some j) (hc : c = some k)
    (h : i + j = k) :
    Functions.subN.apply (Functions.subN.apply x a) b = Functions.subN.apply x c := by
  subst ha hb hc h
  cases x with
  | none => rfl
  | some v =>
    by_cases h1 : i ≤ v
    · by_cases h2 : j ≤ v - i
      · have h3 : i + j ≤ v := by omega
        simp [Function2.apply, Functions.subN, h1, h2, h3, Nat.sub_sub]
      · have h3 : ¬ i + j ≤ v := by omega
        simp [Function2.apply, Functions.subN, h1, h2, h3]
    · have h3 : ¬ i + j ≤ v := by omega
      simp [Function2.apply, Functions.subN, h1, h3]

theorem add_add (x a b c : Option ℕ) (i j k : ℕ) (ha : a = some i) (hb : b = some j) (hc : c = some k)
    (h : i + j = k) :
    Functions.addN.apply (Functions.addN.apply x a) b = Functions.addN.apply x c := by
  subst ha hb hc h
  cases x with
  | none => rfl
  | some v => simp [Function2.apply, Functions.addN, Nat.add_assoc]

/-- An addition of a literal and a subtraction of a smaller one: the
addition of their difference, which is defined everywhere. -/
theorem add_sub_le (x a b c : Option ℕ) (i j k : ℕ) (ha : a = some i) (hb : b = some j) (hc : c = some k)
    (h : j + k = i) :
    Functions.subN.apply (Functions.addN.apply x a) b = Functions.addN.apply x c := by
  subst ha hb hc h
  cases x with
  | none => rfl
  | some v =>
    have h1 : j ≤ v + (j + k) := by omega
    have h2 : v + (j + k) - j = v + k := by omega
    simp [Function2.apply, Functions.subN, Functions.addN, h1, h2]

/-- An addition of a literal and a subtraction of a larger one: the
subtraction of their difference, defined where it is. -/
theorem add_sub_gt (x a b c : Option ℕ) (i j k : ℕ) (ha : a = some i) (hb : b = some j) (hc : c = some k)
    (h : i + k = j) :
    Functions.subN.apply (Functions.addN.apply x a) b = Functions.subN.apply x c := by
  subst ha hb hc h
  cases x with
  | none => rfl
  | some v =>
    by_cases h1 : k ≤ v
    · have h2 : i + k ≤ v + i := by omega
      have h3 : v + i - (i + k) = v - k := by omega
      simp [Function2.apply, Functions.subN, Functions.addN, h1, h2, h3]
    · have h2 : ¬ i + k ≤ v + i := by omega
      simp [Function2.apply, Functions.subN, Functions.addN, h1, h2]

theorem sub_zero (x z : Option ℕ) (hz : z = some 0) : Functions.subN.apply x z = x := by
  subst hz
  cases x with
  | none => rfl
  | some v => simp [Function2.apply, Functions.subN]

theorem add_zero (x z : Option ℕ) (hz : z = some 0) : Functions.addN.apply x z = x := by
  subst hz
  cases x with
  | none => rfl
  | some v => simp [Function2.apply, Functions.addN]

theorem zero_add (x z : Option ℕ) (hz : z = some 0) : Functions.addN.apply z x = x := by
  subst hz
  cases x with
  | none => rfl
  | some v => simp [Function2.apply, Functions.addN]

end NaturalArguments
end QSym
