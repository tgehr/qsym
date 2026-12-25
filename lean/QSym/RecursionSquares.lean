import QSym.RecursionFraction
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! A recursion on the naturals whose rows are a quadratic function of the value
v before that is a square in y = a·v+s, y² for the next y, as 1-(1-v)² is, or two
less than one, y²-2: by the powers of the first y, by those of two numbers u and
1/u whose sum it is, or by the cosine of the multiples of an angle. -/
namespace QSym.Recursion.Squares
open Value

/-- a·v²+b·v+c. -/
noncomputable def quadratic (a b c v : Option ℝ) : Option ℝ := add (add (mul a (mul v v)) (mul b v)) c
/-- 2^n. -/
noncomputable def doubled (n : Option ℕ) : Option ℕ := Functions.powNN.apply (some 2) n
/-- (y-s)·i. -/
noncomputable def back (m s i y : Option ℝ) : Option ℝ := mul (add y (mul m s)) i

private theorem doubled_some (n : ℕ) : doubled (some n) = some (2^n) := by simp [doubled, Function2.apply, Functions.powNN]
private theorem quadratic_none (a b c : Option ℝ) : quadratic a b c none = none := by
  cases a <;> cases b <;> cases c <;> simp [quadratic, Value.mul, Value.add]
private theorem quadratic_some (a b c v : ℝ) : quadratic (some a) (some b) (some c) (some v) = some (a*(v*v)+b*v+c) := rfl
private theorem back_none (m s i : Option ℝ) : back m s i none = none := by simp [back, Value.mul, Value.add]
private theorem back_some (s i y : ℝ) : back (some (-1)) (some s) (some i) (some y) = some ((y+(-1)*s)*i) := rfl

/-- The rows in y, where they are y²-t. -/
private theorem step {a b c s i t y : ℝ} (h₁ : s+s = b) (h₂ : a*c+s+t = s*s) (h₃ : a*i = 1) :
    a*(((y+(-1)*s)*i)*((y+(-1)*s)*i))+b*((y+(-1)*s)*i)+c = ((y*y-t)+(-1)*s)*i := by
  linear_combination ((y-s)^2*i-c)*h₃-(y-s)*i*h₁+i*h₂

/-- A recursion on y read back to v. -/
private theorem read_back {F : (ℕ → Option ℝ) → Option (ℕ → Option ℝ)} {G : (ℕ → Option ℝ) → ℕ → Option ℝ} (hF : ∀ g, F g = some (G g))
    {A B C X : Option ℝ} {a b c s i t : ℝ} (hA : A = some a) (hB : B = some b) (hC : C = some c)
    (start : ∀ g, G g 0 = X) (next : ∀ g n, (Functions.addN.apply (some n) (some 1)).bind (G g) = quadratic A B C (g n))
    (h₁ : s+s = b) (h₂ : a*c+s+t = s*s) (h₃ : a*i = 1)
    (Y : ℕ → Option ℝ) (h0 : back (some (-1)) (some s) (some i) (Y 0) = X) (hY : ∀ n, Y (n+1) = (Y n).map (fun y => y*y-t)) :
    fixedValue (some F) = some (fun n => back (some (-1)) (some s) (some i) (Y n)) := by
  subst hA hB hC
  have next : ∀ g n, G g (n+1) = quadratic (some a) (some b) (some c) (g n) := fun g n => by
    rw [← next]; simp [Function2.apply, Functions.addN]
  refine fixed_measured id F G hF ?_ _ ?_
  · intro n g g' h
    cases n with
    | zero => rw [start, start]
    | succ n => rw [next, next, h n (Nat.lt_succ_self n)]
  · intro n
    cases n with
    | zero => rw [start, h0]
    | succ n =>
      rw [next, hY]
      cases Y n with
      | none => rw [Option.map_none', back_none, quadratic_none]
      | some y => rw [Option.map_some', back_some, back_some, quadratic_some, step h₁ h₂ h₃]

private theorem parts {A C S I : Option ℝ} {a b c s i t : ℝ} {B O T : Option ℝ} (hA : A = some a) (hB : B = some b) (hC : C = some c) (hS : S = some s) (hI : I = some i)
    (hO : O = some 1) (hT : T = some t) (h₁ : add S S = B) (h₂ : add (add (mul A C) S) T = mul S S) (h₃ : mul A I = O) :
    s+s = b ∧ a*c+s+t = s*s ∧ a*i = 1 := by
  subst hA hB hC hS hI hO hT
  exact ⟨Option.some.inj h₁, Option.some.inj h₂, Option.some.inj h₃⟩

private theorem first {A X S : Option ℝ} {a s i : ℝ} (hA : A = some a) (hS : S = some s) (h : a*i = 1) :
    back (some (-1)) (some s) (some i) (add (mul A X) S) = X := by
  subst hA hS
  cases X with
  | none => simp [back, Value.add, Value.mul]
  | some x =>
    show some ((a*x+s+(-1)*s)*i) = some x
    exact congrArg some (by linear_combination x*h)

/-- Where the next y is y². -/
theorem squares {F : (ℕ → Option ℝ) → Option (ℕ → Option ℝ)} {G : (ℕ → Option ℝ) → ℕ → Option ℝ} (hF : ∀ g, F g = some (G g))
    {A B C X S I M O T : Option ℝ} {a b c s i : ℝ} (hA : A = some a) (hB : B = some b) (hC : C = some c) (hS : S = some s) (hI : I = some i)
    (hM : M = some (-1)) (hO : O = some 1) (hT : T = some 0)
    (start : ∀ g, G g 0 = X) (next : ∀ g n, (Functions.addN.apply (some n) (some 1)).bind (G g) = quadratic A B C (g n))
    (h₁ : add S S = B) (h₂ : add (add (mul A C) S) T = mul S S) (h₃ : mul A I = O) :
    fixedValue (some F) = some (fun n => back M S I (Functions.powRN.apply (add (mul A X) S) (doubled (some n)))) := by
  obtain ⟨e₁, e₂, e₃⟩ := parts hA hB hC hS hI hO hT h₁ h₂ h₃
  have h0 := first (X := X) hA hS e₃
  generalize add (mul A X) S = Y at h0 ⊢
  rw [hM, hS, hI]
  refine read_back hF hA hB hC start next e₁ e₂ e₃ (fun n => Functions.powRN.apply Y (doubled (some n))) ?_ ?_
  · show back _ _ _ (Functions.powRN.apply Y (doubled (some 0))) = X
    rw [doubled_some, ← h0]; cases Y <;> simp [Function2.apply, Functions.powRN]
  · intro n
    show Functions.powRN.apply Y (doubled (some (n+1))) = (Functions.powRN.apply Y (doubled (some n))).map _
    rw [doubled_some, doubled_some]
    cases Y with
    | none => simp [Function2.apply]
    | some y => simp only [Function2.apply, Functions.powRN, Option.bind_some, if_true, Option.map_some']; exact congrArg some (by rw [pow_succ, pow_mul]; ring)

/-- Where it is y²-2, by two numbers with the product 1 whose sum is the first. -/
theorem pair {F : (ℕ → Option ℝ) → Option (ℕ → Option ℝ)} {G : (ℕ → Option ℝ) → ℕ → Option ℝ} (hF : ∀ g, F g = some (G g))
    {A B C X S I M O T U V : Option ℝ} {a b c s i : ℝ} (hA : A = some a) (hB : B = some b) (hC : C = some c) (hS : S = some s) (hI : I = some i)
    (hM : M = some (-1)) (hO : O = some 1) (hT : T = some ((2 : ℚ) : ℝ))
    (start : ∀ g, G g 0 = X) (next : ∀ g n, (Functions.addN.apply (some n) (some 1)).bind (G g) = quadratic A B C (g n))
    (h₁ : add S S = B) (h₂ : add (add (mul A C) S) T = mul S S) (h₃ : mul A I = O)
    (hs : add U V = add (mul A X) S) (hp : mul U V = O) :
    fixedValue (some F) = some (fun n => back M S I (add (Functions.powRN.apply U (doubled (some n))) (Functions.powRN.apply V (doubled (some n))))) := by
  obtain ⟨e₁, e₂, e₃⟩ := parts hA hB hC hS hI hO hT h₁ h₂ h₃
  rw [Rat.cast_ofNat] at e₂
  have h0 := first (X := X) hA hS e₃
  rw [← hs] at h0
  subst hO
  obtain ⟨u, rfl⟩ : ∃ u, U = some u := by cases U with | none => exact absurd hp (by simp [Value.mul]) | some u => exact ⟨u, rfl⟩
  obtain ⟨v, rfl⟩ : ∃ v, V = some v := by cases V with | none => exact absurd hp (by simp [Value.mul]) | some v => exact ⟨v, rfl⟩
  have p : u*v = 1 := Option.some.inj hp
  have value : ∀ n : ℕ, add (Functions.powRN.apply (some u) (doubled (some n))) (Functions.powRN.apply (some v) (doubled (some n))) = some (u^(2^n)+v^(2^n)) := fun n => by
    rw [doubled_some]; simp [Function2.apply, Functions.powRN, Value.add]
  rw [hM, hS, hI]
  refine read_back hF hA hB hC start next e₁ e₂ e₃ (fun n => add (Functions.powRN.apply (some u) (doubled (some n))) (Functions.powRN.apply (some v) (doubled (some n)))) ?_ ?_
  · show back _ _ _ (add _ _) = X
    rw [value, ← h0, pow_zero, pow_one, pow_one]; rfl
  · intro n
    show add _ _ = (add _ _).map _
    rw [value, value, Option.map_some']
    refine congrArg some ?_
    have q : u^(2^n)*v^(2^n) = 1 := by rw [← mul_pow, p, one_pow]
    rw [pow_succ, pow_mul, pow_mul]; linear_combination -2*q

/-- By the cosine of the multiples of an angle. -/
theorem angle {F : (ℕ → Option ℝ) → Option (ℕ → Option ℝ)} {G : (ℕ → Option ℝ) → ℕ → Option ℝ} (hF : ∀ g, F g = some (G g))
    {A B C X S I M O T W : Option ℝ} {a b c s i x : ℝ} (hA : A = some a) (hB : B = some b) (hC : C = some c) (hS : S = some s) (hI : I = some i)
    (hM : M = some (-1)) (hO : O = some 1) (hT : T = some ((2 : ℚ) : ℝ)) (hX : X = some x)
    (start : ∀ g, G g 0 = X) (next : ∀ g n, (Functions.addN.apply (some n) (some 1)).bind (G g) = quadratic A B C (g n))
    (h₁ : add S S = B) (h₂ : add (add (mul A C) S) T = mul S S) (h₃ : mul A I = O)
    (hs : mul T (Functions.cosR.apply W) = add (mul A X) S) :
    fixedValue (some F) = some (fun n => back M S I (mul T (Functions.cosR.apply (mul (Functions.castQR.apply (Functions.castZQ.apply (Functions.castNZ.apply (doubled (some n))))) W)))) := by
  obtain ⟨e₁, e₂, e₃⟩ := parts hA hB hC hS hI hO hT h₁ h₂ h₃
  rw [Rat.cast_ofNat] at e₂
  have h0 := first (X := X) hA hS e₃
  rw [← hs] at h0
  rw [Rat.cast_ofNat] at hT
  obtain ⟨w, rfl⟩ : ∃ w, W = some w := by
    cases W with
    | some w => exact ⟨w, rfl⟩
    | none => subst hA hS hX hT; exact absurd hs (by simp [Function1.apply, Value.mul, Value.add])
  subst hT
  have value : ∀ n : ℕ, mul (some 2) (Functions.cosR.apply (mul (Functions.castQR.apply (Functions.castZQ.apply (Functions.castNZ.apply (doubled (some n))))) (some w))) = some (2*Real.cos (2^n*w)) := fun n => by
    rw [doubled_some]; simp [Function1.apply, Functions.castNZ, Functions.castZQ, Functions.castQR, Functions.cosR, Value.mul]
  rw [hM, hS, hI]
  refine read_back hF hA hB hC start next e₁ e₂ e₃ (fun n => mul (some 2) (Functions.cosR.apply (mul (Functions.castQR.apply (Functions.castZQ.apply (Functions.castNZ.apply (doubled (some n))))) (some w)))) ?_ ?_
  · show back _ _ _ (mul _ _) = X
    rw [value, ← h0, pow_zero, one_mul]
    exact congrArg _ (by simp [Function1.apply, Functions.cosR, Value.mul])
  · intro n
    show mul _ _ = (mul _ _).map _
    rw [value, value, Option.map_some']
    refine congrArg some ?_
    rw [pow_succ, mul_comm (2^n) 2, mul_assoc, Real.cos_two_mul]; ring

end QSym.Recursion.Squares
