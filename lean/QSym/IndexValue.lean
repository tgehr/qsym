import QSym.OpenValue
import QSym.RisingSeries

/-! Values of terms over a natural index `i`: powers with an exponent that is
affine in it, gamma functions at it and behind it, binomials, and the products
from zero up to it that spell out factorials and rising factorials. -/
noncomputable section
namespace QSym.Known
open Distribution (naturalProduct)

theorem power_number {x : Option ℝ} {n : Option ℕ} {q r : ℝ} (a : ℕ) (hx : x = some q) (hn : Reads Nat.cast n r) (h : r = (a : ℝ)) :
    Functions.powRN.apply x n = some (q ^ a) := by
  obtain ⟨m, rfl, rfl⟩ := hn
  exact (apply₂ _ hx rfl trivial).trans (by rw [Nat.cast_injective h]; rfl)

theorem power_index {x : Option ℝ} {n : Option ℕ} {q r : ℝ} (i : ℕ) (hx : x = some q) (hn : Reads Nat.cast n r) (h : r = (i : ℝ)) :
    Functions.powRN.apply x n = some (q ^ i) := power_number i hx hn h

theorem power_affine {x : Option ℝ} {n : Option ℕ} {q r : ℝ} (a s i : ℕ) (hx : x = some q) (hn : Reads Nat.cast n r)
    (h : r = (a : ℝ) + (s : ℝ) * (i : ℝ)) : Functions.powRN.apply x n = some (q ^ a * (q ^ i) ^ s) := by
  rw [power_number (a + s * i) hx hn (by rw [h]; push_cast; ring), pow_add, mul_comm s i, pow_mul]

/-! The same for numbers of exact sorts. -/

theorem exact_number {α : Type} [Semiring α] {c : α →+* ℝ} (f : Function2 α ℕ α) (hf : ∀ x n, f.apply (some x) (some n) = some (x ^ n))
    {x : Option α} {n : Option ℕ} {q r : ℝ} (a : ℕ) (hx : Reads c x q) (hn : Reads Nat.cast n r) (h : r = (a : ℝ)) :
    Reads c (f.apply x n) (q ^ a) := by
  obtain ⟨y, rfl, rfl⟩ := hx
  obtain ⟨m, rfl, rfl⟩ := hn
  exact ⟨y ^ m, hf y m, by rw [map_pow, Nat.cast_injective h]⟩

theorem exact_affine {α : Type} [Semiring α] {c : α →+* ℝ} (f : Function2 α ℕ α) (hf : ∀ x n, f.apply (some x) (some n) = some (x ^ n))
    {x : Option α} {n : Option ℕ} {q r : ℝ} (a s i : ℕ) (hx : Reads c x q) (hn : Reads Nat.cast n r) (h : r = (a : ℝ) + (s : ℝ) * (i : ℝ)) :
    Reads c (f.apply x n) (q ^ a * (q ^ i) ^ s) := by
  have p := exact_number f hf (a + s * i) hx hn (by rw [h]; push_cast; ring)
  rwa [pow_add, mul_comm s i, pow_mul] at p

private theorem total {α : Type} (f : Function2 α ℕ α) (hd : ∀ x n, f.domain x n) (x : α) (n : ℕ) :
    f.apply (some x) (some n) = some (f.value x n) := apply₂ f rfl rfl (hd x n)

section
variable {n : Option ℕ} {q r : ℝ}
theorem reads_powNN_number {x : Option ℕ} (a : ℕ) (hx : Reads Nat.cast x q) (hn : Reads Nat.cast n r) (h : r = (a : ℝ)) :
    Reads Nat.cast (Functions.powNN.apply x n) (q ^ a) :=
  exact_number (c := Nat.castRingHom ℝ) _ (total Functions.powNN fun _ _ => trivial) a hx hn h
theorem reads_powZN_number {x : Option ℤ} (a : ℕ) (hx : Reads Int.cast x q) (hn : Reads Nat.cast n r) (h : r = (a : ℝ)) :
    Reads Int.cast (Functions.powZN.apply x n) (q ^ a) :=
  exact_number (c := Int.castRingHom ℝ) _ (total Functions.powZN fun _ _ => trivial) a hx hn h
theorem reads_powQN_number {x : Option ℚ} (a : ℕ) (hx : Reads Rat.cast x q) (hn : Reads Nat.cast n r) (h : r = (a : ℝ)) :
    Reads Rat.cast (Functions.powQN.apply x n) (q ^ a) :=
  exact_number (c := Rat.castHom ℝ) _ (total Functions.powQN fun _ _ => trivial) a hx hn h
theorem reads_powNN_index {x : Option ℕ} (i : ℕ) (hx : Reads Nat.cast x q) (hn : Reads Nat.cast n r) (h : r = (i : ℝ)) :
    Reads Nat.cast (Functions.powNN.apply x n) (q ^ i) := reads_powNN_number i hx hn h
theorem reads_powZN_index {x : Option ℤ} (i : ℕ) (hx : Reads Int.cast x q) (hn : Reads Nat.cast n r) (h : r = (i : ℝ)) :
    Reads Int.cast (Functions.powZN.apply x n) (q ^ i) := reads_powZN_number i hx hn h
theorem reads_powQN_index {x : Option ℚ} (i : ℕ) (hx : Reads Rat.cast x q) (hn : Reads Nat.cast n r) (h : r = (i : ℝ)) :
    Reads Rat.cast (Functions.powQN.apply x n) (q ^ i) := reads_powQN_number i hx hn h
theorem reads_powNN_affine {x : Option ℕ} (a s i : ℕ) (hx : Reads Nat.cast x q) (hn : Reads Nat.cast n r) (h : r = (a : ℝ) + (s : ℝ) * (i : ℝ)) :
    Reads Nat.cast (Functions.powNN.apply x n) (q ^ a * (q ^ i) ^ s) :=
  exact_affine (c := Nat.castRingHom ℝ) _ (total Functions.powNN fun _ _ => trivial) a s i hx hn h
theorem reads_powZN_affine {x : Option ℤ} (a s i : ℕ) (hx : Reads Int.cast x q) (hn : Reads Nat.cast n r) (h : r = (a : ℝ) + (s : ℝ) * (i : ℝ)) :
    Reads Int.cast (Functions.powZN.apply x n) (q ^ a * (q ^ i) ^ s) :=
  exact_affine (c := Int.castRingHom ℝ) _ (total Functions.powZN fun _ _ => trivial) a s i hx hn h
theorem reads_powQN_affine {x : Option ℚ} (a s i : ℕ) (hx : Reads Rat.cast x q) (hn : Reads Nat.cast n r) (h : r = (a : ℝ) + (s : ℝ) * (i : ℝ)) :
    Reads Rat.cast (Functions.powQN.apply x n) (q ^ a * (q ^ i) ^ s) :=
  exact_affine (c := Rat.castHom ℝ) _ (total Functions.powQN fun _ _ => trivial) a s i hx hn h
end

/-- A power with a number as its exponent. -/
theorem exact_pow {α : Type} [Semiring α] {c : α →+* ℝ} {x : Option α} {q : ℝ} (n : ℕ) (hx : Reads c x q) : Reads c (x.map fun v => v ^ n) (q ^ n) := by
  obtain ⟨y, rfl, rfl⟩ := hx
  exact ⟨y ^ n, rfl, map_pow c y n⟩

theorem reads_powN {x : Option ℕ} {q : ℝ} (n : ℕ) (hx : Reads Nat.cast x q) : Reads Nat.cast (x.map fun v => v ^ n) (q ^ n) := exact_pow (c := Nat.castRingHom ℝ) n hx
theorem reads_powZ {x : Option ℤ} {q : ℝ} (n : ℕ) (hx : Reads Int.cast x q) : Reads Int.cast (x.map fun v => v ^ n) (q ^ n) := exact_pow (c := Int.castRingHom ℝ) n hx
theorem reads_powQ {x : Option ℚ} {q : ℝ} (n : ℕ) (hx : Reads Rat.cast x q) : Reads Rat.cast (x.map fun v => v ^ n) (q ^ n) := exact_pow (c := Rat.castHom ℝ) n hx

theorem reads_invQ {x : Option ℚ} {r : ℝ} (hx : Reads Rat.cast x r) (h : r ≠ 0) : Reads Rat.cast (Functions.invQ.apply x) r⁻¹ := by
  obtain ⟨a, rfl, rfl⟩ := hx
  exact ⟨a⁻¹, apply _ rfl (Rat.cast_ne_zero.1 h), Rat.cast_inv a⟩

/-- Powers of the index with different rates. -/
theorem rate (q : ℝ) (i : ℕ) : q ^ i = q ^ i := rfl
theorem rate_power {q z : ℝ} {i : ℕ} (s : ℕ) (h : q ^ i = z) : (q ^ s) ^ i = z ^ s := by rw [← h, pow_right_comm]
theorem rate_product {q r y z : ℝ} {i : ℕ} (h : q ^ i = y) (h' : r ^ i = z) : (q * r) ^ i = y * z := by rw [mul_pow, h, h']

theorem gamma_index {x : Option ℝ} {r : ℝ} (i : ℕ) (hx : x = some r) (h : r = (i : ℝ) + 1) :
    Functions.gammaR.apply x = some ((i.factorial : ℕ) : ℝ) := by
  subst h
  exact (apply Functions.gammaR hx (Distribution.factorial_domain i)).trans (congrArg some (Real.Gamma_nat_eq_factorial i))

theorem gamma_behind {x : Option ℝ} {r : ℝ} (i k c : ℕ) (hx : x = some r) (hc : k.factorial = c) (h : r = (i : ℝ) + ((k : ℝ) + 1)) :
    Functions.gammaR.apply x = some ((((i+k).choose k : ℕ) : ℝ) * ((i.factorial : ℕ) : ℝ) * (c : ℝ)) := by
  subst hc
  rw [gamma_index (i+k) hx (by rw [h]; push_cast; ring)]
  congr 1
  rw [← Nat.add_choose_mul_factorial_mul_factorial i k]
  push_cast
  rfl

theorem choose_index {x y : Option ℕ} {r s : ℝ} (i k : ℕ) (hx : Reads Nat.cast x r) (hy : Reads Nat.cast y s) (h : r = (i : ℝ) + (k : ℝ))
    (h' : s = (k : ℝ) ∨ s = (i : ℝ)) : Reads Nat.cast (Binding.chooseValue x y) (((i+k).choose k : ℕ) : ℝ) := by
  obtain ⟨n, rfl, rfl⟩ := hx
  obtain ⟨m, rfl, rfl⟩ := hy
  obtain rfl : n = i + k := by exact_mod_cast h
  refine ⟨(i+k).choose m, rfl, congrArg Nat.cast ?_⟩
  rcases h' with h' | h'
  · rw [Nat.cast_injective h']
  · rw [Nat.cast_injective h', Nat.choose_symm_add]

/-- The same for numbers as they are written. -/
theorem choose_value {x y : Option ℕ} {r s : ℝ} (n k : ℕ) (hx : Reads Nat.cast x r) (hy : Reads Nat.cast y s) (h : r = (n : ℝ)) (h' : s = (k : ℝ)) :
    Reads Nat.cast (Binding.chooseValue x y) ((n.choose k : ℕ) : ℝ) := by
  obtain ⟨n, rfl, rfl⟩ := hx
  obtain ⟨k, rfl, rfl⟩ := hy
  exact ⟨n.choose k, rfl, by rw [Nat.cast_injective h, Nat.cast_injective h']⟩

theorem factorial_product {g : ℕ → Option ℕ} (hg : ∀ j, Reads Nat.cast (g j) ((j : ℝ) + 1)) :
    naturalProduct g = some fun n => some n.factorial := by
  have e : g = fun j => Functions.addN.apply (some j) (some 1) := funext fun j => by
    obtain ⟨a, h1, h2⟩ := hg j
    rw [h1, show a = j + 1 by exact_mod_cast h2]
    exact (apply₂ Functions.addN rfl rfl trivial).symm
  rw [e, Distribution.factorial_product_rev]

/-- The product as it is spelled out, with the value `e` when it is empty. -/
theorem rising_product {g : ℕ → Option ℝ} {e : Option ℝ} (r : ℝ) (he : e = some 1) (hg : ∀ j : ℕ, g j = some ((r + (j : ℝ)) * ((j : ℝ) + 1)⁻¹)) :
    Recursion.fixedValue (some fun (f : ℕ → Option ℝ) => some fun k =>
      Binding.conditionalValue (Functions.nonzeroN.apply (some k))
        (Value.mul ((Functions.subN.apply (some k) (some 1)).bind f) ((Functions.subN.apply (some k) (some 1)).bind g)) e) =
      some fun n => some (Distribution.Rising.coeff r n) := by
  subst he
  exact Distribution.Rising.product r fun j => by rw [hg, div_eq_mul_inv]

/-- For a natural number `r` the coefficients are binomials. -/
theorem rising_column {g : ℕ → Option ℝ} {e : Option ℝ} (r : ℝ) (k : ℕ) (hr : r = (k : ℝ) + 1) (he : e = some 1)
    (hg : ∀ j : ℕ, g j = some ((r + (j : ℝ)) * ((j : ℝ) + 1)⁻¹)) :
    Recursion.fixedValue (some fun (f : ℕ → Option ℝ) => some fun k =>
      Binding.conditionalValue (Functions.nonzeroN.apply (some k))
        (Value.mul ((Functions.subN.apply (some k) (some 1)).bind f) ((Functions.subN.apply (some k) (some 1)).bind g)) e) =
      some fun n => some ((((n+k).choose k : ℕ)) : ℝ) := by
  rw [rising_product r he hg]
  refine congrArg some (funext fun n => congrArg some ?_)
  rw [← Distribution.rising_choose, Distribution.Rising.coeff, hr]
  push_cast
  rfl

theorem reads_shown {α : Type} {c : α → ℝ} {e : Option α} (xs : List ℝ) (s t : RealTerm.Term) (h : Reads c e (s.denote xs))
    (same : s.same t = true) : Reads c e (t.denote xs) := RealTerm.equal xs s t same ▸ h

/-- An atom that is not zero cancels its inverse. -/
theorem cancelled {x : Option ℝ} (xs : List ℝ) (s t : RealTerm.Term) (k : ℕ) (h : x = some (s.denote xs)) (hk : RealTerm.atomAt xs k ≠ 0)
    (e : s.same (.mul t (.mul (.atom k) (.inv (.atom k)))) = true) : x = some (t.denote xs) := by
  rw [h, RealTerm.equal xs _ _ e]
  simp only [RealTerm.Term.denote, mul_inv_cancel₀ hk, mul_one]

/-- The product of the k+1 numbers after i. -/
def after (i : ℕ) : ℕ → ℝ
  | 0 => (i : ℝ) + 1
  | k+1 => after i k * ((i : ℝ) + ((k+2 : ℕ) : ℝ))

private theorem after_choose (i k : ℕ) : after i k = ((k+1).factorial : ℝ) * ((i+(k+1)).choose (k+1) : ℝ) := by
  induction k with
  | zero => simp [after]
  | succ k ih =>
    have h : ((i+(k+1)+1 : ℕ) : ℝ) * ((i+(k+1)).choose (k+1) : ℝ) = ((i+(k+1)+1).choose (k+1+1) : ℝ) * ((k+1+1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.succ_mul_choose_eq (i+(k+1)) (k+1)
    rw [after, ih, show i+(k+1+1) = i+(k+1)+1 from rfl, Nat.factorial_succ (k+1)]
    push_cast at h ⊢
    linear_combination ((k+1).factorial : ℝ) * h

/-- That product is a binomial coefficient times a factorial. -/
theorem column {x : Option ℝ} (k i : ℕ) {a p z : ℝ} (h : x = some (a * (after i k * z))) (hp : a * ((k+1).factorial : ℝ) = p) :
    x = some (p * (((i+(k+1)).choose (k+1) : ℝ) * z)) := by
  rw [h, after_choose, ← hp]
  exact congrArg some (by ring)

theorem summed {α : Type} {k l : ℕ → Option (Distribution.D α)} (h : ∀ i, k i = l i) :
    Distribution.sumNatValue (some k) = Distribution.sumNatValue (some l) := congrArg _ (congrArg some (funext h))

/-- A sum over the natural numbers, term by term. -/
theorem series {α : Type} {k : ℕ → Option (Distribution.D α)} {e : ℕ → Distribution.D α} (h : ∀ i, k i = some (e i)) :
    Distribution.sumNatValue (some k) = Distribution.seriesD e := congrArg _ (congrArg some (funext h))

#qsym_check_axioms power_affine
#qsym_check_axioms rate_product
#qsym_check_axioms gamma_behind
#qsym_check_axioms choose_index
#qsym_check_axioms factorial_product
#qsym_check_axioms rising_product
#qsym_check_axioms column
#qsym_check_axioms rising_column
#qsym_check_axioms cancelled
#qsym_check_axioms series
end QSym.Known
