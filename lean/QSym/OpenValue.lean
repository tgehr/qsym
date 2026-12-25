import QSym.KnownValue
import QSym.PieceTerm
import QSym.RadicalTerm
import QSym.GaussianConvolution
import QSym.UniformLaw

/-! Values of expressions over bound variables. Conditions are read as
booleans of comparisons, and what is masked by one is zero without it.
Numbers of the exact sorts are read as the reals that they embed into. -/
noncomputable section
namespace QSym.Known
open RealTerm (Term Cond Piece atomAt)

/-- The same for the value of a program. -/
theorem same {α : Sort*} {a b v : α} (p : b = v) (e : a = b) : a = v := e.trans p

/-! Conditions. -/

theorem le {x y : Option ℝ} {a b : ℝ} (hx : x = some a) (hy : y = some b) : Value.le x y = some (decide (a ≤ b)) := by
  subst hx hy; rfl
theorem lt {x y : Option ℝ} {a b : ℝ} (hx : x = some a) (hy : y = some b) : Value.lt x y = some (decide (a < b)) := by
  subst hx hy; rfl
theorem both_hold {p q : Option Bool} {a b : Bool} (hp : p = some a) (hq : q = some b) : Value.and p q = some (a && b) := by
  subst hp hq; cases a <;> rfl
theorem one_holds {p q : Option Bool} {a b : Bool} (hp : p = some a) (hq : q = some b) : Value.or p q = some (a || b) := by
  subst hp hq; cases a <;> rfl
/-- The second condition is read only where the first one decides nothing. -/
theorem both_lazily {p q : Option Bool} {a b : Bool} (hp : p = some a) (hq : a = true → q = some b) : Value.and p q = some (a && b) := by
  subst hp
  cases a with
  | false => rfl
  | true => rw [hq rfl]; rfl
theorem one_lazily {p q : Option Bool} {a b : Bool} (hp : p = some a) (hq : a = false → q = some b) : Value.or p q = some (a || b) := by
  subst hp
  cases a with
  | false => rw [hq rfl]; rfl
  | true => rfl
theorem fails {p : Option Bool} {a : Bool} (hp : p = some a) : Value.not p = some (!a) := by subst hp; rfl
theorem nonzero {x : Option ℝ} {a : ℝ} (hx : x = some a) : Value.nonzero x = some (!(decide (a ≤ 0) && decide (0 ≤ a))) := by
  subst hx
  by_cases h : a = 0
  · subst h; simp [Value.nonzero]
  · have e : (decide (a ≤ 0) && decide (0 ≤ a)) = false := by
      rw [← Bool.decide_and]; exact decide_eq_false fun ⟨h1, h2⟩ => h (le_antisymm h1 h2)
    rw [e]; exact congrArg some (decide_eq_true h)

/-- A condition that is known to hold or to fail. -/
theorem holds {p : Option Bool} {P : Prop} [Decidable P] (h : p = some (decide P)) (hp : P) : p = some true :=
  h.trans (congrArg some (decide_eq_true hp))
theorem refuted {p : Option Bool} {P : Prop} [Decidable P] (h : p = some (decide P)) (hp : ¬P) : p = some false :=
  h.trans (congrArg some (decide_eq_false hp))
theorem and_false {p : Option Bool} (q : Option Bool) (hp : p = some false) : Value.and p q = some false := by subst hp; rfl
theorem or_true {p : Option Bool} (q : Option Bool) (hp : p = some true) : Value.or p q = some true := by subst hp; rfl
theorem nonzero_true {x : Option ℝ} {a : ℝ} (hx : x = some a) (h : a ≠ 0) : Value.nonzero x = some true := by
  subst hx; exact congrArg some (decide_eq_true h)
theorem nonzero_false {x : Option ℝ} {a : ℝ} (hx : x = some a) (h : a = 0) : Value.nonzero x = some false := by
  subst hx; exact congrArg some (decide_eq_false (not_not.2 h))

theorem masked {p : Option Bool} {x : Option ℝ} {b : Bool} {a : ℝ} (hp : p = some b) (hx : b = true → x = some a) :
    Value.mask p x = some (if b = true then a else 0) := by
  subst hp
  cases b with
  | false => rfl
  | true => exact hx rfl

/-- One of two values. -/
theorem chosen {p : Option Bool} {x y : Option ℝ} {b : Bool} {r s : ℝ} (hp : p = some b) (hx : b = true → x = some r)
    (hy : (!b) = true → y = some s) :
    Binding.conditionalValue p x y = some ((if b = true then r else 0) + if (!b) = true then s else 0) := by
  subst hp
  cases b with
  | false => rw [hy rfl]; simp [Binding.conditionalValue]
  | true => rw [hx rfl]; simp [Binding.conditionalValue]

/-! Exact numbers. -/

/-- An exact number, as the real that it embeds into. -/
def Reads {α : Type} (c : α → ℝ) (e : Option α) (r : ℝ) : Prop := ∃ a, e = some a ∧ c a = r

theorem reads_nat {e : Option ℕ} {r : ℝ} (h : Reads Nat.cast e r) : Reads Int.cast (Functions.castNZ.apply e) r := by
  obtain ⟨a, rfl, rfl⟩ := h
  exact ⟨(a : ℤ), Tensor.apply_some _ _ trivial, Int.cast_natCast a⟩
theorem reads_int {e : Option ℤ} {r : ℝ} (h : Reads Int.cast e r) : Reads Rat.cast (Functions.castZQ.apply e) r := by
  obtain ⟨a, rfl, rfl⟩ := h
  exact ⟨(a : ℚ), Tensor.apply_some _ _ trivial, Rat.cast_intCast a⟩
theorem reads_rat {e : Option ℚ} {r : ℝ} (h : Reads Rat.cast e r) : Functions.castQR.apply e = some r := by
  obtain ⟨a, rfl, rfl⟩ := h
  exact Tensor.apply_some _ _ trivial

/-- An operation that the embedding respects. -/
theorem reads₂ {α : Type} {c : α → ℝ} (f : Function2 α α α) (op : ℝ → ℝ → ℝ) (hd : ∀ a b, f.domain a b)
    (hc : ∀ a b, c (f.value a b) = op (c a) (c b)) {x y : Option α} {r s : ℝ} (hx : Reads c x r) (hy : Reads c y s) :
    Reads c (f.apply x y) (op r s) := by
  obtain ⟨a, rfl, rfl⟩ := hx
  obtain ⟨b, rfl, rfl⟩ := hy
  exact ⟨f.value a b, apply₂ f rfl rfl (hd a b), hc a b⟩

theorem reads_addN {x y : Option ℕ} {r s : ℝ} (hx : Reads Nat.cast x r) (hy : Reads Nat.cast y s) :
    Reads Nat.cast (Functions.addN.apply x y) (r + s) := reads₂ _ _ (fun _ _ => trivial) Nat.cast_add hx hy
theorem reads_mulN {x y : Option ℕ} {r s : ℝ} (hx : Reads Nat.cast x r) (hy : Reads Nat.cast y s) :
    Reads Nat.cast (Functions.mulN.apply x y) (r * s) := reads₂ _ _ (fun _ _ => trivial) Nat.cast_mul hx hy
theorem reads_addZ {x y : Option ℤ} {r s : ℝ} (hx : Reads Int.cast x r) (hy : Reads Int.cast y s) :
    Reads Int.cast (Functions.addZ.apply x y) (r + s) := reads₂ _ _ (fun _ _ => trivial) Int.cast_add hx hy
theorem reads_mulZ {x y : Option ℤ} {r s : ℝ} (hx : Reads Int.cast x r) (hy : Reads Int.cast y s) :
    Reads Int.cast (Functions.mulZ.apply x y) (r * s) := reads₂ _ _ (fun _ _ => trivial) Int.cast_mul hx hy
theorem reads_addQ {x y : Option ℚ} {r s : ℝ} (hx : Reads Rat.cast x r) (hy : Reads Rat.cast y s) :
    Reads Rat.cast (Functions.addQ.apply x y) (r + s) := reads₂ _ _ (fun _ _ => trivial) Rat.cast_add hx hy
theorem reads_mulQ {x y : Option ℚ} {r s : ℝ} (hx : Reads Rat.cast x r) (hy : Reads Rat.cast y s) :
    Reads Rat.cast (Functions.mulQ.apply x y) (r * s) := reads₂ _ _ (fun _ _ => trivial) Rat.cast_mul hx hy

theorem reads_subN {x y : Option ℕ} {r s : ℝ} (hx : Reads Nat.cast x r) (hy : Reads Nat.cast y s) (h : s ≤ r) :
    Reads Nat.cast (Functions.subN.apply x y) (r - s) := by
  obtain ⟨a, rfl, rfl⟩ := hx
  obtain ⟨b, rfl, rfl⟩ := hy
  have h : b ≤ a := Nat.cast_le.1 h
  exact ⟨a - b, apply₂ _ rfl rfl h, Nat.cast_sub h⟩

/-- An exact number that is known by the real that it embeds into. -/
theorem exactly {α : Type} {c : α → ℝ} (inj : Function.Injective c) {e : Option α} {v : α} {r s : ℝ} (h : Reads c e r)
    (hv : c v = s) (hr : r = s) : e = some v := by
  obtain ⟨a, rfl, rfl⟩ := h
  exact congrArg some (inj (hr.trans hv.symm))

theorem nonzeroN {x : Option ℕ} {r : ℝ} (hx : Reads Nat.cast x r) (h : r ≠ 0) : Functions.nonzeroN.apply x = some true := by
  obtain ⟨a, rfl, rfl⟩ := hx
  exact (apply _ rfl trivial).trans (congrArg some (decide_eq_true (Nat.cast_ne_zero.1 h)))
theorem nonzeroZ {x : Option ℤ} {r : ℝ} (hx : Reads Int.cast x r) (h : r ≠ 0) : Functions.nonzeroZ.apply x = some true := by
  obtain ⟨a, rfl, rfl⟩ := hx
  exact (apply _ rfl trivial).trans (congrArg some (decide_eq_true (Int.cast_ne_zero.1 h)))
theorem nonzeroQ {x : Option ℚ} {r : ℝ} (hx : Reads Rat.cast x r) (h : r ≠ 0) : Functions.nonzeroQ.apply x = some true := by
  obtain ⟨a, rfl, rfl⟩ := hx
  exact (apply _ rfl trivial).trans (congrArg some (decide_eq_true (Rat.cast_ne_zero.1 h)))
theorem zeroN {x : Option ℕ} {r : ℝ} (hx : Reads Nat.cast x r) (h : r = 0) : Functions.nonzeroN.apply x = some false := by
  obtain ⟨a, rfl, rfl⟩ := hx
  exact (apply _ rfl trivial).trans (congrArg some (decide_eq_false (not_not.2 (Nat.cast_eq_zero.1 h))))
theorem zeroZ {x : Option ℤ} {r : ℝ} (hx : Reads Int.cast x r) (h : r = 0) : Functions.nonzeroZ.apply x = some false := by
  obtain ⟨a, rfl, rfl⟩ := hx
  exact (apply _ rfl trivial).trans (congrArg some (decide_eq_false (not_not.2 (Int.cast_eq_zero.1 h))))
theorem zeroQ {x : Option ℚ} {r : ℝ} (hx : Reads Rat.cast x r) (h : r = 0) : Functions.nonzeroQ.apply x = some false := by
  obtain ⟨a, rfl, rfl⟩ := hx
  exact (apply _ rfl trivial).trans (congrArg some (decide_eq_false (not_not.2 (Rat.cast_eq_zero.1 h))))

/-- Whether an exact number is zero, as two comparisons. -/
theorem apartN {x : Option ℕ} {r : ℝ} (hx : Reads Nat.cast x r) : Functions.nonzeroN.apply x = some (!(decide (r ≤ 0) && decide (0 ≤ r))) := by
  rw [← nonzero (rfl : some r = some r)]
  by_cases h : r = 0
  · exact (zeroN hx h).trans (nonzero_false rfl h).symm
  · exact (nonzeroN hx h).trans (nonzero_true rfl h).symm
theorem apartZ {x : Option ℤ} {r : ℝ} (hx : Reads Int.cast x r) : Functions.nonzeroZ.apply x = some (!(decide (r ≤ 0) && decide (0 ≤ r))) := by
  rw [← nonzero (rfl : some r = some r)]
  by_cases h : r = 0
  · exact (zeroZ hx h).trans (nonzero_false rfl h).symm
  · exact (nonzeroZ hx h).trans (nonzero_true rfl h).symm
theorem apartQ {x : Option ℚ} {r : ℝ} (hx : Reads Rat.cast x r) : Functions.nonzeroQ.apply x = some (!(decide (r ≤ 0) && decide (0 ≤ r))) := by
  rw [← nonzero (rfl : some r = some r)]
  by_cases h : r = 0
  · exact (zeroQ hx h).trans (nonzero_false rfl h).symm
  · exact (nonzeroQ hx h).trans (nonzero_true rfl h).symm

/-- A closed exact number. -/
theorem reads_value {α : Type} {c : α → ℝ} {e : Option α} {a : α} {r : ℝ} (h : e = some a) (hr : c a = r) : Reads c e r := ⟨a, h, hr⟩

theorem reads_masked {α : Type} [Zero α] {c : α → ℝ} (h0 : c 0 = 0) {p : Option Bool} {x : Option α} {b : Bool} {r : ℝ}
    (hp : p = some b) (hx : b = true → Reads c x r) : Reads c (Value.mask p x) (if b = true then r else 0) := by
  subst hp
  cases b with
  | false => exact ⟨0, rfl, h0⟩
  | true => exact hx rfl

theorem reads_on {α : Type} [Zero α] {c : α → ℝ} {p : Option Bool} {x : Option α} {r : ℝ} (hp : p = some true) (hx : Reads c x r) :
    Reads c (Value.mask p x) r := by subst hp; exact hx

theorem leN {x y : Option ℕ} {r s : ℝ} (hx : Reads Nat.cast x r) (hy : Reads Nat.cast y s) :
    Functions.leN.apply x y = some (decide (r ≤ s)) := by
  obtain ⟨a, rfl, rfl⟩ := hx
  obtain ⟨b, rfl, rfl⟩ := hy
  exact (apply₂ _ rfl rfl trivial).trans (congrArg some (decide_eq_decide.2 Nat.cast_le.symm))
theorem ltN {x y : Option ℕ} {r s : ℝ} (hx : Reads Nat.cast x r) (hy : Reads Nat.cast y s) :
    Functions.ltN.apply x y = some (decide (r < s)) := by
  obtain ⟨a, rfl, rfl⟩ := hx
  obtain ⟨b, rfl, rfl⟩ := hy
  exact (apply₂ _ rfl rfl trivial).trans (congrArg some (decide_eq_decide.2 Nat.cast_lt.symm))
theorem leZ {x y : Option ℤ} {r s : ℝ} (hx : Reads Int.cast x r) (hy : Reads Int.cast y s) :
    Functions.leZ.apply x y = some (decide (r ≤ s)) := by
  obtain ⟨a, rfl, rfl⟩ := hx
  obtain ⟨b, rfl, rfl⟩ := hy
  exact (apply₂ _ rfl rfl trivial).trans (congrArg some (decide_eq_decide.2 Int.cast_le.symm))
theorem ltZ {x y : Option ℤ} {r s : ℝ} (hx : Reads Int.cast x r) (hy : Reads Int.cast y s) :
    Functions.ltZ.apply x y = some (decide (r < s)) := by
  obtain ⟨a, rfl, rfl⟩ := hx
  obtain ⟨b, rfl, rfl⟩ := hy
  exact (apply₂ _ rfl rfl trivial).trans (congrArg some (decide_eq_decide.2 Int.cast_lt.symm))
theorem leQ {x y : Option ℚ} {r s : ℝ} (hx : Reads Rat.cast x r) (hy : Reads Rat.cast y s) :
    Functions.leQ.apply x y = some (decide (r ≤ s)) := by
  obtain ⟨a, rfl, rfl⟩ := hx
  obtain ⟨b, rfl, rfl⟩ := hy
  exact (apply₂ _ rfl rfl trivial).trans (congrArg some (decide_eq_decide.2 Rat.cast_le.symm))
theorem ltQ {x y : Option ℚ} {r s : ℝ} (hx : Reads Rat.cast x r) (hy : Reads Rat.cast y s) :
    Functions.ltQ.apply x y = some (decide (r < s)) := by
  obtain ⟨a, rfl, rfl⟩ := hx
  obtain ⟨b, rfl, rfl⟩ := hy
  exact (apply₂ _ rfl rfl trivial).trans (congrArg some (decide_eq_decide.2 Rat.cast_lt.symm))

/-! The parts of a tuple or a row, and programs from their parts. -/

section
variable {α β γ : Type}
theorem first {x : Option (α × β)} {a : α} {b : β} (h : x = some (a, b)) : x.map Prod.fst = some a := by subst h; rfl
theorem rest {x : Option (α × β)} {a : α} {b : β} (h : x = some (a, b)) : x.map Prod.snd = some b := by subst h; rfl
theorem entry {n k : ℕ} {x : Option (Fin n → α)} {xs : Fin n → α} {i : Option ℕ} {v : α} (hx : x = some xs) (hi : i = some k)
    (hk : k < n) (hv : xs ⟨k, hk⟩ = v) : Tensor.getValue x i = some v := by
  subst hx hi; simp [Tensor.getValue, hk, hv]

/-- A function of the environment at a known argument. -/
theorem called {f : Option (α → Option β)} {g : α → Option β} {x : Option α} {a : α} (hf : f = some g) (hx : x = some a) :
    (f.bind fun g => x.bind g) = g a := by subst hf hx; rfl

theorem chosen_true {p : Option Bool} {x z : Option α} (y : Option α) (hp : p = some true) (hx : x = z) :
    Binding.conditionalValue p x y = z := by subst hp hx; rfl
theorem chosen_false {p : Option Bool} {y z : Option α} (x : Option α) (hp : p = some false) (hy : y = z) :
    Binding.conditionalValue p x y = z := by subst hp hy; rfl

theorem bindReal {d e : Option (Distribution.D ℝ)} {k l : ℝ → Option (Distribution.D ℝ)} (hd : d = e) (hk : ∀ x, k x = l x) :
    Distribution.GraphFibre.realBindValue d (some k) = Distribution.GraphFibre.realBindValue e (some l) := by
  subst hd; rw [funext hk]
theorem bindLaw {d e : Option (Distribution.D α)} {k l : α → Option (Distribution.D β)} (hd : d = e) (hk : ∀ x, k x = l x) :
    Distribution.bindValue d (some k) = Distribution.bindValue e (some l) := by
  subst hd; rw [funext hk]

/-- A weight that is a density everywhere. -/
theorem density {w : ℝ → Option ℝ} {p : ℝ → ℝ} (h : ∀ x, w x = some (p x)) :
    Distribution.weightValue (some w) Distribution.lebesgueValue = Distribution.Convolution.law p := Distribution.Convolution.weight_law h
end

/-! Other forms of a value. -/

/-- The same function of an atom, piece by piece. -/
theorem pieces {x : Option ℝ} (xs : List ℝ) (k : ℕ) (cs : List ℚ) (f g : Piece) (hx : x = some (f.denote xs))
    (h : f.same k cs g = true) : x = some (g.denote xs) := hx.trans (congrArg some (Piece.equal xs k cs f g h))

/-- The same value where products of roots and exponentials are reduced. -/
theorem radical {x : Option ℝ} (xs ys : List ℝ) (ts : List Term) (rs : List RealTerm.Relation) (hw : xs = ts.map (Term.denote ys))
    (hr : RealTerm.Relations rs ys) (s t : Term) (hx : x = some (s.denote xs)) (h : s.sameWritten ts rs ys.length t = true) :
    x = some (t.denote xs) := hx.trans (congrArg some (RealTerm.equal_radical xs ys ts rs hw hr s t h))

#qsym_check_axioms masked
#qsym_check_axioms chosen
#qsym_check_axioms pieces
#qsym_check_axioms radical
end QSym.Known

namespace QSym.Distribution.Uniform
open RealTerm (Term Cond Piece atomAt)

/-- The density of the uniform law between `a` and `b`, as data. -/
def data (k : ℕ) (a b : Term) : Piece := .mask (.and (.le a (.atom k)) (.le (.atom k) b)) (.term (.inv (.sub b a)))

theorem data_eq (xs : List ℝ) (k : ℕ) (a b : Term) : (data k a b).denote xs = pdf (a.denote xs) (b.denote xs) (atomAt xs k) := by
  simp only [data, Piece.denote, Cond.holds, pdf, Set.indicator, Set.mem_Icc, Bool.and_eq_true, decide_eq_true_eq, Term.denote]

/-- A weight that is this density. -/
theorem weighted {x : Option ℝ} (xs : List ℝ) (k : ℕ) (cs : List ℚ) (f : Piece) (a b : Term) (hx : x = some (f.denote xs))
    (h : f.same k cs (data k a b) = true) : x = some (pdf (a.denote xs) (b.denote xs) (atomAt xs k)) :=
  hx.trans (congrArg some ((Piece.equal xs k cs f _ h).trans (data_eq xs k a b)))

#qsym_check_axioms weighted
end QSym.Distribution.Uniform

/-- A weight that is the density of a normal law, with the factor and the
exponent in any form. -/
theorem QSym.Distribution.Gaussian.weighted {x : Option ℝ} {k e m v y : ℝ} (hx : x = some (k * Real.exp e))
    (hk : k = (Real.sqrt (2 * Real.pi * v))⁻¹) (he : e = -(2 * v)⁻¹ * (y - m) ^ 2) : x = some (Distribution.Gaussian.pdf m v y) := by
  rw [hx, hk, he]; rfl
#qsym_check_axioms QSym.Distribution.Gaussian.weighted
