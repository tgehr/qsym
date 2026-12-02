import QSym.Indicator
import QSym.Summation

/-! Recursions with values in ℕ or ℤ through their casts to ℝ. Where every
row of the recursion is a sum, a product or a mask of rows, a call, or a leaf
that does not read the recursion, its casts to ℝ follow the recursion with the
same rows in ℝ: sums and products commute with the cast. That recursion may be
solved in ℝ, and the value of the recursion is the floor of its value, as the
cast of a whole number is. -/
namespace QSym.NaturalLift
open QSym

variable {ι : Type}

section Natural
variable {k : ι → Option ℕ} {k' : ι → Option ℝ} {x : ι}

theorem call {u u' : ι → Option ι} (hk : k' = fun y => (k y).map (Nat.cast : ℕ → ℝ)) (hu : u x = u' x) :
    ((Recursion.Program.call (β := ℕ) (.constant u)).eval k x).map (Nat.cast : ℕ → ℝ) =
      (Recursion.Program.call (β := ℝ) (.constant u')).eval k' x := by
  subst hk
  simp only [Recursion.Program.eval, hu]
  cases u' x <;> rfl

theorem leaf {c : ι → Option ℕ} {c' : ι → Option ℝ}
    (h : c' x = Functions.castQR.apply (Functions.castZQ.apply (Functions.castNZ.apply (c x)))) :
    ((Recursion.Program.constant (β := ℕ) c).eval k x).map (Nat.cast : ℕ → ℝ) =
      (Recursion.Program.constant (β := ℝ) c').eval k' x := by
  simp only [Recursion.Program.eval, h, Summation.castNat]

/-- A mask that does not read the recursion: the cast of its value, under
the same test. -/
theorem leaf_mask {c : ι → Option ℕ} {c' : ι → Option ℝ} {t t' : Option Bool} {v : Option ℕ} {v' : Option ℝ}
    (hc : c x = Value.mask t v) (hc' : c' x = Value.mask t' v') (ht : t = t')
    (hv : v' = Functions.castQR.apply (Functions.castZQ.apply (Functions.castNZ.apply v))) :
    ((Recursion.Program.constant (β := ℕ) c).eval k x).map (Nat.cast : ℕ → ℝ) =
      (Recursion.Program.constant (β := ℝ) c').eval k' x := by
  simp only [Recursion.Program.eval, hc, hc', ← ht, hv, Summation.castNat]
  cases t with
  | none => rfl
  | some b => cases b <;> simp [Value.mask]

theorem zero :
    ((Recursion.Program.constant (β := ℕ) (fun (_ : ι) => some (0 : ℕ))).eval k x).map (Nat.cast : ℕ → ℝ) =
      (Recursion.Program.constant (β := ℝ) (fun (_ : ι) => some (0 : ℝ))).eval k' x := by
  simp [Recursion.Program.eval]

theorem test {p p' : ι → Option Bool} (h : p x = p' x) :
    (Recursion.Program.constant (β := ℕ) p).eval k x = (Recursion.Program.constant (β := ℝ) p').eval k' x := h

theorem add {A B : Recursion.Program ι ℕ ℕ} {A' B' : Recursion.Program ι ℝ ℝ} {hl hr hl' hr'}
    (ha : (A.eval k x).map (Nat.cast : ℕ → ℝ) = A'.eval k' x) (hb : (B.eval k x).map (Nat.cast : ℕ → ℝ) = B'.eval k' x) :
    ((Recursion.Program.binary Functions.addN.apply hl hr A B).eval k x).map (Nat.cast : ℕ → ℝ) =
      (Recursion.Program.binary Value.add hl' hr' A' B').eval k' x := by
  simp only [Recursion.Program.eval, ← ha, ← hb]
  cases A.eval k x <;> cases B.eval k x <;> simp [Function2.apply, Functions.addN, Value.add]

theorem mul {A B : Recursion.Program ι ℕ ℕ} {A' B' : Recursion.Program ι ℝ ℝ} {hl hr hl' hr'}
    (ha : (A.eval k x).map (Nat.cast : ℕ → ℝ) = A'.eval k' x) (hb : (B.eval k x).map (Nat.cast : ℕ → ℝ) = B'.eval k' x) :
    ((Recursion.Program.binary Functions.mulN.apply hl hr A B).eval k x).map (Nat.cast : ℕ → ℝ) =
      (Recursion.Program.binary Value.mul hl' hr' A' B').eval k' x := by
  simp only [Recursion.Program.eval, ← ha, ← hb]
  cases A.eval k x <;> cases B.eval k x <;> simp [Function2.apply, Functions.mulN, Value.mul]

theorem branch {P : Recursion.Program ι ℕ Bool} {P' : Recursion.Program ι ℝ Bool}
    {A B : Recursion.Program ι ℕ ℕ} {A' B' : Recursion.Program ι ℝ ℝ}
    (hp : P.eval k x = P'.eval k' x) (ha : (A.eval k x).map (Nat.cast : ℕ → ℝ) = A'.eval k' x)
    (hb : (B.eval k x).map (Nat.cast : ℕ → ℝ) = B'.eval k' x) :
    ((Recursion.Program.branch P A B).eval k x).map (Nat.cast : ℕ → ℝ) = (Recursion.Program.branch P' A' B').eval k' x := by
  simp only [Recursion.Program.eval, ← hp]
  cases P.eval k x with
  | none => rfl
  | some c => cases c <;> simp [ha, hb]

/-- The value in ℕ is the floor of the value of the recursion in ℝ. -/
theorem solve (p : Recursion.Program ι ℕ ℕ) (q : Recursion.Program ι ℝ ℝ)
    (rows : ∀ k x, (p.eval k x).map (Nat.cast : ℕ → ℝ) = q.eval (fun y => (k y).map (Nat.cast : ℕ → ℝ)) x)
    (K : ι → Option ℕ) (hK : ∀ x, K x = Functions.floorN.apply (FixedPoint.value q.functional x)) :
    FixedPoint.value p.functional = K := by
  funext x
  rw [hK, ← Indicator.value_map p q _ rows x, Summation.floorNat]
  cases FixedPoint.value p.functional x <;> simp

end Natural

section Integer
variable {k : ι → Option ℤ} {k' : ι → Option ℝ} {x : ι}

theorem callZ {u u' : ι → Option ι} (hk : k' = fun y => (k y).map (Int.cast : ℤ → ℝ)) (hu : u x = u' x) :
    ((Recursion.Program.call (β := ℤ) (.constant u)).eval k x).map (Int.cast : ℤ → ℝ) =
      (Recursion.Program.call (β := ℝ) (.constant u')).eval k' x := by
  subst hk
  simp only [Recursion.Program.eval, hu]
  cases u' x <;> rfl

theorem leafZ {c : ι → Option ℤ} {c' : ι → Option ℝ}
    (h : c' x = Functions.castQR.apply (Functions.castZQ.apply (c x))) :
    ((Recursion.Program.constant (β := ℤ) c).eval k x).map (Int.cast : ℤ → ℝ) =
      (Recursion.Program.constant (β := ℝ) c').eval k' x := by
  simp only [Recursion.Program.eval, h, Summation.castInt]

theorem leaf_maskZ {c : ι → Option ℤ} {c' : ι → Option ℝ} {t t' : Option Bool} {v : Option ℤ} {v' : Option ℝ}
    (hc : c x = Value.mask t v) (hc' : c' x = Value.mask t' v') (ht : t = t')
    (hv : v' = Functions.castQR.apply (Functions.castZQ.apply v)) :
    ((Recursion.Program.constant (β := ℤ) c).eval k x).map (Int.cast : ℤ → ℝ) =
      (Recursion.Program.constant (β := ℝ) c').eval k' x := by
  simp only [Recursion.Program.eval, hc, hc', ← ht, hv, Summation.castInt]
  cases t with
  | none => rfl
  | some b => cases b <;> simp [Value.mask]

theorem zeroZ :
    ((Recursion.Program.constant (β := ℤ) (fun (_ : ι) => some (0 : ℤ))).eval k x).map (Int.cast : ℤ → ℝ) =
      (Recursion.Program.constant (β := ℝ) (fun (_ : ι) => some (0 : ℝ))).eval k' x := by
  simp [Recursion.Program.eval]

theorem testZ {p p' : ι → Option Bool} (h : p x = p' x) :
    (Recursion.Program.constant (β := ℤ) p).eval k x = (Recursion.Program.constant (β := ℝ) p').eval k' x := h

theorem addZ {A B : Recursion.Program ι ℤ ℤ} {A' B' : Recursion.Program ι ℝ ℝ} {hl hr hl' hr'}
    (ha : (A.eval k x).map (Int.cast : ℤ → ℝ) = A'.eval k' x) (hb : (B.eval k x).map (Int.cast : ℤ → ℝ) = B'.eval k' x) :
    ((Recursion.Program.binary Functions.addZ.apply hl hr A B).eval k x).map (Int.cast : ℤ → ℝ) =
      (Recursion.Program.binary Value.add hl' hr' A' B').eval k' x := by
  simp only [Recursion.Program.eval, ← ha, ← hb]
  cases A.eval k x <;> cases B.eval k x <;> simp [Function2.apply, Functions.addZ, Value.add]

theorem mulZ {A B : Recursion.Program ι ℤ ℤ} {A' B' : Recursion.Program ι ℝ ℝ} {hl hr hl' hr'}
    (ha : (A.eval k x).map (Int.cast : ℤ → ℝ) = A'.eval k' x) (hb : (B.eval k x).map (Int.cast : ℤ → ℝ) = B'.eval k' x) :
    ((Recursion.Program.binary Functions.mulZ.apply hl hr A B).eval k x).map (Int.cast : ℤ → ℝ) =
      (Recursion.Program.binary Value.mul hl' hr' A' B').eval k' x := by
  simp only [Recursion.Program.eval, ← ha, ← hb]
  cases A.eval k x <;> cases B.eval k x <;> simp [Function2.apply, Functions.mulZ, Value.mul]

theorem branchZ {P : Recursion.Program ι ℤ Bool} {P' : Recursion.Program ι ℝ Bool}
    {A B : Recursion.Program ι ℤ ℤ} {A' B' : Recursion.Program ι ℝ ℝ}
    (hp : P.eval k x = P'.eval k' x) (ha : (A.eval k x).map (Int.cast : ℤ → ℝ) = A'.eval k' x)
    (hb : (B.eval k x).map (Int.cast : ℤ → ℝ) = B'.eval k' x) :
    ((Recursion.Program.branch P A B).eval k x).map (Int.cast : ℤ → ℝ) = (Recursion.Program.branch P' A' B').eval k' x := by
  simp only [Recursion.Program.eval, ← hp]
  cases P.eval k x with
  | none => rfl
  | some c => cases c <;> simp [ha, hb]

/-- The value in ℤ is the floor of the value of the recursion in ℝ. -/
theorem solveZ (p : Recursion.Program ι ℤ ℤ) (q : Recursion.Program ι ℝ ℝ)
    (rows : ∀ k x, (p.eval k x).map (Int.cast : ℤ → ℝ) = q.eval (fun y => (k y).map (Int.cast : ℤ → ℝ)) x)
    (K : ι → Option ℤ) (hK : ∀ x, K x = Functions.floorR.apply (FixedPoint.value q.functional x)) :
    FixedPoint.value p.functional = K := by
  funext x
  rw [hK, ← Indicator.value_map p q _ rows x, Summation.floorInt]
  cases FixedPoint.value p.functional x <;> simp

end Integer

#qsym_check_axioms solve
#qsym_check_axioms solveZ

end QSym.NaturalLift
