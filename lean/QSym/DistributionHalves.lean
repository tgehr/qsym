import QSym.DistributionInterval

/-! A factor that is the sum of two others.

The hyperbolic cosine is half the sum of two exponentials and the hyperbolic
sine half their difference, wherever their argument is defined. A product
with such a factor is then the sum of the two products with a half in the
place of the factor, at every point and for every definedness pattern of the
other factors: partial multiplication distributes over partial addition. So
an observation of the product is the sum of the observations of the two
halves, which are terms with their own evidence. -/

noncomputable section
namespace QSym.Distribution.StepSource
open MeasureTheory Set

/-- A value that is the sum of two others at every point. -/
structure Halves (v v₁ v₂ : ℝ → Option ℝ) : Prop where
  equation : ∀ x, v x = Value.add (v₁ x) (v₂ x)

/-- `cosh(u) = 1/2·exp(u) + 1/2·exp(-u)`, with the literals of a half and
of minus one. -/
theorem Halves.cosh {h m : Option ℝ} (hh : h = some (Numeric.denote (s := .real) (1 / 2 : ℚ)))
    (hm : m = some (Numeric.denote (s := .real) (-1 : ℚ))) (u : ℝ → Option ℝ) :
    Halves (fun x => Functions.coshR.apply (u x))
      (fun x => Value.mul h (Functions.expR.apply (u x)))
      (fun x => Value.mul h (Functions.expR.apply (Value.mul m (u x)))) :=
  ⟨fun x => by
    subst hh hm
    show Functions.coshR.apply (u x) = _
    cases u x with
    | none => rfl
    | some y =>
      simp [Function1.apply, Functions.coshR, Functions.expR, Value.mul, Value.add,
        Numeric.denote, Real.cosh_eq]
      ring⟩

/-- `sinh(u) = 1/2·exp(u) + (-1/2)·exp(-u)`, with the literals of the two
halves and of minus one. -/
theorem Halves.sinh {h n m : Option ℝ} (hh : h = some (Numeric.denote (s := .real) (1 / 2 : ℚ)))
    (hn : n = some (Numeric.denote (s := .real) (-1 / 2 : ℚ)))
    (hm : m = some (Numeric.denote (s := .real) (-1 : ℚ))) (u : ℝ → Option ℝ) :
    Halves (fun x => Functions.sinhR.apply (u x))
      (fun x => Value.mul h (Functions.expR.apply (u x)))
      (fun x => Value.mul n (Functions.expR.apply (Value.mul m (u x)))) :=
  ⟨fun x => by
    subst hh hn hm
    show Functions.sinhR.apply (u x) = _
    cases u x with
    | none => rfl
    | some y =>
      simp [Function1.apply, Functions.sinhR, Functions.expR, Value.mul, Value.add,
        Numeric.denote, Real.sinh_eq]
      ring⟩

/-- A factor on the right of the value. -/
theorem Halves.left {v v₁ v₂ : ℝ → Option ℝ} (w : ℝ → Option ℝ) (h : Halves v v₁ v₂) :
    Halves (fun x => Value.mul (v x) (w x)) (fun x => Value.mul (v₁ x) (w x))
      (fun x => Value.mul (v₂ x) (w x)) :=
  ⟨fun x => by
    show Value.mul (v x) (w x) = _
    rw [h.equation]
    cases v₁ x <;> cases v₂ x <;> cases w x <;> simp [Value.add, Value.mul, add_mul]⟩

/-- A factor on the left of the value. -/
theorem Halves.right {v v₁ v₂ : ℝ → Option ℝ} (w : ℝ → Option ℝ) (h : Halves v v₁ v₂) :
    Halves (fun x => Value.mul (w x) (v x)) (fun x => Value.mul (w x) (v₁ x))
      (fun x => Value.mul (w x) (v₂ x)) :=
  ⟨fun x => by
    show Value.mul (w x) (v x) = _
    rw [h.equation]
    cases v₁ x <;> cases v₂ x <;> cases w x <;> simp [Value.add, Value.mul, mul_add]⟩

/-- Between two bounds: the sum of the observations of the halves. -/
theorem IntervalTerms.halves {a b m : Option ℝ} {v v₁ v₂ : ℝ → Option ℝ} {s t : Option ℝ}
    (h : Halves v v₁ v₂) (h₁ : IntervalTerms a b m v₁ s) (h₂ : IntervalTerms a b m v₂ t) :
    IntervalTerms a b m v (Value.add s t) := by
  have hv : v = fun x => Value.add (v₁ x) (v₂ x) := funext h.equation
  rw [hv]
  exact .add h₁ h₂

/-- Above a bound. -/
theorem HalfLineTerms.halves {a m : Option ℝ} {v v₁ v₂ : ℝ → Option ℝ} {s t : Option ℝ}
    (h : Halves v v₁ v₂) (h₁ : HalfLineTerms a m v₁ s) (h₂ : HalfLineTerms a m v₂ t) :
    HalfLineTerms a m v (Value.add s t) := by
  have hv : v = fun x => Value.add (v₁ x) (v₂ x) := funext h.equation
  rw [hv]
  exact .add h₁ h₂

/-- Below a bound. -/
theorem UpperTerms.halves {b : Option ℝ} {v v₁ v₂ : ℝ → Option ℝ} {s t : Option ℝ}
    (h : Halves v v₁ v₂) (h₁ : UpperTerms b v₁ s) (h₂ : UpperTerms b v₂ t) :
    UpperTerms b v (Value.add s t) := by
  have hv : v = fun x => Value.add (v₁ x) (v₂ x) := funext h.equation
  rw [hv]
  exact .add h₁ h₂

/-- An observation that adds, as the whole line under a Gaussian is one:
the sum of the observations of the halves. -/
theorem Piece.halves {f f₁ f₂ : ℝ → Option ℝ} {s t : Option ℝ} (h : Halves f f₁ f₂)
    (h₁ : Piece f₁ s) (h₂ : Piece f₂ t) : Piece f (Value.add s t) := by
  have hf : f = fun x => Value.add (f₁ x) (f₂ x) := funext h.equation
  rw [hf]
  exact Piece.add h₁ h₂

end QSym.Distribution.StepSource
