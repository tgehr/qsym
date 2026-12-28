import QSym.RetainedRows
import QSym.IntegrationAxisChange

/-! Change one integration coordinate at a time. Each subsequent kernel can
depend on all the preceding draws. The equality is for the original order
of partial integration, including integrands with undefined values. -/
namespace QSym.Distribution.Retained
open MeasureTheory

variable {α : Type}

theorem affine {k l : ℝ → Option (D α)} {w : ℝ → Option ℝ}
    (q b : ℝ) (negative : Bool) (hq : 0 < q)
    {Q B J : Option ℝ}
    (slope : Q = some (if negative then -q else q))
    (offset : B = some b) (jac : J = some q)
    (h : ∀ y, Retained (k ((Value.mul Q (Value.add (some y) B)).getD 0)) (l y)) :
    Retained (bindValue (weightValue (some w) lebesgueValue) (some k))
      (bindValue (weightValue (some fun y =>
        Value.mul J (w ((Value.mul Q (Value.add (some y) B)).getD 0))) lebesgueValue)
        (some l)) := by
  subst Q B J
  let c := if negative then -q else q
  have hc : c ≠ 0 := by unfold c; split <;> linarith
  have ha : |c| = q := by unfold c; split <;> simp [abs_of_pos hq]
  have hw (v : ℝ → Option ℝ) : weightValue (some v) lebesgueValue = some (.density v some) := by
    simp [weightValue, weight, lebesgueValue, densityValue, Value.mul_one_left]
  rw [hw, hw]
  intro hm f
  change Value.Defined ((bind (.density w some) k).bind fun d => integrate d (fun _ => some 1)) at hm
  rw [integrate_bind] at hm
  have finite : Value.Defined (partialIntegral volume
      (fun x => Value.mul (w x) (massValue (k x)))) := hm
  change (bind (.density w some) k).bind _ =
    (bind (.density (fun y => Value.mul (some q) (w (c * (y + b)))) some) l).bind _
  rw [integrate_bind, integrate_bind]
  let test := fun (m : Option (D α)) => m.bind fun d => integrate d fun x => some (f x)
  change partialIntegral volume (fun x => Value.mul (w x) (test (k x))) =
    partialIntegral volume (fun y => Value.mul (Value.mul (some q) (w (c * (y+b)))) (test (l y)))
  rw [← StepSource.partialIntegral_scaled hc (-b) (fun x => Value.mul (w x) (test (k x))), ha]
  apply congrArg (partialIntegral volume)
  funext y
  rw [sub_neg_eq_add]
  have eq : test (k (c * (y+b))) = test (l y) :=
    h y ((Value.defined_mul ..).mp (((partialIntegral_defined_iff _ _).mp finite).1 _)).2 f
  rw [eq]
  cases w (c * (y+b)) <;> cases test (l y) <;> simp [Value.mul, mul_assoc]

/-- Infer the new weight directly from the target. Checking the substitution
separately avoids unfolding the whole continuation during unification. -/
theorem reindex {α : Type} {k l : ℝ → Option (D α)} {w v : ℝ → Option ℝ}
    (q b : ℝ) (negative : Bool) (hq : 0 < q)
    {Q B J : Option ℝ}
    (slope : Q = some (if negative then -q else q))
    (offset : B = some b) (jac : J = some q)
    (weight : ∀ y, v y = Value.mul J (w ((Value.mul Q (Value.add (some y) B)).getD 0)))
    (h : ∀ y, Retained (k ((Value.mul Q (Value.add (some y) B)).getD 0)) (l y)) :
    Retained (bindValue (weightValue (some w) lebesgueValue) (some k))
      (bindValue (weightValue (some v) lebesgueValue) (some l)) := by
  have hv : v = _ := funext weight
  subst v
  exact affine q b negative hq slope offset jac h

/-- Keep the point in its evaluated form. Closed casts need not reduce
definitionally even when they are total. -/
theorem extract {α : Type} {p s : Option (D α)} {t : Option α}
    (hs : s = p) (ht : t.isSome) (h : TestsAt (t.get ht) s) :
    Retained p (scaleValue (massValue s) (diracValue t)) := by
  subst s
  cases t
  · contradiction
  · exact finish _ h

theorem atPoint {α : Type} {t u : Option α} {ht : t.isSome} (h : u = t) :
    TestsAt (t.get ht) (diracValue u) := by
  subst u
  exact TestsAt.point (Option.some_get ht).symm

theorem mark {α : Type} {u : Option α} (h : u.isSome) : (diracValue u).isSome := by
  cases u <;> simp_all [diracValue]

theorem cons {α : Type} {n : ℕ} {u : Option α} {v : Option (Fin n → α)}
    (hu : u.isSome) (hv : v.isSome) : (Tensor.consValue u v).isSome := by
  cases u <;> cases v <;> simp_all [Tensor.consValue]

theorem add {u v : Option ℝ} (hu : u.isSome) (hv : v.isSome) : (Value.add u v).isSome := by
  cases u <;> cases v <;> simp_all [Value.add]

theorem mul {u v : Option ℝ} (hu : u.isSome) (hv : v.isSome) : (Value.mul u v).isSome := by
  cases u <;> cases v <;> simp_all [Value.mul]

theorem literal {u : Option ℝ} {x : ℝ} (h : u = some x) : u.isSome := by subst u; rfl

theorem cast {α β : Type} (f : Function1 α β) {u : Option α}
    (ok : ∀ x, f.domain x) (hu : u.isSome) : (f.apply u).isSome := by
  cases u <;> simp_all [Function1.apply,ok]

#qsym_check_axioms affine
#qsym_check_axioms reindex
#qsym_check_axioms extract
#qsym_check_axioms atPoint
#qsym_check_axioms mark
#qsym_check_axioms cons
#qsym_check_axioms add
#qsym_check_axioms mul
#qsym_check_axioms literal
#qsym_check_axioms cast
end QSym.Distribution.Retained
