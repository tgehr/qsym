import QSym.DistributionCoordinateDomain
import QSym.SummationElementary
import QSym.SummationMasks

/-! Sign certificates for real weights whose arithmetic was narrowed to ℚ. -/
noncomputable section
namespace QSym.Distribution.GraphFibre.Coordinates.Grid.Lower

def ofRat (f : ℝ → Option ℚ) : Scalar := fun x => Functions.castQR.apply (f x)

theorem rationalConstant (strict : Bool) (v : Option ℚ) (q : ℚ)
    (hn : if strict then 0 < q else 0 ≤ q) (hv : v = some q) :
    Lower strict (ofRat (fun _ => v)) :=
  constant strict _ q hn (by simp [hv, Functions.castQR, Function1.apply])

theorem natural (f : ℝ → Option ℕ) :
    Lower false (ofRat (fun x => Functions.castZQ.apply (Functions.castNZ.apply (f x)))) := by
  intro x y h
  cases e : f x with
  | none => simp [ofRat, e, Functions.castQR, Functions.castZQ, Functions.castNZ, Function1.apply] at h
  | some n =>
    simp [ofRat, e, Functions.castQR, Functions.castZQ, Functions.castNZ, Function1.apply] at h
    subst y
    exact Nat.cast_nonneg n

/-- A defined reciprocal of a nonnegative value is strictly positive. -/
theorem invNonneg {f : Scalar} (hf : Lower false f) : Lower true (fun x => Value.inv (f x)) := by
  intro x v h
  cases e : f x with
  | none => simp [e, Value.inv] at h
  | some y =>
    have hy : 0 ≤ y := hf x _ e
    by_cases hz : y = 0
    · simp [e, Value.inv, hz] at h
    · simp [e, Value.inv, hz] at h
      subst v
      exact inv_pos.mpr (lt_of_le_of_ne hy (Ne.symm hz))

theorem rationalInv {strict f} (hf : Lower strict (ofRat f)) :
    Lower true (ofRat (fun x => Functions.invQ.apply (f x))) := by
  have hi : Lower true (fun x => Value.inv (ofRat f x)) := by
    cases strict
    · exact invNonneg hf
    · exact inv hf
  intro x v h
  apply hi x v
  cases e : f x with
  | none => simp [ofRat, e, Functions.invQ, Functions.castQR, Function1.apply] at h
  | some q =>
    by_cases hz : q = 0
    · simp [ofRat, e, Functions.castQR, Functions.invQ, Function1.apply, hz] at h
    · simpa [ofRat, e, Functions.castQR, Functions.invQ, Function1.apply, Value.inv, hz] using h

theorem rationalAdd {a b f g} (hf : Lower a (ofRat f)) (hg : Lower b (ofRat g)) :
    Lower (a || b) (ofRat (fun x => Functions.addQ.apply (f x) (g x))) :=
  fun x v h => add hf hg x v ((SummationMasks.castQR_add (f x) (g x)).symm.trans h)

theorem rationalMul {a b f g} (hf : Lower a (ofRat f)) (hg : Lower b (ofRat g)) :
    Lower (a && b) (ofRat (fun x => Functions.mulQ.apply (f x) (g x))) :=
  fun x v h => mul hf hg x v ((SummationElementary.castQR_mul (f x) (g x)).symm.trans h)

/-- A sign certificate discharges a nonzero test on the domain of its operand. -/
theorem nonzeroAt (v : Option ℝ) (hv : Lower true (fun _ => v)) :
    Value.nonzero v = v.bind (fun _ => some true) := by
  cases v with
  | none => rfl
  | some y => simp [Value.nonzero, (show 0 < y from hv 0 y rfl).ne']

theorem rationalNonzeroAt (v : Option ℚ) (hv : Lower true (ofRat (fun _ => v))) :
    Functions.nonzeroQ.apply v = v.bind (fun _ => some true) := by
  cases v with
  | none => rfl
  | some y =>
    have h : (0 : ℝ) < y := hv 0 _ (by simp [ofRat, Functions.castQR, Function1.apply])
    have hy : 0 < y := by exact_mod_cast h
    simp [Functions.nonzeroQ, Function1.apply, hy.ne']

end QSym.Distribution.GraphFibre.Coordinates.Grid.Lower
