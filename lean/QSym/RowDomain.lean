import QSym.RowInterval

/-! A zero-width branch may remain in a normalized interval source even
when the iterator never reaches that branch. Prove the domain at the
point where a factor is read, including the guard inside its density. -/
noncomputable section
namespace QSym.Distribution.IndependentProduct.StagedRow
open Functions

def guardedDensity (n i : ℕ) (a b : Endpt) (k : Height) (z : Index) :=
  let nz := nonzeroN.apply (z.read n i)
  Binding.conditionalValue (Value.not nz) (diracValue (castQR.apply (castZQ.apply (castNZ.apply (some 0)))))
    (weightValue (some fun x : ℝ =>
      Binding.guardValue (Value.or (Value.nonzero (some x)) nz) (k.read n i
        (Value.and (Value.le (a.read n i) (some x)) (Value.le (some x) (b.read n i)))))
      lebesgueValue)

theorem domainFactors (n : ℕ) (a b : Endpt) (k : Height) (z : Index)
    (ok : IntervalOK a b k = true) (positive : (z.valid && z.positive) = true) :
    Factors n (fun i => guardedDensity n i a b k z)
      (fun i => realFactor (Uniform.pdf (a.value n i) (b.value n i))) := by
  have fac := uniformFactors n a b k ok
  refine ⟨fun i hi => ?_, fac.unit⟩
  rw [←fac.read i hi]
  obtain ⟨hv,hp⟩ := Bool.and_eq_true_iff.mp positive
  have nz : nonzeroN.apply (z.read n i) = some true := by
    simp [Index.eval hi hv, Function1.apply, nonzeroN, (Index.pos hi hp).ne']
  have live (x : ℝ) : Value.or (Value.nonzero (some x)) (some true) = some true := by
    by_cases hx : x = 0 <;> simp [hx,Value.or,Value.nonzero]
  simp [guardedDensity,interval,nz,live,Value.not,Binding.conditionalValue,Binding.guardValue]

#qsym_check_axioms domainFactors
end QSym.Distribution.IndependentProduct.StagedRow
