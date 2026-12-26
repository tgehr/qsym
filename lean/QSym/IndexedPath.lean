import QSym.ConsumingRow

/-! An indexed walk reads a partial array at the current position. Shift
the lower absorbing barrier to zero without changing the indexed access. -/
noncomputable section
namespace QSym.Distribution.Automaton.Indexed
open IndependentProduct Tensor Functions

def path (n : ℕ) (low c : ℤ) (z : Option ℤ) (d : D Row) :=
  StagedRow.check d (fun xs =>
    (Atomic.functionValue (some fun g => some fun t : Fin 2 → ℤ =>
      let j := getValue (some t) (some 0)
      let i := floorN.apply (castQR.apply (castZQ.apply j))
      let v := getValue (some t) (some 1)
      let lookup := getValue (some xs.2) (some 0)
      let valid := Binding.memberValue (Binding.inputDomain lookup) i
      let choice := Binding.guardValue valid
        (Binding.conditionalValue (Value.not (Value.nonzero (Binding.guardValue valid (some ((1:ℤ):ℝ)))))
          (diracValue (zeroValue (α := ℤ)))
          (Binding.guardValue valid (Binding.conditionalValue (lookup.bind fun f => i.bind f)
            (diracValue (diracValue (castNZ.apply (some 1)))) (diracValue (diracValue (some (-1:ℤ)))))))
      Binding.conditionalValue (ltZ.apply j (castNZ.apply (some n)))
        (bindValue (Binding.conditionalValue (ltN.apply i (some xs.1))
          (bindValue choice (some fun r => StagedRow.check r fun z =>
            diracValue (diracValue (addZ.apply v (some z))))) (diracValue zeroValue))
          (some fun r => StagedRow.check r fun z =>
            Binding.conditionalValue (leZ.apply (some z) (some (low-1)))
              (diracValue (diracValue (some false)))
              ((consValue (addZ.apply j (some 1)) (consValue (some z) nilValue)).bind g)))
        (diracValue (diracValue (Value.not (nonzeroZ.apply (addZ.apply v (some c)))))))).bind
       fun f => (consValue (castNZ.apply (some 0)) (consValue z nilValue)).bind f)

theorem pathRead (n s k : ℕ) (low : ℤ) :
    ∀ xs : List Bool, xs.length = n →
      path n low (-(low+k)) (some (low+s)) (.dirac (row xs)) =
        some (.dirac (.dirac (Ballot.accept k (xs.foldl Ballot.step (some s))))) := by
  unfold path StagedRow.check diracValue
  qsym_verify_path s Ballot.step (Ballot.accept k) low

theorem pathLaw (n s k : ℕ) (low c : ℤ) (hz : low + s = 0) (hc : c = -(low+k)) {d : Option (D (D Row))}
    (draw : d = sampled n (1/2) (1/2) row) :
    Marked 0 (bindValue d (some (path n low c (castNZ.apply (some 0))))) (pathDistribution (Ballot.probability n s k (1/2) (1/2))) := by
  rw [hc,show castNZ.apply (some 0) = some (low+s) by simp [Function1.apply,castNZ,hz]]
  have sum : (1:ℝ)/2+1/2 = 1 := by norm_num
  exact report_marked (Ballot.law n s k _ _ sum) sum (image_rows n _ _ _ draw (pathRead n s k low))

#qsym_check_axioms pathLaw
end QSym.Distribution.Automaton.Indexed
