import QSym.AffineRecurrence
import QSym.Binding

/-! The power of a matrix applied to a vector with the first step apart: a^n·v is
v for n=0, and a^(n-1)·(a·v) otherwise. A vector whose part along the root 0 is
taken to 0 only in some steps reads so as one that is taken there at once. -/
namespace QSym.MatrixSteps

variable {R : Type} [CommSemiring R]

theorem first_step (add mul : Option R → Option R → Option R) (ha : add = Value.add) (hu : mul = Value.mul) (z o : R) (hz : z = 0) (ho : o = 1)
    (d : ℕ) (m : Option (Matrix (Fin d) (Fin d) R)) (hm : m ≠ none) (x : Option (Fin d → R)) (k : Option ℕ) :
    Tensor.matvecValue add mul z d d (Tensor.matrixPowerValue add mul z o d m k) x =
      Binding.conditionalValue (Value.not (Functions.nonzeroN.apply k)) x
        (Tensor.matvecValue add mul z d d (Tensor.matrixPowerValue add mul z o d m
          (Functions.floorN.apply (Functions.castQR.apply (Functions.castZQ.apply (Functions.addZ.apply (Functions.castNZ.apply k) (some (-1)))))))
          (Tensor.matvecValue add mul z d d m x)) := by
  subst ha hu hz ho
  cases m with
  | none => exact absurd rfl hm
  | some a =>
    cases k with
    | none => simp [Tensor.matvecValue, Tensor.matrixPowerValue, Function1.apply, Value.not, Binding.conditionalValue]
    | some k =>
      rw [AffineRecurrence.power_some]
      cases k with
      | zero =>
        have e : Value.not (Functions.nonzeroN.apply (some 0)) = some true := by simp [Function1.apply, Functions.nonzeroN, Value.not]
        rw [e, pow_zero]
        cases x with
        | none => rfl
        | some x => rw [Tensor.matvecValue_some Value.add Value.mul (fun _ _ => rfl) (fun _ _ => rfl)]; exact congrArg some (Matrix.one_mulVec x)
      | succ k =>
        have e : Value.not (Functions.nonzeroN.apply (some (k+1))) = some false := by simp [Function1.apply, Functions.nonzeroN, Value.not]
        have p : Functions.floorN.apply (Functions.castQR.apply (Functions.castZQ.apply (Functions.addZ.apply (Functions.castNZ.apply (some (k+1))) (some (-1))))) = some k := by
          simp [Function1.apply, Function2.apply, Functions.castNZ, Functions.addZ, Functions.castZQ, Functions.castQR, Functions.floorN]
        rw [e, p, AffineRecurrence.power_some]
        cases x with
        | none => rfl
        | some x =>
          rw [Tensor.matvecValue_some Value.add Value.mul (fun _ _ => rfl) (fun _ _ => rfl), Tensor.matvecValue_some Value.add Value.mul (fun _ _ => rfl) (fun _ _ => rfl)]
          show some ((a^(k+1)).mulVec x) = Tensor.matvecValue Value.add Value.mul 0 d d (some (a^k)) (some (a.mulVec x))
          rw [Tensor.matvecValue_some Value.add Value.mul (fun _ _ => rfl) (fun _ _ => rfl)]
          exact congrArg some (by rw [pow_succ]; exact (Matrix.mulVec_mulVec x (a^k) a).symm)

end QSym.MatrixSteps
