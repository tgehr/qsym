import QSym.CFinite

/- Sample any linear realization along an arithmetic progression without
   choosing roots, inverting the transition, or increasing its dimension. -/
namespace QSym.CFinite
variable {R : Type} [CommSemiring R] {d : ℕ}

/-- The explicit sum order agrees with the certificate's matrix entries. -/
def iterateMatrix (m : Matrix (Fin d) (Fin d) R) : ℕ → Matrix (Fin d) (Fin d) R
  | 0 => 1
  | 1 => m
  | r+2 => fun i j => dot (m i) (fun l => iterateMatrix m (r+1) l j)

theorem iterateMatrix_eq (m : Matrix (Fin d) (Fin d) R) (r : ℕ) :
    iterateMatrix m r = m^r := by
  induction r with
  | zero => exact (pow_zero _).symm
  | succ r ih =>
    cases r with
    | zero => exact (pow_one _).symm
    | succ r =>
      rw [iterateMatrix, ih, pow_succ' _ (r+1)]
      funext i j
      exact dot_eq (m i) (fun l => (m^(r+1)) l j)

def advanceVector (m : Matrix (Fin d) (Fin d) R) (v : Fin d → R) : ℕ → Fin d → R
  | 0 => v
  | k+1 => fun i => dot (m i) (advanceVector m v k)

theorem advanceVector_eq (m : Matrix (Fin d) (Fin d) R) (v : Fin d → R) (k : ℕ) :
    advanceVector m v k = (m^k).mulVec v := by
  induction k with
  | zero => simp [advanceVector]
  | succ k ih =>
    rw [advanceVector, ih, pow_succ', ← Matrix.mulVec_mulVec]
    funext i
    exact dot_eq _ _

def Sequence.progression (s : Sequence R) (r k : ℕ) : Sequence R :=
  ⟨s.size, iterateMatrix s.matrix r, advanceVector s.matrix s.initial k, s.output⟩

theorem Sequence.progression_value (s : Sequence R) (r k n : ℕ) :
    (s.progression r k).value n = s.value (r*n+k) := by
  simp only [value, state, progression, iterateMatrix_eq, advanceVector_eq,
    Matrix.mulVec_mulVec, pow_add, pow_mul]

theorem coordinate_affine_eq (add mul : Option R → Option R → Option R)
    (ha : add=Value.add) (hm : mul=Value.mul) (z o : R) (hz : z=0) (ho : o=1)
    (d : ℕ) (m : Option (Matrix (Fin d) (Fin d) R)) (v : Option (Fin d → R))
    (M : Matrix (Fin d) (Fin d) R) (V : Fin d → R) (i : Fin d)
    (hmat : m=some M) (hv : v=some V) {n r k : ℕ} {e : Option ℕ}
    (he : AffineIndex n e r k) :
    Tensor.getValue (Tensor.matvecValue add mul z d d
      (Tensor.matrixPowerValue add mul z o d m e) v) (some i.val) =
      some (((Sequence.coordinate M V i).progression r k).value n) := by
  rw [Sequence.progression_value, show e = _ from he]
  exact coordinate_eq add mul ha hm z o hz ho d m v M V i hmat hv _

#qsym_check_axioms Sequence.progression_value
#qsym_check_axioms coordinate_affine_eq
end QSym.CFinite
