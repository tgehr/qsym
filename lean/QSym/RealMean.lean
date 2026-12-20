import QSym.UniformProduct
import QSym.RowBind

/-! Coordinate means of a row of independent uniforms. Bounds may
depend on the index and need only be valid at visited positions. -/
noncomputable section
namespace QSym.Distribution.IndependentProduct

def realAt (i : ℕ) (r : RealRow) : ℝ := (r.2 0 i).getD 0

/-- Erase the success markers after identifying the entire marked
product, including the empty row. No positivity assumption is needed. -/
theorem real_success {d : Option (D (D RealRow))} (n : ℕ) (lo hi : ℕ → ℝ)
    (h : d = independent n (fun j => realFactor (Uniform.pdf (lo j) (hi j)))
      (fun xs => Presentation.dirac (realRow xs))) :
    bindValue d (some some) = independent n (fun j => realFactor (Uniform.pdf (lo j) (hi j))) realRow := by
  rw [h]
  exact independent_bind n _ _ realRow _ (by intros; rfl)

variable (n : ℕ) (lo hi : ℕ → ℝ)

theorem real_mass (h : ∀ j < n, lo j < hi j) :
    massValue (independent n (fun j => realFactor (Uniform.pdf (lo j) (hi j))) realRow) = some 1 :=
  independent_mass n _ realRow (fun j hj => uniform_mass (h j hj))

theorem real_coordinate (h : ∀ j < n, lo j < hi j) (i : Fin n) :
    RawIntegral (independent n (fun j => realFactor (Uniform.pdf (lo j) (hi j))) realRow)
      (realAt i) ((lo i + hi i)/2) := by
  refine independent_coordinate n _ realRow i (realAt i) (fun x => x) _
    (fun j hj => uniform_mass (h j hj)) ?_ (uniform_moment (lo i) (hi i) (h i i.isLt))
  intro xs x _ hx
  change (xs[i.val]?).getD 0 = x
  rw [hx]
  rfl

#qsym_check_axioms real_success
#qsym_check_axioms real_mass
#qsym_check_axioms real_coordinate

end QSym.Distribution.IndependentProduct
