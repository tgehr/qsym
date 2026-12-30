import QSym.CylinderLaw
import QSym.AxiomCheck

/-! Coalesce repeated subprograms only under the actual observation. The
presentations themselves distinguish a sum from either of its branches.
Tests may be partial on the common outcome, even at a zero coefficient. -/

namespace QSym.Distribution.Cylinder.Obs

variable {α : Type} {d d' base : Option (D α)}

/-- Both presentations give precisely the same result on every test. -/
def Copy (d base : Option (D α)) : Prop :=
  ∀ t : α → Option ℝ, Obs d t (base.bind fun m => integrate m t)

theorem Copy.same : Copy d d := fun _ => rfl

theorem Copy.mix {p q : Option ℝ} {x y : ℝ}
    (hp : p = some x) (hq : q = some y) (h : x + y = 1)
    (left : Copy d base) (right : Copy d' base) :
    Copy (addValue (scaleValue p d) (scaleValue q d')) base := by
  intro t
  have l := left t
  have r := right t
  unfold Obs at *
  rw [integrate_addValue,integrate_scaleValue,integrate_scaleValue,l,r,hp,hq]
  cases base.bind (fun m => integrate m t) with
  | none => rfl
  | some a =>
    change some (x * a + y * a) = some a
    rw [← add_mul,h,one_mul]

/-- A diamond in the source graph needs the proof for its common child only once. -/
theorem Copy.shared {p q : Option ℝ} {x y : ℝ}
    (hp : p = some x) (hq : q = some y) (h : x + y = 1)
    (child : Copy d base) :
    Copy (addValue (scaleValue p d) (scaleValue q d)) base :=
  Copy.mix hp hq h child child

theorem copied {t : α → Option ℝ} {u : Option ℝ}
    (h : Copy d base) (k : Obs base t u) : Obs d t u := (h t).trans k

#qsym_check_axioms copied
#qsym_check_axioms Copy.mix
#qsym_check_axioms Copy.shared
end QSym.Distribution.Cylinder.Obs
