import QSym.DistributionBindObservation
import QSym.Nested
import QSym.ReportedStatistics
import QSym.ProjectedWalk

/-! Observe an affine return using the original draw for integrability and
the image density for presentation. Null marked summands must be checked
again after success projection, since the projection is a partial test. -/
noncomputable section
namespace QSym.Distribution
open GraphFibre

structure UnitImage (d : Option (D (D ℝ))) (p display : Option (D ℝ)) (a b : ℝ) : Prop where
  mass : massValue p = some 1
  tagged : TotalEq d (tagSuccess display)
  live : TotalEq (realBindValue d (some some)) display
  image : ∀ f : ℝ → ℝ, (display.bind fun m => integrate m (fun y => some (f y))) =
    (p.bind fun m => integrate m (fun x => some (f (a*x+b))))

namespace UnitImage
variable {d : Option (D (D ℝ))} {p display : Option (D ℝ)} {a b : ℝ}

private theorem map_test {α β : Type} (m : Option (D α)) (g : α → β) (f : β → ℝ) :
    ((bindValue m (some fun x => some (.dirac (g x)))).bind fun r =>
      integrate r (fun y => some (f y))) =
    (m.bind fun r => integrate r (fun x => some (f (g x)))) := by
  cases m with
  | none => rfl
  | some m => exact integrate_bind m (fun x => some (.dirac (g x))) (fun y => some (f y))

theorem of (d : Option (D (D ℝ))) (p display : Option (D ℝ))
    (g : Option (ℝ → Option ℝ)) (a b : ℝ)
    (hg : ∀ x, (g.bind fun k => k x) = some (a*x+b))
    (hm : massValue p = some 1)
    (hb : realBindValue p (some fun x => diracValue (g.bind fun k => k x)) = display)
    (hd : TotalEq d (bindValue p (some fun x => diracValue (diracValue (g.bind fun k => k x)))))
    {proj : Option (D ℝ)} (hp : realBindValue d (some some) = proj)
    (he : TotalEq proj display) : UnitImage d p display a b := by
  simp only [hg] at hb hd
  change realBindValue p (some fun x => some (.dirac (a*x+b))) = display at hb
  have test (f : ℝ → ℝ) := (realBind_total p (some fun x => some (.dirac (a*x+b))) f).trans
    (map_test p (fun x => a*x+b) f)
  rw [hb] at test
  refine ⟨hm, ?_, hp.symm ▸ he, test⟩
  intro f
  exact (hd f).trans ((map_test p (fun x => Presentation.dirac (a*x+b)) f).trans
    ((map_test display Presentation.dirac f).trans (test (fun y => f (.dirac y)))).symm)

private theorem unit (h : UnitImage d p display a b) : massValue display = some 1 :=
  (h.image (fun _ => 1)).trans h.mass

private theorem total (h : UnitImage d p display a b) : massValue d = some 1 :=
  h.tagged.mass.trans ((map_test display Presentation.dirac (fun _ => 1)).trans h.unit)

theorem law (h : UnitImage d p display a b) : Normalized d (tagSuccess display) :=
  Reported.unitLaw h.total h.tagged

theorem failure (h : UnitImage d p display a b) :
    FailureShare d (realBindValue d (some some)) 0 :=
  ⟨1,1,h.total,h.live.mass.trans h.unit,zero_le_one,le_rfl,by simp⟩

theorem mean (h : UnitImage d p display a b) {μ v : ℝ}
    (hx : massValue (weightValue (some some) p) = some μ) (he : a*μ+b = v) :
    ConditionalMean (realBindValue d (some some)) id v := by
  rw [mass_weight_test] at hx
  refine ⟨1,one_pos,h.live.mass.trans h.unit,?_⟩
  rw [one_mul,← he]
  exact (h.live id).trans ((h.image id).trans (Uniform.Spline.affine_test hx h.mass a b))

end UnitImage
end QSym.Distribution
