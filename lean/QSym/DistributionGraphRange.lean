import QSym.DistributionGraph
import QSym.DistributionBorel
import QSym.DistributionCoordinateDomain

noncomputable section
namespace QSym.Distribution.GraphFibre
open Set

/-- A target outside a total measurable output has an empty regular fibre, even if the
source predicate is partial. An absent predicate or query still propagates. -/
theorem densityOutside (p : Option (ℝ → Option Bool)) (f : ℝ → Option ℝ) (q : Option ℝ)
    (total : ∀ x, Value.Defined (f x)) (borel : BorelReal f)
    (outside : ∀ x y, q = some y → f x ≠ some y) :
    densityAtValue (realPushforwardOnValue p (some f)) q =
      p.bind fun _ => q.bind fun _ => some ((0 : ℤ) : ℝ) := by
  classical
  rcases p with _ | p
  · rfl
  rcases q with _ | y
  · rfl
  simp only [Option.some_bind, Int.cast_zero]
  let w := fun x => Value.mask (p x) (some (1 : ℝ))
  change densityAt (inLebesgueCoordinates (.density w f)) y = some 0
  rw [congrFun (coordinates_density _) y]
  have different : f ≠ some := fun eq => outside y y rfl (congrFun eq y)
  have empty : y ∉ (fun x => (f x).getD 0) '' {x | w x ≠ some 0} := by
    rintro ⟨x, _, hy⟩
    obtain ⟨t, ht⟩ := total x
    exact outside x y rfl (ht.trans (congrArg some (by simpa [ht] using hy)))
  simp [densityAt, realFibre, different, RealDensityFibre.density, chartDensity,
    total, borel.val, fibreOn_of_notMem_image empty, observe]

theorem densityOutsideDifference (p : Option (ℝ → Option Bool)) (f : ℝ → Option ℝ) (q : Option ℝ)
    (total : ∀ x, Value.Defined (f x)) (borel : BorelReal f)
    (apart : Coordinates.Grid.Nonzero (fun x => Value.add (f x) (Value.mul (some ((-1 : ℤ) : ℝ)) q))) :
    densityAtValue (realPushforwardOnValue p (some f)) q =
      p.bind fun _ => q.bind fun _ => some ((0 : ℤ) : ℝ) :=
  densityOutside p f q total borel (fun x y hq hf => apart x 0 (by simp [hq, hf, Value.add, Value.mul]) rfl)
end QSym.Distribution.GraphFibre
