import QSym.DistributionRecursion

/-! Equal scalar observations can be substituted inside mixtures and kernels.
For a density query both fibre components must be substituted before extracting
the density. This permits cancellation of signed singleton charges. -/
noncomputable section
namespace QSym.Distribution.Atomic

def ObservedEq (d e : Option (D α)) : Prop :=
  ∀ {o}, Observation o → o d = o e

namespace ObservedEq

theorem retry {s : Option (D α)} (q c : ℚ) (h0 : 0 ≤ q) (h1 : q < 1)
    (hc : c = (1-q)⁻¹) {r g : Option ℝ} (hr : r = some (q : ℝ))
    (hg : g = some (c : ℝ)) (seed : Admissible s) :
    ObservedEq (retryValue r s) (scaleValue g s) := fun h => h.retry q c h0 h1 hc hr hg seed

theorem addLeft {a b : Option (D α)} (h : ObservedEq a b) (d : Option (D α)) :
    ObservedEq (addValue a d) (addValue b d) := by
  intro o obs
  rw [obs.add, obs.add, h obs]

theorem addRight {a b : Option (D α)} (h : ObservedEq a b) (d : Option (D α)) :
    ObservedEq (addValue d a) (addValue d b) := by
  intro o obs
  rw [obs.add, obs.add, h obs]

theorem scale {a b : Option (D α)} (h : ObservedEq a b) (r : Option ℝ) :
    ObservedEq (scaleValue r a) (scaleValue r b) := by
  intro o obs
  rw [obs.scale, obs.scale, h obs]

theorem weight {a b : Option (D α)} (h : ObservedEq a b) (w : Option (α → Option ℝ)) :
    ObservedEq (weightValue w a) (weightValue w b) := fun obs => h (obs.weight w)

theorem bind {a b : Option (D α)} (h : ObservedEq a b) (k : Option (α → Option (D β))) :
    ObservedEq (bindValue a k) (bindValue b k) := fun obs => h (obs.bind k)

theorem realBind {a b : Option (D α)} (h : ObservedEq a b) (k : Option (α → Option (D ℝ))) :
    ObservedEq (GraphFibre.realBindValue a k) (GraphFibre.realBindValue b k) :=
  fun obs => h (obs.realBind k)

theorem density {a b : Option (D ℝ)} (h : ObservedEq a b) (point : Option ℝ) :
    densityAtValue a point = densityAtValue b point :=
  RealDensityFibre.density_congr (fun c => h (RealDensityFibre.observation c point))

end ObservedEq
end QSym.Distribution.Atomic
