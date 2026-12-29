import QSym.DistributionAtomicIdentity
import QSym.AxiomCheck
import QSym.DistributionFibreCertificate
import QSym.DistributionAtomRows

/-! A real parameter integral has no singleton charge. Its regular
component is still the full pointwise density computation, including
any missing value. This lets an outer mixture test its signed charge
before descending into each of its continuous rows. -/
namespace QSym.Distribution.FibreCertificate
open GraphFibre

private theorem rowCharge (rows : ℝ → D ℝ) (x : ℝ) :
    (realFibre (realIntegralRows rows) x).charge = 0 := by
  unfold realIntegralRows
  split
  · unfold inLebesgueCoordinates
    dsimp only
    split <;> rfl
  · split_ifs <;> rfl

private theorem rows (r : ℝ → D ℝ) (x : Option ℝ) :
    FibreCertificate (some (realIntegralRows r)) x (x.bind fun _ => some ((0 : ℤ) : ℝ))
      (densityAtValue (some (realIntegralRows r)) x) := by
  cases x with
  | none => rfl
  | some x =>
    change some ((0 : ℤ) : ℝ) = some (realFibre _ x).charge ∧
      densityAt _ x = (realFibre _ x).regular
    simp [rowCharge, densityAt, RealDensityFibre.density]

theorem realIntegral (k : ℝ → Option (D ℝ)) (x : Option ℝ) :
    FibreCertificate (realIntegralValue (some k)) x (x.bind fun _ => some ((0 : ℤ) : ℝ))
      (densityAtValue (realIntegralValue (some k)) x) :=
  rows (fun r => (k r).getD .invalid) x

theorem realChart (p : DensityProgram) (k : ℝ → Option (D ℝ)) (x : Option ℝ) :
    FibreCertificate (realBindValue p.presentation (some k)) x (x.bind fun _ => some ((0 : ℤ) : ℝ))
      (densityAtValue (realBindValue p.presentation (some k)) x) := by
  rw [p.presentation_eq]
  exact rows (fun r => (scaleValue (p.density r) (k r)).getD .invalid) x

#qsym_check_axioms realIntegral
#qsym_check_axioms realChart
private noncomputable def returned (d : Option (D ℝ)) :=
  realBindValue d (some fun x => some (.dirac x))

private theorem returnChart (w v : ℝ → Option ℝ)
    (hw : ∀ x, Value.Defined (w x)) (hv : ∀ x, Value.Defined (v x)) :
    returned (some (.density w v)) = some (inLebesgueCoordinates (.density w v)) := by
  choose a ha using hw
  choose b hb using hv
  rw [funext ha, funext hb]
  apply congrArg some
  apply realIntegralRows_of_atoms
  intro r
  simp [scaleValue, atomRow]

private theorem rechartPoint (w v : ℝ → Option ℝ) (x : Option ℝ) :
    FibreCertificate (some (inLebesgueCoordinates (.density w v))) x
      (x.bind fun _ => some ((0 : ℤ) : ℝ)) (densityAtValue (some (.density w v)) x) := by
  cases x with
  | none => rfl
  | some x =>
    have hz : (realFibre (inLebesgueCoordinates (.density w v)) x).charge = 0 := by
      unfold inLebesgueCoordinates
      split <;> rfl
    change some ((0 : ℤ) : ℝ) = some (realFibre _ x).charge ∧
      densityAt (.density w v) x = (realFibre _ x).regular
    rw [← coordinates_density (.density w v)]
    simp [densityAt, RealDensityFibre.density, hz]

/-- Returning every coordinate of an interpreted chart can reparameterize
    it, so observe the pointwise fibre, without replacing the distribution
    under other, potentially partial, tests. -/
private theorem returnRows (r : ℝ → Option (D ℝ)) (hr : ∀ t, Atomic.ReturnsAtoms (r t))
    (x : Option ℝ) :
    let d := some (realIntegralRows fun t => (r t).getD .invalid)
    FibreCertificate (returned d) x (x.bind fun _ => some ((0 : ℤ) : ℝ))
      (densityAtValue d x) := by
  dsimp only
  generalize h : (fun t => (r t).getD .invalid) = f
  have keep : ∀ t, (bind (f t) (fun a => some (.dirac a))).getD .invalid = f t := by
    intro t
    rw [← h]
    dsimp only
    cases e : r t with
    | none => rfl
    | some d =>
      have hd := (hr t).bind_id
      rw [e] at hd
      change bind d (fun a => some (.dirac a)) = some d at hd
      change (bind d _).getD _ = d
      rw [hd]
      rfl
  generalize hr' : realIntegralRows f = d
  unfold realIntegralRows at hr'
  split at hr'
  · dsimp only at hr'
    unfold inLebesgueCoordinates at hr'
    split at hr'
    · rename_i valid
      rw [← hr', returnChart _ _ valid.total (fun x => ⟨x,rfl⟩)]
      exact rechartPoint _ _ _
    · rw [← hr', returnChart _ _ (fun _ => ⟨_,rfl⟩) (fun _ => ⟨_,rfl⟩)]
      exact rechartPoint _ _ _
  · split at hr'
    · rw [← hr']
      unfold AcceptedRay.chart
      rw [returnChart _ _ (fun _ => ⟨_,rfl⟩) (fun _ => ⟨_,rfl⟩)]
      exact rechartPoint _ _ _
    · split at hr'
      · rw [← hr']
        unfold IdentityFilter.chart
        rw [returnChart _ _ (fun _ => ⟨_,rfl⟩) (fun _ => ⟨_,rfl⟩)]
        exact rechartPoint _ _ _
      · rw [← hr']
        change FibreCertificate (some (realIntegralRows _)) _ _ _
        rw [funext keep]
        rename_i noAtoms noRay noFilter
        have h : realIntegralRows f = .integral f := by
          rw [realIntegralRows, if_neg noAtoms, dif_neg noRay, dif_neg noFilter]
        rw [← h]
        exact rows f x

theorem realIntegralReturn (k : ℝ → Option (D ℝ)) (h : ∀ r, Atomic.ReturnsAtoms (k r))
    (x : Option ℝ) :
    FibreCertificate (realBindValue (realIntegralValue (some k)) (some fun y => some (.dirac y)))
      x (x.bind fun _ => some ((0 : ℤ) : ℝ)) (densityAtValue (realIntegralValue (some k)) x) :=
  returnRows k h x

theorem realChartReturn (p : DensityProgram) (k : ℝ → Option (D ℝ))
    (h : ∀ r, Atomic.ReturnsAtoms (k r)) (x : Option ℝ) :
    FibreCertificate (realBindValue (realBindValue p.presentation (some k)) (some fun y => some (.dirac y)))
      x (x.bind fun _ => some ((0 : ℤ) : ℝ)) (densityAtValue (realBindValue p.presentation (some k)) x) := by
  rw [p.presentation_eq]
  exact returnRows (fun r => scaleValue (p.density r) (k r)) (fun r => .scale _ (h r)) x

#qsym_check_axioms realIntegralReturn
#qsym_check_axioms realChartReturn
end QSym.Distribution.FibreCertificate
