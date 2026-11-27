import QSym.DistributionKernelRateDomain
import QSym.DistributionAffineOrder

/-! The domain of deterministic affine distribution recursion is determined
by its finite reachable inputs. A zero coefficient still evaluates its tail. -/
noncomputable section
namespace QSym.Distribution.Atomic
variable {ι α : Type}

/-- This particular source value has a finite nonnegative atomic presentation. -/
def HasAtomicPresentation : Option (D α) → Prop
  | none => False
  | some d => ∃ k, Represents d k

theorem HasAtomicPresentation.iff_model (v : Option (D α)) :
    HasAtomicPresentation v ↔ ∃ m d, v = some d ∧ Presents d m := by
  cases v with
  | none => simp [HasAtomicPresentation]
  | some d =>
    constructor
    · rintro ⟨k, hk⟩
      exact ⟨(k, visited d), d, rfl, hk, rfl⟩
    · rintro ⟨m, e, h, hm⟩
      cases h
      exact ⟨m.1, hm.1⟩

private theorem row_present (s : Option (D α)) (q : Option ℝ) (t : Option (D α)) :
    HasAtomicPresentation (affineRow false s q t) ↔
      HasAtomicPresentation s ∧ (∃ r, q = some r ∧ 0 ≤ r) ∧ HasAtomicPresentation t := by
  cases s <;> cases q <;> cases t <;> simp [affineRow, addValue, scaleValue, HasAtomicPresentation]
  constructor
  · rintro ⟨_, hp⟩
    cases hp with
    | add hs tail => cases tail with | scale hq ht => exact ⟨⟨_, hs⟩, hq, _, ht⟩
  · rintro ⟨⟨_, hs⟩, hq, _, ht⟩
    exact ⟨_, hs.add (ht.scale hq)⟩

theorem limitValue_isSome_iff (v : ℕ → Option (D α)) :
    (limitValue v).isSome = true ↔ ∃ s, Approximates v s := by
  constructor
  · intro hv
    by_contra absent
    rw [limitValue_untracked absent] at hv
    contradiction
  · rintro ⟨s, hs⟩
    rw [limitValue_eq hs]
    exact realizeChain_defined _ _

/-- Each finite path must reach a state with a representable emission and a
present nonnegative rate. The states outside this execution are unrestricted.
There is no finiteness requirement on the mass of the limit. -/
theorem affine_kernel_defined_iff (swap : Bool) (s : ι → Option (D α)) (q : ι → Option ℝ)
    (next : ι → Option ι) (x : ι) :
    (kernelValueAt (fun k y => affineRow swap (s y) (q y) ((next y).bind k)) x).isSome = true ↔
      ∀ n, ∃ y, followInput next n x = some y ∧ HasAtomicPresentation (s y) ∧ ∃ r, q y = some r ∧ 0 ≤ r := by
  classical
  rw [kernelValueAt_affine_order swap s q next x]
  let body := fun (k : ι → Option (D α)) y => affineRow false (s y) (q y) ((next y).bind k)
  let valid := fun y => HasAtomicPresentation (s y) ∧ ∃ r, q y = some r ∧ 0 ≤ r
  change (kernelValueAt body x).isSome = true ↔ ∀ n, ∃ y, followInput next n x = some y ∧ valid y
  constructor
  · intro hx
    obtain ⟨chain, hc⟩ := (limitValue_isSome_iff _).mp hx
    let stages := fun y => ∀ n, HasAtomicPresentation (iterateKernel body n y)
    have start : stages x := fun n => (HasAtomicPresentation.iff_model _).mpr ⟨chain n, hc.2 n⟩
    have unfoldAt (y : ι) (hy : stages y) (n : ℕ) := (row_present _ _ _).mp (hy (n+1))
    have visits (n : ℕ) (y : ι) (hy : stages y) : ∃ z, followInput next n y = some z ∧ valid z := by
      induction n generalizing y with
      | zero => exact ⟨y, rfl, (unfoldAt y hy 0).1, (unfoldAt y hy 0).2.1⟩
      | succ n ih =>
        cases hn : next y with
        | none =>
          have hit := (unfoldAt y hy 0).2.2
          simp [hn, HasAtomicPresentation] at hit
        | some z =>
          have hz : stages z := fun k => by simpa only [hn, Option.some_bind] using (unfoldAt y hy k).2.2
          simpa only [followInput, hn, Option.some_bind] using ih z hz
    exact fun n => visits n x start
  · intro hx
    let live : Set ι := {y | ∀ n, ∃ z, followInput next n y = some z ∧ valid z}
    let step := fun y => (next y).getD x
    let rate := fun y => (q y).getD 0
    have head (y : ι) (hy : y ∈ live) : valid y := by
      obtain ⟨z, h, hv⟩ := hy 0
      cases h
      exact hv
    have move (y : ι) (hy : y ∈ live) : next y = some (step y) ∧ step y ∈ live := by
      cases hn : next y with
      | none => obtain ⟨_, h, _⟩ := hy 1; simp [followInput, hn] at h
      | some z =>
        simp only [step, hn, Option.getD_some, true_and]
        intro n
        simpa only [followInput, hn, Option.some_bind] using hy (n+1)
    have rates (y : ι) (hy : y ∈ live) : q y = some (rate y) ∧ 0 ≤ rate y := by
      obtain ⟨r, hr, pos⟩ := (head y hy).2
      simp [rate, hr, pos]
    have model (y : ι) (hy : y ∈ live) := (HasAtomicPresentation.iff_model _).mp (head y hy).1
    let m := fun y => if h : y ∈ live then (model y h).choose else ⊥
    have limit := orbit_limit_on s rate step m live (fun y hy => (move y hy).2)
      (fun y hy => by simpa only [m, dif_pos hy] using (model y hy).choose_spec) (fun y hy => (rates y hy).2) hx
    have same : kernelValueAt body x = kernelValueAt (orbitBody s rate step) x := by
      apply kernelValueAt_congr_on _ _ live _ hx
      intro k l agree y hy
      change addValue (s y) (scaleValue (q y) ((next y).bind k)) = addValue (s y) (scaleValue (some (rate y)) (l (step y)))
      rw [(move y hy).1, (rates y hy).1, Option.some_bind, agree _ (move y hy).2]
    obtain ⟨chain, hc, _⟩ := limitModel_eq_some_iff.mp limit
    rw [same]
    exact (limitValue_isSome_iff _).mpr ⟨chain, hc⟩

end QSym.Distribution.Atomic
