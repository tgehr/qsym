import QSym.Collected
import QSym.UniformLaw
import QSym.DistributionAtomicShift
import QSym.DistributionWeightObservation

/-! Terminal observations of a deterministic orbit with geometric weights.
The equality includes the domain of every scalar pairing. It does not
identify the underlying presentations or replace a fixed point inside a bind. -/
noncomputable section
namespace QSym.Distribution
open Atomic

/-- Sum countably many presentations over the natural numbers, starting at zero. -/
def seriesD (term : ℕ → D α) : Option (D α) :=
  sumNatValue (some fun i => some (term i))

/-- A seed of weight `p` and continuation rate `q` produce one term per visit.
No injectivity, positivity of the stride or contraction is needed to compare
the two partial integrals. -/
theorem geometric_orbit (step : ι → ι) (point : ι → α) (start : ι)
    {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    TotalEq (kernelValueAt (orbitBody (fun x => some (p •ᵐ δᵐ (point x))) (fun _ => q) step) start)
      (seriesD fun i => (p * q^i) •ᵐ δᵐ (point (step^[i] start))) := by
  let b := fun x => some (p •ᵐ δᵐ (point x))
  let m : Kernel ι α := fun x => (fun a => ENNReal.ofReal p * atom (point x) a, {point x})
  have seed (x : ι) (_ : x ∈ (Set.univ : Set ι)) : ∃ d, b x = some d ∧ Presents d (m x) :=
    ⟨_, rfl, (Represents.dirac (point x)).scale hp, by simp [m]⟩
  intro f
  let test := fun x => some (f x)
  have obs := CountableObservation.mass.weight (some test)
  rw [← mass_weight_test, ← mass_weight_test]
  refine (obs.kernel_orbit_on b (fun _ => q) step m Set.univ (fun _ _ => Set.mem_univ _)
    seed (fun _ _ => hq) (Set.mem_univ start)).trans ?_
  rw [orbitSeries, seriesD, obs.natSum, obs.natSum]
  congr 2
  funext i
  rw [reachWeight_const]
  change massValue (weightValue (some test)
    (scaleValue (some (q^i)) (scaleValue (some p) (some (.dirac _))))) =
      massValue (weightValue (some test) (scaleValue (some (p * q^i)) (some (.dirac _))))
  rw [obs.finite.scale, obs.finite.scale, obs.finite.scale]
  cases massValue (weightValue (some test) (some (.dirac (point (step^[i] start))))) <;>
    simp [Value.mul, mul_assoc, mul_left_comm, mul_comm]

/-- A single recursive outcome is transformed on return. For every
visit, the transformer only needs to agree on that visit's atom. -/
theorem geometric_return {push : Option (D α) → Option (D α)} (tr : Transport push)
    (x : ℕ → α) {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (move : ∀ i, push (some (.dirac (x i))) = some (.dirac (x (i+1))))
    {f : D α → Option (D α)}
    (body : ∀ d, f d = addValue (some (p •ᵐ δᵐ (x 0))) (scaleValue (some q) (push (some d)))) :
    TotalEq (fixedValue (some f)) (seriesD fun i => (p * q^i) •ᵐ δᵐ (x i)) := by
  let b := fun i => some (p •ᵐ δᵐ (x i))
  have advance (i : ℕ) (_ : i ∈ (Set.univ : Set ℕ)) : push (b i) = b (i+1) := by
    change push (scaleValue (some p) (some (.dirac (x i)))) = _
    rw [tr.scale, move]
    rfl
  rw [← tr.kernelValueAt_fixed b q Nat.succ Set.univ (fun _ _ => Set.mem_univ _)
    advance (Set.mem_univ 0) body]
  have index (i : ℕ) : Nat.succ^[i] 0 = i := by
    induction i with
    | zero => rfl
    | succ i ih => rw [Function.iterate_succ_apply', ih]
  simpa only [index] using geometric_orbit Nat.succ x 0 hp hq

/-- One strict recursive call at each step, emitting a point before that call. -/
theorem geometric_kernel (step : ι → ι) (point : ι → α) (start : ι)
    {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    {f : (ι → Option (D α)) → Option (ι → Option (D α))}
    (row : ∀ k, f k = some fun x => addValue (some (p •ᵐ δᵐ (point x)))
      (scaleValue (some q) (k (step x)))) :
    TotalEq ((functionValue (some f)).bind (· start))
      (seriesD fun i => (p * q^i) •ᵐ δᵐ (point (step^[i] start))) := by
  let prog : Recursion.Program ι (D α) (D α) :=
    .binary addValue (fun _ => rfl) add_none_right (.constant (fun x => some (p •ᵐ δᵐ (point x))))
      (.unary (scaleValue (some q)) (scale_none_right _) (.call (.constant (fun x => some (step x)))))
  rw [functionValue_strict prog f row (fun _ => rfl)]
  exact geometric_orbit step point start hp hq

/-- Nonzero survival mass suffices to cancel the overall scale. -/
theorem geometric_normalize {d : Option (D α)} {p q : ℝ} {x : ℕ → α}
    (law : TotalEq d (seriesD fun i => (p * q^i) •ᵐ δᵐ (x i)))
    (hp : 0 < p) (hq : 0 ≤ q) (contract : q < 1) :
    Normalized d (seriesD fun i => ((1-q) * q^i) •ᵐ δᵐ (x i)) := by
  let z := p * (1-q)⁻¹
  have gap := sub_pos.mpr contract
  refine ⟨z, mul_pos hp (inv_pos.mpr gap), ?_, ?_⟩
  · rw [law.mass, seriesD, mass_sumNatValue]
    change Summation.value norm (some (fun i : ℕ => Value.mul (some (p * q^i)) (some 1))) = _
    simp only [Value.mul_one_right]
    change Summation.value norm (some (fun i : ℕ => Value.mul (some p) (some (q^i)))) = _
    rw [SummationLinearity.scale_nonzero _ hp.ne', Summation.geometric, Real.norm_eq_abs, abs_of_nonneg hq, if_pos contract]
    rfl
  · intro f
    change probe (scaleValue (some z⁻¹) d) _ = probe (seriesD _) _
    rw [probe_scale, show probe d (fun x => some (f x)) = probe _ _ from law f]
    rw [seriesD, seriesD, probe_nat_sum, probe_nat_sum]
    rw [← SummationLinearity.scale_nonzero _ (inv_ne_zero (show z ≠ 0 from (mul_pos hp (inv_pos.mpr gap)).ne'))]
    congr 2
    funext i
    change some (z⁻¹ * (p * q^i * f (x i))) = some ((1-q) * q^i * f (x i))
    apply congrArg some
    dsimp [z]
    field_simp
    ring

end QSym.Distribution
