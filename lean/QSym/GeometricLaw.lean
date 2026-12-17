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

private theorem counter_iterate (a stride i : ℕ) :
    (fun x => x+stride)^[i] a = a+i*stride := by
  induction i with
  | zero => simp
  | succ i ih => simp [Function.iterate_succ_apply', ih, Nat.add_mul, Nat.add_assoc]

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

/-- A recursive call that shifts the output on its way back. -/
theorem geometric_fixed (p q : ℚ) (a stride : ℕ) (left : Bool)
    (hp : 0 ≤ p) (hq : 0 ≤ q) :
    TotalEq (fixedValue (some (shiftBody true left (some p) (some q) (some a) stride)))
      (seriesD fun i => ((p:ℝ) * (q:ℝ)^i) •ᵐ δᵐ (a+i*stride)) := by
  apply geometric_return (Transport.bind (shiftKernel left stride)) (fun i => a+i*stride)
    (by exact_mod_cast hp) (by exact_mod_cast hq)
  · intro i
    change diracValue (shiftInput left stride (a+i*stride)) = _
    rw [shiftInput_add, Nat.add_mul, Nat.one_mul, ← Nat.add_assoc]
    rfl
  · intro d
    simp only [Nat.zero_mul, Nat.add_zero]
    rfl

/-- The real carrier uses graph-aware binding. It agrees with a point
shift on atoms even though it need not have the same presentation on a
density. Negative and fractional steps work without a rounding operation. -/
theorem geometric_real (p q a k : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q)
    {f : D ℝ → Option (D ℝ)}
    (body : ∀ d, f d = addValue (some (p •ᵐ δᵐ a))
      (scaleValue (some q) (GraphFibre.realBindValue (some d)
        (some fun x => some (.dirac (x+k)))))) :
    TotalEq (fixedValue (some f)) (seriesD fun i => (p * q^i) •ᵐ δᵐ (a+k*i)) := by
  apply geometric_return (Transport.realBind (fun x => some (.dirac (x+k)))) (fun i => a+k*i) hp hq
  · intro i
    change some (.dirac (a+k*(i:ℝ)+k) : D ℝ) = some (.dirac (a+k*↑(i+1)))
    congr 2
    push_cast
    ring
  · simpa only [Nat.cast_zero, mul_zero, add_zero] using body

#qsym_check_axioms geometric_real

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

/-- A natural counter observed as a real. Keep the strict conversion operations
of the scalar language in the input and use ordinary coercions in the law. -/
theorem geometric_while_real (p q : ℚ) (a stride : ℕ) (left : Bool)
    (hp : 0 ≤ p) (hq : 0 ≤ q) :
    TotalEq ((functionValue (some fun k : ℕ → Option (D ℝ) => some fun x =>
      addValue (scaleValue (some p) (diracValue (Functions.castQR.apply
        (Functions.castZQ.apply (Functions.castNZ.apply (some x))))))
        (scaleValue (some q) ((shiftInput left stride x).bind k)))).bind (· a))
      (seriesD fun i => ((p:ℝ) * (q:ℝ)^i) •ᵐ δᵐ ((a+i*stride:ℕ):ℝ)) := by
  let next := fun i : ℕ => i+stride
  have shift (i : ℕ) : next^[i] a = a+i*stride := counter_iterate a stride i
  simp_rw [← shift]
  apply geometric_kernel next (fun i => (i:ℝ)) a (by exact_mod_cast hp) (by exact_mod_cast hq)
  intro k
  simp [shiftInput_add, Functions.castNZ, Functions.castZQ, Functions.castQR, Function1.apply,
    next, diracValue, scaleValue]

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

/-- Check a proposed simplification of every summand before replacing the series. -/
theorem geometric_raw {d : Option (D α)} {p q : ℝ} {x : ℕ → α}
    (law : TotalEq d (seriesD fun i => (p * q^i) •ᵐ δᵐ (x i)))
    {out : ℕ → D α} (row : ∀ i, (p * q^i) •ᵐ δᵐ (x i) = out i) :
    TotalEq d (seriesD out) :=
  (funext row) ▸ law

theorem geometric_conditioned {d : Option (D α)} {p q : ℝ} {x : ℕ → α}
    (law : TotalEq d (seriesD fun i => (p * q^i) •ᵐ δᵐ (x i)))
    (hp : 0 < p) (hq : 0 ≤ q) (contract : q < 1)
    {out : ℕ → D α} (row : ∀ i, ((1-q) * q^i) •ᵐ δᵐ (x i) = out i) :
    Normalized d (seriesD out) :=
  (funext row) ▸ geometric_normalize law hp hq contract

/-- The expected score of a geometric orbit is closed when the score is affine
in the visit number. The initial weight cancels on normalization. -/
theorem geometric_mean {d : Option (D α)} {p q : ℝ} {x : ℕ → α}
    (law : TotalEq d (seriesD fun i => (p * q^i) •ᵐ δᵐ (x i)))
    (hp : 0 < p) (hq : 0 ≤ q) (contract : q < 1) (a k : ℝ)
    {score : α → ℝ} {value : ℝ} (row : ∀ i, score (x i) = a + k*i)
    (computed : a + k*q/(1-q) = value) : ConditionalMean d score value := by
  apply (geometric_normalize law hp hq contract).mean
  have normLt : ‖q‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_nonneg hq]
  have series := ((hasSum_geometric_of_norm_lt_one normLt).mul_left ((1-q)*a)).add
    ((hasSum_coe_mul_geometric_of_norm_lt_one normLt).mul_left ((1-q)*k))
  change probe _ _ = _
  rw [seriesD, probe_nat_sum]
  have gap := sub_pos.mpr contract
  rw [← computed, show a + k*q/(1-q) =
    (1-q)*a*(1-q)⁻¹ + (1-q)*k*(q/(1-q)^2) by field_simp; ring]
  refine Summation.of_hasSum _ _ _ _ ?_ series.summable.norm series
  intro i
  change some ((1-q)*q^i * score (x i)) = some ((1-q)*a*q^i + (1-q)*k*(i*q^i))
  rw [row]
  congr 1
  ring

macro "qsym_geometric_law " a:term:arg k:term:arg term:term : tactic => `(tactic| (
  first
  | refine geometric_conditioned $term (by norm_num) (by norm_num) (by norm_num) ?_
  | refine geometric_raw $term ?_
  | refine geometric_mean $term (by norm_num) (by norm_num) (by norm_num) $a $k ?_ (by norm_num)
  intro i
  norm_num [pow_succ] <;> (try apply And.intro) <;> ring
))

/-- Check the seed, ratio, origin and stride against the evaluated binder.
Both orders of adding the stride are supported. The requested relation
determines whether the reported weights must be normalized. -/
macro "qsym_geometric " p:term:arg q:term:arg a:term:arg k:term:arg : tactic => `(tactic| (
  first
  | qsym_geometric_law $a $k (geometric_fixed $p $q $a $k false (by decide) (by decide))
  | qsym_geometric_law $a $k (geometric_fixed $p $q $a $k true (by decide) (by decide))
  | qsym_geometric_law $a $k (geometric_while_real $p $q $a $k false (by decide) (by decide))
  | qsym_geometric_law $a $k (geometric_while_real $p $q $a $k true (by decide) (by decide))
))


macro "qsym_geometric_real " p:term:arg q:term:arg a:term:arg k:term:arg : tactic => `(tactic| (
  qsym_uniform_eval
  qsym_geometric_law $a $k (geometric_real $p $q $a $k (by norm_num) (by norm_num) (by
    intro d
    norm_num [Function1.apply, Functions.castQR, Functions.castZQ, Functions.castNZ,
      scaleValue, Value.add, add_comm]))
))

end QSym.Distribution
