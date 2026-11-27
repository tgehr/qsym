import QSym.DistributionAtomicMoment
import QSym.AxiomCheck

noncomputable section
open scoped ENNReal
open QSym.Distribution QSym.Distribution.Atomic

namespace AtomicKernelTest

private def half := ENNReal.ofReal (1/2 : ℝ)

private theorem half_eq : half = (1/2 : ℝ≥0∞) := by
  rw [half, ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2)]
  norm_num

private theorem succ_iterate_zero (n : ℕ) : Nat.succ^[n] 0 = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih]

private def seed (i : ℕ) : Model ℕ := (fun y => half * atom i y, {i})

-- Emit the current counter with weight 1/2 and otherwise increment and retry.
private def walk (k : ℕ → Option (D ℕ)) (i : ℕ) : Option (D ℕ) :=
  addValue (scaleValue (some (1/2)) (diracValue (some i))) (scaleValue (some (1/2)) (k i.succ))

private theorem walk_step (i : ℕ) (k : ℕ → Option (D ℕ)) (d : D ℕ) (m : Model ℕ)
    (h : k i.succ = some d) (hd : Presents d m) :
    ∃ e, walk k i = some e ∧ Presents e (strictRetryStep (seed i) half m) := by
  have hpos : 0 ≤ (1/2 : ℝ) := by norm_num
  refine ⟨.add (.scale (1/2) (.dirac i)) (.scale (1/2) d), by simp [walk, h, scaleValue, diracValue, addValue], ?_, ?_⟩
  · exact ((Represents.dirac i).scale hpos).add (hd.1.scale hpos)
  · simp [strictRetryStep, seed, hd.2]

theorem walk_limit (i : ℕ) :
    kernelModelAt walk i = some ((kernelStep seed (fun _ => half) Nat.succ).lfp i) :=
  kernelModelAt_on walk seed (fun _ => half) Nat.succ Set.univ (fun _ _ => Set.mem_univ _)
    (fun x _ => walk_step x) (Set.mem_univ i)

theorem walk_weight (j : ℕ) :
    ((kernelStep seed (fun _ => half) Nat.succ).lfp 0).1 j = (1/2 : ℝ≥0∞)^(j+1) := by
  rw [kernel_lfp_weight, tsum_eq_single j]
  · simp [reachWeight_const, seed, atom, succ_iterate_zero, half_eq, pow_succ]
  · intro i hi
    simp [seed, atom, succ_iterate_zero, Ne.symm hi]

theorem walk_visits (j : ℕ) : j ∈ ((kernelStep seed (fun _ => half) Nat.succ).lfp 0).2 := by
  rw [kernel_lfp_visits]
  exact ⟨j, by simp [seed, succ_iterate_zero]⟩

-- A zero recursive coefficient suppresses later weights. Probes still visit them.
theorem zero_weight_continuation :
    ((kernelStep seed (fun _ => 0) Nat.succ).lfp 0).1 1 = 0 ∧
    1 ∈ ((kernelStep seed (fun _ => 0) Nat.succ).lfp 0).2 := by
  constructor
  · rw [kernel_lfp_weight]
    apply ENNReal.tsum_eq_zero.mpr
    intro n
    cases n <;> simp [reachWeight, seed, atom]
  · rw [kernel_lfp_visits]
    exact ⟨1, by simp [seed]⟩

private def partialWalk (k : ℕ → Option (D ℕ)) (i : ℕ) :=
  if i = 0 then none else walk k i

theorem partial_walk_positive (i : ℕ) (hi : 0 < i) :
    kernelModelAt partialWalk i = some ((kernelStep seed (fun _ => half) Nat.succ).lfp i) := by
  apply kernelModelAt_on partialWalk seed (fun _ => half) Nat.succ (Set.Ioi 0)
    (fun x _ => Nat.zero_lt_succ x) _ hi
  intro x hx k d m hk hd
  simpa [partialWalk, ne_of_gt (Set.mem_Ioi.mp hx)] using walk_step x k d m hk hd

theorem partial_walk_zero : kernelModelAt partialWalk 0 = none :=
  limitModel_missing (n := 1) (by rfl)

private def emission (i : ℕ) := scaleValue (some (1/2)) (diracValue (some i))

-- This checks the signed scalar series of the actual recursive source, beyond
-- the weight of each atom considered separately.
theorem walk_all_probes (t : ℕ → Option ℝ) :
    probe (kernelSeriesAt walk 0) t = QSym.Summation.value norm
      (some (fun n : ℕ => QSym.Value.mul (some ((1/2 : ℝ)^(n+1))) (t n))) := by
  have h := probe_kernel_orbit (b := emission) (r := fun _ => 1/2) (next := Nat.succ) (walk_limit 0) t
  change probe (kernelSeriesAt (orbitBody emission (fun _ => 1/2) Nat.succ) 0) t = _
  rw [h, orbitSeries, probe_nat_sum]
  congr 1
  congr 1
  funext n
  rw [probe_scale, reachWeight_const, succ_iterate_zero, emission, probe_scale, pow_succ]
  change QSym.Value.mul _ (QSym.Value.mul _ (t n)) = _
  cases t n <;> simp [QSym.Value.mul, mul_assoc]

private theorem half_geometric (r : ℝ) (hr : ‖r‖ < 1) :
    QSym.Summation.value norm (some (fun n : ℕ => some ((1/2 : ℝ)*r^n))) = some ((1/2)*(1-r)⁻¹) := by
  have h := (hasSum_geometric_of_norm_lt_one hr).mul_left (1/2 : ℝ)
  exact QSym.Summation.of_hasSum norm _ _ _ (fun _ => rfl) h.summable.norm h

theorem walk_mass : massValue (kernelSeriesAt walk 0) = some 1 := by
  change probe _ (fun _ => some 1) = _
  rw [walk_all_probes]
  have row (n : ℕ) : QSym.Value.mul (some ((1/2 : ℝ)^(n+1))) (some 1) = some ((1/2)*(1/2)^n) := by
    simp [QSym.Value.mul, pow_succ, mul_comm]
  simp only [row]
  rw [half_geometric _ (by norm_num [Real.norm_eq_abs])]
  norm_num

theorem walk_alternating : probe (kernelSeriesAt walk 0) (fun n => some ((-1 : ℝ)^n)) = some (1/3) := by
  rw [walk_all_probes]
  have row (n : ℕ) : QSym.Value.mul (some ((1/2 : ℝ)^(n+1))) (some ((-1 : ℝ)^n)) =
      some ((1/2)*(-1/2)^n) := by
    rw [show (-1/2 : ℝ) = (1/2)*(-1) by norm_num, mul_pow, pow_succ]
    simp [QSym.Value.mul, mul_comm, mul_left_comm, mul_assoc]
  simp only [row]
  rw [half_geometric _ (by norm_num [Real.norm_eq_abs])]
  norm_num

private theorem emission_limit (r : ℕ → ℝ) (hr : ∀ n, 0 ≤ r n) :
    kernelModelAt (orbitBody emission r Nat.succ) 0 =
      some ((kernelStep seed (fun n => ENNReal.ofReal (r n)) Nat.succ).lfp 0) := by
  apply orbit_limit_on emission r Nat.succ seed Set.univ (fun _ _ => Set.mem_univ _) _ (fun i _ => hr i) (Set.mem_univ _)
  intro i _
  exact ⟨_, rfl, (Represents.dirac i).scale (r := 1/2) (by norm_num), by simp [seed]⟩

theorem missing_after_zero :
    probe (kernelSeriesAt (orbitBody emission (fun _ => 0) Nat.succ) 0) (fun n => if n=1 then none else some 0) = none := by
  rw [probe_kernel_orbit (emission_limit _ (fun _ => le_rfl)), orbitSeries, probe_nat_sum]
  apply QSym.Summation.undefined_term norm _ 1
  rfl

theorem changing_rates :
    let r : ℕ → ℝ := fun i => if i=0 then 1/2 else 1/3
    probe (kernelSeriesAt (orbitBody emission r Nat.succ) 0) (fun n => some (if n=2 then 1 else 0)) = some (1/12) := by
  intro r
  have hr (i : ℕ) : 0 ≤ r i := by dsimp [r]; split <;> norm_num
  rw [probe_kernel_orbit (emission_limit r hr), orbitSeries, probe_nat_sum]
  have row (n : ℕ) : probe (scaleValue (some (reachWeight r Nat.succ n 0)) (emission (Nat.succ^[n] 0)))
      (fun i => some (if i=2 then 1 else 0)) = (if n=2 then some (1/12) else some 0) := by
    rw [probe_scale, succ_iterate_zero, emission, probe_scale]
    by_cases h : n=2
    · subst n; norm_num [reachWeight, r, probe, diracValue, integrate, QSym.Value.mul]
    · simp [h, probe, diracValue, integrate, QSym.Value.mul]
  simp_rw [row]
  exact QSym.Summation.delta norm norm_zero _ _

private def shiftCounter (d : D ℕ) : Option (D ℕ) :=
  addValue (emission 0) (scaleValue (some (1/2)) (bindValue (some d) (some (fun i => diracValue (some i.succ)))))

theorem shifted_counter {o : Option (D ℕ) → Option ℝ} (h : CountableObservation o) :
    o (fixedValue (some shiftCounter)) = o (orbitSeries emission (fun _ => 1/2) Nat.succ 0) := by
  apply h.forward_orbit (Transport.bind (fun i : ℕ => diracValue (some i.succ))) emission (1/2)
    (by norm_num) Nat.succ seed Set.univ (fun _ _ => Set.mem_univ _) _ _ (Set.mem_univ 0) _ (fun _ => rfl)
  · intro i _
    exact ⟨_, rfl, (Represents.dirac i).scale (r := 1/2) (by norm_num), by simp [seed]⟩
  · intro i _; rfl
  · apply (Set.infinite_univ : (Set.univ : Set ℕ).Infinite).mono
    intro n _
    exact Set.mem_iUnion.mpr ⟨n, by simp [seed, succ_iterate_zero]⟩

theorem shifted_counter_mass : massValue (fixedValue (some shiftCounter)) = some 1 := by
  rw [shifted_counter CountableObservation.mass]
  have e := probe_kernel_orbit (b := emission) (r := fun _ => 1/2) (next := Nat.succ) (walk_limit 0) (fun _ => some 1)
  exact e.symm.trans walk_mass

-- The two visits repeat forever, so a proof of infinitely many distinct
-- visited atoms is impossible. The fixed point can still use the orbit.
private def flipBody (r : ℝ) (d : D Bool) : Option (D Bool) :=
  addValue (diracValue (some false))
    (scaleValue (some r) (bindValue (some d) (some fun b => diracValue (some (!b)))))

private theorem flip_orbit {o : Option (D Bool) → Option ℝ} (h : CountableObservation o) (r : ℝ) (hr : 0 ≤ r) :
    o (fixedValue (some (flipBody r))) = o (orbitSeries (fun b => diracValue (some b)) (fun _ => r) Bool.not false) := by
  exact h.forward_orbit_on (Transport.bind (fun b => diracValue (some (!b)))) _ r hr Bool.not
    (fun b => (atom b, {b})) Set.univ (fun _ _ => Set.mem_univ _)
    (fun b _ => ⟨_, rfl, Represents.dirac b, visited_dirac b⟩) (fun _ _ => rfl) (Set.mem_univ false) (fun _ => rfl)

theorem flip_mass : massValue (fixedValue (some (flipBody (1/2)))) = some 2 := by
  rw [flip_orbit CountableObservation.mass _ (by norm_num), orbitSeries, CountableObservation.mass.natSum]
  simp only [reachWeight_const, mass_scaleValue, mass_dirac, QSym.Value.mul, mul_one]
  rw [QSym.Summation.geometric]
  norm_num

theorem flip_missing_after_zero :
    massValue (weightValue (some (fun b => if b then none else some 1)) (fixedValue (some (flipBody 0)))) = none := by
  let o := fun d => massValue (weightValue (some (fun b : Bool => if b then none else some 1)) d)
  have obs : CountableObservation o := CountableObservation.mass.weight _
  change o _ = _
  rw [flip_orbit obs 0 le_rfl, orbitSeries, obs.natSum]
  exact QSym.Summation.undefined_term norm _ 1 rfl

-- Moving the recursive call to the other state is equivalent at the level of
-- distributions, including when a missing observer only sees a zero-weight visit.
private def flipFunction (r : ℝ) :=
  functionValue (some (fun k => some (fun b : Bool =>
    addValue (diracValue (some b)) (scaleValue (some r) (k (!b))))))

theorem flip_function (r : ℝ) : (flipFunction r).bind (· false) = fixedValue (some (flipBody r)) := by
  let row := fun b : Bool => fun d : D Bool => addValue (diracValue (some b))
    (scaleValue (some r) (bindValue (some d) (some fun z => diracValue (some (!z)))))
  have h := (Transport.bind (fun z : Bool => diracValue (some (!z)))).functionValue_fixed
    (fun b => diracValue (some b)) (some r) Bool.not (fun _ => rfl)
    (f := fun k => some (fun b => addValue (diracValue (some b)) (scaleValue (some r) (k (!b)))))
    (fun _ => rfl) (row := row) (fun _ _ => rfl)
  exact congrArg (fun v : Option (Bool → Option (D Bool)) => v.bind (· false)) h

theorem flip_function_missing_after_zero :
    massValue (weightValue (some (fun b => if b then none else some 1)) ((flipFunction 0).bind (· false))) = none :=
  by rw [flip_function]; exact flip_missing_after_zero

-- The transition fails at 2. Starting above 2 never encounters the hole,
-- while starting at 0 encounters it after two successful calls.
private def stopAtTwo (n : ℕ) : Option ℕ := if n = 2 then none else some (n+1)
private def forward := functionValue (α := ℝ) (some (fun k => some fun n => (stopAtTwo n).bind k))

theorem forward_from_zero : forward.bind (· 0) = none := by
  classical
  unfold forward
  rw [functionValue_forward stopAtTwo (fun _ => rfl)]
  change (if ∀ n, (followInput stopAtTwo n 0).isSome then _ else _) = _
  apply if_neg
  intro h
  exact Bool.noConfusion (h 3)

theorem forward_above_hole (x : ℕ) (hx : 2 < x) : forward.bind (· x) = zeroValue := by
  classical
  unfold forward
  rw [functionValue_forward stopAtTwo (fun _ => rfl)]
  change (if ∀ n, (followInput stopAtTwo n x).isSome then _ else _) = _
  apply if_pos
  intro n
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    simpa [followInput, stopAtTwo, Nat.ne_of_gt hx] using ih (x+1) (Nat.lt_succ_of_lt hx)

-- Computing the whole domain also covers every starting point in one theorem.
theorem forward_cut : forward = some (fun x => if 2 < x then zeroValue else none) :=
  functionValue_forward_nat_puncture 2 (next := stopAtTwo) (fun _ => rfl) (fun _ => rfl)

private def boundedFlip (limit : ℕ) (s : ℕ × Bool) : Option (ℕ × Bool) :=
  if s.1 < limit then some (s.1 + 3, !s.2) else none

theorem bounded_flip (limit : ℕ) :
    functionValue (some (fun k => some (fun s => (boundedFlip limit s).bind k))) =
      some (fun _ => (none : Option (D ℝ))) := by
  apply functionValue_forward_bounded (boundedFlip limit) Prod.fst limit _ (fun _ => rfl)
  intro x y h
  by_cases live : x.1 < limit
  · simp [boundedFlip, live] at h
    subst y
    exact ⟨Nat.lt_add_of_pos_right (by decide), live.le⟩
  · simp [boundedFlip, live] at h

private def hitTwo (d : Option (D ℝ)) : QSym.Recursion.Program ℕ (D ℝ) (D ℝ) :=
  .branch (.constant (fun i => some (decide (i = 2)))) (.constant (fun _ => d))
    (.call (.constant (fun i => some (i+1))))

theorem returns_at_two (d : Option (D ℝ)) : programValueAt (hitTwo d) 0 = d :=
  (ForwardTrace.step (y := 1) (fun _ => rfl) (ForwardTrace.step (y := 2) (fun _ => rfl)
    (ForwardTrace.stop (fun _ => rfl)))).value

theorem passes_two (d : Option (D ℝ)) {x : ℕ} (hx : 2 < x) : programValueAt (hitTwo d) x = zeroValue := by
  apply programValueAt_silent _ {i | 2 < i} _ hx
  intro y hy
  have h : 2 < y := hy
  refine ⟨y+1, Nat.lt_succ_of_lt h, fun k => ?_⟩
  simp [hitTwo, QSym.Recursion.Program.eval, ne_of_gt h]

theorem first_return_at_or_above (d : ℕ → Option (D ℝ)) (cut : ℕ) :
    functionValue (some (fun k => some (fun x => returnChoice false (some (decide (x < cut))) (d x) (k (x+1))))) =
      some (fun x => if x ≤ cut then d cut else d x) :=
  functionValue_forward_cut false true cut _ d (fun _ h => by simp [h]) (by simp)
    (fun _ h => by simp [Nat.not_lt.mpr h.le]) (fun _ => rfl)

theorem first_return_exact (d : ℕ → Option (D ℝ)) (cut : ℕ) :
    functionValue (some (fun k => some (fun x => returnChoice true (some (decide (x = cut))) (d x) (k (x+1))))) =
      some (fun x => if x ≤ cut then d cut else zeroValue) :=
  functionValue_forward_cut true false cut _ d (fun _ h => by simp [ne_of_lt h]) (by simp)
    (fun _ h => by simp [ne_of_gt h]) (fun _ => rfl)

theorem missing_threshold (d : ℕ → Option (D ℝ)) :
    functionValue (some (fun k => some (fun x => returnChoice false (counterComparison true false none x) (d x) (k (x+1))))) =
      some (fun _ => (none : Option (D ℝ))) := by
  rw [functionValue_forward_comparison false true false none 1 rfl d (fun _ => rfl)]
  rfl

theorem inclusive_threshold (d : ℕ → Option (D ℝ)) (cap : ℕ) :
    functionValue (some (fun k => some (fun x => returnChoice false (counterComparison true false (some cap) x) (d x) (k (x+1))))) =
      some (fun x => if x ≤ cap then d (cap+1) else d x) := by
  rw [functionValue_forward_comparison false true false (some cap) 1 rfl d (fun _ => rfl)]
  apply congrArg some
  funext x
  by_cases h : x ≤ cap <;> simp [returnChoice, counterComparison, comparisonCut, QSym.Functions.addN, QSym.Functions.leN,
    QSym.Function2.apply, QSym.Binding.conditionalValue, h]

theorem overshoots_boundary : crossingCounter 5 2 0 = 6 := by decide
theorem hits_boundary : crossingCounter 5 2 1 = 5 := by decide
theorem already_above : crossingCounter 5 3 11 = 11 := crossingCounter_of_ge 3 (by decide) (by decide)

private def pointFive (k : ℕ → Option (D ℕ)) : Option (ℕ → Option (D ℕ)) :=
  some (fun x => if x = 5 then none else k (x+2))

theorem skips_missing_point : (functionValue (some pointFive)).bind (· 0) = zeroValue := by
  rw [functionValue_forward_singleton (f := pointFive) 5 2 (by decide) (fun _ => none) (fun _ => rfl)]
  change QSym.Binding.conditionalValue (pointInput (some 5) 2 0) none zeroValue = _
  rw [pointInput_eq _ _ _ (by decide)]
  norm_num [reachesPoint_iff _ _ _ (by decide : 0 < 2), QSym.Binding.conditionalValue]

theorem visits_missing_point : (functionValue (some pointFive)).bind (· 1) = none := by
  rw [functionValue_forward_singleton (f := pointFive) 5 2 (by decide) (fun _ => none) (fun _ => rfl)]
  change QSym.Binding.conditionalValue (pointInput (some 5) 2 1) none zeroValue = _
  rw [pointInput_eq _ _ _ (by decide)]
  norm_num [reachesPoint_iff _ _ _ (by decide : 0 < 2), QSym.Binding.conditionalValue]

#qsym_check_axioms reduce_forward_point
#qsym_check_axioms reduce_forward_point_hole
#qsym_check_axioms skips_missing_point
#qsym_check_axioms visits_missing_point
#qsym_check_axioms functionValue_forward_crossing
#qsym_check_axioms reduce_forward_stride_comparison
#qsym_check_axioms overshoots_boundary
#qsym_check_axioms hits_boundary
#qsym_check_axioms already_above
#qsym_check_axioms missing_threshold
#qsym_check_axioms inclusive_threshold
#qsym_check_axioms reduce_forward_comparison
#qsym_check_axioms first_return_at_or_above
#qsym_check_axioms first_return_exact
#qsym_check_axioms reduce_forward_cut
#qsym_check_axioms returns_at_two
#qsym_check_axioms passes_two
#qsym_check_axioms functionValue_forward_return
#qsym_check_axioms reduce_forward_return
#qsym_check_axioms bounded_flip
#qsym_check_axioms functionValue_forward_bounded
#qsym_check_axioms reduce_forward_bounded
#qsym_check_axioms followInput_guarded
#qsym_check_axioms functionValue_forward_guarded
#qsym_check_axioms functionValue_forward_nat_guard
#qsym_check_axioms functionValue_forward_last_failure
#qsym_check_axioms functionValue_forward_cofinal_failure
#qsym_check_axioms forward_cut
#qsym_check_axioms functionValue_forward
#qsym_check_axioms functionValue_forward_total
#qsym_check_axioms functionValue_forward_wellFounded
#qsym_check_axioms functionValue_forward_sub
#qsym_check_axioms functionValue_forward_fails
#qsym_check_axioms functionValue_forward_constant
#qsym_check_axioms forward_from_zero
#qsym_check_axioms forward_above_hole
#qsym_check_axioms functionValue_strict
#qsym_check_axioms Transport.kernelValueAt_fixed
#qsym_check_axioms Transport.functionValue_fixed
#qsym_check_axioms functionValue_shift
#qsym_check_axioms flip_function_missing_after_zero
#qsym_check_axioms probe_realizeChain_limit
#qsym_check_axioms flip_mass
#qsym_check_axioms flip_missing_after_zero
#qsym_check_axioms CountableObservation.forward_orbit
#qsym_check_axioms shifted_counter
#qsym_check_axioms shifted_counter_mass
#qsym_check_axioms orbit_limit_on
#qsym_check_axioms probe_kernel_orbit
#qsym_check_axioms walk_all_probes
#qsym_check_axioms QSym.GeometricMoments.evaluate
#qsym_check_axioms nat_shift_polynomial
#qsym_check_axioms nat_shift_mass
#qsym_check_axioms CountableObservation.nat_shift
#qsym_check_axioms CountableObservation.nat_shift_factored
#qsym_check_axioms walk_mass
#qsym_check_axioms walk_alternating
#qsym_check_axioms missing_after_zero
#qsym_check_axioms changing_rates
#qsym_check_axioms kernel_continuous
#qsym_check_axioms reachWeight_prod
#qsym_check_axioms kernel_lfp_weight
#qsym_check_axioms kernel_lfp_visits
#qsym_check_axioms kernelModelAt_on
#qsym_check_axioms kernelValueAt_pointwise
#qsym_check_axioms functionValue_local
#qsym_check_axioms functionValue_unit
#qsym_check_axioms functionValue_unit_strict
#qsym_check_axioms functionValue_local_source
#qsym_check_axioms complete_stabilizes
#qsym_check_axioms localValue_const
#qsym_check_axioms localValue_strict
#qsym_check_axioms localValue_choice
#qsym_check_axioms localValue_seq
#qsym_check_axioms localValue_conditional
#qsym_check_axioms localValue_guard
#qsym_check_axioms walk_limit
#qsym_check_axioms walk_weight
#qsym_check_axioms walk_visits
#qsym_check_axioms zero_weight_continuation
#qsym_check_axioms partial_walk_positive
#qsym_check_axioms partial_walk_zero
end AtomicKernelTest
