import QSym.DistributionAtomicSeries
import QSym.DistributionForwardReturn

/-! A state-dependent retry emits at the current state, then continues with
a state-dependent weight. A signed probe of its limit is the ordinary
absolutely convergent sum over that orbit. -/
noncomputable section
namespace QSym.Distribution.Atomic
open scoped ENNReal Classical
variable {ι α : Type}

/-- Each successive call tests exactly one more guard on the orbit of the
total state update. Guards at the same state may be visited repeatedly. -/
theorem followInput_guarded (step : ι → ι) (enabled : ι → Prop) {next : ι → Option ι}
    (transition : ∀ x, next x = if enabled x then some (step x) else none) (n : ℕ) (x : ι) :
    (followInput next n x).isSome ↔ ∀ i < n, enabled (step^[i] x) := by
  induction n generalizing x with
  | zero => simp [followInput]
  | succ n ih =>
    have split : (∀ i < n+1, enabled (step^[i] x)) ↔ enabled x ∧ ∀ i < n, enabled (step^[i] (step x)) := by
      constructor
      · intro all
        exact ⟨all 0 (Nat.zero_lt_succ _), fun i hi => all (i+1) (Nat.succ_lt_succ hi)⟩
      · rintro ⟨first, rest⟩ (_ | i) hi
        · exact first
        · exact rest i (Nat.lt_of_succ_lt_succ hi)
    rw [split]
    by_cases h : enabled x <;> simp [followInput, transition, h, ih]

theorem functionValue_forward_guarded (step : ι → ι) (enabled : ι → Prop) {next : ι → Option ι}
    (transition : ∀ x, next x = if enabled x then some (step x) else none)
    {f : (ι → Option (D α)) → Option (ι → Option (D α))}
    (source : ∀ k, f k = some (fun x => (next x).bind k)) :
    functionValue (some f) = some (fun x => if ∀ n, enabled (step^[n] x) then zeroValue else none) := by
  rw [functionValue_forward next source]
  apply congrArg some
  funext x
  have all : (∀ n, (followInput next n x).isSome) ↔ ∀ n, enabled (step^[n] x) :=
    ⟨fun h n => (followInput_guarded step enabled transition (n+1) x).mp (h (n+1)) n (Nat.lt_succ_self n),
     fun h n => (followInput_guarded step enabled transition n x).mpr (fun i _ => h i)⟩
  simp only [all]

/-- A unit-stride natural counter visits precisely the inputs at or above
its starting state. This applies to any guard on the current counter. -/
theorem functionValue_forward_nat_guard (enabled : ℕ → Prop) {next : ℕ → Option ℕ}
    (transition : ∀ x, next x = if enabled x then some (x+1) else none)
    {f : (ℕ → Option (D α)) → Option (ℕ → Option (D α))}
    (source : ∀ k, f k = some (fun x => (next x).bind k)) :
    functionValue (some f) = some (fun x => if ∀ y ≥ x, enabled y then zeroValue else none) := by
  rw [functionValue_forward_guarded Nat.succ enabled transition source]
  apply congrArg some
  funext x
  have iter (n : ℕ) : Nat.succ^[n] x = x+n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', ih]; rfl
  have range : (∀ n, enabled (Nat.succ^[n] x)) ↔ ∀ y ≥ x, enabled y := by
    simp only [iter]
    exact ⟨fun h y hy => by simpa only [Nat.add_sub_of_le hy] using h (y-x),
      fun h i => h (x+i) (Nat.le_add_right _ _)⟩
  simp only [range]

/-- Only the last failing input matters for a unit-stride counter. The
predicate may be arbitrary at every smaller input. -/
theorem functionValue_forward_last_failure (enabled : ℕ → Prop) {next : ℕ → Option ℕ} (last : ℕ)
    (fails : ¬ enabled last) (after : ∀ y > last, enabled y)
    (transition : ∀ x, next x = if enabled x then some (x+1) else none)
    {f : (ℕ → Option (D α)) → Option (ℕ → Option (D α))}
    (source : ∀ k, f k = some (fun x => (next x).bind k)) :
    functionValue (some f) = some (fun x => if last < x then zeroValue else none) := by
  rw [functionValue_forward_nat_guard enabled transition source]
  apply congrArg some
  funext x
  have safe : (∀ y ≥ x, enabled y) ↔ last < x :=
    ⟨fun h => lt_of_not_ge (fun le => fails (h last le)), fun h y le => after y (h.trans_le le)⟩
  by_cases h : last < x <;> simp [safe, h]

theorem functionValue_forward_cofinal_failure (enabled : ℕ → Prop) {next : ℕ → Option ℕ}
    (fails : ∀ x, ∃ y ≥ x, ¬ enabled y)
    (transition : ∀ x, next x = if enabled x then some (x+1) else none)
    {f : (ℕ → Option (D α)) → Option (ℕ → Option (D α))}
    (source : ∀ k, f k = some (fun x => (next x).bind k)) :
    functionValue (some f) = some (fun _ => none) := by
  rw [functionValue_forward_nat_guard enabled transition source]
  apply congrArg some
  funext x
  apply if_neg
  obtain ⟨y, hy, missing⟩ := fails x
  exact fun h => missing (h y hy)

theorem functionValue_forward_nat_puncture (hole : ℕ) {next : ℕ → Option ℕ}
    (transition : ∀ x, next x = if x = hole then none else some (x+1))
    {f : (ℕ → Option (D α)) → Option (ℕ → Option (D α))}
    (source : ∀ k, f k = some (fun x => (next x).bind k)) :
    functionValue (some f) = some (fun x => if hole < x then zeroValue else none) := by
  apply functionValue_forward_last_failure (· ≠ hole) hole (fun h => h rfl)
    (fun _ h => ne_of_gt h) _ source
  intro x
  by_cases h : x = hole <;> simp [transition, h]

def orbitBody (b : ι → Option (D α)) (r : ι → ℝ) (next : ι → ι)
    (k : ι → Option (D α)) (x : ι) : Option (D α) :=
  addValue (b x) (scaleValue (some (r x)) (k (next x)))

def orbitSeries (b : ι → Option (D α)) (r : ι → ℝ) (next : ι → ι) (x : ι) : Option (D α) :=
  sumNatValue (some (fun n => scaleValue (some (reachWeight r next n x)) (b (next^[n] x))))

private theorem stage_probe (b : ι → Option (D α)) (r : ι → ℝ) (next : ι → ι)
    (t : α → Option ℝ) (n : ℕ) (x : ι)
    (ok : ∀ i < n, (probe (b (next^[i] x)) t).isSome = true) :
    probe (iterateKernel (orbitBody b r next) n x) t =
      some (∑ i ∈ Finset.range n, reachWeight r next i x * (probe (b (next^[i] x)) t).getD 0) := by
  induction n generalizing x with
  | zero => simp [iterateKernel, probe, integrate]
  | succ n ih =>
    have first : probe (b x) t = some ((probe (b x) t).getD 0) := by
      have h := ok 0 (Nat.zero_lt_succ n)
      change (probe (b x) t).isSome = true at h
      cases e : probe (b x) t <;> simp_all
    have tail (i : ℕ) (hi : i<n) : (probe (b (next^[i] (next x))) t).isSome = true := by
      simpa only [Function.iterate_succ_apply] using ok (i+1) (Nat.succ_lt_succ hi)
    rw [iterateKernel, orbitBody, probe_add, probe_scale, ih (next x) tail, first, Finset.sum_range_succ']
    simp [Value.add, Value.mul, reachWeight, Function.iterate_succ_apply, Finset.mul_sum, mul_assoc, add_comm]

private theorem missing_stage (b : ι → Option (D α)) (r : ι → ℝ) (next : ι → ι)
    (t : α → Option ℝ) (n : ℕ) (x : ι) (missing : probe (b (next^[n] x)) t = none) :
    probe (iterateKernel (orbitBody b r next) (n+1) x) t = none := by
  induction n generalizing x with
  | zero =>
    change probe (b x) t = none at missing
    rw [iterateKernel, orbitBody, probe_add, missing]
    rfl
  | succ n ih =>
    rw [iterateKernel, orbitBody, probe_add, probe_scale, ih (next x) (by simpa only [Function.iterate_succ_apply] using missing)]
    cases probe (b x) t <;> rfl

theorem probe_orbit_increments (b : ι → Option (D α)) (r : ι → ℝ) (next : ι → ι) (x : ι) (t : α → Option ℝ) :
    probe (incrementSeries (fun n => iterateKernel (orbitBody b r next) n x)) t = probe (orbitSeries b r next x) t := by
  rw [probe_incrementSeries, orbitSeries, probe_nat_sum]
  by_cases defined : ∀ n : ℕ, (probe (b (next^[n] x)) t).isSome = true
  · congr 1
    congr 1
    funext n
    have stage (i : ℕ) := stage_probe b r next t i x (fun j _ => defined j)
    have leaf : probe (b (next^[n] x)) t = some ((probe (b (next^[n] x)) t).getD 0) := by
      have h := defined n
      cases e : probe (b (next^[n] x)) t <;> simp_all
    rw [stage, stage, Finset.sum_range_succ, probe_scale, leaf]
    simp only [Value.add, Value.mul, Option.getD_some, Option.some.injEq]
    ring
  · push_neg at defined
    obtain ⟨n, hn⟩ := defined
    have missing : probe (b (next^[n] x)) t = none := by simpa using hn
    trans none
    · apply Summation.undefined_term norm _ n
      rw [missing_stage b r next t n x missing]
      rfl
    · symm
      apply Summation.undefined_term norm _ n
      rw [probe_scale, missing]
      rfl

/-- A finite nonnegative seed at every reachable state certifies the source
fixed point. Only the reached seeds must be present and the reached rates nonnegative. -/
theorem orbit_limit_on (b : ι → Option (D α)) (r : ι → ℝ) (next : ι → ι) (m : Kernel ι α) (states : Set ι)
    (closed : Set.MapsTo next states states) (seed : ∀ x ∈ states, ∃ d, b x = some d ∧ Presents d (m x))
    (rate : ∀ x ∈ states, 0 ≤ r x) {x : ι} (hx : x ∈ states) :
    kernelModelAt (orbitBody b r next) x = some ((kernelStep m (fun a => ENNReal.ofReal (r a)) next).lfp x) := by
  apply kernelModelAt_on _ m _ next states closed _ hx
  intro a ha k d v hk hd
  obtain ⟨e, he, hp⟩ := seed a ha
  refine ⟨.add e (.scale (r a) d), by rw [orbitBody, he, hk]; rfl, hp.1.add (hd.1.scale (rate a ha)), ?_⟩
  exact (visited_add _ _).trans (congrArg₂ (· ∪ ·) hp.2 ((visited_scale _ _).trans hd.2))

theorem probe_kernel_orbit {b : ι → Option (D α)} {r : ι → ℝ} {next : ι → ι} {x : ι} {m : Model α}
    (h : kernelModelAt (orbitBody b r next) x = some m) (t : α → Option ℝ) :
    probe (kernelSeriesAt (orbitBody b r next) x) t = probe (orbitSeries b r next x) t := by
  rw [kernelSeriesAt_of_limit h, probe_orbit_increments]

end QSym.Distribution.Atomic
