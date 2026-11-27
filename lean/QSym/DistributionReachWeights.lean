import QSym.DistributionAffineDomain

/-! A source formula for the cumulative weight of an enumerated path can be
certified by its initial value and its one-step multiplicative recurrence.
The source kernel continues to determine which paths are defined. -/
noncomputable section
namespace QSym.Distribution.Atomic
variable {ι α : Type}
open scoped Classical

/-- A weight at index `n` contains exactly the first `n` continuation factors. -/
def ReachWeights (r w : ℕ → Option ℝ) := w 0 = some 1 ∧ ∀ n, w (n+1) = Value.mul (w n) (r n)

theorem ReachWeights.unique {r w : ℕ → Option ℝ} (h : ReachWeights r w) (v : ℕ → ℝ)
    (rates : ∀ n, r n = some (v n)) (n : ℕ) : w n = some (reachWeight v Nat.succ n 0) := by
  have factors (k : ℕ) : reachWeight v Nat.succ k 0 = ∏ i ∈ Finset.range k, v i := by
    simp [reachWeight_prod, Nat.succ_iterate]
  induction n with
  | zero => exact h.1
  | succ n ih => rw [h.2, ih, rates, factors, factors, Finset.prod_range_succ]; rfl

/-- Consecutive ratios telescope wherever the source evaluates every ratio.
The potentials may be partial or negative away from this execution. -/
theorem ReachWeights.quotient (g : ℕ → Option ℝ)
    (present : ∀ n, (Value.mul (g (n+1)) (Value.inv (g n))).isSome = true) :
    ReachWeights (fun n => Value.mul (g (n+1)) (Value.inv (g n)))
      (fun n => Value.mul (g n) (Value.inv (g 0))) := by
  have nz (n : ℕ) : ∃ a, g n = some a ∧ a ≠ 0 := by
    have ok := present n
    cases h : g n with
    | none => cases h' : g (n+1) <;> simp [h, h', Value.mul, Value.inv] at ok
    | some a =>
      refine ⟨a, rfl, fun ha => ?_⟩
      subst a
      cases h' : g (n+1) <;> simp [h, h', Value.mul, Value.inv] at ok
  obtain ⟨a, h0, n0⟩ := nz 0
  constructor
  · simp [h0, Value.mul, Value.inv, n0]
  · intro n
    obtain ⟨b, hn, nn⟩ := nz n
    obtain ⟨c, hs, _⟩ := nz (n+1)
    simp [Value.mul, Value.inv, h0, hn, hs, n0, nn]
    field_simp; ring

private theorem follows_index (next : ι → Option ι) (index : ℕ → ι)
    (move : ∀ n, next (index n) = some (index (n+1))) (n j : ℕ) :
    followInput next n (index j) = some (index (j+n)) := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    simp only [followInput, move j, Option.some_bind, ih]
    congr 2; omega

/-- It suffices to check the weight recurrence for defined source paths.
An invalid emission or rate at a finite depth still fails the observation,
including after a zero continuation. The scalar sum enforces its own domain. -/
theorem CountableObservation.checked_weights {o : Option (D α) → Option ℝ} (obs : CountableObservation o)
    (swap : Bool) (s : ι → Option (D α)) (rate : ι → Option ℝ) (next : ι → Option ι) (index : ℕ → ι)
    (w : ℕ → Option ℝ) (move : ∀ n, next (index n) = some (index (n+1)))
    (weights : (∀ n, ∃ v, rate (index n) = some v ∧ 0 ≤ v) → ReachWeights (rate ∘ index) w) :
    let result := kernelValueAt (fun k z => affineRow swap (s z) (rate z) ((next z).bind k)) (index 0)
    o result = Binding.guardValue (Binding.definedValue result) (Summation.value norm (some fun n => Value.mul (w n) (o (s (index n))))) := by
  classical
  dsimp only
  rw [kernelValueAt_affine_order swap s rate next]
  let body := fun (k : ι → Option (D α)) z => affineRow false (s z) (rate z) ((next z).bind k)
  change o (kernelValueAt body (index 0)) = Binding.guardValue (Binding.definedValue (kernelValueAt body (index 0))) _
  cases value : kernelValueAt body (index 0) with
  | none => exact obs.finite.missing
  | some d =>
    have present : (kernelValueAt body (index 0)).isSome = true := by simp [value]
    have all := (affine_kernel_defined_iff false s rate next (index 0)).mp present
    have valid (n : ℕ) : HasAtomicPresentation (s (index n)) ∧ ∃ v, rate (index n) = some v ∧ 0 ≤ v := by
      obtain ⟨z, hz, ok⟩ := all n
      have path := follows_index next index move n 0
      simp only [Nat.zero_add] at path
      rw [path] at hz
      exact Option.some.inj hz ▸ ok
    choose v rates positive using (fun n => (valid n).2)
    have admit (n : ℕ) : Admissible (s (index n)) := by
      obtain ⟨m, e, he, hm⟩ := (HasAtomicPresentation.iff_model _).mp (valid n).1
      intro d eq; cases he.symm.trans eq; exact ⟨m, hm⟩
    have known := obs.indexed_kernel s rate next index v admit positive rates move (f := fun k => some (body k)) (fun _ => rfl)
    rw [functionValue_affine_kernel false s rate next (f := fun k => some (body k)) (fun _ => rfl)] at known
    change o (kernelValueAt body (index 0)) = _ at known
    rw [value] at known
    simp only [Binding.guardValue, Binding.definedValue, Option.isSome_some, ↓reduceIte]
    simpa only [(weights (fun n => (valid n).2)).unique v rates] using known

/-- On a telescoping path all factors between its initial and current
potential cancel. The guard retains the original kernel's exact domain. -/
theorem CountableObservation.checked_quotient {o : Option (D α) → Option ℝ} (obs : CountableObservation o)
    (swap : Bool) (s : ι → Option (D α)) (rate : ι → Option ℝ) (next : ι → Option ι) (index : ℕ → ι)
    (g : ℕ → Option ℝ) (move : ∀ n, next (index n) = some (index (n+1)))
    (ratio : ∀ n, rate (index n) = Value.mul (g (n+1)) (Value.inv (g n))) :
    let result := kernelValueAt (fun k z => affineRow swap (s z) (rate z) ((next z).bind k)) (index 0)
    o result = Binding.guardValue (Binding.definedValue result) (Summation.value norm (some fun n =>
      Value.mul (Value.mul (g n) (Value.inv (g 0))) (o (s (index n))))) := by
  apply obs.checked_weights swap s rate next index _ move
  intro valid
  have eq : rate ∘ index = fun n => Value.mul (g (n+1)) (Value.inv (g n)) := funext ratio
  rw [eq]
  apply ReachWeights.quotient
  intro n
  obtain ⟨v, hv, _⟩ := valid n
  rw [← ratio, hv]
  rfl

end QSym.Distribution.Atomic
