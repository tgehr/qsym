import QSym.DistributionPartialOrbit

/-! Enumerating the actual recursive inputs converts a scalar observation to
a countable sum. An undefined emission at any finite depth is still fatal,
including when an earlier continuation has zero weight. -/
noncomputable section
namespace QSym.Distribution.Atomic
variable {ι κ α : Type}
open scoped Classical

/-- Agreement after a change of state index at every finite round gives
equality of the entire reified distribution, including visited points. -/
theorem kernelValueAt_reindex (left : (ι → Option (D α)) → ι → Option (D α))
    (right : (κ → Option (D α)) → κ → Option (D α)) (index : κ → ι)
    (same : ∀ k l, (∀ j, k (index j) = l j) → ∀ j, left k (index j) = right l j) (j : κ) :
    kernelValueAt left (index j) = kernelValueAt right j := by
  have stages (n : ℕ) : ∀ i, iterateKernel left n (index i) = iterateKernel right n i := by
    induction n with
    | zero => exact fun _ => rfl
    | succ n ih => exact same _ _ ih
  exact congrArg limitValue (funext fun n => stages n j)

private theorem orbit_missing_emission (s : ι → Option (D α)) (r : ι → ℝ) (next : ι → ι)
    (n : ℕ) (x : ι) (absent : s (next^[n] x) = none) :
    iterateKernel (orbitBody s r next) (n+1) x = none := by
  induction n generalizing x with
  | zero => change s x = none at absent; change addValue (s x) _ = none; rw [absent]; rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply] at absent
    rw [iterateKernel, orbitBody, ih (next x) absent, scale_none_right, add_none_right]

/-- A presentation is required only if the emission at a reachable input
actually returns a value. A single missing emission invalidates both sides. -/
theorem CountableObservation.kernel_orbit_reachable {o : Option (D α) → Option ℝ} (h : CountableObservation o)
    (s : ι → Option (D α)) (r : ι → ℝ) (next : ι → ι) (x : ι)
    (admit : ∀ n : ℕ, Admissible (s (next^[n] x))) (nonneg : ∀ n : ℕ, 0 ≤ r (next^[n] x)) :
    o (kernelValueAt (orbitBody s r next) x) = o (orbitSeries s r next x) := by
  classical
  by_cases all : ∀ n : ℕ, (s (next^[n] x)).isSome
  · let live := Set.range (fun n : ℕ => next^[n] x)
    have present (y : ι) (hy : y ∈ live) : ∃ m, ∃ d, s y = some d ∧ Presents d m := by
      obtain ⟨n, rfl⟩ := hy
      obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp (all n)
      obtain ⟨m, hm⟩ := admit n d hd
      exact ⟨m, d, hd, hm⟩
    let m := fun y => if hy : y ∈ live then (present y hy).choose else ⊥
    apply h.kernel_orbit_on s r next m live
    · rintro _ ⟨n, rfl⟩
      exact ⟨n+1, Function.iterate_succ_apply' next n x⟩
    · intro y hy; simpa only [m, dif_pos hy] using (present y hy).choose_spec
    · rintro _ ⟨n, rfl⟩; exact nonneg n
    · exact ⟨0, rfl⟩
  · obtain ⟨n, hn⟩ := not_forall.mp all
    have absent := Option.not_isSome_iff_eq_none.mp hn
    rw [kernelValueAt, limitValue_missing (orbit_missing_emission s r next n x absent), h.finite.missing, orbitSeries, h.natSum]
    symm
    apply Summation.undefined_term norm _ n
    change o (scaleValue _ (s (next^[n] x))) = none
    rw [absent, scale_none_right, h.finite.missing]

/-- The index need neither be injective nor cover states away from this
execution. The coefficient is the product of the preceding continuation
weights. Each emission is tested in its original grouping. -/
theorem CountableObservation.indexed_kernel {o : Option (D α) → Option ℝ} (h : CountableObservation o)
    (s : ι → Option (D α)) (rate : ι → Option ℝ) (next : ι → Option ι) (index : ℕ → ι) (r : ℕ → ℝ)
    (admit : ∀ n, Admissible (s (index n))) (nonneg : ∀ n, 0 ≤ r n)
    (rates : ∀ n, rate (index n) = some (r n)) (move : ∀ n, next (index n) = some (index (n+1)))
    {f : (ι → Option (D α)) → Option (ι → Option (D α))}
    (source : ∀ k, f k = some (fun z => affineRow false (s z) (rate z) ((next z).bind k))) :
    o ((functionValue (some f)).bind (· (index 0))) =
      Summation.value norm (some (fun n => Value.mul (some (reachWeight r Nat.succ n 0)) (o (s (index n))))) := by
  let b := fun n => s (index n)
  have atIndex : kernelValueAt (fun k z => affineRow false (s z) (rate z) ((next z).bind k)) (index 0) =
      kernelValueAt (orbitBody b r Nat.succ) 0 := by
    apply kernelValueAt_reindex _ _ index _ 0
    intro k l agree n
    change addValue (s (index n)) (scaleValue (rate (index n)) ((next (index n)).bind k)) =
      addValue (s (index n)) (scaleValue (some (r n)) (l (n+1)))
    rw [rates, move, Option.some_bind, agree]
  simp only [functionValue_affine_kernel false s rate next source, Option.some_bind]
  rw [atIndex,
    h.kernel_orbit_reachable b r Nat.succ 0 (fun _ => admit _) (fun _ => nonneg _), orbitSeries, h.natSum]
  simp [b, h.finite.scale, Nat.succ_iterate]

end QSym.Distribution.Atomic
