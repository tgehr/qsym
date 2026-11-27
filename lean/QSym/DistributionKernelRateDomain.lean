import QSym.DistributionIndexedOrbit

/-! A captured continuation weight is checked even at a zero emission.
The domain of the nonnegative atomic iteration is visible to source rules. -/
noncomputable section
namespace QSym.Distribution.Atomic

theorem kernel_invalid_rate (seed : ι → Option (D α)) (rate : ι → Option ℝ) (next : ι → Option ι)
    (x : ι) (invalid : ¬ ∃ r, rate x = some r ∧ 0 ≤ r) :
    kernelValueAt (fun k z => affineRow false (seed z) (rate z) ((next z).bind k)) x = none := by
  let body := fun (k : ι → Option (D α)) z => affineRow false (seed z) (rate z) ((next z).bind k)
  have first : iterateKernel body 1 x = addValue (seed x) (scaleValue (rate x) ((next x).bind (fun _ => zeroValue))) := rfl
  change limitValue (fun n => iterateKernel body n x) = none
  cases hs : seed x with
  | none => exact limitValue_missing (n := 1) (by rw [first, hs]; rfl)
  | some d =>
    cases hr : rate x with
    | none => exact limitValue_missing (n := 1) (by rw [first, hr]; exact add_none_right _)
    | some r =>
      cases hn : next x with
      | none => exact limitValue_missing (n := 1) (by rw [first, hn, Option.none_bind, scale_none_right, add_none_right])
      | some y =>
        apply limitValue_unrepresented (n := 1) (d := .add d (.scale r .zero)) (by rw [first, hs, hr, hn]; rfl)
        intro _ h
        cases h with | add _ tail => cases tail with | scale positive _ => exact invalid ⟨r, hr, positive⟩

/-- At every nonnegative rate, an indexed kernel has the geometric series
of its actual emissions. Missing or negative rates fail at the first depth.
The scalar series retains its own absolute convergence and partial tests. -/
theorem CountableObservation.constant_index {o : Option (D α) → Option ℝ} (h : CountableObservation o)
    (s : ι → Option (D α)) (q : Option ℝ) (next : ι → Option ι) (index : ℕ → ι)
    (admit : ∀ n, Admissible (s (index n))) (move : ∀ n, next (index n) = some (index (n+1)))
    {f : (ι → Option (D α)) → Option (ι → Option (D α))}
    (source : ∀ k, f k = some (fun z => affineRow false (s z) q ((next z).bind k))) :
    o ((functionValue (some f)).bind (· (index 0))) =
      Binding.guardValue (Value.le (some ((0 : ℤ) : ℝ)) q) (Summation.value norm (some (fun n =>
        Value.mul (Functions.powRN.apply q (some n)) (o (s (index n)))))) := by
  by_cases accept : ∃ v, q = some v ∧ 0 ≤ v
  · obtain ⟨v, rfl, hv⟩ := accept
    have series := h.indexed_kernel s (fun _ => some v) next index (fun _ => v) admit
      (fun _ => hv) (fun _ => rfl) move source
    simpa [Value.le, Binding.guardValue, hv, reachWeight_const, Functions.powRN, Function2.apply] using series
  · simp only [functionValue_affine_kernel false s (fun _ => q) next source, Option.some_bind]
    rw [kernel_invalid_rate s (fun _ => q) next (index 0) accept, h.finite.missing]
    cases q with
    | none => rfl
    | some q =>
      have hn : ¬ 0 ≤ q := fun pos => accept ⟨q, rfl, pos⟩
      simp [Value.le, Binding.guardValue, hn]

end QSym.Distribution.Atomic
