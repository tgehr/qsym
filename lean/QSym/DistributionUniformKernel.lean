import QSym.DistributionAtomicKernel
import QSym.DistributionMixture

/-! A recursive kernel with the same finite approximation throughout a closed
set of states can be solved by a single distribution fixed point. -/
noncomputable section
namespace QSym.Distribution.Atomic

theorem kernelValueAt_uniform_on (body : (ι → Option (D α)) → ι → Option (D α))
    (step : D α → Option (D α)) (live : Set ι)
    (same : ∀ k v, (∀ y ∈ live, k y = v) → ∀ x ∈ live, body k x = v.bind step)
    {x : ι} (hx : x ∈ live) : kernelValueAt body x = fixedValue (some step) := by
  have at_round (n : ℕ) : ∀ y ∈ live, iterateKernel body n y = iterateBody step n := by
    induction n with
    | zero => exact fun _ _ => rfl
    | succ n ih => exact same _ _ ih
  exact congrArg limitValue (funext fun n => at_round n x hx)

def affineRow (swap : Bool) (seed : Option (D α)) (rate : Option ℝ) (tail : Option (D α)) : Option (D α) :=
  if swap then addValue (scaleValue rate tail) seed else addValue seed (scaleValue rate tail)

private theorem affineRow_missing (swap : Bool) (seed : Option (D α)) (rate : Option ℝ) :
    affineRow swap seed rate none = none := by
  cases swap <;> simp only [affineRow, scale_none_right, add_none_right] <;> rfl

private theorem affineRow_bind (swap : Bool) (seed : Option (D α)) (rate : Option ℝ) (v : Option (D α)) :
    affineRow swap seed rate v = v.bind (retryBody swap false rate seed) := by
  cases v with
  | none => exact affineRow_missing swap seed rate
  | some _ => rfl

private theorem functionValue_affine_kernel (swap : Bool) (seed : ι → Option (D α)) (rate : ι → Option ℝ)
    (next : ι → Option ι) {f : (ι → Option (D α)) → Option (ι → Option (D α))}
    (source : ∀ k, f k = some (fun x => affineRow swap (seed x) (rate x) ((next x).bind k))) :
    functionValue (some f) = some (fun x => kernelValueAt (fun k y => affineRow swap (seed y) (rate y) ((next y).bind k)) x) := by
  let tail : Recursion.Program ι (D α) (D α) :=
    .binary scaleValue (fun _ => rfl) scale_none_right (.constant rate) (.call (.constant next))
  let add (a b : Recursion.Program ι (D α) (D α)) := Recursion.Program.binary addValue (fun _ => rfl) add_none_right a b
  let p := if swap then add tail (.constant seed) else add (.constant seed) tail
  have row (k : ι → Option (D α)) (x : ι) : p.eval k x = affineRow swap (seed x) (rate x) ((next x).bind k) := by
    cases swap <;> rfl
  have missing (x : ι) : p.eval (fun _ => none) x = none := by
    rw [row]
    cases next x <;> exact affineRow_missing _ _ _
  exact (functionValue_strict p f (fun k => (source k).trans (congrArg some (funext fun x => (row k x).symm))) missing).trans
    (congrArg (fun body => some (fun x => kernelValueAt body x)) (funext fun k => funext (row k)))

/-- The source may vary off the invariant. Within it, all emissions and
continuation coefficients agree and every recursive call reaches another
state in the same set. Equality holds for the entire reified distribution. -/
theorem functionValue_affine_on (swap : Bool) (seed : ι → Option (D α)) (rate : ι → Option ℝ)
    (next : ι → Option ι) (live : Set ι) (s : Option (D α)) (r : Option ℝ)
    (closed : ∀ x ∈ live, seed x = s ∧ rate x = r ∧ ∃ y ∈ live, next x = some y)
    {f : (ι → Option (D α)) → Option (ι → Option (D α))}
    (source : ∀ k, f k = some (fun x => affineRow swap (seed x) (rate x) ((next x).bind k))) :
    ∃ value, functionValue (some f) = some value ∧ ∀ x ∈ live, value x = fixedValue (some (retryBody swap false r s)) := by
  refine ⟨_, functionValue_affine_kernel swap seed rate next source, ?_⟩
  intro x hx
  apply kernelValueAt_uniform_on _ _ live _ hx
  intro k v agree y hy
  obtain ⟨s_eq, r_eq, z, hz, to_z⟩ := closed y hy
  rw [s_eq, r_eq, to_z, Option.some_bind, agree z hz, affineRow_bind]

/-- Failure at any finite depth propagates through all preceding strict
emission rows, including a continuation with coefficient zero. -/
theorem kernelValueAt_affine_failure (swap : Bool) (seed : ι → Option (D α)) (rate : ι → Option ℝ)
    (next : ι → Option ι) (n : ℕ) (x : ι) (failure : followInput next n x = none) :
    kernelValueAt (fun k y => affineRow swap (seed y) (rate y) ((next y).bind k)) x = none := by
  apply limitValue_missing (n := n)
  induction n generalizing x with
  | zero => cases failure
  | succ n ih =>
    rw [iterateKernel]
    cases h : next x with
    | none => exact affineRow_missing _ _ _
    | some y =>
      rw [Option.some_bind, ih y (by simpa only [followInput, h, Option.some_bind] using failure), affineRow_missing]

/-- A silent loop over exactly the same transitions supplies the domain
of a uniform emission loop. This also works when only some initial states
admit an infinite path. -/
theorem functionValue_affine_paths (swap : Bool) (seed : Option (D α)) (rate : Option ℝ) (next : ι → Option ι)
    {f silent : (ι → Option (D α)) → Option (ι → Option (D α))}
    (source : ∀ k, f k = some (fun x => affineRow swap seed rate ((next x).bind k)))
    (path : ∀ k, silent k = some (fun x => (next x).bind k)) :
    functionValue (some f) = some (fun x =>
      ((functionValue (some silent)).bind (· x)).bind (fun _ => fixedValue (some (retryBody swap false rate seed)))) := by
  classical
  let live : Set ι := {x | ∀ n, (followInput next n x).isSome}
  have closed (x : ι) (hx : x ∈ live) : seed = seed ∧ rate = rate ∧ ∃ y ∈ live, next x = some y := by
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (hx 1)
    change (next x).bind some = some y at hy
    rw [Option.bind_some] at hy
    exact ⟨rfl, rfl, y, (fun n => by simpa only [followInput, hy, Option.some_bind] using hx (n+1)), hy⟩
  obtain ⟨v, hv, onLive⟩ := functionValue_affine_on swap (fun _ => seed) (fun _ => rate) next live seed rate closed source
  rw [hv, functionValue_forward next path]
  apply congrArg some
  funext x
  by_cases h : ∀ n, (followInput next n x).isSome
  · simpa only [Option.some_bind, if_pos h, zeroValue] using onLive x h
  · obtain ⟨n, hn⟩ := not_forall.mp h
    have bad := kernelValueAt_affine_failure swap (fun _ => seed) (fun _ => rate) next n x (Option.not_isSome_iff_eq_none.mp hn)
    have eq := congrFun (Option.some.inj (hv.symm.trans (functionValue_affine_kernel swap (fun _ => seed) (fun _ => rate) next source))) x
    simpa only [Option.some_bind, if_neg h, Option.none_bind] using eq.trans bad

end QSym.Distribution.Atomic
