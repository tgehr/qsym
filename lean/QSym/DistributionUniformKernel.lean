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

/-- The source may vary off the invariant. Within it, all emissions and
continuation coefficients agree and every recursive call reaches another
state in the same set. Equality holds for the entire reified distribution. -/
theorem functionValue_affine_on (swap : Bool) (seed : ι → Option (D α)) (rate : ι → Option ℝ)
    (next : ι → Option ι) (live : Set ι) (s : Option (D α)) (r : Option ℝ)
    (closed : ∀ x ∈ live, seed x = s ∧ rate x = r ∧ ∃ y ∈ live, next x = some y)
    {f : (ι → Option (D α)) → Option (ι → Option (D α))}
    (source : ∀ k, f k = some (fun x => affineRow swap (seed x) (rate x) ((next x).bind k))) :
    ∃ value, functionValue (some f) = some value ∧ ∀ x ∈ live, value x = fixedValue (some (retryBody swap false r s)) := by
  let tail : Recursion.Program ι (D α) (D α) :=
    .binary scaleValue (fun _ => rfl) scale_none_right (.constant rate) (.call (.constant next))
  let add (a b : Recursion.Program ι (D α) (D α)) := Recursion.Program.binary addValue (fun _ => rfl) add_none_right a b
  let p := if swap then add tail (.constant seed) else add (.constant seed) tail
  have row (k : ι → Option (D α)) (x : ι) : p.eval k x = affineRow swap (seed x) (rate x) ((next x).bind k) := by
    cases swap <;> rfl
  have missing (x : ι) : p.eval (fun _ => none) x = none := by
    rw [row]
    cases next x <;> exact affineRow_missing _ _ _
  refine ⟨_, functionValue_strict p _ (fun k => (source k).trans (congrArg some (funext fun x => (row k x).symm))) missing, ?_⟩
  intro x hx
  apply kernelValueAt_uniform_on _ _ live _ hx
  intro k v agree y hy
  obtain ⟨s_eq, r_eq, z, hz, to_z⟩ := closed y hy
  rw [row, s_eq, r_eq, to_z, Option.some_bind, agree z hz, affineRow_bind]

end QSym.Distribution.Atomic
