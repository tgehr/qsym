import QSym.DistributionAffineDomain
import QSym.DistributionSampledPair

/-! Equality of the domain of an emitting loop with the domain of its
silent state transition lets source rules discharge the same path once. -/
noncomputable section
namespace QSym.Distribution.Atomic
variable {ι α : Type}
open scoped Classical

private theorem checked_path (next : ι → Option ι) (ok : ι → Prop) (gate : ι → Option ι)
    (test : ∀ y, gate y = if ok y then next y else none) (x : ι) :
    (∀ n, (followInput gate n x).isSome) ↔
      ∀ n, ∃ y, followInput next n x = some y ∧ ok y := by
  let left := fun y => ∀ n, (followInput gate n y).isSome = true
  let right := fun y => ∀ n, ∃ z, followInput next n y = some z ∧ ok z
  have head (y : ι) (h : left y) : ok y ∧ ∃ z, next y = some z ∧ left z := by
    have first := h 1
    by_cases hy : ok y
    · cases hn : next y with
      | none => simp [followInput, test, hy, hn] at first
      | some z =>
        exact ⟨hy, z, rfl, fun n => by simpa only [followInput, test y, if_pos hy, hn, Option.some_bind] using h (n+1)⟩
    · simp [followInput, test, hy] at first
  constructor
  · intro hx n
    change left x at hx
    induction n generalizing x with
    | zero => exact ⟨x, rfl, (head x hx).1⟩
    | succ n ih =>
      obtain ⟨z, hz, h⟩ := (head x hx).2
      simpa only [followInput, hz, Option.some_bind] using ih z h
  · intro hx n
    change right x at hx
    induction n generalizing x with
    | zero => rfl
    | succ n ih =>
      obtain ⟨_, h, good⟩ := hx 0
      cases h
      cases hn : next x with
      | none => obtain ⟨_, h, _⟩ := hx 1; simp [followInput, hn] at h
      | some z =>
        have hz : right z := fun i => by simpa only [followInput, hn, Option.some_bind] using hx (i+1)
        simpa only [followInput, test x, if_pos good, hn, Option.some_bind] using ih z hz

def affineGate (s : Option (D α)) (q : Option ℝ) (step : Option ι) : Option ι :=
  Binding.guardValue (Value.and (Binding.definedValue s) (Value.le (some ((0 : ℤ) : ℝ)) q)) step

private theorem affineGate_eq (s : Option (D α)) (q : Option ℝ) (step : Option ι) (admit : Admissible s) :
    affineGate s q step = if HasAtomicPresentation s ∧ (∃ r, q = some r ∧ 0 ≤ r) then step else none := by
  cases s with
  | none => simp [affineGate, HasAtomicPresentation, Binding.definedValue, Value.and, Binding.guardValue]
  | some d =>
    obtain ⟨m, hm⟩ := admit d rfl
    have represented : HasAtomicPresentation (some d) := ⟨m.1, hm.1⟩
    cases q with
    | none => simp [affineGate, represented, Binding.definedValue, Value.and, Value.le, Binding.guardValue]
    | some r =>
      by_cases good : 0 ≤ r <;> simp [affineGate, represented, Binding.definedValue, Value.and, Value.le, Binding.guardValue, good]

/-- A partial emission may be missing. If every present emission is
admissible, the silent loop can test all remaining conditions directly. -/
theorem defined_affine_gate (swap : Bool) (s : ι → Option (D α)) (q : ι → Option ℝ)
    (next : ι → Option ι) (admit : ∀ y, Admissible (s y)) (arg : Option ι)
    {f silent : (ι → Option (D α)) → Option (ι → Option (D α))}
    (source : ∀ k, f k = some (fun y => affineRow swap (s y) (q y) ((next y).bind k)))
    (path : ∀ k, silent k = some (fun y => (affineGate (s y) (q y) (next y)).bind k)) :
    Binding.definedValue ((functionValue (some f)).bind (fun k => arg.bind k)) =
      Binding.definedValue ((functionValue (some silent)).bind (fun k => arg.bind k)) := by
  let gate := fun y => affineGate (s y) (q y) (next y)
  rw [functionValue_affine_kernel swap s q next source, functionValue_forward gate path]
  cases arg with
  | none => rfl
  | some x =>
    simp only [Option.some_bind]
    have same := (affine_kernel_defined_iff swap s q next x).trans
      (checked_path next _ gate (fun y => by
        by_cases valid : HasAtomicPresentation (s y) ∧ ∃ r, q y = some r ∧ 0 ≤ r <;>
          simpa only [gate, valid, if_true, if_false] using affineGate_eq (s y) (q y) (next y) (admit y)) x).symm
    by_cases h : ∀ n, (followInput gate n x).isSome
    · simp only [if_pos h, Binding.definedValue, same.mpr h]; rfl
    · have absent := Option.not_isSome_iff_eq_none.mp (mt same.mp h)
      simp [if_neg h, absent]

theorem reduce_affine_domain {a b : Binding.Ty} (swap : Bool)
    (src forward : Binding.Expr (.arrow a (.distribution b) :: Γ) (.arrow a (.distribution b)))
    (seed : Binding.Expr (a :: Γ) (.distribution b)) (rate : Binding.Expr (a :: Γ) (.scalar .real))
    (step : Binding.Expr (a :: Γ) a) (arg : Binding.Expr Γ a) (admit : AdmissibleExpr seed)
    (source : ∀ ξ (ρ : Binding.Env Γ) k, src.eval ξ (ρ.cons (some k)) = some (fun y =>
      affineRow swap (seed.eval ξ (ρ.cons (some y))) (rate.eval ξ (ρ.cons (some y))) ((step.eval ξ (ρ.cons (some y))).bind k)))
    (path : ∀ ξ (ρ : Binding.Env Γ) k, forward.eval ξ (ρ.cons (some k)) = some (fun y =>
      (affineGate (seed.eval ξ (ρ.cons (some y))) (rate.eval ξ (ρ.cons (some y))) (step.eval ξ (ρ.cons (some y)))).bind k)) :
    Binding.Reduction (.defined (.app (.unary (a := .arrow (.arrow a (.distribution b)) (.arrow a (.distribution b)))
      (b := .arrow a (.distribution b)) functionValue (.lam src)) arg))
      (.defined (.app (.unary (a := .arrow (.arrow a (.distribution b)) (.arrow a (.distribution b)))
      (b := .arrow a (.distribution b)) functionValue (.lam forward)) arg)) := by
  apply Binding.Reduction.ofEq
  intro ξ ρ
  exact defined_affine_gate swap _ _ _ (fun y => admit ξ (ρ.cons (some y))) (arg.eval ξ ρ) (source ξ ρ) (path ξ ρ)

/-- Failure of a reachable rate or state update suffices even when there is
no certificate for the emissions anywhere on the path. -/
theorem affine_requires_rate_path (swap : Bool) (s : ι → Option (D α)) (q : ι → Option ℝ)
    (next : ι → Option ι) (x : ι)
    (present : (kernelValueAt (fun k y => affineRow swap (s y) (q y) ((next y).bind k)) x).isSome) :
    ∀ n, (followInput (fun y => Binding.guardValue (Value.le (some ((0 : ℤ) : ℝ)) (q y)) (next y)) n x).isSome := by
  apply (checked_path next (fun y => ∃ r, q y = some r ∧ 0 ≤ r) _ _ x).mpr
  · intro n
    obtain ⟨y, hy, _, hr⟩ := (affine_kernel_defined_iff swap s q next x).mp present n
    exact ⟨y, hy, hr⟩
  · intro y
    cases hr : q y with
    | none => simp [hr, Value.le, Binding.guardValue]
    | some r => by_cases good : 0 ≤ r <;> simp [hr, Value.le, Binding.guardValue, good]

theorem reduce_affine_invalid_path {a b : Binding.Ty} (swap : Bool)
    (src forward : Binding.Expr (.arrow a (.distribution b) :: Γ) (.arrow a (.distribution b)))
    (seed : Binding.Expr (a :: Γ) (.distribution b)) (rate : Binding.Expr (a :: Γ) (.scalar .real))
    (step : Binding.Expr (a :: Γ) a) (arg : Binding.Expr Γ a)
    (failed : Binding.Reduction (.defined (.app (.unary (a := .arrow (.arrow a (.distribution b)) (.arrow a (.distribution b)))
      (b := .arrow a (.distribution b)) functionValue (.lam forward)) arg)) (.scalar (.bool false)))
    (source : ∀ ξ (ρ : Binding.Env Γ) k, src.eval ξ (ρ.cons (some k)) = some (fun y =>
      affineRow swap (seed.eval ξ (ρ.cons (some y))) (rate.eval ξ (ρ.cons (some y))) ((step.eval ξ (ρ.cons (some y))).bind k)))
    (path : ∀ ξ (ρ : Binding.Env Γ) k, forward.eval ξ (ρ.cons (some k)) = some (fun y =>
      (Binding.guardValue (Value.le (some ((0 : ℤ) : ℝ)) (rate.eval ξ (ρ.cons (some y)))) (step.eval ξ (ρ.cons (some y)))).bind k)) :
    Binding.Reduction (.app (.unary (a := .arrow (.arrow a (.distribution b)) (.arrow a (.distribution b)))
      (b := .arrow a (.distribution b)) functionValue (.lam src)) arg) (.constant none) := by
  apply Binding.Reduction.ofEq
  intro ξ ρ
  let s := fun y => seed.eval ξ (ρ.cons (some y))
  let q := fun y => rate.eval ξ (ρ.cons (some y))
  let t := fun y => step.eval ξ (ρ.cons (some y))
  let gate := fun y => Binding.guardValue (Value.le (some ((0 : ℤ) : ℝ)) (q y)) (t y)
  have h := failed.sound ξ ρ
  change Binding.definedValue ((functionValue (some fun k => forward.eval ξ (ρ.cons (some k)))).bind (fun k => (arg.eval ξ ρ).bind k)) = some false at h
  change (functionValue (some fun k => src.eval ξ (ρ.cons (some k)))).bind (fun k => (arg.eval ξ ρ).bind k) = none
  rw [functionValue_affine_kernel swap s q t (source ξ ρ), Option.some_bind]
  rw [functionValue_forward gate (path ξ ρ), Option.some_bind] at h
  cases hx : arg.eval ξ ρ with
  | none => rfl
  | some x =>
    apply Option.not_isSome_iff_eq_none.mp
    intro present
    have live := affine_requires_rate_path swap s q t x present
    simp only [hx, Option.some_bind, if_pos (show ∀ n, (followInput gate n x).isSome from live)] at h
    cases h

end QSym.Distribution.Atomic
