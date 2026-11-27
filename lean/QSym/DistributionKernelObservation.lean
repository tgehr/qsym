import QSym.DistributionAtomicInvolution
import QSym.DistributionAffineOrder

/-! Scalar observations of recursive functions whose individual emissions can
vary along the orbit, including when infinitely many distinct atoms are visited. -/
noncomputable section
namespace QSym.Distribution.Atomic
open scoped ENNReal Classical
variable {ι α : Type}

theorem CountableObservation.function_orbit_on {o : Option (D α) → Option ℝ} (h : CountableObservation o)
    (b : ι → Option (D α)) (r : ι → ℝ) (next : ι → ι) (m : Kernel ι α) (states : Set ι)
    (closed : Set.MapsTo next states states) (seed : ∀ a ∈ states, ∃ d, b a = some d ∧ Presents d (m a))
    (nonneg : ∀ a ∈ states, 0 ≤ r a) {x : ι} (hx : x ∈ states)
    {f : (ι → Option (D α)) → Option (ι → Option (D α))}
    (source : ∀ k, f k = some (orbitBody b r next k)) :
    o ((functionValue (some f)).bind (· x)) = o (orbitSeries b r next x) := by
  have eq := functionValue_affine_kernel false b (fun a => some (r a)) (fun a => some (next a)) source
  change functionValue (some f) = some (fun a => kernelValueAt (orbitBody b r next) a) at eq
  rw [eq, Option.some_bind]
  exact h.kernel_orbit_on b r next m states closed seed nonneg hx

/-- A constant scalar observation of every reachable emission can be summed
even when the emissions themselves differ. Partial tests and zero coefficients
keep the strict observation used by the original distribution. -/
theorem CountableObservation.constant_orbit {o : Option (D α) → Option ℝ} (h : CountableObservation o)
    (b : ι → Option (D α)) {q : ℝ} (nonneg : 0 ≤ q) (next : ι → ι) (x : ι)
    {v : Option ℝ} (same : ∀ n : ℕ, o (b (next^[n] x)) = v) :
    o (orbitSeries b (fun _ => q) next x) =
      if q < 1 then Value.mul (some (1-q)⁻¹) v else if v = some 0 then some 0 else none := by
  cases h.finite with
  | absent absent =>
    have missing := (absent _).symm.trans (same 0)
    rw [← missing, absent]
    split <;> rfl
  | linear p =>
    rw [orbitSeries, h.natSum]
    simp only [p.scale, reachWeight_const, same]
    split
    · rename_i small
      exact weighted_geometric (by rwa [Real.norm_eq_abs, abs_of_nonneg nonneg]) v
    · rename_i large
      exact geometric_noncontracting v (le_of_not_gt large)

theorem mass_dirac_orbit (point : ι → α) (next : ι → ι) (x : ι) {q : ℝ} (nonneg : 0 ≤ q)
    {f : (ι → Option (D α)) → Option (ι → Option (D α))}
    (source : ∀ k, f k = some (orbitBody (fun a => diracValue (some (point a))) (fun _ => q) next k)) :
    massValue ((functionValue (some f)).bind (· x)) = if q < 1 then some (1-q)⁻¹ else none := by
  let m : Kernel ι α := fun a => (atom (point a), {point a})
  have present (a : ι) (_ : a ∈ (Set.univ : Set ι)) :
      ∃ d, diracValue (some (point a)) = some d ∧ Presents d (m a) :=
    ⟨_, rfl, .dirac _, visited_dirac _⟩
  rw [CountableObservation.mass.function_orbit_on _ _ next m Set.univ (Set.mapsTo_univ _ _) present
    (fun _ _ => nonneg) (Set.mem_univ x) source,
    CountableObservation.mass.constant_orbit _ nonneg next x (v := some 1) (fun n => rfl)]
  split <;> simp [Value.mul]

/-- The total mass of a moving Dirac loop depends on the continuation
coefficient alone. Using the existing retry at Unit preserves the full
domain of a captured coefficient. -/
theorem mass_moving_dirac (point : ι → α) (next : ι → ι) (x : ι) (r : Option ℝ)
    {f : (ι → Option (D α)) → Option (ι → Option (D α))}
    (source : ∀ k, f k = some (fun y => addValue (diracValue (some (point y))) (scaleValue r (k (next y))))) :
    massValue ((functionValue (some f)).bind (· x)) = massValue (retryValue r (diracValue (some ()))) := by
  have kern := functionValue_affine_kernel false (fun y => diracValue (some (point y)))
    (fun _ => r) (fun y => some (next y)) source
  cases r with
  | none =>
    rw [kern, Option.some_bind]
    have failed : kernelValueAt (fun k y => affineRow false (diracValue (some (point y))) none ((some (next y)).bind k)) x = none :=
      limitValue_missing (n := 1) rfl
    exact congrArg massValue failed
  | some q =>
    by_cases ok : 0 ≤ q
    · rw [mass_dirac_orbit point next x ok source, mass_retry_cases q (admissible_dirac (some ())), if_pos ok, mass_diracValue]
      by_cases small : q < 1 <;> simp [small, Value.mul]
    · rw [kern, Option.some_bind, retry_negative (lt_of_not_ge ok)]
      have failed : kernelValueAt (fun k y => affineRow false (diracValue (some (point y))) (some q) ((some (next y)).bind k)) x = none := by
        apply limitValue_unrepresented (n := 1) (d := .add (.dirac (point x)) (.scale q .zero)) rfl
        intro k h
        cases h with | add _ tail => cases tail with | scale pos _ => exact ok pos
      exact congrArg massValue failed

/-- Lift a checked observation at a supplied state through strict source
application. A missing argument is still evaluated before the scalar result. -/
theorem reduce_mass_at_kernel {a b : Binding.Ty}
    (src : Binding.Expr (.arrow a (.distribution b) :: Γ) (.arrow a (.distribution b)))
    (arg : Binding.Expr Γ a) (out : Binding.Expr Γ (.scalar .real))
    (resolved : ∀ ξ (ρ : Binding.Env Γ) x, massValue ((functionValue (some (fun k => src.eval ξ (ρ.cons (some k))))).bind (· x)) =
      out.eval ξ ρ) :
    Binding.Reduction (.unary (a := .distribution b) (b := .scalar .real) massValue
      (.app (.unary (a := .arrow (.arrow a (.distribution b)) (.arrow a (.distribution b))) (b := .arrow a (.distribution b))
        functionValue (.lam src)) arg)) (.seq arg out) := by
  apply Binding.Reduction.ofEq
  intro ξ ρ
  change massValue ((functionValue (some (fun k => src.eval ξ (ρ.cons (some k))))).bind (fun k =>
    (arg.eval ξ ρ).bind k)) = (arg.eval ξ ρ).bind (fun _ => out.eval ξ ρ)
  cases h : arg.eval ξ ρ with
  | none => cases functionValue (some (fun k => src.eval ξ (ρ.cons (some k)))) <;> rfl
  | some x => exact resolved ξ ρ x

theorem reduce_moving_dirac_mass {a b : Binding.Ty}
    (src : Binding.Expr (.arrow a (.distribution b) :: Γ) (.arrow a (.distribution b)))
    (point : Binding.Expr (a :: Γ) b) (step : Binding.Expr (a :: Γ) a)
    (rate : Binding.Expr Γ (.scalar .real)) (arg : Binding.Expr Γ a)
    (points : Binding.Reduction (.lam (.defined point)) (.lam (.scalar (.bool true))))
    (steps : Binding.Reduction (.lam (.defined step)) (.lam (.scalar (.bool true))))
    (source : ∀ ξ (ρ : Binding.Env Γ) k, src.eval ξ (ρ.cons (some k)) = some (fun y =>
      addValue (diracValue (point.eval ξ (ρ.cons (some y))))
        (scaleValue (rate.eval ξ ρ) ((step.eval ξ (ρ.cons (some y))).bind k)))) :
    Binding.Reduction (.unary (a := .distribution b) (b := .scalar .real) massValue
      (.app (.unary (a := .arrow (.arrow a (.distribution b)) (.arrow a (.distribution b))) (b := .arrow a (.distribution b))
        functionValue (.lam src)) arg))
      (.seq arg (.unary (a := .distribution .unit) (b := .scalar .real) massValue
        (.binary (a := .scalar .real) (b := .distribution .unit) (c := .distribution .unit) retryValue rate
          (.unary (a := .unit) (b := .distribution .unit) diracValue (.constant (some ())))))) := by
  classical
  apply reduce_mass_at_kernel src arg
  intro ξ ρ x
  let g := fun x => (total_of_forward_check point points ξ ρ x).choose
  let n := fun x => (total_of_forward_check step steps ξ ρ x).choose
  have body (k : a.denote → Option (D b.denote)) : src.eval ξ (ρ.cons (some k)) =
      some (fun x => addValue (diracValue (some (g x))) (scaleValue (rate.eval ξ ρ) (k (n x)))) := by
    rw [source]; apply congrArg some; funext x
    rw [(total_of_forward_check point points ξ ρ x).choose_spec, (total_of_forward_check step steps ξ ρ x).choose_spec]; rfl
  exact mass_moving_dirac g n x (rate.eval ξ ρ) body

end QSym.Distribution.Atomic
