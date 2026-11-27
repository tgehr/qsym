import QSym.DistributionKernelObservation
import QSym.DistributionEmissionFailure

/-! Total mass for moving atoms with arbitrary captured emission and
continuation coefficients. -/
noncomputable section
namespace QSym.Distribution.Atomic
open scoped ENNReal Classical
variable {ι α : Type}

private theorem scaled_atom_model (a : α) {w : ℝ} (hw : 0 ≤ w) :
    Presents (.scale w (.dirac a)) (fun z => ENNReal.ofReal w * atom a z, {a}) :=
  ⟨.scale hw (.dirac a), (visited_scale _ _).trans (visited_dirac _)⟩

private theorem scaled_dirac_orbit (point : ι → α) (next : ι → ι) (x : ι) {w q : ℝ} (hw : 0 ≤ w) (hq : 0 ≤ q)
    {f : (ι → Option (D α)) → Option (ι → Option (D α))}
    (source : ∀ k, f k = some (orbitBody (fun a => scaleValue (some w) (diracValue (some (point a)))) (fun _ => q) next k)) :
    massValue ((functionValue (some f)).bind (· x)) =
      if q < 1 then some ((1-q)⁻¹*w) else if w = 0 then some 0 else none := by
  let b := fun a => scaleValue (some w) (diracValue (some (point a)))
  let m : Kernel ι α := fun a => (fun z => ENNReal.ofReal w * atom (point a) z, {point a})
  have seed (a : ι) (_ : a ∈ (Set.univ : Set ι)) : ∃ d, b a = some d ∧ Presents d (m a) := ⟨_, rfl, scaled_atom_model _ hw⟩
  have single (a : ι) : massValue (b a) = some w := by
    rw [show b a = scaleValue (some w) (diracValue (some (point a))) from rfl, mass_scaleValue, mass_diracValue]
    simp [Value.mul]
  rw [CountableObservation.mass.function_orbit_on b _ next m Set.univ (Set.mapsTo_univ _ _) seed (fun _ _ => hq) (Set.mem_univ x) source,
    CountableObservation.mass.constant_orbit b hq next x (fun n => single _)]
  split <;> simp [Value.mul]

private theorem first_coefficients (point : α) {w r : Option ℝ} {d : D α} {k : Weights α}
    (first : addValue (scaleValue w (diracValue (some point))) (scaleValue r zeroValue) = some d) (model : Represents d k) :
    ∃ c q, w = some c ∧ r = some q ∧ 0 ≤ c ∧ 0 ≤ q := by
  cases w with
  | none => cases first
  | some c =>
    cases r with
    | none => cases first
    | some q =>
      cases first
      cases model with | add seed tail =>
        cases seed with | scale hc _ => cases tail with | scale hq _ => exact ⟨c, q, rfl, rfl, hc, hq⟩

theorem mass_moving_emission (point : ι → α) (next : ι → ι) (x : ι) (w r : Option ℝ)
    {f : (ι → Option (D α)) → Option (ι → Option (D α))}
    (source : ∀ k, f k = some (fun y => addValue (scaleValue w (diracValue (some (point y)))) (scaleValue r (k (next y))))) :
    massValue ((functionValue (some f)).bind (· x)) =
      massValue (fixedValue (some (retryBody false false r (scaleValue w (diracValue (some ())))))) := by
  by_cases accepts : ∃ c q, w = some c ∧ r = some q ∧ 0 ≤ c ∧ 0 ≤ q
  · obtain ⟨c, q, rfl, rfl, hc, hq⟩ := accepts
    have hd : Admissible (scaleValue (some c) (diracValue (some ()))) := by
      intro d got
      cases got
      exact ⟨_, scaled_atom_model _ hc⟩
    rw [scaled_dirac_orbit point next x hc hq source, fixed_scaled_parameter false (some q) hd (fun _ => rfl),
      mass_retry_cases q hd, if_pos hq, mass_scaleValue, mass_diracValue]
    by_cases small : q < 1 <;> simp [small, Value.mul]
  · let b := fun y => scaleValue w (diracValue (some (point y)))
    let row := fun (k : ι → Option (D α)) y => affineRow false (b y) r ((some (next y)).bind k)
    have kern : functionValue (some f) = some (fun y => kernelValueAt row y) :=
      functionValue_affine_kernel false b (fun _ => r) (fun y => some (next y)) source
    have missing : kernelValueAt row x = none := by
      cases e : iterateKernel row 1 x with
      | none => exact limitValue_missing (n := 1) e
      | some d => exact limitValue_unrepresented e (fun _ p => accepts (first_coefficients (point x) e p))
    have unit : fixedValue (some (retryBody false false r (scaleValue w (diracValue (some ()))))) = none :=
      fixed_first_unrepresented fun _ _ hd hv => accepts (first_coefficients () hd hv)
    rw [kern, Option.some_bind, unit]
    exact congrArg massValue missing

theorem reduce_moving_emission_mass {a b : Binding.Ty}
    (src : Binding.Expr (.arrow a (.distribution b) :: Γ) (.arrow a (.distribution b)))
    (point : Binding.Expr (a :: Γ) b) (step : Binding.Expr (a :: Γ) a)
    (weight rate : Binding.Expr Γ (.scalar .real)) (arg : Binding.Expr Γ a)
    (row : Binding.Expr (.distribution .unit :: Γ) (.distribution .unit))
    (points : Binding.Reduction (.lam (.defined point)) (.lam (.scalar (.bool true))))
    (steps : Binding.Reduction (.lam (.defined step)) (.lam (.scalar (.bool true))))
    (source : ∀ ξ (ρ : Binding.Env Γ) k, src.eval ξ (ρ.cons (some k)) = some (fun y =>
      addValue (scaleValue (weight.eval ξ ρ) (diracValue (point.eval ξ (ρ.cons (some y)))))
        (scaleValue (rate.eval ξ ρ) ((step.eval ξ (ρ.cons (some y))).bind k))))
    (unit : ∀ ξ (ρ : Binding.Env Γ) d, row.eval ξ (Binding.Env.cons (a := .distribution .unit) (some d) ρ) =
      retryBody false false (rate.eval ξ ρ) (scaleValue (weight.eval ξ ρ) (diracValue (some ()))) d) :
    Binding.Reduction (.unary (a := .distribution b) (b := .scalar .real) massValue
      (.app (.unary (a := .arrow (.arrow a (.distribution b)) (.arrow a (.distribution b))) (b := .arrow a (.distribution b))
        functionValue (.lam src)) arg))
      (.seq arg (.unary (a := .distribution .unit) (b := .scalar .real) massValue
        (.unary (a := .arrow (.distribution .unit) (.distribution .unit)) (b := .distribution .unit) fixedValue (.lam row)))) := by
  classical
  apply reduce_mass_at_kernel src arg
  intro ξ ρ x
  let g := fun y => (total_of_forward_check point points ξ ρ y).choose
  let n := fun y => (total_of_forward_check step steps ξ ρ y).choose
  have body (k : a.denote → Option (D b.denote)) : src.eval ξ (ρ.cons (some k)) = some (fun y =>
      addValue (scaleValue (weight.eval ξ ρ) (diracValue (some (g y)))) (scaleValue (rate.eval ξ ρ) (k (n y)))) := by
    rw [source]; apply congrArg some; funext y
    rw [(total_of_forward_check point points ξ ρ y).choose_spec, (total_of_forward_check step steps ξ ρ y).choose_spec]; rfl
  exact (mass_moving_emission g n x (weight.eval ξ ρ) (rate.eval ξ ρ) body).trans
    (congrArg (fun h => massValue (fixedValue (some h))) (funext fun d => (unit ξ ρ d).symm))

end QSym.Distribution.Atomic
