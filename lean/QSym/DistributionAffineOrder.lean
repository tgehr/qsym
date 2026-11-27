import QSym.DistributionUniformKernel
import QSym.DistributionKernelEquivalence

/-! The order of emission and continuation contributes the same sequence
of atomic models to a strict recursive loop. -/
noncomputable section
namespace QSym.Distribution.Atomic

/-- This equality is for strict recursive kernels, whose finite stages
determine the reified result. It covers partial inputs and arbitrary real
coefficients, including stages for which no atomic model exists. -/
theorem kernelValueAt_affine_order (swap : Bool) (s : ι → Option (D α)) (q : ι → Option ℝ)
    (next : ι → Option ι) (x : ι) :
    kernelValueAt (fun k y => affineRow swap (s y) (q y) ((next y).bind k)) x =
    kernelValueAt (fun k y => affineRow false (s y) (q y) ((next y).bind k)) x := by
  cases swap with
  | false => rfl
  | true =>
    apply kernelValueAt_same_models_on _ _ Set.univ _ (Set.mem_univ x)
    intro k l agree y _
    have tail : SameModels ((next y).bind k) ((next y).bind l) := by
      cases h : next y with
      | none => exact SameModels.refl _
      | some z => exact agree z (Set.mem_univ _)
    exact ((tail.scale (q y)).add (SameModels.refl (s y))).trans (SameModels.add_comm _ _)

theorem functionValue_affine_order (swap : Bool) (s : ι → Option (D α)) (q : ι → Option ℝ) (next : ι → Option ι)
    {f g : (ι → Option (D α)) → Option (ι → Option (D α))}
    (source : ∀ k, f k = some (fun x => affineRow swap (s x) (q x) ((next x).bind k)))
    (canonical : ∀ k, g k = some (fun x => affineRow false (s x) (q x) ((next x).bind k))) :
    functionValue (some f) = functionValue (some g) :=
  (functionValue_affine_kernel swap s q next source).trans ((congrArg some (funext (kernelValueAt_affine_order swap s q next))).trans
    (functionValue_affine_kernel false s q next canonical).symm)

theorem reduce_affine_order {a b : Binding.Ty}
    (src canonical : Binding.Expr (.arrow a (.distribution b) :: Γ) (.arrow a (.distribution b)))
    (seed : Binding.Expr (a :: Γ) (.distribution b)) (rate : Binding.Expr (a :: Γ) (.scalar .real)) (step : Binding.Expr (a :: Γ) a)
    (source : ∀ ξ (ρ : Binding.Env Γ) k, src.eval ξ (ρ.cons (some k)) = some (fun x =>
      affineRow true (seed.eval ξ (ρ.cons (some x))) (rate.eval ξ (ρ.cons (some x))) ((step.eval ξ (ρ.cons (some x))).bind k)))
    (ordered : ∀ ξ (ρ : Binding.Env Γ) k, canonical.eval ξ (ρ.cons (some k)) = some (fun x =>
      affineRow false (seed.eval ξ (ρ.cons (some x))) (rate.eval ξ (ρ.cons (some x))) ((step.eval ξ (ρ.cons (some x))).bind k))) :
    Binding.Reduction (.unary (a := .arrow (.arrow a (.distribution b)) (.arrow a (.distribution b))) (b := .arrow a (.distribution b))
      functionValue (.lam src)) (.unary (a := .arrow (.arrow a (.distribution b)) (.arrow a (.distribution b))) (b := .arrow a (.distribution b))
      functionValue (.lam canonical)) :=
  .ofEq fun ξ ρ => functionValue_affine_order true _ _ _ (source ξ ρ) (ordered ξ ρ)

end QSym.Distribution.Atomic
