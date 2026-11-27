import QSym.DistributionUniformKernel

/-! The order of emission and continuation contributes the same sequence
of atomic models to a strict recursive loop. -/
noncomputable section
namespace QSym.Distribution.Atomic

private inductive Reorder : D α → D α → Prop
  | same (d : D α) : Reorder d d
  | scale (q : ℝ) : Reorder d e → Reorder (.scale q d) (.scale q e)
  | swap : Reorder a b → Reorder c d → Reorder (.add a c) (.add d b)

private theorem Reorder.symm (r : Reorder u v) : Reorder v u := by
  induction r with
  | same => exact .same _
  | scale q _ ih => exact .scale q ih
  | swap _ _ ih jh => exact .swap jh ih

private theorem Reorder.rep {u v : D α} (r : Reorder u v) {w : Weights α} (p : Represents u w) : Represents v w := by
  induction r generalizing w with
  | same => exact p
  | scale q _ ih => cases p with | scale h arg => exact .scale h (ih arg)
  | swap _ _ ih jh =>
    cases p with | add a b => simpa only [add_comm] using (Represents.add (jh b) (ih a))

private theorem Reorder.visits (r : Reorder u v) : visited u = visited v := by
  induction r with
  | same => rfl
  | scale _ _ ih => simpa only [visited_scale] using ih
  | swap _ _ ih jh => rw [visited_add, visited_add, ih, jh, Set.union_comm]

private theorem Reorder.presents (r : Reorder u v) (p : Presents u m) : Presents v m :=
  ⟨r.rep p.1, r.visits.symm.trans p.2⟩

private theorem same_models {u v : Option (D α)} (r : Option.Rel Reorder u v) (m : Model α) :
    (∃ d, u = some d ∧ Presents d m) ↔ (∃ d, v = some d ∧ Presents d m) := by
  cases r with
  | none => simp
  | some h =>
    simp only [Option.some.injEq, exists_eq_left']
    exact ⟨h.presents, h.symm.presents⟩

private theorem rows_reorder (s : Option (D α)) (q : Option ℝ) {u v : Option (D α)}
    (r : Option.Rel Reorder u v) : Option.Rel Reorder (affineRow false s q u) (affineRow true s q v) := by
  cases s <;> cases q <;> cases r <;> first | exact .none | exact .some (.swap (.same _) (.scale _ ‹_›))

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
    let row := fun sw (k : ι → Option (D α)) y => affineRow sw (s y) (q y) ((next y).bind k)
    have stages (n : ℕ) (y : ι) : Option.Rel Reorder (iterateKernel (row false) n y) (iterateKernel (row true) n y) := by
      induction n generalizing y with
      | zero => exact .some (.same _)
      | succ n ih =>
        apply rows_reorder
        cases hy : next y with
        | none => exact .none
        | some z => exact ih z
    symm
    apply limitValue_congr_chains
    intro chain
    apply and_congr_right
    intro _
    apply forall_congr'
    intro n
    change (∃ d, iterateKernel (row false) n x = some d ∧ Presents d (chain n)) ↔
      (∃ d, iterateKernel (row true) n x = some d ∧ Presents d (chain n))
    exact same_models (stages n x) (chain n)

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
