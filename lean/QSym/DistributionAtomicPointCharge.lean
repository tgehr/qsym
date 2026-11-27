import QSym.DistributionAtomicLimit
import QSym.DistributionUniformKernel
import QSym.DistributionWeightObservation

/-! The Lebesgue density of an atomic recursion can be recovered by testing
the mass of one singleton. A zero-weight visit contributes zero to this
total test, even though a partial integrand can fail at the same visit. -/
noncomputable section
namespace QSym.Distribution.Atomic
open scoped ENNReal Classical

def singletonTest (point : Option ℝ) (a : ℝ) : Option ℝ :=
  Value.mask (Value.not (awayFromAtom (some a) point)) (some ((1 : ℤ) : ℝ))

private theorem singletonTest_some (x a : ℝ) :
    singletonTest (some x) a = some (if a = x then 1 else 0) := by
  by_cases eq : a = x <;>
    simp [singletonTest, awayFromAtom, Value.mask, Value.not, Value.nonzero, Value.add, Value.mul,
      ← sub_eq_add_neg, sub_eq_zero, eq, Ne.symm]

private theorem singleton_mass {v : ℕ → Option (D ℝ)} {s : ℕ → Model ℝ}
    (track : Approximates v s) (zero : v 0 = some .zero) (x : ℝ) :
    massValue (weightValue (some (singletonTest (some x))) (realizeChain (⨆ n, s n) s)) =
      finiteReal ((⨆ n, s n).1 x) := by
  let t (a : ℝ) : ℝ := if a = x then 1 else 0
  have ht (a : ℝ) : 0 ≤ t a := by dsimp [t]; split <;> norm_num
  rw [mass_weight_test]
  change probe _ _ = _
  rw [show singletonTest (some x) = (fun a => some (t a)) from funext (singletonTest_some x),
    probe_realizeChain_limit track zero rfl, probe_increments_nonnegative track zero t ht,
    tsum_eq_single x (fun a ha => by simp [t, ha]), Prod.fst_iSup, iSup_apply]
  simp [t]

/-- This holds for every zero-initialized chain, including failed tracking,
infinite singleton charge, and a missing query on the empty distribution. -/
theorem density_limitValue (v : ℕ → Option (D ℝ)) (zero : v 0 = some .zero) (point : Option ℝ) :
    densityAtValue (limitValue v) point = point.bind fun _ =>
      Binding.guardValue (Value.not (Value.nonzero (massValue (weightValue (some (singletonTest point)) (limitValue v))))) (some 0) := by
  cases point with
  | none => cases limitValue v <;> rfl
  | some x =>
    by_cases tracked : ∃ s, Approximates v s
    · obtain ⟨s, hs⟩ := tracked
      obtain ⟨d, hd, hp⟩ := hs.2 0
      have isZero : d = .zero := Option.some.inj (hd.symm.trans zero)
      subst d
      have bot : Presents (.zero : D ℝ) (⊥ : Model ℝ) := ⟨Represents.zero, visited_zero⟩
      have initial : s 0 = ⊥ := (hp.eq_iff bot).mpr (fun _ => rfl)
      rw [limitValue_eq hs, density_realizeChain hs rfl x (by rw [initial]; rfl), Option.some_bind,
        singleton_mass hs zero, guard_zero]
      by_cases top : (⨆ n, s n).1 x = ∞
      · simp [finiteReal, top]
      · simp [finiteReal, top, ENNReal.toReal_eq_zero_iff]
    · rw [limitValue_untracked tracked]; rfl

/-- Only the recursive affine rows take this path. A terminating function
can return an arbitrary continuous density in its original presentation. -/
theorem reduce_kernel_density {a : Binding.Ty}
    (src : Binding.Expr (.arrow a (.distribution (.scalar .real)) :: Γ) (.arrow a (.distribution (.scalar .real))))
    (swap : Bool) (seed : Binding.Expr (a :: Γ) (.distribution (.scalar .real)))
    (step : Binding.Expr (a :: Γ) a) (rate : Binding.Expr (a :: Γ) (.scalar .real))
    (arg : Binding.Expr Γ a) (point : Binding.Expr Γ (.scalar .real))
    (input charge : Binding.Expr Γ (.scalar .real))
    (source : ∀ ξ (ρ : Binding.Env Γ) k, src.eval ξ (ρ.cons (some k)) = some (fun y =>
      affineRow swap (seed.eval ξ (ρ.cons (some y))) (rate.eval ξ (ρ.cons (some y))) ((step.eval ξ (ρ.cons (some y))).bind k)))
    (original : ∀ ξ (ρ : Binding.Env Γ), input.eval ξ ρ = densityAtValue
      ((functionValue (some (fun k => src.eval ξ (ρ.cons (some k))))).bind (fun k => (arg.eval ξ ρ).bind k)) (point.eval ξ ρ))
    (render : ∀ ξ (ρ : Binding.Env Γ), charge.eval ξ ρ = Binding.guardValue
      (Value.not (Value.nonzero (massValue (weightValue (some (singletonTest (point.eval ξ ρ)))
        ((functionValue (some (fun k => src.eval ξ (ρ.cons (some k))))).bind (fun k => (arg.eval ξ ρ).bind k)))))) (some ((0 : ℤ) : ℝ))) :
    Binding.Reduction input (.seq point charge) := by
  apply Binding.Reduction.ofEq
  intro ξ ρ
  rw [original]
  change _ = (point.eval ξ ρ).bind (fun _ => charge.eval ξ ρ)
  simp only [render, functionValue_affine_kernel swap _ _ _ (source ξ ρ), Option.some_bind, Int.cast_zero]
  cases hx : arg.eval ξ ρ with
  | none => cases point.eval ξ ρ <;> rfl
  | some x => exact density_limitValue _ rfl _

end QSym.Distribution.Atomic
