import QSym.DistributionGraphBridge
import QSym.AxiomCheck

/-! A graph divided by a parameter moves that parameter into the inverse
point and the absolute Jacobian. A missing or zero divisor invalidates
the whole chart, including when the predicate rejects the point. -/
noncomputable section
namespace QSym.Distribution.GraphFibre

theorem masked_quotient (p : Option (ℝ → Option Bool)) (u y : Option ℝ) (left : Bool) :
    (maskedKernel p (some fun x => if left then Value.mul (Value.inv u) (some x)
      else Value.mul (some x) (Value.inv u))).bind (fun k => y.bind k) =
      Binding.guardValue (Value.nonzero u)
        (scaleValue (Value.mask (p.bind fun pred => (Value.mul y u).bind pred) (Value.abs u))
          (diracValue (Value.mul y u))) := by
  rcases u with _ | u
  · cases p <;> cases y <;> cases left <;>
      simp [Value.inv, Value.Defined, Value.nonzero, Value.mul, Binding.guardValue, maskedKernel]
  by_cases hu : u = 0
  · subst u
    cases p <;> cases y <;> cases left <;>
      simp [Value.inv, Value.Defined, Value.nonzero, Value.mul, Binding.guardValue, maskedKernel]
  have hg (v : Option (D ℝ)) : Binding.guardValue (Value.nonzero (some u)) v = v := by
    simp [Binding.guardValue, Value.nonzero, hu]
  rw [hg]
  rcases p with _ | p
  · rfl
  rcases y with _ | y
  · rfl
  have hf : (fun x : ℝ => if left then Value.mul (Value.inv (some u)) (some x)
      else Value.mul (some x) (Value.inv (some u))) = (fun x => some (u⁻¹*x+0)) := by
    funext x
    cases left <;> simp [Value.inv, Value.mul, hu, mul_comm]
  rw [hf, maskedKernel_total p _ (by fun_prop)]
  simp only [Option.some_bind, masked_affine_atoms _ _ _ (inv_ne_zero hu), sub_zero,
    div_inv_eq_mul, abs_inv, inv_inv, Value.mul, Value.abs, Option.map_some]
  cases hp : p (y*u) with
  | none => rfl
  | some active => cases active <;> rfl

#qsym_check_axioms masked_quotient

end QSym.Distribution.GraphFibre
