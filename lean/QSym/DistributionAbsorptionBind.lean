import QSym.DistributionAbsorptionValues
import QSym.DistributionBindObservation

/-! Applying a real-valued kernel to a finite atomic source never introduces
a Lebesgue chart. Every reachable exit must therefore support a partial test,
including syntactic exits carrying zero weight. -/
noncomputable section
namespace QSym.Distribution.Atomic

theorem Admissible.realBind {d : Option (D α)} (hd : Admissible d) (k : α → Option (D ℝ)) :
    GraphFibre.realBindValue d (some k) = bindValue d (some k) := by
  cases d with
  | none => rfl
  | some d =>
    obtain ⟨⟨w,v⟩,h,hv⟩ := hd d rfl
    clear hd hv
    change GraphFibre.realBind d k = bind d k
    change Represents d w at h
    induction h with
    | zero | dirac => rfl
    | add _ _ h j => exact congrArg₂ addValue h j
    | scale _ _ h => exact congrArg (scaleValue _) h

theorem terminal_bind_probe_at (point : Binding.Expr Γ o)
    (down : Binding.Expr (o :: Γ) (.distribution (.scalar .real)))
    (test : Binding.Expr (.scalar .real :: Γ) (.scalar .real)) (ξ : QSym.Env) (ρ : Binding.Env Γ) :
    massValue (weightValue (some fun y => test.eval ξ (ρ.cons (some y)))
      (Binding.Expr.eval ξ ρ (.app (.lam down) point))) =
      (point.eval ξ ρ).bind (fun x => massValue (weightValue (some fun y => test.eval ξ (ρ.cons (some y)))
        (down.eval ξ (ρ.cons (some x))))) := by
  cases h : point.eval ξ ρ <;> simp [Binding.Expr.eval, h, massValue, weightValue]

theorem reduce_absorption_points_bind_probe {i o : Binding.Ty}
    (src : Binding.Expr (.arrow i (.distribution o) :: Γ) (.arrow i (.distribution o)))
    (down : Binding.Expr (o :: Γ) (.distribution (.scalar .real)))
    (test : Binding.Expr (.scalar .real :: Γ) (.scalar .real))
    (arg : Binding.Expr Γ i) (ans : Binding.Expr Γ (.scalar .real))
    (states : Fin n → i.denote) (rows : Fin n → AbsorptionRow n Unit) (start anchor : Fin n)
    (points : Fin n → Binding.Expr Γ o)
    (columns : Fin n → Fin n → ℚ) (w : Fin n → ℚ) (c : ℚ)
    (valid : absorptionColumnsCheck rows start columns w c = true) (stop : rows anchor = .stop ())
    (atArg : ∀ ξ (ρ : Binding.Env Γ), arg.eval ξ ρ = some (states start))
    (source : ∀ ξ (ρ : Binding.Env Γ) k j,
      (src.eval ξ (ρ.cons (some k))).bind (· (states j)) = (rows j).runPoint ((points j).eval ξ ρ) (fun i => k (states i)))
    (atAns : ∀ ξ (ρ : Binding.Env Γ), ans.eval ξ ρ = terminalValues rows (fun j => (points j).eval ξ ρ)
      (fun j => columns j start) (fun a => massValue (weightValue (some fun y => test.eval ξ (ρ.cons (some y)))
        (down.eval ξ (ρ.cons (some a)))))) :
    Binding.Reduction (.unary (a := .distribution (.scalar .real)) massValue
      (.binary (a := .arrow (.scalar .real) (.scalar .real)) (b := .distribution (.scalar .real)) weightValue (.lam test)
        (.binary (a := .distribution o) (b := .arrow o (.distribution (.scalar .real))) (c := .distribution (.scalar .real))
          GraphFibre.realBindValue (.app (.unary (a := .arrow (.arrow i (.distribution o)) (.arrow i (.distribution o)))
            (b := .arrow i (.distribution o)) functionValue (.lam src)) arg) (.lam down)))) ans :=
  .ofEq (fun ξ ρ => by
    have solved := functionValue_absorption_valued_atoms (fun k => src.eval ξ (ρ.cons (some k))) states rows start anchor
      (fun j => (points j).eval ξ ρ) columns w c valid stop (source ξ ρ)
    simp only [Binding.Expr.eval, atArg, Option.some_bind, atAns]
    rw [solved.1.realBind, mass_weight_bind, mass_weight_test]
    exact solved.2 _)

end QSym.Distribution.Atomic
