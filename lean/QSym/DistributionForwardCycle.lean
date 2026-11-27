import QSym.DistributionForwardReturn

/-! A finite cycle of successful recursive calls certifies a silent infinite execution. -/
noncomputable section
namespace QSym.Distribution.Atomic

def ForwardEdge (b : Bool) (test : ι → Option Bool) (next : ι → Option ι) (x y : Option ι) : Prop :=
  x.bind test = some (!b) ∧ x.bind next = y

private theorem next_in_loop {σ : Type*} {r : σ → σ → Prop} {x z : σ} (loop : Relation.TransGen r x x)
    (path : Relation.TransGen r z x) : ∃ y, r z y ∧ Relation.TransGen r y x := by
  obtain ⟨y, edge, tail⟩ := Relation.TransGen.head'_iff.mp path
  exact ⟨y, edge, Relation.TransGen.trans_right tail loop⟩

theorem functionValue_forward_cycle (b : Bool) (test : ι → Option Bool) (done : ι → Option (D α))
    (next : ι → Option ι) (i : Option ι) (loop : Relation.TransGen (ForwardEdge b test next) i i)
    {f : (ι → Option (D α)) → Option (ι → Option (D α))}
    (source : ∀ k, f k = some (fun x => returnChoice b (test x) (done x) ((next x).bind k))) :
    (functionValue (some f)).bind (fun k => i.bind k) = zeroValue := by
  let live : Set ι := {z | Relation.TransGen (ForwardEdge b test next) (some z) i}
  have present {x} (h : Relation.TransGen (ForwardEdge b test next) x i) : x ≠ none := by
    obtain ⟨_, ⟨guard, _⟩, _⟩ := next_in_loop loop h
    rintro rfl
    contradiction
  have closed (z : ι) (hz : z ∈ live) : test z = some (!b) ∧ ∃ y ∈ live, next z = some y := by
    obtain ⟨w, ⟨guard, step⟩, tail⟩ := next_in_loop loop hz
    cases w with
    | none => exact (present tail rfl).elim
    | some y => exact ⟨guard, y, tail, step⟩
  obtain ⟨value, hk, silent⟩ := functionValue_forward_silent b test done next live closed source
  rw [hk, Option.some_bind]
  cases hi : i with
  | none => exact (present loop hi).elim
  | some x =>
    apply silent x
    change Relation.TransGen (ForwardEdge b test next) (some x) i
    rw [← hi]
    exact loop

theorem checked_edge {a : Binding.Ty} (onTrue : Bool) (test : Binding.Expr (a :: Γ) (.scalar .bool))
    (step : Binding.Expr (a :: Γ) a) (x y : Binding.Expr Γ a)
    (guard : Binding.Reduction (.app (.lam test) x) (.scalar (.bool (!onTrue))))
    (jump : Binding.Reduction (.app (.lam step) x) y) (ξ : Env) (ρ : Binding.Env Γ) :
    ForwardEdge onTrue (fun z => test.eval ξ (ρ.cons (some z))) (fun z => step.eval ξ (ρ.cons (some z))) (x.eval ξ ρ) (y.eval ξ ρ) :=
  ⟨Binding.Reduction.sound guard ξ ρ, Binding.Reduction.sound jump ξ ρ⟩

theorem reduce_forward_cycle {a b : Binding.Ty} (onTrue : Bool)
    (src : Binding.Expr (.arrow a (.distribution b) :: Γ) (.arrow a (.distribution b)))
    (test : Binding.Expr (a :: Γ) (.scalar .bool)) (done : Binding.Expr (a :: Γ) (.distribution b))
    (step : Binding.Expr (a :: Γ) a) (arg : Binding.Expr Γ a)
    (loop : ∀ ξ (ρ : Binding.Env Γ), Relation.TransGen (ForwardEdge onTrue
      (fun z => test.eval ξ (ρ.cons (some z))) (fun z => step.eval ξ (ρ.cons (some z)))) (arg.eval ξ ρ) (arg.eval ξ ρ))
    (source : ∀ ξ (ρ : Binding.Env Γ) k, src.eval ξ (ρ.cons (some k)) = some (fun x =>
      returnChoice onTrue (test.eval ξ (ρ.cons (some x))) (done.eval ξ (ρ.cons (some x))) ((step.eval ξ (ρ.cons (some x))).bind k))) :
    Binding.Reduction (.app (.unary (a := .arrow (.arrow a (.distribution b)) (.arrow a (.distribution b)))
      (b := .arrow a (.distribution b)) functionValue (.lam src)) arg) (.constant zeroValue) :=
  .ofEq fun ξ ρ => functionValue_forward_cycle onTrue _ _ _ _ (loop ξ ρ) (source ξ ρ)

end QSym.Distribution.Atomic
