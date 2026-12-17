import QSym.AxiomCheck
import QSym.DistributionAtomicIdentity
import QSym.RecursionPick

/-! Reassociation of a real-output bind across an atomic kernel. Passing
through a continuous intermediate result could select a different chart,
so require evidence for every intermediate row. The initial distribution
is unrestricted and may itself carry continuous parameterizations. -/
namespace QSym.Distribution
open GraphFibre

private theorem composeAtoms {α β : Type} (d : D α) (k : α → Option (D β))
    (g : β → Option (D ℝ)) (hk : ∀ x, Atomic.ReturnsAtoms (k x)) :
    (bind d k).bind (fun e => realBind e g) =
    realBind d (fun x => bindValue (k x) (some g)) := by
  induction d with
  | invalid | zero => rfl
  | dirac x => exact (hk x).realBind_eq g
  | add a b iha ihb =>
    change (addValue (bind a k) (bind b k)).bind _ = addValue (realBind a _) (realBind b _)
    rw [← iha, ← ihb]
    cases bind a k with
    | none => rfl
    | some x =>
      cases bind b k with
      | none =>
        change none = addValue (realBind x g) none
        cases realBind x g <;> rfl
      | some y => rfl
  | scale r a ih =>
    change (scaleValue (some r) (bind a k)).bind _ = scaleValue (some r) (realBind a _)
    rw [← ih]
    cases bind a k <;> rfl
  | sum f ih =>
    apply congrArg (fun rows => some (Presentation.sum rows))
    funext i
    dsimp only
    rw [← ih i]
    cases bind (f i) k <;> rfl
  | integral f _ =>
    apply congrArg (fun rows => some (realIntegralRows rows))
    funext r
    change (bind ((bind (f r) k).getD .invalid) g).getD .invalid =
      (bind (f r) (fun x => (k x).bind fun e => bind e g)).getD .invalid
    rw [← bind_assoc]
    cases bind (f r) k <;> rfl
  | density w v =>
    apply congrArg (fun rows => some (realIntegralRows rows))
    funext r
    dsimp only
    cases hw : w r with
    | none => rfl
    | some c =>
      cases hv : v r with
      | none => rfl
      | some a =>
        cases hv' : k a with
        | none => simp [scaleValue, hv', bindValue]; rfl
        | some e => simp [scaleValue, hv', bindValue, bind]

theorem realBindValue_assoc_of_atoms {α β : Type} (d : Option (D α))
    (k : α → Option (D β)) (g : β → Option (D ℝ))
    (hk : ∀ x, Atomic.ReturnsAtoms (k x)) :
    realBindValue (bindValue d (some k)) (some g) =
      realBindValue d (some fun x => realBindValue (k x) (some g)) := by
  simp only [funext (fun x => (hk x).realBind_eq g)]
  cases d with
  | none => rfl
  | some d => exact composeAtoms d k g hk

#qsym_check_axioms realBindValue_assoc_of_atoms
end QSym.Distribution
