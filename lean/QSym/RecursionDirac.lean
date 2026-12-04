import QSym.Recursion
import QSym.Distribution
import QSym.Binding

/-! A recursion whose result at each argument is a point mass at the result of a
recursion on values: its values are the point masses at the values of the
latter, also where its unfolding is not continuous, as when a recursive call is
consulted inside the kernel of a composition. -/
namespace QSym.Recursion
open QSym.Distribution

variable {α β : Type}

theorem fixed_dirac (F : (α → Option (D β)) → Option (α → Option (D β)))
    (E : (α → Option β) → α → Option β)
    (h : (some fun k => F (fun m => diracValue (k m)) : Option ((α → Option β) → Option (α → Option (D β)))) =
      some fun k => some fun x => diracValue (E k x)) :
    fixedValue (some F) =
      (fixedValue (some fun k => some (E k))).bind (fun H => some fun x => diracValue (H x)) := by
  have hk : ∀ k : α → Option β, F (fun x => (k x).map Presentation.dirac) =
      (some (E k)).map (fun H x => (H x).map Presentation.dirac) :=
    fun k => congrFun (Option.some.inj h) k
  rw [fixed_map Presentation.dirac (fun _ _ e => Presentation.dirac.inj e) F _ hk]
  cases fixedValue (some fun k => some (E k)) <;> rfl

/-- A call of the point masses at the values of a function. -/
theorem app_dirac {γ : Type} (x : Option γ) (g : Option (γ → Option β)) :
    x.bind (fun m => diracValue (g.bind fun h => (some m).bind h)) = diracValue (g.bind fun h => x.bind h) := by
  cases x <;> cases g <;> rfl

/-- A point mass passes through a sequence, a guard and a branch. -/
theorem seq_dirac {γ : Type} (x : Option γ) (y : Option β) :
    x.bind (fun _ => diracValue y) = diracValue (x.bind fun _ => y) := by
  cases x <;> rfl

/-- A sequence before a value that is undefined where the sequenced one is. -/
theorem seq_dirac_strict {γ : Type} (x : Option γ) (y : Option β) (h : x = none → y = none) :
    x.bind (fun _ => diracValue y) = diracValue y := by
  cases x with
  | none => rw [h rfl]; rfl
  | some _ => rfl

theorem guard_dirac (p : Option Bool) (y : Option β) :
    Binding.guardValue p (diracValue y) = diracValue (Binding.guardValue p y) := by
  cases p with
  | none => rfl
  | some b => cases b <;> rfl

theorem conditional_dirac (p : Option Bool) (y z : Option β) :
    Binding.conditionalValue p (diracValue y) (diracValue z) = diracValue (Binding.conditionalValue p y z) := by
  cases p with
  | none => rfl
  | some b => cases b <;> rfl

end QSym.Recursion
