import QSym.RecursionObserve
import QSym.RecursionPick

/-! A recursion that draws one of a few values, as a recursion that draws their
numbers: where its unfolding at the images of any distributions of numbers is
the image of the unfolding of the other one, its approximations are the images
of those of the other one, and so is its value. The two are the same
presentations, so that one can stand for the other in every context. That the
unfoldings are images of each other is shown along the rows: a composition with
a call takes the numbers to the rows of their values. -/
namespace QSym.Recursion
open Distribution

variable {α β γ : Type}

/-- The recursion F is the image under T of the recursion G, whose unfolding is
the draw p. -/
theorem fixed_states (p : Draw α γ γ) (G : (α → Option (D γ)) → Option (α → Option (D γ)))
    (hG : ∀ g, (∀ y, AtomsValue (g y)) → G g = some (fun x => p.eval g x))
    (F : (α → Option (D β)) → Option (α → Option (D β))) (T : γ → Option (D β)) (R : (α → Option (D γ)) → α → Option (D γ)) (hR : ∀ H, G H = some (R H))
    (S : (α → Option (D β)) → α → Option (D β)) (hS : ∀ H, F H = some (S H))
    (h : ∀ (H : α → Option (D γ)) (y : α), S (fun y => bindValue (H y) (some T)) y = bindValue (R H y) (some T)) :
    fixedValue (some F) = some (fun y => bindValue ((fixedValue (some G)).bind (fun H => H y)) (some T)) := by
  have step : ∀ n, iterate F n = fun y => bindValue (iterate G n y) (some T) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      funext y
      show (F (iterate F n)).bind (fun k => k y) = bindValue ((G (iterate G n)).bind (fun k => k y)) (some T)
      rw [ih, hS, hR]; exact h (iterate G n) y
  refine congrArg some (funext fun y => ?_)
  show settle (fun n => iterate F n y) = _
  rw [show (fun n => iterate F n y) = fun n => bindValue (iterate G n y) (some T) from funext fun n => congrFun (step n) y]
  exact settle_observe (fun d => bindValue d (some T)) rfl _ (draw_keeps p G hG y)

/-- The same where the values are real numbers, whose compositions read the real
line through its charts. -/
theorem fixed_states_real (p : Draw α γ γ) (G : (α → Option (D γ)) → Option (α → Option (D γ)))
    (hG : ∀ g, (∀ y, AtomsValue (g y)) → G g = some (fun x => p.eval g x))
    (F : (α → Option (D ℝ)) → Option (α → Option (D ℝ))) (T : γ → Option (D ℝ)) (R : (α → Option (D γ)) → α → Option (D γ)) (hR : ∀ H, G H = some (R H))
    (S : (α → Option (D ℝ)) → α → Option (D ℝ)) (hS : ∀ H, F H = some (S H))
    (h : ∀ (H : α → Option (D γ)), (∀ y, AtomsValue (H y)) → ∀ y : α, S (fun y => bindValue (H y) (some T)) y = bindValue (R H y) (some T)) :
    fixedValue (some F) = some (fun y => GraphFibre.realBindValue ((fixedValue (some G)).bind (fun H => H y)) (some T)) := by
  have atoms := fun n => (draw_iterates p G hG n).1
  have step : ∀ n, iterate F n = fun y => bindValue (iterate G n y) (some T) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      funext y
      show (F (iterate F n)).bind (fun k => k y) = bindValue ((G (iterate G n)).bind (fun k => k y)) (some T)
      rw [ih, hS, hR]; exact h (iterate G n) (atoms n) y
  refine congrArg some (funext fun y => ?_)
  show settle (fun n => iterate F n y) = _
  rw [show (fun n => iterate F n y) = fun n => GraphFibre.realBindValue (iterate G n y) (some T) from
    funext fun n => (congrFun (step n) y).trans (realBindValue_atoms (atoms n y) _).symm]
  exact settle_observe (fun d => GraphFibre.realBindValue d (some T)) rfl _ (draw_keeps p G hG y)

namespace States
variable {δ : Type}

/-- The distribution d of values is the image of the one e of their numbers. -/
def Image (T : γ → Option (D β)) (d : Option (D β)) (e : Option (D γ)) : Prop := d = bindValue e (some T)

theorem image_none {T : γ → Option (D β)} : Image T none none := rfl
theorem image_dirac {T : γ → Option (D β)} {k : γ} {n : Option γ} (hn : n = some k) {v : Option β} (h : T k = diracValue v) : Image T (diracValue v) (diracValue n) := by
  subst hn; exact h.symm
theorem image_add {T : γ → Option (D β)} {a b : Option (D β)} {x y : Option (D γ)} (ha : Image T a x) (hb : Image T b y) : Image T (addValue a b) (addValue x y) := by
  subst ha hb
  cases x with
  | none => rfl
  | some x =>
    cases y with
    | none => show addValue (bindValue (some x) (some T)) none = none; cases bindValue (some x) (some T) <;> rfl
    | some y => rfl
theorem image_scale {T : γ → Option (D β)} (r : Option ℝ) {a : Option (D β)} {x : Option (D γ)} (ha : Image T a x) : Image T (scaleValue r a) (scaleValue r x) := by
  subst ha
  cases r with
  | none => rfl
  | some r => cases x <;> rfl
theorem image_tests {T : γ → Option (D β)} (p : Option Bool) {a b : Option (D β)} {x y : Option (D γ)} (ha : Image T a x) (hb : Image T b y) :
    Image T (Binding.conditionalValue p a b) (Binding.conditionalValue p x y) := by
  subst ha hb
  cases p with
  | none => rfl
  | some p => cases p <;> rfl
theorem image_call {T : γ → Option (D β)} (a : Option α) (H : α → Option (D γ)) : Image T (a.bind fun y => bindValue (H y) (some T)) (a.bind H) := by
  cases a <;> rfl
/-- Where a distribution reads what it draws, its rows at the values are images. -/
theorem image_bind {T : γ → Option (D β)} {d : Option (D β)} {e : Option (D γ)} (h : Image T d e) {K : β → Option (D β)} {R : γ → Option (D γ)}
    (rows : ∀ j, Image T (bindValue (T j) (some K)) (R j)) : Image T (bindValue d (some K)) (bindValue e (some R)) := by
  subst h
  show bindValue (bindValue e (some T)) (some K) = bindValue (bindValue e (some R)) (some T)
  rw [bindValue_assoc, bindValue_assoc]
  exact congrArg (fun k => bindValue e (some k)) (funext rows)
theorem atoms_dirac (v : Option β) : AtomsValue (diracValue v) := by
  cases v with
  | none => intro e he; cases he
  | some v => intro e he; cases he; exact .dirac v
theorem atoms_tests (p : Option Bool) {a b : Option (D β)} (ha : AtomsValue a) (hb : AtomsValue b) : AtomsValue (Binding.conditionalValue p a b) := by
  cases p with
  | none => intro e he; cases he
  | some p => cases p <;> assumption
/-- The same for the composition of real numbers after a call. -/
theorem image_bind_real {T : γ → Option (D ℝ)} (hT : ∀ j, AtomsValue (T j)) {H : α → Option (D γ)} (hH : ∀ y, AtomsValue (H y)) (a : Option α)
    {K : ℝ → Option (D ℝ)} {R : γ → Option (D γ)} (rows : ∀ j, Image T (bindValue (T j) (some K)) (R j)) :
    Image T (GraphFibre.realBindValue (a.bind fun y => bindValue (H y) (some T)) (some K)) (bindValue (a.bind H) (some R)) := by
  have atoms : AtomsValue (a.bind fun y => bindValue (H y) (some T)) := by
    cases a with
    | none => intro e he; cases he
    | some y =>
      show AtomsValue (bindValue (H y) (some T))
      cases h : H y with
      | none => intro e he; cases he
      | some d => exact atoms_bind (hH y d h) hT
  rw [realBindValue_atoms atoms]; exact image_bind (image_call a H) rows
/-- The rows at a value, in their normal form. -/
theorem row {T : γ → Option (D β)} {v : Option β} {K : β → Option (D β)} {d : Option (D β)} (h : v.bind K = d) {e : Option (D γ)} (he : Image T d e) :
    Image T (bindValue (diracValue v) (some K)) e := by
  subst h; cases v <;> exact he
/-- The rows at a value that tests of its number find. -/
theorem rows_tests {T : γ → Option (D β)} (p : Option Bool) {a b : Option (D β)} {K : β → Option (D β)} {x y : Option (D γ)} (ha : Image T (bindValue a (some K)) x)
    (hb : Image T (bindValue b (some K)) y) : Image T (bindValue (Binding.conditionalValue p a b) (some K)) (Binding.conditionalValue p x y) := by
  cases p with
  | none => rfl
  | some p => cases p <;> assumption
end States
end QSym.Recursion
