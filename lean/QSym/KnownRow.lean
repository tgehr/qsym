import QSym.CylinderLaw

/-! Values of terms that read rows and count (`Known`). -/
namespace QSym.Known
variable {α : Type}

theorem floor_natural {x : Option ℝ} {r : ℝ} {m : ℕ} (hx : x = some r) (h : r = (m : ℝ)) : Functions.floorN.apply x = some m := by
  subst hx h
  exact Tensor.apply_some _ _ trivial |>.trans (congrArg some (Nat.floor_natCast m))
theorem chosen_number_true {c : α → ℝ} {p : Option Bool} {x : Option α} (y : Option α) {r : ℝ} (hp : p = some true) (hx : Reads c x r) : Reads c (Binding.conditionalValue p x y) r := by subst hp; exact hx
theorem chosen_number_false {c : α → ℝ} {p : Option Bool} {y : Option α} (x : Option α) {r : ℝ} (hp : p = some false) (hy : Reads c y r) : Reads c (Binding.conditionalValue p x y) r := by subst hp; exact hy
theorem not_zero {y : ℕ} {r : ℝ} (e : (y : ℝ) = r) (h : 0 < r) : ¬y = 0 := fun hy => by subst hy; rw [Nat.cast_zero] at e; exact absurd e h.ne
#qsym_check_axioms floor_natural
#qsym_check_axioms chosen_number_true
#qsym_check_axioms chosen_number_false
end QSym.Known
