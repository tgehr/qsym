import QSym.TrialPath

/-! Effects of skipped draws disappear under their enclosing branches.
Only the branch selected by the source condition needs an equality. -/
namespace QSym.MaskMap
open TrialPath

theorem both {p q : Bool} (hp : p = true) (hq : q = true) : (p && q) = true :=
  by simp [hp,hq]

theorem negative {p : Bool} (hp : p = false) : (!p) = true := by rw [hp]; rfl

theorem used (b : Bool) {active : Bool} (h : active = true) :
    (if active then b else false).toNat = b.toNat := by rw [h]; rfl

theorem branch {i j x y u v : ℕ} (h : i = j)
    (t : decide (i ≠ 0) = true → x = u)
    (e : decide (i ≠ 0) = false → y = v) :
    select i x y = select j u v := by
  subst j
  unfold select
  split
  · exact t (by simp [*])
  · exact e (by simp [*])

#qsym_check_axioms branch
#qsym_check_axioms used
end QSym.MaskMap
