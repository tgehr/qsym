import QSym.Value

/-! Masks of the same test inside the payload of a mask, through the
operations around them: the payload where the test holds. -/
namespace QSym.Value.UnderMask

theorem refl {β : Type} (p : Option Bool) (x : Option β) : UnderMask p x x := fun _ => rfl
theorem trans {β : Type} {p : Option Bool} {x y z : Option β} (h : UnderMask p x y) (h' : UnderMask p y z) :
    UnderMask p x z := fun hp => (h hp).trans (h' hp)
theorem congr1 {β γ : Type} {p : Option Bool} (f : Option β → Option γ) {u v : Option β}
    (h : UnderMask p u v) : UnderMask p (f u) (f v) := fun hp => congrArg f (h hp)
theorem congr2 {β γ δ : Type} {p : Option Bool} (f : Option β → Option γ → Option δ) {u v : Option β}
    {u' v' : Option γ} (h : UnderMask p u v) (h' : UnderMask p u' v') : UnderMask p (f u u') (f v v') :=
  fun hp => by rw [h hp, h' hp]

end QSym.Value.UnderMask
