import QSym.RecursionPascal

/-! Recursions on two naturals whose rows count the ways through a lattice: c at
(0,0), a times the value at (m,0) at (m+1,0) and b times the one at (0,n) at
(0,n+1), or these values c·a^(m+1) and c·b^(n+1), and at (m+1,n+1) the sum of a
times the value at (m,n+1) and b times the one at (m+1,n). Their values are
c·choose(m+n,n)·a^m·b^n. -/
namespace QSym.Recursion.Lattice
open Accumulate

private theorem more (a b : ℕ) : Functions.addN.apply (some a) (some b) = some (a+b) := by simp [Function2.apply, Functions.addN]
private theorem there {α : Type} {x : Option α} (h : x ≠ none) : ∃ v, x = some v := Option.ne_none_iff_exists'.mp h

variable {α : Type} [CommSemiring α]

/-- The value at a pair of naturals. -/
noncomputable abbrev at_ {α : Type} (h : (Fin 2 → ℕ) → Option α) (x y : Option ℕ) : Option α := (Tensor.consValue x (Tensor.consValue y Tensor.nilValue)).bind h

theorem solution {H : (Fin 2 → ℕ) → Option α} {R : ((Fin 2 → ℕ) → Option α) → (Fin 2 → ℕ) → Option α} (unfold : some H = some (R H))
    {add mul : Option α → Option α → Option α} (ha : add = Value.add) (hm : mul = Value.mul) {cast : Option ℕ → Option α} {pow : Option α → Option ℕ → Option α}
    (hc : ∀ m, cast (some m) = some (m : α)) (hp : ∀ x m, pow (some x) (some m) = some (x^m)) {A B C : Option α} (hA : A ≠ none) (hB : B ≠ none) (hC : C ≠ none)
    {O I : Option ℕ} (hO : O = some 0) (hI : I = some 1) (start : ∀ h, at_ (R h) O O = C)
    (first : (∀ h m, at_ (R h) (Functions.addN.apply (some m) I) O = mul A (at_ h (some m) O)) ∨ ∀ h m, at_ (R h) (Functions.addN.apply (some m) I) O = mul C (pow A (Functions.addN.apply (some m) I)))
    (second : (∀ h n, at_ (R h) O (Functions.addN.apply (some n) I) = mul B (at_ h O (some n))) ∨ ∀ h n, at_ (R h) O (Functions.addN.apply (some n) I) = mul C (pow B (Functions.addN.apply (some n) I)))
    (inside : ∀ h m n, at_ (R h) (Functions.addN.apply (some m) I) (Functions.addN.apply (some n) I) =
      add (mul A (at_ h (some m) (Functions.addN.apply (some n) I))) (mul B (at_ h (Functions.addN.apply (some m) I) (some n)))) :
    some H = some (fun p => mul C (mul (cast (Binding.chooseValue (Functions.addN.apply (some (p 0)) (some (p 1))) (some (p 1)))) (mul (pow A (some (p 0))) (pow B (some (p 1)))))) := by
  obtain ⟨a, rfl⟩ := there hA; obtain ⟨b, rfl⟩ := there hB; obtain ⟨c, rfl⟩ := there hC
  subst ha hm hO hI
  have un : ∀ x y, H (vectorState x y) = R H (vectorState x y) := fun x y => congrFun (Option.some.inj unfold) _
  have key : ∀ m n, H (vectorState m n) = some (c * (((m+n).choose n : α) * (a^m * b^n))) := by
    have h0 : H (vectorState 0 0) = some c := (un 0 0).trans (start H)
    have hn : ∀ n, H (vectorState 0 n) = some (c * b^n) := by
      intro n
      induction n with
      | zero => rw [h0]; simp
      | succ n ih =>
        rw [un]
        rcases second with e | e
        · have := e H n; rw [more] at this
          refine this.trans ?_
          show Value.mul (some b) (H (vectorState 0 n)) = _
          rw [ih]; exact congrArg some (by rw [pow_succ]; ring)
        · have := e H n; rw [more, hp] at this; exact this
    have hs : ∀ m, H (vectorState m 0) = some (c * a^m) := by
      intro m
      induction m with
      | zero => rw [h0]; simp
      | succ m ih =>
        rw [un]
        rcases first with e | e
        · have := e H m; rw [more] at this
          refine this.trans ?_
          show Value.mul (some a) (H (vectorState m 0)) = _
          rw [ih]; exact congrArg some (by rw [pow_succ]; ring)
        · have := e H m; rw [more, hp] at this; exact this
    intro m
    induction m with
    | zero => intro n; rw [hn, Nat.zero_add, Nat.choose_self]; simp
    | succ m im =>
      intro n
      induction n with
      | zero => rw [hs]; simp
      | succ n ih =>
        rw [un]
        have := inside H m n; rw [more, more] at this
        refine this.trans ?_
        show Value.add (Value.mul (some a) (H (vectorState m (n+1)))) (Value.mul (some b) (H (vectorState (m+1) n))) = _
        rw [im (n+1), ih]
        refine congrArg some ?_
        have e : ((m+1+(n+1)).choose (n+1) : α) = ((m+1+n).choose n : α) + ((m+(n+1)).choose (n+1) : α) := by
          rw [show m+1+(n+1) = (m+1+n)+1 by omega, Nat.choose_succ_succ, Nat.cast_add, show m+1+n = m+(n+1) by omega]
        rw [e]; ring
  refine congrArg some (by_state fun m n => ?_)
  rw [key, more, hp, hp]
  show _ = Value.mul (some c) (Value.mul (cast (some ((m+n).choose n))) (Value.mul (some (a^m)) (some (b^n))))
  rw [hc]; rfl

end QSym.Recursion.Lattice
