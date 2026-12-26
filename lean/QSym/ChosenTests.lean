import QSym.Functions
import QSym.BindingGuard
import QSym.SummationChoose

/-! A binomial coefficient is zero where its lower argument is above the other one: the
test that it is not drops in front of a product with the coefficient, whose other
factors are there where these arguments are. -/

namespace QSym.Binding

/-- A function that keeps what is missing missing and, where P holds, zero zero. -/
def KeepsZero {α β : Type} [Zero α] [Zero β] (P : Prop) (F : Option α → Option β) : Prop := F none = none ∧ (P → F (some 0) = some 0)

namespace KeepsZero
variable {α : Type} [Zero α] {P : Prop}

theorem self : KeepsZero P (fun x : Option α => x) := ⟨rfl, fun _ => rfl⟩
theorem castNZ {F : Option α → Option ℕ} (h : KeepsZero P F) : KeepsZero P (fun x => Functions.castNZ.apply (F x)) := by
  obtain ⟨h1, h2⟩ := h
  exact ⟨by simp [h1, Function1.apply], fun p => by simp [h2 p, Function1.apply, Functions.castNZ]⟩
theorem castZQ {F : Option α → Option ℤ} (h : KeepsZero P F) : KeepsZero P (fun x => Functions.castZQ.apply (F x)) := by
  obtain ⟨h1, h2⟩ := h
  exact ⟨by simp [h1, Function1.apply], fun p => by simp [h2 p, Function1.apply, Functions.castZQ]⟩
theorem castQR {F : Option α → Option ℚ} (h : KeepsZero P F) : KeepsZero P (fun x => Functions.castQR.apply (F x)) := by
  obtain ⟨h1, h2⟩ := h
  exact ⟨by simp [h1, Function1.apply], fun p => by simp [h2 p, Function1.apply, Functions.castQR]⟩

variable {β : Type} [MulZeroClass β] {mul : Option β → Option β → Option β} {F : Option α → Option β} {y : Option β}

omit [MulZeroClass β] in
private theorem there (h : definedValue y = some true) : ∃ v, y = some v := by
  cases y with
  | none => exact Bool.noConfusion (Option.some.inj h)
  | some y => exact ⟨y, rfl⟩

theorem left (hm : mul = Value.mul) (h : KeepsZero P F) (hy : P → definedValue y = some true) : KeepsZero P (fun x => mul (F x) y) := by
  subst hm; obtain ⟨h1, h2⟩ := h
  refine ⟨by show Value.mul (F none) _ = _; rw [h1]; rfl, fun p => ?_⟩
  obtain ⟨y, rfl⟩ := there (hy p)
  show Value.mul (F (some 0)) _ = _
  rw [h2 p]; exact congrArg some (zero_mul y)
theorem right (hm : mul = Value.mul) (h : KeepsZero P F) (hy : P → definedValue y = some true) : KeepsZero P (fun x => mul y (F x)) := by
  subst hm; obtain ⟨h1, h2⟩ := h
  refine ⟨by show Value.mul _ (F none) = _; rw [h1]; cases y <;> rfl, fun p => ?_⟩
  obtain ⟨y, rfl⟩ := there (hy p)
  show Value.mul _ (F (some 0)) = _
  rw [h2 p]; exact congrArg some (mul_zero y)

theorem chosen {β : Type} [Zero β] {F : Option ℕ → Option β} (n k : Option ℕ) (h : KeepsZero ((∃ v, n = some v) ∧ ∃ v, k = some v) F) :
    Value.mask (Functions.leN.apply k n) (F (chooseValue n k)) = F (chooseValue n k) := by
  obtain ⟨h1, h2⟩ := h
  cases n with
  | none => rw [show chooseValue none k = none by cases k <;> rfl, h1]; cases k <;> simp [Function2.apply, Value.mask]
  | some n => cases k with
    | none => rw [show chooseValue (some n) none = none from rfl, h1]; simp [Function2.apply, Value.mask]
    | some k =>
      by_cases hk : k ≤ n
      · rw [show Functions.leN.apply (some k) (some n) = some true by simp [Function2.apply, Functions.leN, hk]]; rfl
      · rw [show Functions.leN.apply (some k) (some n) = some false by simp [Function2.apply, Functions.leN, hk],
          show chooseValue (some n) (some k) = some 0 from congrArg some (Nat.choose_eq_zero_of_lt (Nat.lt_of_not_le hk)), h2 ⟨⟨n, rfl⟩, ⟨k, rfl⟩⟩]; rfl

theorem chosen_below {β : Type} [Zero β] {F : Option ℕ → Option β} (n k : Option ℕ) (h : KeepsZero ((∃ v, n = some v) ∧ ∃ v, k = some v) F) :
    Value.mask (Functions.ltN.apply k n) (F (chooseValue n (Functions.addN.apply k (some 1)))) = F (chooseValue n (Functions.addN.apply k (some 1))) := by
  rw [show Functions.ltN.apply k n = Functions.leN.apply (Functions.addN.apply k (some 1)) n by
    cases k <;> cases n <;> simp [Function2.apply, Functions.ltN, Functions.leN, Functions.addN, Nat.succ_le_iff]]
  refine chosen n _ ⟨h.1, fun p => h.2 ⟨p.1, ?_⟩⟩
  obtain ⟨v, hv⟩ := p.2
  cases k with
  | none => simp [Function2.apply] at hv
  | some k => exact ⟨k, rfl⟩

end KeepsZero
end QSym.Binding
