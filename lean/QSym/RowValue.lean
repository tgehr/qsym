import QSym.RowLaw

/-! Rows that are written out, as the results of programs. -/
noncomputable section
namespace QSym.Distribution.Rows
variable {β : Type}

/-- The entries from the place `k` on. There is nothing behind them. -/
def Listed (g : ℕ → Option β) : ℕ → List β → Prop
  | k, [] => ∀ i, k ≤ i → g i = none
  | k, v :: vs => g k = some v ∧ Listed g (k+1) vs

private theorem listed_from {g : ℕ → Option β} : ∀ {vs : List β} {k : ℕ}, Listed g k vs → ∀ i, g (k + i) = vs[i]?
  | [], k, h, i => by rw [h (k+i) (Nat.le_add_right k i)]; rfl
  | v :: vs, k, h, 0 => h.1
  | v :: vs, k, h, i + 1 => by
    rw [show k + (i + 1) = k + 1 + i by omega, listed_from h.2 i]; rfl

theorem listed (vs : List β) {n : Option ℕ} {m : ℕ} {g : ℕ → Option β} (hn : n = some m) (hm : m = vs.length) (h : Listed g 0 vs) : Tensor.pairValue n (Tensor.consValue (some g) Tensor.nilValue) = some (row vs) := by
  subst hn hm
  obtain rfl : g = fun i => vs[i]? := funext fun i => by rw [← listed_from h i, Nat.zero_add]
  rfl

/-- The row with the entries `v` at the first `n` places. -/
def spread (n : ℕ) (v : ℕ → β) : Row β := (n, ![fun i => if i < n then some (v i) else none])

theorem spreads {n : Option ℕ} {m : ℕ} {g : ℕ → Option β} {v : ℕ → β} (hn : n = some m) (h : ∀ i, g i = if i < m then some (v i) else none) :
    Tensor.pairValue n (Tensor.consValue (some g) Tensor.nilValue) = some (spread m v) := by
  subst hn
  obtain rfl : g = fun i => if i < m then some (v i) else none := funext h
  rfl
theorem place_spread (g : β → ℝ) {n i : ℕ} (v : ℕ → β) (hi : i < n) : place g i (spread n v) = g (v i) := by
  show ((if i < n then some (v i) else none).map g).getD 0 = _
  rw [if_pos hi]; rfl
#qsym_check_axioms listed
#qsym_check_axioms spreads
#qsym_check_axioms place_spread
end QSym.Distribution.Rows
