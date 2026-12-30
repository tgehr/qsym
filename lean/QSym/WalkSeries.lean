import QSym.WalkArithmetic

/-! Verify the coefficients of the displayed series separately from
the solution of the recurrence. -/
noncomputable section
namespace QSym.GeometricScope
open Distribution GeometricBind

variable {α : Type}

/-- Runtime-length rows carry the length and one partial lookup function. -/
def storeRow {n : ℕ} (v : Fin n → α) : ℕ × (Fin 1 → ℕ → Option α) :=
  (n,fun _ i => if h : i < n then some (v ⟨i,h⟩) else none)

def series (w : ℕ → ℝ) (g : ℕ → C α) : C α :=
  sumNatValue (some fun i => scaleValue (some (w i)) (g i))

theorem coefficients (a b : ℕ) (hb : 0 < b) (d e : ℕ → C α)
    (tail : ∀ i, d i = e i) :
    GeometricBind.draw (rate a b) d =
      series (fun i => ratio b (a+b) * (ratio a (a+b))^i) e := by
  have hr : (rate a b : ℝ) = ratio a (a+b) := by simp [rate, ratio]
  have h : 1 - ratio a (a+b) = ratio b (a+b) := by
    have p : (0:ℝ) < (a:ℝ) + b := by positivity
    simp only [ratio, Nat.cast_add]
    field_simp
  rw [funext tail]
  simp only [GeometricBind.draw, series, hr, h]

theorem half (d e : ℕ → C α) (tail : ∀ i, d i = e i) :
    GeometricBind.draw (rate 1 1) d = series (fun i => (1/2 : ℝ)^(i+1)) e := by
  rw [coefficients 1 1 one_pos d e tail]
  have h : ratio 1 (1+1) = 1/2 := by norm_num [ratio]
  simp only [h, pow_succ']

theorem seriesMass {d e : C α} (h : d = e) (m : massValue d = some 1) :
    massValue e = some 1 := h ▸ m

end QSym.GeometricScope
