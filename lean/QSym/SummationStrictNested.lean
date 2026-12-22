import QSym.SummationStrict
import QSym.Binding

/-! Series of a scalar of the index times sums whose terms are factors that do
not read the index times sums of such terms again, as the rows of the moments
of a recursion with closed draws that calls itself twice read the moments of
both calls: each term is still present at every index or at none. -/

namespace QSym.SummationStrict
open Summation

/-- A factor that does not read the index times terms present at every index or
at none. -/
theorem allOrNone_scaled (a : Option ℝ) {F : ℕ → Option ℝ} (h : AllOrNone F) :
    value norm (some fun k => Value.mul a (F k)) = Value.mul a (value norm (some F)) ∧
      AllOrNone (fun k => Value.mul a (F k)) := by
  rcases h with hn | hs
  · have h' : ∀ k, Value.mul a (F k) = none := fun k => by
      rw [show F k = none from hn k]
      cases a <;> rfl
    refine ⟨?_, .inl h'⟩
    rw [value_all_none h', value_all_none hn]
    cases a <;> rfl
  · exact scaled a F hs

/-- A factor that does not read the index times a sum linear against `C`. -/
theorem Linear.scaled (a : Option ℝ) {C S : ℕ → Option ℝ} {v : Option ℝ} (h : Linear C S v) :
    Linear C (fun k => Value.mul a (S k)) (Value.mul a v) := by
  obtain ⟨hv, hn⟩ := h
  have e : (fun k => Value.mul (C k) (Value.mul a (S k))) = fun k => Value.mul a (Value.mul (C k) (S k)) :=
    funext fun k => mul_left_comm' _ _ _
  show value norm (some fun k => Value.mul (C k) (Value.mul a (S k))) = _ ∧
    AllOrNone fun k => Value.mul (C k) (Value.mul a (S k))
  rw [e, ← hv]
  exact allOrNone_scaled a hn

/-- A sum linear against `C` times a factor that does not read the index. -/
theorem Linear.scaledRight (a : Option ℝ) {C S : ℕ → Option ℝ} {v : Option ℝ} (h : Linear C S v) :
    Linear C (fun k => Value.mul (S k) a) (Value.mul v a) := by
  obtain ⟨hv, hn⟩ := h
  have e : (fun k => Value.mul (C k) (Value.mul (S k) a)) = fun k => Value.mul a (Value.mul (C k) (S k)) :=
    funext fun k => by rw [mul_comm' (S k) a, mul_left_comm']
  show value norm (some fun k => Value.mul (C k) (Value.mul (S k) a)) = _ ∧
    AllOrNone fun k => Value.mul (C k) (Value.mul (S k) a)
  rw [e, mul_comm' v a, ← hv]
  exact allOrNone_scaled a hn

/-- A sum linear against `C` inside a guard that does not read the index. -/
theorem Linear.guarded (G : Option Bool) {C S : ℕ → Option ℝ} {v : Option ℝ} (h : Linear C S v) :
    Linear C (fun k => Binding.guardValue G (S k)) (Binding.guardValue G v) := by
  rcases G with _ | b
  · have hn : ∀ k, Value.mul (C k) (Binding.guardValue none (S k)) = none := fun k => by
      simp [Binding.guardValue, Value.mul]
    exact ⟨by rw [value_all_none hn]; simp [Binding.guardValue], .inl hn⟩
  · cases b with
    | false =>
      have hn : ∀ k, Value.mul (C k) (Binding.guardValue (some false) (S k)) = none := fun k => by
        simp [Binding.guardValue, Value.mul]
      exact ⟨by rw [value_all_none hn]; simp [Binding.guardValue], .inl hn⟩
    | true =>
      have hg : ∀ x : Option ℝ, Binding.guardValue (some true) x = x := fun x => by simp [Binding.guardValue]
      simp only [hg]
      exact h

end QSym.SummationStrict
