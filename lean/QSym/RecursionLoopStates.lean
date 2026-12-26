import QSym.RecursionLoop

/-! The observations of a random loop with several accumulators: they are the
values of the recursion that its rows of observations are. -/
namespace QSym.Accumulate
open Recursion

variable {α σ τ R : Type}

/-- The observations `O` of a ranked recursion with the rows `F`, whose
observations are the rows `T` of the observations, are those of the ranked
recursion with the rows `T`. -/
theorem observed_ranked {rank : α → ℕ} {F : (α → Option σ) → α → Option σ} {T : (α → Option R) → α → Option R}
    (hF : Distribution.Atomic.ReadsLower rank F) (hT : Distribution.Atomic.ReadsLower rank T) (O : Option σ → Option R)
    (linear : ∀ k x, O (F k x) = T (fun y => O (k y)) x) (x : α) :
    O (Distribution.Atomic.rankedValue rank F x) = Distribution.Atomic.rankedValue rank T x :=
  congrFun (Distribution.Atomic.rankedValue_unique hT (f := fun x => O (Distribution.Atomic.rankedValue rank F x))
    (funext fun x => (linear (Distribution.Atomic.rankedValue rank F) x).symm.trans (congrArg O (Distribution.Atomic.rankedValue_unfold hF x)))) x

theorem below_paired (g k : ℕ × τ → Option R) (n : ℕ) (h : ∀ y, y.1 < n → g y = k y) {w w' : Option τ} (e : w = w') :
    (Tensor.pairValue (Functions.subN.apply (some n) (some 1)) w).bind g =
      (Tensor.pairValue (Functions.subN.apply (some n) (some 1)) w').bind k := by
  subst e
  cases n with
  | zero => simp [Tensor.pairValue, Function2.apply, Functions.subN]
  | succ n =>
    have e : Functions.subN.apply (some (n+1)) (some 1) = some n := by simp [Function2.apply, Functions.subN]
    rw [e]
    cases w with
    | none => rfl
    | some v => exact h (n, v) (Nat.lt_succ_self n)

theorem below_consed {m : ℕ} (g k : (Fin (m+1) → ℕ) → Option R) (n : ℕ) (h : ∀ y, y ⟨0, Nat.succ_pos m⟩ < n → g y = k y) {w w' : Option (Fin m → ℕ)} (e : w = w') :
    (Tensor.consValue (Functions.subN.apply (some n) (some 1)) w).bind g =
      (Tensor.consValue (Functions.subN.apply (some n) (some 1)) w').bind k := by
  subst e
  cases n with
  | zero => simp [Tensor.consValue, Function2.apply, Functions.subN]
  | succ n =>
    have e : Functions.subN.apply (some (n+1)) (some 1) = some n := by simp [Function2.apply, Functions.subN]
    rw [e]
    cases w with
    | none => rfl
    | some v => exact h (Fin.cases (motive := fun _ => ℕ) n v) (show n < n + 1 from Nat.lt_succ_self n)

/-- What holds of a number before a vector holds of any longer vector. -/
theorem at_consed {m : ℕ} {P : (Fin (m+1) → ℕ) → Prop} (h : ∀ n (v : Fin m → ℕ), P (Fin.cases (motive := fun _ => ℕ) n v)) (x : Fin (m+1) → ℕ) : P x := by
  have e : (Fin.cases (motive := fun _ => ℕ) (x 0) (fun i => x i.succ) : Fin (m+1) → ℕ) = x := funext (Fin.cases rfl (fun _ => rfl))
  have t := h (x 0) (fun i => x i.succ)
  rwa [e] at t

end QSym.Accumulate
