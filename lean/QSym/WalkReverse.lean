import QSym.WalkCount

/-! Permuting the indices of a counted walk. The random draws keep their
original order. Only the deterministic labels supplied to the updates move. -/
namespace QSym.WalkReverse

variable {σ E P : Type}

private def schedule (draw : (E → P) → P) (step : Nat → E → σ → σ) (exit : σ → P) :
    List Nat → σ → P
  | [], x => exit x
  | i :: is, x => draw fun e => schedule draw step exit is (step i e x)

/-- Extract the sequence of indices from the state using the counter invariant. -/
private theorem extract (loop : ℕ → (σ → (σ → P) → P) → σ → (σ → P) → P)
    (hl : WalkCount.Implements loop) (n : Nat) (a : Nat → Nat)
    (idx : σ → Nat) (draw : (E → P) → P) (step : Nat → E → σ → σ)
    (adv : ∀ i e x, idx (step i e x) = idx x + 1) (x : σ) (exit : σ → P) :
    loop n (fun s next => draw (fun e => next (step (a (idx s)) e s))) x exit =
      schedule draw step exit ((List.range' (idx x) n).map a) x := by
  rw [hl]
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [List.range'_succ, List.map_cons, schedule]
    apply congrArg draw
    funext e
    rw [ih, adv]

/-- An adjacent swap changes neither the first nor the second draw. The
commutation hypothesis identifies the states fed to the remaining steps. -/
private theorem permute (draw : (E → P) → P) (step : Nat → E → σ → σ)
    (comm : ∀ i j e f x, step i e (step j f x) = step j e (step i f x))
    (exit : σ → P) {a b : List Nat} (p : a.Perm b) (x : σ) :
    schedule draw step exit a x = schedule draw step exit b x := by
  induction p generalizing x with
  | nil => rfl
  | cons i p ih =>
    rw [schedule, schedule]
    exact congrArg draw (funext fun e => ih (step i e x))
  | swap i j is =>
    simp only [schedule]
    apply congrArg draw
    funext e
    apply congrArg draw
    funext f
    rw [comm i j f e x]
  | trans _ _ ih₁ ih₂ => exact (ih₁ x).trans (ih₂ x)

theorem reverse (loop : ℕ → (σ → (σ → P) → P) → σ → (σ → P) → P)
    (hl : WalkCount.Implements loop) (n : Nat) (a b : Nat → Nat)
    (hab : ∀ t, t < n → a t = b (n-1-t)) (idx : σ → Nat)
    (draw : (E → P) → P) (step : Nat → E → σ → σ)
    (adv : ∀ i e x, idx (step i e x) = idx x + 1)
    (comm : ∀ i j e f x, step i e (step j f x) = step j e (step i f x))
    (x : σ) (hx : idx x = 0) (exit : σ → P) :
    loop n (fun s next => draw (fun e => next (step (a (idx s)) e s))) x exit =
    loop n (fun s next => draw (fun e => next (step (b (idx s)) e s))) x exit := by
  have h : (List.range n).map a = ((List.range n).map b).reverse := by
    apply List.ext_getElem (by simp)
    intro t ht _
    rw [List.getElem_map, List.getElem_range, List.getElem_reverse,
        List.getElem_map, List.getElem_range, List.length_map, List.length_range]
    exact hab t (by simpa using ht)
  rw [extract loop hl n a idx draw step adv, extract loop hl n b idx draw step adv,
      hx, ← List.range_eq_range', h]
  exact permute draw step comm exit (List.reverse_perm _) x

#qsym_check_axioms reverse

open Distribution GeometricBind in
theorem transfer {α : Type} (run : P → C σ) (k : σ → C α) (d : C α) {p q : P}
    (eq : p = q) (h : Same (bindValue (run q) (some k)) d) :
    Same (bindValue (run p) (some k)) d :=
  eq.symm ▸ h

#qsym_check_axioms transfer
end QSym.WalkReverse
