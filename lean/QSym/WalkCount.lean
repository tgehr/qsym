import QSym.GeometricScope

/-! Interpret deterministic repetitions with the same trajectory used for
geometric stopping. The iteration count can depend on earlier samples.
The exit is a pure state return, and the continuation is unrestricted. -/
namespace QSym.WalkCount
open Distribution GeometricBind GeometricScope

variable {σ α P : Type} {f : σ → σ} {x : σ} {u : ℕ → σ}

private theorem follow (exit : σ → P) (n : ℕ) (p : Path f x u) :
    Nat.rec (motive := fun _ => σ → P) exit (fun _ next s => next (f s)) n x =
      exit (u n) := by
  suffices h : ∀ i, Nat.rec (motive := fun _ => σ → P) exit
      (fun _ next s => next (f s)) n (u i) = exit (u (i+n)) by
    simpa only [p.init, Nat.zero_add] using h 0
  induction n with
  | zero => intro i; rfl
  | succ n ih =>
    intro i
    change Nat.rec (motive := fun _ => σ → P) exit
      (fun _ next s => next (f s)) n (f (u i)) = _
    rw [p.next, ih, Nat.succ_add, Nat.add_succ]

/-- Keep the source loop head until its count is abstract. Comparing two
expanded recursors at a large literal count can unroll the entire loop. -/
def Implements (loop : ℕ → (σ → (σ → P) → P) → σ → (σ → P) → P) : Prop :=
  ∀ n body init exit, loop n body init exit =
    Nat.rec (motive := fun _ => σ → P) exit (fun _ next s => body s next) n init

theorem lift (run : P → C σ) (exit : σ → P)
    (he : ∀ s, run (exit s) = some (.dirac s))
    (loop : ℕ → (σ → (σ → P) → P) → σ → (σ → P) → P) (hl : Implements loop)
    (n : ℕ) (p : Path f x u)
    (k : σ → C α) (d : C α) (h : Same (k (u n)) d) :
    Same (bindValue (run (loop n (fun s next => next (f s)) x exit)) (some k)) d := by
  intro t
  rw [hl, follow exit n p, he, probe_bind]
  exact h t

/-- Also abstract the argument of the trajectory so projections from
large polynomial states do not normalize Pascal's recurrence. -/
theorem specialize (run : P → C σ) (exit : σ → P)
    (he : ∀ s, run (exit s) = some (.dirac s))
    (loop : ℕ → (σ → (σ → P) → P) → σ → (σ → P) → P) (hl : Implements loop)
    (n : ℕ) (p : Path f x u)
    (k : σ → C α) (d : C α) (h : ∀ m, m = n → Same (k (u m)) d) :
    Same (bindValue (run (loop n (fun s next => next (f s)) x exit)) (some k)) d :=
  lift run exit he loop hl n p k d (h n rfl)

theorem drop (run : P → C σ) (exit : σ → P)
    (he : ∀ s, run (exit s) = some (.dirac s))
    (loop : ℕ → (σ → (σ → P) → P) → σ → (σ → P) → P) (hl : Implements loop)
    (n : ℕ) (p : Path f x u) (z : C α) :
    Same (bindValue (run (loop n (fun s next => next (f s)) x exit)) (some fun _ => z)) z :=
  lift run exit he loop hl n p (fun _ => z) z (Same.refl z)

/-- Checking a literal count takes work proportional to its basis order. -/
theorem numeral (n k v : ℕ) (h : decide (n.descFactorial k / k.factorial = v) = true) :
    n.choose k = v :=
  (Nat.choose_eq_descFactorial_div_factorial n k).trans (of_decide_eq_true h)

theorem congr (k : ℕ) {x y : ℕ} (h : x = y) : x.choose k = y.choose k :=
  congrArg (fun n : ℕ => n.choose k) h

#qsym_check_axioms numeral
#qsym_check_axioms congr
#qsym_check_axioms lift
#qsym_check_axioms specialize
#qsym_check_axioms drop
end QSym.WalkCount
