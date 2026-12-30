import QSym.WalkTrials

/-! Verify deterministic effects of a fresh Boolean step independently
of the stopping law and of any continuation. Only the projected state
has to admit a trajectory. -/
noncomputable section
namespace QSym.TrialPath
open Distribution GeometricBind GeometricScope WalkTrials

variable {σ τ α : Type} {z w : Bool → ℕ} {a b c d e f : ℕ}

def select (i x y : ℕ) := if i ≠ 0 then x else y

theorem gates (i : Bool) {x y x' y' : ℕ} (p : x = x') (q : y = y') :
    select i.toNat x y = i.toNat * x' + (!i).toNat * y' := by
  cases i <;> simp [select,p,q]

theorem driftIf (i : ℕ) {u v : ℕ → ℕ} (p : Drift u a) (q : Drift v b) :
    Drift (fun x => select i (u x) (v x)) (select i a b) := by
  unfold select
  split <;> assumption

/-- Separate common, success-only and failure-only parts without subtraction. -/
structure Slope (z : Bool → ℕ) (a b c : ℕ) : Prop where
  miss : z false = a+c
  hit : z true = a+b

theorem Slope.fixed (v : ℕ) : Slope (fun _ => v) v 0 0 := ⟨rfl,rfl⟩
theorem Slope.bit : Slope Bool.toNat 0 1 0 := ⟨rfl,rfl⟩
theorem Slope.add (p : Slope z a b c) (q : Slope w d e f) :
    Slope (fun i => z i + w i) (a+d) (b+e) (c+f) :=
  ⟨by rw [p.miss,q.miss]; ring, by rw [p.hit,q.hit]; ring⟩
theorem Slope.mul (p : Slope z a b c) (q : Slope w d e f) :
    Slope (fun i => z i * w i) (a*d) (a*e+b*d+b*e) (a*f+c*d+c*f) :=
  ⟨by rw [p.miss,q.miss]; ring, by rw [p.hit,q.hit]; ring⟩
theorem Slope.branch (p : Slope z a b c) (q : Slope w d e f) :
    Slope (fun i => select i.toNat (z i) (w i)) 0 (a+b) (d+f) :=
  ⟨by simp [select,q.miss], by simp [select,p.hit]⟩
theorem Slope.cond (i : ℕ) (p : Slope z a b c) (q : Slope w d e f) :
    Slope (fun j => select i (z j) (w j)) (select i a d) (select i b e) (select i c f) := by
  unfold select
  by_cases h : i ≠ 0
  · simpa only [if_pos h] using p
  · simpa only [if_neg h] using q

structure Path (step : Bool → σ → σ) (seed : σ) (u : ℕ → ℕ → σ) : Prop where
  init : u 0 0 = seed
  miss : ∀ n k, k ≤ n → step false (u n k) = u (n+1) k
  hit : ∀ n k, k ≤ n → step true (u n k) = u (n+1) (k+1)

theorem empty : Path (fun _ (_ : Unit) => ()) () (fun _ _ => ()) :=
  ⟨rfl,fun _ _ _ => rfl,fun _ _ _ => rfl⟩

theorem lift (a b c d : ℕ) (hb : 0 < b) (hd : 0 < d) (f : Bool → σ → σ) (x : σ)
    (pr : σ → τ) (put : τ → σ → σ) {step : Bool → τ → τ} {u : ℕ → ℕ → τ}
    (p : Path step (pr x) u) (map : ∀ b y, pr (f b y) = step b (pr y))
    (rebuild : ∀ y, put (pr y) y = y) (k : σ → C α) (g : ℕ → ℕ → C α)
    (h : ∀ n j y, Same (k (put (u n j) y)) (g n j)) :
    Same (bindValue (WalkTrials.loop (rate a b) (rate c d) f x) (some k))
      (draw (rate a b) (fun n => trials n (rate c d) (g n))) := by
  apply projectCount _ _ (valid a b hb) (admissible c d hd) f x pr step map k u
    p.init p.miss p.hit g
  intro n j y hy
  simpa only [← hy,rebuild] using h n j y

theorem hide (q p : ℚ) (d : C α) (g : ℕ → C α)
    (h : Same d (draw q (fun n => trials n p (fun _ => g n)))) :
    Same d (draw q g) :=
  h.trans (draw_congr _ _ _ (fun n => trials_const n _ (g n)))

#qsym_check_axioms lift
#qsym_check_axioms hide
#qsym_check_axioms gates
end QSym.TrialPath
