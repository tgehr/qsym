import QSym.Batch
import QSym.TrialRamp

/-! Certificates for projected additive paths with several independent
draws per visit. Increment proofs may read any one coordinate, then
combine by linearity. One projected transition covers the whole state. -/
noncomputable section
namespace QSym.BatchPath
open Distribution GeometricBind GeometricScope Batch
variable {σ τ α : Type} {ps : List ℚ}

/-- Sequential additive steps retain their common starting value. -/
theorem composeDrift {f g : ℕ → ℕ} {x y : ℕ} (p : Drift f x) (q : Drift g y) :
    Drift (fun n => g (f n)) (x+y) :=
  fun n => by dsimp only; rw [q,p,Nat.add_assoc]

theorem replaceDrift {f : ℕ → ℕ} {x y : ℕ} (p : Drift f x) (e : x = y) :
    Drift f y := e ▸ p

/-- The total accumulated increment starting from zero. -/
structure Flow (ps : List ℚ) (z : Bits ps → ℕ → ℕ) (v : ℕ → Counts ps → ℕ) : Prop where
  init : v 0 (zero ps) = 0
  next : ∀ b n k, Fits ps n k → v n k + z b n = v (n+1) (inc ps k b)

variable {f g : Bits ps → ℕ → ℕ} {u v : ℕ → Counts ps → ℕ}

theorem Flow.head (p : ℚ) (rest : List ℚ) {z : Bool → ℕ → ℕ} {a b c d : ℕ}
    (h : TrialPath.Linear z a b c d) :
    Flow (p::rest) (fun bs n => z bs.1 n)
      (fun n k => n*a+n.choose 2*b+k.1*c+(n-k.1)*d) := by
  constructor
  · simp [zero]
  · intro bs n k hk
    simpa only [Nat.zero_add] using TrialPath.advance 0 h bs.1 n k.1 hk.1

theorem Flow.tail (p : ℚ) (h : Flow ps f u) :
    Flow (p::ps) (fun bs n => f bs.2 n) (fun n k => u n k.2) :=
  ⟨h.init, fun bs n k hk => h.next bs.2 n k.2 hk.2⟩

theorem Flow.add (h : Flow ps f u) (k : Flow ps g v) :
    Flow ps (fun bs n => f bs n + g bs n) (fun n js => u n js + v n js) := by
  constructor
  · simp [h.init,k.init]
  · intro bs n js hj
    rw [← h.next bs n js hj, ← k.next bs n js hj]
    ring

theorem Flow.left (a : ℕ) (h : Flow ps f u) :
    Flow ps (fun bs n => a * f bs n) (fun n js => a * u n js) :=
  ⟨by simp [h.init], fun b n k hk => by rw [← h.next b n k hk, Nat.mul_add]⟩

theorem Flow.right (h : Flow ps f u) (a : ℕ) :
    Flow ps (fun bs n => f bs n * a) (fun n js => u n js * a) :=
  ⟨by simp [h.init], fun b n k hk => by rw [← h.next b n k hk, Nat.add_mul]⟩

theorem Flow.cond (i : ℕ) (h : Flow ps f u) (k : Flow ps g v) :
    Flow ps (fun bs n => TrialPath.select i (f bs n) (g bs n))
      (fun n js => TrialPath.select i (u n js) (v n js)) := by
  by_cases hi : i ≠ 0
  · simpa only [TrialPath.select, if_pos hi] using h
  · simpa only [TrialPath.select, if_neg hi] using k

theorem start (x : ℕ) (h : Flow ps f u) : x + u 0 (zero ps) = x := by rw [h.init,Nat.add_zero]
theorem advance (x : ℕ) (h : Flow ps f u) (b : Bits ps) (n : ℕ) (k : Counts ps) (hk : Fits ps n k) :
    (x + u n k) + f b n = x + u (n+1) (inc ps k b) := by rw [Nat.add_assoc,h.next b n k hk]

structure Path (ps : List ℚ) (step : Bits ps → σ → σ) (x : σ) (w : ℕ → Counts ps → σ) : Prop where
  init : w 0 (zero ps) = x
  next : ∀ b n k, Fits ps n k → step b (w n k) = w (n+1) (inc ps k b)

theorem empty (ps : List ℚ) : Path ps (fun _ (_ : Unit) => ()) () (fun _ _ => ()) :=
  ⟨rfl, fun _ _ _ _ => rfl⟩

theorem drop (n : ℕ) (p : ℚ) (d : ℕ → C α) (e : C α) (h : ∀ j, Same (d j) e) :
    Same (WalkTrials.trials n p d) e :=
  (WalkTrials.trials_congr n p d (fun _ => e) h).trans (WalkTrials.trials_const n p e)

/-- Hide arbitrary unsolved state and any subset of the count coordinates. -/
theorem lift (q : ℚ) (ps : List ℚ) (hq : 0 ≤ q ∧ q < 1) (hp : Good ps)
    (f : Bits ps → σ → σ) (x : σ) (pr : σ → τ) (put : τ → σ → σ)
    {step : Bits ps → τ → τ} {w : ℕ → Counts ps → τ}
    (p : Path ps step (pr x) w) (map : ∀ b y, pr (f b y) = step b (pr y))
    (rebuild : ∀ y, put (pr y) y = y) (k : σ → C α)
    (g : ℕ → Counts ps → C α) (out : ℕ → C α)
    (h : ∀ n j y, Same (k (put (w n j) y)) (g n j))
    (shrink : ∀ n, Same (row ps n (g n)) (out n)) :
    Same (bindValue (loop q ps f x) (some k)) (draw q out) := by
  refine (project q ps hq hp f x pr step map k w p.init p.next g ?_).trans
    (draw_congr _ _ _ shrink)
  intro n j y hy
  simpa only [← hy,rebuild] using h n j y

#qsym_check_axioms lift
#qsym_check_axioms drop
#qsym_check_axioms start
#qsym_check_axioms advance
#qsym_check_axioms Flow.head
#qsym_check_axioms Flow.tail
#qsym_check_axioms Flow.add
#qsym_check_axioms Flow.left
#qsym_check_axioms Flow.right
#qsym_check_axioms Flow.cond
end QSym.BatchPath
