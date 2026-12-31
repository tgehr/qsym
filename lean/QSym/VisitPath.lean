import QSym.VisitTree
import QSym.WalkProjection

/-! Additive paths through a finite partition of the source choices.
A coordinate constant on a whole subtree only needs its incoming count. -/
noncomputable section
namespace QSym.VisitPath
open VisitTree
open Batch (Bits)

variable {t l r : Tree} {e : Event t → ℕ} {w : ℕ → Keys t → ℕ}

structure Flow (t : Tree) (e : Event t → ℕ) (w : ℕ → Keys t → ℕ) : Prop where
  init : w 0 (zero t) = 0
  next : ∀ b n k, Fits t n k → w n k + e b = w (n+1) (inc t k b)

theorem Flow.fixed (t : Tree) (x : ℕ) :
    Flow t (fun _ => x) (fun n _ => n*x) :=
  ⟨Nat.zero_mul x, fun _ n _ _ => (Nat.succ_mul n x).symm⟩

theorem Flow.fork (c d : ℕ) {a : Event l → ℕ} {b : Event r → ℕ}
    {u : ℕ → Keys l → ℕ} {v : ℕ → Keys r → ℕ} (left : Flow l a u) (right : Flow r b v) :
    Flow (.split c d l r) (Sum.elim a b)
      (fun n k => u k.1 k.2.1 + v (n-k.1) k.2.2) := by
  constructor
  · exact (congrArg₂ Nat.add left.init right.init).trans rfl
  · intro z n k hk
    rw [Fits] at hk
    cases z with
    | inl x =>
      simp only [Sum.elim_inl, inc, Nat.add_sub_add_right]
      rw [Nat.add_right_comm, left.next x _ _ hk.2.1]
    | inr y =>
      simp only [Sum.elim_inr, inc, Nat.add_assoc]
      rw [right.next y _ _ hk.2.2]
      rw [Nat.succ_sub hk.1]

theorem Flow.left (r : Tree) (h : Flow t e w) :
    Flow (.cross t r) (fun b => e b.1) (fun n k => w n k.1) :=
  ⟨h.init, fun b n k hk => h.next b.1 n k.1 hk.1⟩

theorem Flow.right (l : Tree) (h : Flow t e w) :
    Flow (.cross l t) (fun b => e b.2) (fun n k => w n k.2) :=
  ⟨h.init, fun b n k hk => h.next b.2 n k.2 hk.2⟩

/-- Restore time-dependent deterministic summands *after* classifying
fresh effects. Summing a ramp needs the global clock, independently of
which event occurred on each visit. -/
structure Path (t : Tree) (z : Event t → ℕ → ℕ) (v : ℕ → Keys t → ℕ) : Prop where
  init : v 0 (zero t) = 0
  next : ∀ b n k, Fits t n k → v n k + z b n = v (n+1) (inc t k b)

variable {z z' : Event t → ℕ → ℕ} {v : ℕ → Keys t → ℕ}

theorem Path.event (h : Flow t e w) : Path t (fun b _ => e b) w :=
  ⟨h.init, h.next⟩

theorem Path.ramp (t : Tree) {f : ℕ → ℕ} {a b : ℕ} (p : GeometricScope.Ramp f a b) :
    Path t (fun _ => f) (fun n _ => n*a + n.choose 2*b) := by
  constructor
  · simp
  · intro _ n _ _
    simpa only [Nat.zero_add] using GeometricScope.rampNext 0 p n

theorem Path.add (h : Path t z w) (g : Path t z' v) :
    Path t (fun b n => z b n + z' b n) (fun n k => w n k + v n k) := by
  constructor
  · simp [h.init, g.init]
  · intro b n k hk
    rw [← h.next b n k hk, ← g.next b n k hk]
    ring

theorem Path.scaleLeft (x : ℕ) (h : Path t z w) :
    Path t (fun b n => x * z b n) (fun n k => x * w n k) :=
  ⟨by simp [h.init], fun b n k hk => by rw [← h.next b n k hk, Nat.mul_add]⟩

theorem Path.scaleRight (h : Path t z w) (x : ℕ) :
    Path t (fun b n => z b n * x) (fun n k => w n k * x) :=
  ⟨by simp [h.init], fun b n k hk => by rw [← h.next b n k hk, Nat.add_mul]⟩

theorem Path.branch (x : ℕ) (h : Path t z w) (g : Path t z' v) :
    Path t (fun b n => TrialPath.select x (z b n) (z' b n))
      (fun n k => TrialPath.select x (w n k) (v n k)) := by
  by_cases hx : x ≠ 0
  · simpa only [TrialPath.select, if_pos hx] using h
  · simpa only [TrialPath.select, if_neg hx] using g

theorem start (x : ℕ) (h : Path t z w) : x + w 0 (zero t) = x := by
  rw [h.init,Nat.add_zero]

theorem advance (x : ℕ) (h : Path t z w) (b : Event t) (n : ℕ) (k : Keys t) (hk : Fits t n k) :
    (x + w n k) + z b n = x + w (n+1) (inc t k b) := by
  rw [Nat.add_assoc,h.next b n k hk]

/-- Use the same recoding for every register, even if the register by
itself would admit a different, coarser partition. -/
def tag {ps : List ℚ} {f : Bits ps → Event t} (_ : Codes ps t f) := f
def effect (_ : Flow t e w) := e

/-- Split only on bits that can affect the projected update. A whole
unused suffix can be discharged by a single pointwise identity. -/
theorem both (p : ℚ) (ps : List ℚ) (P : Bits (p::ps) → Prop)
    (yes : ∀ b, P (true,b)) (no : ∀ b, P (false,b)) : ∀ b, P b := by
  rintro ⟨b,bs⟩
  cases b
  · exact no bs
  · exact yes bs

#qsym_check_axioms Flow.fixed
#qsym_check_axioms Flow.fork
#qsym_check_axioms Flow.left
#qsym_check_axioms Flow.right
#qsym_check_axioms Path.event
#qsym_check_axioms Path.ramp
#qsym_check_axioms Path.add
#qsym_check_axioms Path.scaleLeft
#qsym_check_axioms Path.scaleRight
#qsym_check_axioms Path.branch
#qsym_check_axioms start
#qsym_check_axioms advance
#qsym_check_axioms both
end QSym.VisitPath
