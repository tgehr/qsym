import QSym.VisitTree
import QSym.VisitMoment

/-! Polynomial probes of a tree of conditional visit counts. At a split,
the count and its complement become the trial numbers of the two children.
At a product, both children have the same trial number. Their averages
factor at fixed time, before the shared stopping time is integrated. -/
noncomputable section
namespace QSym.VisitRead
open Distribution Distribution.Atomic GeometricBind GeometricScope VisitTree TrialMoments

abbrev Powers : Tree → Type
  | .leaf => Unit
  | .split _ _ l r => (ℕ × ℕ) × Powers l × Powers r
  | .cross l r => Powers l × Powers r

def origin : (t : Tree) → Powers t
  | .leaf => ()
  | .split _ _ l r => ((0,0),origin l,origin r)
  | .cross l r => (origin l,origin r)

def specs : (t : Tree) → Powers t → VisitMoment.Spec
  | .leaf, _ => .leaf
  | .split c d l r, w =>
    .split c d w.1.1 w.1.2 (specs l w.2.1) (specs r w.2.2)
  | .cross l r, w => .cross (specs l w.1) (specs r w.2)

def weight : (t : Tree) → Powers t → ℕ → Keys t → ℝ
  | .leaf, _, _, _ => 1
  | .split _ _ l r, w, i, j =>
    (j.1:ℝ)^w.1.1 * (↑(i-j.1:ℕ):ℝ)^w.1.2 *
      (weight l w.2.1 j.1 j.2.1 * weight r w.2.2 (i-j.1) j.2.2)
  | .cross l r, w, i, j => weight l w.1 i j.1 * weight r w.2 i j.2

def avg : (t : Tree) → ℕ → (Keys t → ℝ) → ℝ
  | .leaf, _, g => g ()
  | .split c d l r, i, g =>
    bin (rate c d) i (fun j => avg l j (fun a => avg r (i-j) (fun b => g (j,a,b))))
  | .cross l r, i, g => avg l i (fun a => avg r i (fun b => g (a,b)))

private theorem scale (t : Tree) (i : ℕ) (x : ℝ) (f : Keys t → ℝ) :
    avg t i (fun j => x*f j) = x * avg t i f := by
  induction t generalizing i with
  | leaf => rfl
  | split c d l r ihl ihr =>
    simp only [avg, bin, ihr, ihl, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  | cross l r ihl ihr => simp only [avg, ihr, ihl]

private theorem scaleRight (t : Tree) (i : ℕ) (x : ℝ) (f : Keys t → ℝ) :
    avg t i (fun j => f j*x) = avg t i f * x := by
  simpa only [mul_comm x] using scale t i x f

private theorem averageAdd (t : Tree) (i : ℕ) (f g : Keys t → ℝ) :
    avg t i (fun j => f j + g j) = avg t i f + avg t i g := by
  induction t generalizing i with
  | leaf => rfl
  | split c d l r ihl ihr =>
    simp only [avg, bin, ihr, ihl, mul_add, Finset.sum_add_distrib]
  | cross l r ihl ihr => simp only [avg, ihr, ihl]

private theorem origin_weight (t : Tree) (i : ℕ) (j : Keys t) :
    weight t (origin t) i j = 1 := by
  induction t generalizing i with
  | leaf => rfl
  | split c d l r ihl ihr | cross l r ihl ihr => simp [weight,origin,ihl,ihr]

private theorem product (t : Tree) (w : Powers t) (i : ℕ) :
    avg t i (weight t w i) = VisitMoment.val (specs t w) i := by
  induction t generalizing i with
  | leaf => rfl
  | split c d l r ihl ihr | cross l r ihl ihr =>
    simp only [avg, weight, scale, scaleRight, ihl, ihr, specs, VisitMoment.val]

private theorem readRow {α : Type} (t : Tree) (i : ℕ) (g : Keys t → C α)
    (test : α → Option ℝ) (f : Keys t → ℝ) (h : ∀ j, Reads (g j) test (f j)) :
    Reads (row t i g) test (avg t i f) := by
  induction t generalizing i with
  | leaf => exact h ()
  | split c d l r ihl ihr =>
    unfold Reads at *
    rw [row, WalkTrials.probe_trials, avg]
    unfold Recursion.Walk.total bin
    apply Recursion.Walk.finite_values
    intro j _
    dsimp only
    rw [ihl j _ (fun a => avg r (i-j) (fun b => f (j,a,b)))
      (fun a => ihr (i-j) _ (fun b => f (j,a,b)) (fun b => h (j,a,b)))]
    rfl
  | cross l r ihl ihr =>
    rw [row, avg]
    exact ihl i _ _ (fun a => ihr i _ _ (fun b => h (a,b)))

abbrev Table (rs : Tree) := ℕ → ℕ → Powers rs → ℝ
abbrev Probe (rs : Tree) := ℕ → Keys rs → ℝ
variable {rs : Tree} {f g : Probe rs} {T U : Table rs → Table rs}

def Valid (rs : Tree) (q : ℝ) (f : Probe rs) (G : Table rs) : Prop :=
  ∀ n t w, HasSum (fun i : ℕ => (1-q)*q^i*((i:ℝ)^(n:ℕ) * (i.choose 2:ℝ)^(t:ℕ) *
    avg rs i (fun j => weight rs w i j * f i j))) (G n t w)

def initialTable (a b : ℕ) (rs : Tree) : Table rs :=
  fun n t w => VisitMoment.moment a b (specs rs w) n t

private theorem initial (a b : ℕ) (hb : 0 < b) (rs : Tree) :
    Valid rs (rate a b) (fun _ _ => 1) (initialTable a b rs) := by
  intro n t w
  simpa only [mul_one, product, initialTable] using VisitMoment.moments a b hb (specs rs w) n t

def Factor (f : Probe rs) (T : Table rs → Table rs) : Prop :=
  ∀ (q : ℝ) (v : Probe rs) (G : Table rs), Valid rs q v G →
    Valid rs q (fun i j => f i j * v i j) (T G)

theorem Factor.fixed (rs : Tree) (c : ℝ) :
    Factor (rs := rs) (fun _ _ => c) (fun G n t w => c * G n t w) := by
  intro q v G h n t w
  convert (h n t w).mul_left c using 1
  funext i
  simp only [mul_left_comm (weight rs w i _) c, scale]
  ring

theorem Factor.index (rs : Tree) :
    Factor (rs := rs) (fun i _ => (i:ℝ)) (fun G n t w => G (n+1) t w) := by
  intro q v G h n t w
  convert h (n+1) t w using 1
  funext i
  simp only [mul_left_comm (weight rs w i _) (i:ℝ), scale, pow_succ]
  ring

theorem Factor.choose (rs : Tree) :
    Factor (rs := rs) (fun i _ => (i.choose 2:ℝ)) (fun G n t w => G n (t+1) w) := by
  intro q v G h n t w
  convert h n (t+1) w using 1
  funext i
  simp only [mul_left_comm (weight rs w i _) (i.choose 2:ℝ), scale, pow_succ]
  ring

def Shift (f : Probe rs) (s : Powers rs → Powers rs) : Prop :=
  ∀ w i j, weight rs w i j * f i j = weight rs (s w) i j

theorem Shift.hits (c d : ℕ) (l r : Tree) :
    Shift (rs := .split c d l r) (fun _ j => (j.1:ℝ)) (fun w => ((w.1.1+1,w.1.2),w.2)) := by
  intro w i j
  simp only [weight,pow_succ]
  ring

theorem Shift.misses (c d : ℕ) (l r : Tree) :
    Shift (rs := .split c d l r) (fun i j => (↑(i-j.1:ℕ):ℝ))
      (fun w => ((w.1.1,w.1.2+1),w.2)) := by
  intro w i j
  simp only [weight,pow_succ]
  ring

theorem Shift.yes (c d : ℕ) (r : Tree) {s : Powers rs → Powers rs} (h : Shift f s) :
    Shift (rs := .split c d rs r) (fun _ j => f j.1 j.2.1)
      (fun w => (w.1,s w.2.1,w.2.2)) := by
  intro w i j
  simp only [weight, ← h w.2.1 j.1 j.2.1]
  ring

theorem Shift.no (c d : ℕ) (l : Tree) {s : Powers rs → Powers rs} (h : Shift f s) :
    Shift (rs := .split c d l rs) (fun i j => f (i-j.1) j.2.2)
      (fun w => (w.1,w.2.1,s w.2.2)) := by
  intro w i j
  simp only [weight, ← h w.2.2 (i-j.1) j.2.2]
  ring

theorem Shift.left (r : Tree) {s : Powers rs → Powers rs} (h : Shift f s) :
    Shift (rs := .cross rs r) (fun i j => f i j.1) (fun w => (s w.1,w.2)) := by
  intro w i j
  simp only [weight, ← h w.1 i j.1]
  ring

theorem Shift.right (l : Tree) {s : Powers rs → Powers rs} (h : Shift f s) :
    Shift (rs := .cross l rs) (fun i j => f i j.2) (fun w => (w.1,s w.2)) := by
  intro w i j
  simp only [weight, ← h w.2 i j.2]
  ring

theorem Factor.applyShift {s : Powers rs → Powers rs} (p : Shift f s) :
    Factor f (fun G n t w => G n t (s w)) := by
  intro q v G h n t w
  convert h n t (s w) using 1
  funext i
  simp only [← mul_assoc, p w i]

theorem Factor.add (a : Factor f T) (b : Factor g U) :
    Factor (fun i j => f i j + g i j) (fun G n t w => T G n t w + U G n t w) := by
  intro q v G h n t w
  convert (a q v G h n t w).add (b q v G h n t w) using 1
  funext i
  simp only [add_mul,mul_add,averageAdd]

theorem Factor.right (a : Factor f T) (c : ℝ) :
    Factor (fun i j => f i j * c) (fun G n t w => T G n t w * c) := by
  intro q v G h n t w
  convert (a q v G h n t w).mul_right c using 1
  funext i
  simp only [mul_comm (f i _) c, mul_assoc c, mul_left_comm (weight rs w i _) c,scale]
  ring

theorem Factor.mul (a : Factor f T) (b : Factor g U) :
    Factor (fun i j => f i j * g i j) (fun G => T (U G)) := by
  intro q v G h
  simpa only [mul_assoc] using a q _ _ (b q v G h)

theorem reads {α : Type} (a b : ℕ) (hb : 0 < b) (t : Tree)
    (g : ℕ → Keys t → C α) (test : α → Option ℝ) {f : Probe t} {T : Table t → Table t}
    (h : Factor f T) (hg : ∀ i j, Reads (g i j) test (f i j)) :
    Reads (draw (rate a b) (fun i => row t i (g i))) test
      (T (initialTable a b t) 0 0 (origin t)) := by
  have h0 := h _ _ _ (initial a b hb t) 0 0 (origin t)
  simp only [origin_weight,pow_zero,mul_one,one_mul] at h0
  unfold Reads at *
  rw [draw_probe]
  apply Summation.of_hasSum _ _ _ _ _ h0.summable.norm h0
  intro i
  have hh := readRow t i (g i) test (f i) (hg i)
  unfold Reads at hh
  rw [hh]
  rfl

#qsym_check_axioms reads
#qsym_check_axioms Shift.hits
#qsym_check_axioms Shift.misses
#qsym_check_axioms Shift.yes
#qsym_check_axioms Shift.no
#qsym_check_axioms Shift.left
#qsym_check_axioms Shift.right
#qsym_check_axioms Factor.applyShift
#qsym_check_axioms Factor.index
#qsym_check_axioms Factor.fixed
#qsym_check_axioms Factor.choose
#qsym_check_axioms Factor.add
#qsym_check_axioms Factor.right
#qsym_check_axioms Factor.mul
end QSym.VisitRead
