import QSym.Fuse

/-! Count visits to a finite tree of conditional choices and independent
groups. A split partitions its incoming trials, while a product passes
all of them to both children. The two operations can be freely nested. -/
noncomputable section
namespace QSym.VisitTree
open Distribution Distribution.Atomic GeometricBind
open GeometricScope (rate)
open Batch (Bits block avg)

variable {σ τ α : Type}

inductive Tree where
  | leaf
  | split (c d : ℕ) (yes no : Tree)
  | cross (left right : Tree)

abbrev Keys : Tree → Type
  | .leaf => Unit
  | .split _ _ l r => ℕ × Keys l × Keys r
  | .cross l r => Keys l × Keys r

abbrev Event : Tree → Type
  | .leaf => Unit
  | .split _ _ l r => Sum (Event l) (Event r)
  | .cross l r => Event l × Event r

def zero : (t : Tree) → Keys t
  | .leaf => ()
  | .split _ _ l r => (0,zero l,zero r)
  | .cross l r => (zero l,zero r)

def inc : (t : Tree) → Keys t → Event t → Keys t
  | .leaf, _, _ => ()
  | .split _ _ l _, k, .inl e => (k.1+1,inc l k.2.1 e,k.2.2)
  | .split _ _ _ r, k, .inr e => (k.1,k.2.1,inc r k.2.2 e)
  | .cross l r, k, e => (inc l k.1 e.1,inc r k.2 e.2)

def Fits : (t : Tree) → ℕ → Keys t → Prop
  | .leaf, _, _ => True
  | .split _ _ l r, n, k => k.1 ≤ n ∧ Fits l k.1 k.2.1 ∧ Fits r (n-k.1) k.2.2
  | .cross l r, n, k => Fits l n k.1 ∧ Fits r n k.2

def eval : (t : Tree) → (Event t → Option ℝ) → Option ℝ
  | .leaf, test => test ()
  | .split c d l r, test =>
    avg (rate c d) (eval r (fun b => test (.inr b))) (eval l (fun a => test (.inl a)))
  | .cross l r, test => eval l (fun a => eval r (fun b => test (a,b)))

def row : (t : Tree) → ℕ → (Keys t → C α) → C α
  | .leaf, _, g => g ()
  | .split c d l r, n, g =>
    WalkTrials.trials n (rate c d) (fun j =>
      row l j (fun a => row r (n-j) (fun b => g (j,a,b))))
  | .cross l r, n, g => row l n (fun a => row r n (fun b => g (a,b)))

def Codes (ps : List ℚ) (t : Tree) (code : Bits ps → Event t) : Prop :=
  ∀ test : Event t → Option ℝ, Batch.eval ps (fun bits => test (code bits)) = eval t test

theorem Codes.leaf (ps : List ℚ) : Codes ps .leaf (fun _ => ()) := by
  intro test
  induction ps with
  | nil => rfl
  | cons p ps ih => rw [Batch.eval, Batch.avg_diag]; exact ih

theorem Codes.skip (p : ℚ) {ps : List ℚ} {t : Tree} {f : Bits ps → Event t}
    (h : Codes ps t f) : Codes (p::ps) t (fun bs => f bs.2) := by
  intro test
  rw [Batch.eval, Batch.avg_diag]
  exact h test

theorem Codes.split (c d : ℕ) {ps : List ℚ} {l r : Tree}
    {f : Bits ps → Event l} {g : Bits ps → Event r}
    (yes : Codes ps l f) (no : Codes ps r g) :
    Codes (rate c d :: ps) (.split c d l r)
      (fun bs => if bs.1 then Sum.inl (f bs.2) else Sum.inr (g bs.2)) :=
  fun test => congrArg₂ (avg (rate c d)) (no (fun b => test (.inr b))) (yes (fun a => test (.inl a)))

private theorem eval_tail {qs : List ℚ} {r : Tree} {g : Bits qs → Event r}
    (h : Codes qs r g) (ps : List ℚ) (test : Bits ps → Event r → Option ℝ) :
    Batch.eval (ps ++ qs) (fun b => test (Fuse.take ps qs b) (g (Fuse.dropBits ps qs b))) =
      Batch.eval ps (fun a => eval r (test a)) := by
  induction ps with
  | nil => exact h (test ())
  | cons p ps ih =>
    exact congrArg₂ (avg p) (ih (fun a => test (false,a))) (ih (fun a => test (true,a)))

/-- Disjoint groups of source choices can be compressed independently.
Both groups receive the same visit, including inside a conditional. -/
theorem Codes.cross {ps qs : List ℚ} {l r : Tree} {f : Bits ps → Event l} {g : Bits qs → Event r}
    (a : Codes ps l f) (b : Codes qs r g) :
    Codes (ps ++ qs) (.cross l r) (fun bs => (f (Fuse.take ps qs bs),g (Fuse.dropBits ps qs bs))) :=
  fun test => (eval_tail b ps (fun x y => test (f x,y))).trans (a (fun x => eval r (fun y => test (x,y))))

/-- First recode a finite source (e.g. factor a compound predicate),
then route a visit through the tree. -/
theorem Codes.comp {ps qs : List ℚ} {t : Tree} {f : Bits ps → Bits qs} {g : Bits qs → Event t}
    (pack : Fuse.Codes ps qs f) (tree : Codes qs t g) :
    Codes ps t (fun b => g (f b)) :=
  fun test => (pack (fun b => test (g b))).trans (tree test)

def counts : (t : Tree) → ℕ → (Keys t → Option ℝ) → Option ℝ
  | .leaf, _, w => w ()
  | .split c d l r, n, w =>
    block (rate c d) n (fun j =>
      counts l j (fun a => counts r (n-j) (fun b => w (j,a,b))))
  | .cross l r, n, w => counts l n (fun a => counts r n (fun b => w (a,b)))

theorem probe_row (t : Tree) (n : ℕ) (g : Keys t → C α) (test : α → Option ℝ) :
    probe (row t n g) test = counts t n (fun j => probe (g j) test) := by
  induction t generalizing n with
  | leaf => rfl
  | split c d l r ihl ihr =>
    simp only [row, WalkTrials.probe_trials, counts, Batch.block_total, ihl, ihr]
  | cross l r ihl ihr => simp only [row, counts, ihl, ihr]

theorem counts_zero (t : Tree) (w : Keys t → Option ℝ) :
    counts t 0 w = w (zero t) := by
  induction t with
  | leaf => rfl
  | split c d l r ihl ihr => rw [counts, block, ihl, Nat.sub_zero, ihr]; rfl
  | cross l r ihl ihr => rw [counts, ihl, ihr]; rfl

private theorem counts_avg (t : Tree) (n : ℕ) (q : ℝ) (a b : Keys t → Option ℝ) :
    counts t n (fun j => avg q (a j) (b j)) = avg q (counts t n a) (counts t n b) := by
  induction t generalizing n with
  | leaf => rfl
  | split c d l r ihl ihr => simp only [counts, ihr, ihl, Batch.block_avg]
  | cross l r ihl ihr => simp only [counts, ihr, ihl]

private theorem eval_counts (t u : Tree) (n : ℕ) (w : Event t → Keys u → Option ℝ) :
    eval t (fun e => counts u n (w e)) = counts u n (fun j => eval t (fun e => w e j)) := by
  induction t with
  | leaf => rfl
  | split c d l r ihl ihr => simp only [eval, ihl, ihr, counts_avg]
  | cross l r ihl ihr => simp only [eval, ihl, ihr]

private theorem block_congr (p : ℝ) (n : ℕ) (a b : ℕ → Option ℝ)
    (h : ∀ j, j ≤ n → a j = b j) : block p n a = block p n b := by
  induction n generalizing a b with
  | zero => exact h 0 le_rfl
  | succ n ih =>
    rw [block, block]
    exact ih _ _ (fun j hj => congrArg₂ (avg p) (h j (Nat.le.step hj)) (h (j+1) (Nat.succ_le_succ hj)))

/-- A final visit takes one side of a split and both sides of a product.
The fresh left event commutes with earlier right visits even for partial
probes. Their number is n-j at a split and n at a product. -/
theorem counts_succ (t : Tree) (n : ℕ) (w : Keys t → Option ℝ) :
    counts t (n+1) w = counts t n (fun k => eval t (fun e => w (inc t k e))) := by
  induction t generalizing n with
  | leaf => rfl
  | split c d l r ihl ihr =>
    rw [counts, block, counts]
    apply block_congr
    intro j hj
    dsimp only
    rw [show n+1-j = (n-j)+1 by omega, Nat.succ_sub_succ_eq_sub]
    simp only [ihl, ihr, eval, inc, eval_counts, counts_avg]
  | cross l r ihl ihr => simp only [counts, ihl, ihr, eval, inc, eval_counts]

theorem fit_zero (t : Tree) : Fits t 0 (zero t) := by
  induction t with
  | leaf => trivial
  | split c d l r ihl ihr => exact ⟨le_rfl,ihl,ihr⟩
  | cross l r ihl ihr => exact ⟨ihl,ihr⟩

theorem fit_inc (t : Tree) (n : ℕ) (k : Keys t) (b : Event t)
    (h : Fits t n k) : Fits t (n+1) (inc t k b) := by
  induction t generalizing n with
  | leaf => trivial
  | split c d l r ihl ihr =>
    obtain ⟨hj,hl,hr⟩ := h
    cases b with
    | inl e =>
      simp only [inc, Fits, Nat.succ_sub_succ_eq_sub]
      exact ⟨Nat.succ_le_succ hj,ihl _ _ e hl,hr⟩
    | inr e =>
      simp only [inc, Fits, show n+1-k.1 = (n-k.1)+1 by omega]
      exact ⟨Nat.le.step hj,hl,ihr _ _ e hr⟩
  | cross l r ihl ihr => exact ⟨ihl n k.1 b.1 h.1,ihr n k.2 b.2 h.2⟩

private theorem layer_counts (ps : List ℚ) (t : Tree) (code : Bits ps → Event t)
    (hc : Codes ps t code) (f : Bits ps → σ → σ) (x : σ)
    (R : ℕ → Keys t → σ → Prop) (hi : R 0 (zero t) x)
    (step : ∀ b n j y, R n j y → R (n+1) (inc t j (code b)) (f b y))
    (test : σ → Option ℝ) (w : ℕ → Keys t → Option ℝ)
    (h : ∀ n j y, R n j y → test y = w n j) (n : ℕ) :
    Batch.layer ps f test n x = counts t n (w n) := by
  induction n generalizing test w with
  | zero => rw [counts_zero]; exact h _ _ _ hi
  | succ n ih =>
    rw [Batch.layer_last, counts_succ]
    apply ih _ (fun i j => eval t (fun e => w (i+1) (inc t j e)))
    intro i j y hy
    rw [← hc _]
    exact congrArg (Batch.eval ps) (funext fun b => h _ _ _ (step b i j y hy))

/-- A scheduled loop can be projected onto a finite tree of conditional
counts. No restriction is imposed on the unobserved state or on the
continuation, apart from its dependence on the projection. -/
theorem lift (q : ℚ) (ps : List ℚ) (t : Tree) (hq : 0 ≤ q ∧ q < 1) (hp : Batch.Good ps)
    (code : Bits ps → Event t) (hc : Codes ps t code) (plan : Mask.Plan ps)
    (f : Bits ps → σ → σ) (x : σ) (pr : σ → τ) (put : τ → σ → σ)
    (step : Event t → τ → τ) (w : ℕ → Keys t → τ) (hi : w 0 (zero t) = pr x)
    (hs : ∀ (b : Event t) n k, Fits t n k → step b (w n k) = w (n+1) (inc t k b))
    (map : ∀ b y, pr (f (Mask.force ps plan b) y) = step (code b) (pr y))
    (rebuild : ∀ y, put (pr y) y = y) (k : σ → C α) (g : ℕ → Keys t → C α)
    (h : ∀ n j y, Same (k (put (w n j) y)) (g n j)) :
    Same (bindValue (Mask.loop q ps plan f x) (some k)) (draw q (fun n => row t n (g n))) := by
  refine ((Batch.masked q ps hq hp plan f x).bind (fun y => Same.refl (k y))).trans ?_
  intro test
  rw [probe_bind, Batch.probe_loop _ _ hq hp, draw_probe]
  congr 2
  funext n
  rw [probe_row]
  apply congrArg (Value.mul _)
  apply layer_counts ps t code hc (fun b => f (Mask.force ps plan b)) x
    (fun i j y => Fits t i j ∧ pr y = w i j) ⟨fit_zero _,hi.symm⟩ _ _
    (fun i j => probe (g i j) test) _
  · intro b i j y hy
    exact ⟨fit_inc t i j (code b) hy.1,
      (map b y).trans ((congrArg (step (code b)) hy.2).trans (hs (code b) i j hy.1))⟩
  · intro i j y hy
    have out := h i j y test
    rw [← hy.2, rebuild] at out
    exact out

#qsym_check_axioms Codes.leaf
#qsym_check_axioms Codes.skip
#qsym_check_axioms Codes.split
#qsym_check_axioms Codes.cross
#qsym_check_axioms Codes.comp
#qsym_check_axioms lift
end QSym.VisitTree
