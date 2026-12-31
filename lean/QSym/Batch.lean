import QSym.WalkTrials

/-! A geometric loop with an arbitrary finite sequence of independent Bernoulli
draws in its body. First keep together all paths of a fixed length, then
commute only finite choices, preserving undefined and signed observations. -/
noncomputable section
namespace QSym.Batch
open Distribution Distribution.Atomic GeometricBind

variable {σ τ α : Type}

abbrev Bits : List ℚ → Type
  | [] => Unit
  | _::ps => Bool × Bits ps

abbrev Counts : List ℚ → Type
  | [] => Unit
  | _::ps => ℕ × Counts ps

def Good : List ℚ → Prop
  | [] => True
  | p::ps => (0 ≤ p ∧ p ≤ 1) ∧ Good ps

def zero : (ps : List ℚ) → Counts ps
  | [] => ()
  | _::ps => (0,zero ps)

def inc : (ps : List ℚ) → Counts ps → Bits ps → Counts ps
  | [], _, _ => ()
  | _::ps, j, b => (j.1+b.1.toNat,inc ps j.2 b.2)

def Fits : (ps : List ℚ) → ℕ → Counts ps → Prop
  | [], _, _ => True
  | _::ps, n, j => j.1 ≤ n ∧ Fits ps n j.2

end QSym.Batch

namespace QSym.Mask
open Batch Distribution Distribution.Atomic GeometricBind

variable {σ α : Type}

/-- Whether to draw the next bit depends only on preceding outcomes.
Skipped sites feed false to the remainder of the schedule. -/
abbrev Plan : List ℚ → Type
  | [] => Unit
  | _::ps => Bool × (Bool → Plan ps)

def force : (ps : List ℚ) → Plan ps → Bits ps → Bits ps
  | [], _, _ => ()
  | _::ps, plan, b =>
    let bit := if plan.1 then b.1 else false
    (bit,force ps (plan.2 bit) b.2)

def sample : (ps : List ℚ) → Plan ps → (Bits ps → C α) → C α
  | [], _, k => k ()
  | p::ps, plan, k =>
    let next := fun b => sample ps (plan.2 b) (fun bs => k (b,bs))
    if plan.1 then bindValue (coin p) (some next) else next false

def loop (q : ℚ) (ps : List ℚ) (plan : Plan ps) (f : Bits ps → σ → σ) (x : σ) : C σ :=
  (functionValue (some fun k => some fun y =>
    bindValue (coin q) (some fun b =>
      Binding.conditionalValue (some b) (sample ps plan (fun bs => k (f bs y)))
        (diracValue (some y))))).bind (· x)

private def always : (ps : List ℚ) → Plan ps
  | [] => ()
  | _::ps => (true,fun _ => always ps)

private theorem force_always (ps : List ℚ) (b : Bits ps) :
    force ps (always ps) b = b := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [always,force,ih]

end QSym.Mask

namespace QSym.Batch
open Distribution Distribution.Atomic GeometricBind

variable {σ τ α : Type}

def sample (ps : List ℚ) (k : Bits ps → C α) : C α :=
  Mask.sample ps (Mask.always ps) k

def loop (q : ℚ) (ps : List ℚ) (f : Bits ps → σ → σ) (x : σ) : C σ :=
  Mask.loop q ps (Mask.always ps) f x

def row : (ps : List ℚ) → ℕ → (Counts ps → C α) → C α
  | [], _, g => g ()
  | p::ps, n, g => WalkTrials.trials n p (fun j => row ps n (fun js => g (j,js)))

private theorem coin_eq (p : ℚ) :
    coin p = some (.add (.scale (1-(p:ℝ)) (.dirac false)) (.scale (p:ℝ) (.dirac true))) := by
  have e : (if p.den = 1 then (p.num : ℝ) else (p : ℝ)) = (p : ℝ) := by
    split
    · next he => rw [Rat.cast_def p, he]; simp
    · rfl
  simp [coin, e, sub_eq_add_neg]

private theorem sample_cons (p : ℚ) (ps : List ℚ) {plan : Mask.Plan (p::ps)}
    (active : plan.1 = true) (k : Bits (p::ps) → C α) :
    Mask.sample (p::ps) plan k =
      addValue (scaleValue (some (1-(p:ℝ))) (Mask.sample ps (plan.2 false) (fun bs => k (false,bs))))
        (scaleValue (some (p:ℝ)) (Mask.sample ps (plan.2 true) (fun bs => k (true,bs)))) := by
  simp only [Mask.sample,active,↓reduceIte,coin_eq]
  rfl

private theorem sample_skip (p : ℚ) (ps : List ℚ) {plan : Mask.Plan (p::ps)}
    (inactive : plan.1 = false) (k : Bits (p::ps) → C α) :
    Mask.sample (p::ps) plan k = Mask.sample ps (plan.2 false) (fun bs => k (false,bs)) := by
  simp [Mask.sample,inactive]

private def branch (q : ℝ) (ps : List ℚ) (plan : Mask.Plan ps) (f : Bits ps → σ → σ) (k : σ → C σ) (x : σ) : C σ :=
  addValue (scaleValue (some (1-q)) (some (.dirac x)))
    (scaleValue (some q) (Mask.sample ps plan (fun bs => k (f bs x))))

private theorem program (ps : List ℚ) (plan : Mask.Plan ps) (f : Bits ps → σ → σ) :
    ∃ r : Recursion.Program σ (D σ) (D σ),
      ∀ k y, r.eval k y = Mask.sample ps plan (fun b => k (f b y)) := by
  induction ps with
  | nil => exact ⟨.call (.constant fun y => some (f () y)),fun _ _ => rfl⟩
  | cons p ps ih =>
    obtain ⟨a,ha⟩ := ih (plan.2 false) (fun bs => f (false,bs))
    cases active : plan.1
    · refine ⟨a, ?_⟩
      intro k y
      rw [sample_skip p ps active]
      exact ha k y
    obtain ⟨b,hb⟩ := ih (plan.2 true) (fun bs => f (true,bs))
    refine ⟨.binary addValue (fun _ => rfl) add_none_right
      (.unary (scaleValue (some (1-(p:ℝ)))) (scale_none_right _) a)
      (.unary (scaleValue (some (p:ℝ))) (scale_none_right _) b), ?_⟩
    intro k y
    rw [sample_cons p ps active]
    exact congrArg₂ addValue (congrArg (scaleValue _) (ha k y)) (congrArg (scaleValue _) (hb k y))

private theorem missing (ps : List ℚ) (plan : Mask.Plan ps) :
    Mask.sample (α := σ) ps plan (fun _ => none) = none := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    cases active : plan.1
    · rw [sample_skip p ps active, ih]
    · rw [sample_cons p ps active, ih]; rfl

private theorem loop_eq (q : ℚ) (ps : List ℚ) (plan : Mask.Plan ps) (f : Bits ps → σ → σ) (x : σ) :
    Mask.loop q ps plan f x = kernelValueAt (branch q ps plan f) x := by
  obtain ⟨r,hr⟩ := program ps plan f
  let body : Recursion.Program σ (D σ) (D σ) :=
    .binary addValue (fun _ => rfl) add_none_right
      (.constant (fun y => some (.scale (1-q) (.dirac y))))
      (.unary (scaleValue (some (q:ℝ))) (scale_none_right _) r)
  have h : (fun k y => body.eval k y) = branch q ps plan f := by
    funext k y
    exact congrArg (fun d => addValue (some (.scale (1-q) (.dirac y))) (scaleValue (some (q:ℝ)) d)) (hr k y)
  unfold Mask.loop
  rw [coin_eq q]
  change (functionValue (some fun k => some (branch q ps plan f k))).bind (· x) = _
  rw [← h, functionValue_strict body _ (fun _ => rfl)]
  · rfl
  · intro y
    change (fun k z => body.eval k z) (fun _ => none) y = none
    rw [h,branch,missing]
    rfl

private theorem calls (ps : List ℚ) (plan : Mask.Plan ps) (hp : Good ps) (f : Bits ps → σ → σ) :
    ∃ m : KernelMap σ σ, KernelRule Set.univ Set.univ
      (fun k x => Mask.sample ps plan (fun b => k (f b x))) m := by
  induction ps with
  | nil => exact ⟨_,KernelRule.call (f ()) (fun _ _ => Set.mem_univ _)⟩
  | cons p ps ih =>
    obtain ⟨_,a⟩ := ih (plan.2 false) hp.2 (fun bs => f (false,bs))
    cases active : plan.1
    · exact ⟨_, a.congr fun k x _ => sample_skip p ps active (fun b => k (f b x))⟩
    obtain ⟨_,b⟩ := ih (plan.2 true) hp.2 (fun bs => f (true,bs))
    have hp' : 0 ≤ (p:ℝ) ∧ (p:ℝ) ≤ 1 := by exact_mod_cast hp.1
    have c := (a.scale (fun _ => 1-p) (weight := fun _ => some (1-p))
        (fun _ _ => ⟨rfl,sub_nonneg.mpr hp'.2⟩)).add
      (b.scale (fun _ => p) (weight := fun _ => some p) (fun _ _ => ⟨rfl,hp'.1⟩))
    exact ⟨_, c.congr fun k x _ => sample_cons p ps active (fun b => k (f b x))⟩

private theorem tracked (q : ℝ) (ps : List ℚ) (plan : Mask.Plan ps) (hq : 0 ≤ q ∧ q < 1) (hp : Good ps)
    (f : Bits ps → σ → σ) (x : σ) :
    ∃ s, Approximates (fun n => iterateKernel (branch q ps plan f) n x) s := by
  let m : Kernel σ σ := fun y => (atom y, {y})
  have a : KernelRule Set.univ Set.univ (fun _ y => some (.dirac y)) (OrderHom.const _ m) :=
    KernelRule.seed (fun y _ => ⟨_, rfl, Represents.dirac y, by simp [m]⟩)
  obtain ⟨_,b⟩ := calls ps plan hp f
  have c := (a.scale (fun _ => 1-q) (weight := fun _ => some (1-q)) (fun _ _ => ⟨rfl, sub_nonneg.mpr hq.2.le⟩)).add
      (b.scale (fun _ => q) (weight := fun _ => some q) (fun _ _ => ⟨rfl,hq.1⟩))
  exact ⟨_,c.approximates (Set.mem_univ x)⟩

def avg (p : ℝ) (a b : Option ℝ) :=
  Value.add (Value.mul (some (1-p)) a) (Value.mul (some p) b)

def eval : (ps : List ℚ) → (Bits ps → Option ℝ) → Option ℝ
  | [], t => t ()
  | p::ps, t => avg p (eval ps fun bs => t (false,bs)) (eval ps fun bs => t (true,bs))

private theorem avg_diag (p : ℝ) (a : Option ℝ) : avg p a a = a := by
  cases a <;> simp [avg,Value.mul,Value.add]
  ring

/-- Sample only the selected sites. A full batch yields the same partial
probe when skipped coordinates are overwritten before observing a path. -/
private theorem probe_sample (ps : List ℚ) (plan : Mask.Plan ps) (k : Bits ps → C α)
    (t : α → Option ℝ) :
    probe (Mask.sample ps plan k) t = eval ps (fun bs => probe (k (Mask.force ps plan bs)) t) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    cases active : plan.1
    · rw [sample_skip p ps active,ih,eval]
      simp [Mask.force,active,avg_diag]
    · rw [sample_cons p ps active,probe_add,probe_scale,probe_scale,ih,ih,eval]
      simp [Mask.force,active,avg]

private theorem eval_zero (ps : List ℚ) : eval ps (fun _ => some 0) = some 0 := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [eval,ih,avg,Value.add,Value.mul]

private theorem eval_linear (ps : List ℚ) (r : ℝ) (a b : Bits ps → Option ℝ) :
    eval ps (fun bs => Value.add (a bs) (Value.mul (some r) (b bs))) =
      Value.add (eval ps a) (Value.mul (some r) (eval ps b)) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [eval, ih, avg]
    generalize eval ps (fun bs => a (false,bs)) = u
    generalize eval ps (fun bs => a (true,bs)) = v
    generalize eval ps (fun bs => b (false,bs)) = w
    generalize eval ps (fun bs => b (true,bs)) = z
    cases u <;> cases v <;> cases w <;> cases z <;> simp [Value.add,Value.mul]
    ring

private def layer (ps : List ℚ) (f : Bits ps → σ → σ) (t : σ → Option ℝ) : ℕ → σ → Option ℝ
  | 0 => t
  | n+1 => fun x => eval ps (fun bs => layer ps f t n (f bs x))

private theorem acc (q : ℝ) (ps : List ℚ) (plan : Mask.Plan ps) (f : Bits ps → σ → σ) (t : σ → Option ℝ) (n : ℕ) (x : σ) :
    probe (iterateKernel (branch q ps plan f) (n+1) x) t =
      Value.add (probe (iterateKernel (branch q ps plan f) n x) t)
        (Value.mul (some ((1-q)*q^n)) (layer ps (fun bs => f (Mask.force ps plan bs)) t n x)) := by
  induction n generalizing x with
  | zero =>
    simp only [iterateKernel, branch, probe_add, probe_scale, probe_sample, layer, pow_zero, mul_one]
    change Value.add (Value.mul (some (1-q)) (t x)) (Value.mul (some q) (eval ps (fun _ => some 0))) =
      Value.add (some 0) (Value.mul (some (1-q)) (t x))
    rw [eval_zero,show Value.mul (some q) (some 0) = some 0 by simp [Value.mul]]
    simp [Value.add_zero_left, Value.add_zero_right]
  | succ n ih =>
    have h (k : ℕ) : probe (iterateKernel (branch q ps plan f) (k+1) x) t =
        Value.add (Value.mul (some (1-q)) (t x))
          (Value.mul (some q) (eval ps (fun bs => probe (iterateKernel (branch q ps plan f) k (f (Mask.force ps plan bs) x)) t))) := by
      rw [iterateKernel,branch,probe_add,probe_scale,probe_scale,probe_sample]
      rfl
    rw [h (n+1),h n,layer]
    simp only [ih,eval_linear]
    generalize t x = a
    generalize eval ps (fun bs => probe (iterateKernel (branch q ps plan f) n (f (Mask.force ps plan bs) x)) t) = b
    generalize eval ps (fun bs => layer ps (fun bs => f (Mask.force ps plan bs)) t n (f (Mask.force ps plan bs) x)) = c
    cases a <;> cases b <;> cases c <;> simp [Value.add, Value.mul]
    ring

/-- An extra depth in the kernel adds one complete layer of the tree.
All infinite summation takes place *after* evaluation of this finite layer. -/
private theorem layers (q : ℝ) (ps : List ℚ) (plan : Mask.Plan ps) (hq : 0 ≤ q ∧ q < 1) (hp : Good ps)
    (f : Bits ps → σ → σ) (x : σ) (t : σ → Option ℝ) :
    probe (kernelValueAt (branch q ps plan f) x) t =
      Summation.value norm (some fun n => Value.mul (some ((1-q)*q^n)) (layer ps (fun bs => f (Mask.force ps plan bs)) t n x)) := by
  obtain ⟨s,hs⟩ := tracked q ps plan hq hp f x
  rw [kernelValueAt, limitValue_eq hs, probe_realizeChain_limit hs rfl rfl, probe_incrementSeries]
  by_cases h : ∀ i, (layer ps (fun bs => f (Mask.force ps plan bs)) t i x).isSome
  · congr 2
    funext n
    have defined (i) : ∃ y, probe (iterateKernel (branch q ps plan f) i x) t = some y := by
      induction i with
      | zero => exact ⟨0,rfl⟩
      | succ i ih =>
        obtain ⟨z,hz⟩ := ih
        obtain ⟨a,ha⟩ := Option.isSome_iff_exists.mp (h i)
        rw [acc, hz, ha]
        exact ⟨_,rfl⟩
    obtain ⟨z,hz⟩ := defined n
    obtain ⟨a,ha⟩ := Option.isSome_iff_exists.mp (h n)
    rw [acc, hz, ha]
    simp [Value.add,Value.mul]
  · push_neg at h
    obtain ⟨n,hn⟩ := h
    have missing : layer ps (fun bs => f (Mask.force ps plan bs)) t n x = none := by simpa using hn
    trans none
    · apply Summation.undefined_term norm _ n
      rw [acc,missing]
      cases probe (iterateKernel (branch q ps plan f) n x) t <;> rfl
    · symm
      apply Summation.undefined_term norm _ n
      rw [missing]
      rfl

private theorem probe_loop (q : ℚ) (ps : List ℚ) (hq : 0 ≤ q ∧ q < 1) (hp : Good ps)
    (f : Bits ps → σ → σ) (x : σ) (t : σ → Option ℝ) :
    probe (loop q ps f x) t =
      Summation.value norm (some fun n => Value.mul (some ((1-(q:ℝ))*q^n)) (layer ps f t n x)) := by
  have hq' : 0 ≤ (q:ℝ) ∧ (q:ℝ) < 1 := by exact_mod_cast hq
  rw [loop,loop_eq,layers _ _ _ hq' hp]
  simp only [Mask.force_always]

/-- Only the guarded source loop is run. The complete draw is a coupling
which allows a finite recoding to ignore inactive coordinates. -/
theorem masked (q : ℚ) (ps : List ℚ) (hq : 0 ≤ q ∧ q < 1) (hp : Good ps)
    (plan : Mask.Plan ps) (f : Bits ps → σ → σ) (x : σ) :
    Same (Mask.loop q ps plan f x) (loop q ps (fun b => f (Mask.force ps plan b)) x) := by
  intro t
  have hq' : 0 ≤ (q:ℝ) ∧ (q:ℝ) < 1 := by exact_mod_cast hq
  rw [loop_eq,layers _ _ _ hq' hp,probe_loop _ _ hq hp]

theorem swap (p q : ℝ) (a b c d : Option ℝ) :
    avg p (avg q a b) (avg q c d) = avg q (avg p a c) (avg p b d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp [avg,Value.add,Value.mul]
  ring

/-- One count, adding each new Bernoulli at the inside of the finite sum. -/
private def block (p : ℝ) : ℕ → (ℕ → Option ℝ) → Option ℝ
  | 0, g => g 0
  | n+1, g => block p n (fun j => avg p (g j) (g (j+1)))

private theorem block_total (p : ℝ) (n : ℕ) (g : ℕ → Option ℝ) :
    block p n g = Recursion.Walk.total p (1-p) (fun k _ => g k) n := by
  induction n generalizing g with
  | zero => rw [Recursion.Walk.total_zero]; rfl
  | succ n ih =>
    rw [block,ih,← Recursion.Walk.total_step]
    congr 1
    funext j _
    dsimp only
    cases g j <;> cases g (j+1) <;> simp [avg,Value.mul,Value.add,add_comm]

private theorem block_avg (p q : ℝ) (n : ℕ) (a b : ℕ → Option ℝ) :
    block p n (fun j => avg q (a j) (b j)) = avg q (block p n a) (block p n b) := by
  induction n generalizing a b with
  | zero => rfl
  | succ n ih =>
    simp only [block,← ih]
    exact congrArg (block p n) (funext fun _ => swap ..)

private def counts : (ps : List ℚ) → ℕ → (Counts ps → Option ℝ) → Option ℝ
  | [], _, w => w ()
  | p::ps, n, w => block p n (fun j => counts ps n (fun js => w (j,js)))

private theorem counts_avg (ps : List ℚ) (n : ℕ) (q : ℝ) (a b : Counts ps → Option ℝ) :
    counts ps n (fun j => avg q (a j) (b j)) = avg q (counts ps n a) (counts ps n b) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [counts,ih,block_avg]

private theorem counts_zero (ps : List ℚ) (w : Counts ps → Option ℝ) :
    counts ps 0 w = w (zero ps) := by
  induction ps with
  | nil => rfl
  | cons p ps ih => rw [counts,block,ih]; rfl

/-- Reorder finite choices by column. Each column retains its own rate,
but every column has exactly the same number of visits. -/
private theorem counts_succ (ps : List ℚ) (n : ℕ) (w : Counts ps → Option ℝ) :
    counts ps (n+1) w = counts ps n (fun j => eval ps (fun b => w (inc ps j b))) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [counts,block,counts]
    apply congrArg (block p n)
    funext j
    dsimp only
    rw [ih,ih,← counts_avg]
    rfl

private theorem probe_row (ps : List ℚ) (n : ℕ) (g : Counts ps → C α) (t : α → Option ℝ) :
    probe (row ps n g) t = counts ps n (fun j => probe (g j) t) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [row,WalkTrials.probe_trials,counts,block_total,ih]

private theorem fit_zero (ps : List ℚ) : Fits ps 0 (zero ps) := by
  induction ps with
  | nil => trivial
  | cons p ps ih => exact ⟨le_rfl,ih⟩

private theorem fit_inc (ps : List ℚ) (n : ℕ) (j : Counts ps) (b : Bits ps)
    (h : Fits ps n j) : Fits ps (n+1) (inc ps j b) := by
  induction ps with
  | nil => trivial
  | cons p ps ih =>
    refine ⟨Nat.add_le_add h.1 ?_, ih j.2 b.2 h.2⟩
    cases b.1 <;> decide

private theorem layer_last (ps : List ℚ) (f : Bits ps → σ → σ) (t : σ → Option ℝ) (n : ℕ) (x : σ) :
    layer ps f t (n+1) x =
      layer ps f (fun y => eval ps (fun b => t (f b y))) n x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    simp only [layer]
    exact congrArg (eval ps) (funext fun _ => ih _)

private theorem layer_counts (ps qs : List ℚ) (code : Bits ps → Bits qs)
    (hc : ∀ t : Bits qs → Option ℝ, eval ps (fun bs => t (code bs)) = eval qs t)
    (f : Bits ps → σ → σ) (x : σ)
    (R : ℕ → Counts qs → σ → Prop) (hi : R 0 (zero qs) x)
    (step : ∀ b n j y, R n j y → R (n+1) (inc qs j (code b)) (f b y))
    (t : σ → Option ℝ) (w : ℕ → Counts qs → Option ℝ)
    (h : ∀ n j y, R n j y → t y = w n j) (n : ℕ) :
    layer ps f t n x = counts qs n (w n) := by
  induction n generalizing t w with
  | zero => rw [counts_zero]; exact h _ _ _ hi
  | succ n ih =>
    rw [layer_last,counts_succ]
    apply ih _ (fun i j => eval qs (fun b => w (i+1) (inc qs j b)))
    intro i j y hy
    rw [← hc]
    exact congrArg (eval ps) (funext fun b => h _ _ _ (step b i j y hy))

/-- A finite recoding preserving every partial observation can change the
count coordinates. The source loop and unobserved state stay untouched. -/
theorem projectMap (q : ℚ) (ps qs : List ℚ) (code : Bits ps → Bits qs)
    (hc : ∀ t : Bits qs → Option ℝ, eval ps (fun bs => t (code bs)) = eval qs t)
    (hq : 0 ≤ q ∧ q < 1) (hp : Good ps)
    (f : Bits ps → σ → σ) (x : σ) (pr : σ → τ) (g : Bits qs → τ → τ)
    (map : ∀ b y, pr (f b y) = g (code b) (pr y)) (cont : σ → C α) (u : ℕ → Counts qs → τ)
    (hi : u 0 (zero qs) = pr x)
    (hs : ∀ (bit : Bits qs) (n : ℕ) (j : Counts qs), Fits qs n j →
      g bit (u n j) = u (n+1) (inc qs j bit))
    (out : ℕ → Counts qs → C α)
    (tail : ∀ n j y, pr y = u n j → Same (cont y) (out n j)) :
    Same (bindValue (loop q ps f x) (some cont)) (draw q (fun n => row qs n (out n))) := by
  intro t
  rw [probe_bind,probe_loop _ _ hq hp,draw_probe]
  congr 2
  funext n
  rw [probe_row]
  apply congrArg (Value.mul _)
  apply layer_counts ps qs code hc f x (fun i j y => Fits qs i j ∧ pr y = u i j)
    ⟨fit_zero _,hi.symm⟩ _ _ (fun i j => probe (out i j) t) (fun i j y hy => tail i j y hy.2 t)
  intro b i j y hy
  exact ⟨fit_inc qs i j (code b) hy.1,(map b y).trans ((congrArg (g (code b)) hy.2).trans (hs (code b) i j hy.1))⟩

/-- A proof for the projection used by the continuation suffices.
Unobserved coordinates can evolve in an order-sensitive way. -/
theorem project (q : ℚ) (ps : List ℚ) (hq : 0 ≤ q ∧ q < 1) (hp : Good ps)
    (f : Bits ps → σ → σ) (x : σ) (pr : σ → τ) (g : Bits ps → τ → τ)
    (map : ∀ b y, pr (f b y) = g b (pr y)) (cont : σ → C α) (u : ℕ → Counts ps → τ)
    (hi : u 0 (zero ps) = pr x)
    (hs : ∀ (bit : Bits ps) (n : ℕ) (j : Counts ps), Fits ps n j →
      g bit (u n j) = u (n+1) (inc ps j bit))
    (out : ℕ → Counts ps → C α)
    (tail : ∀ n j y, pr y = u n j → Same (cont y) (out n j)) :
    Same (bindValue (loop q ps f x) (some cont)) (draw q (fun n => row ps n (out n))) :=
  projectMap q ps ps id (fun _ => rfl) hq hp f x pr g map cont u hi hs out tail

#qsym_check_axioms project
end QSym.Batch
