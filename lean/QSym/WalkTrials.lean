import QSym.WalkArithmetic
import QSym.DistributionAtomicKernelRules
import QSym.DistributionRange
import QSym.RecursionWalk

/-! A guarded loop with a second, independent Bernoulli choice on every
visit. Keep the finite choices at the same depth together in each term
of the infinite sum, including for partial or signed observations. -/
noncomputable section
namespace QSym.WalkTrials
open Distribution Distribution.Atomic GeometricBind GeometricScope
open scoped ENNReal

variable {σ α : Type}

/-- The guard and the body coin are sampled separately in the PSI source.
Only the guard can end the loop, so an extra depth adds a whole binary layer. -/
def loop (q p : ℚ) (f : Bool → σ → σ) (x : σ) : C σ :=
  (functionValue (some fun k => some fun y =>
    bindValue (coin q) (some fun b =>
      Binding.conditionalValue (some b)
        (bindValue (coin p) (some fun bit => k (f bit y))) (diracValue (some y))))).bind (· x)

/-- A bounded choice over the number of successful trials. -/
def trials (n : ℕ) (p : ℚ) (g : ℕ → C α) : C α :=
  rangeRows (fun k => scaleValue (some ((n.choose k : ℝ) * (p:ℝ)^k * (1-(p:ℝ))^(n-k))) (g k)) (n+1)

theorem probe_trials (n : ℕ) (p : ℚ) (g : ℕ → C α) (t : α → Option ℝ) :
    probe (trials n p g) t =
      Recursion.Walk.total (p:ℝ) (1-(p:ℝ)) (fun k _ => probe (g k) t) n := by
  let d (k : ℕ) := scaleValue (some ((n.choose k : ℝ) * (p:ℝ)^k * (1-(p:ℝ))^(n-k))) (g k)
  change (rangeRows d (n+1)).bind (integrate · t) = _
  rw [pair_range]
  exact Recursion.Walk.finite_same (fun k _ => probe_scale _ _ _)

theorem trials_congr (n : ℕ) (p : ℚ) (d e : ℕ → C α) (h : ∀ k, Same (d k) (e k)) :
    Same (trials n p d) (trials n p e) := by
  intro t
  simp only [probe_trials, fun k => h k t]

private theorem coin_eq (p : ℚ) :
    coin p = some (.add (.scale (1-(p:ℝ)) (.dirac false)) (.scale (p:ℝ) (.dirac true))) := by
  have e : (if p.den = 1 then (p.num : ℝ) else (p : ℝ)) = (p : ℝ) := by
    split
    · next he => rw [Rat.cast_def p, he]; simp
    · rfl
  simp [coin, e, sub_eq_add_neg]

private def average (p : ℝ) (a b : Option ℝ) :=
  Value.add (Value.mul (some (1-p)) a) (Value.mul (some p) b)

private def branch (q p : ℝ) (f g : σ → σ) (k : σ → C σ) (x : σ) : C σ :=
  addValue (scaleValue (some (1-q)) (some (.dirac x)))
    (scaleValue (some q) (addValue (scaleValue (some (1-p)) (k (f x)))
                                   (scaleValue (some p) (k (g x)))))

private theorem tracked (q p : ℝ) (hq : 0 ≤ q ∧ q < 1) (hp : 0 ≤ p ∧ p ≤ 1)
    (f g : σ → σ) (x : σ) :
    ∃ s, Approximates (fun n => iterateKernel (branch q p f g) n x) s := by
  let S : Set σ := Set.univ
  let m : Kernel σ σ := fun y => (atom y, {y})
  have A : KernelRule S S (fun _ y => some (.dirac y)) (OrderHom.const _ m) :=
    KernelRule.seed (fun y _ => ⟨_, rfl, Represents.dirac y, by simp [m]⟩)
  have B (u : σ → σ) := KernelRule.call (α := σ) (read := S) (run := S) u (fun _ _ => Set.mem_univ _)
  have C := (A.scale (fun _ => 1-q) (weight := fun _ => some (1-q)) (fun _ _ => ⟨rfl, sub_nonneg.mpr hq.2.le⟩)).add
      ((((B f).scale (fun _ => 1-p) (weight := fun _ => some (1-p)) (fun _ _ => ⟨rfl, sub_nonneg.mpr hp.2⟩)).add
        ((B g).scale (fun _ => p) (weight := fun _ => some p) (fun _ _ => ⟨rfl,hp.1⟩))).scale
        (fun _ => q) (weight := fun _ => some q) (fun _ _ => ⟨rfl,hq.1⟩))
  exact ⟨_,C.approximates (Set.mem_univ x)⟩

private def layer (p : ℝ) (f g : σ → σ) (t : σ → Option ℝ) : ℕ → σ → Option ℝ
  | 0 => t
  | n+1 => fun x => average p (layer p f g t n (f x)) (layer p f g t n (g x))

private theorem acc (q p : ℝ) (f g : σ → σ) (t : σ → Option ℝ) (n : ℕ) (x : σ) :
    probe (iterateKernel (branch q p f g) (n+1) x) t =
      Value.add (probe (iterateKernel (branch q p f g) n x) t)
        (Value.mul (some ((1-q)*q^n)) (layer p f g t n x)) := by
  induction n generalizing x with
  | zero =>
    simp only [iterateKernel, branch, probe_add, probe_scale, layer, pow_zero, mul_one]
    change Value.add (Value.mul (some (1-q)) (t x)) (some (q*((1-p)*0+p*0))) =
      Value.add (some 0) (Value.mul (some (1-q)) (t x))
    simp [Value.add_zero_left, Value.add_zero_right]
  | succ n ih =>
    rw [iterateKernel, branch, probe_add, probe_scale, probe_scale, probe_add, probe_scale,
        probe_scale, ih (f x), ih (g x)]
    conv =>
      rhs
      lhs
      rw [iterateKernel, branch, probe_add, probe_scale, probe_scale, probe_add, probe_scale, probe_scale]
    simp only [layer, average]
    generalize probe (some (Presentation.dirac x)) t = v
    generalize probe (iterateKernel (branch q p f g) n (f x)) t = a
    generalize probe (iterateKernel (branch q p f g) n (g x)) t = b
    generalize layer p f g t n (f x) = c
    generalize layer p f g t n (g x) = d
    cases v <;> cases a <;> cases b <;> cases c <;> cases d <;> simp [Value.add, Value.mul]
    ring

private theorem layers (q p : ℝ) (hq : 0 ≤ q ∧ q < 1) (hp : 0 ≤ p ∧ p ≤ 1)
    (f g : σ → σ) (x : σ) (t : σ → Option ℝ) :
    probe (kernelValueAt (branch q p f g) x) t =
      Summation.value norm (some fun n => Value.mul (some ((1-q)*q^n)) (layer p f g t n x)) := by
  obtain ⟨s,hs⟩ := tracked q p hq hp f g x
  rw [kernelValueAt, limitValue_eq hs, probe_realizeChain_limit hs rfl rfl, probe_incrementSeries]
  by_cases h : ∀ i, (layer p f g t i x).isSome
  · congr 2
    funext n
    have defined (i) : ∃ y, probe (iterateKernel (branch q p f g) i x) t = some y := by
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
    have missing : layer p f g t n x = none := by simpa using hn
    trans none
    · apply Summation.undefined_term norm _ n
      rw [acc,missing]
      cases probe (iterateKernel (branch q p f g) n x) t <;> rfl
    · symm
      apply Summation.undefined_term norm _ n
      rw [missing]
      rfl


private theorem loop_eq (q p : ℚ) (f : Bool → σ → σ) (x : σ) :
    loop q p f x = kernelValueAt (branch q p (f false) (f true)) x := by
  let recCall (b : Bool) (r : ℝ) : Recursion.Program σ (D σ) (D σ) :=
    .unary (scaleValue (some r)) (scale_none_right _)
      (.call (.constant (fun y => some (f b y))))
  let more : Recursion.Program σ (D σ) (D σ) :=
    .binary addValue (fun _ => rfl) add_none_right (recCall false (1-p)) (recCall true p)
  let body : Recursion.Program σ (D σ) (D σ) :=
    .binary addValue (fun _ => rfl) add_none_right
      (.constant (fun y => some (.scale (1-q) (.dirac y))))
      (.unary (scaleValue (some (q:ℝ))) (scale_none_right _) more)
  unfold loop
  rw [coin_eq q, coin_eq p]
  change (functionValue (some fun k => some fun y => body.eval k y)).bind (· x) = _
  rw [functionValue_strict body _ (fun _ => rfl) (fun _ => rfl)]
  rfl

/-- One fresh draw at each visit, for exactly n visits. No commutation
condition is needed to take the stopping time outside this body. -/
def steps (p : ℚ) (f : Bool → σ → σ) (cont : σ → C α) : ℕ → σ → C α
  | 0 => cont
  | n+1 => fun y => bindValue (coin p) (some fun b => steps p f cont n (f b y))

/-- A repeat loop can provide the two equations directly, even if its
source language wraps each intermediate distribution in a program. -/
theorem steps_eq (p : ℚ) (f : Bool → σ → σ) (cont : σ → C α) (r : ℕ → σ → C α)
    (zero : ∀ y, r 0 y = cont y)
    (succ : ∀ n y, r (n+1) y = bindValue (coin p) (some fun b => r n (f b y))) :
    r = steps p f cont := by
  funext n y
  induction n generalizing y with
  | zero => exact zero y
  | succ n ih => rw [succ, steps]; simp only [ih]

private theorem probe_steps (p : ℚ) (f : Bool → σ → σ) (cont : σ → C α)
    (n : ℕ) (x : σ) (t : α → Option ℝ) :
    probe (steps p f cont n x) t =
      layer p (f false) (f true) (fun y => probe (cont y) t) n x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [steps, probe_bind, coin_eq]
    exact congrArg₂ (average p) (ih (f false x)) (ih (f true x))

/-- Condition on the stopping time before trying to solve the body. The
series keeps each finite layer intact even for signed, partial probes. -/
theorem factor (q p : ℚ) (hq : 0 ≤ q ∧ q < 1) (hp : 0 ≤ p ∧ p ≤ 1)
    (f : Bool → σ → σ) (x : σ) (cont : σ → C α) :
    Same (bindValue (loop q p f x) (some cont)) (draw q (fun n => steps p f cont n x)) := by
  intro t
  have hq' : 0 ≤ (q : ℝ) ∧ (q : ℝ) < 1 := by exact_mod_cast hq
  have hp' : 0 ≤ (p : ℝ) ∧ (p : ℝ) ≤ 1 := by exact_mod_cast hp
  rw [probe_bind, loop_eq, layers _ _ hq' hp', draw_probe]
  simp only [probe_steps]

private theorem layer_last (p : ℝ) (f g : σ → σ) (t : σ → Option ℝ) (n : ℕ) (x : σ) :
    layer p f g t (n+1) x =
      layer p f g (fun y => average p (t (f y)) (t (g y))) n x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => exact congrArg₂ (average p) (ih (f x)) (ih (g x))

private theorem average_swap (p : ℝ) (a b : Option ℝ) :
    average p a b = Value.add (Value.mul (some p) b) (Value.mul (some (1-p)) a) := by
  cases a <;> cases b <;> simp [average,Value.add,Value.mul,add_comm]

/-- The count invariant need not determine the full state. Only the
terminal observation has to agree on all states in the same class. -/
private theorem layer_total (p : ℝ) (f : Bool → σ → σ) (x : σ) (R : ℕ → ℕ → σ → Prop)
    (hi : R 0 0 x)
    (h0 : ∀ n k y, R n k y → R (n+1) k (f false y))
    (h1 : ∀ n k y, R n k y → R (n+1) (k+1) (f true y))
    (t : σ → Option ℝ) (w : ℕ → ℕ → Option ℝ)
    (h : ∀ n k y, R n k y → t y = w n k) (n : ℕ) :
    layer p (f false) (f true) t n x =
      Recursion.Walk.total p (1-p) (fun k l => w (k+l) k) n := by
  induction n generalizing t w with
  | zero => rw [Recursion.Walk.total_zero]; exact h 0 0 x hi
  | succ n ih =>
    let next (i j : ℕ) := average p (w (i+1) j) (w (i+1) (j+1))
    rw [layer_last, ih _ next, ← Recursion.Walk.total_step]
    · congr 1
      funext k l
      rw [Nat.succ_add, Nat.add_succ]
      exact average_swap _ _ _
    · intro i j y hy
      exact congrArg₂ (average p) (h _ _ _ (h0 i j y hy)) (h _ _ _ (h1 i j y hy))

private theorem count_of_invariant (p : ℚ) (f : Bool → σ → σ) (x : σ)
    (R : ℕ → ℕ → σ → Prop) (hi : R 0 0 x)
    (h0 : ∀ n k y, R n k y → R (n+1) k (f false y))
    (h1 : ∀ n k y, R n k y → R (n+1) (k+1) (f true y))
    (cont : σ → C α) (g : ℕ → ℕ → C α)
    (tail : ∀ n k y, R n k y → Same (cont y) (g n k)) (n : ℕ) :
    Same (steps p f cont n x) (trials n p (g n)) := by
  intro t
  rw [probe_steps, probe_trials, layer_total _ _ _ R hi h0 h1 _ (fun i j => probe (g i j) t)
    (fun i j y hy => tail i j y hy t)]
  apply Recursion.Walk.finite_same
  intro k hk
  have le : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  dsimp only
  rw [Nat.add_sub_of_le le]

/-- Collapse a fixed number of trials to a finite mixture. The state and
continuation equations are required only for reachable index pairs. -/
theorem count (p : ℚ) (f : Bool → σ → σ)
    (x : σ) (u : ℕ → ℕ → σ) (hi : u 0 0 = x)
    (h0 : ∀ n k, k ≤ n → f false (u n k) = u (n+1) k)
    (h1 : ∀ n k, k ≤ n → f true (u n k) = u (n+1) (k+1))
    (cont : σ → C α) (g : ℕ → ℕ → C α)
    (tail : ∀ n k, k ≤ n → Same (cont (u n k)) (g n k)) (n : ℕ) :
    Same (steps p f cont n x) (trials n p (g n)) := by
  refine count_of_invariant p f x (fun i j y => j ≤ i ∧ y = u i j)
    ⟨le_rfl, hi.symm⟩ ?_ ?_ cont g ?_ n
  · rintro i j _ ⟨le, rfl⟩
    exact ⟨Nat.le_succ_of_le le, h0 i j le⟩
  · rintro i j _ ⟨le, rfl⟩
    exact ⟨Nat.succ_le_succ le, h1 i j le⟩
  · rintro i j _ ⟨le, rfl⟩
    exact tail i j le

/-- Project away state that has no effect on the visible transitions
or exit. Only the projected state needs a solution in terms of counts. -/
theorem projectCount {τ : Type} (q p : ℚ) (hq : 0 ≤ q ∧ q < 1) (hp : 0 ≤ p ∧ p ≤ 1)
    (f : Bool → σ → σ) (x : σ) (pr : σ → τ) (g : Bool → τ → τ)
    (map : ∀ b y, pr (f b y) = g b (pr y))
    (cont : σ → C α) (u : ℕ → ℕ → τ) (hi : u 0 0 = pr x)
    (h0 : ∀ n k, k ≤ n → g false (u n k) = u (n+1) k)
    (h1 : ∀ n k, k ≤ n → g true (u n k) = u (n+1) (k+1))
    (out : ℕ → ℕ → C α)
    (tail : ∀ n j y, pr y = u n j → Same (cont y) (out n j)) :
    Same (bindValue (loop q p f x) (some cont)) (draw q (fun n => trials n p (out n))) := by
  refine (factor q p hq hp f x cont).trans (draw_congr _ _ _
    (count_of_invariant p f x (fun i j y => j ≤ i ∧ pr y = u i j)
      ⟨le_rfl, hi.symm⟩ ?_ ?_ cont out (fun i j y hy => tail i j y hy.2)))
  · rintro i j y ⟨le, hy⟩
    exact ⟨Nat.le_succ_of_le le, (map _ y).trans ((congrArg (g false) hy).trans (h0 i j le))⟩
  · rintro i j y ⟨le, hy⟩
    exact ⟨Nat.succ_le_succ le, (map _ y).trans ((congrArg (g true) hy).trans (h1 i j le))⟩

/-- The stopping time and success count suffice for any state evolution
with the two indicated successor equations. The continuation may draw
further samples or make observations on the resulting state. -/
theorem compose (a b c d : ℕ) (hb : 0 < b) (hd : 0 < d) (f : Bool → σ → σ)
    (x : σ) (u : ℕ → ℕ → σ) (hi : u 0 0 = x)
    (h0 : ∀ n k, f false (u n k) = u (n+1) k)
    (h1 : ∀ n k, f true (u n k) = u (n+1) (k+1))
    (cont : σ → C α) (g : ℕ → ℕ → C α)
    (tail : ∀ n k, Same (cont (u n k)) (g n k)) :
    Same (bindValue (loop (rate a b) (rate c d) f x) (some cont))
      (GeometricBind.draw (rate a b) (fun n => trials n (rate c d) (g n))) :=
  (factor _ _ (valid a b hb) (admissible c d hd) f x cont).trans
    (draw_congr _ _ _ (count _ f x u hi (fun n k _ => h0 n k) (fun n k _ => h1 n k)
      cont g (fun n k _ => tail n k)))

/-- Exact presentation printed by a finite sum with an explicit weight. -/
def printed (n : ℕ) (w : ℕ → ℝ) (g : ℕ → C α) : C α :=
  rangeRows (fun k => scaleValue (some (w k)) (g k)) (n+1)

theorem weights (n c d : ℕ) (hd : 0 < d) (g e : ℕ → C α) (tail : ∀ k, g k = e k) :
    trials n (rate c d) g =
      printed n (fun k => (n.choose k : ℝ) * (ratio c (c+d))^k * (ratio d (c+d))^(n-k)) e := by
  have hr : (rate c d : ℝ) = ratio c (c+d) := by simp [rate, ratio]
  have h : 1 - ratio c (c+d) = ratio d (c+d) := by
    have pos : (0:ℝ) < (c:ℝ)+d := by positivity
    simp only [ratio, Nat.cast_add]
    field_simp
  simp only [trials, printed, tail, hr, h]

theorem fair (n : ℕ) (g e : ℕ → C α) (tail : ∀ k, g k = e k) :
    trials n (rate 1 1) g =
      printed n (fun k => (n.choose k : ℝ) * (1/2 : ℝ)^n) e := by
  rw [weights n 1 1 one_pos g e tail]
  have h : ratio 1 (1+1) = (1/2 : ℝ) := by norm_num [ratio]
  congr 1
  funext k
  by_cases le : k ≤ n
  · rw [h, mul_assoc, ← pow_add, Nat.add_sub_of_le le]
  · simp [Nat.choose_eq_zero_of_lt (lt_of_not_ge le)]

private theorem total_const (p : ℝ) (z : Option ℝ) (n : ℕ) :
    Recursion.Walk.total p (1-p) (fun _ _ => z) n = z := by
  induction n with
  | zero => exact Recursion.Walk.total_zero ..
  | succ n ih =>
    rw [← Recursion.Walk.total_step]
    have e : Value.add (Value.mul (some p) z) (Value.mul (some (1-p)) z) = z := by
      cases z with
      | none => rfl
      | some y =>
        change some (p*y+(1-p)*y) = some y
        rw [← add_mul,add_sub_cancel,one_mul]
    simp only [e]
    exact ih

theorem fixed (n : ℕ) (p : ℚ) (g : ℕ → C α) (t : α → Option ℝ) (z : ℝ)
    (h : ∀ k, Reads (g k) t z) : Reads (trials n p g) t z := by
  unfold Reads at *
  simp only [probe_trials, h, total_const]

theorem unit (n : ℕ) (p : ℚ) (g : ℕ → C α) (h : ∀ k, massValue (g k) = some 1) :
    massValue (trials n p g) = some 1 :=
  fixed n p g (fun _ => some 1) 1 h

theorem trials_const (n : ℕ) (p : ℚ) (d : C α) :
    Same (trials n p (fun _ => d)) d := by
  intro t
  rw [probe_trials]
  exact total_const _ _ _

#qsym_check_axioms weights
#qsym_check_axioms fair
#qsym_check_axioms fixed
#qsym_check_axioms unit
#qsym_check_axioms trials_const
#qsym_check_axioms steps_eq
#qsym_check_axioms factor
#qsym_check_axioms count
#qsym_check_axioms projectCount
#qsym_check_axioms compose
#qsym_check_axioms probe_trials
#qsym_check_axioms trials_congr

end QSym.WalkTrials
