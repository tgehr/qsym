import QSym.WalkChoice
import QSym.Batch

/-! Marginalization of hidden binomial counts. Calculations take place on
partial probes, preserving undefined values even for zero weights. -/
namespace QSym.WalkThin
open Distribution Distribution.Atomic GeometricBind GeometricScope WalkTrials
open Batch (avg block block_avg)

variable {α : Type}

theorem probe_count (n : ℕ) (p : ℚ) (g : ℕ → C α) (t : α → Option ℝ) :
    probe (trials n p g) t = block p n (fun j => probe (g j) t) :=
  (probe_trials n p g t).trans (Batch.block_total ..).symm

theorem congr (p : ℝ) (n : ℕ) (f g : ℕ → Option ℝ)
    (h : ∀ i, i ≤ n → f i = g i) : block p n f = block p n g := by
  induction n generalizing f g with
  | zero => exact h 0 le_rfl
  | succ n ih =>
    rw [block, block]
    exact ih _ _ (fun i hi => congrArg₂ (avg p)
      (h i (Nat.le_succ_of_le hi)) (h (i+1) (Nat.succ_le_succ hi)))

theorem step (p : ℝ) (n : ℕ) (g : ℕ → Option ℝ) :
    block p (n+1) g = block p n (fun j => avg p (g j) (g (j+1))) := rfl

#qsym_check_axioms probe_count
#qsym_check_axioms congr
#qsym_check_axioms step

private theorem mirror (p : ℝ) (n : ℕ) (g : ℕ → Option ℝ) :
    block p n (fun i => g (n-i)) = block (1-p) n g := by
  induction n generalizing g with
  | zero => rfl
  | succ n ih =>
    rw [step, step (1-p), ← ih]
    apply congr
    intro i hi
    dsimp only
    rw [Nat.succ_sub hi, Nat.succ_sub_succ_eq_sub]
    cases g (n-i) <;> cases g (n-i+1) <;> simp [avg, Value.mul, Value.add, add_comm]

private theorem mix (p q r : ℝ) (x y : Option ℝ) :
    avg p (avg r x y) (avg q x y) = avg (p*q+(1-p)*r) x y := by
  cases x <;> cases y <;> simp [avg, Value.mul, Value.add]
  ring

private theorem fewer (p q : ℝ) (n : ℕ) (g : ℕ → Option ℝ) :
    block p n (fun i => block q i g) = block (p*q) n g := by
  induction n generalizing g with
  | zero => rfl
  | succ n ih =>
    rw [step, step (p*q), ← ih]
    apply congrArg (block p n)
    funext i
    rw [step q i, block_avg, block_avg]
    generalize block q i g = x
    generalize block q i (fun j => g (j+1)) = y
    cases x <;> cases y <;> simp [avg, Value.mul, Value.add]
    ring

private theorem combined (p : ℝ) (n m : ℕ) (g : ℕ → Option ℝ) :
    block p n (fun i => block p m (fun j => g (i+j))) = block p (n+m) g := by
  induction m generalizing g with
  | zero => rfl
  | succ m ih =>
    rw [Nat.add_succ n m, step p (n+m), ← ih]
    simp only [step p m, Nat.add_succ]

private theorem routed (p q r : ℝ) (n : ℕ) (g : ℕ → Option ℝ) :
    block p n (fun i => block q i (fun j => block r (n-i) (fun k => g (j+k)))) =
      block (p*q+(1-p)*r) n g := by
  induction n generalizing g with
  | zero => rfl
  | succ n ih =>
    rw [step, step (p*q+(1-p)*r), ← ih]
    apply congr
    intro i hi
    dsimp only
    rw [Nat.succ_sub hi, Nat.succ_sub_succ_eq_sub, step q i]
    simp only [step r (n-i), Nat.add_succ, Nat.succ_add, block_avg, mix]

/-- Check the supplied reduced rational using just natural arithmetic. -/
theorem product (a b c d e f : ℕ)
    (h : decide (0 < a+b ∧ 0 < c+d ∧ 0 < e+f ∧ a*c*(e+f) = e*((a+b)*(c+d))) = true) :
    rate a b * rate c d = rate e f := by
  obtain ⟨x,y,z,w⟩ := of_decide_eq_true h
  unfold rate
  rw [div_mul_div_comm, div_eq_div_iff (by positivity) (by positivity)]
  exact_mod_cast w

theorem opposite (a b : ℕ) (h : decide (0 < a+b) = true) :
    1 - rate a b = rate b a := by
  have pos : ((a+b:ℕ) : ℚ) ≠ 0 := by exact_mod_cast (of_decide_eq_true h).ne'
  unfold rate
  rw [Nat.add_comm b a, sub_div' pos, Nat.cast_add]
  ring

theorem productMiss (a b c d e f : ℕ)
    (h : decide (0 < b+a ∧ 0 < c+d ∧ 0 < e+f ∧ b*c*(e+f) = e*((b+a)*(c+d))) = true) :
    (1 - rate a b) * rate c d = rate e f := by
  rw [opposite a b (decide_eq_true (by rw [Nat.add_comm]; exact (of_decide_eq_true h).1))]
  exact product b a c d e f h

theorem blend (a b c d e f u v : ℕ)
    (h : decide (0 < a+b ∧ 0 < c+d ∧ 0 < e+f ∧ 0 < u+v ∧
      (a*c*(e+f)+b*e*(c+d))*(u+v) = u*((a+b)*(c+d)*(e+f))) = true) :
    rate a b * rate c d + (1-rate a b) * rate e f = rate u v := by
  obtain ⟨x,y,z,t,w⟩ := of_decide_eq_true h
  rw [opposite a b (decide_eq_true x)]
  unfold rate
  rw [Nat.add_comm b a, div_mul_div_comm, div_mul_div_comm,
    div_add_div _ _ (show ((a+b:ℕ) : ℚ) * ((c+d:ℕ) : ℚ) ≠ 0 by positivity)
      (show ((a+b:ℕ) : ℚ) * ((e+f:ℕ) : ℚ) ≠ 0 by positivity),
    div_eq_div_iff (by positivity) (by positivity)]
  have eq : ((a:ℚ)*c*(e+f)+b*e*(c+d))*(u+v) = u*((a+b)*(c+d)*(e+f)) := by
    exact_mod_cast w
  push_cast
  linear_combination ((a:ℚ)+b) * eq

/-- Read the number of failures as the successes of the complementary coin. -/
theorem complement (n : ℕ) (p r : ℚ) (h : 1-p = r) (g : ℕ → C α) :
    Same (trials n p (fun i => g (n-i))) (trials n r g) := by
  subst r
  intro t
  simp only [probe_count, Rat.cast_sub, Rat.cast_one]
  exact mirror p n (fun j => probe (g j) t)

/-- Retain each hit independently with probability q. -/
theorem thin (n : ℕ) (p q r : ℚ) (h : p*q = r) (g : ℕ → C α) :
    Same (trials n p (fun i => trials i q g)) (trials n r g) := by
  subst r
  intro t
  simp only [probe_count, Rat.cast_mul, fewer]

theorem thinMiss (n : ℕ) (p q r : ℚ) (h : (1-p)*q = r) (g : ℕ → C α) :
    Same (trials n p (fun i => trials (n-i) q g)) (trials n r g) :=
  (complement n p (1-p) rfl (fun i => trials i q g)).trans (thin n (1-p) q r h g)

/-- Independent counts with a common rate add by concatenating the trials. -/
theorem sum (n m : ℕ) (p : ℚ) (g : ℕ → C α) :
    Same (trials n p (fun i => trials m p (fun j => g (i+j)))) (trials (n+m) p g) := by
  intro t
  simp only [probe_count]
  exact combined p n m (fun j => probe (g j) t)

theorem sumRev (n m : ℕ) (p : ℚ) (g : ℕ → C α) :
    Same (trials n p (fun i => trials m p (fun j => g (j+i)))) (trials (n+m) p g) := by
  refine Same.trans ?_ (sum n m p g)
  apply trials_congr
  intro i
  apply trials_congr
  intro j
  rw [Nat.add_comm]
  exact Same.refl _

/-- The two outcomes of a trial may be retained at different rates.
Only the total number retained is observable in the continuation. -/
theorem split (n : ℕ) (p q r s : ℚ) (h : p*q+(1-p)*r = s) (g : ℕ → C α) :
    Same (trials n p (fun i => trials i q (fun j => trials (n-i) r (fun k => g (j+k)))))
      (trials n s g) := by
  subst s
  intro t
  simp only [probe_count, Rat.cast_add, Rat.cast_mul, Rat.cast_sub, Rat.cast_one]
  exact routed p q r n (fun j => probe (g j) t)

theorem splitRev (n : ℕ) (p q r s : ℚ) (h : p*q+(1-p)*r = s) (g : ℕ → C α) :
    Same (trials n p (fun i => trials i q (fun j => trials (n-i) r (fun k => g (k+j)))))
      (trials n s g) := by
  refine Same.trans ?_ (split n p q r s h g)
  apply trials_congr
  intro i
  apply trials_congr
  intro j
  apply trials_congr
  intro k
  rw [Nat.add_comm k j]
  exact Same.refl _

/-- Restore the trial count wherever hits and misses are added. The
continuation can still use the individual counts, including as bounds. -/
theorem partition (n : ℕ) (p : ℚ) (g : ℕ → ℕ → ℕ → C α) :
    Same (trials n p (fun i => g i (i + (n-i)) ((n-i) + i)))
      (trials n p (fun i => g i n n)) := by
  intro t
  rw [probe_count, probe_count]
  apply congr
  intro i hi
  dsimp only
  rw [Nat.add_sub_of_le hi, Nat.sub_add_cancel hi]

#qsym_check_axioms splitRev
#qsym_check_axioms partition

/-- These exchanges use only finite sums. Independence of the lengths
is required by the type, while the continuation may read both draws. -/
theorem exchange (n m : ℕ) (p q : ℚ) (g : ℕ → ℕ → C α) :
    Same (trials n p (fun i => trials m q (g i)))
      (trials m q (fun j => trials n p (fun i => g i j))) := by
  intro t
  simp only [probe_count]
  suffices h : ∀ f : ℕ → ℕ → Option ℝ,
      block p n (fun i => block q m (f i)) = block q m (fun j => block p n (fun i => f i j)) from
    h (fun i j => probe (g i j) t)
  clear g
  induction m with
  | zero => intro f; rfl
  | succ m ih =>
    intro f
    simp only [step]
    rw [ih (fun i j => avg q (f i j) (f i (j+1)))]
    exact congrArg (block q m) (funext fun j => block_avg p q n
      (fun i => f i j) (fun i => f i (j+1)))

theorem exchangeBit (n : ℕ) (p : ℚ) (a b : ℕ) (hb : 0 < b) (g : ℕ → Bool → C α) :
    Same (trials n p (fun i => WalkChoice.mix a b (g i)))
      (WalkChoice.mix a b (fun j => trials n p (fun i => g i j))) := by
  intro t
  have e : ratio b (a+b) = 1 - ratio a (a+b) := by
    have pos : (0:ℝ) < (a:ℝ)+b := by positivity
    simp [ratio, Nat.cast_add]
    field_simp
    <;> ring
  simp only [probe_count, WalkChoice.mix_probe, e]
  exact block_avg _ _ _ (fun i => probe (g i false) t) (fun i => probe (g i true) t)

#qsym_check_axioms exchange
#qsym_check_axioms exchangeBit

theorem mixCongr (a b : ℕ) (d e : Bool → C α) (h : ∀ i, Same (d i) (e i)) :
    Same (WalkChoice.mix a b d) (WalkChoice.mix a b e) := by
  intro t
  rw [WalkChoice.mix_probe, WalkChoice.mix_probe, h false t, h true t]

theorem zero (p : ℚ) (g : ℕ → C α) : Same (trials 0 p g) (g 0) := by
  intro t
  rw [probe_count]
  rfl

#qsym_check_axioms mixCongr
#qsym_check_axioms zero

theorem unit {d e : C α} (h : Same d e) (m : massValue d = some 1) :
    massValue e = some 1 :=
  (h (fun _ => some 1)).symm.trans m

theorem reads {d e : C α} (h : Same d e) {t : α → Option ℝ} {x : ℝ} (v : Reads d t x) :
    Reads e t x :=
  (h t).symm.trans v

#qsym_check_axioms opposite
#qsym_check_axioms product
#qsym_check_axioms productMiss
#qsym_check_axioms blend
#qsym_check_axioms complement
#qsym_check_axioms thin
#qsym_check_axioms thinMiss
#qsym_check_axioms sum
#qsym_check_axioms sumRev
#qsym_check_axioms split
#qsym_check_axioms unit
#qsym_check_axioms reads
end QSym.WalkThin
