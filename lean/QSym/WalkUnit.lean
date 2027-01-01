import QSym.WalkThin

/-! Relate a shared Boolean choice to one trial and contract conditional
counts when a gate is fixed throughout the row. All laws preserve partial
probes, including observations of the count through later rows. -/
namespace QSym.WalkUnit
open Distribution Distribution.Atomic GeometricBind GeometricScope WalkTrials
open Batch (avg block block_avg)
open WalkThin (probe_count step)

variable {α : Type}

/-- A Boolean choice is one trial, including when the continuation uses
both the bit and its complement. -/
theorem coin (a b : ℕ) (hb : 0 < b) (g : ℕ → ℕ → C α) :
    Same (WalkChoice.mix a b (fun t => g t.toNat (!t).toNat))
      (trials 1 (rate a b) (fun i => g i (1-i))) := by
  intro t
  have cast : (rate a b : ℝ) = ratio a (a+b) := by simp [rate, ratio]
  have h : 1 - ratio a (a+b) = ratio b (a+b) := by
    have pos : (0:ℝ) < (a:ℝ) + b := by positivity
    simp only [ratio, Nat.cast_add]
    field_simp
  rw [WalkChoice.mix_probe, probe_trials, ← Batch.block_total, cast]
  simp only [block, avg, h]
  rfl

/-- Move a row before an independent Boolean draw. -/
theorem bitExchange (n : ℕ) (p : ℚ) (a b : ℕ) (hb : 0 < b) (g : Bool → ℕ → C α) :
    Same (WalkChoice.mix a b (fun j => trials n p (g j)))
      (trials n p (fun i => WalkChoice.mix a b (fun j => g j i))) :=
  fun t => (WalkThin.exchangeBit n p a b hb (fun i j => g j i) t).symm

#qsym_check_axioms bitExchange

/-- Gate evidence can be built up as a product of earlier switches. -/
theorem bit (b : Bool) : b.toNat ≤ 1 := by cases b <;> decide

theorem mul {a b : ℕ} (ha : a ≤ 1) (hb : b ≤ 1) : a*b ≤ 1 :=
  Nat.mul_le_mul ha hb

/-- An earlier switch either suppresses every trial or allows all of them.
The inactive case consumes the parent count with a constant continuation. -/
theorem gate (n : ℕ) (p q r : ℚ) (h : p*q = r)
    (k : ℕ) (hk : k ≤ 1) (g : ℕ → C α) :
    Same (trials n p (fun i => trials (k*i) q g)) (trials (k*n) r g) := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk with rfl | rfl
  · simp only [zero_mul]
    refine (trials_const n p _).trans ?_
    intro t
    simp only [probe_trials, Recursion.Walk.total_zero]
  · simp only [one_mul]
    exact WalkThin.thin n p q r h g

theorem gateRev (n : ℕ) (p q r : ℚ) (h : p*q = r)
    (k : ℕ) (hk : k ≤ 1) (g : ℕ → C α) :
    Same (trials n p (fun i => trials (i*k) q g)) (trials (n*k) r g) := by
  simp only [Nat.mul_comm _ k]
  exact gate n p q r h k hk g

theorem gateMiss (n : ℕ) (p q r : ℚ) (h : (1-p)*q = r)
    (k : ℕ) (hk : k ≤ 1) (g : ℕ → C α) :
    Same (trials n p (fun i => trials (k*(n-i)) q g)) (trials (k*n) r g) :=
  (WalkThin.complement n p (1-p) rfl (fun i => trials (k*i) q g)).trans
    (gate n (1-p) q r h k hk g)

theorem gateMissRev (n : ℕ) (p q r : ℚ) (h : (1-p)*q = r)
    (k : ℕ) (hk : k ≤ 1) (g : ℕ → C α) :
    Same (trials n p (fun i => trials ((n-i)*k) q g)) (trials (n*k) r g) := by
  simp only [Nat.mul_comm _ k]
  exact gateMiss n p q r h k hk g

#qsym_check_axioms coin
#qsym_check_axioms bit
#qsym_check_axioms mul
#qsym_check_axioms gate
#qsym_check_axioms gateRev
#qsym_check_axioms gateMiss
#qsym_check_axioms gateMissRev

theorem retained (a b c d e f : ℕ)
    (h : decide (0 < a+b ∧ 0 < c+d ∧ 0 < e+f ∧
      (a*(c+d)+b*c)*(e+f) = e*((a+b)*(c+d))) = true) :
    rate a b + (1-rate a b) * rate c d = rate e f := by
  have key := WalkThin.blend a b 1 0 c d e f (decide_eq_true (by
    simpa using of_decide_eq_true h))
  have hh : rate 1 0 = 1 := by norm_num [rate]
  simpa only [hh, mul_one] using key

theorem retainedMiss (a b c d e f : ℕ)
    (h : decide (0 < b+a ∧ 0 < c+d ∧ 0 < e+f ∧
      (b*(c+d)+a*c)*(e+f) = e*((b+a)*(c+d))) = true) :
    1-rate a b + rate a b * rate c d = rate e f := by
  have key := retained b a c d e f h
  rw [← WalkThin.opposite a b (decide_eq_true (by rw [Nat.add_comm]; exact (of_decide_eq_true h).1)),
      sub_sub_cancel] at key
  exact key

private theorem retry (p q : ℝ) (x y : Option ℝ) :
    avg p (avg q x y) y = avg (p+(1-p)*q) x y := by
  cases x <;> cases y <;> simp [avg, Value.mul, Value.add]
  ring

private theorem kept (p q : ℝ) (n : ℕ) (g : ℕ → Option ℝ) :
    block p n (fun i => block q (n-i) (fun j => g (i+j))) =
      block (p+(1-p)*q) n g := by
  induction n generalizing g with
  | zero => rfl
  | succ n ih =>
    rw [step, step (p+(1-p)*q), ← ih]
    apply WalkThin.congr
    intro i hi
    dsimp only
    rw [Nat.succ_sub hi, Nat.succ_sub_succ_eq_sub, step q (n-i)]
    simp only [Nat.add_succ, Nat.succ_add, block_avg, retry]

/-- Keep hits and independently retry each miss. Use the finite row directly,
so an unvisited continuation need not be defined. -/
theorem keep (n : ℕ) (p q r : ℚ) (h : p+(1-p)*q = r) (g : ℕ → C α) :
    Same (trials n p (fun i => trials (n-i) q (fun j => g (i+j)))) (trials n r g) := by
  subst r
  intro t
  simp only [probe_count, Rat.cast_add, Rat.cast_sub, Rat.cast_one, Rat.cast_mul]
  exact kept p q n (fun j => probe (g j) t)

theorem keepMiss (n : ℕ) (p q r : ℚ) (h : 1-p+p*q = r) (g : ℕ → C α) :
    Same (trials n p (fun i => trials i q (fun j => g ((n-i)+j)))) (trials n r g) := by
  refine Same.trans ?_ (keep n (1-p) q r (by simpa only [sub_sub_cancel]) g)
  refine Same.trans ?_ (WalkThin.complement n p (1-p) rfl
    (fun i => trials (n-i) q (fun j => g (i+j))))
  intro t
  rw [probe_count, probe_count]
  apply WalkThin.congr
  intro i hi
  dsimp only
  rw [Nat.sub_sub_self hi]

theorem keepRev (n : ℕ) (p q r : ℚ) (h : p+(1-p)*q = r) (g : ℕ → C α) :
    Same (trials n p (fun i => trials (n-i) q (fun j => g (j+i)))) (trials n r g) := by
  refine Same.trans ?_ (keep n p q r h g)
  apply trials_congr
  intro i
  apply trials_congr
  intro j
  rw [Nat.add_comm j i]
  exact Same.refl _

theorem keepMissRev (n : ℕ) (p q r : ℚ) (h : 1-p+p*q = r) (g : ℕ → C α) :
    Same (trials n p (fun i => trials i q (fun j => g (j+(n-i))))) (trials n r g) := by
  refine Same.trans ?_ (keepMiss n p q r h g)
  apply trials_congr
  intro i
  apply trials_congr
  intro j
  rw [Nat.add_comm j]
  exact Same.refl _

#qsym_check_axioms retained
#qsym_check_axioms retainedMiss
#qsym_check_axioms keep
#qsym_check_axioms keepMiss
#qsym_check_axioms keepRev
#qsym_check_axioms keepMissRev
/-- Change a later row's size along a proved equality while rewriting
the continuation on all draws. -/
theorem resize (n m : ℕ) (p : ℚ) (a b : ℕ → C α)
    (e : n = m) (h : ∀ k, Same (a k) (b k)) :
    Same (trials n p a) (trials m p b) :=
  e ▸ trials_congr n p a b h

/-- Pool independent rows when the continuation observes both totals.
Use the supports of the two rows to justify the natural subtractions. -/
theorem sumBoth (n m : ℕ) (p : ℚ) (g : ℕ → ℕ → C α) :
    Same (trials n p (fun i => trials m p (fun j => g (i+j) ((n-i)+(m-j)))))
      (trials (n+m) p (fun k => g k ((n+m)-k))) := by
  refine Same.trans ?_ (WalkThin.sum n m p (fun k => g k ((n+m)-k)))
  intro t
  simp only [probe_count]
  apply WalkThin.congr
  intro i hi
  apply WalkThin.congr
  intro j hj
  dsimp only
  rw [show (n-i)+(m-j) = (n+m)-(i+j) by omega]

/-- Pool the hits and misses of two groups selected by the same split.
The group lengths add to the parent size on its support. -/
theorem splitBoth (n : ℕ) (p q r s : ℚ) (h : p*q+(1-p)*r = s)
    (g : ℕ → ℕ → C α) :
    Same (trials n p (fun i => trials i q (fun j =>
      trials (n-i) r (fun k => g (j+k) ((i-j)+((n-i)-k))))))
      (trials n s (fun t => g t (n-t))) := by
  refine Same.trans ?_ (WalkThin.split n p q r s h (fun t => g t (n-t)))
  intro t
  simp only [probe_count]
  apply WalkThin.congr
  intro i hi
  apply WalkThin.congr
  intro j hj
  apply WalkThin.congr
  intro k hk
  dsimp only
  rw [show (i-j)+((n-i)-k) = n-(j+k) by omega]

#qsym_check_axioms resize
#qsym_check_axioms sumBoth
#qsym_check_axioms splitBoth
end QSym.WalkUnit
