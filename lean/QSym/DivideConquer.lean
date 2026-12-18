import QSym.Summation
import QSym.AffineRecurrence
import QSym.AxiomCheck

namespace QSym.DivideConquer
open scoped BigOperators

-- The seed is evaluated at the actual terminal subproblem, not at a
-- hypothetical power-of-b boundary.
def formula (b c : ℕ) (seed toll : ℕ → ℕ) (n : ℕ) : ℕ :=
  c^(Nat.log b n) * seed (n / b^(Nat.log b n)) +
    ∑ j ∈ Finset.range (Nat.log b n), c^j * toll (n / b^j)

theorem formula_base (b c : ℕ) (seed toll : ℕ → ℕ) (n : ℕ) (hn : n<b) :
    formula b c seed toll n = seed n := by simp [formula, Nat.log_of_lt hn]

theorem quotient (n b j : ℕ) : n / b / b^j = n / b^(j+1) := by
  rw [Nat.div_div_eq_div_mul, pow_succ', Nat.mul_comm]

theorem formula_step (b c : ℕ) (hb : 1<b) (seed toll : ℕ → ℕ) (n : ℕ) (hn : b≤n) :
    formula b c seed toll n = c * formula b c seed toll (n/b) + toll n := by
  have hl : Nat.log b n = Nat.log b (n/b)+1 := by
    rw [Nat.log]; simp [hn,hb]
  unfold formula
  rw [hl, Finset.sum_range_succ']
  simp only [pow_zero, Nat.div_one, one_mul]
  simp only [pow_succ', ← Nat.div_div_eq_div_mul, mul_assoc]
  rw [← Finset.mul_sum]
  ring

theorem solve (p : Recursion.Program ℕ ℕ ℕ) (b c : ℕ) (hb : 1<b)
    (seed toll : ℕ → ℕ)
    (hp : ∀ g n, p.eval g n = if n<b then some (seed n)
      else Value.add (Value.mul (some c) (g (n/b))) (some (toll n))) :
    FixedPoint.value p.functional = fun n => some (formula b c seed toll n) := by
  funext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [← p.unfold, hp]
    by_cases hn : n<b
    · rw [if_pos hn, formula_base b c seed toll n hn]
    · have hbn : b≤n := Nat.le_of_not_gt hn
      rw [if_neg hn, ih (n/b) (Nat.div_lt_self (by omega) hb), formula_step b c hb seed toll n hbn]
      rfl

theorem div_some (n b : ℕ) (hb : b≠0) :
    Functions.divN.apply (some n) (some b) = some (n/b) := by
  simp [Functions.divN, Function2.apply, hb]
  rfl

theorem log_some (b n : ℕ) (hb : 1<b) :
    Functions.logN.apply (some b) (some n) = some (Nat.log b n) := by
  simp [Functions.logN, Function2.apply, hb]

noncomputable def result (b : ℕ) (c : Option ℕ)
    (seed toll : Option ℕ → Option ℕ) (n : ℕ) :=
  let l := Functions.logN.apply (some b) (some n)
  let atLevel (j : Option ℕ) := Functions.divN.apply (some n) (Functions.powNN.apply (some b) j)
  Functions.addN.apply
    (Functions.mulN.apply (Functions.powNN.apply c l)
      ((atLevel l).bind (fun x => seed (some x))))
    (Summation.rangeValue (some (fun j => Functions.mulN.apply
      (Functions.powNN.apply c (some j))
      ((atLevel (some j)).bind (fun x => toll (some x))))) l)

theorem result_eq (b c : ℕ) (hb : 1<b) (seed toll : ℕ → ℕ)
    (s t : Option ℕ → Option ℕ) (hs : ∀ n, s (some n)=some (seed n))
    (ht : ∀ n, t (some n)=some (toll n)) (n : ℕ) :
    result b (some c) s t n = some (formula b c seed toll n) := by
  have hpos (j : ℕ) : b^j≠0 := pow_ne_zero _ (by omega)
  have hp (x j : ℕ) : Functions.powNN.apply (some x) (some j)=some (x^j) := by simp [Functions.powNN,Function2.apply]
  simp only [result, log_some b n hb, hp, div_some _ _ (hpos _), Option.some_bind, hs, ht]
  simp [Summation.rangeValue, Summation.finite, formula, Function2.apply, Functions.mulN, Functions.addN]

#qsym_check_axioms solve

theorem some_of_domain {v : Option ℕ} (h : Domain.Correct v (some true)) : v=some (v.getD 0) := by
  have hd := h.iff.mpr rfl
  cases v <;> simp_all [Value.Defined]

noncomputable def condition (b : ℕ) (inclusive : Bool) (n : ℕ) :=
  if inclusive then Functions.leN.apply (some n) (some (b-1))
  else Functions.ltN.apply (some n) (some b)

theorem cut_eq (k : ℕ) (hk : 0 < k) (inclusive : Bool) (n : ℕ) :
    condition k inclusive n = some (decide (n < k)) := by
  have h : n ≤ k-1 ↔ n < k := by omega
  cases inclusive <;> simp [condition, Function2.apply, Functions.leN, Functions.ltN, h]

theorem condition_eq (b : ℕ) (hb : 1<b) (inclusive : Bool) (n : ℕ) :
    condition b inclusive n = some (decide (n<b)) :=
  cut_eq b (by omega) inclusive n

noncomputable def step (b : ℕ) (inclusive reverse : Bool) (seed : ℕ → ℕ)
    (e : ℕ → AffineRecurrence.Expr ℕ) (g : ℕ → Option ℕ) (n : ℕ) :=
  let p := condition b inclusive n
  let yes := Value.mask p (some (seed n))
  let no := Value.mask (Value.not p)
    ((e n).eval Functions.addN.apply Functions.mulN.apply
      ((Functions.divN.apply (some n) (some b)).bind g))
  if reverse then Functions.addN.apply no yes else Functions.addN.apply yes no

theorem step_eq (b : ℕ) (hb : 1<b) (inclusive reverse : Bool) (seed : ℕ → ℕ)
    (e : ℕ → AffineRecurrence.Expr ℕ) (g : ℕ → Option ℕ) (n : ℕ) :
    step b inclusive reverse seed e g n = if n<b then some (seed n)
      else (e n).eval Value.add Value.mul (g (n/b)) := by
  simp only [step,condition_eq b hb,div_some n b (by omega),Option.some_bind,
    AffineRecurrence.addN,AffineRecurrence.mulN]
  by_cases hn : n<b
  · cases reverse <;> simp [hn,Value.mask,Value.not,Value.add]
  · cases he : (e n).eval Value.add Value.mul (g (n/b)) <;>
      cases reverse <;> simp [hn,Value.mask,Value.not,Value.add,he]

theorem solve_expr (p : Recursion.Program ℕ ℕ ℕ) (b c : ℕ) (hb : 1<b)
    (inclusive reverse : Bool) (seed : ℕ → ℕ) (e : ℕ → AffineRecurrence.Expr ℕ)
    (hc : ∀ n, (e n).coefficient=c)
    (hp : ∀ g n, p.eval g n = step b inclusive reverse seed e g n) :
    FixedPoint.value p.functional = fun n => some (formula b c seed (fun j => (e j).offset) n) := by
  funext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [← p.unfold,hp,step_eq b hb]
    by_cases hn : n<b
    · rw [if_pos hn,formula_base b c seed _ n hn]
    · have hbn : b≤n := Nat.le_of_not_gt hn
      rw [if_neg hn,ih (n/b) (Nat.div_lt_self (by omega) hb),AffineRecurrence.Expr.eval_some,hc,
        formula_step b c hb seed _ n hbn]

theorem offset_eq (e : AffineRecurrence.Expr ℕ) :
    e.eval Functions.addN.apply Functions.mulN.apply (some 0)=some e.offset := by
  rw [AffineRecurrence.addN,AffineRecurrence.mulN,AffineRecurrence.Expr.eval_some];simp

theorem solve_sum (p : Recursion.Program ℕ ℕ ℕ) (b c : ℕ) (hb : 1<b)
    (inclusive reverse : Bool) (seed : ℕ → ℕ) (e : ℕ → AffineRecurrence.Expr ℕ)
    (hc : ∀ n, (e n).coefficient=c)
    (hp : ∀ g n, p.eval g n = step b inclusive reverse seed e g n)
    (co : Option ℕ) (hco : co=some c) (s t : Option ℕ → Option ℕ)
    (hs : ∀ n, s (some n)=some (seed n)) (ht : ∀ n, t (some n)=some ((e n).offset)) :
    FixedPoint.value p.functional = fun n => result b co s t n := by
  rw [hco,solve_expr p b c hb inclusive reverse seed e hc hp]
  funext n;exact (result_eq b c hb seed _ s t hs ht n).symm

#qsym_check_axioms solve_sum

/-! The cutoff need not equal the divisor. Dividing n by k first reduces
the number of levels to the number of digits of n/k, with zero digits at
zero. The same depth works for all the numeric result types. -/
def depth (b k n : ℕ) := Nat.log b (n/k) + if k ≤ n then 1 else 0

theorem depth_base (b k n : ℕ) (h : n < k) : depth b k n = 0 := by
  simp [depth, Nat.div_eq_of_lt h, Nat.not_le_of_lt h]

theorem depth_radix (b n : ℕ) (hb : 1 < b) : depth b b n = Nat.log b n := by
  by_cases h : b ≤ n
  · rw [depth, if_pos h]
    conv => rhs; rw [Nat.log]
    simp [hb, h]
  · rw [depth_base b b n (by omega), Nat.log_of_lt (show n < b by omega)]

theorem depth_step (b k n : ℕ) (hb : 1 < b) (hk : 0 < k) (h : k ≤ n) :
    depth b k n = depth b k (n/b) + 1 := by
  have hq : n/b/k = n/k/b := by rw [Nat.div_div_eq_div_mul, Nat.mul_comm b k, Nat.div_div_eq_div_mul]
  have ht : k ≤ n/b ↔ b ≤ n/k := by
    rw [Nat.le_div_iff_mul_le (show 0 < b by omega), Nat.le_div_iff_mul_le hk, Nat.mul_comm]
  rw [depth, if_pos h, ← depth_radix b (n/k) hb]
  simp only [depth, ht, hq]

noncomputable def levels (b k n : ℕ) :=
  Functions.addN.apply
    (if k = 1 then Functions.logN.apply (some b) (some n) else
      (Functions.divN.apply (some n) (some k)).bind fun q => Functions.logN.apply (some b) (some q))
    (Value.mask (Functions.leN.apply (some k) (some n)) (some (1 : ℕ)))

theorem levels_eq (b k : ℕ) (hb : 1 < b) (hk : 0 < k) (n : ℕ) :
    levels b k n = some (depth b k n) := by
  have hq : (if k = 1 then Functions.logN.apply (some b) (some n) else
      (Functions.divN.apply (some n) (some k)).bind fun q => Functions.logN.apply (some b) (some q)) =
      some (Nat.log b (n/k)) := by
    split
    · subst k; simpa using log_some b n hb
    · rw [div_some _ _ hk.ne', Option.some_bind, log_some _ _ hb]
  rw [levels, hq]
  by_cases h : k ≤ n <;> simp [depth, h, Functions.leN, Functions.addN, Function2.apply, Value.mask]

/-- Turn a guard on the recursive row into the complementary test on
the base row. Both masks use the test at the same defined input. -/
theorem high_eq (k : ℕ) (hk : 0 < k) (inclusive : Bool) (n : ℕ) :
    let low := condition k inclusive n
    let high := if inclusive then Functions.ltN.apply (some (k-1)) (some n)
      else Functions.leN.apply (some k) (some n)
    high = Value.not low ∧ Value.not high = low := by
  by_cases h : n < k
  · have hl : n ≤ k-1 := by omega
    cases inclusive <;> simp [condition, Functions.ltN, Functions.leN, Function2.apply, Value.not,
      h, hl, Nat.not_le_of_lt h, Nat.not_lt_of_ge hl]
  · have hh : k-1 < n := by omega
    cases inclusive <;> simp [condition, Functions.ltN, Functions.leN, Function2.apply, Value.not,
      h, hh, Nat.le_of_not_gt h, Nat.not_le_of_lt hh]

noncomputable def zeroTest (n : ℕ) :=
  Value.not (Functions.nonzeroZ.apply (Functions.castNZ.apply (some n)))

theorem zeroTest_eq (n : ℕ) : zeroTest n = some (decide (n < 1)) := by
  cases n <;> simp [zeroTest, Functions.nonzeroZ, Functions.castNZ, Function1.apply, Value.not]
  omega

section Ring
variable {R : Type} [CommSemiring R]

def formulaAt (b k : ℕ) (c : R) (seed toll : ℕ → R) (n : ℕ) : R :=
  c^(depth b k n) * seed (n / b^(depth b k n)) +
    ∑ j ∈ Finset.range (depth b k n), c^j * toll (n / b^j)

theorem formulaAt_step (b k : ℕ) (c : R) (hb : 1 < b) (hk : 0 < k)
    (seed toll : ℕ → R) (n : ℕ) (hn : k ≤ n) :
    formulaAt b k c seed toll n = c * formulaAt b k c seed toll (n/b) + toll n := by
  unfold formulaAt
  rw [depth_step b k n hb hk hn, Finset.sum_range_succ']
  simp only [pow_zero, Nat.div_one, one_mul]
  simp only [pow_succ', ← Nat.div_div_eq_div_mul, mul_assoc]
  rw [← Finset.mul_sum]
  ring

noncomputable def stepAt (add mul : Option R → Option R → Option R) (b : ℕ)
    (test : ℕ → Option Bool) (reverse : Bool) (seed : ℕ → R)
    (e : ℕ → AffineRecurrence.Expr R) (g : ℕ → Option R) (n : ℕ) :=
  let p := test n
  let yes := Value.mask p (some (seed n))
  let no := Value.mask (Value.not p)
    ((e n).eval add mul ((Functions.divN.apply (some n) (some b)).bind g))
  if reverse then add no yes else add yes no

theorem stepAt_eq (add mul : Option R → Option R → Option R) (ha : add = Value.add) (hm : mul = Value.mul)
    (b k : ℕ) (hb : 1<b) (test : ℕ → Option Bool) (htest : ∀ n, test n = some (decide (n < k)))
    (reverse : Bool) (seed : ℕ → R) (e : ℕ → AffineRecurrence.Expr R) (g : ℕ → Option R) (n : ℕ) :
    stepAt add mul b test reverse seed e g n = if n<k then some (seed n)
      else (e n).eval Value.add Value.mul (g (n/b)) := by
  subst ha hm
  simp only [stepAt,htest,div_some n b (by omega),Option.some_bind]
  by_cases hn : n<k
  · cases reverse <;> simp [hn,Value.mask,Value.not,Value.add]
  · cases he : (e n).eval Value.add Value.mul (g (n/b)) <;>
      cases reverse <;> simp [hn,Value.mask,Value.not,Value.add,he]

theorem solve_exprAt (p : Recursion.Program ℕ R R) (add mul : Option R → Option R → Option R)
    (ha : add = Value.add) (hm : mul = Value.mul) (b k : ℕ) (c : R) (hb : 1<b) (hk : 0<k)
    (test : ℕ → Option Bool) (htest : ∀ n, test n = some (decide (n < k)))
    (reverse : Bool) (seed : ℕ → R) (e : ℕ → AffineRecurrence.Expr R)
    (hc : ∀ n, (e n).coefficient=c)
    (hp : ∀ g n, p.eval g n = stepAt add mul b test reverse seed e g n) :
    FixedPoint.value p.functional = fun n => some (formulaAt b k c seed (fun j => (e j).offset) n) := by
  funext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [← p.unfold,hp,stepAt_eq add mul ha hm b k hb test htest]
    by_cases hn : n<k
    · simp [hn, formulaAt, depth_base b k n hn]
    · have hkn : k≤n := Nat.le_of_not_gt hn
      rw [if_neg hn,ih (n/b) (Nat.div_lt_self (by omega) hb),AffineRecurrence.Expr.eval_some,hc,
        formulaAt_step b k c hb hk seed _ n hkn]

theorem offsetRing_eq (add mul : Option R → Option R → Option R) (ha : add = Value.add) (hm : mul = Value.mul)
    (e : AffineRecurrence.Expr R) : e.eval add mul (some 0)=some e.offset := by
  subst ha hm; rw [AffineRecurrence.Expr.eval_some]; simp

theorem offsetRing_at (add mul : Option R → Option R → Option R) (ha : add = Value.add) (hm : mul = Value.mul)
    (z : Option R) (hz : z = some 0) (e : AffineRecurrence.Expr R) : e.eval add mul z = some e.offset := by
  subst hz; exact offsetRing_eq add mul ha hm e

noncomputable def resultAt (add mul : Option R → Option R → Option R) (pow : Option R → Option ℕ → Option R)
    (b : ℕ) (count : ℕ → Option ℕ) (c : Option R) (seed toll : Option ℕ → Option R) (n : ℕ) :=
  let l := count n
  let atLevel (j : Option ℕ) := Functions.divN.apply (some n) (Functions.powNN.apply (some b) j)
  add (mul (pow c l) ((atLevel l).bind (fun x => seed (some x))))
    (Summation.rangeValue (some (fun j => mul (pow c (some j))
      ((atLevel (some j)).bind (fun x => toll (some x))))) l)

theorem resultAt_eq (add mul : Option R → Option R → Option R) (ha : add = Value.add) (hm : mul = Value.mul)
    (pow : Option R → Option ℕ → Option R) (hpow : ∀ x j, pow (some x) (some j) = some (x^j))
    (b k : ℕ) (c : R) (hb : 1<b)
    (count : ℕ → Option ℕ) (hcount : ∀ n, count n = some (depth b k n)) (seed toll : ℕ → R)
    (s t : Option ℕ → Option R) (hs : ∀ n, s (some n)=some (seed n))
    (ht : ∀ n, t (some n)=some (toll n)) (n : ℕ) :
    resultAt add mul pow b count (some c) s t n = some (formulaAt b k c seed toll n) := by
  subst ha hm
  have hpos (j : ℕ) : b^j≠0 := pow_ne_zero _ (by omega)
  have hp (x j : ℕ) : Functions.powNN.apply (some x) (some j)=some (x^j) := by simp [Functions.powNN,Function2.apply]
  simp only [resultAt, hcount n, hp, div_some _ _ (hpos _), Option.some_bind, hs, ht, hpow]
  simp [Summation.rangeValue, Summation.finite, formulaAt, Value.mul, Value.add]

theorem solve_sumRingAt (p : Recursion.Program ℕ R R) (add mul : Option R → Option R → Option R)
    (ha : add = Value.add) (hm : mul = Value.mul)
    (pow : Option R → Option ℕ → Option R) (hpow : ∀ x j, pow (some x) (some j) = some (x^j))
    (b k : ℕ) (c : R) (hb : 1<b)
    (count : ℕ → Option ℕ) (hcount : ∀ n, count n = some (depth b k n))
    (hk : 0<k) (test : ℕ → Option Bool) (htest : ∀ n, test n = some (decide (n < k)))
    (reverse : Bool) (seed : ℕ → R) (e : ℕ → AffineRecurrence.Expr R)
    (hc : ∀ n, (e n).coefficient=c)
    (hp : ∀ g n, p.eval g n = stepAt add mul b test reverse seed e g n)
    (co : Option R) (hco : co=some c) (s t : Option ℕ → Option R)
    (hs : ∀ n, s (some n)=some (seed n)) (ht : ∀ n, t (some n)=some ((e n).offset)) :
    FixedPoint.value p.functional = fun n => resultAt add mul pow b count co s t n := by
  rw [hco,solve_exprAt p add mul ha hm b k c hb hk test htest reverse seed e hc hp]
  funext n;exact (resultAt_eq add mul ha hm pow hpow b k c hb count hcount seed _ s t hs ht n).symm

-- Keep the shorter logarithm and the established certificate interface
-- when the initial cutoff already equals the divisor.
noncomputable abbrev stepRing (add mul : Option R → Option R → Option R)
    (b : ℕ) (inclusive : Bool) := stepAt add mul b (condition b inclusive)

noncomputable abbrev resultRing (add mul : Option R → Option R → Option R)
    (pow : Option R → Option ℕ → Option R) (b : ℕ) :=
  resultAt add mul pow b (fun n => Functions.logN.apply (some b) (some n))

theorem solve_sumRing (p : Recursion.Program ℕ R R) (add mul : Option R → Option R → Option R)
    (ha : add = Value.add) (hm : mul = Value.mul)
    (pow : Option R → Option ℕ → Option R) (hpow : ∀ x j, pow (some x) (some j) = some (x^j))
    (b : ℕ) (c : R) (hb : 1<b)
    (inclusive reverse : Bool) (seed : ℕ → R) (e : ℕ → AffineRecurrence.Expr R)
    (hc : ∀ n, (e n).coefficient=c)
    (hp : ∀ g n, p.eval g n = stepRing add mul b inclusive reverse seed e g n)
    (co : Option R) (hco : co=some c) (s t : Option ℕ → Option R)
    (hs : ∀ n, s (some n)=some (seed n)) (ht : ∀ n, t (some n)=some ((e n).offset)) :
    FixedPoint.value p.functional = fun n => resultRing add mul pow b co s t n :=
  solve_sumRingAt p add mul ha hm pow hpow b b c hb (fun n => Functions.logN.apply (some b) (some n))
    (fun n => (log_some b n hb).trans (congrArg some (depth_radix b n hb).symm))
    (by omega) (condition b inclusive) (condition_eq b hb inclusive) reverse seed e hc hp co hco s t hs ht

theorem powNN_some (x j : ℕ) : Functions.powNN.apply (some x) (some j) = some (x^j) := by
  simp [Functions.powNN, Function2.apply]

theorem powZN_some (x : ℤ) (j : ℕ) : Functions.powZN.apply (some x) (some j) = some (x^j) := by
  simp [Functions.powZN,Function2.apply]
theorem powQN_some (x : ℚ) (j : ℕ) : Functions.powQN.apply (some x) (some j) = some (x^j) := by
  simp [Functions.powQN,Function2.apply]
theorem powRN_some (x : ℝ) (j : ℕ) : Functions.powRN.apply (some x) (some j) = some (x^j) := by
  simp [Functions.powRN,Function2.apply]

theorem some_of_domain_zero {v : Option R} (h : Domain.Correct v (some true)) : v=some (v.getD 0) := by
  have hd := h.iff.mpr rfl
  cases v <;> simp_all [Value.Defined]

end Ring

#qsym_check_axioms solve_sumRingAt
#qsym_check_axioms solve_sumRing
end QSym.DivideConquer
