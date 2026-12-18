import QSym.SummationGuard
import QSym.Countdown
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

/-! A shifted quotient `(n+r)/b` has the same geometric progression of
levels even when its successive roundings alternate. After `j` steps it
has accumulated the offset `r * (1+b+⋯+b^(j-1))` before dividing by
`b^j`. The test for another level can therefore be made with an integer
logarithm and one affine change of coordinates. -/

def shiftedArg (b r n j : ℕ) : ℕ :=
  (n+r*(∑ i ∈ Finset.range j, b^i))/b^j

theorem shiftedArg_zero (b r n : ℕ) : shiftedArg b r n 0 = n := by
  simp [shiftedArg]

theorem shiftedArg_step (b r n j : ℕ) (hb : 1 < b) :
    shiftedArg b r n (j+1) = shiftedArg b r ((n+r)/b) j := by
  unfold shiftedArg
  rw [Finset.sum_range_succ', pow_zero, pow_succ']
  simp only [pow_succ' b, ← Finset.mul_sum]
  rw [← Nat.add_mul_div_left (n+r) (r * ∑ i ∈ Finset.range j, b^i) (by omega : 0 < b),
    Nat.div_div_eq_div_mul]
  congr 1
  ring

def shiftedDepth (b k r n : ℕ) : ℕ :=
  if k ≤ n then Nat.log b (((b-1)*n-r)/((b-1)*k-r)) + 1 else 0

theorem shifted_level_iff (b k r n j : ℕ) (hb : 1 < b) (hr : r < (b-1)*k) :
    j < shiftedDepth b k r n ↔ k ≤ shiftedArg b r n j := by
  have hp : 0 < b-1 := by omega
  have hq : 0 < (b-1)*k-r := by omega
  have hpow : 0 < b^j := pow_pos (by omega) _
  have hg : (∑ i ∈ Finset.range j, b^i)*(b-1)+1 = b^j := by
    simpa only [Nat.sub_add_cancel (by omega : 1 ≤ b)] using geom_sum_mul_add (b-1) j
  have hsplit : (b-1)*k = ((b-1)*k-r) + r := by omega
  have hlevel : k ≤ shiftedArg b r n j ↔ b^j*((b-1)*k-r) + r ≤ (b-1)*n := by
    rw [shiftedArg, Nat.le_div_iff_mul_le hpow]
    constructor
    · intro h
      have hh := Nat.mul_le_mul_left (b-1) h
      nlinarith only [hh, congrArg (fun x => x*b^j) hsplit, congrArg (fun x => r*x) hg]
    · intro h
      apply Nat.le_of_mul_le_mul_left _ hp
      nlinarith only [h, congrArg (fun x => x*b^j) hsplit, congrArg (fun x => r*x) hg]
  rw [hlevel,shiftedDepth]
  split
  case isFalse hn =>
    have h1 := Nat.mul_le_mul_right ((b-1)*k-r) (show 1 ≤ b^j by omega)
    have h2 := Nat.mul_lt_mul_of_pos_left (Nat.lt_of_not_ge hn) hp
    simp only [one_mul] at h1
    omega
  case isTrue hn =>
    have hm := Nat.mul_le_mul_left (b-1) hn
    have hpos : 0 < ((b-1)*n-r)/((b-1)*k-r) := by
      apply Nat.div_pos <;> omega
    rw [← Nat.le_sub_iff_add_le (by omega : r ≤ (b-1)*n), ← Nat.le_div_iff_mul_le hq]
    constructor
    · intro h
      exact le_trans (Nat.pow_le_pow_right (by omega : 0 < b) (Nat.le_of_lt_succ h))
        (Nat.pow_log_le_self b hpos.ne')
    · intro h
      by_contra! hc
      exact not_le_of_gt (Nat.lt_pow_succ_log_self hb _)
        ((Nat.pow_le_pow_right (by omega : 0 < b) hc).trans h)

theorem shiftedDepth_step (b k r n : ℕ) (hb : 1 < b) (hr : r < (b-1)*k) (hn : k ≤ n) :
    shiftedDepth b k r n = shiftedDepth b k r ((n+r)/b) + 1 := by
  have eq (j : ℕ) : j < shiftedDepth b k r n ↔ j < shiftedDepth b k r ((n+r)/b) + 1 := by
    cases j with
    | zero => rw [shifted_level_iff b k r n 0 hb hr, shiftedArg_zero]; simp [hn]
    | succ i => rw [Nat.succ_lt_succ_iff, shifted_level_iff b k r n _ hb hr,
                    shiftedArg_step b r n _ hb, shifted_level_iff b k r _ _ hb hr]
  exact le_antisymm (le_of_not_gt (mt (eq _).mp (lt_irrefl _)))
    (le_of_not_gt (mt (eq _).mpr (lt_irrefl _)))

noncomputable def shiftedLevels (b k r n : ℕ) : Option ℕ :=
  let v := Functions.subN.apply (Functions.mulN.apply (some (b-1)) (some n)) (some r)
  let x := Functions.divN.apply v (some ((b-1)*k-r))
  Value.mask (Functions.leN.apply (some k) (some n))
    (Functions.addN.apply (Functions.logN.apply (some b) x) (some 1))

theorem shiftedLevels_eq (b k r : ℕ) (hb : 1 < b) (hr : r < (b-1)*k) (n : ℕ) :
    shiftedLevels b k r n = some (shiftedDepth b k r n) := by
  by_cases hk : k ≤ n
  · have h : r ≤ (b-1)*n := hr.le.trans (Nat.mul_le_mul_left _ hk)
    have hs : Functions.subN.apply (Functions.mulN.apply (some (b-1)) (some n)) (some r) =
        some ((b-1)*n-r) := by simp [Functions.subN, Functions.mulN, Function2.apply, h]
    simp only [shiftedLevels, hs, div_some _ ((b-1)*k-r) (by omega),log_some b _ hb]
    simp [Functions.addN, Functions.leN, Function2.apply, Value.mask, hk, shiftedDepth]
  · simp [shiftedLevels, Functions.leN, Function2.apply, Value.mask, hk, shiftedDepth]

noncomputable def shiftedAt (b r n : ℕ) (j : Option ℕ) : Option ℕ :=
  let power := Functions.powNN.apply (some b) j
  let series := Functions.divN.apply (Functions.subN.apply power (some 1)) (some (b-1))
  let arg := Functions.addN.apply (some n) (Functions.mulN.apply (some r) series)
  Functions.divN.apply arg power

theorem shiftedAt_eq (b r n j : ℕ) (hb : 1 < b) :
    shiftedAt b r n (some j) = some (shiftedArg b r n j) := by
  have hpow : 0 < b^j := pow_pos (by omega) _
  have hp : Functions.powNN.apply (some b) (some j) = some (b^j) := by
    simp [Functions.powNN,Function2.apply]
  have hs : Functions.subN.apply (some (b^j)) (some 1) = some (b^j-1) := by
    simp [Functions.subN, Function2.apply, (show 1 ≤ b^j by omega)]
  simp only [shiftedAt, hp, hs, div_some _ (b-1) (by omega)]
  have ha : ∀ a, Functions.addN.apply (some n) (Functions.mulN.apply (some r) (some a)) = some (n+r*a) := by
    intro a; simp [Functions.addN,Functions.mulN,Function2.apply]
  rw [ha,div_some _ _ hpow.ne', shiftedArg, Nat.geomSum_eq hb]

theorem shift_comm {R : Type} (g : ℕ → Option R) (b r n : ℕ) :
    (Functions.divN.apply (Functions.addN.apply (some r) (some n)) (some b)).bind g =
    (Functions.divN.apply (Functions.addN.apply (some n) (some r)) (some b)).bind g := by
  simp [Functions.addN,Function2.apply,Nat.add_comm]

/-- The algebra of an affine recurrence depends only on its stopping
height and its argument at each level. The encoded input and output
operations below may use different expressions for these quantities. -/
structure Descent (k : ℕ) where
  next : ℕ → ℕ
  height : ℕ → ℕ
  arg : ℕ → ℕ → ℕ
  smaller : ∀ n, k ≤ n → next n < n
  stop : ∀ n, n < k → height n = 0
  descend : ∀ n, k ≤ n → height n = height (next n) + 1
  start : ∀ n, arg n 0 = n
  advance : ∀ n j, arg n (j+1) = arg (next n) j

def floorPlan (b k : ℕ) (hb : 1 < b) (hk : 0 < k) : Descent k where
  next n := n/b
  height := depth b k
  arg n j := n/b^j
  smaller n hn := Nat.div_lt_self (by omega) hb
  stop n hn := depth_base b k n hn
  descend n hn := depth_step b k n hb hk hn
  start n := by simp
  advance n j := (quotient n b j).symm

def shiftPlan (b k r : ℕ) (hb : 1 < b) (hr : r < (b-1)*k) : Descent k where
  next n := (n+r)/b
  height := shiftedDepth b k r
  arg := shiftedArg b r
  smaller n hn := by
    rw [Nat.div_lt_iff_lt_mul (by omega : 0 < b)]
    have h : r < (b-1)*n := hr.trans_le (Nat.mul_le_mul_left _ hn)
    rw [Nat.sub_mul,one_mul] at h
    rw [Nat.mul_comm n b]; omega
  stop n hn := by simp [shiftedDepth, Nat.not_le_of_lt hn]
  descend n hn := shiftedDepth_step b k r n hb hr hn
  start := shiftedArg_zero b r
  advance n j := shiftedArg_step b r n j hb

def stridePlan (d k : ℕ) (hd : 0 < d) (hk : d ≤ k) : Descent k where
  next n := n-d
  height := Countdown.height d k
  arg n j := n-d*j
  smaller n hn := by omega
  stop := Countdown.stop d k
  descend n hn := Countdown.step d k n hd hk hn
  start n := by simp
  advance n j := by rw [Nat.mul_succ, Nat.add_comm, Nat.sub_sub]

/-- Natural subtraction can be partial. Only construct a difference on
the active branch or at a level actually reached by the recursion. -/
noncomputable def strideLevels (d k n : ℕ) :=
  if d = k then Functions.divN.apply (some n) (some d)
  else Value.mask (Functions.leN.apply (some k) (some n))
    (Functions.addN.apply (Functions.divN.apply
      (Functions.subN.apply (some n) (some k)) (some d)) (some 1))

theorem strideLevels_eq (d k n : ℕ) (hd : 0 < d) :
    strideLevels d k n = some (Countdown.height d k n) := by
  by_cases h : d = k
  · subst k
    rw [strideLevels, if_pos rfl, Countdown.exactCut d n hd, div_some _ _ hd.ne']
  · rw [strideLevels, if_neg h]
    by_cases hn : k ≤ n
    · simp [Countdown.height, hn, Functions.leN, Functions.divN, hd.ne',
        Functions.subN, Functions.addN, Function2.apply, Value.mask]
      rfl
    · simp [Countdown.height, hn, Functions.leN, Function2.apply, Value.mask]

noncomputable def strideAt (d n : ℕ) (j : Option ℕ) :=
  let taken := Functions.mulN.apply (some d) j
  Value.mask (Functions.leN.apply taken (some n)) (Functions.subN.apply (some n) taken)

section Ring
variable {R : Type} [CommSemiring R] {k : ℕ}

def formulaAlong (a : Descent k) (c : R) (seed toll : ℕ → R) (n : ℕ) : R :=
  c^(a.height n) * seed (a.arg n (a.height n)) +
    ∑ j ∈ Finset.range (a.height n), c^j * toll (a.arg n j)

theorem formulaAlong_step (a : Descent k) (c : R)
    (seed toll : ℕ → R) (n : ℕ) (hn : k ≤ n) :
    formulaAlong a c seed toll n = c * formulaAlong a c seed toll (a.next n) + toll n := by
  unfold formulaAlong
  rw [a.descend n hn, Finset.sum_range_succ']
  simp only [pow_zero, a.start, one_mul, a.advance, pow_succ', mul_assoc]
  rw [← Finset.mul_sum]
  ring

noncomputable def stepAlong (add mul : Option R → Option R → Option R) (input : ℕ → Option ℕ)
    (test : ℕ → Option Bool) (reverse : Bool) (seed : ℕ → R)
    (e : ℕ → AffineRecurrence.Expr R) (g : ℕ → Option R) (n : ℕ) :=
  let p := test n
  let yes := Value.mask p (some (seed n))
  let no := Value.mask (Value.not p) ((e n).eval add mul ((input n).bind g))
  if reverse then add no yes else add yes no

theorem stepAlong_eq (add mul : Option R → Option R → Option R) (ha : add = Value.add) (hm : mul = Value.mul)
    (a : Descent k) (input : ℕ → Option ℕ) (hi : ∀ n, k ≤ n → input n = some (a.next n))
    (test : ℕ → Option Bool) (htest : ∀ n, test n = some (decide (n < k)))
    (reverse : Bool) (seed : ℕ → R) (e : ℕ → AffineRecurrence.Expr R) (g : ℕ → Option R) (n : ℕ) :
    stepAlong add mul input test reverse seed e g n = if n<k then some (seed n)
      else (e n).eval Value.add Value.mul (g (a.next n)) := by
  subst ha hm
  simp only [stepAlong,htest]
  by_cases hn : n<k
  · cases reverse <;> simp [hn,Value.mask,Value.not,Value.add]
  · rw [hi n (by omega), Option.some_bind]
    cases he : (e n).eval Value.add Value.mul (g (a.next n)) <;>
      cases reverse <;> simp [hn,Value.mask,Value.not,Value.add,he]

theorem solve_exprAlong (p : Recursion.Program ℕ R R) (add mul : Option R → Option R → Option R)
    (ha : add = Value.add) (hm : mul = Value.mul) (a : Descent k) (c : R)
    (input : ℕ → Option ℕ) (hi : ∀ n, k ≤ n → input n = some (a.next n))
    (test : ℕ → Option Bool) (htest : ∀ n, test n = some (decide (n < k)))
    (reverse : Bool) (seed : ℕ → R) (e : ℕ → AffineRecurrence.Expr R)
    (hc : ∀ n, (e n).coefficient=c)
    (hp : ∀ g n, p.eval g n = stepAlong add mul input test reverse seed e g n) :
    FixedPoint.value p.functional = fun n => some (formulaAlong a c seed (fun j => (e j).offset) n) := by
  funext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [← p.unfold,hp,stepAlong_eq add mul ha hm a input hi test htest]
    by_cases hn : n<k
    · simp [hn, formulaAlong, a.stop n hn, a.start]
    · have hkn : k≤n := Nat.le_of_not_gt hn
      rw [if_neg hn,ih (a.next n) (a.smaller n hkn),AffineRecurrence.Expr.eval_some,hc,
        formulaAlong_step a c seed _ n hkn]

theorem offsetRing_eq (add mul : Option R → Option R → Option R) (ha : add = Value.add) (hm : mul = Value.mul)
    (e : AffineRecurrence.Expr R) : e.eval add mul (some 0)=some e.offset := by
  subst ha hm; rw [AffineRecurrence.Expr.eval_some]; simp

theorem offsetRing_at (add mul : Option R → Option R → Option R) (ha : add = Value.add) (hm : mul = Value.mul)
    (z : Option R) (hz : z = some 0) (e : AffineRecurrence.Expr R) : e.eval add mul z = some e.offset := by
  subst hz; exact offsetRing_eq add mul ha hm e

noncomputable def resultAlong (add mul : Option R → Option R → Option R)
    (pow : Option R → Option ℕ → Option R) (level : ℕ → Option ℕ → Option ℕ)
    (count : ℕ → Option ℕ) (c : Option R) (seed toll : Option ℕ → Option R) (n : ℕ) :=
  let l := count n
  add (mul (pow c l) ((level n l).bind (fun x => seed (some x))))
    (Summation.rangeValue (some (fun j => mul (pow c (some j))
      ((level n (some j)).bind (fun x => toll (some x))))) l)

theorem solve_sumAlong (p : Recursion.Program ℕ R R) (add mul : Option R → Option R → Option R)
    (ha : add = Value.add) (hm : mul = Value.mul)
    (pow : Option R → Option ℕ → Option R) (hpow : ∀ x j, pow (some x) (some j) = some (x^j))
    (a : Descent k) (c : R)
    (input : ℕ → Option ℕ) (hi : ∀ n, k ≤ n → input n = some (a.next n))
    (level : ℕ → Option ℕ → Option ℕ) (hl : ∀ n j, j ≤ a.height n → level n (some j) = some (a.arg n j))
    (count : ℕ → Option ℕ) (hcount : ∀ n, count n = some (a.height n))
    (test : ℕ → Option Bool) (htest : ∀ n, test n = some (decide (n < k)))
    (reverse : Bool) (seed : ℕ → R) (e : ℕ → AffineRecurrence.Expr R)
    (hc : ∀ n, (e n).coefficient=c)
    (hp : ∀ g n, p.eval g n = stepAlong add mul input test reverse seed e g n)
    (co : Option R) (hco : co=some c) (s t : Option ℕ → Option R)
    (hs : ∀ n, s (some n)=some (seed n)) (ht : ∀ n, t (some n)=some ((e n).offset)) :
    FixedPoint.value p.functional = fun n => resultAlong add mul pow level count co s t n := by
  rw [hco,solve_exprAlong p add mul ha hm a c input hi test htest reverse seed e hc hp]
  funext n
  have htoll : Summation.finite (Finset.range (a.height n))
      (fun j => mul (pow (some c) (some j))
        ((level n (some j)).bind (fun x => t (some x)))) =
      Summation.finite (Finset.range (a.height n))
        (fun j => some (c^j * (e (a.arg n j)).offset)) := by
    apply Summation.finite_congr_monoid
    intro j hj
    rw [hl n j (Finset.mem_range.mp hj).le, Option.some_bind, ht, hpow, hm]
    rfl
  simp only [resultAlong,hcount,Summation.rangeValue,Option.some_bind]
  rw [htoll, hl n _ le_rfl, Option.some_bind, hs, hpow]
  simp [ha,hm,Summation.finite,formulaAlong,Value.add,Value.mul]

theorem solve_sumStride (p : Recursion.Program ℕ R R) (add mul : Option R → Option R → Option R)
    (ha : add = Value.add) (hm : mul = Value.mul)
    (pow : Option R → Option ℕ → Option R) (hpow : ∀ x j, pow (some x) (some j) = some (x^j))
    (d k : ℕ) (c : R) (hd : 0 < d) (hk : d ≤ k)
    (test : ℕ → Option Bool) (htest : ∀ n, test n = some (decide (n < k)))
    (reverse : Bool) (seed : ℕ → R) (e : ℕ → AffineRecurrence.Expr R)
    (hc : ∀ n, (e n).coefficient=c)
    (hp : ∀ g n, p.eval g n = stepAlong add mul (fun n => Functions.subN.apply (some n) (some d))
      test reverse seed e g n)
    (co : Option R) (hco : co=some c) (s t : Option ℕ → Option R)
    (hs : ∀ n, s (some n)=some (seed n)) (ht : ∀ n, t (some n)=some ((e n).offset)) :
    FixedPoint.value p.functional = fun n =>
      resultAlong add mul pow (strideAt d) (strideLevels d k) co s t n := by
  refine solve_sumAlong p add mul ha hm pow hpow (stridePlan d k hd hk) c _ ?_
    (strideAt d) ?_ (strideLevels d k) (fun n => strideLevels_eq d k n hd)
    test htest reverse seed e hc hp co hco s t hs ht
  · intro n hn
    simp [Function2.apply,Functions.subN,hk.trans hn,stridePlan]
  · intro n j hj
    have h := (Nat.mul_le_mul_left d hj).trans (Countdown.bound d k n hd hk)
    simp [strideAt,Function2.apply,Functions.subN,Functions.mulN,Functions.leN,Value.mask,h,stridePlan]

#qsym_check_axioms solve_sumStride

noncomputable abbrev stepAt (add mul : Option R → Option R → Option R) (b : ℕ) :=
  stepAlong add mul (fun n => Functions.divN.apply (some n) (some b))

noncomputable abbrev resultAt (add mul : Option R → Option R → Option R)
    (pow : Option R → Option ℕ → Option R) (b : ℕ) :=
  resultAlong add mul pow (fun n j => Functions.divN.apply (some n) (Functions.powNN.apply (some b) j))

theorem solve_sumRingShift (p : Recursion.Program ℕ R R) (add mul : Option R → Option R → Option R)
    (ha : add = Value.add) (hm : mul = Value.mul)
    (pow : Option R → Option ℕ → Option R) (hpow : ∀ x j, pow (some x) (some j) = some (x^j))
    (b k r : ℕ) (c : R) (hb : 1<b) (hr : r < (b-1)*k)
    (test : ℕ → Option Bool) (htest : ∀ n, test n = some (decide (n < k)))
    (reverse : Bool) (seed : ℕ → R) (e : ℕ → AffineRecurrence.Expr R)
    (hc : ∀ n, (e n).coefficient=c)
    (hp : ∀ g n, p.eval g n = stepAlong add mul
      (fun n => Functions.divN.apply (Functions.addN.apply (some n) (some r)) (some b))
      test reverse seed e g n)
    (co : Option R) (hco : co=some c) (s t : Option ℕ → Option R)
    (hs : ∀ n, s (some n)=some (seed n)) (ht : ∀ n, t (some n)=some ((e n).offset)) :
    FixedPoint.value p.functional = fun n =>
      resultAlong add mul pow (shiftedAt b r) (shiftedLevels b k r) co s t n := by
  refine solve_sumAlong p add mul ha hm pow hpow (shiftPlan b k r hb hr) c _ ?_
    (shiftedAt b r) (fun n j _ => shiftedAt_eq b r n j hb)
    (shiftedLevels b k r) (shiftedLevels_eq b k r hb hr)
    test htest reverse seed e hc hp co hco s t hs ht
  intro n _
  have hx : Functions.addN.apply (some n) (some r) = some (n+r) := by
    simp [Function2.apply,Functions.addN]
  rw [hx]; exact div_some _ _ (by omega)

#qsym_check_axioms solve_sumRingShift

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
  refine solve_sumAlong p add mul ha hm pow hpow (floorPlan b k hb hk) c _
    (fun n _ => div_some n b (by omega)) _ ?_ count hcount
    test htest reverse seed e hc hp co hco s t hs ht
  intro n j _
  have hpow : Functions.powNN.apply (some b) (some j) = some (b^j) := by
    simp [Functions.powNN,Function2.apply]
  rw [hpow]; exact div_some _ _ (pow_ne_zero _ (by omega))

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
