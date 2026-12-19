import QSym.DivideConquer

namespace QSym.DivideConquer
open scoped BigOperators

/-- Sum the arguments of all nonterminal calls. The last term is one
stride above the seed argument. Doubling first makes division exact even
when the stride and the number of calls are both odd. -/
theorem sum_stride (d n l : ℕ) (h : d*l ≤ n) :
    (∑ j ∈ Finset.range l, (n-d*j)) = l * (n + (n-d*l) + d) / 2 := by
  have twice : 2 * (∑ j ∈ Finset.range l, (n-d*j)) = l * (n + (n-d*l) + d) := by
    induction l with
    | zero => simp
    | succ l ih =>
      have hprev : d*l ≤ n := by rw [Nat.mul_succ] at h; omega
      have advance : n-d*l = n-d*(l+1)+d := by rw [Nat.mul_succ] at h ⊢; omega
      rw [Finset.sum_range_succ, Nat.mul_add 2, ih hprev, advance]
      generalize hz : n-d*(l+1) = z
      rw [show n = z+d*(l+1) by omega]
      ring
  rw [← twice, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]

noncomputable def resultStrideAffine (d k : ℕ) (s : Option ℕ → Option ℕ)
    (a b : Option ℕ) (n : ℕ) :=
  let l := strideLevels d k n
  let last := strideAt d n l
  let endpoints := Functions.addN.apply (Functions.addN.apply (some n) last) (some d)
  let total := Functions.divN.apply (Functions.mulN.apply l endpoints) (some 2)
  Functions.addN.apply
    (Functions.addN.apply (last.bind (fun x => s (some x))) (Functions.mulN.apply a total))
    (Functions.mulN.apply b l)

theorem resultStrideAffine_eq (d k : ℕ) (hd : 0 < d) (hk : d ≤ k)
    (seed : ℕ → ℕ) (s : Option ℕ → Option ℕ) (hs : ∀ n, s (some n)=some (seed n))
    (a b n : ℕ) :
    resultStrideAffine d k s (some a) (some b) n =
      some (formulaAlong (stridePlan d k hd hk) 1 seed (fun x => a*x+b) n) := by
  have h := Countdown.bound d k n hd hk
  have hlast : strideAt d n (some (Countdown.height d k n)) =
      some (n-d*Countdown.height d k n) := by
    simp [strideAt,Function2.apply,Functions.subN,Functions.mulN,Functions.leN,Value.mask,h]
  simp only [resultStrideAffine,strideLevels_eq d k n hd,hlast,Option.some_bind,hs,
    formulaAlong,stridePlan,one_pow,one_mul,Finset.sum_add_distrib,← Finset.mul_sum,
    Finset.sum_const,Finset.card_range,smul_eq_mul]
  rw [sum_stride d n _ h, Nat.mul_comm (Countdown.height d k n) b, ← Nat.add_assoc]
  simp only [AffineRecurrence.addN,AffineRecurrence.mulN,Value.add,Value.mul,
    div_some _ 2 (by decide)]

/-- Two moments of the geometric sequence. The second weights each
term by the number of steps still to run, including the current step.
The identities give exact quotients in ℕ, including at length zero. -/
def weights (c l : ℕ) : ℕ := ∑ j ∈ Finset.range l, c^j

def remaining (c l : ℕ) : ℕ := ∑ j ∈ Finset.range l, c^j * (l-j)

theorem weighted_powers (c l : ℕ) (hc : 1 < c) :
    c^l = (c-1) * weights c l + 1 ∧
    c * weights c l = (c-1) * remaining c l + l := by
  induction l with
  | zero => simp [weights,remaining]
  | succ l ih =>
    have W : weights c (l+1) = c * weights c l + 1 := by
      simp only [weights,Finset.sum_range_succ',pow_succ',pow_zero,Finset.mul_sum]
    have R : remaining c (l+1) = c * remaining c l + (l+1) := by
      simp only [remaining,Finset.sum_range_succ',pow_succ',pow_zero,
        Nat.add_sub_add_right,Nat.sub_zero,one_mul,mul_assoc,Finset.mul_sum]
    rw [pow_succ',W,R]
    constructor
    · rw [ih.1]
      generalize hu : c-1 = u
      rw [show c = u+1 by omega]
      ring
    · rw [ih.2]
      generalize hu : c-1 = u
      rw [show c = u+1 by omega]
      ring

theorem weighted_stride (a b c d n l : ℕ) (h : d*l ≤ n) :
    (∑ j ∈ Finset.range l, c^j * (a*(n-d*j)+b)) =
      (a*(n-d*l)+b)*weights c l + a*d*remaining c l := by
  unfold weights remaining
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro j hj
  have le := Nat.mul_le_mul_left d (Finset.mem_range.mp hj).le
  have arg : n-d*j = n-d*l+d*(l-j) := by rw [Nat.mul_sub]; omega
  rw [arg]
  ring

noncomputable def resultStrideWeighted (d k : ℕ) (c : Option ℕ) (s : Option ℕ → Option ℕ)
    (a b : Option ℕ) (n : ℕ) :=
  let l := strideLevels d k n
  let last := strideAt d n l
  let factor := Functions.powNN.apply c l
  let gap := Functions.subN.apply c (some 1)
  let g := Functions.divN.apply (Functions.subN.apply factor (some 1)) gap
  let r := Functions.divN.apply (Summation.intervalLength (Functions.castNZ.apply l)
    (Functions.castNZ.apply (Functions.mulN.apply c g))) gap
  let base := Functions.mulN.apply factor (last.bind (fun x => s (some x)))
  let fixed := Functions.mulN.apply (Functions.addN.apply (Functions.mulN.apply a last) b) g
  let slope := Functions.mulN.apply (Functions.mulN.apply a (some d)) r
  Functions.addN.apply base (Functions.addN.apply fixed slope)

private theorem sub_eq (x y : ℕ) :
    Functions.subN.apply (some (x+y)) (some y) = some x := by
  simp [Function2.apply,Functions.subN]

theorem resultStrideWeighted_eq (d k c : ℕ) (hd : 0 < d) (hk : d ≤ k) (hc : 1 < c)
    (seed : ℕ → ℕ) (s : Option ℕ → Option ℕ) (hs : ∀ n, s (some n)=some (seed n))
    (a b n : ℕ) :
    resultStrideWeighted d k (some c) s (some a) (some b) n =
      some (formulaAlong (stridePlan d k hd hk) c seed (fun x => a*x+b) n) := by
  have h := Countdown.bound d k n hd hk
  have hlast : strideAt d n (some (Countdown.height d k n)) =
      some (n-d*Countdown.height d k n) := by
    simp [strideAt,Function2.apply,Functions.subN,Functions.mulN,Functions.leN,Value.mask,h]
  have gap : Functions.subN.apply (some c) (some 1) = some (c-1) := by
    simp [Function2.apply,Functions.subN,hc.le]
  have pos : 0 < c-1 := by omega
  have div (x : ℕ) : Functions.divN.apply (some ((c-1)*x)) (some (c-1)) = some x :=
    by rw [div_some _ _ pos.ne', Nat.mul_div_cancel_left _ pos]
  obtain ⟨hp,hr⟩ := weighted_powers c (Countdown.height d k n) hc
  simp only [resultStrideWeighted,strideLevels_eq d k n hd,hlast,Option.some_bind,hs,
    formulaAlong,stridePlan,weighted_stride _ _ _ _ _ _ h,gap,powNN_some,
    AffineRecurrence.addN,AffineRecurrence.mulN,Value.add,Value.mul]
  have len (x y : ℕ) : Summation.intervalLength (Functions.castNZ.apply (some y))
      (Functions.castNZ.apply (some (x+y))) = some x := by
    have cast (j : ℕ) : Functions.castNZ.apply (some j) = some (j : ℤ) := by
      simp [Function1.apply,Functions.castNZ]
    simp [cast,Summation.intervalLength_some]
  simp only [hp,sub_eq,div,hr,len]

private theorem solve_stride_offset (p : Recursion.Program ℕ ℕ ℕ)
    (d k c : ℕ) (hd : 0 < d) (hk : d ≤ k)
    (test : ℕ → Option Bool) (htest : ∀ n, test n = some (decide (n < k)))
    (reverse : Bool) (seed : ℕ → ℕ) (e : ℕ → AffineRecurrence.Expr ℕ)
    (hc : ∀ n, (e n).coefficient=c)
    (hp : ∀ g n, p.eval g n = stepAlong Functions.addN.apply Functions.mulN.apply
      (fun n => Functions.subN.apply (some n) (some d)) test reverse seed e g n)
    (t : Option ℕ → Option ℕ)
    (ht : ∀ n, t (some n)=some ((e n).offset)) (q : AffineRecurrence.Expr ℕ)
    (hq : ∀ n, t (some n)=q.eval Functions.addN.apply Functions.mulN.apply (some n)) :
    FixedPoint.value p.functional = fun n => some (formulaAlong (stridePlan d k hd hk)
      c seed (fun x => q.coefficient*x+q.offset) n) := by
  have offset : (fun n => (e n).offset) = fun n => q.coefficient*n+q.offset := by
    funext n
    have eq := hq n
    rw [ht,AffineRecurrence.addN,AffineRecurrence.mulN,AffineRecurrence.Expr.eval_some] at eq
    exact Option.some.inj eq
  have hi : ∀ n, k ≤ n → Functions.subN.apply (some n) (some d) =
      some ((stridePlan d k hd hk).next n) := by
    intro n hn
    simp [Function2.apply,Functions.subN,hk.trans hn,stridePlan]
  rw [solve_exprAlong p Functions.addN.apply Functions.mulN.apply
    AffineRecurrence.addN AffineRecurrence.mulN (stridePlan d k hd hk) c
    _ hi test htest reverse seed e hc hp,offset]

theorem solve_sumStrideAffine (p : Recursion.Program ℕ ℕ ℕ)
    (d k : ℕ) (hd : 0 < d) (hk : d ≤ k)
    (test : ℕ → Option Bool) (htest : ∀ n, test n = some (decide (n < k)))
    (reverse : Bool) (seed : ℕ → ℕ) (e : ℕ → AffineRecurrence.Expr ℕ)
    (hc : ∀ n, (e n).coefficient=1)
    (hp : ∀ g n, p.eval g n = stepAlong Functions.addN.apply Functions.mulN.apply
      (fun n => Functions.subN.apply (some n) (some d)) test reverse seed e g n)
    (s t : Option ℕ → Option ℕ) (hs : ∀ n, s (some n)=some (seed n))
    (ht : ∀ n, t (some n)=some ((e n).offset)) (q : AffineRecurrence.Expr ℕ)
    (hq : ∀ n, t (some n)=q.eval Functions.addN.apply Functions.mulN.apply (some n))
    (a b : Option ℕ) (ha : a=some q.coefficient) (hb : b=some q.offset) :
    FixedPoint.value p.functional = fun n => resultStrideAffine d k s a b n := by
  rw [solve_stride_offset p d k 1 hd hk test htest reverse seed e hc hp t ht q hq,ha,hb]
  funext n
  exact (resultStrideAffine_eq d k hd hk seed s hs _ _ n).symm

theorem solve_sumStrideWeighted (p : Recursion.Program ℕ ℕ ℕ)
    (d k c : ℕ) (hd : 0 < d) (hk : d ≤ k) (hgt : 1 < c)
    (test : ℕ → Option Bool) (htest : ∀ n, test n = some (decide (n < k)))
    (reverse : Bool) (seed : ℕ → ℕ) (e : ℕ → AffineRecurrence.Expr ℕ)
    (hc : ∀ n, (e n).coefficient=c)
    (hp : ∀ g n, p.eval g n = stepAlong Functions.addN.apply Functions.mulN.apply
      (fun n => Functions.subN.apply (some n) (some d)) test reverse seed e g n)
    (s t : Option ℕ → Option ℕ) (hs : ∀ n, s (some n)=some (seed n))
    (ht : ∀ n, t (some n)=some ((e n).offset)) (q : AffineRecurrence.Expr ℕ)
    (hq : ∀ n, t (some n)=q.eval Functions.addN.apply Functions.mulN.apply (some n))
    (a b : Option ℕ) (ha : a=some q.coefficient) (hb : b=some q.offset)
    (co : Option ℕ) (hco : co = some c) :
    FixedPoint.value p.functional = fun n => resultStrideWeighted d k co s a b n := by
  rw [solve_stride_offset p d k c hd hk test htest reverse seed e hc hp t ht q hq,ha,hb,hco]
  funext n
  exact (resultStrideWeighted_eq d k c hd hk hgt seed s hs _ _ n).symm

#qsym_check_axioms solve_sumStrideWeighted
#qsym_check_axioms solve_sumStrideAffine

section
variable {R : Type} [CommSemiring R]

/-- Traverse the nonterminal arguments from the bottom up. Unlike
`n-d*j`, every argument on the right is total even outside the range of
summation. This exposes ordinary polynomial and exponential sequences. -/
theorem reverse_stride (f : ℕ → R) (d n l : ℕ) (h : d*l ≤ n) :
    (∑ j ∈ Finset.range l, f (n-d*j)) =
      ∑ j ∈ Finset.range l, f (n-d*l+d*(j+1)) := by
  rw [← Finset.sum_range_reflect (fun j => f (n-d*j)) l]
  refine Finset.sum_congr rfl ?_
  intro j hj
  have le : d*(j+1) ≤ d*l := Nat.mul_le_mul_left d (Finset.mem_range.mp hj)
  rw [Nat.sub_sub, Nat.add_comm 1, Nat.mul_sub]
  congr 1
  omega

noncomputable def resultStrideReverse (add : Option R → Option R → Option R)
    (d k : ℕ) (s t : Option ℕ → Option R) (n : ℕ) :=
  let l := strideLevels d k n
  let last := strideAt d n l
  add (last.bind (fun x => s (some x))) (last.bind fun u =>
    Summation.rangeValue (some (fun j =>
      (Functions.addN.apply (some u) (Functions.mulN.apply (some d) (Functions.addN.apply (some j)
        (some 1)))).bind (fun x => t (some x)))) l)

theorem solve_sumStrideReverse (p : Recursion.Program ℕ R R) (add mul : Option R → Option R → Option R)
    (ha : add = Value.add) (hm : mul = Value.mul)
    (d k : ℕ) (hd : 0 < d) (hk : d ≤ k)
    (test : ℕ → Option Bool) (htest : ∀ n, test n = some (decide (n < k)))
    (reverse : Bool) (seed : ℕ → R) (e : ℕ → AffineRecurrence.Expr R)
    (hc : ∀ n, (e n).coefficient=1)
    (hp : ∀ g n, p.eval g n = stepAlong add mul (fun n => Functions.subN.apply (some n) (some d))
      test reverse seed e g n)
    (s t : Option ℕ → Option R)
    (hs : ∀ n, s (some n)=some (seed n)) (ht : ∀ n, t (some n)=some ((e n).offset)) :
    FixedPoint.value p.functional = fun n => resultStrideReverse add d k s t n := by
  have hi : ∀ n, k ≤ n → Functions.subN.apply (some n) (some d) =
      some ((stridePlan d k hd hk).next n) := by
    intro n hn
    simp [Function2.apply,Functions.subN,hk.trans hn,stridePlan]
  rw [solve_exprAlong p add mul ha hm (stridePlan d k hd hk) 1 _ hi test htest reverse seed e hc hp]
  funext n
  have h := Countdown.bound d k n hd hk
  have hlast : strideAt d n (some (Countdown.height d k n)) =
      some (n-d*Countdown.height d k n) := by
    simp [strideAt,Function2.apply,Functions.subN,Functions.mulN,Functions.leN,Value.mask,h]
  simp only [resultStrideReverse,strideLevels_eq d k n hd,hlast,Option.some_bind,hs,
    formulaAlong,stridePlan,one_pow,one_mul,ha,Summation.rangeValue,
    AffineRecurrence.addN,AffineRecurrence.mulN,Value.add,Value.mul,ht]
  rw [reverse_stride (fun j => (e j).offset) _ _ _ h]
  simp [Summation.finite]

#qsym_check_axioms solve_sumStrideReverse
end

/-- Reverse the finite sum after dividing out its total geometric factor.
The argument and the exponent now increase together, so this also works
for a forcing term with the same growth rate as the recurrence. -/
theorem reverse_stride_discount {K : Type} [Field K] (f : ℕ → K) {c : K} (hc : c ≠ 0)
    (d n l : ℕ) (h : d*l ≤ n) :
    (∑ j ∈ Finset.range l, c^j * f (n-d*j)) =
      c^l * ∑ j ∈ Finset.range l, c⁻¹^(j+1) * f (n-d*l+d*(j+1)) := by
  rw [← Finset.sum_range_reflect (fun j => c^j * f (n-d*j)) l, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro j hj
  have hj' : j+1 ≤ l := Finset.mem_range.mp hj
  have le : d*(j+1) ≤ d*l := Nat.mul_le_mul_left d hj'
  rw [Nat.sub_sub, Nat.add_comm 1, Nat.mul_sub, ← mul_assoc, inv_pow,
    ← pow_sub₀ c hc hj']
  congr 2
  omega

private noncomputable def promote (x : Option ℕ) :=
  Functions.castQR.apply (Functions.castZQ.apply (Functions.castNZ.apply x))

noncomputable def resultStrideDiscounted (d k : ℕ) (c : Option ℕ)
    (s t : Option ℕ → Option ℕ) (n : ℕ) :=
  let l := strideLevels d k n
  let last := strideAt d n l
  let scale := Functions.powNN.apply c l
  let cost := last.bind fun u =>
    Summation.rangeValue (some (fun j =>
      let i := Functions.addN.apply (some j) (some 1)
      let v := Functions.addN.apply (some u) (Functions.mulN.apply (some d) i)
      Value.mul (Functions.powRN.apply (Value.inv (promote c)) i)
        (promote (v.bind fun x => t (some x))))) l
  Functions.addN.apply (Functions.mulN.apply scale (last.bind fun x => s (some x)))
    (Functions.floorN.apply (Value.mul (promote scale) cost))

theorem solve_sumStrideDiscounted (p : Recursion.Program ℕ ℕ ℕ)
    (d k c : ℕ) (hd : 0 < d) (hk : d ≤ k) (hgt : 0 < c)
    (test : ℕ → Option Bool) (htest : ∀ n, test n = some (decide (n < k)))
    (reverse : Bool) (seed : ℕ → ℕ) (e : ℕ → AffineRecurrence.Expr ℕ)
    (hc : ∀ n, (e n).coefficient=c)
    (hp : ∀ g n, p.eval g n = stepAlong Functions.addN.apply Functions.mulN.apply
      (fun n => Functions.subN.apply (some n) (some d)) test reverse seed e g n)
    (s t : Option ℕ → Option ℕ)
    (hs : ∀ n, s (some n)=some (seed n)) (ht : ∀ n, t (some n)=some ((e n).offset))
    (co : Option ℕ) (hco : co = some c) :
    FixedPoint.value p.functional = fun n => resultStrideDiscounted d k co s t n := by
  subst co
  have hi : ∀ n, k ≤ n → Functions.subN.apply (some n) (some d) =
      some ((stridePlan d k hd hk).next n) := by
    intro n hn
    simp [Function2.apply,Functions.subN,hk.trans hn,stridePlan]
  rw [solve_exprAlong p _ _ AffineRecurrence.addN AffineRecurrence.mulN
    (stridePlan d k hd hk) c _ hi test htest reverse seed e hc hp]
  funext n
  have h := Countdown.bound d k n hd hk
  have hlast : strideAt d n (some (Countdown.height d k n)) =
      some (n-d*Countdown.height d k n) := by
    simp [strideAt,Function2.apply,Functions.subN,Functions.mulN,Functions.leN,Value.mask,h]
  have pos : (c : ℝ) ≠ 0 := by positivity
  have hdsc := reverse_stride_discount (fun i => ((e i).offset : ℝ)) pos _ _ _ h
  simp only [resultStrideDiscounted,strideLevels_eq d k n hd,hlast,Option.some_bind,hs,
    formulaAlong,stridePlan,Summation.rangeValue,powNN_some,
    AffineRecurrence.addN,AffineRecurrence.mulN,Value.add,Value.mul,ht,
    promote,Summation.castNat,Option.map_some,AffineRecurrence.inv_some _ pos,powRN_some]
  simp [Summation.finite, Summation.floorNat, AffineRecurrence.inv_some _ pos, powRN_some]
  have hcast : (↑(∑ j ∈ Finset.range (Countdown.height d k n),
      c^j * (e (n-d*j)).offset) : ℝ) =
      ∑ j ∈ Finset.range (Countdown.height d k n), (c : ℝ)^j * ↑(e (n-d*j)).offset := by simp
  simpa only [Nat.floor_natCast,inv_pow] using congrArg Nat.floor (hcast.trans hdsc)
#qsym_check_axioms solve_sumStrideDiscounted
end QSym.DivideConquer
