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
    AffineRecurrence.addN AffineRecurrence.mulN (stridePlan d k hd hk) 1
    _ hi test htest reverse seed e hc hp,offset,ha,hb]
  funext n
  exact (resultStrideAffine_eq d k hd hk seed s hs _ _ n).symm

#qsym_check_axioms solve_sumStrideAffine
end QSym.DivideConquer
