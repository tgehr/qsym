import QSym.StrideToll

/-!
Reverse a constant-coefficient countdown in its own field. The indices
always live in ℕ, even for a signed or fractional recurrence multiplier.
There is no rounding step, unlike a discounted sum promoted from ℕ.
-/

namespace QSym.DivideConquer

theorem invQ_some (x : ℚ) (h : x ≠ 0) :
    Functions.invQ.apply (some x) = some x⁻¹ := by
  simp [Function1.apply, Functions.invQ, h]

variable {K : Type} [Field K]

noncomputable def resultStrideField (add mul : Option K → Option K → Option K)
    (pow : Option K → Option ℕ → Option K) (inv : Option K → Option K)
    (d k : ℕ) (c : Option K) (s t : Option ℕ → Option K) (n : ℕ) :=
  let l := strideLevels d k n
  let last := strideAt d n l
  let scale := pow c l
  let cost := last.bind fun u =>
    Summation.rangeValue (some (fun j =>
      let i := Functions.addN.apply (some j) (some 1)
      let v := Functions.addN.apply (some u) (Functions.mulN.apply (some d) i)
      mul (pow (inv c) i) (v.bind fun x => t (some x)))) l
  add (mul scale (last.bind fun x => s (some x))) (mul scale cost)

theorem solve_sumStrideField (p : Recursion.Program ℕ K K)
    (add mul : Option K → Option K → Option K) (ha : add = Value.add) (hm : mul = Value.mul)
    (pow : Option K → Option ℕ → Option K)
    (hpow : ∀ x j, pow (some x) (some j) = some (x^j))
    (inv : Option K → Option K) (hinv : ∀ x, x ≠ 0 → inv (some x) = some x⁻¹)
    (d k : ℕ) (c : K) (hd : 0 < d) (hk : d ≤ k) (hne : c ≠ 0)
    (test : ℕ → Option Bool) (htest : ∀ n, test n = some (decide (n < k)))
    (reverse : Bool) (seed : ℕ → K) (e : ℕ → AffineRecurrence.Expr K)
    (hc : ∀ n, (e n).coefficient=c)
    (hp : ∀ g n, p.eval g n = stepAlong add mul
      (fun n => Functions.subN.apply (some n) (some d)) test reverse seed e g n)
    (s t : Option ℕ → Option K)
    (hs : ∀ n, s (some n)=some (seed n)) (ht : ∀ n, t (some n)=some ((e n).offset))
    (co : Option K) (hco : co = some c) :
    FixedPoint.value p.functional = fun n => resultStrideField add mul pow inv d k co s t n := by
  subst co
  have hi : ∀ n, k ≤ n → Functions.subN.apply (some n) (some d) =
      some ((stridePlan d k hd hk).next n) := by
    intro n hn
    simp [Function2.apply,Functions.subN,hk.trans hn,stridePlan]
  rw [solve_exprAlong p add mul ha hm (stridePlan d k hd hk) c _ hi test htest reverse seed e hc hp]
  funext n
  have h := Countdown.bound d k n hd hk
  have hlast : strideAt d n (some (Countdown.height d k n)) =
      some (n-d*Countdown.height d k n) := by
    simp [strideAt,Function2.apply,Functions.subN,Functions.mulN,Functions.leN,Value.mask,h]
  simp only [resultStrideField,strideLevels_eq d k n hd,hlast,Option.some_bind,hs,
    formulaAlong,stridePlan,Summation.rangeValue,ha,hm,hpow,hinv _ hne,
    AffineRecurrence.addN,AffineRecurrence.mulN,Value.add,Value.mul,ht]
  rw [reverse_stride_discount (fun j => (e j).offset) hne _ _ _ h]
  simp [Summation.finite]

#qsym_check_axioms solve_sumStrideField

end QSym.DivideConquer
