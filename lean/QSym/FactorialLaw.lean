import QSym.GeometricLaw
import QSym.LinearObservation

/-! Normalization of exponential generating series of point masses.
The factor independent of the index cancels only after establishing a
strictly positive mass. An arbitrary test need not be summable. -/

noncomputable section
namespace QSym.Distribution
open Atomic

def factorialSeries (p q : ℝ) (x : ℕ → α) : Option (D α) :=
  seriesD fun i => (p * q^i / (i.factorial : ℝ)) •ᵐ δᵐ (x i)

private theorem expSeries_sum (q : ℝ) :
    HasSum (fun n : ℕ => q^n / (n.factorial : ℝ)) (Real.exp q) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp ℝ q

private theorem expSeries_first (q : ℝ) :
    HasSum (fun n : ℕ => q^n / (n.factorial : ℝ) * n) (q * Real.exp q) := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.sum_range_one, Nat.cast_zero, mul_zero, sub_zero]
  refine ((expSeries_sum q).mul_left q).congr_fun ?_
  intro i
  simp only [pow_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hi : (i : ℝ) + 1 ≠ 0 := by positivity
  field_simp
  ring

theorem factorial_normalize {d b : Option (D α)} (p q : ℝ) (x : ℕ → α)
    (hp : 0 < p) (_hq : 0 ≤ q) (src : d = factorialSeries p q x)
    (out : TotalEq (factorialSeries (Real.exp (-q)) q x) b) : Normalized d b := by
  subst d
  let z := p * Real.exp q
  have hz : 0 < z := mul_pos hp (Real.exp_pos _)
  refine ⟨z, hz, ?_, ?_⟩
  · rw [factorialSeries, seriesD, mass_sumNatValue]
    have h := (expSeries_sum q).mul_left p
    refine Summation.of_hasSum _ _ _ _ ?_ h.summable.norm h
    intro i
    change some (p * q^i / (i.factorial : ℝ) * 1) = _
    rw [mul_one, mul_div_assoc]
  · intro f
    refine Eq.trans ?_ (out f)
    change probe (scaleValue (some z⁻¹) _) _ = probe _ _
    rw [probe_scale, factorialSeries, factorialSeries, seriesD, seriesD,
      probe_nat_sum, probe_nat_sum, ← SummationLinearity.scale_nonzero _ (inv_ne_zero hz.ne')]
    congr 2
    funext i
    change some (z⁻¹ * (p * q^i / (i.factorial : ℝ) * f (x i))) =
      some (Real.exp (-q) * q^i / (i.factorial : ℝ) * f (x i))
    apply congrArg some
    rw [Real.exp_neg]
    dsimp [z]
    field_simp
    ring

theorem factorial_zero (x : ℕ → α) :
    TotalEq (factorialSeries (Real.exp (-0)) 0 x) (some (δᵐ (x 0))) := by
  intro f
  change probe _ _ = some (f (x 0))
  rw [factorialSeries, seriesD, probe_nat_sum]
  have h := hasSum_ite_eq (0 : ℕ) (f (x 0))
  refine Summation.of_hasSum _ _ _ _ ?_ h.summable.norm h
  intro i
  change some (Real.exp (-0) * (0:ℝ)^i / i.factorial * f (x i)) = _
  cases i <;> simp

theorem factorial_mean {d : Option (D ℕ)} (p q : ℝ) (x : ℕ → ℕ)
    (a s : ℕ) (v : ℝ) (hp : 0 < p) (hq : 0 ≤ q) (hx : ∀ i, x i = a + s*i)
    (hv : (a:ℝ) + s*q = v) (src : d = factorialSeries p q x) :
    ConditionalMean d (fun n => (n : ℝ)) v := by
  apply (factorial_normalize p q x hp hq src (fun _ => rfl)).mean
  change probe _ _ = _
  rw [factorialSeries, seriesD, probe_nat_sum]
  have h := (((expSeries_sum q).mul_left (a : ℝ)).add
    ((expSeries_first q).mul_left (s : ℝ))).mul_left (Real.exp (-q))
  rw [show Real.exp (-q) * ((a:ℝ) * Real.exp q + (s:ℝ) * (q * Real.exp q)) = v by
    rw [← hv, Real.exp_neg]; field_simp; ring] at h
  refine Summation.of_hasSum _ _ _ _ ?_ h.summable.norm h
  intro i
  change some (Real.exp (-q) * q^i / i.factorial * x i) = _
  rw [hx]
  simp only [Nat.cast_add, Nat.cast_mul]
  congr 1
  ring

theorem factorial_success {d : Option (D (D ℕ))} (p q : ℝ) (x : ℕ → ℕ)
    (src : d = factorialSeries p q (fun i => δᵐ (x i))) :
    bindValue d (some some) = factorialSeries p q x := by
  subst d
  unfold factorialSeries seriesD
  rw [bind_sumNatValue _ _ (fun _ => some some) (fun _ => rfl)]
  rfl

theorem factorial_marks (q : ℝ) (x : ℕ → ℕ) :
    TotalEq (factorialSeries (Real.exp (-q)) q (fun i => δᵐ (x i)))
      (withFailure (factorialSeries (Real.exp (-q)) q x) 0) := by
  intro f
  change probe _ _ = probe (withFailure _ _) _
  unfold withFailure factorialSeries seriesD
  rw [probe_add, bind_sumNatValue _ _ (fun _ => some fun n => some (.dirac (.dirac n))) (fun _ => rfl)]
  change _ = Value.add _ (some (0 * f .zero))
  rw [zero_mul, Value.add_zero_right]
  rfl

theorem factorial_zero_marks (x : ℕ → ℕ) :
    TotalEq (factorialSeries (Real.exp (-0)) 0 (fun i => δᵐ (x i)))
      (withFailure (some (δᵐ (x 0))) 0) := by
  intro f
  refine Eq.trans (factorial_zero (fun i => δᵐ (x i)) f) ?_
  change some (f (δᵐ (x 0))) = some (f (δᵐ (x 0)) + 0 * f .zero)
  rw [zero_mul, add_zero]

theorem factorial_domain (i : ℕ) : ∀ n : ℕ, (i : ℝ) + 1 ≠ -(n : ℝ) := by
  intro n
  linarith [Nat.cast_nonneg (α := ℝ) i, Nat.cast_nonneg (α := ℝ) n]

open QSym.Readable in
theorem factorial_nat_add {Γ} (ξ : Env) (ρ : Binding.Env Γ)
    (x y : Binding.Expr Γ (.scalar .natural)) :
    (x + y).eval ξ ρ = Functions.addN.apply (x.eval ξ ρ) (y.eval ξ ρ) := rfl

open QSym.Readable in
theorem factorial_nat_mul {Γ} (ξ : Env) (ρ : Binding.Env Γ)
    (x y : Binding.Expr Γ (.scalar .natural)) :
    (x * y).eval ξ ρ = Functions.mulN.apply (x.eval ξ ρ) (y.eval ξ ρ) := rfl

-- Compare the supplied expression at an arbitrary index. In particular,
-- Γ is used only after proving that its argument is in the positive domain.
macro "qsym_factorial_rows" : tactic => `(tactic| (
  simp only [factorialSeries, seriesD, Binding.Expr.evalDirect_eq, Readable.sumNatD,
    Readable.lam, Readable.useVar, Readable.δ, Readable.scaleD, Readable.scaleRatD,
    Readable.unary, Readable.binary, Readable.scalar, Readable.natR, Readable.intR,
    Readable.fracR, Readable.ratR, Readable.real, Readable.nat, Readable.invR,
    Readable.castNR, Readable.castQR, Readable.castZQ, Readable.castNZ,
    evalProbeMul, factorial_nat_add, factorial_nat_mul, Binding.Expr.eval, Binding.Env.cons, Expr.eval]
  apply congrArg sumNatValue
  apply congrArg Option.some
  funext i
  simp only [Functions.castQR, Functions.castZQ, Functions.castNZ,
    Functions.addN, Functions.mulN, Functions.powRN, Functions.expR, Function2.apply, if_true,
    Option.some_bind, Option.bind_some, Value.mul, diracValue, scaleValue,
    Option.map, Bind.bind, Pure.pure]
  norm_num [Function1.apply, Functions.gammaR, Value.inv, Nat.add_comm 1,
    factorial_domain i, Real.Gamma_nat_eq_factorial, Nat.factorial_ne_zero,
    Value.mul, div_eq_mul_inv]
  all_goals first | ring1 | congr 1 <;> first | ring1 | congr 1 <;> ring
))

macro "qsym_factorial " p:term:arg q:term:arg x:term:arg : tactic => `(tactic| (
  first
  | refine factorial_normalize $p $q $x (by positivity) (by norm_num)
      (by qsym_factorial_rows) (by first | exact fun _ => rfl | exact factorial_zero $x)
  | refine factorial_normalize $p $q (fun i => Presentation.dirac ($x i)) (by positivity) (by norm_num)
      (by qsym_factorial_rows) (by first | exact factorial_marks _ $x | exact factorial_zero_marks $x)
))

macro "qsym_factorial_mean " p:term:arg q:term:arg x:term:arg a:term:arg s:term:arg : tactic => `(tactic| (
  refine factorial_mean $p $q $x $a $s _ (by positivity) (by norm_num)
    (by intro i; norm_num) (by norm_num) ?_
  first | qsym_factorial_rows | apply factorial_success <;> qsym_factorial_rows
))

end QSym.Distribution
