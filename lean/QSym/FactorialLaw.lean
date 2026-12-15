import QSym.GeometricLaw
import QSym.LinearObservation

/-! Normalization of geometric and exponential series of point masses.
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

/-- Pascal weights with shape k+1. As for geometric rows, p need not
    already be a normalizing constant. -/
def pascalSeries (k : ℕ) (p q : ℝ) (x : ℕ → α) : Option (D α) :=
  seriesD fun i => (p * ((i+k).choose k : ℝ) * q^i) •ᵐ δᵐ (x i)

private theorem pascal_sum (k : ℕ) (q : ℝ) (hq : 0 ≤ q) (hc : q < 1) :
    HasSum (fun i : ℕ => ((i+k).choose k : ℝ) * q^i) (1 / (1-q)^(k+1)) :=
  hasSum_choose_mul_geometric_of_norm_lt_one k (by rwa [Real.norm_eq_abs, abs_of_nonneg hq])

private theorem pascal_first (k : ℕ) (q : ℝ) (hq : 0 ≤ q) (hc : q < 1) :
    HasSum (fun i : ℕ => ((i+k).choose k : ℝ) * q^i * i)
      (((k:ℝ)+1)*q * (1 / (1-q)^(k+2))) := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.sum_range_one, Nat.cast_zero, mul_zero, sub_zero]
  refine ((pascal_sum (k+1) q hq hc).mul_left (((k:ℝ)+1)*q)).congr_fun ?_
  intro i
  have he := Nat.choose_succ_right_eq ((i+1)+k) k
  rw [Nat.add_sub_cancel] at he
  have h : (((i+1+k).choose (k+1)) : ℝ) * ((k:ℝ)+1) =
      (((i+1+k).choose k) : ℝ) * ((i:ℝ)+1) := by exact_mod_cast he
  rw [show i + (k+1) = i+1+k by omega, pow_succ, Nat.cast_add, Nat.cast_one]
  linear_combination -(q^i * q) * h

theorem pascal_normalize {d b : Option (D α)} (k : ℕ) (p q : ℝ) (x : ℕ → α)
    (hp : 0 < p) (hq : 0 ≤ q) (hc : q < 1)
    (src : d = pascalSeries k p q x)
    (out : TotalEq (pascalSeries k ((1-q)^(k+1)) q x) b) : Normalized d b := by
  subst d
  have ht := sub_pos.mpr hc
  let z := p * (1 / (1-q)^(k+1))
  have hz : 0 < z := by unfold z; positivity
  refine ⟨z, hz, ?_, ?_⟩
  · rw [pascalSeries, seriesD, mass_sumNatValue]
    have h := (pascal_sum k q hq hc).mul_left p
    refine Summation.of_hasSum _ _ _ _ ?_ h.summable.norm h
    intro i
    change some (p * ((i+k).choose k : ℝ) * q^i * 1) = _
    rw [mul_one, mul_assoc]
  · intro f
    refine Eq.trans ?_ (out f)
    change probe (scaleValue (some z⁻¹) _) _ = probe _ _
    rw [probe_scale, pascalSeries, pascalSeries, seriesD, seriesD,
      probe_nat_sum, probe_nat_sum, ← SummationLinearity.scale_nonzero _ (inv_ne_zero hz.ne')]
    congr 2
    funext i
    change some (z⁻¹ * (p * ((i+k).choose k : ℝ) * q^i * f (x i))) =
      some ((1-q)^(k+1) * ((i+k).choose k : ℝ) * q^i * f (x i))
    apply congrArg some
    dsimp [z]
    field_simp
    ring

theorem pascal_mean {d : Option (D ℕ)} (k : ℕ) (p q : ℝ) (x : ℕ → ℕ)
    (a s : ℕ) (v : ℝ) (hp : 0 < p) (hq : 0 ≤ q) (hc : q < 1)
    (hx : ∀ i, x i = a + s*i) (hv : (a:ℝ) + s*((k:ℝ)+1)*q/(1-q) = v)
    (src : d = pascalSeries k p q x) : ConditionalMean d (fun n => (n : ℝ)) v := by
  apply (pascal_normalize k p q x hp hq hc src (fun _ => rfl)).mean
  change probe _ _ = _
  rw [pascalSeries, seriesD, probe_nat_sum]
  have h := (((pascal_sum k q hq hc).mul_left (a : ℝ)).add
    ((pascal_first k q hq hc).mul_left (s : ℝ))).mul_left ((1-q)^(k+1))
  have ht := sub_pos.mpr hc
  rw [show (1-q)^(k+1) * ((a:ℝ) * (1 / (1-q)^(k+1)) +
      (s:ℝ) * (((k:ℝ)+1)*q * (1 / (1-q)^(k+2)))) = v by
    rw [← hv, pow_succ (1-q) (k+1)]; field_simp; ring] at h
  refine Summation.of_hasSum _ _ _ _ ?_ h.summable.norm h
  intro i
  change some ((1-q)^(k+1) * ((i+k).choose k : ℝ) * q^i * x i) = _
  rw [hx]
  simp only [Nat.cast_add, Nat.cast_mul]
  congr 1
  ring

/-- A series supported at its first term is a point mass under total tests.
This must not be used to drop zero-weight evaluations under partial tests. -/
theorem series_first (w : ℕ → ℝ) (x : ℕ → α) (hw : w 0 = 1)
    (hz : ∀ n, w (n+1) = 0) :
    TotalEq (seriesD fun i => w i •ᵐ δᵐ (x i)) (some (δᵐ (x 0))) := by
  intro f
  change probe _ _ = some (f (x 0))
  rw [seriesD, probe_nat_sum]
  have h := hasSum_ite_eq (0 : ℕ) (f (x 0))
  refine Summation.of_hasSum _ _ _ _ ?_ h.summable.norm h
  intro i
  change some (w i * f (x i)) = _
  cases i <;> simp [hw, hz]

/-- Affine tests against a normalized exponential series. -/
theorem factorial_linear (q a b : ℝ) :
    HasSum (fun i : ℕ => Real.exp (-q) * q^i / i.factorial * (a + b*i)) (a + b*q) := by
  have h := (((expSeries_sum q).mul_left a).add
    ((expSeries_first q).mul_left b)).mul_left (Real.exp (-q))
  rw [show Real.exp (-q) * (a * Real.exp q + b * (q * Real.exp q)) = a + b*q by
    rw [Real.exp_neg]; field_simp; ring] at h
  refine h.congr_fun ?_
  intro i
  ring

theorem factorial_mean {d : Option (D ℕ)} (p q : ℝ) (x : ℕ → ℕ)
    (a s : ℕ) (v : ℝ) (hp : 0 < p) (hq : 0 ≤ q) (hx : ∀ i, x i = a + s*i)
    (hv : (a:ℝ) + s*q = v) (src : d = factorialSeries p q x) :
    ConditionalMean d (fun n => (n : ℝ)) v := by
  apply (factorial_normalize p q x hp hq src (fun _ => rfl)).mean
  change probe _ _ = _
  rw [factorialSeries, seriesD, probe_nat_sum]
  have h := factorial_linear q a s
  rw [hv] at h
  refine Summation.of_hasSum _ _ _ _ ?_ h.summable.norm h
  intro i
  change some (Real.exp (-q) * q^i / i.factorial * x i) = _
  rw [hx]
  simp only [Nat.cast_add, Nat.cast_mul]

/-- The fixed point and the explicit geometric series have the same
normalization and first moment once checked against their rows. -/
theorem geometric_rows {d b : Option (D α)} (p q : ℝ) (x : ℕ → α)
    (hp : 0 < p) (hq : 0 ≤ q) (hc : q < 1)
    (src : d = seriesD fun i => (p * q^i) •ᵐ δᵐ (x i))
    (out : TotalEq (seriesD fun i => ((1-q) * q^i) •ᵐ δᵐ (x i)) b) :
    Normalized d b := by
  subst d
  obtain ⟨z,hz,hm,he⟩ := geometric_normalize (x := x) (fun _ => rfl) hp hq hc
  exact ⟨z,hz,hm,fun f => (he f).trans (out f)⟩

theorem geometric_rows_mean {d : Option (D ℕ)} (p q : ℝ) (x : ℕ → ℕ)
    (a s : ℕ) (v : ℝ) (hp : 0 < p) (hq : 0 ≤ q) (hc : q < 1)
    (hx : ∀ i, x i = a + s*i) (hv : (a:ℝ) + s*q/(1-q) = v)
    (src : d = seriesD fun i => (p * q^i) •ᵐ δᵐ (x i)) :
    ConditionalMean d (fun n => (n : ℝ)) v := by
  subst d
  refine geometric_mean (x := x) (fun _ => rfl) hp hq hc a s ?_ hv
  intro i
  simp only [hx, Nat.cast_add, Nat.cast_mul]

/-- A success marker is transparent after projection. No summability is
needed here, because this equality is between presentations. -/
theorem series_success {d : Option (D (D α))} (w : ℕ → ℝ) (x : ℕ → α)
    (src : d = seriesD fun i => w i •ᵐ δᵐ (δᵐ (x i))) :
    bindValue d (some some) = seriesD fun i => w i •ᵐ δᵐ (x i) := by
  subst d
  unfold seriesD
  rw [bind_sumNatValue _ _ (fun _ => some some) (fun _ => rfl)]
  rfl

theorem series_marks (w : ℕ → ℝ) (x : ℕ → α) :
    TotalEq (seriesD fun i => w i •ᵐ δᵐ (δᵐ (x i)))
      (withFailure (seriesD fun i => w i •ᵐ δᵐ (x i)) 0) := by
  intro f
  change probe _ _ = probe (withFailure _ _) _
  unfold withFailure seriesD
  rw [probe_add, bind_sumNatValue _ _ (fun _ => some fun n => some (.dirac (.dirac n))) (fun _ => rfl)]
  change _ = Value.add _ (some (0 * f .zero))
  rw [zero_mul, Value.add_zero_right]
  rfl

theorem series_first_marks (w : ℕ → ℝ) (x : ℕ → α) (hw : w 0 = 1)
    (hz : ∀ n, w (n+1) = 0) :
    TotalEq (seriesD fun i => w i •ᵐ δᵐ (δᵐ (x i)))
      (withFailure (some (δᵐ (x 0))) 0) := by
  intro f
  refine Eq.trans (series_first w (fun i => δᵐ (x i)) hw hz f) ?_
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
macro "qsym_begin_series " i:ident : tactic => `(tactic| (
  simp only [factorialSeries, pascalSeries, seriesD, Binding.Expr.evalDirect_eq, Readable.sumNatD,
    Readable.lam, Readable.useVar, Readable.δ, Readable.scaleD, Readable.scaleRatD,
    Readable.unary, Readable.binary, Readable.scalar, Readable.natR, Readable.intR,
    Readable.fracR, Readable.ratR, Readable.real, Readable.nat, Readable.invR,
    Readable.castNR, Readable.castQR, Readable.castZQ, Readable.castNZ,
    evalProbeAdd, evalProbeMul, factorial_nat_add, factorial_nat_mul, Binding.Expr.eval, Binding.Env.cons, Expr.eval]
  apply congrArg sumNatValue
  apply congrArg Option.some
  funext $i
  simp only [Functions.castQR, Functions.castZQ, Functions.castNZ,
    Functions.addN, Functions.mulN, Functions.powRN, Functions.expR, Function2.apply, if_true,
    Option.some_bind, Option.bind_some, Value.mul, diracValue, scaleValue,
    Option.map, Bind.bind, Pure.pure]
))

macro "qsym_series_rows" : tactic => `(tactic| (
  qsym_begin_series i
  norm_num [Function1.apply, Functions.gammaR, Value.inv, Value.add, add_comm _ (i : ℝ), Nat.add_comm 1,
    factorial_domain i, Real.Gamma_nat_eq_factorial, Nat.factorial_ne_zero,
    Value.mul, div_eq_mul_inv]
  all_goals try apply And.intro
  all_goals first | ring1 | congr 1 <;> first | ring1 | congr 1 <;> ring
))

macro "qsym_series_result " x:term:arg : tactic => `(tactic| (
  first
  | exact fun _ => rfl
  | refine series_first _ $x (by simp) (by intro n; simp)
  | exact series_marks _ $x
  | refine series_first_marks _ $x (by simp) (by intro n; simp)
))

macro "qsym_factorial " p:term:arg q:term:arg x:term:arg : tactic => `(tactic| (
  first
  | refine factorial_normalize $p $q $x (by positivity) (by norm_num)
      (by qsym_series_rows) (by qsym_series_result $x)
  | refine factorial_normalize $p $q (fun i => Presentation.dirac ($x i)) (by positivity) (by norm_num)
      (by qsym_series_rows) (by qsym_series_result $x)
))

macro "qsym_factorial_mean " p:term:arg q:term:arg x:term:arg a:term:arg s:term:arg : tactic => `(tactic| (
  refine factorial_mean $p $q $x $a $s _ (by positivity) (by norm_num)
    (by intro i; norm_num) (by norm_num) ?_
  first | qsym_series_rows | apply series_success <;> qsym_series_rows
))

macro "qsym_geometric_rows " p:term:arg q:term:arg x:term:arg : tactic => `(tactic| (
  first
  | refine geometric_rows $p $q $x (by positivity) (by norm_num) (by norm_num)
      (by qsym_series_rows) (by qsym_series_result $x)
  | refine geometric_rows $p $q (fun i => Presentation.dirac ($x i)) (by positivity) (by norm_num) (by norm_num)
      (by qsym_series_rows) (by qsym_series_result $x)
))

macro "qsym_geometric_rows_mean " p:term:arg q:term:arg x:term:arg a:term:arg s:term:arg : tactic => `(tactic| (
  refine geometric_rows_mean $p $q $x $a $s _ (by positivity) (by norm_num) (by norm_num)
    (by intro i; norm_num) (by norm_num) ?_
  first | qsym_series_rows | apply series_success <;> qsym_series_rows
))

private theorem pascal_gamma (i k : ℕ) :
    Real.Gamma ((i : ℝ) + (k+1 : ℕ)) =
      ((i+k).choose k : ℝ) * i.factorial * k.factorial := by
  rw [show (i : ℝ) + (k+1 : ℕ) = ((i+k : ℕ) : ℝ) + 1 by push_cast; ring,
    Real.Gamma_nat_eq_factorial, ← Nat.add_choose_mul_factorial_mul_factorial i k]
  simp

private theorem pascal_domain (i k : ℕ) : ∀ n : ℕ, (i : ℝ) + (k+1 : ℕ) ≠ -(n : ℝ) := by
  intro n
  push_cast
  linarith [Nat.cast_nonneg (α := ℝ) i, Nat.cast_nonneg (α := ℝ) k, Nat.cast_nonneg (α := ℝ) n]

macro "qsym_pascal_rows " k:term:arg : tactic => `(tactic| (
  qsym_begin_series i
  have dom := pascal_domain i $k
  have factor := pascal_gamma i $k
  have nz := Nat.factorial_ne_zero i
  norm_num [Nat.factorial] at dom factor
  norm_num [Function1.apply, Functions.gammaR, Value.add, Value.inv, Nat.cast_add,
    factorial_domain i, Real.Gamma_nat_eq_factorial, Nat.factorial_ne_zero,
    add_comm _ (i : ℝ), dom, factor, Value.mul, div_eq_mul_inv]
  all_goals try apply And.intro
  all_goals first | ring1 | field_simp <;> ring1
))

macro "qsym_pascal " k:term:arg p:term:arg q:term:arg x:term:arg : tactic => `(tactic| (
  first
  | refine pascal_normalize $k $p $q $x (by positivity) (by norm_num) (by norm_num)
      (by qsym_pascal_rows $k) (by unfold pascalSeries; qsym_series_result $x)
  | refine pascal_normalize $k $p $q (fun i => Presentation.dirac ($x i)) (by positivity)
      (by norm_num) (by norm_num)
      (by qsym_pascal_rows $k) (by unfold pascalSeries; qsym_series_result $x)
))

macro "qsym_pascal_mean " k:term:arg p:term:arg q:term:arg x:term:arg a:term:arg s:term:arg : tactic => `(tactic| (
  refine pascal_mean $k $p $q $x $a $s _ (by positivity) (by norm_num) (by norm_num)
    (by intro i; norm_num) (by norm_num) ?_
  first | qsym_pascal_rows $k | apply series_success <;> qsym_pascal_rows $k
))

end QSym.Distribution
