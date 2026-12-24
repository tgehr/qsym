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

/-- A strict product on [0,n), including the empty case. The step uses
    precisely the partial operations in the elaboration of prodN. -/
def strictProduct {α : Type} [CommMonoid α] (mul : Option α → Option α → Option α)
    (g : ℕ → Option α) : Option (ℕ → Option α) :=
  Recursion.fixedValue (some fun (f : ℕ → Option α) => some fun k =>
    let pred := Functions.subN.apply (some k) (some 1)
    Binding.conditionalValue (Functions.nonzeroN.apply (some k))
      (mul (pred.bind f) (pred.bind g)) (some 1))

theorem strictProduct_eq {α : Type} [CommMonoid α]
    {mul : Option α → Option α → Option α} {g : ℕ → Option α} {h : ℕ → α}
    (hmul : ∀ a b, mul (some a) (some b) = some (a*b))
    (hg : ∀ k, g k = some (h k)) :
    strictProduct mul g = some (fun n => some (∏ k ∈ Finset.range n, h k)) := by
  unfold strictProduct Recursion.fixedValue
  simp only [Option.map]
  apply congrArg some
  funext n
  apply Recursion.settle_eq_some (n+1)
  induction n with
  | zero =>
    rintro (_ | fuel) hf
    · omega
    · simp [Recursion.iterate, Binding.conditionalValue, Functions.nonzeroN, Function1.apply]
  | succ n ih =>
    rintro (_ | fuel) hf
    · omega
    · have he := ih fuel (by omega)
      simp only [Recursion.iterate, Option.some_bind]
      simp [Binding.conditionalValue, Functions.nonzeroN, Functions.subN,
        Function1.apply, Function2.apply, hg] at he
      simp [Binding.conditionalValue, Functions.nonzeroN, Functions.subN, Function1.apply,
        Function2.apply, he, hg, hmul, Finset.prod_range_succ]

def naturalProduct := strictProduct Functions.mulN.apply

theorem factorial_product :
    naturalProduct (fun j => Functions.addN.apply (some 1) (some j)) =
      some (fun n => some n.factorial) := by
  unfold naturalProduct
  rw [strictProduct_eq (h := Nat.succ) (by intros; simp [Functions.mulN, Function2.apply])
    (by intro k; simp [Functions.addN, Function2.apply, Nat.add_comm])]
  apply congrArg some
  funext n
  apply congrArg some
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.prod_range_succ, Nat.factorial_succ, ih, Nat.mul_comm]

theorem naturalProduct_fold (g : ℕ → Option ℕ) :
    Recursion.fixedValue (some fun (f : ℕ → Option ℕ) => some fun k =>
      let pred := Functions.subN.apply (some k) (some 1)
      Binding.conditionalValue (Functions.nonzeroN.apply (some k))
        (Functions.mulN.apply (pred.bind f) (pred.bind g)) (some 1)) =
    naturalProduct g := rfl

theorem factorial_product_rev :
    naturalProduct (fun j => Functions.addN.apply (some j) (some 1)) =
      some (fun n => some n.factorial) := by
  rw [← factorial_product]
  congr 1
  funext j
  simp [Functions.addN, Function2.apply, Nat.add_comm]

/-- The real-valued product expansion shares the strict recursion of
    natural products. Its coefficient is the usual binomial for integral
    shapes, including the empty product. -/
def realProduct := strictProduct (Value.mul (α := ℝ))

theorem realProduct_fold (g : ℕ → Option ℝ) :
    Recursion.fixedValue (some fun (f : ℕ → Option ℝ) => some fun k =>
      let pred := Functions.subN.apply (some k) (some 1)
      Binding.conditionalValue (Functions.nonzeroN.apply (some k))
        (Value.mul (pred.bind f) (pred.bind g)) (some 1)) =
    realProduct g := rfl

theorem rising_choose (k n : ℕ) :
    (∏ j ∈ Finset.range n, (((k+1 : ℕ) : ℝ) + j) / (j+1 : ℝ)) =
      ((n+k).choose k : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, ih, ← mul_div_assoc, div_eq_iff (by positivity)]
    have h := Nat.choose_mul_succ_eq (n+k) k
    rw [show n+k+1-k = n+1 by omega, show n+k+1 = n+1+k by omega] at h
    rw [show ((k+1 : ℕ) : ℝ) + n = ((n+1+k : ℕ) : ℝ) by push_cast; ring]
    exact_mod_cast h

macro "qsym_eval_products" : tactic => `(tactic| (
  try simp only [Option.some_bind, Rat.cast_one, Nat.cast_one, Int.cast_one,
    realProduct_fold, naturalProduct_fold, factorial_product, factorial_product_rev]
))

-- Compare the supplied expression at an arbitrary index. In particular,
-- Γ is used only after proving that its argument is in the positive domain.
macro "qsym_begin_series " i:ident : tactic => `(tactic| (
  simp only [factorialSeries, seriesD, Binding.Expr.evalDirect_eq, Readable.sumNatD,
    Readable.vector, Readable.lam, Readable.app, Readable.chooseN, Readable.choose, Readable.useVar, Readable.δ, Readable.scaleD, Readable.scaleRatD,
    Readable.unary, Readable.binary, Readable.scalar, Readable.natR, Readable.intR,
    Readable.fracR, Readable.ratR, Readable.real, Readable.nat, Readable.invR,
    Readable.castNR, Readable.castQR, Readable.castZQ, Readable.castNZ,
    evalProbeAdd, evalProbeMul, factorial_nat_add, factorial_nat_mul, Binding.Expr.eval, Binding.Env.cons, Expr.eval]
  apply congrArg sumNatValue
  apply congrArg Option.some
  funext $i
  qsym_eval_products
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

end QSym.Distribution
