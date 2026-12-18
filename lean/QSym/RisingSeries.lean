import QSym.FactorialLaw

/-!
A rising product extends Pascal coefficients to arbitrary nonnegative real
shapes. Its convolution adds shapes. Thus the generating function is a
positive multiplicative function of the shape, and monotonicity determines
it from the geometric series.
-/

noncomputable section
namespace QSym.Distribution.Rising
open Finset Atomic

def coeff (r : ℝ) (n : ℕ) : ℝ := ∏ j ∈ range n, (r + j) / (j + 1 : ℝ)

@[simp] theorem coeff_zero (r : ℝ) : coeff r 0 = 1 := by simp [coeff]

theorem coeff_step (r : ℝ) (n : ℕ) :
    ((n : ℝ) + 1) * coeff r (n + 1) = (r + n) * coeff r n := by
  unfold coeff
  rw [prod_range_succ]
  field_simp
  ring

theorem coeff_add (r s : ℝ) (n : ℕ) :
    coeff (r+s) n = ∑ ij ∈ antidiagonal n, coeff r ij.1 * coeff s ij.2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    apply mul_left_cancel₀ (show (n : ℝ)+1 ≠ 0 by positivity)
    rw [coeff_step, ih]
    symm
    calc
      _ = (∑ ij ∈ antidiagonal (n+1), (ij.1 : ℝ) * coeff r ij.1 * coeff s ij.2) +
          ∑ ij ∈ antidiagonal (n+1), coeff r ij.1 * ((ij.2 : ℝ) * coeff s ij.2) := by
        rw [mul_sum, ← sum_add_distrib]
        apply sum_congr rfl
        intro ij hij
        have h : (ij.1 : ℝ) + ij.2 = n+1 := by exact_mod_cast mem_antidiagonal.mp hij
        rw [← h]
        ring
      _ = _ := by
        rw [Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ']
        simp only [Nat.cast_zero, zero_mul, mul_zero, zero_add, Nat.cast_add, Nat.cast_one,
          coeff_step]
        rw [← sum_add_distrib, mul_sum]
        apply sum_congr rfl
        intro ij hij
        have h : (ij.1 : ℝ) + ij.2 = n := by exact_mod_cast mem_antidiagonal.mp hij
        rw [← h]
        ring

theorem nonneg {r : ℝ} (hr : 0 ≤ r) (n : ℕ) : 0 ≤ coeff r n := by
  unfold coeff
  apply prod_nonneg
  intro j _
  positivity

theorem mono {r s : ℝ} (hr : 0 ≤ r) (hrs : r ≤ s) (n : ℕ) : coeff r n ≤ coeff s n := by
  unfold coeff
  refine prod_le_prod (by intros; positivity) ?_
  intro j _
  gcongr

variable {r s q : ℝ}

theorem summable (hr : 0 ≤ r) (hq : 0 ≤ q) (hc : q < 1) :
    Summable (fun n => coeff r n * q^n) := by
  let k := ⌈r⌉₊
  have le : r ≤ ((k+1 : ℕ) : ℝ) :=
    (Nat.le_ceil r).trans (by exact_mod_cast Nat.le_succ k)
  have h := hasSum_choose_mul_geometric_of_norm_lt_one k
    (show ‖q‖ < 1 by rwa [Real.norm_eq_abs, abs_of_nonneg hq])
  refine h.summable.of_nonneg_of_le (fun n => mul_nonneg (nonneg hr n) (pow_nonneg hq n)) ?_
  intro n
  rw [← rising_choose]
  exact mul_le_mul_of_nonneg_right (mono hr le n) (pow_nonneg hq n)

def series (q r : ℝ) := ∑' n, coeff r n * q^n

theorem series_add (hr : 0 ≤ r) (hs : 0 ≤ s) (hq : 0 ≤ q) (hc : q < 1) :
    series q (r+s) = series q r * series q s := by
  unfold series
  rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
    (summable hr hq hc).norm (summable hs hq hc).norm]
  apply tsum_congr
  intro n
  rw [coeff_add, sum_mul]
  apply sum_congr rfl
  intro ij hij
  rw [← mem_antidiagonal.mp hij, pow_add]
  ring

/-- On the nonnegative reals additive monotone functions are linear.
Bound the error of n-fold extrapolation by rounding n·r down and up. -/
private theorem linear (f : ℝ → ℝ)
    (add : ∀ {x y}, 0 ≤ x → 0 ≤ y → f (x+y) = f x + f y)
    (incr : ∀ {x y}, 0 ≤ x → x ≤ y → f x ≤ f y)
    (hr : 0 ≤ r) : f r = r * f 1 := by
  have h0 : f 0 = 0 := by simpa using add le_rfl le_rfl
  have h1 : 0 ≤ f 1 := by simpa only [h0] using incr le_rfl zero_le_one
  have mul (x : ℝ) (hx : 0 ≤ x) (n : ℕ) : f (n*x) = n * f x := by
    induction n with
    | zero => simp [h0]
    | succ n ih =>
      push_cast
      rw [add_mul, one_mul, add (by positivity) hx, ih]
      ring
  have nat (k : ℕ) : f k = k * f 1 := by simpa using mul 1 zero_le_one k
  by_contra h
  obtain ⟨n, hn⟩ := exists_nat_gt (f 1 / |f r - r * f 1|)
  rw [div_lt_iff₀ (abs_pos.mpr (sub_ne_zero.mpr h))] at hn
  let k := ⌊(n : ℝ)*r⌋₊
  have le : (k : ℝ) ≤ (n : ℝ)*r := Nat.floor_le (by positivity)
  have lt : (n : ℝ)*r < (k : ℝ) + 1 := Nat.lt_floor_add_one _
  have lo := incr (Nat.cast_nonneg k) le
  have hi := incr (mul_nonneg (Nat.cast_nonneg n) hr) lt.le
  rw [nat, mul r hr] at lo
  rw [mul r hr, add (Nat.cast_nonneg k) zero_le_one, nat] at hi
  rw [← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n), ← abs_mul] at hn
  apply not_le.mpr hn
  apply abs_le.mpr
  constructor
  · nlinarith [mul_le_mul_of_nonneg_right lt.le h1]
  · nlinarith [mul_le_mul_of_nonneg_right le h1]

theorem total (hr : 0 ≤ r) (hq : 0 ≤ q) (hc : q < 1) :
    HasSum (fun n => coeff r n * q^n) ((1-q)^r)⁻¹ := by
  have pos {s : ℝ} (hs : 0 ≤ s) : 0 < series q s :=
    (summable hs hq hc).tsum_pos (fun n => mul_nonneg (nonneg hs n) (pow_nonneg hq n))
      0 (by simp)
  have log : Real.log (series q r) = r * Real.log (series q 1) := by
    refine linear (fun s => Real.log (series q s)) ?_ ?_ hr
    · intro x y hx hy
      dsimp only
      rw [series_add hx hy hq hc, Real.log_mul (pos hx).ne' (pos hy).ne']
    · intro x y hx hxy
      refine Real.log_le_log (pos hx) (Summable.tsum_le_tsum ?_ (summable hx hq hc)
        (summable (hx.trans hxy) hq hc))
      exact fun n => mul_le_mul_of_nonneg_right (mono hx hxy n) (pow_nonneg hq n)
  have h1 : series q 1 = (1-q)⁻¹ := by
    have h : ∀ n, coeff 1 n = 1 := by
      intro n
      unfold coeff
      exact prod_eq_one fun i _ => by rw [add_comm (1:ℝ), div_self (by positivity)]
    simpa [series, h] using (hasSum_geometric_of_lt_one hq hc).tsum_eq
  have hp := sub_pos.mpr hc
  suffices series q r = ((1-q)^r)⁻¹ by
    rw [← this]
    exact (summable hr hq hc).hasSum
  apply Real.log_injOn_pos (pos hr) (by exact inv_pos.mpr (Real.rpow_pos_of_pos hp _))
  rw [log, h1, Real.log_inv, Real.log_inv, Real.log_rpow hp]
  ring

#qsym_check_axioms total

theorem shift (r : ℝ) (n : ℕ) :
    r * coeff (r+1) n = (r + n) * coeff r n := by
  induction n with
  | zero => simp
  | succ n ih =>
    apply mul_left_cancel₀ (show (n : ℝ)+1 ≠ 0 by positivity)
    rw [mul_left_comm, coeff_step, ← mul_assoc, mul_right_comm, ih,
      mul_left_comm ((n : ℝ)+1), coeff_step]
    push_cast
    ring

theorem first (hr : 0 ≤ r) (hq : 0 ≤ q) (hc : q < 1) :
    HasSum (fun n => coeff r n * q^n * n) (r*q * ((1-q)^(r+1))⁻¹) := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [sum_range_one, Nat.cast_zero, mul_zero, sub_zero]
  refine ((total (show 0 ≤ r+1 by positivity) hq hc).mul_left (r*q)).congr_fun ?_
  intro n
  push_cast
  rw [pow_succ]
  symm
  calc
    _ = r * coeff (r+1) n * (q^n * q) := by ring
    _ = _ := by rw [shift, ← coeff_step]; ring

def law (r p q : ℝ) (x : ℕ → α) : Option (D α) :=
  seriesD fun i => (p * coeff r i * q^i) •ᵐ δᵐ (x i)

theorem normalize {d b : Option (D α)} (r p q : ℝ) (x : ℕ → α)
    (hr : 0 ≤ r) (hp : 0 < p) (hq : 0 ≤ q) (hc : q < 1)
    (src : d = law r p q x)
    (out : TotalEq (law r ((1-q)^r) q x) b) : Normalized d b := by
  subst d
  have ht := Real.rpow_pos_of_pos (sub_pos.mpr hc) r
  let z := p * ((1-q)^r)⁻¹
  have hz : 0 < z := by unfold z; positivity
  refine ⟨z, hz, ?_, ?_⟩
  · rw [law, seriesD, mass_sumNatValue]
    have h := (total hr hq hc).mul_left p
    refine Summation.of_hasSum _ _ _ _ ?_ h.summable.norm h
    intro i
    change some (p * coeff r i * q^i * 1) = _
    rw [mul_one, mul_assoc]
  · intro f
    refine Eq.trans ?_ (out f)
    change probe (scaleValue (some z⁻¹) _) _ = probe _ _
    rw [probe_scale, law, law, seriesD, seriesD,
      probe_nat_sum, probe_nat_sum, ← SummationLinearity.scale_nonzero _ (inv_ne_zero hz.ne')]
    congr 2
    funext i
    change some (z⁻¹ * (p * coeff r i * q^i * f (x i))) =
      some ((1-q)^r * coeff r i * q^i * f (x i))
    apply congrArg some
    dsimp [z]
    field_simp
    ring

theorem mean {d : Option (D ℕ)} (r p q : ℝ) (x : ℕ → ℕ)
    (a s : ℕ) (v : ℝ) (hr : 0 ≤ r) (hp : 0 < p) (hq : 0 ≤ q) (hc : q < 1)
    (hx : ∀ i, x i = a + s*i) (hv : (a:ℝ) + s*r*q/(1-q) = v)
    (src : d = law r p q x) : ConditionalMean d (fun n => (n : ℝ)) v := by
  apply (normalize r p q x hr hp hq hc src (fun _ => rfl)).mean
  change probe _ _ = _
  rw [law, seriesD, probe_nat_sum]
  have h := (((total hr hq hc).mul_left (a : ℝ)).add
    ((first hr hq hc).mul_left (s : ℝ))).mul_left ((1-q)^r)
  have ht := sub_pos.mpr hc
  have hz := Real.rpow_pos_of_pos ht r
  rw [show (1-q)^r * ((a:ℝ) * ((1-q)^r)⁻¹ +
      (s:ℝ) * (r*q * ((1-q)^(r+1))⁻¹)) = v by
    rw [← hv, Real.rpow_add ht, Real.rpow_one]; field_simp; ring] at h
  refine Summation.of_hasSum _ _ _ _ ?_ h.summable.norm h
  intro i
  change some ((1-q)^r * coeff r i * q^i * x i) = _
  rw [hx]
  simp only [Nat.cast_add, Nat.cast_mul]
  congr 1
  ring

theorem product (r : ℝ) {g : ℕ → Option ℝ}
    (hg : ∀ j, g j = some ((r + j) / (j+1 : ℝ))) :
    realProduct g = some (fun n => some (coeff r n)) := by
  unfold realProduct
  rw [strictProduct_eq (fun _ _ => rfl) hg]
  rfl

#qsym_check_axioms normalize
#qsym_check_axioms mean

macro "qsym_rising_rows " r:term:arg : tactic => `(tactic| (
  try unfold law
  qsym_begin_series i
  rw [product $r]
  · norm_num [Function1.apply, Function2.apply, Value.mul, Functions.sqrtR, Functions.powerR, Functions.expR,
      Expr.eval_productR, Region.fold, Positive.repeat, Expr.eval, Presentation.dirac]
    all_goals try apply And.intro
    all_goals ring
  · intro j
    have hj : (1 : ℝ) + j ≠ 0 := by positivity
    have hj' : (j : ℝ) + 1 ≠ 0 := by positivity
    norm_num [Tensor.getValue, Tensor.consValue, Tensor.nilValue, Function1.apply, Value.add,
      Value.inv, hj, hj', div_eq_mul_inv] <;> ring_nf <;> simp
))

macro "qsym_rising " r:term:arg p:term:arg q:term:arg x:term:arg : tactic => `(tactic| (
  first
  | refine normalize $r $p $q $x (by norm_num) (by positivity) (by norm_num) (by norm_num)
      (by qsym_rising_rows $r) (by unfold law; qsym_series_result $x)
  | refine normalize $r $p $q (fun i => Presentation.dirac ($x i))
      (by norm_num) (by positivity) (by norm_num) (by norm_num)
      (by qsym_rising_rows $r) (by unfold law; qsym_series_result $x)
))

macro "qsym_rising_mean " r:term:arg p:term:arg q:term:arg x:term:arg a:term:arg s:term:arg : tactic => `(tactic| (
  refine mean $r $p $q $x $a $s _ (by norm_num) (by positivity) (by norm_num) (by norm_num)
    (by intro i; norm_num) (by norm_num) ?_
  first | qsym_rising_rows $r | apply series_success <;> qsym_rising_rows $r
))
end QSym.Distribution.Rising
