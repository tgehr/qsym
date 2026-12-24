import QSym.RisingSeries
import QSym.LatticeCDF
import QSym.GeometricImage
import QSym.IndexValue
import QSym.ReportedStatistics

/-! Laws of points `x i` that a natural index selects, where the weights are
those of a power series in a number `q`: a geometric, a Poisson or a negative
binomial law, the first terms of a geometric one, or others with a known sum
and mean. The sum of each series and that of its first moment are known, so
that a program with a constant factor has a normalized law and a mean. No
summability is asked of a test, and the points can coincide. -/
noncomputable section
namespace QSym.Distribution.Series
open Atomic

/-- A power series, by its coefficients. -/
inductive Weight where
  | geometric
  | factorial
  | next
  | pascal (k : ℕ)
  | rising (r : ℝ)
  | cut (n : ℕ)
  | known (u : ℕ → ℝ) (m : ℝ)

/-- Its term at the index `i`, where `z` is the power of the rate. Weights that
are given as they are do not depend on it. -/
def Weight.term (z : ℝ) : Weight → ℕ → ℝ
  | geometric, _ => z
  | factorial, i => z / (i.factorial : ℝ)
  | next, i => (i + 1) * z
  | pascal k, i => ((i+k).choose k : ℝ) * z
  | rising r, i => Rising.coeff r i * z
  | cut n, i => if i < n then z else 0
  | known u _, i => u i

/-- Where the series converges, among the numbers that are not negative. -/
def Weight.Converges (q : ℝ) : Weight → Prop
  | factorial => 0 ≤ q
  | rising r => 0 ≤ r ∧ 0 ≤ q ∧ q < 1
  | cut n => 0 < n ∧ 0 ≤ q ∧ q < 1
  | known u m => HasSum u 1 ∧ HasSum (fun i => u i * i) m ∧ q ≠ 0
  | _ => 0 ≤ q ∧ q < 1

def Weight.sum (q : ℝ) : Weight → ℝ
  | geometric => (1 - q)⁻¹
  | factorial => Real.exp q
  | next => ((1 - q)^2)⁻¹
  | pascal k => ((1 - q)^(k+1))⁻¹
  | rising r => ((1 - q)^r)⁻¹
  | cut n => (1 - q^n) / (1 - q)
  | known _ _ => 1

/-- The weights with sum one. -/
def Weight.law (q : ℝ) : Weight → ℕ → ℝ
  | geometric, i => (1 - q) * q^i
  | factorial, i => Real.exp (-q) * q^i / (i.factorial : ℝ)
  | next, i => (1 - q)^2 * (i + 1) * q^i
  | pascal k, i => (1 - q)^(k+1) * ((i+k).choose k : ℝ) * q^i
  | rising r, i => (1 - q)^r * Rising.coeff r i * q^i
  | cut n, i => if i < n then (1 - q) / (1 - q^n) * q^i else 0
  | known u _, i => u i

/-- The mean of the index. -/
def Weight.mean (q : ℝ) : Weight → ℝ
  | geometric => q / (1 - q)
  | factorial => q
  | next => 2 * q / (1 - q)
  | pascal k => (k + 1) * q / (1 - q)
  | rising r => r * q / (1 - q)
  | cut n => q / (1 - q) - n * q^n * (1 - q^n)⁻¹
  | known _ m => m

variable {w : Weight} {q : ℝ}

private theorem cut_pos {n : ℕ} (h : 0 < n ∧ 0 ≤ q ∧ q < 1) : 0 < 1 - q^n := sub_pos.2 (pow_lt_one₀ h.2.1 h.2.2 h.1.ne')

theorem Weight.sum_pos (h : w.Converges q) : 0 < w.sum q := by
  cases w with
  | known u m => exact one_pos
  | cut n => exact div_pos (cut_pos h) (sub_pos.2 h.2.2)
  | factorial => exact Real.exp_pos q
  | rising r => exact inv_pos.2 (Real.rpow_pos_of_pos (sub_pos.2 h.2.2) r)
  | geometric => exact inv_pos.2 (sub_pos.2 h.2)
  | next => exact inv_pos.2 (pow_pos (sub_pos.2 h.2) _)
  | pascal k => exact inv_pos.2 (pow_pos (sub_pos.2 h.2) _)

private theorem pascal_total (k : ℕ) (hq : 0 ≤ q) (hc : q < 1) :
    HasSum (fun i : ℕ => ((i+k).choose k : ℝ) * q^i) ((1-q)^(k+1))⁻¹ := by
  rw [← one_div]
  exact hasSum_choose_mul_geometric_of_norm_lt_one k (by rwa [Real.norm_eq_abs, abs_of_nonneg hq])

private theorem cut_sum (n : ℕ) (u : ℕ → ℝ) : HasSum (fun i => if i < n then u i else 0) (∑ i ∈ Finset.range n, u i) := by
  rw [Finset.sum_congr rfl fun i hi => (if_pos (Finset.mem_range.1 hi) : (if i < n then u i else 0) = u i).symm]
  exact hasSum_sum_of_ne_finset_zero fun i hi => if_neg fun h => hi (Finset.mem_range.2 h)

private theorem cut_total (n : ℕ) (hc : q < 1) : ∑ i ∈ Finset.range n, q^i = (1 - q^n) / (1 - q) := by
  rw [geom_sum_eq hc.ne, ← neg_sub, ← neg_sub 1 q, neg_div_neg_eq]

private theorem cut_first (n : ℕ) (hc : q < 1) : ∑ i ∈ Finset.range n, q^i * i = (q * (1 - q^n) - n * q^n * (1 - q)) / (1 - q)^2 := by
  have gap := (sub_pos.2 hc).ne'
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; field_simp; ring

theorem Weight.hasSum (h : w.Converges q) : HasSum (fun i => w.term (q^i) i) (w.sum q) := by
  cases w with
  | known u m => exact h.1
  | cut n =>
    have s := cut_sum n (q ^ ·)
    rwa [cut_total n h.2.2] at s
  | geometric => simpa only [Weight.term] using hasSum_geometric_of_lt_one h.1 h.2
  | factorial =>
    simp only [Weight.term, Weight.sum]
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp ℝ q
  | next =>
    refine (pascal_total 1 h.1 h.2).congr_fun fun i => ?_
    simp only [Weight.term, Nat.choose_one_right, Nat.cast_add, Nat.cast_one]
  | pascal k => exact pascal_total k h.1 h.2
  | rising r => exact Rising.total h.1 h.2.1 h.2.2

theorem Weight.law_eq (h : w.Converges q) (i : ℕ) : (w.sum q)⁻¹ * (w.term (q^i) i) = w.law q i := by
  cases w with
  | geometric => simp only [Weight.term, Weight.sum, Weight.law, inv_inv]
  | factorial => simp only [Weight.term, Weight.sum, Weight.law, Real.exp_neg]; ring
  | next => simp only [Weight.term, Weight.sum, Weight.law, inv_inv, mul_assoc]
  | pascal k => simp only [Weight.term, Weight.sum, Weight.law, inv_inv, mul_assoc]
  | rising r => simp only [Weight.term, Weight.sum, Weight.law, inv_inv, mul_assoc]
  | cut n => simp only [Weight.term, Weight.sum, Weight.law, inv_div, mul_ite, mul_zero]
  | known u m => simp only [Weight.term, Weight.sum, Weight.law, inv_one, one_mul]

theorem Weight.unit (h : w.Converges q) : HasSum (w.law q) 1 := by
  have s := (Weight.hasSum h).mul_left (w.sum q)⁻¹
  rw [inv_mul_cancel₀ (Weight.sum_pos h).ne'] at s
  exact s.congr_fun fun i => (Weight.law_eq h i).symm

private theorem pascal_index (k : ℕ) (hq : 0 ≤ q) (hc : q < 1) :
    HasSum (fun i : ℕ => ((i+k).choose k : ℝ) * q^i * i) (((k:ℝ)+1)*q * ((1-q)^(k+2))⁻¹) := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.sum_range_one, Nat.cast_zero, mul_zero, sub_zero]
  refine ((pascal_total (k+1) hq hc).mul_left (((k:ℝ)+1)*q)).congr_fun fun i => ?_
  have he := Nat.choose_succ_right_eq ((i+1)+k) k
  rw [Nat.add_sub_cancel] at he
  have h : (((i+1+k).choose (k+1)) : ℝ) * ((k:ℝ)+1) = (((i+1+k).choose k) : ℝ) * ((i:ℝ)+1) := by exact_mod_cast he
  rw [show i + (k+1) = i+1+k by omega, pow_succ, Nat.cast_add, Nat.cast_one]
  linear_combination -(q^i * q) * h

private theorem pascal_mean (k : ℕ) (hq : 0 ≤ q) (hc : q < 1) :
    HasSum (fun i : ℕ => (1-q)^(k+1) * ((i+k).choose k : ℝ) * q^i * i) ((k + 1) * q / (1 - q)) := by
  have gap := sub_pos.2 hc
  have h := (pascal_index k hq hc).mul_left ((1-q)^(k+1))
  rw [show (1-q)^(k+1) * (((k:ℝ)+1)*q * ((1-q)^(k+2))⁻¹) = (k + 1) * q / (1 - q) by
    rw [pow_succ (1-q) (k+1)]; field_simp; ring] at h
  exact h.congr_fun fun i => by ring

theorem Weight.first (h : w.Converges q) : HasSum (fun i => w.law q i * i) (w.mean q) := by
  cases w with
  | geometric =>
    have s := pascal_mean 0 h.1 h.2
    simp only [Nat.cast_zero, zero_add, one_mul, pow_one, Nat.choose_zero_right, Nat.cast_one, mul_one] at s
    exact s
  | factorial =>
    have s := factorial_linear q 0 1
    simp only [zero_add, one_mul] at s
    exact s
  | next =>
    have s := pascal_mean 1 h.1 h.2
    simp only [Nat.choose_one_right, Nat.cast_add, Nat.cast_one, one_add_one_eq_two] at s
    exact s
  | pascal k => exact pascal_mean k h.1 h.2
  | known u m => exact h.2.1
  | cut n =>
    have gap := (sub_pos.2 h.2.2).ne'
    have rest := (cut_pos h).ne'
    have s := (cut_sum n fun i => q^i * i).mul_left ((1 - q) / (1 - q^n))
    rw [cut_first n h.2.2, show (1 - q) / (1 - q^n) * ((q * (1 - q^n) - n * q^n * (1 - q)) / (1 - q)^2) = q / (1 - q) - n * q^n * (1 - q^n)⁻¹ by
      field_simp; ring] at s
    refine s.congr_fun fun i => ?_
    show (if i < n then _ else _) * (i : ℝ) = _
    split_ifs <;> ring
  | rising r =>
    obtain ⟨hr, hq, hc⟩ := h
    have gap := sub_pos.2 hc
    have pos := Real.rpow_pos_of_pos gap r
    have s := (Rising.first hr hq hc).mul_left ((1-q)^r)
    rw [show (1-q)^r * (r*q * ((1-q)^(r+1))⁻¹) = r * q / (1 - q) by
      rw [Real.rpow_add gap, Real.rpow_one]; field_simp; ring] at s
    exact s.congr_fun fun i => by show _ * _ * _ * _ = _; ring

/-! Reports on a program that draws an index and returns a point. -/

/-- The program as data, with its factor `p`. -/
def rows (w : Weight) (p q : ℝ) (x : ℕ → α) : Option (D α) := seriesD fun i => (p * (w.term (q^i) i)) •ᵐ δᵐ (x i)

/-- One row of it, for a weight that has another form of the power. -/
theorem row (w : Weight) (p q : ℝ) (i : ℕ) {z : ℝ} {x : Option ℝ} {d : Option (D α)} {y : D α} (hx : x = some (p * w.term z i))
    (hz : q ^ i = z) (hd : d = some y) : scaleValue x d = some ((p * w.term (q^i) i) •ᵐ y) := by
  subst hx hd; rw [hz]; rfl

/-- Its law. -/
def law (w : Weight) (q : ℝ) (x : ℕ → α) : Option (D α) := seriesD fun i => w.law q i •ᵐ δᵐ (x i)

theorem probe_series (u : ℕ → ℝ) (x : ℕ → α) (f : α → ℝ) {s : ℝ} (h : HasSum (fun i => u i * f (x i)) s) :
    probe (seriesD fun i => u i •ᵐ δᵐ (x i)) (fun y => some (f y)) = some s := by
  rw [seriesD, probe_nat_sum]
  exact Summation.of_hasSum _ _ _ _ (fun _ => rfl) h.summable.norm h

/-- A constant factor of the weights is one of the measure, for every test. -/
theorem probe_factor (u v : ℕ → ℝ) (x : ℕ → α) {c : ℝ} (hc : c ≠ 0) (h : ∀ i, c * u i = v i) (f : α → ℝ) :
    probe (scaleValue (some c) (seriesD fun i => u i •ᵐ δᵐ (x i))) (fun y => some (f y)) =
      probe (seriesD fun i => v i •ᵐ δᵐ (x i)) (fun y => some (f y)) := by
  rw [probe_scale, seriesD, seriesD, probe_nat_sum, probe_nat_sum, ← SummationLinearity.scale_nonzero _ hc]
  congr 2
  funext i
  change some (c * (u i * f (x i))) = some (v i * f (x i))
  rw [← h, mul_assoc]

variable {p : ℝ}

theorem mass (hq : w.Converges q) (x : ℕ → α) : massValue (rows w p q x) = some (p * w.sum q) := by
  refine probe_series _ x (fun _ => 1) ?_
  simpa only [mul_one] using (Weight.hasSum hq).mul_left p

theorem unit (hq : w.Converges q) (x : ℕ → α) : massValue (law w q x) = some 1 := by
  refine probe_series _ x (fun _ => 1) ?_
  simpa only [mul_one] using Weight.unit hq

theorem report (hp : 0 < p) (hq : w.Converges q) (x : ℕ → α) : Normalized (rows w p q x) (law w q x) := by
  have hz := mul_pos hp (Weight.sum_pos hq)
  refine ⟨p * w.sum q, hz, mass hq x, ?_⟩
  refine probe_factor _ _ x (inv_ne_zero hz.ne') fun i => ?_
  rw [← Weight.law_eq hq, mul_inv, mul_mul_mul_comm, inv_mul_cancel₀ hp.ne', one_mul]

theorem markedReport (hp : 0 < p) (hq : w.Converges q) (x : ℕ → α) :
    Normalized (rows w p q fun i => δᵐ (x i)) (withFailure (law w q x) 0) := by
  obtain ⟨z, hz, hm, h⟩ := report hp hq fun i => δᵐ (x i)
  exact ⟨z, hz, hm, fun f => (h f).trans (series_marks _ x f)⟩

private theorem law_zero (h : w.Converges 0) : w.law 0 0 = 1 ∧ ∀ i, w.law 0 (i+1) = 0 := by
  cases w with
  | cut n => simp [Weight.law, h.1, zero_pow h.1.ne']
  | known u m => exact (h.2.2 rfl).elim
  | _ => simp [Weight.law]

/-- With the rate zero there is one point. -/
theorem first (hp : 0 < p) (hq : w.Converges q) (h0 : q = 0) (x : ℕ → α) : Normalized (rows w p q x) (some (δᵐ (x 0))) := by
  subst h0
  obtain ⟨z, hz, hm, h⟩ := report hp hq x
  exact ⟨z, hz, hm, fun f => (h f).trans (series_first _ x (law_zero hq).1 (law_zero hq).2 f)⟩

theorem markedFirst (hp : 0 < p) (hq : w.Converges q) (h0 : q = 0) (x : ℕ → α) :
    Normalized (rows w p q fun i => δᵐ (x i)) (withFailure (some (δᵐ (x 0))) 0) := by
  subst h0
  obtain ⟨z, hz, hm, h⟩ := report hp hq fun i => δᵐ (x i)
  exact ⟨z, hz, hm, fun f => (h f).trans (series_first_marks _ x (law_zero hq).1 (law_zero hq).2 f)⟩

/-- A score that is affine in the index. -/
private theorem scored (hq : w.Converges q) {x : ℕ → α} {f : α → ℝ} (a s : ℝ) {v : ℝ} (hx : ∀ i, f (x i) = a + s*i)
    (hv : a + s * w.mean q = v) : HasSum (fun i => w.law q i * f (x i)) v := by
  have h := ((Weight.unit hq).mul_left a).add ((Weight.first hq).mul_left s)
  rw [mul_one, hv] at h
  exact h.congr_fun fun i => by rw [hx]; ring

theorem mean (hp : 0 < p) (hq : w.Converges q) {x : ℕ → α} {f : α → ℝ} (a s : ℝ) {v : ℝ} (hx : ∀ i, f (x i) = a + s*i)
    (hv : a + s * w.mean q = v) : ConditionalMean (rows w p q x) f v :=
  (report hp hq x).mean f v (probe_series _ x f (scored hq a s hx hv))

theorem success (u : ℕ → ℝ) (x : ℕ → α) :
    bindValue (seriesD fun i => u i •ᵐ δᵐ (δᵐ (x i))) (some some) = seriesD fun i => u i •ᵐ δᵐ (x i) := series_success u x rfl

theorem markedMean (hp : 0 < p) (hq : w.Converges q) {x : ℕ → α} {f : α → ℝ} (a s : ℝ) {v : ℝ} (hx : ∀ i, f (x i) = a + s*i)
    (hv : a + s * w.mean q = v) : ConditionalMean (bindValue (rows w p q fun i => δᵐ (x i)) (some some)) f v := by
  rw [rows, success]
  exact mean hp hq a s hx hv

/-! Constant factors and empty branches around a program. -/

/-- All integrals of `d` are `c` times those of `e`, those of partial tests as well. -/
def Around (c : ℝ) (d e : Option (D α)) : Prop := ∀ f : α → Option ℝ, probe d f = Value.mul (some c) (probe e f)

def Empty (d : Option (D α)) : Prop := ∀ f : α → Option ℝ, probe d f = some 0

theorem Empty.zero : Empty (zeroValue : Option (D α)) := fun _ => rfl
theorem Empty.scale {d : Option (D α)} {y : Option ℝ} {k : ℝ} (hy : y = some k) (h : Empty d) : Empty (scaleValue y d) := fun f => by
  rw [hy, probe_scale, h f]; exact congrArg some (mul_zero k)

section
variable {c k p' : ℝ} {d e z : Option (D α)}

theorem Around.here (h : d = e) : Around 1 d e := fun f => by
  rw [h]; cases probe e f with
  | none => rfl
  | some v => exact congrArg some (one_mul v).symm
theorem Around.scale {y : Option ℝ} (hy : y = some k) (h : Around c d e) : Around (k * c) (scaleValue y d) e := fun f => by
  rw [hy, probe_scale, h f]; cases probe e f with
  | none => rfl
  | some v => exact congrArg some (mul_assoc k c v).symm
theorem Around.first (h : Around c d e) (hz : Empty z) : Around c (addValue d z) e := fun f => by
  rw [probe_add, h f, hz f]; exact Value.add_zero_right _
theorem Around.second (hz : Empty z) (h : Around c d e) : Around c (addValue z d) e := fun f => by
  rw [probe_add, h f, hz f]; exact Value.add_zero_left _

/-- The factor is one of the weights. -/
theorem probe_rows (hc : c ≠ 0) (hp : c * p = p') (x : ℕ → α) (f : α → Option ℝ) :
    probe (rows w p' q x) f = Value.mul (some c) (probe (rows w p q x) f) := by
  subst hp
  rw [rows, rows, seriesD, seriesD, probe_nat_sum, probe_nat_sum, ← SummationLinearity.scale_nonzero _ hc]
  congr 2
  funext i
  show Value.mul (some (c * p * _)) (f (x i)) = Value.mul (some c) (Value.mul (some (p * _)) (f (x i)))
  cases f (x i) with
  | none => rfl
  | some v => exact congrArg some (by simp only [mul_assoc])

/-- All integrals are the same. -/
def Same (d e : Option (D α)) : Prop := ∀ f : α → Option ℝ, probe d f = probe e f

theorem Same.total (h : Same d e) : TotalEq d e := fun _ => h _
theorem Same.successes {d e : Option (D (D α))} (h : Same d e) : TotalEq (bindValue d (some some)) (bindValue e (some some)) := fun f => by
  have back (d : Option (D (D α))) : probe (bindValue d (some some)) (fun x => some (f x)) = probe d fun x => integrate x fun y => some (f y) := by
    cases d with
    | none => rfl
    | some d => exact integrate_bind d some _
  exact (back d).trans ((h _).trans (back e).symm)

variable {x : ℕ → α}

theorem Around.same (h : Around c d (rows w p q x)) (hc : c ≠ 0) (hp : c * p = p') : Same d (rows w p' q x) :=
  fun f => (h f).trans (probe_rows hc hp x f).symm
theorem Around.total (h : Around c d e) (hc : c ≠ 0) (g : TotalEq e (rows w p q x)) (hp : c * p = p') : TotalEq d (rows w p' q x) :=
  fun f => (h _).trans ((congrArg (Value.mul (some c)) (g f)).trans (probe_rows hc hp x _).symm)
end

/-! Where every index gives the same point, that is the law. -/

theorem constantRaw (hq : w.Converges q) (x : α) {z : ℝ} (hz : p * w.sum q = z) : TotalEq (rows w p q fun _ => x) (some (z •ᵐ δᵐ x)) := fun f => by
  subst hz
  exact probe_series _ (fun _ => x) f ((Weight.hasSum hq).mul_left p |>.mul_right (f x))

theorem constant (hp : 0 < p) (hq : w.Converges q) (x : α) : Normalized (rows w p q fun _ => x) (some (δᵐ x)) := by
  obtain ⟨z, hz, hm, h⟩ := report hp hq fun _ => x
  exact ⟨z, hz, hm, fun f => (h f).trans (probe_series _ (fun _ => x) f (one_mul (f x) ▸ (Weight.unit hq).mul_right (f x)))⟩

theorem markedConstant (hp : 0 < p) (hq : w.Converges q) (x : α) : Normalized (rows w p q fun _ => δᵐ x) (withFailure (some (δᵐ x)) 0) := by
  obtain ⟨z, hz, hm, h⟩ := constant hp hq (δᵐ x)
  refine ⟨z, hz, hm, fun f => (h f).trans ?_⟩
  simp [withFailure, bindValue, bind, addValue, scaleValue, integrate, Value.add, Value.mul]

theorem markedConstantRaw (hq : w.Converges q) (x : α) {z : ℝ} (hz : p * w.sum q = z) :
    TotalEq (rows w p q fun _ => δᵐ x) (withFailure (some (z •ᵐ δᵐ x)) 0) := fun f => by
  refine (constantRaw hq (δᵐ x) hz f).trans ?_
  simp [withFailure, bindValue, bind, addValue, scaleValue, integrate, Value.add, Value.mul]

theorem constantMean (hp : 0 < p) (hq : w.Converges q) (x : α) (f : α → ℝ) {v : ℝ} (h : f x = v) : ConditionalMean (rows w p q fun _ => x) f v :=
  mean hp hq (f x) 0 (fun _ => by rw [zero_mul, add_zero]) (by rw [zero_mul, add_zero, h])

theorem constantIntegral (hq : w.Converges q) (x : α) (f : α → ℝ) {z v : ℝ} (hz : p * w.sum q = z) (h : z * f x = v) :
    RawIntegral (rows w p q fun _ => x) f v := (constantRaw hq x hz f).trans (congrArg some h)

theorem markedConstantMean (hp : 0 < p) (hq : w.Converges q) (x : α) (f : α → ℝ) {v : ℝ} (h : f x = v) :
    ConditionalMean (bindValue (rows w p q fun _ => δᵐ x) (some some)) f v := by
  rw [rows, success]
  exact constantMean hp hq x f h

theorem markedConstantIntegral (hq : w.Converges q) (x : α) (f : α → ℝ) {z v : ℝ} (hz : p * w.sum q = z) (h : z * f x = v) :
    RawIntegral (bindValue (rows w p q fun _ => δᵐ x) (some some)) f v := by
  rw [rows, success]
  exact constantIntegral hq x f hz h

/-- Tuples of numbers that are equal as lists. -/
theorem each {n : ℕ} {u v : Fin n → ℝ} (h : List.ofFn u = List.ofFn v) (i : Fin n) : u i = v i := congrFun (List.ofFn_injective h) i

/-- One term has one point. -/
theorem alone (x : ℕ → α) : TotalEq (rows (.cut 1) p q x) (rows (.cut 1) p q fun _ => x 0) := fun f => by
  show probe _ _ = probe _ _
  rw [rows, rows, seriesD, seriesD, probe_nat_sum, probe_nat_sum]
  congr 2
  funext i
  show some (_ * f (x i)) = some (_ * f (x 0))
  cases i with
  | zero => rfl
  | succ i => simp [Weight.term]

/-! Without normalization the program is its own law. -/

theorem markedMass (hq : w.Converges q) (x : ℕ → α) : massValue (bindValue (rows w p q fun i => δᵐ (x i)) (some some)) = some (p * w.sum q) := by
  rw [rows, success]
  exact mass hq x

/-- An integral from the mean and the mass. -/
theorem raw {d : Option (D α)} {f : α → ℝ} {z m u v : ℝ} (hz : massValue d = some z) (hm : z = m) (h : ConditionalMean d f v) (e : m * v = u) :
    RawIntegral d f u := by
  obtain ⟨z', _, h1, h2⟩ := h
  obtain rfl : z' = z := Option.some.inj (h1.symm.trans hz)
  exact h2.trans (congrArg some (by rw [hm, e]))

/-- No row fails. -/
theorem whole {d : Option (D α)} {x : ℕ → α} (h : TotalEq d (rows w p q x)) (hp : 0 < p) (hq : w.Converges q) : FailureMass d d 0 :=
  have m := h.mass.trans (mass hq x)
  ⟨_, _, m, m, (mul_pos hp (Weight.sum_pos hq)).le, le_rfl, (sub_self _).symm⟩

/-- The probability of the points up to a bound, on an ascending line. -/
theorem lower (hp : 0 < p) (hq : w.Converges q) {x : ℕ → α} {f : α → ℝ} (a s t : ℝ) {S : ℕ → ℝ} (h : Counting.Accumulates S (w.law q)) (hs : 0 < s)
    (hx : ∀ i, f (x i) = a + s*i) : ConditionalMean (rows w p q x) (fun y => if f y ≤ t then 1 else 0) (Counting.lowerRay a s S t) := by
  refine (report hp hq x).mean _ _ (probe_series _ x _ ?_)
  simpa only [hx] using Counting.ray h a s t hs

theorem markedLower (hp : 0 < p) (hq : w.Converges q) {x : ℕ → α} {f : α → ℝ} (a s t : ℝ) {S : ℕ → ℝ} (h : Counting.Accumulates S (w.law q)) (hs : 0 < s)
    (hx : ∀ i, f (x i) = a + s*i) : ConditionalMean (bindValue (rows w p q fun i => δᵐ (x i)) (some some)) (fun y => if f y ≤ t then 1 else 0)
      (Counting.lowerRay a s S t) := by
  rw [rows, success]
  exact lower hp hq a s t h hs hx

theorem geometric_sums (q : ℝ) : Counting.Accumulates (fun n => 1 - q^n) (Weight.geometric.law q) :=
  ⟨by simp, fun n => by simp only [Weight.law]; ring⟩

/-! A program that checks its parameters before it draws an index. They can be
symbolic. The check decides that the factor is positive and the series
converges, and a failed one is the only failure. -/

/-- A choice whose test is known as a proposition. -/
theorem _root_.QSym.Known.whether {c : Option Bool} {a b y z : Option α} {ok : Prop} [Decidable ok] (hc : c = some (decide ok)) (ha : a = y)
    (hb : b = z) : Binding.conditionalValue c a b = if ok then y else z := by
  subst hc ha hb
  by_cases h : ok <;> simp [h, Binding.conditionalValue]

section
variable {ok : Prop} [Decidable ok]

private theorem failed : massValue (bindValue (some (.dirac .zero) : Option (D (D α))) (some some)) = some 0 := rfl

theorem checkedReport (hp : ok → 0 < p) (hq : ok → w.Converges q) (x : ℕ → α) :
    Normalized (if ok then rows w p q (fun i => δᵐ (x i)) else some (.dirac .zero))
      (withFailure (if ok then law w q x else zeroValue) (if ok then 0 else 1)) := by
  by_cases h : ok
  · simp only [h, if_true]
    exact markedReport (hp h) (hq h) x
  · simp only [h, if_false]
    refine ⟨1, one_pos, rfl, fun f => ?_⟩
    simp [withFailure, zeroValue, bindValue, bind, addValue, scaleValue, integrate, Value.add, Value.mul]

theorem checkedShare (hp : ok → 0 < p) (hq : ok → w.Converges q) (x : ℕ → α) :
    FailureShare (if ok then rows w p q (fun i => δᵐ (x i)) else some (.dirac .zero))
      (bindValue (if ok then rows w p q (fun i => δᵐ (x i)) else some (.dirac .zero)) (some some)) (if ok then 0 else 1) := by
  by_cases h : ok
  · simp only [h, if_true]
    have hz := mul_pos (hp h) (Weight.sum_pos (hq h))
    exact ⟨_, _, mass (hq h) _, markedMass (hq h) x, hz.le, le_rfl, by rw [if_neg hz.ne', div_self hz.ne', sub_self]⟩
  · simp only [h, if_false]
    exact ⟨1, 0, rfl, failed, le_rfl, zero_le_one, by norm_num⟩

theorem checkedMean (hp : ok → 0 < p) (hq : ok → w.Converges q) {x : ℕ → α} {f : α → ℝ} (a s : ℝ) {v : ℝ} (hx : ∀ i, f (x i) = a + s*i)
    (hv : a + s * w.mean q = v) (hold : (if ok then (0 : ℝ) else 1) = 0) :
    ConditionalMean (bindValue (if ok then rows w p q (fun i => δᵐ (x i)) else some (.dirac .zero)) (some some)) f v := by
  by_cases h : ok
  · simp only [h, if_true]
    exact markedMean (hp h) (hq h) a s hx hv
  · simp [h] at hold
end

/-! Geometric fixed points. A recursive call that comes back goes through maps
that are affine in the number that it returns. -/

/-- A value that is known by the real that it embeds into. -/
def At (v : OrbitView α) (e : Option α) (r : ℝ) : Prop := ∃ z, e = some z ∧ v.embed z = r

theorem At.real {e : Option ℝ} {r : ℝ} (h : e = some r) : At OrbitView.real e r := ⟨r, h, rfl⟩

/-- A program that takes every point `y` to a point, at `t * y + c`. -/
structure Returns (v : OrbitView α) (push : D α → Option (D α)) (t c : ℝ) : Prop where
  transport : Transport fun d : Option (D α) => d.bind push
  move : ∀ y, ∃ z, push (.dirac y) = some (.dirac z) ∧ v.embed z = t * v.embed y + c

theorem Returns.here (v : OrbitView α) : Returns v some 1 0 :=
  ⟨transport_return, fun y => ⟨y, rfl, by rw [one_mul, add_zero]⟩⟩

private theorem next {v : OrbitView α} {push : D α → Option (D α)} {t c s e : ℝ} (h : Returns v push t c)
    {g : α → Option α} (hg : ∀ y, At v (g y) (s * v.embed y + e)) (y : α) :
    ∃ z z', push (.dirac y) = some (.dirac z) ∧ diracValue (g z) = some (.dirac z') ∧ v.embed z' = s * t * v.embed y + (s * c + e) := by
  obtain ⟨z, h1, h2⟩ := h.move y
  obtain ⟨z', h3, h4⟩ := hg z
  exact ⟨z, z', h1, by rw [h3]; rfl, by rw [h4, h2]; ring⟩

theorem Returns.bind {v : OrbitView α} {push : D α → Option (D α)} {t c s e : ℝ} (h : Returns v push t c)
    {g : α → Option α} (hg : ∀ y, At v (g y) (s * v.embed y + e)) :
    Returns v (fun d => bindValue (push d) (some fun y => diracValue (g y))) (s * t) (s * c + e) := by
  refine ⟨transport_bind _ h.transport, fun y => ?_⟩
  obtain ⟨z, z', h1, h2, h3⟩ := next h hg y
  exact ⟨z', by rw [h1]; exact h2, h3⟩

theorem Returns.realBind {push : D ℝ → Option (D ℝ)} {t c s e : ℝ} (h : Returns .real push t c)
    {g : ℝ → Option ℝ} (hg : ∀ y, At .real (g y) (s * y + e)) :
    Returns .real (fun d => GraphFibre.realBindValue (push d) (some fun y => diracValue (g y))) (s * t) (s * c + e) := by
  refine ⟨transport_real_bind _ h.transport, fun y => ?_⟩
  obtain ⟨z, z', h1, h2, h3⟩ := next h hg y
  exact ⟨z', by rw [h1, real_bind_point]; exact h2, h3⟩

/-- The points of a series are those that the numbers embed. -/
theorem decoded {v : OrbitView α} {d : Option (D α)} {x : ℕ → ℝ} (h : GeometricImage d v x p q) {y : ℕ → α}
    (hy : ∀ i, v.embed (y i) = x i) : TotalEq d (rows .geometric p q y) := by
  intro f
  refine (h.law f).trans ?_
  have e (i : ℕ) : v.read (x i) = y i := by rw [← hy, v.recover]
  simp only [rows, Weight.term, e]

/-- A program that returns `seed` or calls itself, and moves what comes back. -/
theorem returned {v : OrbitView α} {push : D α → Option (D α)} {t c t' c' : ℝ} (ret : Returns v push t' c') (ht : t' = t) (hc : c' = c)
    {P Q : Option ℝ} {seed : Option α} {r : ℝ} (hP : P = some p) (hQ : Q = some q) (hp : 0 ≤ p) (hq : 0 ≤ q) (hs : At v seed r)
    (x : ℕ → ℝ) (first : r = x 0) (step : ∀ i, x (i+1) = t * x i + c) :
    GeometricImage (fixedValue (some fun d => addValue (scaleValue P (diracValue seed)) (scaleValue Q (push d)))) v x p q := by
  subst hP hQ ht hc
  obtain ⟨z, rfl, hz⟩ := hs
  refine geometric_image v x p q hp hq (seed := z) (fun _ => rfl) ret.transport (hz.trans first) fun i u hu => ?_
  obtain ⟨u', h1, h2⟩ := ret.move u
  exact ⟨u', h1, by rw [h2, hu, step]⟩

/-- A program that returns a number which is affine in its argument, or calls
itself with an argument that is affine in it. -/
theorem called {ι : Type} {v : OrbitView α} {w : OrbitView ι} {P Q : Option ℝ} {E : ι → Option α} {S : ι → Option ι} {X : Option ι}
    {u b s r m t c : ℝ} (hP : P = some p) (hQ : Q = some q) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hE : ∀ y, At v (E y) (u * w.embed y + b)) (hS : ∀ y, At w (S y) (s * w.embed y + r)) (hX : At w X m)
    (ht : s = t) (hc : u * r + (1 - s) * b = c)
    (x : ℕ → ℝ) (first : u * m + b = x 0) (step : ∀ i, x (i+1) = t * x i + c) :
    GeometricImage ((functionValue (some fun k => some fun y => addValue (scaleValue P (diracValue (E y)))
      (scaleValue Q ((some k).bind fun f => (S y).bind f)))).bind fun f => X.bind f) v x p q := by
  subst hP hQ ht hc
  obtain ⟨start, rfl, hstart⟩ := hX
  choose point hpoint using hE
  choose next hnext using hS
  refine geometric_kernel_image v x p q hp hq (start := start) (step := next) (point := point) (fun k => ?_) ?_ fun i z hz => ?_
  · refine congrArg some (funext fun z => ?_)
    rw [(hpoint z).1, (hnext z).1]
    rfl
  · rw [(hpoint start).2, hstart, first]
  · rw [step, ← hz, (hpoint _).2, (hpoint _).2, (hnext _).2]
    ring

theorem line_step (a k : ℝ) (i : ℕ) : a + k * ((i+1 : ℕ) : ℝ) = 1 * (a + k*i) + k := by push_cast; ring
theorem power_step {a c : ℝ} (k t : ℝ) (h : t * a + c = a) (i : ℕ) : a + k * t^(i+1) = t * (a + k * t^i) + c := by
  rw [pow_succ]; linear_combination -h

/-- The mean of a power of the index. It needs a convergence of its own. -/
theorem powerMean (hp : 0 < p) (hq : Weight.geometric.Converges q) {x : ℕ → α} {f : α → ℝ} (a k t : ℝ) {v : ℝ} (least : -1 < q*t) (most : q*t < 1)
    (hx : ∀ i, f (x i) = a + k*t^i) (hv : a + (1-q)*k/(1-q*t) = v) : ConditionalMean (rows .geometric p q x) f v :=
  geometric_power_mean (x := x) (fun _ => rfl) hp hq.1 hq.2 a k t (abs_lt.2 ⟨least, most⟩) hx hv

/-! Orbits of two points. -/

private theorem pairing {v : OrbitView α} {d : Option (D α)} {x : ℕ → ℝ} (h : GeometricImage d v x p q) {y z : α} {a b : ℝ}
    (hs : ∀ f : α → ℝ, HasSum (fun i => p * q^i * f (v.read (x i))) (a * f y + b * f z)) :
    TotalEq d (some (a •ᵐ δᵐ y +ᵐ b •ᵐ δᵐ z)) := fun f => (h.law f).trans (probe_series _ _ f (hs f))

/-- All numbers behind the first one are the same. -/
theorem resting {v : OrbitView α} {d : Option (D α)} {c k a b : ℝ} (h : GeometricImage d v (fun i => c + k * 0^i) p q)
    (hq : Weight.geometric.Converges q) {y z : α} (hy : v.embed y = c + k) (hz : v.embed z = c) (ha : p = a) (hb : p * q * (1-q)⁻¹ = b) :
    TotalEq d (some (a •ᵐ δᵐ y +ᵐ b •ᵐ δᵐ z)) := by
  subst ha hb
  refine pairing h fun f => ?_
  have e0 : v.read (c + k * 0^0) = y := by rw [pow_zero, mul_one, ← hy, v.recover]
  have e (i : ℕ) : v.read (c + k * 0^(i+1)) = z := by rw [pow_succ, mul_zero, mul_zero, add_zero, ← hz, v.recover]
  rw [← hasSum_nat_add_iff' 1, Finset.sum_range_one, e0, pow_zero, mul_one, add_sub_cancel_left]
  have s := (hasSum_geometric_of_lt_one hq.1 hq.2).mul_left (p * q * f z)
  rw [show p * q * f z * (1-q)⁻¹ = p * q * (1-q)⁻¹ * f z by ring] at s
  exact s.congr_fun fun i => by rw [e, pow_succ]; ring

/-- The numbers alternate between two. -/
theorem alternating {v : OrbitView α} {d : Option (D α)} {c k a b : ℝ} (h : GeometricImage d v (fun i => c + k * (-1)^i) p q)
    (hq : Weight.geometric.Converges q) {y z : α} (hy : v.embed y = c + k) (hz : v.embed z = c - k) (ha : p * (1-q^2)⁻¹ = a)
    (hb : p * q * (1-q^2)⁻¹ = b) : TotalEq d (some (a •ᵐ δᵐ y +ᵐ b •ᵐ δᵐ z)) := by
  subst ha hb
  refine pairing h fun f => ?_
  have g := hasSum_geometric_of_lt_one (sq_nonneg q) (pow_lt_one₀ hq.1 hq.2 two_ne_zero)
  have e0 (i : ℕ) : v.read (c + k * (-1)^(2*i)) = y := by rw [pow_mul, neg_one_sq, one_pow, mul_one, ← hy, v.recover]
  have e1 (i : ℕ) : v.read (c + k * (-1)^(2*i+1)) = z := by
    rw [pow_succ, pow_mul, neg_one_sq, one_pow, one_mul, mul_neg_one, ← sub_eq_add_neg, ← hz, v.recover]
  refine HasSum.even_add_odd ?_ ?_
  · have s := g.mul_left (p * f y)
    rw [show p * f y * (1-q^2)⁻¹ = p * (1-q^2)⁻¹ * f y by ring] at s
    exact s.congr_fun fun i => by rw [e0, pow_mul]; ring
  · have s := g.mul_left (p * q * f z)
    rw [show p * q * f z * (1-q^2)⁻¹ = p * q * (1-q^2)⁻¹ * f z by ring] at s
    exact s.congr_fun fun i => by rw [e1, pow_succ, pow_mul]; ring

theorem pair_mass {d : Option (D α)} {a b z : ℝ} {x y : α} (h : TotalEq d (some (a •ᵐ δᵐ x +ᵐ b •ᵐ δᵐ y))) (hz : a + b = z) : massValue d = some z := by
  rw [h.mass, ← hz]
  show some (a * 1 + b * 1) = _
  rw [mul_one, mul_one]

theorem pairReport {d : Option (D α)} {a b z u w : ℝ} {x y : α} (h : TotalEq d (some (a •ᵐ δᵐ x +ᵐ b •ᵐ δᵐ y))) (hz : a + b = z) (pos : 0 < z)
    (hu : a = z * u) (hw : b = z * w) : Normalized d (some (u •ᵐ δᵐ x +ᵐ w •ᵐ δᵐ y)) := by
  refine ⟨z, pos, pair_mass h hz, fun f => ?_⟩
  change probe _ _ = some (u * f x + w * f y)
  rw [probe_scale, show probe d (fun x => some (f x)) = some (a * f x + b * f y) from h f]
  show some (z⁻¹ * (a * f x + b * f y)) = _
  rw [hu, hw, mul_assoc, mul_assoc, ← mul_add, inv_mul_cancel_left₀ pos.ne']

theorem pairIntegral {d : Option (D α)} {a b v : ℝ} {x y : α} {f : α → ℝ} (h : TotalEq d (some (a •ᵐ δᵐ x +ᵐ b •ᵐ δᵐ y)))
    (hv : a * f x + b * f y = v) : RawIntegral d f v := (h f).trans (congrArg some hv)

theorem pairMean {d : Option (D α)} {a b z v : ℝ} {x y : α} {f : α → ℝ} (h : TotalEq d (some (a •ᵐ δᵐ x +ᵐ b •ᵐ δᵐ y))) (hz : a + b = z) (pos : 0 < z)
    (hv : a * f x + b * f y = z * v) : ConditionalMean d f v := ⟨z, pos, pair_mass h hz, pairIntegral h hv⟩

theorem pairWhole {d : Option (D α)} {a b z : ℝ} {x y : α} (h : TotalEq d (some (a •ᵐ δᵐ x +ᵐ b •ᵐ δᵐ y))) (hz : a + b = z) (pos : 0 < z) :
    FailureMass d d 0 := Reported.wholeMass (pair_mass h hz) pos.le

/-- Products of exponentials. -/
theorem exp_join {a b s : ℝ} (h : a + b = s) : Real.exp a * Real.exp b = Real.exp s := by rw [← h, Real.exp_add]
theorem exp_cancel {a b : ℝ} (h : a + b = 0) : Real.exp a * Real.exp b = 1 := by rw [← Real.exp_add, h, Real.exp_zero]
theorem exp_after {a r s t : ℝ} (h : r = Real.exp s) (e : a + s = t) : Real.exp a * r = Real.exp t := by rw [h, ← Real.exp_add, e]
theorem exp_behind {a r s t : ℝ} (h : r = Real.exp s) (e : s - a = t) : (Real.exp a)⁻¹ * r = Real.exp t := by
  rw [h, ← Real.exp_neg, ← Real.exp_add, neg_add_eq_sub, e]

#qsym_check_axioms resting
#qsym_check_axioms alternating
#qsym_check_axioms pairReport
#qsym_check_axioms pairMean
#qsym_check_axioms returned
#qsym_check_axioms called
#qsym_check_axioms powerMean
#qsym_check_axioms report
#qsym_check_axioms markedReport
#qsym_check_axioms first
#qsym_check_axioms markedFirst
#qsym_check_axioms mean
#qsym_check_axioms markedMean
#qsym_check_axioms checkedReport
#qsym_check_axioms checkedShare
#qsym_check_axioms checkedMean
#qsym_check_axioms raw
#qsym_check_axioms whole
#qsym_check_axioms lower
#qsym_check_axioms markedLower
end QSym.Distribution.Series
