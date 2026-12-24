import QSym.SeriesData
import Mathlib.RingTheory.PowerSeries.Basic

/-! Programs that draw several independent indices, each with the weights of a
power series, and return the point that their sum selects. The law is that of
one index, whose weights are the sums of products over the antidiagonals. If
the series over this index has a value for a test, the terms can be summed in
any order, and the program has this value, too. The converse fails for tests
that change sign, where the sum over the last index can cancel what keeps the
series from converging. -/
noncomputable section
namespace QSym.Distribution

/-- Every test that the reported law integrates, its mass among them, has the
same integral under the source. The source can have values for more tests. -/
def CountableEq (d b : Option (D α)) : Prop :=
  Value.Defined (massValue b) ∧ ∀ (f : α → ℝ) (z : ℝ),
    Atomic.probe b (fun x => some (f x)) = some z → Atomic.probe d (fun x => some (f x)) = some z

/-- The same for the source conditioned on survival. -/
def CountableNormalized (d b : Option (D α)) : Prop :=
  ∃ z : ℝ, 0 < z ∧ massValue d = some z ∧ CountableEq (scaleValue (some z⁻¹) d) b

/-- For a source whose integrals are those of another one. -/
theorem CountableEq.source {a d b : Option (D α)} (h : TotalEq a d) (g : CountableEq d b) : CountableEq a b :=
  ⟨g.1, fun f z hz => (h f).trans (g.2 f z hz)⟩
theorem CountableNormalized.source {a d b : Option (D α)} (h : TotalEq a d) (g : CountableNormalized d b) : CountableNormalized a b := by
  obtain ⟨z, hz, hm, g⟩ := g
  refine ⟨z, hz, h.mass.trans hm, g.source fun f => ?_⟩
  have e := congrArg (Value.mul (some z⁻¹)) (h f)
  exact (Atomic.probe_scale _ _ _).trans (e.trans (Atomic.probe_scale _ _ _).symm)

namespace Count
open Atomic Series
open Finset (antidiagonal)

/-! What a report on one index says of a program that sums several. -/

/-- `d` integrates every test that `b` integrates, to the same number. -/
def Extends (d b : Option (D α)) : Prop := ∀ (f : α → Option ℝ) (z : ℝ), probe b f = some z → probe d f = some z

section
variable {d e b : Option (D α)} {w : Weight} {p q : ℝ} {x : ℕ → α}

theorem transfer_normalized (h : Extends d e) (g : Normalized e b) : CountableNormalized d b := by
  have one := g.mass_one
  obtain ⟨z, hz, hm, t⟩ := g
  refine ⟨z, hz, h _ _ hm, ⟨1, one⟩, fun f y hy => ?_⟩
  have s : probe (scaleValue (some z⁻¹) e) (fun x => some (f x)) = some y := (t f).trans hy
  rw [probe_scale] at s ⊢
  cases he : probe e (fun x => some (f x)) with
  | none => rw [he] at s; cases s
  | some v => rw [h _ v he, ← he]; exact s

theorem transfer_raw (h : Extends d (rows w p q x)) (hq : w.Converges q) (g : TotalEq (rows w p q x) b) : CountableEq d b :=
  ⟨⟨_, g.mass.symm.trans (mass hq x)⟩, fun f y hy => h _ y ((g f).trans hy)⟩

theorem transfer_mean (h : Extends d e) {f : α → ℝ} {v : ℝ} (g : ConditionalMean e f v) : ConditionalMean d f v := by
  obtain ⟨z, hz, hm, hv⟩ := g
  exact ⟨z, hz, h _ _ hm, h _ _ hv⟩

theorem transfer_integral (h : Extends d e) {f : α → ℝ} {v : ℝ} (g : RawIntegral e f v) : RawIntegral d f v := h _ _ g

theorem whole (h : Extends d (rows w p q x)) (hp : 0 < p) (hq : w.Converges q) : FailureMass d d 0 :=
  Reported.wholeMass (h _ _ (mass hq x)) (mul_pos hp (Weight.sum_pos hq)).le

private theorem project (d : Option (D (D α))) (f : α → Option ℝ) :
    probe (bindValue d (some some)) f = probe d (fun x => integrate x f) := by
  cases d with
  | none => rfl
  | some d => exact integrate_bind d some f

theorem Extends.successes {d e : Option (D (D α))} (h : Extends d e) : Extends (bindValue d (some some)) (bindValue e (some some)) :=
  fun f z hz => by rw [project] at hz ⊢; exact h _ z hz

/-- A program with a constant factor and empty branches around it. -/
theorem _root_.QSym.Distribution.Series.Around.extends {c p' : ℝ} (h : Around c d e) (hc : c ≠ 0) (g : Extends e (rows w p q x)) (hp : c * p = p') :
    Extends d (rows w p' q x) := fun f z hz => by
  rw [probe_rows hc hp] at hz
  rw [h f]
  cases hv : probe (rows w p q x) f with
  | none => rw [hv] at hz; cases hz
  | some v => rw [g f v hv, ← hv]; exact hz
end

variable {d e b : Option (D α)}

/-! Sums over the antidiagonals. -/

private theorem summed_some {f : ℕ → Option ℝ} {z : ℝ} (h : Summation.value norm (some f) = some z) :
    ∃ g : ℕ → ℝ, (∀ n, f n = some (g n)) ∧ Summable (fun n => ‖g n‖) ∧ HasSum g z := by
  classical
  simp only [Summation.value, Option.some_bind] at h
  split_ifs at h with c
  obtain ⟨c1, c2, c3⟩ := c
  refine ⟨fun n => (f n).getD 0, fun n => ?_, c2, Option.some.inj h ▸ c3.hasSum⟩
  cases hf : f n with
  | none => have := c1 n; simp [hf] at this
  | some a => simp only [hf, Option.getD_some]

private theorem diagonals {h : ℕ × ℕ → ℝ} (hs : Summable h) : HasSum (fun n => ∑ ij ∈ antidiagonal n, h ij) (∑' ij, h ij) := by
  rw [← Finset.sigmaAntidiagonalEquivProd.tsum_eq h]
  refine ((Finset.sigmaAntidiagonalEquivProd.summable_iff.mpr hs).hasSum).sigma fun n => ?_
  rw [← Finset.sum_finset_coe]
  exact hasSum_fintype _

/-- An index that is added to one with the weights `w`. -/
theorem join {u w v : ℕ → ℝ} (hu : ∀ i, 0 < u i) (hw : ∀ i, 0 ≤ w i) (h : ∀ n, ∑ ij ∈ antidiagonal n, u ij.1 * w ij.2 = v n)
    {x : ℕ → α} {d : ℕ → Option (D α)} (rest : ∀ i, Extends (d i) (seriesD fun j => w j •ᵐ δᵐ (x (i+j)))) :
    Extends (sumNatValue (some fun i => scaleValue (some (u i)) (d i))) (seriesD fun n => v n •ᵐ δᵐ (x n)) := by
  intro f z hz
  rw [seriesD, probe_nat_sum] at hz
  obtain ⟨g, hg, ha, hs⟩ := summed_some hz
  have point : ∀ n, ∃ t, f (x n) = some t ∧ v n * t = g n := fun n => by
    have e : Value.mul (some (v n)) (f (x n)) = some (g n) := hg n
    cases hf : f (x n) with
    | none => rw [hf] at e; cases e
    | some t => rw [hf] at e; exact ⟨t, rfl, Option.some.inj e⟩
  choose t ht hv using point
  let r := fun ij : ℕ × ℕ => u ij.1 * w ij.2 * t (ij.1 + ij.2)
  have col : ∀ n, ∑ ij ∈ antidiagonal n, r ij = g n := fun n => by
    rw [← hv, ← h, Finset.sum_mul]
    exact Finset.sum_congr rfl fun ij hij => by simp only [r, Finset.mem_antidiagonal.1 hij]
  have size : ∀ n, ∑ ij ∈ antidiagonal n, ‖r ij‖ = ‖g n‖ := fun n => by
    rw [← hv, norm_mul, ← h, Real.norm_of_nonneg (Finset.sum_nonneg fun ij _ => mul_nonneg (hu _).le (hw _)), Finset.sum_mul]
    refine Finset.sum_congr rfl fun ij hij => ?_
    simp only [r, Finset.mem_antidiagonal.1 hij, norm_mul, Real.norm_of_nonneg (hu _).le, Real.norm_of_nonneg (hw _)]
  have joint : Summable r := by
    refine Summable.of_norm ?_
    rw [← Finset.sigmaAntidiagonalEquivProd.summable_iff]
    refine (summable_sigma_of_nonneg fun _ => norm_nonneg _).2 ⟨fun n => (hasSum_fintype _).summable, ?_⟩
    refine ha.congr fun n => ?_
    rw [tsum_fintype, ← size n, ← Finset.sum_finset_coe]
    rfl
  have total : HasSum r z := by
    have s := diagonals joint
    simp only [col] at s
    exact hs.unique s ▸ joint.hasSum
  rw [probe_nat_sum]
  have rows := total.prod_fiberwise fun i => (joint.prod_factor i).hasSum
  refine Summation.of_hasSum _ _ _ _ (fun i => ?_) rows.summable.norm rows
  have s : Summable fun j => w j * t (i+j) := ((joint.prod_factor i).mul_left (u i)⁻¹).congr fun j => by
    simp only [r]; rw [mul_assoc, inv_mul_cancel_left₀ (hu i).ne']
  rw [probe_scale, rest i f (∑' j, w j * t (i+j)) ?_]
  · show some (u i * _) = _
    rw [← tsum_mul_left]
    simp only [r, mul_assoc]
  · rw [seriesD, probe_nat_sum]
    refine Summation.of_hasSum _ _ _ _ (fun j => ?_) s.norm s.hasSum
    show Value.mul (some (w j)) (f (x (i+j))) = _
    rw [ht]; rfl

/-! The program as data. -/

/-- An index with the weights `p·c(i)·qⁱ`. -/
structure Draw where
  weight : Weight
  p : ℝ
  q : ℝ

def Draw.at (d : Draw) (i : ℕ) : ℝ := d.p * d.weight.term (d.q^i) i

/-- The program that draws the indices of a list and one more, and returns the
point of their sum. -/
def run (last : Draw) : List Draw → (ℕ → α) → Option (D α)
  | [], x => rows last.weight last.p last.q x
  | d :: ds, x => sumNatValue (some fun i => scaleValue (some (d.at i)) (run last ds fun j => x (i+j)))

/-- The weights of the sum. -/
def sums (last : Draw) : List Draw → ℕ → ℝ
  | [] => last.at
  | d :: ds => fun n => ∑ ij ∈ antidiagonal n, d.at ij.1 * sums last ds ij.2

/-- What a property says of all of them. -/
def All (P : Draw → Prop) (last : Draw) : List Draw → Prop
  | [] => P last
  | d :: ds => P d ∧ All P last ds

theorem All.imp {P Q : Draw → Prop} {last : Draw} (h : ∀ d, P d → Q d) : ∀ {ds : List Draw}, All P last ds → All Q last ds
  | [], a => h _ a
  | _ :: _, a => ⟨h _ a.1, a.2.imp h⟩

variable {last f : Draw} {ds : List Draw} {x : ℕ → α}

theorem inner {X : ℕ → Option ℝ} {z : ℕ → ℝ} {e : ℕ → Option (D α)} (hX : ∀ i, X i = some (last.p * last.weight.term (z i) i))
    (hz : ∀ i, last.q ^ i = z i) (he : ∀ i, e i = some (δᵐ (x i))) :
    sumNatValue (some fun i => scaleValue (X i) (e i)) = run last [] x :=
  Known.series fun i => row last.weight last.p last.q i (hX i) (hz i) (he i)

theorem outer {X : ℕ → Option ℝ} {z : ℕ → ℝ} {e : ℕ → Option (D α)} (hX : ∀ i, X i = some (f.p * f.weight.term (z i) i))
    (hz : ∀ i, f.q ^ i = z i) (he : ∀ i, e i = run last ds fun j => x (i+j)) :
    sumNatValue (some fun i => scaleValue (X i) (e i)) = run last (f :: ds) x :=
  Known.summed fun i => by rw [hX, ← hz, he]; rfl

/-- The point of a sum of indices, by the line on which the points lie. -/
theorem point {v : α → ℝ} (hv : Function.Injective v) {a s : ℝ} (hx : ∀ n : ℕ, v (x n) = a + s * n) {n : ℕ} {t r : ℝ} (hn : (n : ℝ) = t)
    {y : Option α} (hy : Known.Reads v y r) (h : r = a + s * t) : y = some (x n) :=
  Known.exactly hv hy (hx n) (h.trans (by rw [hn]))
theorem plus (i : ℕ) {n : ℕ} {t : ℝ} (h : (n : ℝ) = t) : ((i + n : ℕ) : ℝ) = i + t := by rw [Nat.cast_add, h]

/-- The orders of the series that are inverse powers of `1 - q`. -/
def order : Weight → ℝ
  | .geometric => 1
  | .next => 2
  | .pascal k => k + 1
  | .rising r => r
  | _ => 0

/-- Such a series. -/
def Shaped : Weight → Prop
  | .rising r => 0 < r
  | .geometric | .next | .pascal _ => True
  | _ => False

private theorem coeff_column (k i : ℕ) : Rising.coeff (k+1) i = ((i+k).choose k : ℝ) := by
  have h := rising_choose k i
  push_cast at h
  exact h

theorem term_order {w : Weight} (h : Shaped w) (z : ℝ) (i : ℕ) : w.term z i = Rising.coeff (order w) i * z := by
  cases w with
  | geometric => simp only [Weight.term, order]; rw [← zero_add (1:ℝ), ← Nat.cast_zero, coeff_column]; simp
  | next => simp only [Weight.term, order]; rw [← one_add_one_eq_two]; have c := coeff_column 1 i; push_cast at c; rw [c]; simp
  | pascal k => simp only [Weight.term, order]; rw [coeff_column]
  | rising r => rfl
  | factorial => exact h.elim
  | cut n => exact h.elim
  | known u m => exact h.elim

/-! From the program to the series. -/

theorem sums_nonneg : ∀ {ds : List Draw}, All (fun d => ∀ i, 0 < d.at i) last ds → ∀ n, 0 ≤ sums last ds n
  | [], h, n => (h n).le
  | _ :: _, h, _ => Finset.sum_nonneg fun _ _ => mul_nonneg (h.1 _).le (sums_nonneg h.2 _)

theorem extends_run (h : All (fun d => ∀ i, 0 < d.at i) last ds) (x : ℕ → α) :
    Extends (run last ds x) (seriesD fun n => sums last ds n •ᵐ δᵐ (x n)) := by
  induction ds generalizing x with
  | nil => exact fun _ _ h => h
  | cons d ds ih => exact join h.1 (sums_nonneg h.2) (fun _ => rfl) fun i => ih h.2 _

theorem of_sums (h : All (fun d => ∀ i, 0 < d.at i) last ds) {w : Weight} {P q : ℝ} (e : ∀ n, sums last ds n = P * w.term (q^n) n) (x : ℕ → α) :
    Extends (run last ds x) (rows w P q x) := by
  have a := extends_run h x
  simp only [e] at a
  exact a

/-- The product of the factors, the sum of the rates and that of the orders. -/
def factors (last : Draw) : List Draw → ℝ
  | [] => last.p
  | d :: ds => d.p * factors last ds
def rates (last : Draw) : List Draw → ℝ
  | [] => last.q
  | d :: ds => d.q + rates last ds
def orders (last : Draw) : List Draw → ℝ
  | [] => order last.weight
  | d :: ds => order d.weight + orders last ds

/-! Poisson weights: the rates add up. -/

def Draw.Poisson (d : Draw) : Prop := d.weight = .factorial ∧ 0 < d.p ∧ 0 < d.q

private theorem binomial (q r : ℝ) (n : ℕ) :
    ∑ ij ∈ antidiagonal n, q^ij.1 / (ij.1.factorial : ℝ) * (r^ij.2 / (ij.2.factorial : ℝ)) = (q+r)^n / (n.factorial : ℝ) := by
  rw [(Commute.all q r).add_pow' n, Finset.sum_div]
  refine Finset.sum_congr rfl ?_
  rintro ⟨i,j⟩ hij
  obtain rfl : i+j = n := Finset.mem_antidiagonal.mp hij
  have hc : (((i+j).choose i : ℕ) : ℝ) * j.factorial * i.factorial = (i+j).factorial := by
    rw [Nat.add_comm i j]
    exact_mod_cast Nat.add_choose_mul_factorial_mul_factorial j i
  have hi := Nat.cast_ne_zero (R := ℝ).2 (Nat.factorial_ne_zero i)
  have hj := Nat.cast_ne_zero (R := ℝ).2 (Nat.factorial_ne_zero j)
  have hn := Nat.cast_ne_zero (R := ℝ).2 (Nat.factorial_ne_zero (i+j))
  rw [nsmul_eq_mul]
  dsimp only
  rw [div_mul_div_comm, div_eq_div_iff (mul_ne_zero hi hj) hn, ← hc]
  ring

theorem poisson (h : All Draw.Poisson last ds) {P Q : ℝ} (hP : factors last ds = P) (hQ : rates last ds = Q) (x : ℕ → α) :
    Extends (run last ds x) (rows .factorial P Q x) := by
  have pos (d : Draw) (h : d.Poisson) (i : ℕ) : 0 < d.at i := by
    obtain ⟨w, p, q⟩ := h
    simp only [Draw.at, w, Weight.term]
    positivity
  subst hP hQ
  refine of_sums (h.imp pos) ?_ x
  clear x pos
  intro n
  induction ds generalizing n with
  | nil => simp only [sums, Draw.at, factors, rates, h.1]
  | cons d ds ih =>
    simp only [sums, ih h.2, Draw.at, h.1.1, factors, rates, Weight.term]
    rw [← binomial, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring

/-! Series that are inverse powers of `1 - q` for the same `q`: the orders add up. -/

def Draw.Rising (q : ℝ) (d : Draw) : Prop := d.q = q ∧ Shaped d.weight ∧ 0 < d.p

private theorem order_pos {w : Weight} (h : Shaped w) : 0 < order w := by
  cases w with
  | geometric => exact one_pos
  | next => exact two_pos
  | pascal k => exact Nat.cast_add_one_pos k
  | rising r => exact h
  | factorial => exact h.elim
  | cut n => exact h.elim
  | known u m => exact h.elim

private theorem at_pos {d : Draw} (h : Shaped d.weight) (hp : 0 < d.p) (hq : 0 < d.q) (i : ℕ) : 0 < d.at i := by
  have o := order_pos h
  rw [Draw.at, term_order h]
  exact mul_pos hp (mul_pos (Finset.prod_pos fun j _ => by positivity) (pow_pos hq i))

theorem rising {w : Weight} (hw : Shaped w) {q : ℝ} (hq : 0 < q) (h : All (Draw.Rising q) last ds) {P : ℝ} (hP : factors last ds = P)
    (hw' : orders last ds = order w) (x : ℕ → α) : Extends (run last ds x) (rows w P q x) := by
  subst hP
  refine of_sums (h.imp fun d ⟨e, s, p⟩ => at_pos s p (e ▸ hq)) ?_ x
  intro n
  rw [term_order hw, ← hw']
  clear x hw hw' w
  induction ds generalizing n with
  | nil => simp only [sums, Draw.at, factors, orders, h.1, term_order h.2.1]
  | cons d ds ih =>
    simp only [sums, ih h.2, Draw.at, h.1.1, factors, orders, term_order h.1.2.1]
    rw [Rising.coeff_add, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun ij hij => by rw [← Finset.mem_antidiagonal.1 hij, pow_add]; ring

/-! Several rates. The weights are given by an expression in the index and the
powers of the rates. That it has the poles of the program is one computation
on it, and on those for the sums from the other draws on. -/
section Poles
open PowerSeries

private def series (u : ℕ → ℝ) : PowerSeries ℝ := PowerSeries.mk u
private def pole (q : ℝ) : PowerSeries ℝ := 1 - PowerSeries.C ℝ q * X

private theorem series_mul (u w : ℕ → ℝ) : series (fun n => ∑ ij ∈ antidiagonal n, u ij.1 * w ij.2) = series u * series w := by
  ext n
  simp only [series, coeff_mul, coeff_mk]

private theorem series_pole {v w : ℕ → ℝ} {q : ℝ} (h0 : v 0 = w 0) (h : ∀ n, v (n+1) = q * v n + w (n+1)) : series v * pole q = series w := by
  ext n
  rw [pole, mul_sub, mul_one, map_sub, mul_comm (PowerSeries.C ℝ q), ← mul_assoc, coeff_mul_C]
  cases n with
  | zero => simp only [series, coeff_zero_mul_X, coeff_mk, zero_mul, sub_zero, h0]
  | succ n => simp only [series, coeff_succ_mul_X, coeff_mk, h]; ring

private theorem pole_unit (q : ℝ) : series (fun n => q^n) * pole q = 1 := by
  rw [series_pole (w := fun n => if n = 0 then 1 else 0) (by simp) (fun n => by simp [pow_succ, mul_comm])]
  ext n
  simp only [series, coeff_mk, coeff_one]

/-- How often the pole `1/q` occurs. -/
def size : Weight → ℕ
  | .geometric => 1
  | .next => 2
  | .pascal k => k + 1
  | _ => 0

/-- A geometric series, or a product of several. -/
def Whole : Weight → Prop
  | .geometric | .next | .pascal _ => True
  | _ => False

def Draw.Geometric (d : Draw) : Prop := Whole d.weight ∧ 0 < d.p ∧ 0 < d.q

private theorem coeff_poles (s : ℕ) (q : ℝ) : series (fun n => Rising.coeff (s+1) n * q^n) * pole q ^ (s+1) = 1 := by
  have one : (fun n => Rising.coeff 1 n * q^n) = fun n => q^n := funext fun n => by
    have h := coeff_column 0 n
    rw [Nat.cast_zero, zero_add] at h
    rw [h, add_zero, Nat.choose_zero_right, Nat.cast_one, one_mul]
  induction s with
  | zero => rw [Nat.cast_zero, zero_add, zero_add, pow_one, one, pole_unit]
  | succ s ih =>
    have e : (fun n => Rising.coeff (((s+1 : ℕ) : ℝ)+1) n * q^n) =
        fun n => ∑ ij ∈ antidiagonal n, (Rising.coeff (s+1) ij.1 * q^ij.1) * (Rising.coeff 1 ij.2 * q^ij.2) := funext fun n => by
      rw [Rising.coeff_add, Finset.sum_mul]
      push_cast
      exact Finset.sum_congr rfl fun ij hij => by rw [← Finset.mem_antidiagonal.1 hij, pow_add]; ring
    rw [e, series_mul (fun n => Rising.coeff (s+1) n * q^n) (fun n => Rising.coeff 1 n * q^n), one, pow_succ, mul_mul_mul_comm, ih, pole_unit, one_mul]

private theorem draw_poles {d : Draw} (h : d.Geometric) : series d.at * pole d.q ^ size d.weight = PowerSeries.C ℝ d.p := by
  obtain ⟨w, p, q⟩ := d
  have scaled (u : ℕ → ℝ) : series (fun n => p * u n) = PowerSeries.C ℝ p * series u := by
    ext n; simp only [series, coeff_C_mul, coeff_mk]
  have e : Shaped w → order w = ((size w : ℕ) : ℝ) → series (Draw.at ⟨w,p,q⟩) = PowerSeries.C ℝ p * series (fun n => Rising.coeff (size w) n * q^n) := fun s o => by
    rw [← scaled]
    exact congrArg series (funext fun n => by simp only [Draw.at, term_order s, o])
  cases w with
  | geometric => rw [e trivial (by simp [order, size]), mul_assoc]; have c := coeff_poles 0 q; norm_num at c; simp [size, c]
  | next => rw [e trivial (by simp [order, size]), mul_assoc]; have c := coeff_poles 1 q; norm_num at c; simp [size, c]
  | pascal k => rw [e trivial (by simp [order, size]), mul_assoc]; have c := coeff_poles k q; simp [size, c]
  | rising r => exact h.1.elim
  | factorial => exact h.1.elim
  | cut n => exact h.1.elim
  | known u m => exact h.1.elim

/-- All poles, in the order of the program. -/
def poles (last : Draw) : List Draw → List ℝ
  | [] => List.replicate (size last.weight) last.q
  | d :: ds => List.replicate (size d.weight) d.q ++ poles last ds

private theorem sums_poles (h : All Draw.Geometric last ds) :
    series (sums last ds) * ((poles last ds).map pole).prod = PowerSeries.C ℝ (factors last ds) := by
  induction ds with
  | nil => rw [poles, List.map_replicate, List.prod_replicate]; exact draw_poles h
  | cons d ds ih =>
    rw [poles, List.map_append, List.prod_append, List.map_replicate, List.prod_replicate]
    have e := series_mul d.at (sums last ds)
    show series (sums last (d :: ds)) * _ = PowerSeries.C ℝ (d.p * factors last ds)
    rw [show series (sums last (d :: ds)) = _ from e, mul_mul_mul_comm, draw_poles h.1, ih h.2, map_mul]

/-! Weights as expressions. -/
open RealTerm (Term)

/-- The index and the powers of the rates with it as the exponent, the atoms. -/
def powers (qs : List Term) (n : ℕ) : List ℝ := (n : ℝ) :: qs.map fun q => q.denote [] ^ n

def zeros (qs : List Term) : List Term := .zero :: qs.map fun _ => .one
def onward : ℕ → List Term → List Term
  | _, [] => []
  | i, q :: qs => .mul q (.atom i) :: onward (i+1) qs
def nexts (qs : List Term) : List Term := .add (.atom 0) .one :: onward 1 qs

/-- The weights that an expression gives, at zero, and at the next number in
terms of the atoms at `n`. -/
def sequence (qs : List Term) (v : Term) (n : ℕ) : ℝ := v.denote (powers qs n)
def first (qs : List Term) (v : Term) : Term := v.write (zeros qs) 0
def behind (qs : List Term) (v : Term) : Term := v.write (nexts qs) (qs.length+1)

def closed (qs : List Term) : Bool :=
  qs.all (fun q => q.within 0) && (zeros qs).all (fun t => t.within 0) && (nexts qs).all (fun t => t.within (qs.length+1))

private theorem denote_closed {q : Term} (h : q.within 0 = true) (ys : List ℝ) : q.denote ys = q.denote [] :=
  FiniteLaw.denote_append [] ys q h

private theorem atomAt_after (xs ys : List ℝ) (y : ℝ) : RealTerm.atomAt (xs ++ y :: ys) xs.length = y := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact ih

private theorem onward_value (n : ℕ) : ∀ (qs : List Term) (xs : List ℝ), qs.all (fun q => q.within 0) = true →
    (onward xs.length qs).map (Term.denote (xs ++ qs.map fun q => q.denote [] ^ n)) = qs.map fun q => q.denote [] ^ (n+1)
  | [], _, _ => rfl
  | q :: qs, xs, h => by
    rw [List.all_cons, Bool.and_eq_true] at h
    have rest := onward_value n qs (xs ++ [q.denote [] ^ n]) h.2
    rw [List.length_append, List.length_singleton, List.append_assoc, List.singleton_append] at rest
    rw [onward, List.map_cons, List.map_cons, List.map_cons, rest]
    refine congrArg (· :: _) ?_
    show q.denote _ * RealTerm.atomAt _ _ = _
    rw [denote_closed h.1, atomAt_after, pow_succ, mul_comm]

theorem sequence_zero {qs : List Term} (h : closed qs = true) (v : Term) : sequence qs v 0 = (first qs v).denote [] := by
  simp only [closed, Bool.and_eq_true] at h
  have e : powers qs 0 = (zeros qs).map (Term.denote []) := by
    simp only [powers, zeros, List.map_cons, List.map_map, Nat.cast_zero, pow_zero]
    rfl
  have w := RealTerm.write_value (powers qs 0) [] [] (zeros qs) e h.1.2 v
  rwa [List.append_nil] at w

theorem sequence_next {qs : List Term} (h : closed qs = true) (v : Term) (n : ℕ) : sequence qs v (n+1) = (behind qs v).denote (powers qs n) := by
  simp only [closed, Bool.and_eq_true] at h
  have size : (powers qs n).length = qs.length+1 := by simp [powers]
  have e : powers qs (n+1) = (nexts qs).map (Term.denote (powers qs n)) := by
    have o := onward_value n qs [(n : ℝ)] h.1.1
    rw [nexts, List.map_cons]
    refine congrArg₂ List.cons ?_ o.symm
    show ((n+1 : ℕ) : ℝ) = (n : ℝ) + 1
    push_cast; rfl
  have w := RealTerm.write_value (powers qs (n+1)) (powers qs n) [] (nexts qs) e (size ▸ h.2) v
  rwa [List.append_nil, List.append_nil, size] at w

/-- The sums of the first weights. -/
theorem accumulated {qs : List Term} {S v : Term}
    (h : (closed qs && (first qs S).same .zero && (behind qs S).same (.add S v)) = true) :
    Counting.Accumulates (sequence qs S) (sequence qs v) := by
  simp only [Bool.and_eq_true] at h
  exact ⟨(sequence_zero h.1.1 S).trans (RealTerm.equal [] _ _ h.1.2), fun n => (sequence_next h.1.1 S n).trans (RealTerm.equal _ _ _ h.2)⟩

/-- A binomial `choose (n+k) k` as a polynomial, and the weights with sum one of
the series that are inverse powers of `1 - q`. -/
def column : ℕ → Term
  | 0 => .one
  | k+1 => .div (.mul (column k) (.add (.atom 0) (.nat (k+1)))) (.nat (k+1))

def shaped (q : Term) : Weight → Term
  | .geometric => .mul (.sub .one q) (.atom 1)
  | .next => .mul (.mul (.pow (.sub .one q) 2) (.add (.atom 0) .one)) (.atom 1)
  | .pascal k => .mul (.mul (.pow (.sub .one q) (k+1)) (column k)) (.atom 1)
  | _ => .zero

private theorem column_value (n : ℕ) (ys : List ℝ) : ∀ k, (column k).denote ((n : ℝ) :: ys) = ((n+k).choose k : ℝ)
  | 0 => by simp [column, Term.denote]
  | k+1 => by
    show (column k).denote _ * ((n : ℝ) + ((k+1 : ℕ) : ℝ)) / ((k+1 : ℕ) : ℝ) = _
    rw [column_value n ys k, div_eq_iff (Nat.cast_ne_zero.2 k.succ_ne_zero)]
    have h := Nat.succ_mul_choose_eq (n+k) k
    rw [Nat.succ_eq_add_one, Nat.succ_eq_add_one] at h
    rw [show n + (k+1) = n+k+1 by omega, ← Nat.cast_add, show n + (k+1) = n+k+1 by omega]
    exact_mod_cast (mul_comm _ _).trans h

/-- The sums of the first weights of such a law. -/
theorem column_sums {w : Weight} {q S : Term} (hw : Whole w)
    (h : (closed [q] && (first [q] S).same .zero && (behind [q] S).same (.add S (shaped q w))) = true) :
    Counting.Accumulates (sequence [q] S) (w.law (q.denote [])) := by
  have a := accumulated h
  have hq : q.within 0 = true := by
    simp only [closed, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at h
    exact h.1.1.1.1
  have e : sequence [q] (shaped q w) = w.law (q.denote []) := funext fun n => by
    have hd := denote_closed hq (powers [q] n)
    cases w with
    | geometric => show (1 - q.denote _) * _ = _; rw [hd]; rfl
    | next => show (1 - q.denote _)^2 * ((n : ℝ) + 1) * _ = _; rw [hd]; rfl
    | pascal k => show (1 - q.denote _)^(k+1) * (column k).denote ((n : ℝ) :: _) * _ = _; rw [hd, column_value]; rfl
    | rising r => exact hw.elim
    | factorial => exact hw.elim
    | cut n => exact hw.elim
    | known u m => exact hw.elim
  rwa [e] at a

/-- Geometric draws, from the outer one on: a rate, and the weights with sum one
for the sum of this and the others behind it. -/
def chained (qs : List Term) : List (Term × Term) → Bool
  | [] => false
  | [(q, v)] => (first qs v).same (.sub .one q) && (behind qs v).same (.mul q v)
  | (q, v) :: (r, w) :: rest => (first qs v).same (.mul (.sub .one q) (first qs w)) &&
      (behind qs v).same (.add (.mul q v) (.mul (.sub .one q) (behind qs w))) && chained qs ((r, w) :: rest)

def valid (qs : List Term) (steps : List (Term × Term)) : Bool :=
  closed qs && steps.all (fun s => s.1.within 0 && Term.zero.test (fun p q => decide (p ≤ q)) s.1 && s.1.test (fun p q => decide (p < q)) .one) &&
    chained qs steps

def top : List (Term × Term) → Term
  | [] => .zero
  | s :: _ => s.2
/-- The mean of the sum, and the product of the first weights. -/
def means : List (Term × Term) → ℝ
  | [] => 0
  | [s] => s.1.denote [] / (1 - s.1.denote [])
  | s :: t :: rest => s.1.denote [] / (1 - s.1.denote []) + means (t :: rest)
def gaps : List (Term × Term) → ℝ
  | [] => 1
  | [s] => 1 - s.1.denote []
  | s :: t :: rest => (1 - s.1.denote []) * gaps (t :: rest)

private theorem cauchy {u w : ℕ → ℝ} {a b : ℝ} (hu : HasSum u a) (hw : HasSum w b) : HasSum (fun n => ∑ ij ∈ antidiagonal n, u ij.1 * w ij.2) (a*b) := by
  have h := diagonals (summable_mul_of_summable_norm hu.summable.norm hw.summable.norm)
  rwa [← tsum_mul_tsum_of_summable_norm hu.summable.norm hw.summable.norm, hu.tsum_eq, hw.tsum_eq] at h

private theorem spread {q : ℝ} {w v : ℕ → ℝ} (h0 : v 0 = (1-q) * w 0) (step : ∀ n, v (n+1) = q * v n + (1-q) * w (n+1)) (n : ℕ) :
    ∑ ij ∈ antidiagonal n, (1-q) * q^ij.1 * w ij.2 = v n := by
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => (1-q)*q^i*w j)]
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    rw [Finset.sum_range_succ', step, ← ih, Finset.mul_sum]
    simp only [pow_zero, mul_one, Nat.sub_zero, Nat.succ_sub_succ_eq_sub]
    refine congrArg₂ _ (Finset.sum_congr rfl fun i _ => ?_) rfl
    rw [pow_succ]
    ring

private theorem chained_law {qs : List Term} (hc : closed qs = true) : ∀ steps : List (Term × Term),
    steps.all (fun s => s.1.within 0 && Term.zero.test (fun p q => decide (p ≤ q)) s.1 && s.1.test (fun p q => decide (p < q)) .one) = true →
    chained qs steps = true → (HasSum (sequence qs (top steps)) 1 ∧ HasSum (fun i => sequence qs (top steps) i * i) (means steps)) ∧
      series (sequence qs (top steps)) * ((steps.map fun s => s.1.denote []).map pole).prod = PowerSeries.C ℝ (gaps steps)
  | [], _, h => by cases h
  | [(q, v)], hq, h => by
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hq
    simp only [chained, Bool.and_eq_true] at h
    have least := RealTerm.atMost [] _ _ hq.1.2
    have most := RealTerm.less [] _ _ hq.2
    have h0 : sequence qs v 0 = 1 - q.denote [] := (sequence_zero hc v).trans (RealTerm.equal [] _ _ h.1)
    have hs (n : ℕ) : sequence qs v (n+1) = q.denote [] * sequence qs v n := by
      refine (sequence_next hc v n).trans ((RealTerm.equal _ _ _ h.2).trans ?_)
      show q.denote _ * _ = _
      rw [denote_closed hq.1.1]; rfl
    have e : sequence qs v = Weight.geometric.law (q.denote []) := funext fun n => by
      show _ = (1 - q.denote []) * q.denote [] ^ n
      induction n with
      | zero => rw [h0, pow_zero, mul_one]
      | succ n ih => rw [hs, ih, pow_succ]; ring
    have conv : Weight.geometric.Converges (q.denote []) := ⟨least, most⟩
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · show HasSum (sequence qs v) 1
      rw [e]; exact Weight.unit conv
    · show HasSum (fun i => sequence qs v i * i) _
      rw [e]; exact Weight.first conv
    · show series (sequence qs v) * _ = _
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, gaps]
      rw [series_pole (w := fun n => if n = 0 then 1 - q.denote [] else 0) (by simp [h0]) (fun n => by simp [hs])]
      ext n
      simp only [series, coeff_mk, coeff_C]
  | (q, v) :: (r, w) :: rest, hq, h => by
    rw [List.all_cons, Bool.and_eq_true] at hq
    obtain ⟨hq, others⟩ := hq
    simp only [Bool.and_eq_true] at hq
    simp only [chained, Bool.and_eq_true] at h
    have least := RealTerm.atMost [] _ _ hq.1.2
    have most := RealTerm.less [] _ _ hq.2
    obtain ⟨⟨total, mean⟩, gen⟩ := chained_law hc ((r, w) :: rest) others h.2
    have h0 : sequence qs v 0 = (1 - q.denote []) * sequence qs w 0 := by
      refine (sequence_zero hc v).trans ((RealTerm.equal [] _ _ h.1.1).trans ?_)
      rw [sequence_zero hc w]; rfl
    have hs (n : ℕ) : sequence qs v (n+1) = q.denote [] * sequence qs v n + (1 - q.denote []) * sequence qs w (n+1) := by
      refine (sequence_next hc v n).trans ((RealTerm.equal _ _ _ h.1.2).trans ?_)
      show q.denote _ * _ + (1 - q.denote _) * _ = _
      rw [denote_closed hq.1.1, sequence_next hc w]; rfl
    have conv : Weight.geometric.Converges (q.denote []) := ⟨least, most⟩
    have sum := spread h0 hs
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · have s := cauchy (Weight.unit conv) total
      rw [one_mul] at s
      exact s.congr_fun fun n => (sum n).symm
    · have s := (cauchy (Weight.first conv) total).add (cauchy (Weight.unit conv) mean)
      rw [mul_one, one_mul] at s
      refine s.congr_fun fun n => ?_
      show sequence qs v n * n = _
      rw [← sum n, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ij hij => ?_
      rw [← Finset.mem_antidiagonal.1 hij, Nat.cast_add]
      show _ = Weight.geometric.law _ _ * _ * _ + Weight.geometric.law _ _ * (_ * _)
      simp only [Weight.law, top]
      ring
    · have p := series_pole (v := sequence qs v) (w := fun n => (1 - q.denote []) * sequence qs w n) h0 hs
      have scaled : series (fun n => (1 - q.denote []) * sequence qs w n) = PowerSeries.C ℝ (1 - q.denote []) * series (sequence qs w) := by
        ext n; simp only [series, coeff_C_mul, coeff_mk]
      show series (sequence qs v) * (List.map pole (q.denote [] :: ((r,w) :: rest).map fun s => s.1.denote [])).prod = _
      have g : series (sequence qs w) * _ = _ := gen
      rw [List.map_cons, List.prod_cons, ← mul_assoc, p, scaled, mul_assoc, g, gaps, map_mul]

/-- The weights of a sum of geometric draws. -/
def mixture (qs : List Term) (steps : List (Term × Term)) : Weight := .known (sequence qs (top steps)) (means steps)

theorem mixture_converges {qs : List Term} {steps : List (Term × Term)} (h : valid qs steps = true) : (mixture qs steps).Converges 1 := by
  simp only [valid, Bool.and_eq_true] at h
  have c := chained_law h.1.1 steps h.1.2 h.2
  exact ⟨c.1.1, c.1.2, one_ne_zero⟩

private theorem poles_unit (qs : List ℝ) : IsUnit (qs.map pole).prod := by
  refine List.prod_isUnit fun m hm => ?_
  obtain ⟨q, _, rfl⟩ := List.mem_map.1 hm
  exact isUnit_of_mul_eq_one _ _ ((mul_comm _ _).trans (pole_unit q))

private theorem mixed_sums {qs : List Term} {steps : List (Term × Term)} (h : All Draw.Geometric last ds) (hv : valid qs steps = true)
    (same : poles last ds = steps.map fun s => s.1.denote []) {P : ℝ} (hP : factors last ds = P * gaps steps) (n : ℕ) :
    sums last ds n = P * (mixture qs steps).term (1^n) n := by
  simp only [valid, Bool.and_eq_true] at hv
  have c := (chained_law hv.1.1 steps hv.1.2 hv.2).2
  have g := sums_poles h
  rw [same, hP, map_mul, ← c, ← mul_assoc] at g
  have e := (poles_unit _).mul_right_cancel g
  have at_n := congrArg (PowerSeries.coeff ℝ n) e
  simpa only [series, coeff_C_mul, coeff_mk] using at_n

theorem mixed {qs : List Term} {steps : List (Term × Term)} (h : All Draw.Geometric last ds) (hv : valid qs steps = true)
    (same : poles last ds = steps.map fun s => s.1.denote []) {P : ℝ} (hP : factors last ds = P * gaps steps) (x : ℕ → α) :
    Extends (run last ds x) (rows (mixture qs steps) P 1 x) := by
  refine of_sums (h.imp fun d g => ?_) (mixed_sums h hv same hP) x
  obtain ⟨w, p, q⟩ := d
  refine at_pos ?_ g.2.1 g.2.2
  have k := g.1
  cases w <;> trivial

end Poles

#qsym_check_axioms join
#qsym_check_axioms poisson
#qsym_check_axioms rising
#qsym_check_axioms mixed
#qsym_check_axioms accumulated
#qsym_check_axioms transfer_normalized
end Count
end QSym.Distribution
