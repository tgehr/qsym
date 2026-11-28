import QSym.LimitExponential
import QSym.LimitContinuous
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-! Finite limits of scalar observations whose argument tends to positive or negative infinity. -/
noncomputable section
namespace QSym.Limit
open Filter Topology Distribution.StepSource

/-- An eventually defined source tends to one of the two infinite ends.
This is intermediate evidence for limits with finite scalar results. -/
def Escapes (l : Filter ℝ) (neg : Bool) (f : ℝ → Option ℝ) : Prop :=
  ∃ g : ℝ → ℝ, (∀ᶠ x in l, f x = some (g x)) ∧ Tendsto g l (if neg then atBot else atTop)

namespace Escapes

theorem polynomial {f p} (bottom neg : Bool) (b : ℕ) (h : PolynomialOn (fun _ => True) f p)
    (hd : descends (!bottom) (if neg then p else polyScale (-1) p) b = true) :
    Escapes (if bottom then atBot else atTop) neg f := by
  refine ⟨polyEval p, Eventually.of_forall (fun x => h.equation x trivial), ?_⟩
  cases neg with
  | true =>
    cases bottom
    · exact descends_atTop hd
    · exact descends_atBot hd
  | false =>
    have ht : Tendsto (polyEval (polyScale (-1) p)) (if bottom then atBot else atTop) atBot := by
      cases bottom
      · exact descends_atTop hd
      · exact descends_atBot hd
    refine (tendsto_neg_atBot_atTop.comp ht).congr fun x => ?_
    simp [Function.comp_apply, polyEval_scale]

theorem exp {l f} (h : Escapes l false f) : Escapes l false (fun x => Functions.expR.apply (f x)) := by
  obtain ⟨g, he, ht⟩ := h
  exact ⟨Real.exp ∘ g, he.mono (fun x hx => by simp [hx, Function.comp_apply, Functions.expR, Function1.apply]),
    Real.tendsto_exp_atTop.comp ht⟩

theorem pow {l neg f} (n : ℕ) (hn : n ≠ 0) (h : Escapes l neg f) :
    Escapes l (neg && decide (n % 2 = 1)) (fun x => (f x).map (· ^ n)) := by
  obtain ⟨u, eq, ht⟩ := h
  refine ⟨fun x => u x ^ n, eq.mono (fun x hx => by simp [hx]), ?_⟩
  cases neg
  · exact (tendsto_pow_atTop hn).comp ht
  · have pos := (tendsto_pow_atTop (α := ℝ) hn).comp (tendsto_neg_atBot_atTop.comp ht)
    by_cases odd : n % 2 = 1
    · simpa [odd, Function.comp_def, (Nat.odd_iff.mpr odd).neg_pow] using tendsto_neg_atTop_atBot.comp pos
    · have even : Even n := Nat.even_iff.mpr (by omega)
      simpa [odd, Function.comp_def, even.neg_pow] using pos

theorem mulBoth {l left right f g} (hf : Escapes l left f) (hg : Escapes l right g) :
    Escapes l (left != right) (fun x => Value.mul (f x) (g x)) := by
  obtain ⟨u, eu, hu⟩ := hf
  obtain ⟨v, ev, hv⟩ := hg
  refine ⟨fun x => u x * v x, ?_, ?_⟩
  · filter_upwards [eu, ev] with x hx hy
    simp [hx, hy, Value.mul]
  · cases left <;> cases right
    · exact hu.atTop_mul_atTop₀ hv
    · exact hu.atTop_mul_atBot₀ hv
    · exact hu.atBot_mul_atTop₀ hv
    · exact hu.atBot_mul_atBot₀ hv

theorem expZero {l f z} (h : Escapes l true f) (hz : z = some (Numeric.denote (s := .real) (0 : ℚ))) :
    Exact l (fun x => Functions.expR.apply (f x)) z := by
  obtain ⟨u, eq, ht⟩ := h
  have zero : z = some (0:ℝ) := by simpa [Numeric.denote] using hz
  rw [zero]
  exact ⟨Real.exp ∘ u, eq.mono (fun x hx => by simp [hx, Function.comp_apply, Functions.expR, Function1.apply]),
    Real.tendsto_exp_atBot.comp ht⟩

/-- An escaping expression eventually passes every defined bound. A missing bound
makes the comparison missing throughout. -/
theorem compareBound {l neg f} (strict onLeft : Bool) (c : Option ℝ) (hf : Escapes l neg f) :
    Eventual l (fun x => if onLeft then (if strict then Value.lt (f x) c else Value.le (f x) c)
      else (if strict then Value.lt c (f x) else Value.le c (f x)))
      (c.bind fun _ => some (if onLeft then neg else !neg)) := by
  obtain ⟨g, he, ht⟩ := hf
  cases c with
  | none =>
    filter_upwards [he] with x hx
    cases onLeft <;> cases strict <;> simp [hx, Value.lt, Value.le]
  | some a =>
    cases neg
    · have gt := ht.eventually (eventually_gt_atTop a)
      filter_upwards [he, gt] with x eq hx
      cases onLeft <;> cases strict <;>
        simp [eq, Value.lt, Value.le, hx, hx.le, not_lt_of_ge hx.le, not_le_of_gt hx]
    · have lt := ht.eventually (eventually_lt_atBot a)
      filter_upwards [he, lt] with x eq hx
      cases onLeft <;> cases strict <;>
        simp [eq, Value.lt, Value.le, hx, hx.le, not_lt_of_ge hx.le, not_le_of_gt hx]

theorem compareAtEnd {l neg f c} (strict onLeft : Bool) (q : ℚ)
    (hc : c = some (Numeric.denote (s := .real) q)) (hf : Escapes l neg f) :
    Eventual l (fun x => if onLeft then (if strict then Value.lt (f x) c else Value.le (f x) c)
      else (if strict then Value.lt c (f x) else Value.le c (f x))) (some (if onLeft then neg else !neg)) := by
  subst c
  exact compareBound strict onLeft _ hf

private theorem rpowExponent {l neg f c} (q : ℚ) (valid : decide (0 < q ∧ q ≠ 1) = true)
    (hc : c = some (Numeric.denote (s := .real) q)) (h : Escapes l neg f) :
    ∃ g : ℝ → ℝ, (∀ᶠ x in l, Functions.powerR.apply c (f x) = some (Real.exp (g x))) ∧
      Tendsto g l (if decide (q < 1) != neg then atBot else atTop) := by
  obtain ⟨hq, hn⟩ := of_decide_eq_true valid
  have pos : (0:ℝ) < q := by exact_mod_cast hq
  obtain ⟨u, he, ht⟩ := h
  refine ⟨fun x => Real.log (q:ℝ) * u x, he.mono (fun x hx => ?_), ?_⟩
  · simp [hx, hc, Numeric.denote, Function2.apply, Functions.powerR, pos, Real.rpow_def_of_pos pos]
  · by_cases small : q < 1
    · have sign := Real.log_neg pos (show (q:ℝ) < 1 by exact_mod_cast small)
      cases neg
      · simpa [small] using ht.const_mul_atTop_of_neg sign
      · simpa [small] using ht.const_mul_atBot_of_neg sign
    · have one : (1:ℚ) < q := lt_of_le_of_ne (le_of_not_gt small) hn.symm
      have sign := Real.log_pos (show 1 < (q:ℝ) by exact_mod_cast one)
      cases neg
      · simpa [small] using ht.const_mul_atTop sign
      · simpa [small] using ht.const_mul_atBot sign

/-- A positive base other than one has a zero limit at its decaying end. -/
theorem constRpowZero {l neg f c z} (q : ℚ) (valid : decide (0 < q ∧ q ≠ 1) = true)
    (decay : (decide (q < 1) != neg) = true)
    (hc : c = some (Numeric.denote (s := .real) q)) (h : Escapes l neg f)
    (hz : z = some (Numeric.denote (s := .real) (0:ℚ))) :
    Exact l (fun x => Functions.powerR.apply c (f x)) z := by
  obtain ⟨g, eq, ht⟩ := rpowExponent q valid hc h
  rw [if_pos decay] at ht
  have zero : z = some (0:ℝ) := by simpa [Numeric.denote] using hz
  rw [zero]
  exact ⟨Real.exp ∘ g, eq, Real.tendsto_exp_atBot.comp ht⟩

/-- At the other end the value escapes upward and can feed a bounded outer function. -/
theorem constRpowInf {l neg f c} (q : ℚ) (valid : decide (0 < q ∧ q ≠ 1) = true)
    (growth : (decide (q < 1) != neg) = false)
    (hc : c = some (Numeric.denote (s := .real) q)) (h : Escapes l neg f) :
    Escapes l false (fun x => Functions.powerR.apply c (f x)) := by
  obtain ⟨g, eq, ht⟩ := rpowExponent q valid hc h
  simp only [growth, Bool.false_eq_true, if_false] at ht
  exact ⟨_, eq, Real.tendsto_exp_atTop.comp ht⟩

theorem add {l neg f} (c : Option ℝ) {v : ℝ} (hc : c = some v) (right : Bool) (h : Escapes l neg f) :
    Escapes l neg (fun x => if right then Value.add (f x) c else Value.add c (f x)) := by
  obtain ⟨g, he, ht⟩ := h
  refine ⟨fun x => g x + v, he.mono (fun x hx => by cases right <;> simp [hx, hc, Value.add, add_comm]), ?_⟩
  cases neg
  · exact ht.atTop_add tendsto_const_nhds
  · exact ht.atBot_add tendsto_const_nhds

theorem addBoth {l neg f g} (hf : Escapes l neg f) (hg : Escapes l neg g) :
    Escapes l neg (fun x => Value.add (f x) (g x)) := by
  obtain ⟨u, eu, tu⟩ := hf
  obtain ⟨v, ev, tv⟩ := hg
  refine ⟨fun x => u x + v x, ?_, ?_⟩
  · filter_upwards [eu, ev] with x hu hv
    simp [hu, hv, Value.add]
  · cases neg
    · exact tu.atTop_add_atTop tv
    · exact tu.atBot_add_atBot tv

theorem scale {l neg f c} (q : ℚ) (hq : q ≠ 0) (hc : c = some (Numeric.denote (s := .real) q))
    (right : Bool) (h : Escapes l neg f) :
    Escapes l (if q < 0 then !neg else neg) (fun x => if right then Value.mul (f x) c else Value.mul c (f x)) := by
  obtain ⟨g, he, ht⟩ := h
  refine ⟨fun x => (q : ℝ)*g x, he.mono (fun x hx => by cases right <;> simp [hc, hx, Numeric.denote, Value.mul, mul_comm]), ?_⟩
  by_cases hs : q < 0
  · have hr : (q : ℝ) < 0 := by exact_mod_cast hs
    simp only [if_pos hs]
    cases neg
    · exact ht.const_mul_atTop_of_neg hr
    · exact ht.const_mul_atBot_of_neg hr
  · have hr : (0 : ℝ) < q := by exact_mod_cast lt_of_le_of_ne (le_of_not_gt hs) hq.symm
    simp only [if_neg hs]
    cases neg
    · exact ht.const_mul_atTop hr
    · exact ht.const_mul_atBot hr

theorem inv {l neg f} (h : Escapes l neg f) {z : Option ℝ}
    (hz : z = some (Numeric.denote (s := .real) (0 : ℚ))) :
    Exact l (fun x => Value.inv (f x)) z := by
  obtain ⟨g, he, ht⟩ := h
  have hv : z = some (0 : ℝ) := by simpa [Numeric.denote] using hz
  rw [hv]
  refine ⟨fun x => (g x)⁻¹, ?_, ?_⟩
  · have hn : ∀ᶠ x in l, g x ≠ 0 := by
      cases neg
      · exact (ht.eventually (eventually_gt_atTop 0)).mono fun _ hx => ne_of_gt hx
      · exact (ht.eventually (eventually_lt_atBot 0)).mono fun _ hx => ne_of_lt hx
    filter_upwards [he, hn] with x hx hn
    simp [Value.inv, hx, hn]
  · cases neg
    · exact tendsto_inv_atTop_zero.comp ht
    · exact tendsto_inv_atBot_zero.comp ht

theorem arctan {l neg f} (h : Escapes l neg f) {factor pi : Option ℝ}
    (hv : factor = some (Numeric.denote (s := .real) (if neg then -1/2 else 1/2)))
    (hp : pi = some Functions.pi) :
    Exact l (fun x => Functions.atanR.apply (f x)) (Value.mul factor pi) := by
  obtain ⟨g, he, ht⟩ := h
  have ev : ∀ᶠ x in l, Functions.atanR.apply (f x) = some (Real.arctan (g x)) :=
    he.mono fun x hx => by simp [hx, Functions.atanR, Function1.apply]
  rw [hv, hp]
  cases neg
  · refine ⟨fun x => Real.arctan (g x), ev, ?_⟩
    convert Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds |>.comp ht using 1
    all_goals norm_num [Numeric.denote, Functions.pi]
    all_goals ring
  · refine ⟨fun x => Real.arctan (g x), ev, ?_⟩
    convert Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds |>.comp ht using 1
    all_goals norm_num [Numeric.denote, Functions.pi]
    all_goals ring

private theorem tanh_one : Tendsto Real.tanh atTop (𝓝 1) := by
  have h : Tendsto (fun x : ℝ => (Real.exp (-x))^2) atTop (𝓝 0) := by
    simpa using Real.tendsto_exp_neg_atTop_nhds_zero.pow 2
  have num := (tendsto_const_nhds (x := (1 : ℝ))).sub h
  have den := (tendsto_const_nhds (x := (1 : ℝ))).add h
  have ht := num.div den (by norm_num)
  have eq (x : ℝ) : Real.tanh x = (1 - (Real.exp (-x))^2) / (1 + (Real.exp (-x))^2) := by
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, Real.exp_neg]
    have hp := Real.exp_pos x
    field_simp
    ring
  have hlim : Tendsto (fun x : ℝ => (1 - (Real.exp (-x))^2) / (1 + (Real.exp (-x))^2)) atTop (𝓝 1) := by
    simpa using ht
  exact hlim.congr fun x => (eq x).symm

theorem tanh {l neg f} (h : Escapes l neg f) {v : Option ℝ}
    (hv : v = some (Numeric.denote (s := .real) (if neg then -1 else 1))) :
    Exact l (fun x => Functions.tanhR.apply (f x)) v := by
  obtain ⟨g, he, ht⟩ := h
  have ev : ∀ᶠ x in l, Functions.tanhR.apply (f x) = some (Real.tanh (g x)) :=
    he.mono fun x hx => by simp [hx, Functions.tanhR, Function1.apply]
  rw [hv]
  cases neg
  · exact ⟨_, ev, by simpa [Numeric.denote, Function.comp_def] using tanh_one.comp ht⟩
  · have hb := (tanh_one.comp tendsto_neg_atBot_atTop).neg
    exact ⟨_, ev, by simpa [Numeric.denote, Function.comp_def, Real.tanh_neg] using hb.comp ht⟩

end Escapes
end QSym.Limit
