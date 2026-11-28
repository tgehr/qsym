import QSym.DistributionCoordinateGridChange
import QSym.DistributionInterval
import QSym.IntegrationLaws

/-! Total variation on a finite interval for a smooth monotone coordinate.
The interval endpoints may themselves be partial qsym values. -/
noncomputable section
namespace QSym.Distribution.GraphFibre.Coordinates.Grid
open Set Filter Topology MeasureTheory StepSource

/-- Orientation and smoothness of the actual source function. -/
def Directed (down : Bool) (f : Scalar) : Prop :=
  ∃ g : ℝ → ℝ, ContDiff ℝ 1 g ∧ (if down then Antitone g else Monotone g) ∧
    ∀ x, f x = some (g x)

namespace Directed

theorem affine {f a b} (down : Bool) (h : StepSource.Affine f a b)
    (hs : decide (if down then a ≤ 0 else 0 ≤ a) = true) : Directed down f := by
  refine ⟨fun x => (a : ℝ)*x+b, by fun_prop, ?_, h.equation⟩
  cases down
  · have ha : (0 : ℝ) ≤ a := by exact_mod_cast (of_decide_eq_true hs : (0 : ℚ) ≤ a)
    exact fun _ _ hxy => add_le_add_right (mul_le_mul_of_nonneg_left hxy ha) _
  · have ha : (a : ℝ) ≤ 0 := by exact_mod_cast (of_decide_eq_true hs : a ≤ (0 : ℚ))
    exact fun _ _ hxy => add_le_add_right (mul_le_mul_of_nonpos_left hxy ha) _

theorem constant (down : Bool) {v : Option ℝ} {r : ℝ} (h : v = some r) :
    Directed down (fun _ => v) := by
  refine ⟨fun _ => r, contDiff_const, ?_, fun _ => h⟩
  cases down <;> exact fun _ _ _ => le_rfl

theorem parameter (down : Bool) (c : Option ℝ) (hc : Value.Defined c) :
    Directed down (fun _ => c) := by
  obtain ⟨_, hv⟩ := hc
  exact constant down hv

theorem change {g op jac down f} (c : ScalarChange univ g op jac) (inc : Monotone g)
    (h : Directed down f) : Directed down (fun x => op (f x)) := by
  obtain ⟨v, sm, mon, src⟩ := h
  refine ⟨g ∘ v, (contDiff_iff_contDiffAt.mpr fun u => c.change.smooth u trivial).comp sm, ?_,
    fun x => by simp only [src, Function.comp_apply]; exact c.value _ trivial⟩
  cases down
  · exact inc.comp mon
  · exact inc.comp_antitone mon

/-- A smooth outer change only needs the indicated derivative sign on the
actual range. This also applies to a domain with several components. -/
theorem changeOn {s h op jac down f} (c : ScalarChange s h op jac) (reverse : Bool)
    (hs : ∀ u ∈ s, if reverse then deriv h u ≤ 0 else 0 ≤ deriv h u)
    (range : SourceIn s f) (v : Directed down f) :
    Directed (if reverse then !down else down) (fun x => op (f x)) := by
  obtain ⟨g, sg, mon, fs⟩ := v
  have ran (x : ℝ) := range x _ (fs x)
  have smooth : ContDiff ℝ 1 (h ∘ g) :=
    contDiff_iff_contDiffAt.mpr fun x => (c.change.smooth _ (ran x)).comp x sg.contDiffAt
  have d := sg.differentiable le_rfl
  refine ⟨h ∘ g, smooth, ?_, fun x => by simp only [fs, Function.comp_apply]; exact c.value _ (ran x)⟩
  have slope (x : ℝ) := c.change.deriv_comp ran x
  have diff := smooth.differentiable le_rfl
  cases reverse <;> cases down
  · exact monotone_of_deriv_nonneg diff fun x => (slope x).symm ▸
      mul_nonneg (hs _ (ran x)) (nonneg_deriv_of_monotone mon (d x))
  · exact antitone_of_deriv_nonpos diff fun x => (slope x).symm ▸
      mul_nonpos_of_nonneg_of_nonpos (hs _ (ran x)) (nonpos_deriv_of_antitone mon (d x))
  · exact antitone_of_deriv_nonpos diff fun x => (slope x).symm ▸
      mul_nonpos_of_nonpos_of_nonneg (hs _ (ran x)) (nonneg_deriv_of_monotone mon (d x))
  · exact monotone_of_deriv_nonneg diff fun x => (slope x).symm ▸
      mul_nonneg_of_nonpos_of_nonpos (hs _ (ran x)) (nonpos_deriv_of_antitone mon (d x))

theorem log {down f} (p : Lower true f) (v : Directed down f) :
    Directed down (fun x => Functions.logR.apply (f x)) :=
  changeOn ScalarChange.log false (fun u hu => by rw [Real.deriv_log]; exact inv_nonneg.mpr (le_of_lt hu)) p v

theorem sqrt {down f} (p : Lower true f) (v : Directed down f) :
    Directed down (fun x => Functions.sqrtR.apply (f x)) :=
  changeOn ScalarChange.sqrt false (fun u hu => by
    change 0 ≤ deriv Real.sqrt u
    rw [(Real.hasDerivAt_sqrt (ne_of_gt (show 0 < u from hu))).deriv]
    positivity) p v

theorem inv {down f} (p : Nonzero f) (v : Directed down f) : Directed (!down) (fun x => Value.inv (f x)) :=
  changeOn ScalarChange.reciprocal true (fun u _ => by rw [deriv_inv]; exact neg_nonpos.mpr (inv_nonneg.mpr (sq_nonneg u))) p v

/-- A closed signed scale can occur on either side of the source. -/
theorem scale {down f c} (q : ℚ) (right : Bool) (hc : c = some (Numeric.denote (s := .real) q))
    (v : Directed down f) :
    Directed (if q < 0 then !down else down) (fun x => if right then Value.mul (f x) c else Value.mul c (f x)) := by
  obtain ⟨g, sg, mon, fs⟩ := v
  change c = some (q : ℝ) at hc
  refine ⟨fun x => (q : ℝ)*g x, contDiff_const.mul sg, ?_,
    fun x => by cases right <;> simp [hc, fs, Value.mul, mul_comm]⟩
  by_cases h : q < 0
  · have real : (q : ℝ) ≤ 0 := by exact_mod_cast h.le
    simp only [if_pos h]
    cases down <;> exact fun _ _ hxy => mul_le_mul_of_nonpos_left (mon hxy) real
  · have real : (0 : ℝ) ≤ q := by exact_mod_cast le_of_not_gt h
    simp only [if_neg h]
    cases down <;> exact fun _ _ hxy => mul_le_mul_of_nonneg_left (mon hxy) real

/-- A positive constant base reverses the exponent's orientation below one. -/
theorem constRpow {down f c} (q : ℚ) (pos : decide (0 < q) = true)
    (hc : c = some (Numeric.denote (s := .real) q)) (v : Directed down f) :
    Directed (if q < 1 then !down else down) (fun x => Functions.powerR.apply c (f x)) := by
  obtain ⟨g, smooth, mon, value⟩ := v
  have hq : (0 : ℝ) < q := by exact_mod_cast (of_decide_eq_true pos : 0 < q)
  change c = some (q : ℝ) at hc
  refine ⟨fun x => Real.exp (Real.log q * g x), Real.contDiff_exp.comp (contDiff_const.mul smooth), ?_,
    fun x => by simp [hc, value, Function2.apply, Functions.powerR, hq, Real.rpow_def_of_pos hq]⟩
  by_cases small : q < 1
  · have hu : (q : ℝ) ≤ 1 := by exact_mod_cast small.le
    have hl := Real.log_nonpos hq.le hu
    simp only [if_pos small]
    cases down <;> exact fun _ _ hxy => Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (mon hxy) hl)
  · have hu : (1 : ℝ) ≤ q := by exact_mod_cast (le_of_not_gt small)
    have hl := Real.log_nonneg hu
    simp only [if_neg small]
    cases down <;> exact fun _ _ hxy => Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (mon hxy) hl)

theorem oddPower {down f} (n : ℕ) (odd : n % 2 = 1) (h : Directed down f) :
    Directed down (fun x => (f x).map (· ^ n)) := by
  obtain ⟨v, sm, mon, src⟩ := h
  have inc : Monotone (fun x : ℝ => x^n) := (Nat.odd_iff.mpr odd).strictMono_pow.monotone
  refine ⟨fun x => v x^n, sm.pow n, ?_, fun x => by simp [src]⟩
  cases down
  · exact inc.comp mon
  · exact inc.comp_antitone mon

theorem add {down f k} (h : Directed down f) (j : Directed down k) :
    Directed down (fun x => Value.add (f x) (k x)) := by
  obtain ⟨v, sm, mon, src⟩ := h
  obtain ⟨w, sw, m, sk⟩ := j
  refine ⟨fun x => v x+w x, sm.add sw, ?_, fun x => by simp [src, sk, Value.add]⟩
  cases down <;> exact fun _ _ hxy => add_le_add (mon hxy) (m hxy)

/-- On the interval the two endpoint values determine the mass. The mask
retains the order and definedness of the actual comparisons. -/
theorem interval {w : Scalar} (F : Option ℝ → Option ℝ) (down swap sl su : Bool) (a b m : Option ℝ)
    (hm : m = some (Numeric.denote (s := .real) (-1 : ℚ))) (h : Directed down (fun x => F (some x)))
    (hw : ∀ x, w x = Value.mask (intervalGuard swap sl su a b x) (some (1:ℝ))) :
    massValue (weightValue (some w) (value (Tensor.consValue (some fun x => F (some x)) Tensor.nilValue))) =
      Value.mask (compare (sl || su) a b)
        (if down then Value.add (F a) (Value.mul m (F b))
         else Value.add (F b) (Value.mul m (F a))) := by
  obtain ⟨g, hg, mon, src⟩ := h
  rw [singleton_length hg src (w := fun x => some |deriv g x|) (fun _ => rfl), weight_weight_lebesgue,
    weighted_lebesgue_mass_bridge, Model.densityMassValue_eq]
  apply interval_integral swap sl su a b m hm (v := fun x => some |deriv g x|)
  · constructor
    intro x
    rw [hw x]
    rcases intervalGuard swap sl su a b x with _ | _ | _ <;> simp [Value.mask, Value.mul]
  · apply IntervalTerms.value (fun _ => rfl) (hg.continuous_deriv le_rfl).abs
    intro l u ha hb hm'
    subst a b
    rw [hm']
    have hd := hg.differentiable le_rfl
    simp only [src, Value.mul, Value.add, Option.some.injEq]
    cases down
    · have sign (x : ℝ) := abs_of_nonneg (nonneg_deriv_of_monotone (g := g) mon (hd x))
      simp only [Bool.false_eq_true, ↓reduceIte, sign]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := g) (fun x _ => (hd x).hasDerivAt)
        ((hg.continuous_deriv le_rfl).intervalIntegrable l u)]
      simp [sub_eq_add_neg, add_comm]
    · have sign (x : ℝ) := abs_of_nonpos (nonpos_deriv_of_antitone (g := g) mon (hd x))
      simp only [↓reduceIte, sign, intervalIntegral.integral_neg]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := g) (fun x _ => (hd x).hasDerivAt)
        ((hg.continuous_deriv le_rfl).intervalIntegrable l u)]
      simp [sub_eq_add_neg, add_comm]

end Directed

/-- An increasing primitive of the absolute derivative of an outer coordinate. -/
structure VariationChange (h k : ℝ → ℝ) (op prim : Option ℝ → Option ℝ) : Prop where
  smooth : ContDiff ℝ 1 h
  smoothPrimitive : ContDiff ℝ 1 k
  increasing : Monotone k
  slope : ∀ x, deriv k x = |deriv h x|
  source : ∀ x, op (some x) = some (h x)
  endpoint : ∀ x, prim (some x) = some (k x)

namespace VariationChange

/-- Translating a coordinate preserves its variation primitive. -/
theorem translate {h k op prim b} (c : VariationChange h k op prim) (right : Bool)
    (B : Option ℝ) (hb : B = some b) : VariationChange (fun x => h x + b) k
      (fun v => if right then Value.add (op v) B else Value.add B (op v)) prim := by
  refine ⟨c.smooth.add contDiff_const, c.smoothPrimitive, c.increasing, ?_, ?_, c.endpoint⟩
  · intro x
    rw [((c.smooth.differentiable le_rfl x).hasDerivAt.add_const b).deriv, c.slope]
  · intro x
    cases right <;> simp [hb, c.source, Value.add, add_comm]

/-- A signed output scale multiplies the primitive by its absolute value.
This includes a zero scale because the inner coordinate is everywhere smooth. -/
theorem scale {h k op prim a} (c : VariationChange h k op prim) (right : Bool)
    (A : Option ℝ) (ha : A = some a) : VariationChange (fun x => a * h x) (fun x => |a| * k x)
      (fun v => if right then Value.mul (op v) A else Value.mul A (op v))
      (fun v => Value.mul (Value.abs A) (prim v)) := by
  refine ⟨contDiff_const.mul c.smooth, contDiff_const.mul c.smoothPrimitive,
    fun _ _ hu => mul_le_mul_of_nonneg_left (c.increasing hu) (abs_nonneg a), ?_, ?_, ?_⟩
  · intro x
    rw [((c.smoothPrimitive.differentiable le_rfl x).hasDerivAt.const_mul |a|).deriv,
      ((c.smooth.differentiable le_rfl x).hasDerivAt.const_mul a).deriv, abs_mul, c.slope]
  · intro x
    cases right <;> simp [ha, c.source, Value.mul, mul_comm]
  · intro x
    simp [ha, c.endpoint, Value.abs, Value.mul]

/-- Reverse the descending part of a smooth function having its minimum at zero. -/
def turn (h : ℝ → ℝ) (x : ℝ) := if x < 0 then h 0 - h x else h x - h 0

theorem ofTurn {h op prim} (sm : ContDiff ℝ 1 h) (flat : deriv h 0 = 0)
    (left : ∀ x < 0, deriv h x ≤ 0) (right : ∀ x, 0 ≤ x → 0 ≤ deriv h x)
    (ev : ∀ x, op (some x) = some (h x)) (ep : ∀ x, prim (some x) = some (turn h x)) :
    VariationChange h (turn h) op prim := by
  have d (x : ℝ) := (sm.differentiable le_rfl x).hasDerivAt
  have dl (x : ℝ) : HasDerivAt (fun t => h 0 - h t) (-deriv h x) x := (d x).const_sub _
  have dr (x : ℝ) : HasDerivAt (fun t => h t - h 0) (deriv h x) x := (d x).sub_const _
  have s : ContDiff ℝ 1 (turn h) := contDiff_join (contDiff_const.sub sm) (sm.sub contDiff_const)
    rfl (by rw [(dl 0).deriv, (dr 0).deriv, flat, neg_zero])
  have hd (x : ℝ) : HasDerivAt (turn h) |deriv h x| x := by
    have eq := hasDerivAt_join dl dr (a := 0) rfl (by rw [flat, neg_zero]) x
    by_cases hx : x < 0
    · simpa only [if_pos hx, abs_of_nonpos (left x hx)] using eq
    · simpa only [if_neg hx, abs_of_nonneg (right x (le_of_not_gt hx))] using eq
  exact ⟨sm, s, monotone_of_hasDerivAt_nonneg hd (fun x => abs_nonneg _), fun x => (hd x).deriv, ev, ep⟩

/-- Fold a smooth minimum or maximum into an increasing primitive of its absolute slope. -/
theorem ofExtremum {h op prim} (peak : Bool) (sm : ContDiff ℝ 1 h) (flat : deriv h 0 = 0)
    (left : ∀ x < 0, if peak then 0 ≤ deriv h x else deriv h x ≤ 0)
    (right : ∀ x, 0 ≤ x → if peak then deriv h x ≤ 0 else 0 ≤ deriv h x)
    (ev : ∀ x, op (some x) = some (h x))
    (ep : ∀ x, prim (some x) = some (turn (fun t => if peak then -h t else h t) x)) :
    VariationChange h (turn (fun t => if peak then -h t else h t)) op prim := by
  cases peak
  · exact ofTurn sm flat left right ev ep
  · have nd (x : ℝ) : deriv (fun t => -h t) x = -deriv h x :=
      ((sm.differentiable le_rfl x).hasDerivAt.neg).deriv
    have nf : deriv (fun t => -h t) 0 = 0 := by rw [nd, flat, neg_zero]
    have c := ofTurn (op := fun v => (op v).map Neg.neg) sm.neg nf
      (fun x hx => (nd x).symm ▸ neg_nonpos.mpr (left x hx))
      (fun x hx => (nd x).symm ▸ neg_nonneg.mpr (right x hx)) (fun x => by simp [ev]) ep
    exact ⟨sm, c.smoothPrimitive, c.increasing, fun x => by change deriv (turn fun t => -h t) x = |deriv h x|; rw [c.slope, nd, abs_neg], ev, ep⟩

/-- Travel through an even-power exponent on both sides of its stationary point.
The decreasing-base case traverses a maximum. Both finite traces are retained. -/
theorem constRpowEvenPower (q : ℚ) (pos : decide (0 < q) = true)
    (n : ℕ) (hn : 2 ≤ n) (even : n % 2 = 0) (c zero one minus : Option ℝ)
    (hc : c = some (Numeric.denote (s := .real) q))
    (hz : zero = some (Numeric.denote (s := .real) (0 : ℚ)))
    (ho : one = some (Numeric.denote (s := .real) (1 : ℚ)))
    (hm : minus = some (Numeric.denote (s := .real) (-1 : ℚ))) :
    let h := fun x : ℝ => Real.exp (Real.log (q:ℝ) * x^n)
    VariationChange h (turn (fun x => if decide (q < 1) then -h x else h x))
      (fun v => Functions.powerR.apply c (v.map (·^n))) (fun v =>
        let w := Functions.powerR.apply c (v.map (·^n))
        let up := Value.add w minus
        let down := Value.add one (Value.mul minus w)
        Binding.conditionalValue (Value.lt v zero) (if q < 1 then up else down) (if q < 1 then down else up)) := by
  let h := fun x : ℝ => Real.exp (Real.log (q:ℝ) * x^n)
  have hq : (0:ℝ) < q := by exact_mod_cast (of_decide_eq_true pos : 0 < q)
  have h0 : n ≠ 0 := by omega
  have hn1 : n - 1 ≠ 0 := by omega
  have odd : Odd (n - 1) := Nat.odd_iff.mpr (by omega)
  have hd (x : ℝ) : HasDerivAt h (h x * (Real.log (q:ℝ) * ((n:ℝ) * x^(n-1)))) x :=
    ((hasDerivAt_pow n x).const_mul (Real.log (q:ℝ))).exp
  have hp (x : ℝ) : 0 ≤ h x := (Real.exp_pos _).le
  have smooth : ContDiff ℝ 1 h := (contDiff_const.mul (contDiff_id.pow n)).exp
  have source (x : ℝ) : Functions.powerR.apply c ((some x).map (·^n)) = some (h x) := by
    simp [hc, Numeric.denote, Function2.apply, Functions.powerR, hq, h, Real.rpow_def_of_pos hq]
  have flat : deriv h 0 = 0 := by rw [(hd 0).deriv]; simp [hn1]
  have l x (hx : x < (0:ℝ)) : (n:ℝ) * x^(n-1) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (odd.pow_nonpos hx.le)
  have r x (hx : (0:ℝ) ≤ x) : 0 ≤ (n:ℝ) * x^(n-1) := mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hx _)
  have small (hq1 : q < 1) : Real.log (q:ℝ) ≤ 0 := Real.log_nonpos hq.le (by exact_mod_cast hq1.le)
  have big (hq1 : ¬ q < 1) : 0 ≤ Real.log (q:ℝ) := Real.log_nonneg (by exact_mod_cast (le_of_not_gt hq1))
  apply ofExtremum (decide (q < 1)) smooth flat
  · intro x hx
    rw [(hd x).deriv]
    by_cases a : q < 1
    · simpa [a] using mul_nonneg (hp x) (mul_nonneg_of_nonpos_of_nonpos (small a) (l x hx))
    · simpa [a] using mul_nonpos_of_nonneg_of_nonpos (hp x) (mul_nonpos_of_nonneg_of_nonpos (big a) (l x hx))
  · intro x hx
    rw [(hd x).deriv]
    by_cases a : q < 1
    · simpa [a] using mul_nonpos_of_nonneg_of_nonpos (hp x) (mul_nonpos_of_nonpos_of_nonneg (small a) (r x hx))
    · simpa [a] using mul_nonneg (hp x) (mul_nonneg (big a) (r x hx))
  · exact source
  · intro x
    have center : h 0 = 1 := by simp [h, h0]
    rw [source, hz, ho, hm]
    by_cases a : q < 1 <;> by_cases b : x < 0 <;>
      simp [Numeric.denote, Binding.conditionalValue, Value.lt, Value.mul, Value.add, turn, a, b,
        center, sub_eq_add_neg, add_comm]

/-- A smooth substitution preserves equality of absolute derivatives. The
chart equality includes the critical points of both composed coordinates. -/
theorem length {h k op prim} {f : Scalar} {g : ℝ → ℝ} (c : VariationChange h k op prim) (sg : ContDiff ℝ 1 g)
    (fs : ∀ x, f x = some (g x)) :
    value (Tensor.consValue (some fun x => op (f x)) Tensor.nilValue) =
      value (Tensor.consValue (some fun x => prim (f x)) Tensor.nilValue) := by
  have eq (x : ℝ) : |deriv (k ∘ g) x| = |deriv (h ∘ g) x| := by
    rw [deriv_comp x (c.smoothPrimitive.differentiable le_rfl _) (sg.differentiable le_rfl _),
      deriv_comp x (c.smooth.differentiable le_rfl _) (sg.differentiable le_rfl _), c.slope,
      abs_mul, abs_abs, abs_mul]
  exact (singleton_length (c.smooth.comp sg) (fun x => by simpa [fs] using c.source (g x))
    (w := fun x => some |deriv (h ∘ g) x|) (fun _ => rfl)).trans
    (singleton_length (c.smoothPrimitive.comp sg) (fun x => by simpa [fs] using c.endpoint (g x))
      (fun x => congrArg some (eq x).symm)).symm

theorem directed {h k op prim f down} (c : VariationChange h k op prim) (v : Directed down f) :
    Directed down (fun x => prim (f x)) := by
  obtain ⟨g, sg, mon, fs⟩ := v
  refine ⟨k ∘ g, c.smoothPrimitive.comp sg, ?_, fun x => by simp only [fs]; exact c.endpoint _⟩
  cases down
  · exact c.increasing.comp mon
  · exact c.increasing.comp_antitone mon

theorem interval {h k op prim w} (F : Option ℝ → Option ℝ) (c : VariationChange h k op prim)
    (down swap sl su : Bool) (a b m : Option ℝ) (hm : m = some (Numeric.denote (s := .real) (-1 : ℚ)))
    (v : Directed down (fun x => F (some x)))
    (hw : ∀ x, w x = Value.mask (intervalGuard swap sl su a b x) (some (1:ℝ))) :
    massValue (weightValue (some w) (value (Tensor.consValue (some fun x => op (F (some x))) Tensor.nilValue))) =
      Value.mask (compare (sl || su) a b)
        (if down then Value.add (prim (F a)) (Value.mul m (prim (F b)))
         else Value.add (prim (F b)) (Value.mul m (prim (F a)))) := by
  have directed := c.directed v
  obtain ⟨g, sg, _, fs⟩ := v
  exact (congrArg (fun d => massValue (weightValue (some w) d)) (c.length sg fs)).trans
    (Directed.interval (fun z => prim (F z)) down swap sl su a b m hm directed hw)

/-- For an even power the variation primitive is x·|x|^(n−1) on the whole real line. -/
theorem evenPower (n : ℕ) (hn : 2 ≤ n) (even : n % 2 = 0) :
    VariationChange (fun x : ℝ => x^n) (turn (fun x => x^n)) (fun v => v.map (·^n))
      (fun v => Value.mul v ((Value.abs v).map (·^(n-1)))) := by
  have h0 : n ≠ 0 := by omega
  have h1 : n-1 ≠ 0 := by omega
  have odd : Odd (n-1) := Nat.odd_iff.mpr (by omega)
  have d (x : ℝ) := (hasDerivAt_pow n x).deriv
  apply ofTurn (h := fun x : ℝ => x^n) (contDiff_id.pow n) (by rw [d]; simp [h1])
  · intro x hx
    rw [d]
    exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (odd.pow_nonpos hx.le)
  · intro x hx
    rw [d]
    exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hx _)
  · exact fun _ => rfl
  · intro x
    have prod : x * x^(n-1) = x^n := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    by_cases hx : x < 0
    · simp [Value.abs, Value.mul, turn, hx, abs_of_neg hx, odd.neg_pow, h0, prod]
    · simp [Value.abs, Value.mul, turn, hx, abs_of_nonneg (le_of_not_gt hx), h0, prod]

theorem square : VariationChange (fun x : ℝ => x^2) (turn (fun x => x^2)) (fun v => v.map (·^2))
    (fun v => Value.mul v (Value.abs v)) := by
  have h := evenPower 2 (by decide) rfl
  refine ⟨h.smooth, h.smoothPrimitive, h.increasing, h.slope, h.source, fun x => ?_⟩
  simpa [Value.abs] using h.endpoint x

/-- Use the signed displacement from the minimum to evaluate both sides of cosh. -/
theorem cosh (zero one minus : Option ℝ)
    (hz : zero = some (Numeric.denote (s := .real) (0 : ℚ)))
    (ho : one = some (Numeric.denote (s := .real) (1 : ℚ)))
    (hm : minus = some (Numeric.denote (s := .real) (-1 : ℚ))) :
    VariationChange Real.cosh (turn Real.cosh) Functions.coshR.apply (fun v =>
      let h := Functions.coshR.apply v
      Binding.conditionalValue (Value.lt v zero) (Value.add one (Value.mul minus h)) (Value.add h minus)) := by
  apply ofTurn Real.contDiff_cosh (by rw [(Real.hasDerivAt_cosh _).deriv, Real.sinh_zero])
    (fun x hx => by rw [(Real.hasDerivAt_cosh _).deriv]; exact Real.sinh_nonpos_iff.mpr hx.le)
    (fun x hx => by rw [(Real.hasDerivAt_cosh _).deriv]; exact Real.sinh_nonneg_iff.mpr hx)
  · intro x; simp [Function1.apply, Functions.coshR]
  · intro x
    rw [hz, ho, hm]
    by_cases hx : x < 0 <;>
      simp [Numeric.denote, Function1.apply, Functions.coshR, Binding.conditionalValue, Value.lt, Value.mul,
        Value.add, turn, hx, sub_eq_add_neg]

end VariationChange

/-- The real source evaluates everywhere to one smooth coordinate. -/
def SmoothSource (f : Scalar) : Prop :=
  ∃ g : ℝ → ℝ, ContDiff ℝ 1 g ∧ ∀ x, f x = some (g x)

theorem Directed.smoothSource {down f} (v : Directed down f) : SmoothSource f := by
  obtain ⟨g, hg, _, src⟩ := v
  exact ⟨g, hg, src⟩

theorem VariationChange.smoothSource {h k op prim down f} (c : VariationChange h k op prim)
    (v : Directed down f) : SmoothSource (fun x => op (f x)) := by
  obtain ⟨g, hg, _, src⟩ := v
  exact ⟨h ∘ g, c.smooth.comp hg, fun x => by change op (f x) = some (h (g x)); rw [src]; exact c.source _⟩

/-- A nonzero signed weight can be taken out of a masked smooth-coordinate
mass even if the guard is partial or the unweighted integral diverges. -/
theorem scale_masked_mass {f w : Scalar} (hf : SmoothSource f) {c : ℝ} (C : Option ℝ) (hC : C = some c) (hc : c ≠ 0)
    {g : ℝ → Option Bool} (hw : ∀ x, w x = Value.mask (g x) (some c))
    {z : Option ℝ}
    (hz : massValue (weightValue (some fun x => Value.mask (g x) (some (1:ℝ)))
      (value (Tensor.consValue (some f) Tensor.nilValue))) = z) :
    massValue (weightValue (some w) (value (Tensor.consValue (some f) Tensor.nilValue))) =
      Value.mul C z := by
  subst C
  obtain ⟨k, hk, src⟩ := hf
  rw [← hz, singleton_length hk src (w := fun x => some |deriv k x|) (fun _ => rfl)]
  simp only [weight_weight_lebesgue, weighted_lebesgue_mass_bridge, Model.densityMassValue_eq]
  change partialIntegral volume (fun x : ℝ => Value.mul (some |deriv k x|) (w x)) =
    Value.mul (some c) (partialIntegral volume
      (fun x : ℝ => Value.mul (some |deriv k x|) (Value.mask (g x) (some 1))))
  have factor (x : ℝ) : Value.mul (some |deriv k x|) (w x) =
      Value.mul (some c) (Value.mul (some |deriv k x|) (Value.mask (g x) (some 1))) := by
    rw [hw]
    rcases g x with _ | _ | _ <;> simp [Value.mask, Value.mul, mul_comm]
  simp_rw [factor]
  exact partialIntegral_scale_nonzero volume c hc _

end QSym.Distribution.GraphFibre.Coordinates.Grid
