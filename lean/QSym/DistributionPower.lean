import QSym.DistributionLog
import Mathlib.Analysis.SpecialFunctions.Integrals

/-!
A power of the axis between two bounds on the positive axis.

The exponent is any term that does not mention the axis: a number that is no
integer, as in `x^(1/3)`, or a parameter, as in `x^a`. Off the positive axis
such a power is defined or not by what the exponent is, so the value is
observed where the guard of the bounds is on the positive axis by its form:
the lower bound is a positive number. There the power is continuous. Its
antiderivative is `x^(E+1)/(E+1)` where `E+1` is not zero and `log x` where it
is, and the two cases stand under their masks. On the positive axis a product
of powers of the axis is the power of the sum of the exponents, the root is
the power one half, and an inverse negates the exponent.
-/

namespace QSym.Distribution.StepSource
open MeasureTheory Set Filter Topology

/-- A power of the axis under an optional factor that does not mention the
axis, on the positive axis. Nothing is said of the rest of the axis. -/
structure PowerOn (v : ℝ → Option ℝ) (S : Option (Option ℝ)) (E : Option ℝ) : Prop where
  equation : ∀ x : ℝ, 0 < x → v x = scaleBy S (E.map fun r => x ^ r)

/-- The axis is its first power. -/
theorem PowerOn.axis {o : Option ℝ} (ho : o = some (Numeric.denote (s := .real) (1 : ℚ))) :
    PowerOn (fun x => some x) none o :=
  ⟨fun x _ => by
    subst ho
    simp [scaleBy, Numeric.denote]⟩

/-- A natural power of the axis, with the literal of its exponent. -/
theorem PowerOn.natural (k : ℕ) (q : ℚ) (hq : decide (q = (k : ℚ)) = true) {e : Option ℝ}
    (he : e = some (Numeric.denote (s := .real) q)) :
    PowerOn (fun x => (some x : Option ℝ).map (fun y : ℝ => y ^ k)) none e :=
  ⟨fun x _ => by
    have hq' : q = (k : ℚ) := of_decide_eq_true hq
    subst he hq'
    simp [scaleBy, Numeric.denote]⟩

/-- A power of the axis whose exponent is any term. -/
theorem PowerOn.power (e : Option ℝ) :
    PowerOn (fun x => Functions.powerR.apply (some x) e) none e :=
  ⟨fun x hx => by
    cases e with
    | none => rfl
    | some r =>
      have hd : 0 < x ∨ x = 0 ∧ (0 : ℝ) ≤ r ∨ x < 0 ∧ ∃ n : ℤ, r = n := Or.inl hx
      show Functions.powerR.apply (some x) (some r) = some (x ^ r)
      simp only [Function2.apply, Functions.powerR, Option.some_bind]
      exact if_pos hd⟩

/-- The root of the axis is the power one half. -/
theorem PowerOn.root {h : Option ℝ} (hh : h = some (Numeric.denote (s := .real) (1 / 2 : ℚ))) :
    PowerOn (fun x => Functions.sqrtR.apply (some x)) none h :=
  ⟨fun x hx => by
    subst hh
    have hr : (Numeric.denote (s := .real) (1 / 2 : ℚ) : ℝ) = 1 / 2 := by
      simp [Numeric.denote]
    simp only [scaleBy, Option.map_some', hr]
    simp [Function1.apply, Functions.sqrtR, hx.le, Real.sqrt_eq_rpow]⟩

/-- The inverse of a power negates its exponent. -/
theorem PowerOn.inv {f : ℝ → Option ℝ} {E m : Option ℝ}
    (hm : m = some (Numeric.denote (s := .real) (-1 : ℚ))) (hf : PowerOn f none E) :
    PowerOn (fun x => Value.inv (f x)) none (Value.mul m E) :=
  ⟨fun x hx => by
    subst hm
    show Value.inv (f x) = _
    rw [hf.equation x hx]
    cases E with
    | none => rfl
    | some r =>
      have hp : x ^ r ≠ 0 := (Real.rpow_pos_of_pos hx r).ne'
      simp [scaleBy, Value.inv, Value.mul, Numeric.denote, hp, Real.rpow_neg hx.le]⟩

/-- A factor that does not mention the axis, on the left. -/
theorem PowerOn.scaleLeft (c : Option ℝ) {g : ℝ → Option ℝ} {S : Option (Option ℝ)}
    {E : Option ℝ} (hg : PowerOn g S E) :
    PowerOn (fun x => Value.mul c (g x)) (joinScale (some c) S) E :=
  ⟨fun x hx => by
    show Value.mul c (g x) = _
    rw [hg.equation x hx]
    cases S with
    | none => rfl
    | some d => cases c <;> cases d <;> cases E <;> simp [scaleBy, joinScale, Value.mul, mul_assoc]⟩

/-- A factor that does not mention the axis, on the right. -/
theorem PowerOn.scaleRight (c : Option ℝ) {g : ℝ → Option ℝ} {S : Option (Option ℝ)}
    {E : Option ℝ} (hg : PowerOn g S E) :
    PowerOn (fun x => Value.mul (g x) c) (joinScale S (some c)) E :=
  ⟨fun x hx => by
    show Value.mul (g x) c = _
    rw [hg.equation x hx]
    cases S with
    | none => cases c <;> cases E <;> simp [scaleBy, joinScale, Value.mul, mul_comm]
    | some d =>
      cases c <;> cases d <;> cases E <;>
        simp [scaleBy, joinScale, Value.mul, mul_assoc, mul_comm, mul_left_comm]⟩

/-- A product of two powers: the exponents add. -/
theorem PowerOn.mul {f g : ℝ → Option ℝ} {S T : Option (Option ℝ)} {E₁ E₂ : Option ℝ}
    (hf : PowerOn f S E₁) (hg : PowerOn g T E₂) :
    PowerOn (fun x => Value.mul (f x) (g x)) (joinScale S T) (Value.add E₁ E₂) :=
  ⟨fun x hx => by
    show Value.mul (f x) (g x) = _
    rw [hf.equation x hx, hg.equation x hx]
    cases E₁ with
    | none =>
      rcases S with _ | _ | c <;> rcases T with _ | _ | d <;> cases E₂ <;>
        simp [scaleBy, joinScale, Value.mul, Value.add]
    | some r₁ =>
      cases E₂ with
      | none =>
        rcases S with _ | _ | c <;> rcases T with _ | _ | d <;>
          simp [scaleBy, joinScale, Value.mul, Value.add]
      | some r₂ =>
        rcases S with _ | _ | c <;> rcases T with _ | _ | d <;>
          simp [scaleBy, joinScale, Value.mul, Value.add, Real.rpow_add hx] <;> ring⟩

/-! Around another point of the axis: the axis plus a closed term under the
powers is the axis moved by that term, and all of the above is about the
value at the axis plus the point. -/

private theorem moved (s : ℚ) {c : Option ℝ}
    (hc : c = some (Numeric.denote (s := .real) (-s))) (y : ℝ) :
    Value.add (some (y + (s : ℝ))) c = some y := by
  subst hc
  simp [Value.add, Numeric.denote]

private theorem moved' (s : ℚ) {c : Option ℝ}
    (hc : c = some (Numeric.denote (s := .real) (-s))) (y : ℝ) :
    Value.add c (some (y + (s : ℝ))) = some y := by
  subst hc
  simp [Value.add, Numeric.denote]

/-- The axis plus a closed term is the first power of the moved axis. -/
theorem PowerOn.axis_shifted (s : ℚ) {c o : Option ℝ}
    (hc : c = some (Numeric.denote (s := .real) (-s)))
    (ho : o = some (Numeric.denote (s := .real) (1 : ℚ))) :
    PowerOn (fun y => Value.add (some (y + (s : ℝ))) c) none o := by
  simp only [moved s hc]
  exact PowerOn.axis ho

/-- The same with the closed term first. -/
theorem PowerOn.axis_shifted' (s : ℚ) {c o : Option ℝ}
    (hc : c = some (Numeric.denote (s := .real) (-s)))
    (ho : o = some (Numeric.denote (s := .real) (1 : ℚ))) :
    PowerOn (fun y => Value.add c (some (y + (s : ℝ)))) none o := by
  simp only [moved' s hc]
  exact PowerOn.axis ho

/-- A natural power of the axis plus a closed term. -/
theorem PowerOn.natural_shifted (s : ℚ) {c : Option ℝ}
    (hc : c = some (Numeric.denote (s := .real) (-s))) (k : ℕ) (q : ℚ)
    (hq : decide (q = (k : ℚ)) = true) {e : Option ℝ}
    (he : e = some (Numeric.denote (s := .real) q)) :
    PowerOn (fun y => (Value.add (some (y + (s : ℝ))) c).map (fun z : ℝ => z ^ k)) none e := by
  simp only [moved s hc]
  exact PowerOn.natural k q hq he

/-- The same with the closed term first. -/
theorem PowerOn.natural_shifted' (s : ℚ) {c : Option ℝ}
    (hc : c = some (Numeric.denote (s := .real) (-s))) (k : ℕ) (q : ℚ)
    (hq : decide (q = (k : ℚ)) = true) {e : Option ℝ}
    (he : e = some (Numeric.denote (s := .real) q)) :
    PowerOn (fun y => (Value.add c (some (y + (s : ℝ)))).map (fun z : ℝ => z ^ k)) none e := by
  simp only [moved' s hc]
  exact PowerOn.natural k q hq he

/-- A power of the axis plus a closed term whose exponent is any term. -/
theorem PowerOn.power_shifted (s : ℚ) {c : Option ℝ}
    (hc : c = some (Numeric.denote (s := .real) (-s))) (e : Option ℝ) :
    PowerOn (fun y => Functions.powerR.apply (Value.add (some (y + (s : ℝ))) c) e) none e := by
  simp only [moved s hc]
  exact PowerOn.power e

/-- The same with the closed term first. -/
theorem PowerOn.power_shifted' (s : ℚ) {c : Option ℝ}
    (hc : c = some (Numeric.denote (s := .real) (-s))) (e : Option ℝ) :
    PowerOn (fun y => Functions.powerR.apply (Value.add c (some (y + (s : ℝ)))) e) none e := by
  simp only [moved' s hc]
  exact PowerOn.power e

/-- The root of the axis plus a closed term. -/
theorem PowerOn.root_shifted (s : ℚ) {c h : Option ℝ}
    (hc : c = some (Numeric.denote (s := .real) (-s)))
    (hh : h = some (Numeric.denote (s := .real) (1 / 2 : ℚ))) :
    PowerOn (fun y => Functions.sqrtR.apply (Value.add (some (y + (s : ℝ))) c)) none h := by
  simp only [moved s hc]
  exact PowerOn.root hh

/-- The same with the closed term first. -/
theorem PowerOn.root_shifted' (s : ℚ) {c h : Option ℝ}
    (hc : c = some (Numeric.denote (s := .real) (-s)))
    (hh : h = some (Numeric.denote (s := .real) (1 / 2 : ℚ))) :
    PowerOn (fun y => Functions.sqrtR.apply (Value.add c (some (y + (s : ℝ))))) none h := by
  simp only [moved' s hc]
  exact PowerOn.root hh

/-- A bound that is a number, moved by a number. -/
theorem moved_number {a σ : Option ℝ} (p q : ℚ)
    (ha : a = some (Numeric.denote (s := .real) p))
    (hσ : σ = some (Numeric.denote (s := .real) q)) :
    Value.add a σ = some (Numeric.denote (s := .real) (p + q)) := by
  subst ha hσ
  simp [Value.add, Numeric.denote]

private theorem compare_power (s : Bool) (l u : ℝ) :
    compare s (some l) (some u) = some (decide (if s = true then l < u else l ≤ u)) := by
  cases s <;> simp [compare, Value.lt, Value.le]

private theorem power_guard (swap sl su : Bool) (l u x : ℝ)
    (hx : (if sl = true then l < x else l ≤ x) ∧ (if su = true then x < u else x ≤ u)) :
    intervalGuard swap sl su (some l) (some u) x = some true := by
  obtain ⟨h1, h2⟩ := hx
  cases swap <;> cases sl <;> cases su <;>
    simp_all [intervalGuard, compare, Value.and, Value.lt, Value.le]

/-- The integral of a power between two positive bounds, in both cases of
its exponent. -/
theorem power_integral {l u r : ℝ} (hl : 0 < l) (hlu : l ≤ u) :
    IntegrableOn (fun x : ℝ => x ^ r) (Ioo l u) volume ∧
      (∫ x in Ioo l u, x ^ r) =
        if r + 1 ≠ 0 then (u ^ (r + 1) - l ^ (r + 1)) * (r + 1)⁻¹
        else Real.log u - Real.log l := by
  have hu : 0 < u := lt_of_lt_of_le hl hlu
  have h0 : (0 : ℝ) ∉ Set.uIcc l u := by
    rw [Set.uIcc_of_le hlu]
    intro h
    exact absurd h.1 (not_le.2 hl)
  have hi : IntervalIntegrable (fun x : ℝ => x ^ r) volume l u :=
    intervalIntegral.intervalIntegrable_rpow (Or.inr h0)
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioo_of_le hlu).1 hi, ?_⟩
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hlu]
  by_cases hr : r + 1 ≠ 0
  · rw [if_pos hr, integral_rpow (Or.inr ⟨fun h => hr (by rw [h]; norm_num), h0⟩), div_eq_mul_inv]
  · rw [if_neg hr]
    have hr' : r = -1 := by
      have := not_not.1 hr
      linarith
    subst hr'
    have he : (fun x : ℝ => x ^ (-1 : ℝ)) = fun x => x⁻¹ := by
      funext x
      exact Real.rpow_neg_one x
    rw [he, integral_inv_of_pos hl hu, Real.log_div hu.ne' hl.ne']

/-- Between a lower bound that is a positive number and any upper bound:
under the mask of their comparison and under the factor, the difference of
`x^(E+1)/(E+1)` where `E+1` is not zero, and that of the logarithm where it
is. The guard of the bounds is on the positive axis, where the power is
defined whatever its exponent is. So the value is missing only with the
exponent, the factor or the upper bound, and then the weight is undefined at
a point: the observation is one that adds. -/
private theorem power_observation (swap sl su : Bool) {a b : Option ℝ} {v : ℝ → Option ℝ}
    {S : Option (Option ℝ)} {E s o m : Option ℝ} (l₀ : ℚ) (hl₀ : decide (0 < l₀) = true)
    (ha : a = some (Numeric.denote (s := .real) l₀)) (hv : PowerOn v S E)
    (ho : o = some (Numeric.denote (s := .real) (1 : ℚ)))
    (hm : m = some (Numeric.denote (s := .real) (-1 : ℚ)))
    (hs : s = Value.add E o) :
    ∃ out : Option ℝ,
      Value.mask (compare (sl || su) a b) (scaleBy S (Value.add
        (Value.mask (Value.nonzero s)
          (Value.mul (Value.add (Functions.powerR.apply b s)
            (Value.mul m (Functions.powerR.apply a s))) (Value.inv s)))
        (Value.mask (Value.not (Value.nonzero s))
          (Value.add (Functions.logR.apply b) (Value.mul m (Functions.logR.apply a)))))) = out ∧
      partialIntegral volume (fun x => Value.mask (intervalGuard swap sl su a b x) (v x)) = out ∧
      (out = none → ∃ x, Value.mask (intervalGuard swap sl su a b x) (v x) = none) := by
  have hl : (0 : ℝ) < (l₀ : ℝ) := by exact_mod_cast of_decide_eq_true hl₀
  have hA : a = some (l₀ : ℝ) := by rw [ha]; simp [Numeric.denote]
  have hO : o = some (1 : ℝ) := by rw [ho]; simp [Numeric.denote]
  have hM : m = some (-1 : ℝ) := by rw [hm]; simp [Numeric.denote]
  subst hA hO hM hs
  generalize (l₀ : ℝ) = l at hl
  have missing : ∀ (f : ℝ → Option ℝ) (y : ℝ), f y = none → partialIntegral volume f = none := by
    intro f y hy
    apply if_neg
    intro hd
    obtain ⟨r, hr⟩ := hd.1 y
    rw [hy] at hr
    cases hr
  cases b with
  | none =>
    have hn : compare (sl || su) (some l) none = none := by cases sl <;> cases su <;> rfl
    have hpoint : Value.mask (intervalGuard swap sl su (some l) none (l + 1)) (v (l + 1)) = none := by
      cases swap <;> cases sl <;> cases su <;>
        simp [intervalGuard, compare, Value.and, Value.lt, Value.le, Value.mask]
    refine ⟨none, by rw [hn]; rfl, missing _ (l + 1) hpoint, fun _ => ⟨l + 1, hpoint⟩⟩
  | some u =>
    have hf : Masked (fun x => Value.mask (intervalGuard swap sl su (some l) (some u) x) (v x))
        (intervalGuard swap sl su (some l) (some u)) v := ⟨fun _ => rfl⟩
    rw [compare_power]
    by_cases hT : (if (sl || su) = true then l < u else l ≤ u)
    · have hlu : l ≤ u := by
        split_ifs at hT
        · exact hT.le
        · exact hT
      have hu : 0 < u := lt_of_lt_of_le hl hlu
      rw [decide_eq_true hT]
      -- A point of the guard, and every point of it is positive.
      have hmid : (if sl = true then l < (l + u) / 2 else l ≤ (l + u) / 2) ∧
          (if su = true then (l + u) / 2 < u else (l + u) / 2 ≤ u) := by
        cases sl <;> cases su <;> simp at hT ⊢ <;> constructor <;> linarith
      have hpos : ∀ x : ℝ, ((if sl = true then l < x else l ≤ x) ∧
          (if su = true then x < u else x ≤ u)) → 0 < x := fun x hx => by
        obtain ⟨h1, _⟩ := hx
        cases sl
        · have h1' : l ≤ x := h1
          linarith
        · have h1' : l < x := h1
          linarith
      -- Where the value is missing at that point, so is the weight.
      have absent : v ((l + u) / 2) = none →
          Value.mask (intervalGuard swap sl su (some l) (some u) ((l + u) / 2)) (v ((l + u) / 2)) =
            none := fun h => by
        rw [power_guard swap sl su l u _ hmid, h]
        rfl
      cases E with
      | none =>
        have hnone : v ((l + u) / 2) = none := by
          rw [hv.equation _ (hpos _ hmid)]
          rcases S with _ | _ | c <;> rfl
        refine ⟨none, by rcases S with _ | _ | c <;> rfl,
          interval_observation_missing swap sl su l u hf hmid hnone, fun _ => ⟨_, absent hnone⟩⟩
      | some r =>
        have hbu : Functions.powerR.apply (some u) (some (r + 1)) = some (u ^ (r + 1)) := by
          simp only [Function2.apply, Functions.powerR, Option.some_bind]
          exact if_pos (Or.inl hu)
        have hbl : Functions.powerR.apply (some l) (some (r + 1)) = some (l ^ (r + 1)) := by
          simp only [Function2.apply, Functions.powerR, Option.some_bind]
          exact if_pos (Or.inl hl)
        obtain ⟨hint, hval⟩ := power_integral (r := r) hl hlu
        -- The two cases of the exponent, as the result has them.
        have hcases : Value.add
            (Value.mask (Value.nonzero (Value.add (some r) (some (1 : ℝ))))
              (Value.mul (Value.add (Functions.powerR.apply (some u) (Value.add (some r) (some 1)))
                (Value.mul (some (-1 : ℝ))
                  (Functions.powerR.apply (some l) (Value.add (some r) (some 1)))))
                (Value.inv (Value.add (some r) (some (1 : ℝ))))))
            (Value.mask (Value.not (Value.nonzero (Value.add (some r) (some (1 : ℝ)))))
              (Value.add (Functions.logR.apply (some u))
                (Value.mul (some (-1 : ℝ)) (Functions.logR.apply (some l))))) =
            some (∫ x in Ioo l u, x ^ r) := by
          rw [hval]
          show Value.add (Value.mask (Value.nonzero (some (r + 1)))
            (Value.mul (Value.add (Functions.powerR.apply (some u) (some (r + 1)))
              (Value.mul (some (-1 : ℝ)) (Functions.powerR.apply (some l) (some (r + 1)))))
              (Value.inv (some (r + 1))))) _ = _
          rw [hbu, hbl]
          by_cases hr : r + 1 ≠ 0
          · simp [Value.nonzero, Value.not, Value.mask, Value.mul, Value.add, Value.inv, hr,
              Function1.apply, Functions.logR, hu, hl, sub_eq_add_neg]
          · have hz : r + 1 = 0 := not_not.1 hr
            simp [Value.nonzero, Value.not, Value.mask, Value.mul, Value.add, Value.inv, hz,
              Function1.apply, Functions.logR, hu, hl, sub_eq_add_neg]
        rw [hcases]
        rcases S with _ | _ | c
        · -- No factor.
          have hg : ∀ x : ℝ, ((if sl = true then l < x else l ≤ x) ∧
              (if su = true then x < u else x ≤ u)) → v x = some (x ^ r) := fun x hx => by
            rw [hv.equation x (hpos x hx)]
            rfl
          exact ⟨_, rfl, (interval_observation_value swap sl su l u hf hg).1 hint,
            fun h => by cases h⟩
        · -- A factor that is missing.
          have hnone : v ((l + u) / 2) = none := by
            rw [hv.equation _ (hpos _ hmid)]
            rfl
          exact ⟨none, rfl, interval_observation_missing swap sl su l u hf hmid hnone,
            fun _ => ⟨_, absent hnone⟩⟩
        · -- A factor.
          have hg : ∀ x : ℝ, ((if sl = true then l < x else l ≤ x) ∧
              (if su = true then x < u else x ≤ u)) → v x = some (c * x ^ r) := fun x hx => by
            rw [hv.equation x (hpos x hx)]
            rfl
          have hint' : IntegrableOn (fun x : ℝ => c * x ^ r) (Ioo l u) volume := hint.const_mul c
          have hval' : (∫ x in Ioo l u, c * x ^ r) = c * ∫ x in Ioo l u, x ^ r :=
            integral_const_mul c _
          refine ⟨_, rfl, ?_, fun h => by cases h⟩
          rw [(interval_observation_value swap sl su l u hf hg).1 hint', hval']
          rfl
    · rw [decide_eq_false hT]
      exact ⟨some 0, rfl, interval_observation_empty swap sl su l u hf hT, fun h => by cases h⟩

/-- The observation between such bounds. -/
theorem power_between (swap sl su : Bool) {a b : Option ℝ} {v : ℝ → Option ℝ}
    {S : Option (Option ℝ)} {E s o m : Option ℝ} (l₀ : ℚ) (hl₀ : decide (0 < l₀) = true)
    (ha : a = some (Numeric.denote (s := .real) l₀)) (hv : PowerOn v S E)
    (ho : o = some (Numeric.denote (s := .real) (1 : ℚ)))
    (hm : m = some (Numeric.denote (s := .real) (-1 : ℚ)))
    (hs : s = Value.add E o) :
    partialIntegral volume (fun x => Value.mask (intervalGuard swap sl su a b x) (v x)) =
      Value.mask (compare (sl || su) a b) (scaleBy S (Value.add
        (Value.mask (Value.nonzero s)
          (Value.mul (Value.add (Functions.powerR.apply b s)
            (Value.mul m (Functions.powerR.apply a s))) (Value.inv s)))
        (Value.mask (Value.not (Value.nonzero s))
          (Value.add (Functions.logR.apply b) (Value.mul m (Functions.logR.apply a)))))) := by
  obtain ⟨out, hout, hI, _⟩ := power_observation swap sl su l₀ hl₀ ha hv ho hm hs
  rw [hout]
  exact hI

/-- The same as a summand of a sum of observations. -/
theorem power_piece (swap sl su : Bool) {a b : Option ℝ} {f v : ℝ → Option ℝ}
    {S : Option (Option ℝ)} {E s o m : Option ℝ} (l₀ : ℚ) (hl₀ : decide (0 < l₀) = true)
    (hf : Masked f (intervalGuard swap sl su a b) v)
    (ha : a = some (Numeric.denote (s := .real) l₀)) (hv : PowerOn v S E)
    (ho : o = some (Numeric.denote (s := .real) (1 : ℚ)))
    (hm : m = some (Numeric.denote (s := .real) (-1 : ℚ)))
    (hs : s = Value.add E o) :
    Piece f (Value.mask (compare (sl || su) a b) (scaleBy S (Value.add
        (Value.mask (Value.nonzero s)
          (Value.mul (Value.add (Functions.powerR.apply b s)
            (Value.mul m (Functions.powerR.apply a s))) (Value.inv s)))
        (Value.mask (Value.not (Value.nonzero s))
          (Value.add (Functions.logR.apply b) (Value.mul m (Functions.logR.apply a))))))) := by
  have hfe : f = fun x => Value.mask (intervalGuard swap sl su a b x) (v x) :=
    funext hf.equation
  obtain ⟨out, hout, hI, hN⟩ := power_observation swap sl su l₀ hl₀ ha hv ho hm hs
  rw [hfe, hout]
  exact Piece.of_integral hI hN

/-! Around another point as a summand: an observation that adds stays one
where its weight is moved along the axis. -/

/-- A weight moved along the axis is observed as the weight is. -/
theorem Piece.translate {f : ℝ → Option ℝ} {out : Option ℝ} (s : ℝ)
    (h : Piece (fun y => f (y + s)) out) : Piece f out := by
  refine Piece.of_integral ?_ fun hn => ?_
  · rw [← partialIntegral_translate s f]
    exact h.integral
  · rcases h with ⟨_, _, ho⟩ | ⟨⟨y, hy⟩, _⟩
    · rw [ho] at hn
      cases hn
    · exact ⟨y + s, hy⟩

private theorem power_compare_shift (t : Bool) (a b : Option ℝ) (σ : ℝ) :
    compare t (Value.add a (some σ)) (Value.add b (some σ)) = compare t a b := by
  cases a <;> cases b <;> cases t <;> simp [compare, Value.add, Value.lt, Value.le]

private theorem power_guard_shift (swap sl su : Bool) (a b : Option ℝ) (s y : ℝ) :
    intervalGuard swap sl su (Value.add a (some (-s))) (Value.add b (some (-s))) y =
      intervalGuard swap sl su a b (y + s) := by
  have hl : ∀ t : Bool, compare t (Value.add a (some (-s))) (some y) = compare t a (some (y + s)) := by
    intro t
    cases a with
    | none => cases t <;> rfl
    | some l =>
      have h1 : l + -s < y ↔ l < y + s := by constructor <;> intro h <;> linarith
      have h2 : l + -s ≤ y ↔ l ≤ y + s := by constructor <;> intro h <;> linarith
      cases t <;> simp [compare, Value.add, Value.lt, Value.le, h1, h2]
  have hu : ∀ t : Bool, compare t (some y) (Value.add b (some (-s))) = compare t (some (y + s)) b := by
    intro t
    cases b with
    | none => cases t <;> rfl
    | some u =>
      have h1 : y < u + -s ↔ y + s < u := by constructor <;> intro h <;> linarith
      have h2 : y ≤ u + -s ↔ y + s ≤ u := by constructor <;> intro h <;> linarith
      cases t <;> simp [compare, Value.add, Value.lt, Value.le, h1, h2]
  cases swap <;> simp only [intervalGuard, hl, hu]

/-- A summand around a point `s` between two bounds: the summand moved to
zero between the bounds moved along with it. -/
theorem shift_piece (swap sl su : Bool) {a b σ : Option ℝ} {f v : ℝ → Option ℝ} (s : ℚ)
    {X : Option ℝ} (hσ : σ = some (Numeric.denote (s := .real) (-s)))
    (hf : Masked f (intervalGuard swap sl su a b) v)
    (h : Piece (fun y => Value.mask
        (intervalGuard swap sl su (Value.add a σ) (Value.add b σ) y) (v (y + (s : ℝ))))
      (Value.mask (compare (sl || su) (Value.add a σ) (Value.add b σ)) X)) :
    Piece f (Value.mask (compare (sl || su) a b) X) := by
  have hfe : f = fun x => Value.mask (intervalGuard swap sl su a b x) (v x) :=
    funext hf.equation
  have hs : σ = some (-(s : ℝ)) := by rw [hσ]; simp [Numeric.denote]
  subst hs
  rw [power_compare_shift] at h
  simp only [power_guard_shift] at h
  rw [hfe]
  exact Piece.translate (s : ℝ) h

end QSym.Distribution.StepSource
