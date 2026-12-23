import QSym.DistributionLog
import QSym.DistributionRoot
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

/-- The root of an inverse is the inverse of the root. -/
theorem PowerOn.under {g : ℝ → Option ℝ} {S : Option (Option ℝ)} {E : Option ℝ}
    (h : PowerOn (fun x => Value.inv (Functions.sqrtR.apply (g x))) S E) :
    PowerOn (fun x => Functions.sqrtR.apply (Value.inv (g x))) S E := by
  simpa only [sqrt_inverse] using h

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
private theorem power_observation_above (swap sl su : Bool) {a b : Option ℝ}
    {v : ℝ → Option ℝ} {S : Option (Option ℝ)} {E s o m : Option ℝ} {l : ℝ} (hl : 0 < l)
    (hA : a = some l) (hv : PowerOn v S E)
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
  have hO : o = some (1 : ℝ) := by rw [ho]; simp [Numeric.denote]
  have hM : m = some (-1 : ℝ) := by rw [hm]; simp [Numeric.denote]
  subst hA hO hM hs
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
      (out = none → ∃ x, Value.mask (intervalGuard swap sl su a b x) (v x) = none) :=
  power_observation_above swap sl su (l := (l₀ : ℝ)) (by exact_mod_cast of_decide_eq_true hl₀)
    (by rw [ha]; simp [Numeric.denote]) hv ho hm hs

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

/-- The same from a lower bound that is no number but above zero: the
comparison with the literal zero holds, which is what the certificates of the
scalar simplifier say of a term such as `log(2)`. -/
theorem power_between_positive (swap sl su : Bool) {a b : Option ℝ} {v : ℝ → Option ℝ}
    {S : Option (Option ℝ)} {E s o m z : Option ℝ}
    (hz : z = some (Numeric.denote (s := .real) (0 : ℚ))) (ha : Value.lt z a = some true)
    (hv : PowerOn v S E) (ho : o = some (Numeric.denote (s := .real) (1 : ℚ)))
    (hm : m = some (Numeric.denote (s := .real) (-1 : ℚ)))
    (hs : s = Value.add E o) :
    partialIntegral volume (fun x => Value.mask (intervalGuard swap sl su a b x) (v x)) =
      Value.mask (compare (sl || su) a b) (scaleBy S (Value.add
        (Value.mask (Value.nonzero s)
          (Value.mul (Value.add (Functions.powerR.apply b s)
            (Value.mul m (Functions.powerR.apply a s))) (Value.inv s)))
        (Value.mask (Value.not (Value.nonzero s))
          (Value.add (Functions.logR.apply b) (Value.mul m (Functions.logR.apply a)))))) := by
  subst hz
  rcases a with _ | l
  · cases ha
  have hl : (0 : ℝ) < l := by simpa [Value.lt, Numeric.denote] using ha
  obtain ⟨out, hout, hI, _⟩ := power_observation_above swap sl su hl rfl hv ho hm hs
  rw [hout]
  exact hI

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

/-! From zero on.

At zero a power with a real exponent is defined exactly where the exponent
is not negative, so a lower bound that is zero and not strict asks that of
the exponent: under the guard of it the value is integrable, as the sum of
the exponents is then not negative either. The other factors of the product
must be defined at zero by their form: the axis, its natural powers and its
root. A lower bound that is zero and strict leaves zero out; next to it the
power is integrable exactly where the sum of the exponents is above minus
one. -/

/-- A power of the axis that is defined at zero by its form: on the positive
axis the factor times `x^E` with an exponent that is not negative, and at
zero the factor times a number. -/
structure PowerTotal (v : ℝ → Option ℝ) (S : Option (Option ℝ)) (E : Option ℝ) : Prop where
  on : PowerOn v S E
  exponent : ∃ t : ℝ, E = some t ∧ 0 ≤ t
  zero : ∃ w : ℝ, v 0 = scaleBy S (some w)

theorem PowerTotal.axis {o : Option ℝ} (ho : o = some (Numeric.denote (s := .real) (1 : ℚ))) :
    PowerTotal (fun x => some x) none o :=
  ⟨PowerOn.axis ho, ⟨1, by rw [ho]; simp [Numeric.denote], zero_le_one⟩, ⟨0, rfl⟩⟩

theorem PowerTotal.natural (k : ℕ) (q : ℚ) (hq : decide (q = (k : ℚ)) = true) {e : Option ℝ}
    (he : e = some (Numeric.denote (s := .real) q)) :
    PowerTotal (fun x => (some x : Option ℝ).map (fun y : ℝ => y ^ k)) none e :=
  ⟨PowerOn.natural k q hq he, ⟨(k : ℝ), by
    have hq' : q = (k : ℚ) := of_decide_eq_true hq
    rw [he, hq']
    simp [Numeric.denote], Nat.cast_nonneg k⟩, ⟨(0 : ℝ) ^ k, rfl⟩⟩

theorem PowerTotal.root {h : Option ℝ}
    (hh : h = some (Numeric.denote (s := .real) (1 / 2 : ℚ))) :
    PowerTotal (fun x => Functions.sqrtR.apply (some x)) none h :=
  ⟨PowerOn.root hh, ⟨1 / 2, by rw [hh]; simp [Numeric.denote], by norm_num⟩,
    ⟨Real.sqrt 0, by simp [Function1.apply, Functions.sqrtR, scaleBy]⟩⟩

theorem PowerTotal.scaleLeft (c : Option ℝ) {g : ℝ → Option ℝ} {S : Option (Option ℝ)}
    {E : Option ℝ} (hg : PowerTotal g S E) :
    PowerTotal (fun x => Value.mul c (g x)) (joinScale (some c) S) E := by
  obtain ⟨w, hw⟩ := hg.zero
  refine ⟨PowerOn.scaleLeft c hg.on, hg.exponent, ⟨w, ?_⟩⟩
  show Value.mul c (g 0) = _
  rw [hw]
  rcases S with _ | d
  · rfl
  · cases c <;> cases d <;> simp [scaleBy, joinScale, Value.mul, mul_assoc]

theorem PowerTotal.scaleRight (c : Option ℝ) {g : ℝ → Option ℝ} {S : Option (Option ℝ)}
    {E : Option ℝ} (hg : PowerTotal g S E) :
    PowerTotal (fun x => Value.mul (g x) c) (joinScale S (some c)) E := by
  obtain ⟨w, hw⟩ := hg.zero
  rcases S with _ | d
  · refine ⟨PowerOn.scaleRight c hg.on, hg.exponent, ⟨w, ?_⟩⟩
    show Value.mul (g 0) c = _
    rw [hw]
    cases c <;> simp [scaleBy, joinScale, Value.mul, mul_comm]
  · rcases d with _ | d
    · refine ⟨PowerOn.scaleRight c hg.on, hg.exponent, ⟨w, ?_⟩⟩
      show Value.mul (g 0) c = _
      rw [hw]
      cases c <;> simp [scaleBy, joinScale, Value.mul]
    · refine ⟨PowerOn.scaleRight c hg.on, hg.exponent, ⟨w, ?_⟩⟩
      show Value.mul (g 0) c = _
      rw [hw]
      cases c <;> simp [scaleBy, joinScale, Value.mul, mul_assoc, mul_comm, mul_left_comm]

theorem PowerTotal.mul {f g : ℝ → Option ℝ} {S T : Option (Option ℝ)} {E₁ E₂ : Option ℝ}
    (hf : PowerTotal f S E₁) (hg : PowerTotal g T E₂) :
    PowerTotal (fun x => Value.mul (f x) (g x)) (joinScale S T) (Value.add E₁ E₂) := by
  obtain ⟨t₁, ht₁, h₁⟩ := hf.exponent
  obtain ⟨t₂, ht₂, h₂⟩ := hg.exponent
  obtain ⟨w₁, hw₁⟩ := hf.zero
  obtain ⟨w₂, hw₂⟩ := hg.zero
  refine ⟨PowerOn.mul hf.on hg.on, ⟨t₁ + t₂, by rw [ht₁, ht₂]; rfl, add_nonneg h₁ h₂⟩,
    ⟨w₁ * w₂, ?_⟩⟩
  show Value.mul (f 0) (g 0) = _
  rw [hw₁, hw₂]
  rcases S with _ | _ | c <;> rcases T with _ | _ | d <;>
    simp [scaleBy, joinScale, Value.mul] <;> ring

/-- A power of the axis from zero on: on the positive axis the factor times
`x^E`, and at zero defined exactly where the exponent `e` of its one power
with a real exponent is not negative; `E` is then not negative either. -/
structure PowerZero (v : ℝ → Option ℝ) (S : Option (Option ℝ)) (E e : Option ℝ) : Prop where
  on : PowerOn v S E
  missing : (∀ r : ℝ, e = some r → r < 0) → v 0 = none
  present : ∀ r : ℝ, e = some r → 0 ≤ r →
    (∃ t : ℝ, E = some t ∧ 0 ≤ t) ∧ ∃ w : ℝ, v 0 = scaleBy S (some w)

theorem PowerZero.power (e : Option ℝ) :
    PowerZero (fun x => Functions.powerR.apply (some x) e) none e e := by
  refine ⟨PowerOn.power e, fun hneg => ?_, fun r hr h0 => ?_⟩
  · cases e with
    | none => rfl
    | some r =>
      have hr : r < 0 := hneg r rfl
      have hd : ¬((0 : ℝ) < 0 ∨ (0 : ℝ) = 0 ∧ (0 : ℝ) ≤ r ∨ (0 : ℝ) < 0 ∧ ∃ n : ℤ, r = n) := by
        rintro (h | ⟨_, h⟩ | ⟨h, _⟩)
        · exact lt_irrefl _ h
        · exact absurd h (not_le.2 hr)
        · exact lt_irrefl _ h
      show Functions.powerR.apply (some 0) (some r) = none
      simp only [Function2.apply, Functions.powerR, Option.some_bind]
      exact if_neg hd
  · subst hr
    refine ⟨⟨r, rfl, h0⟩, ⟨(0 : ℝ) ^ r, ?_⟩⟩
    have hd : (0 : ℝ) < 0 ∨ (0 : ℝ) = 0 ∧ (0 : ℝ) ≤ r ∨ (0 : ℝ) < 0 ∧ ∃ n : ℤ, r = n :=
      Or.inr (Or.inl ⟨rfl, h0⟩)
    show Functions.powerR.apply (some 0) (some r) = some ((0 : ℝ) ^ r)
    simp only [Function2.apply, Functions.powerR, Option.some_bind]
    exact if_pos hd

theorem PowerZero.scaleLeft (c : Option ℝ) {g : ℝ → Option ℝ} {S : Option (Option ℝ)}
    {E e : Option ℝ} (hg : PowerZero g S E e) :
    PowerZero (fun x => Value.mul c (g x)) (joinScale (some c) S) E e := by
  refine ⟨PowerOn.scaleLeft c hg.on, fun hneg => ?_, fun r hr h0 => ?_⟩
  · show Value.mul c (g 0) = none
    rw [hg.missing hneg]
    cases c <;> rfl
  · obtain ⟨hE, w, hw⟩ := hg.present r hr h0
    refine ⟨hE, ⟨w, ?_⟩⟩
    show Value.mul c (g 0) = _
    rw [hw]
    rcases S with _ | d
    · rfl
    · cases c <;> cases d <;> simp [scaleBy, joinScale, Value.mul, mul_assoc]

theorem PowerZero.scaleRight (c : Option ℝ) {g : ℝ → Option ℝ} {S : Option (Option ℝ)}
    {E e : Option ℝ} (hg : PowerZero g S E e) :
    PowerZero (fun x => Value.mul (g x) c) (joinScale S (some c)) E e := by
  refine ⟨PowerOn.scaleRight c hg.on, fun hneg => ?_, fun r hr h0 => ?_⟩
  · show Value.mul (g 0) c = none
    rw [hg.missing hneg]
    rfl
  · obtain ⟨hE, w, hw⟩ := hg.present r hr h0
    refine ⟨hE, ⟨w, ?_⟩⟩
    show Value.mul (g 0) c = _
    rw [hw]
    rcases S with _ | _ | d <;> cases c <;>
      simp [scaleBy, joinScale, Value.mul, mul_assoc, mul_comm, mul_left_comm]

/-- Beside a factor that is defined at zero by its form, on its left. -/
theorem PowerZero.mul_left {f g : ℝ → Option ℝ} {S T : Option (Option ℝ)}
    {E₁ E₂ e : Option ℝ} (hf : PowerTotal f S E₁) (hg : PowerZero g T E₂ e) :
    PowerZero (fun x => Value.mul (f x) (g x)) (joinScale S T) (Value.add E₁ E₂) e := by
  refine ⟨PowerOn.mul hf.on hg.on, fun hneg => ?_, fun r hr h0 => ?_⟩
  · show Value.mul (f 0) (g 0) = none
    rw [hg.missing hneg]
    cases f 0 <;> rfl
  · obtain ⟨⟨t₂, ht₂, h₂⟩, w₂, hw₂⟩ := hg.present r hr h0
    obtain ⟨t₁, ht₁, h₁⟩ := hf.exponent
    obtain ⟨w₁, hw₁⟩ := hf.zero
    refine ⟨⟨t₁ + t₂, by rw [ht₁, ht₂]; rfl, add_nonneg h₁ h₂⟩, ⟨w₁ * w₂, ?_⟩⟩
    show Value.mul (f 0) (g 0) = _
    rw [hw₁, hw₂]
    rcases S with _ | _ | c <;> rcases T with _ | _ | d <;>
      simp [scaleBy, joinScale, Value.mul] <;> ring

/-- The same on its right. -/
theorem PowerZero.mul_right {f g : ℝ → Option ℝ} {S T : Option (Option ℝ)}
    {E₁ E₂ e : Option ℝ} (hf : PowerZero f S E₁ e) (hg : PowerTotal g T E₂) :
    PowerZero (fun x => Value.mul (f x) (g x)) (joinScale S T) (Value.add E₁ E₂) e := by
  refine ⟨PowerOn.mul hf.on hg.on, fun hneg => ?_, fun r hr h0 => ?_⟩
  · show Value.mul (f 0) (g 0) = none
    rw [hf.missing hneg]
    rfl
  · obtain ⟨⟨t₁, ht₁, h₁⟩, w₁, hw₁⟩ := hf.present r hr h0
    obtain ⟨t₂, ht₂, h₂⟩ := hg.exponent
    obtain ⟨w₂, hw₂⟩ := hg.zero
    refine ⟨⟨t₁ + t₂, by rw [ht₁, ht₂]; rfl, add_nonneg h₁ h₂⟩, ⟨w₁ * w₂, ?_⟩⟩
    show Value.mul (f 0) (g 0) = _
    rw [hw₁, hw₂]
    rcases S with _ | _ | c <;> rcases T with _ | _ | d <;>
      simp [scaleBy, joinScale, Value.mul] <;> ring

/-- The integral of a power from zero to a bound that is not negative, where
the exponent is above minus one. -/
theorem power_integral_zero {u r : ℝ} (hu : 0 ≤ u) (hr : -1 < r) :
    IntegrableOn (fun x : ℝ => x ^ r) (Ioo 0 u) volume ∧
      (∫ x in Ioo 0 u, x ^ r) = u ^ (r + 1) * (r + 1)⁻¹ := by
  have hi : IntervalIntegrable (fun x : ℝ => x ^ r) volume 0 u :=
    intervalIntegral.intervalIntegrable_rpow' hr
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioo_of_le hu).1 hi, ?_⟩
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hu,
    integral_rpow (Or.inl hr), Real.zero_rpow (by linarith), sub_zero, div_eq_mul_inv]

/-- From a lower bound that is zero and not strict to any upper bound: under
the mask of their comparison, and under the guard that the exponent of the
power is not negative, the factor times `b^(E+1)/(E+1)`. Where the guard
fails the weight is undefined at zero, and where it holds the value is
missing only with the factor or the upper bound: the observation adds. -/
private theorem power_zero_observation (swap su : Bool) {a b : Option ℝ} {v : ℝ → Option ℝ}
    {S : Option (Option ℝ)} {E e s o : Option ℝ}
    (ha : a = some (Numeric.denote (s := .real) (0 : ℚ))) (hv : PowerZero v S E e)
    (ho : o = some (Numeric.denote (s := .real) (1 : ℚ))) (hs : s = Value.add E o) :
    ∃ out : Option ℝ,
      Value.mask (compare (false || su) a b) (Binding.guardValue (Value.le a e)
        (scaleBy S (Value.mul (Functions.powerR.apply b s) (Value.inv s)))) = out ∧
      partialIntegral volume (fun x => Value.mask (intervalGuard swap false su a b x) (v x)) = out ∧
      (out = none → ∃ x, Value.mask (intervalGuard swap false su a b x) (v x) = none) := by
  have hA : a = some (0 : ℝ) := by rw [ha]; simp [Numeric.denote]
  have hO : o = some (1 : ℝ) := by rw [ho]; simp [Numeric.denote]
  subst hA hO hs
  have missing : ∀ (f : ℝ → Option ℝ) (y : ℝ), f y = none → partialIntegral volume f = none := by
    intro f y hy
    apply if_neg
    intro hd
    obtain ⟨r, hr⟩ := hd.1 y
    rw [hy] at hr
    cases hr
  cases b with
  | none =>
    have hn : compare (false || su) (some (0 : ℝ)) none = none := by cases su <;> rfl
    have hpoint : Value.mask (intervalGuard swap false su (some (0 : ℝ)) none 1) (v 1) = none := by
      cases swap <;> cases su <;>
        simp [intervalGuard, compare, Value.and, Value.lt, Value.le, Value.mask]
    exact ⟨none, by rw [hn]; rfl, missing _ 1 hpoint, fun _ => ⟨1, hpoint⟩⟩
  | some u =>
    have hf : Masked (fun x => Value.mask (intervalGuard swap false su (some 0) (some u) x) (v x))
        (intervalGuard swap false su (some 0) (some u)) v := ⟨fun _ => rfl⟩
    rw [compare_power]
    by_cases hT : (if (false || su) = true then (0 : ℝ) < u else 0 ≤ u)
    · have hu : 0 ≤ u := by
        split_ifs at hT
        · exact hT.le
        · exact hT
      rw [decide_eq_true hT]
      -- Zero is a point of the guard.
      have hzero : (if false = true then (0 : ℝ) < 0 else (0 : ℝ) ≤ 0) ∧
          (if su = true then (0 : ℝ) < u else 0 ≤ u) := by
        cases su <;> simp at hT ⊢ <;> exact hT
      have absent : v 0 = none →
          Value.mask (intervalGuard swap false su (some 0) (some u) 0) (v 0) = none := fun h => by
        rw [power_guard swap false su 0 u 0 hzero, h]
        rfl
      by_cases hneg : ∀ r : ℝ, e = some r → r < 0
      · -- The exponent is missing or negative: the weight is undefined at zero.
        have hnone : v 0 = none := hv.missing hneg
        have hguard : Binding.guardValue (Value.le (some (0 : ℝ)) e)
            (scaleBy S (Value.mul (Functions.powerR.apply (some u) (Value.add E (some 1)))
              (Value.inv (Value.add E (some 1))))) = none := by
          cases e with
          | none => rfl
          | some r =>
            have hr : ¬ (0 : ℝ) ≤ r := not_le.2 (hneg r rfl)
            simp [Binding.guardValue, Value.le, hr]
        refine ⟨none, by rw [hguard]; rfl,
          interval_observation_missing swap false su 0 u hf hzero hnone, fun _ => ⟨0, absent hnone⟩⟩
      · -- The exponent is not negative.
        obtain ⟨r, hr, h0⟩ : ∃ r : ℝ, e = some r ∧ 0 ≤ r := by
          by_contra hc
          exact hneg fun r hr => lt_of_not_le fun h => hc ⟨r, hr, h⟩
        obtain ⟨⟨t, ht, ht0⟩, w, hw⟩ := hv.present r hr h0
        subst hr ht
        have hle : Value.le (some (0 : ℝ)) (some r) = some true := by simp [Value.le, h0]
        rw [hle]
        show ∃ out, Value.mask (some true) (scaleBy S _) = out ∧ _
        have ht1 : (0 : ℝ) < t + 1 := by linarith
        have hbu : Functions.powerR.apply (some u) (some (t + 1)) = some (u ^ (t + 1)) := by
          have hd : 0 < u ∨ u = 0 ∧ (0 : ℝ) ≤ t + 1 ∨ u < 0 ∧ ∃ n : ℤ, t + 1 = n := by
            rcases lt_or_eq_of_le hu with h | h
            · exact Or.inl h
            · exact Or.inr (Or.inl ⟨h.symm, ht1.le⟩)
          simp only [Function2.apply, Functions.powerR, Option.some_bind]
          exact if_pos hd
        have hvalue : Value.mul (Functions.powerR.apply (some u) (Value.add (some t) (some 1)))
            (Value.inv (Value.add (some t) (some (1 : ℝ)))) = some (u ^ (t + 1) * (t + 1)⁻¹) := by
          show Value.mul (Functions.powerR.apply (some u) (some (t + 1))) (Value.inv (some (t + 1))) = _
          rw [hbu]
          simp [Value.mul, Value.inv, ht1.ne']
        rw [hvalue]
        obtain ⟨hint, hval⟩ := power_integral_zero (r := t) hu (by linarith)
        -- Every point of the guard but zero is positive.
        have hpos : ∀ x : ℝ, ((if false = true then (0 : ℝ) < x else 0 ≤ x) ∧
            (if su = true then x < u else x ≤ u)) → x ≠ 0 → 0 < x := fun x hx h =>
          lt_of_le_of_ne (by simpa using hx.1) (Ne.symm h)
        rcases S with _ | _ | c
        · -- No factor.
          have hg : ∀ x : ℝ, ((if false = true then (0 : ℝ) < x else 0 ≤ x) ∧
              (if su = true then x < u else x ≤ u)) →
              v x = some (if x = 0 then w else x ^ t) := fun x hx => by
            by_cases h : x = 0
            · subst h
              rw [hw, if_pos rfl]
              rfl
            · rw [hv.on.equation x (hpos x hx h), if_neg h]
              rfl
          have hint' : IntegrableOn (fun x : ℝ => if x = 0 then w else x ^ t) (Ioo 0 u) volume :=
            hint.congr_fun (fun x hx => by rw [if_neg hx.1.ne']) measurableSet_Ioo
          have hval' : (∫ x in Ioo 0 u, if x = 0 then w else x ^ t) = ∫ x in Ioo 0 u, x ^ t :=
            setIntegral_congr_fun measurableSet_Ioo fun x hx => by rw [if_neg hx.1.ne']
          refine ⟨_, rfl, ?_, fun h => by cases h⟩
          rw [(interval_observation_value swap false su 0 u hf hg).1 hint', hval', hval]
          rfl
        · -- A factor that is missing.
          have hnone : v 0 = none := by
            rw [hw]
            rfl
          exact ⟨none, rfl, interval_observation_missing swap false su 0 u hf hzero hnone,
            fun _ => ⟨0, absent hnone⟩⟩
        · -- A factor.
          have hg : ∀ x : ℝ, ((if false = true then (0 : ℝ) < x else 0 ≤ x) ∧
              (if su = true then x < u else x ≤ u)) →
              v x = some (if x = 0 then c * w else c * x ^ t) := fun x hx => by
            by_cases h : x = 0
            · subst h
              rw [hw, if_pos rfl]
              rfl
            · rw [hv.on.equation x (hpos x hx h), if_neg h]
              rfl
          have hint' : IntegrableOn (fun x : ℝ => if x = 0 then c * w else c * x ^ t) (Ioo 0 u)
              volume :=
            IntegrableOn.congr_fun (hint.const_mul c) (fun x hx => by rw [if_neg hx.1.ne'])
              measurableSet_Ioo
          have hval' : (∫ x in Ioo 0 u, if x = 0 then c * w else c * x ^ t) =
              c * ∫ x in Ioo 0 u, x ^ t := by
            rw [← integral_const_mul]
            exact setIntegral_congr_fun measurableSet_Ioo fun x hx => by rw [if_neg hx.1.ne']
          refine ⟨_, rfl, ?_, fun h => by cases h⟩
          rw [(interval_observation_value swap false su 0 u hf hg).1 hint', hval', hval]
          rfl
    · rw [decide_eq_false hT]
      exact ⟨some 0, rfl, interval_observation_empty swap false su 0 u hf hT, fun h => by cases h⟩

/-- The observation from zero on. -/
theorem power_from_zero (swap su : Bool) {a b : Option ℝ} {v : ℝ → Option ℝ}
    {S : Option (Option ℝ)} {E e s o : Option ℝ}
    (ha : a = some (Numeric.denote (s := .real) (0 : ℚ))) (hv : PowerZero v S E e)
    (ho : o = some (Numeric.denote (s := .real) (1 : ℚ))) (hs : s = Value.add E o) :
    partialIntegral volume (fun x => Value.mask (intervalGuard swap false su a b x) (v x)) =
      Value.mask (compare (false || su) a b) (Binding.guardValue (Value.le a e)
        (scaleBy S (Value.mul (Functions.powerR.apply b s) (Value.inv s)))) := by
  obtain ⟨out, hout, hI, _⟩ := power_zero_observation swap su ha hv ho hs
  rw [hout]
  exact hI

/-- The same as a summand of a sum of observations. -/
theorem power_zero_piece (swap su : Bool) {a b : Option ℝ} {f v : ℝ → Option ℝ}
    {S : Option (Option ℝ)} {E e s o : Option ℝ}
    (hf : Masked f (intervalGuard swap false su a b) v)
    (ha : a = some (Numeric.denote (s := .real) (0 : ℚ))) (hv : PowerZero v S E e)
    (ho : o = some (Numeric.denote (s := .real) (1 : ℚ))) (hs : s = Value.add E o) :
    Piece f (Value.mask (compare (false || su) a b) (Binding.guardValue (Value.le a e)
        (scaleBy S (Value.mul (Functions.powerR.apply b s) (Value.inv s))))) := by
  have hfe : f = fun x => Value.mask (intervalGuard swap false su a b x) (v x) :=
    funext hf.equation
  obtain ⟨out, hout, hI, hN⟩ := power_zero_observation swap su ha hv ho hs
  rw [hfe, hout]
  exact Piece.of_integral hI hN

/-- From a lower bound that is zero and strict, without a factor: under the
guard that the sum of the exponents is above minus one, `b^(E+1)/(E+1)`.
Below that the power is defined between the bounds and not integrable next
to zero. -/
theorem power_above_zero (swap su : Bool) {a b : Option ℝ} {v : ℝ → Option ℝ}
    {E s o m : Option ℝ}
    (ha : a = some (Numeric.denote (s := .real) (0 : ℚ))) (hv : PowerOn v none E)
    (ho : o = some (Numeric.denote (s := .real) (1 : ℚ)))
    (hm : m = some (Numeric.denote (s := .real) (-1 : ℚ))) (hs : s = Value.add E o) :
    partialIntegral volume (fun x => Value.mask (intervalGuard swap true su a b x) (v x)) =
      Value.mask (compare (true || su) a b) (Binding.guardValue (Value.lt m E)
        (Value.mul (Functions.powerR.apply b s) (Value.inv s))) := by
  have hA : a = some (0 : ℝ) := by rw [ha]; simp [Numeric.denote]
  have hO : o = some (1 : ℝ) := by rw [ho]; simp [Numeric.denote]
  have hM : m = some (-1 : ℝ) := by rw [hm]; simp [Numeric.denote]
  subst hA hO hM hs
  have missing : ∀ (f : ℝ → Option ℝ) (y : ℝ), f y = none → partialIntegral volume f = none := by
    intro f y hy
    apply if_neg
    intro hd
    obtain ⟨r, hr⟩ := hd.1 y
    rw [hy] at hr
    cases hr
  cases b with
  | none =>
    have hn : compare (true || su) (some (0 : ℝ)) none = none := by cases su <;> rfl
    rw [hn]
    refine missing _ 1 ?_
    cases swap <;> cases su <;>
      simp [intervalGuard, compare, Value.and, Value.lt, Value.le, Value.mask]
  | some u =>
    have hf : Masked (fun x => Value.mask (intervalGuard swap true su (some 0) (some u) x) (v x))
        (intervalGuard swap true su (some 0) (some u)) v := ⟨fun _ => rfl⟩
    rw [compare_power]
    by_cases hT : (if (true || su) = true then (0 : ℝ) < u else 0 ≤ u)
    · have hu : 0 < u := by simpa using hT
      rw [decide_eq_true hT]
      show _ = Binding.guardValue _ _
      have hmid : (if true = true then (0 : ℝ) < (0 + u) / 2 else 0 ≤ (0 + u) / 2) ∧
          (if su = true then (0 + u) / 2 < u else (0 + u) / 2 ≤ u) := by
        have h1 : (0 : ℝ) < (0 + u) / 2 := by linarith
        have h2 : (0 + u) / 2 < u := by linarith
        cases su
        · exact ⟨h1, h2.le⟩
        · exact ⟨h1, h2⟩
      have hpos : ∀ x : ℝ, ((if true = true then (0 : ℝ) < x else 0 ≤ x) ∧
          (if su = true then x < u else x ≤ u)) → 0 < x := fun x hx => by simpa using hx.1
      cases E with
      | none =>
        have hnone : v ((0 + u) / 2) = none := by
          rw [hv.equation _ (hpos _ hmid)]
          rfl
        rw [interval_observation_missing swap true su 0 u hf hmid hnone]
        rfl
      | some r =>
        have hg : ∀ x : ℝ, ((if true = true then (0 : ℝ) < x else 0 ≤ x) ∧
            (if su = true then x < u else x ≤ u)) → v x = some (x ^ r) := fun x hx => by
          rw [hv.equation x (hpos x hx)]
          rfl
        by_cases hr : -1 < r
        · obtain ⟨hint, hval⟩ := power_integral_zero (r := r) hu.le hr
          have hr1 : (0 : ℝ) < r + 1 := by linarith
          have hbu : Functions.powerR.apply (some u) (some (r + 1)) = some (u ^ (r + 1)) := by
            simp only [Function2.apply, Functions.powerR, Option.some_bind]
            exact if_pos (Or.inl hu)
          rw [(interval_observation_value swap true su 0 u hf hg).1 hint, hval]
          show _ = Binding.guardValue (Value.lt (some (-1 : ℝ)) (some r))
            (Value.mul (Functions.powerR.apply (some u) (some (r + 1))) (Value.inv (some (r + 1))))
          rw [hbu]
          simp [Binding.guardValue, Value.lt, hr, Value.mul, Value.inv, hr1.ne']
        · have hnot : ¬ IntegrableOn (fun x : ℝ => x ^ r) (Ioo 0 u) volume := fun h =>
            hr ((intervalIntegral.integrableOn_Ioo_rpow_iff hu).1 h)
          rw [(interval_observation_value swap true su 0 u hf hg).2 hnot]
          simp [Binding.guardValue, Value.lt, hr]
    · rw [interval_observation_empty swap true su 0 u hf hT, decide_eq_false hT]
      rfl

/-! Beyond one bound.

Above a lower bound that is a positive number the power is defined out to
infinity, and it is integrable there exactly where the sum of the exponents
is below minus one: the antiderivative `x^(E+1)/(E+1)` then vanishes out
there. At minus one and above it the power is defined and has no value. So
the guard is that of the sum, and the observation is one by itself. A factor
that does not mention the axis comes out where it cannot be zero by its
form, as under an exponential. Where it may be zero the weight is zero
whatever the exponent is; that is left. -/

/-- A power under a factor that is not zero is integrable where the power is. -/
private theorem scaled_integrableOn_iff {k : ℝ} (hk : k ≠ 0) (r : ℝ) (s : Set ℝ) :
    IntegrableOn (fun x : ℝ => k * x ^ r) s volume ↔ IntegrableOn (fun x : ℝ => x ^ r) s volume := by
  refine ⟨fun h => ?_, fun h => h.const_mul k⟩
  have h' : IntegrableOn (fun x : ℝ => k⁻¹ * (k * x ^ r)) s volume := h.const_mul k⁻¹
  have he : (fun x : ℝ => k⁻¹ * (k * x ^ r)) = fun x => x ^ r := by
    funext x
    rw [← mul_assoc, inv_mul_cancel₀ hk, one_mul]
  rw [he] at h'
  exact h'

/-- Above a lower bound that is a positive number, under a factor that is
absent or cannot vanish: under the guard that the sum of the exponents is
below minus one, the factor times `-a^(E+1)/(E+1)`. -/
theorem power_above_steady (strict : Bool) {a : Option ℝ} {v : ℝ → Option ℝ}
    {S : Option (Option ℝ)} {E s o m : Option ℝ}
    (l₀ : ℚ) (hl₀ : decide (0 < l₀) = true)
    (ha : a = some (Numeric.denote (s := .real) l₀)) (hv : PowerOn v S E)
    (hS : scaleNonvanishing S)
    (ho : o = some (Numeric.denote (s := .real) (1 : ℚ)))
    (hm : m = some (Numeric.denote (s := .real) (-1 : ℚ))) (hs : s = Value.add E o) :
    partialIntegral volume (fun x => Value.mask (compare strict a (some x)) (v x)) =
      Binding.guardValue (Value.lt E m)
        (scaleBy S (Value.mul m (Value.mul (Functions.powerR.apply a s) (Value.inv s)))) := by
  have hl : (0 : ℝ) < (l₀ : ℝ) := by exact_mod_cast of_decide_eq_true hl₀
  have hA : a = some (l₀ : ℝ) := by rw [ha]; simp [Numeric.denote]
  have hO : o = some (1 : ℝ) := by rw [ho]; simp [Numeric.denote]
  have hM : m = some (-1 : ℝ) := by rw [hm]; simp [Numeric.denote]
  subst hA hO hM hs
  generalize (l₀ : ℝ) = l at hl
  have hpos : ∀ x : ℝ, (if strict = true then l < x else l ≤ x) → 0 < x := fun x hx => by
    cases strict
    · have h : l ≤ x := hx
      linarith
    · have h : l < x := hx
      linarith
  -- Where the value is missing at a point beyond the bound, so is the weight.
  have hin : (if strict = true then l < l + 1 else l ≤ l + 1) := by
    cases strict <;> simp
  have absent : v (l + 1) = none → partialIntegral volume
      (fun x => Value.mask (compare strict (some l) (some x)) (v x)) = none := fun h => by
    apply if_neg
    intro hd
    obtain ⟨r, hr⟩ := hd.1 (l + 1)
    have hr' : Value.mask (compare strict (some l) (some (l + 1))) (v (l + 1)) = some r := hr
    rw [h] at hr'
    cases strict <;> simp [compare, Value.lt, Value.le, Value.mask] at hr'
  cases E with
  | none =>
    rw [absent (by rw [hv.equation _ (hpos _ hin)]; rcases S with _ | _ | c <;> rfl)]
    rfl
  | some r =>
    have hbl : Functions.powerR.apply (some l) (some (r + 1)) = some (l ^ (r + 1)) := by
      simp only [Function2.apply, Functions.powerR, Option.some_bind]
      exact if_pos (Or.inl hl)
    rcases S with _ | _ | k
    · -- No factor.
      have hg : ∀ x : ℝ, (if strict = true then l < x else l ≤ x) → v x = some (x ^ r) :=
        fun x hx => by
          rw [hv.equation x (hpos x hx)]
          rfl
      by_cases hr : r < -1
      · have hint : IntegrableOn (fun x : ℝ => x ^ r) (Ioi l) volume :=
          integrableOn_Ioi_rpow_of_lt hr hl
        have hr1 : r + 1 ≠ 0 := by linarith
        rw [(above_observation_value strict l hg).1 hint, integral_Ioi_rpow_of_lt hr hl]
        show _ = Binding.guardValue (Value.lt (some r) (some (-1 : ℝ)))
          (Value.mul (some (-1 : ℝ)) (Value.mul (Functions.powerR.apply (some l) (some (r + 1)))
            (Value.inv (some (r + 1)))))
        rw [hbl]
        simp [Binding.guardValue, Value.lt, hr, Value.mul, Value.inv, hr1, div_eq_mul_inv]
      · have hnot : ¬ IntegrableOn (fun x : ℝ => x ^ r) (Ioi l) volume := fun h =>
          hr ((integrableOn_Ioi_rpow_iff hl).1 h)
        rw [(above_observation_value strict l hg).2 hnot]
        simp [Binding.guardValue, Value.lt, hr]
    · -- A factor that is missing.
      rw [absent (by rw [hv.equation _ (hpos _ hin)]; rfl)]
      by_cases hr : r < -1 <;> simp [Binding.guardValue, Value.lt, hr, scaleBy, Value.mul]
    · -- A factor that is not zero.
      have hk : k ≠ 0 := (show Nonvanishing (some k) from hS) k rfl
      have hg : ∀ x : ℝ, (if strict = true then l < x else l ≤ x) → v x = some (k * x ^ r) :=
        fun x hx => by
          rw [hv.equation x (hpos x hx)]
          rfl
      by_cases hr : r < -1
      · have hint : IntegrableOn (fun x : ℝ => k * x ^ r) (Ioi l) volume :=
          (integrableOn_Ioi_rpow_of_lt hr hl).const_mul k
        have hr1 : r + 1 ≠ 0 := by linarith
        rw [(above_observation_value strict l hg).1 hint, integral_const_mul,
          integral_Ioi_rpow_of_lt hr hl]
        show _ = Binding.guardValue (Value.lt (some r) (some (-1 : ℝ)))
          (Value.mul (some k) (Value.mul (some (-1 : ℝ))
            (Value.mul (Functions.powerR.apply (some l) (some (r + 1))) (Value.inv (some (r + 1))))))
        rw [hbl]
        simp [Binding.guardValue, Value.lt, hr, Value.mul, Value.inv, hr1, div_eq_mul_inv]
      · have hnot : ¬ IntegrableOn (fun x : ℝ => k * x ^ r) (Ioi l) volume := fun h =>
          hr ((integrableOn_Ioi_rpow_iff hl).1 ((scaled_integrableOn_iff hk r _).1 h))
        rw [(above_observation_value strict l hg).2 hnot]
        simp [Binding.guardValue, Value.lt, hr]

/-- From a lower bound that is zero and strict, under a factor that is absent
or cannot vanish: under the guard that the sum of the exponents is above
minus one, the factor times `b^(E+1)/(E+1)`. -/
theorem power_above_zero_steady (swap su : Bool) {a b : Option ℝ} {v : ℝ → Option ℝ}
    {S : Option (Option ℝ)} {E s o m : Option ℝ}
    (ha : a = some (Numeric.denote (s := .real) (0 : ℚ))) (hv : PowerOn v S E)
    (hS : scaleNonvanishing S)
    (ho : o = some (Numeric.denote (s := .real) (1 : ℚ)))
    (hm : m = some (Numeric.denote (s := .real) (-1 : ℚ))) (hs : s = Value.add E o) :
    partialIntegral volume (fun x => Value.mask (intervalGuard swap true su a b x) (v x)) =
      Value.mask (compare (true || su) a b) (Binding.guardValue (Value.lt m E)
        (scaleBy S (Value.mul (Functions.powerR.apply b s) (Value.inv s)))) := by
  rcases S with _ | c
  · exact power_above_zero swap su ha hv ho hm hs
  have hA : a = some (0 : ℝ) := by rw [ha]; simp [Numeric.denote]
  have hO : o = some (1 : ℝ) := by rw [ho]; simp [Numeric.denote]
  have hM : m = some (-1 : ℝ) := by rw [hm]; simp [Numeric.denote]
  subst hA hO hM hs
  have missing : ∀ (f : ℝ → Option ℝ) (y : ℝ), f y = none → partialIntegral volume f = none := by
    intro f y hy
    apply if_neg
    intro hd
    obtain ⟨r, hr⟩ := hd.1 y
    rw [hy] at hr
    cases hr
  cases b with
  | none =>
    have hn : compare (true || su) (some (0 : ℝ)) none = none := by cases su <;> rfl
    rw [hn]
    refine missing _ 1 ?_
    cases swap <;> cases su <;>
      simp [intervalGuard, compare, Value.and, Value.lt, Value.le, Value.mask]
  | some u =>
    have hf : Masked (fun x => Value.mask (intervalGuard swap true su (some 0) (some u) x) (v x))
        (intervalGuard swap true su (some 0) (some u)) v := ⟨fun _ => rfl⟩
    rw [compare_power]
    by_cases hT : (if (true || su) = true then (0 : ℝ) < u else 0 ≤ u)
    · have hu : 0 < u := by simpa using hT
      rw [decide_eq_true hT]
      show _ = Binding.guardValue _ _
      have hmid : (if true = true then (0 : ℝ) < (0 + u) / 2 else 0 ≤ (0 + u) / 2) ∧
          (if su = true then (0 + u) / 2 < u else (0 + u) / 2 ≤ u) := by
        have h1 : (0 : ℝ) < (0 + u) / 2 := by linarith
        have h2 : (0 + u) / 2 < u := by linarith
        cases su
        · exact ⟨h1, h2.le⟩
        · exact ⟨h1, h2⟩
      have hpos : ∀ x : ℝ, ((if true = true then (0 : ℝ) < x else 0 ≤ x) ∧
          (if su = true then x < u else x ≤ u)) → 0 < x := fun x hx => by simpa using hx.1
      cases E with
      | none =>
        have hnone : v ((0 + u) / 2) = none := by
          rw [hv.equation _ (hpos _ hmid)]
          cases c <;> rfl
        rw [interval_observation_missing swap true su 0 u hf hmid hnone]
        rfl
      | some r =>
        rcases c with _ | k
        · have hnone : v ((0 + u) / 2) = none := by
            rw [hv.equation _ (hpos _ hmid)]
            rfl
          rw [interval_observation_missing swap true su 0 u hf hmid hnone]
          by_cases hr : -1 < r <;> simp [Binding.guardValue, Value.lt, hr, scaleBy, Value.mul]
        · have hk : k ≠ 0 := (show Nonvanishing (some k) from hS) k rfl
          have hg : ∀ x : ℝ, ((if true = true then (0 : ℝ) < x else 0 ≤ x) ∧
              (if su = true then x < u else x ≤ u)) → v x = some (k * x ^ r) := fun x hx => by
            rw [hv.equation x (hpos x hx)]
            rfl
          by_cases hr : -1 < r
          · obtain ⟨hint, hval⟩ := power_integral_zero (r := r) hu.le hr
            have hr1 : (0 : ℝ) < r + 1 := by linarith
            have hbu : Functions.powerR.apply (some u) (some (r + 1)) = some (u ^ (r + 1)) := by
              simp only [Function2.apply, Functions.powerR, Option.some_bind]
              exact if_pos (Or.inl hu)
            rw [(interval_observation_value swap true su 0 u hf hg).1 (hint.const_mul k),
              integral_const_mul, hval]
            show _ = Binding.guardValue (Value.lt (some (-1 : ℝ)) (some r))
              (Value.mul (some k) (Value.mul (Functions.powerR.apply (some u) (some (r + 1)))
                (Value.inv (some (r + 1)))))
            rw [hbu]
            simp [Binding.guardValue, Value.lt, hr, Value.mul, Value.inv, hr1.ne']
          · have hnot : ¬ IntegrableOn (fun x : ℝ => k * x ^ r) (Ioo 0 u) volume := fun h =>
              hr ((intervalIntegral.integrableOn_Ioo_rpow_iff hu).1
                ((scaled_integrableOn_iff hk r _).1 h))
            rw [(interval_observation_value swap true su 0 u hf hg).2 hnot]
            simp [Binding.guardValue, Value.lt, hr]
    · rw [interval_observation_empty swap true su 0 u hf hT, decide_eq_false hT]
      rfl

/-! A factor that may be zero.

Where the factor is zero the weight is zero beyond the bound whatever the
exponents are, so its mass is zero there. The result stands under the mask
of the factor, and under the guard that holds where the factor is zero or
the sum of the exponents is in its range. A mask that fails hides what is
under it, so the result comes after the factor and the exponent: it is
missing where one of them is. -/

/-- Above a lower bound that is a positive number, under a factor that may
be zero: zero where the factor is, and the value of `power_above_steady`
elsewhere. -/
theorem power_above_masked (strict : Bool) {a : Option ℝ} {v : ℝ → Option ℝ} {c : Option ℝ}
    {E s o m : Option ℝ} (l₀ : ℚ) (hl₀ : decide (0 < l₀) = true)
    (ha : a = some (Numeric.denote (s := .real) l₀)) (hv : PowerOn v (some c) E)
    (ho : o = some (Numeric.denote (s := .real) (1 : ℚ)))
    (hm : m = some (Numeric.denote (s := .real) (-1 : ℚ))) (hs : s = Value.add E o) :
    partialIntegral volume (fun x => Value.mask (compare strict a (some x)) (v x)) =
      after [c, E] (Binding.guardValue (Value.or (Value.not (Value.nonzero c)) (Value.lt E m))
        (Value.mask (Value.nonzero c) (Value.mul c (Value.mul m
          (Value.mul (Functions.powerR.apply a s) (Value.inv s)))))) := by
  have hl : (0 : ℝ) < (l₀ : ℝ) := by exact_mod_cast of_decide_eq_true hl₀
  have hA : a = some (l₀ : ℝ) := by rw [ha]; simp [Numeric.denote]
  have hpos : ∀ x : ℝ, (if strict = true then (l₀ : ℝ) < x else (l₀ : ℝ) ≤ x) → 0 < x :=
    fun x hx => by
      cases strict
      · have h : (l₀ : ℝ) ≤ x := hx
        linarith
      · have h : (l₀ : ℝ) < x := hx
        linarith
  have hin : (if strict = true then (l₀ : ℝ) < (l₀ : ℝ) + 1 else (l₀ : ℝ) ≤ (l₀ : ℝ) + 1) := by
    cases strict <;> simp
  -- Where the value is missing at a point beyond the bound, so is the weight.
  have absent : v ((l₀ : ℝ) + 1) = none → partialIntegral volume
      (fun x => Value.mask (compare strict a (some x)) (v x)) = none := fun h => by
    apply if_neg
    intro hd
    obtain ⟨r, hr⟩ := hd.1 ((l₀ : ℝ) + 1)
    have hr' : Value.mask (compare strict a (some ((l₀ : ℝ) + 1))) (v ((l₀ : ℝ) + 1)) = some r := hr
    rw [h, hA] at hr'
    cases strict <;> simp [compare, Value.lt, Value.le, Value.mask] at hr'
  rcases c with _ | k
  · rw [absent (by rw [hv.equation _ (hpos _ hin)]; cases E <;> rfl)]
    rfl
  rcases E with _ | r
  · rw [absent (by rw [hv.equation _ (hpos _ hin)]; rfl)]
    rfl
  by_cases hk : k = 0
  · subst hk
    have hg : ∀ x : ℝ, (if strict = true then (l₀ : ℝ) < x else (l₀ : ℝ) ≤ x) →
        v x = some ((fun _ : ℝ => (0 : ℝ)) x) := fun x hx => by
      rw [hv.equation x (hpos x hx)]
      simp [scaleBy, Value.mul]
    rw [hA, (above_observation_value strict (l₀ : ℝ) hg).1 integrableOn_zero]
    simp [after, Value.nonzero, Value.not, Value.or, Value.mask, Binding.guardValue]
  · rw [power_above_steady strict l₀ hl₀ ha hv (fun t ht => by cases ht; exact hk) ho hm hs]
    simp [after, Value.nonzero, hk, Value.not, Value.or, Value.mask, scaleBy]

/-- From a lower bound that is zero and strict, under a factor that may be
zero. An empty interval has the mass zero whatever the factor and the
exponent are, so they come under its mask. -/
theorem power_above_zero_masked (swap su : Bool) {a b : Option ℝ} {v : ℝ → Option ℝ}
    {c : Option ℝ} {E s o m : Option ℝ}
    (ha : a = some (Numeric.denote (s := .real) (0 : ℚ))) (hv : PowerOn v (some c) E)
    (ho : o = some (Numeric.denote (s := .real) (1 : ℚ)))
    (hm : m = some (Numeric.denote (s := .real) (-1 : ℚ))) (hs : s = Value.add E o) :
    partialIntegral volume (fun x => Value.mask (intervalGuard swap true su a b x) (v x)) =
      Value.mask (compare (true || su) a b) (after [c, E] (Binding.guardValue
        (Value.or (Value.not (Value.nonzero c)) (Value.lt m E))
        (Value.mask (Value.nonzero c) (Value.mul c
          (Value.mul (Functions.powerR.apply b s) (Value.inv s)))))) := by
  by_cases hk : c = some 0
  swap
  · -- A factor that is missing or not zero: the value under a factor that
    -- cannot be zero.
    rw [power_above_zero_steady swap su ha hv (fun t ht => by
      intro h0
      exact hk (by rw [ht, h0])) ho hm hs]
    congr 1
    rcases c with _ | k
    · cases E <;> simp [after, scaleBy, Value.mul, Binding.guardValue, Value.lt]
    · have hk' : k ≠ 0 := fun h => hk (by rw [h])
      rcases E with _ | r
      · simp [after, scaleBy, Value.mul, Binding.guardValue, Value.lt]
      · simp [after, Value.nonzero, hk', Value.not, Value.or, Value.mask, scaleBy]
  subst hk
  have hA : a = some (0 : ℝ) := by rw [ha]; simp [Numeric.denote]
  subst hA
  have missing : ∀ (f : ℝ → Option ℝ) (y : ℝ), f y = none → partialIntegral volume f = none := by
    intro f y hy
    apply if_neg
    intro hd
    obtain ⟨r, hr⟩ := hd.1 y
    rw [hy] at hr
    cases hr
  cases b with
  | none =>
    have hn : compare (true || su) (some (0 : ℝ)) none = none := by cases su <;> rfl
    rw [hn]
    refine missing _ 1 ?_
    cases swap <;> cases su <;>
      simp [intervalGuard, compare, Value.and, Value.lt, Value.le, Value.mask]
  | some u =>
    have hf : Masked (fun x => Value.mask (intervalGuard swap true su (some 0) (some u) x) (v x))
        (intervalGuard swap true su (some 0) (some u)) v := ⟨fun _ => rfl⟩
    rw [compare_power]
    by_cases hT : (if (true || su) = true then (0 : ℝ) < u else 0 ≤ u)
    · have hu : 0 < u := by simpa using hT
      rw [decide_eq_true hT]
      have hmid : (if true = true then (0 : ℝ) < (0 + u) / 2 else 0 ≤ (0 + u) / 2) ∧
          (if su = true then (0 + u) / 2 < u else (0 + u) / 2 ≤ u) := by
        have h1 : (0 : ℝ) < (0 + u) / 2 := by linarith
        have h2 : (0 + u) / 2 < u := by linarith
        cases su
        · exact ⟨h1, h2.le⟩
        · exact ⟨h1, h2⟩
      have hpos : ∀ x : ℝ, ((if true = true then (0 : ℝ) < x else 0 ≤ x) ∧
          (if su = true then x < u else x ≤ u)) → 0 < x := fun x hx => by simpa using hx.1
      cases E with
      | none =>
        have hnone : v ((0 + u) / 2) = none := by
          rw [hv.equation _ (hpos _ hmid)]
          rfl
        rw [interval_observation_missing swap true su 0 u hf hmid hnone]
        rfl
      | some r =>
        have hg : ∀ x : ℝ, ((if true = true then (0 : ℝ) < x else 0 ≤ x) ∧
            (if su = true then x < u else x ≤ u)) → v x = some ((fun _ : ℝ => (0 : ℝ)) x) :=
          fun x hx => by
            rw [hv.equation x (hpos x hx)]
            simp [scaleBy, Value.mul]
        rw [(interval_observation_value swap true su 0 u hf hg).1 integrableOn_zero]
        simp [after, Value.nonzero, Value.not, Value.or, Value.mask, Binding.guardValue]
    · rw [interval_observation_empty swap true su 0 u hf hT, decide_eq_false hT]
      rfl

/-! A number for the sum of the exponents decides the guard. Where it is in
its range the weight is integrable whatever the factor is, and zero where
the factor is: the result is the factor times the value, with no guard and
no mask. -/

/-- Above a lower bound that is a positive number, with a number below
minus one for the sum of the exponents. -/
theorem power_above_closed (strict : Bool) {a : Option ℝ} {v : ℝ → Option ℝ} {c : Option ℝ}
    {E s o m : Option ℝ} (l₀ : ℚ) (hl₀ : decide (0 < l₀) = true) (e₀ : ℚ)
    (he₀ : decide (e₀ < -1) = true)
    (ha : a = some (Numeric.denote (s := .real) l₀)) (hv : PowerOn v (some c) E)
    (hE : E = some (Numeric.denote (s := .real) e₀))
    (ho : o = some (Numeric.denote (s := .real) (1 : ℚ)))
    (hm : m = some (Numeric.denote (s := .real) (-1 : ℚ))) (hs : s = Value.add E o) :
    partialIntegral volume (fun x => Value.mask (compare strict a (some x)) (v x)) =
      Value.mul c (Value.mul m (Value.mul (Functions.powerR.apply a s) (Value.inv s))) := by
  rw [power_above_masked strict l₀ hl₀ ha hv ho hm hs]
  have hl : (0 : ℝ) < (l₀ : ℝ) := by exact_mod_cast of_decide_eq_true hl₀
  have he : ((e₀ : ℚ) : ℝ) < -1 := by exact_mod_cast of_decide_eq_true he₀
  have hE' : E = some ((e₀ : ℚ) : ℝ) := by rw [hE]; simp [Numeric.denote]
  have hA : a = some (l₀ : ℝ) := by rw [ha]; simp [Numeric.denote]
  have hO : o = some (1 : ℝ) := by rw [ho]; simp [Numeric.denote]
  have hM : m = some (-1 : ℝ) := by rw [hm]; simp [Numeric.denote]
  subst hE' hA hO hM hs
  generalize ((e₀ : ℚ) : ℝ) = e at he
  generalize (l₀ : ℝ) = l at hl
  have hr1 : e + 1 ≠ 0 := by linarith
  have hbl : Functions.powerR.apply (some l) (some (e + 1)) = some (l ^ (e + 1)) := by
    simp only [Function2.apply, Functions.powerR, Option.some_bind]
    exact if_pos (Or.inl hl)
  rcases c with _ | k
  · rfl
  by_cases hk : k = 0
  · subst hk
    simp [after, Value.nonzero, Value.not, Value.or, Value.mask, Binding.guardValue, Value.add,
      hbl, Value.mul, Value.inv, hr1]
  · simp [after, Value.nonzero, hk, Value.not, Value.or, Value.mask, Binding.guardValue,
      Value.lt, he]

/-- From a lower bound that is zero and strict, with a number above minus
one for the sum of the exponents. -/
theorem power_above_zero_closed (swap su : Bool) {a b : Option ℝ} {v : ℝ → Option ℝ}
    {c : Option ℝ} {E s o m : Option ℝ} (e₀ : ℚ) (he₀ : decide (-1 < e₀) = true)
    (ha : a = some (Numeric.denote (s := .real) (0 : ℚ))) (hv : PowerOn v (some c) E)
    (hE : E = some (Numeric.denote (s := .real) e₀))
    (ho : o = some (Numeric.denote (s := .real) (1 : ℚ)))
    (hm : m = some (Numeric.denote (s := .real) (-1 : ℚ))) (hs : s = Value.add E o) :
    partialIntegral volume (fun x => Value.mask (intervalGuard swap true su a b x) (v x)) =
      Value.mask (compare (true || su) a b)
        (Value.mul c (Value.mul (Functions.powerR.apply b s) (Value.inv s))) := by
  rw [power_above_zero_masked swap su ha hv ho hm hs]
  have he : (-1 : ℝ) < ((e₀ : ℚ) : ℝ) := by exact_mod_cast of_decide_eq_true he₀
  have hE' : E = some ((e₀ : ℚ) : ℝ) := by rw [hE]; simp [Numeric.denote]
  have hA : a = some (0 : ℝ) := by rw [ha]; simp [Numeric.denote]
  have hO : o = some (1 : ℝ) := by rw [ho]; simp [Numeric.denote]
  have hM : m = some (-1 : ℝ) := by rw [hm]; simp [Numeric.denote]
  subst hE' hA hO hM hs
  generalize ((e₀ : ℚ) : ℝ) = e at he
  have hr1 : e + 1 ≠ 0 := by linarith
  rcases b with _ | u
  · cases su <;> rfl
  by_cases hu : 0 < u
  · have hbu : Functions.powerR.apply (some u) (some (e + 1)) = some (u ^ (e + 1)) := by
      simp only [Function2.apply, Functions.powerR, Option.some_bind]
      exact if_pos (Or.inl hu)
    rcases c with _ | k
    · cases su <;> simp [compare, Value.lt, hu, Value.mask, after, Value.mul]
    by_cases hk : k = 0
    · subst hk
      cases su <;> simp [compare, Value.lt, hu, Value.mask, after, Value.nonzero, Value.not,
        Value.or, Binding.guardValue, Value.add, hbu, Value.mul, Value.inv, hr1]
    · cases su <;> simp [compare, Value.lt, hu, he, Value.mask, after, Value.nonzero, hk,
        Value.not, Value.or, Binding.guardValue]
  · cases su <;> simp [compare, Value.lt, hu, Value.mask]

end QSym.Distribution.StepSource
