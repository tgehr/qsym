import QSym.DistributionLogPower
import QSym.DistributionRoot

/-!
Observations between two bounds that add. An observation is missing where
its density is undefined somewhere, and also where the density is defined
everywhere and not integrable. Only the first is shared by a sum: `1/x` and
`-1/x` above zero are not integrable, and their sum is. So a summand has to
be an observation that is missing only where its density is undefined.

A logarithm, a power of one and a root between two bounds are such: the
value is integrable between any two points between which it is defined
everywhere. A quotient by a power of the axis is such between bounds that
are not strict, where the pole is a point of the guard or away from it.
-/

namespace QSym.Distribution.StepSource
open MeasureTheory Set

/-- The points between two bounds, strict or not. -/
def Between (sl su : Bool) (l u x : ℝ) : Prop :=
  (if sl = true then l < x else l ≤ x) ∧ (if su = true then x < u else x ≤ u)

/-- A value that is integrable between any two points between which it is
defined everywhere. -/
def Tame (sl su : Bool) (v : ℝ → Option ℝ) : Prop :=
  ∀ l u : ℝ, (∀ x, Between sl su l u x → v x ≠ none) →
    ∃ g : ℝ → ℝ, (∀ x, Between sl su l u x → v x = some (g x)) ∧ IntegrableOn g (Ioo l u) volume

private theorem between_mid {sl su : Bool} {l u : ℝ} (h : l < u) :
    Between sl su l u ((l + u) / 2) := by
  constructor <;> split_ifs <;> linarith

/-- The observation of such a value between two bounds is missing only where
the density is undefined at a point: it is one that adds. -/
theorem between_piece (swap sl su : Bool) {a b : Option ℝ} {f v : ℝ → Option ℝ}
    {out : Option ℝ} (hf : Masked f (intervalGuard swap sl su a b) v)
    (h : partialIntegral volume (fun x => Value.mask (intervalGuard swap sl su a b x) (v x)) =
      out) (ht : Tame sl su v) : Piece f out := by
  have hfe : f = fun x => Value.mask (intervalGuard swap sl su a b x) (v x) :=
    funext hf.equation
  rw [hfe]
  refine Piece.of_integral h fun hn => ?_
  cases a with
  | none =>
    cases b with
    | none => exact ⟨0, by cases swap <;> cases sl <;> cases su <;> rfl⟩
    | some u =>
      refine ⟨u - 1, ?_⟩
      cases swap <;> cases sl <;> cases su <;>
        simp [intervalGuard, compare, Value.and, Value.lt, Value.le, Value.mask]
  | some l =>
    cases b with
    | none =>
      refine ⟨l + 1, ?_⟩
      cases swap <;> cases sl <;> cases su <;>
        simp [intervalGuard, compare, Value.and, Value.lt, Value.le, Value.mask]
    | some u =>
      by_contra hno
      have hF : Masked (fun x => Value.mask (intervalGuard swap sl su (some l) (some u) x) (v x))
          (intervalGuard swap sl su (some l) (some u)) v := ⟨fun _ => rfl⟩
      have hd : ∀ x, Between sl su l u x → v x ≠ none := fun x hx hv => by
        refine hno ⟨x, ?_⟩
        obtain ⟨h1, h2⟩ := hx
        rw [hv]
        cases swap <;> cases sl <;> cases su <;>
          simp_all [intervalGuard, compare, Value.and, Value.lt, Value.le, Value.mask]
      obtain ⟨g, hg, hint⟩ := ht l u hd
      have hsome := (interval_observation_value swap sl su l u hF hg).1 hint
      rw [h, hn] at hsome
      cases hsome

/-- A factor that does not depend on the axis times a real function where a
condition holds, and undefined elsewhere: such a value, where the function
is integrable between any two points between which the condition holds. -/
theorem Tame.of_scaled {sl su : Bool} {v : ℝ → Option ℝ} (c : Option ℝ) (g : ℝ → ℝ)
    (P : ℝ → Prop) (hv : ∀ x, P x → v x = Value.mul c (some (g x)))
    (hu : ∀ x, ¬ P x → v x = none)
    (hint : ∀ l u : ℝ, l < u → (∀ x, Between sl su l u x → P x) →
      IntegrableOn g (Ioo l u) volume) : Tame sl su v := by
  intro l u hd
  have hP : ∀ x, Between sl su l u x → P x := fun x hx => by
    by_contra hn
    exact hd x hx (hu x hn)
  by_cases hlu : l < u
  · cases c with
    | none =>
      have hx := between_mid (sl := sl) (su := su) hlu
      exact absurd (by rw [hv _ (hP _ hx)]; rfl) (hd _ hx)
    | some c0 =>
      exact ⟨fun x => c0 * g x, fun x hx => by rw [hv x (hP x hx)]; rfl,
        (hint l u hlu hP).const_mul c0⟩
  · refine ⟨fun x => (v x).getD 0, fun x hx => ?_, ?_⟩
    · cases hvx : v x with
      | none => exact absurd hvx (hd x hx)
      | some r => simp [hvx]
    · rw [Ioo_eq_empty hlu]
      exact integrableOn_empty

/-- The same without a factor. -/
theorem Tame.of_value {sl su : Bool} {v : ℝ → Option ℝ} (g : ℝ → ℝ) (P : ℝ → Prop)
    (hv : ∀ x, P x → v x = some (g x)) (hu : ∀ x, ¬ P x → v x = none)
    (hint : ∀ l u : ℝ, l < u → (∀ x, Between sl su l u x → P x) →
      IntegrableOn g (Ioo l u) volume) : Tame sl su v :=
  Tame.of_scaled (some 1) g P (fun x hx => by rw [hv x hx]; simp [Value.mul]) hu hint

/-- A point between two bounds below the first of which is negative is
negative, where there is any point between them. -/
private theorem between_negative {sl su : Bool} {l u : ℝ} (hlu : l < u) (hl : l < 0) :
    ∃ x, Between sl su l u x ∧ x < 0 := by
  refine ⟨(l + min u 0) / 2, ⟨?_, ?_⟩, ?_⟩
  · have := min_le_left u 0
    have h0 : l < min u 0 := lt_min hlu hl
    split_ifs <;> linarith
  · have := min_le_left u 0
    have h0 : l < min u 0 := lt_min hlu hl
    split_ifs <;> linarith
  · have := min_le_right u 0
    linarith

private theorem integrableOn_of_interval {g : ℝ → ℝ} {l u : ℝ} (hlu : l < u)
    (h : IntervalIntegrable g volume l u) : IntegrableOn g (Ioo l u) volume :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le hlu.le).1 h

/-! A logarithm. -/

theorem LogOn.tame {v : ℝ → Option ℝ} {p q : List ℚ} (hv : LogOn v p q) (sl su : Bool) :
    Tame sl su v :=
  Tame.of_value (fun x => polyEval p x * Real.log x + polyEval q x) (fun x => 0 < x)
    hv.equation (fun x hx => hv.undefined x (not_lt.1 hx))
    fun l u hlu _ => integrableOn_of_interval hlu (log_intervalIntegrable p q l u)

theorem LogFraction.tame {v : ℝ → Option ℝ} {c : Option ℝ} {p q : List ℚ}
    (hv : LogFraction v (some c) p q true) (sl su : Bool) : Tame sl su v :=
  Tame.of_scaled c (fun x => polyEval p x * Real.log x + polyEval q x) (fun x => 0 < x)
    (fun x hx => hv.equation x fun _ => hx) (fun x hx => hv.undefined rfl x (not_lt.1 hx))
    fun l u hlu _ => integrableOn_of_interval hlu (log_intervalIntegrable p q l u)

/-! A polynomial in the logarithm, which is integrable next to zero. -/

private theorem logPoly_integrableOn (qs : List (List ℚ)) {sl su : Bool} {l u : ℝ}
    (hlu : l < u) (hP : ∀ x, Between sl su l u x → 0 < x) :
    IntegrableOn (fun x : ℝ => logPolyEval qs x (Real.log x) * (x⁻¹) ^ 0) (Ioo l u) volume := by
  have hl : 0 ≤ l := by
    by_contra hn
    obtain ⟨x, hx, hx0⟩ := between_negative (sl := sl) (su := su) hlu (not_le.1 hn)
    exact absurd (hP x hx) (not_lt.2 hx0.le)
  have h := logPoly_intervalIntegrable qs 0 hl hlu.le
  simp only [pow_zero, one_mul] at h
  simp only [pow_zero, mul_one]
  exact integrableOn_of_interval hlu h

theorem LogPower.tame {v : ℝ → Option ℝ} {qs : List (List ℚ)}
    (hv : LogPower v none qs 0 true) (sl su : Bool) : Tame sl su v :=
  Tame.of_value (fun x => logPolyEval qs x (Real.log x) * (x⁻¹) ^ 0) (fun x => 0 < x)
    hv.equation (fun x hx => hv.undefined rfl x (not_lt.1 hx))
    fun _ _ hlu hP => logPoly_integrableOn qs hlu hP

theorem LogPower.tame_scaled {v : ℝ → Option ℝ} {c : Option ℝ} {qs : List (List ℚ)}
    (hv : LogPower v (some c) qs 0 true) (sl su : Bool) : Tame sl su v :=
  Tame.of_scaled c (fun x => logPolyEval qs x (Real.log x) * (x⁻¹) ^ 0) (fun x => 0 < x)
    hv.equation (fun x hx => hv.undefined rfl x (not_lt.1 hx))
    fun _ _ hlu hP => logPoly_integrableOn qs hlu hP

/-! Over a power of the axis the value is not integrable next to zero. Above
a lower bound that is not strict that bound is a point of the guard: it is
positive where the value is defined there. -/

private theorem logRatio_integrableOn (ps : List (List ℚ)) (N : ℕ) {su : Bool} {l u : ℝ}
    (hlu : l < u) (hP : ∀ x, Between false su l u x → 0 < x) :
    IntegrableOn (fun x : ℝ => logPolyEval ps x (Real.log x) * (x⁻¹) ^ N) (Ioo l u) volume := by
  have hl : 0 < l := hP l ⟨le_refl l, by split_ifs <;> linarith⟩
  exact ((logRatio_continuousOn ps N hl).integrableOn_Icc (μ := volume)).mono_set
    Ioo_subset_Icc_self

theorem LogPower.tame_over {v : ℝ → Option ℝ} {ps : List (List ℚ)} {N : ℕ}
    (hv : LogPower v none ps N true) (su : Bool) : Tame false su v :=
  Tame.of_value (fun x => logPolyEval ps x (Real.log x) * (x⁻¹) ^ N) (fun x => 0 < x)
    hv.equation (fun x hx => hv.undefined rfl x (not_lt.1 hx))
    fun _ _ hlu hP => logRatio_integrableOn ps N hlu hP

theorem LogPower.tame_over_scaled {v : ℝ → Option ℝ} {c : Option ℝ} {ps : List (List ℚ)}
    {N : ℕ} (hv : LogPower v (some c) ps N true) (su : Bool) : Tame false su v :=
  Tame.of_scaled c (fun x => logPolyEval ps x (Real.log x) * (x⁻¹) ^ N) (fun x => 0 < x)
    hv.equation (fun x hx => hv.undefined rfl x (not_lt.1 hx))
    fun _ _ hlu hP => logRatio_integrableOn ps N hlu hP

/-! A quotient by a power of the axis, between bounds that are not strict:
both are points of the guard, and zero is not between them where the value
is defined at each point. -/

private theorem ratio_integrableOn (p : List ℚ) (N : ℕ) {l u : ℝ}
    (hP : ∀ x, Between false false l u x → x ≠ 0) :
    IntegrableOn (fun x : ℝ => polyEval p x * (x⁻¹) ^ N) (Ioo l u) volume := by
  have hc : ContinuousOn (fun x : ℝ => polyEval p x * (x⁻¹) ^ N) (Icc l u) := fun x hx =>
    ((polyEval_continuous p).continuousAt.mul
      ((continuousAt_inv₀ (hP x ⟨hx.1, hx.2⟩)).pow N)).continuousWithinAt
  exact (hc.integrableOn_Icc (μ := volume)).mono_set Ioo_subset_Icc_self

theorem RatioOn.tame {v : ℝ → Option ℝ} {p : List ℚ} {N : ℕ} (hv : RatioOn v p N) :
    Tame false false v :=
  Tame.of_value (fun x => polyEval p x * (x⁻¹) ^ N) (fun x => x ≠ 0) hv.equation
    (fun x hx => by rw [not_not.1 hx]; exact hv.undefined)
    fun _ _ _ hP => ratio_integrableOn p N hP

theorem Fraction.tame {v : ℝ → Option ℝ} {c : Option ℝ} {p : List ℚ} {N : ℕ}
    (hv : Fraction v (some c) p N true) : Tame false false v :=
  Tame.of_scaled c (fun x => polyEval p x * (x⁻¹) ^ N) (fun x => x ≠ 0)
    (fun x hx => hv.equation x fun _ => hx)
    (fun x hx => by rw [not_not.1 hx]; exact hv.undefined rfl)
    fun _ _ _ hP => ratio_integrableOn p N hP

/-! A root, and the inverse of one, which is integrable next to zero. -/

private theorem root_integrableOn (inverse : Bool) (p q : List ℚ) {sl su : Bool} {l u : ℝ}
    (hlu : l < u) (hP : ∀ x, Between sl su l u x → rootDomain inverse x) :
    IntegrableOn (fun x : ℝ => polyEval p x * rootFactor inverse x + polyEval q x) (Ioo l u)
      volume := by
  have hl : 0 ≤ l := by
    by_contra hn
    obtain ⟨x, hx, hx0⟩ := between_negative (sl := sl) (su := su) hlu (not_le.1 hn)
    have hd := hP x hx
    cases inverse
    · exact absurd hd (not_le.2 hx0)
    · exact absurd hd (not_lt.2 hx0.le)
  exact integrableOn_of_interval hlu (root_intervalIntegrable inverse p q hl hlu.le)

theorem RootOn.tame {inverse : Bool} {v : ℝ → Option ℝ} {p q : List ℚ}
    (hv : RootOn inverse v p q) (sl su : Bool) : Tame sl su v :=
  Tame.of_value (fun x => polyEval p x * rootFactor inverse x + polyEval q x)
    (rootDomain inverse) hv.equation hv.undefined
    fun _ _ hlu hP => root_integrableOn inverse p q hlu hP

theorem RootFraction.tame {inverse : Bool} {v : ℝ → Option ℝ} {c : Option ℝ} {p q : List ℚ}
    (hv : RootFraction inverse v (some c) p q true) (sl su : Bool) : Tame sl su v :=
  Tame.of_scaled c (fun x => polyEval p x * rootFactor inverse x + polyEval q x)
    (rootDomain inverse) (fun x hx => hv.equation x fun _ => hx) (hv.undefined rfl)
    fun _ _ hlu hP => root_integrableOn inverse p q hlu hP

/-! Around another point of the axis, under a guard that does not mention the
axis, and beside a summand that does not mention it. -/

theorem Tame.shift {sl su : Bool} {v : ℝ → Option ℝ} (s : ℚ)
    (h : Tame sl su (fun y => v (y + (s : ℝ)))) : Tame sl su v := by
  intro l u hd
  have hb : ∀ y, Between sl su (l - s) (u - s) y → Between sl su l u (y + s) := fun y hy => by
    obtain ⟨h1, h2⟩ := hy
    constructor <;> split_ifs at * <;> linarith
  obtain ⟨g, hg, hint⟩ := h (l - s) (u - s) fun y hy => hd (y + s) (hb y hy)
  refine ⟨fun x => g (x - s), fun x hx => ?_, ?_⟩
  · have hx' : Between sl su (l - s) (u - s) (x - s) := by
      obtain ⟨h1, h2⟩ := hx
      constructor <;> split_ifs at * <;> linarith
    have := hg (x - s) hx'
    simpa using this
  · by_cases hlu : l < u
    · have hi : IntervalIntegrable g volume (l - s) (u - s) :=
        (intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith)).2 hint
      have := hi.comp_sub_right (s : ℝ)
      simp only [sub_add_cancel] at this
      exact integrableOn_of_interval hlu this
    · rw [Ioo_eq_empty hlu]
      exact integrableOn_empty

theorem Tame.guard {sl su : Bool} {v : ℝ → Option ℝ} (q : Option Bool) (h : Tame sl su v) :
    Tame sl su (fun x => Binding.guardValue q (v x)) := by
  by_cases hq : q = some true
  · subst hq
    exact h
  · exact Tame.of_value (fun _ => 0) (fun _ => False) (fun _ hx => hx.elim)
      (fun x _ => by simp [Binding.guardValue, hq])
      fun l u hlu hP => (hP _ (between_mid hlu)).elim

theorem Tame.add_constant {sl su : Bool} {v : ℝ → Option ℝ} (w : ℝ → Option ℝ) (κ : Option ℝ)
    (hv : ∀ x, v x = Value.add (w x) κ) (h : Tame sl su w) : Tame sl su v := by
  intro l u hd
  have hw : ∀ x, Between sl su l u x → w x ≠ none := fun x hx hn =>
    hd x hx (by rw [hv x, hn]; rfl)
  obtain ⟨g, hg, hint⟩ := h l u hw
  cases κ with
  | none =>
    refine ⟨fun x => (v x).getD 0, fun x hx => ?_, ?_⟩
    · cases hvx : v x with
      | none => exact absurd hvx (hd x hx)
      | some r => simp [hvx]
    · by_cases hlu : l < u
      · have hx := between_mid (sl := sl) (su := su) hlu
        exact absurd (by rw [hv, hg _ hx]; rfl) (hd _ hx)
      · rw [Ioo_eq_empty hlu]
        exact integrableOn_empty
  | some k =>
    exact ⟨fun x => g x + k, fun x hx => by rw [hv x, hg x hx]; rfl,
      hint.add (integrableOn_const.2 (Or.inr measure_Ioo_lt_top))⟩

/-- A summand that is another at every point adds as that one does. So one
under the guard of its own domain does, however that domain is written:
`guard_domain` has that it is what is under the guard. -/
theorem Piece.of_domain {f v : ℝ → Option ℝ} {out : Option ℝ} (h : Piece v out)
    (hf : ∀ x, f x = v x) : Piece f out := by
  have he : f = v := funext hf
  rw [he]
  exact h

/-- A summand under a guard that holds wherever a condition `g` does: given
`g` it is what is under the guard at every point, and adds as that does. The
evidence is one condition that is true at a point of the axis that is a
variable: `g` fails or the guard holds. -/
theorem Piece.of_given {g : Option Bool} (hg : g = some true) {f v : ℝ → Option ℝ}
    {e : ℝ → Option Bool} {out : Option ℝ} (h : Piece v out)
    (hf : ∀ x, f x = Binding.guardValue (e x) (v x))
    (he : ∀ x, Value.or (Value.not g) (e x) = some true) : Piece f out :=
  Piece.of_domain h fun x => by
    subst hg
    have holds : e x = some true := he x
    rw [hf, holds]
    rfl

/-- The weight that is zero at every point adds zero. -/
theorem Piece.nought {z : ℝ → Option ℝ} {out : Option ℝ}
    (hz : ∀ x, z x = some (Numeric.denote (s := .real) (0 : ℚ)))
    (ho : out = some (Numeric.denote (s := .real) (0 : ℚ))) : Piece z out := by
  have hzero : (Numeric.denote (s := .real) (0 : ℚ)) = (0 : ℝ) := by simp [Numeric.denote]
  rw [hzero] at ho
  have hx : ∀ x, z x = some 0 := fun x => by rw [hz, hzero]
  have hfun : (fun x => (z x).getD 0) = fun _ => (0 : ℝ) := funext fun x => by rw [hx]; rfl
  refine Or.inl ⟨fun x => ⟨0, hx x⟩, ?_, ?_⟩
  · rw [hfun]
    exact integrable_zero _ _ _
  · rw [hfun, ho]
    simp

end QSym.Distribution.StepSource
