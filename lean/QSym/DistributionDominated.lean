import QSym.DistributionPieces

/-!
Sums of observations next to a pole. A summand that is defined everywhere and
not integrable does not add: the sum may be integrable. It does where it is
small against one summand `F` of the sum, in that it is below every multiple
of `F` up to an integrable function: then the sum is integrable exactly
where `F` is, as it is with summands that add.
-/

namespace QSym.Distribution.StepSource
open MeasureTheory Set Filter Topology

/-- `g` is small against `f`: up to an integrable function it is below every
multiple of `f`. -/
def Small (f g : ℝ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ h : ℝ → ℝ, Integrable h volume ∧ ∀ x, |g x| ≤ ε * |f x| + h x

theorem Small.of_integrable (f : ℝ → ℝ) {g : ℝ → ℝ} (hg : Integrable g volume) : Small f g :=
  fun ε hε => ⟨fun x => |g x|, hg.abs, fun x => by
    have := mul_nonneg hε.le (abs_nonneg (f x))
    linarith⟩

theorem Small.add {f g₁ g₂ : ℝ → ℝ} (h₁ : Small f g₁) (h₂ : Small f g₂) :
    Small f (fun x => g₁ x + g₂ x) := by
  intro ε hε
  obtain ⟨k₁, hk₁, hb₁⟩ := h₁ (ε / 2) (half_pos hε)
  obtain ⟨k₂, hk₂, hb₂⟩ := h₂ (ε / 2) (half_pos hε)
  refine ⟨fun x => k₁ x + k₂ x, hk₁.add hk₂, fun x => ?_⟩
  have h3 := abs_add (g₁ x) (g₂ x)
  have h4 := hb₁ x
  have h5 := hb₂ x
  show |g₁ x + g₂ x| ≤ ε * |f x| + (k₁ x + k₂ x)
  linarith

/-- With a summand that is small against it, a function that is not
integrable stays so. -/
theorem Small.not_integrable {f g : ℝ → ℝ} (h : Small f g)
    (hm : AEStronglyMeasurable f volume) (hf : ¬ Integrable f volume) :
    ¬ Integrable (fun x => f x + g x) volume := by
  intro hs
  obtain ⟨k, hk, hb⟩ := h (1 / 2) (by norm_num)
  refine hf (Integrable.mono' ((hs.abs.const_mul 2).add (hk.const_mul 2)) hm
    (Eventually.of_forall fun x => ?_))
  have h1 := hb x
  have h2 : |f x| ≤ |f x + g x| + |g x| := by
    have h3 := abs_sub (f x + g x) (g x)
    rwa [add_sub_cancel_right] at h3
  rw [Real.norm_eq_abs]
  show |f x| ≤ 2 * |f x + g x| + 2 * k x
  linarith

/-- A summand next to a value `F`, with what it adds: that is missing where
the summand is undefined somewhere; and where both are defined everywhere the
summand is small against `F`, and integrable with this integral where `F`
is integrable. -/
def Under (F g : ℝ → Option ℝ) (t : Option ℝ) : Prop :=
  ((∃ x, g x = none) → t = none) ∧
    ((∀ x, Value.Defined (F x)) → (∀ x, Value.Defined (g x)) →
      Small (fun x => (F x).getD 0) (fun x => (g x).getD 0) ∧
        (Integrable (fun x => (F x).getD 0) volume →
          Integrable (fun x => (g x).getD 0) volume ∧ t = some (∫ x, (g x).getD 0)))

/-- An observation that adds is such a summand next to any value. -/
theorem Under.of_piece (F : ℝ → Option ℝ) {g : ℝ → Option ℝ} {t : Option ℝ} (h : Piece g t) :
    Under F g t := by
  rcases h with ⟨hd, hi, ho⟩ | ⟨⟨x, hx⟩, ho⟩
  · refine ⟨fun ⟨x, hx⟩ => ?_, fun _ _ => ⟨Small.of_integrable _ hi, fun _ => ⟨hi, ho⟩⟩⟩
    obtain ⟨r, hr⟩ := hd x
    rw [hx] at hr
    cases hr
  · refine ⟨fun _ => ho, fun _ hd => ?_⟩
    obtain ⟨r, hr⟩ := hd x
    rw [hx] at hr
    cases hr

/-- A summand that is another at every point is such a summand as that is. -/
theorem Under.of_domain {F g v : ℝ → Option ℝ} {t : Option ℝ} (h : Under F v t)
    (hf : ∀ x, g x = v x) : Under F g t := by
  have he : g = v := funext hf
  rw [he]
  exact h

/-- An observation is such a summand where it is small against `F` and
integrable where `F` is. -/
theorem Under.of_observation {F g : ℝ → Option ℝ} {t : Option ℝ}
    (ht : partialIntegral volume g = t)
    (hs : (∀ x, Value.Defined (F x)) → (∀ x, Value.Defined (g x)) →
      Small (fun x => (F x).getD 0) (fun x => (g x).getD 0) ∧
        (Integrable (fun x => (F x).getD 0) volume →
          Integrable (fun x => (g x).getD 0) volume)) :
    Under F g t := by
  refine ⟨fun ⟨x, hx⟩ => ?_, fun hF hg => ⟨(hs hF hg).1, fun hi => ?_⟩⟩
  · rw [← ht]
    apply if_neg
    intro hd
    obtain ⟨r, hr⟩ := hd.1 x
    rw [hx] at hr
    cases hr
  · have hgi := (hs hF hg).2 hi
    exact ⟨hgi, by rw [← ht]; exact partialIntegral_valid volume g hg hgi⟩

/-- The sum of two such summands is one. -/
theorem Under.add {F g h : ℝ → Option ℝ} {s t : Option ℝ} (hg : Under F g s)
    (hh : Under F h t) : Under F (fun x => Value.add (g x) (h x)) (Value.add s t) := by
  refine ⟨fun ⟨x, hx⟩ => ?_, fun hF hd => ?_⟩
  · cases hgx : g x with
    | none =>
      rw [hg.1 ⟨x, hgx⟩]
      rfl
    | some a =>
      cases hhx : h x with
      | none =>
        rw [hh.1 ⟨x, hhx⟩]
        cases s <;> rfl
      | some b =>
        have hx' : Value.add (g x) (h x) = none := hx
        rw [hgx, hhx] at hx'
        cases hx'
  · have hgd : ∀ x, Value.Defined (g x) := fun x => by
      obtain ⟨r, hr⟩ := hd x
      have hr' : Value.add (g x) (h x) = some r := hr
      cases hgx : g x with
      | none =>
        rw [hgx] at hr'
        cases hr'
      | some a => exact ⟨a, rfl⟩
    have hhd : ∀ x, Value.Defined (h x) := fun x => by
      obtain ⟨r, hr⟩ := hd x
      have hr' : Value.add (g x) (h x) = some r := hr
      cases hhx : h x with
      | none =>
        rw [hhx] at hr'
        cases hgx : g x <;> rw [hgx] at hr' <;> cases hr'
      | some b => exact ⟨b, rfl⟩
    obtain ⟨sg, ig⟩ := hg.2 hF hgd
    obtain ⟨sh, ih⟩ := hh.2 hF hhd
    have he : (fun x => (Value.add (g x) (h x)).getD 0) =
        fun x => (g x).getD 0 + (h x).getD 0 := by
      funext x
      obtain ⟨a, ha⟩ := hgd x
      obtain ⟨b, hb⟩ := hhd x
      rw [ha, hb]
      rfl
    rw [he]
    refine ⟨sg.add sh, fun hi => ?_⟩
    obtain ⟨i1, e1⟩ := ig hi
    obtain ⟨i2, e2⟩ := ih hi
    refine ⟨i1.add i2, ?_⟩
    rw [e1, e2, integral_add i1 i2]
    rfl

/-- The observation of a value plus such a summand is the sum of what they
add, for every definedness pattern and whether the value is integrable or
not. -/
theorem dominated_observation {F g : ℝ → Option ℝ} {s t : Option ℝ}
    (hF : partialIntegral volume F = s)
    (hm : (∀ x, Value.Defined (F x)) → AEStronglyMeasurable (fun x => (F x).getD 0) volume)
    (hg : Under F g t) :
    partialIntegral volume (fun x => Value.add (g x) (F x)) = Value.add t s := by
  by_cases hFd : ∀ x, Value.Defined (F x)
  · by_cases hgd : ∀ x, Value.Defined (g x)
    · obtain ⟨hsmall, hint⟩ := hg.2 hFd hgd
      have he : (fun x => (Value.add (g x) (F x)).getD 0) =
          fun x => (F x).getD 0 + (g x).getD 0 := by
        funext x
        obtain ⟨a, ha⟩ := hgd x
        obtain ⟨b, hb⟩ := hFd x
        rw [ha, hb]
        show a + b = b + a
        ring
      have hd : ∀ x, Value.Defined (Value.add (g x) (F x)) := fun x => by
        obtain ⟨a, ha⟩ := hgd x
        obtain ⟨b, hb⟩ := hFd x
        exact ⟨a + b, by rw [ha, hb]; rfl⟩
      by_cases hFi : Integrable (fun x => (F x).getD 0) volume
      · obtain ⟨hgi, ht⟩ := hint hFi
        rw [partialIntegral_valid volume _ hd (by rw [he]; exact hFi.add hgi), he,
          integral_add hFi hgi, ← hF, partialIntegral_valid volume F hFd hFi, ht]
        show some (_ + _) = some (_ + _)
        rw [add_comm]
      · have hs : s = none := by
          rw [← hF]
          exact if_neg fun hc => hFi hc.2
        have hn : partialIntegral volume (fun x => Value.add (g x) (F x)) = none := by
          apply if_neg
          rintro ⟨_, hi⟩
          rw [he] at hi
          exact hsmall.not_integrable (hm hFd) hFi hi
        rw [hn, hs]
        cases t <;> rfl
    · have hx : ∃ x, g x = none := by
        by_contra hc
        refine hgd fun x => ?_
        cases hgx : g x with
        | none => exact absurd ⟨x, hgx⟩ hc
        | some a => exact ⟨a, rfl⟩
      obtain ⟨x, hx⟩ := hx
      have hn : partialIntegral volume (fun x => Value.add (g x) (F x)) = none := by
        apply if_neg
        rintro ⟨hd, _⟩
        obtain ⟨r, hr⟩ := hd x
        have hr' : Value.add (g x) (F x) = some r := hr
        rw [hx] at hr'
        cases hr'
      rw [hn, hg.1 ⟨x, hx⟩]
      rfl
  · have hx : ∃ x, F x = none := by
      by_contra hc
      refine hFd fun x => ?_
      cases hFx : F x with
      | none => exact absurd ⟨x, hFx⟩ hc
      | some a => exact ⟨a, rfl⟩
    obtain ⟨x, hx⟩ := hx
    have hs : s = none := by
      rw [← hF]
      apply if_neg
      intro hd
      obtain ⟨r, hr⟩ := hd.1 x
      rw [hx] at hr
      cases hr
    have hn : partialIntegral volume (fun x => Value.add (g x) (F x)) = none := by
      apply if_neg
      rintro ⟨hd, _⟩
      obtain ⟨r, hr⟩ := hd x
      have hr' : Value.add (g x) (F x) = some r := hr
      rw [hx] at hr'
      cases hgx : g x <;> rw [hgx] at hr' <;> cases hr'
    rw [hn, hs]
    cases t <;> rfl

/-- What lets a polynomial in the logarithm over the power `M + 1` of the
axis outgrow a polynomial over the power `N` next to zero: the power is not
less and the coefficient that does not vanish at zero has the logarithm, or
the power is greater and that coefficient is not zero. -/
def logDominates (ps : List (List ℚ)) (M N : ℕ) : Bool :=
  (decide (N ≤ M + 1) && !polyZero (lpConst ps).tail) ||
    (decide (N ≤ M) && !polyZero (lpConst ps))

/-- Next to zero every multiple of such a quotient is below every multiple
of such a value. -/
theorem logRatio_dominates {ps : List (List ℚ)} {M N : ℕ} (p : List ℚ)
    (h : logDominates ps M N = true) {K ε : ℝ} (hK : 0 ≤ K) (hε : 0 < ε) :
    ∀ᶠ x in 𝓝[>] (0 : ℝ), K * |polyEval p x * (x⁻¹) ^ N| ≤
      ε * |logPolyEval ps x (Real.log x) * (x⁻¹) ^ (M + 1)| := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) 1)
    (polyEval_continuous p).continuousOn
  have hC0 : 0 ≤ C := le_trans (norm_nonneg _) (hC 0 ⟨le_refl 0, zero_le_one⟩)
  have hrest : Tendsto (fun t : ℝ => t * logPolyEval (lpTail ps) t (Real.log t)) (𝓝[>] 0)
      (𝓝 0) := by
    have hc := (continuousOn_mul_logPoly (lpTail ps) 0 0 left_mem_Ici).tendsto
    simp only [pow_zero, mul_one, zero_mul] at hc
    exact hc.mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)
  have hsmall : ∀ δ : ℝ, 0 < δ → ∀ᶠ t in 𝓝[>] (0 : ℝ),
      |t * logPolyEval (lpTail ps) t (Real.log t)| ≤ δ := fun δ hδ => by
    have := hrest.eventually (Metric.closedBall_mem_nhds (0 : ℝ) hδ)
    filter_upwards [this] with t ht
    rw [Real.dist_eq, sub_zero] at ht
    exact ht
  have hlog : Tendsto Real.log (𝓝[>] 0) atBot := Real.tendsto_log_nhdsGT_zero
  have hle : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ≤ 1 :=
    (eventually_le_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds
  have hsplit : ∀ t : ℝ, logPolyEval ps t (Real.log t) =
      polyEval (lpConst ps) (Real.log t) + t * logPolyEval (lpTail ps) t (Real.log t) :=
    fun t => logPolyEval_split ps t (Real.log t)
  simp only [logDominates, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    Bool.not_eq_true'] at h
  rcases h with ⟨hN, hlead⟩ | ⟨hN, hlead⟩
  · -- The coefficient is not constant in the logarithm: it is unbounded.
    cases hq : lpConst ps with
    | nil =>
      rw [hq] at hlead
      simp [polyZero] at hlead
    | cons c0 r =>
      rw [hq] at hlead
      have hr : polyZero r = false := by simpa using hlead
      obtain ⟨c, hc, hev⟩ := poly_abs_lower r hr
      have hmain := (abs_atTop_of_lower (c0 : ℝ) hc hev).comp hlog
      have hbig := hmain.eventually (eventually_ge_atTop (K * C / ε + 1))
      filter_upwards [hbig, hsmall 1 one_pos, hle, self_mem_nhdsWithin] with t h1 h2 h3 h4
      have ht0 : (0 : ℝ) < t := h4
      have h5 : K * C / ε ≤ |logPolyEval ps t (Real.log t)| := by
        rw [hsplit t, hq]
        have h6 := abs_add (polyEval (c0 :: r) (Real.log t) +
          t * logPolyEval (lpTail ps) t (Real.log t))
          (-(t * logPolyEval (lpTail ps) t (Real.log t)))
        rw [abs_neg, add_neg_cancel_right] at h6
        simp only [polyEval] at h6 ⊢
        simp only [Function.comp] at h1
        linarith
      have hinv : (1 : ℝ) ≤ t⁻¹ := (one_le_inv₀ ht0).2 h3
      have hpow : (t⁻¹) ^ N ≤ (t⁻¹) ^ (M + 1) := pow_le_pow_right₀ hinv hN
      have hp : |polyEval p t| ≤ C := by
        have := hC t ⟨ht0.le, h3⟩
        rwa [Real.norm_eq_abs] at this
      have hpn : (0 : ℝ) ≤ (t⁻¹) ^ N := pow_nonneg (inv_nonneg.2 ht0.le) _
      have hpm : (0 : ℝ) ≤ (t⁻¹) ^ (M + 1) := pow_nonneg (inv_nonneg.2 ht0.le) _
      rw [abs_mul, abs_mul, abs_of_nonneg hpn, abs_of_nonneg hpm]
      calc K * (|polyEval p t| * (t⁻¹) ^ N) ≤ K * (C * (t⁻¹) ^ (M + 1)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hp hpow hpn hC0) hK
        _ = ε * (K * C / ε * (t⁻¹) ^ (M + 1)) := by
            field_simp
            ring
        _ ≤ ε * (|logPolyEval ps t (Real.log t)| * (t⁻¹) ^ (M + 1)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h5 hpm) hε.le
  · -- The power is greater and the coefficient stays away from zero.
    have hP : polyZero (lpConst ps) = false := by simpa using hlead
    obtain ⟨c, hc, hev⟩ := poly_abs_lower (lpConst ps) hP
    have hev' := hlog.eventually hev
    have hKC : 0 ≤ K * C := mul_nonneg hK hC0
    have hδ : 0 < ε * c / (2 * (K * C + 1)) := by positivity
    have hsm : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ≤ ε * c / (2 * (K * C + 1)) :=
      (eventually_le_nhds hδ).filter_mono nhdsWithin_le_nhds
    filter_upwards [hev', hsmall (c / 2) (half_pos hc), hle, hsm, self_mem_nhdsWithin]
      with t h1 h2 h3 h4 h5
    have ht0 : (0 : ℝ) < t := h5
    have h6 : c / 2 ≤ |logPolyEval ps t (Real.log t)| := by
      rw [hsplit t]
      have h7 := abs_add (polyEval (lpConst ps) (Real.log t) +
        t * logPolyEval (lpTail ps) t (Real.log t))
        (-(t * logPolyEval (lpTail ps) t (Real.log t)))
      rw [abs_neg, add_neg_cancel_right] at h7
      linarith
    have hinv : (1 : ℝ) ≤ t⁻¹ := (one_le_inv₀ ht0).2 h3
    have hpow : (t⁻¹) ^ N ≤ t * (t⁻¹) ^ (M + 1) := by
      have h8 : (t⁻¹) ^ N ≤ (t⁻¹) ^ M := pow_le_pow_right₀ hinv hN
      have h9 : t * (t⁻¹) ^ (M + 1) = (t⁻¹) ^ M := by
        rw [pow_succ, ← mul_assoc, mul_comm t, mul_assoc, mul_inv_cancel₀ ht0.ne', mul_one]
      rw [h9]
      exact h8
    have hp : |polyEval p t| ≤ C := by
      have := hC t ⟨ht0.le, h3⟩
      rwa [Real.norm_eq_abs] at this
    have hpn : (0 : ℝ) ≤ (t⁻¹) ^ N := pow_nonneg (inv_nonneg.2 ht0.le) _
    have hpm : (0 : ℝ) ≤ (t⁻¹) ^ (M + 1) := pow_nonneg (inv_nonneg.2 ht0.le) _
    rw [abs_mul, abs_mul, abs_of_nonneg hpn, abs_of_nonneg hpm]
    have hKCt : K * C * t ≤ ε * (c / 2) := by
      have h10 : K * C * t ≤ (K * C + 1) * t := by nlinarith
      have h11 : (K * C + 1) * t ≤ (K * C + 1) * (ε * c / (2 * (K * C + 1))) :=
        mul_le_mul_of_nonneg_left h4 (by positivity)
      have h12 : (K * C + 1) * (ε * c / (2 * (K * C + 1))) = ε * (c / 2) := by
        field_simp
        ring
      linarith
    calc K * (|polyEval p t| * (t⁻¹) ^ N) ≤ K * (C * (t * (t⁻¹) ^ (M + 1))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hp hpow hpn hC0) hK
      _ = (K * C * t) * (t⁻¹) ^ (M + 1) := by ring
      _ ≤ (ε * (c / 2)) * (t⁻¹) ^ (M + 1) := mul_le_mul_of_nonneg_right hKCt hpm
      _ ≤ ε * (|logPolyEval ps t (Real.log t)| * (t⁻¹) ^ (M + 1)) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h6 hpm) hε.le

/-! Between two bounds. -/

private noncomputable instance betweenDecidable (sl su : Bool) (l u x : ℝ) :
    Decidable (Between sl su l u x) := by
  unfold Between
  infer_instance

private theorem guard_eval (swap sl su : Bool) (l u x : ℝ) :
    intervalGuard swap sl su (some l) (some u) x = some (decide (Between sl su l u x)) := by
  cases swap <;> cases sl <;> cases su <;>
    simp [intervalGuard, compare, Between, Value.and_some, Value.lt, Value.le, Bool.and_comm]

private theorem masked_eval (swap sl su : Bool) (l u : ℝ) (v : ℝ → Option ℝ) (x : ℝ) :
    Value.mask (intervalGuard swap sl su (some l) (some u) x) (v x) =
      if Between sl su l u x then v x else some 0 := by
  rw [guard_eval]
  by_cases h : Between sl su l u x <;> simp [h, Value.mask]

private theorem masked_bound_missing (swap sl su : Bool) {a b : Option ℝ} (v : ℝ → Option ℝ)
    (h : a = none ∨ b = none) :
    ∃ x, Value.mask (intervalGuard swap sl su a b x) (v x) = none := by
  rcases h with rfl | rfl
  · cases b with
    | none => exact ⟨0, by cases swap <;> cases sl <;> cases su <;> rfl⟩
    | some u =>
      refine ⟨u - 1, ?_⟩
      cases swap <;> cases sl <;> cases su <;>
        simp [intervalGuard, compare, Value.and, Value.lt, Value.le, Value.mask]
  · cases a with
    | none => exact ⟨0, by cases swap <;> cases sl <;> cases su <;> rfl⟩
    | some l =>
      refine ⟨l + 1, ?_⟩
      cases swap <;> cases sl <;> cases su <;>
        simp [intervalGuard, compare, Value.and, Value.lt, Value.le, Value.mask]

private theorem integrable_of_observation {f : ℝ → Option ℝ} {r : ℝ}
    (h : partialIntegral volume f = some r) : Integrable (fun x => (f x).getD 0) volume := by
  by_contra hn
  have h0 : partialIntegral volume f = none := if_neg fun hc => hn hc.2
  rw [h0] at h
  cases h

private theorem between_measurable (sl su : Bool) (l u : ℝ) :
    MeasurableSet {x : ℝ | Between sl su l u x} := by
  cases sl <;> cases su
  · exact (measurableSet_le measurable_const measurable_id).inter
      (measurableSet_le measurable_id measurable_const)
  · exact (measurableSet_le measurable_const measurable_id).inter
      (measurableSet_lt measurable_id measurable_const)
  · exact (measurableSet_lt measurable_const measurable_id).inter
      (measurableSet_le measurable_id measurable_const)
  · exact (measurableSet_lt measurable_const measurable_id).inter
      (measurableSet_lt measurable_id measurable_const)

theorem measurable_logPoly (ps : List (List ℚ)) :
    Measurable (fun x : ℝ => logPolyEval ps x (Real.log x)) := by
  induction ps with
  | nil => exact measurable_const
  | cons p ps ih =>
    exact (polyEval_continuous p).measurable.add (Real.measurable_log.mul ih)

/-- A value with a logarithm between two bounds, where it is defined
everywhere, is measurable. -/
theorem LogPower.masked_measurable (swap sl su : Bool) {a b : Option ℝ} {v : ℝ → Option ℝ}
    {ps : List (List ℚ)} {N : ℕ} (hv : LogPower v none ps N true)
    (hd : ∀ x, Value.Defined (Value.mask (intervalGuard swap sl su a b x) (v x))) :
    AEStronglyMeasurable
      (fun x => (Value.mask (intervalGuard swap sl su a b x) (v x)).getD 0) volume := by
  have missing : (a = none ∨ b = none) → False := fun h => by
    obtain ⟨x, hx⟩ := masked_bound_missing swap sl su v h
    obtain ⟨r, hr⟩ := hd x
    rw [hx] at hr
    cases hr
  cases a with
  | none => exact (missing (Or.inl rfl)).elim
  | some l =>
    cases b with
    | none => exact (missing (Or.inr rfl)).elim
    | some u =>
      have hpos : ∀ x, Between sl su l u x → 0 < x := fun x hx => by
        by_contra hn
        obtain ⟨r, hr⟩ := hd x
        rw [masked_eval, if_pos hx, hv.undefined rfl x (not_lt.1 hn)] at hr
        cases hr
      have he : (fun x => (Value.mask (intervalGuard swap sl su (some l) (some u) x)
          (v x)).getD 0) =
          fun x => if Between sl su l u x then logPolyEval ps x (Real.log x) * (x⁻¹) ^ N
            else 0 := by
        funext x
        rw [masked_eval]
        by_cases hx : Between sl su l u x
        · rw [if_pos hx, if_pos hx, hv.equation x (hpos x hx)]
          rfl
        · rw [if_neg hx, if_neg hx]
          rfl
      rw [he]
      exact (Measurable.ite (between_measurable sl su l u)
        ((measurable_logPoly ps).mul (measurable_inv.pow_const N))
        measurable_const).aestronglyMeasurable

/-- Between two bounds a quotient by a power of the axis, under a factor or
not, is such a summand next to a value with a logarithm over a power of the
axis that outgrows it next to zero. Above zero both are integrable; next to
zero the value is not, and the quotient is below every multiple of it up to
what it is away from zero. -/
theorem LogPower.under_fraction (swap sl su : Bool) {a b : Option ℝ} {vF vG : ℝ → Option ℝ}
    {ps Ss : List (List ℚ)} {M N : ℕ} {S : Option (Option ℝ)} {p : List ℚ} {t : Option ℝ}
    (hF : LogPower vF none ps (M + 1) true) (hc : logRatioCheck ps M Ss = true)
    (hG : Fraction vG S p N true) (hdom : logDominates ps M N = true)
    (ht : partialIntegral volume
      (fun x => Value.mask (intervalGuard swap sl su a b x) (vG x)) = t) :
    Under (fun x => Value.mask (intervalGuard swap sl su a b x) (vF x))
      (fun x => Value.mask (intervalGuard swap sl su a b x) (vG x)) t := by
  refine Under.of_observation ht fun hFd hGd => ?_
  have missing : (a = none ∨ b = none) → False := fun h => by
    obtain ⟨x, hx⟩ := masked_bound_missing swap sl su vF h
    obtain ⟨r, hr⟩ := hFd x
    rw [hx] at hr
    cases hr
  cases a with
  | none => exact (missing (Or.inl rfl)).elim
  | some l =>
  cases b with
  | none => exact (missing (Or.inr rfl)).elim
  | some u =>
  have hpos : ∀ x, Between sl su l u x → 0 < x := fun x hx => by
    by_contra hn
    obtain ⟨r, hr⟩ := hFd x
    rw [masked_eval, if_pos hx, hF.undefined rfl x (not_lt.1 hn)] at hr
    cases hr
  have hFv : ∀ x, Between sl su l u x →
      vF x = some (logPolyEval ps x (Real.log x) * (x⁻¹) ^ (M + 1)) := fun x hx => by
    rw [hF.equation x (hpos x hx)]
    rfl
  have hfF : Masked (fun x => Value.mask (intervalGuard swap sl su (some l) (some u) x) (vF x))
      (intervalGuard swap sl su (some l) (some u)) vF := ⟨fun _ => rfl⟩
  have hfG : Masked (fun x => Value.mask (intervalGuard swap sl su (some l) (some u) x) (vG x))
      (intervalGuard swap sl su (some l) (some u)) vG := ⟨fun _ => rfl⟩
  by_cases hne : ∃ x, Between sl su l u x
  swap
  · have hz : (fun x => (Value.mask (intervalGuard swap sl su (some l) (some u) x)
        (vG x)).getD 0) = fun _ => (0 : ℝ) := by
      funext x
      rw [masked_eval, if_neg fun hx => hne ⟨x, hx⟩]
      rfl
    rw [hz]
    exact ⟨Small.of_integrable _ (integrable_zero _ _ _), fun _ => integrable_zero _ _ _⟩
  obtain ⟨x₀, hx₀⟩ := hne
  -- The factor exists: the quotient is a real function away from zero.
  obtain ⟨k, hk⟩ : ∃ k : ℝ, ∀ x : ℝ, x ≠ 0 →
      vG x = some (k * (polyEval p x * (x⁻¹) ^ N)) := by
    have hx0 : x₀ ≠ 0 := (hpos x₀ hx₀).ne'
    obtain ⟨r, hr⟩ := hGd x₀
    rw [masked_eval, if_pos hx₀, hG.equation x₀ fun _ => hx0] at hr
    cases S with
    | none =>
      exact ⟨1, fun x hx => by rw [hG.equation x fun _ => hx]; simp [scaleBy]⟩
    | some c =>
      cases c with
      | none => simp [scaleBy, Value.mul] at hr
      | some c => exact ⟨c, fun x hx => by rw [hG.equation x fun _ => hx]; rfl⟩
  have hGv : ∀ x, Between sl su l u x → vG x = some (k * (polyEval p x * (x⁻¹) ^ N)) :=
    fun x hx => hk x (hpos x hx).ne'
  have hGc : ∀ l' : ℝ, 0 < l' →
      IntegrableOn (fun x : ℝ => k * (polyEval p x * (x⁻¹) ^ N)) (Ioo l' u) volume :=
    fun l' hl' => by
      have hcont : ContinuousOn (fun x : ℝ => k * (polyEval p x * (x⁻¹) ^ N)) (Icc l' u) :=
        fun x hx => by
          have hx0 : x ≠ 0 := (lt_of_lt_of_le hl' hx.1).ne'
          exact (continuousAt_const.mul ((polyEval_continuous p).continuousAt.mul
            ((continuousAt_inv₀ hx0).pow N))).continuousWithinAt
      exact hcont.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hl0 : 0 ≤ l := by
    by_contra hn
    have hl : l < 0 := not_le.1 hn
    have hx0 := hpos x₀ hx₀
    have hmid : Between sl su l u (l / 2) := by
      obtain ⟨h1, h2⟩ := hx₀
      constructor
      · split_ifs <;> linarith
      · split_ifs at h2 ⊢ <;> linarith
    linarith [hpos _ hmid]
  rcases hl0.lt_or_eq with hlpos | hlz
  · -- Above zero the quotient is integrable.
    have hgi := integrable_of_observation
      ((interval_observation_value swap sl su l u hfG hGv).1 (hGc l hlpos))
    exact ⟨Small.of_integrable _ hgi, fun _ => hgi⟩
  · -- Next to zero: the lower bound is zero and strict.
    subst hlz
    have hsl : sl = true := by
      by_contra hne
      have h0 : Between sl su 0 u 0 := by
        obtain ⟨h1, h2⟩ := hx₀
        have hx0 := hpos x₀ ⟨h1, h2⟩
        constructor
        · rw [if_neg hne]
        · split_ifs at h2 ⊢ <;> linarith
      exact lt_irrefl 0 (hpos 0 h0)
    subst hsl
    have hu0 : 0 < u := by
      obtain ⟨h1, h2⟩ := hx₀
      have hx0 := hpos x₀ ⟨h1, h2⟩
      split_ifs at h2 <;> linarith
    have hFn : ¬ Integrable (fun x =>
        (Value.mask (intervalGuard swap true su (some 0) (some u) x) (vF x)).getD 0) volume := by
      intro hi
      have hnone := (interval_observation_value swap true su 0 u hfF hFv).2
        (logRatio_not_integrableOn hc hu0)
      rw [partialIntegral_valid volume _ hFd hi] at hnone
      cases hnone
    refine ⟨?_, fun hi => absurd hi hFn⟩
    intro ε hε
    have hev := logRatio_dominates (ps := ps) (M := M) (N := N) p hdom (abs_nonneg k) hε
    obtain ⟨δ, hδ, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hev
    have hδ0 : (0 : ℝ) < δ := hδ
    have hfG' : Masked (fun x =>
        Value.mask (intervalGuard swap false su (some δ) (some u) x) (vG x))
        (intervalGuard swap false su (some δ) (some u)) vG := ⟨fun _ => rfl⟩
    have hGv' : ∀ x, Between false su δ u x →
        vG x = some (k * (polyEval p x * (x⁻¹) ^ N)) := fun x hx => by
      have h1 : δ ≤ x := by simpa using hx.1
      exact hk x (lt_of_lt_of_le hδ0 h1).ne'
    have hrest := integrable_of_observation
      ((interval_observation_value swap false su δ u hfG' hGv').1 (hGc δ hδ0))
    refine ⟨fun x => |(Value.mask (intervalGuard swap false su (some δ) (some u) x)
      (vG x)).getD 0|, hrest.abs, fun x => ?_⟩
    show |(Value.mask (intervalGuard swap true su (some 0) (some u) x) (vG x)).getD 0| ≤
      ε * |(Value.mask (intervalGuard swap true su (some 0) (some u) x) (vF x)).getD 0| +
        |(Value.mask (intervalGuard swap false su (some δ) (some u) x) (vG x)).getD 0|
    rw [masked_eval, masked_eval, masked_eval]
    by_cases hx : Between true su 0 u x
    · rw [if_pos hx, if_pos hx, hGv x hx, hFv x hx]
      have hx0 : 0 < x := hpos x hx
      by_cases hxδ : x < δ
      · have hb : |k| * |polyEval p x * (x⁻¹) ^ N| ≤
            ε * |logPolyEval ps x (Real.log x) * (x⁻¹) ^ (M + 1)| := hsub ⟨hx0, hxδ⟩
        simp only [Option.getD_some]
        refine le_add_of_le_of_nonneg ?_ (abs_nonneg _)
        rw [abs_mul]
        exact hb
      · have hx' : Between false su δ u x := ⟨by simpa using not_lt.1 hxδ, hx.2⟩
        rw [if_pos hx']
        simp only [Option.getD_some]
        have := mul_nonneg hε.le (abs_nonneg (logPolyEval ps x (Real.log x) * (x⁻¹) ^ (M + 1)))
        linarith
    · rw [if_neg hx, if_neg hx]
      simp only [Option.getD_some, abs_zero, mul_zero, zero_add]
      positivity

/-- The same with the summands as the weights that they are: each a mask of
its value by the guard of the two bounds. -/
theorem LogPower.under_masked (swap sl su : Bool) {a b : Option ℝ} {F g vF vG : ℝ → Option ℝ}
    {ps Ss : List (List ℚ)} {M N : ℕ} {S : Option (Option ℝ)} {p : List ℚ} {t : Option ℝ}
    (hfF : Masked F (intervalGuard swap sl su a b) vF)
    (hfG : Masked g (intervalGuard swap sl su a b) vG)
    (hF : LogPower vF none ps (M + 1) true) (hc : logRatioCheck ps M Ss = true)
    (hG : Fraction vG S p N true) (hdom : logDominates ps M N = true)
    (ht : partialIntegral volume
      (fun x => Value.mask (intervalGuard swap sl su a b x) (vG x)) = t) :
    Under F g t := by
  have hFe : F = fun x => Value.mask (intervalGuard swap sl su a b x) (vF x) :=
    funext hfF.equation
  have hge : g = fun x => Value.mask (intervalGuard swap sl su a b x) (vG x) :=
    funext hfG.equation
  rw [hFe, hge]
  exact LogPower.under_fraction swap sl su hF hc hG hdom ht

end QSym.Distribution.StepSource

namespace QSym.Distribution.DensityProgram
open MeasureTheory

/-- The mass of a weight that is a value with a logarithm over a power of the
axis between two bounds plus summands of that kind: what they add plus the
observation of the value, for every definedness pattern and whether the
value is integrable or not. -/
theorem presentation_mass_dominated (swap sl su : Bool) {a b : Option ℝ}
    {w v g F vF : ℝ → Option ℝ} {ps : List (List ℚ)} {N : ℕ} {s t : Option ℝ}
    (hfF : StepSource.Masked F (StepSource.intervalGuard swap sl su a b) vF)
    (hv : StepSource.LogPower vF none ps N true)
    (hobs : partialIntegral volume
      (fun x => Value.mask (StepSource.intervalGuard swap sl su a b x) (vF x)) = s)
    (hg : StepSource.Under F g t) (ha : StepSource.Apart v g F) (hw : ∀ x, w x = v x) :
    massValue (DensityProgram.weight w .lebesgue).presentation = Value.add t s := by
  rw [mass_bridge, DensityProgram.mass, Model.densityMassValue_eq]
  have he : (DensityProgram.weight w .lebesgue).density = fun x => Value.add (g x) (F x) := by
    funext x
    simp only [DensityProgram.density, Value.mul_one_left, hw x, ha.equation x]
  have hFe : F = fun x => Value.mask (StepSource.intervalGuard swap sl su a b x) (vF x) :=
    funext hfF.equation
  rw [he]
  refine StepSource.dominated_observation (by rw [hFe]; exact hobs) (fun hd => ?_) hg
  rw [hFe] at hd ⊢
  exact StepSource.LogPower.masked_measurable swap sl su hv hd

end QSym.Distribution.DensityProgram
