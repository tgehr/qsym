import QSym.DistributionLog

/-!
A polynomial in the logarithm of the axis whose coefficients are polynomials
in the axis, over a power of the axis, between two bounds: products and
powers of the values of `DistributionLog` and of `DistributionRatio`.

The logarithm is defined on the positive axis only, so the value is observed
where the guard of the bounds is on the positive axis. Where no negative
power of the axis is left the value is integrable next to zero, and its
antiderivative `x·Σ T_k(x)·log(x)^k` continues there with zero: the lower
bound may be zero where it is strict. Where one is left the antiderivative
is `Σ S_k(x)·log(x)^k / x^M`, unbounded next to zero, and the value is not
integrable there: the lower bound is positive. A factor that does not
mention the axis stands in front of the first; of the second where the
lower bound is not strict or known to be positive, since under a factor of
zero the value would be integrable next to zero.
-/

namespace QSym.Distribution.StepSource
open MeasureTheory Set Filter Topology

/-! Polynomials in the logarithm with polynomial coefficients, as lists of
coefficient lists, lowest power of the logarithm first. -/

/-- `Σ_k P_k(x)·L^k`, in Horner form in `L`. -/
def logPolyEval : List (List ℚ) → ℝ → ℝ → ℝ
  | [], _, _ => 0
  | p :: ps, x, L => polyEval p x + L * logPolyEval ps x L

/-- Sums, products and natural powers. -/
def lpAdd : List (List ℚ) → List (List ℚ) → List (List ℚ)
  | [], qs => qs
  | p :: ps, [] => p :: ps
  | p :: ps, q :: qs => polyAdd p q :: lpAdd ps qs

/-- Every coefficient times a polynomial in the axis. -/
def lpScale (r : List ℚ) : List (List ℚ) → List (List ℚ)
  | [] => []
  | p :: ps => polyMul r p :: lpScale r ps

def lpMul : List (List ℚ) → List (List ℚ) → List (List ℚ)
  | [], _ => []
  | p :: ps, qs => lpAdd (lpScale p qs) ([] :: lpMul ps qs)

def lpPow (ps : List (List ℚ)) : ℕ → List (List ℚ)
  | 0 => [[1]]
  | n + 1 => lpMul ps (lpPow ps n)

def lpZero : List (List ℚ) → Bool
  | [] => true
  | p :: ps => polyZero p && lpZero ps

/-- The derivative in the axis, and the derivative in the logarithm. -/
def lpDeriv : List (List ℚ) → List (List ℚ)
  | [] => []
  | p :: ps => polyDerivative p :: lpDeriv ps

def lpDerivLog : List (List ℚ) → List (List ℚ)
  | [] => []
  | _ :: ps => lpAdd ps ([] :: lpDerivLog ps)

/-- The values of the coefficients at zero, a polynomial in the logarithm,
and what is left of each coefficient over the axis. -/
def lpConst : List (List ℚ) → List ℚ
  | [] => []
  | s :: ss => s.headD 0 :: lpConst ss

def lpTail : List (List ℚ) → List (List ℚ)
  | [] => []
  | s :: ss => s.tail :: lpTail ss

theorem logPolyEval_add (ps qs : List (List ℚ)) (x L : ℝ) :
    logPolyEval (lpAdd ps qs) x L = logPolyEval ps x L + logPolyEval qs x L := by
  induction ps generalizing qs with
  | nil => simp [lpAdd, logPolyEval]
  | cons p ps ih =>
    cases qs with
    | nil => simp [lpAdd, logPolyEval]
    | cons q qs =>
      simp only [lpAdd, logPolyEval, ih, polyEval_add]
      ring

theorem logPolyEval_scale (r : List ℚ) (ps : List (List ℚ)) (x L : ℝ) :
    logPolyEval (lpScale r ps) x L = polyEval r x * logPolyEval ps x L := by
  induction ps with
  | nil => simp [lpScale, logPolyEval]
  | cons p ps ih =>
    simp only [lpScale, logPolyEval, ih, polyEval_mul]
    ring

theorem logPolyEval_mul (ps qs : List (List ℚ)) (x L : ℝ) :
    logPolyEval (lpMul ps qs) x L = logPolyEval ps x L * logPolyEval qs x L := by
  induction ps with
  | nil => simp [lpMul, logPolyEval]
  | cons p ps ih =>
    simp only [lpMul, logPolyEval, logPolyEval_add, logPolyEval_scale, ih, polyEval]
    ring

theorem logPolyEval_pow (ps : List (List ℚ)) (n : ℕ) (x L : ℝ) :
    logPolyEval (lpPow ps n) x L = logPolyEval ps x L ^ n := by
  induction n with
  | zero => simp [lpPow, logPolyEval, polyEval]
  | succ n ih =>
    simp only [lpPow, logPolyEval_mul, ih]
    ring

theorem logPolyEval_zero {ps : List (List ℚ)} (h : lpZero ps = true) (x L : ℝ) :
    logPolyEval ps x L = 0 := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [lpZero, Bool.and_eq_true] at h
    simp [logPolyEval, polyEval_zero h.1, ih h.2]

theorem logPolyEval_split (ss : List (List ℚ)) (x L : ℝ) :
    logPolyEval ss x L = polyEval (lpConst ss) L + x * logPolyEval (lpTail ss) x L := by
  induction ss with
  | nil => simp [logPolyEval, lpConst, lpTail, polyEval]
  | cons s ss ih =>
    have hs : polyEval s x = ((s.headD 0 : ℚ) : ℝ) + x * polyEval s.tail x := by
      cases s <;> simp [polyEval]
    simp only [logPolyEval, lpConst, lpTail, polyEval, ih, hs]
    ring

/-! The value. -/

/-- Such a polynomial over a power of the axis, under an optional factor that
does not depend on the axis; the equation is for the positive axis. With
`log` the value is undefined off the positive axis. -/
structure LogPower (v : ℝ → Option ℝ) (S : Option (Option ℝ)) (ps : List (List ℚ)) (N : ℕ)
    (log : Bool) : Prop where
  equation : ∀ x : ℝ, 0 < x →
    v x = scaleBy S (some (logPolyEval ps x (Real.log x) * (x⁻¹) ^ N))
  undefined : log = true → ∀ x : ℝ, x ≤ 0 → v x = none

theorem LogPower.polynomial {f : ℝ → Option ℝ} {q : List ℚ}
    (hf : PolynomialOn (fun _ => True) f q) : LogPower f none [q] 0 false :=
  ⟨fun x _ => by
    rw [hf.equation x trivial]
    simp [scaleBy, logPolyEval], fun h => by cases h⟩

theorem LogPower.ratio {f : ℝ → Option ℝ} {p : List ℚ} {N : ℕ} (hf : RatioOn f p N) :
    LogPower f none [p] N false :=
  ⟨fun x hx => by
    rw [hf.equation x hx.ne']
    simp [scaleBy, logPolyEval], fun h => by cases h⟩

theorem LogPower.log {f : ℝ → Option ℝ} {p q : List ℚ} (hf : LogOn f p q) :
    LogPower f none [q, p] 0 true :=
  ⟨fun x hx => by
    rw [hf.equation x hx]
    simp only [scaleBy, logPolyEval, pow_zero, mul_one, mul_zero, add_zero, Option.some.injEq]
    ring, fun _ => hf.undefined⟩

/-- A factor that does not depend on the axis. -/
theorem LogPower.scale (c : Option ℝ) : LogPower (fun _ => c) (some c) [[1]] 0 false :=
  ⟨fun x _ => by cases c <;> simp [scaleBy, Value.mul, logPolyEval, polyEval],
    fun h => by cases h⟩

/-- Products: the factors multiply in their order, and so do the values. -/
theorem LogPower.mul {f g : ℝ → Option ℝ} {S T : Option (Option ℝ)} {ps qs : List (List ℚ)}
    {n m : ℕ} {b b' : Bool} (hf : LogPower f S ps n b) (hg : LogPower g T qs m b') :
    LogPower (fun x => Value.mul (f x) (g x)) (joinScale S T) (lpMul ps qs) (n + m)
      (b || b') :=
  ⟨fun x hx => by
    show Value.mul (f x) (g x) = _
    rw [hf.equation x hx, hg.equation x hx, logPolyEval_mul, pow_add]
    rcases S with _ | _ | s <;> rcases T with _ | _ | t <;>
      simp [scaleBy, joinScale, Value.mul] <;> ring, fun h x hx => by
    show Value.mul (f x) (g x) = none
    cases b with
    | true =>
      rw [hf.undefined rfl x hx]
      rfl
    | false =>
      rw [hg.undefined (by simpa using h) x hx]
      cases f x <;> rfl⟩

/-- Sums, over the product of the two powers. -/
theorem LogPower.add {f g : ℝ → Option ℝ} {ps qs : List (List ℚ)} {n m : ℕ} {b b' : Bool}
    (hf : LogPower f none ps n b) (hg : LogPower g none qs m b') :
    LogPower (fun x => Value.add (f x) (g x)) none
      (lpAdd (lpScale (polyMonomial 1 m) ps) (lpScale (polyMonomial 1 n) qs)) (n + m)
      (b || b') :=
  ⟨fun x hx => by
    show Value.add (f x) (g x) = _
    rw [hf.equation x hx, hg.equation x hx, logPolyEval_add, logPolyEval_scale,
      logPolyEval_scale, polyEval_monomial, polyEval_monomial, pow_add]
    simp only [scaleBy, Value.add, Option.some.injEq]
    have hn : x ^ n * (x⁻¹) ^ n = 1 := by rw [← mul_pow, mul_inv_cancel₀ hx.ne', one_pow]
    have hm : x ^ m * (x⁻¹) ^ m = 1 := by rw [← mul_pow, mul_inv_cancel₀ hx.ne', one_pow]
    push_cast
    linear_combination (-(logPolyEval ps x (Real.log x) * (x⁻¹) ^ n)) * hm -
      (logPolyEval qs x (Real.log x) * (x⁻¹) ^ m) * hn, fun h x hx => by
    show Value.add (f x) (g x) = none
    cases b with
    | true =>
      rw [hf.undefined rfl x hx]
      rfl
    | false =>
      rw [hg.undefined (by simpa using h) x hx]
      cases f x <;> rfl⟩

/-- A power with a natural exponent. -/
theorem LogPower.pow {f : ℝ → Option ℝ} {ps : List (List ℚ)} {n : ℕ} {b : Bool} (k : ℕ)
    (hf : LogPower f none ps n b) :
    LogPower (fun x => (f x).map (fun y : ℝ => y ^ k)) none (lpPow ps k) (n * k) b :=
  ⟨fun x hx => by
    show (f x).map _ = _
    rw [hf.equation x hx, logPolyEval_pow]
    simp only [scaleBy, Option.map_some', Option.some.injEq]
    rw [mul_pow, ← pow_mul], fun h x hx => by
    show (f x).map _ = none
    rw [hf.undefined h x hx]
    rfl⟩

/-- Under the guard of its domain it is the same. -/
theorem LogPower.guard {v : ℝ → Option ℝ} {S : Option (Option ℝ)} {ps : List (List ℚ)} {N : ℕ}
    {g : ℝ → Option Bool} (hv : LogPower v S ps N true)
    (hg : ∀ x : ℝ, 0 < x → g x = some true) :
    LogPower (fun x => Binding.guardValue (g x) (v x)) S ps N true :=
  ⟨fun x hx => by
    show Binding.guardValue (g x) (v x) = _
    rw [hg x hx, hv.equation x hx]
    rfl, fun _ x hx => by
    show Binding.guardValue (g x) (v x) = none
    rw [hv.undefined rfl x hx]
    simp [Binding.guardValue]⟩

/-- The same value over another power of the axis: `x^M·ps = x^N·qs`. -/
theorem LogPower.congr {v : ℝ → Option ℝ} {S : Option (Option ℝ)} {ps : List (List ℚ)} {N : ℕ}
    {b : Bool} (qs : List (List ℚ)) (M : ℕ) (hv : LogPower v S ps N b)
    (h : lpZero (lpAdd (lpScale (polyMonomial 1 M) ps) (lpScale (polyMonomial (-1) N) qs)) =
      true) : LogPower v S qs M b :=
  ⟨fun x hx => by
    rw [hv.equation x hx]
    have h0 := logPolyEval_zero h x (Real.log x)
    rw [logPolyEval_add, logPolyEval_scale, logPolyEval_scale, polyEval_monomial,
      polyEval_monomial] at h0
    push_cast at h0
    have hN : x ^ N * (x⁻¹) ^ N = 1 := by rw [← mul_pow, mul_inv_cancel₀ hx.ne', one_pow]
    have hM : x ^ M * (x⁻¹) ^ M = 1 := by rw [← mul_pow, mul_inv_cancel₀ hx.ne', one_pow]
    have he : logPolyEval ps x (Real.log x) * (x⁻¹) ^ N =
        logPolyEval qs x (Real.log x) * (x⁻¹) ^ M := by
      linear_combination ((x⁻¹) ^ N * (x⁻¹) ^ M) * h0 -
        (logPolyEval ps x (Real.log x) * (x⁻¹) ^ N) * hM +
        (logPolyEval qs x (Real.log x) * (x⁻¹) ^ M) * hN
    rw [he], hv.undefined⟩

/-- Without a factor and over no power the value is the polynomial. -/
theorem LogPower.plain {v : ℝ → Option ℝ} {qs : List (List ℚ)} {b : Bool}
    (hv : LogPower v none qs 0 b) (x : ℝ) (hx : 0 < x) :
    v x = some (logPolyEval qs x (Real.log x)) := by
  rw [hv.equation x hx]
  simp [scaleBy]

/-- Under a factor the value is the factor times such a value, strictly. -/
theorem LogPower.split {v : ℝ → Option ℝ} {c : Option ℝ} {ps : List (List ℚ)} {N : ℕ}
    (hv : LogPower v (some c) ps N true) :
    ∃ w : ℝ → Option ℝ, LogPower w none ps N true ∧ ∀ x, v x = Value.mul c (w x) := by
  classical
  refine ⟨fun x => if 0 < x then some (logPolyEval ps x (Real.log x) * (x⁻¹) ^ N) else none,
    ⟨fun x hx => by simp [hx, scaleBy], fun _ x hx => by simp [not_lt.2 hx]⟩, fun x => ?_⟩
  by_cases hx : 0 < x
  · rw [hv.equation x hx]
    simp [scaleBy, hx]
  · rw [hv.undefined rfl x (not_lt.1 hx)]
    cases c <;> simp [Value.mul, hx]

/-! The derivative. -/

theorem logPolyEval_hasDerivAt (ps : List (List ℚ)) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun t : ℝ => logPolyEval ps t (Real.log t))
      (logPolyEval (lpDeriv ps) x (Real.log x) +
        x⁻¹ * logPolyEval (lpDerivLog ps) x (Real.log x)) x := by
  induction ps with
  | nil =>
    simp only [logPolyEval, lpDeriv, lpDerivLog, mul_zero, add_zero]
    exact hasDerivAt_const x (0 : ℝ)
  | cons p ps ih =>
    have h := (polyEval_hasDerivAt p x).add ((Real.hasDerivAt_log hx).mul ih)
    have he : (fun t : ℝ => logPolyEval (p :: ps) t (Real.log t)) =
        fun t => polyEval p t + Real.log t * logPolyEval ps t (Real.log t) := rfl
    rw [he]
    refine h.congr_deriv ?_
    simp only [lpDeriv, lpDerivLog, logPolyEval, logPolyEval_add, polyEval]
    ring

/-! Where no negative power of the axis is left. -/

/-- `x·Σ T_k(x)·L^k` is an antiderivative of `Σ Q_k(x)·L^k`:
`(x·T_k)' + (k+1)·T_{k+1} = Q_k` for every `k`. -/
def logPowCheck (qs Ts : List (List ℚ)) : Bool :=
  lpZero (lpAdd (lpAdd (lpAdd Ts (lpScale [0, 1] (lpDeriv Ts))) (lpDerivLog Ts))
    (lpScale [-1] qs))

theorem logPow_hasDerivAt {qs Ts : List (List ℚ)} (h : logPowCheck qs Ts = true) {x : ℝ}
    (hx : x ≠ 0) :
    HasDerivAt (fun t : ℝ => t * logPolyEval Ts t (Real.log t))
      (logPolyEval qs x (Real.log x)) x := by
  have h0 := logPolyEval_zero h x (Real.log x)
  simp only [logPolyEval_add, logPolyEval_scale, polyEval] at h0
  push_cast at h0
  have hF := (hasDerivAt_id x).mul (logPolyEval_hasDerivAt Ts hx)
  refine hF.congr_deriv ?_
  have hx1 : x * x⁻¹ = 1 := mul_inv_cancel₀ hx
  simp only [id]
  linear_combination h0 + (logPolyEval (lpDerivLog Ts) x (Real.log x)) * hx1

/-- Next to zero the axis times a power of its logarithm vanishes. -/
theorem tendsto_mul_log_pow (k : ℕ) :
    Tendsto (fun t : ℝ => t * Real.log t ^ k) (𝓝[>] 0) (𝓝 0) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp only [pow_zero, mul_one]
    exact tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  · have hr : (0 : ℝ) < 1 / (k : ℝ) := by positivity
    have h := (tendsto_log_mul_rpow_nhdsGT_zero hr).pow k
    rw [zero_pow hk.ne'] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : (0 : ℝ) < t := ht
    have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
    rw [mul_pow, ← Real.rpow_natCast (t ^ (1 / (k : ℝ))) k, ← Real.rpow_mul ht0.le,
      one_div, inv_mul_cancel₀ hk0, Real.rpow_one]
    ring

theorem continuousOn_mul_log_pow (k : ℕ) :
    ContinuousOn (fun t : ℝ => t * Real.log t ^ k) (Ici 0) := by
  intro t ht
  rcases eq_or_lt_of_le (show (0 : ℝ) ≤ t from ht) with h0 | hpos
  · subst h0
    rw [← continuousWithinAt_Ioi_iff_Ici]
    show Tendsto _ (𝓝[>] 0) (𝓝 (0 * Real.log 0 ^ k))
    rw [zero_mul]
    exact tendsto_mul_log_pow k
  · exact (continuousAt_id.mul ((Real.continuousAt_log hpos.ne').pow k)).continuousWithinAt

theorem continuousOn_mul_logPoly (ts : List (List ℚ)) (j : ℕ) :
    ContinuousOn (fun t : ℝ => t * Real.log t ^ j * logPolyEval ts t (Real.log t)) (Ici 0) := by
  induction ts generalizing j with
  | nil =>
    simp only [logPolyEval, mul_zero]
    exact continuousOn_const
  | cons p ts ih =>
    have h1 : ContinuousOn (fun t : ℝ => t * Real.log t ^ j * polyEval p t) (Ici 0) :=
      (continuousOn_mul_log_pow j).mul (polyEval_continuous p).continuousOn
    have he : (fun t : ℝ => t * Real.log t ^ j * logPolyEval (p :: ts) t (Real.log t)) =
        fun t => t * Real.log t ^ j * polyEval p t +
          t * Real.log t ^ (j + 1) * logPolyEval ts t (Real.log t) := by
      funext t
      simp only [logPolyEval]
      ring
    rw [he]
    exact h1.add (ih (j + 1))

/-- An antiderivative of a power of minus the logarithm. -/
noncomputable def negLogPrimitive : ℕ → ℝ → ℝ
  | 0, t => t
  | k + 1, t => t * (-Real.log t) ^ (k + 1) + ((k : ℝ) + 1) * negLogPrimitive k t

theorem negLogPrimitive_hasDerivAt (k : ℕ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (negLogPrimitive k) ((-Real.log x) ^ k) x := by
  induction k with
  | zero =>
    have he : negLogPrimitive 0 = fun t => t := rfl
    rw [he, pow_zero]
    exact hasDerivAt_id x
  | succ k ih =>
    have h := ((hasDerivAt_id x).mul (((Real.hasDerivAt_log hx).neg).pow (k + 1))).add
      (ih.const_mul ((k : ℝ) + 1))
    have he : negLogPrimitive (k + 1) =
        fun t => id t * (-Real.log t) ^ (k + 1) + ((k : ℝ) + 1) * negLogPrimitive k t := rfl
    rw [he]
    refine h.congr_deriv ?_
    have hx1 : x * x⁻¹ = 1 := mul_inv_cancel₀ hx
    simp only [id, Nat.add_sub_cancel]
    push_cast
    linear_combination (-((k : ℝ) + 1) * (-Real.log x) ^ k) * hx1

theorem negLogPrimitive_continuousOn (k : ℕ) : ContinuousOn (negLogPrimitive k) (Ici 0) := by
  induction k with
  | zero => exact continuousOn_id
  | succ k ih =>
    have h1 : ContinuousOn (fun t : ℝ => t * (-Real.log t) ^ (k + 1)) (Ici 0) := by
      have h := (continuousOn_mul_log_pow (k + 1)).const_smul ((-1 : ℝ) ^ (k + 1))
      refine h.congr fun t _ => ?_
      simp only [smul_eq_mul]
      rw [neg_pow]
      ring
    exact h1.add (continuousOn_const.mul ih)

/-- A power of the logarithm is integrable between bounds on the positive
axis, also next to zero. -/
theorem intervalIntegrable_log_pow (k : ℕ) {l u : ℝ} (hl : 0 ≤ l) (hlu : l ≤ u) :
    IntervalIntegrable (fun x : ℝ => Real.log x ^ k) volume l u := by
  have h01 : IntervalIntegrable (fun x : ℝ => Real.log x ^ k) volume 0 1 := by
    have h : IntervalIntegrable (fun x : ℝ => (-Real.log x) ^ k) volume 0 1 := by
      refine intervalIntegral.intervalIntegrable_deriv_of_nonneg (g := negLogPrimitive k)
        ?_ ?_ ?_
      · rw [uIcc_of_le zero_le_one]
        exact (negLogPrimitive_continuousOn k).mono Icc_subset_Ici_self
      · intro x hx
        rw [min_eq_left zero_le_one, max_eq_right zero_le_one] at hx
        exact negLogPrimitive_hasDerivAt k hx.1.ne'
      · intro x hx
        rw [min_eq_left zero_le_one, max_eq_right zero_le_one] at hx
        exact pow_nonneg (neg_nonneg.2 (Real.log_nonpos hx.1.le hx.2.le)) k
    have h' := h.const_mul ((-1 : ℝ) ^ k)
    refine h'.congr ?_
    filter_upwards with x
    rw [← mul_pow]
    simp
  have h1 : ∀ w : ℝ, 0 < w → IntervalIntegrable (fun x : ℝ => Real.log x ^ k) volume 1 w := by
    intro w hw
    refine ContinuousOn.intervalIntegrable fun x hx => ?_
    have hx0 : 0 < x := lt_of_lt_of_le (lt_min one_pos hw) hx.1
    exact ((Real.continuousAt_log hx0.ne').pow k).continuousWithinAt
  rcases eq_or_lt_of_le (le_trans hl hlu) with hu0 | hu0
  · have hl0 : l = 0 := le_antisymm (by rw [hu0]; exact hlu) hl
    rw [hl0, ← hu0]
  · have h0u := h01.trans (h1 u hu0)
    exact h0u.mono_set (by
      rw [uIcc_of_le hlu, uIcc_of_le hu0.le]
      exact Icc_subset_Icc_left hl)

theorem logPoly_intervalIntegrable (qs : List (List ℚ)) (j : ℕ) {l u : ℝ} (hl : 0 ≤ l)
    (hlu : l ≤ u) :
    IntervalIntegrable (fun x : ℝ => Real.log x ^ j * logPolyEval qs x (Real.log x))
      volume l u := by
  induction qs generalizing j with
  | nil =>
    simp only [logPolyEval, mul_zero]
    exact intervalIntegrable_const
  | cons p qs ih =>
    have h1 : IntervalIntegrable (fun x : ℝ => Real.log x ^ j * polyEval p x) volume l u :=
      (intervalIntegrable_log_pow j hl hlu).mul_continuousOn (polyEval_continuous p).continuousOn
    have he : (fun x : ℝ => Real.log x ^ j * logPolyEval (p :: qs) x (Real.log x)) =
        fun x => Real.log x ^ j * polyEval p x +
          Real.log x ^ (j + 1) * logPolyEval qs x (Real.log x) := by
      funext x
      simp only [logPolyEval]
      ring
    rw [he]
    exact h1.add (ih (j + 1))

theorem logPow_integral {qs Ts : List (List ℚ)} (h : logPowCheck qs Ts = true) {l u : ℝ}
    (hl : 0 ≤ l) (hlu : l ≤ u) :
    ∫ x in l..u, logPolyEval qs x (Real.log x) =
      u * logPolyEval Ts u (Real.log u) - l * logPolyEval Ts l (Real.log l) := by
  have hc : ContinuousOn (fun t : ℝ => t * logPolyEval Ts t (Real.log t)) (Icc l u) := by
    have h0 := continuousOn_mul_logPoly Ts 0
    simp only [pow_zero, mul_one] at h0
    exact h0.mono fun x hx => le_trans hl hx.1
  have hi := logPoly_intervalIntegrable qs 0 hl hlu
  simp only [pow_zero, one_mul] at hi
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hlu hc
    (fun x hx => logPow_hasDerivAt h (lt_of_le_of_lt hl hx.1).ne') hi

/-! The antiderivative at a bound. -/

/-- The rows of the antiderivative at a bound: each coefficient as the sum of
its monomials. -/
inductive LogRows (o : Option ℝ) : List (List ℚ) → List (Option ℝ) → Prop
  | nil : LogRows o [] []
  | cons {T : List ℚ} {Ts : List (List ℚ)} {ms : List (Option ℝ)} {r : Option ℝ}
      {rs : List (Option ℝ)} (h : RowTerms none o T 0 [] ms) (hs : Sums ms r)
      (rest : LogRows o Ts rs) : LogRows o (T :: Ts) (r :: rs)

/-- `r₀ + L·(r₁ + L·(…))`. -/
noncomputable def logRowSum (L : Option ℝ) : List (Option ℝ) → Option ℝ
  | [] => some 0
  | [r] => r
  | r :: r' :: rs => Value.add r (Value.mul L (logRowSum L (r' :: rs)))

private theorem row_value {c p : Option ℝ} {Q : List ℚ} {qs : List (Option ℝ)}
    (hq : RowTerms none c Q 0 [] qs) (hp : Sums qs p) (t : ℝ) (hc : c = some t) :
    p = some (polyEval Q t) := by
  rw [hp.value, hq.value t hc (by simp)]
  simp [factorReal, listSum, Value.add]

theorem LogRows.value {o : Option ℝ} {Ts : List (List ℚ)} {rs : List (Option ℝ)}
    (h : LogRows o Ts rs) (t : ℝ) (ho : o = some t) :
    rs = Ts.map fun T => some (polyEval T t) := by
  induction h with
  | nil => rfl
  | cons hrow hs _ ih => rw [List.map_cons, ← ih, row_value hrow hs t ho]

theorem logRowSum_eval (t ℓ : ℝ) : ∀ Ts : List (List ℚ),
    logRowSum (some ℓ) (Ts.map fun T => some (polyEval T t)) = some (logPolyEval Ts t ℓ)
  | [] => by simp [logRowSum, logPolyEval]
  | [T] => by simp [logRowSum, logPolyEval]
  | T :: T' :: Ts => by
    have ih := logRowSum_eval t ℓ (T' :: Ts)
    simp only [List.map_cons] at ih ⊢
    rw [logRowSum, ih]
    simp [logPolyEval, Value.add, Value.mul]

/-- The antiderivative `o·Σ T_k(o)·log(o)^k` at a bound. At a lower bound
that is strict it is under the mask that the bound is not zero: there the
logarithm is undefined, and the antiderivative continues with zero. -/
noncomputable def logPowPrimitive (masked : Bool) (rs : List (Option ℝ)) (o : Option ℝ) :
    Option ℝ :=
  match masked with
  | false => Value.mul o (logRowSum (Functions.logR.apply o) rs)
  | true => Value.mask (Value.nonzero o) (Value.mul o (logRowSum (Functions.logR.apply o) rs))

private theorem logPowPrimitive_positive {Ts : List (List ℚ)} {rs : List (Option ℝ)}
    {o : Option ℝ} (h : LogRows o Ts rs) (masked : Bool) {t : ℝ} (ho : o = some t)
    (ht : 0 < t) :
    logPowPrimitive masked rs o = some (t * logPolyEval Ts t (Real.log t)) := by
  rw [h.value t ho]
  subst ho
  have hL : Functions.logR.apply (some t) = some (Real.log t) := by
    simp [Function1.apply, Functions.logR, ht]
  cases masked <;>
    simp [logPowPrimitive, hL, logRowSum_eval, Value.mul, Value.mask, Value.nonzero, ht.ne']

private theorem logPowPrimitive_zero {rs : List (Option ℝ)} {o : Option ℝ}
    (ho : o = some (0 : ℝ)) :
    logPowPrimitive true rs o = some (0 : ℝ) := by
  subst ho
  simp [logPowPrimitive, Value.mask, Value.nonzero]

private theorem compare_value (s : Bool) (l u : ℝ) :
    compare s (some l) (some u) = some (decide (if s = true then l < u else l ≤ u)) := by
  cases s <;> simp [compare, Value.lt, Value.le]

/-- A point of the guard that is not positive, where the lower bound is not
positive and, where it is strict, negative. -/
private theorem guard_point {sl su : Bool} {l u : ℝ}
    (hT : if (sl || su) = true then l < u else l ≤ u) (hl0 : l ≤ 0)
    (hstrict : sl = true → l < 0) :
    ∃ x : ℝ, ((if sl = true then l < x else l ≤ x) ∧
      (if su = true then x < u else x ≤ u)) ∧ x ≤ 0 := by
  have hlu : l ≤ u := by
    split_ifs at hT
    · exact hT.le
    · exact hT
  by_cases hu : 0 < u
  · refine ⟨l / 2, ⟨?_, ?_⟩, by linarith⟩
    · split_ifs with h
      · have := hstrict h
        linarith
      · linarith
    · split_ifs <;> linarith
  · have hu0 : u ≤ 0 := not_lt.1 hu
    rcases lt_or_eq_of_le hlu with hlt | heq
    · refine ⟨(l + u) / 2, ⟨?_, ?_⟩, by linarith⟩
      · split_ifs <;> linarith
      · split_ifs <;> linarith
    · subst heq
      have hns : sl = false ∧ su = false := by
        cases sl <;> cases su <;> simp_all
      obtain ⟨rfl, rfl⟩ := hns
      exact ⟨l, ⟨le_refl l, le_refl l⟩, hl0⟩

/-- Between two bounds: under the mask of their comparison, the difference
of the antiderivative under the guard that the lower bound is positive, or
zero where it is strict. Otherwise a point of the guard is not positive, and
there the logarithm is undefined. -/
theorem logpow_between (swap sl su : Bool) {a b : Option ℝ} {v : ℝ → Option ℝ}
    {qs : List (List ℚ)} (Ts : List (List ℚ)) (hv : LogPower v none qs 0 true)
    (hc : logPowCheck qs Ts = true) {z m : Option ℝ} {rb ra : List (Option ℝ)}
    (hz : z = some (Numeric.denote (s := .real) (0 : ℚ)))
    (hm : m = some (Numeric.denote (s := .real) (-1 : ℚ)))
    (hb : LogRows b Ts rb) (ha : LogRows a Ts ra) :
    partialIntegral volume (fun x => Value.mask (intervalGuard swap sl su a b x) (v x)) =
      Value.mask (compare (sl || su) a b) (Binding.guardValue (compare (!sl) z a)
        (Value.add (logPowPrimitive false rb b) (Value.mul m (logPowPrimitive sl ra a)))) := by
  have hZ : z = some (0 : ℝ) := by rw [hz]; simp [Numeric.denote]
  have hMinus : m = some (-1 : ℝ) := by rw [hm]; simp [Numeric.denote]
  subst hZ hMinus
  have missing : ∀ (f : ℝ → Option ℝ) (y : ℝ), f y = none → partialIntegral volume f = none := by
    intro f y hy
    apply if_neg
    intro hd
    obtain ⟨r, hr⟩ := hd.1 y
    rw [hy] at hr
    cases hr
  cases a with
  | none =>
    have hn : compare (sl || su) none b = none := by cases sl <;> cases su <;> rfl
    rw [hn]
    cases b with
    | none => exact missing _ 0 (by cases swap <;> cases sl <;> cases su <;> rfl)
    | some u =>
      refine missing _ (u - 1) ?_
      cases swap <;> cases sl <;> cases su <;>
        simp [intervalGuard, compare, Value.and, Value.lt, Value.le, Value.mask]
  | some l =>
    cases b with
    | none =>
      have hn : compare (sl || su) (some l) none = none := by cases sl <;> cases su <;> rfl
      rw [hn]
      refine missing _ (l + 1) ?_
      cases swap <;> cases sl <;> cases su <;>
        simp [intervalGuard, compare, Value.and, Value.lt, Value.le, Value.mask]
    | some u =>
      have hf : Masked (fun x => Value.mask (intervalGuard swap sl su (some l) (some u) x) (v x))
          (intervalGuard swap sl su (some l) (some u)) v := ⟨fun _ => rfl⟩
      rw [compare_value, compare_value]
      by_cases hT : (if (sl || su) = true then l < u else l ≤ u)
      · have hlu : l ≤ u := by
          split_ifs at hT
          · exact hT.le
          · exact hT
        rw [decide_eq_true hT]
        show _ = Binding.guardValue _ _
        by_cases hG : (if (!sl) = true then (0 : ℝ) < l else 0 ≤ l)
        · have hl0 : 0 ≤ l := by
            split_ifs at hG
            · exact hG.le
            · exact hG
          have hpos : ∀ x : ℝ, ((if sl = true then l < x else l ≤ x) ∧
              (if su = true then x < u else x ≤ u)) → 0 < x := fun x hx => by
            obtain ⟨h1, _⟩ := hx
            cases sl
            · have h1' : l ≤ x := h1
              have hG' : 0 < l := hG
              linarith
            · have h1' : l < x := h1
              linarith
          have hu0 : 0 < u := by
            cases sl
            · have hG' : 0 < l := hG
              linarith
            · have hT' : l < u := hT
              linarith
          have hg : ∀ x : ℝ, ((if sl = true then l < x else l ≤ x) ∧
              (if su = true then x < u else x ≤ u)) →
              v x = some (logPolyEval qs x (Real.log x)) := fun x hx =>
            hv.plain x (hpos x hx)
          have hi0 := logPoly_intervalIntegrable qs 0 hl0 hlu
          simp only [pow_zero, one_mul] at hi0
          have hint : IntegrableOn (fun x : ℝ => logPolyEval qs x (Real.log x)) (Ioo l u)
              volume := (intervalIntegrable_iff_integrableOn_Ioo_of_le hlu).1 hi0
          rw [(interval_observation_value swap sl su l u hf hg).1 hint,
            ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hlu,
            logPow_integral hc hl0 hlu, decide_eq_true hG,
            logPowPrimitive_positive hb false rfl hu0]
          rcases lt_or_eq_of_le hl0 with hlpos | hlzero
          · rw [logPowPrimitive_positive ha sl rfl hlpos]
            simp only [Binding.guardValue, Value.add, Value.mul]
            simp
            ring
          · subst hlzero
            have hsl : sl = true := by
              cases sl
              · exact absurd hG (lt_irrefl _)
              · rfl
            subst hsl
            rw [logPowPrimitive_zero rfl]
            simp only [Binding.guardValue, Value.add, Value.mul]
            simp
        · rw [decide_eq_false hG]
          show _ = none
          have hl0 : l ≤ 0 := by
            cases sl
            · exact not_lt.1 hG
            · exact (not_le.1 hG).le
          have hstrict : sl = true → l < 0 := fun h => by
            subst h
            exact not_le.1 hG
          obtain ⟨x, hx, hx0⟩ := guard_point hT hl0 hstrict
          exact interval_observation_missing swap sl su l u hf hx (hv.undefined rfl x hx0)
      · rw [interval_observation_empty swap sl su l u hf hT, decide_eq_false hT]
        rfl

/-- A factor that is zero leaves zero: the bounds as they are, with nothing
in between. -/
private theorem logPowPrimitive_nil (masked : Bool) (t : ℝ) :
    logPowPrimitive masked [] (some t) = some (0 : ℝ) := by
  cases masked
  · simp [logPowPrimitive, logRowSum, Value.mul]
  · by_cases ht : t = 0
    · simp [logPowPrimitive, logRowSum, Value.mul, Value.mask, Value.nonzero, ht]
    · simp [logPowPrimitive, logRowSum, Value.mul, Value.mask, Value.nonzero, ht]

/-- Between two bounds under a factor `c`: the factor times the difference
of the antiderivative, under the same mask and guard. Where the guard of the
bounds is on the positive axis the value is integrable whatever the factor
is. -/
theorem logpow_between_scaled (swap sl su : Bool) {a b c : Option ℝ} {v : ℝ → Option ℝ}
    {qs : List (List ℚ)} (Ts : List (List ℚ)) (hv : LogPower v (some c) qs 0 true)
    (hc : logPowCheck qs Ts = true) {z m : Option ℝ} {rb ra : List (Option ℝ)}
    (hz : z = some (Numeric.denote (s := .real) (0 : ℚ)))
    (hm : m = some (Numeric.denote (s := .real) (-1 : ℚ)))
    (hb : LogRows b Ts rb) (ha : LogRows a Ts ra) :
    partialIntegral volume (fun x => Value.mask (intervalGuard swap sl su a b x) (v x)) =
      Value.mask (compare (sl || su) a b) (Binding.guardValue (compare (!sl) z a)
        (Value.mul c (Value.add (logPowPrimitive false rb b)
          (Value.mul m (logPowPrimitive sl ra a))))) := by
  obtain ⟨w, hw, hvw⟩ := hv.split
  have hI := logpow_between swap sl su Ts hw hc hz hm hb ha
  have hZ : z = some (0 : ℝ) := by rw [hz]; simp [Numeric.denote]
  have hMinus : m = some (-1 : ℝ) := by rw [hm]; simp [Numeric.denote]
  have hfun : (fun x => Value.mask (intervalGuard swap sl su a b x) (v x)) =
      fun x => Value.mask (intervalGuard swap sl su a b x) (Value.mul c (w x)) :=
    funext fun x => by rw [hvw x]
  rw [hfun, scaled_observation]
  cases c with
  | none =>
    show partialIntegral volume
      (fun x => Value.mask (intervalGuard swap sl su a b x) (none : Option ℝ)) = _
    rw [between_undefined]
    have hn : ∀ (G : Option Bool) (X : Option ℝ),
        Binding.guardValue G (Value.mul (none : Option ℝ) X) = none := fun G X => by
      simp [Value.mul, Binding.guardValue]
    rw [hn]
  | some γ =>
    by_cases hγ : γ = 0
    · subst hγ
      show (if (0 : ℝ) = 0 then _ else _) = _
      rw [if_pos rfl]
      -- Under a factor of zero the value is zero on the positive axis.
      have hw0 : LogPower (fun x => (w x).map fun _ => (0 : ℝ)) none [] 0 true :=
        ⟨fun x hx => by
          show (w x).map _ = _
          rw [hw.plain x hx]
          simp [scaleBy, logPolyEval], fun _ x hx => by
          show (w x).map _ = none
          rw [hw.undefined rfl x hx]
          rfl⟩
      rw [logpow_between swap sl su [] hw0 (by rfl) hz hm LogRows.nil LogRows.nil]
      subst hZ hMinus
      by_cases h : a = none ∨ b = none
      · rw [compare_undefined _ h]
        rfl
      obtain ⟨l, rfl⟩ := Option.ne_none_iff_exists'.1 fun ha => h (Or.inl ha)
      obtain ⟨u, rfl⟩ := Option.ne_none_iff_exists'.1 fun hb => h (Or.inr hb)
      rw [compare_value, compare_value]
      by_cases hT : (if (sl || su) = true then l < u else l ≤ u)
      swap
      · rw [decide_eq_false hT]
        rfl
      by_cases hG : (if (!sl) = true then (0 : ℝ) < l else 0 ≤ l)
      swap
      · rw [decide_eq_false hG]
        rfl
      have hu0 : 0 < u := by
        cases sl
        · have hG' : 0 < l := hG
          have hlu : l ≤ u := by
            split_ifs at hT
            · exact hT.le
            · exact hT
          linarith
        · have hG' : 0 ≤ l := hG
          have hT' : l < u := hT
          linarith
      have hl0 : 0 < l ∨ (l = 0 ∧ sl = true) := by
        cases sl
        · exact Or.inl hG
        · have hG' : 0 ≤ l := hG
          rcases lt_or_eq_of_le hG' with h1 | h1
          · exact Or.inl h1
          · exact Or.inr ⟨h1.symm, rfl⟩
      rw [logPowPrimitive_nil, logPowPrimitive_nil, logPowPrimitive_positive hb false rfl hu0]
      rcases hl0 with hl0 | ⟨rfl, rfl⟩
      · rw [logPowPrimitive_positive ha sl rfl hl0]
        simp [Value.add, Value.mul]
      · rw [logPowPrimitive_zero rfl]
        simp [Value.add, Value.mul]
    · show (if γ = 0 then _ else _) = _
      rw [if_neg hγ, hI, mul_mask_guard]

/-! Where a negative power of the axis is left. -/

/-- `Σ S_k(x)·L^k / x^M` is an antiderivative of `Σ P_k(x)·L^k / x^(M+1)`:
`x·S_k' - M·S_k + (k+1)·S_{k+1} = P_k` for every `k`. -/
def logRatioIdentity (ps : List (List ℚ)) (M : ℕ) (Ss : List (List ℚ)) : Bool :=
  lpZero (lpAdd (lpAdd (lpAdd (lpScale [0, 1] (lpDeriv Ss)) (lpDerivLog Ss))
    (lpScale [-(M : ℚ)] Ss)) (lpScale [-1] ps))

/-- What makes the antiderivative unbounded next to zero: a coefficient of a
power of the logarithm that does not vanish at zero, of any power where the
antiderivative is over a power of the axis. -/
def logRatioLead (M : ℕ) (Ss : List (List ℚ)) : List ℚ :=
  match M with
  | 0 => (lpConst Ss).tail
  | _ + 1 => lpConst Ss

/-- The checks of an antiderivative: it is one, and it is unbounded next to
zero. -/
def logRatioCheck (ps : List (List ℚ)) (M : ℕ) (Ss : List (List ℚ)) : Bool :=
  logRatioIdentity ps M Ss && !polyZero (logRatioLead M Ss)

theorem logRatio_hasDerivAt {ps Ss : List (List ℚ)} {M : ℕ}
    (h : logRatioIdentity ps M Ss = true) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun t : ℝ => logPolyEval Ss t (Real.log t) * (t⁻¹) ^ M)
      (logPolyEval ps x (Real.log x) * (x⁻¹) ^ (M + 1)) x := by
  have h0 := logPolyEval_zero h x (Real.log x)
  simp only [logPolyEval_add, logPolyEval_scale, polyEval] at h0
  push_cast at h0
  have hF := (logPolyEval_hasDerivAt Ss hx).mul ((hasDerivAt_inv hx).pow M)
  refine hF.congr_deriv ?_
  have hx1 : x * x⁻¹ = 1 := mul_inv_cancel₀ hx
  have hsq : (x ^ 2)⁻¹ = x⁻¹ ^ 2 := (inv_pow x 2).symm
  rw [hsq]
  rcases M with _ | M
  · simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero, pow_zero, mul_one] at h0 ⊢
    linear_combination (x⁻¹) * h0 - (logPolyEval (lpDeriv Ss) x (Real.log x)) * hx1
  · simp only [Nat.add_sub_cancel]
    push_cast at h0 ⊢
    linear_combination ((x⁻¹) ^ (M + 2)) * h0 -
      (logPolyEval (lpDeriv Ss) x (Real.log x) * (x⁻¹) ^ (M + 1)) * hx1

theorem logRatio_continuousOn (ps : List (List ℚ)) (N : ℕ) {l u : ℝ} (hl : 0 < l) :
    ContinuousOn (fun x : ℝ => logPolyEval ps x (Real.log x) * (x⁻¹) ^ N) (Icc l u) :=
  fun x hx => by
    have hx0 : x ≠ 0 := (lt_of_lt_of_le hl hx.1).ne'
    exact ((logPolyEval_hasDerivAt ps hx0).continuousAt.mul
      ((continuousAt_inv₀ hx0).pow N)).continuousWithinAt

theorem logRatio_integral {ps Ss : List (List ℚ)} {M : ℕ}
    (h : logRatioIdentity ps M Ss = true) {l u : ℝ} (hl : 0 < l) (hlu : l ≤ u) :
    ∫ x in l..u, logPolyEval ps x (Real.log x) * (x⁻¹) ^ (M + 1) =
      logPolyEval Ss u (Real.log u) * (u⁻¹) ^ M - logPolyEval Ss l (Real.log l) * (l⁻¹) ^ M :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x hx => by
      rw [uIcc_of_le hlu] at hx
      exact logRatio_hasDerivAt h (lt_of_lt_of_le hl hx.1).ne')
    ((logRatio_continuousOn ps (M + 1) hl).intervalIntegrable_of_Icc hlu)

/-! Next to zero the antiderivative is unbounded, so the value is not
integrable there. -/

/-- Towards minus infinity a polynomial that is not zero stays away from
zero, and one that is not constant is unbounded. -/
private theorem abs_atTop_of_lower (c0 : ℝ) {f : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hev : ∀ᶠ L in (atBot : Filter ℝ), c ≤ |f L|) :
    Tendsto (fun L : ℝ => |c0 + L * f L|) atBot atTop := by
  have h1 : Tendsto (fun L : ℝ => |L| * c + -|c0|) atBot atTop :=
    tendsto_atTop_add_const_right _ _ (tendsto_abs_atBot_atTop.atTop_mul_const hc)
  refine tendsto_atTop_mono' _ ?_ h1
  filter_upwards [hev] with L hL
  have h2 : |L * f L| ≤ |c0 + L * f L| + |c0| := by
    have h3 := abs_add (c0 + L * f L) (-c0)
    rw [abs_neg] at h3
    have h4 : c0 + L * f L + -c0 = L * f L := by ring
    rw [h4] at h3
    exact h3
  have h5 : |L| * c ≤ |L * f L| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hL (abs_nonneg L)
  linarith

private theorem poly_abs_lower : ∀ q : List ℚ, polyZero q = false →
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ L in (atBot : Filter ℝ), c ≤ |polyEval q L|
  | [], h => by simp [polyZero] at h
  | c0 :: r, h => by
    by_cases hr : polyZero r = true
    · have hc0 : c0 ≠ 0 := by
        intro h0
        simp [polyZero, h0, hr] at h
      refine ⟨|(c0 : ℝ)|, abs_pos.2 (by exact_mod_cast hc0), Eventually.of_forall fun L => ?_⟩
      simp [polyEval, polyEval_zero hr]
    · obtain ⟨c, hc, hev⟩ := poly_abs_lower r (by simpa using hr)
      exact ⟨1, one_pos, (abs_atTop_of_lower (c0 : ℝ) hc hev).eventually (eventually_ge_atTop 1)⟩

theorem logRatio_tendsto {Ss : List (List ℚ)} {M : ℕ}
    (h : polyZero (logRatioLead M Ss) = false) :
    Tendsto (fun t : ℝ => ‖logPolyEval Ss t (Real.log t) * (t⁻¹) ^ M‖) (𝓝[>] 0) atTop := by
  -- What is left over the axis vanishes next to zero.
  have hrest : Tendsto (fun t : ℝ => t * logPolyEval (lpTail Ss) t (Real.log t)) (𝓝[>] 0)
      (𝓝 0) := by
    have hc := (continuousOn_mul_logPoly (lpTail Ss) 0 0 left_mem_Ici).tendsto
    simp only [pow_zero, mul_one, zero_mul] at hc
    exact hc.mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)
  have hlog : Tendsto Real.log (𝓝[>] 0) atBot := Real.tendsto_log_nhdsGT_zero
  have hsmall : ∀ ε : ℝ, 0 < ε → ∀ᶠ t in 𝓝[>] (0 : ℝ),
      |t * logPolyEval (lpTail Ss) t (Real.log t)| ≤ ε := fun ε hε => by
    have := hrest.eventually (Metric.closedBall_mem_nhds (0 : ℝ) hε)
    filter_upwards [this] with t ht
    rw [Real.dist_eq, sub_zero] at ht
    exact ht
  have hsplit : ∀ t : ℝ, logPolyEval Ss t (Real.log t) =
      polyEval (lpConst Ss) (Real.log t) + t * logPolyEval (lpTail Ss) t (Real.log t) :=
    fun t => logPolyEval_split Ss t (Real.log t)
  rcases M with _ | M
  · -- The antiderivative is a polynomial in the logarithm that is not constant.
    cases hq : lpConst Ss with
    | nil => simp [logRatioLead, hq, polyZero] at h
    | cons c0 r =>
      have hr : polyZero r = false := by simpa [logRatioLead, hq] using h
      obtain ⟨c, hc, hev⟩ := poly_abs_lower r hr
      have hmain := (abs_atTop_of_lower (c0 : ℝ) hc hev).comp hlog
      have h1 : Tendsto (fun t : ℝ => |(c0 : ℝ) + Real.log t * polyEval r (Real.log t)| + -1)
          (𝓝[>] 0) atTop := tendsto_atTop_add_const_right _ _ hmain
      refine tendsto_atTop_mono' _ ?_ h1
      filter_upwards [hsmall 1 one_pos] with t ht
      rw [pow_zero, mul_one, Real.norm_eq_abs, hsplit t, hq]
      have h3 := abs_add (polyEval (c0 :: r) (Real.log t) +
        t * logPolyEval (lpTail Ss) t (Real.log t))
        (-(t * logPolyEval (lpTail Ss) t (Real.log t)))
      rw [abs_neg, add_neg_cancel_right] at h3
      simp only [polyEval] at h3 ⊢
      linarith
  · -- Over a power of the axis a polynomial in the logarithm that is not zero.
    obtain ⟨c, hc, hev⟩ := poly_abs_lower (lpConst Ss) (by simpa [logRatioLead] using h)
    have hev' := hlog.eventually hev
    have h1 : Tendsto (fun t : ℝ => c / 2 * t⁻¹) (𝓝[>] 0) atTop :=
      tendsto_inv_nhdsGT_zero.const_mul_atTop (half_pos hc)
    refine tendsto_atTop_mono' _ ?_ h1
    have hle : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ≤ 1 :=
      (eventually_le_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds
    filter_upwards [hev', hsmall (c / 2) (half_pos hc), hle, self_mem_nhdsWithin]
      with t h2 h3 h4 h5
    have ht0 : (0 : ℝ) < t := h5
    have h6 : c / 2 ≤ |logPolyEval Ss t (Real.log t)| := by
      rw [hsplit t]
      have h7 := abs_add (polyEval (lpConst Ss) (Real.log t) +
        t * logPolyEval (lpTail Ss) t (Real.log t))
        (-(t * logPolyEval (lpTail Ss) t (Real.log t)))
      rw [abs_neg, add_neg_cancel_right] at h7
      linarith
    have h8 : t⁻¹ ≤ (t⁻¹) ^ (M + 1) :=
      le_self_pow₀ ((one_le_inv₀ ht0).2 h4) (Nat.succ_ne_zero M)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg (inv_nonneg.2 ht0.le) _)]
    exact mul_le_mul h6 h8 (inv_nonneg.2 ht0.le) (abs_nonneg _)

theorem logRatio_not_integrableOn {ps Ss : List (List ℚ)} {M : ℕ}
    (hc : logRatioCheck ps M Ss = true) {u : ℝ} (hu : 0 < u) :
    ¬ IntegrableOn (fun x : ℝ => logPolyEval ps x (Real.log x) * (x⁻¹) ^ (M + 1)) (Ioo 0 u)
      volume := by
  simp only [logRatioCheck, Bool.and_eq_true, Bool.not_eq_true'] at hc
  obtain ⟨hid, hlead⟩ := hc
  intro hi
  have h := (intervalIntegrable_iff_integrableOn_Ioo_of_le hu.le).2 hi
  have hmem : ∀ x : ℝ, x ∈ uIcc (0 : ℝ) u \ {0} → 0 < x := fun x hx => by
    rw [uIcc_of_le hu.le] at hx
    exact lt_of_le_of_ne hx.1.1 (Ne.symm hx.2)
  have hpos : ∀ᶠ x in 𝓝[uIcc (0 : ℝ) u \ {0}] (0 : ℝ), 0 < x :=
    eventually_mem_nhdsWithin.mono hmem
  have hle : 𝓝[uIcc (0 : ℝ) u \ {0}] (0 : ℝ) ≤ 𝓝[>] 0 := nhdsWithin_mono _ hmem
  refine not_intervalIntegrable_of_tendsto_norm_atTop_of_deriv_isBigO_within_diff_singleton
    (f := fun t : ℝ => logPolyEval Ss t (Real.log t) * (t⁻¹) ^ M) hu.ne left_mem_uIcc ?_ ?_ ?_ h
  · exact hpos.mono fun x hx => (logRatio_hasDerivAt hid hx.ne').differentiableAt
  · exact (logRatio_tendsto hlead).mono_left hle
  · refine (Asymptotics.isBigO_refl _ _).congr' ?_ EventuallyEq.rfl
    exact hpos.mono fun x hx => (logRatio_hasDerivAt hid hx.ne').deriv.symm

/-- The antiderivative `Σ S_k(o)·log(o)^k / o^M` at a bound. -/
noncomputable def logRatioPrimitive (M : ℕ) (rs : List (Option ℝ)) (o : Option ℝ) :
    Option ℝ :=
  match M with
  | 0 => logRowSum (Functions.logR.apply o) rs
  | M + 1 => Value.mul (logRowSum (Functions.logR.apply o) rs)
      (Value.inv (curvaturePower o (M + 1)))

private theorem logRatioPrimitive_positive {Ss : List (List ℚ)} {rs : List (Option ℝ)}
    {o : Option ℝ} (h : LogRows o Ss rs) (M : ℕ) {t : ℝ} (ho : o = some t) (ht : 0 < t) :
    logRatioPrimitive M rs o = some (logPolyEval Ss t (Real.log t) * (t⁻¹) ^ M) := by
  rw [h.value t ho]
  subst ho
  have hL : Functions.logR.apply (some t) = some (Real.log t) := by
    simp [Function1.apply, Functions.logR, ht]
  cases M with
  | zero => simp [logRatioPrimitive, hL, logRowSum_eval]
  | succ M =>
    simp [logRatioPrimitive, hL, logRowSum_eval, curvaturePower_some, Value.mul, Value.inv,
      pow_ne_zero (M + 1) ht.ne', inv_pow]

/-- Between two bounds: under the mask of their comparison, the difference
of the antiderivative under the guard that the lower bound is positive.
Otherwise a point of the guard is not positive, and there the logarithm is
undefined; or the guard is next to zero, and there the value is not
integrable. -/
theorem logratio_between (swap sl su : Bool) {a b : Option ℝ} {v : ℝ → Option ℝ}
    {ps : List (List ℚ)} (M : ℕ) (Ss : List (List ℚ)) (hv : LogPower v none ps (M + 1) true)
    (hc : logRatioCheck ps M Ss = true) {z m : Option ℝ} {rb ra : List (Option ℝ)}
    (hz : z = some (Numeric.denote (s := .real) (0 : ℚ)))
    (hm : m = some (Numeric.denote (s := .real) (-1 : ℚ)))
    (hb : LogRows b Ss rb) (ha : LogRows a Ss ra) :
    partialIntegral volume (fun x => Value.mask (intervalGuard swap sl su a b x) (v x)) =
      Value.mask (compare (sl || su) a b) (Binding.guardValue (Value.lt z a)
        (Value.add (logRatioPrimitive M rb b) (Value.mul m (logRatioPrimitive M ra a)))) := by
  have hZ : z = some (0 : ℝ) := by rw [hz]; simp [Numeric.denote]
  have hMinus : m = some (-1 : ℝ) := by rw [hm]; simp [Numeric.denote]
  subst hZ hMinus
  have hid : logRatioIdentity ps M Ss = true := by
    simp only [logRatioCheck, Bool.and_eq_true] at hc
    exact hc.1
  have missing : ∀ (f : ℝ → Option ℝ) (y : ℝ), f y = none → partialIntegral volume f = none := by
    intro f y hy
    apply if_neg
    intro hd
    obtain ⟨r, hr⟩ := hd.1 y
    rw [hy] at hr
    cases hr
  cases a with
  | none =>
    have hn : compare (sl || su) none b = none := by cases sl <;> cases su <;> rfl
    rw [hn]
    cases b with
    | none => exact missing _ 0 (by cases swap <;> cases sl <;> cases su <;> rfl)
    | some u =>
      refine missing _ (u - 1) ?_
      cases swap <;> cases sl <;> cases su <;>
        simp [intervalGuard, compare, Value.and, Value.lt, Value.le, Value.mask]
  | some l =>
    cases b with
    | none =>
      have hn : compare (sl || su) (some l) none = none := by cases sl <;> cases su <;> rfl
      rw [hn]
      refine missing _ (l + 1) ?_
      cases swap <;> cases sl <;> cases su <;>
        simp [intervalGuard, compare, Value.and, Value.lt, Value.le, Value.mask]
    | some u =>
      have hf : Masked (fun x => Value.mask (intervalGuard swap sl su (some l) (some u) x) (v x))
          (intervalGuard swap sl su (some l) (some u)) v := ⟨fun _ => rfl⟩
      have hlt : Value.lt (some (0 : ℝ)) (some l) = some (decide ((0 : ℝ) < l)) := by
        simp [Value.lt]
      rw [compare_value, hlt]
      by_cases hT : (if (sl || su) = true then l < u else l ≤ u)
      · have hlu : l ≤ u := by
          split_ifs at hT
          · exact hT.le
          · exact hT
        rw [decide_eq_true hT]
        show _ = Binding.guardValue _ _
        by_cases hG : (0 : ℝ) < l
        · have hpos : ∀ x : ℝ, ((if sl = true then l < x else l ≤ x) ∧
              (if su = true then x < u else x ≤ u)) → 0 < x := fun x hx => by
            obtain ⟨h1, _⟩ := hx
            split_ifs at h1 <;> linarith
          have hg : ∀ x : ℝ, ((if sl = true then l < x else l ≤ x) ∧
              (if su = true then x < u else x ≤ u)) →
              v x = some (logPolyEval ps x (Real.log x) * (x⁻¹) ^ (M + 1)) := fun x hx => by
            rw [hv.equation x (hpos x hx)]
            rfl
          have hint : IntegrableOn
              (fun x : ℝ => logPolyEval ps x (Real.log x) * (x⁻¹) ^ (M + 1)) (Ioo l u) volume :=
            (intervalIntegrable_iff_integrableOn_Ioo_of_le hlu).1
              ((logRatio_continuousOn ps (M + 1) hG).intervalIntegrable_of_Icc hlu)
          rw [(interval_observation_value swap sl su l u hf hg).1 hint,
            ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hlu,
            logRatio_integral hid hG hlu, decide_eq_true hG,
            logRatioPrimitive_positive hb M rfl (lt_of_lt_of_le hG hlu),
            logRatioPrimitive_positive ha M rfl hG]
          simp only [Binding.guardValue, Value.add, Value.mul]
          simp
          ring
        · rw [decide_eq_false hG]
          show _ = none
          have hl0 : l ≤ 0 := not_lt.1 hG
          by_cases hs : sl = true → l < 0
          · obtain ⟨x, hx, hx0⟩ := guard_point hT hl0 hs
            exact interval_observation_missing swap sl su l u hf hx (hv.undefined rfl x hx0)
          · -- The guard is the positive axis below the upper bound.
            have hsl : sl = true := by
              by_contra hne
              exact hs fun h => absurd h hne
            have hl : l = 0 := by
              by_contra hne
              exact hs fun _ => lt_of_le_of_ne hl0 hne
            subst hsl
            subst hl
            have hu0 : (0 : ℝ) < u := hT
            have hg : ∀ x : ℝ, ((if true = true then (0 : ℝ) < x else 0 ≤ x) ∧
                (if su = true then x < u else x ≤ u)) →
                v x = some (logPolyEval ps x (Real.log x) * (x⁻¹) ^ (M + 1)) := fun x hx => by
              rw [hv.equation x hx.1]
              rfl
            exact (interval_observation_value swap true su 0 u hf hg).2
              (logRatio_not_integrableOn hc hu0)
      · rw [interval_observation_empty swap sl su l u hf hT, decide_eq_false hT]
        rfl

/-- Between two bounds under a factor `c`, where the lower bound is not
strict or is known to be positive: the factor times the difference of the
antiderivative, under the same mask and guard. Under a factor of zero the
value is zero on the positive axis and undefined elsewhere, and a point of
the guard is not positive wherever the lower bound is not. -/
theorem logratio_between_scaled (swap sl su : Bool) {a b c : Option ℝ} {v : ℝ → Option ℝ}
    {ps : List (List ℚ)} (M : ℕ) (Ss : List (List ℚ))
    (hv : LogPower v (some c) ps (M + 1) true) (hc : logRatioCheck ps M Ss = true)
    {z m : Option ℝ} {rb ra : List (Option ℝ)}
    (hz : z = some (Numeric.denote (s := .real) (0 : ℚ)))
    (hm : m = some (Numeric.denote (s := .real) (-1 : ℚ)))
    (hb : LogRows b Ss rb) (ha : LogRows a Ss ra)
    (hside : sl = false ∨ Value.lt z a = some true) :
    partialIntegral volume (fun x => Value.mask (intervalGuard swap sl su a b x) (v x)) =
      Value.mask (compare (sl || su) a b) (Binding.guardValue (Value.lt z a)
        (Value.mul c (Value.add (logRatioPrimitive M rb b)
          (Value.mul m (logRatioPrimitive M ra a))))) := by
  obtain ⟨w, hw, hvw⟩ := hv.split
  have hI := logratio_between swap sl su M Ss hw hc hz hm hb ha
  have hZ : z = some (0 : ℝ) := by rw [hz]; simp [Numeric.denote]
  have hMinus : m = some (-1 : ℝ) := by rw [hm]; simp [Numeric.denote]
  have hfun : (fun x => Value.mask (intervalGuard swap sl su a b x) (v x)) =
      fun x => Value.mask (intervalGuard swap sl su a b x) (Value.mul c (w x)) :=
    funext fun x => by rw [hvw x]
  rw [hfun, scaled_observation]
  cases c with
  | none =>
    show partialIntegral volume
      (fun x => Value.mask (intervalGuard swap sl su a b x) (none : Option ℝ)) = _
    rw [between_undefined]
    have hn : ∀ (G : Option Bool) (X : Option ℝ),
        Binding.guardValue G (Value.mul (none : Option ℝ) X) = none := fun G X => by
      simp [Value.mul, Binding.guardValue]
    rw [hn]
  | some γ =>
    by_cases hγ : γ = 0
    · subst hγ
      show (if (0 : ℝ) = 0 then _ else _) = _
      rw [if_pos rfl]
      have hw0 : LogPower (fun x => (w x).map fun _ => (0 : ℝ)) none [] 0 true :=
        ⟨fun x hx => by
          show (w x).map _ = _
          rw [hw.equation x hx]
          simp [scaleBy, logPolyEval], fun _ x hx => by
          show (w x).map _ = none
          rw [hw.undefined rfl x hx]
          rfl⟩
      rw [logpow_between swap sl su [] hw0 (by rfl) hz hm LogRows.nil LogRows.nil]
      subst hZ hMinus
      by_cases h : a = none ∨ b = none
      · rw [compare_undefined _ h]
        rfl
      obtain ⟨l, rfl⟩ := Option.ne_none_iff_exists'.1 fun ha => h (Or.inl ha)
      obtain ⟨u, rfl⟩ := Option.ne_none_iff_exists'.1 fun hb => h (Or.inr hb)
      have hlt : Value.lt (some (0 : ℝ)) (some l) = some (decide ((0 : ℝ) < l)) := by
        simp [Value.lt]
      rw [compare_value, compare_value, hlt]
      rw [hlt] at hside
      by_cases hT : (if (sl || su) = true then l < u else l ≤ u)
      swap
      · rw [decide_eq_false hT]
        rfl
      have hlu : l ≤ u := by
        split_ifs at hT
        · exact hT.le
        · exact hT
      rw [decide_eq_true hT]
      show Binding.guardValue _ _ = Binding.guardValue _ _
      by_cases hG : (0 : ℝ) < l
      · have hG' : (if (!sl) = true then (0 : ℝ) < l else 0 ≤ l) := by
          cases sl
          · exact hG
          · exact hG.le
        rw [decide_eq_true hG, decide_eq_true hG', logPowPrimitive_nil, logPowPrimitive_nil,
          logRatioPrimitive_positive hb M rfl (lt_of_lt_of_le hG hlu),
          logRatioPrimitive_positive ha M rfl hG]
        simp [Binding.guardValue, Value.add, Value.mul]
      · have hsl : sl = false := by
          rcases hside with h1 | h1
          · exact h1
          · rw [decide_eq_false hG] at h1
            cases h1
        subst hsl
        have hG' : ¬(if (!false) = true then (0 : ℝ) < l else 0 ≤ l) := hG
        rw [decide_eq_false hG, decide_eq_false hG']
        rfl
    · show (if γ = 0 then _ else _) = _
      rw [if_neg hγ, hI, mul_mask_guard]

end QSym.Distribution.StepSource
