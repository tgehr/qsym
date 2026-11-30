import QSym.DistributionBounds

/-! A comparison of an exponential or of a logarithm with a term, solved for
what the function is of.

The exponential is positive and increasing. So `exp w ≤ r` asks that `r`
is positive and that `w ≤ log r`; and `r ≤ exp w` holds where `r` is not
positive, and asks for `log r ≤ w` elsewhere. The logarithm of `r` is
asked for only where it exists, since all is evaluated from the left.
The logarithm is the inverse on the positive numbers: `log w ≤ r` is
`w ≤ exp r` where the logarithm exists. A power of a positive number,
`2^w`, is the exponential of `w·log 2`.

Each solved comparison begins with the sign of an exponential,
`0 < exp w`, `0 < 2^w` or `0 < exp (log w)`. That holds wherever it exists, and it
is missing exactly where the function of the comparison is. So these are
equations for every value and every definedness pattern: also where `w`
is missing while the other side decides the comparison, and where `w` is
not positive under a logarithm.

The function may have a rational factor and summands beside it,
`2·log w + c ≤ r`. Such a side is of degree one in the value of the
function, and the comparison is first one of that value alone, as a
comparison of degree one in the axis is one of the axis. -/
noncomputable section
namespace QSym.Distribution.StepSource

private theorem exp_real (x : ℝ) : Functions.expR.apply (some x) = some (Real.exp x) := by
  simp [Function1.apply, Functions.expR]
private theorem exp_none : Functions.expR.apply (none : Option ℝ) = none := by
  simp [Function1.apply]
private theorem log_real {x : ℝ} (hx : 0 < x) : Functions.logR.apply (some x) = some (Real.log x) := by
  simp [Function1.apply, Functions.logR, hx]
private theorem log_missing {x : ℝ} (hx : ¬0 < x) : Functions.logR.apply (some x) = none := by
  simp [Function1.apply, Functions.logR, hx]
private theorem log_none : Functions.logR.apply (none : Option ℝ) = none := by
  simp [Function1.apply]
private theorem lt_real (a b : ℝ) : Value.lt (some a) (some b) = some (decide (a < b)) := rfl
private theorem le_real (a b : ℝ) : Value.le (some a) (some b) = some (decide (a ≤ b)) := rfl

private def holds (s : Bool) (a b : ℝ) : Prop := if s = true then a < b else a ≤ b
private instance (s : Bool) (a b : ℝ) : Decidable (holds s a b) := by unfold holds; infer_instance
private theorem compare_real (s : Bool) (a b : ℝ) :
    compare s (some a) (some b) = some (decide (holds s a b)) := by
  cases s <;> simp [compare, Value.lt, Value.le, holds]
private theorem compare_none_left (s : Bool) (b : Option ℝ) : compare s none b = none := by
  cases s <;> rfl
private theorem compare_none_right (s : Bool) (a : Option ℝ) : compare s a none = none := by
  cases s <;> cases a <;> rfl

private theorem holds_exp_left (s : Bool) (x : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    holds s (Real.exp x) ρ ↔ holds s x (Real.log ρ) := by
  cases s
  · exact (Real.le_log_iff_exp_le hρ).symm
  · exact (Real.lt_log_iff_exp_lt hρ).symm

private theorem holds_exp_right (s : Bool) (x : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    holds s ρ (Real.exp x) ↔ holds s (Real.log ρ) x := by
  cases s
  · exact (Real.log_le_iff_le_exp hρ).symm
  · exact (Real.log_lt_iff_lt_exp hρ).symm

private theorem zero_real : (Numeric.denote (s := .real) (0 : ℚ)) = (0 : ℝ) := by simp [Numeric.denote]

/-- An exponential below a term: the term is positive, and what the
exponential is of is below its logarithm. -/
theorem solve_exp_left (σ : Bool) {z : Option ℝ} (w r : Option ℝ)
    (hz : z = some (Numeric.denote (s := .real) (0 : ℚ))) :
    compare σ (Functions.expR.apply w) r =
      Value.and (Value.lt z (Functions.expR.apply w))
        (Value.and (Value.lt z r) (compare σ w (Functions.logR.apply r))) := by
  subst hz
  rw [zero_real]
  rcases w with _ | x
  · rw [exp_none, compare_none_left]; rfl
  rw [exp_real, lt_real, decide_eq_true (Real.exp_pos x)]
  rcases r with _ | ρ
  · rw [compare_none_right]; rfl
  rw [lt_real]
  by_cases hρ : 0 < ρ
  · rw [decide_eq_true hρ, log_real hρ, compare_real, compare_real,
      decide_eq_decide.2 (holds_exp_left σ x hρ)]
    rfl
  · rw [decide_eq_false hρ, compare_real]
    have : ¬holds σ (Real.exp x) ρ := by
      have h := (not_lt.1 hρ).trans_lt (Real.exp_pos x)
      cases σ
      · exact not_le.2 h
      · exact not_lt.2 h.le
    rw [decide_eq_false this]
    rfl

/-- A term below an exponential: the term is not positive, or its
logarithm is below what the exponential is of. -/
theorem solve_exp_right (σ : Bool) {z : Option ℝ} (w r : Option ℝ)
    (hz : z = some (Numeric.denote (s := .real) (0 : ℚ))) :
    compare σ r (Functions.expR.apply w) =
      Value.and (Value.lt z (Functions.expR.apply w))
        (Value.or (Value.le r z) (compare σ (Functions.logR.apply r) w)) := by
  subst hz
  rw [zero_real]
  rcases w with _ | x
  · rw [exp_none, compare_none_right]; rfl
  rw [exp_real, lt_real, decide_eq_true (Real.exp_pos x)]
  rcases r with _ | ρ
  · rw [compare_none_left]; rfl
  rw [le_real]
  by_cases hρ : 0 < ρ
  · rw [decide_eq_false (not_le.2 hρ), log_real hρ, compare_real, compare_real,
      decide_eq_decide.2 (holds_exp_right σ x hρ)]
    rfl
  · rw [decide_eq_true (not_lt.1 hρ), compare_real]
    have : holds σ ρ (Real.exp x) := by
      have h := (not_lt.1 hρ).trans_lt (Real.exp_pos x)
      cases σ
      · exact h.le
      · exact h
    rw [decide_eq_true this]
    rfl

/-- A power of a positive number is the exponential of the exponent times
the logarithm of that number. -/
private theorem power_exponential {b : Option ℝ} (β : ℚ) (w : Option ℝ)
    (hb : b = some (Numeric.denote (s := .real) β)) (hβ : decide (0 < β) = true) :
    Functions.powerR.apply b w = Functions.expR.apply (Value.mul w (Functions.logR.apply b)) := by
  subst hb
  have hpos : (0 : ℝ) < Numeric.denote (s := .real) β := by
    have := of_decide_eq_true hβ
    simpa [Numeric.denote] using this
  rw [log_real hpos]
  rcases w with _ | x
  · simp [Function2.apply, Value.mul, Function1.apply]
  · show Functions.powerR.apply (some _) (some x) = Functions.expR.apply (some (x * Real.log _))
    rw [exp_real]
    simp [Function2.apply, Functions.powerR, hpos, Real.rpow_def_of_pos hpos, mul_comm]

/-- A power of a positive number below a term: the term is positive, and
the exponent times the logarithm of the number is below the logarithm of
the term. -/
theorem solve_power_left (σ : Bool) {z b : Option ℝ} (β : ℚ) (w r : Option ℝ)
    (hb : b = some (Numeric.denote (s := .real) β)) (hβ : decide (0 < β) = true)
    (hz : z = some (Numeric.denote (s := .real) (0 : ℚ))) :
    compare σ (Functions.powerR.apply b w) r =
      Value.and (Value.lt z (Functions.powerR.apply b w))
        (Value.and (Value.lt z r)
          (compare σ (Value.mul w (Functions.logR.apply b)) (Functions.logR.apply r))) := by
  rw [power_exponential β w hb hβ]
  exact solve_exp_left σ _ r hz

/-- A term below a power of a positive number. -/
theorem solve_power_right (σ : Bool) {z b : Option ℝ} (β : ℚ) (w r : Option ℝ)
    (hb : b = some (Numeric.denote (s := .real) β)) (hβ : decide (0 < β) = true)
    (hz : z = some (Numeric.denote (s := .real) (0 : ℚ))) :
    compare σ r (Functions.powerR.apply b w) =
      Value.and (Value.lt z (Functions.powerR.apply b w))
        (Value.or (Value.le r z)
          (compare σ (Functions.logR.apply r) (Value.mul w (Functions.logR.apply b)))) := by
  rw [power_exponential β w hb hβ]
  exact solve_exp_right σ _ r hz

/-- The sign of the exponential of a logarithm: missing where the
logarithm is, and it holds elsewhere. -/
private theorem carrier (x : ℝ) :
    Value.lt (some (0 : ℝ)) (Functions.expR.apply (Functions.logR.apply (some x))) =
      if 0 < x then some true else none := by
  by_cases hx : 0 < x
  · rw [log_real hx, exp_real, lt_real, decide_eq_true (Real.exp_pos _), if_pos hx]
  · rw [log_missing hx, exp_none, if_neg hx]; rfl

/-- A logarithm below a term: what the logarithm is of is below the
exponential of the term, where the logarithm exists. -/
theorem solve_log_left (σ : Bool) {z : Option ℝ} (w r : Option ℝ)
    (hz : z = some (Numeric.denote (s := .real) (0 : ℚ))) :
    compare σ (Functions.logR.apply w) r =
      Value.and (Value.lt z (Functions.expR.apply (Functions.logR.apply w)))
        (compare σ w (Functions.expR.apply r)) := by
  subst hz
  rw [zero_real]
  rcases w with _ | x
  · rw [log_none, exp_none, compare_none_left]; rfl
  rw [carrier]
  by_cases hx : 0 < x
  · rw [if_pos hx, log_real hx]
    rcases r with _ | ρ
    · rw [exp_none, compare_none_right, compare_none_right]; rfl
    rw [exp_real, compare_real, compare_real]
    have : holds σ (Real.log x) ρ ↔ holds σ x (Real.exp ρ) := by
      cases σ
      · exact Real.log_le_iff_le_exp hx
      · exact Real.log_lt_iff_lt_exp hx
    rw [decide_eq_decide.2 this]
    rfl
  · rw [if_neg hx, log_missing hx, compare_none_left]; rfl

/-- A term below a logarithm: the exponential of the term is below what
the logarithm is of, where the logarithm exists. -/
theorem solve_log_right (σ : Bool) {z : Option ℝ} (w r : Option ℝ)
    (hz : z = some (Numeric.denote (s := .real) (0 : ℚ))) :
    compare σ r (Functions.logR.apply w) =
      Value.and (Value.lt z (Functions.expR.apply (Functions.logR.apply w)))
        (compare σ (Functions.expR.apply r) w) := by
  subst hz
  rw [zero_real]
  rcases w with _ | x
  · rw [log_none, exp_none, compare_none_right]; rfl
  rw [carrier]
  by_cases hx : 0 < x
  · rw [if_pos hx, log_real hx]
    rcases r with _ | ρ
    · rw [exp_none, compare_none_left, compare_none_left]; rfl
    rw [exp_real, compare_real, compare_real]
    have : holds σ ρ (Real.log x) ↔ holds σ (Real.exp ρ) x := by
      cases σ
      · exact Real.le_log_iff_exp_le hx
      · exact Real.lt_log_iff_exp_lt hx
    rw [decide_eq_decide.2 this]
    rfl
  · rw [if_neg hx, log_missing hx, compare_none_right]; rfl

/-- A function of a partial value that is of degree one in it: a rational
multiple of the value plus a partial value, and missing where the value
is. -/
structure ValueLinear (F : Option ℝ → Option ℝ) (p : ℚ) (s : Option ℝ) : Prop where
  linear : Linear (fun y : ℝ => F (some y)) p s
  missing : F none = none

theorem ValueLinear.value {z : Option ℝ} (hz : z = some (Numeric.denote (s := .real) (0 : ℚ))) :
    ValueLinear (fun v => v) 1 z :=
  ⟨Linear.axis hz, rfl⟩

/-- A rational multiple, with the literal on either side. -/
theorem ValueLinear.scale {F : Option ℝ → Option ℝ} {p : ℚ} {s c : Option ℝ} (q : ℚ)
    (hc : c = some (Numeric.denote (s := .real) q)) (h : ValueLinear F p s) :
    ValueLinear (fun v => Value.mul c (F v)) (q * p) (Value.mul c s) :=
  ⟨Linear.scale q hc h.linear, by subst hc; show Value.mul _ (F none) = none; rw [h.missing]; rfl⟩

theorem ValueLinear.scaled {F : Option ℝ → Option ℝ} {p : ℚ} {s c : Option ℝ} (q : ℚ)
    (hc : c = some (Numeric.denote (s := .real) q)) (h : ValueLinear F p s) :
    ValueLinear (fun v => Value.mul (F v) c) (p * q) (Value.mul s c) :=
  ⟨Linear.scaled q hc h.linear, by show Value.mul (F none) _ = none; rw [h.missing]; rfl⟩

/-- A summand that does not mention the value, on either side. -/
theorem ValueLinear.add_left {F : Option ℝ → Option ℝ} {p : ℚ} {s : Option ℝ} (h : ValueLinear F p s)
    (t : Option ℝ) : ValueLinear (fun v => Value.add (F v) t) p (Value.add s t) :=
  ⟨Linear.add_left h.linear t, by show Value.add (F none) _ = none; rw [h.missing]; rfl⟩

theorem ValueLinear.add_right {F : Option ℝ → Option ℝ} {p : ℚ} {s : Option ℝ} (t : Option ℝ)
    (h : ValueLinear F p s) : ValueLinear (fun v => Value.add t (F v)) p (Value.add t s) :=
  ⟨Linear.add_right t h.linear, by
    show Value.add _ (F none) = none
    rw [h.missing]
    cases t <;> rfl⟩

/-- Such a function on the left of a comparison, with a positive factor:
the value below what is left of the other side. -/
theorem solve_value_left (σ : Bool) {F : Option ℝ → Option ℝ} {p : ℚ} {s m k : Option ℝ}
    (r : Option ℝ) (κ : ℚ) (hF : ValueLinear F p s) (hκ : decide (p * κ = 1 ∧ 0 < κ) = true)
    (hm : m = some (Numeric.denote (s := .real) (-1 : ℚ)))
    (hk : k = some (Numeric.denote (s := .real) κ)) (τ : Option ℝ) :
    compare σ (F τ) r = compare σ τ (Value.mul (Value.add r (Value.mul m s)) k) := by
  rcases τ with _ | y
  · rw [hF.missing, compare_none_left, compare_none_left]
  · exact solve_left σ r κ hF.linear hκ hm hk y

/-- With a negative factor: the value above it. -/
theorem solve_value_left_neg (σ : Bool) {F : Option ℝ → Option ℝ} {p : ℚ} {s m k : Option ℝ}
    (r : Option ℝ) (κ : ℚ) (hF : ValueLinear F p s) (hκ : decide (p * κ = 1 ∧ κ < 0) = true)
    (hm : m = some (Numeric.denote (s := .real) (-1 : ℚ)))
    (hk : k = some (Numeric.denote (s := .real) κ)) (τ : Option ℝ) :
    compare σ (F τ) r = compare σ (Value.mul (Value.add r (Value.mul m s)) k) τ := by
  rcases τ with _ | y
  · rw [hF.missing, compare_none_left, compare_none_right]
  · exact solve_left_neg σ r κ hF.linear hκ hm hk y

/-- The function on the right, with a positive factor. -/
theorem solve_value_right (σ : Bool) {F : Option ℝ → Option ℝ} {p : ℚ} {s m k : Option ℝ}
    (l : Option ℝ) (κ : ℚ) (hF : ValueLinear F p s) (hκ : decide (p * κ = 1 ∧ 0 < κ) = true)
    (hm : m = some (Numeric.denote (s := .real) (-1 : ℚ)))
    (hk : k = some (Numeric.denote (s := .real) κ)) (τ : Option ℝ) :
    compare σ l (F τ) = compare σ (Value.mul (Value.add l (Value.mul m s)) k) τ := by
  rcases τ with _ | y
  · rw [hF.missing, compare_none_right, compare_none_right]
  · exact solve_right σ l κ hF.linear hκ hm hk y

/-- With a negative factor. -/
theorem solve_value_right_neg (σ : Bool) {F : Option ℝ → Option ℝ} {p : ℚ} {s m k : Option ℝ}
    (l : Option ℝ) (κ : ℚ) (hF : ValueLinear F p s) (hκ : decide (p * κ = 1 ∧ κ < 0) = true)
    (hm : m = some (Numeric.denote (s := .real) (-1 : ℚ)))
    (hk : k = some (Numeric.denote (s := .real) κ)) (τ : Option ℝ) :
    compare σ l (F τ) = compare σ τ (Value.mul (Value.add l (Value.mul m s)) k) := by
  rcases τ with _ | y
  · rw [hF.missing, compare_none_right, compare_none_left]
  · exact solve_right_neg σ l κ hF.linear hκ hm hk y

end QSym.Distribution.StepSource
