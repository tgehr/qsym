import QSym.LimitTerm
import QSym.NamedTerm
import QSym.RangeIntegral
import QSym.SpecialIntegrals

/-!
Integrals over a half-line with a known value, where no expression is an
antiderivative. The functions are given in the distance from the end.
-/
set_option linter.unusedSectionVars false
noncomputable section
namespace QSym.RealTerm
open MeasureTheory Set Filter Topology
open Distribution.Range (Between start stop Integral)
variable [Values] [Knowledge] [Sound]

/-- One more variable in front. -/
def Term.up (t : Term) : Term := t.put fun i => .atom (i + 1)
theorem Term.up_value (t : Term) (x : ℝ) (us : List ℝ) : t.up.denote (x :: us) = t.denote us :=
  Term.put_value (vs := us) (fun _ => rfl) t

/-- With a whole power of `r^p` for a factor. -/
def Term.scaled (r : Term) (p : ℕ) (e : Term) : ℤ → Term
  | .ofNat 0 => e
  | .ofNat (m + 1) => .mul (.pow r (p * (m + 1))) e
  | .negSucc m => .div e (.pow r (p * (m + 1)))

theorem Term.scaled_value (r e : Term) (p : ℕ) (xs : List ℝ) : ∀ n : ℤ, (r.scaled p e n).denote xs = (r.denote xs ^ p) ^ n * e.denote xs
  | .ofNat 0 => ((congrArg (· * e.denote xs) (zpow_zero _)).trans (one_mul _)).symm
  | .ofNat (m + 1) => by
    show r.denote xs ^ (p * (m + 1)) * _ = _ ^ ((m + 1 : ℕ) : ℤ) * _
    rw [zpow_natCast, ← pow_mul]
  | .negSucc m => by
    show _ / r.denote xs ^ (p * (m + 1)) = _
    rw [zpow_negSucc, ← pow_mul, div_eq_inv_mul]

/-- `Special.factor` -/
def Term.factor (s : Term) : ℕ → Term × Term
  | 0 => (.one, .add .one (.inv s))
  | m + 1 => ((s.factor m).2, .add (s.factor m).1 (.mul (.div (.nat (2 * m + 3)) s) (s.factor m).2))

theorem Term.factor_value (s : Term) (xs : List ℝ) : ∀ m : ℕ, ((s.factor m).1.denote xs, (s.factor m).2.denote xs) = Special.factor (s.denote xs) m
  | 0 => rfl
  | m + 1 => by
    unfold Special.factor
    rw [← factor_value s xs m]
    show (_, (s.factor m).1.denote xs + ((2 * m + 3 : ℕ) : ℝ) / s.denote xs * (s.factor m).2.denote xs) = _
    push_cast; rfl

/-- A function of a positive number `y`. -/
inductive Definite where
  /-- `y^(p·n-1)·exp(-(a·y^p + b/y^p))` for positive `a` and `b`. -/
  | bessel (p : ℕ) (n : ℤ) (a b : Term)
  /-- The same with one half and `n` in the place of `n`, where `p` is 2 if there is a `square`, or 1. -/
  | half (square : Bool) (n : ℤ) (a b : Term)
  /-- `exp(-a·y²)/√(y²+b)` for positive `a` and `b`. -/
  | root (a b : Term)
  /-- `exp(-a·(y²+b·y))/√(y²+b·y)` for positive `a` and `b`. -/
  | chord (a b : Term)
  /-- `exp(-a·y²)·erf(b·y)` for a positive `a`. -/
  | sector (a b : Term)

def Definite.at (us : List ℝ) : Definite → ℝ → ℝ
  | .bessel p n a b, y => (y ^ p) ^ n * y⁻¹ * Real.exp (-(a.denote us * y ^ p + b.denote us / y ^ p))
  | .half square n a b, y => (y ^ (cond square 2 1)) ^ n * √(y ^ (cond square 2 1)) * y⁻¹ * Real.exp (-(a.denote us * y ^ (cond square 2 1) + b.denote us / y ^ (cond square 2 1)))
  | .root a b, y => Real.exp (-(a.denote us * y ^ 2)) / √(y ^ 2 + b.denote us)
  | .chord a b, y => Real.exp (-(a.denote us * (y ^ 2 + b.denote us * y))) / √(y ^ 2 + b.denote us * y)
  | .sector a b, y => Real.exp (-(a.denote us * y ^ 2)) * Functions.erfR.value (b.denote us * y)

/-- The conditions on the numbers in it. -/
def Definite.valid (hs : List Fact) : Definite → Bool
  | .bessel p _ a b => !Nat.beq p 0 && a.evident hs .above && b.evident hs .above
  | .half _ _ a b | .root a b | .chord a b => a.evident hs .above && b.evident hs .above
  | .sector a _ => a.evident hs .above

/-- The exponential function with `y^p` and its inverse. -/
private def bell (y : Term) (p : ℕ) (a b : Term) : Term := .fn .exp (.neg (.add (.mul a.up (.pow y p)) (.div b.up (.pow y p))))

/-- Its value at an expression with one more variable. -/
def Definite.body (y : Term) : Definite → Term
  | .bessel p n a b => .div (y.scaled p (bell y p a b) n) y
  | .half true n a b => y.scaled 2 (bell y 2 a b) n
  | .half false n a b => .div (y.scaled 1 (bell y 1 a b) n) (.fn .sqrt y)
  | .root a b => .div (.fn .exp (.neg (.mul a.up (.pow y 2)))) (.fn .sqrt (.add (.pow y 2) b.up))
  | .chord a b => let q := Term.add (.pow y 2) (.mul b.up y); .div (.fn .exp (.neg (.mul a.up q))) (.fn .sqrt q)
  | .sector a b => .mul (.fn .exp (.neg (.mul a.up (.pow y 2)))) (.fn .erf (.mul b.up y))

/-- The integral over all positive numbers. -/
def Definite.total : Definite → Term
  | .bessel p n a b => (Term.div (.fn .sqrt b) (.fn .sqrt a)).scaled 1 (.div (.mul (.nat 2) (.fn (.bessel n.natAbs) (.mul (.nat 2) (.mul (.fn .sqrt a) (.fn .sqrt b))))) (.nat p)) n
  | .half square n a b =>
    let s := Term.mul (.nat 2) (.mul (.fn .sqrt a) (.fn .sqrt b))
    ((Term.div (.fn .sqrt b) (.fn .sqrt a)).scaled 1 (.mul (.div (.fn .sqrt (.fn .pi .zero)) (.mul (.nat (cond square 2 1)) (.fn .sqrt a))) (.fn .exp (.neg s))) n).times (s.factor (Special.order n)).1
  | .root a b => let t := Term.div (.mul a b) (.nat 2); .div (.mul (.fn .exp t) (.fn (.bessel 0) t)) (.nat 2)
  | .chord a b => let t := Term.div (.mul a (.pow b 2)) (.nat 8); .div (.mul (.fn .exp t) (.fn (.bessel 0) t)) (.nat 2)
  | .sector a b => .div (.fn .atan (.div b (.fn .sqrt a))) (.mul (.fn .sqrt (.fn .pi .zero)) (.fn .sqrt a))

private theorem bell_value (y a b : Term) (p : ℕ) (x : ℝ) (us : List ℝ) :
    (bell y p a b).denote (x :: us) = Real.exp (-(a.denote us * y.denote (x :: us) ^ p + b.denote us / y.denote (x :: us) ^ p)) := by
  rw [← Term.up_value a x us, ← Term.up_value b x us]; rfl

theorem Definite.body_value {K : Definite} {hs : List Fact} (v : K.valid hs = true) {y : Term} {x : ℝ} {us : List ℝ} (h : 0 < y.denote (x :: us)) :
    (K.body y).denote (x :: us) = K.at us (y.denote (x :: us)) := by
  cases K with
  | bessel p n a b =>
    show (y.scaled p (bell y p a b) n).denote _ / y.denote (x :: us) = _ * _ * _
    rw [Term.scaled_value, bell_value, div_eq_mul_inv, mul_right_comm]
  | half square n a b =>
    cases square with
    | false =>
      show (y.scaled 1 (bell y 1 a b) n).denote _ / √(y.denote (x :: us)) = (y.denote (x :: us) ^ 1) ^ n * √(y.denote (x :: us) ^ 1) * _ *
        Real.exp (-(a.denote us * y.denote (x :: us) ^ 1 + b.denote us / y.denote (x :: us) ^ 1))
      rw [Term.scaled_value, bell_value, div_eq_mul_inv, mul_right_comm, mul_assoc (_ ^ n) (√_), pow_one]
      congr 2
      have s := (Real.sqrt_pos.2 h).ne'
      rw [inv_eq_iff_eq_inv, mul_inv, inv_inv, inv_mul_eq_div, Real.div_sqrt]
    | true =>
      show (y.scaled 2 (bell y 2 a b) n).denote _ = (y.denote (x :: us) ^ 2) ^ n * √(y.denote (x :: us) ^ 2) * _ * _
      rw [Term.scaled_value, bell_value, Real.sqrt_sq h.le, mul_assoc (_ ^ n), mul_inv_cancel₀ h.ne', mul_one]; rfl
  | root a b =>
    show Real.exp (-(a.up.denote (x :: us) * y.denote (x :: us) ^ 2)) / √(y.denote (x :: us) ^ 2 + b.up.denote (x :: us)) = _
    rw [Term.up_value, Term.up_value]; rfl
  | chord a b =>
    show Real.exp (-(a.up.denote (x :: us) * (y.denote (x :: us) ^ 2 + b.up.denote (x :: us) * y.denote (x :: us)))) / √(y.denote (x :: us) ^ 2 + b.up.denote (x :: us) * y.denote (x :: us)) = _
    rw [Term.up_value, Term.up_value]; rfl
  | sector a b =>
    show Real.exp (-(a.up.denote (x :: us) * y.denote (x :: us) ^ 2)) * Functions.erfR.value (b.up.denote (x :: us) * y.denote (x :: us)) = _
    rw [Term.up_value, Term.up_value]; rfl

theorem Definite.total_value {K : Definite} {hs : List Fact} {us : List ℝ} (h : ∀ f ∈ hs, Fact.holds us f) (v : K.valid hs = true) : Integral (K.at us) (Ioi 0) (K.total.denote us) := by
  cases K with
  | bessel p n a b =>
    obtain ⟨v, hb⟩ := Bool.and_eq_true_iff.1 v
    obtain ⟨v, ha⟩ := Bool.and_eq_true_iff.1 v
    have p0 : p ≠ 0 := fun e => by subst e; cases v
    have a0 : 0 < a.denote us := Term.evident_spec (g := .above) h ha
    have b0 : 0 < b.denote us := Term.evident_spec (g := .above) h hb
    have s := Special.besselK_scale a0 b0 p0 n
    simp only [Real.rpow_intCast, Real.sqrt_mul a0.le, Real.sqrt_div b0.le] at s
    refine ⟨s.1, s.2.trans ?_⟩
    unfold Definite.total
    rw [Term.scaled_value, ← Special.besselK_natAbs]
    show _ = ((√(b.denote us) / √(a.denote us)) ^ 1) ^ n * (((2 : ℕ) : ℝ) * Special.besselK (n.natAbs : ℝ) (((2 : ℕ) : ℝ) * (√(a.denote us) * √(b.denote us))) / (p : ℝ))
    rw [pow_one, Nat.cast_ofNat]; ring
  | half square n a b =>
    obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.1 v
    have s := Special.laplace (Term.evident_spec (g := .above) h ha) (Term.evident_spec (g := .above) h hb) (p := cond square 2 1) (by cases square <;> decide) n
    refine ⟨s.1, s.2.trans ?_⟩
    unfold Definite.total
    dsimp only
    rw [Term.times_value, Term.scaled_value, show (Term.factor _ _).1.denote us = _ from congrArg Prod.fst (Term.factor_value _ us _)]
    show _ = ((√(b.denote us) / √(a.denote us)) ^ 1) ^ n * (√Real.pi / (((cond square 2 1 : ℕ) : ℝ) * √(a.denote us)) * Real.exp (-(((2 : ℕ) : ℝ) * (√(a.denote us) * √(b.denote us))))) *
      (Special.factor (((2 : ℕ) : ℝ) * (√(a.denote us) * √(b.denote us))) (Special.order n)).1
    rw [pow_one, Nat.cast_ofNat]; ring
  | root a b =>
    obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.1 v
    have s := Special.besselK_root (Term.evident_spec (g := .above) h ha) (Term.evident_spec (g := .above) h hb)
    refine ⟨s.1, s.2.trans ?_⟩
    show _ = Real.exp (a.denote us * b.denote us / ((2 : ℕ) : ℝ)) * Special.besselK ((0 : ℕ) : ℝ) (a.denote us * b.denote us / ((2 : ℕ) : ℝ)) / ((2 : ℕ) : ℝ)
    simp only [Nat.cast_ofNat, Nat.cast_zero]
  | chord a b =>
    obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.1 v
    have s := Special.besselK_chord (Term.evident_spec (g := .above) h ha) (Term.evident_spec (g := .above) h hb)
    refine ⟨s.1, s.2.trans ?_⟩
    show _ = Real.exp (a.denote us * b.denote us ^ 2 / ((8 : ℕ) : ℝ)) * Special.besselK ((0 : ℕ) : ℝ) (a.denote us * b.denote us ^ 2 / ((8 : ℕ) : ℝ)) / ((2 : ℕ) : ℝ)
    simp only [Nat.cast_ofNat, Nat.cast_zero]
  | sector a b => exact Special.sector (Term.evident_spec (g := .above) h v) (b.denote us)

theorem Definite.continuous {K : Definite} {hs : List Fact} {us : List ℝ} (h : ∀ f ∈ hs, Fact.holds us f) (v : K.valid hs = true) : ContinuousOn (K.at us) (Ioi 0) := by
  cases K with
  | bessel p n a b =>
    intro y (hy : 0 < y)
    have p0 : y ^ p ≠ 0 := pow_ne_zero p hy.ne'
    have c : ContinuousAt (fun y : ℝ => y ^ p) y := (continuous_pow p).continuousAt
    exact (((c.zpow₀ n (.inl p0)).mul (continuousAt_inv₀ hy.ne')).mul
      (Real.continuous_exp.continuousAt.comp ((continuousAt_const.mul c).add (continuousAt_const.div c p0)).neg)).continuousWithinAt
  | half square n a b =>
    intro y (hy : 0 < y)
    have p0 : y ^ (cond square 2 1) ≠ 0 := pow_ne_zero _ hy.ne'
    have c : ContinuousAt (fun y : ℝ => y ^ (cond square 2 1)) y := (continuous_pow _).continuousAt
    exact ((((c.zpow₀ n (.inl p0)).mul (Real.continuous_sqrt.continuousAt.comp c)).mul (continuousAt_inv₀ hy.ne')).mul
      (Real.continuous_exp.continuousAt.comp ((continuousAt_const.mul c).add (continuousAt_const.div c p0)).neg)).continuousWithinAt
  | root a b =>
    intro y (hy : 0 < y)
    have q : 0 < y ^ 2 + b.denote us := add_pos (pow_pos hy 2) (Term.evident_spec (g := .above) h (Bool.and_eq_true_iff.1 v).2)
    exact ((by fun_prop : Continuous fun y : ℝ => Real.exp (-(a.denote us * y ^ 2))).continuousAt.div
      (by fun_prop : Continuous fun y : ℝ => √(y ^ 2 + b.denote us)).continuousAt (Real.sqrt_pos.2 q).ne').continuousWithinAt
  | chord a b =>
    intro y (hy : 0 < y)
    have q : 0 < y ^ 2 + b.denote us * y := add_pos (pow_pos hy 2) (mul_pos (Term.evident_spec (g := .above) h (Bool.and_eq_true_iff.1 v).2) hy)
    exact ((by fun_prop : Continuous fun y : ℝ => Real.exp (-(a.denote us * (y ^ 2 + b.denote us * y)))).continuousAt.div
      (by fun_prop : Continuous fun y : ℝ => √(y ^ 2 + b.denote us * y)).continuousAt (Real.sqrt_pos.2 q).ne').continuousWithinAt
  | sector a b =>
    have e : Continuous Functions.erfR.value := continuous_iff_continuousAt.2 fun x => (Distribution.StepSource.erf_hasDerivAt x).continuousAt
    exact ((by fun_prop : Continuous fun y : ℝ => Real.exp (-(a.denote us * y ^ 2))).mul (e.comp (continuous_const.mul continuous_id))).continuousOn

/-- The integrals from zero on are an antiderivative. -/
private theorem from_zero {g : ℝ → ℝ} {v : ℝ} (i : Integral g (Ioi 0) v) (c : ContinuousOn g (Ioi 0)) :
    ∃ S : ℝ → ℝ, (∀ y, 0 < y → HasDerivAt S (g y) y) ∧ Tendsto S (𝓝[>] 0) (𝓝 0) ∧ Tendsto S atTop (𝓝 v) := by
  have k : Integrable ((Ioi 0).indicator g) := i.1.integrable_indicator measurableSet_Ioi
  refine ⟨fun y => ∫ t in (0 : ℝ)..y, (Ioi 0).indicator g t, fun y hy => ?_, ?_, ?_⟩
  · have e : (Ioi 0).indicator g =ᶠ[𝓝 y] g := mem_of_superset (Ioi_mem_nhds hy) fun t ht => indicator_of_mem ht g
    have d := intervalIntegral.integral_hasDerivAt_right (k.intervalIntegrable (a := 0) (b := y)) k.aestronglyMeasurable.stronglyMeasurableAtFilter ((c.continuousAt (Ioi_mem_nhds hy)).congr e.symm)
    rwa [indicator_of_mem (show y ∈ Ioi (0 : ℝ) from hy)] at d
  · have d := (intervalIntegral.continuous_primitive (fun a b => k.intervalIntegrable (a := a) (b := b)) 0).tendsto 0
    rw [intervalIntegral.integral_same] at d
    exact d.mono_left nhdsWithin_le_nhds
  · have d := intervalIntegral_tendsto_integral_Ioi 0 k.integrableOn tendsto_id
    rw [setIntegral_congr_fun measurableSet_Ioi (fun t ht => indicator_of_mem ht g), i.2] at d
    exact d

/-- Sums of such functions, with factors in front that do not depend on `y`. -/
def bodies (y : Term) : List (Term × Definite) → Term
  | [] => .zero
  | (c, K) :: ks => (c.up.times (K.body y)).plus (bodies y ks)
def totals : List (Term × Definite) → Term
  | [] => .zero
  | (c, K) :: ks => (c.times K.total).plus (totals ks)

/-- The distance from the end of a half-line. -/
def distance : Option Term → Option Term → Option Term
  | some c, none => some ((Term.atom 0).minus c.up)
  | none, some c => some (c.up.minus (.atom 0))
  | _, _ => none

/-- Antiderivatives of these sums exist, with limits whose difference is the integral. -/
theorem totals_value {hs : List Fact} {us : List ℝ} (h : ∀ f ∈ hs, Fact.holds us f) {lo hi : Option Term} {y : Term} (e : distance lo hi = some y) :
    ∀ {ks : List (Term × Definite)}, (ks.all fun k => k.2.valid hs) = true →
    ∃ S : ℝ → ℝ, ∃ A B : ℝ, B - A = (totals ks).denote us ∧ (∀ x ∈ Between (lo.map (Term.denote us)) (hi.map (Term.denote us)), HasDerivAt S ((bodies y ks).denote (x :: us)) x) ∧
      Tendsto S (start (lo.map (Term.denote us))) (𝓝 A) ∧ Tendsto S (stop (hi.map (Term.denote us))) (𝓝 B)
  | [], _ => ⟨fun _ => 0, 0, 0, sub_zero 0, fun x _ => hasDerivAt_const x 0, tendsto_const_nhds, tendsto_const_nhds⟩
  | (c, K) :: ks, v => by
    obtain ⟨v1, v2⟩ := Bool.and_eq_true_iff.1 ((List.all_cons (l := ks)).symm.trans v)
    obtain ⟨S, A, B, t, d, a, b⟩ := totals_value h e v2
    obtain ⟨R, d', a', b'⟩ := from_zero (Definite.total_value h v1) (Definite.continuous h v1)
    have more : ∃ R : ℝ → ℝ, ∃ A B : ℝ, B - A = K.total.denote us ∧ (∀ x ∈ Between (lo.map (Term.denote us)) (hi.map (Term.denote us)), HasDerivAt R ((K.body y).denote (x :: us)) x) ∧
        Tendsto R (start (lo.map (Term.denote us))) (𝓝 A) ∧ Tendsto R (stop (hi.map (Term.denote us))) (𝓝 B) := by
      match lo, hi, e with
      | some l, none, e =>
        cases e
        have w (x : ℝ) : ((Term.atom 0).minus l.up).denote (x :: us) = x - l.denote us := by rw [Term.minus_value, Term.up_value]; rfl
        have into : Tendsto (fun x => x - l.denote us) (𝓝[>] l.denote us) (𝓝[>] 0) := tendsto_nhdsWithin_iff.2
          ⟨((continuous_id.sub continuous_const).tendsto' _ _ (sub_self _)).mono_left nhdsWithin_le_nhds, eventually_mem_nhdsWithin.mono fun x hx => mem_Ioi.2 (sub_pos.2 hx)⟩
        refine ⟨fun x => R (x - l.denote us), 0, _, sub_zero _, fun x hx => ?_, a'.comp into, b'.comp (tendsto_atTop_add_const_right atTop (-l.denote us) tendsto_id)⟩
        have pos : 0 < x - l.denote us := sub_pos.2 (hx.1 _ rfl)
        rw [Definite.body_value v1 (by rw [w]; exact pos), w]
        exact ((d' _ pos).comp x ((hasDerivAt_id x).sub_const _)).congr_deriv (mul_one _)
      | none, some l, e =>
        cases e
        have w (x : ℝ) : (l.up.minus (Term.atom 0)).denote (x :: us) = l.denote us - x := by rw [Term.minus_value, Term.up_value]; rfl
        have into : Tendsto (fun x => l.denote us - x) (𝓝[<] l.denote us) (𝓝[>] 0) := tendsto_nhdsWithin_iff.2
          ⟨((continuous_const.sub continuous_id).tendsto' _ _ (sub_self _)).mono_left nhdsWithin_le_nhds, eventually_mem_nhdsWithin.mono fun x hx => mem_Ioi.2 (sub_pos.2 hx)⟩
        refine ⟨fun x => -R (l.denote us - x), _, -0, by rw [neg_zero, zero_sub, neg_neg], fun x hx => ?_, (b'.comp (tendsto_atTop_add_const_left atBot (l.denote us) tendsto_neg_atBot_atTop)).neg, (a'.comp into).neg⟩
        have pos : 0 < l.denote us - x := sub_pos.2 (hx.2 _ rfl)
        rw [Definite.body_value v1 (by rw [w]; exact pos), w]
        exact ((d' _ pos).comp x ((hasDerivAt_id x).const_sub _)).neg.congr_deriv (by rw [mul_neg, mul_one, neg_neg])
    obtain ⟨R, A', B', t', d', a', b'⟩ := more
    refine ⟨fun x => c.denote us * R x + S x, _, _, ?_, fun x hx => ?_, (a'.const_mul _).add a, (b'.const_mul _).add b⟩
    · show _ = ((c.times K.total).plus (totals ks)).denote us
      rw [Term.plus_value, Term.times_value, ← t, ← t']; ring
    · refine (((d' x hx).const_mul (c.denote us)).add (d x hx)).congr_deriv ?_
      show _ = ((c.up.times (K.body y)).plus (bodies y ks)).denote _
      rw [Term.plus_value, Term.times_value, Term.up_value]
#qsym_check_axioms totals_value

end QSym.RealTerm
