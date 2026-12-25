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

/-- A function of a positive number `y`. -/
inductive Definite where
  /-- `y^(p·n-1)·exp(-(a·y^p + b/y^p))` for positive `a` and `b`. -/
  | bessel (p : ℕ) (n : ℤ) (a b : Term)

def Definite.at (us : List ℝ) : Definite → ℝ → ℝ
  | .bessel p n a b, y => (y ^ p) ^ n * y⁻¹ * Real.exp (-(a.denote us * y ^ p + b.denote us / y ^ p))

/-- The conditions on the numbers in it. -/
def Definite.valid (hs : List Fact) : Definite → Bool
  | .bessel p _ a b => !Nat.beq p 0 && a.evident hs .above && b.evident hs .above

/-- Its value at an expression with one more variable. -/
def Definite.body (y : Term) : Definite → Term
  | .bessel p n a b =>
    let e := Term.fn .exp (.neg (.add (.mul a.up (.pow y p)) (.div b.up (.pow y p))))
    match n with
    | .ofNat 0 => .div e y
    | .ofNat (m + 1) => .mul (.pow y (p * (m + 1) - 1)) e
    | .negSucc m => .div e (.pow y (p * (m + 1) + 1))

/-- The integral over all positive numbers. -/
def Definite.total : Definite → Term
  | .bessel p n a b =>
    let k := Term.div (.mul (.nat 2) (.fn (.bessel n.natAbs) (.mul (.nat 2) (.mul (.fn .sqrt a) (.fn .sqrt b))))) (.nat p)
    match n with
    | .ofNat 0 => k
    | .ofNat (m + 1) => .mul (.pow (.div (.fn .sqrt b) (.fn .sqrt a)) (m + 1)) k
    | .negSucc m => .div k (.pow (.div (.fn .sqrt b) (.fn .sqrt a)) (m + 1))

theorem Definite.body_value {K : Definite} {hs : List Fact} (v : K.valid hs = true) {y : Term} {x : ℝ} {us : List ℝ} (h : 0 < y.denote (x :: us)) :
    (K.body y).denote (x :: us) = K.at us (y.denote (x :: us)) := by
  cases K with
  | bessel p n a b =>
    have p0 : p ≠ 0 := fun e => by subst e; cases v
    have e : (Term.fn .exp (.neg (.add (.mul a.up (.pow y p)) (.div b.up (.pow y p))))).denote (x :: us) =
        Real.exp (-(a.denote us * y.denote (x :: us) ^ p + b.denote us / y.denote (x :: us) ^ p)) := by
      rw [← Term.up_value a x us, ← Term.up_value b x us]; rfl
    have n0 := h.ne'
    match n with
    | .ofNat 0 =>
      show _ / _ = _
      rw [e]; show _ = _ ^ (0 : ℤ) * _ * _
      rw [zpow_zero, one_mul, div_eq_mul_inv, mul_comm]
    | .ofNat (m + 1) =>
      show _ * _ = _
      rw [e]; show y.denote (x :: us) ^ (p * (m + 1) - 1) * _ = _ ^ ((m + 1 : ℕ) : ℤ) * _ * _
      rw [zpow_natCast, ← pow_mul, pow_sub₀ _ n0 (Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero p0 (Nat.succ_ne_zero m))), pow_one]
    | .negSucc m =>
      show _ / _ = _
      rw [e]; show _ / y.denote (x :: us) ^ (p * (m + 1) + 1) = _ ^ Int.negSucc m * _ * _
      rw [zpow_negSucc, ← pow_mul, pow_succ, div_eq_mul_inv, mul_inv, mul_comm]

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
    rw [← Special.besselK_natAbs]
    match n with
    | .ofNat 0 =>
      show 2 / (p : ℝ) * _ ^ (0 : ℤ) * _ = ((2 : ℕ) : ℝ) * Special.besselK ((0 : ℕ) : ℝ) (((2 : ℕ) : ℝ) * (√(a.denote us) * √(b.denote us))) / (p : ℝ)
      rw [zpow_zero, Nat.cast_ofNat, show (Int.ofNat 0).natAbs = 0 from rfl]; ring
    | .ofNat (m + 1) =>
      show 2 / (p : ℝ) * _ ^ ((m + 1 : ℕ) : ℤ) * _ = (√(b.denote us) / √(a.denote us)) ^ (m + 1) * (((2 : ℕ) : ℝ) * Special.besselK ((m + 1 : ℕ) : ℝ) (((2 : ℕ) : ℝ) * (√(a.denote us) * √(b.denote us))) / (p : ℝ))
      rw [zpow_natCast, Nat.cast_ofNat, show (Int.ofNat (m + 1)).natAbs = m + 1 from rfl]; ring
    | .negSucc m =>
      show 2 / (p : ℝ) * _ ^ Int.negSucc m * _ = ((2 : ℕ) : ℝ) * Special.besselK ((m + 1 : ℕ) : ℝ) (((2 : ℕ) : ℝ) * (√(a.denote us) * √(b.denote us))) / (p : ℝ) / (√(b.denote us) / √(a.denote us)) ^ (m + 1)
      rw [zpow_negSucc, Nat.cast_ofNat, show (Int.negSucc m).natAbs = m + 1 from rfl]; ring

theorem Definite.continuous {K : Definite} {us : List ℝ} : ContinuousOn (K.at us) (Ioi 0) := by
  cases K with
  | bessel p n a b =>
    intro y (hy : 0 < y)
    have p0 : y ^ p ≠ 0 := pow_ne_zero p hy.ne'
    have c : ContinuousAt (fun y : ℝ => y ^ p) y := (continuous_pow p).continuousAt
    exact (((c.zpow₀ n (.inl p0)).mul (continuousAt_inv₀ hy.ne')).mul
      (Real.continuous_exp.continuousAt.comp ((continuousAt_const.mul c).add (continuousAt_const.div c p0)).neg)).continuousWithinAt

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
    obtain ⟨R, d', a', b'⟩ := from_zero (Definite.total_value h v1) Definite.continuous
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
