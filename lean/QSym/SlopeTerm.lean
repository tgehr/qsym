import QSym.DensityTerm
import QSym.FactTerm
import QSym.DistributionErrorGaussian
import Mathlib.Analysis.Calculus.Deriv.Abs

/-!
Derivatives in the first variable of an expression, where facts say that it
has one, and the limits of the expression at the ends of a range.
-/
set_option linter.unusedSectionVars false
noncomputable section
namespace QSym.RealTerm
open Set Filter Topology
variable [Values] [Knowledge] [Sound]

/-- Without the first variable. -/
def Term.still (t : Term) : Bool := t.reads fun i => i != 0

theorem Term.still_value {t : Term} (h : t.still = true) (x y : ℝ) (us : List ℝ) : t.denote (x :: us) = t.denote (y :: us) :=
  Term.reads_value (fun i hi => by cases i with | zero => cases hi | succ i => rfl) t h

/-- The derivative of a function at an expression. -/
def Fun.slope : Fun → Term → Term
  | .exp, a => .fn .exp a
  | .log, a => .inv a
  | .sqrt, a => .inv (.mul (.nat 2) (.fn .sqrt a))
  | .sin, a => .fn .cos a
  | .cos, a => .neg (.fn .sin a)
  | .sinh, a => .fn .cosh a
  | .cosh, a => .fn .sinh a
  | .tanh, a => .sub .one (.pow (.fn .tanh a) 2)
  | .atan, a => .inv (.add .one (.pow a 2))
  | .erf, a => .mul (.div (.nat 2) (.fn .sqrt (.fn .pi .zero))) (.fn .exp (.neg (.pow a 2)))
  | .erfc, a => .neg (.mul (.div (.nat 2) (.fn .sqrt (.fn .pi .zero))) (.fn .exp (.neg (.pow a 2))))
  | .erfi, a => .mul (.div (.nat 2) (.fn .sqrt (.fn .pi .zero))) (.fn .exp (.pow a 2))
  | .abs, a => .div a (.fn .abs a)
  | .pi, _ | .par _, _ => .zero
  | .expint, a => .neg (.div (.fn .exp (.neg a)) a)
  | .bessel 0, a => .neg (.fn (.bessel 1) a)
  | .bessel (n + 1), a => .neg (.div (.add (.fn (.bessel n) a) (.fn (.bessel (n + 2)) a)) (.nat 2))
  | .power q, a => .mul (.rat q) (.fn (.power (q - 1)) a)

/-- These have a derivative where the argument is not zero, the others everywhere. -/
def Fun.pointed : Fun → Bool
  | .log | .sqrt | .abs | .power _ | .expint | .bessel _ => true
  | _ => false

theorem erfi_hasDerivAt (x : ℝ) : HasDerivAt Functions.erfiR.value (2 / Real.sqrt Real.pi * Real.exp (x ^ 2)) x :=
  (intervalIntegral.integral_hasDerivAt_right ((by fun_prop : Continuous fun t : ℝ => Real.exp (t ^ 2)).intervalIntegrable _ _)
    ((by fun_prop : Continuous fun t : ℝ => Real.exp (t ^ 2)).stronglyMeasurableAtFilter _ _) (by fun_prop)).const_mul _

theorem Fun.slope_value (f : Fun) {a : Term} {xs : List ℝ} (h : f.pointed = true → a.denote xs ≠ 0) : HasDerivAt f.at ((f.slope a).denote xs) (a.denote xs) := by
  cases f with
  | exp => exact Real.hasDerivAt_exp _
  | log => exact Real.hasDerivAt_log (h rfl)
  | sqrt =>
    have := Real.hasDerivAt_sqrt (h rfl)
    rw [one_div] at this; exact this
  | sin => exact Real.hasDerivAt_sin _
  | cos => exact Real.hasDerivAt_cos _
  | sinh => exact Real.hasDerivAt_sinh _
  | cosh => exact Real.hasDerivAt_cosh _
  | tanh =>
    have c : Real.cosh (a.denote xs) ≠ 0 := (Real.cosh_pos _).ne'
    have d := (Real.hasDerivAt_sinh (a.denote xs)).div (Real.hasDerivAt_cosh (a.denote xs)) c
    have e : (fun x => Real.sinh x / Real.cosh x) = Real.tanh := funext fun x => (Real.tanh_eq_sinh_div_cosh x).symm
    have v : (Real.cosh (a.denote xs) * Real.cosh (a.denote xs) - Real.sinh (a.denote xs) * Real.sinh (a.denote xs)) / Real.cosh (a.denote xs) ^ 2 = 1 - Real.tanh (a.denote xs) ^ 2 := by
      rw [Real.tanh_eq_sinh_div_cosh, div_pow, eq_sub_iff_add_eq, ← add_div, div_eq_one_iff_eq (pow_ne_zero 2 c)]; ring
    rw [e, v] at d
    exact d
  | atan =>
    have := Real.hasDerivAt_arctan (a.denote xs)
    rw [one_div] at this; exact this
  | erf => exact Distribution.StepSource.erf_hasDerivAt _
  | erfc => exact (Distribution.StepSource.erf_hasDerivAt _).const_sub 1
  | erfi => exact erfi_hasDerivAt _
  | abs =>
    have n := h rfl
    show HasDerivAt (fun x : ℝ => |x|) (a.denote xs / |a.denote xs|) _
    rcases lt_or_gt_of_ne n with l | l
    · rw [abs_of_neg l, div_neg, div_self n]; exact hasDerivAt_abs_neg l
    · rw [abs_of_pos l, div_self n]; exact hasDerivAt_abs_pos l
  | pi | par => exact hasDerivAt_const _ _
  | expint => exact Special.expint_hasDerivAt (h rfl)
  | bessel n =>
    refine (Special.besselK_hasDerivAt n (h rfl)).congr_deriv ?_
    cases n with
    | zero =>
      show -((Special.besselK (((0 : ℕ) : ℝ) - 1) _ + Special.besselK (((0 : ℕ) : ℝ) + 1) _) / 2) = -Special.besselK ((1 : ℕ) : ℝ) _
      rw [Nat.cast_zero, zero_sub, Special.besselK_even, zero_add, Nat.cast_one, add_self_div_two]
    | succ n =>
      show -((Special.besselK (((n + 1 : ℕ) : ℝ) - 1) _ + Special.besselK (((n + 1 : ℕ) : ℝ) + 1) _) / 2) = -((Special.besselK (n : ℝ) _ + Special.besselK ((n + 2 : ℕ) : ℝ) _) / ((2 : ℕ) : ℝ))
      rw [Nat.cast_add, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, add_sub_cancel_right, add_assoc, one_add_one_eq_two]
  | power q =>
    have := Real.hasDerivAt_rpow_const (x := a.denote xs) (p := (q : ℝ)) (Or.inl (h rfl))
    show HasDerivAt (fun x : ℝ => x ^ (q : ℝ)) ((q : ℝ) * a.denote xs ^ ((q - 1 : ℚ) : ℝ)) _
    rw [Rat.cast_sub, Rat.cast_one]; exact this

/-- The derivative in the first variable. -/
def Term.diff : Term → Term
  | .atom 0 => .one
  | .neg a => a.diff.negate
  | .inv a => (a.diff.over (.pow a 2)).negate
  | .add a b => a.diff.plus b.diff
  | .sub a b => a.diff.minus b.diff
  | .mul a b => (a.diff.times b).plus (a.times b.diff)
  | .div a b => (a.diff.over b).minus ((a.times b.diff).over (.pow b 2))
  | .pow a n => ((Term.nat n).times (.pow a (n - 1))).times a.diff
  | .fn f a => (f.slope a).times a.diff
  | _ => .zero

/-- What has to be different from zero for the derivative. -/
def Term.poles : Term → List Term
  | .neg a | .pow a _ => a.poles
  | .inv a => a :: a.poles
  | .add a b | .sub a b | .mul a b => a.poles ++ b.poles
  | .div a b => b :: (a.poles ++ b.poles)
  | .fn f a => if f.pointed && !a.still then a :: a.poles else a.poles
  | _ => []

private theorem zero_times (b : Term) : Term.zero.times b = .zero := by cases b <;> rfl
private theorem times_zero (a : Term) : a.times .zero = .zero := by cases a <;> rfl

theorem Term.diff_still : ∀ {t : Term}, t.still = true → t.diff = .zero
  | .zero, _ | .one, _ | .nat _, _ | .int _, _ | .rat _, _ | .atom (_ + 1), _ => rfl
  | .neg a, h => by show a.diff.negate = _; rw [diff_still (t := a) h]; rfl
  | .inv a, h => by show (a.diff.over _).negate = _; rw [diff_still (t := a) h]; rfl
  | .add a b, h => by
    show a.diff.plus b.diff = _
    rw [diff_still (t := a) (Bool.and_eq_true_iff.1 h).1, diff_still (t := b) (Bool.and_eq_true_iff.1 h).2]; rfl
  | .sub a b, h => by
    show a.diff.minus b.diff = _
    rw [diff_still (t := a) (Bool.and_eq_true_iff.1 h).1, diff_still (t := b) (Bool.and_eq_true_iff.1 h).2]; rfl
  | .mul a b, h => by
    show (a.diff.times b).plus (a.times b.diff) = _
    rw [diff_still (t := a) (Bool.and_eq_true_iff.1 h).1, diff_still (t := b) (Bool.and_eq_true_iff.1 h).2, zero_times, times_zero]; rfl
  | .div a b, h => by
    show (a.diff.over b).minus ((a.times b.diff).over (.pow b 2)) = _
    rw [diff_still (t := a) (Bool.and_eq_true_iff.1 h).1, diff_still (t := b) (Bool.and_eq_true_iff.1 h).2, times_zero]; cases b <;> rfl
  | .pow a n, h => by
    show ((Term.nat n).times (.pow a (n - 1))).times a.diff = _
    rw [diff_still (t := a) h, times_zero]
  | .fn f a, h => by
    show (f.slope a).times a.diff = _
    rw [diff_still (t := a) h, times_zero]

theorem Term.diff_value (us : List ℝ) {x : ℝ} : ∀ {t : Term}, (∀ p ∈ t.poles, p.denote (x :: us) ≠ 0) → HasDerivAt (fun y => t.denote (y :: us)) (t.diff.denote (x :: us)) x
  | .zero, _ | .one, _ | .nat _, _ | .int _, _ | .rat _, _ | .atom (_ + 1), _ => hasDerivAt_const _ _
  | .atom 0, _ => hasDerivAt_id x
  | .neg a, h => by
    show HasDerivAt _ (a.diff.negate.denote _) _
    rw [negate_value]; exact (diff_value us (t := a) h).neg
  | .inv a, h => by
    have ha := diff_value us (t := a) fun p hp => h p (List.mem_cons_of_mem _ hp)
    have h0 := h a List.mem_cons_self
    show HasDerivAt _ ((a.diff.over (.pow a 2)).negate.denote _) _
    rw [negate_value, over_value]
    exact (ha.inv h0).congr_deriv (neg_div _ _)
  | .add a b, h => by
    show HasDerivAt _ ((a.diff.plus b.diff).denote _) _
    rw [plus_value]
    exact (diff_value us (t := a) fun p hp => h p (List.mem_append_left _ hp)).add (diff_value us (t := b) fun p hp => h p (List.mem_append_right _ hp))
  | .sub a b, h => by
    show HasDerivAt _ ((a.diff.minus b.diff).denote _) _
    rw [minus_value]
    exact (diff_value us (t := a) fun p hp => h p (List.mem_append_left _ hp)).sub (diff_value us (t := b) fun p hp => h p (List.mem_append_right _ hp))
  | .mul a b, h => by
    show HasDerivAt _ (((a.diff.times b).plus (a.times b.diff)).denote _) _
    rw [plus_value, times_value, times_value]
    exact (diff_value us (t := a) fun p hp => h p (List.mem_append_left _ hp)).mul (diff_value us (t := b) fun p hp => h p (List.mem_append_right _ hp))
  | .div a b, h => by
    have ha := diff_value us (t := a) fun p hp => h p (List.mem_cons_of_mem _ (List.mem_append_left _ hp))
    have hb := diff_value us (t := b) fun p hp => h p (List.mem_cons_of_mem _ (List.mem_append_right _ hp))
    have h0 : b.denote (x :: us) ≠ 0 := h b List.mem_cons_self
    show HasDerivAt _ (((a.diff.over b).minus ((a.times b.diff).over (.pow b 2))).denote _) _
    rw [minus_value, over_value, over_value, times_value]
    refine (ha.div hb h0).congr_deriv ?_
    show _ = _ / _ - _ / b.denote (x :: us) ^ 2
    rw [div_sub_div _ _ h0 (pow_ne_zero 2 h0), div_eq_div_iff (pow_ne_zero 2 h0) (mul_ne_zero h0 (pow_ne_zero 2 h0))]
    ring
  | .pow a n, h => by
    show HasDerivAt _ ((((Term.nat n).times (.pow a (n - 1))).times a.diff).denote _) _
    rw [times_value, times_value]
    exact (diff_value us (t := a) h).pow n
  | .fn f a, h => by
    by_cases s : a.still = true
    · show HasDerivAt _ ((Term.fn f a).diff.denote _) _
      rw [diff_still (t := .fn f a) s]
      have e : (fun y => (Term.fn f a).denote (y :: us)) = fun _ => (Term.fn f a).denote (x :: us) := funext fun y => Term.still_value (t := .fn f a) s y x us
      rw [e]; exact hasDerivAt_const _ _
    · have ha := diff_value us (t := a) fun p hp => h p (by unfold poles; split <;> simp [hp])
      show HasDerivAt _ (((f.slope a).times a.diff).denote _) _
      rw [times_value]
      refine HasDerivAt.comp x (f.slope_value fun hf => h a ?_) ha
      unfold poles
      rw [if_pos (by simp [hf, s])]; exact List.mem_cons_self
#qsym_check_axioms Term.diff_value

end QSym.RealTerm
