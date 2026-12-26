import QSym.SlopeTerm
import QSym.EvidentTerm

/-!
The limits of an expression at the ends of the range of its first variable:
at a number where it is continuous, and at infinity. There, functions that
grow at least like a line decide the values of others.
-/
set_option linter.unusedSectionVars false
noncomputable section
namespace QSym.RealTerm
open Set Filter Topology
variable [Values] [Knowledge] [Sound]

/-! Values. -/

/-- A function, where its values at zero and one are numbers. The logarithm of zero is zero in Lean. -/
def Fun.of (f : Fun) : Term → Term
  | .zero => match f with
    | .log | .sqrt | .sin | .sinh | .tanh | .atan | .erf | .erfi | .abs => .zero
    | .exp | .cos | .cosh | .erfc => .one
    | f => .fn f .zero
  | .one => match f with
    | .log => .zero
    | .sqrt | .abs => .one
    | f => .fn f .one
  | a => .fn f a

theorem Fun.of_value (f : Fun) (a : Term) (xs : List ℝ) : (f.of a).denote xs = f.at (a.denote xs) := by
  have origin (k : ℝ → ℝ) : 2 / Real.sqrt Real.pi * (∫ t in (0 : ℝ)..0, k t) = 0 := by rw [intervalIntegral.integral_same, mul_zero]
  cases a with
  | zero =>
    show _ = f.at 0
    cases f with
    | exp => exact Real.exp_zero.symm
    | log => exact Real.log_zero.symm
    | sqrt => exact Real.sqrt_zero.symm
    | sin => exact Real.sin_zero.symm
    | cos => exact Real.cos_zero.symm
    | sinh => exact Real.sinh_zero.symm
    | cosh => exact Real.cosh_zero.symm
    | tanh => exact Real.tanh_zero.symm
    | atan => exact Real.arctan_zero.symm
    | erf => exact (origin _).symm
    | erfc => exact ((congrArg (1 - ·) (origin _)).trans (sub_zero 1)).symm
    | erfi => exact (origin _).symm
    | abs => exact abs_zero.symm
    | pi | power | par | expint | bessel => rfl
  | one =>
    show _ = f.at 1
    cases f with
    | log => exact Real.log_one.symm
    | sqrt => exact Real.sqrt_one.symm
    | abs => exact abs_one.symm
    | _ => rfl
  | _ => cases f <;> rfl

def Term.raised : Term → ℕ → Term
  | .zero, _ + 1 => .zero
  | .one, _ => .one
  | a, n => .pow a n

theorem Term.raised_value (a : Term) (n : ℕ) (xs : List ℝ) : (a.raised n).denote xs = a.denote xs ^ n := by
  unfold Term.raised; split
  · exact (zero_pow (Nat.succ_ne_zero _)).symm
  · exact (one_pow _).symm
  · rfl

/-- At this value of the first variable. -/
def Term.at (t e : Term) : Term := Term.rec (motive := fun _ => Term)
  (zero := .zero) (one := .one) (nat := .nat) (int := .int) (rat := .rat) (atom := fun i => match i with | 0 => e | i + 1 => .atom i)
  (neg := fun _ x => x.negate) (inv := fun _ x => .inv x) (add := fun _ _ x y => x.plus y) (sub := fun _ _ x y => x.minus y) (mul := fun _ _ x y => x.times y) (div := fun _ _ x y => x.over y)
  (pow := fun _ n x => x.raised n) (fn := fun f _ x => f.of x) t

theorem Term.at_value (e t : Term) (us : List ℝ) : (t.at e).denote us = t.denote (e.denote us :: us) := by
  induction t with
  | zero | one | nat | int | rat => rfl
  | atom i => cases i <;> rfl
  | neg a ih => exact (Term.negate_value _ _).trans (congrArg (- ·) ih)
  | inv a ih => exact congrArg (·⁻¹) ih
  | add a b iha ihb => exact (Term.plus_value _ _ _).trans (congrArg₂ (· + ·) iha ihb)
  | sub a b iha ihb => exact (Term.minus_value _ _ _).trans (congrArg₂ (· - ·) iha ihb)
  | mul a b iha ihb => exact (Term.times_value _ _ _).trans (congrArg₂ (· * ·) iha ihb)
  | div a b iha ihb => exact (Term.over_value _ _ _).trans (congrArg₂ (· / ·) iha ihb)
  | pow a n ih => exact (Term.raised_value _ _ _).trans (congrArg (· ^ n) ih)
  | fn f a ih => exact (Fun.of_value _ _ _).trans (congrArg f.at ih)

theorem Term.at_still {t : Term} (h : t.still = true) (e : Term) (us : List ℝ) (x : ℝ) : t.denote (x :: us) = (t.at e).denote us := by
  rw [at_value]; exact Term.still_value h _ _ _

/-! Continuity. -/

/-- These are continuous everywhere. -/
def Fun.smooth : Fun → Bool
  | .log | .expint | .bessel _ => false
  | .power q => decide (0 ≤ q)
  | _ => true

theorem Fun.smooth_value {f : Fun} (h : f.smooth = true) : Continuous f.at := by
  cases f with
  | exp => exact Real.continuous_exp
  | log | expint | bessel => cases h
  | sqrt => exact Real.continuous_sqrt
  | sin => exact Real.continuous_sin
  | cos => exact Real.continuous_cos
  | sinh => exact Real.continuous_sinh
  | cosh => exact Real.continuous_cosh
  | tanh => exact continuous_iff_continuousAt.2 fun x => ((Fun.slope_value .tanh (a := .atom 0) (xs := [x]) fun h => by cases h).continuousAt)
  | atan => exact Real.continuous_arctan
  | erf => exact continuous_iff_continuousAt.2 fun x => ((Fun.slope_value .erf (a := .atom 0) (xs := [x]) fun h => by cases h).continuousAt)
  | erfc => exact continuous_iff_continuousAt.2 fun x => ((Fun.slope_value .erfc (a := .atom 0) (xs := [x]) fun h => by cases h).continuousAt)
  | erfi => exact continuous_iff_continuousAt.2 fun x => ((Fun.slope_value .erfi (a := .atom 0) (xs := [x]) fun h => by cases h).continuousAt)
  | abs => exact continuous_abs
  | pi | par => exact continuous_const
  | power q => exact Real.continuous_rpow_const (by exact_mod_cast of_decide_eq_true h)

/-- What has to be different from zero for continuity. A product `a·log a` is continuous, also where `a` is zero. -/
def Term.breaks : Term → List Term
  | .neg a | .pow a _ => a.breaks
  | .inv a => if a.still then [] else a :: a.breaks
  | .add a b | .sub a b => a.breaks ++ b.breaks
  | .mul a b => if b = .fn .log a then a.breaks else a.breaks ++ b.breaks
  | .div a b => if b.still then a.breaks else b :: (a.breaks ++ b.breaks)
  | .fn f a => if a.still then [] else if f.smooth then a.breaks else a :: a.breaks
  | _ => []

theorem Term.breaks_value (us : List ℝ) {x : ℝ} : ∀ {t : Term}, (∀ p ∈ t.breaks, p.denote (x :: us) ≠ 0) → ContinuousAt (fun y => t.denote (y :: us)) x := by
  have constant : ∀ {t : Term}, t.still = true → ContinuousAt (fun y => t.denote (y :: us)) x := fun {t} h => by
    have e : (fun y => t.denote (y :: us)) = fun _ => t.denote (x :: us) := funext fun y => Term.still_value h y x us
    rw [e]; exact continuousAt_const
  intro t
  induction t with
  | zero | one | nat | int | rat => exact fun _ => continuousAt_const
  | atom i => cases i with
    | zero => exact fun _ => continuousAt_id
    | succ i => exact fun _ => continuousAt_const
  | neg a ih => exact fun h => (ih h).neg
  | pow a n ih => exact fun h => (ih h).pow n
  | inv a ih =>
    intro h; unfold breaks at h
    split_ifs at h with s
    · exact constant (t := .inv a) s
    · exact (ih fun p hp => h p (List.mem_cons_of_mem _ hp)).inv₀ (h a List.mem_cons_self)
  | add a b iha ihb => exact fun h => (iha fun p hp => h p (List.mem_append_left _ hp)).add (ihb fun p hp => h p (List.mem_append_right _ hp))
  | sub a b iha ihb => exact fun h => (iha fun p hp => h p (List.mem_append_left _ hp)).sub (ihb fun p hp => h p (List.mem_append_right _ hp))
  | mul a b iha ihb =>
    intro h; unfold breaks at h
    split_ifs at h with s
    · subst s
      exact ContinuousAt.comp (f := fun y => a.denote (y :: us)) (g := fun z : ℝ => z * Real.log z) Real.continuous_mul_log.continuousAt (iha h)
    · exact (iha fun p hp => h p (List.mem_append_left _ hp)).mul (ihb fun p hp => h p (List.mem_append_right _ hp))
  | div a b iha ihb =>
    intro h; unfold breaks at h
    split_ifs at h with s
    · have e : (fun y => (Term.div a b).denote (y :: us)) = fun y => a.denote (y :: us) / b.denote (x :: us) := funext fun y => congrArg (a.denote (y :: us) / ·) (Term.still_value s y x us)
      rw [e]; exact (iha h).div_const _
    · exact (iha fun p hp => h p (List.mem_cons_of_mem _ (List.mem_append_left _ hp))).div (ihb fun p hp => h p (List.mem_cons_of_mem _ (List.mem_append_right _ hp))) (h b List.mem_cons_self)
  | fn f a ih =>
    intro h; unfold breaks at h
    split_ifs at h with s m
    · exact constant (t := .fn f a) s
    · exact ContinuousAt.comp (f := fun y => a.denote (y :: us)) (Fun.smooth_value m).continuousAt (ih h)
    · have p : f.pointed = true := by cases f <;> first | rfl | exact absurd rfl m
      exact ContinuousAt.comp (f := fun y => a.denote (y :: us)) (f.slope_value (a := a) (xs := x :: us) fun _ => h a List.mem_cons_self).continuousAt (ih fun q hq => h q (List.mem_cons_of_mem _ hq))
#qsym_check_axioms Term.breaks_value

/-! Growth at infinity. -/

/-- The filter of an infinite end. -/
def far (up : Bool) : Filter ℝ := if up then atTop else atBot

theorem far_abs (up : Bool) : Tendsto (fun x : ℝ => |x|) (far up) atTop := by
  cases up
  · exact tendsto_abs_atBot_atTop
  · exact tendsto_abs_atTop_atTop

/-- At least as large as a rising line in `|x|`. -/
def Rises (l : Filter ℝ) (f : ℝ → ℝ) : Prop := ∃ c > 0, ∃ d, ∀ᶠ x in l, c * |x| - d ≤ f x
/-- At most as large as a power of `1 + |x|`. -/
def Tempered (l : Filter ℝ) (f : ℝ → ℝ) : Prop := ∃ C ≥ 0, ∃ n : ℕ, ∀ᶠ x in l, |f x| ≤ C * (1 + |x|) ^ n
/-- Smaller than an exponential function of `-|x|`. -/
def Fades (l : Filter ℝ) (f : ℝ → ℝ) : Prop := ∃ c > 0, ∃ C ≥ 0, ∃ n : ℕ, ∀ᶠ x in l, |f x| ≤ C * (1 + |x|) ^ n * Real.exp (-c * |x|)

section
variable {l : Filter ℝ} {f g : ℝ → ℝ}

theorem Rises.add (hf : Rises l f) (hg : Rises l g) : Rises l fun x => f x + g x := by
  obtain ⟨c, hc, d, h⟩ := hf
  obtain ⟨c', hc', d', h'⟩ := hg
  exact ⟨c + c', add_pos hc hc', d + d', (h.and h').mono fun x hx => by have := hx.1; have := hx.2; dsimp only; linarith [add_mul c c' |x|]⟩
theorem Rises.add_const (hf : Rises l f) (k : ℝ) : Rises l fun x => f x + k := by
  obtain ⟨c, hc, d, h⟩ := hf
  exact ⟨c, hc, d - k, h.mono fun x hx => by dsimp only; linarith⟩
theorem Rises.scale (hf : Rises l f) {k : ℝ} (hk : 0 < k) : Rises l fun x => k * f x := by
  obtain ⟨c, hc, d, h⟩ := hf
  exact ⟨k * c, mul_pos hk hc, k * d, h.mono fun x hx => by have := mul_le_mul_of_nonneg_left hx hk.le; dsimp only; linarith [mul_assoc k c |x|, mul_sub k (c * |x|) d]⟩
theorem Rises.tendsto (hf : Rises l f) (hl : Tendsto (fun x : ℝ => |x|) l atTop) : Tendsto f l atTop := by
  obtain ⟨c, hc, d, h⟩ := hf
  exact tendsto_atTop_mono' l h (tendsto_atTop_add_const_right l (-d) (hl.const_mul_atTop hc))
theorem Rises.pow (hf : Rises l f) (hl : Tendsto (fun x : ℝ => |x|) l atTop) {n : ℕ} (hn : n ≠ 0) : Rises l fun x => f x ^ n := by
  have one := (hf.tendsto hl).eventually_ge_atTop 1
  obtain ⟨c, hc, d, h⟩ := hf
  exact ⟨c, hc, d, (h.and one).mono fun x hx => hx.1.trans (le_self_pow₀ hx.2 hn)⟩

theorem Tempered.of_le {C : ℝ} (h : ∀ x, |f x| ≤ C) : Tempered l f :=
  ⟨max C 0, le_max_right _ _, 0, Eventually.of_forall fun x => by rw [pow_zero, mul_one]; exact (h x).trans (le_max_left _ _)⟩
private theorem one_le (x : ℝ) : 1 ≤ 1 + |x| := by linarith [abs_nonneg x]
theorem Tempered.add (hf : Tempered l f) (hg : Tempered l g) : Tempered l fun x => f x + g x := by
  obtain ⟨C, hC, n, h⟩ := hf
  obtain ⟨D, hD, m, h'⟩ := hg
  refine ⟨C + D, add_nonneg hC hD, max n m, (h.and h').mono fun x hx => (abs_add _ _).trans ?_⟩
  rw [add_mul]
  exact add_le_add (hx.1.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (one_le x) (le_max_left _ _)) hC))
    (hx.2.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (one_le x) (le_max_right _ _)) hD))
theorem Tempered.neg (hf : Tempered l f) : Tempered l fun x => -f x := by
  obtain ⟨C, hC, n, h⟩ := hf; exact ⟨C, hC, n, h.mono fun x hx => by rw [abs_neg]; exact hx⟩
theorem Tempered.mul (hf : Tempered l f) (hg : Tempered l g) : Tempered l fun x => f x * g x := by
  obtain ⟨C, hC, n, h⟩ := hf
  obtain ⟨D, hD, m, h'⟩ := hg
  refine ⟨C * D, mul_nonneg hC hD, n + m, (h.and h').mono fun x hx => ?_⟩
  rw [abs_mul, pow_add, mul_mul_mul_comm]
  exact mul_le_mul hx.1 hx.2 (abs_nonneg _) (mul_nonneg hC (pow_nonneg (by linarith [abs_nonneg x]) _))
theorem Tempered.pow (hf : Tempered l f) : ∀ n : ℕ, Tempered l fun x => f x ^ n
  | 0 => .of_le (C := 1) fun x => by simp
  | n + 1 => by simpa only [pow_succ] using (hf.pow n).mul hf

theorem Fades.mul (hf : Tempered l f) (hg : Fades l g) : Fades l fun x => f x * g x := by
  obtain ⟨C, hC, n, h⟩ := hf
  obtain ⟨c, hc, D, hD, m, h'⟩ := hg
  refine ⟨c, hc, C * D, mul_nonneg hC hD, n + m, (h.and h').mono fun x hx => ?_⟩
  rw [abs_mul, pow_add, mul_mul_mul_comm, mul_assoc]
  exact mul_le_mul hx.1 hx.2 (abs_nonneg _) (mul_nonneg hC (pow_nonneg (by linarith [abs_nonneg x]) _))
theorem Fades.neg (hf : Fades l f) : Fades l fun x => -f x := by
  obtain ⟨c, hc, C, hC, n, h⟩ := hf; exact ⟨c, hc, C, hC, n, h.mono fun x hx => by rw [abs_neg]; exact hx⟩
theorem Fades.add (hf : Fades l f) (hg : Fades l g) : Fades l fun x => f x + g x := by
  obtain ⟨c, hc, C, hC, n, h⟩ := hf
  obtain ⟨c', hc', D, hD, m, h'⟩ := hg
  refine ⟨min c c', lt_min hc hc', C + D, add_nonneg hC hD, max n m, (h.and h').mono fun x hx => (abs_add _ _).trans ?_⟩
  have p : 0 ≤ 1 + |x| := by linarith [abs_nonneg x]
  have e : ∀ {a : ℝ}, min c c' ≤ a → Real.exp (-a * |x|) ≤ Real.exp (-min c c' * |x|) := fun ha =>
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (neg_le_neg ha) (abs_nonneg x))
  rw [add_mul, add_mul]
  exact add_le_add (hx.1.trans (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (one_le x) (le_max_left _ _)) hC) (e (min_le_left _ _)) (Real.exp_pos _).le (mul_nonneg hC (pow_nonneg p _))))
    (hx.2.trans (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (one_le x) (le_max_right _ _)) hD) (e (min_le_right _ _)) (Real.exp_pos _).le (mul_nonneg hD (pow_nonneg p _))))
theorem Fades.exp (hf : Rises l fun x => -f x) : Fades l fun x => Real.exp (f x) := by
  obtain ⟨c, hc, d, h⟩ := hf
  refine ⟨c, hc, Real.exp d, (Real.exp_pos _).le, 0, h.mono fun x hx => ?_⟩
  rw [abs_of_pos (Real.exp_pos _), pow_zero, mul_one, ← Real.exp_add]
  exact Real.exp_le_exp.2 (by dsimp only at hx; linarith [neg_mul c |x|])
theorem Fades.tendsto (hf : Fades l f) (hl : Tendsto (fun x : ℝ => |x|) l atTop) : Tendsto f l (𝓝 0) := by
  obtain ⟨c, hc, C, -, n, h⟩ := hf
  have t : Tendsto (fun y : ℝ => C * (1 + y) ^ n * Real.exp (-c * y)) atTop (𝓝 0) := by
    have a := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (n : ℝ) c hc
    have b := (a.comp (tendsto_atTop_add_const_left atTop (1 : ℝ) tendsto_id)).const_mul (C * Real.exp c)
    rw [mul_zero] at b
    refine b.congr fun y => ?_
    show C * Real.exp c * ((1 + y) ^ (n : ℝ) * Real.exp (-c * (1 + y))) = _
    have e : Real.exp c * Real.exp (-c * (1 + y)) = Real.exp (-c * y) := by rw [← Real.exp_add]; congr 1; ring
    rw [Real.rpow_natCast, ← e]; ring
  exact squeeze_zero_norm' h (t.comp hl)
end
#qsym_check_axioms Fades.tendsto

/-- Whether an expression rises (`true`) or falls (`false`) at least like a line. -/
def Term.steep (up : Bool) (hs : List Fact) : Term → Option Bool
  | .atom 0 => some up
  | .neg a => (a.steep up hs).map (! ·)
  | .add a b => if b.still then a.steep up hs else if a.still then b.steep up hs else
      if a.steep up hs = b.steep up hs then a.steep up hs else none
  | .sub a b => if b.still then a.steep up hs else if a.still then (b.steep up hs).map (! ·) else
      if a.steep up hs = (b.steep up hs).map (! ·) then a.steep up hs else none
  | .mul a b =>
    if a.still then (if (a.at .zero).evident hs .above then b.steep up hs else if (a.at .zero).negate.evident hs .above then (b.steep up hs).map (! ·) else none)
    else if b.still then (if (b.at .zero).evident hs .above then a.steep up hs else if (b.at .zero).negate.evident hs .above then (a.steep up hs).map (! ·) else none)
    else none
  | .div a b => if b.still then (if (b.at .zero).evident hs .above then a.steep up hs else if (b.at .zero).negate.evident hs .above then (a.steep up hs).map (! ·) else none) else none
  | .pow a n => if n = 0 then none else (a.steep up hs).map fun r => r || decide (n % 2 = 0)
  | .fn .abs a => (a.steep up hs).map fun _ => true
  | _ => none

/-- What this means for a function. -/
def Steep (l : Filter ℝ) (b : Bool) (f : ℝ → ℝ) : Prop := Rises l fun x => if b then f x else -f x

private theorem steep_not {l : Filter ℝ} {b : Bool} {f : ℝ → ℝ} (h : Steep l b f) : Steep l (!b) fun x => -f x := by
  cases b
  · exact h
  · show Rises l fun x => - -f x
    simpa only [neg_neg] using h

private theorem steep_scale {l : Filter ℝ} {b : Bool} {f : ℝ → ℝ} (h : Steep l b f) {k : ℝ} (hk : 0 < k) : Steep l b fun x => k * f x := by
  cases b
  · show Rises l fun x => -(k * f x)
    simpa only [Bool.false_eq_true, if_false, mul_neg] using Rises.scale h hk
  · exact Rises.scale h hk

private theorem steep_const {l : Filter ℝ} {b : Bool} {f : ℝ → ℝ} (h : Steep l b f) (k : ℝ) : Steep l b fun x => f x + k := by
  cases b
  · show Rises l fun x => -(f x + k)
    simpa only [neg_add] using Rises.add_const h (-k)
  · exact Rises.add_const h k

private theorem steep_add {l : Filter ℝ} {b : Bool} {f g : ℝ → ℝ} (h : Steep l b f) (h' : Steep l b g) : Steep l b fun x => f x + g x := by
  cases b
  · show Rises l fun x => -(f x + g x)
    simpa only [neg_add] using Rises.add h h'
  · exact Rises.add h h'

/-- A factor with a known sign. -/
private theorem steep_times {l : Filter ℝ} {hs : List Fact} {us : List ℝ} (h : ∀ f ∈ hs, Fact.holds us f) {k : Term} {o : Option Bool} {f : ℝ → ℝ} {r : Bool}
    (ho : ∀ b, o = some b → Steep l b f)
    (e : (if k.evident hs .above then o else if k.negate.evident hs .above then o.map (! ·) else none) = some r) : Steep l r fun x => k.denote us * f x := by
  split_ifs at e with p q
  · exact steep_scale (ho r e) (Term.evident_spec h p)
  · obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.1 e
    have n : 0 < -k.denote us := by have := Term.evident_spec (g := .above) h q; rwa [show Bound.above.says (k.negate.denote us) = (0 < k.negate.denote us) from rfl, Term.negate_value] at this
    have s := steep_not (steep_scale (ho b hb) n)
    simpa only [neg_mul, neg_neg] using s

theorem Term.steep_value {up : Bool} {hs : List Fact} {us : List ℝ} (h : ∀ f ∈ hs, Fact.holds us f) : ∀ {t : Term} {b : Bool}, t.steep up hs = some b →
    Steep (far up) b fun x => t.denote (x :: us) := by
  have fixed : ∀ {t : Term}, t.still = true → (fun x => t.denote (x :: us)) = fun _ => (t.at .zero).denote us := fun s => funext fun x => Term.at_still s _ _ _
  intro t
  induction t with
  | atom i => cases i with
    | zero =>
      intro b e; cases e
      cases up
      · exact ⟨1, one_pos, 0, (eventually_le_atBot 0).mono fun x hx => by show 1 * |x| - 0 ≤ -x; rw [abs_of_nonpos hx]; linarith⟩
      · exact ⟨1, one_pos, 0, (eventually_ge_atTop 0).mono fun x hx => by show 1 * |x| - 0 ≤ x; rw [abs_of_nonneg hx]; linarith⟩
    | succ i => intro b e; cases e
  | zero | one | nat | int | rat => intro b e; cases e
  | inv a _ => intro b e; cases e
  | neg a ih =>
    intro b e
    obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.1 e
    exact steep_not (ih hc)
  | add a b iha ihb =>
    intro r e; unfold steep at e
    split_ifs at e with s1 s2 s3
    · have := steep_const (iha e) ((b.at .zero).denote us)
      have f := congrFun (fixed s1)
      show Steep _ _ fun x => a.denote (x :: us) + b.denote (x :: us)
      simpa only [f] using this
    · have := steep_const (ihb e) ((a.at .zero).denote us)
      have f := congrFun (fixed s2)
      show Steep _ _ fun x => a.denote (x :: us) + b.denote (x :: us)
      simpa only [f, add_comm] using this
    · exact steep_add (iha e) (ihb (s3 ▸ e))
  | sub a b iha ihb =>
    intro r e; unfold steep at e
    split_ifs at e with s1 s2 s3
    · have := steep_const (iha e) (-(b.at .zero).denote us)
      have f := congrFun (fixed s1)
      show Steep _ _ fun x => a.denote (x :: us) - b.denote (x :: us)
      simpa only [f, sub_eq_add_neg] using this
    · obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.1 e
      have := steep_const (steep_not (ihb hc)) ((a.at .zero).denote us)
      have f := congrFun (fixed s2)
      show Steep _ _ fun x => a.denote (x :: us) - b.denote (x :: us)
      simpa only [f, sub_eq_add_neg, add_comm] using this
    · have e' := s3 ▸ e
      obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.1 e'
      have := steep_add (iha e) (steep_not (ihb hc))
      show Steep _ _ fun x => a.denote (x :: us) - b.denote (x :: us)
      simpa only [sub_eq_add_neg] using this
  | mul a b iha ihb =>
    intro r e; unfold steep at e
    show Steep _ _ fun x => a.denote (x :: us) * b.denote (x :: us)
    split at e
    · rename_i s
      have f := congrFun (fixed s)
      simpa only [f] using steep_times h (fun _ => ihb) e
    · split at e
      · rename_i s
        have f := congrFun (fixed s)
        simpa only [f, mul_comm] using steep_times h (fun _ => iha) e
      · cases e
  | div a b iha _ =>
    intro r e; unfold steep at e
    show Steep _ _ fun x => a.denote (x :: us) / b.denote (x :: us)
    split at e
    · rename_i s
      have f := congrFun (fixed s)
      simp only [f, div_eq_mul_inv, mul_comm (a.denote _)]
      split_ifs at e with p q
      · exact steep_scale (iha e) (inv_pos.2 (Term.evident_spec h p))
      · obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.1 e
        have n : 0 < -(b.at .zero).denote us := by
          have := Term.evident_spec (g := .above) h q
          rwa [show Bound.above.says ((b.at .zero).negate.denote us) = (0 < (b.at .zero).negate.denote us) from rfl, Term.negate_value] at this
        have t := steep_not (steep_scale (iha hc) (inv_pos.2 n))
        simpa only [inv_neg, neg_mul, neg_neg] using t
    · cases e
  | pow a n ih =>
    intro r e; unfold steep at e
    split_ifs at e with n0
    obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.1 e
    have hl := far_abs up
    cases b with
    | true => exact (show Rises _ _ from ih hb).pow hl n0
    | false =>
      have p := Rises.pow (show Rises _ _ from ih hb) hl n0
      simp only [Bool.false_eq_true, if_false] at p
      by_cases ev : n % 2 = 0
      · rw [Bool.false_or, decide_eq_true ev]
        show Rises _ fun x => a.denote (x :: us) ^ n
        simpa only [(Nat.even_iff.2 ev).neg_pow] using p
      · rw [Bool.false_or, decide_eq_false ev]
        show Rises _ fun x => -a.denote (x :: us) ^ n
        simpa only [(Nat.odd_iff.2 (by omega : n % 2 = 1)).neg_pow] using p
  | fn f a ih =>
    intro r e
    cases f with
    | abs =>
      obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.1 e
      obtain ⟨c, hc, d, hd⟩ := ih hb
      refine ⟨c, hc, d, hd.mono fun x hx => hx.trans ?_⟩
      show (if b = true then a.denote (x :: us) else -a.denote (x :: us)) ≤ |a.denote (x :: us)|
      split
      · exact le_abs_self _
      · exact neg_le_abs _
    | _ => cases e
#qsym_check_axioms Term.steep_value

/-- Bounded functions. -/
def Fun.flat : Fun → Bool
  | .sin | .cos | .tanh | .atan | .erf | .erfc | .pi | .par _ => true
  | _ => false

theorem Fun.flat_value {f : Fun} (h : f.flat = true) : ∃ C, ∀ x, |f.at x| ≤ C := by
  have erf : ∀ x, |Functions.erfR.value x| ≤ 1 := Distribution.StepSource.erf_abs_le
  cases f with
  | sin => exact ⟨1, Real.abs_sin_le_one⟩
  | cos => exact ⟨1, Real.abs_cos_le_one⟩
  | tanh => exact ⟨1, fun x => by
      show |Real.tanh x| ≤ 1
      rw [Real.tanh_eq_sinh_div_cosh, abs_div, abs_of_pos (Real.cosh_pos x), div_le_one (Real.cosh_pos x), abs_le]
      constructor
      · linarith [Real.cosh_add_sinh x, Real.exp_pos x]
      · linarith [Real.cosh_sub_sinh x, Real.exp_pos (-x)]⟩
  | atan => exact ⟨Real.pi / 2, fun x => abs_le.2 ⟨by have := Real.neg_pi_div_two_lt_arctan x; show _ ≤ Real.arctan x; linarith, (Real.arctan_lt_pi_div_two x).le⟩⟩
  | erf => exact ⟨1, erf⟩
  | erfc => exact ⟨2, fun x => by have := abs_le.1 (erf x); show |1 - Functions.erfR.value x| ≤ 2; rw [abs_le]; constructor <;> linarith [this.1, this.2]⟩
  | pi => exact ⟨|Real.pi|, fun _ => le_rfl⟩
  | par i => exact ⟨|Values.value i|, fun _ => le_rfl⟩
  | _ => cases h

/-- At most as large as a polynomial. -/
def Term.tempered (t : Term) : Bool := t.still || match t with
  | .atom _ => true
  | .neg a | .pow a _ => a.tempered
  | .add a b | .sub a b | .mul a b => a.tempered && b.tempered
  | .div a b => a.tempered && b.still
  | .fn f _ => f.flat
  | _ => false

theorem Term.tempered_value {l : Filter ℝ} {us : List ℝ} {t : Term} (h : t.tempered = true) : Tempered l fun x => t.denote (x :: us) := by
  have constant : ∀ {t : Term}, t.still = true → Tempered l fun x => t.denote (x :: us) := fun {t} s =>
    .of_le (C := |t.denote (0 :: us)|) fun x => by rw [Term.still_value s x 0]
  induction t with
  | zero | one | nat | int | rat => exact constant rfl
  | atom i => cases i with
    | zero => exact ⟨1, zero_le_one, 1, Eventually.of_forall fun x => by rw [pow_one, one_mul]; show |x| ≤ _; linarith⟩
    | succ i => exact constant rfl
  | neg a ih => unfold tempered at h; exact (Bool.or_eq_true_iff.1 h).elim constant fun h => (ih h).neg
  | pow a n ih => unfold tempered at h; exact (Bool.or_eq_true_iff.1 h).elim constant fun h => (ih h).pow n
  | inv a _ => unfold tempered at h; exact (Bool.or_eq_true_iff.1 h).elim constant fun h => by cases h
  | add a b iha ihb => unfold tempered at h; exact (Bool.or_eq_true_iff.1 h).elim constant fun h => (iha (Bool.and_eq_true_iff.1 h).1).add (ihb (Bool.and_eq_true_iff.1 h).2)
  | sub a b iha ihb =>
    unfold tempered at h
    refine (Bool.or_eq_true_iff.1 h).elim constant fun h => ?_
    show Tempered l fun x => a.denote (x :: us) - b.denote (x :: us)
    simpa only [sub_eq_add_neg] using (iha (Bool.and_eq_true_iff.1 h).1).add (ihb (Bool.and_eq_true_iff.1 h).2).neg
  | mul a b iha ihb => unfold tempered at h; exact (Bool.or_eq_true_iff.1 h).elim constant fun h => (iha (Bool.and_eq_true_iff.1 h).1).mul (ihb (Bool.and_eq_true_iff.1 h).2)
  | div a b iha _ =>
    unfold tempered at h
    refine (Bool.or_eq_true_iff.1 h).elim constant fun h => ?_
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h
    show Tempered l fun x => a.denote (x :: us) / b.denote (x :: us)
    have c : Tempered l fun x => (b.denote (x :: us))⁻¹ := .of_le (C := |(b.denote (0 :: us))⁻¹|) fun x => by rw [Term.still_value h2 x 0]
    simpa only [div_eq_mul_inv] using (iha h1).mul c
  | fn f a _ =>
    unfold tempered at h
    refine (Bool.or_eq_true_iff.1 h).elim constant fun h => ?_
    obtain ⟨C, hC⟩ := Fun.flat_value h
    exact .of_le fun x => hC _

/-- Vanishes at infinity, also beside a polynomial. -/
def Term.fades (up : Bool) (hs : List Fact) : Term → Bool
  | .neg a => a.fades up hs
  | .add a b | .sub a b => a.fades up hs && b.fades up hs
  | .mul a b => (a.tempered && b.fades up hs) || (a.fades up hs && b.tempered)
  | .div a b => a.fades up hs && b.still
  | .fn .exp a => decide (a.steep up hs = some false)
  | _ => false

theorem Term.fades_value {up : Bool} {hs : List Fact} {us : List ℝ} (h : ∀ f ∈ hs, Fact.holds us f) : ∀ {t : Term}, t.fades up hs = true → Fades (far up) fun x => t.denote (x :: us)
  | .neg a, e => (fades_value h (t := a) e).neg
  | .add a b, e => (fades_value h (t := a) (Bool.and_eq_true_iff.1 e).1).add (fades_value h (t := b) (Bool.and_eq_true_iff.1 e).2)
  | .sub a b, e => by
    show Fades _ fun x => a.denote (x :: us) - b.denote (x :: us)
    simpa only [sub_eq_add_neg] using (fades_value h (t := a) (Bool.and_eq_true_iff.1 e).1).add (fades_value h (t := b) (Bool.and_eq_true_iff.1 e).2).neg
  | .mul a b, e => by
    rcases Bool.or_eq_true_iff.1 e with e | e
    · exact Fades.mul (Term.tempered_value (Bool.and_eq_true_iff.1 e).1) (fades_value h (t := b) (Bool.and_eq_true_iff.1 e).2)
    · show Fades _ fun x => a.denote (x :: us) * b.denote (x :: us)
      simpa only [mul_comm] using Fades.mul (Term.tempered_value (l := far up) (us := us) (t := b) (Bool.and_eq_true_iff.1 e).2) (fades_value h (t := a) (Bool.and_eq_true_iff.1 e).1)
  | .div a b, e => by
    obtain ⟨e1, e2⟩ := Bool.and_eq_true_iff.1 e
    have c : Tempered (far up) fun x => (b.denote (x :: us))⁻¹ := .of_le (C := |(b.denote (0 :: us))⁻¹|) fun x => by rw [Term.still_value e2 x 0]
    show Fades _ fun x => a.denote (x :: us) / b.denote (x :: us)
    simpa only [div_eq_mul_inv, mul_comm] using Fades.mul c (fades_value h (t := a) e1)
  | .fn .exp a, e => Fades.exp (show Rises _ _ from Term.steep_value h (of_decide_eq_true e))

/-- The limit of a function at infinity, or of the inverse. -/
def Fun.end (f : Fun) (b : Bool) : Option Term := match f, b with
  | .exp, false | .erfc, true | .expint, true | .bessel _, true => some .zero
  | .erf, true | .tanh, true => some .one
  | .erf, false | .tanh, false => some (.neg .one)
  | .erfc, false => some (.nat 2)
  | .atan, true => some (.div (.fn .pi .zero) (.nat 2))
  | .atan, false => some (.neg (.div (.fn .pi .zero) (.nat 2)))
  | _, _ => none

private theorem tanh_atTop : Tendsto Real.tanh atTop (𝓝 1) := by
  have e : ∀ x, 1 - 2 * Real.exp (-(2 * x)) ≤ Real.tanh x := fun x => by
    rw [Real.tanh_eq_sinh_div_cosh, le_div_iff₀ (Real.cosh_pos x), Real.sinh_eq, Real.cosh_eq]
    have p := Real.exp_pos x
    have q := Real.exp_pos (-x)
    have r : Real.exp (-(2 * x)) * Real.exp x = Real.exp (-x) := by rw [← Real.exp_add]; congr 1; ring
    have s := mul_pos (Real.exp_pos (-(2 * x))) q
    nlinarith
  have u : ∀ x, Real.tanh x ≤ 1 := fun x => by
    rw [Real.tanh_eq_sinh_div_cosh, div_le_one (Real.cosh_pos x)]
    linarith [Real.cosh_sub_sinh x, Real.exp_pos (-x)]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le ?_ tendsto_const_nhds e u
  have t : Tendsto (fun x : ℝ => Real.exp (-(2 * x))) atTop (𝓝 0) := Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop two_pos)
  simpa using (t.const_mul 2).const_sub 1

theorem Fun.end_value {f : Fun} {b : Bool} {v : Term} (h : f.end b = some v) (us : List ℝ) : Tendsto f.at (if b then atTop else atBot) (𝓝 (v.denote us)) := by
  cases f <;> cases b <;> simp only [Fun.end, reduceCtorEq, Option.some.injEq] at h <;> subst h
  · exact Real.tendsto_exp_atBot
  · have := (tanh_atTop.comp tendsto_neg_atBot_atTop).neg
    exact this.congr fun x => by show -Real.tanh (-x) = _; rw [Real.tanh_neg, neg_neg]; rfl
  · exact tanh_atTop
  · exact Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds
  · exact Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds
  · exact Distribution.StepSource.erf_tendsto_atBot
  · exact Distribution.StepSource.erf_tendsto_atTop
  · have := Distribution.StepSource.erfc_tendsto_atBot
    exact this.trans_eq (by show 𝓝 (2 : ℝ) = 𝓝 ((2 : ℕ) : ℝ); norm_num)
  · exact FunctionOrder.erfc_tendsto_atTop
  · exact Special.expint_tendsto
  · exact Special.besselK_tendsto _

/-- Whether an expression grows (`true`) or falls (`false`) beyond all bounds, perhaps only like a root or a logarithm. -/
def Term.escapes (up : Bool) (hs : List Fact) (t : Term) : Option Bool := if (t.steep up hs).isSome then t.steep up hs else match t with
  | .fn .log a => (a.steep up hs).map fun _ => true
  | .fn .sqrt a => if a.escapes up hs = some true then some true else none
  | .neg a => (a.escapes up hs).map (! ·)
  | .add a b => if b.still then a.escapes up hs else if a.still then b.escapes up hs else
      if a.escapes up hs = b.escapes up hs then a.escapes up hs else none
  | .sub a b => if b.still then a.escapes up hs else if a.still then (b.escapes up hs).map (! ·) else
      if a.escapes up hs = (b.escapes up hs).map (! ·) then a.escapes up hs else none
  | .mul a b =>
    if a.still then (if (a.at .zero).evident hs .above then b.escapes up hs else if (a.at .zero).negate.evident hs .above then (b.escapes up hs).map (! ·) else none)
    else if b.still then (if (b.at .zero).evident hs .above then a.escapes up hs else if (b.at .zero).negate.evident hs .above then (a.escapes up hs).map (! ·) else none)
    else none
  | .div a b => if b.still then (if (b.at .zero).evident hs .above then a.escapes up hs else if (b.at .zero).negate.evident hs .above then (a.escapes up hs).map (! ·) else none) else none
  | _ => none

/-- What this means for a function. -/
def Leaves (l : Filter ℝ) (b : Bool) (f : ℝ → ℝ) : Prop := Tendsto f l (if b then atTop else atBot)

private theorem leaves_not {l : Filter ℝ} {b : Bool} {f : ℝ → ℝ} (h : Leaves l b f) : Leaves l (!b) fun x => -f x := by
  cases b
  · exact tendsto_neg_atBot_atTop.comp h
  · exact tendsto_neg_atTop_atBot.comp h
private theorem leaves_const {l : Filter ℝ} {b : Bool} {f : ℝ → ℝ} (h : Leaves l b f) (k : ℝ) : Leaves l b fun x => f x + k := by
  cases b
  · exact tendsto_atBot_add_const_right l k h
  · exact tendsto_atTop_add_const_right l k h
private theorem leaves_scale {l : Filter ℝ} {b : Bool} {f : ℝ → ℝ} (h : Leaves l b f) {k : ℝ} (hk : 0 < k) : Leaves l b fun x => k * f x := by
  cases b
  · exact Tendsto.const_mul_atBot hk h
  · exact Tendsto.const_mul_atTop hk h
private theorem leaves_add {l : Filter ℝ} {b : Bool} {f g : ℝ → ℝ} (h : Leaves l b f) (h' : Leaves l b g) : Leaves l b fun x => f x + g x := by
  cases b
  · exact h.atBot_add_atBot h'
  · exact h.atTop_add_atTop h'
private theorem leaves_times {l : Filter ℝ} {hs : List Fact} {us : List ℝ} (h : ∀ f ∈ hs, Fact.holds us f) {k : Term} {o : Option Bool} {f : ℝ → ℝ} {r : Bool}
    (ho : ∀ b, o = some b → Leaves l b f)
    (e : (if k.evident hs .above then o else if k.negate.evident hs .above then o.map (! ·) else none) = some r) : Leaves l r fun x => k.denote us * f x := by
  split_ifs at e with p q
  · exact leaves_scale (ho r e) (Term.evident_spec h p)
  · obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.1 e
    have n : 0 < -k.denote us := by have := Term.evident_spec (g := .above) h q; rwa [show Bound.above.says (k.negate.denote us) = (0 < k.negate.denote us) from rfl, Term.negate_value] at this
    have s := leaves_not (leaves_scale (ho b hb) n)
    simpa only [neg_mul, neg_neg] using s

theorem Steep.leaves {up b : Bool} {f : ℝ → ℝ} (s : Steep (far up) b f) : Leaves (far up) b f := by
  have := Rises.tendsto s (far_abs up)
  cases b
  · exact (tendsto_neg_atTop_atBot.comp this).congr fun x => neg_neg _
  · exact this

theorem Term.escapes_value {up : Bool} {hs : List Fact} {us : List ℝ} (h : ∀ f ∈ hs, Fact.holds us f) : ∀ {t : Term} {b : Bool}, t.escapes up hs = some b →
    Leaves (far up) b fun x => t.denote (x :: us) := by
  have fixed : ∀ {t : Term}, t.still = true → (fun x => t.denote (x :: us)) = fun _ => (t.at .zero).denote us := fun s => funext fun x => Term.at_still s _ _ _
  have quick : ∀ {t : Term} {b : Bool}, t.steep up hs = some b → Leaves (far up) b fun x => t.denote (x :: us) := fun k => (Term.steep_value h k).leaves
  intro t
  induction t with
  | zero | one | nat | int | rat | inv | pow | atom =>
    intro b e; unfold escapes at e
    split at e
    · exact quick e
    · cases e
  | neg a ih =>
    intro b e; unfold escapes at e
    split at e
    · exact quick e
    · obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.1 e
      exact leaves_not (ih hc)
  | add a b iha ihb =>
    intro r e; unfold escapes at e
    split at e
    · exact quick e
    · dsimp only at e
      show Leaves _ _ fun x => a.denote (x :: us) + b.denote (x :: us)
      split_ifs at e with s1 s2 s3
      · simpa only [congrFun (fixed s1)] using leaves_const (iha e) ((b.at .zero).denote us)
      · simpa only [congrFun (fixed s2), add_comm] using leaves_const (ihb e) ((a.at .zero).denote us)
      · exact leaves_add (iha e) (ihb (s3 ▸ e))
  | sub a b iha ihb =>
    intro r e; unfold escapes at e
    split at e
    · exact quick e
    · dsimp only at e
      show Leaves _ _ fun x => a.denote (x :: us) - b.denote (x :: us)
      split_ifs at e with s1 s2 s3
      · simpa only [congrFun (fixed s1), sub_eq_add_neg] using leaves_const (iha e) (-(b.at .zero).denote us)
      · obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.1 e
        simpa only [congrFun (fixed s2), sub_eq_add_neg, add_comm] using leaves_const (leaves_not (ihb hc)) ((a.at .zero).denote us)
      · obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.1 (s3 ▸ e)
        simpa only [sub_eq_add_neg] using leaves_add (iha e) (leaves_not (ihb hc))
  | mul a b iha ihb =>
    intro r e; unfold escapes at e
    split at e
    · exact quick e
    · dsimp only at e
      show Leaves _ _ fun x => a.denote (x :: us) * b.denote (x :: us)
      split at e
      · rename_i s; simpa only [congrFun (fixed s)] using leaves_times h (fun _ => ihb) e
      · split at e
        · rename_i s; simpa only [congrFun (fixed s), mul_comm] using leaves_times h (fun _ => iha) e
        · cases e
  | div a b iha _ =>
    intro r e; unfold escapes at e
    split at e
    · exact quick e
    · dsimp only at e
      show Leaves _ _ fun x => a.denote (x :: us) / b.denote (x :: us)
      split at e
      · rename_i s
        simp only [congrFun (fixed s), div_eq_mul_inv, mul_comm (a.denote _)]
        split_ifs at e with p q
        · exact leaves_scale (iha e) (inv_pos.2 (Term.evident_spec h p))
        · obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.1 e
          have n : 0 < -(b.at .zero).denote us := by
            have := Term.evident_spec (g := .above) h q
            rwa [show Bound.above.says ((b.at .zero).negate.denote us) = (0 < (b.at .zero).negate.denote us) from rfl, Term.negate_value] at this
          have t := leaves_not (leaves_scale (iha hc) (inv_pos.2 n))
          simpa only [inv_neg, neg_mul, neg_neg] using t
      · cases e
  | fn f a ih =>
    intro r e; unfold escapes at e
    split at e
    · exact quick e
    · cases f with
      | sqrt =>
        dsimp only at e
        split_ifs at e with s
        cases e
        exact (tendsto_atTop.2 fun b => (eventually_ge_atTop (b ^ 2)).mono fun x hx => Real.le_sqrt_of_sq_le hx).comp (ih s)
      | log =>
        obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.1 e
        have t := (Term.steep_value h hb).leaves
        cases b
        · exact (Real.tendsto_log_atTop.comp (tendsto_neg_atBot_atTop.comp t)).congr fun x => Real.log_neg_eq_log _
        · exact Real.tendsto_log_atTop.comp t
      | _ => cases e
#qsym_check_axioms Term.escapes_value

/-- The limit of an expression at infinity, as far as it is found. A product `a·log a` is continuous. -/
def Term.limit (up : Bool) (hs : List Fact) (t : Term) : Option Term :=
  if t.still then some (t.at .zero) else if t.fades up hs then some .zero else match t with
  | .neg a => (a.limit up hs).map .negate
  | .add a b => (a.limit up hs).bind fun u => (b.limit up hs).map (Term.plus u)
  | .sub a b => (a.limit up hs).bind fun u => (b.limit up hs).map (Term.minus u)
  | .mul a b => if b = .fn .log a then (a.limit up hs).map fun u => u.times (Fun.log.of u) else (a.limit up hs).bind fun u => (b.limit up hs).map (Term.times u)
  | .div a b => if b.still then (a.limit up hs).map (Term.over · (b.at .zero)) else if (b.steep up hs).isSome then (a.limit up hs).map fun _ => .zero else none
  | .inv a => (a.steep up hs).map fun _ => .zero
  | .pow a n => (a.limit up hs).map (.pow · n)
  | .fn f a => match (a.escapes up hs).bind f.end with
    | some v => some v
    | none => if f.smooth then (a.limit up hs).map (.fn f) else none
  | _ => none

theorem Term.limit_value {up : Bool} {hs : List Fact} {us : List ℝ} (h : ∀ f ∈ hs, Fact.holds us f) : ∀ {t v : Term}, t.limit up hs = some v →
    Tendsto (fun x => t.denote (x :: us)) (far up) (𝓝 (v.denote us)) := by
  have hl := far_abs up
  have still : ∀ {t : Term}, t.still = true → Tendsto (fun x => t.denote (x :: us)) (far up) (𝓝 ((t.at .zero).denote us)) := fun {t} s =>
    tendsto_const_nhds.congr fun x => (Term.at_still s .zero us x).symm
  have small : ∀ {f : ℝ → ℝ} {b : Bool}, Steep (far up) b f → Tendsto (fun x => (f x)⁻¹) (far up) (𝓝 0) := fun {f} {b} s => by
    have := s.leaves
    cases b
    · exact tendsto_inv_atBot_zero.comp this
    · exact tendsto_inv_atTop_zero.comp this
  intro t
  induction t with
  | zero | one | nat | int | rat | atom =>
    intro v e; unfold limit at e
    split_ifs at e with s f
    all_goals cases e
    · exact still s
    · exact absurd f (by simp [fades])
  | neg a ih =>
    intro v e; unfold limit at e
    split_ifs at e with s f
    · cases e; exact still s
    · cases e; exact (Term.fades_value h f).tendsto hl
    · obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.1 e
      rw [negate_value]; exact (ih hu).neg
  | add a b iha ihb =>
    intro v e; unfold limit at e
    split_ifs at e with s f
    · cases e; exact still s
    · cases e; exact (Term.fades_value h f).tendsto hl
    · obtain ⟨u, hu, e⟩ := Option.bind_eq_some_iff.1 e
      obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.1 e
      rw [plus_value]; exact (iha hu).add (ihb hw)
  | sub a b iha ihb =>
    intro v e; unfold limit at e
    split_ifs at e with s f
    · cases e; exact still s
    · cases e; exact (Term.fades_value h f).tendsto hl
    · obtain ⟨u, hu, e⟩ := Option.bind_eq_some_iff.1 e
      obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.1 e
      rw [minus_value]; exact (iha hu).sub (ihb hw)
  | mul a b iha ihb =>
    intro v e; unfold limit at e
    split_ifs at e with s f
    · cases e; exact still s
    · cases e; exact (Term.fades_value h f).tendsto hl
    dsimp only at e
    split_ifs at e with s'
    · subst s'
      obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.1 e
      rw [times_value, Fun.of_value]
      exact (Real.continuous_mul_log.tendsto _).comp (iha hu)
    · obtain ⟨u, hu, e⟩ := Option.bind_eq_some_iff.1 e
      obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.1 e
      rw [times_value]; exact (iha hu).mul (ihb hw)
  | div a b iha _ =>
    intro v e; unfold limit at e
    split_ifs at e with s f
    · cases e; exact still s
    · cases e; exact (Term.fades_value h f).tendsto hl
    dsimp only at e
    split_ifs at e with s' g
    · obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.1 e
      rw [over_value]
      exact ((iha hu).div_const _).congr fun x => by show _ = a.denote (x :: us) / b.denote (x :: us); rw [Term.at_still s' .zero us x]
    · obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.1 e
      obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 g
      have := (iha hu).mul (small (Term.steep_value h hc))
      rw [mul_zero] at this
      exact this.congr fun x => (div_eq_mul_inv _ _).symm
  | inv a _ =>
    intro v e; unfold limit at e
    split_ifs at e with s f
    · cases e; exact still s
    · cases e; exact (Term.fades_value h f).tendsto hl
    · obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.1 e
      exact small (Term.steep_value h hc)
  | pow a n ih =>
    intro v e; unfold limit at e
    split_ifs at e with s f
    · cases e; exact still s
    · cases e; exact (Term.fades_value h f).tendsto hl
    · obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.1 e
      exact (ih hu).pow n
  | fn f a ih =>
    intro v e; unfold limit at e
    split_ifs at e with s d
    · cases e; exact still s
    · cases e; exact (Term.fades_value h d).tendsto hl
    · dsimp only at e
      split at e
      · rename_i w hw
        cases e
        obtain ⟨b, hb, he⟩ := Option.bind_eq_some_iff.1 hw
        exact (Fun.end_value he us).comp (Term.escapes_value h hb)
      · split_ifs at e with m
        obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.1 e
        exact ((Fun.smooth_value m).tendsto _).comp (ih hu)
#qsym_check_axioms Term.limit_value

/-! Limits at a number where denominators are zero. -/

/-- A continuous expression there. -/
def Term.fine (hs : List Fact) (t e : Term) : Bool := t.breaks.all fun p => (p.at e).evident hs .apart
/-- The sign of an expression there. -/
def Term.signAt (hs : List Fact) (t e : Term) : Option Bool := bif (t.at e).evident hs .above then some true else bif (t.at e).negate.evident hs .above then some false else none
def sideOf (b : Term) : List (Term × Bool) → Option Bool
  | [] => none
  | z :: zs => bif z.1.is b then some z.2 else sideOf b zs

/-- Whether an expression grows beyond all bounds where these denominators are zero, which are positive in front of the number or negative. -/
def Term.bursts (zs : List (Term × Bool)) (hs : List Fact) (t e : Term) : Option Bool := match t with
  | .fn .log b => (sideOf b zs).map fun _ => false
  | .neg a => (a.bursts zs hs e).map (! ·)
  | .inv b => sideOf b zs
  | .add a b => bif b.fine hs e then a.bursts zs hs e else bif a.fine hs e then b.bursts zs hs e else none
  | .sub a b => bif b.fine hs e then a.bursts zs hs e else bif a.fine hs e then (b.bursts zs hs e).map (! ·) else none
  | .mul a b => bif a.fine hs e then (a.signAt hs e).bind fun s => (b.bursts zs hs e).map (· == s) else
      bif b.fine hs e then (b.signAt hs e).bind fun s => (a.bursts zs hs e).map (· == s) else none
  | .div a b => bif b.fine hs e && (b.at e).evident hs .apart then (b.signAt hs e).bind fun s => (a.bursts zs hs e).map (· == s) else
      bif a.fine hs e then (a.signAt hs e).bind fun s => (sideOf b zs).map (· == s) else none
  | _ => none

/-- The limit there, as far as it is found. -/
def Term.near (zs : List (Term × Bool)) (hs : List Fact) (t e : Term) : Option Term :=
  bif t.fine hs e then some (t.at e) else match t with
  | .neg a => (a.near zs hs e).map .negate
  | .add a b => (a.near zs hs e).bind fun u => (b.near zs hs e).map (Term.plus u)
  | .sub a b => (a.near zs hs e).bind fun u => (b.near zs hs e).map (Term.minus u)
  | .mul a b => if b = .fn .log a then (a.near zs hs e).map fun u => u.times (Fun.log.of u) else (a.near zs hs e).bind fun u => (b.near zs hs e).map (Term.times u)
  | .div a b => bif b.fine hs e && (b.at e).evident hs .apart then (a.near zs hs e).map (Term.over · (b.at e)) else none
  | .pow a n => (a.near zs hs e).map (.pow · n)
  | .fn f a => match (a.bursts zs hs e).bind f.end with
    | some v => some v
    | none => bif f.smooth then (a.near zs hs e).map (.fn f) else none
  | _ => none

section
variable {hs : List Fact} {us : List ℝ} (h : ∀ f ∈ hs, Fact.holds us f) {e : Term} {l : Filter ℝ} (hl : l ≤ 𝓝 (e.denote us))
include h hl

theorem Term.fine_value {t : Term} (k : t.fine hs e = true) : Tendsto (fun x => t.denote (x :: us)) l (𝓝 ((t.at e).denote us)) := by
  have a := Term.breaks_value us (x := e.denote us) (t := t) fun p hp => by
    have := Term.evident_spec h (List.all_eq_true.1 k p hp)
    rw [show Bound.apart.says _ = (_ ≠ (0 : ℝ)) from rfl, Term.at_value] at this; exact this
  rw [Term.at_value]; exact a.tendsto.mono_left hl

omit h hl in
private theorem side_value {b : Term} : ∀ {zs : List (Term × Bool)}, (∀ z ∈ zs, Tendsto (fun x => z.1.denote (x :: us)) l (if z.2 then 𝓝[>] 0 else 𝓝[<] 0)) →
    ∀ {r : Bool}, sideOf b zs = some r → Tendsto (fun x => (b.denote (x :: us))⁻¹) l (if r then atTop else atBot)
  | [], _, _, k => by cases k
  | z :: zs, w, r, k => by
    unfold sideOf at k
    rw [Bool.cond_eq_ite] at k
    split_ifs at k with s
    · cases k
      have := w z List.mem_cons_self
      rw [Term.is_spec s] at this
      cases hr : z.2 <;> rw [hr] at this
      · exact tendsto_inv_zero_atBot.comp this
      · exact tendsto_inv_nhdsGT_zero.comp this
    · exact side_value (fun z hz => w z (List.mem_cons_of_mem _ hz)) k

omit h hl in
private theorem side_log {b : Term} : ∀ {zs : List (Term × Bool)}, (∀ z ∈ zs, Tendsto (fun x => z.1.denote (x :: us)) l (if z.2 then 𝓝[>] 0 else 𝓝[<] 0)) →
    ∀ {r : Bool}, sideOf b zs = some r → Tendsto (fun x => Real.log (b.denote (x :: us))) l atBot
  | [], _, _, k => by cases k
  | z :: zs, w, r, k => by
    unfold sideOf at k
    rw [Bool.cond_eq_ite] at k
    split_ifs at k with s
    · have := w z List.mem_cons_self
      rw [Term.is_spec s] at this
      refine Real.tendsto_log_nhdsNE_zero.comp (this.mono_right ?_)
      cases z.2
      · exact nhdsWithin_mono _ fun x (hx : x < 0) => hx.ne
      · exact nhdsWithin_mono _ fun x (hx : 0 < x) => hx.ne'
    · exact side_log (fun z hz => w z (List.mem_cons_of_mem _ hz)) k

omit h hl in
private theorem not_far {f : ℝ → ℝ} {b : Bool} (k : Tendsto f l (if b then atTop else atBot)) : Tendsto (fun x => -f x) l (if !b then atTop else atBot) := by
  cases b
  · exact tendsto_neg_atBot_atTop.comp k
  · exact tendsto_neg_atTop_atBot.comp k

omit hl in
/-- A factor with a sign. -/
private theorem far_times {f g : ℝ → ℝ} {t : Term} {s b : Bool} (k : t.signAt hs e = some s) (hf : Tendsto f l (𝓝 ((t.at e).denote us))) (hg : Tendsto g l (if b then atTop else atBot)) :
    Tendsto (fun x => f x * g x) l (if b == s then atTop else atBot) := by
  unfold Term.signAt at k
  simp only [Bool.cond_eq_ite] at k
  split_ifs at k with p q <;> cases k
  · have p : 0 < (t.at e).denote us := Term.evident_spec (g := .above) h p
    cases b
    · exact hf.pos_mul_atBot p hg
    · exact hf.pos_mul_atTop p hg
  · have q : 0 < (t.at e).negate.denote us := Term.evident_spec (g := .above) h q
    rw [Term.negate_value] at q
    cases b
    · exact hf.neg_mul_atBot (neg_pos.1 q) hg
    · exact hf.neg_mul_atTop (neg_pos.1 q) hg

theorem Term.bursts_value {zs : List (Term × Bool)} (w : ∀ z ∈ zs, Tendsto (fun x => z.1.denote (x :: us)) l (if z.2 then 𝓝[>] 0 else 𝓝[<] 0)) : ∀ {t : Term} {b : Bool},
    t.bursts zs hs e = some b → Tendsto (fun x => t.denote (x :: us)) l (if b then atTop else atBot) := by
  have fine : ∀ {t : Term}, t.fine hs e = true → Tendsto (fun x => t.denote (x :: us)) l (𝓝 ((t.at e).denote us)) := fun k => Term.fine_value h hl k
  have plus : ∀ {f g : ℝ → ℝ} {c : ℝ} {b : Bool}, Tendsto f l (if b then atTop else atBot) → Tendsto g l (𝓝 c) → Tendsto (fun x => f x + g x) l (if b then atTop else atBot) := fun {f g c b} k k' => by
    cases b
    · exact k.atBot_add k'
    · exact k.atTop_add k'
  intro t
  induction t with
  | zero | one | nat | int | rat | atom | pow => intro b k; cases k
  | fn f a _ =>
    intro b k
    cases f with
    | log =>
      obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.1 k
      exact side_log w hc
    | _ => cases k
  | neg a ih =>
    intro b k
    obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.1 k
    exact not_far (ih hc)
  | inv a _ => intro b k; exact side_value w k
  | add a b iha ihb =>
    intro r k; unfold bursts at k
    simp only [Bool.cond_eq_ite] at k
    split_ifs at k with s1 s2
    · exact plus (iha k) (fine s1)
    · exact (plus (ihb k) (fine s2)).congr fun x => add_comm _ _
  | sub a b iha ihb =>
    intro r k; unfold bursts at k
    simp only [Bool.cond_eq_ite] at k
    split_ifs at k with s1 s2
    · exact (plus (iha k) (fine s1).neg).congr fun x => (sub_eq_add_neg _ _).symm
    · obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.1 k
      exact (plus (not_far (ihb hc)) (fine s2)).congr fun x => by show -b.denote (x :: us) + a.denote (x :: us) = a.denote (x :: us) - b.denote (x :: us); ring
  | mul a b iha ihb =>
    intro r k; unfold bursts at k
    simp only [Bool.cond_eq_ite] at k
    split_ifs at k with s1 s2
    · obtain ⟨s, hs', k⟩ := Option.bind_eq_some_iff.1 k
      obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.1 k
      exact far_times h hs' (fine s1) (ihb hc)
    · obtain ⟨s, hs', k⟩ := Option.bind_eq_some_iff.1 k
      obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.1 k
      exact (far_times h hs' (fine s2) (iha hc)).congr fun x => mul_comm _ _
  | div a b iha _ =>
    intro r k; unfold bursts at k
    simp only [Bool.cond_eq_ite] at k
    split_ifs at k with s1 s2
    · obtain ⟨s1, p⟩ := Bool.and_eq_true_iff.1 s1
      obtain ⟨s, hs', k⟩ := Option.bind_eq_some_iff.1 k
      obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.1 k
      have n : (b.at e).denote us ≠ 0 := Term.evident_spec (g := .apart) h p
      -- The same as for the factor, whose reciprocal has the same sign.
      have t := (fine s1).inv₀ n
      have g := iha hc
      unfold Term.signAt at hs'
      simp only [Bool.cond_eq_ite] at hs'
      split_ifs at hs' with p' q' <;> cases hs'
      · have p' : 0 < ((b.at e).denote us)⁻¹ := inv_pos.2 (Term.evident_spec (g := .above) h p')
        cases c
        · exact (t.pos_mul_atBot p' g).congr fun x => (div_eq_inv_mul _ _).symm
        · exact (t.pos_mul_atTop p' g).congr fun x => (div_eq_inv_mul _ _).symm
      · have q' : 0 < (b.at e).negate.denote us := Term.evident_spec (g := .above) h q'
        rw [Term.negate_value] at q'
        have q' := inv_lt_zero.2 (neg_pos.1 q')
        cases c
        · exact (t.neg_mul_atBot q' g).congr fun x => (div_eq_inv_mul _ _).symm
        · exact (t.neg_mul_atTop q' g).congr fun x => (div_eq_inv_mul _ _).symm
    · obtain ⟨s, hs', k⟩ := Option.bind_eq_some_iff.1 k
      obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.1 k
      exact (far_times h hs' (fine s2) (side_value w hc)).congr fun x => (div_eq_mul_inv _ _).symm

theorem Term.near_value {zs : List (Term × Bool)} (w : ∀ z ∈ zs, Tendsto (fun x => z.1.denote (x :: us)) l (if z.2 then 𝓝[>] 0 else 𝓝[<] 0)) : ∀ {t v : Term},
    t.near zs hs e = some v → Tendsto (fun x => t.denote (x :: us)) l (𝓝 (v.denote us)) := by
  have fine : ∀ {t : Term}, t.fine hs e = true → Tendsto (fun x => t.denote (x :: us)) l (𝓝 ((t.at e).denote us)) := fun k => Term.fine_value h hl k
  intro t
  induction t with
  | zero | one | nat | int | rat | atom | inv =>
    intro v k; unfold near at k
    rw [Bool.cond_eq_ite] at k
    split_ifs at k with s
    cases k; exact fine s
  | neg a ih =>
    intro v k; unfold near at k
    rw [Bool.cond_eq_ite] at k
    split_ifs at k with s
    · cases k; exact fine s
    · obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.1 k
      rw [negate_value]; exact (ih hu).neg
  | add a b iha ihb =>
    intro v k; unfold near at k
    rw [Bool.cond_eq_ite] at k
    split_ifs at k with s
    · cases k; exact fine s
    · obtain ⟨u, hu, k⟩ := Option.bind_eq_some_iff.1 k
      obtain ⟨u', hu', rfl⟩ := Option.map_eq_some_iff.1 k
      rw [plus_value]; exact (iha hu).add (ihb hu')
  | sub a b iha ihb =>
    intro v k; unfold near at k
    rw [Bool.cond_eq_ite] at k
    split_ifs at k with s
    · cases k; exact fine s
    · obtain ⟨u, hu, k⟩ := Option.bind_eq_some_iff.1 k
      obtain ⟨u', hu', rfl⟩ := Option.map_eq_some_iff.1 k
      rw [minus_value]; exact (iha hu).sub (ihb hu')
  | mul a b iha ihb =>
    intro v k; unfold near at k
    rw [Bool.cond_eq_ite] at k
    split_ifs at k with s
    · cases k; exact fine s
    dsimp only at k
    split_ifs at k with s'
    · subst s'
      obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.1 k
      rw [times_value, Fun.of_value]
      exact (Real.continuous_mul_log.tendsto _).comp (iha hu)
    · obtain ⟨u, hu, k⟩ := Option.bind_eq_some_iff.1 k
      obtain ⟨u', hu', rfl⟩ := Option.map_eq_some_iff.1 k
      rw [times_value]; exact (iha hu).mul (ihb hu')
  | div a b iha _ =>
    intro v k; unfold near at k
    rw [Bool.cond_eq_ite] at k
    split_ifs at k with s
    · cases k; exact fine s
    · dsimp only at k
      rw [Bool.cond_eq_ite] at k
      split_ifs at k with p
      obtain ⟨p, q⟩ := Bool.and_eq_true_iff.1 p
      obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.1 k
      rw [over_value]; exact (iha hu).div (fine p) (Term.evident_spec (g := .apart) h q)
  | pow a n ih =>
    intro v k; unfold near at k
    rw [Bool.cond_eq_ite] at k
    split_ifs at k with s
    · cases k; exact fine s
    · obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.1 k
      exact (ih hu).pow n
  | fn f a ih =>
    intro v k; unfold near at k
    rw [Bool.cond_eq_ite] at k
    split_ifs at k with s
    · cases k; exact fine s
    · dsimp only at k
      split at k
      · rename_i u hu
        cases k
        obtain ⟨b, hb, he⟩ := Option.bind_eq_some_iff.1 hu
        exact (Fun.end_value he us).comp (Term.bursts_value h hl w hb)
      · rw [Bool.cond_eq_ite] at k
        split_ifs at k with m
        obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.1 k
        exact ((Fun.smooth_value m).tendsto _).comp (ih hu)
end
#qsym_check_axioms Term.near_value

end QSym.RealTerm
