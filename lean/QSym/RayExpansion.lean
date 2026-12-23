import QSym.GammaIntegral
import QSym.AxiomCheck

/-! Finite sums of powers times exponentials on the positive ray. Multiplication
is strict, even at a masked point. Track definedness separately on the two
remaining cells so that a missing value at zero cannot be discarded. -/
noncomputable section
namespace QSym.Distribution.StepSource.RayExpansion
open MeasureTheory Set

inductive Side where
  | unknown | total | zero
  deriving DecidableEq

def Side.holds : Side → Option ℝ → Prop
  | .unknown, _ => True
  | .total, v => Value.Defined v
  | .zero, v => v = some 0

def Side.times : Side → Side → Side
  | .unknown, _ | _, .unknown => .unknown
  | .zero, _ | _, .zero => .zero
  | _, _ => .total

def Side.plus : Side → Side → Side
  | .unknown, _ | _, .unknown => .unknown
  | .zero, .zero => .zero
  | _, _ => .total

variable {m n i j : Side} {v w : Option ℝ}

theorem Side.mul (a : m.holds v) (b : n.holds w) : (m.times n).holds (Value.mul v w) := by
  cases m <;> cases n <;> cases v <;> cases w <;>
    simp_all [holds, times, Value.Defined, Value.mul]

theorem Side.add (a : m.holds v) (b : n.holds w) : (m.plus n).holds (Value.add v w) := by
  cases m <;> cases n <;> cases v <;> cases w <;>
    simp_all [holds, plus, Value.Defined, Value.add]

inductive Sum where
  | row (q b : ℚ) (c : Option ℝ)
  | add (l r : Sum)

def Sum.eval (x : ℝ) : Sum → Option ℝ
  | .row q b c => Value.mul c (some (x^(q:ℝ) * Real.exp ((b:ℝ)*x)))
  | .add l r => Value.add (l.eval x) (r.eval x)

def Sum.scale (q b : ℚ) (v : Option ℝ) : Sum → Sum
  | .row r d w => .row (q+r) (b+d) (Value.mul v w)
  | .add l r => .add (l.scale q b v) (r.scale q b v)

def Sum.times : Sum → Sum → Sum
  | .row q b v, t => t.scale q b v
  | .add l r, t => .add (l.times t) (r.times t)

variable {x : ℝ} {p q b d : ℚ} {f g : ℝ → Option ℝ} {s t : Sum}

theorem Sum.eval_scale (hx : 0 < x) (q b : ℚ) (v : Option ℝ) (t : Sum) :
    (t.scale q b v).eval x = Value.mul ((row q b v).eval x) (t.eval x) := by
  induction t with
  | row r d w =>
    cases v <;> cases w <;>
      simp [scale, eval, Value.mul, Real.rpow_add hx, add_mul, Real.exp_add]
    ring
  | add l r hl hr =>
    simp only [scale, eval, hl, hr]
    generalize Value.mul v (some (x^(q:ℝ) * Real.exp ((b:ℝ)*x))) = a
    generalize l.eval x = y
    generalize r.eval x = z
    cases a <;> cases y <;> cases z <;> simp [Value.add, Value.mul, mul_add]

theorem Sum.eval_times (hx : 0 < x) (s t : Sum) :
    (s.times t).eval x = Value.mul (s.eval x) (t.eval x) := by
  induction s with
  | row q b v => exact eval_scale hx q b v t
  | add l r hl hr =>
    simp only [times, eval, hl, hr]
    generalize l.eval x = y
    generalize r.eval x = z
    generalize t.eval x = a
    cases y <;> cases z <;> cases a <;> simp [Value.add, Value.mul, add_mul]

structure Reads (s : Sum) (m i : Side) (f : ℝ → Option ℝ) : Prop where
  pos : ∀ x, 0 < x → f x = s.eval x
  neg : ∀ x, x < 0 → m.holds (f x)
  origin : i.holds (f 0)

theorem number (q : ℚ) (hv : v = some (Numeric.denote (s := .real) q)) :
    Reads (.row 0 0 v) .total .total (fun _ => v) := by
  subst v
  exact ⟨fun x _ => by simp [Sum.eval, Value.mul], fun _ _ => ⟨_,rfl⟩, ⟨_,rfl⟩⟩

/-- The source may contain a cast or arithmetic that the extracted
coefficient has already evaluated. Check both representations. -/
theorem coefficient (q : ℚ) (hv : v = some (Numeric.denote (s := .real) q))
    (hw : w = some (Numeric.denote (s := .real) q)) :
    Reads (.row 0 0 w) .total .total (fun _ => v) := by
  rw [hv.trans hw.symm]
  exact number q hw

theorem constant (v : Option ℝ) : Reads (.row 0 0 v) .unknown .unknown (fun _ => v) :=
  ⟨fun x _ => by cases v <;> simp [Sum.eval, Value.mul], fun _ _ => trivial, trivial⟩

theorem power (h : Moments.Power true q F)
    (hu : v = some (Numeric.denote (s := .real) (1:ℚ))) :
    Reads (.row q 0 v) .unknown .unknown (fun x => F (some x)) :=
  ⟨fun x hx => by simp [h.point x hx, Sum.eval, hu, Numeric.denote, Value.mul], fun _ _ => trivial, trivial⟩

theorem regular (h : Moments.Power false q F)
    (hu : v = some (Numeric.denote (s := .real) (1:ℚ))) :
    Reads (.row q 0 v) .unknown .total (fun x => F (some x)) :=
  ⟨fun x hx => by simp [h.point x hx.le, Sum.eval, hu, Numeric.denote, Value.mul],
    fun _ _ => trivial, ⟨_, h.point 0 le_rfl⟩⟩

theorem decay (b : ℚ) (swap : Bool) (hv : v = some (Numeric.denote (s := .real) b))
    (hu : w = some (Numeric.denote (s := .real) (1:ℚ))) :
    Reads (.row 0 b w) .total .total (fun x => Functions.expR.apply
      (if swap then Value.mul (some x) v else Value.mul v (some x))) := by
  cases swap <;> constructor <;>
    simp [Side.holds, Sum.eval, hv, hu, Function1.apply, Functions.expR,
      Numeric.denote, Value.Defined, Value.mul, mul_comm]

theorem mul (h : Reads s m i f) (k : Reads t n j g) :
    Reads (s.times t) (m.times n) (i.times j) (fun x => Value.mul (f x) (g x)) :=
  ⟨fun x hx => by rw [h.pos x hx, k.pos x hx, Sum.eval_times hx],
    fun x hx => Side.mul (h.neg x hx) (k.neg x hx), Side.mul h.origin k.origin⟩

theorem add (h : Reads s m i f) (k : Reads t n j g) :
    Reads (.add s t) (m.plus n) (i.plus j) (fun x => Value.add (f x) (g x)) :=
  ⟨fun x hx => by rw [h.pos x hx, k.pos x hx, Sum.eval],
    fun x hx => Side.add (h.neg x hx) (k.neg x hx), Side.add h.origin k.origin⟩

theorem inv (h : Reads (.row q b v) m i f) :
    Reads (.row (-q) (-b) (Value.inv v)) .unknown .unknown (fun x => Value.inv (f x)) := by
  refine ⟨fun x hx => ?_, fun _ _ => trivial, trivial⟩
  rw [h.pos x hx]
  cases v <;> simp [Sum.eval, Value.mul, Value.inv, Real.rpow_neg hx.le, neg_mul, Real.exp_neg,
    (Real.rpow_pos_of_pos hx (q:ℝ)).ne', (Real.exp_pos _).ne']
  split <;> simp_all [Value.mul, mul_inv, mul_comm, mul_assoc, mul_left_comm]

theorem root (h : Reads (.row q b v) m i f) (hb : decide (b = 0) = true) :
    Reads (.row (q/2) 0 (Functions.sqrtR.apply v)) .unknown .unknown
      (fun x => Functions.sqrtR.apply (f x)) := by
  refine ⟨fun x hx => ?_, fun _ _ => trivial, trivial⟩
  rw [h.pos x hx, of_decide_eq_true hb]
  cases v with
  | none => rfl
  | some c =>
    have hp := Real.rpow_pos_of_pos hx (q:ℝ)
    simp only [Sum.eval, Rat.cast_zero, Rat.cast_div, Rat.cast_ofNat, zero_mul, Real.exp_zero,
      mul_one, Value.mul, Function1.apply, Functions.sqrtR, Option.some_bind]
    simp only [mul_nonneg_iff_of_pos_right hp]
    split
    · rw [Real.sqrt_mul (by assumption), Real.sqrt_eq_rpow (x ^ (q:ℝ)), ← Real.rpow_mul hx.le,
        mul_one_div]
    · rfl

theorem nonnegative (h : Reads s m i f) (hv : v = some (Numeric.denote (s := .real) (0:ℚ))) :
    Reads s .zero i (fun x => Value.mask (Value.le v (some x)) (f x)) := by
  refine ⟨fun x hx => ?_, fun x hx => ?_, ?_⟩
  · simp [hv, Numeric.denote, Value.le, hx.le, h.pos x hx, Value.mask]
  · simp [hv, Numeric.denote, Side.holds, Value.le, not_le.mpr hx, Value.mask]
  · simpa [hv, Numeric.denote, Value.le] using h.origin

theorem positive (h : Reads s m i f) (hv : v = some (Numeric.denote (s := .real) (0:ℚ))) :
    Reads s .zero .zero (fun x => Value.mask (Value.lt v (some x)) (f x)) := by
  refine ⟨fun x hx => ?_, fun x hx => ?_, ?_⟩
  · simp [hv, Numeric.denote, Value.lt, hx, h.pos x hx, Value.mask]
  · simp [hv, Numeric.denote, Side.holds, Value.lt, not_lt.mpr hx.le, Value.mask]
  · simp [hv, Numeric.denote, Side.holds, Value.lt, Value.mask]

theorem nonzero (h : Reads s m i f) :
    Reads s m .zero (fun x => Value.mask (Value.nonzero (some x)) (f x)) := by
  refine ⟨fun x hx => ?_, fun x hx => ?_, ?_⟩
  · simp [Value.nonzero, hx.ne', h.pos x hx, Value.mask]
  · simpa [Value.nonzero, hx.ne] using h.neg x hx
  · simp [Value.nonzero, Side.holds, Value.mask]

theorem guarded (h : Reads s m i f) (hv : v = some (Numeric.denote (s := .real) (0:ℚ))) :
    Reads s .unknown .unknown (fun x => Binding.guardValue (Value.lt v (some x)) (f x)) :=
  ⟨fun x hx => by simp [hv, Numeric.denote, Value.lt, hx, Binding.guardValue, h.pos x hx],
    fun _ _ => trivial, trivial⟩

/-- When a coefficient is missing, the whole sum is missing on the open ray.
This alternative is needed for strict products and sums under a binder. -/
def Integral (s : Sum) (v : Option ℝ) : Prop :=
  (v = none ∧ ∀ x, 0 < x → s.eval x = none) ∨
  ∃ f : ℝ → ℝ, (∀ x, 0 < x → s.eval x = some (f x)) ∧
    IntegrableOn f (Ioi 0) ∧ v = some (∫ x in Ioi 0, f x)

theorem combine (h : Integral s v) (k : Integral t w) :
    Integral (.add s t) (Value.add v w) := by
  rcases h with ⟨rfl,h⟩|⟨f,h,hf,rfl⟩
  · exact .inl ⟨rfl, fun x hx => by rw [Sum.eval, h x hx]; rfl⟩
  rcases k with ⟨rfl,k⟩|⟨g,k,hg,rfl⟩
  · exact .inl ⟨rfl, fun x hx => by rw [Sum.eval, h x hx, k x hx]; rfl⟩
  refine .inr ⟨fun x => f x + g x, fun x hx => ?_, hf.add hg, ?_⟩
  · rw [Sum.eval, h x hx, k x hx]; rfl
  · rw [integral_add hf hg]; rfl

theorem integrate (q b : ℚ) {q' b' a l e : ℚ} {rate exponent z : Option ℝ}
    (hg : Moments.Gamma a z)
    (hr : rate = some (Numeric.denote (s := .real) l))
    (he : exponent = some (Numeric.denote (s := .real) e))
    (ok : decide (-1 < q ∧ b < 0 ∧ q' = q ∧ b' = b ∧ a = q+1 ∧ l = -b ∧ e = -(q+1)) = true) :
    Integral (.row q' b' v) (Value.mul v (Value.mul (Functions.powerR.apply rate exponent) z)) := by
  obtain ⟨hq,hb,hq2,hb2,ha,hl,he2⟩ := of_decide_eq_true ok
  subst q' b' a l e
  cases v with
  | none => exact .inl ⟨rfl, fun _ _ => rfl⟩
  | some c =>
    have hqr : -1 < (q:ℝ) := by exact_mod_cast hq
    have hbr : 0 < -(b:ℝ) := neg_pos.mpr (by exact_mod_cast hb)
    let k := fun x : ℝ => x^(q:ℝ) * Real.exp (-(-(b:ℝ)) * x)
    have eq : ∫ x in Ioi 0, k x = (-(b:ℝ))^(-((q:ℝ)+1)) * Real.Gamma ((q:ℝ)+1) := by
      simpa [k] using integral_rpow_mul_exp_neg_mul_rpow (show (0:ℝ) < 1 by norm_num) hqr hbr
    have hi : IntegrableOn k (Ioi 0) := by
      by_contra hn
      have hp := mul_pos (Real.rpow_pos_of_pos hbr (-((q:ℝ)+1))) (Real.Gamma_pos_of_pos (by linarith : 0 < (q:ℝ)+1))
      exact hp.ne' (eq.symm.trans (integral_undef hn))
    refine .inr ⟨fun x => c * k x, fun x hx => ?_, hi.const_mul c, ?_⟩
    · simp [Sum.eval, k, Value.mul]
    · unfold Moments.Gamma at hg
      rw [integral_const_mul, eq, hr, he, hg]
      simp [Numeric.denote, Value.mul, Function2.apply, Functions.powerR, hbr]

theorem mass (h : Reads s .zero i f) (ok : decide (i ≠ .unknown) = true) (k : Integral s v) :
    massValue (weightValue (some f) lebesgueValue) = v := by
  rw [weighted_lebesgue_mass_bridge, Model.densityMassValue_eq]
  change partialIntegral volume f = v
  rcases k with ⟨rfl,k⟩|⟨g,k,hg,rfl⟩
  · apply if_neg
    intro hd
    obtain ⟨v,hv⟩ := hd.1 1
    rw [h.pos 1 one_pos, k 1 one_pos] at hv
    cases hv
  · have hd : ∀ x, Value.Defined (f x) := by
      intro x
      rcases lt_trichotomy x 0 with hx|rfl|hx
      · exact ⟨_, h.neg x hx⟩
      · cases i
        · contradiction
        · exact h.origin
        · exact ⟨_, h.origin⟩
      · exact ⟨_, (h.pos x hx).trans (k x hx)⟩
    have he : (fun x => (f x).getD 0) =ᵐ[volume] (Ioi 0).indicator g := by
      filter_upwards [ae_away [0]] with x hx
      rcases lt_or_gt_of_ne (show x ≠ 0 from hx 0 (by simp)) with hl|hl
      · have hz : f x = some 0 := h.neg x hl
        rw [hz, Set.indicator_of_not_mem (show x ∉ Ioi 0 from not_lt.mpr hl.le)]
        rfl
      · rw [h.pos x hl, k x hl, Set.indicator_of_mem (show x ∈ Ioi 0 from hl)]
        rfl
    have hi := (integrable_indicator_iff measurableSet_Ioi).mpr hg
    rw [partialIntegral_valid volume _ hd ((integrable_congr he).mpr hi),
      integral_congr_ae he, integral_indicator measurableSet_Ioi]

#qsym_check_axioms mass
#qsym_check_axioms integrate
end QSym.Distribution.StepSource.RayExpansion
