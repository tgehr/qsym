import QSym.Semicircle
import QSym.DistributionInterval

/-! A square root of a concave quadratic on its real support.
All factors independent of the axis remain strict, even when the area is
known. Open and closed endpoints agree because the root is defined there. -/
noncomputable section
namespace QSym.Distribution.StepSource.Semicircle
open MeasureTheory Set

def curve (m r k x : ℝ) := Real.sqrt (k * (r^2 - (x-m)^2))

structure Source (m r k : ℚ) (f : ℝ → Option ℝ) (c : Option ℝ) : Prop where
  point : ∀ x : ℝ, f x = Value.mul c
    (Functions.sqrtR.apply (some ((k:ℝ) * ((r:ℝ)^2 - (x-(m:ℝ))^2))))

theorem bare (m r k : ℚ) {f p} (src : PolynomialOn (fun _ => True) f p)
    (coeff : polyZero (polyAdd p (polyScale (-1) [k*(r^2-m^2), 2*(k*m), -k])) = true)
    {one : Option ℝ} (h : one = some (Numeric.denote (s := .real) (1:ℚ))) :
    Source m r k (fun x => Functions.sqrtR.apply (f x)) one := by
  refine ⟨fun x => ?_⟩
  have ho : one = some 1 := by rw [h]; simp [Numeric.denote]
  rw [ho, Value.mul_one_left, quadratic_source _ _ _ src coeff]
  congr 2
  push_cast
  ring

variable {m r k : ℚ} {f : ℝ → Option ℝ} {c : Option ℝ}

theorem scaled (a : Option ℝ) (right : Bool) (h : Source m r k f c) :
    Source m r k (fun x => if right then Value.mul (f x) a else Value.mul a (f x)) (Value.mul c a) := by
  refine ⟨fun x => ?_⟩
  rw [h.point]
  generalize Functions.sqrtR.apply _ = y
  cases right <;> cases a <;> cases c <;> cases y <;>
    simp [Value.mul, mul_assoc, mul_left_comm, mul_comm]

def cut (nested : Bool) (a b : Option Bool) (v : Option ℝ) :=
  if nested then Value.mask a (Value.mask b v) else Value.mask (Value.and a b) v

def clipped (swap sl su nested : Bool) (a b : Option ℝ) (v : ℝ → Option ℝ) (x : ℝ) :=
  let lo := compare sl a (some x)
  let hi := compare su (some x) b
  if swap then cut nested hi lo (v x) else cut nested lo hi (v x)

private theorem observe (swap sl su nested : Bool) (l u : ℝ) (src : Source m r k f c)
    (hk : 0 < (k:ℝ)) (hlo : (m:ℝ) - r ≤ l) (hlt : l < u) (hhi : u ≤ (m:ℝ) + r) :
    massValue (weightValue (some (clipped swap sl su nested (some l) (some u) f)) lebesgueValue) =
      Value.mul c (some (∫ x in l..u, curve m r k x)) := by
  let w := clipped swap sl su nested (some l) (some u) f
  have hm : Masked w (intervalGuard swap sl su (some l) (some u)) f := by
    have eq (a b : Option Bool) (v : Option ℝ) : cut nested a b v = Value.mask (Value.and a b) v := by
      cases nested <;> rcases a with _ | _ | _ <;> rfl
    refine ⟨fun x => ?_⟩
    cases swap <;> exact eq _ _ _
  rw [weighted_lebesgue_mass_bridge, Model.densityMassValue_eq]
  change partialIntegral volume w = _
  cases c with
  | none =>
    apply interval_observation_undefined swap sl su l u hm
    · intro x
      rw [src.point]
      rfl
    · split
      · exact hlt
      · exact hlt.le
  | some z =>
    have hp : ∀ x, ((if sl = true then l < x else l ≤ x) ∧
        (if su = true then x < u else x ≤ u)) → f x = some (z * curve m r k x) := by
      rintro x ⟨hx, hy⟩
      have hl : 0 ≤ (r:ℝ) + (x-m) := by split at hx <;> linarith
      have hu : 0 ≤ (r:ℝ) - (x-m) := by split at hy <;> linarith
      have hn : 0 ≤ (k:ℝ) * ((r:ℝ)^2 - (x-m)^2) := by
        rw [sq_sub_sq]
        exact mul_nonneg hk.le (mul_nonneg hl hu)
      rw [src.point]
      simp [curve, Function1.apply, Functions.sqrtR, hn, Value.mul]
    have hc : Continuous (fun x => z * curve m r k x) := by unfold curve; fun_prop
    have hi : IntegrableOn (fun x => z * curve m r k x) (Ioo l u) volume := (intervalIntegrable_iff_integrableOn_Ioo_of_le hlt.le).mp (hc.intervalIntegrable l u)
    rw [(interval_observation_value swap sl su l u hm hp).1 hi, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hlt.le, intervalIntegral.integral_const_mul]
    rfl

theorem bounded (swap sl su nested : Bool) (l u : ℚ) (src : Source m r k f c)
    (valid : decide (0 < k ∧ 0 < r ∧ ((l = m-r ∧ u = m+r) ∨
      (l = m-r ∧ u = m) ∨ (l = m ∧ u = m+r))) = true)
    {lo hi rad factor pi : Option ℝ}
    (hl : lo = some (Numeric.denote (s := .real) l))
    (hu : hi = some (Numeric.denote (s := .real) u))
    (hk : rad = some (Numeric.denote (s := .real) k))
    (hc : factor = some (Numeric.denote (s := .real)
      (r*r / (if l = m ∨ u = m then 4 else 2))))
    (hpi : pi = some Functions.pi) :
    massValue (weightValue (some (clipped swap sl su nested lo hi f)) lebesgueValue) =
      Value.mul c (Value.mul (Value.mul (Functions.sqrtR.apply rad) factor) pi) := by
  obtain ⟨hkq,hrq,hb⟩ := of_decide_eq_true valid
  have hkr : 0 < (k:ℝ) := by exact_mod_cast hkq
  have hrr : 0 < (r:ℝ) := by exact_mod_cast hrq
  rw [hl, hu, hk, hc, hpi]
  simp only [Numeric.denote, Functions.pi]
  have lt : (l:ℝ) < u := by exact_mod_cast (show l < u by rcases hb with h | h | h <;> linarith)
  have lo' : (m:ℝ)-r ≤ l := by exact_mod_cast (show m-r ≤ l by rcases hb with h | h | h <;> linarith)
  have hi' : (u:ℝ) ≤ m+r := by exact_mod_cast (show u ≤ m+r by rcases hb with h | h | h <;> linarith)
  rw [observe swap sl su nested _ _ src hkr lo' lt hi']
  congr 1
  have hs : Functions.sqrtR.apply (some (k:ℝ)) = some (Real.sqrt k) := by
    simp [Function1.apply, Functions.sqrtR, hkr.le]
  rw [hs]
  rcases hb with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · rw [if_neg (by intro h; rcases h with h | h <;> linarith)]
    push_cast
    unfold curve
    rw [area _ _ _ hrr hkr]
    simp [Value.mul]; ring
  · rw [if_pos (Or.inr rfl)]
    push_cast
    unfold curve
    rw [leftArea _ _ _ hrr hkr]
    simp [Value.mul]; ring
  · rw [if_pos (Or.inl rfl)]
    push_cast
    unfold curve
    rw [rightArea _ _ _ hrr hkr]
    simp [Value.mul]; ring

end QSym.Distribution.StepSource.Semicircle
