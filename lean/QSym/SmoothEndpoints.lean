import QSym.SmoothConvolution
import QSym.CountedSpline

/-! Equal-width endpoint differences of any order of the normal primitive
are one alternating binomial sum. Reflecting a slide changes its lower
endpoint but contributes the same positive width. -/
noncomputable section
namespace QSym.Distribution.Smooth
open Uniform.Spline

def groupLaw (v : ℝ) (n : ℕ) (width lower : ℝ) :=
  Convolution.law (fun z => alternating n
    (fun k => normalAt v n (z-lower-k*width)) / width^n)

def Grouped (p : Profile) (v : ℝ) (n : ℕ) (width lower : ℝ) : Prop :=
  ∀ j z, p.p j z = alternating n
    (fun k => normalAt v (j+n) (z-lower-k*width)) / width^n

theorem Grouped.base {v w l : ℝ} {hv : 0 < v} (hl : l = 0) :
    Grouped (normal v hv) v 0 w l := by
  intro j z
  simp [alternating, hl, normal]

private theorem endpoints (p : Profile) {a b c w : ℝ} (hab : a < b) (hc : c ≠ 0)
    (hw : w = |c| *(b-a)) (j : ℕ) (z : ℝ) :
    average p a b c j z =
      (p.p (j+1) (z-min (c*a) (c*b)) - p.p (j+1) (z-min (c*a) (c*b)-w)) / w := by
  subst w
  unfold average
  rcases lt_or_gt_of_ne hc with h|h
  · rw [min_eq_right (mul_le_mul_of_nonpos_left hab.le h.le), abs_of_neg h,
        show z-c*b- -c*(b-a) = z-c*a by ring, div_eq_mul_inv, mul_inv, inv_neg]
    ring
  · rw [min_eq_left (mul_le_mul_of_nonneg_left hab.le h.le), abs_of_pos h,
        show z-c*a-c*(b-a) = z-c*b by ring, div_eq_mul_inv, mul_inv]
    ring

theorem Grouped.step {p : Profile} {v w l a b c : ℝ} {hab : a < b} {hc : c ≠ 0} {n : ℕ}
    (hw : w = |c| *(b-a)) (h : Grouped p v n w (l-min (c*a) (c*b))) :
    Grouped (slide p a b c hab hc) v (n+1) w l := by
  intro j z
  change average p a b c j z = _
  rw [endpoints p hab hc hw, h, h, alternating_succ, pow_succ]
  have h₁ : z-min (c*a) (c*b)-(l-min (c*a) (c*b)) = z-l := by ring
  have h₂ (k : ℕ) : z-min (c*a) (c*b)-w-(l-min (c*a) (c*b))-k*w =
      z-l-(↑(k+1 : ℕ))*w := by push_cast; ring
  simp_rw [h₁, h₂, show j+1+n = j+(n+1) by omega]
  ring

theorem group_eq (p : Profile) (m : ℝ) {v w l : ℝ} {n : ℕ}
    (h : Grouped p v n w (l-m)) : groupLaw v n w l = law p m := by
  unfold groupLaw law
  apply congrArg Convolution.law
  funext z
  rw [h 0 (z-m), zero_add, show z-m-(l-m) = z-l by ring]

#qsym_check_axioms Grouped.base
#qsym_check_axioms Grouped.step
#qsym_check_axioms group_eq

macro "qsym_shift_group " p:term:max m:term:max : tactic => `(tactic| (
  rw [group_eq $p $m]
  swap
  repeat (apply Grouped.step; · norm_num [abs_div])
  apply Grouped.base
  norm_num [min_def]
))

end QSym.Distribution.Smooth
