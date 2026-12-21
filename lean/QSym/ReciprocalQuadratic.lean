import QSym.FractionalImage

/-! A quadratic coordinate on one monotone interval, followed by an
inversion.  The density of the first coordinate depends on the absolute
slope, which can be recovered from the discriminant without choosing a
square-root sign.  The partial program must still produce a defined
marker at every input, even at a pole. -/
noncomputable section
namespace QSym.Distribution.ImageDensity.Quadratic
open MeasureTheory Set Convolution

structure Arc where
  l : ℝ
  h : ℝ
  a : ℝ
  b : ℝ
  c : ℝ

namespace Arc

variable (p : Arc)

def f (x : ℝ) := p.a*x^2+p.b*x+p.c
def slope (x : ℝ) := 2*p.a*x+p.b
def valid := p.l < p.h ∧ ((0 < p.slope p.l ∧ 0 < p.slope p.h) ∨
    (p.slope p.l < 0 ∧ p.slope p.h < 0))

def pdf (y : ℝ) :=
  if min (p.f p.l) (p.f p.h) ≤ y ∧ y ≤ max (p.f p.l) (p.f p.h) then
    (p.h-p.l)⁻¹ * (Real.sqrt (p.b^2-4*p.a*p.c + 4*p.a*y))⁻¹
  else 0

def inversePdf := fractional 0 1 1 0 p.pdf

theorem derivative (x : ℝ) : HasDerivAt p.f (p.slope x) x := by
  have d := hasDerivAt_id' x
  refine ((((d.pow 2).const_mul p.a).add (d.const_mul p.b)).add_const p.c).congr_deriv ?_
  unfold slope
  norm_num
  ring

private theorem between (x : ℝ) (hx : x ∈ Icc p.l p.h) :
    (p.slope p.l ≤ p.slope x ∧ p.slope x ≤ p.slope p.h) ∨
    (p.slope p.h ≤ p.slope x ∧ p.slope x ≤ p.slope p.l) := by
  unfold slope
  rcases le_total 0 (2*p.a) with h | h
  · exact .inl ⟨add_le_add_right (mul_le_mul_of_nonneg_left hx.1 h) _,
      add_le_add_right (mul_le_mul_of_nonneg_left hx.2 h) _⟩
  · exact .inr ⟨add_le_add_right (mul_le_mul_of_nonpos_left hx.2 h) _,
      add_le_add_right (mul_le_mul_of_nonpos_left hx.1 h) _⟩

variable {p} (v : p.valid)
include v

theorem changeOfVariable : Transport (Uniform.pdf p.l p.h) p.f p.pdf := by
  let s := Icc p.l p.h
  let u := Icc (min (p.f p.l) (p.f p.h)) (max (p.f p.l) (p.f p.h))
  have cont : ContinuousOn p.f s := fun x _ => (p.derivative x).continuousAt.continuousWithinAt
  have im : InjOn p.f s ∧ p.f '' s = u := by
    have l := left_mem_Icc.mpr v.1.le
    have h := right_mem_Icc.mpr v.1.le
    rcases v.2 with pos | neg
    · have hi : StrictMonoOn p.f s := by
        refine strictMonoOn_of_deriv_pos (convex_Icc _ _) cont ?_
        intro x hx
        rw [(p.derivative x).deriv]
        rcases p.between x (interior_subset hx) with a | a
        · exact pos.1.trans_le a.1
        · exact pos.2.trans_le a.1
      refine ⟨hi.injOn, ?_⟩
      have e := (hi l h v.1).le
      unfold u
      rw [min_eq_left e, max_eq_right e]
      exact Subset.antisymm hi.monotoneOn.image_Icc_subset (intermediate_value_Icc v.1.le cont)
    · have hi : StrictAntiOn p.f s := by
        refine strictAntiOn_of_deriv_neg (convex_Icc _ _) cont ?_
        intro x hx
        rw [(p.derivative x).deriv]
        rcases p.between x (interior_subset hx) with a | a
        · exact a.2.trans_lt neg.2
        · exact a.2.trans_lt neg.1
      refine ⟨hi.injOn, ?_⟩
      have e := (hi l h v.1).le
      unfold u
      rw [min_eq_right e, max_eq_left e]
      exact Subset.antisymm hi.antitoneOn.image_Icc_subset (intermediate_value_Icc' v.1.le cont)
  refine branch (d := p.slope) measurableSet_Icc measurableSet_Icc im.1
    (fun x _ => p.derivative x) im.2 (Filter.Eventually.of_forall ?_) ?_ ?_
  · exact fun x hx => indicator_of_not_mem hx _
  · exact fun y hy => if_neg (fun e => hy e)
  · intro x hx
    have good : p.f x ∈ u := im.2 ▸ mem_image_of_mem p.f hx
    have nz : p.slope x ≠ 0 := by
      rcases v.2 with a | a <;> rcases p.between x hx with j | j <;> linarith
    have disc : p.b^2 - 4*p.a*p.c + 4*p.a*p.f x = p.slope x ^ 2 := by unfold f slope; ring
    rw [pdf, if_pos (mem_Icc.mp good), disc, Real.sqrt_sq_eq_abs, Uniform.pdf,
      indicator_of_mem hx, mul_left_comm, mul_inv_cancel₀ (abs_ne_zero.mpr nz), mul_one]

theorem inverse : Transport (Uniform.pdf p.l p.h) (fun x => (p.f x)⁻¹) p.inversePdf := by
  simpa [fraction] using (changeOfVariable v).comp (fraction_transport p.pdf 0 1 1 0 (by norm_num) (by norm_num))

theorem unit : massValue (law p.inversePdf) = some 1 :=
  (inverse v).unit (Uniform.mass_one v.1)

theorem report (pole : ℝ)
    {w : ℝ → Option ℝ} {k : ℝ → Option (D (D ℝ))}
    (hw : ∀ x, w x = some (Uniform.pdf p.l p.h x))
    (hk : ∀ x, ∃ y, k x = some (.dirac y))
    (good : ∀ x, x ≠ pole → x ∈ Icc p.l p.h → k x = some (.dirac (.dirac (p.f x)⁻¹))) :
    MarkedBoundedEq (bindValue (weightValue (some w) lebesgueValue) (some k))
      (withFailure (law p.inversePdf) 0) :=
  checkedAt pole (weights hw) (inverse v) hk (fun x hx hp => good x hx (support hp))

open scoped QSym.Readable

omit v in
private theorem test (x : ℝ) :
    Value.nonzero (some x) = if x = 0 then some false else some true := by
  by_cases h : x = 0 <;> simp [Value.nonzero, h]

macro "qsym_arc_valid" : tactic => `(tactic| norm_num [valid, slope])

macro "qsym_arc_simp" : tactic => `(tactic| (
  norm_num [f, Functions.castQR, Functions.castZQ, Functions.castNZ,
    Function1.apply, Function2.apply, Functions.powRN, Value.mul, Value.add, Value.and,
    test, Value.inv, Binding.conditionalValue, zeroValue]
))

macro "qsym_arc_cases" : tactic => `(tactic| (
  qsym_arc_simp
  all_goals split_ifs <;> simp_all [Value.and, Binding.conditionalValue, Value.mul]
  all_goals try (exfalso; nlinarith (config := {splitNe := true}))
))

macro "qsym_arc_rows" : tactic => `(tactic| (
  intro x
  qsym_arc_cases
))

macro "qsym_arc_value" : tactic => `(tactic| (
  intro x hx h
  obtain ⟨hl,hu⟩ := h
  norm_num at hl hu
  qsym_arc_cases
  all_goals apply inv_injective <;> norm_num [mul_inv] <;> ring
))

#qsym_check_axioms report
#qsym_check_axioms unit
end Arc
end QSym.Distribution.ImageDensity.Quadratic
