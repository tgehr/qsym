import QSym.ImageDensity

/-! An invertible fractional linear coordinate sends a density to a
density. Its pole is discarded on total observations only. -/
noncomputable section
namespace QSym.Distribution.ImageDensity
open MeasureTheory Set Filter GraphFibre Convolution

def fraction (a b c d x : ℝ) := (a*x+b)/(c*x+d)

def fractional (a b c d : ℝ) (p : ℝ → ℝ) (y : ℝ) :=
  |a*d-b*c| / (a-c*y)^2 * p ((d*y-b)/(a-c*y))

theorem fraction_transport (p : ℝ → ℝ) (a b c d : ℝ) (hc : c ≠ 0)
    (h : a*d-b*c ≠ 0) : Transport p (fraction a b c d) (fractional a b c d p) := by
  have det (x : ℝ) (hx : c*x+d ≠ 0) :
      a-c*fraction a b c d x = (a*d-b*c)/(c*x+d) := by
    unfold fraction
    field_simp
    ring
  have inv (x : ℝ) (hx : c*x+d ≠ 0) :
      (d*fraction a b c d x-b)/(a-c*fraction a b c d x) = x := by
    rw [det x hx]
    unfold fraction
    field_simp
    ring
  refine branch (s := {x | c*x+d ≠ 0}) (u := {y | a-c*y ≠ 0})
    (d := fun x => (a*d-b*c)/(c*x+d)^2)
    (isOpen_ne_fun (by fun_prop) (by fun_prop)).measurableSet
    (isOpen_ne_fun (by fun_prop) (by fun_prop)).measurableSet
    ?_ ?_ ?_ ?_ ?_ ?_
  · intro x hx y hy eq
    rw [← inv x hx, eq, inv y hy]
  · intro x hx
    change c*x+d ≠ 0 at hx
    unfold fraction
    apply (((hasDerivAt_id' x).const_mul a |>.add_const b).div
      ((hasDerivAt_id' x).const_mul c |>.add_const d) hx).congr_deriv
    ring
  · ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      change a-c*fraction a b c d x ≠ 0
      rw [det x hx]
      exact div_ne_zero h hx
    intro hy
    change a-c*y ≠ 0 at hy
    have nz : c*((d*y-b)/(a-c*y))+d = (a*d-b*c)/(a-c*y) := by
      field_simp
      ring
    refine ⟨(d*y-b)/(a-c*y), show c*((d*y-b)/(a-c*y))+d ≠ 0 by
      rw [nz]; exact div_ne_zero h hy, ?_⟩
    unfold fraction
    rw [nz]
    field_simp
    ring
  · filter_upwards [show ∀ᵐ x : ℝ, x ≠ -d/c from by simp [ae_iff]] with x hx hn
    change ¬ c*x+d ≠ 0 at hn
    exact False.elim (hx ((eq_div_iff hc).mpr (by linarith [not_not.mp hn])))
  · intro y hy
    change ¬ a-c*y ≠ 0 at hy
    simp [fractional, not_not.mp hy]
  · intro x hx
    change c*x+d ≠ 0 at hx
    dsimp only [fractional]
    rw [inv x hx, det x hx, abs_div, abs_of_nonneg (sq_nonneg (c*x+d)), ← mul_assoc,
      div_pow, ← sq_abs (a*d-b*c)]
    have hh := abs_ne_zero.mpr h
    field_simp
    rw [← mul_assoc |a*d-b*c|, ← sq, sq_abs]
    ring

/-- An affine coordinate can be used on either side of any transport,
including a branch that is undefined on a null part of the support. -/
def affineImage (k r : ℝ) (p : ℝ → ℝ) (y : ℝ) := |k|⁻¹ * p ((y-r)/k)

theorem affine_transport (p : ℝ → ℝ) (k r : ℝ) (hk : k ≠ 0) :
    Transport p (fun x => k*x+r) (affineImage k r p) := by
  refine branch (d := fun _ => k) MeasurableSet.univ MeasurableSet.univ
    (fun _ _ _ _ h => mul_left_cancel₀ hk (add_right_cancel h))
    (fun x _ => ((hasDerivAt_id' x).const_mul k |>.add_const r).congr_deriv (by simp)) ?_
    (Eventually.of_forall (by simp)) (by simp) ?_
  · refine Set.eq_univ_of_forall (fun y => ⟨(y-r)/k, mem_univ _, ?_⟩)
    simp [mul_div_cancel₀ _ hk]
  · intro x _
    dsimp only [affineImage]
    rw [add_sub_cancel_right, mul_div_cancel_left₀ _ hk, ← mul_assoc,
      mul_inv_cancel₀ (abs_ne_zero.mpr hk), one_mul]

theorem support {l h x : ℝ} (hp : Uniform.pdf l h x ≠ 0) : x ∈ Icc l h :=
  Classical.byContradiction fun hn => hp (indicator_of_not_mem hn _)

theorem affine_log (l h k r a b : ℝ) (hk : k ≠ 0) (ha : a ≠ 0)
    (hl : 0 ≤ k*l+r) (hh : 0 ≤ k*h+r) :
    Transport (Uniform.pdf l h) (fun x => a*Real.log (k*x+r)+b)
      (affineImage a b (logarithm (affineImage k r (Uniform.pdf l h)))) := by
  refine ((affine_transport _ k r hk).comp (log _ ?_)).comp (affine_transport _ a b ha)
  intro y hy
  apply mul_eq_zero_of_right
  by_contra hp
  obtain ⟨u,v⟩ := support hp
  have eq : k*((y-r)/k)+r = y := by rw [mul_div_cancel₀ _ hk, sub_add_cancel]
  rcases lt_or_gt_of_ne hk with hn|hn
  · linarith [mul_le_mul_of_nonpos_left v hn.le]
  · linarith [mul_le_mul_of_nonneg_left u hn.le]

macro "qsym_fraction_simp" : tactic => `(tactic| (
  norm_num [Functions.castQR, Functions.castZQ, Functions.castNZ, Function1.apply, Function2.apply,
    Functions.logR, Value.lt, Value.nonzero, Value.inv, Value.add, Value.mul, Value.not, Binding.conditionalValue,
    zeroValue, bindValue, Distribution.bind, massValue, integrate, fraction, div_eq_mul_inv]
))

macro "qsym_fraction_rows" : tactic => `(tactic| (
  intro x
  qsym_fraction_simp
  all_goals split_ifs <;> first | contradiction | (qsym_fraction_simp; done) | linarith (config := {splitNe := true})
))

macro "qsym_fraction_point" : tactic => `(tactic| (
  intro x hx _
  qsym_fraction_simp
  all_goals split_ifs <;> first
    | contradiction
    | (exfalso; apply hx; linarith)
    | (qsym_fraction_simp <;> ring_nf <;> first | rfl | (simp; done) | (field_simp <;> ring))
))

macro "qsym_affine_log_point" : tactic => `(tactic| (
  intro x hx hp
  obtain ⟨hl, hu⟩ := support hp
  qsym_fraction_simp
  all_goals split_ifs <;> first
    | contradiction
    | (exfalso; apply hx; linarith)
    | linarith
    | (qsym_fraction_simp <;> ring_nf <;> first | rfl | simp)
))

#qsym_check_axioms fraction_transport
#qsym_check_axioms affine_log
end QSym.Distribution.ImageDensity
