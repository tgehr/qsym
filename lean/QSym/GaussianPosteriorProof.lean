import QSym.GaussianDirect

noncomputable section
namespace QSym.Distribution.Gaussian.Posterior
open Projected
variable {α : Type}
theorem baseScale (c : ℝ) (d : Option (D α)) : base (scaleValue (some c) d) = c*base d := by
  cases d <;> simp [base,origin,scaleValue]
theorem baseLeft (d : Option (D (D α))) :
    base (addValue (scaleValue (some 0) (some (.dirac .zero))) d) = base d := by
  cases d <;> simp [base, origin, addValue, scaleValue]
theorem baseRight (d : Option (D (D α))) :
    base (addValue d (scaleValue (some 0) (some (.dirac .zero)))) = base d := by
  cases d <;> simp [base, origin, addValue, scaleValue]
theorem basePoint (x : α) : base (point x) = 1 := rfl
theorem baseAtom (x : α) : base (some (.dirac x)) = 1 := rfl
theorem baseDraw (m v : ℝ) (k : ℝ → Option (D α)) :
    base (draw m v k) = pdf m v 0 * base (k 0) :=
  baseScale (pdf m v 0) (k 0)
theorem baseBind (p : ℝ → ℝ) (k : ℝ → Option (D α)) :
    base (bindValue (weightValue (some fun x => some (p x)) lebesgueValue) (some k)) =
    p 0 * base (k 0) := by
  rw [Convolution.weight_law (p := p) (fun _ => rfl)]
  exact baseScale (p 0) (k 0)


macro "qsym_posterior_simp" : tactic => `(tactic| (
  norm_num [base, origin, point, draw, reading, Value.Defined, Value.inv, Value.mul,
    Value.add, Tensor.consValue, Tensor.nilValue, pdf, Convolution.law, weightValue, lebesgueValue,
    densityValue, weight, scaleValue, addValue, zeroValue, bindValue, Distribution.bind,
    Functions.castNZ, Functions.castZQ, Functions.castQR, Functions.sqrtR, Functions.expR,
    Functions.pi, Function1.apply, Real.pi_pos.le, Real.pi_pos.ne']
))

macro "qsym_read_posterior" : tactic => `(tactic| (
  try simp only [Readable.vector, Readable.consV, Readable.nilV]
  qsym_gauss_eval
  try qsym_gaussian_read
  norm_num [reading, Value.inv, Value.mul, Value.add, Tensor.consValue, Tensor.nilValue, zeroValue,
    Functions.castNZ, Functions.castZQ, Functions.castQR, Functions.sqrtR, Functions.expR,
    Functions.pi, Function1.apply, Real.pi_pos.le, Real.pi_pos.ne']
  try simp only [sub_add_cancel_left, add_sub_cancel_left, add_sub_cancel_right]
))

macro "qsym_direct_posterior" : tactic => `(tactic| (
  qsym_read_posterior
  apply Direct.beginPath
  repeat' first | apply Direct.pathScale | apply Direct.pathDraw | apply Direct.pathReal
  apply Direct.pathPoint
  simp only [baseDraw, basePoint]
  refine ⟨?_, ?_, ?_⟩
  · unfold pdf; positivity
  · positivity
))

macro "qsym_posterior" : tactic => `(tactic| (
  qsym_read_posterior
  apply matchLaw
  all_goals simp only [baseDraw, baseBind, baseLeft, baseRight, basePoint, baseAtom, baseScale]
  · unfold pdf; positivity
  · positivity
))
macro "qsym_posterior_step " z:ident : tactic => `(tactic| (
  first | apply step | apply Chain.step | (apply Direct.realBalance; apply Chain.step)
  · norm_num
  · try simp only [pdf,Option.getD_some]
    positivity
  · try simp only [pdf,Option.getD_some]
    positivity
  · intro; exact ⟨_, rfl⟩
  intro $z:ident
))
macro "qsym_posterior_factor" : tactic => `(tactic| (
  first | apply factor | apply Chain.factor
  · exact ⟨_, rfl⟩
))
macro "qsym_posterior_left" : tactic => `(tactic| (
  apply zeroLeft
  · rfl
))
macro "qsym_posterior_right" : tactic => `(tactic| (
  apply zeroRight
  · rfl
))
macro "qsym_posterior_end" : tactic => `(tactic| (
  first | apply leaf | apply Chain.point
  · first | rfl | (qsym_posterior_simp <;> ring1) |
      (funext i; fin_cases i <;> qsym_posterior_simp <;> norm_num [eval_product_cons] <;> ring1)
  norm_num [pdf]
  simp only [factor_exp, factor_left, factor_right, factor_pair, factor_flat]
  congr 1 <;> ring
))
macro "qsym_posterior_line " z:ident a:term:max b:term:max w:term:max : tactic => `(tactic| (
  refine lineStep $a $b $w (by norm_num) (by positivity)
    (by norm_num [dot,Fin.sum_univ_succ] <;> ring) (by ring) ?_
  intro $z:ident
))
macro "qsym_posterior_leaf" : tactic => `(tactic| (
  apply linePoint
  norm_num [dot,Fin.sum_univ_succ] <;> ring
))
end QSym.Distribution.Gaussian.Posterior
