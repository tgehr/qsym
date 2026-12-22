import QSym.OrderFold
import QSym.GaussianThird
import QSym.UniformOrder

noncomputable section
namespace QSym.Distribution.OrderFold
open MeasureTheory Set Selector Gaussian.Order

theorem normal (top : Bool) (m v : ℝ) (h : 0 < v) : Family top (bell m v) :=
  ⟨bellValid m v h,chance_measurable top m h,chance_mem top m h⟩

theorem triple (top : Bool) (m v : ℝ) (hv : 0 < v) :
    (∫ x, pdf top (bell m v) 2 x * x) =
      m + (if top then 1 else -1) * (3/2) * Real.sqrt (v / Real.pi) := by
  have mass := total (normal top m v hv) 2
  simp only [pdf, Nat.cast_ofNat] at mass ⊢
  exact third top m hv mass

theorem pair (top : Bool) (m v : ℝ) (hv : 0 < v) :
    (∫ x, pdf top (bell m v) 1 x * x) =
      m + (if top then 1 else -1) * Real.sqrt (v / Real.pi) := by
  simp only [pdf, Nat.cast_one]
  exact pair_mean top m hv

theorem uniform (top : Bool) (l u : ℝ) (h : l < u) : Family top (box l u) := by
  refine ⟨boxValid l u h,?_,?_⟩
  · cases top <;> unfold fraction <;> simp [box] <;> fun_prop
  intro x
  have pos := sub_pos.mpr h
  have nn : 0 ≤ max (min x u - l) 0 * (u-l)⁻¹ := by positivity
  have le : max (min x u - l) 0 * (u-l)⁻¹ ≤ 1 :=
    (mul_inv_le_iff₀ pos).mpr (by rw [one_mul]; exact max_le (sub_le_sub_right (min_le_right _ _) _) pos.le)
  cases top <;> simp only [fraction,box,Bool.false_eq_true, if_false, if_true,mem_Icc] <;>
    constructor <;> linarith

theorem uniform_first (l u : ℝ) : Integrable (fun x => (box l u).pdf x * x) := by
  have hi : IntegrableOn (fun x : ℝ => (u-l)⁻¹*x) (Icc l u) :=
    (show Continuous (fun x : ℝ => (u-l)⁻¹*x) by fun_prop).integrableOn_Icc
  refine ((integrable_indicator_iff measurableSet_Icc).mpr hi).congr
    (Filter.Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ Icc l u <;> simp [hx, box, Uniform.pdf]

theorem uniform_moment (top : Bool) (l u : ℝ) (h : l < u) (n : ℕ) :
    (∫ x, pdf top (box l u) n x * x) = Uniform.Order.average top l u n := by
  have e : pdf top (box l u) n = Uniform.Order.density top l u n := by
    funext x
    by_cases hx : x ∈ Icc l u
    · have nonzero := sub_ne_zero.mpr h.ne'
      have eq : 1 - (x-l)*(u-l)⁻¹ = (u-x)/(u-l) := by field_simp
      cases top <;>
        simp [pdf,fraction,box,Uniform.pdf,hx,Uniform.Order.density,Uniform.Order.slope,
          Uniform.Order.coordinate,min_eq_left hx.2,max_eq_left (sub_nonneg.mpr hx.1),eq] <;>
        ring
    · simp [pdf,box,Uniform.pdf,hx,Uniform.Order.density]
  rw [e, Uniform.Order.moment top h]

-- The same path witness works in either clock direction and for both
-- raw and conditional observations. The seed must itself be independent.
macro "qsym_order_step " top:term:max p:term:max w:tactic : tactic =>
  `(tactic| (
    apply step_eq $top $p
    · ($w:tactic)
    intro y
    norm_num [rank, max_def, min_def, Bool.cond_eq_ite, Binding.conditionalValue, Value.lt, Value.le,
      Value.not,diracValue]
    all_goals try split_ifs
    all_goals first | rfl | (simp <;> intros <;> linarith) | (intros; linarith)
  ))

macro "qsym_order_rows " top:term:max p:term:max n:term:max h:term:max w:tactic : tactic =>
  `(tactic| (
    · ($w:tactic)
    intro s f hf
    first
    | (first
       | refine down $h $n ImageEq.singleton hf ?_ ?_
       | refine up $h $n ImageEq.singleton hf ?_ ?_)
      · norm_num [Functions.castQR, Functions.castZQ, Functions.castNZ, Function1.apply, Tensor.pairValue,
          Tensor.consValue, Tensor.nilValue, ImageEq.singleton] <;> rfl
      constructor
      · intro g x
        unfold ImageEq.singleton
        qsym_counted_simpa <;> rfl
      intro g i x
      unfold ImageEq.singleton
      qsym_counted_simpa
      apply congrArg (fun m => GraphFibre.realBindValue m _)
      qsym_order_step $top $p ($w:tactic)
    | repeat (
        refine more $h _ _ hf _ ?_ ?_
        · qsym_order_step $top $p ($w:tactic)
        intro)
      refine last $h _ _ hf ?_ ?_
      · qsym_order_step $top $p ($w:tactic)
      intro
      rfl
  ))

macro "qsym_order_use " top:term:max p:term:max n:term:max h:term:max intg:term:max ev:tactic : tactic =>
  `(tactic| (
    qsym_loop_evaluate
    first
    | refine normalized (report $top $p $n $h ?_ ?_)
    | refine (report $top $p $n $h ?_ ?_).2
    | refine conditional (mean $top $p $n $h $intg (by ($ev:tactic)) ?_ ?_)
    | refine (mean $top $p $n $h $intg (by ($ev:tactic)) ?_ ?_).2
  ))

macro "qsym_bell_fold " top:term:max m:term:max v:term:max n:term:max : tactic =>
  `(tactic| (
    qsym_order_use $top (bell $m $v) $n (normal $top $m $v (by norm_num))
      (integrable_first $m (v := $v) (by norm_num))
      (first | rw [triple $top $m $v (by norm_num)]; norm_num <;> ring
             | rw [pair $top $m $v (by norm_num)]; norm_num <;> ring)
    qsym_order_rows $top (bell $m $v) $n (normal $top $m $v (by norm_num))
      (intro t; simp only [bell]; qsym_gauss_weight)
  ))

macro "qsym_box_fold " top:term:max l:term:max u:term:max n:term:max : tactic =>
  `(tactic| (
    qsym_order_use $top (box $l $u) $n (uniform $top $l $u (by norm_num))
      (uniform_first $l $u)
      (rw [uniform_moment $top $l $u (by norm_num)]; norm_num [Uniform.Order.average])
    qsym_order_rows $top (box $l $u) $n (uniform $top $l $u (by norm_num))
      (simp only [box]; qsym_uniform_weight $l $u)
  ))

end QSym.Distribution.OrderFold
