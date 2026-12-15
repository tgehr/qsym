import QSym.UniformPartition
import QSym.DistributionAffine
import QSym.Statistics

/-! A uniform coordinate together with deterministic values on its graph. -/
namespace QSym.Distribution.Uniform
noncomputable section
open MeasureTheory Set
variable {α : Type}

/-- The density parameter is the varying output coordinate, and the
remaining entries of the graph evaluate their conditional point masses. -/
def graph (u v : ℝ) (g : ℝ → α) : D α :=
  .density (fun y => some (pdf u v y)) (fun y => some (g y))

theorem graph_report (a b c d u v : ℝ) (g : ℝ → α)
    {q : ℝ → Option ℝ} {k : ℝ → Option (D α)}
    (hab : a < b) (hc : c ≠ 0) (hp : ∀ x, q x = some (pdf a b x))
    (hw : (v-u)⁻¹ = |c|⁻¹ * (b-a)⁻¹)
    (hs : ∀ x, c*x+d ∈ Icc u v ↔ x ∈ Icc a b)
    (hk : ∀ x, k x = some (.dirac (g (c*x+d)))) :
    Normalized (bindValue (weightValue (some q) lebesgueValue) (some k)) (some (graph u v g)) := by
  rw [Convolution.weight_law hp, funext hk]
  refine ⟨1, one_pos, mass_one hab, ?_⟩
  intro f
  change Value.mul (some (1 : ℝ)⁻¹) (partialIntegral volume
    (fun x => some (pdf a b x * f (g (c*x+d))))) =
      partialIntegral volume (fun y => some (pdf u v y * f (g y)))
  rw [inv_one, Value.mul_one_left]
  apply GraphFibre.affine_integral c d hc
  intro x
  by_cases hx : x ∈ Icc a b <;> simp [Value.mul, pdf, Set.indicator, hs x, hx, hw, mul_assoc]

/-- Affine scores integrate to the value at the midpoint. The hypothesis is
proved separately for each projection of the displayed joint law. -/
theorem graph_mean (u v : ℝ) (g : ℝ → α) {source : Option (D α)}
    {f : α → ℝ} {value : ℝ} (huv : u < v)
    (h : Normalized source (some (graph u v g)))
    (hl : ∀ x : ℝ, f (g x) = (f (g 1)-f (g 0))*x + f (g 0))
    (hv : f (g ((u+v)/2)) = value) : ConditionalMean source f value := by
  apply h.mean
  change partialIntegral volume (fun x => some (pdf u v x * f (g x))) = some value
  let c := f (g 1) - f (g 0)
  let d := f (g 0)
  have he : ∀ x, f (g x) = c*x+d := hl
  rw [← hv]
  simp_rw [he]
  have hi : IntervalIntegrable (fun x : ℝ => c*x+d) volume u v :=
    (show Continuous (fun x : ℝ => c*x+d) by fun_prop).intervalIntegrable _ _
  rw [Convolution.partial_of_integrable (Partition.pdf_int huv.le hi), pairing huv.le,
      intervalIntegral.integral_add (f := fun x : ℝ => c*x)
        ((continuous_const.mul continuous_id).intervalIntegrable _ _)
        (continuous_const.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, integral_id, intervalIntegral.integral_const, smul_eq_mul]
  congr 1
  have := sub_ne_zero.mpr huv.ne'
  field_simp
  ring

macro "qsym_uniform_graph " a:term:max b:term:max c:term:max d:term:max
    u:term:max v:term:max g:term:max : tactic => `(tactic| (
  simp only [Readable.vector, Readable.consV, Readable.nilV]
  qsym_uniform_eval
  first
  | refine graph_report $a $b $c $d $u $v $g (by norm_num) (by norm_num) ?_ (by norm_num) ?_ ?_
  | refine graph_mean $u $v $g (by norm_num)
      (graph_report $a $b $c $d $u $v $g (by norm_num) (by norm_num) ?_ (by norm_num) ?_ ?_)
      (by intro x; norm_num <;> ring) (by norm_num)
  · qsym_uniform_weight $a $b
  · intro x
    simp only [mem_Icc]
    constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
  · intro x
    norm_num [Tensor.consValue, Tensor.nilValue, Functions.castQR, Functions.castZQ, Functions.castNZ, Function1.apply]
    all_goals funext i; fin_cases i <;> norm_num [eval_product_cons] <;> ring
))

end
end QSym.Distribution.Uniform
