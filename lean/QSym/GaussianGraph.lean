import QSym.WeightedGraph
import QSym.GaussianConvolution

/-! Normalizing an affine graph against a quadratic exponential. We
check ratios against the value at zero. This avoids choosing any normal
form for positive constants such as products of Gaussian normalizers. -/
noncomputable section
namespace QSym.Distribution.Gaussian
open MeasureTheory
variable {α : Type}

def graph (m v : ℝ) (g : ℝ → α) : D α :=
  .density (fun y => some (pdf m v y)) (fun y => some (g y))

def row (q : ℝ → Option ℝ) (k : ℝ → Option (D α)) (x : ℝ) (f : α → ℝ) :=
  integrate ((scaleValue (Value.mul (some 1) (q x)) (k x)).getD .invalid) (fun z => some (f z))

theorem graph_report (m v c d : ℝ) (g : ℝ → α)
    {q : ℝ → Option ℝ} {k : ℝ → Option (D α)}
    (hv : 0 < v) (hc : c ≠ 0)
    (positive : ∃ w : ℝ, 0 < w ∧ row q k 0 (fun _ => 1) = some w)
    (action : ∀ (f : α → ℝ) (x : ℝ),
      Value.mul (some (pdf m v d)) (row q k x f) =
      Value.mul (row q k 0 (fun _ => 1)) (some (pdf m v (c*x+d) * f (g (c*x+d))))) :
    Normalized (bindValue (weightValue (some q) lebesgueValue) (some k))
      (some (graph m v g)) := by
  obtain ⟨w, hw, hw0⟩ := positive
  have hp : 0 < pdf m v d := by unfold pdf; positivity
  let z := |c|⁻¹ * w / pdf m v d
  have hz : 0 < z := by unfold z; positivity
  have raw : TotalEq (bindValue (weightValue (some q) lebesgueValue) (some k))
      (scaleValue (some z) (some (graph m v g))) := by
    intro f
    change partialIntegral volume (fun x => row q k x f) =
      Value.mul (some z) (partialIntegral volume (fun y => some (pdf m v y * f (g y))))
    rw [← partialIntegral_scale_nonzero volume z hz.ne']
    apply GraphFibre.affine_integral c d hc
    intro x
    have h := action f x
    rw [hw0] at h
    cases hr : row q k x f <;> simp [hr, Value.mul] at h ⊢
    unfold z
    field_simp
    linear_combination -|c| * h
  refine ⟨z, hz, ?_, ?_⟩
  · have hg : massValue (some (graph m v g)) = some 1 := mass_one m hv
    rw [raw.mass, mass_scaleValue, hg]
    simp [Value.mul]
  · intro f
    change Value.mul (some z⁻¹) (partialIntegral volume (fun x => row q k x f)) =
      integrate (graph m v g) (fun x => some (f x))
    have h := raw f
    change partialIntegral volume (fun x => row q k x f) =
      Value.mul (some z) (integrate (graph m v g) (fun x => some (f x))) at h
    rw [h]
    cases integrate (graph m v g) (fun x => some (f x)) <;> simp [Value.mul, ← mul_assoc, hz.ne']

theorem graph_mean (m v : ℝ) (g : ℝ → α) {source : Option (D α)}
    {f : α → ℝ} {value : ℝ} (hv : 0 < v)
    (h : Normalized source (some (graph m v g)))
    (hl : ∀ x : ℝ, f (g x) = (f (g 1)-f (g 0))*x + f (g 0))
    (hv' : f (g m) = value) : ConditionalMean source f value := by
  apply h.mean
  change partialIntegral volume (fun x => some (pdf m v x * f (g x))) = some value
  rw [← hv']
  let c := f (g 1) - f (g 0)
  let d := f (g 0)
  have he : ∀ x, f (g x) = c*x+d := hl
  simp_rw [he]
  by_cases hc : c = 0
  · simp only [hc, zero_mul, zero_add]
    rw [Convolution.partial_of_integrable ((integrable m hv).mul_const d),
      integral_mul_const, integral m hv, one_mul]
  · have hs (x : ℝ) : some (pdf m v x * (c*x+d)) =
        Value.mul (some c) (some (pdf m v x * (x+d/c))) := by
      simp only [Value.mul, Option.some.injEq]
      field_simp
      ring_nf
      simp
    simp_rw [hs]
    rw [partialIntegral_scale_nonzero volume c hc, shift_mean m hv]
    simp [Value.mul]
    field_simp
    ring

def factored (x a : ℝ) := Real.exp x * a
theorem factor_exp (x : ℝ) : Real.exp x = factored x 1 := by simp [factored]
theorem factor_left (x a b : ℝ) : factored x a * b = factored x (a*b) := by simp [factored, mul_assoc]
theorem factor_right (x a b : ℝ) : a * factored x b = factored x (a*b) := by simp [factored, mul_left_comm]
theorem factor_flat (x y a : ℝ) : factored x (factored y a) = factored (x+y) a := by
  simp [factored, Real.exp_add, mul_assoc]
theorem factor_pair (x y a b : ℝ) : factored x a * factored y b = factored (x+y) (a*b) := by
  simp [factored, Real.exp_add, mul_mul_mul_comm]

#qsym_check_axioms graph_report
#qsym_check_axioms graph_mean

theorem graph_real {q : Option (D ℝ)} {k : Option (ℝ → Option (D ℝ))} {law : Option (D ℝ)}
    (h : Normalized (bindValue q k) law) : Normalized (GraphFibre.realBindValue q k) law := by
  obtain ⟨z, hz, hq, ht⟩ := h
  have eq : TotalEq (GraphFibre.realBindValue q k) (bindValue q k) :=
    GraphFibre.realBind_total q k
  refine ⟨z, hz, eq.mass.trans hq, fun f => ?_⟩
  rw [← ht]
  have scaled (p : Option (D ℝ)) : (scaleValue (some z⁻¹) p).bind (fun d => integrate d (fun x => some (f x))) =
      Value.mul (some z⁻¹) (p.bind (fun d => integrate d (fun x => some (f x)))) := by
    cases p <;> rfl
  rw [scaled, scaled, eq f]

macro "qsym_gaussian_graph " m:term:max v:term:max c:term:max d:term:max g:term:max : tactic => `(tactic| (
  try simp only [Readable.vector, Readable.consV, Readable.nilV]
  qsym_gauss_eval
  try refine graph_mean $m $v $g (by norm_num) ?_ (by intro x; norm_num <;> ring) (by norm_num)
  try apply graph_real
  refine graph_report $m $v $c $d $g (by norm_num) (by norm_num) ?_ ?_
  · norm_num [row, Tensor.consValue, Tensor.nilValue, Functions.castQR, Functions.castZQ, Functions.castNZ,
      Functions.sqrtR, Functions.expR, Functions.pi, Function1.apply, Value.inv, Value.mul,
      Real.pi_pos.le, Real.pi_pos.ne', scaleValue, integrate]
    all_goals first | positivity | exact ⟨_, by positivity, rfl⟩
  intro f x
  norm_num [row, pdf, Tensor.consValue, Tensor.nilValue, Functions.castQR, Functions.castZQ, Functions.castNZ,
    Functions.sqrtR, Functions.expR, Functions.pi, Function1.apply, Value.inv, Value.mul,
    Real.pi_pos.le, Real.pi_pos.ne', scaleValue, integrate]
  all_goals simp only [factor_exp, factor_left, factor_right, factor_pair, factor_flat]
  all_goals try congr 1 <;> ring_nf
  all_goals repeat' first | rfl | (funext i; fin_cases i <;> norm_num [eval_product_cons] <;> ring1) | congr 1
))
end QSym.Distribution.Gaussian
