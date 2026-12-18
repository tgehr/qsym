import QSym.UniformGraph
import QSym.RawObservation
import QSym.IntegrationLaws
import QSym.AxiomCheck

noncomputable section
namespace QSym.Distribution.Uniform
open MeasureTheory Set
variable {α : Type}

/-- Check the likelihood together with the source density. Only their
product has to be constant on the surviving interval. The test is total,
but its integral need not exist. -/
theorem weighted_graph_raw (m c d u v : ℝ) (g : ℝ → α)
    {q : ℝ → Option ℝ} {k : ℝ → Option (D α)}
    (hm : 0 < m) (hc : c ≠ 0)
    (action : ∀ (f : α → ℝ) (x : ℝ),
      Value.mul (some |c|⁻¹)
        (integrate ((scaleValue (Value.mul (some 1) (q x)) (k x)).getD .invalid) (fun z => some (f z))) =
        some (m * (pdf u v (c*x+d) * f (g (c*x+d))))) :
    TotalEq (bindValue (weightValue (some q) lebesgueValue) (some k))
      (scaleValue (some m) (some (graph u v g))) := by
  intro f
  change partialIntegral volume (fun x =>
    integrate ((scaleValue (Value.mul (some 1) (q x)) (k x)).getD .invalid) (fun z => some (f z))) =
      Value.mul (some m) (partialIntegral volume (fun y => some (pdf u v y * f (g y))))
  rw [← partialIntegral_scale_nonzero volume m hm.ne']
  exact GraphFibre.affine_integral c d hc _ _ (fun x => (action f x).symm)

theorem weighted_graph_normalize (m u v : ℝ) (g : ℝ → α) {source : Option (D α)}
    (hm : 0 < m) (huv : u < v)
    (h : TotalEq source (scaleValue (some m) (some (graph u v g)))) :
    Normalized source (some (graph u v g)) := by
  refine ⟨m, hm, ?_, ?_⟩
  · have hg : massValue (some (graph u v g)) = some 1 := mass_one huv
    rw [h.mass, mass_scaleValue, hg]
    simp [Value.mul]
  · intro f
    have scale : (scaleValue (some m⁻¹) source).bind (fun z => integrate z (fun x => some (f x))) =
        Value.mul (some m⁻¹) (source.bind fun z => integrate z (fun x => some (f x))) := by
      cases source <;> rfl
    rw [scale, h f]
    change Value.mul (some m⁻¹) (Value.mul (some m) (integrate (graph u v g) _)) =
      integrate (graph u v g) _
    cases integrate (graph u v g) (fun x => some (f x)) <;> simp [Value.mul, ← mul_assoc, hm.ne']

theorem weighted_graph_mean (m u v : ℝ) (g : ℝ → α) {source : Option (D α)}
    {f : α → ℝ} {value : ℝ} (hm : 0 < m) (huv : u < v)
    (h : TotalEq source (scaleValue (some m) (some (graph u v g))))
    (hl : ∀ x : ℝ, f (g x) = (f (g 1)-f (g 0))*x + f (g 0))
    (hv : m * f (g ((u+v)/2)) = value) : RawIntegral source f value := by
  obtain ⟨z, _, hz, he⟩ := graph_mean u v g huv (weighted_graph_normalize m u v g hm huv h) hl rfl
  have hg : massValue (some (graph u v g)) = some 1 := mass_one huv
  rw [h.mass, mass_scaleValue, hg] at hz
  simp [Value.mul] at hz
  unfold RawIntegral
  rw [he, ← hv, hz]

#qsym_check_axioms weighted_graph_raw
#qsym_check_axioms weighted_graph_normalize
#qsym_check_axioms weighted_graph_mean

theorem real_graph {q : Option (D ℝ)} {k : Option (ℝ → Option (D ℝ))} {law : Option (D ℝ)}
    (h : TotalEq (bindValue q k) law) : TotalEq (GraphFibre.realBindValue q k) law :=
  fun f => (GraphFibre.realBind_total q k f).trans (h f)

macro "qsym_weighted_graph " m:term:max c:term:max d:term:max
    u:term:max v:term:max g:term:max : tactic => `(tactic| (
  try simp only [Readable.vector, Readable.consV, Readable.nilV]
  qsym_uniform_eval
  first
  | refine weighted_graph_normalize $m $u $v $g (by norm_num) (by norm_num) ?_
  | refine graph_mean $u $v $g (by norm_num)
      (weighted_graph_normalize $m $u $v $g (by norm_num) (by norm_num) ?_)
      (by intro x; norm_num <;> ring) (by norm_num)
  | refine weighted_graph_mean $m $u $v $g (by norm_num) (by norm_num) ?_
      (by intro x; norm_num <;> ring) (by norm_num)
  | skip
  try apply real_graph
  refine weighted_graph_raw $m $c $d $u $v $g (by norm_num) (by norm_num) ?_
  intro f x
  norm_num [Tensor.consValue, Tensor.nilValue, Functions.castQR, Functions.castZQ, Functions.castNZ,
    Function1.apply, Value.le, Partition.both, Partition.mask_value, Bool.cond_eq_ite, Value.mul, scaleValue, integrate,
    pdf, Set.indicator, mem_Icc, abs_div]
  all_goals try split_ifs
  all_goals norm_num
  all_goals try simp only [not_and_or] at *
  all_goals (repeat' first | casesm _ ∧ _ | casesm _ ∨ _)
  all_goals try linarith
  all_goals ring_nf
  all_goals first | rfl | (congr 1; funext i) | (congr 1; congr 1; funext i)
  all_goals fin_cases i <;> norm_num [eval_product_cons] <;> ring
))

end QSym.Distribution.Uniform
