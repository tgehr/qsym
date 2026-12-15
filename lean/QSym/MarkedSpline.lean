import QSym.DistributionAffine
import QSym.UniformSpline
import QSym.DistributionBindObservation

/-! Point markers for checked programs. A successful return is packaged as
a Dirac and a failure as zero. The transport lemmas preserve *all* tests
on the marked law that are total on its successful points, so arbitrary
subsequent source operations are not silently moved past a convolution. -/
namespace QSym.Distribution
noncomputable section
open MeasureTheory

/-- Compare checked laws on all marker tests bounded and measurable on
successful points. The value assigned to failure is unrestricted. -/
def MarkedBoundedEq (a b : Option (D (D ℝ))) : Prop :=
  ∀ f : D ℝ → ℝ, Measurable (fun x => f (.dirac x)) →
    (∃ C, ∀ x, ‖f (.dirac x)‖ ≤ C) →
    (a.bind fun d => integrate d (fun x => some (f x))) =
    (b.bind fun d => integrate d (fun x => some (f x)))

theorem MarkedBoundedEq.mass {a b : Option (D (D ℝ))} (h : MarkedBoundedEq a b) :
    massValue a = massValue b :=
  h (fun _ => 1) measurable_const ⟨‖(1:ℝ)‖, fun _ => le_rfl⟩

/-- Tests may be partial off the support of the success injection. This
also permits testing a marker by integrating the requested score inside it. -/
def Marks (m : Option (D (D ℝ))) (d : Option (D ℝ)) : Prop :=
  ∀ (f : D ℝ → Option ℝ) (g : ℝ → ℝ), (∀ x, f (.dirac x) = some (g x)) →
    (m.bind fun a => integrate a f) =
      (d.bind fun a => integrate a (fun x => some (g x)))

namespace Marks

theorem point (x : ℝ) : Marks (some (.dirac (.dirac x))) (some (.dirac x)) :=
  fun _ _ h => h x

private theorem pairing {α β : Type} (d : Option (D α)) (k : α → Option (D β))
    (f : β → Option ℝ) :
    ((bindValue d (some k)).bind fun a => integrate a f) =
      (d.bind fun a => integrate a (fun x => (k x).bind fun b => integrate b f)) := by
  cases d with
  | none => rfl
  | some d => exact integrate_bind d k f

theorem step {α : Type} (d : Option (D α)) {p : α → Option (D (D ℝ))} {q : α → Option (D ℝ)}
    (h : ∀ x, Marks (p x) (q x)) :
    Marks (bindValue d (some p)) (GraphFibre.realBindValue d (some q)) := by
  intro f g hg
  rw [GraphFibre.realBind_total, pairing, pairing]
  simp_rw [fun x => h x f g hg]

theorem project {m d} (h : Marks m d) : TotalEq (bindValue m (some some)) d := by
  intro g
  rw [pairing]
  exact h (fun t => integrate t (fun x => some (g x))) g (fun _ => rfl)

theorem mean {m d} (h : Marks m d) {g v} (hc : ConditionalMean d g v) :
    ConditionalMean (bindValue m (some some)) g v := by
  obtain ⟨z,hz,hm,he⟩ := hc
  exact ⟨z,hz,h.project.mass.trans hm,(h.project g).trans he⟩

theorem with_failure_zero (d : Option (D ℝ)) (f : D ℝ → ℝ) :
    ((withFailure d 0).bind fun a => integrate a (fun x => some (f x))) =
      (d.bind fun a => integrate a (fun x => some (f (.dirac x)))) := by
  rw [withFailure, integrate_addValue, pairing]
  change Value.add _ (some (0 * f .zero)) = _
  rw [zero_mul, Value.add_zero_right]
  rfl

theorem mass {d : Option (D ℝ)} : massValue (withFailure d 0) = massValue d :=
  with_failure_zero d (fun _ => 1)

theorem bounded {m d e} (h : Marks m d) (hb : BoundedEq d e) :
    MarkedBoundedEq m (withFailure e 0) := by
  intro f hf hbound
  rw [with_failure_zero]
  exact (h (fun x => some (f x)) (fun x => f (.dirac x)) (fun _ => rfl)).trans
    (hb _ hf hbound)

end Marks

namespace Uniform.Spline

theorem checked {ws : List Box} {p q : Box}
    (hp : p.1 < p.2) (hq : q.1 < q.2) (hw : valid ws) {m : Option (D (D ℝ))}
    (hm : Marks m (program (ws ++ [p,q]) 0)) :
    MarkedBoundedEq m (withFailure (Convolution.law (density ws p q)) 0) :=
  hm.bounded (report hp hq hw rfl)

theorem checked_mean {ws : List Box} {p q : Box}
    (hp : p.1 < p.2) (hq : q.1 < q.2) (hw : valid ws) {m : Option (D (D ℝ))} {v : ℝ}
    (hv : mean (ws ++ [p,q]) = v) (hm : Marks m (program (ws ++ [p,q]) 0)) :
    ConditionalMean (bindValue m (some some)) (fun x => x) v :=
  hm.mean (report_mean hp hq hw hv rfl)

theorem checked_draw {a b : ℝ} {ws : List Box} {t : ℝ}
    {f : ℝ → Option ℝ} {k : ℝ → Option (D (D ℝ))}
    (hp : ∀ x, f x = some (Uniform.pdf a b x))
    (hk : ∀ x, Marks (k x) (program ws (t+x))) :
    Marks (bindValue (weightValue (some f) lebesgueValue) (some k)) (program ((a,b)::ws) t) := by
  rw [Convolution.weight_law hp]
  exact Marks.step _ hk

macro "qsym_marked_spline " ws:term:max p:term:max q:term:max : tactic => `(tactic| (
  qsym_uniform_eval
  first
  | apply checked (ws := $ws) (p := $p) (q := $q) (by norm_num) (by norm_num)
      (by qsym_spline_ranges)
  | apply checked_mean (ws := $ws) (p := $p) (q := $q) (by norm_num) (by norm_num)
      (by qsym_spline_ranges) (by norm_num [mean])
  simp only [List.cons_append, List.nil_append]
))

macro "qsym_marked_spline_draw " a:term:max b:term:max : tactic => `(tactic| (
  apply checked_draw
  · qsym_uniform_weight $a $b
  intro x
))

macro "qsym_marked_spline_done" : tactic => `(tactic| (
  simp [program, Value.and, Binding.guardValue, add_comm, add_assoc, add_left_comm]
  exact Marks.point _
))


/-- Joining a marked source in the real chart tests exactly the same
successful points. Transport across the real chart requires a total score,
which suffices at the end of the program. -/
theorem _root_.QSym.Distribution.Marks.projectReal {m d} (h : Marks m d) :
    TotalEq (GraphFibre.realBindValue m (some some)) d :=
  fun g => (GraphFibre.realBind_total m (some some) g).trans (h.project g)

/-- Transport a continuation through an invertible change of coordinates.
Its integral is partial even outside the interval, so use the strict
change of variables on the entire line, including points of weight zero. -/
theorem affine_rows {a b c d u v : ℝ} (hc : c ≠ 0)
    (hw : (v-u)⁻¹ = |c|⁻¹ * (b-a)⁻¹)
    (hs : ∀ x, c*x+d ∈ Set.Icc u v ↔ x ∈ Set.Icc a b)
    (k : ℝ → Option (D ℝ)) :
    TotalEq (GraphFibre.realBindValue (Convolution.law (Uniform.pdf a b))
      (some fun x => k (c*x+d)))
      (GraphFibre.realBindValue (Convolution.law (Uniform.pdf u v)) (some k)) := by
  intro g
  rw [Convolution.applyLaw, Convolution.applyLaw]
  apply GraphFibre.affine_integral c d hc
  intro x
  cases h : ((k (c*x+d)).bind fun m => integrate m (fun y => some (g y))) <;>
    by_cases hx : x ∈ Set.Icc a b <;>
    simp [Value.mul, Uniform.pdf, Set.indicator, hs x, hx, hw, mul_assoc]

theorem checked_affine (a b c d : ℝ) {u v : ℝ} {ws : List Box} {t : ℝ}
    {f : ℝ → Option ℝ} {k : ℝ → Option (D (D ℝ))}
    (hp : ∀ x, f x = some (Uniform.pdf a b x)) (hc : c ≠ 0)
    (hw : (v-u)⁻¹ = |c|⁻¹ * (b-a)⁻¹)
    (hs : ∀ x, c*x+d ∈ Set.Icc u v ↔ x ∈ Set.Icc a b)
    (hk : ∀ x, Marks (k x) (program ws (t+(c*x+d)))) :
    Marks (bindValue (weightValue (some f) lebesgueValue) (some k)) (program ((u,v)::ws) t) := by
  rw [Convolution.weight_law hp, program]
  intro test score he
  exact (Marks.step (Convolution.law (Uniform.pdf a b)) hk test score he).trans
    (affine_rows hc hw hs (fun y => program ws (t+y)) score)

theorem plain_affine (a b c d : ℝ) {u v : ℝ} {ws : List Box} {t : ℝ}
    {f : ℝ → Option ℝ} {k : ℝ → Option (D ℝ)}
    (hp : ∀ x, f x = some (Uniform.pdf a b x)) (hc : c ≠ 0)
    (hw : (v-u)⁻¹ = |c|⁻¹ * (b-a)⁻¹)
    (hs : ∀ x, c*x+d ∈ Set.Icc u v ↔ x ∈ Set.Icc a b)
    (hk : ∀ x, TotalEq (k x) (program ws (t+(c*x+d)))) :
    TotalEq (GraphFibre.realBindValue (weightValue (some f) lebesgueValue) (some k))
      (program ((u,v)::ws) t) := by
  rw [Convolution.weight_law hp, program]
  intro score
  refine Eq.trans ?_ (affine_rows hc hw hs (fun y => program ws (t+y)) score)
  rw [Convolution.applyLaw, Convolution.applyLaw]
  exact congrArg (partialIntegral volume) (funext fun x =>
    congrArg (Value.mul (some (Uniform.pdf a b x))) (hk x score))

theorem plain_report {ws : List Box} {p q : Box}
    (hp : p.1 < p.2) (hq : q.1 < q.2) (hw : valid ws) {d : Option (D ℝ)}
    (hd : TotalEq d (program (ws ++ [p,q]) 0)) :
    BoundedEq d (Convolution.law (density ws p q)) :=
  fun f hf hb => (hd f).trans (report hp hq hw rfl f hf hb)

theorem plain_mean {ws : List Box} {p q : Box}
    (hp : p.1 < p.2) (hq : q.1 < q.2) (hw : valid ws) {d : Option (D ℝ)} {v : ℝ}
    (hv : mean (ws ++ [p,q]) = v) (hd : TotalEq d (program (ws ++ [p,q]) 0)) :
    ConditionalMean d (fun x => x) v := by
  obtain ⟨m,hm,hz,he⟩ := report_mean hp hq hw hv rfl
  exact ⟨m,hm,hd.mass.trans hz,(hd _).trans he⟩

macro "qsym_affine_spline " ws:term:max p:term:max q:term:max : tactic => `(tactic| (
  qsym_uniform_eval
  first
  | apply plain_report (ws := $ws) (p := $p) (q := $q) (by norm_num) (by norm_num)
      (by qsym_spline_ranges)
  | apply plain_mean (ws := $ws) (p := $p) (q := $q) (by norm_num) (by norm_num)
      (by qsym_spline_ranges) (by norm_num [mean])
  simp only [List.cons_append, List.nil_append]
))

macro "qsym_spline_affine_draw " a:term:max b:term:max c:term:max d:term:max : tactic => `(tactic| (
  first
  | apply checked_affine $a $b $c $d
  | apply plain_affine $a $b $c $d
  · qsym_uniform_weight $a $b
  · norm_num
  · norm_num [abs_div]
  · intro x
    simp only [Set.mem_Icc]
    constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
  intro x
))

theorem checked_point {x y : ℝ} (h : x = y) :
    Marks (some (.dirac (.dirac x))) (program [] y) := h ▸ Marks.point x

theorem plain_point {x y : ℝ} (h : x = y) :
    TotalEq (some (.dirac x)) (program [] y) := by subst y; intro; rfl

macro "qsym_spline_affine_done" : tactic => `(tactic| (
  norm_num [Functions.castQR, Functions.castZQ, Functions.castNZ, Function1.apply,
    Value.and, Binding.guardValue]
  first | apply checked_point | apply plain_point
  ring
))

end Uniform.Spline
end
end QSym.Distribution
