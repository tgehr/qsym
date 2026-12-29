import QSym.GaussianRadius
import QSym.RawObservation

/-! Bounded measurable probes through independent Gaussian draws.
Establish integrability for every fixed set of outer coordinates before
changing the order of integration. -/
noncomputable section
namespace QSym.Distribution.Gaussian.Ratio
open MeasureTheory

structure Good {α : Type} [MeasurableSpace α] (f : α → ℝ) (C : ℝ) : Prop where
  meas : Measurable f
  bound : ∀ x, ‖f x‖ ≤ C

variable {α β : Type} [MeasurableSpace α] [MeasurableSpace β] {C v : ℝ}

theorem Good.comp {f : α → ℝ} {g : β → α} (h : Good f C) (hg : Measurable g) :
    Good (fun x => f (g x)) C := ⟨h.meas.comp hg, fun x => h.bound (g x)⟩

theorem Good.section_at {g : α × ℝ → ℝ} (h : Good g C) (x : α) :
    Good (fun y => g (x,y)) C :=
  h.comp (g:=fun y => (x,y)) (by fun_prop)

theorem Good.integrable {g : ℝ → ℝ} (h : Good g C) (hv : 0 < v) :
    Integrable (fun x => pdf 0 v x * g x) :=
  Radius.test (Gaussian.integrable 0 hv) measurable_id h.meas ⟨_,h.bound⟩

def avg (v : ℝ) (f : ℝ → ℝ) := ∫ x, pdf 0 v x * f x

theorem Good.avg {g : α × ℝ → ℝ} (h : Good g C) (hv : 0 < v) :
    Good (fun a => Ratio.avg v (fun x => g (a,x))) C := by
  have meas : Measurable (fun p : α × ℝ => pdf 0 v p.2 * g p) :=
    Measurable.mul (by unfold pdf; fun_prop) h.meas
  refine ⟨(meas.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable, fun a => ?_⟩
  refine norm_integral_le_integral_norm _ |>.trans ?_
  apply le_trans (integral_mono ((h.section_at a).integrable hv).norm
    ((Gaussian.integrable 0 hv).mul_const C) ?_)
  · rw [integral_mul_const, Gaussian.integral 0 hv, one_mul]
  · intro x
    have hx : 0 ≤ pdf 0 v x := by unfold pdf; positivity
    simp only [norm_mul, Real.norm_of_nonneg hx]
    exact mul_le_mul_of_nonneg_left (h.bound _) hx

theorem swap (hv : 0 < v) (F : ℝ → ℝ → ℝ) (hg : Good (Function.uncurry F) C) :
    avg v (fun x => avg v (F x)) = avg v (fun y => avg v (fun x => F x y)) := by
  let p := pdf 0 v
  have hp := Gaussian.integrable 0 hv
  have hi := (hp.mul_prod hp).bdd_mul hg.meas.aestronglyMeasurable ⟨C, hg.bound⟩
  have hh : Integrable (Function.uncurry (fun x y => p x * (p y * F x y))) (volume.prod volume) := by
    simpa [p, Function.uncurry, mul_assoc, mul_left_comm, mul_comm] using hi
  unfold avg
  simp_rw [← integral_const_mul]
  rw [integral_integral_swap hh]
  congr with y
  congr with x
  exact mul_left_comm _ _ _

theorem step {δ : Type} {k : ℝ → Option (D δ)} {f : δ → ℝ} {g : ℝ → ℝ}
    (hv : 0 < v) (hg : Good g C) (rows : ∀ x, RawIntegral (k x) f (g x)) :
    RawIntegral (bindValue (Convolution.law (pdf 0 v)) (some k)) f (avg v g) := by
  let p : D ℝ := .density (fun x => some (pdf 0 v x)) some
  unfold RawIntegral at rows ⊢
  refine (integrate_bind p k (fun x => some (f x))).trans ?_
  simp_rw [rows]
  exact Convolution.partial_of_integrable (hg.integrable hv)

#qsym_check_axioms swap
#qsym_check_axioms step
end QSym.Distribution.Gaussian.Ratio
