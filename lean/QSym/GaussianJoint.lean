import QSym.GaussianImage
import QSym.ProjectionExt

/-! Check a joint output in a possibly different set of coordinates from
the draws. Proving the law of each coordinate in isolation would lose
their dependence. We compare every scalar projection, then use uniqueness
of finite measures. The coordinate means use unbounded scores separately. -/
noncomputable section
namespace QSym.Distribution.Gaussian.Posterior
open MeasureTheory Projected
variable {n : ℕ}
private abbrev V (n : ℕ) := Fin n → ℝ

def dot (t x : V n) : ℝ := ∑ i, t i * x i

def Joint (center : V n) (p r : Option (D (D (V n)))) : Prop :=
  (∃ z, 0 < z ∧ massValue p = some z ∧
    ∀ f : D (V n) → ℝ, Measurable (fun x => f (.dirac x)) →
      (∃ C, ∀ x, ‖f (.dirac x)‖ ≤ C) → pair (scaleValue (some z⁻¹) p) f = pair r f) ∧
  ∀ i : Fin n, ConditionalMean (bindValue p (some some)) (fun x => x i) (center i)

theorem equalProjections {center : V n} {q r : Option (D (V n))}
    (hq : Represented q) (hr : Represented r)
    (h : ∀ t : V n, ∃ v : ℝ, Line q (dot t) (dot t center) v ∧ Line r (dot t) (dot t center) v) :
    ∀ f : V n → ℝ, Measurable f → (∃ C, ∀ x, ‖f x‖ ≤ C) → pair q f = pair r f := by
  obtain ⟨μ,hm,U⟩ := hq
  obtain ⟨ν,hn,W⟩ := hr
  have eq : μ = ν := by
    apply projection_ext
    intro t f hf hb
    obtain ⟨v,l,u⟩ := h t
    have same : pair (image q (dot t)) f = pair (image r (dot t)) f :=
      (l.1 f hf hb).trans (u.1 f hf hb).symm
    have me : Measurable (f ∘ dot t) := hf.comp (by unfold dot; fun_prop)
    have bo : ∃ C, ∀ x, ‖(f ∘ dot t) x‖ ≤ C :=
      ⟨hb.choose,fun x => hb.choose_spec (dot t x)⟩
    rw [image_pair, image_pair, U _ me bo, W _ me bo] at same
    exact Option.some.inj same
  subst ν
  exact fun f hf hb => (U f hf hb).trans (W f hf hb).symm

theorem projectionMeans {center : V n} {p q r : Option (D (V n))}
    (hp : Normalized p q)
    (h : ∀ t : V n, ∃ v : ℝ, Line q (dot t) (dot t center) v ∧ Line r (dot t) (dot t center) v) :
    ∀ i : Fin n, ConditionalMean p (fun x => x i) (center i) := by
  intro i
  apply hp.mean
  obtain ⟨v,l,_⟩ := h (Pi.single i 1)
  have axis : dot (Pi.single i 1) = fun x : V n => x i := by
    funext x
    simp [dot, Pi.single_apply]
  rw [axis] at l
  exact lineMean l

theorem joint {center : V n} {p : Option (D (D (V n)))} {r : Option (D (V n))}
    (q : Option (D (V n))) (hp : Matches p q) (hq : Represented q) (hr : Represented r)
    (h : ∀ t : V n, ∃ v : ℝ, Line q (dot t) (dot t center) v ∧ Line r (dot t) (dot t center) v) :
    Joint center p (withFailure r 0) := by
  constructor
  · obtain ⟨z,hz,mz,he⟩ := hp.1
    refine ⟨z,hz,mz,fun f hf hb => (he f).trans ?_⟩
    change pair _ _ = pair _ _
    rw [mark, mark]
    exact equalProjections hq hr h _ hf hb
  · exact projectionMeans hp.2 h

#qsym_check_axioms joint

macro "qsym_posterior_image" : tactic => `(tactic| (
  apply represented
  repeat' (refine imageDraw (by fun_prop) (by norm_num) ?_)
  apply imagePoint
  apply measurable_pi_lambda
  intro i
  fin_cases i <;> simp <;> fun_prop
))

end QSym.Distribution.Gaussian.Posterior
