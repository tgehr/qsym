import QSym.UniformProductAverage
import QSym.UniformProductRamp

/-! A two-interval spline with zero lower endpoint is a tent. Its two
interior knots need not coincide. -/
noncomputable section
namespace QSym.Distribution.Uniform.ProductAverage
open MeasureTheory Set Convolution

variable {s p q : ℝ}

theorem tent_eq (p q : ℝ) :
    tent p q = Spline.pdf [] (0,p) (0,q) :=
  (shape 0 p 0 q p q (by simp) (by simp) (by simp)).symm

theorem tent_mass (hp : 0 < p) (hq : 0 < q) : massValue (law (tent p q)) = some 1 := by
  rw [tent_eq]
  exact Spline.mass_one hp hq (by qsym_spline_ranges)

theorem step (hp : 0 < p) (hq : 0 < q)
    (a b c d : ℝ) (h : a+c = 0) (h₁ : b-a = p) (h₂ : d-c = q)
    {x : ℝ} {u : Option (D ℝ)} {k : ℝ → Option (D ℝ)}
    (hu : u = Spline.program [(a,b),(c,d)] 0)
    (hk : ∀ y, k y = some (.dirac (x*y))) :
    Scaled (tent p q) x (GraphFibre.realBindValue u (some k)) := by
  refine image (Spline.integrable_of_mass (tent_mass hp hq)) ?_ hk
  have aux := Spline.report (ws := []) (p := (a,b)) (q := (c,d))
    (by dsimp;linarith) (by dsimp;linarith) (by qsym_spline_ranges) hu
  rw [Spline.density_eq (by dsimp;linarith) (by dsimp;linarith) (by qsym_spline_ranges),
    shape a b c d p q h h₁ h₂] at aux
  exact aux

/-- The sum may be written in the continuation itself. This proof keeps
the source nesting and changes the final bounded test. -/
theorem flat (hp : 0 < p) (hq : 0 < q)
    (a b c d : ℝ) (h : a+c = 0) (h₁ : b-a = p) (h₂ : d-c = q)
    {x : ℝ} {u v : ℝ → Option ℝ} {k : ℝ → ℝ → Option (D ℝ)}
    (hu : ∀ y, u y = some (pdf a b y))
    (hv : ∀ y, v y = some (pdf c d y))
    (hk : ∀ y z, k y z = some (.dirac (x*(y+z)))) :
    Scaled (tent p q) x (GraphFibre.realBindValue (weightValue (some u) lebesgueValue)
      (some fun y => GraphFibre.realBindValue (weightValue (some v) lebesgueValue) (some (k y)))) := by
  intro f hf
  have ht := hf.scale x
  have aux := Uniform.sum a b c d
  have pair := Spline.pair (p := (a,b)) (q := (c,d)) (by dsimp;linarith) (by dsimp;linarith)
  rw [shape a b c d p q h h₁ h₂] at pair
  change tent p q = sumPdf a b c d at pair
  rw [← pair] at aux
  refine Eq.trans ?_ ((aux _ ht.1 ht.2).trans
    (partial_of_integrable (ht.pair (Spline.integrable_of_mass (tent_mass hp hq)))))
  have eq : k = fun y z => some (.dirac (x*(y+z))) := funext fun y => funext (hk y)
  simp only [eq, weight_law hu, weight_law hv, sumLaw, applyLaw]
  rfl

#qsym_check_axioms flat

theorem spline (hs : 0 < s) (hp : 0 < p) (hq : 0 < q) {k : ℝ → Option (D ℝ)}
    (hk : ∀ x, Scaled (tent p q) x (k x)) :
    BoundedEq (GraphFibre.realBindValue (law (pdf 0 s)) (some k)) (law (density s p q)) := by
  apply observe hs (Spline.integrable_of_mass (tent_mass hp hq)) _ (zero hp hq) (product hs hp hq) hk
  rw [tent_eq]
  exact (Spline.continuous _ _ _).measurable

theorem report (s p q : ℝ) (hs : 0 < s) (hp : 0 < p) (hq : 0 < q)
    {w : ℝ → Option ℝ} {k : ℝ → Option (D ℝ)}
    (hw : ∀ x, w x = some (pdf 0 s x)) (hk : ∀ x, Scaled (tent p q) x (k x)) :
    BoundedEq (GraphFibre.realBindValue (weightValue (some w) lebesgueValue) (some k))
      (law (density s p q)) := by
  rw [weight_law hw]
  exact spline hs hp hq hk

theorem mass (hs : 0 < s) (hp : 0 < p) (hq : 0 < q) :
    massValue (law (density s p q)) = some 1 := by
  let k (x : ℝ) := GraphFibre.realBindValue (law (tent p q)) (some fun y => some (.dirac (x*y)))
  have hk (x : ℝ) : Scaled (tent p q) x (k x) :=
    image (Spline.integrable_of_mass (tent_mass hp hq)) (fun _ _ _ => rfl) (fun _ => rfl)
  have h (x : ℝ) : (k x).bind (fun d => integrate d (fun _ => some 1)) = some 1 := by
    unfold k
    rw [GraphFibre.realBind_total]
    exact tent_mass hp hq
  rw [← (spline hs hp hq hk).mass, massValue, applyLaw]
  simp_rw [h]
  exact mass_one hs

#qsym_check_axioms report
#qsym_check_axioms step
#qsym_check_axioms mass
end QSym.Distribution.Uniform.ProductAverage
