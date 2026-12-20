import QSym.AxiomCheck
import QSym.DistributionPolynomialFibre

/-! At a pole outside the source support we can extend a linear fraction
by any value distinct from the requested level. This keeps the map total
without adding any possible preimage. The derivative at a genuine preimage
is the derivative of the original quotient. -/
noncomputable section
namespace QSym.Distribution.GraphFibre.Fraction
open StepSource MeasureTheory Filter Topology

def guarded (u v w : Option ℝ) :=
  Value.add (Value.mask (Value.nonzero v) (Value.mul u (Value.inv v)))
    (Value.mask (Value.not (Value.nonzero v)) w)

def chart (a b c d w x : ℝ) : ℝ :=
  if c*x+d = 0 then w else (a*x+b)/(c*x+d)

private theorem measurable (a b c d w : ℝ) : Measurable (chart a b c d w) := by
  unfold chart
  exact Measurable.ite (measurableSet_eq_fun (by fun_prop) measurable_const) measurable_const
    (Measurable.div (by fun_prop) (by fun_prop))

theorem source {u v t : ℝ → Option ℝ} {a b c d w : ℚ}
    (num : Affine u a b) (den : Affine v c d) (other : Affine t 0 w) :
    (fun x => guarded (u x) (v x) (t x)) = (fun x => some (chart a b c d w x)) := by
  funext x
  rw [num x, den x, other x]
  by_cases h : (c:ℝ)*x+d = 0 <;>
    simp [guarded, Value.nonzero, Value.mask, Value.not, Value.mul, Value.inv, Value.add, chart, h, div_eq_mul_inv]

private theorem inverse {a b c d w z : ℝ} (hw : w ≠ z) (x : ℝ) :
    chart a b c d w x = z ↔ c*x+d ≠ 0 ∧ (a-z*c)*x+(b-z*d) = 0 := by
  unfold chart
  split
  · simp [hw, *]
  rename_i h
  rw [div_eq_iff h, and_iff_right h]
  constructor <;> intro eq <;> linarith

theorem empty {u v t : ℝ → Option ℝ} (p : ℝ → Option Bool) (y : Option ℝ)
    (a b c d w z : ℚ) (num : Affine u a b) (den : Affine v c d) (other : Affine t 0 w)
    (hy : y = some (z:ℝ)) (hw : w ≠ z) (ha : a-z*c = 0) (hb : b-z*d ≠ 0) :
    ((maskedKernel (some p) (some fun x => guarded (u x) (v x) (t x))).bind fun h => y.bind h) =
      zeroValue := by
  subst y
  have left : (a:ℝ)-z*c = 0 := by exact_mod_cast ha
  have right : (b:ℝ)-z*d ≠ 0 := by exact_mod_cast hb
  have off : (w:ℝ) ≠ z := by exact_mod_cast hw
  rw [source num den other, maskedKernel_total _ _ (measurable _ _ _ _ _)]
  simp only [Option.some_bind]
  rw [maskedAtoms_of_roots p (xs := []) (by simp [List.Sorted])
    (fun x => by simp [inverse off, left, right])]
  rfl

theorem point {u v t : ℝ → Option ℝ} (p : ℝ → Option Bool) (y : Option ℝ)
    (a b c d w z r m : ℚ) (num : Affine u a b) (den : Affine v c d) (other : Affine t 0 w)
    (hy : y = some (z:ℝ)) (hw : w ≠ z) (ha : a-z*c ≠ 0)
    (hr : (a-z*c)*r+(b-z*d) = 0) (hd : c*r+d ≠ 0)
    (hm : (a*(c*r+d)-(a*r+b)*c)/(c*r+d)^2 = m)
    (x : Option ℝ) (hx : x = some (r:ℝ)) {j : Option ℝ} (jac : RationalLevel.Jacobian m j) :
    ((maskedKernel (some p) (some fun x => guarded (u x) (v x) (t x))).bind fun h => y.bind h) =
      scaleValue (Value.mask (x.bind p) j) (diracValue x) := by
  subst y x
  have left : (a:ℝ)-z*c ≠ 0 := by exact_mod_cast ha
  have root : ((a:ℝ)-z*c)*r+(b-z*d) = 0 := by exact_mod_cast hr
  have good : (c:ℝ)*r+d ≠ 0 := by exact_mod_cast hd
  have off : (w:ℝ) ≠ z := by exact_mod_cast hw
  let f := chart a b c d w
  have cover : RootCover Set.univ f z [r] := by
    refine ⟨by simp [List.Sorted], fun x => ?_⟩
    simp only [List.mem_singleton, Set.mem_univ, true_and, f, inverse off]
    constructor
    · rintro rfl; exact ⟨good,root⟩
    · rintro ⟨_,h⟩
      apply mul_left_cancel₀ left
      linarith
  have slope : HasStrictDerivAt f (m:ℝ) r := by
    have eq : ((a:ℝ)*(c*r+d)-(a*r+b)*c)/(c*r+d)^2 = m := by exact_mod_cast hm
    rw [← eq]
    apply ((affine_derivative (a:ℝ) b r).div (affine_derivative c d r) good).congr_of_eventuallyEq
    have near : ∀ᶠ x : ℝ in 𝓝 (r:ℝ), (c:ℝ)*x+d ≠ 0 :=
      (show Continuous fun x : ℝ => (c:ℝ)*x+d by fun_prop).continuousAt.eventually_ne good
    filter_upwards [near] with x h
    simp [f, chart, h]
  rw [source num den other, maskedKernel_total _ _ (measurable _ _ _ _ _)]
  simp only [Option.some_bind]
  rw [cover.masked p (fun _ => (m:ℝ)) (by intro x h _; simp at h; rwa [h]), List.mapM_cons, jac]
  change ((Value.mask (p r) j).map ((r:ℝ), ·) >>= fun v => some [v]).map presentation =
    scaleValue (Value.mask (p r) j) (some (.dirac (r:ℝ)))
  cases Value.mask (p r) j <;> rfl

/-- Scalar simplification can erase the unit numerator before the
    observed level becomes known. Restore it even at an undefined inverse. -/
theorem reciprocal {p : ℝ → Option Bool} {v t : ℝ → Option ℝ} {y : Option ℝ}
    {answer : Option (D ℝ)}
    (h : ((maskedKernel (some p) (some fun x => guarded (some 1) (v x) (t x))).bind
      fun k => y.bind k) = answer) :
    ((maskedKernel (some p) (some fun x => Value.add
      (Value.mask (Value.nonzero (v x)) (Value.inv (v x)))
      (Value.mask (Value.not (Value.nonzero (v x))) (t x)))).bind fun k => y.bind k) = answer := by
  simpa only [guarded, Value.mul_one_left] using h

#qsym_check_axioms reciprocal
#qsym_check_axioms empty
#qsym_check_axioms point
end QSym.Distribution.GraphFibre.Fraction
