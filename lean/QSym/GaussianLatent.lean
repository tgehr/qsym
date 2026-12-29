import QSym.GaussianOrthant

/-! A latent Gaussian shared by two comparisons. Condition on the first
score, keeping the conditional mean shift in the second. -/
noncomputable section
namespace QSym.Distribution.Gaussian.Orthant
open MeasureTheory Set Partition Pair Projected Comparison Affine

variable {α : Type} {x : α} {k : ℝ → Option (D α)} {p : ℝ → Option ℝ}

theorem latent (s : Set ℝ) (hs : s = Iio 0 ∨ s = Iic 0)
    (q t m n a b v c u : ℝ) (ht : 0 < t) (ha : a ≠ 0) (hv : 0 < v) (hu : 0 < u)
    (ev : a^2*t = v) (ec : c*a = b) (hp : ∀ z, p z = some (pdf q t z))
    (h : ∀ z, Comparison.Point (k z) x (atom s (m+a*(z-q)) * (cdf (n+b*(z-q)) u 0 * 1))) :
    Comparison.Point (bindValue (weightValue (some p) lebesgueValue) (some k)) x
      (Joint.eval ⟨v,c,u,hv,hu⟩ m n) := by
  subst b v
  rw [Convolution.weight_law hp]
  intro f
  rw [pairing]
  simp_rw [fun z => h z f,mul_one]
  let g := fun y => cdf (n+c*(y-m)) u 0
  let test := fun y => some (s.indicator (fun z => g z * f x) y)
  have he (z : ℝ) : some (atom s (m+a*(z-q)) * cdf (n+c*a*(z-q)) u 0 * f x) =
      test (a*z+(m-a*q)) := by
    rw [show a*z+(m-a*q) = m+a*(z-q) by ring]
    by_cases hz : m+a*(z-q) ∈ s
    · simp only [atom,indicator_of_mem hz,one_mul,test,g,add_sub_cancel_left,mul_assoc]
    · simp [atom,hz,test]
  simp_rw [he]
  change expect q t (fun z => test (a*z+(m-a*q))) = _
  rw [change_axis q _ ht ha, show a*q+(m-a*q) = m by ring]
  have hm : MeasurableSet s := by rcases hs with rfl|rfl; exact measurableSet_Iio; exact measurableSet_Iic
  have mg : Measurable g := (cdf_measurable u).comp
    (show Measurable (fun y : ℝ => n+c*(y-m)) by fun_prop)
  have hi : Integrable (fun y => pdf m (a^2*t) y * g y) := by
    simp_rw [mul_comm (pdf m _ _)]
    exact (integrable m hv).bdd_mul mg.aestronglyMeasurable ⟨1, fun y => cdf_bound _ _⟩
  change partialIntegral volume (fun y => some
    (pdf m (a^2*t) y * s.indicator (fun z => g z * f x) y)) = _
  simp_rw [← indicator_mul_right, ← mul_assoc]
  rw [Convolution.partial_of_integrable ((hi.mul_const (f x)).indicator hm), integral_indicator hm,
    integral_mul_const]
  rcases hs with rfl|rfl
  · rw [← integral_Iic_eq_integral_Iio]
    rfl
  · rfl

theorem shift {d : Option (D α)} {s : Set ℝ} {m n u : ℝ} (r t : ℝ) (hr : m = r) (ht : n = t)
    (h : Comparison.Point d x (atom s r * (cdf t u 0 * 1))) :
    Comparison.Point d x (atom s m * (cdf n u 0 * 1)) := hr.symm ▸ ht.symm ▸ h

theorem jointLeaf (j : Joint) (m n : ℝ) (x : α) :
    Score (some (.scale (j.eval m n) (.dirac x))) (j.eval m n) := by
  change some (j.eval m n * 1) = _
  rw [mul_one]

#qsym_check_axioms latent
#qsym_check_axioms shift
#qsym_check_axioms jointLeaf
end QSym.Distribution.Gaussian.Orthant

namespace QSym.Distribution.Gaussian.Orthant
theorem scalarPoint {d : Option (D ℝ)} {g : Option (ℝ → Option (D ℝ))} {x w : ℝ}
    (h : Comparison.Point (bindValue d g) x w) :
    Comparison.Point (GraphFibre.realBindValue d g) x w :=
  fun f => (GraphFibre.realBind_total d g f).trans (h f)

#qsym_check_axioms scalarPoint
end QSym.Distribution.Gaussian.Orthant

noncomputable section
namespace QSym.Distribution.Gaussian.Orthant
open Projected

private theorem pair_bind {α β : Type} (d : Option (D α)) (k : α → Option (D β)) (f : β → ℝ) :
    pair (bindValue d (some k)) f =
      d.bind (fun p => Distribution.integrate p (fun x => pair (k x) f)) := by
  cases d with
  | none => rfl
  | some d => exact integrate_bind d k (fun y => some (f y))

/-- A successful inline test may continue with other observations. The
continuation supplies one point weighted by all their evidence. Bind it
once so the proof size stays linear in the number of consecutive tests. -/
theorem branchPoint {α : Type} {d : Option (D ℝ)}
    {l : ℝ → Option (D Bool)} {k : Bool → Option (D α)}
    {s : Set ℝ} {x : α} {u w m v : ℝ}
    (t : ℝ → Bool)
    (hl : ∀ y, l y = some (.dirac (t y)))
    (hy : Comparison.Point (k true) x u) (hn : k false = some .zero)
    (h : Comparison.Point (k true) x u → Comparison.Test s (bindValue d (some fun z => k (t z))) x w m v) :
    Comparison.Test s (bindValue (bindValue d (some l))
      (some k)) x w m v := by
  intro f
  rw [← h hy f, pair_bind]
  let a := fun b : Bool => if b then u * f x else 0
  have eq (b : Bool) : pair (k b) f = some (a b) := by
    cases b
    · rw [hn]; rfl
    · exact hy f
  simp_rw [eq]
  change pair (bindValue _ (some l)) a = _
  rw [pair_bind]
  have el (y : ℝ) : pair (l y) a = some (a (t y)) := by rw [hl]; rfl
  simp_rw [el]
  change pair d (fun y => a (t y)) = _
  rw [pair_bind]
  simp_rw [eq]
  rfl

/-- Compose an optional real-valued update with the Boolean projection. -/
theorem flattenPoint {α : Type} {d : Option (D ℝ)} {g : ℝ → Option (D ℝ)}
    {l : ℝ → Option (D Bool)} {k : Bool → Option (D α)}
    {s : Set ℝ} {x : α} {u w m v : ℝ}
    (r : ℝ → ℝ) (t : ℝ → Bool)
    (hg : ∀ z, g z = some (.dirac (r z))) (hl : ∀ y, l y = some (.dirac (t y)))
    (hy : Comparison.Point (k true) x u) (hn : k false = some .zero)
    (h : Comparison.Point (k true) x u → Comparison.Test s (bindValue d (some fun z => k (t (r z)))) x w m v) :
    Comparison.Test s (bindValue (bindValue (GraphFibre.realBindValue d (some g)) (some l))
      (some k)) x w m v := by
  apply branchPoint t hl hy hn
  intro hpoint f
  rw [← h hpoint f]
  let a := fun b : Bool => if b then u * f x else 0
  have eq (b : Bool) : pair (k b) f = some (a b) := by
    cases b
    · rw [hn]; rfl
    · exact hy f
  rw [pair_bind]
  simp_rw [eq]
  change pair (GraphFibre.realBindValue d (some g)) (fun y => a (t y)) = _
  have t0 := GraphFibre.realBind_total d (some g) (fun y => a (t y))
  refine t0.trans ?_
  change pair (bindValue d (some g)) (fun y => a (t y)) = _
  rw [pair_bind,pair_bind]
  simp_rw [eq]
  have eg (z : ℝ) : pair (g z) (fun y => a (t y)) = some (a (t (r z))) := by rw [hg]; rfl
  simp_rw [eg]

theorem flatten {α : Type} {d : Option (D ℝ)} {g : ℝ → Option (D ℝ)}
    {l : ℝ → Option (D Bool)} {k : Bool → Option (D α)}
    {s : Set ℝ} {x : α} {w m v : ℝ}
    (r : ℝ → ℝ) (t : ℝ → Bool)
    (hg : ∀ z, g z = some (.dirac (r z))) (hl : ∀ y, l y = some (.dirac (t y)))
    (hy : k true = some (.dirac x)) (hn : k false = some .zero)
    (h : Comparison.Test s (bindValue d (some fun z => k (t (r z)))) x w m v) :
    Comparison.Test s (bindValue (bindValue (GraphFibre.realBindValue d (some g)) (some l))
      (some k)) x w m v :=
  flattenPoint r t hg hl (Comparison.leaf hy) hn (fun _ => h)

theorem lt {p q : Option ℝ} {a b : ℝ} (hp : p = some a) (hq : q = some b) :
    diracValue (Value.lt p q) = some (.dirac (decide (a < b))) := by subst p q; rfl

theorem le {p q : Option ℝ} {a b : ℝ} (hp : p = some a) (hq : q = some b) :
    diracValue (Value.le p q) = some (.dirac (decide (a ≤ b))) := by subst p q; rfl

#qsym_check_axioms branchPoint
#qsym_check_axioms flattenPoint
#qsym_check_axioms flatten
#qsym_check_axioms lt
#qsym_check_axioms le
end QSym.Distribution.Gaussian.Orthant
