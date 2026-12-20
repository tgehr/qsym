import QSym.GaussianAffine

/-! Bounded observations determine the Gaussian law. A loop that also
reports its mean must propagate unbounded affine observations separately
through the actual sequence of draws. -/
noncomputable section
namespace QSym.Distribution.Gaussian.Walk
open MeasureTheory

def Represents (d : Option (D ℝ)) (embed : ℝ → ℝ) (m v : ℝ) :=
  Affine.Represents d embed m v ∧
    ∀ a b : ℝ, (d.bind fun μ => integrate μ (fun x => some (a*x+b))) = some (a*m+b)

theorem point {d : Option (D ℝ)} {m : ℝ} (h : d = some (.dirac m)) :
    Represents d id m 0 := by
  refine ⟨Affine.point h, ?_⟩
  subst d
  intro a b
  rfl

theorem normal {p : ℝ → Option ℝ} {m v : ℝ} (hv : 0 < v)
    (hp : ∀ x, p x = some (pdf m v x)) :
    Represents (weightValue (some p) lebesgueValue) id m v := by
  refine ⟨Affine.normal hv hp, ?_⟩
  intro a b
  rw [Convolution.weight_law hp]
  by_cases ha : a = 0
  · simp only [ha, zero_mul, zero_add]
    change partialIntegral volume (fun x => some (pdf m v x * b)) = some b
    rw [Convolution.partial_of_integrable ((integrable m hv).mul_const b),
      integral_mul_const, integral m hv, one_mul]
  · change Affine.expect m v (fun x => some (a*x+b)) = some (a*m+b)
    exact (Affine.change_axis m b hv ha (fun x => some x)).trans
      (first_moment (a*m+b) (show 0 < a^2*v by positivity))

theorem realCompose {m' v' : ℝ} {d : Option (D ℝ)} {k : ℝ → Option (D ℝ)}
    (m v a b w : ℝ) (hv : 0 ≤ v) (hw : 0 ≤ w) (hm : a*m+b = m') (hs : a^2*v+w = v')
    (hd : Represents d id m v)
    (hk : ∀ x, Represents (k x) id (a*x+b) w) :
    Represents (GraphFibre.realBindValue d (some k)) id m' v' := by
  refine ⟨Affine.realCompose m v a b w hv hw hm hs hd.1 (fun x => (hk x).1), ?_⟩
  intro c e
  rw [GraphFibre.realBind_total]
  have obs : ((bindValue d (some k)).bind fun μ => integrate μ (fun y => some (c*y+e))) =
      d.bind fun μ => integrate μ (fun x => some ((c*a)*x+(c*b+e))) := by
    cases d with
    | none => rfl
    | some μ =>
      change (bind μ k).bind _ = _
      rw [integrate_bind]
      simp_rw [fun x => (hk x).2 c e, mul_add, mul_assoc, add_assoc]
      rfl
  rw [obs, hd.2, ← hm]
  congr 1
  ring

#qsym_check_axioms point
#qsym_check_axioms normal
#qsym_check_axioms realCompose

end QSym.Distribution.Gaussian.Walk
