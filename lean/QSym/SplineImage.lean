import QSym.MarkedSpline
import QSym.DistributionWeightedAffine

/-! Composition through a real sample. The graph semantics can change the
coordinates of a real bind. We can move an invertible affine image through a
continuation because its change of variables preserves even partial tests on
the entire line. This does not assume unrestricted associativity. -/
noncomputable section
namespace QSym.Distribution.GraphFibre

def Regular (m : Option (D ℝ)) : Prop := ∃ p, m = Convolution.law p

theorem regular_weight (a b : ℝ) {f : ℝ → Option ℝ}
    (hf : ∀ x, f x = some (Uniform.pdf a b x)) :
    Regular (weightValue (some f) lebesgueValue) :=
  ⟨_, Convolution.weight_law hf⟩

def pointOf : Option (D ℝ) → ℝ
  | some (.dirac x) => x
  | _ => 0

theorem point_dirac (x : ℝ) : pointOf (some (.dirac x)) = x := rfl

def HasSlope (c : ℝ) (h : ℝ → Option (D ℝ)) : Prop :=
  ∀ x, h x = some (.dirac (c*x + pointOf (h 0)))

theorem image_eq_law (p : ℝ → ℝ) {c : ℝ} {h : ℝ → Option (D ℝ)}
    (hc : c ≠ 0) (hh : HasSlope c h) :
    realBindValue (Convolution.law p) (some h) =
    Convolution.law (fun y => p ((y-pointOf (h 0))/c) * |c|⁻¹) := by
  let b := pointOf (h 0)
  let rows := fun x => (scaleValue (some (p x)) (h x)).getD .invalid
  change some (realIntegralRows rows) = _
  have hr : ∀ x, atomRow (rows x) = some (p x, c*x+b) := by
    intro x
    simp [rows, hh x, b, atomRow, scaleValue, Value.mul]
  rw [realIntegralRows_of_atoms rows p (fun x => c*x+b) hr, affine_weighted_coordinates p c b hc]
  rfl

theorem regular_image (c : ℝ) {m : Option (D ℝ)} {h : ℝ → Option (D ℝ)}
    (hc : c ≠ 0) (hh : HasSlope c h) (hm : Regular m) :
    Regular (realBindValue m (some h)) := by
  obtain ⟨p, rfl⟩ := hm
  exact ⟨_, image_eq_law p hc hh⟩

theorem compose_image (c : ℝ) {m : Option (D ℝ)} {h k : ℝ → Option (D ℝ)} {d : Option (D ℝ)}
    (hc : c ≠ 0) (hh : HasSlope c h) (hm : Regular m)
    (tail : TotalEq (realBindValue m (some fun x => k (pointOf (h x)))) d) :
    TotalEq (realBindValue (realBindValue m (some h)) (some k)) d := by
  obtain ⟨p, rfl⟩ := hm
  intro f
  refine Eq.trans ?_ (tail f)
  rw [image_eq_law p hc hh, Convolution.applyLaw, Convolution.applyLaw]
  symm
  apply affine_integral c (pointOf (h 0)) hc
  intro x
  have inv : (c*x+pointOf (h 0)-pointOf (h 0))/c = x := by field_simp [hc]
  rw [hh x, inv]
  cases he : ((k (c*x+pointOf (h 0))).bind fun m => integrate m (fun y => some (f y))) <;>
    simp [point_dirac, Value.mul, he]
  ring

#qsym_check_axioms compose_image

macro "qsym_affine_image " c:term:max : tactic => `(tactic| (
  first | apply compose_image $c | apply regular_image $c
  · norm_num
  · intro x
    norm_num [pointOf, Functions.castQR, Functions.castZQ, Functions.castNZ, Function1.apply,
      Value.and, Binding.guardValue] <;> ring
))

macro "qsym_regular_uniform " a:term:max b:term:max : tactic => `(tactic| (
  apply regular_weight $a $b
  qsym_uniform_weight $a $b
))

macro "qsym_composed_spline_done" : tactic => `(tactic| (
  norm_num [Functions.castQR, Functions.castZQ, Functions.castNZ, Function1.apply,
    Value.and, Binding.guardValue, point_dirac]
  apply Uniform.Spline.plain_point
  ring
))

end QSym.Distribution.GraphFibre
