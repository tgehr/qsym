import QSym.ConditionalVariance
import QSym.GaussianTests
import QSym.GaussianPartition
import QSym.MarkedImage

/-! Two normal priors and an affine Gaussian conditional whose variance
can change sign. Negative variances contribute a failure marker. At zero,
the last draw is deterministic and must be evaluated even though that
slice will have zero mass under the continuous second prior. -/
noncomputable section
namespace QSym.Distribution.Gaussian.JointTriple
open MeasureTheory Set ConditionalVariance Ratio

abbrev V := Fin 3 → ℝ

def row (x y μ w : ℝ) : D (D V) :=
  if 0 < w then .integral (fun z => .scale (pdf μ w z) (.dirac (.dirac ![x,y,z])))
  else if w = 0 then .dirac (.dirac ![x,y,μ]) else .dirac .zero

def chain {α : Type} (m u n v : ℝ) (r : ℝ → ℝ → D α) : Option (D α) :=
  some (.integral fun x => .scale (pdf m u x) (.integral fun y => .scale (pdf n v y) (r x y)))

def model (m u n v a b c s t : ℝ) : Option (D (D V)) :=
  chain m u n v (fun x y => row x y (a*x+b*y+c) (s*y+t))

def regular (x y μ w : ℝ) : D V :=
  if 0 < w then .integral (fun z => .scale (pdf μ w z) (.dirac ![x,y,z])) else .zero

def law (m u n v a b c s t : ℝ) : Option (D V) :=
  chain m u n v (fun x y => regular x y (a*x+b*y+c) (s*y+t))

def error (n v s t : ℝ) :=
  if 0 < s then Partition.cdf n v (-t/s) else 1 - Partition.cdf n v (-t/s)

theorem failed {k : ℝ → Option (D (D V))} :
    Binding.conditionalValue (Value.not (Value.nonzero (massValue (some (.zero : D ℝ)))))
      (some (.dirac .zero)) (bindValue (some .zero) (some k)) = some (.dirac .zero) := by
  simp [Value.nonzero, Value.not, Binding.conditionalValue, massValue, integrate]

theorem success (y : ℝ) {z : V} {k : ℝ → Option (D (D V))}
    (h : k y = some (.dirac (.dirac z))) :
    Binding.conditionalValue (Value.not (Value.nonzero (massValue (some (.dirac y)))))
      (some (.dirac .zero)) (bindValue (some (.dirac y)) (some k)) = some (.dirac (.dirac z)) := by
  rw [show massValue (some (.dirac y)) = some 1 by rfl]
  simp only [Value.nonzero, Value.not, Binding.conditionalValue, Option.map_some, Option.some_bind,
    one_ne_zero, if_true, if_false]
  simpa [Value.nonzero, Value.not, Binding.conditionalValue, bindValue, Distribution.bind] using h

private theorem readRow (x y μ w : ℝ) {l : D ℝ → Option (D (D V))}
    (hz : l .zero = some (.dirac .zero))
    (hl : ∀ z, l (.dirac z) = some (.dirac (.dirac ![x,y,z]))) :
    bindValue (draw μ w) (some l) = some (row x y μ w) := by
  rcases lt_trichotomy w 0 with h|h|h
  · simp [draw, row, not_le.mpr h, h.ne, not_lt.mpr h.le, bindValue, Distribution.bind, hz]
  · subst w
    simp [draw, row, bindValue, Distribution.bind, hl]
  simp [draw, h.le, h.ne', row, h, bindValue, Distribution.bind, Convolution.law, scaleValue, hl]

theorem read (m u n v a b c s t : ℝ)
    {p : ℝ → Option ℝ} {q : ℝ → ℝ → Option ℝ}
    {k : ℝ → ℝ → Option (D (D ℝ))} {l : ℝ → ℝ → D ℝ → Option (D (D V))}
    (hp : ∀ x, p x = some (pdf m u x))
    (hq : ∀ x y, q x y = some (pdf n v y))
    (hk : ∀ x y, k x y = draw (a*x+b*y+c) (s*y+t))
    (hz : ∀ x y, l x y .zero = some (.dirac .zero))
    (hl : ∀ x y z, l x y (.dirac z) = some (.dirac (.dirac ![x,y,z]))) :
    bindValue (weightValue (some p) lebesgueValue) (some fun x =>
      bindValue (weightValue (some (q x)) lebesgueValue) (some fun y =>
        bindValue (k x y) (some (l x y)))) = model m u n v a b c s t := by
  rw [Convolution.weight_law hp]
  simp_rw [fun x => Convolution.weight_law (hq x), hk,
    fun x y => readRow x y (a*x+b*y+c) (s*y+t) (hz x y) (hl x y)]
  rfl

private theorem rowMass (x y μ w : ℝ) : integrate (row x y μ w) (fun _ => some 1) = some 1 := by
  unfold row
  split_ifs with h
  · change Affine.expect μ w (fun _ => some 1) = _
    exact Affine.constant μ h _
  · rfl
  · rfl

theorem mass (m u n v a b c s t : ℝ) (hu : 0 < u) (hv : 0 < v) :
    massValue (model m u n v a b c s t) = some 1 := by
  change Affine.expect m u (fun x => Affine.expect n v (fun y =>
    integrate (row x y (a*x+b*y+c) (s*y+t)) (fun _ => some 1))) = _
  simp_rw [rowMass, Affine.constant n hv, Affine.constant m hu]

theorem error_integral (n v s t : ℝ) (hv : 0 < v) (hs : s ≠ 0) :
    (∫ y in {y | s*y+t < 0}, pdf n v y) = error n v s t := by
  rcases lt_or_gt_of_ne hs with h|h
  · rw [error, if_neg (not_lt.mpr h.le), ← Partition.upper n hv]
    have same : {y | s*y+t < 0} = Ioi (-t/s) := by
      ext y
      rw [mem_setOf, mem_Ioi, div_lt_iff_of_neg h, mul_comm]
      constructor <;> intro <;> linarith
    rw [same]
  · rw [error, if_pos h, ← Partition.lower n hv, integral_Iic_eq_integral_Iio]
    have same : {y | s*y+t < 0} = Iio (-t/s) := by
      ext y
      rw [mem_setOf, mem_Iio, lt_div_iff₀ h, mul_comm]
      constructor <;> intro <;> linarith
    rw [same]

#qsym_check_axioms read
#qsym_check_axioms mass
#qsym_check_axioms error_integral
end QSym.Distribution.Gaussian.JointTriple
