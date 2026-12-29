import QSym.DrawImage
import QSym.GaussianConvolution
import QSym.UniformLaw

/-! Complete squares at the binding that introduces the variable.
The continuation is arbitrary. Its score may depend on the variable,
provided the product with the input density has the stated shape.
Only a strictly positive constant crosses a partial integral. -/
noncomputable section
namespace QSym.Distribution.QuadraticScores
open MeasureTheory SampleTrace

structure Axis where
  density : ℝ → ℝ
  avg : ℝ
  unit : massValue (Convolution.law density) = some 1
  shift (t : ℝ) : partialIntegral volume (fun x => some (density x * (x+t))) = some (avg+t)

def box (l u : ℝ) (h : l < u) : Axis :=
  ⟨Uniform.pdf l u, (l+u)/2, Uniform.mass_one h, Uniform.shift_mean h⟩

def normal (m v : ℝ) (h : 0 < v) : Axis :=
  ⟨Gaussian.pdf m v, m, Gaussian.mass_one m h, Gaussian.shift_mean m h⟩

variable {α β : Type}

def sample (a : Axis) (k : ℝ → Option (D α)) :=
  bindValue (Convolution.law a.density) (some k)

def Read (bad : Option β) (out : α → β) (d : Option (D β)) (e : Option (D α)) (z : ℝ) :=
  ∀ (f : β → Option ℝ) (g : α → ℝ), (∀ x, f (out x) = some (g x)) →
    (∀ y ∈ bad, Value.Defined (f y)) → run d f = Value.mul (some z) (run e (fun x => some (g x)))

variable {bad : Option β} {out : α → β} {d : Option (D β)} {e : Option (D α)} {z : ℝ}

theorem point {x : α} (h : d = some (.dirac (out x))) :
    Read bad out d (some (.dirac x)) 1 := by
  intro f g hfg hf
  rw [h, Value.mul_one_left]
  exact hfg x

/-- A zero failure contribution is neutral only for tests defined on
the failure marker. This includes all total tests and success projections. -/
theorem skip {y : β} {v : Option ℝ} {p : Option (D β)}
    (hv : v = some 0) (hp : p = some (.dirac y)) (h : Read (some y) out d e z) :
    Read (some y) out (addValue (scaleValue v p) d) e z := by
  intro f g hfg hf
  obtain ⟨w, hw⟩ := hf y rfl
  rw [hv,hp,run,integrate_addValue]
  change Value.add (Value.mul (some 0) (f y)) _ = _
  rw [hw,show Value.mul (some 0) (some w) = some 0 by simp [Value.mul], Value.add_zero_left]
  exact h f g hfg hf

theorem factor {w : Option ℝ} {s : ℝ} (hw : w = some s) (h : Read bad out d e z) :
    Read bad out (scaleValue w d) e (s*z) := by
  intro f g hfg hf
  rw [hw, show run (scaleValue (some s) d) f = Value.mul (some s) (run d f) by cases d <;> rfl,
    h f g hfg hf]
  cases run e (fun x => some (g x)) <;> simp [Value.mul, mul_assoc]

variable {p : ℝ → Option ℝ} {k : ℝ → Option (D β)} {l : ℝ → Option (D α)}

theorem draw (a : Axis) (hz : 0 < z) (r : ℝ → ℝ)
    (hp : ∀ x, Value.mul (p x) (some (r x)) = some (z*a.density x))
    (h : ∀ x, Read bad out (k x) (l x) (r x)) :
    Read bad out (bindValue (weightValue (some p) lebesgueValue) (some k)) (sample a l) z := by
  intro f g hfg hf
  let t := fun x => some (g x)
  refine step ?_
  rw [show run (sample a l) t = run (Convolution.law a.density) (fun x => run (l x) t) from step rfl]
  change partialIntegral volume (fun x => Value.mul (Value.mul (some 1) (p x)) (run (k x) f)) =
    Value.mul (some z) (partialIntegral volume (fun x => Value.mul (some (a.density x)) (run (l x) t)))
  simp only [Value.mul_one_left]
  rw [← partialIntegral_scale_nonzero _ _ hz.ne']
  refine congrArg (partialIntegral volume) (funext fun x => ?_)
  rw [h x f g hfg hf]
  have w := hp x
  change Value.mul (p x) (Value.mul (some (r x)) (run (l x) t)) = _
  cases he : p x <;> cases run (l x) t <;> simp [he, Value.mul] at w ⊢
  all_goals rw [← mul_assoc, w, mul_assoc]

theorem through (a : Axis) (hz : 0 < z) (hp : ∀ x, p x = some (a.density x))
    (h : ∀ x, Read bad out (k x) (l x) z) :
    Read bad out (bindValue (weightValue (some p) lebesgueValue) (some k)) (sample a l) z :=
  draw a hz (fun _ => z) (fun x => by rw [hp]; simp [Value.mul, mul_comm]) h

/-- A positive exponential of any strictly concave quadratic, including
nonrational coefficients. Its constant part only affects the evidence. -/
structure Bell where
  k : ℝ
  c : ℝ
  b : ℝ
  a : ℝ
  hk : 0 < k
  ha : 0 < a

namespace Bell
variable (q : Bell)
def variance := (2*q.a)⁻¹
def center := q.b*q.variance
theorem positive : 0 < q.variance := inv_pos.mpr (mul_pos two_pos q.ha)
def axis := normal q.center q.variance q.positive
def mass := q.k * Real.exp (q.c+q.a*q.center^2) * √(2*Real.pi*q.variance)
theorem pos : 0 < q.mass := mul_pos (mul_pos q.hk (Real.exp_pos _))
  (Real.sqrt_pos.mpr (mul_pos (mul_pos two_pos Real.pi_pos) q.positive))
theorem square (x : ℝ) :
    q.k * Real.exp (q.c + q.b*x - q.a*x^2) = q.mass * q.axis.density x := by
  have a := q.ha
  have hv := q.positive
  have hv' : 0 < √(2*Real.pi*q.variance) := by positivity
  change _ = q.mass * Gaussian.pdf q.center q.variance x
  rw [mass, Gaussian.pdf, ← mul_assoc, mul_assoc (q.k * _),
    mul_inv_cancel₀ hv'.ne', mul_one, mul_assoc, ← Real.exp_add]
  congr 2
  unfold center variance
  field_simp
  ring
end Bell

theorem start (h : Read bad out d e z) : Read bad out d e (1*z) := by simpa using h

theorem score {w : Option ℝ} {u v : ℝ} (hw : w = some u) (h : Read bad out d e (v*z)) :
    Read bad out (scaleValue w d) e (u*v*z) := by
  rw [mul_assoc]
  exact factor hw h

theorem fit (q : Bell) (hz : 0 < z) (r : ℝ → ℝ)
    (hp : ∀ x, Value.mul (p x) (some (r x)) = some (q.k * Real.exp (q.c + q.b*x - q.a*x^2)))
    (h : ∀ x, Read bad out (k x) (l x) (r x*z)) :
    Read bad out (bindValue (weightValue (some p) lebesgueValue) (some k)) (sample q.axis l) (q.mass*z) := by
  refine draw q.axis (mul_pos q.pos hz) (fun x => r x*z) ?_ h
  intro x
  have g := (hp x).trans (congrArg some (q.square x))
  cases he : p x <;> simp [he,Value.mul] at g ⊢
  rw [← mul_assoc, g, mul_right_comm]

theorem density {u : Option ℝ} {v w a b t : ℝ} (hu : u = some v)
    (hw : v*w = a*Real.exp b) (he : b = t) :
    Value.mul u (some w) = some (a * Real.exp t) := by
  rw [hu, ← he]
  exact congrArg some hw

theorem gather {f k t : ℝ} (x : ℝ) (h : f = k * Real.exp t) :
    f * Real.exp x = k * Real.exp (t+x) := by rw [h, Real.exp_add, mul_assoc]

theorem beginExp (k : ℝ) : k = k * Real.exp 0 := by simp

theorem unit (a : Axis) (h : ∀ x, massValue (l x) = some 1) : massValue (sample a l) = some 1 :=
  RowImage.unit a.unit h

theorem coordinate (a : Axis) {f : α → ℝ} (h : ∀ x, RawIntegral (l x) f x) :
    RawIntegral (sample a l) f a.avg := by
  simpa only [one_mul,add_zero] using RowImage.affine a.unit a.shift 1 0 (k := l) (f := f)
    (by simpa only [one_mul,add_zero] using h)
theorem constant (a : Axis) {f : α → ℝ} (v : ℝ) (h : ∀ x, RawIntegral (l x) f v) :
    RawIntegral (sample a l) f v := by
  simpa only [zero_mul,zero_add] using RowImage.affine a.unit a.shift 0 v (k := l) (f := f)
    (by simpa only [zero_mul,zero_add] using h)

theorem Read.mass (h : Read bad out d e z) (u : massValue e = some 1) : massValue d = some z := by
  have eq := h (fun _ => some 1) (fun _ => 1) (fun _ => rfl) (fun _ _ => ⟨_,rfl⟩)
  change massValue d = Value.mul (some z) (massValue e) at eq
  rwa [u, Value.mul_one_right] at eq

theorem Read.cancel (h : Read bad out d e z) (hz : 0 < z) (f : β → Option ℝ) (g : α → ℝ)
    (hg : ∀ x, f (out x) = some (g x))
    (hf : ∀ y ∈ bad, Value.Defined (f y)) :
    run (scaleValue (some z⁻¹) d) f = run e (fun x => some (g x)) := by
  rw [show run (scaleValue (some z⁻¹) d) f = Value.mul (some z⁻¹) (run d f) by cases d <;> rfl,
    h f g hg hf]
  cases run e (fun x => some (g x)) <;> simp [Value.mul, ← mul_assoc, hz.ne']

theorem normalized {d : Option (D α)} (h : Read none id d e z) (hz : 0 < z)
    (u : massValue e = some 1) : Normalized d e :=
  ⟨z, hz, h.mass u, fun g => h.cancel hz (fun x => some (g x)) g (fun _ => rfl) (fun _ _ => ⟨_,rfl⟩)⟩

theorem marked {d : Option (D (D α))} (h : Read (some .zero) Presentation.dirac d e z) (hz : 0 < z)
    (u : massValue e = some 1) : Normalized d (withFailure e 0) :=
  by
    refine ⟨z, hz, h.mass u, ?_⟩
    intro f
    refine (h.cancel hz (fun t => some (f t)) (fun x => f (.dirac x))
      (fun _ => rfl) (fun _ _ => ⟨_,rfl⟩)).trans ?_
    rw [withFailure, integrate_addValue]
    change _ = Value.add _ (some (0 * f .zero))
    rw [zero_mul, Value.add_zero_right]
    symm
    exact step rfl

theorem success {d : Option (D (D α))} (h : Read (some .zero) Presentation.dirac d e z) :
    Read none id (bindValue d (some some)) e z :=
  fun f g hg _ => step (h (fun t => integrate t f) g hg (by
    intro y hy
    cases hy
    exact ⟨_,rfl⟩))

theorem mean {d : Option (D α)} {f : α → ℝ} {m : ℝ} (h : Read none id d e z)
    (hz : 0 < z) (u : massValue e = some 1) (v : RawIntegral e f m) :
    ConditionalMean d f m :=
  ⟨z,hz,h.mass u,(h (fun x => some (f x)) f (fun _ => rfl) (by simp)).trans (congrArg (Value.mul (some z)) v)⟩

#qsym_check_axioms fit
#qsym_check_axioms through
#qsym_check_axioms normalized
#qsym_check_axioms marked
#qsym_check_axioms mean
end QSym.Distribution.QuadraticScores
