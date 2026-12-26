import QSym.SymmetricWeight
import QSym.DistributionRatio
import QSym.RealTerm

/-! A certificate for a quotient of two nested, strict mass observations.
The two integrals can put their scalar factors on either side of the
inner mass. Only nonvanishing factors can be taken through that mass.
All real identities are supplied separately from the analysis. -/

noncomputable section
namespace QSym.Distribution.SymmetricIntegral
open MeasureTheory

/-- A total, continuous representative of a partial scalar expression. -/
structure Form where
  raw : ℝ → ℝ → Option ℝ
  val : ℝ → ℝ → ℝ
  eq : ∀ x y, raw x y = some (val x y)
  cont : Continuous (Function.uncurry val)

namespace Form
def x : Form := ⟨fun a _ => some a, fun a _ => a, fun _ _ => rfl, continuous_fst⟩
def y : Form := ⟨fun _ b => some b, fun _ b => b, fun _ _ => rfl, continuous_snd⟩
def lit (r : ℝ) : Form := ⟨fun _ _ => some r, fun _ _ => r, fun _ _ => rfl, continuous_const⟩

def add (a b : Form) : Form where
  raw x y := Value.add (a.raw x y) (b.raw x y)
  val x y := a.val x y + b.val x y
  eq x y := by rw [a.eq, b.eq]; rfl
  cont := a.cont.add b.cont

def mul (a b : Form) : Form where
  raw x y := Value.mul (a.raw x y) (b.raw x y)
  val x y := a.val x y * b.val x y
  eq x y := by rw [a.eq, b.eq]; rfl
  cont := a.cont.mul b.cont

def pow (a : Form) (k : ℕ) : Form where
  raw x y := (a.raw x y).map (· ^ k)
  val x y := a.val x y ^ k
  eq x y := by rw [a.eq]; rfl
  cont := a.cont.pow k

def inv (a : Form) (hp : ∀ x y, 0 < a.val x y) : Form where
  raw x y := Value.inv (a.raw x y)
  val x y := (a.val x y)⁻¹
  eq x y := by rw [a.eq]; simp [Value.inv, (hp x y).ne']
  cont := a.cont.inv₀ (fun p => (hp p.1 p.2).ne')

def sqrt (a : Form) (hp : ∀ x y, 0 < a.val x y) : Form where
  raw x y := Functions.sqrtR.apply (a.raw x y)
  val x y := Real.sqrt (a.val x y)
  eq x y := by rw [a.eq]; simp [Functions.sqrtR, Function1.apply, (hp x y).le]
  cont := a.cont.sqrt

def exp (a : Form) : Form where
  raw x y := Functions.expR.apply (a.raw x y)
  val x y := Real.exp (a.val x y)
  eq x y := by rw [a.eq]; simp [Functions.expR, Function1.apply]
  cont := a.cont.rexp

/-- Retain the given expression in the partial program. The center and
the rate are checked by a polynomial identity, independently of its syntax. -/
def gaussian (outer : Bool) (m a : ℝ) (p : Form)
    (e : ∀ x y, p.val x y = -a * ((if outer then x else y) - m)^2) : Form where
  raw := p.exp.raw
  val x y := bell m a (if outer then x else y)
  eq x y := (p.exp.eq x y).trans (congrArg (fun t => some (Real.exp t)) (e x y))
  cont := by
    have h : (fun x y => bell m a (if outer then x else y)) = p.exp.val := by
      funext x y
      exact congrArg Real.exp (e x y).symm
    rw [h]
    exact p.exp.cont

/-- A product of exponential weights can reach the integrator as a
single exponential. Extract a Gaussian envelope and retain the residual
exponent. Its bound and reflection are checked separately. -/
def splitExp (outer : Bool) (m a : ℝ) (p q : Form)
    (e : ∀ x y, p.val x y = -a * ((if outer then x else y) - m)^2 + q.val x y) : Form where
  raw := p.exp.raw
  val x y := bell m a (if outer then x else y) * Real.exp (q.val x y)
  eq x y := by
    rw [p.exp.eq]
    exact congrArg some ((congrArg Real.exp (e x y)).trans (Real.exp_add _ _))
  cont := by
    have h : (fun x y => bell m a (if outer then x else y) * Real.exp (q.val x y)) = p.exp.val := by
      funext x y
      exact ((congrArg Real.exp (e x y)).trans (Real.exp_add _ _)).symm
    rw [h]
    exact p.exp.cont

def erfc (a : Form) : Form where
  raw x y := Functions.erfcR.apply (a.raw x y)
  val x y := Functions.erfcR.value (a.val x y)
  eq x y := by rw [a.eq]; exact StepSource.erfc_apply _
  cont := (show Continuous Functions.erfcR.value from StepSource.errValue_continuous true).comp a.cont

def reflected (m n : ℝ) (f g : Form)
    (h : ∀ x y, f.val (2*m-x) (2*n-y) = g.val x y) : Factor m n :=
  Factor.erfc m n f.val g.val f.cont h

def reflectedExp (m n : ℝ) (f g : Form)
    (h : ∀ x y, f.val (2*m-x) (2*n-y) = g.val x y)
    (c : ℝ) (hb : ∀ x y, f.val x y ≤ c) : Factor m n :=
  Factor.boundedExp m n f.val g.val f.cont h c hb

theorem int_pos (z : ℤ) (h : 0 < z) : (0 : ℝ) < z := by exact_mod_cast h
theorem rat_pos (q : ℚ) (h : 0 < q) : (0 : ℝ) < q := by exact_mod_cast h
end Form

/-- The hole stands for the inner observation. Keep the order of the
multiplications in the original program. -/
structure Frame where
  raw : ℝ → Option ℝ → Option ℝ
  val : ℝ → ℝ
  pos : ∀ x, 0 < val x
  eq : ∀ x t, raw x t = Value.mul (some (val x)) t

def Frame.hole : Frame :=
  ⟨fun _ t => t, fun _ => 1, fun _ => one_pos, fun _ t => (Value.mul_one_left t).symm⟩

def Frame.step (left : Bool) (a : Form) (hp : ∀ x, 0 < a.val x 0) (f : Frame) : Frame where
  raw x t := if left then Value.mul (a.raw x 0) (f.raw x t) else Value.mul (f.raw x t) (a.raw x 0)
  val x := a.val x 0 * f.val x
  pos x := mul_pos (hp x) (f.pos x)
  eq x t := by
    rw [a.eq, f.eq]
    cases t <;> cases left <;> simp [Value.mul, mul_assoc, mul_comm, mul_left_comm]

def observe (f : ℝ → Option ℝ) :=
  massValue (weightValue (some f) lebesgueValue)

def layer (outer : Frame) (inner : Form) :=
  observe (fun x => outer.raw x (observe (inner.raw x)))

theorem layer_eq (m n a b : ℝ) (outer : Frame) (inner : Form) (f : ℝ → ℝ → ℝ)
    (h : ∀ x y, outer.val x * inner.val x y = bell m a x * (bell n b y * f x y)) :
    layer outer inner = nested m n a b f := by
  have e (g : ℝ → Option ℝ) : observe g = partialIntegral volume g :=
    DensityProgram.mass_weight g
  unfold layer nested
  rw [e]
  apply congrArg (partialIntegral volume)
  funext x
  rw [outer.eq, e, ← StepSource.partialIntegral_const_mul (outer.pos x).ne',
      show ∀ t : Option ℝ, Value.mul t (some (bell m a x)) =
        Value.mul (some (bell m a x)) t from fun t => by cases t <;> simp [Value.mul, mul_comm],
      ← StepSource.partialIntegral_const_mul (show bell m a x ≠ 0 from (Real.exp_pos _).ne')]
  apply congrArg (partialIntegral volume)
  funext y
  rw [inner.eq]
  exact congrArg some (h x y)

theorem polynomialQuotient (flip : Bool) (m n a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (w : Weight m n) (probe : ℝ → ℝ → ℝ) (poly : Probe probe) (p : Frame) (f : Form) (q : Frame) (g : Form)
    (hf : ∀ x y, p.val x * f.val x y =
      bell m a x * (bell n b y * (probe x y * w.val x y)))
    (hg : ∀ x y, q.val x * g.val x y = bell m a x * (bell n b y * w.val x y))
    (r : ℝ) (hr : ∀ x y, probe (2*m-x) (2*n-y) + probe x y = 2*r) :
    (if flip then Value.mul (Value.inv (layer q g)) (layer p f)
      else Value.mul (layer p f) (Value.inv (layer q g))) = some r := by
  rw [layer_eq m n a b p f _ hf, layer_eq m n a b q g _ hg]
  have swap (x y : Option ℝ) : Value.mul x y = Value.mul y x := by
    cases x <;> cases y <;> simp [Value.mul, mul_comm]
  rw [show ∀ x y, (if flip then Value.mul y x else Value.mul x y) = Value.mul x y
    from fun x y => by cases flip; exact rfl; exact swap _ _]
  exact reflected_mean m n a b ha hb w.val w.cont w.pos w.bounded w.symm probe poly r hr

#qsym_check_axioms polynomialQuotient

theorem quotient (flip : Bool) (m n a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (w : Weight m n) (u v c : ℝ) (p : Frame) (f : Form) (q : Frame) (g : Form)
    (hf : ∀ x y, p.val x * f.val x y =
      bell m a x * (bell n b y * ((u*x + v*y + c) * w.val x y)))
    (hg : ∀ x y, q.val x * g.val x y = bell m a x * (bell n b y * w.val x y))
    (r : ℝ) (hr : u*m + v*n + c = r) :
    (if flip then Value.mul (Value.inv (layer q g)) (layer p f)
      else Value.mul (layer p f) (Value.inv (layer q g))) = some r := by
  refine polynomialQuotient flip m n a b ha hb w (fun x y => u*x + v*y + c)
    (.add (.add (.mul (.lit u) .x) (.mul (.lit v) .y)) (.lit c)) p f q g hf hg r ?_
  intro x y
  rw [← hr]
  ring

#qsym_check_axioms quotient
end QSym.Distribution.SymmetricIntegral
