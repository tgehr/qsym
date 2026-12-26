import QSym.RowInterval
import QSym.RowChance

/-! Checked uniform endpoints are evaluated in sequence. The law of
the final draw uses only the order of the resulting real endpoints.
A common fractional displacement need not be a probability. -/
noncomputable section
namespace QSym.Distribution.IndependentProduct.StagedRow
open Functions

def realSpan (a b : Option ℝ) : Option (D (D ℝ)) :=
  Binding.conditionalValue (Value.le a b)
    (bindValue (Binding.conditionalValue
      (Value.not (Value.nonzero (Value.add a (Value.mul (some ((-1 : ℤ) : ℝ)) b))))
      (diracValue a)
      (weightValue (some fun x : ℝ =>
        Value.mask (Value.and (Value.le a (some x)) (Value.le (some x) b))
          (Value.inv (Value.add b (Value.mul (some ((-1 : ℤ) : ℝ)) a)))) lebesgueValue))
      (some fun x => some (.dirac (.dirac x)))) (some (.dirac .zero))

theorem spanLaw (a b : ℝ) (h : a < b) :
    realSpan (some a) (some b) = mark (realFactor (Uniform.pdf a b)) := by
  have hn : a + -b ≠ 0 := by linarith
  have hp : b + -a ≠ 0 := by linarith
  have he : weightValue (some fun x : ℝ =>
      Value.mask (Value.and (Value.le (some a) (some x)) (Value.le (some x) (some b)))
        (some (b-a)⁻¹)) lebesgueValue = some (realFactor (Uniform.pdf a b)) :=
    Convolution.weight_law (real_uniform_factor rfl rfl rfl)
  have low : Value.le (some a) (some b) = some true := by simp [Value.le,h.le]
  unfold realSpan
  rw [low]
  simp only [Value.add, Value.mul, Int.cast_neg, Int.cast_one, neg_mul, one_mul]
  have nz : Value.nonzero (some (a + -b)) = some true := by simp [Value.nonzero,hn]
  have inv : Value.inv (some (b + -a)) = some (b-a)⁻¹ := by simp [Value.inv,hp,sub_eq_add_neg]
  rw [nz, inv, he]
  rfl

structure Slide where
  x : Index
  y : Index
  left : Option ℚ
  right : Option ℚ

namespace Slide
def valid (s : Slide) := s.x.valid && s.y.valid && s.y.positive &&
  decide (s.left.getD 0 < s.right.getD 0)

def endpoint (s : Slide) (t : Option ℚ) (n i : ℕ) : ℚ :=
  (s.x.value n i : ℚ) / s.y.value n i + t.getD 0

def read (s : Slide) (t : Option ℚ) (n i : ℕ) :=
  let q := fun a : Index => castZQ.apply (castNZ.apply (a.read n i))
  let r := mulQ.apply (q s.x) (invQ.apply (q s.y))
  match t with
  | none => r
  | some d => addQ.apply r (some d)

variable {s : Slide} {n i : ℕ}
theorem eval (t : Option ℚ) (ok : s.valid = true) (hi : i < n) :
    s.read t n i = some (s.endpoint t n i) := by
  simp only [valid,Bool.and_eq_true] at ok
  have hn := Index.pos hi ok.1.2
  cases t <;> simp [read,endpoint,Index.eval hi ok.1.1.1,Index.eval hi ok.1.1.2,Function1.apply,
    Function2.apply,castNZ,castZQ,mulQ,invQ,addQ,hn.ne',div_eq_mul_inv]

theorem ordered (ok : s.valid = true) (_hi : i < n) :
    (s.endpoint s.left n i : ℝ) < (s.endpoint s.right n i : ℝ) := by
  have ho : s.left.getD 0 < s.right.getD 0 := of_decide_eq_true (Bool.and_eq_true_iff.mp ok).2
  rw [Rat.cast_lt]
  unfold endpoint
  linarith

def draw (s : Slide) (a b : Checks) (n i : ℕ) :=
  bindValue (a.apply n i (diracValue (diracValue (s.read s.left n i)))) (some fun m => check m fun x =>
    bindValue (b.apply n i (diracValue (diracValue (s.read s.right n i)))) (some fun r => check r fun y =>
      realSpan (castQR.apply (some x)) (castQR.apply (some y))))

def law (s : Slide) (n i : ℕ) :=
  realFactor (Uniform.pdf (s.endpoint s.left n i) (s.endpoint s.right n i))

theorem factors (n : ℕ) (s : Slide) (a b : Checks) (ok : (s.valid && a.holds && b.holds) = true) :
    MarkedFactors n (s.draw a b n) (s.law n) := by
  simp only [Bool.and_eq_true] at ok
  refine ⟨fun i hi => ?_, fun i hi => uniform_mass (ordered ok.1.1 hi)⟩
  rw [draw,Checks.sound ok.1.2 hi, Checks.sound ok.2 hi,eval _ ok.1.1 hi,eval _ ok.1.1 hi]
  change check (.dirac _) _ = _
  rw [check_dirac]
  change check (.dirac _) _ = _
  rw [check_dirac]
  simpa only [castQR, Function1.apply, Option.some_bind, if_true] using spanLaw _ _ (ordered ok.1.1 hi)

def mean (s : Slide) (n i : ℕ) :=
  ((s.endpoint s.left n i : ℝ) + s.endpoint s.right n i) / 2

theorem moment (n : ℕ) (s : Slide) (ok : s.valid = true) (i : Fin n) :
    RawIntegral (independent n (s.law n) realRow) (realAt i) (s.mean n i) :=
  real_coordinate n (fun j => s.endpoint s.left n j) (fun j => s.endpoint s.right n j)
    (fun _ hi => ordered ok hi) i

#qsym_check_axioms spanLaw
#qsym_check_axioms factors
#qsym_check_axioms moment
end Slide
end QSym.Distribution.IndependentProduct.StagedRow
