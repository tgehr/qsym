import QSym.RowInterval

/-! A rational affine form is evaluated on the reachable part of the
iterator. Keep a typed syntax tree for matching the original partial
operations, and use the affine coefficients only for the side conditions. -/
noncomputable section
namespace QSym.Distribution.IndependentProduct.StagedRow
open Functions

structure QLine where
  base : ℚ
  index : ℚ
  size : ℚ
  deriving DecidableEq

namespace QLine
def add (a b : QLine) : QLine := ⟨a.base+b.base, a.index+b.index, a.size+b.size⟩
def scale (q : ℚ) (a : QLine) : QLine := ⟨q*a.base,q*a.index,q*a.size⟩
def ofLine (a : Line) : QLine := ⟨a.base,a.index,a.size⟩
def eval (a : QLine) (n i : ℕ) := a.base + a.index*i + a.size*n
def positive (a : QLine) := decide (0 < a.base+a.size ∧ 0 ≤ a.size ∧ 0 ≤ a.index+a.size)

theorem pos {a : QLine} (ok : a.positive = true) {n i : ℕ} (hi : i < n) :
    0 < a.eval n i := by
  obtain ⟨hc,hs,hj⟩ := of_decide_eq_true ok
  have h : (i : ℚ) + 1 ≤ n := by exact_mod_cast hi
  have := mul_nonneg hs (sub_nonneg.mpr h)
  have := mul_nonneg hj (Nat.cast_nonneg (α := ℚ) i)
  unfold eval
  linarith
end QLine

inductive RationalIndex where
  | lit (q : ℚ)
  | natural (a : Index)
  | plus (a b : RationalIndex)
  | left (q : ℚ) (a : RationalIndex)
  | right (a : RationalIndex) (q : ℚ)

namespace RationalIndex

def line : RationalIndex → QLine
  | .lit q => ⟨q,0,0⟩
  | .natural a => .ofLine a.line
  | .plus a b => a.line.add b.line
  | .left q a | .right a q => a.line.scale q

def valid : RationalIndex → Bool
  | .lit _ => true
  | .natural a => a.valid
  | .plus a b => a.valid && b.valid
  | .left _ a | .right a _ => a.valid

def read (n i : ℕ) : RationalIndex → Option ℚ
  | .lit q => some q
  | .natural a => castZQ.apply (castNZ.apply (a.read n i))
  | .plus a b => addQ.apply (a.read n i) (b.read n i)
  | .left q a => mulQ.apply (some q) (a.read n i)
  | .right a q => mulQ.apply (a.read n i) (some q)

def value (a : RationalIndex) (n i : ℕ) : ℝ := a.line.eval n i

variable {a b w : RationalIndex} {n i : ℕ}
theorem eval (ha : a.valid = true) (hi : i < n) : a.read n i = some (a.line.eval n i) := by
  induction a with
  | lit => simp [read,line,QLine.eval]
  | natural x =>
    obtain ⟨k,hk,hx⟩ := x.exactRead hi ha
    simp [read, hk, Function1.apply, castNZ, castZQ, line, QLine.ofLine, QLine.eval]
    exact_mod_cast hx
  | plus x y hx hy =>
    obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp ha
    simp [read,hx hl,hy hr,Function2.apply,addQ,line,QLine.add,QLine.eval]
    ring
  | left q x hx | right x q hx =>
    simp [read,hx ha,Function2.apply,mulQ,line,QLine.scale,QLine.eval]
    ring

def fits (a b w : RationalIndex) :=
  a.valid && b.valid && w.valid && w.line.positive && decide (a.line.add w.line = b.line)

theorem width (ok : fits a b w = true) (hi : i < n) :
    0 < w.line.eval n i ∧ a.line.eval n i + w.line.eval n i = b.line.eval n i := by
  simp only [fits,Bool.and_eq_true,decide_eq_true_eq] at ok
  refine ⟨QLine.pos ok.1.2 hi, ?_⟩
  rw [←ok.2]
  simp only [QLine.add,QLine.eval]
  ring

theorem ordered (ok : fits a b w = true) (hi : i < n) : a.value n i < b.value n i := by
  obtain ⟨hp,eq⟩ := width ok hi
  unfold value
  exact_mod_cast (show a.line.eval n i < b.line.eval n i by linarith)

def density (a b w : RationalIndex) (n i : ℕ) :=
  weightValue (some fun x : ℝ => castQR.apply (Value.mask
    (Value.and (Value.le (castQR.apply (a.read n i)) (some x))
      (Value.le (some x) (castQR.apply (b.read n i)))) (invQ.apply (w.read n i)))) lebesgueValue

def law (a b : RationalIndex) (n i : ℕ) := realFactor (Uniform.pdf (a.value n i) (b.value n i))

theorem factors (n : ℕ) (a b w : RationalIndex) (ok : fits a b w = true) :
    Factors n (density a b w n) (law a b n) := by
  refine ⟨fun i hi => ?_, fun i hi => uniform_mass (ordered ok hi)⟩
  obtain ⟨hp,eq⟩ := width ok hi
  simp only [fits,Bool.and_eq_true] at ok
  unfold density law
  apply Convolution.weight_law
  intro x
  rw [eval ok.1.1.1.1 hi, eval ok.1.1.1.2 hi, eval ok.1.1.2 hi]
  refine Eq.trans ?_ (real_uniform_factor rfl rfl rfl x)
  have ew : b.value n i - a.value n i = (w.line.eval n i : ℝ) := by
    unfold value
    exact_mod_cast (show b.line.eval n i - a.line.eval n i = w.line.eval n i by linarith)
  rw [ew]
  simp [value,Value.le,stagedAnd,Function1.apply,castQR,invQ,hp.ne']
  cases h : (decide (↑(a.line.eval n i) ≤ x) && decide (x ≤ ↑(b.line.eval n i))) <;> simp [h,Value.mask]

def guarded (a b w : RationalIndex) (n i : ℕ) : Option (D (D ℝ)) :=
  Binding.conditionalValue (leQ.apply (a.read n i) (b.read n i))
    (bindValue (density a b w n i) (some fun x => some (Presentation.dirac (Presentation.dirac x)))) (some (.dirac .zero))

theorem guardedFactors (n : ℕ) (a b w : RationalIndex) (ok : fits a b w = true) :
    MarkedFactors n (guarded a b w n) (law a b n) := by
  have base := (factors n a b w ok).marked
  refine ⟨fun i hi => ?_, base.unit⟩
  obtain ⟨hp,eq⟩ := width ok hi
  have hle : a.line.eval n i ≤ b.line.eval n i := by linarith
  simp only [fits,Bool.and_eq_true] at ok
  rw [guarded,eval ok.1.1.1.1 hi,eval ok.1.1.1.2 hi]
  simpa [leQ,Function2.apply,hle,Binding.conditionalValue] using base.read i hi

theorem moment (n : ℕ) (a b w : RationalIndex) (ok : fits a b w = true) (i : Fin n) :
    RawIntegral (independent n (law a b n) realRow) (realAt i)
      ((a.value n i + b.value n i)/2) :=
  real_coordinate n (a.value n) (b.value n) (fun _ hi => ordered ok hi) i

#qsym_check_axioms factors
#qsym_check_axioms guardedFactors
#qsym_check_axioms moment
end RationalIndex
end QSym.Distribution.IndependentProduct.StagedRow
