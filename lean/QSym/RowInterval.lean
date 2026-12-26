import QSym.RowIndex

/-! Check an interval from the evaluated lower endpoint, upper endpoint
and mask height. The height must be the reciprocal of the width on every
reachable iteration. -/
noncomputable section
namespace QSym.Distribution.IndependentProduct.StagedRow
open Functions

inductive Endpt where
  | integer (z : ℤ)
  | natural (a : Index)

def Endpt.line : Endpt → Line
  | .integer z => ⟨z, 0, 0⟩
  | .natural a => a.line

def Endpt.valid : Endpt → Bool
  | .integer _ => true
  | .natural a => a.valid

def Endpt.read (n i : ℕ) : Endpt → Option ℝ
  | .integer z => some (z : ℝ)
  | .natural a => castQR.apply (castZQ.apply (castNZ.apply (a.read n i)))

def Endpt.value (a : Endpt) (n i : ℕ) : ℝ := a.line.atIndex n i

variable {n i : ℕ}

theorem Endpt.eval {a : Endpt} (h : i < n) (ha : a.valid = true) :
    a.read n i = some (a.value n i) := by
  cases a with
  | integer z => simp [read, value, line, Line.atIndex]
  | natural x =>
    obtain ⟨k,hk,eq⟩ := x.exactRead h ha
    simp [read, hk, castQR, castZQ, castNZ, Function1.apply, value, line, ←eq]

inductive Height where
  | one
  | rational (q : ℚ) (width : ℕ)
  | inverse (width : Index)

def Height.width : Height → Index
  | .one => .constant 1
  | .rational _ k => .constant k
  | .inverse a => a

def Height.valid : Height → Bool
  | .one => true
  | .rational q k => decide (q = (k:ℚ)⁻¹)
  | .inverse a => a.valid

def Height.read (n i : ℕ) (p : Option Bool) : Height → Option ℝ
  | .one => castQR.apply (castZQ.apply (castNZ.apply (Value.mask p (some 1))))
  | .rational q _ => castQR.apply (Value.mask p (some q))
  | .inverse a => castQR.apply (Value.mask p
      (invQ.apply (castZQ.apply (castNZ.apply (a.read n i)))))

def IntervalOK (a b : Endpt) (k : Height) : Bool :=
  a.valid && b.valid && k.valid && k.width.positive &&
    decide (b.line.sub a.line = k.width.line)

variable {a b : Endpt} {k : Height}

theorem intervalWidth (ok : IntervalOK a b k = true) (h : i < n) :
    a.value n i < b.value n i ∧ b.value n i - a.value n i = (k.width.value n i : ℝ) := by
  simp only [IntervalOK, Bool.and_eq_true, decide_eq_true_eq] at ok
  have eq : b.line.atIndex n i - a.line.atIndex n i = k.width.line.atIndex n i := by
    rw [←ok.2]
    simp only [Line.sub, Line.atIndex]
    ring
  have pos := Line.lower h ok.1.2
  simp only [Line.sub, Line.atIndex, zero_mul, add_zero, sub_zero] at pos
  have ep : 0 < k.width.line.atIndex n i := by unfold Line.atIndex; omega
  have ep' : (0 : ℝ) < (k.width.line.atIndex n i : ℝ) := by exact_mod_cast ep
  have ew : b.value n i - a.value n i = (k.width.line.atIndex n i : ℝ) := by
    unfold Endpt.value
    exact_mod_cast eq
  refine ⟨sub_pos.mp (ew.symm ▸ ep'), ?_⟩
  rw [ew, Index.value, ←Int.cast_natCast, Int.toNat_of_nonneg ep.le]

theorem heightMask {p : Bool} (ok : IntervalOK a b k = true) (h : i < n) :
    k.read n i (some p) = Value.mask (some p) (some ((b.value n i - a.value n i)⁻¹)) := by
  rw [(intervalWidth ok h).2]
  simp only [IntervalOK, Bool.and_eq_true, decide_eq_true_eq] at ok
  have hi := Index.pos h ok.1.2
  have vk := ok.1.1.2
  cases k with
  | one =>
    cases p <;> norm_num [Height.read, Height.width, Index.value, Index.line, Line.atIndex,
      Value.mask, Function1.apply, castNZ, castZQ, castQR]
  | rational q w =>
    have hh : q = (w:ℚ)⁻¹ := of_decide_eq_true vk
    cases p <;> simp [Height.read, Height.width, Index.value, Index.line, Line.atIndex,
      Value.mask, Function1.apply, castQR, hh]
  | inverse t =>
    have hp : 0 < t.value n i := hi
    cases p <;> simp [Height.read, Height.width, Index.eval h (show t.valid = true from vk),
      Value.mask, Function1.apply, castNZ, castZQ, castQR, invQ, hp.ne']

def interval (n i : ℕ) (a b : Endpt) (k : Height) :=
  weightValue (some fun x : ℝ => k.read n i
    (Value.and (Value.le (a.read n i) (some x)) (Value.le (some x) (b.read n i)))) lebesgueValue

theorem uniformFactors (n : ℕ) (a b : Endpt) (k : Height) (ok : IntervalOK a b k = true) :
    Factors n (fun i => interval n i a b k)
      (fun i => realFactor (Uniform.pdf (a.value n i) (b.value n i))) := by
  refine ⟨fun i hi => ?_, fun i hi => uniform_mass (intervalWidth ok hi).1⟩
  apply Convolution.weight_law
  intro x
  have valid := ok
  simp only [IntervalOK, Bool.and_eq_true] at valid
  obtain ⟨⟨⟨⟨ha,hb⟩,_⟩,_⟩,_⟩ := valid
  rw [Endpt.eval hi ha, Endpt.eval hi hb]
  refine Eq.trans ?_ (real_uniform_factor rfl rfl rfl x)
  simp [Value.le, stagedAnd]
  exact heightMask ok hi

theorem Factors.marked {α : Type} {f : ℕ → Option (D α)} {d : ℕ → D α}
    (h : Factors n f d) :
    MarkedFactors n (fun i => bindValue (f i) (some fun x => some (.dirac (.dirac x)))) d := by
  refine ⟨fun i hi => ?_, h.unit⟩
  rw [h.read i hi]
  rfl

theorem intervalMoment (n : ℕ) (a b : Endpt) (k : Height)
    (ok : IntervalOK a b k = true) (i : Fin n) :
    RawIntegral (independent n (fun j => realFactor (Uniform.pdf (a.value n j) (b.value n j))) realRow)
      (realAt i) ((a.value n i + b.value n i)/2) :=
  real_coordinate n (a.value n) (b.value n) (fun _ hi => (intervalWidth ok hi).1) i

#qsym_check_axioms uniformFactors
#qsym_check_axioms Factors.marked
#qsym_check_axioms intervalMoment
end QSym.Distribution.IndependentProduct.StagedRow
