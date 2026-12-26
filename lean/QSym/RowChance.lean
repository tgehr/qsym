import QSym.RowIndex

/-! Discharge bounds and error checks only for visited indices. Keep the
success and failure branches of every checked bind until then. -/
noncomputable section
namespace QSym.Distribution.IndependentProduct.StagedRow
open Functions

inductive Test where
  | present (a : Index)
  | nonzero (a : Index)
  | le (a b : Index)

def Test.holds : Test → Bool
  | .present a => a.valid
  | .nonzero a => a.valid && a.positive
  | .le a b => a.valid && b.valid && (b.line.sub a.line).nonnegative

def Test.read (n i : ℕ) : Test → Option Bool
  | .present a => Binding.definedValue (a.read n i)
  | .nonzero a => nonzeroN.apply (a.read n i)
  | .le a b => leN.apply (a.read n i) (b.read n i)

variable {n i : ℕ}

theorem Test.sound {t : Test} (ok : t.holds = true) (h : i < n) : t.read n i = some true := by
  cases t with
  | present a => simp [read, Index.eval h (show a.valid = true from ok), Binding.definedValue]
  | nonzero a =>
    obtain ⟨ha,hp⟩ := Bool.and_eq_true_iff.mp (show (a.valid && a.positive) = true from ok)
    simp [read, Index.eval h ha, nonzeroN, Function1.apply, (Index.pos h hp).ne']
  | le a b =>
    simp only [holds, Bool.and_eq_true] at ok
    simp [read, Index.eval h ok.1.1, Index.eval h ok.1.2, leN, Function2.apply, Index.le h ok.2]

inductive Checks where
  | done
  | guard (t : Test) (rest : Checks)
  | assert (t : Test) (rest : Checks)

def Checks.holds : Checks → Bool
  | .done => true
  | .guard t rest | .assert t rest => t.holds && rest.holds

def Checks.apply (n i : ℕ) (d : Option (D (D α))) : Checks → Option (D (D α))
  | .done => d
  | .guard t rest => Binding.guardValue (t.read n i) (rest.apply n i d)
  | .assert t rest => Binding.conditionalValue (t.read n i) (rest.apply n i d) (some (.dirac .zero))

theorem Checks.sound {c : Checks} (ok : c.holds = true) (h : i < n) (d : Option (D (D α))) :
    c.apply n i d = d := by
  induction c with
  | done => rfl
  | guard t r ih | assert t r ih =>
    simp only [holds, Bool.and_eq_true] at ok
    simp [apply, Test.sound ok.1 h, ih ok.2, Binding.guardValue, Binding.conditionalValue]

structure Ratio where
  a : Index
  b : Index
  flip : Bool

def Ratio.valid (p : Ratio) := p.a.valid && p.b.valid && p.b.positive &&
  (p.b.line.sub p.a.line).nonnegative

def Ratio.prob (p : Ratio) (n i : ℕ) : ℚ :=
  let x := (p.a.value n i : ℚ) / p.b.value n i
  if p.flip then 1-x else x

def Ratio.real (p : Ratio) (n i : ℕ) : ℝ := p.prob n i

def Ratio.read (p : Ratio) (n i : ℕ) :=
  let q := fun a : Index => castZQ.apply (castNZ.apply (a.read n i))
  let r := mulQ.apply (q p.a) (invQ.apply (q p.b))
  if p.flip then addQ.apply (mulQ.apply (some (-1)) r) (some 1) else r

theorem Ratio.sound {p : Ratio} (ok : p.valid = true) (h : i < n) :
    p.read n i = some (p.prob n i) ∧ 0 ≤ p.prob n i ∧ p.prob n i ≤ 1 := by
  simp only [valid, Bool.and_eq_true] at ok
  have hp := Index.pos (a := p.b) h ok.1.2
  have bp : (0 : ℚ) < p.b.value n i := by positivity
  have ha := Index.le (a := p.a) (b := p.b) h ok.2
  have ub : (p.a.value n i : ℚ) / p.b.value n i ≤ 1 :=
    (div_le_one bp).mpr (by exact_mod_cast ha)
  have lb : (0 : ℚ) ≤ (p.a.value n i : ℚ) / p.b.value n i := by positivity
  constructor
  · simp [read, prob, Index.eval h ok.1.1.1, Index.eval h ok.1.1.2, Function1.apply, Function2.apply,
      castNZ, castZQ, invQ, mulQ, addQ, hp.ne', div_eq_mul_inv, sub_eq_add_neg, add_comm]
    split <;> rfl
  · unfold prob
    dsimp only
    split <;> constructor <;> linarith

def bits (q p : Option ℝ) : Option (D (D Bool)) :=
  addValue (scaleValue q (some (.dirac (.dirac false)))) (scaleValue p (some (.dirac (.dirac true))))

def coin (p : Option ℝ) := bits
  (Value.add (some ((1 : ℤ) : ℝ)) (Value.mul (some ((-1 : ℤ) : ℝ)) p)) p

theorem coinEq (p : ℝ) : coin (some p) = mark (two (1-p) p false true) := by
  simp [coin, Value.add, Value.mul, sub_eq_add_neg]
  rfl

def flipQ (x : ℚ) := Binding.conditionalValue
  (Value.and (leQ.apply (some 0) (some x)) (leQ.apply (some x) (some 1)))
  (coin (castQR.apply (some x))) (some (.dirac .zero))

def throughQ (c : Checks) (p : Ratio) (n i : ℕ) :=
  bindValue (c.apply n i (diracValue (diracValue (p.read n i)))) (some fun m => check m flipQ)

theorem ratioFactors (n : ℕ) (c : Checks) (p : Ratio)
    (ok : (c.holds && p.valid) = true) :
    MarkedFactors n (throughQ c p n) (coins (p.real n)) := by
  simp only [Bool.and_eq_true] at ok
  refine ⟨fun i hi => ?_, fun i _ => bit_mass _⟩
  obtain ⟨hp,hl,hu⟩ := Ratio.sound ok.2 hi
  rw [throughQ, Checks.sound ok.1 hi, hp]
  change check (.dirac (p.prob n i)) flipQ = _
  rw [check_dirac]
  simpa [flipQ, leQ, Function2.apply, Function1.apply, castQR, hl, hu, Value.and,
    Binding.conditionalValue, Ratio.real, coins] using coinEq (p.real n i)

#qsym_check_axioms ratioFactors
end QSym.Distribution.IndependentProduct.StagedRow
