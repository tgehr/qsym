import QSym.RowChance

/-! Read direct weighted choices as well as checked probability expressions.
The test list belongs to the source kernel. All arithmetic obligations are
local to a visit, so an empty iterator never tests a denominator. -/
noncomputable section
namespace QSym.Distribution.IndependentProduct.StagedRow
open Functions

variable {n i : ℕ}

def direct (c : Checks) (p : Ratio) (n i : ℕ) :=
  c.apply n i (coin (castQR.apply (p.read n i)))

theorem directFactors (n : ℕ) (c : Checks) (p : Ratio)
    (ok : (c.holds && p.valid) = true) :
    MarkedFactors n (direct c p n) (coins (p.real n)) := by
  simp only [Bool.and_eq_true] at ok
  refine ⟨fun i hi => ?_, fun i _ => bit_mass _⟩
  rw [direct, Checks.sound ok.1 hi, (Ratio.sound ok.2 hi).1]
  simpa [Function1.apply, castQR, Ratio.real, coins] using coinEq (p.real n i)

def scaled (p : Ratio) (n i : ℕ) :=
  let cast := fun a : Index => castZQ.apply (castNZ.apply (a.read n i))
  Value.mul (castQR.apply (cast p.a)) (castQR.apply (invQ.apply (cast p.b)))

def flipReal (x : ℝ) := Binding.conditionalValue
  (Value.and (Value.le (some ((0 : ℤ) : ℝ)) (some x)) (Value.le (some x) (some ((1 : ℤ) : ℝ))))
  (coin (some x)) (some (.dirac .zero))

def throughReal (c : Checks) (p : Ratio) (n i : ℕ) :=
  bindValue (c.apply n i (diracValue (diracValue (scaled p n i)))) (some fun m => check m flipReal)

theorem realFactors (n : ℕ) (c : Checks) (a b : Index)
    (ok : (c.holds && (Ratio.mk a b false).valid) = true) :
    MarkedFactors n (throughReal c ⟨a,b,false⟩ n) (coins (Ratio.real ⟨a,b,false⟩ n)) := by
  simp only [Bool.and_eq_true] at ok
  refine ⟨fun i hi => ?_, fun i _ => bit_mass _⟩
  let p := Ratio.mk a b false
  have hp : p.valid = true := ok.2
  obtain ⟨_,hl,hu⟩ := Ratio.sound hp hi
  have h₁ : 0 ≤ p.real n i := by unfold Ratio.real; exact_mod_cast hl
  have h₂ : p.real n i ≤ 1 := by unfold Ratio.real; exact_mod_cast hu
  simp only [p, Ratio.valid, Bool.and_eq_true] at hp
  have hr : scaled p n i = some (p.real n i) := by
    simp [scaled, p, Ratio.real, Ratio.prob, Index.eval hi hp.1.1.1, Index.eval hi hp.1.1.2,
      Function1.apply, castNZ, castZQ, invQ, castQR, Value.mul, (Index.pos hi hp.1.2).ne', div_eq_mul_inv]
  rw [throughReal, Checks.sound ok.1 hi, hr]
  change check (.dirac (p.real n i)) flipReal = mark (coins (p.real n) i)
  rw [check_dirac]
  simpa [flipReal, Value.le, Function2.apply, h₁, h₂, Value.and,
    Binding.conditionalValue, coins] using coinEq (p.real n i)

def adjacent (c : Checks) (p : Ratio) (n i : ℕ) :=
  let q := castQR.apply (invQ.apply (castZQ.apply (castNZ.apply (p.b.read n i))))
  c.apply n i (bits q (castQR.apply (p.read n i)))

theorem adjacentFactors (n : ℕ) (c : Checks) (a b : Index)
    (ok : (c.holds && (Ratio.mk a b false).valid &&
      decide (b.line = a.line.add ⟨1,0,0⟩)) = true) :
    MarkedFactors n (adjacent c ⟨a,b,false⟩ n) (coins (Ratio.real ⟨a,b,false⟩ n)) := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
  refine ⟨fun i hi => ?_, fun i _ => bit_mass _⟩
  let p := Ratio.mk a b false
  have hp : p.valid = true := ok.1.2
  rw [adjacent, Checks.sound ok.1.1 hi, (Ratio.sound hp hi).1]
  simp only [p, Ratio.valid, Bool.and_eq_true] at hp
  obtain ⟨x,hx,ex⟩ := Index.exactRead a hi hp.1.1.1
  obtain ⟨y,hy,ey⟩ := Index.exactRead b hi hp.1.1.2
  rw [ok.2] at ey
  simp only [Line.atIndex, Line.add] at ey ex
  have hadd : b.value n i = a.value n i + 1 := by
    rw [Index.eval hi hp.1.1.1] at hx
    rw [Index.eval hi hp.1.1.2] at hy
    simp only [Option.some.injEq] at hx hy
    rw [hx,hy]
    zify
    linear_combination ey - ex
  have hq : (b.value n i : ℝ)⁻¹ = 1 - p.real n i := by
    simp [p, Ratio.real, Ratio.prob, hadd]
    field_simp
  simp only [Index.eval hi hp.1.1.2]
  simpa [bits, coin, Function1.apply, castQR, castZQ, castNZ, invQ, (Index.pos hi hp.1.2).ne',
    hq, p, Ratio.real, Value.add, Value.mul, sub_eq_add_neg, coins] using coinEq (p.real n i)

def series (a b : ℚ) (i : ℕ) : ℝ := ↑(a * b ^ i)
def powers (a b : ℚ) (i : ℕ) :=
  let power := powQN.apply (some b) (some i)
  bits (castQR.apply (addQ.apply (mulQ.apply (some (-a)) power) (some 1)))
    (castQR.apply (mulQ.apply (some a) power))

theorem powerFactors (n : ℕ) (a b : ℚ) (_h : 0 ≤ a ∧ a ≤ 1 ∧ 0 ≤ b ∧ b ≤ 1) :
    MarkedFactors n (powers a b) (coins (series a b)) := by
  refine ⟨fun i _ => ?_, fun i _ => bit_mass _⟩
  simpa [series, powers, Function1.apply, Function2.apply, powQN, castQR, mulQ, addQ,
    coin, Value.add, Value.mul, coins, add_comm] using coinEq (series a b i)

#qsym_check_axioms directFactors

def coefficient (r : ℚ) (i : ℕ) : ℝ := ↑((i : ℚ) * r)
def multiply (r : ℚ) (i : ℕ) :=
  let t := castZQ.apply (castNZ.apply (some i))
  bits (castQR.apply (addQ.apply (mulQ.apply (some (-r)) t) (some 1)))
    (castQR.apply (mulQ.apply t (some r)))

def checkedMultiply (n : ℕ) (c : Checks) (r : ℚ) (i : ℕ) :=
  c.apply n i (multiply r i)

theorem coefficientFactors (n : ℕ) (c : Checks) (r : ℚ)
    (ok : c.holds = true) (_bound : 0 ≤ r ∧ n * r ≤ 1) :
    MarkedFactors n (checkedMultiply n c r) (coins (coefficient r)) := by
  refine ⟨fun i hi => ?_, fun i _ => bit_mass _⟩
  rw [checkedMultiply, Checks.sound ok hi]
  simpa [coefficient, multiply, Function1.apply, Function2.apply, castNZ, castZQ, castQR,
    mulQ, addQ, coin, Value.add, Value.mul, coins, add_comm, mul_comm] using coinEq (coefficient r i)

#qsym_check_axioms coefficientFactors
#qsym_check_axioms realFactors
#qsym_check_axioms adjacentFactors
#qsym_check_axioms powerFactors

-- Applying the callback at an offset is a partial application in the
-- source calculus. Keep that bind, and discharge it only inside i < n.
def offset (n : ℕ) (a : Index) (rev : Bool) (i : ℕ) :=
  (a.read n i).bind (throughQ (.assert (.nonzero .size) .done) ⟨.position,.size,rev⟩ n)

theorem offsetFactors (n : ℕ) (a : Index) (rev : Bool)
    (ok : (Ratio.mk a .size rev).valid = true) :
    MarkedFactors n (offset n a rev) (coins (Ratio.real ⟨a,.size,rev⟩ n)) := by
  have source := ratioFactors n (.assert (.nonzero .size) .done) ⟨a,.size,rev⟩
    (Bool.and_eq_true_iff.mpr ⟨rfl, ok⟩)
  refine ⟨fun i hi => ?_, source.unit⟩
  have ha : a.valid = true := by
    simp only [Ratio.valid, Bool.and_eq_true] at ok
    exact ok.1.1.1
  rw [← source.read i hi]
  simp only [offset, Index.eval hi ha, Option.some_bind, throughQ, Checks.apply,
    Test.read, Ratio.read, Index.read]

#qsym_check_axioms offsetFactors
end QSym.Distribution.IndependentProduct.StagedRow
