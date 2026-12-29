import QSym.Functions
import QSym.AxiomCheck

/-! Arithmetic in strict expressions with closed inputs. The ordinary
function domains are propositions. Their classical decisions can block
kernel reduction even when a domain is all of the input space. Package
the operations so a single equality transports a whole expression to
computable decisions, including the domain check on rational division. -/
noncomputable section
namespace QSym

structure ClosedArithmetic where
  powNN : Option ℕ → Option ℕ → Option ℕ
  addN : Option ℕ → Option ℕ → Option ℕ
  mulN : Option ℕ → Option ℕ → Option ℕ
  toInt : Option ℕ → Option ℤ
  toRat : Option ℤ → Option ℚ
  toReal : Option ℚ → Option ℝ
  realOfNat : Option ℕ → Option ℝ
  bitReal : Option Bool → Option ℝ
  divQ : Option ℚ → Option ℚ → Option ℚ
  addQ : Option ℚ → Option ℚ → Option ℚ
  mulQ : Option ℚ → Option ℚ → Option ℚ
  addZ : Option ℤ → Option ℤ → Option ℤ
  mulZ : Option ℤ → Option ℤ → Option ℤ
  negZ : Option ℤ → Option ℤ
  negQ : Option ℚ → Option ℚ

namespace ClosedArithmetic

def standard : ClosedArithmetic where
  powNN := Functions.powNN.apply
  addN := Functions.addN.apply
  mulN := Functions.mulN.apply
  toInt := Functions.castNZ.apply
  toRat := Functions.castZQ.apply
  toReal := Functions.castQR.apply
  realOfNat := fun x =>
    Functions.castQR.apply (Functions.castZQ.apply (Functions.castNZ.apply x))
  bitReal := fun x => Value.mask x (some ((1 : ℤ) : ℝ))
  divQ := fun x y => Functions.mulQ.apply x (Functions.invQ.apply y)
  addQ := Functions.addQ.apply
  mulQ := Functions.mulQ.apply
  addZ := Functions.addZ.apply
  mulZ := Functions.mulZ.apply
  negZ := Functions.mulZ.apply (some (-1))
  negQ := Functions.mulQ.apply (some (-1))

/-- The first factor of a literal power does not introduce a spurious
multiplication by one. This is also the form produced for repeated factors. -/
private def power (a : ℕ) : ℕ → ℕ
  | 0 => 1
  | 1 => a
  | n+2 => power a (n+1) * a

private theorem power_eq (a n : ℕ) : power a n = a ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    cases n
    · simp [power]
    · rw [power, ih]; exact (pow_succ _ _).symm

/-- Use one rational cast as the normal form of a closed real input. -/
def reduce : ClosedArithmetic where
  powNN := fun x y => x.bind fun a => y.map fun b => power a b
  addN := fun x y => x.bind fun a => y.map fun b => a + b
  mulN := fun x y => x.bind fun a => y.map fun b => a * b
  toInt := fun x => x.map fun a : ℕ => (a : ℤ)
  toRat := fun x => x.map fun a : ℤ => (a : ℚ)
  toReal := fun x => x.map fun a : ℚ => (a : ℝ)
  realOfNat := fun x => x.map fun a : ℕ => ((a : ℚ) : ℝ)
  bitReal := fun x => x.map fun b => if b then ((1 : ℚ) : ℝ) else ((0 : ℚ) : ℝ)
  divQ := fun x y => x.bind fun a => y.bind fun b => if b = 0 then none else some (a / b)
  addQ := fun x y => x.bind fun a => y.map fun b => a + b
  mulQ := fun x y => x.bind fun a => y.map fun b => a * b
  addZ := fun x y => x.bind fun a => y.map fun b => a + b
  mulZ := fun x y => x.bind fun a => y.map fun b => a * b
  negZ := fun x => x.map fun a => -a
  negQ := fun x => x.map fun a => -a

private theorem unary {α β : Type} (f : α → β) :
    Function1.apply ⟨f, fun _ => True⟩ = fun x => x.map f := by
  funext x
  cases x <;> simp [Function1.apply]

private theorem binary {α β γ : Type} (f : α → β → γ) :
    Function2.apply ⟨f, fun _ _ => True⟩ = fun x y => x.bind fun a => y.map (f a) := by
  funext x y
  cases x <;> cases y <;> simp [Function2.apply]

/-- No definedness assumptions are needed, even for a zero divisor. -/
theorem correct : standard = reduce := by
  unfold standard reduce
  congr 1
  · simp only [power_eq]
    exact binary (fun a n : ℕ => a ^ n)
  · exact binary (· + ·)
  · exact binary (· * ·)
  · exact unary (fun x : ℕ => (x : ℤ))
  · exact unary (fun x : ℤ => (x : ℚ))
  · exact unary (fun x : ℚ => (x : ℝ))
  · funext x
    cases x <;> simp [Functions.castNZ, Functions.castZQ, Functions.castQR, Function1.apply]
  · funext x
    rcases x with _ | (_ | _) <;> simp [Value.mask]
  · funext x y
    cases x with
    | none => rfl
    | some a =>
      cases y with
      | none => rfl
      | some b =>
        by_cases h : b = 0 <;>
          simp [Functions.mulQ, Functions.invQ, Function1.apply, Function2.apply, h, div_eq_mul_inv]
  · exact binary (· + ·)
  · exact binary (· * ·)
  · exact binary (· + ·)
  · exact binary (· * ·)
  · funext x
    cases x <;> simp [Functions.mulZ, Function2.apply]
  · funext x
    cases x <;> simp [Functions.mulQ, Function2.apply]

#qsym_check_axioms correct
end ClosedArithmetic
end QSym
