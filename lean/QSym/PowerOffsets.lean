import QSym.SummationChoose
import QSym.BindingGuard

/-! Powers whose exponent is a sum, or a multiple, in every sort. -/
namespace QSym.Summation

theorem powN_split (r k c : Option ℕ) : Functions.powNN.apply r (Functions.addN.apply k c) = Functions.mulN.apply (Functions.powNN.apply r k) (Functions.powNN.apply r c) := by
  cases r <;> cases k <;> cases c <;> simp [Function2.apply, Functions.powNN, Functions.addN, Functions.mulN, pow_add]
theorem powZ_split (r : Option ℤ) (k c : Option ℕ) : Functions.powZN.apply r (Functions.addN.apply k c) = Functions.mulZ.apply (Functions.powZN.apply r k) (Functions.powZN.apply r c) := by
  cases r <;> cases k <;> cases c <;> simp [Function2.apply, Functions.powZN, Functions.addN, Functions.mulZ, pow_add]
theorem powC_split (r : Option ℂ) (k c : Option ℕ) : Functions.powCN.apply r (Functions.addN.apply k c) = Value.mul (Functions.powCN.apply r k) (Functions.powCN.apply r c) := by
  cases r <;> cases k <;> cases c <;> simp [Function2.apply, Functions.powCN, Functions.addN, Value.mul, pow_add]

theorem powN_scale (r c k : Option ℕ) : Functions.powNN.apply r (Functions.mulN.apply c k) = Functions.powNN.apply (Functions.powNN.apply r c) k := by
  cases r <;> cases k <;> cases c <;> simp [Function2.apply, Functions.powNN, Functions.mulN, pow_mul]
theorem powZ_scale (r : Option ℤ) (c k : Option ℕ) : Functions.powZN.apply r (Functions.mulN.apply c k) = Functions.powZN.apply (Functions.powZN.apply r c) k := by
  cases r <;> cases k <;> cases c <;> simp [Function2.apply, Functions.powZN, Functions.mulN, pow_mul]
theorem powQ_scale (r : Option ℚ) (c k : Option ℕ) : Functions.powQN.apply r (Functions.mulN.apply c k) = Functions.powQN.apply (Functions.powQN.apply r c) k := by
  cases r <;> cases k <;> cases c <;> simp [Function2.apply, Functions.powQN, Functions.mulN, pow_mul]
theorem powR_scale (r : Option ℝ) (c k : Option ℕ) : Functions.powRN.apply r (Functions.mulN.apply c k) = Functions.powRN.apply (Functions.powRN.apply r c) k := by
  cases r <;> cases k <;> cases c <;> simp [Function2.apply, Functions.powRN, Functions.mulN, pow_mul]
theorem powC_scale (r : Option ℂ) (c k : Option ℕ) : Functions.powCN.apply r (Functions.mulN.apply c k) = Functions.powCN.apply (Functions.powCN.apply r c) k := by
  cases r <;> cases k <;> cases c <;> simp [Function2.apply, Functions.powCN, Functions.mulN, pow_mul]

theorem powN_one {a one : Option ℕ} (ha : a = some 1) (h1 : one = some 1) (e : Option ℕ) : Functions.powNN.apply a e = Binding.guardValue (Binding.definedValue e) one := by
  subst ha h1; cases e <;> simp [Function2.apply, Functions.powNN, Binding.guardValue, Binding.definedValue]
theorem powZ_one {a one : Option ℤ} (ha : a = some 1) (h1 : one = some 1) (e : Option ℕ) : Functions.powZN.apply a e = Binding.guardValue (Binding.definedValue e) one := by
  subst ha h1; cases e <;> simp [Function2.apply, Functions.powZN, Binding.guardValue, Binding.definedValue]
theorem powQ_one {a one : Option ℚ} (ha : a = some 1) (h1 : one = some 1) (e : Option ℕ) : Functions.powQN.apply a e = Binding.guardValue (Binding.definedValue e) one := by
  subst ha h1; cases e <;> simp [Function2.apply, Functions.powQN, Binding.guardValue, Binding.definedValue]
theorem powR_one {a one : Option ℝ} (ha : a = some 1) (h1 : one = some 1) (e : Option ℕ) : Functions.powRN.apply a e = Binding.guardValue (Binding.definedValue e) one := by
  subst ha h1; cases e <;> simp [Function2.apply, Functions.powRN, Binding.guardValue, Binding.definedValue]

end QSym.Summation
