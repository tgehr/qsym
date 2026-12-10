import QSym.SummationElementary

/-!
Products of powers at an index and at the index plus a literal.

In a summand, `a^n·b^(n+c)` is the literal power `b^c` times the power of the
product `(a·b)^n`, a geometric term that the sums read.
-/

namespace QSym.SummationElementary

theorem PowerAt.product_shift {K : Type} [CommSemiring K] (mul : Option K → Option K → Option K) (hm : mul = Value.mul)
    (pow : Option K → Option ℕ → Option K) (hp : pow = Spectral.power) {x y a b : Option K} {n : Option ℕ} (c : ℕ)
    (hx : PowerAt x a n) (hy : PowerAt y b (Functions.addN.apply n (some c))) :
    mul x y = mul (pow b (some c)) (pow (mul a b) n) := by
  change x = _ at hx
  change y = _ at hy
  subst x y mul pow
  cases a <;> cases b <;> cases n <;>
    simp [Value.mul, Spectral.power, Function2.apply, Functions.addN, mul_pow, pow_add]
  ring

theorem PowerAt.shift_product {K : Type} [CommSemiring K] (mul : Option K → Option K → Option K) (hm : mul = Value.mul)
    (pow : Option K → Option ℕ → Option K) (hp : pow = Spectral.power) {x y a b : Option K} {n : Option ℕ} (c : ℕ)
    (hx : PowerAt x a (Functions.addN.apply n (some c))) (hy : PowerAt y b n) :
    mul x y = mul (pow a (some c)) (pow (mul a b) n) := by
  change x = _ at hx
  change y = _ at hy
  subst x y mul pow
  cases a <;> cases b <;> cases n <;>
    simp [Value.mul, Spectral.power, Function2.apply, Functions.addN, mul_pow, pow_add]
  ring

theorem PowerAt.shift_shift_product {K : Type} [CommSemiring K] (mul : Option K → Option K → Option K) (hm : mul = Value.mul)
    (pow : Option K → Option ℕ → Option K) (hp : pow = Spectral.power) {x y a b : Option K} {n : Option ℕ} (c d : ℕ)
    (hx : PowerAt x a (Functions.addN.apply n (some c))) (hy : PowerAt y b (Functions.addN.apply n (some d))) :
    mul x y = mul (mul (pow a (some c)) (pow b (some d))) (pow (mul a b) n) := by
  change x = _ at hx
  change y = _ at hy
  subst x y mul pow
  cases a <;> cases b <;> cases n <;>
    simp [Value.mul, Spectral.power, Function2.apply, Functions.addN, mul_pow, pow_add]
  ring

end QSym.SummationElementary
