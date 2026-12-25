import QSym.RecursionMoving

/-! A recursion on the naturals whose rows take a fraction of linear functions
of the value before, as 1/(1+f(n-1)) is: by the eigenvectors of the matrix of
the fraction. -/
namespace QSym.Recursion.Fraction
open Value

/-- (a·v+b)·(c·v+d)⁻¹. -/
noncomputable def fraction (a b c d v : Option ℝ) : Option ℝ := mul (add (mul a v) b) (inv (add (mul c v) d))
/-- A·L^n+B·M^n. -/
noncomputable def powers (A B L M : Option ℝ) (n : Option ℕ) : Option ℝ :=
  add (mul A (Functions.powRN.apply L n)) (mul B (Functions.powRN.apply M n))

private theorem powers_some (a b l m : ℝ) (n : ℕ) : powers (some a) (some b) (some l) (some m) (some n) = some (a*l^n+b*m^n) := by
  simp [powers, Function2.apply, Functions.powRN, Value.add, Value.mul]

private theorem inv_some {x : ℝ} (h : x ≠ 0) : inv (some x) = some x⁻¹ := by simp [inv, h]

private theorem fraction_some {a b c d v : ℝ} (h : c*v+d ≠ 0) : fraction (some a) (some b) (some c) (some d) (some v) = some ((a*v+b)*(c*v+d)⁻¹) := by
  show mul (some (a*v+b)) (inv (some (c*v+d))) = _
  rw [inv_some h]; rfl

/-- Without the value in the numerator, whose denominator reads it. -/
theorem constant {a b c d v : Option ℝ} (h : a = some 0) : mul b (inv (add (mul c v) d)) = fraction a b c d v := by
  subst h; cases v with
  | none => cases b <;> cases c <;> simp [fraction, Value.mul, Value.add, inv]
  | some v => cases b <;> simp [fraction, Value.mul, Value.add]

private theorem real_add {x y : Option ℝ} {z : ℝ} (h : add x y = some z) : ∃ a b, x = some a ∧ y = some b ∧ a+b = z := by
  cases x <;> cases y <;> simp [Value.add] at h ⊢; exact h

private theorem quotient {u v : ℝ} (h : v ≠ 0) (c d : ℝ) : c*(u*v⁻¹)+d = (c*u+d*v)*v⁻¹ := by
  rw [add_mul, mul_assoc d, mul_inv_cancel₀ h, mul_one, mul_assoc]

/-- The recursion by the powers of the eigenvalues L and M, with the parts of the
start (x, 1) in their directions, where the denominators are not zero. -/
theorem solution {F : (ℕ → Option ℝ) → Option (ℕ → Option ℝ)} {G : (ℕ → Option ℝ) → ℕ → Option ℝ} (hF : ∀ g, F g = some (G g))
    {A B C D X I L M P P' Q Q' : Option ℝ} {a b c d x : ℝ} (hA : A = some a) (hB : B = some b) (hC : C = some c) (hD : D = some d)
    (hX : X = some x) (hI : I = some 1)
    (start : ∀ g, G g 0 = X) (next : ∀ g n, (Functions.addN.apply (some n) (some 1)).bind (G g) = fraction A B C D (g n))
    (s : add P P' = X) (t : add Q Q' = I)
    (e₁ : add (mul A P) (mul B Q) = mul L P) (e₂ : add (mul C P) (mul D Q) = mul L Q)
    (e₃ : add (mul A P') (mul B Q') = mul M P') (e₄ : add (mul C P') (mul D Q') = mul M Q')
    (h : ∀ n, nonzero (powers Q Q' L M (some n)) = some true) :
    fixedValue (some F) = some (fun n => mul (powers P P' L M (some n)) (inv (powers Q Q' L M (some n)))) := by
  subst hA hB hC hD hX hI
  have next : ∀ g n, G g (n+1) = fraction (some a) (some b) (some c) (some d) (g n) := fun g n => by
    rw [← next]; simp [Function2.apply, Functions.addN]
  obtain ⟨p, p', rfl, rfl, s'⟩ := real_add s
  obtain ⟨q, q', rfl, rfl, t'⟩ := real_add t
  obtain ⟨l, rfl⟩ : ∃ l, L = some l := by cases L with | none => exact absurd e₁ (by simp [Value.add, Value.mul]) | some l => exact ⟨l, rfl⟩
  obtain ⟨m, rfl⟩ : ∃ m, M = some m := by cases M with | none => exact absurd e₃ (by simp [Value.add, Value.mul]) | some m => exact ⟨m, rfl⟩
  have e₁ : a*p+b*q = l*p := by simpa [Value.add, Value.mul] using e₁
  have e₂ : c*p+d*q = l*q := by simpa [Value.add, Value.mul] using e₂
  have e₃ : a*p'+b*q' = m*p' := by simpa [Value.add, Value.mul] using e₃
  have e₄ : c*p'+d*q' = m*q' := by simpa [Value.add, Value.mul] using e₄
  have there : ∀ n : ℕ, q*l^n+q'*m^n ≠ 0 := fun n => by simpa [powers_some, Value.nonzero] using h n
  have value : ∀ n : ℕ, mul (powers (some p) (some p') (some l) (some m) (some n)) (inv (powers (some q) (some q') (some l) (some m) (some n))) =
      some ((p*l^n+p'*m^n)*(q*l^n+q'*m^n)⁻¹) := fun n => by rw [powers_some, powers_some, inv_some (there n)]; rfl
  refine fixed_measured id F G hF ?_ _ ?_
  · intro n g g' h
    cases n with
    | zero => rw [start, start]
    | succ n => rw [next, next, h n (Nat.lt_succ_self n)]
  · intro n
    cases n with
    | zero => rw [value, start, pow_zero, pow_zero, mul_one, mul_one, mul_one, mul_one, s', t', inv_one, mul_one]
    | succ n =>
      have up : a*(p*l^n+p'*m^n)+b*(q*l^n+q'*m^n) = p*l^(n+1)+p'*m^(n+1) := by rw [pow_succ, pow_succ]; linear_combination l^n*e₁+m^n*e₃
      have down : c*(p*l^n+p'*m^n)+d*(q*l^n+q'*m^n) = q*l^(n+1)+q'*m^(n+1) := by rw [pow_succ, pow_succ]; linear_combination l^n*e₂+m^n*e₄
      have low : c*((p*l^n+p'*m^n)*(q*l^n+q'*m^n)⁻¹)+d = (q*l^(n+1)+q'*m^(n+1))*(q*l^n+q'*m^n)⁻¹ := by
        rw [← down]; exact quotient (there n) _ _
      have high : a*((p*l^n+p'*m^n)*(q*l^n+q'*m^n)⁻¹)+b = (p*l^(n+1)+p'*m^(n+1))*(q*l^n+q'*m^n)⁻¹ := by
        rw [← up]; exact quotient (there n) _ _
      have some_ : c*((p*l^n+p'*m^n)*(q*l^n+q'*m^n)⁻¹)+d ≠ 0 := by rw [low]; exact mul_ne_zero (there (n+1)) (inv_ne_zero (there n))
      rw [value, next, value, fraction_some some_, low, high, mul_inv, inv_inv]
      refine congrArg some ?_
      rw [mul_mul_mul_comm, inv_mul_cancel₀ (there n), mul_one]

/-- With a matrix without negative entries, a start that is not negative and a
positive last entry the denominators are positive. -/
theorem positive {A B C D X I O L M P P' Q Q' : Option ℝ} {a b c d x : ℝ} (hA : A = some a) (hB : B = some b) (hC : C = some c) (hD : D = some d)
    (hX : X = some x) (hI : I = some 1) (hO : O = some 0)
    (s : add P P' = X) (t : add Q Q' = I)
    (e₁ : add (mul A P) (mul B Q) = mul L P) (e₂ : add (mul C P) (mul D Q) = mul L Q)
    (e₃ : add (mul A P') (mul B Q') = mul M P') (e₄ : add (mul C P') (mul D Q') = mul M Q')
    (ha : le O A = some true) (hb : le O B = some true) (hc : le O C = some true)
    (hd : lt O D = some true) (hx : le O X = some true) (n : ℕ) :
    nonzero (powers Q Q' L M (some n)) = some true := by
  subst hA hB hC hD hX hI hO
  obtain ⟨p, p', rfl, rfl, s'⟩ := real_add s
  obtain ⟨q, q', rfl, rfl, t'⟩ := real_add t
  obtain ⟨l, rfl⟩ : ∃ l, L = some l := by cases L with | none => exact absurd e₁ (by simp [Value.add, Value.mul]) | some l => exact ⟨l, rfl⟩
  obtain ⟨m, rfl⟩ : ∃ m, M = some m := by cases M with | none => exact absurd e₃ (by simp [Value.add, Value.mul]) | some m => exact ⟨m, rfl⟩
  have e₁ : a*p+b*q = l*p := by simpa [Value.add, Value.mul] using e₁
  have e₂ : c*p+d*q = l*q := by simpa [Value.add, Value.mul] using e₂
  have e₃ : a*p'+b*q' = m*p' := by simpa [Value.add, Value.mul] using e₃
  have e₄ : c*p'+d*q' = m*q' := by simpa [Value.add, Value.mul] using e₄
  have ha : 0 ≤ a := by simpa [Value.le] using ha
  have hb : 0 ≤ b := by simpa [Value.le] using hb
  have hc : 0 ≤ c := by simpa [Value.le] using hc
  have hd : 0 < d := by simpa [Value.lt] using hd
  have hx : 0 ≤ x := by simpa [Value.le] using hx
  have signs : ∀ n : ℕ, 0 ≤ p*l^n+p'*m^n ∧ 0 < q*l^n+q'*m^n := by
    intro n
    induction n with
    | zero => rw [pow_zero, pow_zero, mul_one, mul_one, mul_one, mul_one, s', t']; exact ⟨hx, one_pos⟩
    | succ n ih =>
      obtain ⟨u, v⟩ := ih
      have up : p*l^(n+1)+p'*m^(n+1) = a*(p*l^n+p'*m^n)+b*(q*l^n+q'*m^n) := by rw [pow_succ, pow_succ]; linear_combination -(l^n*e₁+m^n*e₃)
      have down : q*l^(n+1)+q'*m^(n+1) = c*(p*l^n+p'*m^n)+d*(q*l^n+q'*m^n) := by rw [pow_succ, pow_succ]; linear_combination -(l^n*e₂+m^n*e₄)
      rw [up, down]
      exact ⟨add_nonneg (mul_nonneg ha u) (mul_nonneg hb v.le), add_pos_of_nonneg_of_pos (mul_nonneg hc u) (mul_pos hd v)⟩
  rw [powers_some]
  simp [Value.nonzero, (signs n).2.ne']

/-- A·R^n+B. -/
noncomputable def scaled (A B R : Option ℝ) (n : Option ℕ) : Option ℝ := add (mul A (Functions.powRN.apply R n)) B

private theorem powers_scaled {A B L M R : Option ℝ} {m r : ℝ} (hM : M = some m) (hR : R = some r) (h : mul R M = L) (n : ℕ) :
    powers A B L M (some n) = mul (some (m^n)) (scaled A B R (some n)) := by
  subst hM hR h
  cases A <;> cases B <;> simp [powers, scaled, Function2.apply, Functions.powRN, Value.add, Value.mul]
  ring

private theorem nonzero_some {x : Option ℝ} (h : nonzero x = some true) : ∃ a, x = some a ∧ a ≠ 0 := by
  cases x with
  | none => exact absurd h (by simp [Value.nonzero])
  | some a => exact ⟨a, rfl, by simpa [Value.nonzero] using h⟩

/-- The denominators with the quotient R of L and M. -/
theorem ratio_nonzero {A B L M R : Option ℝ} {r : ℝ} (hR : R = some r) (h : mul R M = L) (hM : nonzero M = some true) (n : ℕ)
    (hs : nonzero (scaled A B R (some n)) = some true) : nonzero (powers A B L M (some n)) = some true := by
  obtain ⟨m, hM, hm⟩ := nonzero_some hM
  obtain ⟨s, hs, hs'⟩ := nonzero_some hs
  rw [powers_scaled hM hR h, hs]
  simp [Value.mul, Value.nonzero, hs', pow_ne_zero n hm]

/-- The fraction with the quotient R of L and M. -/
theorem ratio {A B A' B' L M R : Option ℝ} {r : ℝ} (hR : R = some r) (h : mul R M = L) (hM : nonzero M = some true) (n : ℕ) :
    mul (powers A B L M (some n)) (inv (powers A' B' L M (some n))) = mul (scaled A B R (some n)) (inv (scaled A' B' R (some n))) := by
  obtain ⟨m, hM, hm⟩ := nonzero_some hM
  have hm := pow_ne_zero n hm
  rw [powers_scaled hM hR h, powers_scaled hM hR h]
  generalize scaled A B R (some n) = x
  generalize scaled A' B' R (some n) = y
  rcases x with _ | x
  · cases y <;> simp [Value.mul]
  rcases y with _ | y
  · simp [Value.mul, Value.inv]
  by_cases hy : y = 0
  · simp [Value.mul, Value.inv, hy]
  · show mul (some (m^n*x)) (inv (some (m^n*y))) = mul (some x) (inv (some y))
    rw [inv_some (mul_ne_zero hm hy), inv_some hy]
    exact congrArg some (by rw [mul_inv, mul_mul_mul_comm, mul_inv_cancel₀ hm, one_mul])

end QSym.Recursion.Fraction
