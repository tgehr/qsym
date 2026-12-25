import QSym.Binding
import QSym.Recursion

/-! Recursions on the naturals whose rows from some argument on are a product of
powers of the values one or two arguments before and of a constant: the powers of
the first values and of the constant whose exponents satisfy linear recursions. -/
namespace QSym.Recursion.Monomial

private theorem more (a b : ℕ) : Functions.addN.apply (some a) (some b) = some (a+b) := by simp [Function2.apply, Functions.addN]
private theorem times (a b : ℕ) : Functions.mulN.apply (some a) (some b) = some (a*b) := by simp [Function2.apply, Functions.mulN]

/-- The values of a recursion on naturals whose rows are linear in the one before. -/
theorem first {E : ℕ → Option ℕ} {R : (ℕ → Option ℕ) → ℕ → Option ℕ} (unfold : some E = some (R E)) {e a w : ℕ} {M A W : Option ℕ} (hM : M = some 1) (hA : A = some a) (hW : W = some w)
    (at0 : ∀ h, R h 0 = some e)
    (step : ∀ h n, (Functions.addN.apply (some n) M).bind (R h) = Functions.addN.apply (Functions.mulN.apply A (h n)) W) :
    ∃ u : ℕ → ℕ, (∀ n, E n = some (u n)) ∧ u 0 = e ∧ ∀ n, u (n+1) = a * u n + w := by
  subst hM hA hW
  let u : ℕ → ℕ := fun n => Nat.rec e (fun _ v => a * v + w) n
  refine ⟨u, ?_, rfl, fun _ => rfl⟩
  intro n
  induction n with
  | zero => exact (congrFun (Option.some.inj unfold) 0).trans (at0 E)
  | succ n ih =>
    have := step E n
    rw [more, ih, times, more] at this
    exact (congrFun (Option.some.inj unfold) (n+1)).trans this

/-- And of one whose rows are linear in the two before. -/
theorem second {E : ℕ → Option ℕ} {R : (ℕ → Option ℕ) → ℕ → Option ℕ} (unfold : some E = some (R E)) {e f a b w : ℕ} {M O A B W : Option ℕ} (hM : M = some 2) (hO : O = some 1)
    (hA : A = some a) (hB : B = some b) (hW : W = some w) (at0 : ∀ h, R h 0 = some e) (at1 : ∀ h, R h 1 = some f)
    (step : ∀ h n, (Functions.addN.apply (some n) M).bind (R h) =
      Functions.addN.apply (Functions.addN.apply (Functions.mulN.apply A (h n)) (Functions.mulN.apply B ((Functions.addN.apply (some n) O).bind h))) W) :
    ∃ u : ℕ → ℕ, (∀ n, E n = some (u n)) ∧ u 0 = e ∧ u 1 = f ∧ ∀ n, u (n+2) = a * u n + b * u (n+1) + w := by
  subst hM hO hA hB hW
  let p : ℕ → ℕ × ℕ := fun n => Nat.rec (e, f) (fun _ v => (v.2, a * v.1 + b * v.2 + w)) n
  refine ⟨fun n => (p n).1, ?_, rfl, rfl, fun _ => rfl⟩
  have key : ∀ n, E n = some (p n).1 ∧ E (n+1) = some (p n).2 := by
    intro n
    induction n with
    | zero => exact ⟨(congrFun (Option.some.inj unfold) 0).trans (at0 E), (congrFun (Option.some.inj unfold) 1).trans (at1 E)⟩
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      have := step E n
      rw [more, more, ih.1] at this
      change R E (n+2) = Functions.addN.apply (Functions.addN.apply (Functions.mulN.apply (some a) (some (p n).1)) (Functions.mulN.apply (some b) (E (n+1)))) (some w) at this
      rw [ih.2, times, times, more, more] at this
      exact (congrFun (Option.some.inj unfold) (n+2)).trans this
  exact fun n => (key n).1

variable {α : Type} [CommMonoid α]

/-- The product and the powers of present values. -/
structure Powers (mul : Option α → Option α → Option α) (pow : Option α → Option ℕ → Option α) : Prop where
  mul : ∀ x y, mul (some x) (some y) = some (x*y)
  pow : ∀ x n, pow (some x) (some n) = some (x^n)

theorem powers_first {mul : Option α → Option α → Option α} {pow : Option α → Option ℕ → Option α} (ops : Powers mul pow) {H : ℕ → Option α} {R : (ℕ → Option α) → ℕ → Option α}
    (unfold : some H = some (R H)) {x c : Option α} (hx : x ≠ none) (hc : c ≠ none) {a : ℕ} {M : Option ℕ} (hM : M = some 1) (at0 : ∀ h, R h 0 = x)
    {P : Option α → Option α} (hP : ∀ x, P (some x) = some (x^a)) (step : ∀ h n, (Functions.addN.apply (some n) M).bind (R h) = mul c (P (h n)))
    {E W : ℕ → Option ℕ} (hE : ∃ u : ℕ → ℕ, (∀ n, E n = some (u n)) ∧ u 0 = 1 ∧ ∀ n, u (n+1) = a * u n + 0)
    (hW : ∃ u : ℕ → ℕ, (∀ n, W n = some (u n)) ∧ u 0 = 0 ∧ ∀ n, u (n+1) = a * u n + 1) (n : ℕ) :
    H n = mul (pow c (W n)) (pow x (E n)) := by
  obtain ⟨e, he, e0, e1⟩ := hE; obtain ⟨w, hw, w0, w1⟩ := hW
  obtain ⟨x, rfl⟩ := Option.ne_none_iff_exists'.mp hx; obtain ⟨c, rfl⟩ := Option.ne_none_iff_exists'.mp hc
  subst hM
  rw [he, hw, ops.pow, ops.pow, ops.mul]
  induction n with
  | zero => rw [w0, e0, pow_zero, pow_one, one_mul]; exact (congrFun (Option.some.inj unfold) 0).trans (at0 H)
  | succ n ih =>
    have := step H n
    rw [more, ih, hP, ops.mul] at this
    refine ((congrFun (Option.some.inj unfold) (n+1)).trans this).trans (congrArg some ?_)
    rw [e1, w1, mul_pow, ← pow_mul, ← pow_mul, add_zero, pow_succ, mul_comm a, mul_comm a]
    rw [← mul_assoc, mul_comm c]

theorem powers_second {mul : Option α → Option α → Option α} {pow : Option α → Option ℕ → Option α} (ops : Powers mul pow) {H : ℕ → Option α} {R : (ℕ → Option α) → ℕ → Option α}
    (unfold : some H = some (R H)) {x y c : Option α} (hx : x ≠ none) (hy : y ≠ none) (hc : c ≠ none) {a b : ℕ} {M O : Option ℕ} (hM : M = some 2) (hO : O = some 1)
    (at0 : ∀ h, R h 0 = x) (at1 : ∀ h, R h 1 = y)
    {P Q : Option α → Option α} (hP : ∀ x, P (some x) = some (x^a)) (hQ : ∀ x, Q (some x) = some (x^b))
    (step : ∀ h n, (Functions.addN.apply (some n) M).bind (R h) = mul c (mul (P (h n)) (Q ((Functions.addN.apply (some n) O).bind h))))
    {E F W : ℕ → Option ℕ} (hE : ∃ u : ℕ → ℕ, (∀ n, E n = some (u n)) ∧ u 0 = 1 ∧ u 1 = 0 ∧ ∀ n, u (n+2) = a * u n + b * u (n+1) + 0)
    (hF : ∃ u : ℕ → ℕ, (∀ n, F n = some (u n)) ∧ u 0 = 0 ∧ u 1 = 1 ∧ ∀ n, u (n+2) = a * u n + b * u (n+1) + 0)
    (hW : ∃ u : ℕ → ℕ, (∀ n, W n = some (u n)) ∧ u 0 = 0 ∧ u 1 = 0 ∧ ∀ n, u (n+2) = a * u n + b * u (n+1) + 1) (n : ℕ) :
    H n = mul (pow c (W n)) (mul (pow x (E n)) (pow y (F n))) := by
  obtain ⟨e, he, e0, e1, e2⟩ := hE; obtain ⟨f, hf, f0, f1, f2⟩ := hF; obtain ⟨w, hw, w0, w1, w2⟩ := hW
  obtain ⟨x, rfl⟩ := Option.ne_none_iff_exists'.mp hx; obtain ⟨y, rfl⟩ := Option.ne_none_iff_exists'.mp hy; obtain ⟨c, rfl⟩ := Option.ne_none_iff_exists'.mp hc
  subst hM hO
  have key : ∀ n, H n = some (c ^ w n * (x ^ e n * y ^ f n)) ∧ H (n+1) = some (c ^ w (n+1) * (x ^ e (n+1) * y ^ f (n+1))) := by
    intro n
    induction n with
    | zero =>
      constructor
      · rw [w0, e0, f0, pow_zero, pow_zero, pow_one, mul_one, one_mul]; exact (congrFun (Option.some.inj unfold) 0).trans (at0 H)
      · rw [w1, e1, f1, pow_zero, pow_zero, pow_one, one_mul, one_mul]; exact (congrFun (Option.some.inj unfold) 1).trans (at1 H)
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      have := step H n
      rw [more, more, ih.1] at this
      change R H (n+2) = mul (some c) (mul (P (some _)) (Q (H (n+1)))) at this
      rw [ih.2, hP, hQ, ops.mul, ops.mul] at this
      refine ((congrFun (Option.some.inj unfold) (n+2)).trans this).trans (congrArg some ?_)
      rw [e2, f2, w2, add_zero, add_zero]
      simp only [mul_pow, ← pow_mul, pow_add, pow_one, mul_comm a, mul_comm b]
      ac_rfl
  rw [he, hf, hw, ops.pow, ops.pow, ops.pow, ops.mul, ops.mul]; exact (key n).1

theorem real : Powers Value.mul (Functions.powRN.apply) := ⟨fun _ _ => rfl, fun _ _ => by simp [Function2.apply, Functions.powRN]⟩
theorem complex : Powers Value.mul (Functions.powCN.apply) := ⟨fun _ _ => rfl, fun _ _ => by simp [Function2.apply, Functions.powCN]⟩
theorem rational : Powers Functions.mulQ.apply Functions.powQN.apply := ⟨fun _ _ => by simp [Function2.apply, Functions.mulQ], fun _ _ => by simp [Function2.apply, Functions.powQN]⟩
theorem integer : Powers Functions.mulZ.apply Functions.powZN.apply := ⟨fun _ _ => by simp [Function2.apply, Functions.mulZ], fun _ _ => by simp [Function2.apply, Functions.powZN]⟩
theorem natural : Powers Functions.mulN.apply Functions.powNN.apply := ⟨fun _ _ => times _ _, fun _ _ => by simp [Function2.apply, Functions.powNN]⟩

end QSym.Recursion.Monomial
