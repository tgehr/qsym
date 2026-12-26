import QSym.Summation
import QSym.SummationChoose
import QSym.RecursionShifts

/-! Finite sums of the terms c(k)·h(k) for a polynomial c and a product h of
powers, factorials, binomial coefficients and the inverses of these and of
polynomials, whose value at k+1 is a(k)/b(k) times the one at k: with a polynomial x
where a(k)·x(k+1)-b(k-1)·x(k)=c(k), the terms are the differences of b(k-1)·x(k)·h(k),
after Gosper. -/

namespace QSym.Summation.Hypergeometric
open Binding (chooseValue)

variable {α : Type}

private theorem succ_some (k : ℕ) : Functions.addN.apply (some k) (some 1) = some (k+1) := by
  simp [Function2.apply, Functions.addN]

private theorem is_there {β : Type} {v : Option β} (h : Binding.definedValue v = some true) : ∃ x, v = some x :=
  Option.isSome_iff_exists.mp (Option.some.inj h)

/-- The number -1 as the literal of the reals has it. -/
theorem minus_one : (((-1 : ℚ)) : ℝ) = -1 := by norm_num

/-- A function h with b(k)·h(k+1)=a(k)·h(k). -/
structure Ratio [CommRing α] (mul : Option α → Option α → Option α) (h a b : Option ℕ → Option α) : Prop where
  there : ∀ k : ℕ, ∃ x, h (some k) = some x
  top : ∀ k : ℕ, ∃ x, a (some k) = some x
  bottom : ∀ k : ℕ, ∃ x, b (some k) = some x
  next : ∀ k : ℕ, mul (b (some k)) (h (Functions.addN.apply (some k) (some 1))) = mul (a (some k)) (h (some k))

section Ring
variable [CommRing α] {add mul : Option α → Option α → Option α} {h a b h' a' b' : Option ℕ → Option α}

theorem Ratio.product (hm : mul = Value.mul) (r : Ratio mul h a b) (r' : Ratio mul h' a' b') :
    Ratio mul (fun k => mul (h k) (h' k)) (fun k => mul (a k) (a' k)) (fun k => mul (b k) (b' k)) := by
  subst hm
  have key : ∀ k, ∃ x y z w x' y' z' w', h (some k) = some x ∧ h (some (k+1)) = some y ∧ a (some k) = some z ∧ b (some k) = some w ∧
      h' (some k) = some x' ∧ h' (some (k+1)) = some y' ∧ a' (some k) = some z' ∧ b' (some k) = some w' ∧ w * y = z * x ∧ w' * y' = z' * x' := by
    intro k
    obtain ⟨x, hx⟩ := r.there k
    obtain ⟨y, hy⟩ := r.there (k+1)
    obtain ⟨z, hz⟩ := r.top k
    obtain ⟨w, hw⟩ := r.bottom k
    obtain ⟨x', hx'⟩ := r'.there k
    obtain ⟨y', hy'⟩ := r'.there (k+1)
    obtain ⟨z', hz'⟩ := r'.top k
    obtain ⟨w', hw'⟩ := r'.bottom k
    have e := r.next k
    have e' := r'.next k
    rw [succ_some, hx, hy, hz, hw] at e
    rw [succ_some, hx', hy', hz', hw'] at e'
    exact ⟨x, y, z, w, x', y', z', w', hx, hy, hz, hw, hx', hy', hz', hw', Option.some.inj e, Option.some.inj e'⟩
  refine ⟨fun k => ?_, fun k => ?_, fun k => ?_, fun k => ?_⟩ <;>
    obtain ⟨x, y, z, w, x', y', z', w', hx, hy, hz, hw, hx', hy', hz', hw', e, e'⟩ := key k
  · exact ⟨x*x', by simp only [hx, hx']; rfl⟩
  · exact ⟨z*z', by simp only [hz, hz']; rfl⟩
  · exact ⟨w*w', by simp only [hw, hw']; rfl⟩
  · simp only [succ_some, hx, hy, hz, hw, hx', hy', hz', hw']
    show some (w*w'*(y*y')) = some (z*z'*(x*x'))
    refine congrArg some ?_
    calc w*w'*(y*y') = (w*y)*(w'*y') := by ring
      _ = (z*x)*(z'*x') := by rw [e, e']
      _ = z*z'*(x*x') := by ring

/-- A function of its own values at k and k+1. -/
theorem Ratio.self (hm : mul = Value.mul) (hh : ∀ k : ℕ, Binding.definedValue (h (some k)) = some true) :
    Ratio mul h (fun k => h (Functions.addN.apply k (some 1))) h := by
  subst hm
  refine ⟨fun k => is_there (hh k), fun k => ?_, fun k => is_there (hh k), fun k => ?_⟩
  · simp only [succ_some]; exact is_there (hh (k+1))
  · obtain ⟨x, hx⟩ := is_there (hh k)
    obtain ⟨y, hy⟩ := is_there (hh (k+1))
    simp only [succ_some, hx, hy]
    exact congrArg some (mul_comm _ _)

/-- A power of a number that does not read k. -/
theorem Ratio.power (hm : mul = Value.mul) {pow : Option α → Option ℕ → Option α} (hp : ∀ r n, pow (some r) (some n) = some (r^n))
    {R one : Option α} (h1 : one = some 1) (hR : Binding.definedValue R = some true) : Ratio mul (fun k => pow R k) (fun _ => R) (fun _ => one) := by
  subst hm h1
  obtain ⟨r, rfl⟩ := is_there hR
  refine ⟨fun k => ⟨_, hp r k⟩, fun _ => ⟨_, rfl⟩, fun _ => ⟨_, rfl⟩, fun k => ?_⟩
  simp only [succ_some, hp]
  exact congrArg some (by ring)

/-- Without a factor that both sides have. -/
theorem Ratio.cancel [IsDomain α] (hm : mul = Value.mul) {g : Option ℕ → Option α} (r : Ratio mul h a b) (hg : ∀ k : ℕ, ∃ x, g (some k) = some x ∧ x ≠ 0)
    (ta : ∀ k : ℕ, Binding.definedValue (a' (some k)) = some true) (tb : ∀ k : ℕ, Binding.definedValue (b' (some k)) = some true)
    (ea : ∀ k : ℕ, a (some k) = mul (g (some k)) (a' (some k))) (eb : ∀ k : ℕ, b (some k) = mul (g (some k)) (b' (some k))) : Ratio mul h a' b' := by
  subst hm
  refine ⟨r.there, fun k => is_there (ta k), fun k => is_there (tb k), fun k => ?_⟩
  obtain ⟨x, hx⟩ := r.there k
  obtain ⟨y, hy⟩ := r.there (k+1)
  obtain ⟨z, hz⟩ := is_there (ta k)
  obtain ⟨w, hw⟩ := is_there (tb k)
  obtain ⟨v, hv, h0⟩ := hg k
  have e := r.next k
  rw [ea, eb, succ_some, hx, hy, hz, hw, hv] at e
  have e : v*w*y = v*z*x := Option.some.inj e
  rw [succ_some, hx, hy, hz, hw]
  exact congrArg some (mul_left_cancel₀ h0 (by rw [← mul_assoc, ← mul_assoc]; exact e))

/-- The sum of the terms c(k)·h(k) times a number D that is not zero, where a
polynomial x has a(k)·x(k+1)-b(k-1)·x(k)=D·c(k). -/
theorem scaled_range [TopologicalSpace α] [T2Space α] (ha : add = Value.add) (hm : mul = Value.mul) {minus : Option α} (h1 : minus = some (-1)) (r : Ratio mul h a b)
    {f c q x : Option ℕ → Option α} {d : α}
    (hf : ∀ k : ℕ, f (some k) = mul (c (some k)) (h (some k)))
    (hq : ∀ k : ℕ, q (Functions.addN.apply (some k) (some 1)) = mul (b (some k)) (x (Functions.addN.apply (some k) (some 1))))
    (hc : ∀ k : ℕ, mul (a (some k)) (x (Functions.addN.apply (some k) (some 1))) = add (mul (some d) (c (some k))) (q (some k)))
    (tc : ∀ k : ℕ, Binding.definedValue (c (some k)) = some true) (tq : ∀ k : ℕ, Binding.definedValue (q (some k)) = some true)
    (tx : ∀ k : ℕ, Binding.definedValue (x (some k)) = some true) (n : ℕ) :
    ∃ s, rangeValue (some (fun k => f (some k))) (some n) = some s ∧
      some (d * s) = add (mul (q (some n)) (h (some n))) (mul minus (mul (q (some 0)) (h (some 0)))) := by
  subst ha hm h1
  obtain ⟨q0, hq0⟩ := is_there (tq 0)
  obtain ⟨h0, hh0⟩ := r.there 0
  induction n with
  | zero =>
    refine ⟨0, range_zero _ rfl, ?_⟩
    rw [hq0, hh0]; exact congrArg some (by ring)
  | succ k ih =>
    obtain ⟨s, hs, e0⟩ := ih
    obtain ⟨u, hu⟩ := r.there k
    obtain ⟨v, hv⟩ := r.there (k+1)
    obtain ⟨z, hz⟩ := r.top k
    obtain ⟨w, hw⟩ := r.bottom k
    obtain ⟨c', hc'⟩ := is_there (tc k)
    obtain ⟨p, hp⟩ := is_there (tq k)
    obtain ⟨y, hy⟩ := is_there (tx (k+1))
    have e := r.next k
    have e1 := hq k
    have e2 := hc k
    rw [succ_some, hu, hv, hz, hw] at e
    rw [succ_some, hw, hy] at e1
    rw [succ_some, hz, hy, hc', hp] at e2
    have e : w*v = z*u := Option.some.inj e
    have e2 : z*y = d*c'+p := Option.some.inj e2
    rw [hp, hu, hq0, hh0] at e0
    have e0 : d*s = p*u + -1*(q0*h0) := Option.some.inj e0
    refine ⟨s + c'*u, ?_, ?_⟩
    · rw [range_step _ k Value.add (fun a b => by cases a <;> cases b <;> rfl), hs, hf, hc', hu]; rfl
    · rw [e1, hv, hq0, hh0]
      refine congrArg some ?_
      calc d*(s+c'*u) = d*s + d*c'*u := by ring
        _ = (d*c'+p)*u + -1*(q0*h0) := by rw [e0]; ring
        _ = z*y*u + -1*(q0*h0) := by rw [e2]
        _ = y*(z*u) + -1*(q0*h0) := by ring
        _ = w*y*v + -1*(q0*h0) := by rw [← e]; ring
end Ring

section Field
variable [Field α] {mul : Option α → Option α → Option α} {h a b : Option ℕ → Option α}

/-- The inverse of a function that is nowhere zero. -/
theorem Ratio.inverse (hm : mul = Value.mul) {inv : Option α → Option α} (hi : inv = Value.inv) (r : Ratio mul h a b)
    (hh : ∀ k : ℕ, Binding.definedValue (inv (h (some k))) = some true) : Ratio mul (fun k => inv (h k)) b a := by
  subst hm hi
  have key : ∀ k : ℕ, ∃ x, h (some k) = some x ∧ x ≠ 0 := by
    intro k
    obtain ⟨x, hx⟩ := r.there k
    refine ⟨x, hx, fun h0 => ?_⟩
    have := hh k
    rw [hx, h0] at this
    simp [Value.inv, Binding.definedValue] at this
  have value : ∀ {x : α}, x ≠ 0 → Value.inv (some x) = some x⁻¹ := by intro x h0; simp [Value.inv, h0]
  refine ⟨fun k => ?_, r.bottom, r.top, fun k => ?_⟩
  · obtain ⟨x, hx, h0⟩ := key k; exact ⟨x⁻¹, by simp only [hx, value h0]⟩
  · obtain ⟨x, hx, h0⟩ := key k
    obtain ⟨y, hy, h1⟩ := key (k+1)
    obtain ⟨z, hz⟩ := r.top k
    obtain ⟨w, hw⟩ := r.bottom k
    have e := r.next k
    rw [succ_some, hx, hy, hz, hw] at e
    have e : w*y = z*x := Option.some.inj e
    simp only [succ_some, hx, hy, hz, hw, value h0, value h1]
    refine congrArg some ?_
    field_simp
    linear_combination -e

/-- A number that has an inverse is not zero. -/
theorem nonzero_there {inv : Option α → Option α} (hi : inv = Value.inv) {g : Option ℕ → Option α} (hg : ∀ k : ℕ, Binding.definedValue (inv (g (some k))) = some true) (k : ℕ) :
    ∃ x, g (some k) = some x ∧ x ≠ 0 := by
  subst hi
  have := hg k
  cases h : g (some k) with
  | none => rw [h] at this; simp [Value.inv, Binding.definedValue] at this
  | some x => exact ⟨x, rfl, fun h0 => by rw [h, h0] at this; simp [Value.inv, Binding.definedValue] at this⟩
/-- The sum of the terms c(k)·h(k). -/
theorem sum_range [TopologicalSpace α] [T2Space α] {add : Option α → Option α → Option α} (ha : add = Value.add) (hm : mul = Value.mul) {inv : Option α → Option α} (hi : inv = Value.inv)
    {minus D : Option α} (h1 : minus = some (-1)) (hD : Binding.definedValue (inv D) = some true) (r : Ratio mul h a b) {f c q x : Option ℕ → Option α}
    (hf : ∀ k : ℕ, f (some k) = mul (c (some k)) (h (some k)))
    (hq : ∀ k : ℕ, q (Functions.addN.apply (some k) (some 1)) = mul (b (some k)) (x (Functions.addN.apply (some k) (some 1))))
    (hc : ∀ k : ℕ, mul (a (some k)) (x (Functions.addN.apply (some k) (some 1))) = add (mul D (c (some k))) (q (some k)))
    (tc : ∀ k : ℕ, Binding.definedValue (c (some k)) = some true) (tq : ∀ k : ℕ, Binding.definedValue (q (some k)) = some true)
    (tx : ∀ k : ℕ, Binding.definedValue (x (some k)) = some true) (n : Option ℕ) :
    rangeValue (some (fun k => f (some k))) n = n.bind (fun n => mul (inv D) (add (mul (q (some n)) (h (some n))) (mul minus (mul (q (some 0)) (h (some 0)))))) := by
  obtain ⟨d, hd, d0⟩ := nonzero_there (inv := inv) hi (g := fun _ => D) (fun _ => hD) 0
  subst hd
  cases n with
  | none => rfl
  | some n =>
    obtain ⟨s, hs, e⟩ := scaled_range ha hm h1 r hf hq hc tc tq tx n
    rw [hs]
    show _ = mul (inv (some d)) _
    rw [← e]
    subst hm hi
    have : Value.inv (some d) = some d⁻¹ := by simp [Value.inv, d0]
    rw [this]
    exact congrArg some (by rw [inv_mul_cancel_left₀ d0])

/-- A binomial coefficient is not zero where its lower argument is at most the other one. -/
theorem choose_nonzero (n k : Option ℕ) : Functions.nonzeroN.apply (chooseValue n k) = Functions.leN.apply k n := by
  cases n with
  | none => cases k <;> simp [chooseValue, Function1.apply, Function2.apply]
  | some n => cases k with
    | none => simp [chooseValue, Function1.apply, Function2.apply]
    | some k =>
      show Functions.nonzeroN.apply (some (n.choose k)) = Functions.leN.apply (some k) (some n)
      simp only [Function1.apply, Function2.apply, Functions.nonzeroN, Functions.leN]
      by_cases h : k ≤ n
      · simp [h, (Nat.choose_pos h).ne']
      · simp [h, Nat.choose_eq_zero_of_lt (Nat.lt_of_not_le h)]
end Field

/-- The gamma function where its argument grows by one. -/
theorem Ratio.gamma {X : Option ℕ → Option ℝ} {one : Option ℝ} (h1 : one = some 1) (hX : ∀ k : ℕ, X (Functions.addN.apply (some k) (some 1)) = Value.add (X (some k)) one)
    (hh : ∀ k : ℕ, Binding.definedValue (Functions.gammaR.apply (X (some k))) = some true) : Ratio Value.mul (fun k => Functions.gammaR.apply (X k)) X (fun _ => one) := by
  subst h1
  have key : ∀ k : ℕ, ∃ x : ℝ, X (some k) = some x ∧ (∀ n : ℕ, x ≠ -(n : ℝ)) ∧ Functions.gammaR.apply (some x) = some (Real.Gamma x) := by
    intro k
    have := hh k
    cases h : X (some k) with
    | none => rw [h] at this; simp [Function1.apply, Binding.definedValue] at this
    | some x =>
      rw [h] at this
      by_cases d : ∀ n : ℕ, x ≠ -(n : ℝ)
      · exact ⟨x, rfl, d, by simp only [Function1.apply, Functions.gammaR, Option.bind]; exact if_pos d⟩
      · exfalso
        have : Functions.gammaR.apply (some x) = none := by simp only [Function1.apply, Functions.gammaR, Option.bind]; exact if_neg d
        simp_all [Binding.definedValue]
  refine ⟨fun k => ?_, fun k => ?_, fun _ => ⟨_, rfl⟩, fun k => ?_⟩
  · obtain ⟨x, hx, _, e⟩ := key k; exact ⟨_, by simp only [hx]; exact e⟩
  · obtain ⟨x, hx, _⟩ := key k; exact ⟨x, hx⟩
  · obtain ⟨x, hx, d, e⟩ := key k
    obtain ⟨y, hy, _, e'⟩ := key (k+1)
    have s := hX k
    rw [succ_some, hx, hy] at s
    have s : y = x + 1 := Option.some.inj s
    simp only [succ_some, hx, hy, e, e']
    refine congrArg some ?_
    rw [one_mul, s, Real.Gamma_add_one (by simpa using d 0)]

section Choose
variable [CommRing α] {mul add : Option α → Option α → Option α} {cast : Option ℕ → Option α} {one minus : Option α} {U L : Option ℕ → Option ℕ}

private theorem upper (u l : ℕ) : ((u : α) + 1 + -1 * (l : α)) * ((u+1).choose l : α) = ((u : α) + 1) * (u.choose l : α) := by
  by_cases h : l ≤ u + 1
  · have e := Nat.choose_mul_succ_eq u l
    have e : ((u.choose l : ℕ) : α) * ((u : α) + 1) = ((u+1).choose l : α) * ((u + 1 - l : ℕ) : α) := by exact_mod_cast congrArg (Nat.cast (R := α)) e
    rw [Nat.cast_sub h] at e
    push_cast at e
    linear_combination -e
  · rw [Nat.choose_eq_zero_of_lt (by omega : u + 1 < l), Nat.choose_eq_zero_of_lt (by omega : u < l)]; simp

private theorem lower (u l : ℕ) : ((l : α) + 1) * (u.choose (l+1) : α) = ((u : α) + -1 * (l : α)) * (u.choose l : α) := by
  by_cases h : l ≤ u
  · have e := Nat.choose_succ_right_eq u l
    have e : ((u.choose (l+1) : ℕ) : α) * ((l : α) + 1) = (u.choose l : α) * ((u - l : ℕ) : α) := by exact_mod_cast congrArg (Nat.cast (R := α)) e
    rw [Nat.cast_sub h] at e
    linear_combination e
  · rw [Nat.choose_eq_zero_of_lt (by omega : u < l + 1), Nat.choose_eq_zero_of_lt (by omega : u < l)]; simp

private theorem both (u l : ℕ) : ((l : α) + 1) * ((u+1).choose (l+1) : α) = ((u : α) + 1) * (u.choose l : α) := by
  have e := Nat.succ_mul_choose_eq u l
  have e : ((u : α) + 1) * (u.choose l : α) = ((u+1).choose (l+1) : α) * ((l : α) + 1) := by exact_mod_cast congrArg (Nat.cast (R := α)) e
  linear_combination -e

/-- The values of the arguments of a binomial coefficient. -/
private theorem places (hU : ∀ k : ℕ, Binding.definedValue (U (some k)) = some true) (hL : ∀ k : ℕ, Binding.definedValue (L (some k)) = some true) :
    ∃ u l : ℕ → ℕ, (∀ k, U (some k) = some (u k)) ∧ ∀ k, L (some k) = some (l k) := by
  choose u hu using fun k => is_there (hU k)
  choose l hl using fun k => is_there (hL k)
  exact ⟨u, l, hu, hl⟩

private theorem choose_at (u l : ℕ) : chooseValue (some u) (some l) = some (u.choose l) := rfl

theorem Ratio.upper (ha : add = Value.add) (hm : mul = Value.mul) (hc : ∀ m, cast (some m) = some (m : α)) (h1 : one = some 1) (hn : minus = some (-1))
    (hU : ∀ k : ℕ, Binding.definedValue (U (some k)) = some true) (hL : ∀ k : ℕ, Binding.definedValue (L (some k)) = some true)
    (sU : ∀ k : ℕ, U (Functions.addN.apply (some k) (some 1)) = Functions.addN.apply (U (some k)) (some 1)) (sL : ∀ k : ℕ, L (Functions.addN.apply (some k) (some 1)) = L (some k)) :
    Ratio mul (fun k => cast (chooseValue (U k) (L k))) (fun k => add (cast (U k)) one) (fun k => add (add (cast (U k)) one) (mul minus (cast (L k)))) := by
  subst ha hm h1 hn
  obtain ⟨u, l, hu, hl⟩ := places hU hL
  refine ⟨fun k => ⟨((u k).choose (l k) : α), by simp only [hu, hl, choose_at, hc]⟩, fun k => ⟨(u k : α) + 1, by simp only [hu, hc]; rfl⟩,
    fun k => ⟨(u k : α) + 1 + -1 * (l k : α), by simp only [hu, hl, hc]; rfl⟩, fun k => ?_⟩
  have su := sU k
  have sl := sL k
  rw [succ_some, hu, hu, succ_some] at su
  rw [succ_some, hl, hl] at sl
  have su := Option.some.inj su
  have sl := Option.some.inj sl
  simp only [succ_some, hu, hl, choose_at, hc, su, sl]
  exact congrArg some (Hypergeometric.upper (u k) (l k))

theorem Ratio.lower (ha : add = Value.add) (hm : mul = Value.mul) (hc : ∀ m, cast (some m) = some (m : α)) (h1 : one = some 1) (hn : minus = some (-1))
    (hU : ∀ k : ℕ, Binding.definedValue (U (some k)) = some true) (hL : ∀ k : ℕ, Binding.definedValue (L (some k)) = some true)
    (sU : ∀ k : ℕ, U (Functions.addN.apply (some k) (some 1)) = U (some k)) (sL : ∀ k : ℕ, L (Functions.addN.apply (some k) (some 1)) = Functions.addN.apply (L (some k)) (some 1)) :
    Ratio mul (fun k => cast (chooseValue (U k) (L k))) (fun k => add (cast (U k)) (mul minus (cast (L k)))) (fun k => add (cast (L k)) one) := by
  subst ha hm h1 hn
  obtain ⟨u, l, hu, hl⟩ := places hU hL
  refine ⟨fun k => ⟨((u k).choose (l k) : α), by simp only [hu, hl, choose_at, hc]⟩, fun k => ⟨(u k : α) + -1 * (l k : α), by simp only [hu, hl, hc]; rfl⟩,
    fun k => ⟨(l k : α) + 1, by simp only [hl, hc]; rfl⟩, fun k => ?_⟩
  have su := sU k
  have sl := sL k
  rw [succ_some, hu, hu] at su
  rw [succ_some, hl, hl, succ_some] at sl
  have su := Option.some.inj su
  have sl := Option.some.inj sl
  simp only [succ_some, hu, hl, choose_at, hc, su, sl]
  exact congrArg some (Hypergeometric.lower (u k) (l k))

theorem Ratio.both (ha : add = Value.add) (hm : mul = Value.mul) (hc : ∀ m, cast (some m) = some (m : α)) (h1 : one = some 1)
    (hU : ∀ k : ℕ, Binding.definedValue (U (some k)) = some true) (hL : ∀ k : ℕ, Binding.definedValue (L (some k)) = some true)
    (sU : ∀ k : ℕ, U (Functions.addN.apply (some k) (some 1)) = Functions.addN.apply (U (some k)) (some 1)) (sL : ∀ k : ℕ, L (Functions.addN.apply (some k) (some 1)) = Functions.addN.apply (L (some k)) (some 1)) :
    Ratio mul (fun k => cast (chooseValue (U k) (L k))) (fun k => add (cast (U k)) one) (fun k => add (cast (L k)) one) := by
  subst ha hm h1
  obtain ⟨u, l, hu, hl⟩ := places hU hL
  refine ⟨fun k => ⟨((u k).choose (l k) : α), by simp only [hu, hl, choose_at, hc]⟩, fun k => ⟨(u k : α) + 1, by simp only [hu, hc]; rfl⟩,
    fun k => ⟨(l k : α) + 1, by simp only [hl, hc]; rfl⟩, fun k => ?_⟩
  have su := sU k
  have sl := sL k
  rw [succ_some, hu, hu, succ_some] at su
  rw [succ_some, hl, hl, succ_some] at sl
  have su := Option.some.inj su
  have sl := Option.some.inj sl
  simp only [succ_some, hu, hl, choose_at, hc, su, sl]
  exact congrArg some (Hypergeometric.both (u k) (l k))

/-- Where the upper argument grows by two and the lower by one. -/
theorem Ratio.twice (ha : add = Value.add) (hm : mul = Value.mul) (hc : ∀ m, cast (some m) = some (m : α)) (h1 : one = some 1) (hn : minus = some (-1))
    (hU : ∀ k : ℕ, Binding.definedValue (U (some k)) = some true) (hL : ∀ k : ℕ, Binding.definedValue (L (some k)) = some true)
    (sU : ∀ k : ℕ, U (Functions.addN.apply (some k) (some 1)) = Functions.addN.apply (Functions.addN.apply (U (some k)) (some 1)) (some 1))
    (sL : ∀ k : ℕ, L (Functions.addN.apply (some k) (some 1)) = Functions.addN.apply (L (some k)) (some 1)) :
    Ratio mul (fun k => cast (chooseValue (U k) (L k))) (fun k => mul (add (add (cast (U k)) one) one) (add (cast (U k)) one))
      (fun k => mul (add (cast (L k)) one) (add (add (cast (U k)) one) (mul minus (cast (L k))))) := by
  subst ha hm h1 hn
  obtain ⟨u, l, hu, hl⟩ := places hU hL
  refine ⟨fun k => ⟨((u k).choose (l k) : α), by simp only [hu, hl, choose_at, hc]⟩, fun k => ⟨((u k : α) + 1 + 1) * ((u k : α) + 1), by simp only [hu, hc]; rfl⟩,
    fun k => ⟨((l k : α) + 1) * ((u k : α) + 1 + -1 * (l k : α)), by simp only [hu, hl, hc]; rfl⟩, fun k => ?_⟩
  have su := sU k
  have sl := sL k
  rw [succ_some, hu, hu, succ_some, succ_some] at su
  rw [succ_some, hl, hl, succ_some] at sl
  have su := Option.some.inj su
  have sl := Option.some.inj sl
  simp only [succ_some, hu, hl, choose_at, hc, su, sl]
  refine congrArg some ?_
  have e1 := Hypergeometric.both (α := α) (u k + 1) (l k)
  have e2 := Hypergeometric.upper (α := α) (u k) (l k)
  push_cast at e1
  calc ((l k : α)+1)*((u k : α)+1+-1*(l k : α))*((u k+1+1).choose (l k+1) : α) = ((u k : α)+1+-1*(l k : α))*(((l k : α)+1)*((u k+1+1).choose (l k+1) : α)) := by ring
    _ = ((u k : α)+1+1)*(((u k : α)+1+-1*(l k : α))*((u k+1).choose (l k) : α)) := by rw [e1]; ring
    _ = ((u k : α)+1+1)*((u k : α)+1)*((u k).choose (l k) : α) := by rw [e2]; ring
end Choose
section Column
variable [Semiring α] [TopologicalSpace α] [T2Space α] {cast : Option ℕ → Option α} {U L : Option ℕ → Option ℕ} {S M : Option ℕ}

private theorem column (s m n : ℕ) : ((∑ k ∈ Finset.range n, (k+s).choose m) : ℕ) + s.choose (m+1) = (n+s).choose (m+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, show n + 1 + s = (n + s) + 1 by omega, Nat.choose_succ_succ, ← ih]
    omega

omit [TopologicalSpace α] [T2Space α] in
private theorem sum_there (f : ℕ → ℕ) (hc : ∀ m, cast (some m) = some (m : α)) (n : ℕ) :
    rangeValue (some (fun k => cast (some (f k)))) (some n) = some ((∑ k ∈ Finset.range n, f k : ℕ) : α) := by
  show finite (Finset.range n) _ = _
  simp only [hc, finite, Option.isSome_some, implies_true, if_true, Option.getD_some]
  push_cast; rfl

omit [TopologicalSpace α] [T2Space α] in
/-- The sum down a column of Pascal's triangle. -/
theorem choose_column (hc : ∀ m, cast (some m) = some (m : α)) (h0 : cast none = none) (hU : ∀ k : ℕ, U (some k) = Functions.addN.apply (some k) S)
    (hL : (∀ k : ℕ, L (some k) = M) ∨ (∀ k : ℕ, L (some k) = some k) ∧ M = S) (tS : Binding.definedValue S = some true) (tM : Binding.definedValue M = some true) (n : Option ℕ) :
    rangeValue (some (fun k => cast (chooseValue (U (some k)) (L (some k))))) n =
      cast (Functions.subN.apply (chooseValue (Functions.addN.apply n S) (Functions.addN.apply M (some 1))) (chooseValue S (Functions.addN.apply M (some 1)))) := by
  obtain ⟨s, rfl⟩ := is_there tS
  obtain ⟨m, rfl⟩ := is_there tM
  have value : ∀ k : ℕ, chooseValue (U (some k)) (L (some k)) = some ((k+s).choose m) := by
    intro k
    have e : Functions.addN.apply (some k) (some s) = some (k+s) := by simp [Function2.apply, Functions.addN]
    rw [hU, e]
    rcases hL with h | ⟨h, h'⟩
    · rw [h]; rfl
    · rw [h, Option.some.inj h']
      show some ((k+s).choose k) = some ((k+s).choose s)
      rw [Nat.choose_symm_add]
  simp only [value]
  cases n with
  | none => rw [show Functions.subN.apply (chooseValue (Functions.addN.apply none (some s)) (Functions.addN.apply (some m) (some 1))) (chooseValue (some s) (Functions.addN.apply (some m) (some 1))) = none by simp [Function2.apply, chooseValue], h0]; rfl
  | some n =>
    have e := column s m n
    have e1 : Functions.addN.apply (some n) (some s) = some (n+s) := by simp [Function2.apply, Functions.addN]
    have e2 : Functions.addN.apply (some m) (some 1) = some (m+1) := by simp [Function2.apply, Functions.addN]
    have e3 : Functions.subN.apply (some ((n+s).choose (m+1))) (some (s.choose (m+1))) = some (∑ k ∈ Finset.range n, (k+s).choose m) := by
      simp only [Function2.apply, Functions.subN]; simp; omega
    rw [sum_there _ hc, e1, e2]
    show _ = cast (Functions.subN.apply (some ((n+s).choose (m+1))) (some (s.choose (m+1))))
    rw [e3, hc]
end Column
/-- A binomial coefficient whose lower argument is above the other one. -/
theorem choose_below {n k : Option ℕ} (h : Functions.ltN.apply n k = some true) : chooseValue n k = some 0 := by
  cases n with
  | none => simp [Function2.apply] at h
  | some n => cases k with
    | none => simp [Function2.apply] at h
    | some k =>
      have h : n < k := by simpa [Function2.apply, Functions.ltN] using h
      show some (n.choose k) = some 0
      rw [Nat.choose_eq_zero_of_lt h]
/-- The same tests of the coefficient embedded in the integers, the rationals and
the reals. -/
theorem choose_nonzero_integer (n k : Option ℕ) : Functions.nonzeroZ.apply (Functions.castNZ.apply (chooseValue n k)) = Functions.leN.apply k n := by
  rw [← choose_nonzero]; cases chooseValue n k <;> simp [Function1.apply, Functions.nonzeroZ, Functions.castNZ, Functions.nonzeroN]
theorem choose_nonzero_rational (n k : Option ℕ) : Functions.nonzeroQ.apply (Functions.castZQ.apply (Functions.castNZ.apply (chooseValue n k))) = Functions.leN.apply k n := by
  rw [← choose_nonzero]; cases chooseValue n k <;> simp [Function1.apply, Functions.nonzeroQ, Functions.castZQ, Functions.castNZ, Functions.nonzeroN]
theorem choose_nonzero_real (n k : Option ℕ) : Value.nonzero (Functions.castQR.apply (Functions.castZQ.apply (Functions.castNZ.apply (chooseValue n k)))) = Functions.leN.apply k n := by
  rw [← choose_nonzero]; cases chooseValue n k <;> simp [Function1.apply, Value.nonzero, Functions.castQR, Functions.castZQ, Functions.castNZ, Functions.nonzeroN]

/-- A binomial coefficient of a number c over a sum with it. -/
theorem choose_corner {n one : Option ℕ} {c : ℕ} (hn : n = some c) (h1 : one = some 1) {l k : Option ℕ} (hl : l = Functions.addN.apply k (some c)) :
    chooseValue n l = Value.mask (Value.not (Functions.nonzeroN.apply k)) one := by
  subst hn h1 hl
  cases k with
  | none => rfl
  | some k =>
    have e : Functions.addN.apply (some k) (some c) = some (k+c) := by simp [Function2.apply, Functions.addN]
    rw [e]
    show some (c.choose (k+c)) = _
    by_cases h : k = 0
    · subst h; simp [Function1.apply, Functions.nonzeroN, Value.not, Value.mask]
    · rw [Nat.choose_eq_zero_of_lt (by omega : c < k+c)]; simp [Function1.apply, Functions.nonzeroN, Value.not, Value.mask, h]
end QSym.Summation.Hypergeometric
