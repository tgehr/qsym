import QSym.RecursionPascal
import QSym.RecursionMoving

/-! Recursions on two naturals n and x that start with c at x = r. Their value at
(n+1,x) is that at (n,x-1) times w(n)·a(i), for the i steps up that lead there, and
that at (n,x) times w(n)·b(j), for the j steps that stay before it, as the numbers of
balls of a colour in an urn. It is c·choose(n,i) times the products of these factors. -/

namespace QSym.Recursion
open Finset

variable {α σ : Type}

private theorem weighted_value [CommSemiring α] (p : Program σ α α) (S : ℕ → ℕ → σ) (r : ℕ) (c : α)
    (w a b : ℕ → α) (X Y : ℕ → ℕ → α) (E : ℕ → α)
    (h0 : ∀ g x, p.eval g (S 0 x) = some (if x = r then c else 0))
    (he : ∀ g n, p.eval g (S (n+1) 0) = Value.mul (some (E n)) (g (S n 0)))
    (hs : ∀ g n x, p.eval g (S (n+1) (x+1)) =
      Value.add (Value.mul (some (X n x)) (g (S n x))) (Value.mul (some (Y n x)) (g (S n (x+1)))))
    (hX : ∀ i j, X (i+j) (i+r) = w (i+j) * a i)
    (hY : ∀ i j x, x + 1 = i + r → Y (i+j) x = w (i+j) * b j)
    (hE : r = 0 → ∀ j, E j = w j * b j) (n : ℕ) :
    ∀ x, FixedPoint.value p.functional (S n x) = some (if r ≤ x then
      c * ((n.choose (x-r) : α) * ((∏ m ∈ range n, w m) * ((∏ m ∈ range (x-r), a m) * ∏ m ∈ range (n-(x-r)), b m)))
      else 0) := by
  induction n with
  | zero =>
    intro x
    rw [← p.unfold, h0]
    by_cases h : x = r
    · subst h; simp
    · by_cases hr : r ≤ x
      · rw [if_neg h, if_pos hr, Nat.choose_eq_zero_of_lt (by omega : 0 < x - r)]; simp
      · rw [if_neg h, if_neg hr]
  | succ n ih =>
    intro x
    rw [← p.unfold]
    cases x with
    | zero =>
      rw [he, ih 0]
      by_cases hr : r = 0
      · subst hr
        rw [hE rfl n]
        simp only [Value.mul, le_refl, if_true, Nat.sub_self, Nat.choose_zero_right, Nat.cast_one, range_zero,
          prod_empty, Nat.sub_zero, prod_range_succ, one_mul]
        refine congrArg some ?_
        ring
      · rw [if_neg (by omega), if_neg (by omega)]; simp [Value.mul]
    | succ x =>
      rw [hs, ih x, ih (x+1)]
      simp only [Value.mul, Value.add]
      refine congrArg some ?_
      by_cases hr : r ≤ x
      · obtain ⟨i, rfl⟩ : ∃ i, x = i + r := ⟨x - r, by omega⟩
        rw [if_pos (by omega), if_pos (by omega), if_pos (by omega)]
        rw [show i + r - r = i by omega, show i + r + 1 - r = i + 1 by omega]
        rw [Nat.choose_succ_succ, Nat.cast_add, prod_range_succ (fun m => w m) n, prod_range_succ (fun m => a m) i,
          show n + 1 - (i + 1) = n - i by omega]
        by_cases hi : i < n
        · obtain ⟨j, rfl⟩ : ∃ j, n = i + 1 + j := ⟨n - (i+1), by omega⟩
          rw [show i + 1 + j - i = j + 1 by omega, show i + 1 + j - (i + 1) = j by omega, prod_range_succ (fun m => b m) j]
          have h1 := hX i (j+1)
          have h2 := hY (i+1) j (i+r) (by omega)
          rw [show i + (j+1) = i + 1 + j by omega] at h1
          rw [h1, h2]
          ring
        · by_cases he' : i = n
          · subst he'
            have h1 := hX i 0
            rw [Nat.add_zero] at h1
            rw [h1, Nat.choose_eq_zero_of_lt (by omega : i < i + 1), Nat.sub_self]
            simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero]
            ring
          · rw [Nat.choose_eq_zero_of_lt (by omega : n < i), Nat.choose_eq_zero_of_lt (by omega : n < i + 1)]
            simp
      · by_cases hx : r = x + 1
        · subst hx
          rw [if_neg hr, if_pos (by omega), if_pos (by omega)]
          have h2 := hY 0 n x (by omega)
          rw [Nat.zero_add] at h2
          rw [h2, Nat.sub_self]
          simp only [Nat.choose_zero_right, Nat.cast_one, range_zero, prod_empty, Nat.sub_zero, prod_range_succ, one_mul,
            mul_zero, zero_add]
          ring
        · rw [if_neg hr, if_neg (by omega), if_neg (by omega)]; simp

/-- The binomial coefficient of the products of the first i and j numbers, in terms of
the product of the first i+j. -/
private theorem weighted_products [CommSemiring α] (w a b : ℕ → α) (i j : ℕ) :
    (((i+j).choose i : ℕ) : α) * ((∏ m ∈ range (i+j), w m) *
      ((∏ m ∈ range i, ((m+1 : ℕ) : α) * a m) * ∏ m ∈ range j, ((m+1 : ℕ) : α) * b m)) =
    (∏ m ∈ range (i+j), ((m+1 : ℕ) : α) * w m) * ((∏ m ∈ range i, a m) * ∏ m ∈ range j, b m) := by
  rw [Nat.choose_symm_add, prod_mul_distrib, prod_mul_distrib, prod_mul_distrib, ← Nat.cast_prod, ← Nat.cast_prod, ← Nat.cast_prod,
    prod_range_add_one_eq_factorial, prod_range_add_one_eq_factorial, prod_range_add_one_eq_factorial,
    ← Nat.add_choose_mul_factorial_mul_factorial i j]
  push_cast
  ring

/-- The test whether two naturals are equal, as rows write it. -/
noncomputable def equalN (x k : Option ℕ) : Option Bool :=
  Value.not (Functions.nonzeroZ.apply (Functions.addZ.apply (Functions.castNZ.apply x) (Functions.mulZ.apply (some (-1)) (Functions.castNZ.apply k))))

private theorem equal_at (x k : ℕ) : equalN (some x) (some k) = some (decide (x = k)) := by
  simp only [equalN, Function1.apply, Function2.apply, Functions.nonzeroZ, Functions.addZ, Functions.mulZ, Functions.castNZ, Value.not]
  simp only [Option.map, Option.bind, Option.some.injEq]
  by_cases h : x = k
  · simp [h]
  · have : (x : ℤ) + -1 * (k : ℤ) ≠ 0 := by omega
    simp [h]
    omega

/-- Rows as those of a weighted triangle, for values that may be missing: the
start R and the value C there, the factors X and Y of the two calls, E that of
the one at the edge, and W, A and B, which give these in terms of the steps of
the two kinds. -/
structure WeightedRows [Field α] (p : Program σ α α) (S : ℕ → ℕ → σ)
    (add mul : Option α → Option α → Option α) (inv : Option α → Option α) (cast : Option ℕ → Option α) (R : Option ℕ) (C : Option α)
    (W A B : Option ℕ → Option α) (X Y : Option ℕ → Option ℕ → Option α) (E : Option ℕ → Option α) : Prop where
  add_eq : add = Value.add
  mul_eq : mul = Value.mul
  inv_eq : inv = Value.inv
  cast_eq : ∀ m, cast (some m) = some (m : α)
  start_there : Binding.definedValue C = some true
  way_there : ∀ n, Binding.definedValue (inv (W (some n))) = some true
  up_there : ∀ n, Binding.definedValue (A (some n)) = some true
  stay_there : ∀ n, Binding.definedValue (B (some n)) = some true
  first_there : ∀ n x, Binding.definedValue (X (some n) (some x)) = some true
  second_there : ∀ n x, Binding.definedValue (Y (some n) (some x)) = some true
  edge_there : ∀ n, Binding.definedValue (E (some n)) = some true
  origin : ∀ g x, p.eval g (S 0 x) = Value.mask (equalN (some x) R) C
  edge : ∀ g n, p.eval g (S (n+1) 0) = mul (E (some n)) (g (S n 0))
  inside : ∀ g n x, p.eval g (S (n+1) (x+1)) = add (mul (X (some n) (some x)) (g (S n x))) (mul (Y (some n) (some x)) (g (S n (x+1))))
  up : ∀ i j, mul (X (Functions.addN.apply (some i) (some j)) (Functions.addN.apply (some i) R)) (inv (W (Functions.addN.apply (some i) (some j)))) =
    mul (cast (Functions.addN.apply (some i) (some 1))) (A (some i))
  stay : (R = some 0 ∧ (∀ j, mul (E (some j)) (inv (W (some j))) = mul (cast (Functions.addN.apply (some j) (some 1))) (B (some j))) ∧
      ∀ x j, mul (Y (Functions.addN.apply (Functions.addN.apply (some x) (some 1)) (some j)) (some x))
        (inv (W (Functions.addN.apply (Functions.addN.apply (some x) (some 1)) (some j)))) = mul (cast (Functions.addN.apply (some j) (some 1))) (B (some j))) ∨
    ∃ Q, Binding.definedValue Q = some true ∧ R = Functions.addN.apply Q (some 1) ∧
      ∀ i j, mul (Y (Functions.addN.apply (some i) (some j)) (Functions.addN.apply (some i) Q)) (inv (W (Functions.addN.apply (some i) (some j)))) =
        mul (cast (Functions.addN.apply (some j) (some 1))) (B (some j))

/-- A factor from its quotient by one that is not zero. -/
private theorem from_quotient [Field α] {x w c a : α} (h0 : w ≠ 0) (h : some (x * w⁻¹) = some (c * a)) : x = w * (c * a) := by
  rw [← Option.some.inj h, mul_comm x, mul_inv_cancel_left₀ h0]

private theorem total {ι : Type} {F : ι → Option α} (h : ∀ n, Binding.definedValue (F n) = some true) : ∃ f : ι → α, ∀ n, F n = some (f n) := by
  choose f hf using fun n => Option.isSome_iff_exists.mp (Option.some.inj (h n))
  exact ⟨f, hf⟩

private theorem plus (m n : ℕ) : Functions.addN.apply (some m) (some n) = some (m+n) := by simp [Function2.apply, Functions.addN]

/-- The products along the naturals that the solution names. -/
private theorem product_along [CommSemiring α] {add mul : Option α → Option α → Option α} (ha : add = Value.add) (hm : mul = Value.mul)
    {one : Option α} (h1 : one = some 1) {u : Option ℕ → Option α} {q : ℕ → α} (hu : ∀ k, u (some k) = some (q k)) :
    ∃ f, fixedValue (some (Moving.times add mul one u)) = some f ∧ ∀ n, f n = some (∏ m ∈ range n, q m) := by
  obtain ⟨f, hf, _⟩ := Moving.times_solution (S := ℕ) ha hm h1 u (fun _ k => u (some k)) (fun k => some k) 0 (fun k hk => absurd hk (Nat.not_lt_zero k))
  refine ⟨f, hf, fun n => ?_⟩
  obtain ⟨g, hg, e⟩ := Moving.times_solution (S := ℕ) ha hm h1 u (fun _ k => u (some k)) (fun k => some k) n (fun k _ => rfl)
  cases Option.some.inj (hf.symm.trans hg)
  rw [e n (Nat.le_refl n)]
  have : ∀ m, Moving.factors (R := α) (fun _ k => u (some k)) (fun k => some k) n m = some (∏ i ∈ range m, q i) := by
    intro m
    induction m with
    | zero => simp [Moving.factors]
    | succ m ih =>
      show Value.mul (Moving.factors (fun _ k => u (some k)) (fun k => some k) n m) (u (some m)) = _
      rw [ih, hu, prod_range_succ]; rfl
  exact this n

theorem WeightedRows.value [Field α] {p : Program σ α α} {S : ℕ → ℕ → σ}
    {add mul : Option α → Option α → Option α} {inv : Option α → Option α} {cast : Option ℕ → Option α} {R : Option ℕ} {C one : Option α}
    {W A B : Option ℕ → Option α} {X Y : Option ℕ → Option ℕ → Option α} {E : Option ℕ → Option α}
    (h : WeightedRows p S add mul inv cast R C W A B X Y E) (h1 : one = some 1) (hR : Binding.definedValue R = some true) (n x : ℕ) :
    FixedPoint.value p.functional (S n x) =
      Value.mask (Value.and (Functions.leN.apply R (some x)) (Functions.leN.apply (some x) (Functions.addN.apply (some n) R)))
        (mul C (mul ((fixedValue (some (Moving.times add mul one (fun k => mul (cast (Functions.addN.apply k (some 1))) (W k))))).bind (fun f => (some n).bind f))
          (mul ((fixedValue (some (Moving.times add mul one A))).bind (fun f => (Functions.subN.apply (some x) R).bind f))
            ((fixedValue (some (Moving.times add mul one B))).bind (fun f => (Functions.subN.apply (Functions.addN.apply (some n) R) (some x)).bind f))))) := by
  obtain ⟨ha, hm, hi, hc, hC, hW, hA, hB, hX, hY, hE, o, e, s, u, t⟩ := h
  obtain ⟨c, rfl⟩ := Option.isSome_iff_exists.mp (Option.some.inj hC)
  obtain ⟨r, rfl⟩ := Option.isSome_iff_exists.mp (Option.some.inj hR)
  have hW' : ∀ n, ∃ w : α, W (some n) = some w ∧ w ≠ 0 := by
    intro n
    have := hW n
    subst hi
    cases h : W (some n) with
    | none => rw [h] at this; simp [Value.inv, Binding.definedValue] at this
    | some x => exact ⟨x, rfl, fun h0 => by rw [h, h0] at this; simp [Value.inv, Binding.definedValue] at this⟩
  choose w hw hw0 using hW'
  have hv : ∀ n, inv (W (some n)) = some (w n)⁻¹ := by intro n; subst hi; rw [hw]; simp [Value.inv, hw0 n]
  obtain ⟨a, ha'⟩ := total hA
  obtain ⟨b, hb⟩ := total hB
  obtain ⟨x', hx'⟩ := total (F := fun q : ℕ × ℕ => X (some q.1) (some q.2)) fun q => hX q.1 q.2
  obtain ⟨y', hy'⟩ := total (F := fun q : ℕ × ℕ => Y (some q.1) (some q.2)) fun q => hY q.1 q.2
  obtain ⟨e', he⟩ := total hE
  have hx : ∀ n x, X (some n) (some x) = some (x' (n, x)) := fun n x => hx' (n, x)
  have hy : ∀ n x, Y (some n) (some x) = some (y' (n, x)) := fun n x => hy' (n, x)
  obtain ⟨U, hU, U'⟩ := product_along ha hm h1 (u := fun k => mul (cast (Functions.addN.apply k (some 1))) (W k)) (q := fun m => ((m+1 : ℕ) : α) * w m)
    (fun k => by subst hm; show Value.mul (cast (Functions.addN.apply (some k) (some 1))) (W (some k)) = _; rw [plus, hc, hw]; rfl)
  obtain ⟨V, hV, V'⟩ := product_along ha hm h1 (u := A) (q := a) ha'
  obtain ⟨Z, hZ, Z'⟩ := product_along ha hm h1 (u := B) (q := b) hb
  subst ha hm
  rw [hU, hV, hZ]
  have value := weighted_value p S r c w (fun m => ((m+1 : ℕ) : α) * a m) (fun m => ((m+1 : ℕ) : α) * b m) (fun n x => x' (n, x)) (fun n x => y' (n, x)) e'
    (fun g x => by rw [o, equal_at]; by_cases h : x = r <;> simp [h, Value.mask]) (fun g n => by rw [e, he]) (fun g n x => by rw [s, hx, hy])
    (fun i j => by have := u i j; simp only [plus] at this; rw [hx, hv, hc, ha'] at this; exact from_quotient (hw0 _) this)
    (fun i j x hi => by
      rcases t with ⟨h0, _, t⟩ | ⟨Q, hQ, h0, t⟩
      · have := t x j
        simp only [plus] at this
        rw [hy, hv, hc, hb] at this
        have h0 := Option.some.inj h0
        rw [show i = x + 1 by omega]
        exact from_quotient (hw0 _) this
      · obtain ⟨q, rfl⟩ := Option.isSome_iff_exists.mp (Option.some.inj hQ)
        have h0 : r = q + 1 := Option.some.inj (h0.trans (plus q 1))
        have := t i j
        simp only [plus] at this
        rw [hy, hv, hc, hb, show i + q = x by omega] at this
        exact from_quotient (hw0 _) this)
    (fun hr j => by
      rcases t with ⟨_, t, _⟩ | ⟨Q, hQ, h0, _⟩
      · have := t j
        rw [plus, he, hv, hc, hb] at this
        exact from_quotient (hw0 _) this
      · obtain ⟨q, rfl⟩ := Option.isSome_iff_exists.mp (Option.some.inj hQ)
        have h0 : r = q + 1 := Option.some.inj (h0.trans (plus q 1))
        omega) n x
  rw [value]
  by_cases h1 : r ≤ x
  · by_cases h2 : x ≤ n + r
    · obtain ⟨i, rfl⟩ : ∃ i, x = i + r := ⟨x - r, by omega⟩
      obtain ⟨j, rfl⟩ : ∃ j, n = i + j := ⟨n - i, by omega⟩
      rw [if_pos h1, show i + r - r = i by omega, show i + j - i = j by omega, weighted_products w a b i j]
      have k1 : Functions.subN.apply (some (i + r)) (some r) = some i := by simp [Function2.apply, Functions.subN]
      have k2 : Functions.subN.apply (Functions.addN.apply (some (i + j)) (some r)) (some (i + r)) = some j := by
        simp only [Function2.apply, Functions.subN, Functions.addN]; simp; omega
      rw [k1, k2]
      simp only [Option.some_bind, U', V', Z', Function2.apply, Functions.leN, Functions.addN]
      simp [Value.mask, Value.and, Value.mul, h1, h2]
    · rw [if_pos h1, Nat.choose_eq_zero_of_lt (by omega : n < x - r)]
      simp [Function2.apply, Functions.leN, Functions.addN, Value.mask, Value.and, h1, h2]
  · rw [if_neg h1]
    simp [Function2.apply, Functions.leN, Functions.addN, Value.mask, Value.and, h1]
end QSym.Recursion
