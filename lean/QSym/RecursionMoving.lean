import QSym.RecursionTotals
import QSym.AccumulateRows

/-! A recursion on a counter and a value that moves with it, with rows that are a
multiple of the call one below the counter and one more term: the base where the
value arrives times the factors on its way, and the terms on its way, each times
the factors before it. -/

namespace QSym.Recursion
open Summation

/-- A recursion whose rows read it below a measure only settles on any
solution of its equation. -/
theorem fixed_measured {α β : Type} (cnt : α → ℕ) (F : (α → Option β) → Option (α → Option β))
    (G : (α → Option β) → α → Option β) (hF : ∀ g, F g = some (G g))
    (hG : ∀ x g g', (∀ y, cnt y < cnt x → g y = g' y) → G g x = G g' x)
    (h : α → Option β) (hh : ∀ x, h x = G h x) :
    fixedValue (some F) = some h := by
  have key : ∀ n x, cnt x = n → ∀ k, n < k → iterate F k x = h x := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro x hx k hk
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      show (F (iterate F j)).bind (fun g => g x) = h x
      rw [hF, Option.some_bind, hh x]
      exact hG x _ _ (fun y hy => ih (cnt y) (hx ▸ hy) y rfl j (by omega))
  refine congrArg some (funext fun x => ?_)
  cases hx : h x with
  | some v => exact settle_eq_some (cnt x + 1) (fun k hk => (key _ x rfl k (by omega)).trans hx)
  | none =>
    apply settle_eq_none
    rintro ⟨v, N, hN⟩
    have e := (hN (max N (cnt x + 1)) (le_max_left _ _)).symm.trans
      ((key _ x rfl (max N (cnt x + 1)) (by omega)).trans hx)
    exact Option.noConfusion e

namespace Moving
variable {S R : Type}

/-- The value that moves, after m steps down from the counter n. -/
def path (W : ℕ → S → Option S) (n : ℕ) (u : S) : ℕ → Option S
  | 0 => some u
  | m+1 => (path W n u m).bind (W (n-m))

/-- The steps after the first are those from one below. -/
theorem path_first (W : ℕ → S → Option S) (n : ℕ) (u : S) (m : ℕ) :
    path W (n+1) u (m+1) = (W (n+1) u).bind (fun w => path W n w m) := by
  induction m with
  | zero => simp [path]
  | succ m ih =>
    rw [path, ih, Option.bind_assoc]
    refine congrArg (W (n+1) u).bind (funext fun w => ?_)
    rw [path, show n+1-(m+1) = n-m by omega]

section
variable [CommSemiring R]

/-- The product of the first m factors on a way. -/
noncomputable def factors (A : ℕ → S → Option R) (T : ℕ → Option S) (n : ℕ) : ℕ → Option R
  | 0 => some 1
  | m+1 => Value.mul (factors A T n m) ((T m).bind (A (n-m)))

private theorem mul_assoc' (a b c : Option R) : Value.mul (Value.mul a b) c = Value.mul a (Value.mul b c) := by
  cases a <;> cases b <;> cases c <;> simp [Value.mul, mul_assoc]

theorem factors_first (A : ℕ → S → Option R) (W : ℕ → S → Option S) (n : ℕ) (u : S) {w : S} (h : W (n+1) u = some w) (m : ℕ) :
    factors A (path W (n+1) u) (n+1) (m+1) = Value.mul (A (n+1) u) (factors A (path W n w) n m) := by
  induction m with
  | zero => show Value.mul (some 1) (A (n+1) u) = Value.mul (A (n+1) u) (some 1); rw [Value.mul_one_left, Value.mul_one_right]
  | succ m ih =>
    have p : path W (n+1) u (m+1) = path W n w m := by rw [path_first, h]; rfl
    rw [factors, ih, p, mul_assoc', show n+1-(m+1) = n-m by omega]; rfl

variable [TopologicalSpace R] [T2Space R]

/-- The base where the value arrives times all factors, and the terms on the way
times the factors before them. -/
noncomputable def total (B : S → Option R) (W : ℕ → S → Option S) (A D : ℕ → S → Option R) (n : ℕ) (u : S) : Option R :=
  Value.add (Value.mul ((path W n u n).bind B) (factors A (path W n u) n n))
    (rangeValue (some (fun k => Value.mul (factors A (path W n u) n k) ((path W n u k).bind (D (n-k))))) (some n))

theorem range_first (x : ℕ → Option R) (n : ℕ) :
    rangeValue (some x) (some (n+1)) = Value.add (x 0) (rangeValue (some (fun k => x (k+1))) (some n)) := by
  show finite (Finset.range (n+1)) x = Value.add (x 0) (finite (Finset.range n) (fun k => x (k+1)))
  induction n with
  | zero => rw [range_succ]; cases h : x 0 <;> simp [finite, Value.add, h]
  | succ n ih =>
    rw [range_succ, ih, range_succ]
    cases x 0 <;> cases finite (Finset.range n) (fun k => x (k+1)) <;> cases x (n+1) <;> simp [Value.add, _root_.add_assoc]

theorem total_zero (B : S → Option R) (W : ℕ → S → Option S) (A D : ℕ → S → Option R) (u : S) : total B W A D 0 u = B u := by
  show Value.add (Value.mul (B u) (some 1)) (finite (Finset.range 0) _) = B u
  cases B u <;> simp [finite, Value.add, Value.mul]

theorem total_succ (B : S → Option R) (W : ℕ → S → Option S) (A D : ℕ → S → Option R) (n : ℕ) (u : S) :
    total B W A D (n+1) u = Value.add (Value.mul (A (n+1) u) ((W (n+1) u).bind (total B W A D n))) (D (n+1) u) := by
  cases h : W (n+1) u with
  | none =>
    have p : path W (n+1) u (n+1) = none := by rw [path_first, h]; rfl
    rw [total, p]
    cases A (n+1) u <;> rfl
  | some w =>
    have p : ∀ m, path W (n+1) u (m+1) = path W n w m := by intro m; rw [path_first, h]; rfl
    rw [total, p, factors_first A W n u h, range_first]
    have e : (fun k => Value.mul (factors A (path W (n+1) u) (n+1) (k+1)) ((path W (n+1) u (k+1)).bind (D (n+1-(k+1))))) =
        fun k => Value.mul (A (n+1) u) (Value.mul (factors A (path W n w) n k) ((path W n w k).bind (D (n-k)))) := by
      funext k
      rw [factors_first A W n u h, p, mul_assoc', show n+1-(k+1) = n-k by omega]
    have f : Value.mul (factors A (path W (n+1) u) (n+1) 0) ((path W (n+1) u 0).bind (D (n+1-0))) = D (n+1) u := by
      show Value.mul (some 1) (D (n+1) u) = D (n+1) u; rw [Value.mul_one_left]
    rw [e, f, Option.some_bind, total]
    cases A (n+1) u with
    | none => cases (path W n w n).bind B <;> rfl
    | some a =>
      have g : rangeValue (some (fun k => Value.mul (some a) (Value.mul (factors A (path W n w) n k) ((path W n w k).bind (D (n-k)))))) (some n) =
          Value.mul (some a) (rangeValue (some (fun k => Value.mul (factors A (path W n w) n k) ((path W n w k).bind (D (n-k))))) (some n)) :=
        Totals.finite_mul a _ n
      rw [g]
      cases (path W n w n).bind B <;> cases factors A (path W n w) n n <;> cases D (n+1) u <;>
        cases rangeValue (some (fun k => Value.mul (factors A (path W n w) n k) ((path W n w k).bind (D (n-k))))) (some n) <;> simp [Value.add, Value.mul]
      ring

/-- Without terms on the way the product alone. -/
theorem total_product (B : S → Option R) (W : ℕ → S → Option S) (A D : ℕ → S → Option R) (hD : ∀ n s, D n s = some 0) (n : ℕ) (u : S) :
    total B W A D n u = Value.mul ((path W n u n).bind B) (factors A (path W n u) n n) := by
  cases hp : path W n u n with
  | none => rw [total, hp]; cases factors A (path W n u) n n <;> rfl
  | some w =>
    cases hf : factors A (path W n u) n n with
    | none => rw [total, hp, hf]; cases (some w).bind B <;> rfl
    | some f =>
      have there : ∀ m k, k + m = n → (path W n u k).isSome ∧ (factors A (path W n u) n k).isSome := by
        intro m
        induction m with
        | zero => intro k hk; rw [show k = n by omega, hp, hf]; exact ⟨rfl, rfl⟩
        | succ m ih =>
          intro k hk
          obtain ⟨h1, h2⟩ := ih (k+1) (by omega)
          constructor
          · cases e : path W n u k with
            | none => rw [path, e] at h1; exact h1
            | some v => rfl
          · cases e : factors A (path W n u) n k with
            | none => rw [factors, e] at h2; exact h2
            | some v => rfl
      have e : rangeValue (some (fun k => Value.mul (factors A (path W n u) n k) ((path W n u k).bind (D (n-k))))) (some n) = some 0 := by
        have zero : (fun _ : ℕ => (some 0 : Option R)) = fun k => Value.mul (some 0) (some 0) := by funext k; simp [Value.mul]
        have same : rangeValue (some (fun k => Value.mul (factors A (path W n u) n k) ((path W n u k).bind (D (n-k))))) (some n) = finite (Finset.range n) (fun _ => (some 0 : Option R)) := by
          refine finite_same fun k hk => ?_
          have hk := Finset.mem_range.mp hk
          obtain ⟨h1, h2⟩ := there (n-k) k (by omega)
          obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp h1
          obtain ⟨g, hg⟩ := Option.isSome_iff_exists.mp h2
          rw [hv, hg]; show Value.mul (some g) (D (n-k) v) = some 0; rw [hD]; simp [Value.mul]
        rw [same]
        clear * -
        induction n with
        | zero => simp [finite]
        | succ n ih => rw [range_succ, ih]; simp
      rw [total, hp, hf, e]
      cases (some w).bind B <;> simp [Value.add, Value.mul]

/-- With one as each factor the sum alone. -/
theorem total_sum (B : S → Option R) (W : ℕ → S → Option S) (A D : ℕ → S → Option R) (hA : ∀ n s, A n s = some 1) (n : ℕ) (u : S) :
    total B W A D n u = Value.add ((path W n u n).bind B) (rangeValue (some (fun k => (path W n u k).bind (D (n-k)))) (some n)) := by
  cases hp : path W n u n with
  | none => rw [total, hp]; rfl
  | some w =>
    have there : ∀ m k, k + m = n → (path W n u k).isSome := by
      intro m
      induction m with
      | zero => intro k hk; rw [show k = n by omega, hp]; rfl
      | succ m ih =>
        intro k hk
        have h1 := ih (k+1) (by omega)
        cases e : path W n u k with
        | none => rw [path, e] at h1; exact h1
        | some v => rfl
    have ones : ∀ k, k ≤ n → factors A (path W n u) n k = some 1 := by
      intro k
      induction k with
      | zero => intro _; rfl
      | succ k ih =>
        intro hk
        obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (there (n-k) k (by omega))
        rw [factors, ih (by omega), hv]; show Value.mul (some 1) (A (n-k) v) = some 1; rw [hA]; simp [Value.mul]
    have e : rangeValue (some (fun k => Value.mul (factors A (path W n u) n k) ((path W n u k).bind (D (n-k))))) (some n) = rangeValue (some (fun k => (path W n u k).bind (D (n-k)))) (some n) := by
      refine finite_same fun k hk => ?_
      have hk := Finset.mem_range.mp hk
      rw [ones k (by omega), Value.mul_one_left]
    rw [total, hp, ones n (Nat.le_refl n), e, Value.mul_one_right]

end

private theorem less_at (m k : ℕ) (h : k ≤ m) : Functions.subN.apply (some m) (some k) = some (m-k) := by simp [Function2.apply, Functions.subN, h]
private theorem one_less (m : ℕ) : Functions.subN.apply (some (m+1)) (some 1) = some m := by simp [Function2.apply, Functions.subN]
private theorem test_zero : Functions.nonzeroN.apply (some 0) = some false := by simp [Function1.apply, Functions.nonzeroN]
private theorem test_succ (m : ℕ) : Functions.nonzeroN.apply (some (m+1)) = some true := by simp [Function1.apply, Functions.nonzeroN]

/-- The rows of the recursion that goes the way of the value from `u`: `w` takes it from one step to the next. -/
noncomputable def steps [Zero S] (add : Option S → Option S → Option S) (w : Option ℕ → Option S → Option S) (u : Option S) : (ℕ → Option S) → Option (ℕ → Option S) :=
  fun h => some fun m => add (Value.mask (Value.not (Functions.nonzeroN.apply (some m))) u)
    (Value.mask (Functions.nonzeroN.apply (some m)) (w (some m) ((Functions.subN.apply (some m) (some 1)).bind h)))

theorem steps_solution [AddMonoid S] {add : Option S → Option S → Option S} (ha : add = Value.add) {w : Option ℕ → Option S → Option S}
    {W : ℕ → S → Option S} (n : ℕ) (hw : ∀ m, m < n → ∀ o, w (some (m+1)) o = o.bind (W (n-m))) (u : S) :
    ∃ t, fixedValue (some (steps add w (some u))) = some t ∧ ∀ m, m ≤ n → t m = path W n u m := by
  subst ha
  let G : (ℕ → Option S) → ℕ → Option S := fun h m => Value.add (Value.mask (Value.not (Functions.nonzeroN.apply (some m))) (some u))
    (Value.mask (Functions.nonzeroN.apply (some m)) (w (some m) ((Functions.subN.apply (some m) (some 1)).bind h)))
  have zero (g : ℕ → Option S) : G g 0 = some u := by simp [G, test_zero, Value.not, Value.mask, Value.add]
  have succ (g : ℕ → Option S) (m : ℕ) : G g (m+1) = w (some (m+1)) (g m) := by
    simp only [G, test_succ, one_less, Value.not]
    show Value.add (some 0) _ = _
    rw [Value.add_zero_left]; rfl
  have hG : ∀ m g g', (∀ k, k < m → g k = g' k) → G g m = G g' m := by
    intro m g g' h
    cases m with
    | zero => rw [zero, zero]
    | succ m => rw [succ, succ, h m (Nat.lt_succ_self m)]
  obtain ⟨t, ht⟩ := below_solution G hG
  refine ⟨t, fixed_below _ G (fun _ => rfl) hG t ht, fun m => ?_⟩
  induction m with
  | zero => intro _; rw [ht, zero]; rfl
  | succ m ih => intro hm; rw [ht, succ, ih (by omega), hw m (by omega)]; rfl

/-- The rows of a product of the first factors `x`. -/
noncomputable def times [Zero R] (add mul : Option R → Option R → Option R) (one : Option R) (x : Option ℕ → Option R) : (ℕ → Option R) → Option (ℕ → Option R) :=
  fun h => some fun m => add (Value.mask (Value.not (Functions.nonzeroN.apply (some m))) one)
    (Value.mask (Functions.nonzeroN.apply (some m)) (mul ((Functions.subN.apply (some m) (some 1)).bind h) (x (Functions.subN.apply (some m) (some 1)))))

theorem times_solution [CommSemiring R] {add mul : Option R → Option R → Option R} (ha : add = Value.add) (hm : mul = Value.mul) {one : Option R} (h1 : one = some 1)
    (x : Option ℕ → Option R) (A : ℕ → S → Option R) (T : ℕ → Option S) (n : ℕ) (hx : ∀ k, k < n → x (some k) = (T k).bind (A (n-k))) :
    ∃ q, fixedValue (some (times add mul one x)) = some q ∧ ∀ m, m ≤ n → q m = factors A T n m := by
  subst ha hm h1
  let G : (ℕ → Option R) → ℕ → Option R := fun h m => Value.add (Value.mask (Value.not (Functions.nonzeroN.apply (some m))) (some 1))
    (Value.mask (Functions.nonzeroN.apply (some m)) (Value.mul ((Functions.subN.apply (some m) (some 1)).bind h) (x (Functions.subN.apply (some m) (some 1)))))
  have zero (g : ℕ → Option R) : G g 0 = some 1 := by simp [G, test_zero, Value.not, Value.mask, Value.add]
  have succ (g : ℕ → Option R) (m : ℕ) : G g (m+1) = Value.mul (g m) (x (some m)) := by
    simp only [G, test_succ, one_less, Value.not]
    show Value.add (some 0) _ = _
    rw [Value.add_zero_left]; rfl
  have hG : ∀ m g g', (∀ k, k < m → g k = g' k) → G g m = G g' m := by
    intro m g g' h
    cases m with
    | zero => rw [zero, zero]
    | succ m => rw [succ, succ, h m (Nat.lt_succ_self m)]
  obtain ⟨q, hq⟩ := below_solution G hG
  refine ⟨q, fixed_below _ G (fun _ => rfl) hG q hq, fun m => ?_⟩
  induction m with
  | zero => intro _; rw [hq, zero]; rfl
  | succ m ih => intro hm; rw [hq, succ, ih (by omega), hx m (by omega)]; rfl

/-- What a function of the counter and the value gives at a step of the way. -/
noncomputable def reached {β : Type} (A : ℕ → S → Option β) (T : Option (ℕ → Option S)) (n k : ℕ) : Option β :=
  ((Functions.subN.apply (some n) (some k)).bind (fun i => some (A i))).bind (fun a => (T.bind (fun t => (some k).bind t)).bind a)

theorem reached_at {β : Type} (A : ℕ → S → Option β) (t : ℕ → Option S) (n k : ℕ) (h : k ≤ n) : reached A (some t) n k = (t k).bind (A (n-k)) := by
  show ((Functions.subN.apply (some n) (some k)).bind (fun i => some (A i))).bind (fun a => (t k).bind a) = _
  rw [less_at _ _ h]; rfl

/-- What a step gives where it reads the counter. -/
noncomputable def moved (W : ℕ → S → Option S) (n : ℕ) (m : Option ℕ) (o : Option S) : Option S :=
  ((Functions.subN.apply (some n) (Functions.subN.apply m (some 1))).bind (fun k => some (W k))).bind (fun w => o.bind w)

theorem moved_at (W : ℕ → S → Option S) (n m : ℕ) (h : m < n) (o : Option S) : moved W n (some (m+1)) o = o.bind (W (n-m)) := by
  show ((Functions.subN.apply (some n) (Functions.subN.apply (some (m+1)) (some 1))).bind (fun k => some (W k))).bind (fun w => o.bind w) = _
  rw [one_less, less_at _ _ (Nat.le_of_lt h)]; rfl

end Moving

open Moving in
/-- A recursion on states of a counter and a value whose rows are the base `B`
at the counter zero, and otherwise `A` times the call one below the counter at
the value that `W` gives, and `D`. -/
theorem moving_total {α S R : Type} [CommSemiring R] [TopologicalSpace R] [T2Space R]
    (mk : ℕ → S → α) (cnt : α → ℕ) (acc : α → S) (hmk : ∀ x, mk (cnt x) (acc x) = x) (hcnt : ∀ n s, cnt (mk n s) = n) (hacc : ∀ n s, acc (mk n s) = s)
    {add mul : Option R → Option R → Option R} (ha : add = Value.add) (hm : mul = Value.mul)
    {F : (α → Option R) → Option (α → Option R)} (P : (α → Option R) → α → Option R) (hF : ∀ g, F g = some (P g))
    (B : S → Option R) (W : ℕ → S → Option S) (A D : ℕ → S → Option R) (call : (α → Option R) → ℕ → S → Option R)
    (hc : ∀ g n s, call g (n+1) s = (W (n+1) s).bind (fun w => g (mk n w)))
    (rows : ∀ g n s, P g (mk n s) = add (Value.mask (Value.not (Functions.nonzeroN.apply (some n))) (B s))
      (Value.mask (Functions.nonzeroN.apply (some n)) (add (mul (A n s) (call g n s)) (D n s)))) :
    fixedValue (some F) = some (fun x => total B W A D (cnt x) (acc x)) := by
  subst ha hm
  have zero (g : α → Option R) (s : S) : P g (mk 0 s) = B s := by
    rw [rows]
    have e : Functions.nonzeroN.apply (some 0) = some false := by simp [Function1.apply, Functions.nonzeroN]
    rw [e]; show Value.add (B s) (some 0) = B s; rw [Value.add_zero_right]
  have succ (g : α → Option R) (n : ℕ) (s : S) : P g (mk (n+1) s) = Value.add (Value.mul (A (n+1) s) ((W (n+1) s).bind (fun w => g (mk n w)))) (D (n+1) s) := by
    rw [rows]
    have e : Functions.nonzeroN.apply (some (n+1)) = some true := by simp [Function1.apply, Functions.nonzeroN]
    rw [e, hc]; show Value.add (some 0) _ = _; rw [Value.add_zero_left]; rfl
  refine fixed_measured cnt F P hF ?_ _ ?_
  · intro x g g' h
    rw [← hmk x] at h ⊢
    cases e : cnt x with
    | zero => rw [zero, zero]
    | succ n =>
      rw [succ, succ]
      have f : (fun w => g (mk n w)) = fun w => g' (mk n w) := funext fun w => h _ (by rw [hcnt, hcnt, e]; exact Nat.lt_succ_self n)
      rw [f]
  · intro x
    conv => rhs; rw [← hmk x]
    cases e : cnt x with
    | zero => rw [zero, total_zero]
    | succ n =>
      rw [succ, total_succ]
      simp only [hcnt, hacc]

section
open Moving
variable {α S R : Type} [AddMonoid S] [CommSemiring R] [TopologicalSpace R] [T2Space R]
  {cnt : α → ℕ} {acc : α → S} {move : Option S → Option S → Option S} {add mul : Option R → Option R → Option R} {one : Option R}
  {F : Option (α → Option R)} {B : S → Option R} {W : ℕ → S → Option S} {A D : ℕ → S → Option R} {w : ℕ → Option ℕ → Option S → Option S}
  {a d : Option (ℕ → Option S) → ℕ → ℕ → Option R}

/-- The solution, with the way of the value and the factors and the terms on it as they are read along `w`, `a` and `d`. -/
theorem moving_value (hs : move = Value.add) (ha : add = Value.add) (hm : mul = Value.mul) (h1 : one = some 1)
    (h : F = some (fun x => total B W A D (cnt x) (acc x)))
    (hw : ∀ n m, m < n → ∀ o, w n (some (m+1)) o = o.bind (W (n-m)))
    (h2 : ∀ t n k, k ≤ n → a (some t) n k = (t k).bind (A (n-k))) (h3 : ∀ t n k, k ≤ n → d (some t) n k = (t k).bind (D (n-k))) :
    F = some (fun x => add
      (mul (((fixedValue (some (steps move (w (cnt x)) (some (acc x))))).bind (fun t => (some (cnt x)).bind t)).bind B)
        ((fixedValue (some (times add mul one (fun o => o.bind (a (fixedValue (some (steps move (w (cnt x)) (some (acc x))))) (cnt x)))))).bind (fun q => (some (cnt x)).bind q)))
      (rangeValue (some (fun k => mul
        ((fixedValue (some (times add mul one (fun o => o.bind (a (fixedValue (some (steps move (w (cnt x)) (some (acc x))))) (cnt x)))))).bind (fun q => (some k).bind q))
        (d (fixedValue (some (steps move (w (cnt x)) (some (acc x))))) (cnt x) k))) (some (cnt x)))) := by
  subst ha hm h1
  rw [h]
  refine congrArg some (funext fun x => ?_)
  obtain ⟨t, ht, path_⟩ := steps_solution hs (cnt x) (hw (cnt x)) (acc x)
  obtain ⟨q, hq, product⟩ := times_solution (R := R) (add := Value.add) (mul := Value.mul) rfl rfl rfl (fun o => o.bind (a (some t) (cnt x))) A (path W (cnt x) (acc x)) (cnt x)
    (fun k hk => by show a (some t) (cnt x) k = _; rw [h2 t _ k (by omega), path_ k (by omega)])
  rw [ht, hq]
  show total B W A D (cnt x) (acc x) = Value.add (Value.mul ((t (cnt x)).bind B) (q (cnt x)))
    (finite (Finset.range (cnt x)) (fun k => Value.mul (q k) (d (some t) (cnt x) k)))
  rw [path_ _ (Nat.le_refl _), product _ (Nat.le_refl _)]
  refine congrArg (Value.add _) (finite_same fun k hk => ?_)
  have hk := Finset.mem_range.mp hk
  rw [product k (by omega), h3 t _ k (by omega), path_ k (by omega)]

/-- So without terms on the way, where these are zero. -/
theorem moving_product (hs : move = Value.add) (ha : add = Value.add) (hm : mul = Value.mul) (h1 : one = some 1)
    (h : F = some (fun x => total B W A D (cnt x) (acc x))) (hD : ∀ n s, D n s = some 0)
    (hw : ∀ n m, m < n → ∀ o, w n (some (m+1)) o = o.bind (W (n-m)))
    (h2 : ∀ t n k, k ≤ n → a (some t) n k = (t k).bind (A (n-k))) :
    F = some (fun x => mul (((fixedValue (some (steps move (w (cnt x)) (some (acc x))))).bind (fun t => (some (cnt x)).bind t)).bind B)
        ((fixedValue (some (times add mul one (fun o => o.bind (a (fixedValue (some (steps move (w (cnt x)) (some (acc x))))) (cnt x)))))).bind (fun q => (some (cnt x)).bind q))) := by
  subst ha hm h1
  rw [h]
  refine congrArg some (funext fun x => ?_)
  obtain ⟨t, ht, path_⟩ := steps_solution hs (cnt x) (hw (cnt x)) (acc x)
  obtain ⟨q, hq, product⟩ := times_solution (R := R) (add := Value.add) (mul := Value.mul) rfl rfl rfl (fun o => o.bind (a (some t) (cnt x))) A (path W (cnt x) (acc x)) (cnt x)
    (fun k hk => by show a (some t) (cnt x) k = _; rw [h2 t _ k (by omega), path_ k (by omega)])
  rw [ht, hq, total_product B W A D hD]
  show _ = Value.mul ((t (cnt x)).bind B) (q (cnt x))
  rw [path_ _ (Nat.le_refl _), product _ (Nat.le_refl _)]

/-- And without factors, where these are one. -/
theorem moving_sum (hs : move = Value.add) (ha : add = Value.add)
    (h : F = some (fun x => total B W A D (cnt x) (acc x))) (hA : ∀ n s, A n s = some 1)
    (hw : ∀ n m, m < n → ∀ o, w n (some (m+1)) o = o.bind (W (n-m)))
    (h3 : ∀ t n k, k ≤ n → d (some t) n k = (t k).bind (D (n-k))) :
    F = some (fun x => add (((fixedValue (some (steps move (w (cnt x)) (some (acc x))))).bind (fun t => (some (cnt x)).bind t)).bind B)
      (rangeValue (some (d (fixedValue (some (steps move (w (cnt x)) (some (acc x))))) (cnt x))) (some (cnt x)))) := by
  subst ha
  rw [h]
  refine congrArg some (funext fun x => ?_)
  obtain ⟨t, ht, path_⟩ := steps_solution hs (cnt x) (hw (cnt x)) (acc x)
  rw [ht, total_sum B W A D hA]
  show _ = Value.add ((t (cnt x)).bind B) (finite (Finset.range (cnt x)) (d (some t) (cnt x)))
  rw [path_ _ (Nat.le_refl _)]
  refine congrArg (Value.add _) (finite_same fun k hk => ?_)
  have hk := Finset.mem_range.mp hk
  rw [h3 t _ k (by omega), path_ k (by omega)]

end

end QSym.Recursion
