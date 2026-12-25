import QSym.Binding
import QSym.Recursion

/-! Values that come back. A recursion on the naturals whose value from some
argument on is one function of one or two values at fixed distances before it
returns to the values that it had wherever it does so once for the larger
distance: from there on it is a function of the remainder of the argument, and
before that a table. -/
namespace QSym.Recursion.Cycle
variable {β : Type}

private theorem more (a b : ℕ) : Functions.addN.apply (some a) (some b) = some (a+b) := by simp [Function2.apply, Functions.addN]

/-- Where the rows from m on read the values c and c' arguments after the one m
before, and the values of m-c arguments from k on come back after P steps, all do. -/
theorem period {H : ℕ → Option β} {R : (ℕ → Option β) → ℕ → Option β} (unfold : some H = some (R H)) {K : Option β → Option β → Option β} {M C C' : Option ℕ}
    {m c c' : ℕ} (k P : ℕ) (hM : M = some m) (hC : C = some c) (hC' : C' = some c') (h1 : c ≤ c') (h2 : c' < m) (hk : m ≤ k + (m - c))
    (step : ∀ h n, (Functions.addN.apply (some n) M).bind (R h) = K ((Functions.addN.apply (some n) C).bind h) ((Functions.addN.apply (some n) C').bind h))
    (again : ∀ j, j < m-c → H (k+P+j) = H (k+j)) : ∀ n, k ≤ n → H (n+P) = H n := by
  subst hM hC hC'
  have rows : ∀ n, H (n+m) = K (H (n+c)) (H (n+c')) := fun n => by
    have := step H n
    rw [more, more, more] at this
    exact (congrFun (Option.some.inj unfold) (n+m)).trans this
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    by_cases h : n < k + (m-c)
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hn
      rw [show k+j+P = k+P+j by omega]; exact again j (by omega)
    · obtain ⟨i, rfl⟩ : ∃ i, n = i+m := ⟨n-m, by omega⟩
      rw [show i+m+P = (i+P)+m by omega, rows, rows, show i+P+c = (i+c)+P by omega, show i+P+c' = (i+c')+P by omega,
        ih (i+c) (by omega) (by omega), ih (i+c') (by omega) (by omega)]

/-- The value at an argument whose row reads no other, and one or two others. -/
theorem start {H : ℕ → Option β} {R : (ℕ → Option β) → ℕ → Option β} (unfold : some H = some (R H)) {i : ℕ} {v : Option β} (row : ∀ h, R h i = v) : H i = v :=
  (congrFun (Option.some.inj unfold) i).trans (row H)
theorem first {H : ℕ → Option β} {R : (ℕ → Option β) → ℕ → Option β} (unfold : some H = some (R H)) {i c d : ℕ} {K : Option β → Option β → Option β}
    (row : ∀ h, R h i = K (h c) (h d)) {x y v : Option β} (hx : H c = x) (hy : H d = y) (value : K x y = v) : H i = v := by
  subst hx hy; exact (congrFun (Option.some.inj unfold) i).trans ((row H).trans value)
theorem later {H : ℕ → Option β} {R : (ℕ → Option β) → ℕ → Option β} (unfold : some H = some (R H)) {K : Option β → Option β → Option β} {M C C' : Option ℕ} {m c c' : ℕ} (n : ℕ)
    (hM : M = some m) (hC : C = some c) (hC' : C' = some c')
    (step : ∀ h n, (Functions.addN.apply (some n) M).bind (R h) = K ((Functions.addN.apply (some n) C).bind h) ((Functions.addN.apply (some n) C').bind h))
    {x y v : Option β} (hx : H (n+c) = x) (hy : H (n+c') = y) (value : K x y = v) : H (n+m) = v := by
  subst hM hC hC' hx hy
  have := step H n
  rw [more, more, more] at this
  exact (congrFun (Option.some.inj unfold) (n+m)).trans (this.trans value)

/-- Statements on the first naturals. -/
theorem none_below {p : ℕ → Prop} : ∀ j, j < 0 → p j := fun _ h => (Nat.not_lt_zero _ h).elim
theorem one_more {p : ℕ → Prop} {L : ℕ} (h : p 0) (t : ∀ j, j < L → p (j+1)) : ∀ j, j < L+1 → p j
  | 0, _ => h
  | j+1, hj => t j (Nat.lt_of_succ_lt_succ hj)

/-- The remainder of what an argument exceeds k by. -/
theorem remainder {H : ℕ → Option β} {k P : ℕ} (per : ∀ n, k ≤ n → H (n+P) = H n) : ∀ n, k ≤ n → H n = H (k + (n-k)%P) := by
  have key : ∀ q r, H (k + r + P*q) = H (k+r) := by
    intro q r
    induction q with
    | zero => rfl
    | succ q ih => rw [show k+r+P*(q+1) = (k+r+P*q)+P by ring, per _ (by omega), ih]
  intro n hn
  have := key ((n-k)/P) ((n-k)%P)
  rwa [show k + (n-k)%P + P*((n-k)/P) = n by have := Nat.mod_add_div (n-k) P; omega] at this

/-- One value at some arguments that follow each other. -/
theorem same_nil {H : ℕ → Option β} {i : ℕ} {v : Option β} (hv : H i = v) : ∀ n, i ≤ n → n ≤ i → H n = v := fun n a b => by rw [Nat.le_antisymm b a]; exact hv
theorem same_cons {H : ℕ → Option β} {i j : ℕ} {v : Option β} (hv : H i = v) (t : ∀ n, i+1 ≤ n → n ≤ j → H n = v) : ∀ n, i ≤ n → n ≤ j → H n = v := fun n a b => by
  rcases Nat.lt_or_ge i n with h | h
  · exact t n h b
  · rw [Nat.le_antisymm h a]; exact hv

/-- A table by tests n ≤ j, from its end: of the arguments from i on, and below
a bound where there is one. -/
theorem entry {H E : ℕ → Option β} {top : ℕ → Prop} {i j : ℕ} {last : Option ℕ} (hj : last = some j) {v : Option β} (hv : ∀ n, i ≤ n → n ≤ j → H n = v)
    (rest : ∀ n, j+1 ≤ n → top n → H n = E n) : ∀ n, i ≤ n → top n → H n = Binding.conditionalValue (Functions.leN.apply (some n) last) v (E n) := by
  intro n hn ht
  subst hj
  rw [show Functions.leN.apply (some n) (some j) = some (decide (n ≤ j)) by simp [Function2.apply, Functions.leN]]
  by_cases h : n ≤ j
  · rw [decide_eq_true h]; exact hv n hn h
  · rw [decide_eq_false h]; exact rest n (by omega) ht

/-- The last entry of such a table below a bound. -/
theorem ending {H : ℕ → Option β} {i j P : ℕ} (hP : P = j+1) {v : Option β} (hv : ∀ n, i ≤ n → n ≤ j → H n = v) : ∀ n, i ≤ n → n < P → H n = v :=
  fun n a b => hv n a (by omega)

/-- The values of a function that comes back after P steps from k on, by a table
E of those at k, …, k+P-1. -/
theorem round {H E : ℕ → Option β} {k P : ℕ} {start length : Option ℕ} (hk : start = some k) (hl : length = some P) (hP : 0 < P) (per : ∀ n, k ≤ n → H (n+P) = H n)
    (table : ∀ r, 0 ≤ r → r < P → H (k+r) = E r) : ∀ n, k ≤ n → True →
    H n = (Functions.subN.apply (Functions.subN.apply (some n) start) (Functions.mulN.apply length (Functions.divN.apply (Functions.subN.apply (some n) start) length))).bind E := by
  intro n hn _
  subst hk hl
  have a : Functions.subN.apply (some n) (some k) = some (n-k) := by simp [Function2.apply, Functions.subN, hn]
  have b : Functions.divN.apply (some (n-k)) (some P) = some ((n-k)/P) := by
    simp [Function2.apply, Functions.divN, Nat.pos_iff_ne_zero.mp hP]; rfl
  have c : Functions.mulN.apply (some P) (some ((n-k)/P)) = some (P*((n-k)/P)) := by simp [Function2.apply, Functions.mulN]
  have d : Functions.subN.apply (some (n-k)) (some (P*((n-k)/P))) = some ((n-k)%P) := by
    have := Nat.mod_add_div (n-k) P
    have le : P*((n-k)/P) ≤ n-k := by omega
    simp [Function2.apply, Functions.subN, le]; omega
  rw [a, b, c, d, remainder per n hn]
  exact table _ (Nat.zero_le _) (Nat.mod_lt _ hP)

/-- One value from k on. -/
theorem constant {H : ℕ → Option β} {k : ℕ} (per : ∀ n, k ≤ n → H (n+1) = H n) {v : Option β} (hv : H k = v) : ∀ n, k ≤ n → True → H n = v := by
  intro n hn _
  rw [remainder per n hn, Nat.mod_one]; exact hv

end QSym.Recursion.Cycle
