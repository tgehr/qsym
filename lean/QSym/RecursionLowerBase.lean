import QSym.RecursionPrefix

/-! Recursions on the naturals whose base cases `n ≤ c` past zero are what
their steps give there from the base values below them, as quicksort's
`if n ≤ 1 then 0`: they are the recursion with the base case at zero alone,
where its steps read the recursion only below the argument. -/

namespace QSym.Recursion

variable {β : Type}

/-- A recursion that reads its values only below its argument has a solution:
the approximants past an argument agree there. -/
theorem below_solution (G : (ℕ → Option β) → ℕ → Option β)
    (hG : ∀ n g g', (∀ k, k < n → g k = g' k) → G g n = G g' n) :
    ∃ h : ℕ → Option β, ∀ n, h n = G h n := by
  let F : (ℕ → Option β) → Option (ℕ → Option β) := fun g => some (G g)
  have step : ∀ j x, iterate F (j + 1) x = G (iterate F j) x := fun _ _ => rfl
  have stable : ∀ n j, n < j → iterate F j n = iterate F (n + 1) n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro j hj
      obtain ⟨j, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      rw [step j n, step n n]
      apply hG
      intro k hk
      rw [ih k hk j (by omega), ih k hk n hk]
  refine ⟨fun n => iterate F (n + 1) n, fun n => ?_⟩
  show iterate F (n + 1) n = G (fun k => iterate F (k + 1) k) n
  rw [step n n]
  apply hG
  intro k hk
  exact stable k n hk

/-- A recursion that is the base values `B` up to `c` and its step past `c`
is the recursion that is the base value at zero and the step past zero, where
the step reads the recursion only below the argument and gives the base values
at `0 < m ≤ c` from the base values below `m`. -/
theorem fixed_lower_base (F F' : (ℕ → Option β) → ℕ → Option β) (c : ℕ) (B : ℕ → Option β)
    (hF : ∀ f n, n ≤ c → F f n = B n)
    (hF' : ∀ f, F' f 0 = B 0)
    (hFF : ∀ f n, c < n → F f n = F' f n)
    (hbelow : ∀ n g g', (∀ k, k < n → g k = g' k) → F' g n = F' g' n)
    (hcheck : ∀ m, m < c → F' B (m + 1) = B (m + 1)) :
    fixedValue (some fun f => some (F f)) = fixedValue (some fun f => some (F' f)) := by
  obtain ⟨h, hh⟩ := below_solution F' hbelow
  have base : ∀ m, m ≤ c → h m = B m := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro hm
      rw [hh m]
      cases m with
      | zero => exact hF' h
      | succ m =>
        rw [hbelow (m + 1) h B (fun k hk => ih k hk (by omega))]
        exact hcheck m (by omega)
  have hFbelow : ∀ n g g', (∀ k, k < n → g k = g' k) → F g n = F g' n := by
    intro n g g' hgg
    by_cases hn : n ≤ c
    · rw [hF g n hn, hF g' n hn]
    · rw [hFF g n (by omega), hFF g' n (by omega)]
      exact hbelow n g g' hgg
  have hsol : ∀ n, h n = F h n := by
    intro n
    by_cases hn : n ≤ c
    · rw [hF h n hn]; exact base n hn
    · rw [hFF h n (by omega)]; exact hh n
  rw [fixed_below _ F (fun _ => rfl) hFbelow h hsol, fixed_below _ F' (fun _ => rfl) hbelow h hh]

/-- The sums below the argument read only the values below it. -/
theorem range_below [AddCommMonoid β] [TopologicalSpace β] [T2Space β] (n : ℕ) (g g' : ℕ → Option β)
    (hgg : ∀ k, k < n → g k = g' k) :
    Summation.rangeValue (some g) (some n) = Summation.rangeValue (some g') (some n) := by
  induction n with
  | zero => rw [Summation.range_zero _ rfl, Summation.range_zero _ rfl]
  | succ n ih =>
    show Summation.finite (Finset.range (n + 1)) g = Summation.finite (Finset.range (n + 1)) g'
    rw [Summation.range_succ, Summation.range_succ, hgg n (Nat.lt_succ_self n)]
    exact congrArg (fun s => s.bind (fun a => (g' n).map (fun b => a + b)))
      (ih (fun k hk => hgg k (Nat.lt_succ_of_lt hk)))

/-! The two branches of a body under a test, the step under its negation. -/

theorem lower_base_left {δ : Type} [AddZeroClass δ]
    (add : Option δ → Option δ → Option δ) (ha : ∀ x y, add x y = x.bind (fun x => y.map (fun y => x + y)))
    (mask : Option Bool → Option δ → Option δ) (hmt : ∀ x, mask (some true) x = x) (hmf : ∀ x, mask (some false) x = some 0)
    (neg : Option Bool → Option Bool) (hnt : neg (some true) = some false) (_hnf : neg (some false) = some true)
    (t : Option Bool) (r x : Option δ) (ht : t = some true) :
    add (mask (neg t) r) (mask t x) = x := by
  subst ht; rw [hnt, hmf, hmt, ha]; cases x <;> simp

theorem lower_step_left {δ : Type} [AddZeroClass δ]
    (add : Option δ → Option δ → Option δ) (ha : ∀ x y, add x y = x.bind (fun x => y.map (fun y => x + y)))
    (mask : Option Bool → Option δ → Option δ) (hmt : ∀ x, mask (some true) x = x) (hmf : ∀ x, mask (some false) x = some 0)
    (neg : Option Bool → Option Bool) (_hnt : neg (some true) = some false) (hnf : neg (some false) = some true)
    (t : Option Bool) (r x : Option δ) (ht : t = some false) :
    add (mask (neg t) r) (mask t x) = r := by
  subst ht; rw [hnf, hmf, hmt, ha]; cases r <;> simp

theorem lower_base_right {δ : Type} [AddZeroClass δ]
    (add : Option δ → Option δ → Option δ) (ha : ∀ x y, add x y = x.bind (fun x => y.map (fun y => x + y)))
    (mask : Option Bool → Option δ → Option δ) (hmt : ∀ x, mask (some true) x = x) (hmf : ∀ x, mask (some false) x = some 0)
    (neg : Option Bool → Option Bool) (hnt : neg (some true) = some false) (_hnf : neg (some false) = some true)
    (t : Option Bool) (r x : Option δ) (ht : t = some true) :
    add (mask t x) (mask (neg t) r) = x := by
  subst ht; rw [hnt, hmf, hmt, ha]; cases x <;> simp

theorem lower_step_right {δ : Type} [AddZeroClass δ]
    (add : Option δ → Option δ → Option δ) (ha : ∀ x y, add x y = x.bind (fun x => y.map (fun y => x + y)))
    (mask : Option Bool → Option δ → Option δ) (hmt : ∀ x, mask (some true) x = x) (hmf : ∀ x, mask (some false) x = some 0)
    (neg : Option Bool → Option Bool) (_hnt : neg (some true) = some false) (hnf : neg (some false) = some true)
    (t : Option Bool) (r x : Option δ) (ht : t = some false) :
    add (mask t x) (mask (neg t) r) = r := by
  subst ht; rw [hnf, hmf, hmt, ha]; cases r <;> simp

theorem lower_mask_on {δ : Type} [Zero δ] (mask : Option Bool → Option δ → Option δ)
    (hmt : ∀ x, mask (some true) x = x) (t : Option Bool) (r : Option δ) (ht : t = some true) :
    mask t r = r := by
  subst ht; exact hmt r

theorem lower_mask_off {δ : Type} [Zero δ] (mask : Option Bool → Option δ → Option δ)
    (hmf : ∀ x, mask (some false) x = some 0) (t : Option Bool) (r : Option δ) (ht : t = some false) :
    mask t r = some 0 := by
  subst ht; exact hmf r

theorem lower_mask_neg_on {δ : Type} [Zero δ] (mask : Option Bool → Option δ → Option δ)
    (hmt : ∀ x, mask (some true) x = x) (neg : Option Bool → Option Bool) (hnf : neg (some false) = some true)
    (t : Option Bool) (r : Option δ) (ht : t = some false) :
    mask (neg t) r = r := by
  subst ht; rw [hnf]; exact hmt r

theorem lower_mask_neg_off {δ : Type} [Zero δ] (mask : Option Bool → Option δ → Option δ)
    (hmf : ∀ x, mask (some false) x = some 0) (neg : Option Bool → Option Bool) (hnt : neg (some true) = some false)
    (t : Option Bool) (r : Option δ) (ht : t = some true) :
    mask (neg t) r = some 0 := by
  subst ht; rw [hnt]; exact hmf r

/-- The tests `n ≤ c` and `n < c + 1` of a base case. -/
theorem leN_true {n c : ℕ} (h : n ≤ c) : Functions.leN.apply (some n) (some c) = some true := by
  simp [Function2.apply, Functions.leN, h]

theorem leN_false {n c : ℕ} (h : c < n) : Functions.leN.apply (some n) (some c) = some false := by
  have h' : ¬ n ≤ c := by omega
  simp [Function2.apply, Functions.leN, h']

theorem ltN_true {n c : ℕ} (h : n ≤ c) : Functions.ltN.apply (some n) (some (c + 1)) = some true := by
  have h' : n < c + 1 := by omega
  simp [Function2.apply, Functions.ltN, h']

theorem ltN_false {n c : ℕ} (h : c < n) : Functions.ltN.apply (some n) (some (c + 1)) = some false := by
  have h' : ¬ n < c + 1 := by omega
  simp [Function2.apply, Functions.ltN, h']

/-- The tests `c + 1 ≤ n` and `c < n` of a step past the base cases. -/
theorem leN_ge_false {n c : ℕ} (h : n ≤ c) : Functions.leN.apply (some (c + 1)) (some n) = some false := by
  have h' : ¬ c + 1 ≤ n := by omega
  simp [Function2.apply, Functions.leN, h']

theorem leN_ge_true {n c : ℕ} (h : c < n) : Functions.leN.apply (some (c + 1)) (some n) = some true := by
  have h' : c + 1 ≤ n := by omega
  simp [Function2.apply, Functions.leN, h']

theorem ltN_gt_false {n c : ℕ} (h : n ≤ c) : Functions.ltN.apply (some c) (some n) = some false := by
  have h' : ¬ c < n := by omega
  simp [Function2.apply, Functions.ltN, h']

theorem ltN_gt_true {n c : ℕ} (h : c < n) : Functions.ltN.apply (some c) (some n) = some true := by
  simp [Function2.apply, Functions.ltN, h]

end QSym.Recursion

namespace QSym.Binding

variable {Γ : List Ty} {b : Ty}

/-- A recursion whose body is its base values `B` at `n ≤ c` and agrees past
`c` with another body that is the base value at zero, reads its recursion
through the sum of its values below the argument, and gives the base values at
`0 < m ≤ c` from the base values below `m`: the two recursions agree. -/
theorem fixed_lower_base_expr [AddCommMonoid b.denote] [TopologicalSpace b.denote] [T2Space b.denote]
    (body body' : Expr (.scalar .natural :: .arrow (.scalar .natural) b :: Γ) b)
    (row' : Expr (b :: .scalar .natural :: Γ) b)
    (base : Expr (.scalar .natural :: Γ) b)
    (ξ : QSym.Env) (ρ : Env Γ) (c : ℕ)
    (hF : ∀ f n, n ≤ c → body.eval ξ (Env.cons (some n) (Env.cons (some f) ρ)) = base.eval ξ (Env.cons (some n) ρ))
    (hF' : ∀ f, body'.eval ξ (Env.cons (some 0) (Env.cons (some f) ρ)) = base.eval ξ (Env.cons (some 0) ρ))
    (hFF : ∀ f n, c < n → body.eval ξ (Env.cons (some n) (Env.cons (some f) ρ)) =
      body'.eval ξ (Env.cons (some n) (Env.cons (some f) ρ)))
    (hbody' : ∀ f n, body'.eval ξ (Env.cons (some n) (Env.cons (some f) ρ)) =
      row'.eval ξ (Env.cons (Summation.rangeValue (some f) (some n)) (Env.cons (some n) ρ)))
    (hcheck : ∀ m, m < c → body'.eval ξ (Env.cons (some (m + 1))
        (Env.cons (some fun k => base.eval ξ (Env.cons (some k) ρ)) ρ)) =
      base.eval ξ (Env.cons (some (m + 1)) ρ)) :
    (Expr.unary (b := .arrow (.scalar .natural) b) Recursion.fixedValue (.lam (.lam body))).eval ξ ρ =
      (Expr.unary (b := .arrow (.scalar .natural) b) Recursion.fixedValue (.lam (.lam body'))).eval ξ ρ := by
  show Recursion.fixedValue (some fun f => some fun n => body.eval ξ (Env.cons (some n) (Env.cons (some f) ρ))) =
    Recursion.fixedValue (some fun f => some fun n => body'.eval ξ (Env.cons (some n) (Env.cons (some f) ρ)))
  exact Recursion.fixed_lower_base
    (fun f n => body.eval ξ (Env.cons (some n) (Env.cons (some f) ρ)))
    (fun f n => body'.eval ξ (Env.cons (some n) (Env.cons (some f) ρ)))
    c (fun k => base.eval ξ (Env.cons (some k) ρ)) hF hF' hFF
    (fun n g g' hgg => by
      show body'.eval ξ _ = body'.eval ξ _
      rw [hbody', hbody', Recursion.range_below n g g' hgg])
    hcheck

end QSym.Binding
