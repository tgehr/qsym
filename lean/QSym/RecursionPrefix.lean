import QSym.Recursion
import QSym.Summation
import QSym.Binding

/-! Recursions on the naturals whose unfolding at an argument reads the
recursion only below it, as through the sum of all its values below the
argument: their approximants settle at every argument on the solution of their
equation, and a recursion whose rows read its values only through that sum is
the row at the sum, where the sums solve a recursion of the first order. -/
namespace QSym.Recursion

variable {β : Type}

/-- A recursion on the naturals whose unfolding at each argument reads its
argument only below that argument settles, everywhere, on any solution of its
equation: the approximants past an argument agree with the solution there. -/
theorem fixed_below (F : (ℕ → Option β) → Option (ℕ → Option β))
    (G : (ℕ → Option β) → ℕ → Option β) (hF : ∀ g, F g = some (G g))
    (hG : ∀ n g g', (∀ k, k < n → g k = g' k) → G g n = G g' n)
    (h : ℕ → Option β) (hh : ∀ n, h n = G h n) :
    fixedValue (some F) = some h := by
  have key : ∀ n k, n < k → iterate F k n = h n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro k hk
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      show (F (iterate F j)).bind (fun g => g n) = h n
      rw [hF, Option.some_bind, hh n]
      exact hG n _ _ (fun m hm => ih m hm j (by omega))
  refine congrArg some (funext fun x => ?_)
  cases hx : h x with
  | some v => exact settle_eq_some (x + 1) (fun k hk => (key x k (by omega)).trans hx)
  | none =>
    apply settle_eq_none
    rintro ⟨v, N, hN⟩
    have e := (hN (max N (x + 1)) (le_max_left _ _)).symm.trans
      ((key x (max N (x + 1)) (by omega)).trans hx)
    exact Option.noConfusion e

/-- A recursion whose rows read its values only through the sum of all of
them below the argument, `f(n) = E(n, ∑_{k<n} f(k))`, is the row at any
solution of `S(0) = 0`, `S(n+1) = S(n) + E(n, S(n))`. -/
theorem fixed_prefix_of [AddCommMonoid β] [TopologicalSpace β] [T2Space β]
    (add : Option β → Option β → Option β)
    (ha : ∀ a b, add a b = a.bind (fun a => b.map (fun b => a + b)))
    (E : ℕ → Option β → Option β)
    (G : (ℕ → Option β) → ℕ → Option β)
    (hG : ∀ f n, G f n = E n (Summation.rangeValue (some f) (some n)))
    (h : ℕ → Option β) (h0 : h 0 = some 0) (hs : ∀ m, h (m + 1) = add (h m) (E m (h m))) :
    fixedValue (some fun f => some (G f)) = some (fun n => E n (h n)) := by
  have sums : ∀ n, Summation.rangeValue (some fun k => E k (h k)) (some n) = h n := fun n =>
    Summation.range_solution (fun k => E k (h k)) h add ha h0 hs (some n)
  have below : ∀ n (g g' : ℕ → Option β), (∀ k, k < n → g k = g' k) →
      Summation.rangeValue (some g) (some n) = Summation.rangeValue (some g') (some n) := by
    intro n g g' hgg
    induction n with
    | zero => rw [Summation.range_zero _ rfl, Summation.range_zero _ rfl]
    | succ n ih =>
      show Summation.finite (Finset.range (n + 1)) g = Summation.finite (Finset.range (n + 1)) g'
      rw [Summation.range_succ, Summation.range_succ, hgg n (Nat.lt_succ_self n)]
      exact congrArg (fun s => s.bind (fun a => (g' n).map (fun b => a + b)))
        (ih (fun k hk => hgg k (Nat.lt_succ_of_lt hk)))
  refine fixed_below _ G (fun _ => rfl) ?_ _ ?_
  · intro n g g' hgg
    rw [hG, hG, below n g g' hgg]
  · intro n
    rw [hG, sums]

/-- The same, where the sums solve `S(0) = 0`, `S(m+1) = S(m) + E(m, S(m))`. -/
theorem fixed_prefix [AddCommMonoid β] [TopologicalSpace β] [T2Space β]
    (add : Option β → Option β → Option β)
    (ha : ∀ a b, add a b = a.bind (fun a => b.map (fun b => a + b)))
    (E : ℕ → Option β → Option β)
    (G : (ℕ → Option β) → ℕ → Option β)
    (hG : ∀ f n, G f n = E n (Summation.rangeValue (some f) (some n)))
    (T : (ℕ → Option β) → ℕ → Option β)
    (hT0 : ∀ S, T S 0 = some 0)
    (hTs : ∀ S m, T S (m + 1) = add (S m) (E m (S m))) :
    fixedValue (some fun f => some (G f)) =
      (fixedValue (some fun S => some (T S))).map (fun S n => E n (S n)) := by
  let h : ℕ → Option β := fun n => Nat.rec (some 0) (fun m hm => add hm (E m hm)) n
  have h0 : h 0 = some 0 := rfl
  have hs : ∀ m, h (m + 1) = add (h m) (E m (h m)) := fun _ => rfl
  have hT : fixedValue (some fun S => some (T S)) = some h := by
    refine fixed_below _ T (fun _ => rfl) ?_ h ?_
    · intro n g g' hgg
      cases n with
      | zero => rw [hT0, hT0]
      | succ m => rw [hTs, hTs, hgg m (Nat.lt_succ_self m)]
    · intro n
      cases n with
      | zero => exact h0.trans (hT0 h).symm
      | succ m => exact (hs m).trans (hTs h m).symm
  rw [hT, Option.map_some']
  exact fixed_prefix_of add ha E G hG h h0 hs

/-- The same, where the sums up to the argument, `S'(m) = S(m+1)`, solve
`S'(0) = E(0, 0)`, `S'(m+1) = S'(m) + E(m+1, S'(m))`, and the sum below the
argument `P` is `0` at zero and `S'(n)` at `n+1`. -/
theorem fixed_prefix_upto [AddCommMonoid β] [TopologicalSpace β] [T2Space β]
    (add : Option β → Option β → Option β)
    (ha : ∀ a b, add a b = a.bind (fun a => b.map (fun b => a + b)))
    (E : ℕ → Option β → Option β)
    (G : (ℕ → Option β) → ℕ → Option β)
    (hG : ∀ f n, G f n = E n (Summation.rangeValue (some f) (some n)))
    (T : (ℕ → Option β) → ℕ → Option β)
    (hT0 : ∀ S, T S 0 = E 0 (some 0))
    (hTs : ∀ S m, T S (m + 1) = add (S m) (E (m + 1) (S m)))
    (P : (ℕ → Option β) → ℕ → Option β)
    (hP0 : ∀ S, P S 0 = some 0) (hPs : ∀ S m, P S (m + 1) = S m) :
    fixedValue (some fun f => some (G f)) =
      (fixedValue (some fun S => some (T S))).map (fun S n => E n (P S n)) := by
  have zero_left : ∀ x, add (some 0) x = x := by
    intro x; rw [ha]; cases x <;> simp
  let h' : ℕ → Option β := fun n => Nat.rec (E 0 (some 0)) (fun m hm => add hm (E (m + 1) hm)) n
  have hT : fixedValue (some fun S => some (T S)) = some h' := by
    refine fixed_below _ T (fun _ => rfl) ?_ h' ?_
    · intro n g g' hgg
      cases n with
      | zero => rw [hT0, hT0]
      | succ m => rw [hTs, hTs, hgg m (Nat.lt_succ_self m)]
    · intro n
      cases n with
      | zero => exact (hT0 h').symm
      | succ m => exact (hTs h' m).symm
  rw [hT, Option.map_some']
  refine fixed_prefix_of add ha E G hG (P h') (hP0 h') ?_
  intro m
  cases m with
  | zero =>
    rw [hPs, hP0, zero_left]
    rfl
  | succ m =>
    rw [hPs, hPs]

end QSym.Recursion

namespace QSym.Binding

variable {Γ : List Ty} {b : Ty}

/-- The test that a natural is zero, as the solvers write it, at zero. -/
theorem zero_test_zero : Value.not (Functions.nonzeroZ.apply (Functions.castNZ.apply (some 0))) = some true := by
  simp [Value.not, Function1.apply, Functions.nonzeroZ, Functions.castNZ]

/-- The row of a recursion on its sums, the sum at 0 and the argument at 1, read
in the body of the recursion, the argument at 0 and the recursion at 1, at the
sum `σ` of the values of the recursion below the argument. -/
def prefixSubstitution (σ : Expr (.scalar .natural :: .arrow (.scalar .natural) b :: Γ) b) :
    Substitution (b :: .scalar .natural :: Γ) (.scalar .natural :: .arrow (.scalar .natural) b :: Γ)
  | _, .here => σ
  | _, .there .here => .var .here
  | _, .there (.there v) => .var (.there (.there v))

/-- The row read at the argument, at 0, with the sum read from the recursion
on sums `S` there. -/
def resultSubstitution (S : Expr Γ (.arrow (.scalar .natural) b)) :
    Substitution (b :: .scalar .natural :: Γ) (.scalar .natural :: Γ)
  | _, .here => .app (S.rename Var.there) (.var .here)
  | _, .there .here => .var .here
  | _, .there (.there v) => .var (.there v)

/-- The row read in the recursion on sums, the argument at 0 and the sums at 1,
at the predecessor `pred` of the argument, with the sum there. -/
def stepSubstitution (pred : Expr (.scalar .natural :: .arrow (.scalar .natural) b :: Γ) (.scalar .natural)) :
    Substitution (b :: .scalar .natural :: Γ) (.scalar .natural :: .arrow (.scalar .natural) b :: Γ)
  | _, .here => .app (.var (.there .here)) pred
  | _, .there .here => pred
  | _, .there (.there v) => .var (.there (.there v))

theorem prefix_body (row : Expr (b :: .scalar .natural :: Γ) b)
    (σ : Expr (.scalar .natural :: .arrow (.scalar .natural) b :: Γ) b)
    (ξ : QSym.Env) (ρ : Env Γ) (n : ℕ) (f : ℕ → Option b.denote) :
    (row.subst (prefixSubstitution σ)).eval ξ (Env.cons (some n) (Env.cons (some f) ρ)) =
      row.eval ξ (Env.cons (σ.eval ξ (Env.cons (some n) (Env.cons (some f) ρ))) (Env.cons (some n) ρ)) := by
  rw [Expr.eval_subst]
  congr 1
  funext a v
  cases v with
  | here => simp only [prefixSubstitution, Env.cons]
  | there v =>
    cases v with
    | here => simp only [prefixSubstitution, Env.cons, Expr.eval]
    | there v => simp only [prefixSubstitution, Env.cons, Expr.eval]

theorem prefix_result (row : Expr (b :: .scalar .natural :: Γ) b) (S : Expr Γ (.arrow (.scalar .natural) b))
    (ξ : QSym.Env) (ρ : Env Γ) (n : ℕ) :
    (row.subst (resultSubstitution S)).eval ξ (Env.cons (some n) ρ) =
      row.eval ξ (Env.cons ((S.eval ξ ρ).bind (fun g => g n)) (Env.cons (some n) ρ)) := by
  rw [Expr.eval_subst]
  congr 1
  funext a v
  cases v with
  | here =>
    simp only [resultSubstitution, Env.cons, Expr.eval, Expr.eval_rename]
    rfl
  | there v =>
    cases v with
    | here => simp only [resultSubstitution, Env.cons, Expr.eval]
    | there v => simp only [resultSubstitution, Env.cons, Expr.eval]

theorem prefix_step (row : Expr (b :: .scalar .natural :: Γ) b)
    (pred : Expr (.scalar .natural :: .arrow (.scalar .natural) b :: Γ) (.scalar .natural))
    (ξ : QSym.Env) (ρ : Env Γ) (S : ℕ → Option b.denote) (m : ℕ)
    (hpred : pred.eval ξ (Env.cons (some (m + 1)) (Env.cons (some S) ρ)) = some m) :
    (row.subst (stepSubstitution pred)).eval ξ (Env.cons (some (m + 1)) (Env.cons (some S) ρ)) =
      row.eval ξ (Env.cons (S m) (Env.cons (some m) ρ)) := by
  rw [Expr.eval_subst]
  congr 1
  funext a v
  cases v with
  | here =>
    simp only [stepSubstitution, Env.cons, Expr.eval, hpred]
    rfl
  | there v =>
    cases v with
    | here => simp only [stepSubstitution, Env.cons, hpred]
    | there v => simp only [stepSubstitution, Env.cons, Expr.eval]

/-- A recursion whose rows read its values only through their sum `σ` below
the argument is its rows at the solution of the recursion on those sums, which
is `zero` where `isZero` holds and otherwise adds the row at the predecessor
`pred` to the sum there, written as the masks of the two branches. -/
theorem fixed_prefix_expr [AddCommMonoid b.denote] [TopologicalSpace b.denote] [T2Space b.denote]
    (add : Option b.denote → Option b.denote → Option b.denote)
    (ha : ∀ x y, add x y = x.bind (fun x => y.map (fun y => x + y)))
    (mask : Option Bool → Option b.denote → Option b.denote)
    (hmt : ∀ x, mask (some true) x = x) (hmf : ∀ x, mask (some false) x = some 0)
    (neg : Option Bool → Option Bool) (hnt : neg (some true) = some false) (hnf : neg (some false) = some true)
    (row : Expr (b :: .scalar .natural :: Γ) b)
    (σ : Expr (.scalar .natural :: .arrow (.scalar .natural) b :: Γ) b)
    (isZero : Expr (.scalar .natural :: .arrow (.scalar .natural) b :: Γ) (.scalar .bool))
    (zero : Expr (.scalar .natural :: .arrow (.scalar .natural) b :: Γ) b)
    (pred : Expr (.scalar .natural :: .arrow (.scalar .natural) b :: Γ) (.scalar .natural))
    (ξ : QSym.Env) (ρ : Env Γ)
    (hσ : ∀ f n, σ.eval ξ (Env.cons (some n) (Env.cons (some f) ρ)) = Summation.rangeValue (some f) (some n))
    (hz0 : ∀ S, isZero.eval ξ (Env.cons (some 0) (Env.cons (some S) ρ)) = some true)
    (hzs : ∀ S m, isZero.eval ξ (Env.cons (some (m + 1)) (Env.cons (some S) ρ)) = some false)
    (hzero : ∀ S, zero.eval ξ (Env.cons (some 0) (Env.cons (some S) ρ)) = some 0)
    (hpred : ∀ S m, pred.eval ξ (Env.cons (some (m + 1)) (Env.cons (some S) ρ)) = some m) :
    (Expr.unary Recursion.fixedValue (.lam (.lam (row.subst (prefixSubstitution σ))))).eval ξ ρ =
      (Expr.lam (row.subst (resultSubstitution
        (.unary Recursion.fixedValue (.lam (.lam (.binary add (.binary mask isZero zero)
          (.binary mask (.unary (b := .scalar .bool) neg isZero)
            (.binary add (.app (.var (.there .here)) pred) (row.subst (stepSubstitution pred))))))))))).eval ξ ρ := by
  let E : ℕ → Option b.denote → Option b.denote := fun n s => row.eval ξ (Env.cons s (Env.cons (some n) ρ))
  let T : (ℕ → Option b.denote) → ℕ → Option b.denote := fun S m =>
    (Expr.binary add (.binary mask isZero zero) (.binary mask (.unary (b := .scalar .bool) neg isZero)
      (.binary add (.app (.var (.there .here)) pred) (row.subst (stepSubstitution pred))))).eval ξ
      (Env.cons (some m) (Env.cons (some S) ρ))
  have zero_left : ∀ x, add (some 0) x = x := by
    intro x; rw [ha]; cases x <;> simp
  have main := Recursion.fixed_prefix add ha E
    (fun f n => (row.subst (prefixSubstitution σ)).eval ξ (Env.cons (some n) (Env.cons (some f) ρ)))
    (fun f n => (prefix_body row σ ξ ρ n f).trans (congrArg (fun s => E n s) (hσ f n))) T
    (fun S => by
      show add (mask (isZero.eval ξ _) (zero.eval ξ _)) (mask (neg (isZero.eval ξ _)) _) = some 0
      rw [hz0, hzero, hnt, hmt, hmf, zero_left])
    (fun S m => by
      show add (mask (isZero.eval ξ _) _) (mask (neg (isZero.eval ξ _))
        (add ((some S).bind (fun g => (pred.eval ξ _).bind g)) _)) = _
      rw [hzs, hnf, hmt, hmf, zero_left, hpred, prefix_step row pred ξ ρ S m (hpred S m)]
      rfl)
  show Recursion.fixedValue (some fun f => some fun n => _) = some fun n => _
  rw [main]
  obtain ⟨h, hh⟩ : ∃ h, Recursion.fixedValue (some fun S => some (T S)) = some h := ⟨_, rfl⟩
  rw [hh, Option.map_some']
  refine congrArg some (funext fun n => ?_)
  rw [prefix_result]
  show E n (h n) = row.eval ξ (Env.cons ((Recursion.fixedValue (some fun S => some (T S))).bind (fun g => g n)) _)
  rw [hh]
  rfl

/-- The row read in the recursion on the sums up to the argument, the argument
at 0 and the sums at 1, at zero with the sum zero. -/
def zeroSubstitution (zeroS : Expr (.scalar .natural :: .arrow (.scalar .natural) b :: Γ) b)
    (zeroN : Expr (.scalar .natural :: .arrow (.scalar .natural) b :: Γ) (.scalar .natural)) :
    Substitution (b :: .scalar .natural :: Γ) (.scalar .natural :: .arrow (.scalar .natural) b :: Γ)
  | _, .here => zeroS
  | _, .there .here => zeroN
  | _, .there (.there v) => .var (.there (.there v))

/-- The row read in the recursion on the sums up to the argument at the
argument, with the sum up to its predecessor `pred`. -/
def uptoStepSubstitution (pred : Expr (.scalar .natural :: .arrow (.scalar .natural) b :: Γ) (.scalar .natural)) :
    Substitution (b :: .scalar .natural :: Γ) (.scalar .natural :: .arrow (.scalar .natural) b :: Γ)
  | _, .here => .app (.var (.there .here)) pred
  | _, .there .here => .var .here
  | _, .there (.there v) => .var (.there (.there v))

/-- The row read at the argument, at 0, with the sum below it: zero where
`isZero` holds and otherwise the sums up to the predecessor `pred`, from `S`. -/
def uptoResultSubstitution (add : Option b.denote → Option b.denote → Option b.denote)
    (mask : Option Bool → Option b.denote → Option b.denote) (neg : Option Bool → Option Bool)
    (isZero : Expr (.scalar .natural :: Γ) (.scalar .bool)) (zero : Expr (.scalar .natural :: Γ) b)
    (pred : Expr (.scalar .natural :: Γ) (.scalar .natural)) (S : Expr Γ (.arrow (.scalar .natural) b)) :
    Substitution (b :: .scalar .natural :: Γ) (.scalar .natural :: Γ)
  | _, .here => .binary add (.binary mask isZero zero)
      (.binary mask (.unary (b := .scalar .bool) neg isZero) (.app (S.rename Var.there) pred))
  | _, .there .here => .var .here
  | _, .there (.there v) => .var (.there v)

theorem upto_zero (row : Expr (b :: .scalar .natural :: Γ) b)
    (zeroS : Expr (.scalar .natural :: .arrow (.scalar .natural) b :: Γ) b)
    (zeroN : Expr (.scalar .natural :: .arrow (.scalar .natural) b :: Γ) (.scalar .natural))
    (ξ : QSym.Env) (ρ : Env Γ) (S : ℕ → Option b.denote) (m : ℕ) (x : Option b.denote) (k : Option ℕ)
    (hS : zeroS.eval ξ (Env.cons (some m) (Env.cons (some S) ρ)) = x)
    (hN : zeroN.eval ξ (Env.cons (some m) (Env.cons (some S) ρ)) = k) :
    (row.subst (zeroSubstitution zeroS zeroN)).eval ξ (Env.cons (some m) (Env.cons (some S) ρ)) =
      row.eval ξ (Env.cons x (Env.cons k ρ)) := by
  rw [Expr.eval_subst]
  congr 1
  funext a v
  cases v with
  | here => simp only [zeroSubstitution, Env.cons, hS]
  | there v =>
    cases v with
    | here => simp only [zeroSubstitution, Env.cons, hN]
    | there v => simp only [zeroSubstitution, Env.cons, Expr.eval]

theorem upto_step (row : Expr (b :: .scalar .natural :: Γ) b)
    (pred : Expr (.scalar .natural :: .arrow (.scalar .natural) b :: Γ) (.scalar .natural))
    (ξ : QSym.Env) (ρ : Env Γ) (S : ℕ → Option b.denote) (m : ℕ)
    (hpred : pred.eval ξ (Env.cons (some (m + 1)) (Env.cons (some S) ρ)) = some m) :
    (row.subst (uptoStepSubstitution pred)).eval ξ (Env.cons (some (m + 1)) (Env.cons (some S) ρ)) =
      row.eval ξ (Env.cons (S m) (Env.cons (some (m + 1)) ρ)) := by
  rw [Expr.eval_subst]
  congr 1
  funext a v
  cases v with
  | here =>
    simp only [uptoStepSubstitution, Env.cons, Expr.eval, hpred]
    rfl
  | there v =>
    cases v with
    | here => simp only [uptoStepSubstitution, Env.cons, Expr.eval]
    | there v => simp only [uptoStepSubstitution, Env.cons, Expr.eval]

theorem upto_result (row : Expr (b :: .scalar .natural :: Γ) b)
    (add : Option b.denote → Option b.denote → Option b.denote)
    (mask : Option Bool → Option b.denote → Option b.denote) (neg : Option Bool → Option Bool)
    (isZero : Expr (.scalar .natural :: Γ) (.scalar .bool)) (zero : Expr (.scalar .natural :: Γ) b)
    (pred : Expr (.scalar .natural :: Γ) (.scalar .natural)) (S : Expr Γ (.arrow (.scalar .natural) b))
    (ξ : QSym.Env) (ρ : Env Γ) (n : ℕ) :
    (row.subst (uptoResultSubstitution add mask neg isZero zero pred S)).eval ξ (Env.cons (some n) ρ) =
      row.eval ξ (Env.cons (add (mask (isZero.eval ξ (Env.cons (some n) ρ)) (zero.eval ξ (Env.cons (some n) ρ)))
        (mask (neg (isZero.eval ξ (Env.cons (some n) ρ)))
          ((S.eval ξ ρ).bind (fun g => (pred.eval ξ (Env.cons (some n) ρ)).bind g)))) (Env.cons (some n) ρ)) := by
  rw [Expr.eval_subst]
  congr 1
  funext a v
  cases v with
  | here =>
    simp only [uptoResultSubstitution, Env.cons, Expr.eval, Expr.eval_rename]
  | there v =>
    cases v with
    | here => simp only [uptoResultSubstitution, Env.cons, Expr.eval]
    | there v => simp only [uptoResultSubstitution, Env.cons, Expr.eval]

/-- A recursion whose rows read its values only through their sum `σ` below
the argument is its rows at the sums below the argument, zero at zero and
otherwise the solution of the recursion on the sums up to the argument at the
predecessor; that recursion is the row at zero with the sum zero where `isZero`
holds, and otherwise adds the row at the argument to the sum up to the
predecessor `pred`, written as the masks of the two branches. -/
theorem fixed_prefix_upto_expr [AddCommMonoid b.denote] [TopologicalSpace b.denote] [T2Space b.denote]
    (add : Option b.denote → Option b.denote → Option b.denote)
    (ha : ∀ x y, add x y = x.bind (fun x => y.map (fun y => x + y)))
    (mask : Option Bool → Option b.denote → Option b.denote)
    (hmt : ∀ x, mask (some true) x = x) (hmf : ∀ x, mask (some false) x = some 0)
    (neg : Option Bool → Option Bool) (hnt : neg (some true) = some false) (hnf : neg (some false) = some true)
    (row : Expr (b :: .scalar .natural :: Γ) b)
    (σ : Expr (.scalar .natural :: .arrow (.scalar .natural) b :: Γ) b)
    (isZero : Expr (.scalar .natural :: .arrow (.scalar .natural) b :: Γ) (.scalar .bool))
    (zero : Expr (.scalar .natural :: .arrow (.scalar .natural) b :: Γ) b)
    (zeroN : Expr (.scalar .natural :: .arrow (.scalar .natural) b :: Γ) (.scalar .natural))
    (pred : Expr (.scalar .natural :: .arrow (.scalar .natural) b :: Γ) (.scalar .natural))
    (isZeroR : Expr (.scalar .natural :: Γ) (.scalar .bool)) (zeroR : Expr (.scalar .natural :: Γ) b)
    (predR : Expr (.scalar .natural :: Γ) (.scalar .natural))
    (ξ : QSym.Env) (ρ : Env Γ)
    (hσ : ∀ f n, σ.eval ξ (Env.cons (some n) (Env.cons (some f) ρ)) = Summation.rangeValue (some f) (some n))
    (hz0 : ∀ S, isZero.eval ξ (Env.cons (some 0) (Env.cons (some S) ρ)) = some true)
    (hzs : ∀ S m, isZero.eval ξ (Env.cons (some (m + 1)) (Env.cons (some S) ρ)) = some false)
    (hzero : ∀ S, zero.eval ξ (Env.cons (some 0) (Env.cons (some S) ρ)) = some 0)
    (hzeroN : ∀ S, zeroN.eval ξ (Env.cons (some 0) (Env.cons (some S) ρ)) = some 0)
    (hpred : ∀ S m, pred.eval ξ (Env.cons (some (m + 1)) (Env.cons (some S) ρ)) = some m)
    (hz0R : isZeroR.eval ξ (Env.cons (some 0) ρ) = some true)
    (hzsR : ∀ m, isZeroR.eval ξ (Env.cons (some (m + 1)) ρ) = some false)
    (hzeroR : zeroR.eval ξ (Env.cons (some 0) ρ) = some 0)
    (hpredR : ∀ m, predR.eval ξ (Env.cons (some (m + 1)) ρ) = some m) :
    (Expr.unary Recursion.fixedValue (.lam (.lam (row.subst (prefixSubstitution σ))))).eval ξ ρ =
      (Expr.lam (row.subst (uptoResultSubstitution add mask neg isZeroR zeroR predR
        (.unary Recursion.fixedValue (.lam (.lam (.binary add (.binary mask isZero (row.subst (zeroSubstitution zero zeroN)))
          (.binary mask (.unary (b := .scalar .bool) neg isZero)
            (.binary add (.app (.var (.there .here)) pred) (row.subst (uptoStepSubstitution pred))))))))))).eval ξ ρ := by
  let E : ℕ → Option b.denote → Option b.denote := fun n s => row.eval ξ (Env.cons s (Env.cons (some n) ρ))
  let T : (ℕ → Option b.denote) → ℕ → Option b.denote := fun S m =>
    (Expr.binary add (.binary mask isZero (row.subst (zeroSubstitution zero zeroN)))
      (.binary mask (.unary (b := .scalar .bool) neg isZero)
        (.binary add (.app (.var (.there .here)) pred) (row.subst (uptoStepSubstitution pred))))).eval ξ
      (Env.cons (some m) (Env.cons (some S) ρ))
  let P : (ℕ → Option b.denote) → ℕ → Option b.denote := fun S n =>
    add (mask (isZeroR.eval ξ (Env.cons (some n) ρ)) (zeroR.eval ξ (Env.cons (some n) ρ)))
      (mask (neg (isZeroR.eval ξ (Env.cons (some n) ρ))) ((predR.eval ξ (Env.cons (some n) ρ)).bind S))
  have zero_left : ∀ x, add (some 0) x = x := by
    intro x; rw [ha]; cases x <;> simp
  have zero_right : ∀ x, add x (some 0) = x := by
    intro x; rw [ha]; cases x <;> simp
  have main := Recursion.fixed_prefix_upto add ha E
    (fun f n => (row.subst (prefixSubstitution σ)).eval ξ (Env.cons (some n) (Env.cons (some f) ρ)))
    (fun f n => (prefix_body row σ ξ ρ n f).trans (congrArg (fun s => E n s) (hσ f n))) T
    (fun S => by
      show add (mask (isZero.eval ξ _) ((row.subst (zeroSubstitution zero zeroN)).eval ξ _))
        (mask (neg (isZero.eval ξ _)) _) = _
      rw [hz0, hnt, hmt, hmf, zero_right, upto_zero row zero zeroN ξ ρ S 0 (some 0) (some 0) (hzero S) (hzeroN S)])
    (fun S m => by
      show add (mask (isZero.eval ξ _) _) (mask (neg (isZero.eval ξ _))
        (add ((some S).bind (fun g => (pred.eval ξ _).bind g)) _)) = _
      rw [hzs, hnf, hmt, hmf, zero_left, hpred, upto_step row pred ξ ρ S m (hpred S m)]
      rfl)
    P
    (fun S => by
      show add (mask (isZeroR.eval ξ _) (zeroR.eval ξ _)) (mask (neg (isZeroR.eval ξ _)) _) = some 0
      rw [hz0R, hnt, hmt, hmf, hzeroR, zero_left])
    (fun S m => by
      show add (mask (isZeroR.eval ξ _) _) (mask (neg (isZeroR.eval ξ _)) ((predR.eval ξ _).bind S)) = S m
      rw [hzsR, hnf, hmt, hmf, zero_left, hpredR]
      rfl)
  show Recursion.fixedValue (some fun f => some fun n => _) = some fun n => _
  rw [main]
  obtain ⟨h, hh⟩ : ∃ h, Recursion.fixedValue (some fun S => some (T S)) = some h := ⟨_, rfl⟩
  rw [hh, Option.map_some']
  refine congrArg some (funext fun n => ?_)
  rw [upto_result]
  show E n (P h n) = row.eval ξ (Env.cons (add _ (mask _
    ((Recursion.fixedValue (some fun S => some (T S))).bind (fun g => (predR.eval ξ _).bind g)))) _)
  rw [hh]
  rfl

end QSym.Binding
