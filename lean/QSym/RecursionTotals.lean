import QSym.RecursionBelow
import QSym.SummationComplement

/-! A recursion on the naturals that reads its values only in sums over all
arguments below, of terms that read it at the index alone, is a function of
these totals, which go on from one argument to the next by a recursion of their
own. -/

namespace QSym.Recursion
open Summation

/-- The solution of a recursion whose rows are a function `B` of the totals `T`
of its values, where these go on by `step`, by the recursion that goes on so. -/
theorem fixed_totals {α β : Type} [Zero β] {F : (ℕ → Option α) → Option (ℕ → Option α)} {H : (ℕ → Option β) → Option (ℕ → Option β)}
    (T : (ℕ → Option α) → ℕ → Option β) (B : (ℕ → Option β) → ℕ → Option α) (C : (ℕ → Option β) → Option ℕ → Option β)
    (step : ℕ → Option β → Option α → Option β)
    (hF : ∀ g, F g = some (B (T g))) (unfold : fixedValue (some F) = (fixedValue (some F)).bind F)
    (hH : ∀ s, H s = some (fun m => Value.mask (Functions.nonzeroN.apply (some m)) (C s (Functions.subN.apply (some m) (some 1)))))
    (again : fixedValue (some H) = (fixedValue (some H)).bind H)
    (cut : ∀ s m, Value.mask (Functions.nonzeroN.apply (some m)) (C (fun t => Binding.guardValue (Functions.ltN.apply (some t) (some m)) (s t)) (Functions.subN.apply (some m) (some 1))) =
      Value.mask (Functions.nonzeroN.apply (some m)) (C s (Functions.subN.apply (some m) (some 1))))
    (hT0 : ∀ g, T g 0 = some 0) (hT : ∀ g m, T g (m+1) = step m (T g m) (g m))
    (hC : ∀ s m, C s (some m) = step m (s m) (B s m)) :
    fixedValue (some F) = (fixedValue (some H)).bind (fun s => some (B s)) := by
  obtain ⟨f, hf⟩ : ∃ f, fixedValue (some F) = some f := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, fixedValue (some H) = some s := ⟨_, rfl⟩
  have ef : f = B (T f) := by
    have h := unfold; rw [hf] at h; exact Option.some.inj (h.trans (hF f))
  let R : (ℕ → Option β) → ℕ → Option β := fun s m => Value.mask (Functions.nonzeroN.apply (some m)) (C s (Functions.subN.apply (some m) (some 1)))
  have es : s = R s := by
    have h := again; rw [hs] at h; exact Option.some.inj (h.trans (hH s))
  have et : ∀ m, T f m = R (T f) m := by
    intro m
    cases m with
    | zero => rw [hT0]; simp [R, Function1.apply, Functions.nonzeroN, Value.mask]
    | succ m =>
      have e : R (T f) (m+1) = C (T f) (some m) := by
        simp [R, Function1.apply, Function2.apply, Functions.nonzeroN, Functions.subN, Value.mask]
      rw [e, hC, hT, ← ef]
  have same : ∀ m, s m = T f m := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      rw [et m, congrFun es m]
      refine (cut s m).symm.trans (Eq.trans ?_ (cut (T f) m))
      refine congrArg (fun g => R g m) (funext fun t => ?_)
      by_cases h : t < m
      · rw [ih t h]
      · have e : Functions.ltN.apply (some t) (some m) = some false := by simp [Function2.apply, Functions.ltN, h]
        rw [e]; rfl
  rw [hf, hs]
  show some f = some (B s)
  rw [show s = T f from funext same, ← ef]

namespace Totals

/-- Two terms are the same wherever they are at each argument, where they are
missing without one. -/
theorem at_argument {Γ : List Binding.Ty} {a : Binding.Ty} {x y : Binding.Expr (.scalar .natural :: Γ) a} (ξ : QSym.Env) (ρ : Binding.Env (.scalar .natural :: Γ))
    (missing : ∀ ρ' : Binding.Env Γ, x.eval ξ (Binding.Env.cons (a := .scalar .natural) none ρ') = y.eval ξ (Binding.Env.cons (a := .scalar .natural) none ρ'))
    (there : ∀ (v : ℕ) (ρ' : Binding.Env Γ), x.eval ξ (Binding.Env.cons (a := .scalar .natural) (some v) ρ') = y.eval ξ (Binding.Env.cons (a := .scalar .natural) (some v) ρ')) :
    x.eval ξ ρ = y.eval ξ ρ := by
  have e : ∀ z : Binding.Expr (.scalar .natural :: Γ) a, z.eval ξ ρ = z.eval ξ (Binding.Env.cons (a := .scalar .natural) (ρ .here) (fun v => ρ (.there v))) := by
    intro z
    apply congrArg (fun (env : Binding.Env (.scalar .natural :: Γ)) => z.eval ξ env)
    funext b w
    cases w <;> rfl
  rw [e x, e y]
  cases h : ρ (.here : Binding.Var (.scalar .natural :: Γ) (.scalar .natural)) with
  | none => exact missing _
  | some v => exact there v _

section
variable {β : Type} [AddCommMonoid β] [TopologicalSpace β] [T2Space β]

theorem sum_zero (x : ℕ → Option β) : rangeValue (some x) (some 0) = some 0 := by
  show finite (Finset.range 0) x = some 0
  simp [finite]

/-- One more term. -/
theorem sum_succ {add : Option β → Option β → Option β} (ha : add = Value.add) (x : ℕ → Option β) (m : ℕ) :
    rangeValue (some x) (some (m+1)) = add (rangeValue (some x) (some m)) (x m) := by
  subst ha
  show finite (Finset.range (m+1)) x = Value.add (finite (Finset.range m) x) (x m)
  rw [range_succ]
  cases finite (Finset.range m) x <;> cases x m <;> simp [Value.add]

private theorem less_at {m k : ℕ} (h : k ≤ m) : Functions.subN.apply (some m) (some k) = some (m-k) := by simp [Function2.apply, Functions.subN, h]

/-- A sum over what is below n whose terms are read from the other end. -/
theorem turned (t : Option ℕ → Option β) (n : Option ℕ) :
    rangeValue (some (fun j => t (some j))) n = rangeValue (some (fun k => t (Functions.subN.apply (Functions.subN.apply n (some 1)) (some k)))) n := by
  cases n with
  | none => rfl
  | some n =>
    refine (finite_reflected _ n).trans (finite_same fun j hj => ?_)
    have hj := Finset.mem_range.mp hj
    rw [less_at (show 1 ≤ n by omega), less_at (show j ≤ n-1 by omega)]

/-- So a series of terms that vanish outside. -/
theorem series_turned (weight : β → ℝ) (hw : weight 0 = 0) (t : Option ℕ → Option β) (n : Option ℕ)
    (h : ∀ j, t (some j) = Value.mask (Functions.ltN.apply (some j) n) (t (some j))) :
    value weight (some (fun j => t (some j))) = rangeValue (some (fun k => t (Functions.subN.apply (Functions.subN.apply n (some 1)) (some k)))) n :=
  (congrArg (fun f => value weight (some f)) (funext h)).trans ((range_convert weight hw _ n).trans (turned t n))

/-- And a series of terms that vanish at 0 and above n. -/
theorem series_turned_from (weight : β → ℝ) (hw : weight 0 = 0) (t : Option ℕ → Option β) (n : Option ℕ)
    (h : ∀ j, t (some j) = Value.mask (Value.and (Functions.leN.apply (some 1) (some j)) (Functions.leN.apply (some j) n)) (t (some j))) :
    value weight (some (fun j => t (some j))) = rangeValue (some (fun k => t (Functions.subN.apply n (some k)))) n := by
  cases n with
  | none => exact undefined_term weight _ 1 ((h 1).trans (by simp [Function2.apply, Functions.leN, Value.and, Value.mask]))
  | some n =>
    have zero : t (some 0) = some 0 := (h 0).trans (by simp [Function2.apply, Functions.leN, Value.and, Value.mask])
    have upto : ∀ j, t (some j) = Value.mask (Functions.leN.apply (some j) (some n)) (t (some j)) := by
      intro j
      cases j with
      | zero => rw [zero]; simp [Function2.apply, Functions.leN, Value.mask]
      | succ j => exact (h (j+1)).trans (by simp [Function2.apply, Functions.leN, Value.and, Value.mask])
    refine (congrArg (fun f => value weight (some f)) (funext upto)).trans ((range_convert_le weight hw _ (some n)).trans ?_)
    have e : Functions.addN.apply (some n) (some 1) = some (n+1) := by simp [Function2.apply, Functions.addN]
    rw [e]
    refine (finite_reflected _ (n+1)).trans ?_
    show finite (Finset.range (n+1)) _ = finite (Finset.range n) _
    rw [range_succ]
    have last : t (some (n+1-1-n)) = some 0 := by rw [show n+1-1-n = 0 by omega]; exact zero
    rw [last]
    have same : finite (Finset.range n) (fun j => t (some (n+1-1-j))) = finite (Finset.range n) (fun k => t (Functions.subN.apply (some n) (some k))) :=
      finite_same fun j hj => by have hj := Finset.mem_range.mp hj; rw [less_at (show j ≤ n by omega), show n+1-1-j = n-j by omega]
    rw [same]
    cases finite (Finset.range n) (fun k => t (Functions.subN.apply (some n) (some k))) <;> simp

/-- A sum over a range whose terms are, there, those of the total at its bound. -/
theorem of_sum {t : ℕ → Option β} {b : Option ℕ} {x : Option ℕ → ℕ → Option β}
    (h : ∀ k, Value.mask (Functions.ltN.apply (some k) b) (t k) = Value.mask (Functions.ltN.apply (some k) b) (x b k)) :
    rangeValue (some t) b = b.bind (fun m => rangeValue (some (x (some m))) (some m)) := by
  cases b with
  | none => rfl
  | some m => exact Below.range (fun k hk => by have e := h k; rw [hk] at e; exact e)

end

section
variable {β : Type} [Semiring β] [TopologicalSpace β] [T2Space β]

theorem finite_mul (a : β) (y : ℕ → Option β) (n : ℕ) :
    finite (Finset.range n) (fun k => Value.mul (some a) (y k)) = Value.mul (some a) (finite (Finset.range n) y) := by
  induction n with
  | zero => simp [finite, Value.mul]
  | succ n ih =>
    rw [range_succ, range_succ, ih]
    cases finite (Finset.range n) y <;> cases y n <;> simp [Value.mul, mul_add]

theorem finite_missing (y : ℕ → Option β) (n : ℕ) (h : y n = none) : finite (Finset.range (n+1)) y = none := by
  rw [range_succ, h]; cases finite (Finset.range n) y <;> rfl

/-- So one whose terms are those times a factor. -/
theorem of_product {mul : Option β → Option β → Option β} (hm : mul = Value.mul) {t : ℕ → Option β} {b : Option ℕ} {A : Option β} {x : Option ℕ → ℕ → Option β}
    (h : ∀ k, Value.mask (Functions.ltN.apply (some k) b) (t k) = Value.mask (Functions.ltN.apply (some k) b) (mul A (x b k))) :
    rangeValue (some t) b = Value.mask (Functions.nonzeroN.apply b) (mul A (b.bind (fun m => rangeValue (some (x (some m))) (some m)))) := by
  subst hm
  cases b with
  | none => rfl
  | some m =>
    have e : rangeValue (some t) (some m) = rangeValue (some (fun k => Value.mul A (x (some m) k))) (some m) :=
      Below.range (fun k hk => by have e := h k; rw [hk] at e; exact e)
    rw [e]
    cases m with
    | zero => rw [sum_zero]; simp [Function1.apply, Functions.nonzeroN, Value.mask]
    | succ m =>
      have n : Functions.nonzeroN.apply (some (m+1)) = some true := by simp [Function1.apply, Functions.nonzeroN]
      rw [n]
      show finite (Finset.range (m+1)) _ = Value.mul A (finite (Finset.range (m+1)) (x (some (m+1))))
      cases A with
      | none => rw [finite_missing _ _ rfl]; rfl
      | some a => exact finite_mul a _ _

/-- So one whose terms are times a weight that is, there, a factor times a
weight of the terms of the total. -/
theorem of_weights {mul : Option β → Option β → Option β} (hm : mul = Value.mul) {t w y : ℕ → Option β} {b : Option ℕ} {A C : Option β} {x : Option ℕ → ℕ → Option β}
    (h : ∀ k, Value.mask (Functions.ltN.apply (some k) b) (t k) = Value.mask (Functions.ltN.apply (some k) b) (mul A (mul (w k) (y k))))
    (hw : ∀ k, Value.mask (Functions.ltN.apply (some k) b) (w k) = Value.mask (Functions.ltN.apply (some k) b) (mul C (x b k))) :
    rangeValue (some t) b = Value.mask (Functions.nonzeroN.apply b) (mul (mul A C) (b.bind (fun m => rangeValue (some (fun k => mul (x (some m) k) (y k))) (some m)))) := by
  refine of_product hm (x := fun o k => mul (x o k) (y k)) (fun k => (h k).trans ?_)
  have e := hw k
  subst hm
  generalize Functions.ltN.apply (some k) b = p at *
  rcases p with _ | _ | _
  · rfl
  · rfl
  · show Value.mul A (Value.mul (w k) (y k)) = Value.mul (Value.mul A C) (Value.mul (x b k) (y k))
    have e : w k = Value.mul C (x b k) := e
    rw [e]; cases A <;> cases C <;> cases x b k <;> cases y k <;> simp [Value.mul, mul_assoc]

/-- One more term, where each is times a power at its distance from the last. -/
theorem weighted_succ {add mul : Option β → Option β → Option β} {pow : Option β → Option ℕ → Option β}
    (ha : add = Value.add) (hm : mul = Value.mul) (hp : ∀ a n, pow a (some n) = a.map (· ^ n)) (r : Option β) (x : ℕ → Option β) (m : ℕ) :
    rangeValue (some (fun k => mul (pow r (Functions.subN.apply (Functions.subN.apply (some (m+1)) (some 1)) (some k))) (x k))) (some (m+1)) =
      add (mul r (rangeValue (some (fun k => mul (pow r (Functions.subN.apply (Functions.subN.apply (some m) (some 1)) (some k))) (x k))) (some m))) (x m) := by
  subst ha hm
  have at_ : ∀ n k, k < n → pow r (Functions.subN.apply (Functions.subN.apply (some n) (some 1)) (some k)) = r.map (· ^ (n-1-k)) := by
    intro n k h
    have e : Functions.subN.apply (Functions.subN.apply (some n) (some 1)) (some k) = some (n-1-k) := by
      have h1 : 1 ≤ n := by omega
      have h2 : k ≤ n-1 := by omega
      simp [Function2.apply, Functions.subN, h1, h2]
    rw [e, hp]
  show finite (Finset.range (m+1)) _ = _
  rw [range_succ]
  cases r with
  | none =>
    have e : Value.mul (pow none (Functions.subN.apply (Functions.subN.apply (some (m+1)) (some 1)) (some m))) (x m) = none := by
      rw [at_ (m+1) m (by omega)]; rfl
    rw [e]
    simp [Value.add, Value.mul]
  | some a =>
    have e : finite (Finset.range m) (fun k => Value.mul (pow (some a) (Functions.subN.apply (Functions.subN.apply (some (m+1)) (some 1)) (some k))) (x k)) =
        finite (Finset.range m) (fun k => Value.mul (some a) (Value.mul (pow (some a) (Functions.subN.apply (Functions.subN.apply (some m) (some 1)) (some k))) (x k))) :=
      Below.range (n := some m) (fun k hk => by
        have hk : k < m := by simpa [Function2.apply, Functions.ltN] using hk
        rw [at_ (m+1) k (by omega), at_ m k hk]
        have p : m+1-1-k = (m-1-k)+1 := by omega
        rw [p]
        cases x k with
        | none => rfl
        | some y =>
          show some (a^(m-1-k+1) * y) = some (a * (a^(m-1-k) * y))
          rw [pow_succ', mul_assoc])
    have l : Value.mul (pow (some a) (Functions.subN.apply (Functions.subN.apply (some (m+1)) (some 1)) (some m))) (x m) = x m := by
      rw [at_ (m+1) m (by omega)]
      have p : m+1-1-m = 0 := by omega
      rw [p]; cases x m <;> simp [Value.mul]
    rw [e, l, finite_mul]
    show Option.bind (Value.mul (some a) (rangeValue (some _) (some m))) _ = Value.add (Value.mul (some a) (rangeValue (some _) (some m))) (x m)
    cases rangeValue (some (fun k => Value.mul (pow (some a) (Functions.subN.apply (Functions.subN.apply (some m) (some 1)) (some k))) (x k))) (some m) <;> cases x m <;> simp [Value.add, Value.mul]

end

theorem powN (a : Option ℕ) (n : ℕ) : Functions.powNN.apply a (some n) = a.map (· ^ n) := by cases a <;> simp [Function2.apply, Functions.powNN]
theorem powZ (a : Option ℤ) (n : ℕ) : Functions.powZN.apply a (some n) = a.map (· ^ n) := by cases a <;> simp [Function2.apply, Functions.powZN]
theorem powQ (a : Option ℚ) (n : ℕ) : Functions.powQN.apply a (some n) = a.map (· ^ n) := by cases a <;> simp [Function2.apply, Functions.powQN]
theorem powR (a : Option ℝ) (n : ℕ) : Functions.powRN.apply a (some n) = a.map (· ^ n) := by cases a <;> simp [Function2.apply, Functions.powRN]
theorem powC (a : Option ℂ) (n : ℕ) : Functions.powCN.apply a (some n) = a.map (· ^ n) := by cases a <;> simp [Function2.apply, Functions.powCN]

end Totals

end QSym.Recursion
