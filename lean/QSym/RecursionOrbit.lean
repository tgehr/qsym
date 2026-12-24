import QSym.RecursionExit

/-! A recursion whose rows return a value or read it at one other argument, as
at x-1 for real x above a bound: the number of the calls from an argument and
the argument at which they end give the value, by the recursion on this number
that starts with the value returned there and takes the steps back. -/

namespace QSym.Recursion
variable {α β γ : Type}

/-- The number of calls until a row returns. -/
def Counts (T : α → Option Bool) (U : α → Option α) (K : α → Option ℕ) : Prop :=
  ∀ s, K s = Binding.conditionalValue (T s) (some 0) ((U s).bind fun t => (K t).map (· + 1))

/-- The argument at which it returns. -/
def Ends (T : α → Option Bool) (U : α → Option α) (E : α → Option α) : Prop :=
  ∀ s, E s = Binding.conditionalValue (T s) (some s) ((U s).bind E)

theorem settle_eventually {s : ℕ → Option β} {w : Option β} (N : ℕ) (h : ∀ n, N ≤ n → s n = w) : settle s = w := by
  cases w with
  | some v => exact settle_eq_some N h
  | none =>
    refine settle_eq_none ?_
    rintro ⟨v, M, hM⟩
    exact Option.noConfusion ((h (max N M) (le_max_left _ _)).symm.trans (hM (max N M) (le_max_right _ _)))

/-- The values of the recursion on the number of calls. -/
def countdown (b : Option β) (r : Option β → ℕ → Option β) : ℕ → Option β
  | 0 => b
  | n+1 => r (countdown b r n) (n+1)

theorem countdown_value {g : (ℕ → Option β) → Option (ℕ → Option β)} {b : Option β} {r : Option β → ℕ → Option β}
    (hg : ∀ k, g k = some (fun n => Binding.conditionalValue (Value.not (Functions.nonzeroZ.apply (Functions.castNZ.apply (some n)))) b
      (r ((Functions.subN.apply (some n) (some 1)).bind k) n))) (n : ℕ) :
    ((fixedValue (some g)).bind fun v => v n) = countdown b r n := by
  have row : ∀ N m, iterate g (N+1) m = Binding.conditionalValue (Value.not (Functions.nonzeroZ.apply (Functions.castNZ.apply (some m)))) b
      (r ((Functions.subN.apply (some m) (some 1)).bind (iterate g N)) m) := fun N m => by
    show (g (iterate g N)).bind (fun k => k m) = _
    rw [hg]; rfl
  have all : ∀ N m, m < N → iterate g N m = countdown b r m := by
    intro N
    induction N with
    | zero => exact fun m h => absurd h (Nat.not_lt_zero m)
    | succ N ih =>
      intro m h
      rw [row]
      cases m with
      | zero => simp [Value.not, Functions.nonzeroZ, Functions.castNZ, Function1.apply, Binding.conditionalValue, countdown]
      | succ m =>
        have z : Value.not (Functions.nonzeroZ.apply (Functions.castNZ.apply (some (m+1)))) = some false := by
          simp [Value.not, Functions.nonzeroZ, Functions.castNZ, Function1.apply]; omega
        have one : Functions.subN.apply (some (m+1)) (some 1) = some m := by simp [Functions.subN, Function2.apply]
        rw [z, one]
        show r (iterate g N m) (m+1) = _
        rw [ih m (Nat.lt_of_succ_lt_succ h)]; rfl
  exact settle_eventually (n+1) fun N h => all N n h

/-- A row whose test and whose argument of the call are written otherwise. -/
theorem orbit_row {p p' : Option Bool} {b : Option β} {S : Option β → Option α → Option β} {u u' : Option α} {k : α → Option β} {s : Option α}
    (hp : p = p') (hu : u = u') :
    Binding.conditionalValue p b (S (u.bind k) s) = Binding.conditionalValue p' b (S (u'.bind k) s) := by
  subst hp hu; rfl

theorem choice_swapped (p : Option Bool) (x y : Option β) : Binding.conditionalValue p x y = Binding.conditionalValue (Value.not p) y x := by
  rcases p with _ | _ | _ <;> rfl

/-- The recursion by the number of its calls and the argument at which they end:
`B` is what a row returns, `S` what one makes of the value that it calls, and
`P` the argument from which that number of calls ends at the given one. -/
theorem fixed_orbit {f : (α → Option β) → Option (α → Option β)} {g : α → (ℕ → Option β) → Option (ℕ → Option β)}
    {T : α → Option Bool} {B : Option α → Option β} {U : α → Option α} {S : Option β → Option α → Option β}
    {K : α → Option ℕ} {E : α → Option α} {P : Option α → Option ℕ → Option α}
    (hf : ∀ k, f k = some (fun s => Binding.conditionalValue (T s) (B (some s)) (S ((U s).bind k) (some s))))
    (hg : ∀ y k, g y k = some (fun n => Binding.conditionalValue (Value.not (Functions.nonzeroZ.apply (Functions.castNZ.apply (some n)))) (B (some y))
      (S ((Functions.subN.apply (some n) (some 1)).bind k) (P (some y) (some n)))))
    (strict : ∀ s, S none (some s) = none) (hK : Counts T U K) (hE : Ends T U E)
    (path : ∀ s y n, E s = some y → K s = some (n+1) → P (some y) (some (n+1)) = some s) :
    fixedValue (some f) = some (fun s => ((E s).bind fun y => fixedValue (some (g y))).bind fun v => (K s).bind v) := by
  have row : ∀ N s, iterate f (N+1) s = Binding.conditionalValue (T s) (B (some s)) (S ((U s).bind (iterate f N)) (some s)) := fun N s => by
    show (f (iterate f N)).bind (fun k => k s) = _
    rw [hf]; rfl
  let W : α → ℕ → Option β := fun y => countdown (B (some y)) (fun w n => S w (P (some y) (some n)))
  have ended : ∀ n s, K s = some n → ∃ y, E s = some y ∧ ∀ N, n < N → iterate f N s = W y n := by
    intro n
    induction n with
    | zero =>
      intro s hs
      have k := (hK s).symm.trans hs
      rcases ht : T s with _ | _ | _
      · rw [ht] at k; exact Option.noConfusion k
      · rw [ht] at k
        have k' : ((U s).bind fun t => (K t).map (· + 1)) = some 0 := k
        cases hu : U s with
        | none => rw [hu] at k'; exact Option.noConfusion k'
        | some t =>
          rw [hu] at k'
          cases hk : K t with
          | none => rw [Option.some_bind, hk] at k'; exact Option.noConfusion k'
          | some m => rw [Option.some_bind, hk] at k'; exact absurd (Option.some.inj k') (Nat.succ_ne_zero m)
      · refine ⟨s, by rw [hE s, ht]; rfl, fun N h => ?_⟩
        cases N with
        | zero => exact absurd h (Nat.lt_irrefl 0)
        | succ N => rw [row, ht]; rfl
    | succ n ih =>
      intro s hs
      have k := (hK s).symm.trans hs
      rcases ht : T s with _ | _ | _
      · rw [ht] at k; exact Option.noConfusion k
      · rw [ht] at k
        have k' : ((U s).bind fun t => (K t).map (· + 1)) = some (n+1) := k
        cases hu : U s with
        | none => rw [hu] at k'; exact Option.noConfusion k'
        | some t =>
          rw [hu] at k'
          cases hk : K t with
          | none => rw [Option.some_bind, hk] at k'; exact Option.noConfusion k'
          | some m =>
            rw [Option.some_bind, hk] at k'
            have e : m = n := Nat.succ.inj (Option.some.inj k')
            subst e
            obtain ⟨y, hy, there⟩ := ih t hk
            have he : E s = some y := by rw [hE s, ht, hu]; exact hy
            refine ⟨y, he, fun N h => ?_⟩
            cases N with
            | zero => exact absurd h (Nat.not_lt_zero _)
            | succ N =>
              rw [row, ht, hu]
              show S (iterate f N t) (some s) = S (W y m) (P (some y) (some (m+1)))
              rw [there N (Nat.lt_of_succ_lt_succ h), path s y m he hs]
      · rw [ht] at k; exact absurd (Option.some.inj k) (Nat.succ_ne_zero n).symm
  have never : ∀ N s, K s = none → iterate f N s = none := by
    intro N
    induction N with
    | zero => exact fun _ _ => rfl
    | succ N ih =>
      intro s hs
      have k := (hK s).symm.trans hs
      rw [row]
      rcases ht : T s with _ | _ | _
      · rfl
      · rw [ht] at k
        have k' : ((U s).bind fun t => (K t).map (· + 1)) = none := k
        have miss : (U s).bind (iterate f N) = none := by
          cases hu : U s with
          | none => rfl
          | some t =>
            rw [hu] at k'
            cases hk : K t with
            | none => exact ih t hk
            | some m => rw [Option.some_bind, hk] at k'; exact Option.noConfusion k'
        show S ((U s).bind (iterate f N)) (some s) = none
        rw [miss]; exact strict s
      · rw [ht] at k; exact Option.noConfusion k
  refine congrArg some (funext fun s => ?_)
  show settle (fun n => iterate f n s) = _
  cases hk : K s with
  | none =>
    rw [settle_eventually 0 fun N _ => never N s hk]
    cases (E s).bind fun y => fixedValue (some (g y)) <;> rfl
  | some n =>
    obtain ⟨y, hy, there⟩ := ended n s hk
    rw [settle_eventually (n+1) fun N h => there N h, hy]
    exact (countdown_value (hg y) n).symm

/-- A natural number among the reals. -/
noncomputable abbrev realOf (n : Option ℕ) : Option ℝ := Functions.castQR.apply (Functions.castZQ.apply (Functions.castNZ.apply n))
noncomputable abbrev rationalOf (n : Option ℕ) : Option ℚ := Functions.castZQ.apply (Functions.castNZ.apply n)

private theorem realOf_some (n : ℕ) : realOf (some n) = some (n : ℝ) := by
  simp [realOf, Functions.castQR, Functions.castZQ, Functions.castNZ, Function1.apply]
private theorem rationalOf_some (n : ℕ) : rationalOf (some n) = some (n : ℚ) := by
  simp [rationalOf, Functions.castZQ, Functions.castNZ, Function1.apply]
private theorem realOf_none : realOf none = none := rfl
private theorem rationalOf_none : rationalOf none = none := rfl

private theorem floor_int (z : ℤ) : ⌊((z : ℤ) : ℝ)⌋₊ = z.toNat := by rw [← Int.floor_toNat, Int.floor_intCast]
private theorem ceil_falls {w : ℝ} (h : 0 < w) : ⌊((⌈w⌉ : ℤ) : ℝ)⌋₊ = ⌊((⌈w-1⌉ : ℤ) : ℝ)⌋₊ + 1 := by
  rw [floor_int, floor_int, Int.ceil_sub_one]
  have : 0 < ⌈w⌉ := Int.ceil_pos.mpr h
  omega
private theorem ceil_stays {w : ℝ} (h : w ≤ 0) : ⌊((⌈w⌉ : ℤ) : ℝ)⌋₊ = 0 := by
  rw [floor_int]
  have : ⌈w⌉ ≤ 0 := Int.ceil_le.mpr (by exact_mod_cast h)
  omega
private theorem floor_falls {w : ℝ} (h : 0 ≤ w) : ⌊w+1⌋₊ = ⌊w-1+1⌋₊ + 1 := by
  rw [Nat.floor_add_one h, sub_add_cancel]
private theorem floor_stays {w : ℝ} (h : w < 0) : ⌊w+1⌋₊ = 0 := Nat.floor_eq_zero.mpr (by linarith)

/-- The argument at which the steps by `e` end, and the one before `n` of them. -/
theorem real_ends {T : ℝ → Option Bool} {K : ℝ → Option ℕ} {e : Option ℝ} {e' : ℝ} (he : e = some e')
    (hK : Counts T (fun s => Value.add (some s) e) K) :
    Ends T (fun s => Value.add (some s) e) (fun s => Value.add (some s) (Value.mul e (realOf (K s)))) := by
  subst he
  intro s
  show Value.add (some s) (Value.mul (some e') (realOf (K s))) = _
  rw [hK s]
  rcases T s with _ | _ | _
  · rfl
  · show Value.add (some s) (Value.mul (some e') (realOf ((K (s+e')).map (· + 1)))) = Value.add (some (s+e')) (Value.mul (some e') (realOf (K (s+e'))))
    cases K (s+e') with
    | none => rfl
    | some m =>
      show Value.add (some s) (Value.mul (some e') (realOf (some (m+1)))) = _
      rw [realOf_some, realOf_some]
      show some (s + e' * ((m+1 : ℕ) : ℝ)) = some (s + e' + e' * (m : ℝ))
      push_cast; congr 1; ring
  · show Value.add (some s) (Value.mul (some e') (realOf (some 0))) = some s
    rw [realOf_some]
    show some (s + e' * ((0 : ℕ) : ℝ)) = some s
    simp

theorem real_path {K : ℝ → Option ℕ} {e d : Option ℝ} {a : ℚ} (he : e = some ((-a : ℚ) : ℝ)) (hd : d = some ((a : ℚ) : ℝ)) (s y : ℝ) (n : ℕ)
    (hy : Value.add (some s) (Value.mul e (realOf (K s))) = some y) (hk : K s = some (n+1)) :
    Value.add (some y) (Value.mul d (realOf (some (n+1)))) = some s := by
  subst he hd
  rw [hk, realOf_some] at hy
  have h : s + ((-a : ℚ) : ℝ) * ((n+1 : ℕ) : ℝ) = y := Option.some.inj hy
  rw [realOf_some, ← h]
  show some (s + ((-a : ℚ) : ℝ) * ((n+1 : ℕ) : ℝ) + ((a : ℚ) : ℝ) * ((n+1 : ℕ) : ℝ)) = some s
  push_cast; congr 1; ring

/-- The comparisons with the bound, by the number of steps to it. -/
theorem real_down_le {m q z : Option ℝ} {b : ℚ} (hm : m = some ((-1 : ℚ) : ℝ)) (hq : q = some ((b : ℚ) : ℝ)) (hz : z = some ((0 : ℚ) : ℝ))
    (h : 0 < b) (c : Option ℝ) (s : ℝ) : Value.le (some s) c = Value.le (Value.mul (Value.add (some s) (Value.mul m c)) q) z := by
  subst hm hq hz
  cases c with
  | none => rfl
  | some c =>
    have h' : (0 : ℝ) < b := by exact_mod_cast h
    show some (decide (s ≤ c)) = some (decide ((s + ((-1 : ℚ) : ℝ) * c) * (b : ℝ) ≤ ((0 : ℚ) : ℝ)))
    congr 1; rw [decide_eq_decide]; push_cast
    constructor
    · intro l; nlinarith
    · intro l; by_contra g; nlinarith [mul_pos (sub_pos.mpr (not_le.mp g)) h']

theorem real_down_lt {m q z : Option ℝ} {b : ℚ} (hm : m = some ((-1 : ℚ) : ℝ)) (hq : q = some ((b : ℚ) : ℝ)) (hz : z = some ((0 : ℚ) : ℝ))
    (h : 0 < b) (c : Option ℝ) (s : ℝ) : Value.lt (some s) c = Value.lt (Value.mul (Value.add (some s) (Value.mul m c)) q) z := by
  subst hm hq hz
  cases c with
  | none => rfl
  | some c =>
    have h' : (0 : ℝ) < b := by exact_mod_cast h
    show some (decide (s < c)) = some (decide ((s + ((-1 : ℚ) : ℝ) * c) * (b : ℝ) < ((0 : ℚ) : ℝ)))
    congr 1; rw [decide_eq_decide]; push_cast
    constructor
    · intro l; nlinarith [mul_pos (sub_pos.mpr l) h']
    · intro l; by_contra g; nlinarith [mul_nonneg (sub_nonneg.mpr (not_lt.mp g)) h'.le]

theorem real_up_le {m q z : Option ℝ} {b : ℚ} (hm : m = some ((-1 : ℚ) : ℝ)) (hq : q = some ((b : ℚ) : ℝ)) (hz : z = some ((0 : ℚ) : ℝ))
    (h : b < 0) (c : Option ℝ) (s : ℝ) : Value.le c (some s) = Value.le (Value.mul (Value.add (some s) (Value.mul m c)) q) z := by
  subst hm hq hz
  cases c with
  | none => rfl
  | some c =>
    have h' : (b : ℝ) < 0 := by exact_mod_cast h
    show some (decide (c ≤ s)) = some (decide ((s + ((-1 : ℚ) : ℝ) * c) * (b : ℝ) ≤ ((0 : ℚ) : ℝ)))
    congr 1; rw [decide_eq_decide]; push_cast
    constructor
    · intro l; nlinarith [mul_nonneg (sub_nonneg.mpr l) (neg_nonneg.mpr h'.le)]
    · intro l; by_contra g; nlinarith [mul_pos (sub_pos.mpr (not_le.mp g)) (neg_pos.mpr h')]

theorem real_up_lt {m q z : Option ℝ} {b : ℚ} (hm : m = some ((-1 : ℚ) : ℝ)) (hq : q = some ((b : ℚ) : ℝ)) (hz : z = some ((0 : ℚ) : ℝ))
    (h : b < 0) (c : Option ℝ) (s : ℝ) : Value.lt c (some s) = Value.lt (Value.mul (Value.add (some s) (Value.mul m c)) q) z := by
  subst hm hq hz
  cases c with
  | none => rfl
  | some c =>
    have h' : (b : ℝ) < 0 := by exact_mod_cast h
    show some (decide (c < s)) = some (decide ((s + ((-1 : ℚ) : ℝ) * c) * (b : ℝ) < ((0 : ℚ) : ℝ)))
    congr 1; rw [decide_eq_decide]; push_cast
    constructor
    · intro l; nlinarith [mul_pos (sub_pos.mpr l) (neg_pos.mpr h')]
    · intro l; by_contra g; nlinarith [mul_nonneg (sub_nonneg.mpr (not_lt.mp g)) (neg_nonneg.mpr h'.le)]

private theorem rational_z (s c b : ℚ) : Functions.mulQ.apply (Functions.addQ.apply (some s) (Functions.mulQ.apply (some (-1)) (some c))) (some b) =
    some ((s + -1 * c) * b) := by simp [Functions.mulQ, Functions.addQ, Function2.apply]
private theorem leQ_some (x y : ℚ) : Functions.leQ.apply (some x) (some y) = some (decide (x ≤ y)) := by simp [Functions.leQ, Function2.apply]
private theorem ltQ_some (x y : ℚ) : Functions.ltQ.apply (some x) (some y) = some (decide (x < y)) := by simp [Functions.ltQ, Function2.apply]

theorem rational_down_le {m q z : Option ℚ} {b : ℚ} (hm : m = some (-1)) (hq : q = some b) (hz : z = some 0)
    (h : 0 < b) (c : Option ℚ) (s : ℚ) :
    Functions.leQ.apply (some s) c = Functions.leQ.apply (Functions.mulQ.apply (Functions.addQ.apply (some s) (Functions.mulQ.apply m c)) q) z := by
  subst hm hq hz
  cases c with
  | none => rfl
  | some c =>
    rw [rational_z, leQ_some, leQ_some, Option.some_inj, decide_eq_decide]
    constructor
    · intro l; nlinarith
    · intro l; by_contra g; nlinarith [mul_pos (sub_pos.mpr (not_le.mp g)) h]

theorem rational_down_lt {m q z : Option ℚ} {b : ℚ} (hm : m = some (-1)) (hq : q = some b) (hz : z = some 0)
    (h : 0 < b) (c : Option ℚ) (s : ℚ) :
    Functions.ltQ.apply (some s) c = Functions.ltQ.apply (Functions.mulQ.apply (Functions.addQ.apply (some s) (Functions.mulQ.apply m c)) q) z := by
  subst hm hq hz
  cases c with
  | none => rfl
  | some c =>
    rw [rational_z, ltQ_some, ltQ_some, Option.some_inj, decide_eq_decide]
    constructor
    · intro l; nlinarith [mul_pos (sub_pos.mpr l) h]
    · intro l; by_contra g; nlinarith [mul_nonneg (sub_nonneg.mpr (not_lt.mp g)) h.le]

theorem rational_up_le {m q z : Option ℚ} {b : ℚ} (hm : m = some (-1)) (hq : q = some b) (hz : z = some 0)
    (h : b < 0) (c : Option ℚ) (s : ℚ) :
    Functions.leQ.apply c (some s) = Functions.leQ.apply (Functions.mulQ.apply (Functions.addQ.apply (some s) (Functions.mulQ.apply m c)) q) z := by
  subst hm hq hz
  cases c with
  | none => rfl
  | some c =>
    rw [rational_z, leQ_some, leQ_some, Option.some_inj, decide_eq_decide]
    constructor
    · intro l; nlinarith [mul_nonneg (sub_nonneg.mpr l) (neg_nonneg.mpr h.le)]
    · intro l; by_contra g; nlinarith [mul_pos (sub_pos.mpr (not_le.mp g)) (neg_pos.mpr h)]

theorem rational_up_lt {m q z : Option ℚ} {b : ℚ} (hm : m = some (-1)) (hq : q = some b) (hz : z = some 0)
    (h : b < 0) (c : Option ℚ) (s : ℚ) :
    Functions.ltQ.apply c (some s) = Functions.ltQ.apply (Functions.mulQ.apply (Functions.addQ.apply (some s) (Functions.mulQ.apply m c)) q) z := by
  subst hm hq hz
  cases c with
  | none => rfl
  | some c =>
    rw [rational_z, ltQ_some, ltQ_some, Option.some_inj, decide_eq_decide]
    constructor
    · intro l; nlinarith [mul_pos (sub_pos.mpr l) (neg_pos.mpr h)]
    · intro l; by_contra g; nlinarith [mul_nonneg (sub_nonneg.mpr (not_lt.mp g)) (neg_nonneg.mpr h.le)]

theorem real_counts_le {m q e z : Option ℝ} {a b : ℚ} (hm : m = some ((-1 : ℚ) : ℝ)) (hq : q = some ((b : ℚ) : ℝ)) (he : e = some ((-a : ℚ) : ℝ))
    (hz : z = some ((0 : ℚ) : ℝ)) (h : a * b = 1) (c : Option ℝ) :
    Counts (fun s => Value.le (Value.mul (Value.add (some s) (Value.mul m c)) q) z) (fun s => Value.add (some s) e)
      (fun s => Functions.floorN.apply (Functions.castQR.apply (Functions.castZQ.apply (Functions.ceilR.apply
        (Value.mul (Value.add (some s) (Value.mul m c)) q))))) := by
  subst hm hq he hz
  intro s
  cases c with
  | none => rfl
  | some c =>
    have count : ∀ s : ℝ, Functions.floorN.apply (Functions.castQR.apply (Functions.castZQ.apply (Functions.ceilR.apply
        (Value.mul (Value.add (some s) (Value.mul (some ((-1 : ℚ) : ℝ)) (some c))) (some ((b : ℚ) : ℝ)))))) =
        some ⌊((⌈(s + ((-1 : ℚ) : ℝ) * c) * (b : ℝ)⌉ : ℤ) : ℝ)⌋₊ := fun s => by
      simp [Functions.floorN, Functions.castQR, Functions.castZQ, Functions.ceilR, Function1.apply, Value.mul, Value.add]
    have step : ∀ s : ℝ, (s + ((-a : ℚ) : ℝ) + ((-1 : ℚ) : ℝ) * c) * (b : ℝ) = (s + ((-1 : ℚ) : ℝ) * c) * (b : ℝ) - 1 := fun s => by
      have h' : (a : ℝ) * (b : ℝ) = 1 := by exact_mod_cast h
      push_cast; linear_combination -h'
    show Functions.floorN.apply _ = Binding.conditionalValue (some (decide ((s + ((-1 : ℚ) : ℝ) * c) * (b : ℝ) ≤ ((0 : ℚ) : ℝ)))) (some 0)
      ((Functions.floorN.apply (Functions.castQR.apply (Functions.castZQ.apply (Functions.ceilR.apply
        (Value.mul (Value.add (some (s + ((-a : ℚ) : ℝ))) (Value.mul (some ((-1 : ℚ) : ℝ)) (some c))) (some ((b : ℚ) : ℝ))))))).map (· + 1))
    rw [count, count, step]
    by_cases l : (s + ((-1 : ℚ) : ℝ) * c) * (b : ℝ) ≤ 0
    · have l' : (s + ((-1 : ℚ) : ℝ) * c) * (b : ℝ) ≤ ((0 : ℚ) : ℝ) := by simpa using l
      rw [decide_eq_true l', ceil_stays l]; rfl
    · have l' : ¬ (s + ((-1 : ℚ) : ℝ) * c) * (b : ℝ) ≤ ((0 : ℚ) : ℝ) := by simpa using l
      rw [decide_eq_false l', ceil_falls (not_le.mp l)]; rfl

theorem real_counts_lt {m q e z o : Option ℝ} {a b : ℚ} (hm : m = some ((-1 : ℚ) : ℝ)) (hq : q = some ((b : ℚ) : ℝ)) (he : e = some ((-a : ℚ) : ℝ))
    (hz : z = some ((0 : ℚ) : ℝ)) (ho : o = some ((1 : ℚ) : ℝ)) (h : a * b = 1) (c : Option ℝ) :
    Counts (fun s => Value.lt (Value.mul (Value.add (some s) (Value.mul m c)) q) z) (fun s => Value.add (some s) e)
      (fun s => Functions.floorN.apply (Value.add (Value.mul (Value.add (some s) (Value.mul m c)) q) o)) := by
  subst hm hq he hz ho
  intro s
  cases c with
  | none => rfl
  | some c =>
    have count : ∀ s : ℝ, Functions.floorN.apply (Value.add (Value.mul (Value.add (some s) (Value.mul (some ((-1 : ℚ) : ℝ)) (some c))) (some ((b : ℚ) : ℝ)))
        (some ((1 : ℚ) : ℝ))) = some ⌊(s + ((-1 : ℚ) : ℝ) * c) * (b : ℝ) + 1⌋₊ := fun s => by
      simp [Functions.floorN, Function1.apply, Value.mul, Value.add]
    have step : ∀ s : ℝ, (s + ((-a : ℚ) : ℝ) + ((-1 : ℚ) : ℝ) * c) * (b : ℝ) = (s + ((-1 : ℚ) : ℝ) * c) * (b : ℝ) - 1 := fun s => by
      have h' : (a : ℝ) * (b : ℝ) = 1 := by exact_mod_cast h
      push_cast; linear_combination -h'
    show Functions.floorN.apply _ = Binding.conditionalValue (some (decide ((s + ((-1 : ℚ) : ℝ) * c) * (b : ℝ) < ((0 : ℚ) : ℝ)))) (some 0)
      ((Functions.floorN.apply (Value.add (Value.mul (Value.add (some (s + ((-a : ℚ) : ℝ))) (Value.mul (some ((-1 : ℚ) : ℝ)) (some c))) (some ((b : ℚ) : ℝ)))
        (some ((1 : ℚ) : ℝ)))).map (· + 1))
    rw [count, count, step]
    by_cases l : (s + ((-1 : ℚ) : ℝ) * c) * (b : ℝ) < 0
    · have l' : (s + ((-1 : ℚ) : ℝ) * c) * (b : ℝ) < ((0 : ℚ) : ℝ) := by simpa using l
      rw [decide_eq_true l', floor_stays l]; rfl
    · have l' : ¬ (s + ((-1 : ℚ) : ℝ) * c) * (b : ℝ) < ((0 : ℚ) : ℝ) := by simpa using l
      rw [decide_eq_false l', floor_falls (not_lt.mp l)]; rfl

theorem rational_ends {T : ℚ → Option Bool} {K : ℚ → Option ℕ} {e : Option ℚ} {e' : ℚ} (he : e = some e')
    (hK : Counts T (fun s => Functions.addQ.apply (some s) e) K) :
    Ends T (fun s => Functions.addQ.apply (some s) e) (fun s => Functions.addQ.apply (some s) (Functions.mulQ.apply e (rationalOf (K s)))) := by
  subst he
  intro s
  have add : ∀ x y : ℚ, Functions.addQ.apply (some x) (some y) = some (x+y) := fun x y => by simp [Functions.addQ, Function2.apply]
  have mul : ∀ x y : ℚ, Functions.mulQ.apply (some x) (some y) = some (x*y) := fun x y => by simp [Functions.mulQ, Function2.apply]
  show Functions.addQ.apply (some s) (Functions.mulQ.apply (some e') (rationalOf (K s))) = _
  rw [hK s]; dsimp only; rw [add]
  rcases T s with _ | _ | _
  · rfl
  · show Functions.addQ.apply (some s) (Functions.mulQ.apply (some e') (rationalOf ((K (s+e')).map (· + 1)))) =
      Functions.addQ.apply (some (s+e')) (Functions.mulQ.apply (some e') (rationalOf (K (s+e'))))
    cases K (s+e') with
    | none => rfl
    | some m =>
      show Functions.addQ.apply (some s) (Functions.mulQ.apply (some e') (rationalOf (some (m+1)))) = _
      rw [rationalOf_some, rationalOf_some, mul, mul, add, add]
      push_cast; congr 1; ring
  · show Functions.addQ.apply (some s) (Functions.mulQ.apply (some e') (rationalOf (some 0))) = some s
    rw [rationalOf_some, mul, add]
    simp

theorem rational_path {K : ℚ → Option ℕ} {e d : Option ℚ} {a : ℚ} (he : e = some (-a)) (hd : d = some a) (s y : ℚ) (n : ℕ)
    (hy : Functions.addQ.apply (some s) (Functions.mulQ.apply e (rationalOf (K s))) = some y) (hk : K s = some (n+1)) :
    Functions.addQ.apply (some y) (Functions.mulQ.apply d (rationalOf (some (n+1)))) = some s := by
  subst he hd
  have add : ∀ x y : ℚ, Functions.addQ.apply (some x) (some y) = some (x+y) := fun x y => by simp [Functions.addQ, Function2.apply]
  have mul : ∀ x y : ℚ, Functions.mulQ.apply (some x) (some y) = some (x*y) := fun x y => by simp [Functions.mulQ, Function2.apply]
  rw [hk, rationalOf_some, mul, add] at hy
  have h : s + -a * ((n+1 : ℕ) : ℚ) = y := Option.some.inj hy
  rw [rationalOf_some, mul, add, ← h]
  push_cast; congr 1; ring

theorem rational_counts_le {m q e z : Option ℚ} {a b : ℚ} (hm : m = some (-1)) (hq : q = some b) (he : e = some (-a)) (hz : z = some 0)
    (h : a * b = 1) (c : Option ℚ) :
    Counts (fun s => Functions.leQ.apply (Functions.mulQ.apply (Functions.addQ.apply (some s) (Functions.mulQ.apply m c)) q) z)
      (fun s => Functions.addQ.apply (some s) e)
      (fun s => Functions.floorN.apply (Functions.castQR.apply (Functions.castZQ.apply (Functions.ceilR.apply (Functions.castQR.apply
        (Functions.mulQ.apply (Functions.addQ.apply (some s) (Functions.mulQ.apply m c)) q)))))) := by
  subst hm hq he hz
  intro s
  cases c with
  | none => simp [Functions.mulQ, Functions.addQ, Functions.leQ, Functions.floorN, Functions.castQR, Functions.castZQ, Functions.ceilR,
      Function1.apply, Function2.apply, Binding.conditionalValue]
  | some c =>
    have count : ∀ s : ℚ, Functions.floorN.apply (Functions.castQR.apply (Functions.castZQ.apply (Functions.ceilR.apply (Functions.castQR.apply
        (Functions.mulQ.apply (Functions.addQ.apply (some s) (Functions.mulQ.apply (some (-1)) (some c))) (some b)))))) =
        some ⌊((⌈(((s + -1 * c) * b : ℚ) : ℝ)⌉ : ℤ) : ℝ)⌋₊ := fun s => by
      simp [Functions.floorN, Functions.castQR, Functions.castZQ, Functions.ceilR, Functions.mulQ, Functions.addQ, Function1.apply, Function2.apply]
    have step : ∀ s : ℚ, (((s + -a + -1 * c) * b : ℚ) : ℝ) = (((s + -1 * c) * b : ℚ) : ℝ) - 1 := fun s => by
      have h' : (s + -a + -1 * c) * b = (s + -1 * c) * b - 1 := by linear_combination -h
      rw [h']; push_cast; ring
    have next : Functions.addQ.apply (some s) (some (-a)) = some (s + -a) := by simp [Functions.addQ, Function2.apply]
    have test : Functions.leQ.apply (Functions.mulQ.apply (Functions.addQ.apply (some s) (Functions.mulQ.apply (some (-1)) (some c))) (some b)) (some 0) =
        some (decide ((s + -1 * c) * b ≤ 0)) := by simp [Functions.leQ, Functions.mulQ, Functions.addQ, Function2.apply]
    show Functions.floorN.apply _ = Binding.conditionalValue _ (some 0) ((Functions.addQ.apply (some s) (some (-a))).bind _)
    rw [next, Option.some_bind]; dsimp only; rw [count, count, step, test]
    by_cases l : (s + -1 * c) * b ≤ 0
    · rw [decide_eq_true l, ceil_stays (by exact_mod_cast l)]; rfl
    · rw [decide_eq_false l, ceil_falls (by exact_mod_cast not_le.mp l)]; rfl

theorem rational_counts_lt {m q e z o : Option ℚ} {a b : ℚ} (hm : m = some (-1)) (hq : q = some b) (he : e = some (-a)) (hz : z = some 0)
    (ho : o = some 1) (h : a * b = 1) (c : Option ℚ) :
    Counts (fun s => Functions.ltQ.apply (Functions.mulQ.apply (Functions.addQ.apply (some s) (Functions.mulQ.apply m c)) q) z)
      (fun s => Functions.addQ.apply (some s) e)
      (fun s => Functions.floorN.apply (Functions.castQR.apply (Functions.addQ.apply
        (Functions.mulQ.apply (Functions.addQ.apply (some s) (Functions.mulQ.apply m c)) q) o))) := by
  subst hm hq he hz ho
  intro s
  cases c with
  | none => simp [Functions.mulQ, Functions.addQ, Functions.ltQ, Functions.floorN, Functions.castQR,
      Function1.apply, Function2.apply, Binding.conditionalValue]
  | some c =>
    have count : ∀ s : ℚ, Functions.floorN.apply (Functions.castQR.apply (Functions.addQ.apply
        (Functions.mulQ.apply (Functions.addQ.apply (some s) (Functions.mulQ.apply (some (-1)) (some c))) (some b)) (some 1))) =
        some ⌊(((s + -1 * c) * b : ℚ) : ℝ) + 1⌋₊ := fun s => by
      simp [Functions.floorN, Functions.castQR, Functions.mulQ, Functions.addQ, Function1.apply, Function2.apply]
    have step : ∀ s : ℚ, (((s + -a + -1 * c) * b : ℚ) : ℝ) = (((s + -1 * c) * b : ℚ) : ℝ) - 1 := fun s => by
      have h' : (s + -a + -1 * c) * b = (s + -1 * c) * b - 1 := by linear_combination -h
      rw [h']; push_cast; ring
    have next : Functions.addQ.apply (some s) (some (-a)) = some (s + -a) := by simp [Functions.addQ, Function2.apply]
    have test : Functions.ltQ.apply (Functions.mulQ.apply (Functions.addQ.apply (some s) (Functions.mulQ.apply (some (-1)) (some c))) (some b)) (some 0) =
        some (decide ((s + -1 * c) * b < 0)) := by simp [Functions.ltQ, Functions.mulQ, Functions.addQ, Function2.apply]
    show Functions.floorN.apply _ = Binding.conditionalValue _ (some 0) ((Functions.addQ.apply (some s) (some (-a))).bind _)
    rw [next, Option.some_bind]; dsimp only; rw [count, count, step, test]
    by_cases l : (s + -1 * c) * b < 0
    · rw [decide_eq_true l, floor_stays (by exact_mod_cast l)]; rfl
    · rw [decide_eq_false l, floor_falls (by exact_mod_cast not_lt.mp l)]; rfl

private theorem mulN_some (x y : ℕ) : Functions.mulN.apply (some x) (some y) = some (x*y) := by simp [Functions.mulN, Function2.apply]
private theorem less {x y : ℕ} (h : y ≤ x) : Functions.subN.apply (some x) (some y) = some (x-y) := by simp [Functions.subN, Function2.apply, h]
private theorem subN_none {x y : ℕ} (h : ¬ y ≤ x) : Functions.subN.apply (some x) (some y) = none := by simp [Functions.subN, Function2.apply, h]
private theorem divN_some {x y : ℕ} (h : y ≠ 0) : Functions.divN.apply (some x) (some y) = some (x/y) := by
  simp [Functions.divN, Function2.apply, h]; rfl
private theorem leN_some (x y : ℕ) : Functions.leN.apply (some x) (some y) = some (decide (x ≤ y)) := by simp [Functions.leN, Function2.apply]
private theorem ltN_some (x y : ℕ) : Functions.ltN.apply (some x) (some y) = some (decide (x < y)) := by simp [Functions.ltN, Function2.apply]
private theorem apply_none_right {f : Function2 ℕ ℕ γ} (x : Option ℕ) : f.apply x none = none := by cases x <;> rfl

/-- Steps up among the naturals, past `c` or up to it. -/
theorem natural_ends_up {T : ℕ → Option Bool} {K : ℕ → Option ℕ} {d : Option ℕ} {d' : ℕ} (hd : d = some d')
    (hK : Counts T (fun s => Functions.addN.apply (some s) d) K) :
    Ends T (fun s => Functions.addN.apply (some s) d) (fun s => Functions.addN.apply (some s) (Functions.mulN.apply d (K s))) := by
  subst hd
  intro s
  show Functions.addN.apply (some s) (Functions.mulN.apply (some d') (K s)) = _
  rw [hK s]; dsimp only; rw [addN_some]
  rcases T s with _ | _ | _
  · exact (congrArg _ (apply_none_right _)).trans (apply_none_right _)
  · show Functions.addN.apply (some s) (Functions.mulN.apply (some d') ((K (s+d')).map (· + 1))) =
      Functions.addN.apply (some (s+d')) (Functions.mulN.apply (some d') (K (s+d')))
    cases K (s+d') with
    | none => exact ((congrArg _ (apply_none_right _)).trans (apply_none_right _)).trans ((congrArg _ (apply_none_right _)).trans (apply_none_right _)).symm
    | some m =>
      show Functions.addN.apply (some s) (Functions.mulN.apply (some d') (some (m+1))) = _
      rw [mulN_some, mulN_some, addN_some, addN_some]
      congr 1; ring
  · show Functions.addN.apply (some s) (Functions.mulN.apply (some d') (some 0)) = some s
    rw [mulN_some, addN_some, Nat.mul_zero, Nat.add_zero]

theorem natural_path_up {K : ℕ → Option ℕ} {d : Option ℕ} {d' : ℕ} (hd : d = some d') (s y : ℕ) (n : ℕ)
    (hy : Functions.addN.apply (some s) (Functions.mulN.apply d (K s)) = some y) (hk : K s = some (n+1)) :
    Functions.subN.apply (some y) (Functions.mulN.apply d (some (n+1))) = some s := by
  subst hd
  rw [hk, mulN_some, addN_some] at hy
  have h : s + d' * (n+1) = y := Option.some.inj hy
  rw [mulN_some, less (by omega), ← h, Nat.add_sub_cancel]

theorem natural_counts_lt {d : Option ℕ} {d' : ℕ} (hd : d = some d') (pos : 0 < d') (c : Option ℕ) :
    Counts (fun s => Functions.ltN.apply c (some s)) (fun s => Functions.addN.apply (some s) d)
      (fun s => Value.mask (Functions.leN.apply (some s) c) (Functions.divN.apply (Functions.subN.apply (Functions.addN.apply c d) (some s)) d)) := by
  subst hd
  intro s
  cases c with
  | none => rfl
  | some c =>
    have count : ∀ s, Value.mask (Functions.leN.apply (some s) (some c)) (Functions.divN.apply (Functions.subN.apply (Functions.addN.apply (some c) (some d')) (some s)) (some d')) =
        some (if s ≤ c then (c+d'-s)/d' else 0) := fun s => by
      rw [leN_some, addN_some]
      by_cases l : s ≤ c
      · rw [less (by omega), divN_some (by omega), decide_eq_true l, if_pos l]; rfl
      · rw [decide_eq_false l, if_neg l]; rfl
    show Value.mask _ _ = Binding.conditionalValue _ (some 0) ((Functions.addN.apply (some s) (some d')).bind _)
    rw [addN_some s d', Option.some_bind]; dsimp only; rw [count, count, ltN_some]
    by_cases l : c < s
    · rw [decide_eq_true l, if_neg (by omega)]; rfl
    · rw [decide_eq_false l, if_pos (by omega)]
      show some _ = some (_ + 1)
      congr 1
      by_cases l' : s + d' ≤ c
      · rw [if_pos l', ← Nat.add_div_right _ pos]; congr 1; omega
      · rw [if_neg l']
        exact Nat.div_eq_of_lt_le (by omega) (by omega)

theorem natural_counts_le {d e : Option ℕ} {d' : ℕ} (hd : d = some (d'+1)) (he : e = some d') (c : Option ℕ) :
    Counts (fun s => Functions.leN.apply c (some s)) (fun s => Functions.addN.apply (some s) d)
      (fun s => Value.mask (Functions.ltN.apply (some s) c) (Functions.divN.apply (Functions.subN.apply (Functions.addN.apply c e) (some s)) d)) := by
  subst hd he
  intro s
  cases c with
  | none => rfl
  | some c =>
    have count : ∀ s, Value.mask (Functions.ltN.apply (some s) (some c)) (Functions.divN.apply (Functions.subN.apply (Functions.addN.apply (some c) (some d')) (some s)) (some (d'+1))) =
        some (if s < c then (c+d'-s)/(d'+1) else 0) := fun s => by
      rw [ltN_some, addN_some]
      by_cases l : s < c
      · rw [less (by omega), divN_some (by omega), decide_eq_true l, if_pos l]; rfl
      · rw [decide_eq_false l, if_neg l]; rfl
    show Value.mask _ _ = Binding.conditionalValue _ (some 0) ((Functions.addN.apply (some s) (some (d'+1))).bind _)
    rw [addN_some s (d'+1), Option.some_bind]; dsimp only; rw [count, count, leN_some]
    by_cases l : c ≤ s
    · rw [decide_eq_true l, if_neg (by omega)]; rfl
    · rw [decide_eq_false l, if_pos (by omega)]
      show some _ = some (_ + 1)
      congr 1
      by_cases l' : s + (d'+1) < c
      · rw [if_pos l', ← Nat.add_div_right _ (Nat.succ_pos d')]; congr 1; omega
      · rw [if_neg l']
        exact Nat.div_eq_of_lt_le (by omega) (by omega)

/-- Steps down among the naturals by a number, up to what is below it. -/
theorem natural_counts_stride (m : Option ℕ) :
    Counts (fun s => Functions.ltN.apply (some s) m) (fun s => Functions.subN.apply (some s) m) (fun s => Functions.divN.apply (some s) m) := by
  intro s
  cases m with
  | none => rfl
  | some m =>
    by_cases z : m = 0
    · subst z
      have none_ : ∀ s, Functions.divN.apply (some s) (some 0) = none := fun s => by simp [Functions.divN, Function2.apply]
      show Functions.divN.apply (some s) (some 0) = Binding.conditionalValue _ (some 0) ((Functions.subN.apply (some s) (some 0)).bind fun t => (Functions.divN.apply (some t) (some 0)).map (· + 1))
      rw [none_]; dsimp only; rw [ltN_some, less (Nat.zero_le s), Option.some_bind, none_, decide_eq_false (Nat.not_lt_zero s)]; rfl
    · show Functions.divN.apply (some s) (some m) = Binding.conditionalValue _ (some 0) ((Functions.subN.apply (some s) (some m)).bind fun t => (Functions.divN.apply (some t) (some m)).map (· + 1))
      rw [divN_some z]; dsimp only; rw [ltN_some]
      by_cases l : s < m
      · rw [decide_eq_true l, Nat.div_eq_of_lt l]; rfl
      · rw [decide_eq_false l, less (not_lt.mp l), Option.some_bind, divN_some z]
        show some (s/m) = some ((s-m)/m + 1)
        rw [Nat.div_eq_sub_div (Nat.pos_of_ne_zero z) (not_lt.mp l)]

theorem natural_ends_stride (m : Option ℕ) :
    Ends (fun s => Functions.ltN.apply (some s) m) (fun s => Functions.subN.apply (some s) m)
      (fun s => Functions.subN.apply (some s) (Functions.mulN.apply m (Functions.divN.apply (some s) m))) := by
  intro s
  cases m with
  | none => rfl
  | some m =>
    by_cases z : m = 0
    · subst z
      have none_ : ∀ s, Functions.subN.apply (some s) (Functions.mulN.apply (some 0) (Functions.divN.apply (some s) (some 0))) = none := fun s => by
        simp [Functions.divN, Functions.mulN, Functions.subN, Function2.apply]
      show Functions.subN.apply (some s) (Functions.mulN.apply (some 0) (Functions.divN.apply (some s) (some 0))) =
        Binding.conditionalValue _ (some s) ((Functions.subN.apply (some s) (some 0)).bind fun t => Functions.subN.apply (some t) (Functions.mulN.apply (some 0) (Functions.divN.apply (some t) (some 0))))
      rw [none_]; dsimp only; rw [ltN_some, less (Nat.zero_le s), Option.some_bind, none_, decide_eq_false (Nat.not_lt_zero s)]; rfl
    · have value : ∀ s, Functions.subN.apply (some s) (Functions.mulN.apply (some m) (Functions.divN.apply (some s) (some m))) = some (s % m) := fun s => by
        rw [divN_some z, mulN_some, less (Nat.mul_div_le s m), Nat.mod_def]
      show Functions.subN.apply (some s) (Functions.mulN.apply (some m) (Functions.divN.apply (some s) (some m))) =
        Binding.conditionalValue _ (some s) ((Functions.subN.apply (some s) (some m)).bind fun t => Functions.subN.apply (some t) (Functions.mulN.apply (some m) (Functions.divN.apply (some t) (some m))))
      rw [value]; dsimp only; rw [ltN_some]
      by_cases l : s < m
      · rw [decide_eq_true l, Nat.mod_eq_of_lt l]; rfl
      · rw [decide_eq_false l, less (not_lt.mp l), Option.some_bind, value]
        show some (s % m) = some ((s-m) % m)
        rw [Nat.mod_eq_sub_mod (not_lt.mp l)]

theorem natural_path_stride (m : Option ℕ) (s y : ℕ) (n : ℕ)
    (hy : Functions.subN.apply (some s) (Functions.mulN.apply m (Functions.divN.apply (some s) m)) = some y)
    (hk : Functions.divN.apply (some s) m = some (n+1)) :
    Functions.addN.apply (some y) (Functions.mulN.apply m (some (n+1))) = some s := by
  cases m with
  | none => exact Option.noConfusion hk
  | some m =>
    rw [hk, mulN_some] at hy
    by_cases l : m * (n+1) ≤ s
    · rw [less l] at hy
      rw [mulN_some, addN_some, ← Option.some.inj hy, Nat.sub_add_cancel l]
    · rw [subN_none l] at hy; exact Option.noConfusion hy

/-- Steps down by one among the naturals to a number. -/
theorem natural_counts_down {o : Option ℕ} (ho : o = some 1) (m : Option ℕ) :
    Counts (fun s => Functions.leN.apply (some s) m) (fun s => Functions.subN.apply (some s) o)
      (fun s => Value.mask (Functions.ltN.apply m (some s)) (Functions.subN.apply (some s) m)) := by
  subst ho
  intro s
  cases m with
  | none => rfl
  | some m =>
    have count : ∀ s, Value.mask (Functions.ltN.apply (some m) (some s)) (Functions.subN.apply (some s) (some m)) = some (s-m) := fun s => by
      rw [ltN_some]
      by_cases l : m < s
      · rw [decide_eq_true l, less l.le]; rfl
      · rw [decide_eq_false l, Nat.sub_eq_zero_of_le (not_lt.mp l)]; rfl
    show Value.mask _ _ = Binding.conditionalValue _ (some 0) ((Functions.subN.apply (some s) (some 1)).bind _)
    dsimp only; rw [count, leN_some]
    by_cases l : s ≤ m
    · rw [decide_eq_true l, Nat.sub_eq_zero_of_le l]; rfl
    · rw [decide_eq_false l, less (by omega), Option.some_bind, count]
      show some (s-m) = some (s-1-m+1)
      congr 1; omega

theorem natural_ends_down {o : Option ℕ} (ho : o = some 1) (m : Option ℕ) :
    Ends (fun s => Functions.leN.apply (some s) m) (fun s => Functions.subN.apply (some s) o)
      (fun s => Binding.conditionalValue (Functions.ltN.apply m (some s)) m (some s)) := by
  subst ho
  intro s
  cases m with
  | none => rfl
  | some m =>
    show Binding.conditionalValue (Functions.ltN.apply (some m) (some s)) (some m) (some s) = Binding.conditionalValue _ (some s) ((Functions.subN.apply (some s) (some 1)).bind
      fun t => Binding.conditionalValue (Functions.ltN.apply (some m) (some t)) (some m) (some t))
    dsimp only; rw [ltN_some, leN_some]
    by_cases l : s ≤ m
    · rw [decide_eq_true l, decide_eq_false (not_lt.mpr l)]; rfl
    · rw [decide_eq_false l, decide_eq_true (not_le.mp l), less (by omega), Option.some_bind, ltN_some]
      show some m = Binding.conditionalValue (some (decide (m < s-1))) (some m) (some (s-1))
      by_cases l' : m < s-1
      · rw [decide_eq_true l']; rfl
      · rw [decide_eq_false l']
        show some m = some (s-1)
        congr 1; omega

/-- The calls end at the number, so that the argument some steps before the end
is counted from it. -/
theorem natural_path_down (m : Option ℕ) (s y : ℕ) (n : ℕ)
    (_ : Binding.conditionalValue (Functions.ltN.apply m (some s)) m (some s) = some y)
    (hk : Value.mask (Functions.ltN.apply m (some s)) (Functions.subN.apply (some s) m) = some (n+1)) :
    Functions.addN.apply m (some (n+1)) = some s := by
  cases m with
  | none => exact Option.noConfusion hk
  | some m =>
    rw [ltN_some] at hk
    by_cases l : m < s
    · rw [decide_eq_true l, less l.le] at hk
      have e : s - m = n+1 := Option.some.inj hk
      rw [addN_some, ← e, Nat.add_sub_cancel' l.le]
    · rw [decide_eq_false l] at hk
      exact absurd (Option.some.inj hk) (Nat.succ_ne_zero n).symm

/-- The recursion that goes down by one to a number: what it returns up to there,
and past it the recursion that starts with the value at the number and counts
from it. -/
theorem fixed_orbit_down {f : (ℕ → Option β) → Option (ℕ → Option β)} {g : ℕ → (ℕ → Option β) → Option (ℕ → Option β)}
    {B : Option ℕ → Option β} {S : Option β → Option ℕ → Option β} {o m : Option ℕ} (ho : o = some 1)
    (hf : ∀ k, f k = some (fun s => Binding.conditionalValue (Functions.leN.apply (some s) m) (B (some s)) (S ((Functions.subN.apply (some s) o).bind k) (some s))))
    (hg : ∀ y k, g y k = some (fun n => Binding.conditionalValue (Value.not (Functions.nonzeroZ.apply (Functions.castNZ.apply (some n)))) (B (some y))
      (S ((Functions.subN.apply (some n) (some 1)).bind k) (Functions.addN.apply m (some n)))))
    (strict : ∀ s, S none (some s) = none) :
    fixedValue (some f) = some (fun s => Binding.conditionalValue (Functions.leN.apply (some s) m) (B (some s))
      ((m.bind fun y => fixedValue (some (g y))).bind fun v => (Functions.subN.apply (some s) m).bind v)) := by
  rw [fixed_orbit (P := fun _ n => Functions.addN.apply m n) hf hg strict (natural_counts_down ho m) (natural_ends_down ho m) (natural_path_down m)]
  refine congrArg some (funext fun s => ?_)
  cases m with
  | none => rfl
  | some m =>
    rw [ltN_some, leN_some]
    by_cases l : s ≤ m
    · rw [decide_eq_true l, decide_eq_false (not_lt.mpr l)]
      exact countdown_value (b := B (some s)) (r := fun w n => S w (Functions.addN.apply (some m) (some n))) (hg s) 0
    · rw [decide_eq_false l, decide_eq_true (not_le.mp l)]; rfl

end QSym.Recursion
