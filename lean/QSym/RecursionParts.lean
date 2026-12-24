import QSym.RecursionOrbit
import QSym.RecursionComponents

/-! A recursion on tuples whose rows return a tuple or read the recursion at one
other argument, by the solutions of its components: where each component reads
itself there, a component is missing as soon as one is missing at that
argument, and the tuple of the solutions is the recursion, also where terms of
its rows are missing. -/

namespace QSym.Recursion
variable {α β γ δ : Type}

/-- The calls from an argument end. -/
inductive Returns (T : α → Option Bool) (U : α → Option α) : α → Prop
  | here {s : α} (h : T s = some true) : Returns T U s
  | next {s t : α} (h : T s = some false) (u : U s = some t) (r : Returns T U t) : Returns T U s

/-- What a row that returns a value or reads the recursion at one other argument is. -/
def oneCall (T : α → Option Bool) (B : α → Option β) (U : α → Option α) (S : Option β → α → Option β) (k : α → Option β) (s : α) : Option β :=
  Binding.conditionalValue (T s) (B s) (S ((U s).bind k) s)

section
variable {f : (α → Option β) → Option (α → Option β)} {T : α → Option Bool} {B : α → Option β} {U : α → Option α} {S : Option β → α → Option β}

theorem oneCall_step (hf : ∀ k, f k = some (oneCall T B U S k)) (N : ℕ) (s : α) :
    iterate f (N+1) s = oneCall T B U S (iterate f N) s := by
  show (f (iterate f N)).bind (fun k => k s) = _
  rw [hf]; rfl

theorem oneCall_returns (hf : ∀ k, f k = some (oneCall T B U S k)) (strict : ∀ s, S none s = none) :
    ∀ N s v, iterate f N s = some v → Returns T U s := by
  intro N
  induction N with
  | zero => exact fun s v h => Option.noConfusion h
  | succ N ih =>
    intro s v h
    rw [oneCall_step hf, oneCall] at h
    rcases ht : T s with _ | _ | _
    · rw [ht] at h; exact Option.noConfusion h
    · rw [ht] at h
      have h' : S ((U s).bind (iterate f N)) s = some v := h
      cases hu : U s with
      | none => rw [hu, Option.none_bind, strict] at h'; exact Option.noConfusion h'
      | some t =>
        rw [hu, Option.some_bind] at h'
        cases hi : iterate f N t with
        | none => rw [hi, strict] at h'; exact Option.noConfusion h'
        | some w => exact .next ht hu (ih t w hi)
    · exact .here ht

theorem oneCall_grows (hf : ∀ k, f k = some (oneCall T B U S k)) (strict : ∀ s, S none s = none) :
    ∀ N s v, iterate f N s = some v → iterate f (N+1) s = some v := by
  intro N
  induction N with
  | zero => exact fun s v h => Option.noConfusion h
  | succ N ih =>
    intro s v h
    rw [oneCall_step hf, oneCall] at h ⊢
    rcases ht : T s with _ | _ | _
    · rw [ht] at h; exact Option.noConfusion h
    · rw [ht] at h
      have h' : S ((U s).bind (iterate f N)) s = some v := h
      show S ((U s).bind (iterate f (N+1))) s = some v
      cases hu : U s with
      | none => rw [hu, Option.none_bind, strict] at h'; exact Option.noConfusion h'
      | some t =>
        rw [hu, Option.some_bind] at h'; rw [Option.some_bind]
        cases hi : iterate f N t with
        | none => rw [hi, strict] at h'; exact Option.noConfusion h'
        | some w => rw [ih t w hi]; rw [hi] at h'; exact h'
    · rw [ht] at h; exact h

theorem oneCall_stays (hf : ∀ k, f k = some (oneCall T B U S k)) (strict : ∀ s, S none s = none) {N : ℕ} {s : α} {v : β}
    (h : iterate f N s = some v) : ∀ n, N ≤ n → iterate f n s = some v := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => exact h
  | succ n _ ih => exact oneCall_grows hf strict n s v ih

theorem settle_shift (s : ℕ → Option β) : settle (fun n => s (n+1)) = settle s := by
  by_cases h : ∃ v, ∃ N, ∀ n, N ≤ n → s n = some v
  · obtain ⟨v, N, hN⟩ := h
    rw [settle_eq_some N hN, settle_eq_some N fun n hn => hN (n+1) (Nat.le_succ_of_le hn)]
  · rw [settle_eq_none h]
    refine settle_eq_none ?_
    rintro ⟨v, N, hN⟩
    refine h ⟨v, N+1, fun n hn => ?_⟩
    obtain ⟨m, rfl⟩ : ∃ m, n = m+1 := ⟨n-1, by omega⟩
    exact hN m (Nat.le_of_succ_le_succ hn)

/-- The value of such a recursion solves its rows, and is there only where the calls end. -/
theorem oneCall_solves (hf : ∀ k, f k = some (oneCall T B U S k)) (strict : ∀ s, S none s = none) {v : α → Option β}
    (h : fixedValue (some f) = some v) : (∀ s, v s = oneCall T B U S v s) ∧ ∀ s w, v s = some w → Returns T U s := by
  have e : ∀ s, settle (fun n => iterate f n s) = v s := fun s => congrFun (Option.some.inj h) s
  have some_or : ∀ s, (∃ N w, (∀ n, N ≤ n → iterate f n s = some w) ∧ v s = some w) ∨ ((∀ n, iterate f n s = none) ∧ v s = none) := by
    intro s
    by_cases ex : ∃ N w, iterate f N s = some w
    · obtain ⟨N, w, hw⟩ := ex
      have stays := oneCall_stays hf strict hw
      exact .inl ⟨N, w, stays, by rw [← e s, settle_eq_some N stays]⟩
    · have none_ : ∀ n, iterate f n s = none := fun n => by
        cases hi : iterate f n s with
        | none => rfl
        | some w => exact absurd ⟨n, w, hi⟩ ex
      refine .inr ⟨none_, ?_⟩
      rw [← e s]
      refine settle_eq_none ?_
      rintro ⟨w, N, hN⟩
      exact Option.noConfusion ((none_ N).symm.trans (hN N le_rfl))
  refine ⟨fun s => ?_, fun s w hw => ?_⟩
  · have step : v s = settle (fun n => oneCall T B U S (iterate f n) s) := by
      rw [← e s, ← settle_shift]
      exact congrArg settle (funext fun n => oneCall_step hf n s)
    rw [step]
    unfold oneCall
    cases hu : U s with
    | none => exact settle_eventually 0 fun _ _ => rfl
    | some t =>
      show settle (fun n => Binding.conditionalValue (T s) (B s) (S (iterate f n t) s)) = Binding.conditionalValue (T s) (B s) (S (v t) s)
      rcases some_or t with ⟨N, w, hw, hv⟩ | ⟨hn, hv⟩
      · rw [hv]; exact settle_eventually N fun n hn => by rw [hw n hn]
      · rw [hv]; exact settle_eventually 0 fun n _ => by rw [hn n]
  · rcases some_or s with ⟨N, w', hw', _⟩ | ⟨_, hv⟩
    · exact oneCall_returns hf strict N s w' (hw' N le_rfl)
    · rw [hv] at hw; exact Option.noConfusion hw

/-- Such a recursion is each solution of its rows that is there only where the calls end. -/
theorem oneCall_solution (hf : ∀ k, f k = some (oneCall T B U S k)) (strict : ∀ s, S none s = none) {V : α → Option β}
    (hV : ∀ s, V s = oneCall T B U S V s) (ends : ∀ s w, V s = some w → Returns T U s) : fixedValue (some f) = some V := by
  have reached : ∀ s, Returns T U s → ∃ N, ∀ n, N ≤ n → iterate f n s = V s := by
    intro s r
    induction r with
    | @here s h =>
      refine ⟨1, fun n hn => ?_⟩
      obtain ⟨m, rfl⟩ : ∃ m, n = m+1 := ⟨n-1, by omega⟩
      rw [oneCall_step hf, hV s, oneCall, oneCall, h]; rfl
    | @next s t h u _ ih =>
      obtain ⟨N, hN⟩ := ih
      refine ⟨N+1, fun n hn => ?_⟩
      obtain ⟨m, rfl⟩ : ∃ m, n = m+1 := ⟨n-1, by omega⟩
      rw [oneCall_step hf, hV s, oneCall, oneCall, u, Option.some_bind, Option.some_bind, hN m (Nat.le_of_succ_le_succ hn)]
  have below : ∀ N s w, iterate f N s = some w → V s = some w := by
    intro N
    induction N with
    | zero => exact fun s w h => Option.noConfusion h
    | succ N ih =>
      intro s w h
      rw [oneCall_step hf, oneCall] at h
      rw [hV s, oneCall]
      rcases ht : T s with _ | _ | _
      · rw [ht] at h; exact Option.noConfusion h
      · rw [ht] at h
        have h' : S ((U s).bind (iterate f N)) s = some w := h
        show S ((U s).bind V) s = some w
        cases hu : U s with
        | none => rw [hu, Option.none_bind, strict] at h'; exact Option.noConfusion h'
        | some t =>
          rw [hu, Option.some_bind] at h'; rw [Option.some_bind]
          cases hi : iterate f N t with
          | none => rw [hi, strict] at h'; exact Option.noConfusion h'
          | some x => rw [ih t x hi]; rw [hi] at h'; exact h'
      · rw [ht] at h; exact h
  refine congrArg some (funext fun s => ?_)
  show settle (fun n => iterate f n s) = V s
  cases hv : V s with
  | some w =>
    obtain ⟨N, hN⟩ := reached s (ends s w hv)
    exact settle_eq_some N fun n hn => (hN n hn).trans hv
  | none =>
    refine settle_eq_none ?_
    rintro ⟨w, N, hN⟩
    exact Option.noConfusion (hv.symm.trans (below N s w (hN N le_rfl)))
end

/-- Tuples of values by cases. -/
theorem by_value {P : Option γ → Prop} (missing : P none) (there : ∀ a, P (some a)) (v : Option γ) : P v := by
  cases v with
  | none => exact missing
  | some a => exact there a

theorem cons_missing {n : ℕ} {xs : Option (Fin n → γ)} (h : xs = none) (a : Option γ) : Tensor.consValue a xs = none := by
  subst h; cases a <;> rfl
theorem cons_first {n : ℕ} {a : Option γ} (h : a = none) (xs : Option (Fin n → γ)) : Tensor.consValue a xs = none := by
  subst h; rfl
theorem pair_missing {xs : Option δ} (h : xs = none) (a : Option γ) : Tensor.pairValue a xs = none := by
  subst h; cases a <;> rfl
theorem pair_first {a : Option γ} (h : a = none) (xs : Option δ) : Tensor.pairValue a xs = none := by
  subst h; rfl

theorem cons_there {n : ℕ} {a : Option γ} {xs : Option (Fin n → γ)} {w : Fin (n+1) → γ} (h : Tensor.consValue a xs = some w) : ∃ v, a = some v := by
  cases a with
  | none => exact Option.noConfusion h
  | some v => exact ⟨v, rfl⟩
theorem pair_there {a : Option γ} {xs : Option δ} {w : γ × δ} (h : Tensor.pairValue a xs = some w) : ∃ v, a = some v := by
  cases a with
  | none => exact Option.noConfusion h
  | some v => exact ⟨v, rfl⟩

/-- Two forms of a row by its test and the argument of its call. -/
theorem oneCall_cases {P Q : Option Bool → Option α → Option β} (h0 : ∀ y, P none y = Q none y) (h1 : ∀ y, P (some true) y = Q (some true) y)
    (h2 : P (some false) none = Q (some false) none) (h3 : ∀ z, P (some false) (some z) = Q (some false) (some z)) : ∀ t y, P t y = Q t y := by
  intro t y
  rcases t with _ | _ | _
  · exact h0 y
  · cases y with
    | none => exact h2
    | some z => exact h3 z
  · exact h1 y

end QSym.Recursion
