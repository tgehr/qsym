import QSym.RecursionDiagonal

/-! A recursion whose calls leave its base cases behind, as one that goes up from
the arguments above the last of them, is missing there. It is the recursion
that chooses its base value there too, under the guard that its calls end at a
base case, which is a recursion on truth values. -/

namespace QSym.Recursion
variable {α β : Type}

private theorem known {p : Option Bool} (h : Binding.definedValue p = some true) : p = some true ∨ p = some false := by
  rcases p with _ | _ | _
  · exact absurd h (by simp [Binding.definedValue])
  · exact .inr rfl
  · exact .inl rfl

/-- The approximations of a recursion whose rows, at a function that is there
where a test of its argument holds, are there where the rows of the test hold. -/
theorem iterate_guarded {f g : (α → Option β) → Option (α → Option β)} {h : (α → Option Bool) → Option (α → Option Bool)}
    {F G : (α → Option β) → α → Option β} {H : (α → Option Bool) → α → Option Bool} {S : α → Prop}
    (hf : ∀ k, f k = some (F k)) (hg : ∀ k, g k = some (G k)) (hh : ∀ j, h j = some (H j))
    (row : ∀ k j s, (∀ t, S t → j t ≠ some true) → F (fun x => Binding.guardValue (j x) (k x)) s = Binding.guardValue (H j s) (G k s))
    (falls : ∀ j s, S s → H j s ≠ some true) (n : ℕ) :
    iterate f n = (fun x => Binding.guardValue (iterate h n x) (iterate g n x)) ∧ ∀ t, S t → iterate h n t ≠ some true := by
  induction n with
  | zero => exact ⟨rfl, fun _ _ e => Option.noConfusion e⟩
  | succ n ih =>
    have ef : iterate f (n+1) = F (iterate f n) := funext fun x => by
      show (f (iterate f n)).bind (fun k => k x) = _
      rw [hf]; rfl
    have eg : iterate g (n+1) = G (iterate g n) := funext fun x => by
      show (g (iterate g n)).bind (fun k => k x) = _
      rw [hg]; rfl
    have eh : iterate h (n+1) = H (iterate h n) := funext fun x => by
      show (h (iterate h n)).bind (fun k => k x) = _
      rw [hh]; rfl
    refine ⟨funext fun x => ?_, fun t ht => ?_⟩
    · rw [ef, eg, eh, ih.1]; exact row _ _ x ih.2
    · rw [eh]; exact falls _ t ht

theorem settle_guarded (a : ℕ → Option Bool) (b : ℕ → Option β) :
    settle (fun n => Binding.guardValue (a n) (b n)) = Binding.guardValue (settle a) (settle b) := by
  classical
  have there : ∀ {p : Option Bool} {x : Option β} {v : β}, Binding.guardValue p x = some v → p = some true ∧ x = some v := by
    intro p x v e
    rcases p with _ | _ | _
    · exact Option.noConfusion e
    · exact Option.noConfusion e
    · exact ⟨rfl, e⟩
  by_cases e : ∃ v, ∃ N, ∀ n, N ≤ n → Binding.guardValue (a n) (b n) = some v
  · obtain ⟨v, N, hN⟩ := e
    rw [settle_eq_some N hN, settle_eq_some N (fun n hn => (there (hN n hn)).1), settle_eq_some N (fun n hn => (there (hN n hn)).2)]
    rfl
  · rw [settle_eq_none e]
    cases hs : Binding.guardValue (settle a) (settle b) with
    | none => rfl
    | some v =>
      obtain ⟨ha, hb⟩ := there hs
      have keeps : ∀ {γ : Type} {s : ℕ → Option γ} {w : γ}, settle s = some w → ∃ N, ∀ n, N ≤ n → s n = some w := by
        intro γ s w hw
        by_cases h : ∃ v, ∃ N, ∀ n, N ≤ n → s n = some v
        · obtain ⟨v, N, hN⟩ := h
          rw [settle_eq_some N hN] at hw
          exact ⟨N, fun n hn => (hN n hn).trans hw⟩
        · rw [settle_eq_none h] at hw; exact Option.noConfusion hw
      obtain ⟨N, hN⟩ := keeps ha
      obtain ⟨M, hM⟩ := keeps hb
      exact absurd ⟨v, max N M, fun n hn => by
        rw [hN n (le_trans (le_max_left _ _) hn), hM n (le_trans (le_max_right _ _) hn)]; rfl⟩ e

/-- The recursion whose rows are `B` where `C` holds and `E` where it fails, as
the one whose rows are `B` where `T` holds, under the guard by the one whose rows
are `C` there: at the arguments where `T` holds and `C` fails no call ends. -/
theorem fixed_completed {f g : (α → Option β) → Option (α → Option β)} {h : (α → Option Bool) → Option (α → Option Bool)}
    {F G B E : (α → Option β) → α → Option β} {H : (α → Option Bool) → α → Option Bool} {C T : α → Option Bool} {U : α → Option α}
    (hf : ∀ k, f k = some (F k)) (hg : ∀ k, g k = some (G k)) (hh : ∀ j, h j = some (H j))
    (base : ∀ k s, C s = some true → F k s = B k s) (step : ∀ k s, C s = some false → F k s = E k s)
    (base' : ∀ k s, T s = some true → G k s = B k s) (step' : ∀ k s, T s = some false → G k s = E k s)
    (ends : ∀ j s, T s = some true → H j s = C s) (goes : ∀ j s, T s = some false → H j s = (U s).bind j)
    (hB : ∀ k k' s, B k s = B k' s)
    (hC : ∀ s, Binding.definedValue (C s) = some true) (hT : ∀ s, Binding.definedValue (T s) = some true)
    (implied : ∀ s, Value.or (Value.not (C s)) (T s) = some true)
    (stays : ∀ s, Value.and (T s) (Value.not (C s)) = some true → ∀ t, U s = some t → Value.and (T t) (Value.not (C t)) = some true)
    (same : ∀ k k' s, (U s).bind k = (U s).bind k' → E k s = E k' s) (gone : ∀ k s, (U s).bind k = none → E k s = none) :
    fixedValue (some f) = some (fun s => Binding.guardValue ((fixedValue (some h)).bind fun v => v s) ((fixedValue (some g)).bind fun v => v s)) := by
  have split : ∀ s, Value.and (T s) (Value.not (C s)) = some true → T s = some true ∧ C s = some false := fun s e => by
    rcases known (hT s) with ht | ht <;> rcases known (hC s) with hc | hc <;> rw [ht, hc] at e <;>
      first | exact ⟨ht, hc⟩ | exact absurd e (by simp [Value.and, Value.not])
  have all := iterate_guarded (S := fun s => Value.and (T s) (Value.not (C s)) = some true) hf hg hh
    (fun k j s hj => by
      have missing : (∀ t, U s = some t → j t ≠ some true) → (U s).bind (fun x => Binding.guardValue (j x) (k x)) = none := fun off => by
        cases hu : U s with
        | none => rfl
        | some t =>
          show Binding.guardValue (j t) (k t) = none
          have o := off t hu
          rcases hv : j t with _ | _ | _
          · rfl
          · rfl
          · exact absurd hv o
      rcases known (hC s) with hc | hc
      · have ht : T s = some true := by
          have i := implied s
          rcases known (hT s) with ht | ht
          · exact ht
          · rw [ht, hc] at i; exact absurd i (by simp [Value.or, Value.not])
        rw [base _ s hc, ends j s ht, hc, base' k s ht]; exact hB _ _ s
      · rcases known (hT s) with ht | ht
        · have in_ : Value.and (T s) (Value.not (C s)) = some true := by rw [ht, hc]; rfl
          rw [step _ s hc, ends j s ht, hc, gone _ s (missing fun t hu => hj t (stays s in_ t hu))]; rfl
        · rw [step _ s hc, goes j s ht, step' k s ht]
          cases hu : U s with
          | none => exact (gone _ s (by rw [hu]; rfl)).trans rfl
          | some t =>
            show _ = Binding.guardValue (j t) (E k s)
            rcases hv : j t with _ | _ | _
            · exact (gone _ s (missing fun t' e' => by rw [hu] at e'; cases e'; rw [hv]; exact fun x => Option.noConfusion x)).trans rfl
            · exact (gone _ s (missing fun t' e' => by rw [hu] at e'; cases e'; rw [hv]; exact fun x => Bool.noConfusion (Option.some.inj x))).trans rfl
            · refine same _ _ s ?_
              rw [hu]; show Binding.guardValue (j t) (k t) = k t
              rw [hv]; rfl)
    (fun j s e => by rw [ends j s (split s e).1, (split s e).2]; exact fun x => Bool.noConfusion (Option.some.inj x))
  show some (fun x => settle (fun n => iterate f n x)) =
    some (fun s => Binding.guardValue (settle fun n => iterate h n s) (settle fun n => iterate g n s))
  refine congrArg some (funext fun x => ?_)
  rw [← settle_guarded]
  exact congrArg settle (funext fun n => congrFun (all n).1 x)

theorem pick_on {pick : Option Bool → Option β → Option β → Option β} (hp : Picks pick) {t : Option Bool} (h : t = some true) (x y : Option β) : pick t x y = x := by
  subst h; exact hp.yes x y
theorem pick_off {pick : Option Bool → Option β → Option β → Option β} (hp : Picks pick) {t : Option Bool} (h : t = some false) (x y : Option β) : pick t x y = y := by
  subst h; exact hp.no x y
theorem negated_on {t : Option Bool} (h : Value.not t = some true) : t = some false := by
  rcases t with _ | _ | _
  · exact Option.noConfusion h
  · rfl
  · exact absurd h (by simp [Value.not])
theorem negated_off {t : Option Bool} (h : Value.not t = some false) : t = some true := by
  rcases t with _ | _ | _
  · exact Option.noConfusion h
  · exact absurd h (by simp [Value.not])
  · rfl

/-- A call from the arguments of a set stays in it, or is made at none. -/
theorem stays_in {S : α → Option Bool} {u : Option α} {s : α} {there : Option Bool}
    (closed : Value.or (Value.not (S s)) (Value.or (Value.not (Binding.definedValue u)) there) = some true)
    (at_ : ∀ t, u = some t → there = S t) (hs : S s = some true) (t : α) (hu : u = some t) : S t = some true := by
  have c := closed
  rw [hs, hu, at_ t hu] at c
  cases ht : S t with
  | none => rw [ht] at c; exact absurd c (by simp [Value.or, Value.not, Binding.definedValue])
  | some b => cases b with
    | true => rfl
    | false => rw [ht] at c; exact absurd c (by simp [Value.or, Value.not, Binding.definedValue])

end QSym.Recursion
