import QSym.RecursionCompleted
import QSym.DistributionForwardReturn

/-! A recursion whose rows either return a value or call it at another argument:
its value at an argument is what the row returns at the argument where these
calls end, which is the value of the recursion that returns its argument. -/

namespace QSym.Recursion
variable {α β : Type}

/-- The choices between rows that return a value, call the recursion, or choose
between the two, as one choice between a return and a call. -/
theorem row_calls {p : Option Bool} {Y N : Option β} {u u' : Option α} {k : α → Option β} (hY : Y = u.bind k) (hN : N = u'.bind k) :
    Binding.conditionalValue p Y N = (Binding.conditionalValue p u u').bind k := by
  subst hY hN; rcases p with _ | _ | _ <;> rfl

theorem row_return_call {p : Option Bool} {N d : Option β} {u : Option α} {k : α → Option β} (hN : N = u.bind k) :
    Binding.conditionalValue p d N = Binding.conditionalValue p d (u.bind k) := by
  subst hN; rfl

theorem row_call_return {p : Option Bool} {Y d : Option β} {u : Option α} {k : α → Option β} (hY : Y = u.bind k) :
    Binding.conditionalValue p Y d = Binding.conditionalValue (Value.not p) d (u.bind k) := by
  subst hY; rcases p with _ | _ | _ <;> rfl

theorem row_return_mixed {p t' : Option Bool} {N d d' : Option β} {u' : Option α} {k : α → Option β}
    (hN : N = Binding.conditionalValue t' d' (u'.bind k)) :
    Binding.conditionalValue p d N =
      Binding.conditionalValue (Binding.conditionalValue p (some true) t') (Binding.conditionalValue p d d') (u'.bind k) := by
  subst hN; rcases p with _ | _ | _ <;> rfl

theorem row_mixed_return {p t : Option Bool} {Y d d' : Option β} {u : Option α} {k : α → Option β}
    (hY : Y = Binding.conditionalValue t d (u.bind k)) :
    Binding.conditionalValue p Y d' =
      Binding.conditionalValue (Binding.conditionalValue p t (some true)) (Binding.conditionalValue p d d') (u.bind k) := by
  subst hY; rcases p with _ | _ | _ <;> rfl

theorem row_call_mixed {p t' : Option Bool} {Y N d' : Option β} {u u' : Option α} {k : α → Option β} (hY : Y = u.bind k)
    (hN : N = Binding.conditionalValue t' d' (u'.bind k)) :
    Binding.conditionalValue p Y N =
      Binding.conditionalValue (Binding.conditionalValue p (some false) t') d' ((Binding.conditionalValue p u u').bind k) := by
  subst hY hN; rcases p with _ | _ | _ <;> rfl

theorem row_mixed_call {p t : Option Bool} {Y N d : Option β} {u u' : Option α} {k : α → Option β}
    (hY : Y = Binding.conditionalValue t d (u.bind k)) (hN : N = u'.bind k) :
    Binding.conditionalValue p Y N =
      Binding.conditionalValue (Binding.conditionalValue p t (some false)) d ((Binding.conditionalValue p u u').bind k) := by
  subst hY hN; rcases p with _ | _ | _ <;> rfl

theorem row_mixed {p t t' : Option Bool} {Y N d d' : Option β} {u u' : Option α} {k : α → Option β}
    (hY : Y = Binding.conditionalValue t d (u.bind k)) (hN : N = Binding.conditionalValue t' d' (u'.bind k)) :
    Binding.conditionalValue p Y N =
      Binding.conditionalValue (Binding.conditionalValue p t t') (Binding.conditionalValue p d d')
        ((Binding.conditionalValue p u u').bind k) := by
  subst hY hN; rcases p with _ | _ | _ <;> rfl

/-- A row under a guard is missing where that fails. -/
theorem row_guard (p : Option Bool) (x : Option β) : Binding.guardValue p x = Binding.conditionalValue p x none := by
  rcases p with _ | _ | _ <;> rfl

/-- The calls go down in the naturals. -/
theorem row_falls {t : Option Bool} {u : Option ℕ} {s m : ℕ}
    (h : Binding.conditionalValue t (some true) (Binding.conditionalValue (Binding.definedValue u) (Functions.ltN.apply u (some s)) (some true)) = some true)
    (ht : t = some false) (hu : u = some m) : m < s := by
  subst ht hu
  have e : Functions.ltN.apply (some m) (some s) = some true := h
  simpa [Functions.ltN, Function2.apply] using e

private theorem iterate_exit {f : (α → Option β) → Option (α → Option β)} {T : α → Option Bool} {D : α → Option β} {U : α → Option α}
    (hf : ∀ k, f k = some (fun s => Binding.conditionalValue (T s) (D s) ((U s).bind k))) (n : ℕ) (s : α) :
    iterate f (n+1) s = Binding.conditionalValue (T s) (D s) ((U s).bind (iterate f n)) := by
  show (f (iterate f n)).bind (fun k => k s) = _
  rw [hf]; rfl

private theorem exit_keeps {g : (α → Option α) → Option (α → Option α)} {T : α → Option Bool} {U : α → Option α}
    (hg : ∀ k, g k = some (fun s => Binding.conditionalValue (T s) (some s) ((U s).bind k))) {v : α} (n : ℕ) :
    ∀ s, iterate g n s = some v → iterate g (n+1) s = some v := by
  induction n with
  | zero => exact fun _ h => Option.noConfusion h
  | succ n ih =>
    intro s h
    rw [iterate_exit hg] at h ⊢
    rcases ht : T s with _ | _ | _
    · rw [ht] at h; exact h
    · cases hu : U s with
      | none => rw [ht, hu] at h; exact h
      | some t => rw [ht, hu] at h; exact ih t h
    · rw [ht] at h; exact h

/-- The recursion that returns `D` where its calls end. -/
theorem fixed_exit {f : (α → Option β) → Option (α → Option β)} {g : (α → Option α) → Option (α → Option α)}
    {T : α → Option Bool} {D : α → Option β} {U : α → Option α}
    (hf : ∀ k, f k = some (fun s => Binding.conditionalValue (T s) (D s) ((U s).bind k)))
    (hg : ∀ k, g k = some (fun s => Binding.conditionalValue (T s) (some s) ((U s).bind k))) :
    fixedValue (some f) = some (fun s => ((fixedValue (some g)).bind fun v => v s).bind D) := by
  have both : ∀ n s, iterate f n s = (iterate g n s).bind D := by
    intro n
    induction n with
    | zero => exact fun _ => rfl
    | succ n ih =>
      intro s
      rw [iterate_exit hf, iterate_exit hg]
      rcases T s with _ | _ | _
      · rfl
      · cases hu : U s with
        | none => rfl
        | some t => exact ih t
      · rfl
  refine congrArg some (funext fun s => ?_)
  show settle (fun n => iterate f n s) = (settle (fun n => iterate g n s)).bind D
  by_cases h : ∃ n v, iterate g n s = some v
  · obtain ⟨n, v, hv⟩ := h
    have later : ∀ m, n ≤ m → iterate g m s = some v := by
      intro m hm
      induction hm with
      | refl => exact hv
      | step _ ih => exact exit_keeps hg _ s ih
    rw [settle_eq_some n later]
    cases hd : D v with
    | some d => exact (settle_eq_some n fun m hm => by rw [both, later m hm]; exact hd).trans hd.symm
    | none =>
      refine (settle_eq_none ?_).trans hd.symm
      rintro ⟨w, N, hN⟩
      have e := hN (max n N) (le_max_right _ _)
      rw [both, later _ (le_max_left _ _)] at e
      exact Option.noConfusion (hd.symm.trans e)
  · have never : ∀ m, iterate g m s = none := fun m => by
      cases e : iterate g m s with
      | none => rfl
      | some v => exact absurd ⟨m, v, e⟩ h
    rw [settle_eq_none, settle_eq_none]
    · rfl
    · rintro ⟨v, N, hN⟩; exact Option.noConfusion ((never N).symm.trans (hN N le_rfl))
    · rintro ⟨v, N, hN⟩
      have e := hN N le_rfl
      rw [both, never] at e
      exact Option.noConfusion e

/-- Where the calls end the recursion that returns its argument has the value
that it has at each argument on the way. -/
theorem exit_unfold {g : (α → Option α) → Option (α → Option α)} {T : α → Option Bool} {U : α → Option α}
    (hg : ∀ k, g k = some (fun s => Binding.conditionalValue (T s) (some s) ((U s).bind k)))
    (P : α → α → Prop) (here : ∀ s, T s = some true → P s s) (step : ∀ s t v, T s = some false → U s = some t → P t v → P s v)
    {s v : α} (h : ((fixedValue (some g)).bind fun e => e s) = some v) : P s v := by
  have h' : settle (fun n => iterate g n s) = some v := h
  have found : ∃ n, iterate g n s = some v := by
    by_contra no
    have none_ : settle (fun n => iterate g n s) ≠ some v := by
      by_cases e : ∃ w, ∃ N, ∀ n, N ≤ n → iterate g n s = some w
      · obtain ⟨w, N, hN⟩ := e
        rw [settle_eq_some N hN]
        intro q; cases q
        exact no ⟨N, hN N le_rfl⟩
      · rw [settle_eq_none e]; exact fun q => Option.noConfusion q
    exact none_ h'
  obtain ⟨n, hn⟩ := found
  clear h h'
  induction n generalizing s with
  | zero => exact Option.noConfusion hn
  | succ n ih =>
    rw [iterate_exit hg] at hn
    rcases ht : T s with _ | _ | _
    · rw [ht] at hn; exact Option.noConfusion hn
    · rw [ht] at hn
      cases hu : U s with
      | none => rw [hu] at hn; exact Option.noConfusion hn
      | some t => rw [hu] at hn; exact step s t v ht hu (ih hn)
    · rw [ht] at hn
      have e : s = v := Option.some.inj hn
      exact e ▸ here s ht

end QSym.Recursion

namespace QSym.Recursion
variable {α : Type}

private theorem exits_at {g : (α → Option α) → Option (α → Option α)} {T : α → Option Bool} {U : α → Option α}
    (hg : ∀ k, g k = some (fun s => Binding.conditionalValue (T s) (some s) ((U s).bind k))) {s v : α} :
    ((fixedValue (some g)).bind fun e => e s) = some v ↔ ∃ n, iterate g n s = some v := by
  constructor
  · intro h
    have h' : settle (fun n => iterate g n s) = some v := h
    by_cases e : ∃ w, ∃ N, ∀ n, N ≤ n → iterate g n s = some w
    · obtain ⟨w, N, hN⟩ := e
      rw [settle_eq_some N hN] at h'
      cases h'
      exact ⟨N, hN N le_rfl⟩
    · rw [settle_eq_none e] at h'; exact Option.noConfusion h'
  · rintro ⟨n, hn⟩
    have later : ∀ m, n ≤ m → iterate g m s = some v := by
      intro m hm
      induction hm with
      | refl => exact hn
      | step _ ih => exact exit_keeps hg _ s ih
    exact settle_eq_some n later

/-- An argument at which the row returns is where the calls end. -/
theorem exit_here {g : (α → Option α) → Option (α → Option α)} {T : α → Option Bool} {U : α → Option α}
    (hg : ∀ k, g k = some (fun s => Binding.conditionalValue (T s) (some s) ((U s).bind k))) {s : α} (h : T s = some true) :
    ((fixedValue (some g)).bind fun e => e s) = some s :=
  (exits_at hg).mpr ⟨1, by rw [iterate_exit hg, h]; rfl⟩

theorem exit_step {g : (α → Option α) → Option (α → Option α)} {T : α → Option Bool} {U : α → Option α}
    (hg : ∀ k, g k = some (fun s => Binding.conditionalValue (T s) (some s) ((U s).bind k))) {s t v : α}
    (h : T s = some false) (u : U s = some t) (e : ((fixedValue (some g)).bind fun e => e t) = some v) :
    ((fixedValue (some g)).bind fun e => e s) = some v := by
  obtain ⟨n, hn⟩ := (exits_at hg).mp e
  exact (exits_at hg).mpr ⟨n+1, by rw [iterate_exit hg, h, u]; exact hn⟩

end QSym.Recursion

namespace QSym.Distribution.Atomic
variable {ι α : Type}

/-- A recursion on distributions whose rows return or call it: what the row
returns at the argument where the calls end. `Z` is its value where they end
nowhere. -/
private theorem functionValue_exits {f : (ι → Option (D α)) → Option (ι → Option (D α))} {g : (ι → Option ι) → Option (ι → Option ι)}
    {T : ι → Option Bool} {F : ι → Option (D α)} {U : ι → Option ι}
    (hf : ∀ k, f k = some (fun s => Binding.conditionalValue (T s) (F s) ((U s).bind k)))
    (hg : ∀ k, g k = some (fun s => Binding.conditionalValue (T s) (some s) ((U s).bind k))) :
    ∃ value, functionValue (some f) = some value ∧ (∀ x, value x = Binding.conditionalValue (T x) (F x) ((U x).bind value)) ∧
      ∀ x v, ((Recursion.fixedValue (some g)).bind fun e => e x) = some v → value x = F v := by
  obtain ⟨value, eq, row⟩ := functionValue_forward_equation true T F U hf
  refine ⟨value, eq, row, fun x v h => ?_⟩
  exact Recursion.exit_unfold hg (fun s v => value s = F v)
    (fun s ht => (row s).trans (by rw [ht]; rfl)) (fun s t v ht hu ih => (row s).trans (by rw [ht, hu]; exact ih)) h

/-- Where the tests and the arguments of the calls are there, an argument from
which they never end has the empty distribution. -/
theorem functionValue_exit_total {f : (ι → Option (D α)) → Option (ι → Option (D α))} {g : (ι → Option ι) → Option (ι → Option ι)}
    {T : ι → Option Bool} {F : ι → Option (D α)} {U : ι → Option ι}
    (hf : ∀ k, f k = some (fun s => Binding.conditionalValue (T s) (F s) ((U s).bind k)))
    (hg : ∀ k, g k = some (fun s => Binding.conditionalValue (T s) (some s) ((U s).bind k)))
    (total : ∀ s, Binding.conditionalValue (T s) (some true) (Binding.definedValue (U s)) = some true) :
    functionValue (some f) = some (fun s => Binding.conditionalValue
      (Binding.definedValue ((Recursion.fixedValue (some g)).bind fun e => e s))
      (((Recursion.fixedValue (some g)).bind fun e => e s).bind F) zeroValue) := by
  obtain ⟨value, eq, _, ends⟩ := functionValue_exits hf hg
  rw [eq]
  refine congrArg some (funext fun s => ?_)
  cases h : (Recursion.fixedValue (some g)).bind fun e => e s with
  | some v => exact ends s v h
  | none =>
    obtain ⟨value', eq', silent⟩ := functionValue_forward_silent true T F U
      {x | ((Recursion.fixedValue (some g)).bind fun e => e x) = none} (fun x hx => by
        have there := total x
        rcases ht : T x with _ | _ | _
        · rw [ht] at there; exact Option.noConfusion there
        · refine ⟨rfl, ?_⟩
          cases hu : U x with
          | none => rw [ht, hu] at there; exact absurd there (by simp [Binding.conditionalValue, Binding.definedValue])
          | some y =>
            refine ⟨y, ?_, rfl⟩
            cases hy : (Recursion.fixedValue (some g)).bind fun e => e y with
            | none => exact hy
            | some v => exact Option.noConfusion ((show _ = none from hx).symm.trans (Recursion.exit_step hg ht hu hy))
        · exact Option.noConfusion ((show _ = none from hx).symm.trans (Recursion.exit_here hg ht))) hf
    have same : value' = value := Option.some.inj (eq'.symm.trans eq)
    exact (congrFun same s).symm.trans (silent s h)

/-- Where the calls end from every argument, or go down in a natural number,
the value is there where the row returns one at the argument that they end at. -/
theorem functionValue_exit_ranked {f : (ι → Option (D α)) → Option (ι → Option (D α))} {g : (ι → Option ι) → Option (ι → Option ι)}
    {T : ι → Option Bool} {F : ι → Option (D α)} {U : ι → Option ι}
    (hf : ∀ k, f k = some (fun s => Binding.conditionalValue (T s) (F s) ((U s).bind k)))
    (hg : ∀ k, g k = some (fun s => Binding.conditionalValue (T s) (some s) ((U s).bind k)))
    (rank : ι → ℕ) (falls : ∀ s t, T s = some false → U s = some t → rank t < rank s) :
    functionValue (some f) = some (fun s => ((Recursion.fixedValue (some g)).bind fun e => e s).bind F) := by
  obtain ⟨value, eq, row, ends⟩ := functionValue_exits hf hg
  rw [eq]
  refine congrArg some (funext fun s => ?_)
  cases h : (Recursion.fixedValue (some g)).bind fun e => e s with
  | some v => exact ends s v h
  | none =>
    show value s = none
    induction hr : rank s using Nat.strong_induction_on generalizing s with
    | _ r ih =>
      rw [row]
      rcases ht : T s with _ | _ | _
      · rfl
      · cases hu : U s with
        | none => rfl
        | some t =>
          refine ih (rank t) (hr ▸ falls s t ht hu) t ?_ rfl
          cases hy : (Recursion.fixedValue (some g)).bind fun e => e t with
          | none => rfl
          | some v => exact Option.noConfusion (h.symm.trans (Recursion.exit_step hg ht hu hy))
      · exact Option.noConfusion (h.symm.trans (Recursion.exit_here hg ht))

theorem functionValue_exit_everywhere {f : (ι → Option (D α)) → Option (ι → Option (D α))} {g : (ι → Option ι) → Option (ι → Option ι)}
    {T : ι → Option Bool} {F : ι → Option (D α)} {U : ι → Option ι}
    (hf : ∀ k, f k = some (fun s => Binding.conditionalValue (T s) (F s) ((U s).bind k)))
    (hg : ∀ k, g k = some (fun s => Binding.conditionalValue (T s) (some s) ((U s).bind k)))
    (there : ∀ s, Binding.definedValue ((Recursion.fixedValue (some g)).bind fun e => e s) = some true) :
    functionValue (some f) = some (fun s => ((Recursion.fixedValue (some g)).bind fun e => e s).bind F) := by
  obtain ⟨value, eq, _, ends⟩ := functionValue_exits hf hg
  rw [eq]
  refine congrArg some (funext fun s => ?_)
  have t := there s
  cases h : (Recursion.fixedValue (some g)).bind fun e => e s with
  | some v => exact ends s v h
  | none => rw [h] at t; exact absurd t (by simp [Binding.definedValue])

end QSym.Distribution.Atomic
