import QSym.Binding

/-! A function that satisfies the rows of a recursive program where these read
it at states of a lesser measure only, and are missing where they read it
elsewhere, is the recursion: what the rows give for the function so cut off,
they give for the recursion, by induction on the measure. -/

namespace QSym.Recursion
variable {α β γ : Type}

/-- What a program gives for a function it gives for every extension. -/
theorem Program.eval_extends (p : Program α β γ) {g k : α → Option β} (h : ∀ x v, g x = some v → k x = some v) (x : α) :
    ∀ v, p.eval g x = some v → p.eval k x = some v := by
  induction p with
  | constant f => exact fun _ hv => hv
  | call a ih =>
    intro v hv
    obtain ⟨y, hy, hv⟩ := Option.bind_eq_some.mp hv
    exact Option.bind_eq_some.mpr ⟨y, ih y hy, h y v hv⟩
  | unary f hn a ih =>
    intro v hv
    show f (a.eval k x) = some v
    cases ha : a.eval g x with
    | none => exact absurd ((congrArg f ha).symm.trans hv) (by rw [hn]; exact fun e => Option.noConfusion e)
    | some y => rw [ih y ha]; exact (congrArg f ha).symm.trans hv
  | binary f hl hr a b ia ib =>
    intro v hv
    have hv : f (a.eval g x) (b.eval g x) = some v := hv
    show f (a.eval k x) (b.eval k x) = some v
    cases ha : a.eval g x with
    | none => rw [ha, hl] at hv; exact Option.noConfusion hv
    | some y =>
      cases hb : b.eval g x with
      | none => rw [hb, hr] at hv; exact Option.noConfusion hv
      | some z => rw [ia y ha, ib z hb, ← ha, ← hb]; exact hv
  | branch p a b ip ia ib =>
    intro v hv
    obtain ⟨c, hc, hv⟩ := Option.bind_eq_some.mp hv
    refine Option.bind_eq_some.mpr ⟨c, ip c hc, ?_⟩
    cases c
    · exact ib v hv
    · exact ia v hv

theorem verified_value (p : Program α β β) {F : α → Option β} (m : α → ℕ) {near : α → α → Option β}
    (hF : ∀ s, Binding.definedValue (F s) = some true) (hnear : ∀ s t v, near s t = some v → F t = some v ∧ m t < m s)
    (h : ∀ s, p.eval (near s) s = F s) : FixedPoint.value p.functional = F := by
  have below : ∀ n s, m s < n → FixedPoint.value p.functional s = F s := by
    intro n
    induction n with
    | zero => intro s hs; exact absurd hs (Nat.not_lt_zero _)
    | succ n ih =>
      intro s hs
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (Option.some.inj (hF s))
      rw [← p.unfold, hv]
      refine p.eval_extends (g := near s) (fun t w ht => ?_) s v ((h s).trans hv)
      obtain ⟨hw, hm⟩ := hnear s t w ht
      rw [ih t (by omega)]; exact hw
  exact funext fun s => below _ s (Nat.lt_succ_self _)

/-- The function cut off by a difference that is there only below the measure. -/
theorem cut_off [CommSemiring β] {add mul : Option β → Option β → Option β} {cast : Option ℕ → Option β} {zero : Option β} {one : Option ℕ}
    (ha : add = Value.add) (hm : mul = Value.mul) (hc : cast none = none) (hz : zero = some 0) (h1 : one = some 1)
    {M : α → Option ℕ} (hM : ∀ s, Binding.definedValue (M s) = some true) {F : α → Option β} (s t : α) (v : β)
    (h : add (F t) (mul zero (cast (Functions.subN.apply (M s) (Functions.addN.apply (M t) one)))) = some v) :
    F t = some v ∧ (M t).getD 0 < (M s).getD 0 := by
  subst ha hm hz h1
  obtain ⟨a, ea⟩ := Option.isSome_iff_exists.mp (Option.some.inj (hM s))
  obtain ⟨b, eb⟩ := Option.isSome_iff_exists.mp (Option.some.inj (hM t))
  rw [ea, eb] at h ⊢
  have hs : Functions.addN.apply (some b) (some 1) = some (b+1) := by simp [Function2.apply, Functions.addN]
  rw [hs] at h
  by_cases hb : b + 1 ≤ a
  · refine ⟨?_, hb⟩
    cases hf : F t with
    | none => rw [hf] at h; simp [Value.add] at h
    | some f =>
      rw [hf] at h
      cases hd : cast (Functions.subN.apply (some a) (some (b+1))) with
      | none => rw [hd] at h; simp [Value.add, Value.mul] at h
      | some d => rw [hd] at h; simpa [Value.add, Value.mul] using h
  · have : Functions.subN.apply (some a) (some (b+1)) = none := by simp [Function2.apply, Functions.subN, hb]
    rw [this, hc] at h; cases F t <;> simp [Value.add, Value.mul] at h

/-! The rows, by the runs of the arguments between bounds. -/

theorem between {a b s : ℕ} (ha : a ≤ s) (hb : s ≤ b) :
    Value.and (Functions.leN.apply (some a) (some s)) (Functions.leN.apply (some s) (some b)) = some true := by
  simp [Function2.apply, Functions.leN, Value.and, ha, hb]

theorem from_on {a s : ℕ} (ha : a ≤ s) : Functions.leN.apply (some a) (some s) = some true := by simp [Function2.apply, Functions.leN, ha]

theorem unmasked [Zero β] {T : Option Bool} (h : T = some true) {x y n : Option β} (hx : Value.mask T x = n) (hy : Value.mask T y = n) : x = y := by
  subst h; exact hx.trans hy.symm

end QSym.Recursion
