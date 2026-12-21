import QSym.CountedIteration

/-!
A projection of a deterministic forwarding kernel is valid when every
step returns the same law on either side or makes matching tail calls.
The exit may contain arbitrary probabilistic code. Neither termination
nor definedness of a retained register is assumed.
-/
noncomputable section
namespace QSym.Distribution.Atomic.Slice

variable {ι κ α β γ δ ε : Type}

theorem stateIf (test : Option Bool) (l r : Option α)
    (ht : Value.Defined test) (hl : Value.Defined l) (hr : Value.Defined r) :
    Value.Defined (Binding.conditionalValue test l r) := by
  obtain ⟨b, rfl⟩ := ht
  cases b
  · exact hr
  · exact hl

/-- Both a pair and a homogeneous vector consist of a head and a suffix.
Repacking the suffix may change the representation of the head. -/
structure Pack (α β γ : Type) where
  head : α → β
  tail : α → γ
  put : β → γ → α
  fst : ∀ a b, head (put a b) = a
  snd : ∀ a b, tail (put a b) = b

def pair : Pack (α × β) α β := ⟨Prod.fst, Prod.snd, Prod.mk, fun _ _ => rfl, fun _ _ => rfl⟩

def vector (n : ℕ) : Pack (Fin (n+1) → α) α (Fin n → α) :=
  ⟨fun v => v 0, fun v i => v i.succ, Fin.cases, fun _ _ => rfl, fun _ _ => rfl⟩

def Pack.make (c : Pack α β γ) (x : Option β) (xs : Option γ) : Option α :=
  x.bind (fun a => xs.map (c.put a))

/-- A finite deterministic loop whose exit ignores its state. The transition
may depend on both the index and the entire state. Keep evaluation of the
seed and bound strict. The result itself need not be defined. -/
theorem up (p : Recursion.Program ι (D β) (D β)) (c : Pack ι ℤ α)
    (n : Option ℕ) (initial : Option α) (result : Option (D β))
    (S : ι → Option α) (valid : ∀ s, Value.Defined (S s))
    (start : Option ℤ) (zero : start = some 0)
    (hp : ∀ k s, p.eval k s =
      Binding.conditionalValue (Functions.ltZ.apply (some (c.head s)) (Functions.castNZ.apply n))
        ((c.make (Functions.addZ.apply (some (c.head s)) (some 1)) (S s)).bind k) result)
    {f : Option (ι → Option (D β))}
    (hf : f = some (programValueAt p)) :
    (f.bind fun k => (c.make start initial).bind k) =
      initial.bind fun _ => n.bind fun _ => result := by
  rw [hf, zero]
  cases initial with
  | none => rfl
  | some a =>
    cases n with
    | none =>
      apply programValueAt_stable p (c.put 0 a) none 1
      intro k
      rw [Function.iterate_succ_apply', hp]
      simp [Functions.castNZ, Function1.apply, Function2.apply, Binding.conditionalValue]
    | some m =>
      have run (r : ℕ) : ∀ (i : ℕ), i + r = m → ∀ x, ForwardTrace p (c.put i x) result := by
        induction r with
        | zero =>
          intro i eq x
          have h : i = m := by omega
          subst i
          apply ForwardTrace.stop
          intro k
          rw [hp, c.fst]
          simp [Functions.castNZ, Function1.apply, Functions.ltZ,
            Function2.apply, Binding.conditionalValue]
        | succ r ih =>
          intro i eq x
          have lt : i < m := by omega
          obtain ⟨y, hy⟩ := valid (c.put i x)
          apply ForwardTrace.step _ (ih (i+1) (by omega) y)
          intro k
          rw [hp, hy, c.fst]
          simp [Functions.ltZ, Functions.castNZ, Function1.apply, Functions.addZ,
            Function2.apply, Binding.conditionalValue, Pack.make, lt]
      exact (run m 0 (by omega) a).value

/-- The same elimination for a countdown. The counter and state may
be a heterogeneous pair or a homogeneous vector. -/
theorem down (p : Recursion.Program ι (D β) (D β)) (c : Pack ι ℕ α)
    (n : Option ℕ) (initial : Option α) (result : Option (D β))
    (S : ι → Option α) (valid : ∀ s, Value.Defined (S s))
    (hp : ∀ k s, p.eval k s =
      Binding.conditionalValue (Value.not (Functions.nonzeroZ.apply (Functions.castNZ.apply (some (c.head s)))))
        result ((c.make (Functions.subN.apply (some (c.head s)) (some 1)) (S s)).bind k))
    {f : Option (ι → Option (D β))}
    (hf : f = some (programValueAt p)) :
    (f.bind fun k => (c.make n initial).bind k) =
      initial.bind fun _ => n.bind fun _ => result := by
  rw [hf]
  have run (m : ℕ) : ∀ x, ForwardTrace p (c.put m x) result := by
    induction m with
    | zero =>
      intro x
      apply ForwardTrace.stop
      intro k
      rw [hp, c.fst]
      simp [Functions.castNZ, Functions.nonzeroZ, Value.not, Function1.apply,
        Binding.conditionalValue]
    | succ m ih =>
      intro x
      obtain ⟨y, hy⟩ := valid (c.put (m+1) x)
      apply ForwardTrace.step _ (ih y)
      intro k
      rw [hp, hy, c.fst]
      simp [Functions.castNZ, Functions.nonzeroZ, Value.not, Function1.apply,
        Functions.subN, Function2.apply, Binding.conditionalValue, Pack.make, show (m : ℤ) + 1 ≠ 0 by omega]
  cases initial <;> cases n
  · rfl
  · rfl
  · rfl
  · exact (run _ _).value

/-- Mapping the projection also preserves a missing state. Dropping a
strictly evaluated field consequently requires a totality proof. -/
structure Project (x : Option α) (y : Option β) where
  fn : α → β
  sound : x.map fn = y

def empty (α β : Type) : Project (Tensor.nilValue (α := α)) (Tensor.nilValue (α := β)) :=
  ⟨fun _ => Fin.elim0, rfl⟩

def drop (p : Pack α β γ) (x : Option β) (defined : Value.Defined x)
    {xs : Option γ} {ys : Option δ} (rest : Project xs ys) : Project (p.make x xs) ys where
  fn s := rest.fn (p.tail s)
  sound := by
    obtain ⟨a, rfl⟩ := defined
    simp [Pack.make, Option.map_map, Function.comp_def, p.snd, rest.sound]

def keep (p : Pack α β γ) (q : Pack δ β ε) (x : Option β)
    {xs : Option γ} {ys : Option ε} (rest : Project xs ys) :
    Project (p.make x xs) (q.make x ys) where
  fn s := q.put (p.head s) (rest.fn (p.tail s))
  sound := by
    have h := rest.sound
    cases x <;> cases xs <;> simp [Pack.make, ← h, p.fst, p.snd]

def Row (π : ι → κ) (f : (ι → Option (D α)) → Option (D α))
    (g : (κ → Option (D α)) → Option (D α)) : Prop :=
  (∃ v, (∀ k, f k = v) ∧ ∀ k, g k = v) ∨
  ∃ y, (∀ k, f k = k y) ∧ ∀ k, g k = k (π y)

theorem stop (π : ι → κ) (v : Option (D α)) :
    Row π (fun _ => v) (fun _ => v) := .inl ⟨v, fun _ => rfl, fun _ => rfl⟩

theorem jump {x : Option ι} {y : Option κ} (pr : Project x y) :
    Row (α := α) pr.fn (fun f => x.bind f) (fun g => y.bind g) := by
  obtain ⟨π, h⟩ := pr
  subst y
  cases x with
  | none => exact .inl ⟨none, fun _ => rfl, fun _ => rfl⟩
  | some a => exact .inr ⟨a, fun _ => rfl, fun _ => rfl⟩

theorem branch (test : Option Bool) {π : ι → κ} {f g l r}
    (left : Row (α := α) π f g) (right : Row π l r) :
    Row π (fun k => Binding.conditionalValue test (f k) (l k))
      (fun k => Binding.conditionalValue test (g k) (r k)) := by
  cases test with
  | none => exact stop π none
  | some b => cases b; exact right; exact left

/-- A finite joint trace proves equality. If none exists, the source
states form a closed set of silent calls, as do their projections. -/
theorem apply (p : Recursion.Program ι (D α) (D α)) (q : Recursion.Program κ (D α) (D α))
    {x : Option ι} {y : Option κ} (pr : Project x y)
    (rows : ∀ s, Row pr.fn (fun k => p.eval k s) (fun k => q.eval k (pr.fn s)))
    {f : Option (ι → Option (D α))} {g : Option (κ → Option (D α))}
    (hf : f = some (programValueAt p)) (hg : g = some (programValueAt q)) :
    (f.bind fun k => x.bind k) = (g.bind fun k => y.bind k) := by
  rw [hf, hg]
  obtain ⟨π, h⟩ := pr
  rw [← h]
  cases x with
  | none => rfl
  | some a =>
    change programValueAt p a = programValueAt q (π a)
    let silent : Set ι := {s | ¬∃ v, ForwardTrace p s v ∧ ForwardTrace q (π s) v}
    by_cases quiet : a ∈ silent
    · have next : ∀ s ∈ silent, ∃ t ∈ silent,
          (∀ k, p.eval k s = k t) ∧ ∀ k, q.eval k (π s) = k (π t) := by
        intro s hs
        rcases rows s with ⟨v, l, r⟩ | ⟨t, l, r⟩
        · exact (hs ⟨v, .stop l, .stop r⟩).elim
        refine ⟨t, ?_, l, r⟩
        rintro ⟨v, hl, hr⟩
        exact hs ⟨v, .step l hl, .step r hr⟩
      refine (programValueAt_silent p silent ?_ quiet).trans
        (programValueAt_silent q (π '' silent) ?_ ⟨a, quiet, rfl⟩).symm
      · intro s hs
        obtain ⟨t, ht, l, _⟩ := next s hs
        exact ⟨t, ht, l⟩
      · rintro _ ⟨s, hs, rfl⟩
        obtain ⟨t, ht, _, r⟩ := next s hs
        exact ⟨_, ⟨t, ht, rfl⟩, r⟩
    · obtain ⟨_, l, r⟩ := not_not.mp quiet
      exact l.value.trans r.value.symm

end QSym.Distribution.Atomic.Slice
