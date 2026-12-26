import QSym.IndependentProduct
import QSym.KnownRow
import QSym.Rounds
import QSym.Sources

/-! Loops that fill rows, one place in every round. What is drawn for a place can
depend on the number of the round, but not on the places before. -/
set_option linter.unusedSectionVars false
noncomputable section
namespace QSym.Distribution.Rows
open RealTerm Cylinder MeasureTheory Function
variable {α β γ ι : Type}

/-! What stands in a row. -/

/-- Before the place `j` there are the entries `ω`, and behind it what was there from the start. -/
def cells (r : ℕ → Option β) (j : ℕ) (ω : ℕ → β) : ℕ → Option β := fun i => if i < j then some (ω i) else r i

section
variable {r g : ℕ → Option β} {i j : ℕ} {ω : ℕ → β} {v : β}
theorem cells_before (h : i < j) : cells r j ω i = some (ω i) := if_pos h
theorem cells_behind (h : j ≤ i) : cells r j ω i = r i := if_neg (Nat.not_lt.2 h)
theorem cells_start : cells r 0 ω = r := funext fun i => if_neg (Nat.not_lt_zero i)
theorem cells_first (h : ∀ i, g i = r i) : g = cells r 0 ω := (funext h).trans cells_start.symm
/-- The next entry is written at its place, and nothing else changes. -/
theorem cells_write (before : ∀ i, i < j → g i = some (ω i)) (here : g j = some v) (behind : ∀ i, j < i → g i = r i) : g = cells r (j+1) (update ω j v) := by
  funext i
  rcases lt_trichotomy i j with h | rfl | h
  · rw [cells_before (Nat.lt_succ_of_lt h), update_of_ne h.ne, before i h]
  · rw [cells_before (Nat.lt_succ_self i), update_self, here]
  · rw [cells_behind h, behind i h]
/-- The same if the entries are parts of what is drawn. -/
theorem cells_write_of (p : γ → β) {ω : ℕ → γ} {v : γ} (before : ∀ i, i < j → g i = some (p (ω i))) (here : g j = some (p v)) (behind : ∀ i, j < i → g i = r i) : g = cells r (j+1) fun i => p (update ω j v i) := by
  rw [cells_write (ω := fun i => p (ω i)) before here behind]
  exact congrArg (cells r (j+1)) (funext fun i => (apply_update (fun _ => p) ω j v i).symm)
end

/-- The first entries. -/
def first (j : ℕ) (ω : ℕ → β) : List β := (List.range j).map ω

theorem first_length (j : ℕ) (ω : ℕ → β) : (first j ω).length = j := by simp [first]
theorem first_next (j : ℕ) (ω : ℕ → β) (v : β) : first (j+1) (update ω j v) = first j ω ++ [v] := by
  unfold first
  rw [List.range_succ, List.map_append]
  refine congrArg₂ _ (List.map_congr_left fun i hi => update_of_ne (List.mem_range.1 hi).ne _ _) ?_
  simp
theorem first_get (j : ℕ) (ω : ℕ → β) (i : ℕ) : (first j ω)[i]? = if i < j then some (ω i) else none := by
  unfold first
  split_ifs with h
  · simp [h]
  · simp [h, Nat.not_lt.1 h]

/-! What the order of two places says about them as numbers. -/

theorem next_le {i j : ℕ} {a b : ℝ} (h : i < j) (hi : (i : ℝ) = a) (hj : (j : ℝ) = b) : decide (a + 1 ≤ b) = true := by
  subst hi hj; exact decide_eq_true (by exact_mod_cast Nat.succ_le_of_lt h)
theorem least_le {i j : ℕ} {a b : ℝ} (h : i ≤ j) (hi : (i : ℝ) = a) (hj : (j : ℝ) = b) : decide (a ≤ b) = true := by
  subst hi hj; exact decide_eq_true (by exact_mod_cast h)
/-- There is a place before the end. -/
theorem some_place {j n : ℕ} {b : ℝ} (h : j < n) (hn : (n : ℝ) = b) : decide (1 ≤ b) = true := by
  subst hn; exact decide_eq_true (by exact_mod_cast Nat.succ_le_of_lt (Nat.zero_lt_of_lt h))
/-- A number is greater, as the difference says. -/
theorem enough {n M : ℕ} {a b c : ℝ} (hn : (n : ℝ) = a) (hM : (M : ℝ) = b) (e : c = b) (h : 0 ≤ c - a - 1) : n < M := by
  subst hn hM e; exact_mod_cast (by linarith : (n : ℝ) < (M : ℝ))
theorem power_le_one {q : ℝ} (h : 0 ≤ q) (h' : q ≤ 1) (n : ℕ) : decide (q ^ n ≤ 1) = true := decide_eq_true (pow_le_one₀ h h')
theorem one_le_power {q : ℝ} (h : 1 ≤ q) (n : ℕ) : decide (1 ≤ q ^ n) = true := decide_eq_true (one_le_pow₀ h)

/-! A number that changes in the same way in every round. -/

section
variable {R : Type}
def after (f : R → R) (s : R) : ℕ → R
  | 0 => s
  | j + 1 => f (after f s j)

variable {v : R → ℝ} {f : R → R} {s : R} {a c : ℝ}
theorem after_affine (hs : v s = a) (h : ∀ y, v (f y) = v y + c) : ∀ j : ℕ, v (after f s j) = a + c * (j : ℝ)
  | 0 => by rw [Nat.cast_zero, mul_zero, add_zero]; exact hs
  | j + 1 => by
    show v (f (after f s j)) = _
    rw [h, after_affine hs h j, Nat.cast_succ]; ring
theorem after_geometric (hs : v s = a) (h : ∀ y, v (f y) = c * v y) : ∀ j : ℕ, v (after f s j) = a * c ^ j
  | 0 => by rw [pow_zero, mul_one]; exact hs
  | j + 1 => by
    show v (f (after f s j)) = _
    rw [h, after_geometric hs h j, pow_succ]; ring
theorem after_power (b : ℕ) (hs : v s = a) (h : ∀ y, v (f y) = v y ^ b) : ∀ j : ℕ, v (after f s j) = a ^ (b ^ j)
  | 0 => by rw [pow_zero, pow_one]; exact hs
  | j + 1 => by
    show v (f (after f s j)) = _
    rw [h, after_power b hs h j, pow_succ, pow_mul]
end

/-! Rows of independent entries. -/

/-- The value of a function of the entries if those behind `j`, of which there are `r`, are still to be drawn. -/
def value (E : ℕ → Source β) (u : ℝ) : ℕ → ℕ → ((ℕ → β) → ℝ) → (ℕ → β) → ℝ
  | 0, _, f, ω => f ω
  | r + 1, j, f, ω => ((E j).test (fun v => value E u r (j+1) f (update ω j v)) u).getD 0
/-- There is a value at all of them. -/
def Valued (E : ℕ → Source β) (u : ℝ) : ℕ → ℕ → ((ℕ → β) → ℝ) → Prop
  | 0, _, _ => True
  | r + 1, j, f => Valued E u r (j+1) f ∧ ∀ ω, (E j).tame (fun v => value E u r (j+1) f (update ω j v)) u ∧ ∃ z, (E j).test (fun v => value E u r (j+1) f (update ω j v)) u = some z

/-- What `make` puts together of `n` entries. -/
def Source.fill [Nonempty β] (n : ℕ) (E : ℕ → Source β) (make : List β → γ) : Source γ where
  tame f u := Valued E u n 0 fun ω => f (make (first n ω))
  test f u := some (value E u n 0 (fun ω => f (make (first n ω))) fun _ => Classical.choice inferInstance)

/-- The function of a row with these entries. -/
def entries (xs : List β) : Fin 1 → ℕ → Option β := ![fun i => xs[i]?]
/-- Behind the row there is nothing. -/
theorem cells_done {r : ℕ → Option β} {n : ℕ} (h : ∀ i, n ≤ i → r i = none) (ω : ℕ → β) : ![cells r n ω] = entries (first n ω) := by
  refine congrArg (fun g => ![g]) (funext fun i => ?_)
  rw [first_get]
  unfold cells
  split_ifs with k
  · rfl
  · exact h i (Nat.not_lt.1 k)

theorem cells_done_of (p : γ → β) {r : ℕ → Option β} {n : ℕ} (h : ∀ i, n ≤ i → r i = none) (ω : ℕ → γ) : ![cells r n fun i => p (ω i)] = entries ((first n ω).map p) := by
  rw [cells_done h]
  exact congrArg entries List.map_map.symm

/-! Loops. -/

/-- The body `B` of a loop `m` times in itself, where `g` stands for the calls that are left. -/
def stage (B : ℕ → (ι → Option (D α)) → ι → Option (D α)) (g : ι → Option (D α)) : ℕ → ι → Option (D α)
  | 0 => g
  | m + 1 => B m (stage B g m)

/-- A loop is in the state `σ j ω` after `j` rounds, if the entries are `ω`. After `n` rounds it goes on with `rest ω`, or it fails with `fail` before. -/
structure Fills (B : ℕ → (ι → Option (D α)) → ι → Option (D α)) (σ : ℕ → (ℕ → β) → ι) (rest : (ℕ → β) → Option (D α)) (fail : Option α) (n : ℕ) (E : ℕ → Source β) : Prop where
  stop (m : ℕ) (g : ι → Option (D α)) (ω : ℕ → β) : B m g (σ n ω) = rest ω
  round (j : ℕ) (hj : j < n) (m : ℕ) (g : ι → Option (D α)) (ω : ℕ → β) : Draws (B m g (σ j ω)) (fun v => g (σ (j+1) (update ω j v))) fail (E j)

section
variable {B : ℕ → (ι → Option (D α)) → ι → Option (D α)} {σ : ℕ → (ℕ → β) → ι} {rest : (ℕ → β) → Option (D α)} {fail : Option α} {n : ℕ} {E : ℕ → Source β}

theorem Fills.stage (F : Fills B σ rest fail n E) {T : α → Option ℝ} {f : (ℕ → β) → ℝ} {u : ℝ} (hT : ∀ ω, Obs (rest ω) T (some (f ω))) (hu : ∀ a ∈ fail, T a = some u) (g : ι → Option (D α)) :
    ∀ r j, j + r = n → Valued E u r j f → ∀ m, r < m → ∀ ω, Obs (Rows.stage B g m (σ j ω)) T (some (value E u r j f ω))
  | 0, j, e, _, m + 1, _, ω => by
    obtain rfl : j = n := e
    show Obs (B m (Rows.stage B g m) (σ j ω)) T _
    rw [F.stop]; exact hT ω
  | r + 1, j, e, h, m + 1, hm, ω => by
    have here := F.round j (by omega) m (Rows.stage B g m) ω T _ u (h.2 ω).1 (fun v => F.stage hT hu g r (j+1) (by omega) h.1 m (by omega) (update ω j v)) hu
    obtain ⟨z, hz⟩ := (h.2 ω).2
    show Obs _ T (some (Option.getD _ 0))
    rw [hz] at here ⊢
    exact here
end

/-! Loops as they are written. -/

section
variable [Nonempty β] {Γ : List Binding.Ty} {A C : Binding.Ty} {ξ : Env} {ρ : Binding.Env Γ} {fail : Option C.denote} {n : ℕ} {E : ℕ → Source β} {make : List β → γ}
  {p : Binding.Expr Γ (.distribution C)} {i : Binding.Expr Γ A}

/-- A loop that calls itself. The program `e` behind it gets the state `after` for the rows. -/
theorem Fills.loop {b e : Binding.Expr (A :: .arrow A (.distribution C) :: Γ) (.distribution C)}
    {G : Option ((A.denote → Option (D C.denote)) → Option (A.denote → Option (D C.denote))) → Option (A.denote → Option (D C.denote))} (hG : Rounds.Recursive G)
    (hp : p = .app (.unary G (.lam (.lam b))) i) (σ : ℕ → (ℕ → β) → A.denote) (after : γ → A.denote) (hs : ∀ ω, i.evalDirect ξ ρ = some (σ 0 ω))
    (F : Fills (fun _ g s => Rounds.body b ξ ρ g s) σ (fun ω => e.evalDirect ξ (Binding.Env.cons (some (after (make (first n ω)))) (Binding.Env.cons none ρ))) fail n E)
    (same : ∀ j, j < n → ∀ g h ω, (∀ v, g (σ (j+1) (update ω j v)) = h (σ (j+1) (update ω j v))) → Rounds.body b ξ ρ g (σ j ω) = Rounds.body b ξ ρ h (σ j ω)) :
    Draws (p.evalDirect ξ ρ) (fun r => e.evalDirect ξ (Binding.Env.cons (some (after r)) (Binding.Env.cons none ρ))) fail (.fill n E make) := by
  intro T f u ok hT hu
  let ω : ℕ → β := fun _ => Classical.choice inferInstance
  subst hp
  let F' : (A.denote → Option (D C.denote)) → Option (A.denote → Option (D C.denote)) := fun g => some fun s => Rounds.body b ξ ρ g s
  have stages (m : ℕ) : Recursion.iterate F' m = Rows.stage (fun _ g s => Rounds.body b ξ ρ g s) (fun _ => none) m := by
    induction m with
    | zero => rfl
    | succ m ih => exact funext fun x => congrArg (fun g => Rounds.body b ξ ρ g x) ih
  have settled : ∀ r j, j + r = n → ∀ ω m, r + 1 ≤ m → Recursion.iterate F' m (σ j ω) = Recursion.iterate F' (r+1) (σ j ω) := by
    intro r
    induction r with
    | zero =>
      intro j e ω m hm
      obtain rfl : j = n := e
      obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      exact (F.stop 0 _ ω).trans (F.stop 0 _ ω).symm
    | succ r ih =>
      intro j e ω m hm
      obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      exact same j (by omega) _ _ ω fun v => ih (j+1) (by omega) _ m (by omega)
  have here := F.stage (fun ω => hT (make (first n ω))) hu (fun _ => none) n 0 (Nat.zero_add n) ok (n+1) (Nat.lt_succ_self n) ω
  rw [← stages] at here
  show Obs ((G (some F')).bind fun f => (i.evalDirect ξ ρ).bind f) T _
  rw [hs ω]
  cases hv : Recursion.iterate F' (n+1) (σ 0 ω) with
  | none => rw [hv] at here; cases here
  | some v =>
    rw [Rounds.valued hG hv (settled n 0 (Nat.zero_add n) ω)]
    rw [hv] at here; exact here

section
variable {c : Binding.Expr (.scalar .natural :: .arrow (.scalar .natural) (.arrow A (.distribution C)) :: Γ) (.arrow A (.distribution C))} {N : Binding.Expr Γ (.scalar .natural)}
  {B : ℕ → (A.denote → Option (D C.denote)) → A.denote → Option (D C.denote)} {M : ℕ}

/-- A recursion on natural numbers whose steps are the bodies of a loop. -/
def Counts (c : Binding.Expr (.scalar .natural :: .arrow (.scalar .natural) (.arrow A (.distribution C)) :: Γ) (.arrow A (.distribution C))) (ξ : Env) (ρ : Binding.Env Γ)
    (B : ℕ → (A.denote → Option (D C.denote)) → A.denote → Option (D C.denote)) : Prop :=
  (∀ k, c.evalDirect ξ (Binding.Env.cons (some (0 : ℕ)) (Binding.Env.cons (some k) ρ)) = some fun _ => zeroValue) ∧
  (∀ (k : ℕ → Option (A.denote → Option (D C.denote))) (m : ℕ),
      c.evalDirect ξ (Binding.Env.cons (some (m + 1 : ℕ)) (Binding.Env.cons (some k) ρ)) = c.evalDirect ξ (Binding.Env.cons (some (m + 1 : ℕ)) (Binding.Env.cons (some fun _ => k m) ρ))) ∧
  ∀ (g : A.denote → Option (D C.denote)) (m : ℕ), c.evalDirect ξ (Binding.Env.cons (some (m + 1 : ℕ)) (Binding.Env.cons (some fun _ => some g) ρ)) = some fun s => B m g s

/-! Such a recursion only reads the value below its argument. -/

theorem same_index {δ : Type} {k : ℕ → Option δ} {i : Option ℕ} {m : ℕ} (h : i = some m) : ((some k).bind fun f => i.bind f) = (some fun _ : ℕ => k m).bind fun f => i.bind f := by subst h; rfl
theorem same_function {δ ε : Type} {f f' : Option (δ → Option ε)} {x : Option δ} (h : f = f') : (f.bind fun f => x.bind f) = f'.bind fun f => x.bind f := by rw [h]
theorem same_next {d : Option (D β)} {k l : β → Option (D α)} (h : ∀ a, k a = l a) : bindValue d (some k) = bindValue d (some l) := by rw [funext h]
theorem same_next_real {d : Option (D β)} {k l : β → Option (D ℝ)} (h : ∀ a, k a = l a) : GraphFibre.realBindValue d (some k) = GraphFibre.realBindValue d (some l) := by rw [funext h]
theorem same_cases {δ : Type} {p : Option Bool} {x x' y y' : Option δ} (h : x = x') (h' : y = y') : Binding.conditionalValue p x y = Binding.conditionalValue p x' y' := by rw [h, h']
theorem same_function_of {δ ε : Type} {k l : δ → Option ε} (h : ∀ a, k a = l a) : some k = some l := congrArg some (funext h)
theorem same_seq {δ ε : Type} {x x' : Option δ} {y y' : Option ε} (h : x = x') (h' : y = y') : (x.bind fun _ => y) = x'.bind fun _ => y' := by rw [h, h']
theorem follows {δ ε : Type} {x : Option δ} {a : δ} {y : Option ε} (h : x = some a) : (x.bind fun _ => y) = y := by subst h; rfl
/-- The loop behind this value is called. -/
theorem recalls {ι : Type} {g : ι → Option (D α)} {i : Option ℕ} {m : ℕ} {x : Option ι} {a : ι} {T : α → Option ℝ} {u : Option ℝ} (hi : i = some m) (hx : x = some a) (h : Obs (g a) T u) :
    Obs (((some fun _ : ℕ => some g).bind fun f => i.bind f).bind fun f => x.bind f) T u := by subst hi hx; exact h

/-- It has a value for every number. -/
theorem Counts.value {p : Binding.Expr Γ (.arrow A (.distribution C))} (hp : p = .app (.unary Recursion.fixedValue (.lam (.lam c))) N) (hN : N.evalDirect ξ ρ = some M) (h : Counts c ξ ρ B) :
    p.evalDirect ξ ρ = some (Rows.stage B (fun _ => zeroValue) M) := by
  subst hp
  obtain ⟨zero, once, next⟩ := h
  let F' : (ℕ → Option (A.denote → Option (D C.denote))) → Option (ℕ → Option (A.denote → Option (D C.denote))) :=
    fun k => some fun m => c.evalDirect ξ (Binding.Env.cons (some m) (Binding.Env.cons (some k) ρ))
  have reached : ∀ m l, m < l → Recursion.iterate F' l m = some (Rows.stage B (fun _ => zeroValue) m) := by
    intro m
    induction m with
    | zero =>
      intro l hl
      obtain ⟨l, rfl⟩ : ∃ k, l = k + 1 := ⟨l - 1, by omega⟩
      exact zero _
    | succ m ih =>
      intro l hl
      obtain ⟨l, rfl⟩ : ∃ k, l = k + 1 := ⟨l - 1, by omega⟩
      have e := ih l (by omega)
      refine (once _ m).trans ?_
      rw [e]; exact next _ m
  have there : (Recursion.fixedValue (some F')).bind (fun f => f M) = some (Rows.stage B (fun _ => zeroValue) M) :=
    Recursion.settle_eq_some (M+1) fun l hl => reached M l (by omega)
  show ((Recursion.fixedValue (some F')).bind fun f => (N.evalDirect ξ ρ).bind f) = _
  rw [hN]
  exact there

/-- So this number is in the domain of the recursion. -/
theorem Counts.asked {p : Binding.Expr Γ (.scalar .bool)} (hp : p = .mem (.domain (.unary Recursion.fixedValue (.lam (.lam c)) : Binding.Expr Γ (.arrow (.scalar .natural) (.arrow A (.distribution C))))) N) (hN : N.evalDirect ξ ρ = some M) (h : Counts c ξ ρ B) :
    p.evalDirect ξ ρ = some true := by
  subst hp
  have v := Counts.value (p := .app (.unary Recursion.fixedValue (.lam (.lam c))) N) rfl hN h
  generalize (.unary Recursion.fixedValue (.lam (.lam c)) : Binding.Expr Γ (.arrow (.scalar .natural) (.arrow A (.distribution C)))) = f at v ⊢
  have v : ((f.evalDirect ξ ρ).bind fun f => (N.evalDirect ξ ρ).bind f) = some (Rows.stage B (fun _ => zeroValue) M) := v
  show Binding.memberValue (Binding.inputDomain (f.evalDirect ξ ρ)) (N.evalDirect ξ ρ) = some true
  rw [hN] at v ⊢
  cases hf : f.evalDirect ξ ρ with
  | none => rw [hf] at v; cases v
  | some f =>
    rw [hf] at v
    have v : f M = some (Rows.stage B (fun _ => zeroValue) M) := v
    simp [Binding.memberValue, Binding.inputDomain, v]
theorem Counts.defined {p : Binding.Expr Γ (.scalar .bool)} (hp : p = .defined (.app (.unary Recursion.fixedValue (.lam (.lam c)) : Binding.Expr Γ (.arrow (.scalar .natural) (.arrow A (.distribution C)))) N)) (hN : N.evalDirect ξ ρ = some M) (h : Counts c ξ ρ B) :
    p.evalDirect ξ ρ = some true := by
  subst hp
  show Binding.definedValue ((Binding.Expr.app (.unary Recursion.fixedValue (.lam (.lam c)) : Binding.Expr Γ (.arrow (.scalar .natural) (.arrow A (.distribution C)))) N).evalDirect ξ ρ) = some true
  rw [Counts.value rfl hN h]; rfl
theorem Fills.counted {q : Binding.Expr Γ (.arrow A (.distribution C))} {e : Binding.Expr (A :: .scalar .natural :: .arrow (.scalar .natural) (.arrow A (.distribution C)) :: Γ) (.distribution C)} (hp : p = .app q i) (hq : q = .app (.unary Recursion.fixedValue (.lam (.lam c))) N) (hN : N.evalDirect ξ ρ = some M)
    (enough : n < M) (h : Counts c ξ ρ B) (σ : ℕ → (ℕ → β) → A.denote) (after : γ → A.denote) (hs : ∀ ω, i.evalDirect ξ ρ = some (σ 0 ω))
    (F : Fills B σ (fun ω => e.evalDirect ξ (Binding.Env.cons (some (after (make (first n ω)))) (Binding.Env.cons none (Binding.Env.cons none ρ)))) fail n E) :
    Draws (p.evalDirect ξ ρ) (fun r => e.evalDirect ξ (Binding.Env.cons (some (after r)) (Binding.Env.cons none (Binding.Env.cons none ρ)))) fail (.fill n E make) := by
  intro T f u ok hT hu
  let ω : ℕ → β := fun _ => Classical.choice inferInstance
  subst hp
  have v := Counts.value hq hN h
  show Obs ((q.evalDirect ξ ρ).bind fun f => (i.evalDirect ξ ρ).bind f) T _
  rw [hs ω, v]
  exact F.stage (fun ω => hT (make (first n ω))) hu _ n 0 (Nat.zero_add n) ok M enough ω
end
end
/-! Recursions that write an entry behind the row that they return for the number below. -/

/-- What the last entry says of the value. -/
theorem value_last {E : ℕ → Source β} {u : ℝ} : ∀ r j (f : (ℕ → β) → ℝ) (ω : ℕ → β),
    value E u (r+1) j f ω = value E u r j (fun ω => ((E (j+r)).test (fun v => f (update ω (j+r) v)) u).getD 0) ω
  | 0, _, _, _ => rfl
  | r + 1, j, f, ω => by
    show ((E j).test (fun v => value E u (r+1) (j+1) f (update ω j v)) u).getD 0 = ((E j).test (fun v => value E u r (j+1) _ (update ω j v)) u).getD 0
    simp_rw [value_last r (j+1) f, show j + 1 + r = j + (r + 1) by omega]
theorem valued_last {E : ℕ → Source β} {u : ℝ} : ∀ r j (f : (ℕ → β) → ℝ), Valued E u (r+1) j f →
    Valued E u r j (fun ω => ((E (j+r)).test (fun v => f (update ω (j+r) v)) u).getD 0) ∧ ∀ ω, (E (j+r)).tame (fun v => f (update ω (j+r) v)) u ∧ ∃ z, (E (j+r)).test (fun v => f (update ω (j+r) v)) u = some z
  | 0, _, _, h => ⟨trivial, h.2⟩
  | r + 1, j, f, h => by
    obtain ⟨a, b⟩ := valued_last r (j+1) f h.1
    have e : j + 1 + r = j + (r + 1) := by omega
    rw [e] at a b
    refine ⟨⟨a, fun ω => ?_⟩, b⟩
    have c := h.2 ω
    simp_rw [value_last r (j+1) f, e] at c
    exact c

/-- For zero the function returns `out 0`, and for the next number it draws an entry behind what it returned before. -/
structure Grows (B : (ℕ → Option (D α)) → ℕ → Option (D α)) (out : ℕ → (ℕ → β) → α) (fail : Option α) (n : ℕ) (E : ℕ → Source β) : Prop where
  start (g : ℕ → Option (D α)) (ω : ℕ → β) : B g 0 = some (.dirac (out 0 ω))
  next (j : ℕ) (hj : j < n) (g : ℕ → Option (D α)) (T : α → Option ℝ) (u : ℝ) (U : Option ℝ) (failed : ∀ a ∈ fail, T a = some u)
    (before : ∀ T' : α → Option ℝ, (∀ a ∈ fail, T' a = some u) →
      (∀ (ω : ℕ → β) (f : β → ℝ), (E j).tame f u → (∀ v, T (out (j+1) (update ω j v)) = some (f v)) → T' (out j ω) = (E j).test f u) → Obs (g j) T' U) : Obs (B g (j+1)) T U
  same (j : ℕ) (hj : j < n) (g h : ℕ → Option (D α)) (hs : g j = h j) : B g (j+1) = B h (j+1)

theorem Grows.stage [Nonempty β] {B : (ℕ → Option (D α)) → ℕ → Option (D α)} {out : ℕ → (ℕ → β) → α} {fail : Option α} {n : ℕ} {E : ℕ → Source β} (G : Grows B out fail n E) (g : ℕ → ℕ → Option (D α))
    (hg : ∀ l, g (l+1) = B (g l)) : ∀ j, j ≤ n → (∀ l, j < l → g l j = g (j+1) j) ∧
      ∀ (T : α → Option ℝ) (f : (ℕ → β) → ℝ) (u : ℝ), (∀ ω, T (out j ω) = some (f ω)) → (∀ a ∈ fail, T a = some u) → Valued E u j 0 f → ∀ ω, Obs (g (j+1) j) T (some (value E u j 0 f ω))
  | 0, _ => by
    have here (l : ℕ) (ω : ℕ → β) : g (l+1) 0 = some (.dirac (out 0 ω)) := by rw [hg]; exact G.start _ ω
    refine ⟨fun l hl => ?_, fun T f u hT _ _ ω => ?_⟩
    · obtain ⟨l, rfl⟩ : ∃ k, l = k + 1 := ⟨l - 1, by omega⟩
      obtain ⟨ω⟩ : Nonempty (ℕ → β) := inferInstance
      rw [here l ω, here 0 ω]
    · rw [here 0 ω]; exact hT ω
  | j + 1, hj => by
    obtain ⟨a, b⟩ := Grows.stage G g hg j (by omega)
    refine ⟨fun l hl => ?_, fun T f u hT hu ok ω => ?_⟩
    · obtain ⟨l, rfl⟩ : ∃ k, l = k + 1 := ⟨l - 1, by omega⟩
      rw [hg, hg]
      exact G.same j (by omega) _ _ ((a l (by omega)).trans (a (j+1) (by omega)).symm)
    · rw [hg]
      obtain ⟨c, d⟩ := valued_last j 0 f ok
      rw [Nat.zero_add] at c d
      refine G.next j (by omega) _ T u _ hu fun T' hf hr => ?_
      rw [value_last j 0 f ω, Nat.zero_add]
      refine b T' _ u (fun ω => ?_) hf c ω
      obtain ⟨t, z, hz⟩ := d ω
      rw [hr ω _ t fun v => hT _, hz]; rfl

/-- Such a recursion for a number. -/
theorem Grows.counted [Nonempty β] {Γ : List Binding.Ty} {C : Binding.Ty} {ξ : Env} {ρ : Binding.Env Γ} {rest : γ → Option (D C.denote)} {fail : Option C.denote} {n : ℕ} {E : ℕ → Source β} {make : List β → γ}
    {p : Binding.Expr Γ (.distribution C)} {N : Binding.Expr Γ (.scalar .natural)} {b : Binding.Expr (.scalar .natural :: .arrow (.scalar .natural) (.distribution C) :: Γ) (.distribution C)}
    {G : Option ((ℕ → Option (D C.denote)) → Option (ℕ → Option (D C.denote))) → Option (ℕ → Option (D C.denote))} (hG : Rounds.Recursive G)
    (hp : p = .app (.unary G (.lam (.lam b))) N) (hN : N.evalDirect ξ ρ = some n) (out : ℕ → (ℕ → β) → C.denote) (hl : ∀ ω, some (.dirac (out n ω)) = rest (make (first n ω))) (F : Grows (Rounds.body b ξ ρ) out fail n E) :
    Draws (p.evalDirect ξ ρ) rest fail (.fill n E make) := by
  subst hp
  let F' : (ℕ → Option (D C.denote)) → Option (ℕ → Option (D C.denote)) := fun g => some fun s => Rounds.body b ξ ρ g s
  obtain ⟨a, f⟩ := F.stage (fun l => Recursion.iterate F' l) (fun _ => rfl) n le_rfl
  intro T t u ok hT hu
  have here := f T _ u (fun ω => by have h := hT (make (first n ω)); rw [← hl ω] at h; exact h) hu ok fun _ => Classical.choice inferInstance
  show Obs ((G (some F')).bind fun f => (N.evalDirect ξ ρ).bind f) T _
  rw [hN]
  cases hv : Recursion.iterate F' (n+1) n with
  | none => rw [show Recursion.iterate F' (n+1) n = none from hv] at here; cases here
  | some v =>
    rw [Rounds.valued hG hv fun m hm => a m (by omega)]
    rw [show Recursion.iterate F' (n+1) n = some v from hv] at here; exact here

/-- A row without draws. Its entries are programs that return one value. -/
theorem certain [Nonempty β] {d : Option (D α)} {out : (Fin 1 → ℕ → Option β) → α} {fail : Option α} {n : ℕ} {E : ℕ → Source β} {g : ℕ → Option β} (v : ℕ → β) (hd : d = some (.dirac (out ![g])))
    (hg : ∀ i, g i = if i < n then some (v i) else none) (hE : ∀ j, j < n → ∀ f u, (E j).test f u = some (f (v j))) : Draws d (fun r => some (.dirac (out r))) fail (.fill n E entries) := by
  intro T f u _ hT _
  have values : ∀ r j, j + r = n → ∀ (f : (ℕ → β) → ℝ) (ω : ℕ → β), value E u r j f ω = f fun i => if j ≤ i ∧ i < n then v i else ω i := by
    intro r
    induction r with
    | zero =>
      intro j e f ω
      refine congrArg f (funext fun i => (if_neg fun h => ?_).symm)
      omega
    | succ r ih =>
      intro j e f ω
      show ((E j).test _ u).getD 0 = _
      rw [hE j (by omega)]
      refine (ih (j+1) (by omega) f _).trans (congrArg f (funext fun i => ?_))
      by_cases h : i = j
      · subst h; rw [if_neg (by omega), if_pos (by omega), update_self]
      · rw [update_of_ne h]
        by_cases h' : j + 1 ≤ i ∧ i < n
        · rw [if_pos h', if_pos (by omega)]
        · rw [if_neg h', if_neg (by omega)]
  subst hd
  show T (out ![g]) = some (value E u n 0 _ _)
  rw [values n 0 (Nat.zero_add n)]
  refine Eq.trans (congrArg (fun r => T (out r)) ?_) (hT _)
  refine congrArg (fun g => ![g]) (funext fun i => ?_)
  rw [hg, first_get]
  by_cases h : i < n
  · rw [if_pos h, if_pos h, if_pos ⟨Nat.zero_le i, h⟩]
  · rw [if_neg h, if_neg h]
#qsym_check_axioms certain
#qsym_check_axioms cells_done
#qsym_check_axioms Grows.counted
#qsym_check_axioms Fills.loop
#qsym_check_axioms Fills.counted
#qsym_check_axioms Counts.defined
#qsym_check_axioms Counts.asked
#qsym_check_axioms after_affine
#qsym_check_axioms after_geometric
#qsym_check_axioms after_power
#qsym_check_axioms cells_write
#qsym_check_axioms cells_first
end QSym.Distribution.Rows
