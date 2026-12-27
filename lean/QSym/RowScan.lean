import QSym.JoinedRows
import QSym.AutomatonPower
import QSym.Ballot
import QSym.RandomWord

/-! Programs that read a row which was drawn, one entry in every round of a loop,
and keep a state. What they return is what a machine says of the entries, whose
law is known if it has finitely many states. -/
noncomputable section
namespace QSym.Known
/-- A function has a value at this place, or it has none. -/
theorem in_domain {α β : Type} {f : Option (α → Option β)} {g : α → Option β} {x : Option α} {a : α} {y : β} (hf : f = some g) (hx : x = some a) (h : g a = some y) :
    Binding.memberValue (Binding.inputDomain f) x = some true := by
  subst hf hx; simp [Binding.memberValue, Binding.inputDomain, h]
theorem not_in_domain {α β : Type} {f : Option (α → Option β)} {g : α → Option β} {x : Option α} {a : α} (hf : f = some g) (hx : x = some a) (h : g a = none) :
    Binding.memberValue (Binding.inputDomain f) x = some false := by
  subst hf hx; simp [Binding.memberValue, Binding.inputDomain, h]
/-- Two truth values are compared, of which one is known. -/
theorem equal_right {p q : Option Bool} {a b : Bool} (hp : p = some a) (hq : q = some b) : Functions.eqB.apply p q = some (bif b then a else !a) := by subst hp hq; cases a <;> cases b <;> exact if_pos trivial
theorem equal_left {p q : Option Bool} {a b : Bool} (hp : p = some a) (hq : q = some b) : Functions.eqB.apply p q = some (bif a then b else !b) := by subst hp hq; cases a <;> cases b <;> exact if_pos trivial
/-- They are the same value, or one is the other value than this one. -/
theorem equal_same {p q : Option Bool} {a : Bool} (hp : p = some a) (hq : q = some a) : Functions.eqB.apply p q = some true := by subst hp hq; cases a <;> exact if_pos trivial
theorem equal_not_left {p q : Option Bool} {a : Bool} (hp : p = some !a) (hq : q = some a) : Functions.eqB.apply p q = some false := by subst hp hq; cases a <;> exact if_pos trivial
theorem equal_not_right {p q : Option Bool} {a : Bool} (hp : p = some a) (hq : q = some !a) : Functions.eqB.apply p q = some false := by subst hp hq; cases a <;> exact if_pos trivial
end QSym.Known

namespace QSym.Distribution.Rows
open RealTerm Cylinder MeasureTheory Function
variable {α β γ : Type}

/-! Places of a row. -/

/-- `t` places are left. -/
theorem fits {j t n : ℕ} {a b c : ℝ} (h : j + t ≤ n) (hj : (j : ℝ) = a) (ht : (t : ℝ) = b) (hn : (n : ℝ) = c) : decide (a + b ≤ c) = true := by
  subst hj ht hn; exact decide_eq_true (by exact_mod_cast h)
/-- This is one of them. -/
theorem among {j t n : ℕ} (k : ℕ) (h : j + t ≤ n) (hk : k.blt t = true) : j + k < n := Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.blt_eq.mp hk) j) h
/-- They are not. -/
theorem misses {j t n : ℕ} {a b c : ℝ} (h : n < j + t) (hj : (j : ℝ) = a) (ht : (t : ℝ) = b) (hn : (n : ℝ) = c) : decide (c + 1 ≤ a + b) = true := by
  subst hj ht hn; exact decide_eq_true (by exact_mod_cast h)
theorem cast_next {j : ℕ} {a : ℝ} (h : (j : ℝ) = a) : ((j + 1 : ℕ) : ℝ) = a + 1 := by rw [Nat.cast_succ, h]

/-! Loops that read one entry in every round. -/

section
variable {ι σ δ : Type} {n : ℕ}

/-- A program that returns this as a success. -/
def success (x : α) : D (D α) := .dirac (.dirac x)

/-- What the function `B` returns if it is so many times in itself is the value of a loop. -/
def Loops (d : Option δ) (B : ℕ → (ι → Option δ) → ι → Option δ) (n : ℕ) (a : ι) : Prop := ∀ v, (∀ g m, n < m → stage B g m a = some v) → d = some v

/-- In the state `s` a loop goes on, or it returned `out s`. An entry leads from one state to another one. -/
structure Scans (B : ℕ → (ι → Option δ) → ι → Option δ) (enc : ℕ → σ → ι) (live : σ → Bool) (step : σ → β → σ) (out : σ → δ) (r : Fin n → β) : Prop where
  stop (s : σ) : live s = true → ∀ m g, B m g (enc n s) = some (out s)
  round (s : σ) : live s = true → ∀ (j : ℕ) (hj : j < n) (m : ℕ) (g : ι → Option δ) (b : β), r ⟨j, hj⟩ = b → B m g (enc j s) = bif live (step s b) then g (enc (j+1) (step s b)) else some (out (step s b))
  ended (s : σ) : live s = false → ∀ b, step s b = s

theorem both_bits {P : Bool → Prop} (f : P false) (t : P true) : ∀ b, P b
  | false => f
  | true => t
/-- The function of a loop is called for this state. -/
theorem calls {g : ι → Option δ} {x : Option ι} {a : ι} (hx : x = some a) : ((some g).bind fun g => x.bind g) = g a := by subst hx; rfl
/-- It goes on with this state. -/
theorem goes_on {live : Bool} {x y z : Option δ} (hl : live = true) (h : x = y) : x = bif live then y else z := by rw [hl]; exact h
/-- It returns something. -/
theorem goes_out {live : Bool} {x y z : Option δ} (hl : live = false) (h : x = z) : x = bif live then y else z := by rw [hl]; exact h

private theorem stays {live : σ → Bool} {step : σ → β → σ} (ended : ∀ s, live s = false → ∀ b, step s b = s) {s : σ} (h : live s = false) : ∀ xs : List β, xs.foldl step s = s
  | [] => rfl
  | b :: xs => by rw [List.foldl_cons, ended s h b]; exact stays ended h xs

section
variable {Γ : List Binding.Ty} {A C T : Binding.Ty} {ξ : Env} {ρ : Binding.Env Γ} {p : Binding.Expr Γ (.distribution C)} {i : Binding.Expr Γ A} {a : A.denote}
private theorem stages (B : (A.denote → Option T.denote) → A.denote → Option T.denote) (m : ℕ) : Recursion.iterate (fun g => some fun s => B g s) m = stage (fun _ g s => B g s) (fun _ => none) m := by
  induction m with
  | zero => rfl
  | succ m ih => exact funext fun x => congrArg (fun g => B g x) ih
/-- A loop that calls itself. Its results can be numbers or laws. -/
theorem Loops.itself {p : Binding.Expr Γ T} {b : Binding.Expr (A :: .arrow A T :: Γ) T} (hp : p = .app (.unary Recursion.fixedValue (.lam (.lam b))) i) (hs : i.evalDirect ξ ρ = some a) :
    Loops (p.evalDirect ξ ρ) (fun _ g s => b.evalDirect ξ (Binding.Env.cons (some s) (Binding.Env.cons (some g) ρ))) n a := fun v h => by
  subst hp
  let B := fun (g : A.denote → Option T.denote) s => b.evalDirect ξ (Binding.Env.cons (some s) (Binding.Env.cons (some g) ρ))
  have e : Recursion.settle (fun j => Recursion.iterate (fun g => some fun s => B g s) j a) = some v := Recursion.settle_eq_some (n+1) fun m hm => (congrFun (stages B m) a).trans (h _ m hm)
  show ((Recursion.fixedValue (some fun g => some fun s => B g s)).bind fun f => (i.evalDirect ξ ρ).bind f) = _
  rw [hs]
  exact e
/-- One that is written as a kernel. -/
theorem Loops.kernel {b : Binding.Expr (A :: .arrow A (.distribution C) :: Γ) (.distribution C)} (hp : p = .app (.unary Atomic.functionValue (.lam (.lam b))) i) (hs : i.evalDirect ξ ρ = some a) :
    Loops (p.evalDirect ξ ρ) (fun _ g s => b.evalDirect ξ (Binding.Env.cons (some s) (Binding.Env.cons (some g) ρ))) n a := fun v h => by
  subst hp
  let B := fun (g : A.denote → Option (D C.denote)) s => b.evalDirect ξ (Binding.Env.cons (some s) (Binding.Env.cons (some g) ρ))
  have e : Recursion.settle (fun j => Recursion.iterate (fun g => some fun s => B g s) j a) = some v := Recursion.settle_eq_some (n+1) fun m hm => (congrFun (stages (T := .distribution C) B m) a).trans (h _ m hm)
  show ((Atomic.functionValue (some fun g => some fun s => B g s)).bind fun f => (i.evalDirect ξ ρ).bind f) = _
  rw [hs]
  show (Recursion.settle fun j => Recursion.iterate _ j a).orElse (fun _ => Atomic.kernelValueAt (fun k y => (some fun s => B k s).bind (· y)) a) = _
  rw [e]; rfl
/-- One whose result is returned. -/
theorem returns {x : Binding.Expr Γ T} {v : T.denote} (h : x.evalDirect ξ ρ = some v) : (Binding.Expr.unary (b := .distribution T) Distribution.diracValue x).evalDirect ξ ρ = some (Presentation.dirac v) := Known.dirac h
/-- One that is asked for a number of rounds. -/
theorem Loops.counted {q : Binding.Expr Γ (.arrow A (.distribution C))} {c : Binding.Expr (.scalar .natural :: .arrow (.scalar .natural) (.arrow A (.distribution C)) :: Γ) (.arrow A (.distribution C))} {N : Binding.Expr Γ (.scalar .natural)}
    {B : ℕ → (A.denote → Option (D C.denote)) → A.denote → Option (D C.denote)} {M : ℕ} (hp : p = .app q i) (hq : q = .app (.unary Recursion.fixedValue (.lam (.lam c))) N) (hN : N.evalDirect ξ ρ = some M) (enough : n < M) (h : Counts c ξ ρ B) (hs : i.evalDirect ξ ρ = some a) :
    Loops (p.evalDirect ξ ρ) B n a := fun v e => by
  subst hp
  show ((q.evalDirect ξ ρ).bind fun f => (i.evalDirect ξ ρ).bind f) = _
  rw [hs, Counts.value hq hN h]
  exact e _ M enough

/-- Such a recursion can also have points at the functions of the loop as its values. -/
def Points (c : Binding.Expr (.scalar .natural :: .arrow (.scalar .natural) (.distribution (.arrow A (.distribution C))) :: Γ) (.distribution (.arrow A (.distribution C)))) (ξ : Env) (ρ : Binding.Env Γ)
    (B : ℕ → (A.denote → Option (D C.denote)) → A.denote → Option (D C.denote)) : Prop :=
  (∀ k, c.evalDirect ξ (Binding.Env.cons (some (0 : ℕ)) (Binding.Env.cons (some k) ρ)) = some (.dirac fun _ => zeroValue)) ∧
  (∀ (k : ℕ → Option (D (A.denote → Option (D C.denote)))) (m : ℕ),
      c.evalDirect ξ (Binding.Env.cons (some (m + 1 : ℕ)) (Binding.Env.cons (some k) ρ)) = c.evalDirect ξ (Binding.Env.cons (some (m + 1 : ℕ)) (Binding.Env.cons (some fun _ => k m) ρ))) ∧
  ∀ (g : A.denote → Option (D C.denote)) (m : ℕ), c.evalDirect ξ (Binding.Env.cons (some (m + 1 : ℕ)) (Binding.Env.cons (some fun _ => some (.dirac g)) ρ)) = some (.dirac fun s => B m g s)
/-- The body of the loop at such a point. -/
theorem at_point {t : Binding.Expr Γ (.distribution (.arrow A (.distribution C)))} {e : Binding.Expr Γ (.distribution (.arrow A (.distribution C)))} {b : Binding.Expr (A :: .arrow A (.distribution C) :: Γ) (.distribution C)} {g : A.denote → Option (D C.denote)}
    (ht : t = .binary bindValue e (.lam (.unary (a := .arrow A (.distribution C)) (b := .distribution (.arrow A (.distribution C))) diracValue (.lam b)))) (h : e.evalDirect ξ ρ = some (.dirac g)) : t.evalDirect ξ ρ = some (.dirac fun s => b.evalDirect ξ (Binding.Env.cons (some s) (Binding.Env.cons (some g) ρ))) := by
  subst ht; show bindValue (e.evalDirect ξ ρ) _ = _; rw [h]; rfl
theorem Points.value {f : Binding.Expr Γ (.distribution (.arrow A (.distribution C)))} {c : Binding.Expr (.scalar .natural :: .arrow (.scalar .natural) (.distribution (.arrow A (.distribution C))) :: Γ) (.distribution (.arrow A (.distribution C)))}
    {N : Binding.Expr Γ (.scalar .natural)} {B : ℕ → (A.denote → Option (D C.denote)) → A.denote → Option (D C.denote)} {M : ℕ} (hf : f = .app (.unary Recursion.fixedValue (.lam (.lam c))) N) (hN : N.evalDirect ξ ρ = some M) (h : Points c ξ ρ B) :
    f.evalDirect ξ ρ = some (.dirac (stage B (fun _ => zeroValue) M)) := by
  subst hf
  obtain ⟨zero, once, next⟩ := h
  let F' : (ℕ → Option (D (A.denote → Option (D C.denote)))) → Option (ℕ → Option (D (A.denote → Option (D C.denote)))) :=
    fun k => some fun m => c.evalDirect ξ (Binding.Env.cons (some m) (Binding.Env.cons (some k) ρ))
  have reached : ∀ m l, m < l → Recursion.iterate F' l m = some (.dirac (stage B (fun _ => zeroValue) m)) := by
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
  have there : (Recursion.fixedValue (some F')).bind (fun f => f M) = some (.dirac (stage B (fun _ => zeroValue) M)) :=
    Recursion.settle_eq_some (M+1) fun l hl => reached M l (by omega)
  show ((Recursion.fixedValue (some F')).bind fun f => (N.evalDirect ξ ρ).bind f) = _
  rw [hN]
  exact there
/-- The loop at such a point. -/
theorem Loops.staged {q : Binding.Expr Γ (.arrow A (.distribution C))} {B : ℕ → (A.denote → Option (D C.denote)) → A.denote → Option (D C.denote)} {M : ℕ} (hp : p = .app q i) (hq : q.evalDirect ξ ρ = some (stage B (fun _ => zeroValue) M)) (enough : n < M)
    (hs : i.evalDirect ξ ρ = some a) : Loops (p.evalDirect ξ ρ) B n a := fun v e => by
  subst hp
  show ((q.evalDirect ξ ρ).bind fun f => (i.evalDirect ξ ρ).bind f) = _
  rw [hs, hq]
  exact e _ M enough
end
/-- The first program of two that return a program gets the same value. -/
theorem same_first {β γ : Type} {d d' : Option (D β)} {k : Option (β → Option (D γ))} (h : d = d') : bindValue d k = bindValue d' k := by rw [h]
/-- Such a loop is called for this state. -/
theorem recalled {g : ι → Option δ} {i : Option ℕ} {m : ℕ} {x : Option ι} {a : ι} (hi : i = some m) (hx : x = some a) : ((some fun _ : ℕ => some g).bind fun f => i.bind f).bind (fun f => x.bind f) = g a := by subst hi hx; rfl

/-- A state in which it does not go on. -/
theorem ends {P : Prop} {b : Bool} (e : b = false) (h : b = true) : P := by rw [e] at h; cases h

/-! Numbers above a barrier. The state is the distance to it, or there is none below. -/

theorem heights {P : Option ℕ → Prop} (below : P none) (lowest : P (some 0)) (higher : ∀ h, P (some (h+1))) : ∀ s, P s
  | none => below
  | some 0 => lowest
  | some (h+1) => higher h
theorem any_height {P : Option ℕ → Prop} (below : P none) (above : ∀ h, P (some h)) : ∀ s, P s
  | none => below
  | some h => above h
theorem below_stays : ∀ s : Option ℕ, s.isSome = false → ∀ b, Ballot.step s b = s
  | none, _, _ => rfl
theorem below_stays_flipped : ∀ s : Option ℕ, s.isSome = false → ∀ b, Ballot.step s (!b) = s
  | none, _, _ => rfl
/-- What is returned at the end says whether this is the last one. -/
theorem around {Y : Option ℕ → ℕ → (ι → Option δ) → Option δ} {out : Bool → δ} {k : ℕ} (below : ∀ h, h < k → ∀ m g, Y (some h) m g = some (out false)) (there : ∀ m g, Y (some k) m g = some (out true))
    (above : ∀ h, k < h → ∀ m g, Y (some h) m g = some (out false)) : ∀ s : Option ℕ, s.isSome = true → ∀ m g, Y s m g = some (out (Ballot.accept k s))
  | some h, _, m, g => by
    rcases lt_trichotomy h k with l | rfl | l
    · rw [below h l, show Ballot.accept k (some h) = false from decide_eq_false fun e => l.ne (Option.some.inj e)]
    · rw [there, show Ballot.accept h (some h) = true from decide_eq_true rfl]
    · rw [above h l, show Ballot.accept k (some h) = false from decide_eq_false fun e => l.ne' (Option.some.inj e)]

/-- What the loop returns for the entries of the row. -/
theorem Scans.value {d : Option δ} {B : ℕ → (ι → Option δ) → ι → Option δ} {live : σ → Bool} {step : σ → β → σ} {out : σ → δ} {r : Fin n → β} {s : σ}
    (enc : ℕ → σ → ι) (l : Loops d B n (enc 0 s)) (hl : live s = true) (F : Scans B enc live step out r) : d = some (out ((List.ofFn r).foldl step s)) := by
  have reach : ∀ g k j, j + k = n → ∀ s, live s = true → ∀ m, k < m → stage B g m (enc j s) = some (out (((List.ofFn r).drop j).foldl step s)) := by
    intro g k
    induction k with
    | zero =>
      intro j e s h m hm
      obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      obtain rfl : j = n := e
      rw [List.drop_eq_nil_of_le (by rw [List.length_ofFn])]
      exact F.stop s h _ _
    | succ k ih =>
      intro j e s h m hm
      obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      have hj : j < n := by omega
      rw [List.drop_eq_getElem_cons (by rw [List.length_ofFn]; exact hj), List.getElem_ofFn, List.foldl_cons]
      refine (F.round s h j hj _ _ _ rfl).trans ?_
      cases l : live (step s (r ⟨j, hj⟩)) with
      | true => exact ih (j+1) (by omega) _ l m (by omega)
      | false => rw [stays F.ended l]; rfl
  exact l _ fun g m hm => reach g n 0 (Nat.zero_add n) s hl m hm
end

/-! Loops that look for a word. -/

section
variable {ι δ : Type} {n : ℕ}

/-- What is so if the entries from `i` on are those of a word, or if one of them is another one. -/
def Compared (r : Fin n → Bool) (yes no : Prop) : List Bool → ℕ → Prop
  | [], _ => yes
  | w :: ws, i => ∀ h : i < n, (r ⟨i, h⟩ = w → Compared r yes no ws (i+1)) ∧ (r ⟨i, h⟩ = !w → no)

theorem Compared.decides {r : Fin n → Bool} {yes no : Prop} : ∀ (ws : List Bool) (i : ℕ), Compared r yes no ws i → i + ws.length ≤ n →
    (ws <+: (List.ofFn r).drop i → yes) ∧ (¬ws <+: (List.ofFn r).drop i → no)
  | [], _, h, _ => ⟨fun _ => h, fun k => absurd (List.nil_prefix) k⟩
  | w :: ws, i, h, l => by
    have l : i + (ws.length + 1) ≤ n := l
    have hi : i < n := by omega
    obtain ⟨a, b⟩ := h hi
    rw [List.drop_eq_getElem_cons (by rw [List.length_ofFn]; exact hi), List.getElem_ofFn, List.cons_prefix_cons]
    by_cases e : r ⟨i, hi⟩ = w
    · obtain ⟨c, d⟩ := Compared.decides ws (i+1) (a e) (by omega)
      exact ⟨fun k => c k.2, fun k => d fun j => k ⟨e.symm, j⟩⟩
    · exact ⟨fun k => absurd k.1.symm e, fun _ => b (Bool.eq_not_of_ne e)⟩

/-- As long as `t` entries are left a loop compares the next ones with a word, and it returns whether it found it. -/
structure Finds (B : ℕ → (ι → Option δ) → ι → Option δ) (enc : ℕ → ι) (t : ℕ) (word : List Bool) (out : Bool → δ) (r : Fin n → Bool) : Prop where
  round (j : ℕ) (h : j + t ≤ n) (m : ℕ) (g : ι → Option δ) : Compared r (B m g (enc j) = some (out true)) (B m g (enc j) = g (enc (j+1))) word j
  ended (j : ℕ) (h : n < j + t) (m : ℕ) (g : ι → Option δ) : B m g (enc j) = some (out false)

/-- So it says whether the word is among the entries, of which the last ones can be left out. -/
theorem Finds.first {d : Option δ} {B : ℕ → (ι → Option δ) → ι → Option δ} {t : ℕ} {word : List Bool} {out : Bool → δ} {r : Fin n → Bool} {k : ℕ}
    (enc : ℕ → ι) (l : Loops d B n (enc 0)) (some_ : 0 < word.length) (hk : word.length + k = t) (F : Finds B enc t word out r) : d = some (out (Automaton.contains word ((List.ofFn r).take (n - k)))) := by
  have over : ∀ j, n < j + t → Automaton.contains word (((List.ofFn r).take (n - k)).drop j) = false := fun j h => by
    refine decide_eq_false fun c => ?_
    have := c.length_le
    rw [List.length_drop, List.length_take, List.length_ofFn] at this
    omega
  have reach : ∀ g i j, n - j ≤ i → ∀ m, i < m → stage B g m (enc j) = some (out (Automaton.contains word (((List.ofFn r).take (n - k)).drop j))) := by
    intro g i
    induction i with
    | zero =>
      intro j e m hm
      obtain ⟨m, rfl⟩ : ∃ i, m = i + 1 := ⟨m - 1, by omega⟩
      have h : n < j + t := by omega
      rw [over j h]
      exact F.ended j h _ _
    | succ i ih =>
      intro j e m hm
      obtain ⟨m, rfl⟩ : ∃ i, m = i + 1 := ⟨m - 1, by omega⟩
      by_cases h : n < j + t
      · rw [over j h]; exact F.ended j h _ _
      · obtain ⟨yes, no⟩ := (F.round j (by omega) m (stage B g m)).decides word j (by omega)
        have hj : j < ((List.ofFn r).take (n - k)).length := by rw [List.length_take, List.length_ofFn]; omega
        have same : word <+: ((List.ofFn r).take (n - k)).drop j ↔ word <+: (List.ofFn r).drop j := by
          rw [List.drop_take, List.prefix_take_iff]
          exact and_iff_left (by omega)
        by_cases c : word <+: (List.ofFn r).drop j
        · refine (yes c).trans (congrArg (fun b => some (out b)) (decide_eq_true ?_).symm)
          exact (same.2 c).isInfix
        · refine (no c).trans ((ih (j+1) (by omega) m (by omega)).trans (congrArg (fun b => some (out b)) ?_))
          refine decide_eq_decide.2 ?_
          rw [List.drop_eq_getElem_cons hj, List.infix_cons_iff, ← List.drop_eq_getElem_cons hj, same]
          exact (or_iff_right c).symm
  exact l _ fun g m hm => reach g n 0 (by omega) m hm
theorem Finds.value {d : Option δ} {B : ℕ → (ι → Option δ) → ι → Option δ} {t : ℕ} {word : List Bool} {out : Bool → δ} {r : Fin n → Bool}
    (enc : ℕ → ι) (l : Loops d B n (enc 0)) (some_ : 0 < word.length) (hk : word.length = t) (F : Finds B enc t word out r) : d = some (out (Automaton.contains word (List.ofFn r))) := by
  have v := F.first (k := 0) enc l some_ hk
  rwa [Nat.sub_zero, List.take_of_length_le (by rw [List.length_ofFn])] at v
end

/-- A program that compares all entries of a row with a word, one after the other. -/
theorem all_compared {n : ℕ} {r : Fin n → Bool} {word : List Bool} {δ : Type} {d : Option δ} {out : Bool → δ} (len : word.length = n) (h : Compared r (d = some (out true)) (d = some (out false)) word 0) :
    d = some (out (Automaton.contains word (List.ofFn r))) := by
  have ln : (List.ofFn r).length = word.length := by rw [List.length_ofFn, len]
  obtain ⟨yes, no⟩ := h.decides word 0 (by omega)
  rw [List.drop_zero] at yes no
  by_cases c : word <+: List.ofFn r
  · refine (yes c).trans (congrArg (fun b => some (out b)) (decide_eq_true ?_).symm)
    exact c.isInfix
  · refine (no c).trans (congrArg (fun b => some (out b)) (decide_eq_false fun i => c ?_).symm)
    exact (i.eq_of_length ln.symm) ▸ List.prefix_rfl

/-! The law of what an automaton says of independent entries. -/

section
variable {all exact : Bool} {n : ℕ} {E : ℕ → Source β}
/-- Another way to write a law. -/
theorem Source.Law.equal [MeasurableSpace β] {S : Source β} {p q : Option (D β)} (l : S.Law all exact p) (h : TotalEq p q) : S.Law all exact q := by
  obtain ⟨one, z, hz, H⟩ := l
  refine ⟨fun e => (h fun _ => 1).symm.trans (one e), z, hz, H.tame, fun f hf u => ?_, fun P _ f hf => ?_⟩
  · obtain ⟨x, hx, t⟩ := H.test f hf u
    exact ⟨x, (h f).symm.trans hx, t⟩
  · exact (congrArg (Fine all) (funext fun x => congrArg (Option.getD · 0) (h fun v => f (x, v)).symm)).mpr (H.closes P f hf)

private theorem tree_over {q p : ℝ} {v w : β} (one : q + p = 1) (f : List β → γ) (m : ℕ) (T : γ → ℝ) : ∀ (r : ℕ) (xs : List β), m ≤ xs.length →
    integrate (IndependentProduct.tree q p v w (fun xs => f (xs.take m)) r xs) (fun x => some (T x)) = some (T (f (xs.take m)))
  | 0, _, _ => rfl
  | r + 1, xs, h => by
    have e (x : β) : (xs ++ [x]).take m = xs.take m := List.take_append_of_le_length h
    show Value.add (Value.mul (some q) (integrate _ _)) (Value.mul (some p) (integrate _ _)) = _
    rw [tree_over one f m T r (xs ++ [v]) (by rw [List.length_append]; omega), tree_over one f m T r (xs ++ [w]) (by rw [List.length_append]; omega), e, e]
    show some (q * _ + p * _) = _
    rw [← add_mul, one, one_mul]
private theorem tree_first {q p : ℝ} {v w : β} (one : q + p = 1) (f : List β → γ) (m : ℕ) (T : γ → ℝ) : ∀ (k r : ℕ) (xs : List β), xs.length + r = m →
    integrate (IndependentProduct.tree q p v w (fun xs => f (xs.take m)) (r + k) xs) (fun x => some (T x)) = integrate (IndependentProduct.tree q p v w f r xs) (fun x => some (T x))
  | k, 0, xs, h => by
    rw [Nat.zero_add, tree_over one f m T k xs (by omega), List.take_of_length_le (by omega)]; rfl
  | k, r + 1, xs, h => by
    rw [Nat.add_right_comm]
    show Value.add (Value.mul (some q) (integrate _ _)) (Value.mul (some p) (integrate _ _)) = Value.add (Value.mul (some q) (integrate _ _)) (Value.mul (some p) (integrate _ _))
    rw [tree_first one f m T k r (xs ++ [v]) (by rw [List.length_append, List.length_singleton]; omega), tree_first one f m T k r (xs ++ [w]) (by rw [List.length_append, List.length_singleton]; omega)]
/-- The last entries do not matter for something that is said of the first ones. -/
theorem product_first {q p : ℝ} {v w : β} (one : q + p = 1) (f : List β → γ) (n k : ℕ) :
    TotalEq (IndependentProduct.product n q p v w fun xs => f (xs.take (n - k))) (IndependentProduct.product (n - k) q p v w f) := fun T => by
  rw [IndependentProduct.product_eq, IndependentProduct.product_eq]
  obtain ⟨l, hl⟩ : ∃ l, n = (n - k) + l := ⟨n - (n - k), by omega⟩
  have e := tree_first (v := v) (w := w) one f (n - k) T l (n - k) [] (by rw [List.length_nil, Nat.zero_add])
  rwa [← hl] at e
/-- Finitely many entries with countably many values say whether something is so. -/
theorem measurable_first [Nonempty β] [Countable β] [MeasurableSpace β] [MeasurableSingletonClass β] [MeasurableSpace γ] (n : ℕ) (f : List β → γ) : Measurable fun ω : ℕ → β => f (first n ω) := by
  have e : (fun ω : ℕ → β => f (first n ω)) = (fun r : Fin n → β => f (List.ofFn r)) ∘ fun ω i => ω i := funext fun ω => congrArg f (by
    refine List.ext_getElem? fun i => ?_
    rw [first_get, List.getElem?_ofFn]
    by_cases k : i < n
    · rw [dif_pos k, if_pos k]
    · rw [dif_neg k, if_neg k])
  rw [e]
  exact (measurable_of_countable _).comp (measurable_pi_lambda _ fun i => measurable_pi_apply _)

section
variable [Nonempty β] [Countable β] [MeasurableSpace β] [MeasurableSingletonClass β] [MeasurableSpace γ] {Ω : Type} {S : Source Ω} {g : Ω → List β} {q p q' p' : ℝ} {v w : β} {law : Option (D γ)}
/-- What is said of entries with two values, whose weights can be written in another way. -/
theorem Source.Like.scanned (l : (S.through g).Like (Source.fill n E fun xs => xs)) (f : List β → γ) (hq : q' = q) (hp : p' = p)
    (h : ∀ j, j < n → (E j).Law all exact (some (IndependentProduct.two q p v w))) (e : TotalEq (IndependentProduct.product n q' p' v w f) law) : (S.through fun x => f (g x)).Law all exact law := by
  subst hq hp
  exact Source.Like.law (l.through f) ((Source.Law.fill (measurable_first n f) h).equal e)
/-- The same for something that is said of the first ones. -/
theorem Source.Like.scanned_first (l : (S.through g).Like (Source.fill n E fun xs => xs)) (f : List β → γ) (k : ℕ) (hq : q' = q) (hp : p' = p) (one : q' + p' = 1)
    (h : ∀ j, j < n → (E j).Law all exact (some (IndependentProduct.two q p v w))) (e : TotalEq (IndependentProduct.product (n - k) q' p' v w f) law) : (S.through fun x => f ((g x).take (n - k))).Law all exact law :=
  l.scanned (fun xs => f (xs.take (n - k))) hq hp h fun T => (product_first one f n k T).trans (e T)
end

/-- The mean of a truth value. -/
theorem Source.Law.mean_bit {S : Source Bool} {exact : Bool} {q p : ℝ} (l : S.Law true exact (some (IndependentProduct.two q p false true))) (rest : 1 - p = q) : S.Mean exact (fun x => if x then 1 else 0) p := by
  have one : q + p = 1 := by rw [← rest, sub_add_cancel]
  obtain ⟨-, z, hz, H⟩ := l
  have test (g : Bool → ℝ) (u : ℝ) : S.test g u = some (z * (q * g false + p * g true)) := by
    obtain ⟨x, hx, t⟩ := H.test g (fun h => Bool.noConfusion h) u
    rw [t]
    have e : some (q * g false + p * g true) = some x := hx
    rw [Option.some.inj e]
  refine ⟨z, ⟨hz, fun c u => ⟨H.tame _ (fun h => Bool.noConfusion h) u, ?_⟩⟩, fun c u => ⟨H.tame _ (fun h => Bool.noConfusion h) u, ?_⟩⟩
  · rw [test, ← add_mul, one, one_mul, mul_comm]
  · rw [test]; exact congrArg some (by simp only [Bool.false_eq_true, if_false, if_true]; ring)
end

/-! Numbers that the entries change, one after the other. -/

section
open Rounds
variable {Ω σ : Type} [Nonempty β] {n m : ℕ} {E E' : ℕ → Source β} {values : List ℝ} {e : Program} {mk : Label → β} {step : σ → β → σ} {s : σ} {out : σ → α} {d : Option (D α)} {fail : Option α} {S : Source Ω} {g : Ω → List β}
/-- The entry with this label changes a number. -/
def entered (mk : Label → β) (step : σ → β → σ) (v : Label) (y : σ) : σ := step y (mk v)
/-- Such a program goes `n` rounds, each of which draws an entry. -/
theorem Draws.rounds (F : Draws d (fun x => some (.dirac (out ((g x).foldl step s)))) fail S) (l : (S.through g).Like (Source.fill n E fun xs => xs)) (he : ∀ j, j < n → E j = Source.of values e fun v _ => mk v)
    (one : (e.leaves.all fun l => l.v.length == 1) = true) : letI : Values := .of values; Repeats d out fail n s (entered mk step) e := by
  letI : Values := .of values
  intro total T f u _ ht hu
  have round (G : σ → ℝ) (y : σ) : (Source.of values e fun v _ => mk v).test (fun v => G (step y v)) u = some (ahead (entered mk step) e u G y) := by
    refine ahead_value total (test_same fun l hl => ?_)
    obtain ⟨a, ha⟩ := List.length_eq_one_iff.1 (beq_iff_eq.1 (List.all_eq_true.1 one l hl))
    rw [ha]; rfl
  have spec : ∀ r j, j + r = n → ∀ ω, value E u r j (fun ω => f ((first n ω).foldl step s)) ω = (ahead (entered mk step) e u)^[r] f ((first j ω).foldl step s) := by
    intro r
    induction r with
    | zero => intro j h ω; obtain rfl : j = n := h; rfl
    | succ r ih =>
      intro j h ω
      show ((E j).test (fun v => value E u r (j+1) _ (update ω j v)) u).getD 0 = _
      simp only [ih (j+1) (by omega), first_next, List.foldl_append]
      rw [he j (by omega), Function.iterate_succ_apply']
      have h := congrArg (fun x : Option ℝ => x.getD 0) (round ((ahead (entered mk step) e u)^[r] f) ((first j ω).foldl step s))
      exact h
  have valued : ∀ r j, j + r = n → Rows.Valued E u r j fun ω => f ((first n ω).foldl step s) := by
    intro r
    induction r with
    | zero => intro j _; trivial
    | succ r ih =>
      intro j h
      refine ⟨ih (j+1) (by omega), fun ω => ?_⟩
      simp only [spec r (j+1) (by omega), first_next, List.foldl_append]
      rw [he j (by omega)]
      exact ⟨tame_still (fun _ _ _ => rfl) _ _, _, round _ _⟩
  obtain ⟨t, h⟩ := l (fun xs => f (xs.foldl step s)) u (valued n 0 (Nat.zero_add n))
  exact (F T (fun x => f ((g x).foldl step s)) u t (fun x => ht _) hu).trans (h.trans (congrArg some (spec n 0 (Nat.zero_add n) _)))
omit [Nonempty β] in
/-- Two rows with the same entries. -/
theorem spliced_same {X : Source β} (h : ∀ j, j < n → E j = X) (h' : ∀ j, j < m → E' j = X) : ∀ j, j < n + m → spliced n E E' j = X := fun j hj => by
  unfold spliced
  split_ifs with k
  · exact h j k
  · exact h' (j - n) (by omega)
end

#qsym_check_axioms Draws.rounds
#qsym_check_axioms spliced_same
#qsym_check_axioms measurable_first
#qsym_check_axioms product_first
#qsym_check_axioms all_compared
#qsym_check_axioms Finds.first
#qsym_check_axioms Finds.value
#qsym_check_axioms Source.Law.mean_bit
#qsym_check_axioms Known.in_domain
#qsym_check_axioms Known.not_in_domain
#qsym_check_axioms Loops.itself
#qsym_check_axioms Loops.kernel
#qsym_check_axioms Loops.counted
#qsym_check_axioms Points.value
#qsym_check_axioms Loops.staged
#qsym_check_axioms Scans.value
#qsym_check_axioms Source.Law.equal
#qsym_check_axioms Source.Like.scanned_first
#qsym_check_axioms Source.Like.scanned
end QSym.Distribution.Rows
