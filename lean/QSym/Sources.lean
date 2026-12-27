import QSym.CellCases

/-! What a program draws: the results of a small program, several things that do
not depend on each other, or nothing. All of this is known by the means of
functions. A program draws something if the means of its tests are those of what
it goes on with. -/
noncomputable section
namespace QSym.Distribution.Rows
open RealTerm Cylinder MeasureTheory
variable {α β γ Ω : Type}

/-- Something that is drawn: the mean of a function of it, if failures have the value `u`, and for which functions this is said. -/
structure Source (β : Type) where
  tame : (β → ℝ) → ℝ → Prop
  test : (β → ℝ) → ℝ → Option ℝ

namespace Source
/-- A function of what is made of the results of a program, as a test of the program. Labels with more than one part are failures. -/
def asked (make : Label → (ℕ → ℝ) → β) (f : β → ℝ) (u : ℝ) : Label → (ℕ → ℝ) → ℝ
  | [], x => f (make [] x)
  | [a], x => f (make [a] x)
  | _ :: _ :: _, _ => u
/-- The results of a program with these numbers for its parameters. -/
def of (values : List ℝ) (e : Program) (make : Label → (ℕ → ℝ) → β) : Source β where
  tame f u := Tame (asked make f u)
  test f u := @Program.test (.of values) (asked make f u) e []
def nothing : Source Unit := ⟨fun _ _ => True, fun f _ => some (f ())⟩
/-- One after the other. What comes second does not depend on the first. -/
def and (A : Source β) (B : Source γ) : Source (β × γ) where
  tame f u := (∀ v, B.tame (fun w => f (v, w)) u ∧ ∃ z, B.test (fun w => f (v, w)) u = some z) ∧ A.tame (fun v => (B.test (fun w => f (v, w)) u).getD 0) u
  test f u := A.test (fun v => (B.test (fun w => f (v, w)) u).getD 0) u
/-- Only a function of what is drawn. -/
def through (p : β → γ) (S : Source β) : Source γ := ⟨fun f u => S.tame (fun x => f (p x)) u, fun f u => S.test (fun x => f (p x)) u⟩
end Source

/-! What this says of the results of a program. -/
theorem tested {d : Option (D α)} {T : α → Option ℝ} {values : List ℝ} {e : Program} {make : Label → (ℕ → ℝ) → β} {f : β → ℝ} {u : ℝ} (h : Obs d T (@Program.test (.of values) (Source.asked make f u) e [])) :
    Obs d T ((Source.of values e make).test f u) := h
theorem both_tested {d : Option (D α)} {T : α → Option ℝ} {A : Source β} {B : Source γ} {f : β × γ → ℝ} {u : ℝ} (h : Obs d T (A.test (fun v => (B.test (fun w => f (v, w)) u).getD 0) u)) : Obs d T ((A.and B).test f u) := h
theorem both_tame {A : Source β} {B : Source γ} {f : β × γ → ℝ} {u : ℝ} (h : (A.and B).tame f u) :
    (∀ v, B.tame (fun w => f (v, w)) u ∧ ∃ z, B.test (fun w => f (v, w)) u = some z) ∧ A.tame (fun v => (B.test (fun w => f (v, w)) u).getD 0) u := h
theorem valued {d : Option (D α)} {T : α → Option ℝ} {S : Source β} {f : β → ℝ} {u : ℝ} (h : ∃ z, S.test f u = some z) (A : Obs d T (S.test f u)) : Obs d T (some ((S.test f u).getD 0)) := by
  obtain ⟨z, hz⟩ := h
  rw [hz] at A ⊢; exact A
theorem tamed {values : List ℝ} {e : Program} {make : Label → (ℕ → ℝ) → β} {f : β → ℝ} {u : ℝ} (h : (Source.of values e make).tame f u) : Tame (Source.asked make f u) := h

/-- A program draws `S` and goes on with `rest`, or it fails with `fail`. -/
def Draws (d : Option (D α)) (rest : Ω → Option (D α)) (fail : Option α) (S : Source Ω) : Prop :=
  ∀ (T : α → Option ℝ) (f : Ω → ℝ) (u : ℝ), S.tame f u → (∀ v, Obs (rest v) T (some (f v))) → (∀ a ∈ fail, T a = some u) → Obs d T (S.test f u)

section
variable {d d' : Option (D α)} {fail : Option α} {S : Source β} {S' : Source γ} {rest : β → Option (D α)}

theorem Draws.next {rest' : β × γ → Option (D α)} (A : Draws d rest fail S) (B : ∀ v, Draws (rest v) (fun w => rest' (v, w)) fail S') : Draws d rest' fail (S.and S') :=
  fun T f u h hT hu => A T _ u h.2 (fun v => by
    obtain ⟨t, z, hz⟩ := h.1 v
    have b := B v T _ u t (fun w => hT (v, w)) hu
    rw [hz] at b ⊢; exact b) hu
/-- The rest is another program. -/
theorem Draws.goes {rest' : β → Option (D α)} (A : Draws d rest fail S) (h : ∀ v, rest v = rest' v) : Draws d rest' fail S := by
  obtain rfl : rest = rest' := funext h
  exact A
/-- What it goes on with only depends on a function of what is drawn. -/
theorem Draws.through {rest : γ → Option (D α)} {p : β → γ} (A : Draws d (fun x => rest (p x)) fail S) : Draws d rest fail (S.through p) := fun T _ u h hT hu => A T _ u h (fun v => hT (p v)) hu
theorem Draws.same (h : d = d') (A : Draws d' rest fail S) : Draws d rest fail S := by subst h; exact A
theorem Draws.nothing {rest : Unit → Option (D α)} (h : d = rest ()) : Draws d rest fail .nothing := fun _ _ _ _ hT _ => by subst h; exact hT ()

/-- A program returns `out` of what `S` draws, or it fails with `fail`. If it cannot fail, its results can be real numbers, and only tests count that have a value for all of them. -/
def Returns (d : Option (D α)) (out : β → α) (fail : Option α) (S : Source β) : Prop :=
  ∀ (T : α → Option ℝ) (f : β → ℝ) (u : ℝ), S.tame f u → (fail = none → ∀ a, ∃ v, T a = some v) → (∀ v, T (out v) = some (f v)) → (∀ a ∈ fail, T a = some u) → Obs d T (S.test f u)
theorem Draws.returns {out : β → α} (F : Draws d (fun x => some (.dirac (out x))) fail S) : Returns d out fail S := fun T f u h _ hT hu => F T f u h hT hu
theorem Returns.same {out : β → α} (h : d = d') (F : Returns d' out fail S) : Returns d out fail S := by subst h; exact F
end

/-! Programs that get what others return. -/

/-- The programs that are still to be run, where every one gets the value of that before. -/
inductive Queue : Binding.Ty → Binding.Ty → Type
  | done {A : Binding.Ty} : Queue A A
  | next {Γ : List Binding.Ty} {A B C : Binding.Ty} (k : Binding.Expr (A :: Γ) (.distribution B)) (ρ : Binding.Env Γ) (K : Queue B C) : Queue A C

namespace Queue
variable {Γ Δ : List Binding.Ty} {A B C : Binding.Ty} {ξ : Env}

def run (ξ : Env) : {A : Binding.Ty} → Queue A C → Option (D A.denote) → Option (D C.denote)
  | _, .done, d => d
  | _, .next k ρ K, d => K.run ξ (bindValue d (some fun v => k.evalDirect ξ (Binding.Env.cons (some v) ρ)))

theorem run_test : ∀ {A : Binding.Ty} (K : Queue A C) (d : Option (D A.denote)) (T : C.denote → Option ℝ),
    ((K.run ξ d).bind fun e => integrate e T) = d.bind fun e => integrate e fun a => (K.run ξ (some (.dirac a))).bind fun e => integrate e T
  | _, .done, _, _ => rfl
  | _, .next k ρ K, d, T => by
    refine (run_test K _ T).trans ((MixtureObservation.bind_test _ _ _).trans ?_)
    exact congrArg (fun f => d.bind fun e => integrate e f) (funext fun x => (run_test K (k.evalDirect ξ (Binding.Env.cons (some x) ρ)) T).symm)

theorem same {K : Queue A C} {d d' : Option (D A.denote)} (h : d = d') : K.run ξ d = K.run ξ d' := by rw [h]
variable {ρ : Binding.Env Γ} {ρ' : Binding.Env Δ}
/-- A program with another one behind it. -/
theorem opened {K : Queue B C} {t : Binding.Expr Γ (.distribution B)} {e : Binding.Expr Γ (.distribution A)} {k : Binding.Expr (A :: Γ) (.distribution B)} (ht : t = .binary bindValue e (.lam k)) :
    K.run ξ (t.evalDirect ξ ρ) = (next k ρ K).run ξ (e.evalDirect ξ ρ) := by subst ht; rfl
/-- The next program gets this value. -/
theorem passed {K : Queue B C} {d : Option (D A.denote)} {v : A.denote} {k : Binding.Expr (A :: Δ) (.distribution B)} (h : d = some (.dirac v)) :
    (next k ρ' K).run ξ d = K.run ξ (k.evalDirect ξ (Binding.Env.cons (some v) ρ')) := by subst h; rfl
end Queue

theorem Draws.run {ξ : Env} {A C : Binding.Ty} {K : Queue A C} {d : Option (D A.denote)} {rest : Ω → Option (D A.denote)} {fail : Option A.denote} {fail' : Option C.denote} {S : Source Ω} (F : Draws d rest fail S)
    (hf : ∀ a ∈ fail, ∃ b ∈ fail', K.run ξ (some (.dirac a)) = some (.dirac b)) : Draws (K.run ξ d) (fun v => K.run ξ (rest v)) fail' S := by
  intro T f u h hT hu
  show (K.run ξ d).bind _ = _
  rw [Queue.run_test]
  refine F _ f u h (fun v => ?_) fun a ha => ?_
  · have e := hT v
    unfold Obs at e
    rw [Queue.run_test] at e; exact e
  · obtain ⟨b, hb, e⟩ := hf a ha
    show (K.run ξ (some (.dirac a))).bind _ = _
    rw [e]; exact hu b hb

theorem only {a : α} {P : α → Prop} (h : P a) : ∀ b ∈ some a, P b := fun _ hb => by cases hb; exact h
theorem none_fails {P : α → Prop} : ∀ b ∈ (none : Option α), P b := fun _ hb => by cases hb

/-! Where a program goes on. -/

section
variable {Γ : List Binding.Ty} {A B : Binding.Ty} {ξ : Env} {ρ : Binding.Env Γ} {t a b : Binding.Expr Γ A} {p : Binding.Expr Γ (.scalar .bool)} {x : Option A.denote}
theorem goes_yes (ht : t = .conditional p a b) (hp : p.evalDirect ξ ρ = some true) (h : a.evalDirect ξ ρ = x) : t.evalDirect ξ ρ = x := by
  subst ht; show Binding.conditionalValue (p.evalDirect ξ ρ) _ _ = _; rw [hp]; exact h
theorem goes_no (ht : t = .conditional p a b) (hp : p.evalDirect ξ ρ = some false) (h : b.evalDirect ξ ρ = x) : t.evalDirect ξ ρ = x := by
  subst ht; show Binding.conditionalValue (p.evalDirect ξ ρ) _ _ = _; rw [hp]; exact h
theorem goes_guard (ht : t = .binary Binding.guardValue p a) (hp : p.evalDirect ξ ρ = some true) (h : a.evalDirect ξ ρ = x) : t.evalDirect ξ ρ = x := by
  subst ht; show Binding.guardValue (p.evalDirect ξ ρ) _ = _; rw [hp]; exact h
/-- A function that is written out gets this value. -/
theorem goes_with {t : Binding.Expr Γ B} {k : Binding.Expr (A :: Γ) B} {x : Binding.Expr Γ A} {v : A.denote} (ht : t = .app (.lam k) x) (hx : x.evalDirect ξ ρ = some v) :
    t.evalDirect ξ ρ = k.evalDirect ξ (Binding.Env.cons (some v) ρ) := by
  subst ht
  show ((some fun v => k.evalDirect ξ (Binding.Env.cons (some v) ρ)).bind fun f => (x.evalDirect ξ ρ).bind f) = _
  rw [hx]; rfl
end

/-! Variables that a term does not read. -/

/-- The number of a variable, from the inside. -/
def placeOf : {Γ : List Binding.Ty} → {A : Binding.Ty} → Binding.Var Γ A → ℕ
  | _, _, .here => 0
  | _, _, .there v => placeOf v + 1
/-- The term does not read the variable `k`. -/
def without {Γ : List Binding.Ty} {A : Binding.Ty} (e : Binding.Expr Γ A) : ℕ → Bool :=
  Binding.Expr.rec (motive := fun _ _ _ => ℕ → Bool) (var := fun v k => !(placeOf v).beq k) (scalar := fun _ _ => true) (constant := fun _ _ => true) (unary := fun _ _ x => x)
    (binary := fun _ _ _ x y k => x k && y k) (conditional := fun _ _ _ p x y k => p k && (x k && y k)) (lam := fun _ b k => b (k+1)) (set := fun _ p k => p (k+1)) (app := fun _ _ f x k => f k && x k) (seq := fun _ _ x y k => x k && y k) e

section
variable {ξ : Env}
private theorem split_and {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by cases a <;> cases b <;> first | exact ⟨rfl, rfl⟩ | cases h
/-- Its value does not depend on this variable. -/
theorem without_same {Γ : List Binding.Ty} {A : Binding.Ty} (e : Binding.Expr Γ A) : ∀ (k : ℕ) (_ : without e k = true) (ρ ρ' : Binding.Env Γ) (_ : ∀ {B : Binding.Ty} (v : Binding.Var Γ B), placeOf v ≠ k → ρ v = ρ' v), e.evalDirect ξ ρ = e.evalDirect ξ ρ' := by
  induction e with
  | var v =>
    intro k h ρ ρ' same
    refine same v fun e => ?_
    subst e
    have h : (!(placeOf v).beq (placeOf v)) = true := h
    rw [Nat.beq_refl] at h; cases h
  | scalar _ => intro _ _ _ _ _; rfl
  | constant _ => intro _ _ _ _ _; rfl
  | unary f x ih => exact fun k h ρ ρ' same => congrArg f (ih k h ρ ρ' same)
  | binary f x y ihx ihy => exact fun k h ρ ρ' same => congrArg₂ f (ihx k (split_and h).1 ρ ρ' same) (ihy k (split_and h).2 ρ ρ' same)
  | conditional p x y ihp ihx ihy => exact fun k h ρ ρ' same => Binding.conditional_congr (ihp k (split_and h).1 ρ ρ' same) (ihx k (split_and (split_and h).2).1 ρ ρ' same) (ihy k (split_and (split_and h).2).2 ρ ρ' same)
  | lam b ih => exact fun k h ρ ρ' same => congrArg some (funext fun x => ih (k+1) h _ _ fun v hv => match v, hv with
    | .here, _ => rfl
    | .there v, hv => same v fun e => hv (congrArg (· + 1) e))
  | set p ih =>
    refine fun k h ρ ρ' same => congrArg some (Set.ext fun x => ?_)
    have e := ih (k+1) h (Binding.Env.cons (some x) ρ) (Binding.Env.cons (some x) ρ') fun v hv => match v, hv with
      | .here, _ => rfl
      | .there v, hv => same v fun e => hv (congrArg (· + 1) e)
    show p.evalDirect ξ _ = some true ↔ p.evalDirect ξ _ = some true
    rw [e]
  | app f x ihf ihx => exact fun k h ρ ρ' same => congrArg₂ (fun f x => f.bind fun g => x.bind g) (ihf k (split_and h).1 ρ ρ' same) (ihx k (split_and h).2 ρ ρ' same)
  | seq x y ihx ihy => exact fun k h ρ ρ' same => congrArg₂ (fun x y => x.bind fun _ => y) (ihx k (split_and h).1 ρ ρ' same) (ihy k (split_and h).2 ρ ρ' same)

variable {Γ : List Binding.Ty} {A B C C' : Binding.Ty} {ρ : Binding.Env Γ}
/-- Behind a loop its function is not called any more, and the state has this value. -/
theorem leaves {e : Binding.Expr (B :: C :: Γ) A} (h : without e 1 = true) {s s' : B.denote} {g : Option C.denote} (hs : s = s') :
    e.evalDirect ξ (Binding.Env.cons (some s) (Binding.Env.cons g ρ)) = e.evalDirect ξ (Binding.Env.cons (some s') (Binding.Env.cons none ρ)) := by
  subst hs
  exact without_same e 1 h _ _ fun v hv => match v, hv with
    | .here, _ => rfl
    | .there .here, hv => absurd rfl hv
    | .there (.there _), _ => rfl
/-- The same for a loop that counts down. -/
theorem leaves_counted {e : Binding.Expr (B :: C :: C' :: Γ) A} (h : (without e 1 && without e 2) = true) {s s' : B.denote} {m : Option C.denote} {g : Option C'.denote} (hs : s = s') :
    e.evalDirect ξ (Binding.Env.cons (some s) (Binding.Env.cons m (Binding.Env.cons g ρ))) = e.evalDirect ξ (Binding.Env.cons (some s') (Binding.Env.cons none (Binding.Env.cons none ρ))) := by
  refine (leaves (split_and h).1 hs).trans (without_same e 2 (split_and h).2 _ _ fun v hv => match v, hv with
    | .here, _ => rfl
    | .there .here, _ => rfl
    | .there (.there .here), hv => absurd rfl hv
    | .there (.there (.there _)), _ => rfl)
end
#qsym_check_axioms Draws.next
#qsym_check_axioms Draws.run
#qsym_check_axioms Queue.opened
#qsym_check_axioms Queue.passed
#qsym_check_axioms leaves
#qsym_check_axioms leaves_counted
end QSym.Distribution.Rows
