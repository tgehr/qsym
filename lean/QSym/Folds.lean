import QSym.RowLoop
import QSym.SourceLaw

/-! Loops that keep a value, which changes in every round by what is drawn there.
The draws of all rounds are the same. What a function of the last value is worth
is known for every value and every number of rounds that are left. -/
noncomputable section
namespace QSym.Distribution.Cylinder.Obs
open RealTerm
variable {β : Type} {t : β → Option ℝ} {u : Option ℝ}
/-- Conditions on something that is not drawn. The same is drawn in both cases. -/
theorem beside_choose {p : Option Bool} {b : Bool} {d d' : Option (D β)} (hp : p = some b) (h : b = true → Obs d t u) (h' : b = false → Obs d' t u) : Obs (Binding.conditionalValue p d d') t u := by
  subst hp
  cases b with
  | true => exact h rfl
  | false => exact h' rfl
theorem beside_split [Values] (c : Cond) {xs : List ℝ} {d : Option (D β)} (h : c.holds xs = true → Obs d t u) (h' : c.holds xs = false → Obs d t u) : Obs d t u := by
  cases hc : c.holds xs with
  | true => exact h hc
  | false => exact h' hc
end QSym.Distribution.Cylinder.Obs

namespace QSym.Distribution.Rows
open RealTerm Cylinder MeasureTheory LoopBody
variable {α β ι R : Type}

/-- What a function of the value is worth with `r` more rounds, which draw `E`. -/
def worth (E : Source β) (step : R → β → R) (u : ℝ) (f : R → ℝ) : ℕ → R → ℝ
  | 0, y => f y
  | r + 1, y => (E.test (fun v => worth E step u f r (step y v)) u).getD 0

/-- The last value, where `A` draws the first one and then there are `n` rounds. -/
def Source.fold (A : Source R) (n : ℕ) (E : Source β) (step : R → β → R) : Source R where
  tame f u := (∀ r, r < n → ∀ y, E.tame (fun v => worth E step u f r (step y v)) u ∧ ∃ z, E.test (fun v => worth E step u f r (step y v)) u = some z) ∧ A.tame (worth E step u f n) u
  test f u := A.test (worth E step u f n) u

/-- This value. -/
def Source.point (s : R) : Source R := ⟨fun _ _ => True, fun f _ => some (f s)⟩

/-- With a factor in front of the program. -/
def Source.scaled (r : ℝ) (S : Source β) : Source β := ⟨S.tame, fun f u => Value.mul (some r) (S.test f u)⟩
theorem Source.Law.scaled [MeasurableSpace β] {all : Bool} {S : Source β} {p : Option (D β)} {r : ℝ} (hr : 0 < r) (h : S.Law all false p) : (S.scaled r).Law all false p := by
  obtain ⟨one, z, hz, H⟩ := h
  refine ⟨one, r * z, ⟨mul_pos hr hz.1, fun e => by cases e⟩, H.tame, fun f hf u => ?_, H.closes⟩
  obtain ⟨x, hx, t⟩ := H.test f hf u
  refine ⟨x, hx, ?_⟩
  show Value.mul (some r) (S.test f u) = _
  rw [t, mul_assoc]; rfl
theorem Source.Mean.scaled {S : Source β} {g : β → ℝ} {m r : ℝ} (hr : 0 < r) (h : S.Mean false g m) : (S.scaled r).Mean false g m := by
  obtain ⟨z, hz, M⟩ := h
  refine ⟨r * z, ⟨⟨mul_pos hr hz.1.1, fun e => by cases e⟩, fun c u => ⟨(hz.2 c u).1, ?_⟩⟩, fun c u => ⟨(M c u).1, ?_⟩⟩
  · show Value.mul (some r) _ = _
    rw [(hz.2 c u).2]; exact congrArg some (by ring)
  · show Value.mul (some r) _ = _
    rw [(M c u).2]; exact congrArg some (by ring)

private theorem add_nothing {d e : Option (D α)} {T : α → Option ℝ} {x : Option ℝ} (hd : Obs d T (some 0)) (he : Obs e T x) : Obs (addValue d e) T x ∧ Obs (addValue e d) T x := by
  constructor <;> refine (integrate_addValue _ _ _).trans ?_ <;> rw [show (d.bind fun a => integrate a T) = _ from hd, show (e.bind fun a => integrate a T) = _ from he]
  · cases x with
    | none => rfl
    | some z => exact congrArg some (zero_add z)
  · cases x with
    | none => rfl
    | some z => exact congrArg some (add_zero z)

/-- The body `B` of a loop is in the state `σ j y`, if there are `j` rounds left and the value is `y`. It returns the last one by `out`, or fails with `fail` before. -/
structure Folds (B : ℕ → (ι → Option (D α)) → ι → Option (D α)) (σ : ℕ → R → ι) (out : R → α) (fail : Option α) (n : ℕ) (E : Source β) (step : R → β → R) : Prop where
  stop (m : ℕ) (g : ι → Option (D α)) (y : R) : B m g (σ 0 y) = some (.dirac (out y))
  round (j : ℕ) (hj : j < n) (m : ℕ) (g : ι → Option (D α)) (y : R) (T : α → Option ℝ) (f : R → ℝ) (u : ℝ) (tame : E.tame (fun v => f (step y v)) u) (total : fail = none → ∀ a, ∃ v, T a = some v)
    (next : ∀ z, Obs (g (σ j z)) T (some (f z))) (failed : ∀ a ∈ fail, T a = some u) : Obs (B m g (σ (j+1) y)) T (E.test (fun v => f (step y v)) u)

section
variable {B : ℕ → (ι → Option (D α)) → ι → Option (D α)} {σ : ℕ → R → ι} {out : R → α} {fail : Option α} {n : ℕ} {E : Source β} {step : R → β → R}

theorem Folds.stage (F : Folds B σ out fail n E step) {T : α → Option ℝ} {f : R → ℝ} {u : ℝ} (h : ∀ r, r < n → ∀ y, E.tame (fun v => worth E step u f r (step y v)) u ∧ ∃ z, E.test (fun v => worth E step u f r (step y v)) u = some z)
    (total : fail = none → ∀ a, ∃ v, T a = some v) (hT : ∀ y, T (out y) = some (f y)) (hu : ∀ a ∈ fail, T a = some u) (g : ι → Option (D α)) :
    ∀ r, r ≤ n → ∀ m, r < m → ∀ y, Obs (Rows.stage B g m (σ r y)) T (some (worth E step u f r y))
  | 0, _, m + 1, _, y => by
    show Obs (B m (Rows.stage B g m) (σ 0 y)) T _
    rw [F.stop]; exact hT y
  | r + 1, hr, m + 1, hm, y => by
    obtain ⟨t, z, hz⟩ := h r hr y
    have e := F.round r hr m (Rows.stage B g m) y T _ u t total (fun z => F.stage h total hT hu g r (by omega) m (by omega) z) hu
    show Obs _ T (some (Option.getD _ 0))
    rw [hz] at e ⊢
    exact e
end

/-! Programs. -/

section
variable {Γ : List Binding.Ty} {A C : Binding.Ty} {ξ : Env} {ρ : Binding.Env Γ} {out : R → C.denote} {fail : Option C.denote} {n : ℕ} {E : Source β} {step : R → β → R} {s : R} {σ : ℕ → R → A.denote}
  {p : Binding.Expr Γ (.distribution C)} {i : Binding.Expr Γ A}

/-- A loop that calls itself. -/
theorem Folds.loop {b : Binding.Expr (A :: .arrow A (.distribution C) :: Γ) (.distribution C)}
    {G : Option ((A.denote → Option (D C.denote)) → Option (A.denote → Option (D C.denote))) → Option (A.denote → Option (D C.denote))} (hG : LoopBody.Recursive G)
    (hp : p = .app (.unary G (.lam (.lam b))) i) (hs : i.evalDirect ξ ρ = some (σ n s)) (F : Folds (fun _ g s => LoopBody.body b ξ ρ g s) σ out fail n E step) (calls : LoopBody.Keeps 1 A C b) :
    Returns (p.evalDirect ξ ρ) out fail (.fold (.point s) n E step) := by
  intro T f u ok total hT hu
  have stages (m : ℕ) : Recursion.iterate (fun g => some fun s => LoopBody.body b ξ ρ g s) m = Rows.stage (fun _ g s => LoopBody.body b ξ ρ g s) (fun _ => none) m := by
    induction m with
    | zero => rfl
    | succ m ih => exact funext fun x => congrArg (fun g => LoopBody.body b ξ ρ g x) ih
  have here := F.stage ok.1 total hT hu (fun _ => none) n le_rfl (n+1) (Nat.lt_succ_self n) s
  rw [← stages] at here
  exact LoopBody.tested calls hG hp hs here

/-- A recursion that is asked for a number of rounds. -/
theorem Folds.counted {c : Binding.Expr (.scalar .natural :: .arrow (.scalar .natural) (.arrow A (.distribution C)) :: Γ) (.arrow A (.distribution C))} {N : Binding.Expr Γ (.scalar .natural)}
    {B : ℕ → (A.denote → Option (D C.denote)) → A.denote → Option (D C.denote)} {M : ℕ} {q : Binding.Expr Γ (.arrow A (.distribution C))} (hp : p = .app q i)
    (hq : q = .app (.unary Recursion.fixedValue (.lam (.lam c))) N) (hN : N.evalDirect ξ ρ = some M) (enough : n < M) (h : Counts c ξ ρ B) (hs : i.evalDirect ξ ρ = some (σ n s)) (F : Folds B σ out fail n E step) :
    Returns (p.evalDirect ξ ρ) out fail (.fold (.point s) n E step) := by
  intro T f u ok total hT hu
  subst hp
  have v := Counts.value hq hN h
  show Obs ((q.evalDirect ξ ρ).bind fun f => (i.evalDirect ξ ρ).bind f) T _
  rw [hs, v]
  exact F.stage ok.1 total hT hu _ n le_rfl M enough s

theorem Returns.scaled {Ω : Type} {S : Source Ω} {out : Ω → C.denote} {w : Binding.Expr Γ (.scalar .real)} {e : Binding.Expr Γ (.distribution C)} {r : ℝ} (hp : p = .binary scaleValue w e) (hw : w.evalDirect ξ ρ = some r) (F : Returns (e.evalDirect ξ ρ) out fail S) :
    Returns (p.evalDirect ξ ρ) out fail (S.scaled r) := by
  subst hp
  intro T f u h total hT hu
  show Obs (scaleValue (w.evalDirect ξ ρ) (e.evalDirect ξ ρ)) T _
  rw [hw]
  exact (integrate_scaleValue _ _ _).trans (congrArg (Value.mul _) (F T f u h total hT hu))
/-- Nothing stands before the program or behind it. -/
theorem Returns.behind_nothing {Ω : Type} {S : Source Ω} {out : Ω → C.denote} {d e : Binding.Expr Γ (.distribution C)} (hp : p = .binary addValue d e) (hd : ∀ T : C.denote → Option ℝ, Obs (d.evalDirect ξ ρ) T (some 0)) (F : Returns (e.evalDirect ξ ρ) out fail S) :
    Returns (p.evalDirect ξ ρ) out fail S := by
  subst hp
  exact fun T f u h total hT hu => (add_nothing (hd T) (F T f u h total hT hu)).1
theorem Returns.before_nothing {Ω : Type} {S : Source Ω} {out : Ω → C.denote} {d e : Binding.Expr Γ (.distribution C)} (hp : p = .binary addValue e d) (hd : ∀ T : C.denote → Option ℝ, Obs (d.evalDirect ξ ρ) T (some 0)) (F : Returns (e.evalDirect ξ ρ) out fail S) :
    Returns (p.evalDirect ξ ρ) out fail S := by
  subst hp
  exact fun T f u h total hT hu => (add_nothing (hd T) (F T f u h total hT hu)).2
theorem nothing {T : α → Option ℝ} : Obs (zeroValue (α := α)) T (some 0) := rfl
theorem nothing_scaled {w : Option ℝ} {r : ℝ} {d : Option (D α)} {T : α → Option ℝ} (hw : w = some r) (h : Obs d T (some 0)) : Obs (scaleValue w d) T (some 0) := by
  subst hw
  exact (integrate_scaleValue _ _ _).trans ((congrArg (Value.mul _) h).trans (congrArg some (mul_zero r)))

/-- Without another round: the program is a point for all tests. -/
theorem Returns.point {d : Option (D C.denote)} (h : ∀ T : C.denote → Option ℝ, (fail = none → ∀ a, ∃ v, T a = some v) → Obs d T (T (out s))) : Returns d out fail (.fold (.point s) 0 E step) := fun T _ _ _ total hT _ =>
  (h T total).trans (hT s)

section
variable {A : Binding.Ty} {out : A.denote → C.denote} {out' : R → C.denote} {step : A.denote → β → A.denote} {s : A.denote} {e : Binding.Expr Γ (.distribution A)} {k : Binding.Expr (A :: Γ) (.distribution C)} {S : Source A.denote}

private theorem first_value (D : Draws (e.evalDirect ξ ρ) (fun v => some (.dirac v)) none S) (F : ∀ v, Returns (k.evalDirect ξ (Binding.Env.cons (some v) ρ)) out fail (.fold (.point v) n E step)) :
    Returns (bindValue (e.evalDirect ξ ρ) (some fun v => k.evalDirect ξ (Binding.Env.cons (some v) ρ))) out fail (.fold S n E step) := fun T f u ok total hT hu =>
  .bind (D _ _ u ok.2 (fun v => F v T f u ⟨ok.1, trivial⟩ total hT hu) fun _ h => by cases h)
/-- The first value is drawn. -/
theorem Returns.first (ht : p = .binary bindValue e (.lam k)) (D : Draws (e.evalDirect ξ ρ) (fun v => some (.dirac v)) none S) (F : ∀ v, Returns (k.evalDirect ξ (Binding.Env.cons (some v) ρ)) out fail (.fold (.point v) n E step)) :
    Returns (p.evalDirect ξ ρ) out fail (.fold S n E step) := by subst ht; exact first_value D F

private theorem next_value (D : Returns (e.evalDirect ξ ρ) (step s) none E) (F : ∀ v, Returns (k.evalDirect ξ (Binding.Env.cons (some v) ρ)) out fail (.fold (.point v) n E step)) :
    Returns (bindValue (e.evalDirect ξ ρ) (some fun v => k.evalDirect ξ (Binding.Env.cons (some v) ρ))) out fail (.fold (.point s) (n+1) E step) := fun T f u ok total hT hu => by
  have rest (v : A.denote) : Obs (k.evalDirect ξ (Binding.Env.cons (some v) ρ)) T (some (worth E step u f n v)) := F v T f u ⟨fun r hr => ok.1 r (by omega), trivial⟩ total hT hu
  obtain ⟨t, z, hz⟩ := ok.1 n (Nat.lt_succ_self n) s
  refine .bind ((D _ _ u t (fun _ v => ⟨_, rest v⟩) (fun v => rest (step s v)) fun _ h => by cases h).trans ?_)
  show _ = some (Option.getD _ 0)
  rw [hz]; rfl
/-- A round that is written out. -/
theorem Returns.next (ht : p = .binary bindValue e (.lam k)) (D : Returns (e.evalDirect ξ ρ) (step s) none E) (F : ∀ v, Returns (k.evalDirect ξ (Binding.Env.cons (some v) ρ)) out fail (.fold (.point v) n E step)) :
    Returns (p.evalDirect ξ ρ) out fail (.fold (.point s) (n+1) E step) := by subst ht; exact next_value D F

private theorem draws_value (D : Draws (e.evalDirect ξ ρ) (fun v => some (.dirac v)) none S) {step : R → A.denote → R} {s : R} (F : ∀ v, Returns (k.evalDirect ξ (Binding.Env.cons (some v) ρ)) out' fail (.fold (.point (step s v)) n S step)) :
    Returns (bindValue (e.evalDirect ξ ρ) (some fun v => k.evalDirect ξ (Binding.Env.cons (some v) ρ))) out' fail (.fold (.point s) (n+1) S step) := fun T f u ok total hT hu => by
  obtain ⟨t, z, hz⟩ := ok.1 n (Nat.lt_succ_self n) s
  refine .bind ((D _ _ u t (fun v => F v T f u ⟨fun r hr => ok.1 r (by omega), trivial⟩ total hT hu) fun _ h => by cases h).trans ?_)
  show _ = some (Option.getD _ 0)
  rw [hz]; rfl
/-- A round draws something, and the rest of the program puts it to the value. -/
theorem Returns.draws {step : R → A.denote → R} {s : R} (ht : p = .binary bindValue e (.lam k)) (D : Draws (e.evalDirect ξ ρ) (fun v => some (.dirac v)) none S) (F : ∀ v, Returns (k.evalDirect ξ (Binding.Env.cons (some v) ρ)) out' fail (.fold (.point (step s v)) n S step)) :
    Returns (p.evalDirect ξ ρ) out' fail (.fold (.point s) (n+1) S step) := by subst ht; exact draws_value D F

private theorem passes_value (h : ∀ T : A.denote → Option ℝ, (∀ a, ∃ v, T a = some v) → Obs (e.evalDirect ξ ρ) T (T s)) (F : ∀ v, Returns (k.evalDirect ξ (Binding.Env.cons (some v) ρ)) out fail (.fold (.point v) n E step)) :
    Returns (bindValue (e.evalDirect ξ ρ) (some fun v => k.evalDirect ξ (Binding.Env.cons (some v) ρ))) out fail (.fold (.point s) n E step) := fun T f u ok total hT hu =>
  .bind ((h _ fun v => ⟨_, F v T f u ok total hT hu⟩).trans (F s T f u ok total hT hu))
/-- The value gets a name. -/
theorem Returns.passes (ht : p = .binary bindValue e (.lam k)) (h : ∀ T : A.denote → Option ℝ, (∀ a, ∃ v, T a = some v) → Obs (e.evalDirect ξ ρ) T (T s)) (F : ∀ v, Returns (k.evalDirect ξ (Binding.Env.cons (some v) ρ)) out fail (.fold (.point v) n E step)) :
    Returns (p.evalDirect ξ ρ) out fail (.fold (.point s) n E step) := by subst ht; exact passes_value h F

/-! The same where the results are real numbers. -/
variable {p : Binding.Expr Γ (.distribution (.scalar .real))} {k : Binding.Expr (A :: Γ) (.distribution (.scalar .real))} {out : A.denote → ℝ} {out' : R → ℝ}

theorem Returns.first_real (ht : p = .binary (c := .distribution (.scalar .real)) GraphFibre.realBindValue e (.lam k)) (D : Draws (e.evalDirect ξ ρ) (fun v => some (.dirac v)) none S)
    (F : ∀ v, Returns (α := ℝ) (k.evalDirect ξ (Binding.Env.cons (some v) ρ)) out none (.fold (.point v) n E step)) : Returns (α := ℝ) (p.evalDirect ξ ρ) out none (.fold S n E step) := by
  subst ht
  exact fun T f u ok total hT hu => .real (total rfl) (first_value D F T f u ok total hT hu)
theorem Returns.next_real (ht : p = .binary (c := .distribution (.scalar .real)) GraphFibre.realBindValue e (.lam k)) (D : Returns (e.evalDirect ξ ρ) (step s) none E)
    (F : ∀ v, Returns (α := ℝ) (k.evalDirect ξ (Binding.Env.cons (some v) ρ)) out none (.fold (.point v) n E step)) : Returns (α := ℝ) (p.evalDirect ξ ρ) out none (.fold (.point s) (n+1) E step) := by
  subst ht
  exact fun T f u ok total hT hu => .real (total rfl) (next_value D F T f u ok total hT hu)
theorem Returns.draws_real {step : R → A.denote → R} {s : R} (ht : p = .binary (c := .distribution (.scalar .real)) GraphFibre.realBindValue e (.lam k)) (D : Draws (e.evalDirect ξ ρ) (fun v => some (.dirac v)) none S)
    (F : ∀ v, Returns (α := ℝ) (k.evalDirect ξ (Binding.Env.cons (some v) ρ)) out' none (.fold (.point (step s v)) n S step)) : Returns (α := ℝ) (p.evalDirect ξ ρ) out' none (.fold (.point s) (n+1) S step) := by
  subst ht
  exact fun T f u ok total hT hu => .real (total rfl) (draws_value D F T f u ok total hT hu)
theorem Returns.passes_real (ht : p = .binary (c := .distribution (.scalar .real)) GraphFibre.realBindValue e (.lam k)) (h : ∀ T : A.denote → Option ℝ, (∀ a, ∃ v, T a = some v) → Obs (e.evalDirect ξ ρ) T (T s))
    (F : ∀ v, Returns (α := ℝ) (k.evalDirect ξ (Binding.Env.cons (some v) ρ)) out none (.fold (.point v) n E step)) : Returns (α := ℝ) (p.evalDirect ξ ρ) out none (.fold (.point s) n E step) := by
  subst ht
  exact fun T f u ok total hT hu => .real (total rfl) (passes_value h F T f u ok total hT hu)
end
end

/-- The program behind a call has a value, whatever the state is. -/
theorem valued_call {g : ι → Option (D α)} {x : Option ι} {a : ι} {T : α → Option ℝ} {u : ℝ} (hx : x = some a) (h : Obs (g a) T (some u)) : Rounds.Valued ((some g).bind fun g => x.bind g) T := ⟨u, Rounds.called hx h⟩
theorem valued_recall {g : ι → Option (D α)} {i : Option ℕ} {m : ℕ} {x : Option ι} {a : ι} {T : α → Option ℝ} {u : ℝ} (hi : i = some m) (hx : x = some a) (h : Obs (g a) T (some u)) :
    Rounds.Valued (((some fun _ : ℕ => some g).bind fun f => i.bind f).bind fun f => x.bind f) T := ⟨u, recalls hi hx h⟩

#qsym_check_axioms Folds.loop
#qsym_check_axioms Source.Law.scaled
#qsym_check_axioms Source.Mean.scaled
#qsym_check_axioms Returns.scaled
#qsym_check_axioms Returns.behind_nothing
#qsym_check_axioms Returns.before_nothing
#qsym_check_axioms Folds.counted
#qsym_check_axioms Returns.first
#qsym_check_axioms Returns.next
#qsym_check_axioms Returns.first_real
#qsym_check_axioms Returns.next_real
#qsym_check_axioms Returns.draws
#qsym_check_axioms Returns.passes
#qsym_check_axioms Returns.draws_real
#qsym_check_axioms Returns.passes_real
end QSym.Distribution.Rows
