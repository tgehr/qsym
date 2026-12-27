import QSym.CellChoice
import QSym.DivideConquer
import QSym.LoopBody

/-! Counted loops whose rounds have finitely many outcomes. A round is a program
that returns a label: the number that the loop goes on with depends on it, or
the loop fails. So the test of a loop is that of a round, many times. -/
set_option linter.unusedSectionVars false
noncomputable section
namespace QSym.Distribution.Rounds
open RealTerm Cylinder MeasureTheory LoopBody
variable {α β γ ι R : Type}

/-! Where a test only has to have a value, for programs without draws. -/

def Valued (d : Option (D β)) (t : β → Option ℝ) : Prop := ∃ v, Obs d t (some v)
namespace Valued
variable {t : β → Option ℝ}

theorem void : Valued (zeroValue (α := β)) t := ⟨0, rfl⟩
theorem pass {x : Option β} {a : β} (hx : x = some a) (h : ∃ v, t a = some v) : Valued (diracValue x) t := by subst hx; exact h
theorem scale {w : Option ℝ} {r : ℝ} {d : Option (D β)} (hw : w = some r) (h : Valued d t) : Valued (scaleValue w d) t := by
  subst hw
  obtain ⟨v, h⟩ := h
  exact ⟨r * v, (integrate_scaleValue _ _ _).trans (congrArg (Value.mul _) h)⟩
theorem add {d d' : Option (D β)} (h : Valued d t) (h' : Valued d' t) : Valued (addValue d d') t := by
  obtain ⟨v, h⟩ := h
  obtain ⟨v', h'⟩ := h'
  exact ⟨v + v', (integrate_addValue _ _ _).trans (congrArg₂ Value.add h h')⟩
theorem bind {d : Option (D γ)} {k : γ → Option (D β)} (h : Valued d fun a => (k a).bind fun e => integrate e t) : Valued (bindValue d (some k)) t := by
  obtain ⟨v, h⟩ := h
  exact ⟨v, Obs.bind h⟩
theorem real {d : Option (D γ)} {k : γ → Option (D ℝ)} {t : ℝ → Option ℝ} (ht : ∀ x, ∃ y, t x = some y) (h : Valued (bindValue d (some k)) t) : Valued (GraphFibre.realBindValue d (some k)) t := by
  obtain ⟨v, h⟩ := h
  exact ⟨v, Obs.real ht h⟩
theorem point_at {d : Option (D β)} {a : β} (hd : d = some (.dirac a)) (h : ∃ v, t a = some v) : Valued d t := by subst hd; exact h
theorem empty_at {d : Option (D β)} (hd : d = some .zero) : Valued d t := by subst hd; exact ⟨0, rfl⟩
theorem yes {p : Option Bool} {d d' : Option (D β)} (hp : p = some true) (h : Valued d t) : Valued (Binding.conditionalValue p d d') t := by subst hp; exact h
theorem no {p : Option Bool} {d d' : Option (D β)} (hp : p = some false) (h : Valued d' t) : Valued (Binding.conditionalValue p d d') t := by subst hp; exact h
theorem choose {p : Option Bool} {b : Bool} {d d' : Option (D β)} (hp : p = some b) (h : b = true → Valued d t) (h' : b = false → Valued d' t) : Valued (Binding.conditionalValue p d d') t := by
  subst hp
  cases b with
  | true => exact h rfl
  | false => exact h' rfl
theorem split {d : Option (D β)} (c : Cond) {xs : List ℝ} [Values] (h : c.holds xs = true → Valued d t) (h' : c.holds xs = false → Valued d t) : Valued d t := by
  cases hc : c.holds xs with
  | true => exact h hc
  | false => exact h' hc
theorem guard {g : Option Bool} {d : Option (D β)} (hg : g = some true) (h : Valued d t) : Valued (Binding.guardValue g d) t := by subst hg; exact h
end Valued

/-! What a loop adds up to. -/

/-- A loop that counts down by one. -/
def each : DivideConquer.Descent 1 where
  next n := n - 1
  height n := n
  arg n j := n - j
  smaller := by intros; omega
  stop := by intros; omega
  descend := by intros; omega
  start := by intros; omega
  advance := by intros; omega

section
variable [Values]

/-- What a function of the numbers is worth behind a label: the loop goes on
with the next number, or it fails. -/
def moved (next : Label → R → R) (u : ℝ) (f : R → ℝ) (y : R) : Label → ℝ
  | [] => u
  | l :: v => f (next (l :: v) y)

/-- The mean of that over a round. -/
def ahead (next : Label → R → R) (e : Program) (u : ℝ) (f : R → ℝ) (y : R) : ℝ := (e.test (fun v _ => moved next u f y v) []).getD 0

/-- The step with the number of a label. -/
def steps (zs : List (R → R)) : Label → R → R
  | (_, i) :: _, y => zs.getD i.toNat id y
  | [], y => y

/-- All tests of the labels have a value. -/
def Total (e : Program) : Prop := ∀ g : Label → ℝ, ∃ r, e.test (fun v _ => g v) [] = some r

/-- A loop that starts with the number `s` and goes `n` rounds. Each of them
is the program `e` of labels, with which the number changes by `next`, or the
loop fails. It returns the last number by `out`. If it cannot fail, only tests
that are defined everywhere have to agree, as the results can be real numbers. -/
def Repeats (d : Option (D α)) (out : R → α) (fail : Option α) (n : ℕ) (s : R) (next : Label → R → R) (e : Program) : Prop :=
  Total e → ∀ (T : α → Option ℝ) (f : R → ℝ) (u : ℝ), (fail = none → ∀ a, ∃ v, T a = some v) → (∀ y, T (out y) = some (f y)) → (∀ a ∈ fail, T a = some u) →
    Obs d T (some ((ahead next e u)^[n] f s))

variable {k n N : ℕ} {F : (ι → Option (D α)) → Option (ι → Option (D α))} {d : Option (D α)} {out : R → α} {fail : Option α} {s : R} {next : Label → R → R} {e : Program}

theorem ahead_value (h : Total e) {x : Option ℝ} {u : ℝ} {f : R → ℝ} {y : R} (hx : x = e.test (fun v _ => moved next u f y v) []) : x = some (ahead next e u f y) := by
  obtain ⟨r, hr⟩ := h fun v => moved next u f y v
  rw [hx, ahead, hr]; rfl

theorem steady (g : Label → ℝ) : Tame fun v _ => g v := ⟨fun _ => measurable_const, fun v _ => ⟨|g v|, fun _ _ => le_rfl⟩⟩

/-- Where a loop is called, its tests are known. -/
theorem called {g : ι → Option (D α)} {x : Option ι} {a : ι} {T : α → Option ℝ} {u : Option ℝ} (hx : x = some a) (h : Obs (g a) T u) : Obs ((some g).bind fun g => x.bind g) T u := by subst hx; exact h
/-- What follows a draw, if something needs a value before. -/
theorem first {γ β : Type} {l : Option (D γ)} {x : Option β} {b : β} {k : Option (γ → Option (D α))} {T : α → Option ℝ} {u : Option ℝ} (hx : x = some b) (h : Obs (bindValue l k) T u) :
    Obs (bindValue l (x.bind fun _ => k)) T u := by subst hx; exact h
theorem first_real {γ β : Type} {l : Option (D γ)} {x : Option β} {b : β} {k : Option (γ → Option (D ℝ))} {T : ℝ → Option ℝ} {u : Option ℝ} (hx : x = some b) (h : Obs (GraphFibre.realBindValue l k) T u) :
    Obs (GraphFibre.realBindValue l (x.bind fun _ => k)) T u := by subst hx; exact h
/-- The value of a test for a failure, if there is one. -/
theorem failing {T : α → Option ℝ} {a : α} {u : Option ℝ} (h : T a = u) : ∀ c ∈ some a, T c = u := fun c hc => by cases hc; exact h
theorem unfailing {T : α → Option ℝ} {u : Option ℝ} : ∀ c ∈ (none : Option α), T c = u := fun c hc => by cases hc

/-- Statements on all ranks at which a loop ends. -/
theorem lowest {P : ℕ → Prop} (h : P 0) : ∀ j, j < 1 → P j := fun _ hj => Nat.lt_one_iff.1 hj ▸ h

/-- Another program with the same tests. -/
theorem Repeats.congr (r : Repeats d out fail n s next e) {e' : Program} (h : ∀ g : Label → ℝ, e'.test (fun v _ => g v) [] = e.test (fun v _ => g v) []) : Repeats d out fail n s next e' := fun t => by
  have same : ahead next e' = ahead next e := by funext u f y; rw [ahead, ahead, h]
  rw [same]
  exact r fun g => h g ▸ t g

/-- What a loop has for a test after enough rounds. -/
private theorem after_all (a : DivideConquer.Descent k) (σ : ℕ → R → ι) (stop : ∀ j, j < k → ∀ g y, (F g).bind (· (σ j y)) = some (.dirac (out y))) {T : α → Option ℝ} {u : ℝ} (hT : fail = none → ∀ a, ∃ v, T a = some v) (hu : ∀ a ∈ fail, T a = some u) (total : Total e)
    (round : ∀ j g y (T : α → Option ℝ) (f : R → ℝ) u, (Tame fun v _ => moved next u f y v) → (fail = none → ∀ a, ∃ v, T a = some v) → (∀ z, Obs (g (σ (a.next (j + k)) z)) T (some (f z))) → (∀ a ∈ fail, T a = some u) →
      Obs ((F g).bind (· (σ (j + k) y))) T (e.test (fun v _ => moved next u f y v) [])) {f : R → ℝ} (ht : ∀ y, T (out y) = some (f y)) (j : ℕ) :
    ∀ y, Obs (Recursion.iterate F (a.height j + 1) (σ j y)) T (some ((ahead next e u)^[a.height j] f y)) := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro y
    by_cases hj : j < k
    · rw [a.stop j hj]
      have e := stop j hj (Recursion.iterate F 0) y
      show ((F (Recursion.iterate F 0)).bind (· (σ j y))).bind _ = _
      rw [e]; exact ht y
    obtain ⟨i, rfl⟩ : ∃ i, j = i + k := ⟨j - k, by omega⟩
    have r := round i (Recursion.iterate F (a.height (a.next (i + k)) + 1)) y T _ u (steady _) hT (ih _ (a.smaller _ (Nat.le_add_left k i))) hu
    rw [a.descend _ (Nat.le_add_left k i), Function.iterate_succ_apply']
    exact r.trans (ahead_value total rfl)

/-- The same for a loop that calls itself first. -/
private theorem before_all (a : DivideConquer.Descent k) (σ : ℕ → ι) (stop : ∀ j, j < k → ∀ g, (F g).bind (· (σ j)) = some (.dirac (out s))) {u : ℝ} (total : Total e)
    (round : ∀ j g (T : α → Option ℝ) (f : R → ℝ) u (I : (R → ℝ) → ℝ), (∀ y, Tame fun v _ => moved next u f y v) → Total e → (∀ y, T (out y) = some (f y)) → (∀ a ∈ fail, T a = some u) →
      (∀ (T' : α → Option ℝ) f', (∀ y, T' (out y) = some (f' y)) → (∀ a ∈ fail, T' a = some u) → Obs (g (σ (a.next (j + k)))) T' (some (I f'))) →
      Obs ((F g).bind (· (σ (j + k)))) T (some (I (ahead next e u f)))) (j : ℕ) :
    ∀ (T : α → Option ℝ) f, (∀ y, T (out y) = some (f y)) → (∀ a ∈ fail, T a = some u) → Obs (Recursion.iterate F (a.height j + 1) (σ j)) T (some ((ahead next e u)^[a.height j] f s)) := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro T f ht hu
    by_cases hj : j < k
    · rw [a.stop j hj]
      have e := stop j hj (Recursion.iterate F 0)
      show ((F (Recursion.iterate F 0)).bind (· (σ j))).bind _ = _
      rw [e]; exact ht s
    obtain ⟨i, rfl⟩ : ∃ i, j = i + k := ⟨j - k, by omega⟩
    rw [a.descend _ (Nat.le_add_left k i), Function.iterate_succ_apply]
    exact round i (Recursion.iterate F (a.height (a.next (i + k)) + 1)) T f u (fun f => (ahead next e u)^[a.height (a.next (i + k))] f s) (fun _ => steady _) total ht hu (ih _ (a.smaller _ (Nat.le_add_left k i)))

/-! Loops as they are written. -/

section
variable {Γ : List Binding.Ty} {A B : Binding.Ty} {p : Binding.Expr Γ (.distribution B)} {b : Binding.Expr (A :: .arrow A (.distribution B) :: Γ) (.distribution B)} {i : Binding.Expr Γ A}
  {ξ : Env} {ρ : Binding.Env Γ} {k n N : ℕ} {s : R} {next : Label → R → R} {e : Program} {out : R → B.denote} {fail : Option B.denote}
  {G : Option ((A.denote → Option (D B.denote)) → Option (A.denote → Option (D B.denote))) → Option (A.denote → Option (D B.denote))}

/-- A loop that calls itself with the next number, and returns the last one. -/
theorem Repeats.tail (hG : Recursive G) (hp : p = .app (.unary G (.lam (.lam b))) i) (a : DivideConquer.Descent k) (σ : ℕ → R → A.denote) (hs : i.evalDirect ξ ρ = some (σ n s)) (hn : a.height n = N)
    (stop : ∀ j, j < k → ∀ g y, body b ξ ρ g (σ j y) = some (.dirac (out y))) (calls : Keeps 1 A B b)
    (round : ∀ j g y (T : B.denote → Option ℝ) (f : R → ℝ) u, (Tame fun v _ => moved next u f y v) → (fail = none → ∀ a, ∃ v, T a = some v) → (∀ z, Obs (g (σ (a.next (j + k)) z)) T (some (f z))) → (∀ a ∈ fail, T a = some u) →
      Obs (body b ξ ρ g (σ (j + k) y)) T (e.test (fun v _ => moved next u f y v) [])) : Repeats (p.evalDirect ξ ρ) out fail N s next e := by
  subst hn
  exact fun total T f u hT ht hu => tested calls hG hp hs (after_all (F := fun g => some fun s => body b ξ ρ g s) a σ stop hT hu total round ht n s)

/-- A loop that calls itself first, and then changes the number. -/
theorem Repeats.head (hG : Recursive G) (hp : p = .app (.unary G (.lam (.lam b))) i) (a : DivideConquer.Descent k) (σ : ℕ → A.denote) (hs : i.evalDirect ξ ρ = some (σ n)) (hn : a.height n = N)
    (stop : ∀ j, j < k → ∀ g, body b ξ ρ g (σ j) = some (.dirac (out s))) (calls : Keeps 1 A B b)
    (round : ∀ j g (T : B.denote → Option ℝ) (f : R → ℝ) u (I : (R → ℝ) → ℝ), (∀ y, Tame fun v _ => moved next u f y v) → Total e → (∀ y, T (out y) = some (f y)) → (∀ a ∈ fail, T a = some u) →
      (∀ (T' : B.denote → Option ℝ) f', (∀ y, T' (out y) = some (f' y)) → (∀ a ∈ fail, T' a = some u) → Obs (g (σ (a.next (j + k)))) T' (some (I f'))) →
      Obs (body b ξ ρ g (σ (j + k))) T (some (I (ahead next e u f)))) : Repeats (p.evalDirect ξ ρ) out fail N s next e := by
  subst hn
  exact fun total T f u _ ht hu => tested calls hG hp hs (before_all (F := fun g => some fun s => body b ξ ρ g s) a σ stop total round n T f ht hu)
end
end

#qsym_check_axioms Repeats.tail
#qsym_check_axioms Repeats.head
end QSym.Distribution.Rounds
