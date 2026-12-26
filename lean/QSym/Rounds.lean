import QSym.CellChoice
import QSym.DivideConquer

/-! Counted loops whose rounds have finitely many outcomes. A round is a program
that returns a label: the number that the loop goes on with depends on it, or
the loop fails. So the test of a loop is that of a round, many times. -/
set_option linter.unusedSectionVars false
noncomputable section
namespace QSym.Distribution.Rounds
open RealTerm Cylinder MeasureTheory
variable {α β γ ι R : Type}

/-! Programs that call the same function at the same places. -/

/-- All points from which a program can go on have this property. -/
def Points (P : β → Prop) : D β → Prop
  | .invalid | .zero => True
  | .dirac a => P a
  | .density _ v => ∀ r a, v r = some a → P a
  | .add d e => Points P d ∧ Points P e
  | .scale _ d => Points P d
  | .integral f => ∀ r, Points P (f r)
  | .sum f => ∀ i, Points P (f i)

def All (d : Option (D β)) (P : β → Prop) : Prop := ∀ e, d = some e → Points P e

theorem bind_same {k l : β → Option (D α)} : ∀ {d : D β}, Points (fun a => k a = l a) d → bind d k = bind d l
  | .invalid, _ | .zero, _ => rfl
  | .dirac _, h => h
  | .density w v, h => congrArg some (congrArg Presentation.integral (funext fun r => by
      cases hv : v r with
      | none => rfl
      | some a => exact congrArg (fun x => (scaleValue (w r) x).getD .invalid) (h r a hv)))
  | .add _ _, h => congrArg₂ addValue (bind_same h.1) (bind_same h.2)
  | .scale r _, h => congrArg (scaleValue (some r)) (bind_same h)
  | .integral _, h => congrArg some (congrArg Presentation.integral (funext fun r => congrArg (fun x => x.getD .invalid) (bind_same (h r))))
  | .sum _, h => congrArg some (congrArg Presentation.sum (funext fun i => congrArg (fun x => x.getD .invalid) (bind_same (h i))))

theorem realBind_same {k l : β → Option (D ℝ)} : ∀ {d : D β}, Points (fun a => k a = l a) d → GraphFibre.realBind d k = GraphFibre.realBind d l
  | .invalid, _ | .zero, _ => rfl
  | .dirac _, h => h
  | .density w v, h => congrArg some (congrArg GraphFibre.realIntegralRows (funext fun r => by
      cases hv : v r with
      | none => rfl
      | some a => exact congrArg (fun x => (scaleValue (w r) x).getD .invalid) (h r a hv)))
  | .add _ _, h => congrArg₂ addValue (realBind_same h.1) (realBind_same h.2)
  | .scale r _, h => congrArg (scaleValue (some r)) (realBind_same h)
  | .integral _, h => congrArg some (congrArg GraphFibre.realIntegralRows (funext fun r => congrArg (fun x => x.getD .invalid) (bind_same (h r))))
  | .sum _, h => congrArg some (congrArg Presentation.sum (funext fun i => congrArg (fun x => x.getD .invalid) (realBind_same (h i))))

private theorem points_getD {P : β → Prop} {d : Option (D β)} (h : All d P) : Points P (d.getD .invalid) := by
  cases d with
  | none => trivial
  | some e => exact h e rfl

/-! The points of a program are found like its tests (`Cylinder.Obs`). -/
namespace All
variable {P : β → Prop}

theorem void : All (zeroValue (α := β)) P := fun _ h => by cases h; trivial
theorem pass {x : Option β} {a : β} (hx : x = some a) (h : P a) : All (diracValue x) P := fun _ e => by subst hx; cases e; exact h
theorem scale {w : Option ℝ} {r : ℝ} {d : Option (D β)} (_ : w = some r) (h : All d P) : All (scaleValue w d) P := fun e he => by
  cases w with
  | none => cases he
  | some r => cases d with
    | none => cases he
    | some d => cases he; exact h d rfl
theorem add {d d' : Option (D β)} (h : All d P) (h' : All d' P) : All (addValue d d') P := fun e he => by
  cases d with
  | none => cases he
  | some d => cases d' with
    | none => cases he
    | some d' => cases he; exact ⟨h d rfl, h' d' rfl⟩
theorem point_at {d : Option (D β)} {a : β} (hd : d = some (.dirac a)) (h : P a) : All d P := fun e he => by subst hd; cases he; exact h
theorem empty_at {d : Option (D β)} (hd : d = some .zero) : All d P := fun e he => by subst hd; cases he; trivial
theorem yes {p : Option Bool} {d d' : Option (D β)} (hp : p = some true) (h : All d P) : All (Binding.conditionalValue p d d') P := by subst hp; exact h
theorem no {p : Option Bool} {d d' : Option (D β)} (hp : p = some false) (h : All d' P) : All (Binding.conditionalValue p d d') P := by subst hp; exact h
theorem choose {p : Option Bool} {b : Bool} {d d' : Option (D β)} (hp : p = some b) (h : b = true → All d P) (h' : b = false → All d' P) :
    All (Binding.conditionalValue p d d') P := by
  subst hp
  cases b with
  | true => exact h rfl
  | false => exact h' rfl
theorem split {d : Option (D β)} (c : Cond) {xs : List ℝ} [Values] (h : c.holds xs = true → All d P) (h' : c.holds xs = false → All d P) : All d P := by
  cases hc : c.holds xs with
  | true => exact h hc
  | false => exact h' hc
theorem guard {g : Option Bool} {d : Option (D β)} (hg : g = some true) (h : All d P) : All (Binding.guardValue g d) P := by subst hg; exact h
theorem guarded {g : Option Bool} {b : Bool} {d : Option (D β)} (hg : g = some b) (h : b = true → All d P) : All (Binding.guardValue g d) P := by
  subst hg
  cases b with
  | true => exact h rfl
  | false => exact fun _ he => by cases he
theorem missing {d : Option (D β)} (h : d = none) : All d P := fun _ he => by subst h; cases he
theorem draw {P : ℝ → Prop} {w : ℝ → Option ℝ} {W : ℝ → ℝ} (_ : ∀ x, w x = some (W x)) (h : ∀ x, P x) : All (weightValue (some w) lebesgueValue) P :=
  fun _ he => by cases he; exact fun _ a _ => h a

private theorem weighted {w : β → Option ℝ} : ∀ {d e : D β}, Points P d → Distribution.weight w d = some e → Points P e
  | .invalid, _, _, he => by cases he
  | .zero, _, _, he => by cases he; trivial
  | .dirac a, _, h, he => by
    obtain ⟨r, _, rfl⟩ := Option.map_eq_some'.1 he
    exact h
  | .density _ _, _, h, he => by cases he; exact h
  | .add d d', e, h, he => add (d := Distribution.weight w d) (fun _ hd => weighted h.1 hd) (fun _ hd => weighted h.2 hd) e he
  | .scale r d, e, h, he => scale (w := some r) rfl (d := Distribution.weight w d) (fun _ hd => weighted (d := d) h hd) e he
  | .integral f, _, h, he => by cases he; exact fun r => points_getD fun _ hd => weighted (h r) hd
  | .sum f, _, h, he => by cases he; exact fun i => points_getD fun _ hd => weighted (h i) hd
theorem weight {w : β → Option ℝ} {d : Option (D β)} (h : All d P) : All (weightValue (some w) d) P := fun e he => by
  cases d with
  | none => cases he
  | some d => exact weighted (h d rfl) he

private theorem bound {k : β → Option (D α)} {P : α → Prop} : ∀ {d : D β} {e : D α}, Points (fun a => All (k a) P) d → Distribution.bind d k = some e → Points P e
  | .invalid, _, _, he => by cases he
  | .zero, _, _, he => by cases he; trivial
  | .dirac a, e, h, he => h e he
  | .density w v, _, h, he => by
    cases he
    intro r
    refine points_getD fun e he => ?_
    cases hv : v r with
    | none => rw [hv] at he; cases hw : w r <;> rw [hw] at he <;> cases he
    | some a =>
      rw [hv] at he
      cases hw : w r with
      | none => rw [hw] at he; cases he
      | some x => rw [hw] at he; exact scale (w := some x) rfl (h r a hv) e he
  | .add d d', e, h, he => add (d := Distribution.bind d k) (fun _ hd => bound h.1 hd) (fun _ hd => bound h.2 hd) e he
  | .scale r d, e, h, he => scale (w := some r) rfl (d := Distribution.bind d k) (fun _ hd => bound (d := d) h hd) e he
  | .integral f, _, h, he => by cases he; exact fun r => points_getD fun _ hd => bound (h r) hd
  | .sum f, _, h, he => by cases he; exact fun i => points_getD fun _ hd => bound (h i) hd
theorem bind {d : Option (D β)} {k : β → Option (D α)} {P : α → Prop} (h : All d fun a => All (k a) P) : All (bindValue d (some k)) P := fun e he => by
  cases d with
  | none => cases he
  | some d => exact bound (h d rfl) he
end All

/-! The same law, whichever function is called. -/

theorem same_call {g h : ι → Option (D α)} {x : Option ι} {a : ι} (hx : x = some a) (e : g a = h a) :
    ((some g).bind fun g => x.bind g) = (some h).bind fun h => x.bind h := by subst hx; exact e
theorem same_source {d d' : Option (D β)} {k : β → Option (D α)} (h : d = d') : bindValue d (some k) = bindValue d' (some k) := by rw [h]
theorem same_source_real {d d' : Option (D β)} {k : β → Option (D ℝ)} (h : d = d') : GraphFibre.realBindValue d (some k) = GraphFibre.realBindValue d' (some k) := by rw [h]
theorem same_rest {d : Option (D β)} {k l : β → Option (D α)} (h : All d fun a => k a = l a) : bindValue d (some k) = bindValue d (some l) := by
  cases d with
  | none => rfl
  | some d => exact bind_same (h d rfl)
theorem same_rest_real {d : Option (D β)} {k l : β → Option (D ℝ)} (h : All d fun a => k a = l a) : GraphFibre.realBindValue d (some k) = GraphFibre.realBindValue d (some l) := by
  cases d with
  | none => rfl
  | some d => exact realBind_same (h d rfl)
theorem same_scale {w : Option ℝ} {d d' : Option (D α)} (h : d = d') : scaleValue w d = scaleValue w d' := by rw [h]
theorem same_weight {w : Option (α → Option ℝ)} {d d' : Option (D α)} (h : d = d') : weightValue w d = weightValue w d' := by rw [h]
theorem same_guard {g : Option Bool} {d d' : Option (D α)} (h : d = d') : Binding.guardValue g d = Binding.guardValue g d' := by rw [h]
theorem same_yes {p : Option Bool} {d d' e e' : Option (D α)} (hp : p = some true) (h : d = d') : Binding.conditionalValue p d e = Binding.conditionalValue p d' e' := by subst hp; exact h
theorem same_no {p : Option Bool} {d d' e e' : Option (D α)} (hp : p = some false) (h : e = e') : Binding.conditionalValue p d e = Binding.conditionalValue p d' e' := by subst hp; exact h
theorem same_split {x y : β} (c : Cond) {xs : List ℝ} [Values] (h : c.holds xs = true → x = y) (h' : c.holds xs = false → x = y) : x = y := by
  cases hc : c.holds xs with
  | true => exact h hc
  | false => exact h' hc
theorem same_choose {p : Option Bool} {b : Bool} {d d' e e' : Option (D α)} (hp : p = some b) (h : b = true → d = d') (h' : b = false → e = e') : Binding.conditionalValue p d e = Binding.conditionalValue p d' e' := by
  subst hp
  cases b with
  | true => exact h rfl
  | false => exact h' rfl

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

/-- The recursion that a loop is, in either form. -/
def Recursive (G : Option ((ι → Option (D α)) → Option (ι → Option (D α))) → Option (ι → Option (D α))) : Prop := G = Atomic.functionValue ∨ G = Recursion.fixedValue

private theorem valued {G : Option ((ι → Option (D α)) → Option (ι → Option (D α))) → Option (ι → Option (D α))} (hG : Recursive G) {x : ι} {M : ℕ} {v : D α} (hv : Recursion.iterate F M x = some v)
    (h : ∀ m, M ≤ m → Recursion.iterate F m x = Recursion.iterate F M x) : ((G (some F)).bind fun f => (some x).bind f) = some v := by
  have s : Recursion.settle (fun j => Recursion.iterate F j x) = some v := Recursion.settle_eq_some M fun m hm => (h m hm).trans hv
  rcases hG with rfl | rfl
  · show (Recursion.settle fun j => Recursion.iterate F j x).orElse (fun _ => Atomic.kernelValueAt (fun k y => (F k).bind (· y)) x) = some v
    rw [s]; rfl
  · exact s

/-- The recursion has settled when all rounds are over. -/
private theorem settled (a : DivideConquer.Descent k) (σ : ℕ → R → ι) (stop : ∀ j, j < k → ∀ g h y, (F g).bind (· (σ j y)) = (F h).bind (· (σ j y)))
    (same : ∀ j g h y, (∀ z, g (σ (a.next (j + k)) z) = h (σ (a.next (j + k)) z)) → (F g).bind (· (σ (j + k) y)) = (F h).bind (· (σ (j + k) y))) (j : ℕ) :
    ∀ y m, a.height j + 1 ≤ m → Recursion.iterate F m (σ j y) = Recursion.iterate F (a.height j + 1) (σ j y) := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro y m hm
    obtain ⟨m, rfl⟩ : ∃ i, m = i + 1 := ⟨m - 1, by omega⟩
    by_cases hj : j < k
    · exact stop j hj _ _ y
    obtain ⟨i, rfl⟩ : ∃ i, j = i + k := ⟨j - k, by omega⟩
    rw [a.descend _ (Nat.le_add_left k i)] at hm ⊢
    exact same i _ _ y fun z => (ih _ (a.smaller _ (Nat.le_add_left k i)) z m (by omega)).trans rfl

private theorem ends_with {G : Option ((ι → Option (D α)) → Option (ι → Option (D α))) → Option (ι → Option (D α))} (hG : Recursive G) (a : DivideConquer.Descent k) (σ : ℕ → R → ι) {input : Option ι} (hd : d = (G (some F)).bind fun f => input.bind f) (hs : input = some (σ n s)) (hn : a.height n = N)
    (stop : ∀ j, j < k → ∀ g y, (F g).bind (· (σ j y)) = some (.dirac (out y)))
    (same : ∀ j g h y, (∀ z, g (σ (a.next (j + k)) z) = h (σ (a.next (j + k)) z)) → (F g).bind (· (σ (j + k) y)) = (F h).bind (· (σ (j + k) y)))
    (round : ∀ j g y (T : α → Option ℝ) (f : R → ℝ) u, (Tame fun v _ => moved next u f y v) → (fail = none → ∀ a, ∃ v, T a = some v) → (∀ z, Obs (g (σ (a.next (j + k)) z)) T (some (f z))) → (∀ a ∈ fail, T a = some u) →
      Obs ((F g).bind (· (σ (j + k) y))) T (e.test (fun v _ => moved next u f y v) [])) : Repeats d out fail N s next e := by
  subst hd hs hn
  intro total T f u hT ht hu
  have h (j : ℕ) : ∀ y, Obs (Recursion.iterate F (a.height j + 1) (σ j y)) T (some ((ahead next e u)^[a.height j] f y)) := by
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
  have here := h n s
  cases hv : Recursion.iterate F (a.height n + 1) (σ n s) with
  | none => rw [hv] at here; cases here
  | some v =>
    rw [valued hG hv (settled a σ (fun j hj g h y => (stop j hj g y).trans (stop j hj h y).symm) same n s), ← hv]
    exact here

private theorem starts_with {G : Option ((ι → Option (D α)) → Option (ι → Option (D α))) → Option (ι → Option (D α))} (hG : Recursive G) (a : DivideConquer.Descent k) (σ : ℕ → ι) {input : Option ι} (hd : d = (G (some F)).bind fun f => input.bind f) (hs : input = some (σ n)) (hn : a.height n = N)
    (stop : ∀ j, j < k → ∀ g, (F g).bind (· (σ j)) = some (.dirac (out s)))
    (same : ∀ j g h, g (σ (a.next (j + k))) = h (σ (a.next (j + k))) → (F g).bind (· (σ (j + k))) = (F h).bind (· (σ (j + k))))
    (round : ∀ j g (T : α → Option ℝ) (f : R → ℝ) u (I : (R → ℝ) → ℝ), (∀ y, Tame fun v _ => moved next u f y v) → Total e → (∀ y, T (out y) = some (f y)) → (∀ a ∈ fail, T a = some u) →
      (∀ (T' : α → Option ℝ) f', (∀ y, T' (out y) = some (f' y)) → (∀ a ∈ fail, T' a = some u) → Obs (g (σ (a.next (j + k)))) T' (some (I f'))) →
      Obs ((F g).bind (· (σ (j + k)))) T (some (I (ahead next e u f)))) : Repeats d out fail N s next e := by
  subst hd hs hn
  intro total T f u _ ht hu
  have h (j : ℕ) : ∀ (T : α → Option ℝ) f, (∀ y, T (out y) = some (f y)) → (∀ a ∈ fail, T a = some u) → Obs (Recursion.iterate F (a.height j + 1) (σ j)) T (some ((ahead next e u)^[a.height j] f s)) := by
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
  have here := h n T f ht hu
  cases hv : Recursion.iterate F (a.height n + 1) (σ n) with
  | none => rw [hv] at here; cases here
  | some v =>
    rw [valued hG hv (settled a (fun j (_ : Unit) => σ j) (fun j hj g h _ => (stop j hj g).trans (stop j hj h).symm) (fun j g h _ hs => same j g h (hs ())) n ()), ← hv]
    exact here

/-! Loops as they are written. -/

section
variable {Γ : List Binding.Ty} {A B : Binding.Ty} {p : Binding.Expr Γ (.distribution B)} {b : Binding.Expr (A :: .arrow A (.distribution B) :: Γ) (.distribution B)} {i : Binding.Expr Γ A}
  {ξ : Env} {ρ : Binding.Env Γ} {k n N : ℕ} {s : R} {next : Label → R → R} {e : Program} {out : R → B.denote} {fail : Option B.denote}
  {G : Option ((A.denote → Option (D B.denote)) → Option (A.denote → Option (D B.denote))) → Option (A.denote → Option (D B.denote))}

/-- The body of a loop for a state, where `g` stands for its calls. -/
abbrev body (b : Binding.Expr (A :: .arrow A (.distribution B) :: Γ) (.distribution B)) (ξ : Env) (ρ : Binding.Env Γ) (g : A.denote → Option (D B.denote)) (s : A.denote) : Option (D B.denote) :=
  b.evalDirect ξ (Binding.Env.cons (some s) (Binding.Env.cons (some g) ρ))

/-- A loop that calls itself with the next number, and returns the last one. -/
theorem Repeats.tail (hG : Recursive G) (hp : p = .app (.unary G (.lam (.lam b))) i) (a : DivideConquer.Descent k) (σ : ℕ → R → A.denote) (hs : i.evalDirect ξ ρ = some (σ n s)) (hn : a.height n = N)
    (stop : ∀ j, j < k → ∀ g y, body b ξ ρ g (σ j y) = some (.dirac (out y)))
    (same : ∀ j g h y, (∀ z, g (σ (a.next (j + k)) z) = h (σ (a.next (j + k)) z)) → body b ξ ρ g (σ (j + k) y) = body b ξ ρ h (σ (j + k) y))
    (round : ∀ j g y (T : B.denote → Option ℝ) (f : R → ℝ) u, (Tame fun v _ => moved next u f y v) → (fail = none → ∀ a, ∃ v, T a = some v) → (∀ z, Obs (g (σ (a.next (j + k)) z)) T (some (f z))) → (∀ a ∈ fail, T a = some u) →
      Obs (body b ξ ρ g (σ (j + k) y)) T (e.test (fun v _ => moved next u f y v) [])) : Repeats (p.evalDirect ξ ρ) out fail N s next e := by
  subst hp
  exact ends_with (F := fun g => some fun s => body b ξ ρ g s) hG a σ rfl hs hn stop same round

/-- A loop that calls itself first, and then changes the number. -/
theorem Repeats.head (hG : Recursive G) (hp : p = .app (.unary G (.lam (.lam b))) i) (a : DivideConquer.Descent k) (σ : ℕ → A.denote) (hs : i.evalDirect ξ ρ = some (σ n)) (hn : a.height n = N)
    (stop : ∀ j, j < k → ∀ g, body b ξ ρ g (σ j) = some (.dirac (out s)))
    (same : ∀ j g h, g (σ (a.next (j + k))) = h (σ (a.next (j + k))) → body b ξ ρ g (σ (j + k)) = body b ξ ρ h (σ (j + k)))
    (round : ∀ j g (T : B.denote → Option ℝ) (f : R → ℝ) u (I : (R → ℝ) → ℝ), (∀ y, Tame fun v _ => moved next u f y v) → Total e → (∀ y, T (out y) = some (f y)) → (∀ a ∈ fail, T a = some u) →
      (∀ (T' : B.denote → Option ℝ) f', (∀ y, T' (out y) = some (f' y)) → (∀ a ∈ fail, T' a = some u) → Obs (g (σ (a.next (j + k)))) T' (some (I f'))) →
      Obs (body b ξ ρ g (σ (j + k))) T (some (I (ahead next e u f)))) : Repeats (p.evalDirect ξ ρ) out fail N s next e := by
  subst hp
  exact starts_with (F := fun g => some fun s => body b ξ ρ g s) hG a σ rfl hs hn stop same round
end
end

#qsym_check_axioms same_rest
#qsym_check_axioms same_rest_real
#qsym_check_axioms Repeats.tail
#qsym_check_axioms Repeats.head
end QSym.Distribution.Rounds
