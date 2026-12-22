import QSym.RecursionObserve
import QSym.DistributionAtomRows

/-! Recursions whose results are finite combinations of point masses, written
with compositions whose kernels may read the recursion themselves, as a
recursion that draws two results of its calls one after the other does. Such
an unfolding is not continuous on all distributions: a composition with the
zero distribution is zero whatever its kernel is. On finite combinations of
point masses it is: a composition with one is missing as soon as its kernel is
missing at one of its points. The approximations of the recursion are such
combinations, so they keep a value once they have one, and the value of the
recursion is its unfolding. Where each composition draws from a source that
reads no calls, or from one whose kernel has masses that do not depend on its
points, the mass of the unfolding reads the results of the calls through their
masses only, so that the masses of the recursion are the recursion on masses
that the unfolding at point masses with given masses is. -/

namespace QSym.Recursion
open Distribution

/-- Finite combinations of point masses. -/
inductive Atoms {γ : Type} : D γ → Prop
  | dirac (x : γ) : Atoms (.dirac x)
  | add {a b : D γ} : Atoms a → Atoms b → Atoms (.add a b)
  | scale (r : ℝ) {a : D γ} : Atoms a → Atoms (.scale r a)

/-- A presentation that is missing or a finite combination of point masses. -/
def AtomsValue {γ : Type} (d : Option (D γ)) : Prop := ∀ e, d = some e → Atoms e

/-- Programs whose results are finite combinations of point masses, reading a
recursion whose results are such: point masses at values, calls at arguments,
sums, scalings, branches and compositions, whose kernels may call the
recursion again. Values, arguments, weights and tests read no calls. -/
inductive Draw (α β : Type) : Type → Type 1 where
  | dirac {γ : Type} : (α → Option γ) → Draw α β γ
  | call : (α → Option α) → Draw α β β
  | fail {γ : Type} : Draw α β γ
  | add {γ : Type} : Draw α β γ → Draw α β γ → Draw α β γ
  | scale {γ : Type} : (α → Option ℝ) → Draw α β γ → Draw α β γ
  | branch {γ : Type} : (α → Option Bool) → Draw α β γ → Draw α β γ → Draw α β γ
  | bind {γ δ : Type} : Draw α β γ → (γ → Draw α β δ) → Draw α β δ
  /-- A distribution that reads no calls and is a finite combination of point
  masses wherever it is there, as the value of another recursion that draws. -/
  | const {γ : Type} (d : α → Option (D γ)) : (∀ x, AtomsValue (d x)) → Draw α β γ

variable {α β γ δ : Type}

def Draw.eval (g : α → Option (D β)) (x : α) : {γ : Type} → Draw α β γ → Option (D γ)
  | _, .dirac v => diracValue (v x)
  | _, .call a => (a x).bind g
  | _, .fail => none
  | _, .add p q => addValue (p.eval g x) (q.eval g x)
  | _, .scale r p => scaleValue (r x) (p.eval g x)
  | _, .branch c p q => (c x).bind (fun b => if b then p.eval g x else q.eval g x)
  | _, .bind p k => bindValue (p.eval g x) (some fun a => (k a).eval g x)
  | _, .const d _ => d x

theorem atoms_bind {d : D γ} (hd : Atoms d) {k : γ → Option (D δ)} (hk : ∀ a, AtomsValue (k a)) :
    AtomsValue (Distribution.bind d k) := by
  induction hd with
  | dirac x => exact hk x
  | add _ _ ia ib =>
    intro e he
    simp only [Distribution.bind, addValue] at he
    cases h1 : Distribution.bind _ k with
    | none => rw [h1] at he; exact Option.noConfusion he
    | some u =>
      cases h2 : Distribution.bind _ k with
      | none => rw [h1, h2] at he; exact Option.noConfusion he
      | some v =>
        rw [h1, h2] at he
        cases he
        exact .add (ia u h1) (ib v h2)
  | scale r _ ih =>
    intro e he
    simp only [Distribution.bind, scaleValue] at he
    cases h1 : Distribution.bind _ k with
    | none => rw [h1] at he; exact Option.noConfusion he
    | some u =>
      rw [h1] at he
      cases he
      exact .scale r (ih u h1)

theorem atoms_eval (g : α → Option (D β)) (hg : ∀ y, AtomsValue (g y)) (x : α) :
    ∀ {γ : Type} (p : Draw α β γ), AtomsValue (p.eval g x)
  | _, .dirac v => by
    intro e he
    cases h : v x with
    | none => simp [Draw.eval, diracValue, h] at he
    | some u => simp [Draw.eval, diracValue, h] at he; subst he; exact .dirac u
  | _, .call a => by
    intro e he
    cases h : a x with
    | none => simp [Draw.eval, h] at he
    | some y => simp only [Draw.eval, h, Option.some_bind] at he; exact hg y e he
  | _, .fail => by intro e he; exact Option.noConfusion he
  | _, .add p q => by
    intro e he
    have hp := atoms_eval g hg x p
    have hq := atoms_eval g hg x q
    simp only [Draw.eval, addValue] at he
    cases h1 : p.eval g x with
    | none => rw [h1] at he; exact Option.noConfusion he
    | some u =>
      cases h2 : q.eval g x with
      | none => rw [h1, h2] at he; exact Option.noConfusion he
      | some v =>
        rw [h1, h2] at he
        cases he
        exact .add (hp u h1) (hq v h2)
  | _, .scale r p => by
    intro e he
    have hp := atoms_eval g hg x p
    simp only [Draw.eval, scaleValue] at he
    cases h0 : r x with
    | none => rw [h0] at he; exact Option.noConfusion he
    | some s =>
      cases h1 : p.eval g x with
      | none => rw [h0, h1] at he; exact Option.noConfusion he
      | some u =>
        rw [h0, h1] at he
        cases he
        exact .scale s (hp u h1)
  | _, .branch c p q => by
    intro e he
    cases h : c x with
    | none => simp [Draw.eval, h] at he
    | some b =>
      cases b
      · simp only [Draw.eval, h, Option.some_bind] at he; exact atoms_eval g hg x q e he
      · simp only [Draw.eval, h, Option.some_bind] at he; exact atoms_eval g hg x p e he
  | _, .bind p k => by
    intro e he
    simp only [Draw.eval, bindValue] at he
    cases h1 : p.eval g x with
    | none => rw [h1] at he; exact Option.noConfusion he
    | some u =>
      rw [h1] at he
      exact atoms_bind (atoms_eval g hg x p u h1) (fun a => atoms_eval g hg x (k a)) e he
  | _, .const _ hd => hd x

/-- One function is defined wherever another is, with the same value. -/
def Below (g g' : α → Option γ) : Prop := ∀ y e, g y = some e → g' y = some e

theorem bind_keeps {d : D γ} (hd : Atoms d) {k k' : γ → Option (D δ)}
    (hk : ∀ a e, k a = some e → k' a = some e) : ∀ e, Distribution.bind d k = some e → Distribution.bind d k' = some e := by
  induction hd with
  | dirac x => exact hk x
  | add _ _ ia ib =>
    intro e he
    simp only [Distribution.bind, addValue] at he ⊢
    cases h1 : Distribution.bind _ k with
    | none => rw [h1] at he; exact Option.noConfusion he
    | some u =>
      cases h2 : Distribution.bind _ k with
      | none => rw [h1, h2] at he; exact Option.noConfusion he
      | some v =>
        rw [h1, h2] at he
        rw [ia u h1, ib v h2]
        exact he
  | scale r _ ih =>
    intro e he
    simp only [Distribution.bind, scaleValue] at he ⊢
    cases h1 : Distribution.bind _ k with
    | none => rw [h1] at he; exact Option.noConfusion he
    | some u =>
      rw [h1] at he
      rw [ih u h1]
      exact he

theorem eval_keeps {g g' : α → Option (D β)} (hg : ∀ y, AtomsValue (g y)) (h : Below g g') (x : α) :
    ∀ {γ : Type} (p : Draw α β γ), ∀ e, p.eval g x = some e → p.eval g' x = some e
  | _, .dirac v => fun _ he => he
  | _, .call a => by
    intro e he
    cases hx : a x with
    | none => simp [Draw.eval, hx] at he
    | some y => simp only [Draw.eval, hx, Option.some_bind] at he ⊢; exact h y e he
  | _, .fail => fun _ he => he
  | _, .add p q => by
    intro e he
    simp only [Draw.eval, addValue] at he ⊢
    cases h1 : p.eval g x with
    | none => rw [h1] at he; exact Option.noConfusion he
    | some u =>
      cases h2 : q.eval g x with
      | none => rw [h1, h2] at he; exact Option.noConfusion he
      | some v =>
        rw [h1, h2] at he
        rw [eval_keeps hg h x p u h1, eval_keeps hg h x q v h2]
        exact he
  | _, .scale r p => by
    intro e he
    simp only [Draw.eval, scaleValue] at he ⊢
    cases h0 : r x with
    | none => rw [h0] at he; exact Option.noConfusion he
    | some s =>
      cases h1 : p.eval g x with
      | none => rw [h0, h1] at he; exact Option.noConfusion he
      | some u =>
        rw [h0, h1] at he
        rw [eval_keeps hg h x p u h1]
        exact he
  | _, .branch c p q => by
    intro e he
    cases hc : c x with
    | none => simp [Draw.eval, hc] at he
    | some b =>
      cases b
      · simp only [Draw.eval, hc, Option.some_bind] at he ⊢; exact eval_keeps hg h x q e he
      · simp only [Draw.eval, hc, Option.some_bind] at he ⊢; exact eval_keeps hg h x p e he
  | _, .bind p k => by
    intro e he
    simp only [Draw.eval, bindValue] at he ⊢
    cases h1 : p.eval g x with
    | none => rw [h1] at he; exact Option.noConfusion he
    | some u =>
      rw [h1] at he
      rw [eval_keeps hg h x p u h1]
      exact bind_keeps (atoms_eval g hg x p u h1) (fun a => eval_keeps hg h x (k a)) e he
  | _, .const _ _ => fun _ he => he

theorem atoms_mass {d : D γ} (hd : Atoms d) : ∃ w, massValue (some d) = some w := by
  induction hd with
  | dirac x => exact ⟨1, rfl⟩
  | add _ _ ia ib =>
    obtain ⟨u, hu⟩ := ia
    obtain ⟨v, hv⟩ := ib
    exact ⟨u + v, by
      show massValue (addValue (some _) (some _)) = _
      rw [mass_addValue, hu, hv]; rfl⟩
  | scale r _ ih =>
    obtain ⟨u, hu⟩ := ih
    exact ⟨r * u, by
      show massValue (scaleValue (some r) (some _)) = _
      rw [mass_scaleValue, hu]; rfl⟩

/-- A finite combination of point masses has a point. -/
theorem atoms_point {d : D γ} (hd : Atoms d) : Nonempty γ := by
  induction hd with
  | dirac x => exact ⟨x⟩
  | add _ _ ia _ => exact ia
  | scale _ _ ih => exact ih

/-- A composition with a finite combination of point masses whose kernel has
one mass at all points has the product of the masses. -/
theorem mass_bind_atoms {d : D γ} (hd : Atoms d) (K : γ → Option (D δ))
    (hK : ∀ a b, massValue (K a) = massValue (K b)) (a : γ) :
    massValue (Distribution.bind d K) = Value.mul (massValue (some d)) (massValue (K a)) := by
  induction hd with
  | dirac x =>
    show massValue (K x) = Value.mul (some 1) (massValue (K a))
    rw [hK x a]
    cases massValue (K a) <;> simp [Value.mul]
  | add ha hb ia ib =>
    show massValue (addValue (Distribution.bind _ K) (Distribution.bind _ K)) = Value.mul (massValue (addValue (some _) (some _))) _
    rw [mass_addValue, mass_addValue, ia, ib]
    obtain ⟨u, hu⟩ := atoms_mass ha
    obtain ⟨v, hv⟩ := atoms_mass hb
    rw [hu, hv]
    cases massValue (K a) <;> simp [Value.mul, Value.add, add_mul]
  | scale r ha ih =>
    show massValue (scaleValue (some r) (Distribution.bind _ K)) = Value.mul (massValue (scaleValue (some r) (some _))) _
    rw [mass_scaleValue, mass_scaleValue, ih]
    obtain ⟨u, hu⟩ := atoms_mass ha
    rw [hu]
    cases massValue (K a) <;> simp [Value.mul, mul_assoc]

/-- The point masses at one value with given masses. -/
def sections (c : β) (m : α → Option ℝ) : α → Option (D β) :=
  fun y => scaleValue (m y) (diracValue (some c))

theorem sections_atoms (c : β) (m : α → Option ℝ) (y : α) : AtomsValue (sections c m y) := by
  intro e he
  cases h : m y with
  | none => simp [sections, scaleValue, h] at he
  | some r =>
    simp [sections, scaleValue, diracValue, h] at he
    subst he
    exact .scale r (.dirac c)

theorem sections_mass (c : β) (m : α → Option ℝ) (y : α) : massValue (sections c m y) = m y := by
  show massValue (scaleValue (m y) (diracValue (some c))) = m y
  rw [mass_scaleValue, mass_dirac]
  cases m y <;> simp [Value.mul]

/-- The compositions read the recursion through masses: their sources read
no calls, or their kernels have one mass at all their points, at the point
masses at one value with any masses. -/
def Draw.Uniform (c : β) : {γ : Type} → Draw α β γ → Prop
  | _, .dirac _ => True
  | _, .call _ => True
  | _, .fail => True
  | _, .add p q => p.Uniform c ∧ q.Uniform c
  | _, .scale _ p => p.Uniform c
  | _, .branch _ p q => p.Uniform c ∧ q.Uniform c
  | _, .bind p k => p.Uniform c ∧ (∀ a, (k a).Uniform c) ∧
      ((∀ g g' x, p.eval g x = p.eval g' x) ∨
        ∀ m x a b, massValue ((k a).eval (sections c m) x) = massValue ((k b).eval (sections c m) x))
  | _, .const _ _ => True

theorem Draw.uniform_add {c : β} {p q : Draw α β γ} (hp : p.Uniform c) (hq : q.Uniform c) :
    (Draw.add p q).Uniform c := by
  show p.Uniform c ∧ q.Uniform c
  exact ⟨hp, hq⟩

theorem Draw.uniform_scale {c : β} {r : α → Option ℝ} {p : Draw α β γ} (hp : p.Uniform c) :
    (Draw.scale r p).Uniform c := hp

theorem Draw.uniform_branch {c : β} {t : α → Option Bool} {p q : Draw α β γ}
    (hp : p.Uniform c) (hq : q.Uniform c) : (Draw.branch t p q).Uniform c := by
  show p.Uniform c ∧ q.Uniform c
  exact ⟨hp, hq⟩

theorem Draw.uniform_bind {c : β} {p : Draw α β γ} {k : γ → Draw α β δ} (hp : p.Uniform c)
    (hk : ∀ a, (k a).Uniform c)
    (hu : ∀ m x a b, massValue ((k a).eval (sections c m) x) = massValue ((k b).eval (sections c m) x)) :
    (Draw.bind p k).Uniform c := by
  show p.Uniform c ∧ (∀ a, (k a).Uniform c) ∧ _
  exact ⟨hp, hk, .inr hu⟩

theorem Draw.uniform_bind_fixed {c : β} {p : Draw α β γ} {k : γ → Draw α β δ} (hp : p.Uniform c)
    (hk : ∀ a, (k a).Uniform c) (hs : ∀ g g' x, p.eval g x = p.eval g' x) :
    (Draw.bind p k).Uniform c := by
  show p.Uniform c ∧ (∀ a, (k a).Uniform c) ∧ _
  exact ⟨hp, hk, .inl hs⟩

/-- A composition with a finite combination of point masses has the masses
that its kernel gives it. -/
theorem mass_bind_congr {d : D γ} (hd : Atoms d) {K K' : γ → Option (D δ)}
    (h : ∀ a, massValue (K a) = massValue (K' a)) :
    massValue (Distribution.bind d K) = massValue (Distribution.bind d K') := by
  induction hd with
  | dirac x => exact h x
  | add _ _ ia ib =>
    show massValue (addValue _ _) = massValue (addValue _ _)
    rw [mass_addValue, mass_addValue, ia, ib]
  | scale r _ ih =>
    show massValue (scaleValue _ _) = massValue (scaleValue _ _)
    rw [mass_scaleValue, mass_scaleValue, ih]

/-- Where its compositions read the recursion through masses, the mass of a
draw reads the results of the calls through their masses only. -/
theorem mass_local (c : β) {g g' : α → Option (D β)} (hg : ∀ y, AtomsValue (g y))
    (hg' : ∀ y, AtomsValue (g' y)) (hm : ∀ y, massValue (g y) = massValue (g' y)) (x : α) :
    ∀ {γ : Type} (p : Draw α β γ), p.Uniform c → massValue (p.eval g x) = massValue (p.eval g' x)
  | _, .dirac _, _ => rfl
  | _, .const _ _, _ => rfl
  | _, .call a, _ => by
    show massValue ((a x).bind g) = massValue ((a x).bind g')
    cases a x with
    | none => rfl
    | some y => exact hm y
  | _, .fail, _ => rfl
  | _, .add p q, hpq => by
    obtain ⟨hp, hq⟩ : p.Uniform c ∧ q.Uniform c := hpq
    show massValue (addValue _ _) = massValue (addValue _ _)
    rw [mass_addValue, mass_addValue, mass_local c hg hg' hm x p hp, mass_local c hg hg' hm x q hq]
  | _, .scale r p, hp => by
    have hp : p.Uniform c := hp
    show massValue (scaleValue _ _) = massValue (scaleValue _ _)
    rw [mass_scaleValue, mass_scaleValue, mass_local c hg hg' hm x p hp]
  | _, .branch b p q, hpq => by
    obtain ⟨hp, hq⟩ : p.Uniform c ∧ q.Uniform c := hpq
    show massValue ((b x).bind _) = massValue ((b x).bind _)
    cases b x with
    | none => rfl
    | some t =>
      cases t
      · exact mass_local c hg hg' hm x q hq
      · exact mass_local c hg hg' hm x p hp
  | _, .bind p k, hpk => by
    obtain ⟨hp, hk, hsrc⟩ : p.Uniform c ∧ (∀ a, (k a).Uniform c) ∧
      ((∀ g g' x, p.eval g x = p.eval g' x) ∨
        ∀ m x a b, massValue ((k a).eval (sections c m) x) = massValue ((k b).eval (sections c m) x)) := hpk
    show massValue (bindValue (p.eval g x) _) = massValue (bindValue (p.eval g' x) _)
    rcases hsrc with hfix | hu
    · -- A source that reads no calls: the kernels give the same masses.
      rw [← hfix g g' x]
      cases h1 : p.eval g x with
      | none => rfl
      | some u =>
        show massValue (Distribution.bind u _) = massValue (Distribution.bind u _)
        exact mass_bind_congr (atoms_eval g hg x p u h1) (fun a => mass_local c hg hg' hm x (k a) (hk a))
    have hpm := mass_local c hg hg' hm x p hp
    -- The masses of a kernel at the two functions and at the point masses with
    -- their masses agree, and they do not depend on the point.
    have hs : ∀ (h : α → Option (D β)), (∀ y, AtomsValue (h y)) → ∀ a,
        massValue ((k a).eval h x) =
          massValue ((k a).eval (sections c (fun y => massValue (h y))) x) := fun h hh a =>
      mass_local c hh (sections_atoms c _) (fun y => (sections_mass c (fun y => massValue (h y)) y).symm) x (k a) (hk a)
    have hK : ∀ (h : α → Option (D β)), (∀ y, AtomsValue (h y)) → ∀ a b,
        massValue ((k a).eval h x) = massValue ((k b).eval h x) := fun h hh a b => by
      rw [hs h hh a, hs h hh b]
      exact hu _ x a b
    cases h1 : p.eval g x with
    | none =>
      cases h2 : p.eval g' x with
      | none => rfl
      | some u =>
        obtain ⟨w, hw⟩ := atoms_mass (atoms_eval g' hg' x p u h2)
        rw [h1, h2, hw] at hpm
        exact Option.noConfusion hpm
    | some u =>
      have au := atoms_eval g hg x p u h1
      cases h2 : p.eval g' x with
      | none =>
        obtain ⟨w, hw⟩ := atoms_mass au
        rw [h1, h2, hw] at hpm
        exact Option.noConfusion hpm
      | some v =>
        have av := atoms_eval g' hg' x p v h2
        obtain ⟨a⟩ := atoms_point au
        show massValue (Distribution.bind u _) = massValue (Distribution.bind v _)
        rw [mass_bind_atoms au _ (hK g hg) a, mass_bind_atoms av _ (hK g' hg') a]
        rw [h1, h2] at hpm
        rw [hpm, mass_local c hg hg' hm x (k a) (hk a)]

/-- The approximations of a draw are finite combinations of point masses, and
each is defined wherever the one before it is. -/
theorem draw_iterates (p : Draw α β β) (F : (α → Option (D β)) → Option (α → Option (D β)))
    (hF : ∀ g, (∀ y, AtomsValue (g y)) → F g = some (fun x => p.eval g x)) :
    ∀ n, (∀ y, AtomsValue (iterate F n y)) ∧ Below (iterate F n) (iterate F (n+1)) := by
  -- An approximation whose values are finite combinations of point masses
  -- unfolds to the next one.
  have hstep : ∀ n, (∀ y, AtomsValue (iterate F n y)) → iterate F (n+1) = fun x => p.eval (iterate F n) x := by
    intro n hn; funext x
    show (F (iterate F n)).bind (fun k => k x) = _
    rw [hF _ hn]; rfl
  intro n
  induction n with
  | zero =>
    refine ⟨fun _ e he => Option.noConfusion he, fun _ e he => Option.noConfusion he⟩
  | succ n ih =>
    obtain ⟨ha, hb⟩ := ih
    have ha' : ∀ y, AtomsValue (iterate F (n+1) y) := by
      rw [hstep n ha]
      exact fun y => atoms_eval _ ha y p
    refine ⟨ha', ?_⟩
    intro y e he
    rw [hstep (n+1) ha']
    rw [hstep n ha] at he
    exact eval_keeps ha hb y p e he

/-- Each approximation of a draw unfolds to the next one. -/
theorem draw_step (p : Draw α β β) (F : (α → Option (D β)) → Option (α → Option (D β)))
    (hF : ∀ g, (∀ y, AtomsValue (g y)) → F g = some (fun x => p.eval g x)) (n : ℕ) :
    iterate F (n+1) = fun x => p.eval (iterate F n) x := by
  funext x
  show (F (iterate F n)).bind (fun k => k x) = _
  rw [hF _ (draw_iterates p F hF n).1]; rfl

theorem draw_keeps (p : Draw α β β) (F : (α → Option (D β)) → Option (α → Option (D β)))
    (hF : ∀ g, (∀ y, AtomsValue (g y)) → F g = some (fun x => p.eval g x)) (x : α) : Keeps (fun n => iterate F n x) := by
  intro n m v hnm hv
  induction m with
  | zero =>
    have h0 : n = 0 := Nat.le_zero.mp hnm
    subst h0; exact hv
  | succ m ih =>
    rcases Nat.of_le_succ hnm with h | h
    · exact (draw_iterates p F hF m).2 x v (ih h)
    · subst h; exact hv

/-- The masses of a recursion whose results are finite combinations of point
masses, as a draw whose compositions read the recursion through masses, are
the recursion on masses that the unfolding at the point masses at one value
with given masses is. -/
theorem fixed_draw_mass (p : Draw α β β) (F : (α → Option (D β)) → Option (α → Option (D β)))
    (hF : ∀ g, (∀ y, AtomsValue (g y)) → F g = some (fun x => p.eval g x)) (c : β) (hp : p.Uniform c)
    (E : (α → Option ℝ) → α → Option ℝ)
    (hE : (some fun m => some fun x => massValue ((F (fun y => scaleValue (m y) (diracValue (some c)))).bind (fun k => k x)) :
        Option ((α → Option ℝ) → Option (α → Option ℝ))) = some fun m => some fun x => E m x)
    (a : Option α) :
    massValue ((fixedValue (some F)).bind (fun H => a.bind H)) =
      (fixedValue (some fun m => some (E m))).bind (fun H => a.bind H) := by
  have hstep : ∀ n, iterate F (n+1) = fun x => p.eval (iterate F n) x := draw_step p F hF
  have hrow : ∀ m x, E m x = massValue (p.eval (sections c m) x) := by
    intro m x
    have h' : (some fun x => E m x : Option (α → Option ℝ)) =
        some fun x => massValue ((F (sections c m)).bind (fun k => k x)) := by
      have := congrFun (Option.some.inj hE) m
      exact this.symm
    have hx := congrFun (Option.some.inj h') x
    rw [hx, hF _ (sections_atoms c m)]
    rfl
  have hiter : ∀ n, iterate (fun m => some (E m)) n = fun x => massValue (iterate F n x) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      funext x
      show (some (E (iterate (fun m => some (E m)) n))).bind (fun k => k x) = massValue (iterate F (n+1) x)
      rw [ih, Option.some_bind, hrow, hstep n]
      have ha := (draw_iterates p F hF n).1
      exact (mass_local c (sections_atoms c _) ha (fun y => sections_mass c _ y) x p hp)
  have hfix : fixedValue (some fun m => some (E m)) =
      (fixedValue (some F)).map (fun H x => massValue (H x)) := by
    show some (fun x => settle (fun n => iterate (fun m => some (E m)) n x)) =
      some (fun x => massValue (settle (fun n => iterate F n x)))
    refine congrArg some (funext fun x => ?_)
    have h : (fun n => iterate (fun m => some (E m)) n x) = fun n => massValue (iterate F n x) :=
      funext fun n => congrFun (hiter n) x
    rw [h]
    exact settle_observe massValue rfl _ (draw_keeps p F hF x)
  rw [hfix]
  cases fixedValue (some F) with
  | none => rfl
  | some H => cases a <;> rfl

/-- A composition with a finite combination of point masses that a kernel
gives a value gets it from a stage of a growing sequence of kernels whose
values the kernel has. -/
theorem bind_stage {d : D γ} (hd : Atoms d) (K : γ → Option (D δ)) (Ks : ℕ → γ → Option (D δ))
    (hmono : ∀ n m a e, n ≤ m → Ks n a = some e → Ks m a = some e)
    (hK : ∀ a e, K a = some e → ∃ N, Ks N a = some e) :
    ∀ v, Distribution.bind d K = some v → ∃ N, Distribution.bind d (Ks N) = some v := by
  induction hd with
  | dirac x => exact hK x
  | add _ _ ia ib =>
    intro v hv
    simp only [Distribution.bind, addValue] at hv ⊢
    cases h1 : Distribution.bind _ K with
    | none => rw [h1] at hv; exact Option.noConfusion hv
    | some u =>
      cases h2 : Distribution.bind _ K with
      | none => rw [h1, h2] at hv; exact Option.noConfusion hv
      | some w =>
        rw [h1, h2] at hv
        obtain ⟨N1, hN1⟩ := ia u h1
        obtain ⟨N2, hN2⟩ := ib w h2
        refine ⟨max N1 N2, ?_⟩
        rw [bind_keeps ‹Atoms _› (fun a e => hmono N1 (max N1 N2) a e (le_max_left _ _)) u hN1,
          bind_keeps ‹Atoms _› (fun a e => hmono N2 (max N1 N2) a e (le_max_right _ _)) w hN2]
        exact hv
  | scale r _ ih =>
    intro v hv
    simp only [Distribution.bind, scaleValue] at hv ⊢
    cases h1 : Distribution.bind _ K with
    | none => rw [h1] at hv; exact Option.noConfusion hv
    | some u =>
      rw [h1] at hv
      obtain ⟨N, hN⟩ := ih u h1
      exact ⟨N, by rw [hN]; exact hv⟩

/-- A draw that the limit of a growing sequence of approximations gives a
value gets it from one of them: it reads finitely many of their values. -/
theorem eval_stage (gs : ℕ → α → Option (D β)) (H : α → Option (D β))
    (hatoms : ∀ n y, AtomsValue (gs n y)) (hmono : ∀ n m, n ≤ m → Below (gs n) (gs m))
    (hH : ∀ y e, H y = some e → ∃ N, gs N y = some e) (x : α) :
    ∀ {γ : Type} (p : Draw α β γ) (v : D γ), p.eval H x = some v → ∃ N, p.eval (gs N) x = some v
  | _, .dirac _, _, hv => ⟨0, hv⟩
  | _, .const _ _, _, hv => ⟨0, hv⟩
  | _, .call a, v, hv => by
    cases hx : a x with
    | none => simp [Draw.eval, hx] at hv
    | some y =>
      simp only [Draw.eval, hx, Option.some_bind] at hv ⊢
      exact hH y v hv
  | _, .fail, _, hv => Option.noConfusion hv
  | _, .add p q, v, hv => by
    simp only [Draw.eval, addValue] at hv ⊢
    cases h1 : p.eval H x with
    | none => rw [h1] at hv; exact Option.noConfusion hv
    | some u =>
      cases h2 : q.eval H x with
      | none => rw [h1, h2] at hv; exact Option.noConfusion hv
      | some w =>
        rw [h1, h2] at hv
        obtain ⟨N1, hN1⟩ := eval_stage gs H hatoms hmono hH x p u h1
        obtain ⟨N2, hN2⟩ := eval_stage gs H hatoms hmono hH x q w h2
        refine ⟨max N1 N2, ?_⟩
        rw [eval_keeps (hatoms N1) (hmono N1 _ (le_max_left _ _)) x p u hN1,
          eval_keeps (hatoms N2) (hmono N2 _ (le_max_right _ _)) x q w hN2]
        exact hv
  | _, .scale r p, v, hv => by
    simp only [Draw.eval, scaleValue] at hv ⊢
    cases h0 : r x with
    | none => rw [h0] at hv; exact Option.noConfusion hv
    | some s =>
      cases h1 : p.eval H x with
      | none => rw [h0, h1] at hv; exact Option.noConfusion hv
      | some u =>
        rw [h0, h1] at hv
        obtain ⟨N, hN⟩ := eval_stage gs H hatoms hmono hH x p u h1
        exact ⟨N, by rw [hN]; exact hv⟩
  | _, .branch c p q, v, hv => by
    cases hc : c x with
    | none => simp [Draw.eval, hc] at hv
    | some b =>
      cases b
      · simp only [Draw.eval, hc, Option.some_bind] at hv ⊢
        exact eval_stage gs H hatoms hmono hH x q v hv
      · simp only [Draw.eval, hc, Option.some_bind] at hv ⊢
        exact eval_stage gs H hatoms hmono hH x p v hv
  | _, .bind p k, v, hv => by
    simp only [Draw.eval, bindValue] at hv ⊢
    have hHatoms : ∀ y, AtomsValue (H y) := fun y e he => by
      obtain ⟨N, hN⟩ := hH y e he
      exact hatoms N y e hN
    cases h1 : p.eval H x with
    | none => rw [h1] at hv; exact Option.noConfusion hv
    | some u =>
      rw [h1] at hv
      have au := atoms_eval H hHatoms x p u h1
      obtain ⟨N1, hN1⟩ := eval_stage gs H hatoms hmono hH x p u h1
      obtain ⟨N2, hN2⟩ := bind_stage au (fun a => (k a).eval H x) (fun n a => (k a).eval (gs n) x)
        (fun n m a e hnm he => eval_keeps (hatoms n) (hmono n m hnm) x (k a) e he)
        (fun a e he => eval_stage gs H hatoms hmono hH x (k a) e he) v hv
      refine ⟨max N1 N2, ?_⟩
      rw [eval_keeps (hatoms N1) (hmono N1 _ (le_max_left _ _)) x p u hN1]
      exact bind_keeps au (fun a e he => eval_keeps (hatoms N2) (hmono N2 _ (le_max_right _ _)) x (k a) e he) v hN2

/-- A recursion whose results are finite combinations of point masses, as a
draw, is the unfolding of its value: its approximations keep their values and
read finitely many values of the ones before them. -/
theorem draw_unfold (p : Draw α β β) (F : (α → Option (D β)) → Option (α → Option (D β)))
    (hF : ∀ g, (∀ y, AtomsValue (g y)) → F g = some (fun x => p.eval g x)) :
    fixedValue (some F) = (fixedValue (some F)).bind F := by
  classical
  have hstep : ∀ n, iterate F (n+1) = fun x => p.eval (iterate F n) x := draw_step p F hF
  let H : α → Option (D β) := fun x => settle (fun n => iterate F n x)
  have hatoms : ∀ n y, AtomsValue (iterate F n y) := fun n => (draw_iterates p F hF n).1
  have hmono : ∀ n m, n ≤ m → Below (iterate F n) (iterate F m) := fun n m hnm y e he =>
    draw_keeps p F hF y n m e hnm he
  -- The limit has the values of the approximations, and only those.
  have hlim : ∀ y e n, iterate F n y = some e → H y = some e := fun y e n he =>
    settle_eq_some n (fun m hm => hmono n m hm y e he)
  have hH : ∀ y e, H y = some e → ∃ N, iterate F N y = some e := by
    intro y e he
    by_cases ex : ∃ v, ∃ N, ∀ n, N ≤ n → iterate F n y = some v
    · obtain ⟨v, N, hN⟩ := ex
      have hv : H y = some v := settle_eq_some N hN
      rw [hv] at he
      cases he
      exact ⟨N, hN N le_rfl⟩
    · have hn : H y = none := settle_eq_none ex
      rw [hn] at he
      exact Option.noConfusion he
  have hHatoms : ∀ y, AtomsValue (H y) := fun y e he => by
    obtain ⟨N, hN⟩ := hH y e he
    exact hatoms N y e hN
  show some H = (some H).bind F
  rw [Option.some_bind, hF _ hHatoms]
  refine congrArg some (funext fun x => ?_)
  cases hx : H x with
  | some v =>
    obtain ⟨N, hN⟩ := hH x v hx
    have h1 : iterate F (N+1) x = some v := hmono N (N+1) (Nat.le_succ N) x v hN
    rw [hstep N] at h1
    exact (eval_keeps (hatoms N) (fun y e he => hlim y e N he) x p v h1).symm
  | none =>
    cases hp : p.eval H x with
    | none => rfl
    | some v =>
      obtain ⟨N, hN⟩ := eval_stage (fun n => iterate F n) H hatoms hmono hH x p v hp
      have h1 : iterate F (N+1) x = some v := by rw [hstep N]; exact hN
      rw [hlim x v (N+1) h1] at hx
      exact Option.noConfusion hx

/-- A composition whose results are reals reads the real line through its
charts; on a finite combination of point masses it is the composition. -/
theorem realBind_atoms {γ : Type} {e : D γ} (he : Atoms e) (K : γ → Option (D ℝ)) :
    Distribution.GraphFibre.realBind e K = Distribution.bind e K := by
  induction he with
  | dirac x => rfl
  | add _ _ ia ib =>
    show addValue _ _ = addValue _ _
    rw [ia, ib]
  | scale r _ ih =>
    show scaleValue _ _ = scaleValue _ _
    rw [ih]

theorem realBindValue_atoms {γ : Type} {d : Option (D γ)} (hd : AtomsValue d) (k : Option (γ → Option (D ℝ))) :
    Distribution.GraphFibre.realBindValue d k = bindValue d k := by
  cases d with
  | none => rfl
  | some e =>
    cases k with
    | none => rfl
    | some K => exact realBind_atoms (hd e rfl) K

/-- Masses that agree agree on equal presentations. -/
theorem mass_congr {δ : Type} {A A' B B' : Option (D δ)} (ha : A = A') (hb : B = B')
    (h : massValue A = massValue B) : massValue A' = massValue B' := by
  subst ha hb; exact h

/-- A weighting of a finite combination of point masses is its composition
with the point masses scaled by the weight. -/
theorem weight_bind_atoms (f : γ → Option ℝ) {d : Option (D γ)} (hd : AtomsValue d) :
    weightValue (some f) d = bindValue d (some fun a => scaleValue (f a) (diracValue (some a))) := by
  cases d with
  | none => rfl
  | some e =>
    have he : Atoms e := hd e rfl
    clear hd
    show weight f e = Distribution.bind e _
    induction he with
    | dirac x =>
      show (f x).map _ = scaleValue (f x) (diracValue (some x))
      cases f x <;> rfl
    | add _ _ ia ib =>
      show addValue (weight f _) (weight f _) = addValue (Distribution.bind _ _) (Distribution.bind _ _)
      rw [ia, ib]
    | scale r _ ih =>
      show scaleValue (some r) (weight f _) = scaleValue (some r) (Distribution.bind _ _)
      rw [ih]

/-- Two unfoldings that agree with one draw wherever the recursion has finite
combinations of point masses have the same approximations, and so the same
value. -/
theorem fixed_draw_congr (p : Draw α β β) (F G : (α → Option (D β)) → Option (α → Option (D β)))
    (hF : ∀ g, (∀ y, AtomsValue (g y)) → F g = some (fun x => p.eval g x))
    (hG : ∀ g, (∀ y, AtomsValue (g y)) → G g = some (fun x => p.eval g x)) :
    fixedValue (some F) = fixedValue (some G) := by
  have h : ∀ n, iterate F n = iterate G n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [draw_step p F hF n, draw_step p G hG n, ih]
  show some (fun x => settle (fun n => iterate F n x)) = some (fun x => settle (fun n => iterate G n x))
  simp only [h]

end QSym.Recursion
