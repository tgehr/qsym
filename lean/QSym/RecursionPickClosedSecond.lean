import QSym.RecursionPickClosedMoment
import QSym.RecursionPickVariance

/-! Second moments of randomized recursions on the naturals whose rows draw
from distributions that read no call, of any support, before or beside their
calls below the argument (`PickC`).

As for the programs that draw naturals below their argument
(`fixed_pick_second`), the second moments of such a recursion are the solution
of the recursion on second moments whose rows are the second moments of its
unfolding at three point masses with the masses and moments of the recursion
and given second moments, where that solution is defined everywhere. Its
values need not be finitely many weighted points: a quadratic test against any
presentation is the same combination of its second moment, its moment and its
mass wherever those are defined. -/

namespace QSym.Recursion
open Distribution
open SummationStrict (value_either)

variable {β γ δ : Type}

/-- A quadratic test against any value: the same combination of its second
moment, its moment and its mass, where those are defined. -/
theorem quadratic_either (d : Option (D γ)) (v : γ → Option ℝ) (s2 s1 o : ℝ) :
    d.bind (fun e => integrate e (fun a =>
        Value.add (Value.mul (some s2) (square v a)) (Value.add (Value.mul (some s1) (v a)) (some o)))) =
      Value.add (Value.mul (some s2) (momentValue (square v) d))
        (Value.add (Value.mul (some s1) (momentValue v d)) (Value.mul (some o) (massValue d))) ∨
    Value.add (Value.mul (some s2) (momentValue (square v) d))
        (Value.add (Value.mul (some s1) (momentValue v d)) (Value.mul (some o) (massValue d))) = none := by
  rw [moment_eq, moment_eq]
  cases d with
  | none => exact .inl rfl
  | some e =>
    show integrate e _ = Value.add (Value.mul (some s2) (integrate e (square v)))
        (Value.add (Value.mul (some s1) (integrate e v)) (Value.mul (some o) (integrate e (fun _ => some 1)))) ∨
      Value.add (Value.mul (some s2) (integrate e (square v)))
        (Value.add (Value.mul (some s1) (integrate e v)) (Value.mul (some o) (integrate e (fun _ => some 1)))) = none
    by_cases h2 : Value.Defined (integrate e (square v))
    · by_cases hv : Value.Defined (integrate e v)
      · by_cases h1 : Value.Defined (integrate e (fun _ => some 1))
        · left
          have hs2 : integrate e (fun a => Value.mul (some s2) (square v a)) =
              Value.mul (some s2) (integrate e (square v)) := integrate_scale_defined (square v) s2 e h2
          have hs1 : integrate e (fun a => Value.mul (some s1) (v a)) = Value.mul (some s1) (integrate e v) :=
            integrate_scale_defined v s1 e hv
          have ho : integrate e (fun _ => Value.mul (some o) (some 1)) =
              Value.mul (some o) (integrate e (fun _ => some 1)) := integrate_scale_defined (fun _ => some 1) o e h1
          have d2 : Value.Defined (integrate e (fun a => Value.mul (some s2) (square v a))) := by
            rw [hs2]
            obtain ⟨x, hx⟩ := h2
            exact ⟨s2 * x, by rw [hx]; rfl⟩
          have d1 : Value.Defined (integrate e (fun a => Value.mul (some s1) (v a))) := by
            rw [hs1]
            obtain ⟨x, hx⟩ := hv
            exact ⟨s1 * x, by rw [hx]; rfl⟩
          have d0 : Value.Defined (integrate e (fun _ => Value.mul (some o) (some 1))) := by
            rw [ho]
            obtain ⟨x, hx⟩ := h1
            exact ⟨o * x, by rw [hx]; rfl⟩
          have inner : integrate e (fun a => Value.add (Value.mul (some s1) (v a)) (Value.mul (some o) (some 1))) =
              Value.add (integrate e (fun a => Value.mul (some s1) (v a)))
                (integrate e (fun _ => Value.mul (some o) (some 1))) := integrate_add_defined _ _ e d1 d0
          have dinner : Value.Defined
              (integrate e (fun a => Value.add (Value.mul (some s1) (v a)) (Value.mul (some o) (some 1)))) := by
            rw [inner, hs1, ho]
            obtain ⟨x, hx⟩ := hv
            obtain ⟨y, hy⟩ := h1
            exact ⟨s1 * x + o * y, by rw [hx, hy]; rfl⟩
          have outer : integrate e (fun a => Value.add (Value.mul (some s2) (square v a))
                (Value.add (Value.mul (some s1) (v a)) (Value.mul (some o) (some 1)))) =
              Value.add (integrate e (fun a => Value.mul (some s2) (square v a)))
                (integrate e (fun a => Value.add (Value.mul (some s1) (v a)) (Value.mul (some o) (some 1)))) :=
            integrate_add_defined _ _ e d2 dinner
          have e1 : (fun a => Value.add (Value.mul (some s2) (square v a)) (Value.add (Value.mul (some s1) (v a)) (some o))) =
              fun a => Value.add (Value.mul (some s2) (square v a))
                (Value.add (Value.mul (some s1) (v a)) (Value.mul (some o) (some 1))) :=
            funext fun a => by simp [Value.mul]
          rw [e1, outer, inner, hs2, hs1, ho]
        · right
          rw [undefined_none h1]
          cases integrate e (square v) <;> cases integrate e v <;> rfl
      · right
        rw [undefined_none hv]
        cases integrate e (square v) <;> rfl
    · right
      rw [undefined_none h2]
      rfl

/-- The mass, the moment and the second moment of any value are the parts of
their triple, where that is defined. -/
theorem observe3_either_parts (w : β → Option ℝ) (d : Option (D β)) :
    (massValue d = Tensor.getValue (observe3 w d) (some 0) ∨ Tensor.getValue (observe3 w d) (some 0) = none) ∧
    (momentValue w d = Tensor.getValue (observe3 w d) (some 1) ∨ Tensor.getValue (observe3 w d) (some 1) = none) ∧
    (momentValue (square w) d = Tensor.getValue (observe3 w d) (some 2) ∨
      Tensor.getValue (observe3 w d) (some 2) = none) := by
  unfold observe3
  cases massValue d with
  | none => exact ⟨.inr rfl, .inr rfl, .inr rfl⟩
  | some m =>
    cases momentValue w d with
    | none => exact ⟨.inr rfl, .inr rfl, .inr rfl⟩
    | some r =>
      cases momentValue (square w) d with
      | none => exact ⟨.inr rfl, .inr rfl, .inr rfl⟩
      | some q => exact ⟨.inl rfl, .inl rfl, .inl rfl⟩

/-- The compositions of a program with closed draws read the recursion through
masses, moments and second moments for the weight `u` of its results: their
sources read no calls, or read the recursion so themselves for a defined
weight `v` of their points, have finitely many weighted points and a point at
three point masses with any masses, moments and second moments, and their
kernels have one mass at all points there, moments affine in the weight of
the point and second moments quadratic in it. Its calls are read with the
weight `w` of the recursion. -/
def PickC.Quadratic (w : β → Option ℝ) (p0 p1 p2 : β) (h : Option ℝ) :
    {γ : Type} → (γ → Option ℝ) → PickC β γ → Prop
  | _, _, .dirac _ => True
  | _, u, .call _ => u = w
  | _, _, .fail => True
  | _, _, .zero => True
  | _, u, .add p q => p.Quadratic w p0 p1 p2 h u ∧ q.Quadratic w p0 p1 p2 h u
  | _, u, .scale _ p => p.Quadratic w p0 p1 p2 h u
  | _, u, .branch _ p q => p.Quadratic w p0 p1 p2 h u ∧ q.Quadratic w p0 p1 p2 h u
  | _, u, .bind (γ := σ) p k => (∀ a, (k a).Quadratic w p0 p1 p2 h u) ∧
      ((∀ g g' x, p.eval g x = p.eval g' x) ∨
        ∃ v : σ → Option ℝ, (∀ a, ∃ r, v a = some r) ∧ p.Quadratic w p0 p1 p2 h v ∧
          (∀ P x, FinitaryValue (p.eval (triples p0 p1 p2 h P) x)) ∧
          (∀ P x e, p.eval (triples p0 p1 p2 h P) x = some e → Pointed e) ∧
          (∀ P x a b, massValue ((k a).eval (triples p0 p1 p2 h P) x) = massValue ((k b).eval (triples p0 p1 p2 h P) x)) ∧
          (∀ P x, ∃ s o, ∀ a, momentValue u ((k a).eval (triples p0 p1 p2 h P) x) = Value.add (Value.mul s (v a)) o) ∧
          (∀ P x, ∃ s2 s1 o, ∀ a, momentValue (square u) ((k a).eval (triples p0 p1 p2 h P) x) =
            Value.add (Value.mul s2 (square v a)) (Value.add (Value.mul s1 (v a)) o)))
  | _, u, .rbind (γ := σ) p k => (∀ y, ∃ r, u y = some r) ∧ (∀ a, (k a).Quadratic w p0 p1 p2 h u) ∧
      ((∀ g g' x, p.eval g x = p.eval g' x) ∨
        ∃ v : σ → Option ℝ, (∀ a, ∃ r, v a = some r) ∧ p.Quadratic w p0 p1 p2 h v ∧
          (∀ P x, FinitaryValue (p.eval (triples p0 p1 p2 h P) x)) ∧
          (∀ P x e, p.eval (triples p0 p1 p2 h P) x = some e → Pointed e) ∧
          (∀ P x a b, massValue ((k a).eval (triples p0 p1 p2 h P) x) = massValue ((k b).eval (triples p0 p1 p2 h P) x)) ∧
          (∀ P x, ∃ s o, ∀ a, momentValue u ((k a).eval (triples p0 p1 p2 h P) x) = Value.add (Value.mul s (v a)) o) ∧
          (∀ P x, ∃ s2 s1 o, ∀ a, momentValue (square u) ((k a).eval (triples p0 p1 p2 h P) x) =
            Value.add (Value.mul s2 (square v a)) (Value.add (Value.mul s1 (v a)) o)))
  | _, u, .draw _ _ k => ∀ i, (k i).Quadratic w p0 p1 p2 h u
  | _, u, .rdraw _ _ k => ∀ i, (k i).Quadratic w p0 p1 p2 h u
  | _, u, .sum _ k => ∀ i, (k i).Quadratic w p0 p1 p2 h u
  | _, _, .closed _ => True

/-- The step of `PickC.observe3_either` at a composition, from those at its
parts: the source at its weight, the kernels at all points. -/
theorem PickC.observe3_bind_step (w : β → Option ℝ) (p0 p1 p2 : β)
    (hp0 : w p0 = some 0) (hp1 : w p1 = some 1) (hp2 : w p2 = some 2) (h : Option ℝ) (hh : h = some (1 / 2))
    (g : ℕ → Option (D β)) (x : ℕ)
    {σ γ : Type} (u : γ → Option ℝ) (p : PickC β σ) (k : σ → PickC β γ)
    (hK : ∀ a, (massValue ((k a).eval g x) = massValue ((k a).eval (triples p0 p1 p2 h (fun y => observe3 w (g y))) x) ∨
        massValue ((k a).eval (triples p0 p1 p2 h (fun y => observe3 w (g y))) x) = none) ∧
      (momentValue u ((k a).eval g x) = momentValue u ((k a).eval (triples p0 p1 p2 h (fun y => observe3 w (g y))) x) ∨
        momentValue u ((k a).eval (triples p0 p1 p2 h (fun y => observe3 w (g y))) x) = none) ∧
      (momentValue (square u) ((k a).eval g x) = momentValue (square u) ((k a).eval (triples p0 p1 p2 h (fun y => observe3 w (g y))) x) ∨
        momentValue (square u) ((k a).eval (triples p0 p1 p2 h (fun y => observe3 w (g y))) x) = none))
    (hP : ∀ v : σ → Option ℝ, p.Quadratic w p0 p1 p2 h v →
      (massValue (p.eval g x) = massValue (p.eval (triples p0 p1 p2 h (fun y => observe3 w (g y))) x) ∨
        massValue (p.eval (triples p0 p1 p2 h (fun y => observe3 w (g y))) x) = none) ∧
      (momentValue v (p.eval g x) = momentValue v (p.eval (triples p0 p1 p2 h (fun y => observe3 w (g y))) x) ∨
        momentValue v (p.eval (triples p0 p1 p2 h (fun y => observe3 w (g y))) x) = none) ∧
      (momentValue (square v) (p.eval g x) = momentValue (square v) (p.eval (triples p0 p1 p2 h (fun y => observe3 w (g y))) x) ∨
        momentValue (square v) (p.eval (triples p0 p1 p2 h (fun y => observe3 w (g y))) x) = none))
    (hsrc : ((∀ g g' x, p.eval g x = p.eval g' x) ∨
      ∃ v : σ → Option ℝ, (∀ a, ∃ r, v a = some r) ∧ p.Quadratic w p0 p1 p2 h v ∧
        (∀ P x, FinitaryValue (p.eval (triples p0 p1 p2 h P) x)) ∧
        (∀ P x e, p.eval (triples p0 p1 p2 h P) x = some e → Pointed e) ∧
        (∀ P x a b, massValue ((k a).eval (triples p0 p1 p2 h P) x) = massValue ((k b).eval (triples p0 p1 p2 h P) x)) ∧
        (∀ P x, ∃ s o, ∀ a, momentValue u ((k a).eval (triples p0 p1 p2 h P) x) = Value.add (Value.mul s (v a)) o) ∧
        (∀ P x, ∃ s2 s1 o, ∀ a, momentValue (square u) ((k a).eval (triples p0 p1 p2 h P) x) =
          Value.add (Value.mul s2 (square v a)) (Value.add (Value.mul s1 (v a)) o)))) :
    (massValue (bindValue (p.eval g x) (some fun a => (k a).eval g x)) = massValue (bindValue (p.eval (triples p0 p1 p2 h (fun y => observe3 w (g y))) x) (some fun a => (k a).eval (triples p0 p1 p2 h (fun y => observe3 w (g y))) x)) ∨ massValue (bindValue (p.eval (triples p0 p1 p2 h (fun y => observe3 w (g y))) x) (some fun a => (k a).eval (triples p0 p1 p2 h (fun y => observe3 w (g y))) x)) = none) ∧
    (momentValue u (bindValue (p.eval g x) (some fun a => (k a).eval g x)) = momentValue u (bindValue (p.eval (triples p0 p1 p2 h (fun y => observe3 w (g y))) x) (some fun a => (k a).eval (triples p0 p1 p2 h (fun y => observe3 w (g y))) x)) ∨ momentValue u (bindValue (p.eval (triples p0 p1 p2 h (fun y => observe3 w (g y))) x) (some fun a => (k a).eval (triples p0 p1 p2 h (fun y => observe3 w (g y))) x)) = none) ∧
    (momentValue (square u) (bindValue (p.eval g x) (some fun a => (k a).eval g x)) = momentValue (square u) (bindValue (p.eval (triples p0 p1 p2 h (fun y => observe3 w (g y))) x) (some fun a => (k a).eval (triples p0 p1 p2 h (fun y => observe3 w (g y))) x)) ∨ momentValue (square u) (bindValue (p.eval (triples p0 p1 p2 h (fun y => observe3 w (g y))) x) (some fun a => (k a).eval (triples p0 p1 p2 h (fun y => observe3 w (g y))) x)) = none) := by
  rw [mass_bindValue, mass_bindValue, moment_bindValue u, moment_bindValue u, moment_bindValue (square u),
    moment_bindValue (square u)]
  rcases hsrc with hfix | ⟨v, hv, hpQ, hfinP, hpt, hconst, haff, hquad⟩
  · rw [← hfix g (triples p0 p1 p2 h (fun y => observe3 w (g y))) x]
    exact ⟨bind_either _ _ _ (fun a => (hK a).1), bind_either _ _ _ (fun a => (hK a).2.1),
      bind_either _ _ _ (fun a => (hK a).2.2)⟩
  · obtain ⟨hpm, hpe, hps⟩ := hP v hpQ
    have hfin' := hfinP (fun y => observe3 w (g y)) x
    -- Where the kernels at the three point masses have a missing observation
    -- everywhere, the source there integrates it to a missing value.
    have hmissing : ∀ (obs : σ → Option ℝ), (obs = fun _ => none) →
        (p.eval (triples p0 p1 p2 h (fun y => observe3 w (g y))) x).bind (fun e => integrate e obs) = none := by
      intro obs hobs
      cases hd' : p.eval (triples p0 p1 p2 h (fun y => observe3 w (g y))) x with
      | none => rfl
      | some e' =>
        show integrate e' obs = none
        rw [hobs]
        exact hpt _ x e' hd'
    refine ⟨?_, ?_, ?_⟩
    · -- The masses: the kernels have one mass at the three point masses.
      rcases isEmpty_or_nonempty σ with hγ | hne
      · have hone : ∀ (F : σ → Option ℝ), F = fun _ => some 1 := fun F => funext fun a => (hγ.false a).elim
        rw [hone (fun a => massValue ((k a).eval g x)), hone (fun a => massValue ((k a).eval _ x))]
        exact hpm
      · obtain ⟨a₀⟩ := hne
        have hC : ∀ a, massValue ((k a).eval (triples p0 p1 p2 h (fun y => observe3 w (g y))) x) =
            massValue ((k a₀).eval (triples p0 p1 p2 h (fun y => observe3 w (g y))) x) :=
          fun a => hconst (fun y => observe3 w (g y)) x a a₀
        cases hc : massValue ((k a₀).eval (triples p0 p1 p2 h (fun y => observe3 w (g y))) x) with
        | none =>
          right
          exact hmissing _ (funext fun a => (hC a).trans hc)
        | some c' =>
          have h1 : (fun a => massValue ((k a).eval (triples p0 p1 p2 h (fun y => observe3 w (g y))) x)) =
              fun _ => some c' := funext fun a => (hC a).trans hc
          have h2 : (fun a => massValue ((k a).eval g x)) = fun _ => some c' := funext fun a => by
            rcases (hK a).1 with e | e
            · rw [e, hC a, hc]
            · rw [hC a, hc] at e
              exact Option.noConfusion e
          rw [h1, h2, finitaryValue_const hfin' c']
          exact either_trans (const_either _ c') (either_mul (some c') hpm)
    · -- The moments: the kernels have moments affine in the weight of the point.
      obtain ⟨s, o, hso⟩ := haff (fun y => observe3 w (g y)) x
      cases s with
      | none => right; exact hmissing _ (funext fun a => by rw [hso a]; rfl)
      | some s =>
        cases o with
        | none => right; exact hmissing _ (funext fun a => by rw [hso a]; exact add_none_right _)
        | some o =>
          have h1 : (fun a => momentValue u ((k a).eval (triples p0 p1 p2 h (fun y => observe3 w (g y))) x)) =
              fun a => Value.add (Value.mul (some s) (v a)) (some o) := funext hso
          have h2 : (fun a => momentValue u ((k a).eval g x)) = fun a => Value.add (Value.mul (some s) (v a)) (some o) :=
            funext fun a => by
              rcases (hK a).2.1 with e | e
              · rw [e, hso a]
              · rw [hso a] at e
                obtain ⟨r, hr⟩ := hv a
                rw [hr] at e
                exact Option.noConfusion e
          rw [h1, h2, finitaryValue_affine hfin' v hv s o]
          exact either_trans (affine_either _ v s o) (either_add (either_mul (some s) hpe) (either_mul (some o) hpm))
    · -- The second moments: the kernels have second moments quadratic in it.
      obtain ⟨s2, s1, o, hq⟩ := hquad (fun y => observe3 w (g y)) x
      cases s2 with
      | none => right; exact hmissing _ (funext fun a => by rw [hq a]; rfl)
      | some s2 =>
        cases s1 with
        | none => right; exact hmissing _ (funext fun a => by rw [hq a]; exact add_none_right _)
        | some s1 =>
          cases o with
          | none =>
            right
            exact hmissing _ (funext fun a => by rw [hq a, add_none_right]; exact add_none_right _)
          | some o =>
            have h1 : (fun a => momentValue (square u) ((k a).eval (triples p0 p1 p2 h (fun y => observe3 w (g y))) x)) =
                fun a => Value.add (Value.mul (some s2) (square v a)) (Value.add (Value.mul (some s1) (v a)) (some o)) :=
              funext hq
            have h2 : (fun a => momentValue (square u) ((k a).eval g x)) =
                fun a => Value.add (Value.mul (some s2) (square v a)) (Value.add (Value.mul (some s1) (v a)) (some o)) :=
              funext fun a => by
                rcases (hK a).2.2 with e | e
                · rw [e, hq a]
                · rw [hq a] at e
                  obtain ⟨r, hr⟩ := hv a
                  simp [square, hr, Value.add, Value.mul] at e
            rw [h1, h2, finitaryValue_quadratic hfin' v hv s2 s1 o]
            exact either_trans (quadratic_either _ v s2 s1 o)
              (either_add (either_mul (some s2) hps) (either_add (either_mul (some s1) hpe) (either_mul (some o) hpm)))

/-- The mass, the moment and the second moment of a program with closed draws
at any recursion are those at three point masses with the masses, moments and
second moments of the recursion, where those are defined. -/
theorem PickC.observe3_either (w : β → Option ℝ) (p0 p1 p2 : β)
    (hp0 : w p0 = some 0) (hp1 : w p1 = some 1) (hp2 : w p2 = some 2) (h : Option ℝ) (hh : h = some (1 / 2))
    (g : ℕ → Option (D β)) (x : ℕ) :
    ∀ {γ : Type} (u : γ → Option ℝ) (p : PickC β γ), p.Quadratic w p0 p1 p2 h u →
      (massValue (p.eval g x) = massValue (p.eval (triples p0 p1 p2 h (fun y => observe3 w (g y))) x) ∨
        massValue (p.eval (triples p0 p1 p2 h (fun y => observe3 w (g y))) x) = none) ∧
      (momentValue u (p.eval g x) = momentValue u (p.eval (triples p0 p1 p2 h (fun y => observe3 w (g y))) x) ∨
        momentValue u (p.eval (triples p0 p1 p2 h (fun y => observe3 w (g y))) x) = none) ∧
      (momentValue (square u) (p.eval g x) =
          momentValue (square u) (p.eval (triples p0 p1 p2 h (fun y => observe3 w (g y))) x) ∨
        momentValue (square u) (p.eval (triples p0 p1 p2 h (fun y => observe3 w (g y))) x) = none)
  | _, _, .dirac _, _ => ⟨.inl rfl, .inl rfl, .inl rfl⟩
  | _, u, .call a, hu => by
    have hu : u = w := hu
    subst hu
    show (massValue ((a x).bind g) = massValue ((a x).bind (triples p0 p1 p2 h (fun y => observe3 u (g y)))) ∨
        massValue ((a x).bind (triples p0 p1 p2 h (fun y => observe3 u (g y)))) = none) ∧
      (momentValue u ((a x).bind g) = momentValue u ((a x).bind (triples p0 p1 p2 h (fun y => observe3 u (g y)))) ∨
        momentValue u ((a x).bind (triples p0 p1 p2 h (fun y => observe3 u (g y)))) = none) ∧
      (momentValue (square u) ((a x).bind g) =
          momentValue (square u) ((a x).bind (triples p0 p1 p2 h (fun y => observe3 u (g y)))) ∨
        momentValue (square u) ((a x).bind (triples p0 p1 p2 h (fun y => observe3 u (g y)))) = none)
    cases ha : a x with
    | none => exact ⟨.inl rfl, .inl rfl, .inl rfl⟩
    | some y =>
      obtain ⟨hm, he, hs⟩ := observe3_either_parts u (g y)
      refine ⟨?_, ?_, ?_⟩
      · show massValue (g y) = massValue (triples p0 p1 p2 h (fun y => observe3 u (g y)) y) ∨
          massValue (triples p0 p1 p2 h (fun y => observe3 u (g y)) y) = none
        rw [triples_mass p0 p1 p2 h hh]
        exact hm
      · show momentValue u (g y) = momentValue u (triples p0 p1 p2 h (fun y => observe3 u (g y)) y) ∨
          momentValue u (triples p0 p1 p2 h (fun y => observe3 u (g y)) y) = none
        rw [triples_moment u p0 p1 p2 hp0 hp1 hp2 h hh]
        exact he
      · show momentValue (square u) (g y) = momentValue (square u) (triples p0 p1 p2 h (fun y => observe3 u (g y)) y) ∨
          momentValue (square u) (triples p0 p1 p2 h (fun y => observe3 u (g y)) y) = none
        rw [triples_square u p0 p1 p2 hp0 hp1 hp2 h hh]
        exact hs
  | _, _, .fail, _ => ⟨.inl rfl, .inl rfl, .inl rfl⟩
  | _, _, .zero, _ => ⟨.inl rfl, .inl rfl, .inl rfl⟩
  | _, u, .add p q, hu => by
    obtain ⟨hpm, hpe, hps⟩ := PickC.observe3_either w p0 p1 p2 hp0 hp1 hp2 h hh g x u p hu.1
    obtain ⟨hqm, hqe, hqs⟩ := PickC.observe3_either w p0 p1 p2 hp0 hp1 hp2 h hh g x u q hu.2
    show (massValue (addValue _ _) = massValue (addValue _ _) ∨ massValue (addValue _ _) = none) ∧
      (momentValue u (addValue _ _) = momentValue u (addValue _ _) ∨ momentValue u (addValue _ _) = none) ∧
      (momentValue (square u) (addValue _ _) = momentValue (square u) (addValue _ _) ∨
        momentValue (square u) (addValue _ _) = none)
    rw [mass_addValue, mass_addValue, moment_add, moment_add, moment_add, moment_add]
    exact ⟨either_add hpm hqm, either_add hpe hqe, either_add hps hqs⟩
  | _, u, .scale r p, hu => by
    obtain ⟨hpm, hpe, hps⟩ := PickC.observe3_either w p0 p1 p2 hp0 hp1 hp2 h hh g x u p hu
    show (massValue (scaleValue _ _) = massValue (scaleValue _ _) ∨ massValue (scaleValue _ _) = none) ∧
      (momentValue u (scaleValue _ _) = momentValue u (scaleValue _ _) ∨ momentValue u (scaleValue _ _) = none) ∧
      (momentValue (square u) (scaleValue _ _) = momentValue (square u) (scaleValue _ _) ∨
        momentValue (square u) (scaleValue _ _) = none)
    rw [mass_scaleValue, mass_scaleValue, moment_scale, moment_scale, moment_scale, moment_scale]
    exact ⟨either_mul (r x) hpm, either_mul (r x) hpe, either_mul (r x) hps⟩
  | _, u, .branch b p q, hu => by
    have e : ∀ (k : ℕ → Option (D β)), (PickC.branch b p q).eval k x =
        (b x).bind (fun t => if t then p.eval k x else q.eval k x) := fun _ => rfl
    rw [e, e]
    cases ht : b x with
    | none => exact ⟨.inl rfl, .inl rfl, .inl rfl⟩
    | some t =>
      cases t with
      | false => exact PickC.observe3_either w p0 p1 p2 hp0 hp1 hp2 h hh g x u q hu.2
      | true => exact PickC.observe3_either w p0 p1 p2 hp0 hp1 hp2 h hh g x u p hu.1
  | _, u, .bind (γ := σ) p k, hu => by
    obtain ⟨hku, hsrc⟩ := hu
    exact PickC.observe3_bind_step w p0 p1 p2 hp0 hp1 hp2 h hh g x u p k
      (fun a => PickC.observe3_either w p0 p1 p2 hp0 hp1 hp2 h hh g x u (k a) (hku a))
      (fun v hv => PickC.observe3_either w p0 p1 p2 hp0 hp1 hp2 h hh g x v p hv) hsrc
  | _, u, .rbind (γ := σ) p k, hu => by
    obtain ⟨htot, hku, hsrc⟩ := hu
    have hb := PickC.observe3_bind_step w p0 p1 p2 hp0 hp1 hp2 h hh g x u p k
      (fun a => PickC.observe3_either w p0 p1 p2 hp0 hp1 hp2 h hh g x u (k a) (hku a))
      (fun v hv => PickC.observe3_either w p0 p1 p2 hp0 hp1 hp2 h hh g x v p hv) hsrc
    have hsq : ∀ y, ∃ r, square u y = some r := fun y => by
      obtain ⟨r, hr⟩ := htot y
      exact ⟨r * r, by simp [square, hr, Value.mul]⟩
    show (massValue (GraphFibre.realBindValue _ _) = massValue (GraphFibre.realBindValue _ _) ∨
        massValue (GraphFibre.realBindValue _ _) = none) ∧
      (momentValue u (GraphFibre.realBindValue _ _) = momentValue u (GraphFibre.realBindValue _ _) ∨
        momentValue u (GraphFibre.realBindValue _ _) = none) ∧
      (momentValue (square u) (GraphFibre.realBindValue _ _) = momentValue (square u) (GraphFibre.realBindValue _ _) ∨
        momentValue (square u) (GraphFibre.realBindValue _ _) = none)
    rw [PickC.realBind_mass, PickC.realBind_mass, PickC.realBind_moment htot, PickC.realBind_moment htot,
      PickC.realBind_moment hsq, PickC.realBind_moment hsq]
    exact hb
  | τ, u, .draw t r k, hu => by
    have e : ∀ (k' : ℕ → Option (D β)), (PickC.draw t r k).eval k' x =
        bindValue (drawSource t r x) (some fun a => (k a).eval k' x) := fun _ => rfl
    rw [e, e, draw_terms, draw_terms, mass_sumNatValue, mass_sumNatValue, moment_sumNatValue, moment_sumNatValue,
      moment_sumNatValue, moment_sumNatValue]
    have hn := fun n => PickC.observe3_either w p0 p1 p2 hp0 hp1 hp2 h hh g x u (k n) (hu n)
    refine ⟨value_either _ _ (fun n => ?_), value_either _ _ (fun n => ?_), value_either _ _ (fun n => ?_)⟩
    · cases ht : t n x with
      | none => exact .inl rfl
      | some b =>
        cases b with
        | false => exact .inl rfl
        | true =>
          show massValue (scaleValue _ _) = massValue (scaleValue _ _) ∨ massValue (scaleValue _ _) = none
          rw [mass_scaleValue, mass_scaleValue]
          exact either_mul (r n x) (hn n).1
    · cases ht : t n x with
      | none => exact .inl rfl
      | some b =>
        cases b with
        | false => exact .inl rfl
        | true =>
          show momentValue u (scaleValue _ _) = momentValue u (scaleValue _ _) ∨ momentValue u (scaleValue _ _) = none
          rw [moment_scale, moment_scale]
          exact either_mul (r n x) (hn n).2.1
    · cases ht : t n x with
      | none => exact .inl rfl
      | some b =>
        cases b with
        | false => exact .inl rfl
        | true =>
          show momentValue (square u) (scaleValue _ _) = momentValue (square u) (scaleValue _ _) ∨
            momentValue (square u) (scaleValue _ _) = none
          rw [moment_scale, moment_scale]
          exact either_mul (r n x) (hn n).2.2
  | _, u, .rdraw t r k, hu => by
    have e : ∀ (k' : ℕ → Option (D β)), (PickC.rdraw t r k).eval k' x =
        GraphFibre.realBindValue (drawSource t r x) (some fun a => (k a).eval k' x) := fun _ => rfl
    rw [e, e, PickC.realDraw_terms, PickC.realDraw_terms, mass_sumNatValue, mass_sumNatValue, moment_sumNatValue, moment_sumNatValue,
      moment_sumNatValue, moment_sumNatValue]
    have hn := fun n => PickC.observe3_either w p0 p1 p2 hp0 hp1 hp2 h hh g x u (k n) (hu n)
    refine ⟨value_either _ _ (fun n => ?_), value_either _ _ (fun n => ?_), value_either _ _ (fun n => ?_)⟩
    · cases ht : t n x with
      | none => exact .inl rfl
      | some b =>
        cases b with
        | false => exact .inl rfl
        | true =>
          show massValue (scaleValue _ _) = massValue (scaleValue _ _) ∨ massValue (scaleValue _ _) = none
          rw [mass_scaleValue, mass_scaleValue]
          exact either_mul (r n x) (hn n).1
    · cases ht : t n x with
      | none => exact .inl rfl
      | some b =>
        cases b with
        | false => exact .inl rfl
        | true =>
          show momentValue u (scaleValue _ _) = momentValue u (scaleValue _ _) ∨ momentValue u (scaleValue _ _) = none
          rw [moment_scale, moment_scale]
          exact either_mul (r n x) (hn n).2.1
    · cases ht : t n x with
      | none => exact .inl rfl
      | some b =>
        cases b with
        | false => exact .inl rfl
        | true =>
          show momentValue (square u) (scaleValue _ _) = momentValue (square u) (scaleValue _ _) ∨
            momentValue (square u) (scaleValue _ _) = none
          rw [moment_scale, moment_scale]
          exact either_mul (r n x) (hn n).2.2
  | τ, u, .sum t k, hu => by
    have e : ∀ (k' : ℕ → Option (D β)), (PickC.sum t k).eval k' x =
        sumNatValue (some fun i => (t i x).bind (fun b => if b then (k i).eval k' x else zeroValue)) := fun _ => rfl
    rw [e, e, mass_sumNatValue, mass_sumNatValue, moment_sumNatValue, moment_sumNatValue, moment_sumNatValue,
      moment_sumNatValue]
    have hn := fun n => PickC.observe3_either w p0 p1 p2 hp0 hp1 hp2 h hh g x u (k n) (hu n)
    refine ⟨value_either _ _ (fun n => ?_), value_either _ _ (fun n => ?_), value_either _ _ (fun n => ?_)⟩
    · cases ht : t n x with
      | none => exact .inl rfl
      | some b =>
        cases b with
        | false => exact .inl rfl
        | true => exact (hn n).1
    · cases ht : t n x with
      | none => exact .inl rfl
      | some b =>
        cases b with
        | false => exact .inl rfl
        | true => exact (hn n).2.1
    · cases ht : t n x with
      | none => exact .inl rfl
      | some b =>
        cases b with
        | false => exact .inl rfl
        | true => exact (hn n).2.2
  | _, _, .closed _, _ => ⟨.inl rfl, .inl rfl, .inl rfl⟩

/-- The second moments of a recursion whose unfolding is a program with closed
draws that reads it below its argument, and through masses, moments and second
moments, are the recursion on second moments whose rows are the second moments
of its unfolding at three point masses with the masses and moments of the
recursion and given second moments, where the solution of that recursion is
defined everywhere. -/
theorem fixed_pickC_second (p : PickC β β) (F : (ℕ → Option (D β)) → Option (ℕ → Option (D β)))
    (hF : ∀ g, F g = some (fun x => p.eval g x)) (hR : ∀ x, p.Reads x)
    (w : β → Option ℝ) (_hw : ∀ x, ∃ r, w x = some r)
    (p0 p1 p2 : β) (hp0 : w p0 = some 0) (hp1 : w p1 = some 1) (hp2 : w p2 = some 2)
    (h : Option ℝ) (hh : h = some (1 / 2)) (hQ : p.Quadratic w p0 p1 p2 h w)
    (R : (ℕ → Option ℝ) → ℕ → Option ℝ)
    (hRow : (some fun E => some fun x => momentValue (square w) ((F (triples p0 p1 p2 h (fun y =>
        Tensor.consValue (massValue ((fixedValue (some F)).bind (fun H => (some y).bind H)))
          (Tensor.consValue (momentValue w ((fixedValue (some F)).bind (fun H => (some y).bind H)))
            (Tensor.consValue (E y) Tensor.nilValue))))).bind (fun k => k x)) :
        Option ((ℕ → Option ℝ) → Option (ℕ → Option ℝ))) = some fun E => some fun x => R E x)
    (htot' : ∀ n, ((fixedValue (some fun E => some (R E))).bind (fun M => (some n).bind M)).isSome)
    (a : Option ℕ) :
    momentValue (square w) ((fixedValue (some F)).bind (fun H => a.bind H)) =
      (fixedValue (some fun E => some (R E))).bind (fun H => a.bind H) := by
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ, fixedValue (some fun E => some (R E)) = some Ψ := ⟨_, rfl⟩
  have htot : ∀ n, (Ψ n).isSome := fun n => by have h' := htot' n; rw [hΨ] at h'; exact h'
  obtain ⟨H, hfix, hH⟩ := fixed_pickC p F hF hR
  -- The masses and moments of the recursion with given second moments.
  let Q : (ℕ → Option ℝ) → ℕ → Option (Fin 3 → ℝ) := fun E y =>
    Tensor.consValue (massValue (H y)) (Tensor.consValue (momentValue w (H y)) (Tensor.consValue (E y) Tensor.nilValue))
  have hrow : ∀ E x, R E x = momentValue (square w) (p.eval (triples p0 p1 p2 h (Q E)) x) := by
    intro E x
    have h' := congrFun (Option.some.inj (congrFun (Option.some.inj hRow) E)) x
    rw [← h', hF, hfix]
    rfl
  have hRb : ∀ n (E E' : ℕ → Option ℝ), (∀ k, k < n → E k = E' k) → R E n = R E' n := by
    intro n E E' hE
    rw [hrow, hrow]
    refine congrArg (momentValue (square w)) (PickC.eval_reads (fun y hy => triples_congr p0 p1 p2 h _ _ y ?_) p (hR n))
    show Tensor.consValue (massValue (H y)) (Tensor.consValue (momentValue w (H y)) (Tensor.consValue (E y) Tensor.nilValue)) =
      Tensor.consValue (massValue (H y)) (Tensor.consValue (momentValue w (H y)) (Tensor.consValue (E' y) Tensor.nilValue))
    rw [hE y hy]
  obtain ⟨S, hS⟩ := below_solution (fun E x => R E x) hRb
  have hΨS : fixedValue (some fun E => some (R E)) = some S :=
    fixed_below _ (fun E x => R E x) (fun _ => rfl) hRb S hS
  rw [hΨ] at hΨS
  obtain rfl : Ψ = S := Option.some.inj hΨS
  have hsec : ∀ x, momentValue (square w) (H x) = Ψ x := by
    intro x
    induction x using Nat.strong_induction_on with
    | _ x ih =>
      have hobs : ∀ y, y < x → observe3 w (H y) = Q Ψ y := fun y hy => by
        show Tensor.consValue (massValue (H y)) (Tensor.consValue (momentValue w (H y))
            (Tensor.consValue (momentValue (square w) (H y)) Tensor.nilValue)) =
          Tensor.consValue (massValue (H y)) (Tensor.consValue (momentValue w (H y)) (Tensor.consValue (Ψ y) Tensor.nilValue))
        rw [ih y hy]
      have hrw : momentValue (square w) (p.eval (triples p0 p1 p2 h (fun y => observe3 w (H y))) x) = Ψ x := by
        rw [PickC.eval_reads (g' := triples p0 p1 p2 h (Q Ψ)) (fun y hy => triples_congr p0 p1 p2 h _ _ y (hobs y hy)) p (hR x),
          ← hrow]
        exact (hS x).symm
      rcases (PickC.observe3_either w p0 p1 p2 hp0 hp1 hp2 h hh H x w p hQ).2.2 with e | e
      · rw [hH x, e, hrw]
      · rw [hrw] at e
        have := htot x
        rw [e] at this
        exact absurd this (by simp)
  rw [hfix, hΨ]
  cases a with
  | none => rfl
  | some n => exact hsec n

/-! ## Certificates of programs with closed draws whose second moments are read so -/

theorem PickC.call_finitary_triples (p0 p1 p2 : β) (h : Option ℝ) (arg : ℕ → Option ℕ) :
    ∀ P x, FinitaryValue ((PickC.call arg).eval (triples p0 p1 p2 h P) x) := fun P x => by
  show FinitaryValue ((arg x).bind (triples p0 p1 p2 h P))
  cases arg x with
  | none => exact finitaryValue_none
  | some y => exact triples_finitary p0 p1 p2 h P y

theorem PickC.call_pointed_triples (p0 p1 p2 : β) (h : Option ℝ) (hh : h = some (1 / 2)) (arg : ℕ → Option ℕ) :
    ∀ P x e, (PickC.call arg).eval (triples p0 p1 p2 h P) x = some e → Pointed e := fun P x e he => by
  change (arg x).bind (triples p0 p1 p2 h P) = some e at he
  cases ha : arg x with
  | none => rw [ha] at he; exact Option.noConfusion he
  | some y => rw [ha] at he; exact triples_pointed p0 p1 p2 h hh P y e he

theorem PickC.quadratic_add {w : β → Option ℝ} {p0 p1 p2 : β} {h : Option ℝ} {u : γ → Option ℝ} {p q : PickC β γ}
    (hp : p.Quadratic w p0 p1 p2 h u) (hq : q.Quadratic w p0 p1 p2 h u) : (PickC.add p q).Quadratic w p0 p1 p2 h u :=
  ⟨hp, hq⟩

theorem PickC.quadratic_scale {w : β → Option ℝ} {p0 p1 p2 : β} {h : Option ℝ} {u : γ → Option ℝ} {r : ℕ → Option ℝ}
    {p : PickC β γ} (hp : p.Quadratic w p0 p1 p2 h u) : (PickC.scale r p).Quadratic w p0 p1 p2 h u := hp

theorem PickC.quadratic_branch {w : β → Option ℝ} {p0 p1 p2 : β} {h : Option ℝ} {u : γ → Option ℝ}
    {t : ℕ → Option Bool} {p q : PickC β γ} (hp : p.Quadratic w p0 p1 p2 h u) (hq : q.Quadratic w p0 p1 p2 h u) :
    (PickC.branch t p q).Quadratic w p0 p1 p2 h u := ⟨hp, hq⟩

theorem PickC.quadratic_bind_fixed {w : β → Option ℝ} {p0 p1 p2 : β} {h : Option ℝ} {u : δ → Option ℝ}
    {p : PickC β γ} {k : γ → PickC β δ} (hk : ∀ a, (k a).Quadratic w p0 p1 p2 h u)
    (hs : ∀ g g' x, p.eval g x = p.eval g' x) : (PickC.bind p k).Quadratic w p0 p1 p2 h u := ⟨hk, .inl hs⟩

theorem PickC.quadratic_draw {w : β → Option ℝ} {p0 p1 p2 : β} {h : Option ℝ} {u : γ → Option ℝ}
    {t : ℕ → ℕ → Option Bool} {r : ℕ → ℕ → Option ℝ} {k : ℕ → PickC β γ} (hk : ∀ i, (k i).Quadratic w p0 p1 p2 h u) :
    (PickC.draw t r k).Quadratic w p0 p1 p2 h u := hk

theorem PickC.quadratic_sum {w : β → Option ℝ} {p0 p1 p2 : β} {h : Option ℝ} {u : γ → Option ℝ}
    {t : ℕ → ℕ → Option Bool} {k : ℕ → PickC β γ} (hk : ∀ i, (k i).Quadratic w p0 p1 p2 h u) :
    (PickC.sum t k).Quadratic w p0 p1 p2 h u := hk

/-- A composition of a call through a kernel whose masses do not depend on its
point, whose moments, compared at the points `p0` and `p1`, are affine in the
weight of its point, and whose second moments, compared at the points `p0`,
`p1` and `p2`, are quadratic in it. -/
theorem PickC.quadratic_bind_call {w : β → Option ℝ} {p0 p1 p2 : β} {h : Option ℝ} {u : δ → Option ℝ}
    (hw : ∀ a, ∃ r, w a = some r) (hh : h = some (1 / 2))
    (arg : ℕ → Option ℕ) {k : β → PickC β δ} (hk : ∀ a, (k a).Quadratic w p0 p1 p2 h u)
    (hm : ∀ P x a b, massValue ((k a).eval (triples p0 p1 p2 h P) x) = massValue ((k b).eval (triples p0 p1 p2 h P) x))
    (ha : ∀ P x a, momentValue u ((k a).eval (triples p0 p1 p2 h P) x) =
      Value.add (momentValue u ((k p0).eval (triples p0 p1 p2 h P) x))
        (Value.mul (w a) (Value.add (momentValue u ((k p1).eval (triples p0 p1 p2 h P) x))
          (Value.mul (some ((-1 : ℤ) : ℝ)) (momentValue u ((k p0).eval (triples p0 p1 p2 h P) x))))))
    (hq : ∀ P x a, momentValue (square u) ((k a).eval (triples p0 p1 p2 h P) x) =
      Value.add (momentValue (square u) ((k p0).eval (triples p0 p1 p2 h P) x))
        (Value.add (Value.mul (w a) (Value.add (momentValue (square u) ((k p1).eval (triples p0 p1 p2 h P) x))
            (Value.mul (some ((-1 : ℤ) : ℝ)) (momentValue (square u) ((k p0).eval (triples p0 p1 p2 h P) x)))))
          (Value.mul (Value.mul h (Value.mul (w a) (Value.add (w a) (some ((-1 : ℤ) : ℝ)))))
            (Value.add (momentValue (square u) ((k p2).eval (triples p0 p1 p2 h P) x))
              (Value.add (Value.mul (some ((-2 : ℤ) : ℝ)) (momentValue (square u) ((k p1).eval (triples p0 p1 p2 h P) x)))
                (momentValue (square u) ((k p0).eval (triples p0 p1 p2 h P) x))))))) :
    (PickC.bind (PickC.call arg) k).Quadratic w p0 p1 p2 h u := by
  have hpt := PickC.call_pointed_triples p0 p1 p2 h hh arg
  have hft := PickC.call_finitary_triples p0 p1 p2 h arg
  subst hh
  refine ⟨hk, .inr ⟨w, hw, rfl, hft, hpt, hm, fun P x => ?_, fun P x => ?_⟩⟩
  · refine ⟨Value.add (momentValue u ((k p1).eval (triples p0 p1 p2 (some (1 / 2)) P) x))
        (Value.mul (some ((-1 : ℤ) : ℝ)) (momentValue u ((k p0).eval (triples p0 p1 p2 (some (1 / 2)) P) x))),
      momentValue u ((k p0).eval (triples p0 p1 p2 (some (1 / 2)) P) x), fun a => ?_⟩
    rw [ha P x a]
    cases momentValue u ((k p0).eval (triples p0 p1 p2 (some (1 / 2)) P) x) <;>
      cases momentValue u ((k p1).eval (triples p0 p1 p2 (some (1 / 2)) P) x) <;> cases w a <;>
      simp [Value.add, Value.mul] <;> ring
  · refine ⟨Value.mul (some (1 / 2)) (Value.add (momentValue (square u) ((k p2).eval (triples p0 p1 p2 (some (1 / 2)) P) x))
          (Value.add (Value.mul (some ((-2 : ℤ) : ℝ)) (momentValue (square u) ((k p1).eval (triples p0 p1 p2 (some (1 / 2)) P) x)))
            (momentValue (square u) ((k p0).eval (triples p0 p1 p2 (some (1 / 2)) P) x)))),
      Value.add (Value.add (momentValue (square u) ((k p1).eval (triples p0 p1 p2 (some (1 / 2)) P) x))
          (Value.mul (some ((-1 : ℤ) : ℝ)) (momentValue (square u) ((k p0).eval (triples p0 p1 p2 (some (1 / 2)) P) x))))
        (Value.mul (some (-(1 / 2))) (Value.add (momentValue (square u) ((k p2).eval (triples p0 p1 p2 (some (1 / 2)) P) x))
          (Value.add (Value.mul (some ((-2 : ℤ) : ℝ)) (momentValue (square u) ((k p1).eval (triples p0 p1 p2 (some (1 / 2)) P) x)))
            (momentValue (square u) ((k p0).eval (triples p0 p1 p2 (some (1 / 2)) P) x))))),
      momentValue (square u) ((k p0).eval (triples p0 p1 p2 (some (1 / 2)) P) x), fun a => ?_⟩
    rw [hq P x a]
    obtain ⟨r, hr⟩ := hw a
    exact quadratic_interp _ _ _ _ r hr

theorem PickC.quadratic_rbind_fixed {w : β → Option ℝ} {p0 p1 p2 : β} {h : Option ℝ} {u : ℝ → Option ℝ}
    {p : PickC β γ} {k : γ → PickC β ℝ} (hu : ∀ y, ∃ r, u y = some r) (hk : ∀ a, (k a).Quadratic w p0 p1 p2 h u)
    (hs : ∀ g g' x, p.eval g x = p.eval g' x) : (PickC.rbind p k).Quadratic w p0 p1 p2 h u := ⟨hu, hk, .inl hs⟩

/-- The same with results on the real line, against a weight defined
everywhere. -/
theorem PickC.quadratic_rbind_call {w : ℝ → Option ℝ} {p0 p1 p2 : ℝ} {h : Option ℝ}
    (hw : ∀ a, ∃ r, w a = some r) (hh : h = some (1 / 2))
    (arg : ℕ → Option ℕ) {k : ℝ → PickC ℝ ℝ} (hk : ∀ a, (k a).Quadratic w p0 p1 p2 h w)
    (hm : ∀ P x a b, massValue ((k a).eval (triples p0 p1 p2 h P) x) = massValue ((k b).eval (triples p0 p1 p2 h P) x))
    (ha : ∀ P x a, momentValue w ((k a).eval (triples p0 p1 p2 h P) x) =
      Value.add (momentValue w ((k p0).eval (triples p0 p1 p2 h P) x))
        (Value.mul (w a) (Value.add (momentValue w ((k p1).eval (triples p0 p1 p2 h P) x))
          (Value.mul (some ((-1 : ℤ) : ℝ)) (momentValue w ((k p0).eval (triples p0 p1 p2 h P) x))))))
    (hq : ∀ P x a, momentValue (square w) ((k a).eval (triples p0 p1 p2 h P) x) =
      Value.add (momentValue (square w) ((k p0).eval (triples p0 p1 p2 h P) x))
        (Value.add (Value.mul (w a) (Value.add (momentValue (square w) ((k p1).eval (triples p0 p1 p2 h P) x))
            (Value.mul (some ((-1 : ℤ) : ℝ)) (momentValue (square w) ((k p0).eval (triples p0 p1 p2 h P) x)))))
          (Value.mul (Value.mul h (Value.mul (w a) (Value.add (w a) (some ((-1 : ℤ) : ℝ)))))
            (Value.add (momentValue (square w) ((k p2).eval (triples p0 p1 p2 h P) x))
              (Value.add (Value.mul (some ((-2 : ℤ) : ℝ)) (momentValue (square w) ((k p1).eval (triples p0 p1 p2 h P) x)))
                (momentValue (square w) ((k p0).eval (triples p0 p1 p2 h P) x))))))) :
    (PickC.rbind (PickC.call arg) k).Quadratic w p0 p1 p2 h w :=
  ⟨hw, PickC.quadratic_bind_call hw hh arg hk hm ha hq⟩

theorem PickC.quadratic_rdraw {w : β → Option ℝ} {p0 p1 p2 : β} {h : Option ℝ} {u : ℝ → Option ℝ}
    {t : ℕ → ℕ → Option Bool} {r : ℕ → ℕ → Option ℝ} {k : ℕ → PickC β ℝ} (hk : ∀ i, (k i).Quadratic w p0 p1 p2 h u) :
    (PickC.rdraw t r k).Quadratic w p0 p1 p2 h u := hk

end QSym.Recursion
