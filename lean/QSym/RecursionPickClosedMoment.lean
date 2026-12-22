import QSym.RecursionPickClosed
import QSym.SummationStrict

/-! First moments of randomized recursions on the naturals whose rows draw from
distributions that read no call, of any support, as a geometric waiting time
does, before or beside their calls below the argument (`PickC`).

As for the programs that draw naturals below their argument
(`fixed_pick_moment`), the moments of such a recursion are the solution of the
recursion on moments whose rows are the moments of its unfolding at two point
masses with the masses of the recursion and given moments, where that solution
is defined everywhere. The values of the recursion need not be finitely many
weighted points here: two tests are compared against any presentation where
the second is defined, and an affine test is the same combination of the moment
and the mass of any presentation wherever those are defined. The sources of the
compositions that read the recursion are calls, whose values at the two point
masses are finitely many weighted points. -/

namespace QSym.Recursion
open Distribution
open SummationStrict (value_defined_terms value_either value_scale_defined value_add_defined)

variable {β γ δ : Type}

/-! ## Tests against any presentation -/

theorem undefined_none {x : Option ℝ} (h : ¬ Value.Defined x) : x = none := by
  cases x with
  | none => rfl
  | some v => exact absurd ⟨v, rfl⟩ h

/-- Agreement wherever the second is defined composes. -/
theorem either_trans {a b c : Option ℝ} (h1 : a = b ∨ b = none) (h2 : b = c ∨ c = none) :
    a = c ∨ c = none := by
  rcases h2 with rfl | h2
  · exact h1
  · exact .inr h2

theorem defined_add_parts {a b : Option ℝ} (h : Value.Defined (Value.add a b)) :
    Value.Defined a ∧ Value.Defined b := by
  obtain ⟨v, hv⟩ := h
  cases a with
  | none => exact absurd hv (by simp [Value.add])
  | some x =>
    cases b with
    | none => exact absurd hv (by simp [Value.add])
    | some y => exact ⟨⟨x, rfl⟩, ⟨y, rfl⟩⟩

theorem defined_mul_part {r : ℝ} {a : Option ℝ} (h : Value.Defined (Value.mul (some r) a)) :
    Value.Defined a := by
  obtain ⟨v, hv⟩ := h
  cases a with
  | none => exact absurd hv (by simp [Value.mul])
  | some x => exact ⟨x, rfl⟩

/-- The integral of a test that agrees with another wherever the other is
defined, against any presentation: they agree, or the second is missing. -/
theorem integrate_either (f f' : γ → Option ℝ) (h : ∀ a, f a = f' a ∨ f' a = none) :
    ∀ e : D γ, integrate e f = integrate e f' ∨ integrate e f' = none
  | .invalid => .inr rfl
  | .zero => .inl rfl
  | .dirac a => h a
  | .density w v => by
    show partialIntegral _ _ = partialIntegral _ _ ∨ partialIntegral _ _ = none
    by_cases hd : ∀ r, Value.Defined (Value.mul (w r) ((v r).bind f'))
    · left
      congr 1
      funext r
      obtain ⟨c, hc⟩ := hd r
      cases hw : w r with
      | none => rw [hw] at hc; exact Option.noConfusion hc
      | some wr =>
        cases hv : v r with
        | none => rw [hw, hv] at hc; exact Option.noConfusion hc
        | some b =>
          show Value.mul (some wr) (f b) = Value.mul (some wr) (f' b)
          rcases h b with e | e
          · rw [e]
          · rw [hw, hv] at hc
            change Value.mul (some wr) (f' b) = some c at hc
            rw [e] at hc
            exact Option.noConfusion hc
    · right
      exact undefined_none (fun hh => hd ((partialIntegral_defined_iff _ _).mp hh).1)
  | .add a b => either_add (integrate_either f f' h a) (integrate_either f f' h b)
  | .scale r a => either_mul (some r) (integrate_either f f' h a)
  | .integral k => by
    show partialIntegral _ _ = partialIntegral _ _ ∨ partialIntegral _ _ = none
    by_cases hd : ∀ r, Value.Defined (integrate (k r) f')
    · left
      congr 1
      funext r
      rcases integrate_either f f' h (k r) with e | e
      · exact e
      · obtain ⟨c, hc⟩ := hd r
        rw [e] at hc
        exact Option.noConfusion hc
    · right
      exact undefined_none (fun hh => hd ((partialIntegral_defined_iff _ _).mp hh).1)
  | .sum k => by
    show partialSum _ = partialSum _ ∨ partialSum _ = none
    rw [partialSum_eq_value, partialSum_eq_value]
    exact value_either _ _ (fun i => integrate_either f f' h (k i))

/-- A scaled test, where the test is defined. -/
theorem integrate_scale_defined (f : γ → Option ℝ) (s : ℝ) :
    ∀ e : D γ, Value.Defined (integrate e f) →
      integrate e (fun a => Value.mul (some s) (f a)) = Value.mul (some s) (integrate e f)
  | .invalid, h => absurd h (fun ⟨_, hv⟩ => Option.noConfusion hv)
  | .zero, _ => by
    show some 0 = Value.mul (some s) (some 0)
    simp [Value.mul]
  | .dirac _, _ => rfl
  | .density w v, h => by
    show partialIntegral _ _ = Value.mul (some s) (partialIntegral _ _)
    have e : (fun r => Value.mul (w r) ((v r).bind (fun a => Value.mul (some s) (f a)))) =
        fun r => Value.mul (some s) (Value.mul (w r) ((v r).bind f)) := funext fun r => by
      cases w r with
      | none => rfl
      | some c =>
        cases v r with
        | none => rfl
        | some b =>
          show Value.mul (some c) (Value.mul (some s) (f b)) = Value.mul (some s) (Value.mul (some c) (f b))
          cases f b with
          | none => rfl
          | some y =>
            show some (c * (s * y)) = some (s * (c * y))
            congr 1
            ring
    rw [e]
    exact partialIntegral_scale_defined _ s _ h
  | .add a b, h => by
    have h' : Value.Defined (Value.add (integrate a f) (integrate b f)) := h
    obtain ⟨ha, hb⟩ := defined_add_parts h'
    show Value.add (integrate a _) (integrate b _) = Value.mul (some s) (Value.add (integrate a f) (integrate b f))
    rw [integrate_scale_defined f s a ha, integrate_scale_defined f s b hb]
    obtain ⟨x, hx⟩ := ha
    obtain ⟨y, hy⟩ := hb
    rw [hx, hy]
    show some (s * x + s * y) = some (s * (x + y))
    rw [mul_add]
  | .scale c a, h => by
    have ha := defined_mul_part (show Value.Defined (Value.mul (some c) (integrate a f)) from h)
    show Value.mul (some c) (integrate a _) = Value.mul (some s) (Value.mul (some c) (integrate a f))
    rw [integrate_scale_defined f s a ha]
    obtain ⟨x, hx⟩ := ha
    rw [hx]
    show some (c * (s * x)) = some (s * (c * x))
    congr 1
    ring
  | .integral k, h => by
    have h' : Value.Defined (partialIntegral MeasureTheory.volume (fun r => integrate (k r) f)) := h
    obtain ⟨hd, _⟩ := (partialIntegral_defined_iff _ _).mp h'
    show partialIntegral _ (fun r => integrate (k r) _) = Value.mul (some s) (partialIntegral _ (fun r => integrate (k r) f))
    have e : (fun r => integrate (k r) (fun a => Value.mul (some s) (f a))) =
        fun r => Value.mul (some s) (integrate (k r) f) :=
      funext fun r => integrate_scale_defined f s (k r) (hd r)
    rw [e]
    exact partialIntegral_scale_defined _ s _ h'
  | .sum k, h => by
    have h' : Value.Defined (Summation.value norm (some fun i => integrate (k i) f)) := by
      rw [← partialSum_eq_value]
      exact h
    show partialSum _ = Value.mul (some s) (partialSum _)
    rw [partialSum_eq_value, partialSum_eq_value]
    have e : (fun i => integrate (k i) (fun a => Value.mul (some s) (f a))) =
        fun i => Value.mul (some s) (integrate (k i) f) :=
      funext fun i => integrate_scale_defined f s (k i) (value_defined_terms h' i)
    rw [e]
    exact value_scale_defined s _ h'

/-- A sum of two tests, where both are defined. -/
theorem integrate_add_defined (f g : γ → Option ℝ) :
    ∀ e : D γ, Value.Defined (integrate e f) → Value.Defined (integrate e g) →
      integrate e (fun a => Value.add (f a) (g a)) = Value.add (integrate e f) (integrate e g)
  | .invalid, h, _ => absurd h (fun ⟨_, hv⟩ => Option.noConfusion hv)
  | .zero, _, _ => by
    show some 0 = Value.add (some 0) (some 0)
    simp [Value.add]
  | .dirac _, _, _ => rfl
  | .density w v, hf, hg => by
    show partialIntegral _ _ = Value.add (partialIntegral _ _) (partialIntegral _ _)
    have e : (fun r => Value.mul (w r) ((v r).bind (fun a => Value.add (f a) (g a)))) =
        fun r => Value.add (Value.mul (w r) ((v r).bind f)) (Value.mul (w r) ((v r).bind g)) := funext fun r => by
      cases w r with
      | none => rfl
      | some c =>
        cases v r with
        | none => rfl
        | some b =>
          show Value.mul (some c) (Value.add (f b) (g b)) =
            Value.add (Value.mul (some c) (f b)) (Value.mul (some c) (g b))
          cases f b <;> cases g b <;> simp [Value.add, Value.mul, mul_add]
    rw [e]
    exact partialIntegral_add_defined _ _ _ hf hg
  | .add a b, hf, hg => by
    have hf' : Value.Defined (Value.add (integrate a f) (integrate b f)) := hf
    have hg' : Value.Defined (Value.add (integrate a g) (integrate b g)) := hg
    obtain ⟨haf, hbf⟩ := defined_add_parts hf'
    obtain ⟨hag, hbg⟩ := defined_add_parts hg'
    show Value.add (integrate a _) (integrate b _) =
      Value.add (Value.add (integrate a f) (integrate b f)) (Value.add (integrate a g) (integrate b g))
    rw [integrate_add_defined f g a haf hag, integrate_add_defined f g b hbf hbg]
    obtain ⟨x1, h1⟩ := haf
    obtain ⟨x2, h2⟩ := hbf
    obtain ⟨x3, h3⟩ := hag
    obtain ⟨x4, h4⟩ := hbg
    rw [h1, h2, h3, h4]
    show some (x1 + x3 + (x2 + x4)) = some (x1 + x2 + (x3 + x4))
    congr 1
    ring
  | .scale c a, hf, hg => by
    have haf := defined_mul_part (show Value.Defined (Value.mul (some c) (integrate a f)) from hf)
    have hag := defined_mul_part (show Value.Defined (Value.mul (some c) (integrate a g)) from hg)
    show Value.mul (some c) (integrate a _) =
      Value.add (Value.mul (some c) (integrate a f)) (Value.mul (some c) (integrate a g))
    rw [integrate_add_defined f g a haf hag]
    obtain ⟨x, hx⟩ := haf
    obtain ⟨y, hy⟩ := hag
    rw [hx, hy]
    show some (c * (x + y)) = some (c * x + c * y)
    rw [mul_add]
  | .integral k, hf, hg => by
    have hf' : Value.Defined (partialIntegral MeasureTheory.volume (fun r => integrate (k r) f)) := hf
    have hg' : Value.Defined (partialIntegral MeasureTheory.volume (fun r => integrate (k r) g)) := hg
    obtain ⟨hdf, _⟩ := (partialIntegral_defined_iff _ _).mp hf'
    obtain ⟨hdg, _⟩ := (partialIntegral_defined_iff _ _).mp hg'
    show partialIntegral _ (fun r => integrate (k r) _) = Value.add (partialIntegral _ _) (partialIntegral _ _)
    have e : (fun r => integrate (k r) (fun a => Value.add (f a) (g a))) =
        fun r => Value.add (integrate (k r) f) (integrate (k r) g) :=
      funext fun r => integrate_add_defined f g (k r) (hdf r) (hdg r)
    rw [e]
    exact partialIntegral_add_defined _ _ _ hf' hg'
  | .sum k, hf, hg => by
    have hf' : Value.Defined (Summation.value norm (some fun i => integrate (k i) f)) := by
      rw [← partialSum_eq_value]
      exact hf
    have hg' : Value.Defined (Summation.value norm (some fun i => integrate (k i) g)) := by
      rw [← partialSum_eq_value]
      exact hg
    show partialSum _ = Value.add (partialSum _) (partialSum _)
    rw [partialSum_eq_value, partialSum_eq_value, partialSum_eq_value]
    have e : (fun i => integrate (k i) (fun a => Value.add (f a) (g a))) =
        fun i => Value.add (integrate (k i) f) (integrate (k i) g) :=
      funext fun i => integrate_add_defined f g (k i) (value_defined_terms hf' i) (value_defined_terms hg' i)
    rw [e]
    exact value_add_defined _ _ hf' hg'

/-- Tests against a value that agree wherever the second is defined. -/
theorem bind_either (d : Option (D γ)) (f f' : γ → Option ℝ) (h : ∀ a, f a = f' a ∨ f' a = none) :
    d.bind (fun e => integrate e f) = d.bind (fun e => integrate e f') ∨
      d.bind (fun e => integrate e f') = none := by
  cases d with
  | none => exact .inl rfl
  | some e => exact integrate_either f f' h e

/-- A constant test against any value: the constant times its mass, where that
is defined. -/
theorem const_either (d : Option (D γ)) (c : ℝ) :
    d.bind (fun e => integrate e (fun _ => some c)) = Value.mul (some c) (massValue d) ∨
      Value.mul (some c) (massValue d) = none := by
  cases d with
  | none => exact .inl rfl
  | some e =>
    show integrate e _ = Value.mul (some c) (integrate e (fun _ => some 1)) ∨
      Value.mul (some c) (integrate e (fun _ => some 1)) = none
    by_cases h1 : Value.Defined (integrate e (fun _ => some 1))
    · left
      have h : integrate e (fun _ => Value.mul (some c) (some 1)) = Value.mul (some c) (integrate e (fun _ => some 1)) :=
        integrate_scale_defined (fun _ => some 1) c e h1
      have e1 : (fun _ : γ => (some c : Option ℝ)) = fun _ => Value.mul (some c) (some 1) :=
        funext fun _ => by simp [Value.mul]
      rw [e1]
      exact h
    · right
      rw [undefined_none h1]
      rfl

/-- An affine test against any value: the same combination of its moment and its
mass, where those are defined. -/
theorem affine_either (d : Option (D γ)) (v : γ → Option ℝ) (s o : ℝ) :
    d.bind (fun e => integrate e (fun a => Value.add (Value.mul (some s) (v a)) (some o))) =
      Value.add (Value.mul (some s) (momentValue v d)) (Value.mul (some o) (massValue d)) ∨
    Value.add (Value.mul (some s) (momentValue v d)) (Value.mul (some o) (massValue d)) = none := by
  rw [moment_eq]
  cases d with
  | none => exact .inl rfl
  | some e =>
    show integrate e _ = Value.add (Value.mul (some s) (integrate e v)) (Value.mul (some o) (integrate e (fun _ => some 1))) ∨
      Value.add (Value.mul (some s) (integrate e v)) (Value.mul (some o) (integrate e (fun _ => some 1))) = none
    by_cases hv : Value.Defined (integrate e v)
    · by_cases h1 : Value.Defined (integrate e (fun _ => some 1))
      · left
        have hs : integrate e (fun a => Value.mul (some s) (v a)) = Value.mul (some s) (integrate e v) :=
          integrate_scale_defined v s e hv
        have ho : integrate e (fun _ => Value.mul (some o) (some 1)) = Value.mul (some o) (integrate e (fun _ => some 1)) :=
          integrate_scale_defined (fun _ => some 1) o e h1
        have hsd : Value.Defined (integrate e (fun a => Value.mul (some s) (v a))) := by
          rw [hs]
          obtain ⟨x, hx⟩ := hv
          exact ⟨s * x, by rw [hx]; rfl⟩
        have hod : Value.Defined (integrate e (fun _ => Value.mul (some o) (some 1))) := by
          rw [ho]
          obtain ⟨x, hx⟩ := h1
          exact ⟨o * x, by rw [hx]; rfl⟩
        have hadd : integrate e (fun a => Value.add (Value.mul (some s) (v a)) (Value.mul (some o) (some 1))) =
            Value.add (integrate e (fun a => Value.mul (some s) (v a))) (integrate e (fun _ => Value.mul (some o) (some 1))) :=
          integrate_add_defined _ _ e hsd hod
        have e1 : (fun a => Value.add (Value.mul (some s) (v a)) (some o)) =
            fun a => Value.add (Value.mul (some s) (v a)) (Value.mul (some o) (some 1)) :=
          funext fun a => by simp [Value.mul]
        rw [e1, hadd, hs, ho]
      · right
        rw [undefined_none h1]
        cases integrate e v <;> rfl
    · right
      rw [undefined_none hv]
      rfl

/-- The mass and the moment of any value are the parts of their pair, where
that is defined. -/
theorem observe_either_parts (w : β → Option ℝ) (d : Option (D β)) :
    (massValue d = Tensor.getValue (observe w d) (some 0) ∨ Tensor.getValue (observe w d) (some 0) = none) ∧
    (momentValue w d = Tensor.getValue (observe w d) (some 1) ∨ Tensor.getValue (observe w d) (some 1) = none) := by
  unfold observe
  cases massValue d with
  | none => exact ⟨.inr rfl, .inr rfl⟩
  | some m =>
    cases momentValue w d with
    | none => exact ⟨.inr rfl, .inr rfl⟩
    | some r => exact ⟨.inl rfl, .inl rfl⟩

/-! ## Programs with closed draws -/

/-- The compositions of a program with closed draws read the recursion through
masses and moments for the weight `u` of its results: their sources read no
calls, or each is read with a weight `v` through a kernel whose masses do not
depend on its point and whose moments are affine in the weight of its point,
at two point masses with any masses and moments, where its values there are
finitely many weighted points. Its calls are read with the weight `w` of the
recursion. -/
def PickC.Affine (w : β → Option ℝ) (p0 p1 : β) : {γ : Type} → (γ → Option ℝ) → PickC β γ → Prop
  | _, _, .dirac _ => True
  | _, u, .call _ => u = w
  | _, _, .fail => True
  | _, _, .zero => True
  | _, u, .add p q => p.Affine w p0 p1 u ∧ q.Affine w p0 p1 u
  | _, u, .scale _ p => p.Affine w p0 p1 u
  | _, u, .branch _ p q => p.Affine w p0 p1 u ∧ q.Affine w p0 p1 u
  | _, u, .bind (γ := σ) p k => (∀ a, (k a).Affine w p0 p1 u) ∧
      ((∀ g g' x, p.eval g x = p.eval g' x) ∨
        ∃ v : σ → Option ℝ, (∀ a, ∃ r, v a = some r) ∧ p.Affine w p0 p1 v ∧
          (∀ P x, FinitaryValue (p.eval (pairs p0 p1 P) x)) ∧
          (∀ P x e, p.eval (pairs p0 p1 P) x = some e → Pointed e) ∧
          (∀ P x a b, massValue ((k a).eval (pairs p0 p1 P) x) = massValue ((k b).eval (pairs p0 p1 P) x)) ∧
          (∀ P x, ∃ s o, ∀ a, momentValue u ((k a).eval (pairs p0 p1 P) x) = Value.add (Value.mul s (v a)) o))
  | _, u, .rbind (γ := σ) p k => (∀ y, ∃ r, u y = some r) ∧ (∀ a, (k a).Affine w p0 p1 u) ∧
      ((∀ g g' x, p.eval g x = p.eval g' x) ∨
        ∃ v : σ → Option ℝ, (∀ a, ∃ r, v a = some r) ∧ p.Affine w p0 p1 v ∧
          (∀ P x, FinitaryValue (p.eval (pairs p0 p1 P) x)) ∧
          (∀ P x e, p.eval (pairs p0 p1 P) x = some e → Pointed e) ∧
          (∀ P x a b, massValue ((k a).eval (pairs p0 p1 P) x) = massValue ((k b).eval (pairs p0 p1 P) x)) ∧
          (∀ P x, ∃ s o, ∀ a, momentValue u ((k a).eval (pairs p0 p1 P) x) = Value.add (Value.mul s (v a)) o))
  | _, u, .draw _ _ k => ∀ i, (k i).Affine w p0 p1 u
  | _, u, .rdraw _ _ k => ∀ i, (k i).Affine w p0 p1 u
  | _, u, .sum _ k => ∀ i, (k i).Affine w p0 p1 u
  | _, _, .closed _ => True

/-- The step of `PickC.observe_either` at a composition, from those at its
parts: the source at its weight, the kernels at all points. -/
theorem PickC.observe_bind_step (w : β → Option ℝ) (p0 p1 : β) (g : ℕ → Option (D β)) (x : ℕ)
    {σ γ : Type} (u : γ → Option ℝ) (p : PickC β σ) (k : σ → PickC β γ)
    (hK : ∀ a, (massValue ((k a).eval g x) = massValue ((k a).eval (pairs p0 p1 (fun y => observe w (g y))) x) ∨
        massValue ((k a).eval (pairs p0 p1 (fun y => observe w (g y))) x) = none) ∧
      (momentValue u ((k a).eval g x) = momentValue u ((k a).eval (pairs p0 p1 (fun y => observe w (g y))) x) ∨
        momentValue u ((k a).eval (pairs p0 p1 (fun y => observe w (g y))) x) = none))
    (hP : ∀ v : σ → Option ℝ, p.Affine w p0 p1 v →
      (massValue (p.eval g x) = massValue (p.eval (pairs p0 p1 (fun y => observe w (g y))) x) ∨
        massValue (p.eval (pairs p0 p1 (fun y => observe w (g y))) x) = none) ∧
      (momentValue v (p.eval g x) = momentValue v (p.eval (pairs p0 p1 (fun y => observe w (g y))) x) ∨
        momentValue v (p.eval (pairs p0 p1 (fun y => observe w (g y))) x) = none))
    (hsrc : ((∀ g g' x, p.eval g x = p.eval g' x) ∨
      ∃ v : σ → Option ℝ, (∀ a, ∃ r, v a = some r) ∧ p.Affine w p0 p1 v ∧
        (∀ P x, FinitaryValue (p.eval (pairs p0 p1 P) x)) ∧
        (∀ P x e, p.eval (pairs p0 p1 P) x = some e → Pointed e) ∧
        (∀ P x a b, massValue ((k a).eval (pairs p0 p1 P) x) = massValue ((k b).eval (pairs p0 p1 P) x)) ∧
        (∀ P x, ∃ s o, ∀ a, momentValue u ((k a).eval (pairs p0 p1 P) x) = Value.add (Value.mul s (v a)) o))) :
    (massValue (bindValue (p.eval g x) (some fun a => (k a).eval g x)) = massValue (bindValue (p.eval (pairs p0 p1 (fun y => observe w (g y))) x) (some fun a => (k a).eval (pairs p0 p1 (fun y => observe w (g y))) x)) ∨ massValue (bindValue (p.eval (pairs p0 p1 (fun y => observe w (g y))) x) (some fun a => (k a).eval (pairs p0 p1 (fun y => observe w (g y))) x)) = none) ∧
    (momentValue u (bindValue (p.eval g x) (some fun a => (k a).eval g x)) = momentValue u (bindValue (p.eval (pairs p0 p1 (fun y => observe w (g y))) x) (some fun a => (k a).eval (pairs p0 p1 (fun y => observe w (g y))) x)) ∨ momentValue u (bindValue (p.eval (pairs p0 p1 (fun y => observe w (g y))) x) (some fun a => (k a).eval (pairs p0 p1 (fun y => observe w (g y))) x)) = none) := by
  rw [mass_bindValue, mass_bindValue, moment_bindValue, moment_bindValue]
  rcases hsrc with hfix | ⟨v, hv, hpA, hfinP, hpt, hconst, haff⟩
  · rw [← hfix g (pairs p0 p1 (fun y => observe w (g y))) x]
    exact ⟨bind_either _ _ _ (fun a => (hK a).1), bind_either _ _ _ (fun a => (hK a).2)⟩
  · obtain ⟨hpm, hpe⟩ := hP v hpA
    have hfin' := hfinP (fun y => observe w (g y)) x
    constructor
    · -- The masses: the kernels have one mass at the two point masses.
      rcases isEmpty_or_nonempty σ with hγ | hne
      · have hone : ∀ (F : σ → Option ℝ), F = fun _ => some 1 := fun F => funext fun a => (hγ.false a).elim
        rw [hone (fun a => massValue ((k a).eval g x)), hone (fun a => massValue ((k a).eval _ x))]
        exact hpm
      · obtain ⟨a₀⟩ := hne
        have hC : ∀ a, massValue ((k a).eval (pairs p0 p1 (fun y => observe w (g y))) x) =
            massValue ((k a₀).eval (pairs p0 p1 (fun y => observe w (g y))) x) :=
          fun a => hconst (fun y => observe w (g y)) x a a₀
        cases hc : massValue ((k a₀).eval (pairs p0 p1 (fun y => observe w (g y))) x) with
        | none =>
          right
          cases hd' : p.eval (pairs p0 p1 (fun y => observe w (g y))) x with
          | none => rfl
          | some e' =>
            show integrate e' _ = none
            have : (fun a => massValue ((k a).eval (pairs p0 p1 (fun y => observe w (g y))) x)) = fun _ => none :=
              funext fun a => (hC a).trans hc
            rw [this]
            exact hpt _ x e' hd'
        | some c' =>
          have h1 : (fun a => massValue ((k a).eval (pairs p0 p1 (fun y => observe w (g y))) x)) = fun _ => some c' :=
            funext fun a => (hC a).trans hc
          have h2 : (fun a => massValue ((k a).eval g x)) = fun _ => some c' := funext fun a => by
            rcases (hK a).1 with e | e
            · rw [e, hC a, hc]
            · rw [hC a, hc] at e
              exact Option.noConfusion e
          rw [h1, h2, finitaryValue_const hfin' c']
          exact either_trans (const_either _ c') (either_mul (some c') hpm)
    · -- The moments: the kernels have moments affine in the weight of the point.
      obtain ⟨s, o, hso⟩ := haff (fun y => observe w (g y)) x
      cases s with
      | none =>
        right
        cases hd' : p.eval (pairs p0 p1 (fun y => observe w (g y))) x with
        | none => rfl
        | some e' =>
          show integrate e' _ = none
          have : (fun a => momentValue u ((k a).eval (pairs p0 p1 (fun y => observe w (g y))) x)) = fun _ => none :=
            funext fun a => by rw [hso a]; rfl
          rw [this]
          exact hpt _ x e' hd'
      | some s =>
        cases o with
        | none =>
          right
          cases hd' : p.eval (pairs p0 p1 (fun y => observe w (g y))) x with
          | none => rfl
          | some e' =>
            show integrate e' _ = none
            have : (fun a => momentValue u ((k a).eval (pairs p0 p1 (fun y => observe w (g y))) x)) = fun _ => none :=
              funext fun a => by rw [hso a]; exact add_none_right _
            rw [this]
            exact hpt _ x e' hd'
        | some o =>
          have h1 : (fun a => momentValue u ((k a).eval (pairs p0 p1 (fun y => observe w (g y))) x)) =
              fun a => Value.add (Value.mul (some s) (v a)) (some o) := funext hso
          have h2 : (fun a => momentValue u ((k a).eval g x)) =
              fun a => Value.add (Value.mul (some s) (v a)) (some o) := funext fun a => by
            rcases (hK a).2 with e | e
            · rw [e, hso a]
            · rw [hso a] at e
              obtain ⟨r, hr⟩ := hv a
              rw [hr] at e
              exact Option.noConfusion e
          rw [h1, h2, finitaryValue_affine hfin' v hv s o]
          exact either_trans (affine_either _ v s o)
            (either_add (either_mul (some s) hpe) (either_mul (some o) hpm))

/-- The mass and the moment of a program with closed draws at any recursion are
those at two point masses with the masses and moments of the recursion, where
those are defined. -/
theorem PickC.observe_either (w : β → Option ℝ) (p0 p1 : β)
    (hp0 : w p0 = some 0) (hp1 : w p1 = some 1) (g : ℕ → Option (D β)) (x : ℕ) :
    ∀ {γ : Type} (u : γ → Option ℝ) (p : PickC β γ), p.Affine w p0 p1 u →
      (massValue (p.eval g x) = massValue (p.eval (pairs p0 p1 (fun y => observe w (g y))) x) ∨
        massValue (p.eval (pairs p0 p1 (fun y => observe w (g y))) x) = none) ∧
      (momentValue u (p.eval g x) = momentValue u (p.eval (pairs p0 p1 (fun y => observe w (g y))) x) ∨
        momentValue u (p.eval (pairs p0 p1 (fun y => observe w (g y))) x) = none)
  | _, _, .dirac _, _ => ⟨.inl rfl, .inl rfl⟩
  | _, u, .call a, hu => by
    have hu : u = w := hu
    subst hu
    show (massValue ((a x).bind g) = massValue ((a x).bind (pairs p0 p1 (fun y => observe u (g y)))) ∨
        massValue ((a x).bind (pairs p0 p1 (fun y => observe u (g y)))) = none) ∧
      (momentValue u ((a x).bind g) = momentValue u ((a x).bind (pairs p0 p1 (fun y => observe u (g y)))) ∨
        momentValue u ((a x).bind (pairs p0 p1 (fun y => observe u (g y)))) = none)
    cases ha : a x with
    | none => exact ⟨.inl rfl, .inl rfl⟩
    | some y =>
      obtain ⟨hm, he⟩ := observe_either_parts u (g y)
      refine ⟨?_, ?_⟩
      · show massValue (g y) = massValue (pairs p0 p1 (fun y => observe u (g y)) y) ∨
          massValue (pairs p0 p1 (fun y => observe u (g y)) y) = none
        rw [pairs_mass]
        exact hm
      · show momentValue u (g y) = momentValue u (pairs p0 p1 (fun y => observe u (g y)) y) ∨
          momentValue u (pairs p0 p1 (fun y => observe u (g y)) y) = none
        rw [pairs_moment u p0 p1 hp0 hp1]
        exact he
  | _, _, .fail, _ => ⟨.inl rfl, .inl rfl⟩
  | _, _, .zero, _ => ⟨.inl rfl, .inl rfl⟩
  | _, u, .add p q, hu => by
    obtain ⟨hpm, hpe⟩ := PickC.observe_either w p0 p1 hp0 hp1 g x u p hu.1
    obtain ⟨hqm, hqe⟩ := PickC.observe_either w p0 p1 hp0 hp1 g x u q hu.2
    show (massValue (addValue _ _) = massValue (addValue _ _) ∨ massValue (addValue _ _) = none) ∧
      (momentValue u (addValue _ _) = momentValue u (addValue _ _) ∨ momentValue u (addValue _ _) = none)
    rw [mass_addValue, mass_addValue, moment_add, moment_add]
    exact ⟨either_add hpm hqm, either_add hpe hqe⟩
  | _, u, .scale r p, hu => by
    obtain ⟨hpm, hpe⟩ := PickC.observe_either w p0 p1 hp0 hp1 g x u p hu
    show (massValue (scaleValue _ _) = massValue (scaleValue _ _) ∨ massValue (scaleValue _ _) = none) ∧
      (momentValue u (scaleValue _ _) = momentValue u (scaleValue _ _) ∨ momentValue u (scaleValue _ _) = none)
    rw [mass_scaleValue, mass_scaleValue, moment_scale, moment_scale]
    exact ⟨either_mul (r x) hpm, either_mul (r x) hpe⟩
  | _, u, .branch b p q, hu => by
    have e : ∀ (h : ℕ → Option (D β)), (PickC.branch b p q).eval h x =
        (b x).bind (fun t => if t then p.eval h x else q.eval h x) := fun _ => rfl
    rw [e, e]
    cases ht : b x with
    | none => exact ⟨.inl rfl, .inl rfl⟩
    | some t =>
      cases t with
      | false => exact PickC.observe_either w p0 p1 hp0 hp1 g x u q hu.2
      | true => exact PickC.observe_either w p0 p1 hp0 hp1 g x u p hu.1
  | _, u, .bind (γ := σ) p k, hu => by
    obtain ⟨hku, hsrc⟩ := hu
    exact PickC.observe_bind_step w p0 p1 g x u p k
      (fun a => PickC.observe_either w p0 p1 hp0 hp1 g x u (k a) (hku a))
      (fun v hv => PickC.observe_either w p0 p1 hp0 hp1 g x v p hv) hsrc
  | _, u, .rbind (γ := σ) p k, hu => by
    obtain ⟨htot, hku, hsrc⟩ := hu
    have h := PickC.observe_bind_step w p0 p1 g x u p k
      (fun a => PickC.observe_either w p0 p1 hp0 hp1 g x u (k a) (hku a))
      (fun v hv => PickC.observe_either w p0 p1 hp0 hp1 g x v p hv) hsrc
    show (massValue (GraphFibre.realBindValue _ _) = massValue (GraphFibre.realBindValue _ _) ∨
        massValue (GraphFibre.realBindValue _ _) = none) ∧
      (momentValue u (GraphFibre.realBindValue _ _) = momentValue u (GraphFibre.realBindValue _ _) ∨
        momentValue u (GraphFibre.realBindValue _ _) = none)
    rw [PickC.realBind_mass, PickC.realBind_mass, PickC.realBind_moment htot, PickC.realBind_moment htot]
    exact h
  | τ, u, .draw t r k, hu => by
    have e : ∀ (h : ℕ → Option (D β)), (PickC.draw t r k).eval h x =
        bindValue (drawSource t r x) (some fun a => (k a).eval h x) := fun _ => rfl
    rw [e, e, draw_terms, draw_terms, mass_sumNatValue, mass_sumNatValue, moment_sumNatValue, moment_sumNatValue]
    refine ⟨value_either _ _ (fun n => ?_), value_either _ _ (fun n => ?_)⟩
    · cases ht : t n x with
      | none => exact .inl rfl
      | some b =>
        cases b with
        | false => exact .inl rfl
        | true =>
          show massValue (scaleValue _ _) = massValue (scaleValue _ _) ∨ massValue (scaleValue _ _) = none
          rw [mass_scaleValue, mass_scaleValue]
          exact either_mul (r n x) (PickC.observe_either w p0 p1 hp0 hp1 g x u (k n) (hu n)).1
    · cases ht : t n x with
      | none => exact .inl rfl
      | some b =>
        cases b with
        | false => exact .inl rfl
        | true =>
          show momentValue u (scaleValue _ _) = momentValue u (scaleValue _ _) ∨ momentValue u (scaleValue _ _) = none
          rw [moment_scale, moment_scale]
          exact either_mul (r n x) (PickC.observe_either w p0 p1 hp0 hp1 g x u (k n) (hu n)).2
  | _, u, .rdraw t r k, hu => by
    have e : ∀ (h : ℕ → Option (D β)), (PickC.rdraw t r k).eval h x =
        GraphFibre.realBindValue (drawSource t r x) (some fun a => (k a).eval h x) := fun _ => rfl
    rw [e, e, PickC.realDraw_terms, PickC.realDraw_terms, mass_sumNatValue, mass_sumNatValue, moment_sumNatValue, moment_sumNatValue]
    refine ⟨value_either _ _ (fun n => ?_), value_either _ _ (fun n => ?_)⟩
    · cases ht : t n x with
      | none => exact .inl rfl
      | some b =>
        cases b with
        | false => exact .inl rfl
        | true =>
          show massValue (scaleValue _ _) = massValue (scaleValue _ _) ∨ massValue (scaleValue _ _) = none
          rw [mass_scaleValue, mass_scaleValue]
          exact either_mul (r n x) (PickC.observe_either w p0 p1 hp0 hp1 g x u (k n) (hu n)).1
    · cases ht : t n x with
      | none => exact .inl rfl
      | some b =>
        cases b with
        | false => exact .inl rfl
        | true =>
          show momentValue u (scaleValue _ _) = momentValue u (scaleValue _ _) ∨ momentValue u (scaleValue _ _) = none
          rw [moment_scale, moment_scale]
          exact either_mul (r n x) (PickC.observe_either w p0 p1 hp0 hp1 g x u (k n) (hu n)).2
  | τ, u, .sum t k, hu => by
    have e : ∀ (h : ℕ → Option (D β)), (PickC.sum t k).eval h x =
        sumNatValue (some fun i => (t i x).bind (fun b => if b then (k i).eval h x else zeroValue)) := fun _ => rfl
    rw [e, e, mass_sumNatValue, mass_sumNatValue, moment_sumNatValue, moment_sumNatValue]
    refine ⟨value_either _ _ (fun n => ?_), value_either _ _ (fun n => ?_)⟩
    · cases ht : t n x with
      | none => exact .inl rfl
      | some b =>
        cases b with
        | false => exact .inl rfl
        | true => exact (PickC.observe_either w p0 p1 hp0 hp1 g x u (k n) (hu n)).1
    · cases ht : t n x with
      | none => exact .inl rfl
      | some b =>
        cases b with
        | false => exact .inl rfl
        | true => exact (PickC.observe_either w p0 p1 hp0 hp1 g x u (k n) (hu n)).2
  | _, _, .closed _, _ => ⟨.inl rfl, .inl rfl⟩

/-- The moments of a recursion whose unfolding is a program with closed draws
that reads it below its argument, and through masses and moments, are the
recursion on moments whose rows are the moments of its unfolding at two point
masses with the masses of the recursion and given moments, where the solution
of that recursion is defined everywhere. -/
theorem fixed_pickC_moment (p : PickC β β) (F : (ℕ → Option (D β)) → Option (ℕ → Option (D β)))
    (hF : ∀ g, F g = some (fun x => p.eval g x)) (hR : ∀ x, p.Reads x)
    (w : β → Option ℝ) (_hw : ∀ x, ∃ r, w x = some r)
    (p0 p1 : β) (hp0 : w p0 = some 0) (hp1 : w p1 = some 1) (hA : p.Affine w p0 p1 w)
    (R : (ℕ → Option ℝ) → ℕ → Option ℝ)
    (hRow : (some fun E => some fun x => momentValue w ((F (pairs p0 p1 (fun y =>
        Tensor.consValue (massValue ((fixedValue (some F)).bind (fun H => (some y).bind H)))
          (Tensor.consValue (E y) Tensor.nilValue)))).bind (fun k => k x)) :
        Option ((ℕ → Option ℝ) → Option (ℕ → Option ℝ))) = some fun E => some fun x => R E x)
    (htot' : ∀ n, ((fixedValue (some fun E => some (R E))).bind (fun M => (some n).bind M)).isSome)
    (a : Option ℕ) :
    momentValue w ((fixedValue (some F)).bind (fun H => a.bind H)) =
      (fixedValue (some fun E => some (R E))).bind (fun H => a.bind H) := by
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ, fixedValue (some fun E => some (R E)) = some Ψ := ⟨_, rfl⟩
  have htot : ∀ n, (Ψ n).isSome := fun n => by have h := htot' n; rw [hΨ] at h; exact h
  obtain ⟨H, hfix, hH⟩ := fixed_pickC p F hF hR
  -- The masses of the recursion with given moments.
  let Q : (ℕ → Option ℝ) → ℕ → Option (Fin 2 → ℝ) := fun E y =>
    Tensor.consValue (massValue (H y)) (Tensor.consValue (E y) Tensor.nilValue)
  have hrow : ∀ E x, R E x = momentValue w (p.eval (pairs p0 p1 (Q E)) x) := by
    intro E x
    have h := congrFun (Option.some.inj (congrFun (Option.some.inj hRow) E)) x
    rw [← h, hF, hfix]
    rfl
  have hRb : ∀ n (E E' : ℕ → Option ℝ), (∀ k, k < n → E k = E' k) → R E n = R E' n := by
    intro n E E' h
    rw [hrow, hrow]
    refine congrArg (momentValue w) (PickC.eval_reads (fun y hy => pairs_congr p0 p1 _ _ y ?_) p (hR n))
    show Tensor.consValue (massValue (H y)) (Tensor.consValue (E y) Tensor.nilValue) =
      Tensor.consValue (massValue (H y)) (Tensor.consValue (E' y) Tensor.nilValue)
    rw [h y hy]
  obtain ⟨h, hh⟩ := below_solution (fun E x => R E x) hRb
  have hΨh : fixedValue (some fun E => some (R E)) = some h :=
    fixed_below _ (fun E x => R E x) (fun _ => rfl) hRb h hh
  rw [hΨ] at hΨh
  obtain rfl : Ψ = h := Option.some.inj hΨh
  have hmom : ∀ x, momentValue w (H x) = Ψ x := by
    intro x
    induction x using Nat.strong_induction_on with
    | _ x ih =>
      have hobs : ∀ y, y < x → observe w (H y) = Q Ψ y := fun y hy => by
        show Tensor.consValue (massValue (H y)) (Tensor.consValue (momentValue w (H y)) Tensor.nilValue) =
          Tensor.consValue (massValue (H y)) (Tensor.consValue (Ψ y) Tensor.nilValue)
        rw [ih y hy]
      have hrw : momentValue w (p.eval (pairs p0 p1 (fun y => observe w (H y))) x) = Ψ x := by
        rw [PickC.eval_reads (g' := pairs p0 p1 (Q Ψ)) (fun y hy => pairs_congr p0 p1 _ _ y (hobs y hy)) p (hR x),
          ← hrow]
        exact (hh x).symm
      rcases (PickC.observe_either w p0 p1 hp0 hp1 H x w p hA).2 with e | e
      · rw [hH x, e, hrw]
      · rw [hrw] at e
        have := htot x
        rw [e] at this
        exact absurd this (by simp)
  rw [hfix, hΨ]
  cases a with
  | none => rfl
  | some n => exact hmom n

/-! ## Certificates of programs with closed draws -/

theorem PickC.call_finitary_pairs (p0 p1 : β) (arg : ℕ → Option ℕ) :
    ∀ P x, FinitaryValue ((PickC.call arg).eval (pairs p0 p1 P) x) := fun P x => by
  show FinitaryValue ((arg x).bind (pairs p0 p1 P))
  cases arg x with
  | none => exact finitaryValue_none
  | some y => exact pairs_finitary p0 p1 P y

theorem PickC.call_pointed_pairs (p0 p1 : β) (arg : ℕ → Option ℕ) :
    ∀ P x e, (PickC.call arg).eval (pairs p0 p1 P) x = some e → Pointed e := fun P x e h => by
  change (arg x).bind (pairs p0 p1 P) = some e at h
  cases ha : arg x with
  | none => rw [ha] at h; exact Option.noConfusion h
  | some y => rw [ha] at h; exact pairs_pointed p0 p1 P y e h

theorem PickC.affine_add {w : β → Option ℝ} {p0 p1 : β} {u : γ → Option ℝ} {p q : PickC β γ}
    (hp : p.Affine w p0 p1 u) (hq : q.Affine w p0 p1 u) : (PickC.add p q).Affine w p0 p1 u := ⟨hp, hq⟩

theorem PickC.affine_scale {w : β → Option ℝ} {p0 p1 : β} {u : γ → Option ℝ} {r : ℕ → Option ℝ} {p : PickC β γ}
    (hp : p.Affine w p0 p1 u) : (PickC.scale r p).Affine w p0 p1 u := hp

theorem PickC.affine_branch {w : β → Option ℝ} {p0 p1 : β} {u : γ → Option ℝ} {t : ℕ → Option Bool}
    {p q : PickC β γ} (hp : p.Affine w p0 p1 u) (hq : q.Affine w p0 p1 u) :
    (PickC.branch t p q).Affine w p0 p1 u := ⟨hp, hq⟩

theorem PickC.affine_bind_fixed {w : β → Option ℝ} {p0 p1 : β} {u : δ → Option ℝ} {p : PickC β γ}
    {k : γ → PickC β δ} (hk : ∀ a, (k a).Affine w p0 p1 u) (hs : ∀ g g' x, p.eval g x = p.eval g' x) :
    (PickC.bind p k).Affine w p0 p1 u := ⟨hk, .inl hs⟩

theorem PickC.affine_rbind_fixed {w : β → Option ℝ} {p0 p1 : β} {u : ℝ → Option ℝ} {p : PickC β γ}
    {k : γ → PickC β ℝ} (hu : ∀ y, ∃ r, u y = some r) (hk : ∀ a, (k a).Affine w p0 p1 u)
    (hs : ∀ g g' x, p.eval g x = p.eval g' x) : (PickC.rbind p k).Affine w p0 p1 u := ⟨hu, hk, .inl hs⟩

theorem PickC.affine_draw {w : β → Option ℝ} {p0 p1 : β} {u : γ → Option ℝ} {t : ℕ → ℕ → Option Bool}
    {r : ℕ → ℕ → Option ℝ} {k : ℕ → PickC β γ} (hk : ∀ i, (k i).Affine w p0 p1 u) :
    (PickC.draw t r k).Affine w p0 p1 u := hk

theorem PickC.affine_sum {w : β → Option ℝ} {p0 p1 : β} {u : γ → Option ℝ} {t : ℕ → ℕ → Option Bool}
    {k : ℕ → PickC β γ} (hk : ∀ i, (k i).Affine w p0 p1 u) :
    (PickC.sum t k).Affine w p0 p1 u := hk

/-- A composition of a call through a kernel whose masses do not depend on its
point and whose moments, compared at the points `p0` and `p1`, are affine in
the weight of its point. -/
theorem PickC.affine_bind_call {w : β → Option ℝ} {p0 p1 : β} {u : δ → Option ℝ}
    (hw : ∀ a, ∃ r, w a = some r) (_hp0 : w p0 = some 0) (_hp1 : w p1 = some 1)
    (arg : ℕ → Option ℕ) {k : β → PickC β δ} (hk : ∀ a, (k a).Affine w p0 p1 u)
    (hm : ∀ P x a b, massValue ((k a).eval (pairs p0 p1 P) x) = massValue ((k b).eval (pairs p0 p1 P) x))
    (ha : ∀ P x a, momentValue u ((k a).eval (pairs p0 p1 P) x) =
      Value.add (momentValue u ((k p0).eval (pairs p0 p1 P) x))
        (Value.mul (w a) (Value.add (momentValue u ((k p1).eval (pairs p0 p1 P) x))
          (Value.mul (some ((-1 : ℤ) : ℝ)) (momentValue u ((k p0).eval (pairs p0 p1 P) x)))))) :
    (PickC.bind (PickC.call arg) k).Affine w p0 p1 u := by
  refine ⟨hk, .inr ⟨w, hw, rfl, PickC.call_finitary_pairs p0 p1 arg, PickC.call_pointed_pairs p0 p1 arg, hm,
    fun P x => ?_⟩⟩
  refine ⟨Value.add (momentValue u ((k p1).eval (pairs p0 p1 P) x))
      (Value.mul (some ((-1 : ℤ) : ℝ)) (momentValue u ((k p0).eval (pairs p0 p1 P) x))),
    momentValue u ((k p0).eval (pairs p0 p1 P) x), fun a => ?_⟩
  rw [ha P x a]
  cases momentValue u ((k p0).eval (pairs p0 p1 P) x) <;>
    cases momentValue u ((k p1).eval (pairs p0 p1 P) x) <;> cases w a <;>
    simp [Value.add, Value.mul] <;> ring

/-- The same with results on the real line, against a weight defined
everywhere. -/
theorem PickC.affine_rbind_call {w : ℝ → Option ℝ} {p0 p1 : ℝ}
    (hw : ∀ a, ∃ r, w a = some r) (hp0 : w p0 = some 0) (hp1 : w p1 = some 1)
    (arg : ℕ → Option ℕ) {k : ℝ → PickC ℝ ℝ} (hk : ∀ a, (k a).Affine w p0 p1 w)
    (hm : ∀ P x a b, massValue ((k a).eval (pairs p0 p1 P) x) = massValue ((k b).eval (pairs p0 p1 P) x))
    (ha : ∀ P x a, momentValue w ((k a).eval (pairs p0 p1 P) x) =
      Value.add (momentValue w ((k p0).eval (pairs p0 p1 P) x))
        (Value.mul (w a) (Value.add (momentValue w ((k p1).eval (pairs p0 p1 P) x))
          (Value.mul (some ((-1 : ℤ) : ℝ)) (momentValue w ((k p0).eval (pairs p0 p1 P) x)))))) :
    (PickC.rbind (PickC.call arg) k).Affine w p0 p1 w :=
  ⟨hw, PickC.affine_bind_call hw hp0 hp1 arg hk hm ha⟩

theorem PickC.affine_rdraw {w : β → Option ℝ} {p0 p1 : β} {u : ℝ → Option ℝ} {t : ℕ → ℕ → Option Bool}
    {r : ℕ → ℕ → Option ℝ} {k : ℕ → PickC β ℝ} (hk : ∀ i, (k i).Affine w p0 p1 u) :
    (PickC.rdraw t r k).Affine w p0 p1 u := hk

end QSym.Recursion
