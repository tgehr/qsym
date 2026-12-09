import QSym.RecursionPick
import QSym.RecursionVariance

/-! Second moments of programs that read the recursion below their argument.
A composition reads the second moments of the results of its calls through
their masses, moments and second moments where it draws from a source that
reads no calls, or from one that reads the recursion so itself, through a
kernel whose masses do not depend on its point, whose moments are affine in
the weight of its point and whose second moments are quadratic in it. The
second moments of the unfolding at three point masses with the masses and
moments of the recursion and given second moments are then a recursion on
second moments that reads below the argument, whose solution, where it is
defined everywhere, has the second moments of the recursion. -/

namespace QSym.Recursion
open Distribution

variable {β γ δ : Type}

/-- A test quadratic in a defined weight integrates to the same combination of
the second moment, the moment and the mass. -/
theorem listIntegral_quadratic (l : List (γ × ℝ)) (w : γ → Option ℝ) (hw : ∀ x, ∃ r, w x = some r) (s2 s1 o : ℝ) :
    listIntegral l (fun a => Value.add (Value.mul (some s2) (square w a)) (Value.add (Value.mul (some s1) (w a)) (some o))) =
      Value.add (Value.mul (some s2) (listIntegral l (square w)))
        (Value.add (Value.mul (some s1) (listIntegral l w)) (Value.mul (some o) (listIntegral l (fun _ => some 1)))) := by
  induction l with
  | nil => simp [listIntegral_nil, Value.mul, Value.add]
  | cons p l ih =>
    rw [listIntegral_cons, listIntegral_cons, listIntegral_cons, listIntegral_cons, ih]
    obtain ⟨r, hr⟩ := hw p.1
    simp only [square, hr]
    cases listIntegral l (square w) <;> cases listIntegral l w <;> cases listIntegral l (fun _ => some 1) <;>
      simp [Value.add, Value.mul] <;> ring

/-- A quadratic test against a presentation that tests as finitely many
weighted points: the same combination of the second moment, the moment and
the mass. -/
theorem finitaryValue_quadratic {d : Option (D γ)} (hd : FinitaryValue d) (v : γ → Option ℝ)
    (hv : ∀ a, ∃ r, v a = some r) (s2 s1 o : ℝ) :
    d.bind (fun e => integrate e (fun a => Value.add (Value.mul (some s2) (square v a)) (Value.add (Value.mul (some s1) (v a)) (some o)))) =
      Value.add (Value.mul (some s2) (momentValue (square v) d))
        (Value.add (Value.mul (some s1) (momentValue v d)) (Value.mul (some o) (massValue d))) := by
  rw [moment_eq, moment_eq]
  cases d with
  | none => rfl
  | some e =>
    show integrate e _ = Value.add (Value.mul (some s2) (integrate e (square v)))
      (Value.add (Value.mul (some s1) (integrate e v)) (Value.mul (some o) (integrate e (fun _ => some 1))))
    rcases hd e rfl with ⟨l, hl⟩ | hn
    · rw [hl, hl, hl, hl]; exact listIntegral_quadratic l v hv s2 s1 o
    · rw [hn, hn, hn, hn]; rfl

theorem triples_finitary (p0 p1 p2 : β) (h : Option ℝ) (P : ℕ → Option (Fin 3 → ℝ)) (y : ℕ) :
    FinitaryValue (triples p0 p1 p2 h P y) := by
  unfold triples
  exact finitaryValue_add (finitaryValue_scale _ (finitaryValue_dirac _))
    (finitaryValue_add (finitaryValue_scale _ (finitaryValue_dirac _)) (finitaryValue_scale _ (finitaryValue_dirac _)))

theorem triples_pointed (p0 p1 p2 : β) (h : Option ℝ) (hh : h = some (1 / 2)) (P : ℕ → Option (Fin 3 → ℝ)) (y : ℕ) :
    ∀ e, triples p0 p1 p2 h P y = some e → Pointed e := fun e he => by
  subst hh
  cases hP : P y with
  | none => simp [triples, hP, scaleValue, addValue, Value.add, Value.mul, Tensor.getValue] at he
  | some q =>
    simp [triples, hP, scaleValue, addValue, diracValue, Value.add, Value.mul, Tensor.getValue] at he
    subst he
    rfl

theorem finitary_observe3 (w : β → Option ℝ) (hw : ∀ x, ∃ r, w x = some r) {d : Option (D β)}
    (hd : FinitaryValue d) :
    Tensor.getValue (observe3 w d) (some 0) = massValue d ∧ Tensor.getValue (observe3 w d) (some 1) = momentValue w d ∧
      Tensor.getValue (observe3 w d) (some 2) = momentValue (square w) d := by
  cases d with
  | none => exact ⟨rfl, rfl, rfl⟩
  | some e =>
    rcases hd e rfl with ⟨l, hl⟩ | hn
    · obtain ⟨m, hm⟩ := listIntegral_total l (fun _ => some 1) (fun _ => ⟨1, rfl⟩)
      obtain ⟨r, hr⟩ := listIntegral_total l w hw
      obtain ⟨q, hq⟩ := listIntegral_total l (square w) (square_some w hw)
      have hm' : massValue (some e) = some m := by show integrate e _ = _; rw [hl, hm]
      have hr' : momentValue w (some e) = some r := by rw [moment_eq]; show integrate e w = _; rw [hl, hr]
      have hq' : momentValue (square w) (some e) = some q := by
        rw [moment_eq]; show integrate e (square w) = _; rw [hl, hq]
      refine ⟨?_, ?_, ?_⟩ <;> simp [observe3, hm', hr', hq', Tensor.consValue, Tensor.nilValue, Tensor.getValue] <;> rfl
    · have hm' : massValue (some e) = none := hn _
      have hr' : momentValue w (some e) = none := by rw [moment_eq]; exact hn w
      have hq' : momentValue (square w) (some e) = none := by rw [moment_eq]; exact hn (square w)
      refine ⟨?_, ?_, ?_⟩ <;> simp [observe3, hm', hr', hq', Tensor.consValue, Tensor.getValue]

/-- The compositions of a program read the recursion through masses, moments
and second moments for the weight `u` of its results: their sources read no
calls, or read the recursion so themselves for a defined weight `v` of their
points and have a point at three point masses with any masses, moments and
second moments, and their kernels have one mass at all points there, moments
affine in the weight of the point and second moments quadratic in it. Its
calls are read with the weight `w` of the recursion. -/
def Pick.Quadratic (w : β → Option ℝ) (p0 p1 p2 : β) (h : Option ℝ) : {γ : Type} → (γ → Option ℝ) → Pick β γ → Prop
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
          (∀ P x e, p.eval (triples p0 p1 p2 h P) x = some e → Pointed e) ∧
          (∀ P x a b, massValue ((k a).eval (triples p0 p1 p2 h P) x) = massValue ((k b).eval (triples p0 p1 p2 h P) x)) ∧
          (∀ P x, ∃ s o, ∀ a, momentValue u ((k a).eval (triples p0 p1 p2 h P) x) = Value.add (Value.mul s (v a)) o) ∧
          (∀ P x, ∃ s2 s1 o, ∀ a, momentValue (square u) ((k a).eval (triples p0 p1 p2 h P) x) =
            Value.add (Value.mul s2 (square v a)) (Value.add (Value.mul s1 (v a)) o)))
  | _, u, .draw _ _ k => ∀ i, (k i).Quadratic w p0 p1 p2 h u
  | _, u, .sum _ k => ∀ i, (k i).Quadratic w p0 p1 p2 h u

/-- The mass, the moment and the second moment of a program at a recursion
whose values below the argument test as finitely many weighted points are
those at three point masses with the masses, moments and second moments of
the recursion, where those are defined. -/
theorem Pick.observe3_either (w : β → Option ℝ) (hw : ∀ x, ∃ r, w x = some r) (p0 p1 p2 : β)
    (hp0 : w p0 = some 0) (hp1 : w p1 = some 1) (hp2 : w p2 = some 2) (h : Option ℝ) (hh : h = some (1 / 2))
    {g : ℕ → Option (D β)} {x : ℕ} (hg : ∀ y, y < x → FinitaryValue (g y)) :
    ∀ {γ : Type} (u : γ → Option ℝ) (p : Pick β γ), p.Below x → p.Quadratic w p0 p1 p2 h u →
      (massValue (p.eval g x) = massValue (p.eval (triples p0 p1 p2 h (fun y => observe3 w (g y))) x) ∨
        massValue (p.eval (triples p0 p1 p2 h (fun y => observe3 w (g y))) x) = none) ∧
      (momentValue u (p.eval g x) = momentValue u (p.eval (triples p0 p1 p2 h (fun y => observe3 w (g y))) x) ∨
        momentValue u (p.eval (triples p0 p1 p2 h (fun y => observe3 w (g y))) x) = none) ∧
      (momentValue (square u) (p.eval g x) = momentValue (square u) (p.eval (triples p0 p1 p2 h (fun y => observe3 w (g y))) x) ∨
        momentValue (square u) (p.eval (triples p0 p1 p2 h (fun y => observe3 w (g y))) x) = none)
  | _, _, .dirac _, _, _ => ⟨.inl rfl, .inl rfl, .inl rfl⟩
  | _, u, .call a, hb, hu => by
    have hu : u = w := hu
    subst hu
    show (massValue ((a x).bind g) = massValue ((a x).bind _) ∨ _) ∧ (momentValue u ((a x).bind g) = momentValue u ((a x).bind _) ∨ _) ∧
      (momentValue (square u) ((a x).bind g) = momentValue (square u) ((a x).bind _) ∨ _)
    cases ha : a x with
    | none => exact ⟨.inl rfl, .inl rfl, .inl rfl⟩
    | some y =>
      have ho := finitary_observe3 u hw (hg y (hb y ha))
      refine ⟨.inl ?_, .inl ?_, .inl ?_⟩
      · show massValue (g y) = massValue (triples p0 p1 p2 h (fun y => observe3 u (g y)) y)
        rw [triples_mass p0 p1 p2 h hh, ho.1]
      · show momentValue u (g y) = momentValue u (triples p0 p1 p2 h (fun y => observe3 u (g y)) y)
        rw [triples_moment u p0 p1 p2 hp0 hp1 hp2 h hh, ho.2.1]
      · show momentValue (square u) (g y) = momentValue (square u) (triples p0 p1 p2 h (fun y => observe3 u (g y)) y)
        rw [triples_square u p0 p1 p2 hp0 hp1 hp2 h hh, ho.2.2]
  | _, _, .fail, _, _ => ⟨.inl rfl, .inl rfl, .inl rfl⟩
  | _, _, .zero, _, _ => ⟨.inl rfl, .inl rfl, .inl rfl⟩
  | _, u, .add p q, hb, hu => by
    obtain ⟨hpm, hpe, hps⟩ := Pick.observe3_either w hw p0 p1 p2 hp0 hp1 hp2 h hh hg u p hb.1 hu.1
    obtain ⟨hqm, hqe, hqs⟩ := Pick.observe3_either w hw p0 p1 p2 hp0 hp1 hp2 h hh hg u q hb.2 hu.2
    show (massValue (addValue _ _) = massValue (addValue _ _) ∨ massValue (addValue _ _) = none) ∧
      (momentValue u (addValue _ _) = momentValue u (addValue _ _) ∨ momentValue u (addValue _ _) = none) ∧
      (momentValue (square u) (addValue _ _) = momentValue (square u) (addValue _ _) ∨ momentValue (square u) (addValue _ _) = none)
    rw [mass_addValue, mass_addValue, moment_add, moment_add, moment_add, moment_add]
    exact ⟨either_add hpm hqm, either_add hpe hqe, either_add hps hqs⟩
  | _, u, .scale r p, hb, hu => by
    obtain ⟨hpm, hpe, hps⟩ := Pick.observe3_either w hw p0 p1 p2 hp0 hp1 hp2 h hh hg u p hb hu
    show (massValue (scaleValue _ _) = massValue (scaleValue _ _) ∨ massValue (scaleValue _ _) = none) ∧
      (momentValue u (scaleValue _ _) = momentValue u (scaleValue _ _) ∨ momentValue u (scaleValue _ _) = none) ∧
      (momentValue (square u) (scaleValue _ _) = momentValue (square u) (scaleValue _ _) ∨ momentValue (square u) (scaleValue _ _) = none)
    rw [mass_scaleValue, mass_scaleValue, moment_scale, moment_scale, moment_scale, moment_scale]
    exact ⟨either_mul (r x) hpm, either_mul (r x) hpe, either_mul (r x) hps⟩
  | _, u, .branch b p q, hb, hu => by
    obtain ⟨hp, hq⟩ := hb
    have e : ∀ (h : ℕ → Option (D β)), (Pick.branch b p q).eval h x =
        (b x).bind (fun t => if t then p.eval h x else q.eval h x) := fun _ => rfl
    rw [e, e]
    cases ht : b x with
    | none => exact ⟨.inl rfl, .inl rfl, .inl rfl⟩
    | some t =>
      cases t with
      | false => exact Pick.observe3_either w hw p0 p1 p2 hp0 hp1 hp2 h hh hg u q (hq ht) hu.2
      | true => exact Pick.observe3_either w hw p0 p1 p2 hp0 hp1 hp2 h hh hg u p (hp ht) hu.1
  | _, u, .bind (γ := σ) p k, hb, hu => by
    obtain ⟨hpb, hkb⟩ := hb
    obtain ⟨hku, hsrc⟩ := hu
    have hK := fun a => Pick.observe3_either w hw p0 p1 p2 hp0 hp1 hp2 h hh hg u (k a) (hkb a) (hku a)
    have hfin : FinitaryValue (p.eval g x) := Pick.eval_finitary hg p hpb
    have hfin' := Pick.eval_finitary (fun y _ => triples_finitary p0 p1 p2 h (fun y => observe3 w (g y)) y) p hpb
    show (massValue (bindValue _ _) = massValue (bindValue _ _) ∨ massValue (bindValue _ _) = none) ∧
      (momentValue u (bindValue _ _) = momentValue u (bindValue _ _) ∨ momentValue u (bindValue _ _) = none) ∧
      (momentValue (square u) (bindValue _ _) = momentValue (square u) (bindValue _ _) ∨
        momentValue (square u) (bindValue _ _) = none)
    rw [mass_bindValue, mass_bindValue, moment_bindValue u, moment_bindValue u, moment_bindValue (square u),
      moment_bindValue (square u)]
    rcases hsrc with hfix | ⟨v, hv, hpQ, hpt, hconst, haff, hquad⟩
    · rw [← hfix g (triples p0 p1 p2 h (fun y => observe3 w (g y))) x]
      cases hd : p.eval g x with
      | none => exact ⟨.inl rfl, .inl rfl, .inl rfl⟩
      | some e =>
        exact ⟨finitary_either (hfin e hd) _ _ (fun a => (hK a).1), finitary_either (hfin e hd) _ _ (fun a => (hK a).2.1),
          finitary_either (hfin e hd) _ _ (fun a => (hK a).2.2)⟩
    · obtain ⟨hpm, hpe, hps⟩ := Pick.observe3_either w hw p0 p1 p2 hp0 hp1 hp2 h hh hg v p hpb hpQ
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
      · -- The masses, as for the masses alone.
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
            have h1 : (fun a => massValue ((k a).eval (triples p0 p1 p2 h (fun y => observe3 w (g y))) x)) = fun _ => some c' :=
              funext fun a => (hC a).trans hc
            have h2 : (fun a => massValue ((k a).eval g x)) = fun _ => some c' := funext fun a => by
              rcases (hK a).1 with e | e
              · rw [e, hC a, hc]
              · rw [hC a, hc] at e; exact Option.noConfusion e
            rw [h1, h2, finitaryValue_const hfin c', finitaryValue_const hfin' c']
            exact either_mul (some c') hpm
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
            rw [h1, h2, finitaryValue_affine hfin v hv s o, finitaryValue_affine hfin' v hv s o]
            exact either_add (either_mul (some s) hpe) (either_mul (some o) hpm)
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
              rw [h1, h2, finitaryValue_quadratic hfin v hv s2 s1 o, finitaryValue_quadratic hfin' v hv s2 s1 o]
              exact either_add (either_mul (some s2) hps) (either_add (either_mul (some s1) hpe) (either_mul (some o) hpm))
  | τ, u, .draw t r k, hb, hu => by
    obtain ⟨⟨M, hM⟩, hkb⟩ := hb
    have e : ∀ (h : ℕ → Option (D β)), (Pick.draw t r k).eval h x =
        bindValue (drawSource t r x) (some fun a => (k a).eval h x) := fun _ => rfl
    rw [e, e, draw_terms, draw_terms, mass_sumNatValue, mass_sumNatValue, moment_sumNatValue, moment_sumNatValue,
      moment_sumNatValue, moment_sumNatValue]
    have hz : ∀ (K : ℕ → Option (D τ)) (obs : Option (D τ) → Option ℝ), obs zeroValue = some 0 →
        Summation.value norm (some fun n => obs ((t n x).bind
          (fun b => if b then scaleValue (r n x) (K n) else zeroValue))) =
        Summation.finite (Finset.range M) (fun n => obs ((t n x).bind
          (fun b => if b then scaleValue (r n x) (K n) else zeroValue))) := fun K obs h0 =>
      Summation.finite_support (norm : ℝ → ℝ) norm_zero (Finset.range M) _ (fun n hn => by
        rw [hM n (by simpa using hn)]; exact h0)
    rw [hz _ massValue rfl, hz _ massValue rfl, hz _ (momentValue u) rfl, hz _ (momentValue u) rfl,
      hz _ (momentValue (square u)) rfl, hz _ (momentValue (square u)) rfl]
    have hn := fun n (ht : t n x = some true) =>
      Pick.observe3_either w hw p0 p1 p2 hp0 hp1 hp2 h hh hg u (k n) (hkb n ht) (hu n)
    refine ⟨either_finite _ _ _ (fun n _ => ?_), either_finite _ _ _ (fun n _ => ?_), either_finite _ _ _ (fun n _ => ?_)⟩
    · cases ht : t n x with
      | none => exact .inl rfl
      | some b =>
        cases b with
        | false => exact .inl rfl
        | true =>
          show massValue (scaleValue _ _) = massValue (scaleValue _ _) ∨ massValue (scaleValue _ _) = none
          rw [mass_scaleValue, mass_scaleValue]
          exact either_mul (r n x) (hn n ht).1
    · cases ht : t n x with
      | none => exact .inl rfl
      | some b =>
        cases b with
        | false => exact .inl rfl
        | true =>
          show momentValue u (scaleValue _ _) = momentValue u (scaleValue _ _) ∨ momentValue u (scaleValue _ _) = none
          rw [moment_scale, moment_scale]
          exact either_mul (r n x) (hn n ht).2.1
    · cases ht : t n x with
      | none => exact .inl rfl
      | some b =>
        cases b with
        | false => exact .inl rfl
        | true =>
          show momentValue (square u) (scaleValue _ _) = momentValue (square u) (scaleValue _ _) ∨
            momentValue (square u) (scaleValue _ _) = none
          rw [moment_scale, moment_scale]
          exact either_mul (r n x) (hn n ht).2.2
  | τ, u, .sum t k, hb, hu => by
    obtain ⟨⟨M, hM⟩, hkb⟩ := hb
    have e : ∀ (h : ℕ → Option (D β)), (Pick.sum t k).eval h x =
        sumNatValue (some fun i => (t i x).bind (fun b => if b then (k i).eval h x else zeroValue)) := fun _ => rfl
    rw [e, e, mass_sumNatValue, mass_sumNatValue, moment_sumNatValue, moment_sumNatValue, moment_sumNatValue,
      moment_sumNatValue]
    have hz : ∀ (K : ℕ → Option (D τ)) (obs : Option (D τ) → Option ℝ), obs zeroValue = some 0 →
        Summation.value norm (some fun n => obs ((t n x).bind
          (fun b => if b then K n else zeroValue))) =
        Summation.finite (Finset.range M) (fun n => obs ((t n x).bind
          (fun b => if b then K n else zeroValue))) := fun K obs h0 =>
      Summation.finite_support (norm : ℝ → ℝ) norm_zero (Finset.range M) _ (fun n hn => by
        rw [hM n (by simpa using hn)]; exact h0)
    rw [hz _ massValue rfl, hz _ massValue rfl, hz _ (momentValue u) rfl, hz _ (momentValue u) rfl,
      hz _ (momentValue (square u)) rfl, hz _ (momentValue (square u)) rfl]
    have hn := fun n (ht : t n x = some true) =>
      Pick.observe3_either w hw p0 p1 p2 hp0 hp1 hp2 h hh hg u (k n) (hkb n ht) (hu n)
    refine ⟨either_finite _ _ _ (fun n _ => ?_), either_finite _ _ _ (fun n _ => ?_), either_finite _ _ _ (fun n _ => ?_)⟩
    · cases ht : t n x with
      | none => exact .inl rfl
      | some b =>
        cases b with
        | false => exact .inl rfl
        | true => exact (hn n ht).1
    · cases ht : t n x with
      | none => exact .inl rfl
      | some b =>
        cases b with
        | false => exact .inl rfl
        | true => exact (hn n ht).2.1
    · cases ht : t n x with
      | none => exact .inl rfl
      | some b =>
        cases b with
        | false => exact .inl rfl
        | true => exact (hn n ht).2.2

theorem triples_congr (p0 p1 p2 : β) (h : Option ℝ) (P P' : ℕ → Option (Fin 3 → ℝ)) (y : ℕ) (hP : P y = P' y) :
    triples p0 p1 p2 h P y = triples p0 p1 p2 h P' y := by
  unfold triples; rw [hP]

/-- The second moments of a recursion whose unfolding is a program that reads
it below its argument, and through masses, moments and second moments, are
the recursion on second moments whose rows are the second moments of its
unfolding at three point masses with the masses and moments of the recursion
and given second moments, where the solution of that recursion is defined
everywhere. -/
theorem fixed_pick_second (p : Pick β β) (F : (ℕ → Option (D β)) → Option (ℕ → Option (D β)))
    (hF : ∀ g, F g = some (fun x => p.eval g x)) (hB : ∀ x, p.Below x)
    (w : β → Option ℝ) (hw : ∀ x, ∃ r, w x = some r)
    (p0 p1 p2 : β) (hp0 : w p0 = some 0) (hp1 : w p1 = some 1) (hp2 : w p2 = some 2)
    (h : Option ℝ) (hh : h = some (1 / 2)) (hQ : p.Quadratic w p0 p1 p2 h w)
    (R : (ℕ → Option ℝ) → ℕ → Option ℝ)
    (hR : (some fun E => some fun x => momentValue (square w) ((F (triples p0 p1 p2 h (fun y =>
        Tensor.consValue (massValue ((fixedValue (some F)).bind (fun H => (some y).bind H)))
          (Tensor.consValue (momentValue w ((fixedValue (some F)).bind (fun H => (some y).bind H)))
            (Tensor.consValue (E y) Tensor.nilValue))))).bind (fun k => k x)) :
        Option ((ℕ → Option ℝ) → Option (ℕ → Option ℝ))) = some fun E => some fun x => R E x)
    (htot' : ∀ n, ((fixedValue (some fun E => some (R E))).bind (fun M => (some n).bind M)).isSome) (a : Option ℕ) :
    momentValue (square w) ((fixedValue (some F)).bind (fun H => a.bind H)) =
      (fixedValue (some fun E => some (R E))).bind (fun H => a.bind H) := by
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ, fixedValue (some fun E => some (R E)) = some Ψ := ⟨_, rfl⟩
  have htot : ∀ n, (Ψ n).isSome := fun n => by have h' := htot' n; rw [hΨ] at h'; exact h'
  obtain ⟨H, hfix, hH⟩ := fixed_pick p F hF hB
  -- The masses and moments of the recursion with given second moments.
  let Q : (ℕ → Option ℝ) → ℕ → Option (Fin 3 → ℝ) := fun E y =>
    Tensor.consValue (massValue (H y)) (Tensor.consValue (momentValue w (H y)) (Tensor.consValue (E y) Tensor.nilValue))
  have hrow : ∀ E x, R E x = momentValue (square w) (p.eval (triples p0 p1 p2 h (Q E)) x) := by
    intro E x
    have h' := congrFun (Option.some.inj (congrFun (Option.some.inj hR) E)) x
    rw [← h', hF, hfix]
    rfl
  have hRb : ∀ n (E E' : ℕ → Option ℝ), (∀ k, k < n → E k = E' k) → R E n = R E' n := by
    intro n E E' hE
    rw [hrow, hrow]
    refine congrArg (momentValue (square w)) (Pick.eval_below (fun y hy => triples_congr p0 p1 p2 h _ _ y ?_) p (hB n))
    show Tensor.consValue (massValue (H y)) (Tensor.consValue (momentValue w (H y)) (Tensor.consValue (E y) Tensor.nilValue)) =
      Tensor.consValue (massValue (H y)) (Tensor.consValue (momentValue w (H y)) (Tensor.consValue (E' y) Tensor.nilValue))
    rw [hE y hy]
  obtain ⟨S, hS⟩ := below_solution (fun E x => R E x) hRb
  have hΨS : fixedValue (some fun E => some (R E)) = some S :=
    fixed_below _ (fun E x => R E x) (fun _ => rfl) hRb S hS
  rw [hΨ] at hΨS
  obtain rfl : Ψ = S := Option.some.inj hΨS
  have hfinH := pick_finitary p hB H hH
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
        rw [Pick.eval_below (g' := triples p0 p1 p2 h (Q Ψ)) (fun y hy => triples_congr p0 p1 p2 h _ _ y (hobs y hy)) p (hB x),
          ← hrow]
        exact (hS x).symm
      rcases (Pick.observe3_either w hw p0 p1 p2 hp0 hp1 hp2 h hh (fun y _ => hfinH y) w p (hB x) hQ).2.2 with e | e
      · rw [hH x, e, hrw]
      · rw [hrw] at e
        have := htot x
        rw [e] at this
        exact absurd this (by simp)
  rw [hfix, hΨ]
  cases a with
  | none => rfl
  | some n => exact hsec n

/-! ## Certificates of programs whose second moments are read so -/

theorem Pick.quadratic_add {w : β → Option ℝ} {p0 p1 p2 : β} {h : Option ℝ} {u : γ → Option ℝ} {p q : Pick β γ}
    (hp : p.Quadratic w p0 p1 p2 h u) (hq : q.Quadratic w p0 p1 p2 h u) : (Pick.add p q).Quadratic w p0 p1 p2 h u :=
  ⟨hp, hq⟩

theorem Pick.quadratic_scale {w : β → Option ℝ} {p0 p1 p2 : β} {h : Option ℝ} {u : γ → Option ℝ} {r : ℕ → Option ℝ}
    {p : Pick β γ} (hp : p.Quadratic w p0 p1 p2 h u) : (Pick.scale r p).Quadratic w p0 p1 p2 h u := hp

theorem Pick.quadratic_branch {w : β → Option ℝ} {p0 p1 p2 : β} {h : Option ℝ} {u : γ → Option ℝ} {t : ℕ → Option Bool}
    {p q : Pick β γ} (hp : p.Quadratic w p0 p1 p2 h u) (hq : q.Quadratic w p0 p1 p2 h u) :
    (Pick.branch t p q).Quadratic w p0 p1 p2 h u := ⟨hp, hq⟩

theorem Pick.quadratic_bind_fixed {w : β → Option ℝ} {p0 p1 p2 : β} {h : Option ℝ} {u : δ → Option ℝ} {p : Pick β γ}
    {k : γ → Pick β δ} (hk : ∀ a, (k a).Quadratic w p0 p1 p2 h u) (hs : ∀ g g' x, p.eval g x = p.eval g' x) :
    (Pick.bind p k).Quadratic w p0 p1 p2 h u := ⟨hk, .inl hs⟩

theorem Pick.quadratic_draw {w : β → Option ℝ} {p0 p1 p2 : β} {h : Option ℝ} {u : γ → Option ℝ}
    {t : ℕ → ℕ → Option Bool} {r : ℕ → ℕ → Option ℝ} {k : ℕ → Pick β γ} (hk : ∀ i, (k i).Quadratic w p0 p1 p2 h u) :
    (Pick.draw t r k).Quadratic w p0 p1 p2 h u := hk

theorem Pick.quadratic_sum {w : β → Option ℝ} {p0 p1 p2 : β} {h : Option ℝ} {u : γ → Option ℝ}
    {t : ℕ → ℕ → Option Bool} {k : ℕ → Pick β γ} (hk : ∀ i, (k i).Quadratic w p0 p1 p2 h u) :
    (Pick.sum t k).Quadratic w p0 p1 p2 h u := hk

theorem Pick.call_pointed_triples (p0 p1 p2 : β) (h : Option ℝ) (hh : h = some (1 / 2)) (arg : ℕ → Option ℕ) :
    ∀ P x e, (Pick.call arg).eval (triples p0 p1 p2 h P) x = some e → Pointed e := fun P x e he => by
  change (arg x).bind (triples p0 p1 p2 h P) = some e at he
  cases ha : arg x with
  | none => rw [ha] at he; exact Option.noConfusion he
  | some y => rw [ha] at he; exact triples_pointed p0 p1 p2 h hh P y e he

/-- A composition of a call through a kernel whose masses do not depend on its
point, whose moments, compared at the points `p0` and `p1`, are affine in the
weight of its point, and whose second moments, compared at the points `p0`,
`p1` and `p2`, are quadratic in it. -/
theorem Pick.quadratic_bind_call {w : β → Option ℝ} {p0 p1 p2 : β} {h : Option ℝ} {u : δ → Option ℝ}
    (hw : ∀ a, ∃ r, w a = some r) (hh : h = some (1 / 2))
    (arg : ℕ → Option ℕ) {k : β → Pick β δ} (hk : ∀ a, (k a).Quadratic w p0 p1 p2 h u)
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
    (Pick.bind (Pick.call arg) k).Quadratic w p0 p1 p2 h u := by
  have hpt := Pick.call_pointed_triples p0 p1 p2 h hh arg
  subst hh
  refine ⟨hk, .inr ⟨w, hw, rfl, hpt, hm, fun P x => ?_, fun P x => ?_⟩⟩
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

end QSym.Recursion
