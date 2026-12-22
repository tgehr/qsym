import QSym.RecursionPickClosedMoment

/-! Masses of randomized recursions on the naturals whose rows draw from
distributions that read no call, of any support, before or beside their calls
below the argument (`PickC`), where the kernels of their calls call the
recursion too, as the two calls of a Fibonacci recursion with a geometric
waiting time drawn before them do.

As for the programs that draw naturals below their argument
(`fixed_pick_mass`), the masses of such a recursion are the solution of the
recursion on masses that its unfolding at the point masses at one value with
given masses is, where that solution is defined everywhere, or any total
solution that the rows give back. Its values need not be finitely many weighted
points: a constant test against any presentation is the constant times its
mass wherever that is defined. -/

namespace QSym.Recursion
open Distribution
open SummationStrict (value_either)

variable {β γ δ : Type}

/-- The compositions of a program with closed draws read the recursion through
masses: their sources read no calls, or have finitely many weighted points and
a point at the point masses at one value with any masses, and their kernels
have one mass at all points there. -/
def PickC.Uniform (c : β) : {γ : Type} → PickC β γ → Prop
  | _, .dirac _ => True
  | _, .call _ => True
  | _, .fail => True
  | _, .zero => True
  | _, .add p q => p.Uniform c ∧ q.Uniform c
  | _, .scale _ p => p.Uniform c
  | _, .branch _ p q => p.Uniform c ∧ q.Uniform c
  | _, .bind p k => p.Uniform c ∧ (∀ a, (k a).Uniform c) ∧
      ((∀ g g' x, p.eval g x = p.eval g' x) ∨
        ((∀ m x, FinitaryValue (p.eval (sections c m) x)) ∧
          (∀ m x e, p.eval (sections c m) x = some e → Pointed e) ∧
          ∀ m x a b, massValue ((k a).eval (sections c m) x) = massValue ((k b).eval (sections c m) x)))
  | _, .rbind p k => p.Uniform c ∧ (∀ a, (k a).Uniform c) ∧
      ((∀ g g' x, p.eval g x = p.eval g' x) ∨
        ((∀ m x, FinitaryValue (p.eval (sections c m) x)) ∧
          (∀ m x e, p.eval (sections c m) x = some e → Pointed e) ∧
          ∀ m x a b, massValue ((k a).eval (sections c m) x) = massValue ((k b).eval (sections c m) x)))
  | _, .draw _ _ k => ∀ i, (k i).Uniform c
  | _, .rdraw _ _ k => ∀ i, (k i).Uniform c
  | _, .sum _ k => ∀ i, (k i).Uniform c
  | _, .closed _ => True

/-- The step of `PickC.mass_either` at a composition, from those at its parts. -/
theorem PickC.mass_bind_step (c : β) (g : ℕ → Option (D β)) (x : ℕ) {σ γ : Type} (p : PickC β σ)
    (k : σ → PickC β γ)
    (hK : ∀ a, massValue ((k a).eval g x) = massValue ((k a).eval (sections c (fun y => massValue (g y))) x) ∨
        massValue ((k a).eval (sections c (fun y => massValue (g y))) x) = none)
    (hP : massValue (p.eval g x) = massValue (p.eval (sections c (fun y => massValue (g y))) x) ∨
        massValue (p.eval (sections c (fun y => massValue (g y))) x) = none)
    (hsrc : ((∀ g g' x, p.eval g x = p.eval g' x) ∨
      ((∀ m x, FinitaryValue (p.eval (sections c m) x)) ∧
        (∀ m x e, p.eval (sections c m) x = some e → Pointed e) ∧
        ∀ m x a b, massValue ((k a).eval (sections c m) x) = massValue ((k b).eval (sections c m) x)))) :
    massValue (bindValue (p.eval g x) (some fun a => (k a).eval g x)) = massValue (bindValue (p.eval (sections c (fun y => massValue (g y))) x) (some fun a => (k a).eval (sections c (fun y => massValue (g y))) x)) ∨
      massValue (bindValue (p.eval (sections c (fun y => massValue (g y))) x) (some fun a => (k a).eval (sections c (fun y => massValue (g y))) x)) = none := by
  rw [mass_bindValue, mass_bindValue]
  rcases hsrc with hfix | ⟨hfinS, hpt, hconst⟩
  · rw [← hfix g (sections c (fun y => massValue (g y))) x]
    exact bind_either _ _ _ hK
  · -- A source that reads calls: the kernels have one mass at all points.
    have hfin' := hfinS (fun y => massValue (g y)) x
    have hpm := hP
    rcases isEmpty_or_nonempty σ with hγ | hne
    · -- No points: the kernels are not read, and the integrals are masses.
      have hone : ∀ (F : σ → Option ℝ), F = fun _ => some 1 := fun F => funext fun a => (hγ.false a).elim
      rw [hone (fun a => massValue ((k a).eval g x)), hone (fun a => massValue ((k a).eval _ x))]
      exact hpm
    · -- One mass of the kernels at all points.
      obtain ⟨a₀⟩ := hne
      have hC : ∀ a, massValue ((k a).eval (sections c (fun y => massValue (g y))) x) =
          massValue ((k a₀).eval (sections c (fun y => massValue (g y))) x) :=
        fun a => hconst (fun y => massValue (g y)) x a a₀
      cases hc : massValue ((k a₀).eval (sections c (fun y => massValue (g y))) x) with
      | none =>
        right
        cases hd' : p.eval (sections c (fun y => massValue (g y))) x with
        | none => rfl
        | some e' =>
          show integrate e' _ = none
          have : (fun a => massValue ((k a).eval (sections c (fun y => massValue (g y))) x)) = fun _ => none :=
            funext fun a => (hC a).trans hc
          rw [this]
          exact hpt _ x e' hd'
      | some c' =>
        have h1 : (fun a => massValue ((k a).eval (sections c (fun y => massValue (g y))) x)) = fun _ => some c' :=
          funext fun a => (hC a).trans hc
        have h2 : (fun a => massValue ((k a).eval g x)) = fun _ => some c' := funext fun a => by
          rcases hK a with e | e
          · rw [e, hC a, hc]
          · rw [hC a, hc] at e
            exact Option.noConfusion e
        rw [h1, h2, finitaryValue_const hfin' c']
        exact either_trans (const_either _ c') (either_mul (some c') hpm)

/-- The mass of a program with closed draws at any recursion is its mass at the
point masses at one value with the masses of the recursion, where that is
defined. -/
theorem PickC.mass_either (c : β) (g : ℕ → Option (D β)) (x : ℕ) :
    ∀ {γ : Type} (p : PickC β γ), p.Uniform c →
      massValue (p.eval g x) = massValue (p.eval (sections c (fun y => massValue (g y))) x) ∨
        massValue (p.eval (sections c (fun y => massValue (g y))) x) = none
  | _, .dirac _, _ => .inl rfl
  | _, .call a, _ => by
    left
    show massValue ((a x).bind g) = massValue ((a x).bind (sections c (fun y => massValue (g y))))
    cases a x with
    | none => rfl
    | some y => exact (sections_mass c (fun y => massValue (g y)) y).symm
  | _, .fail, _ => .inl rfl
  | _, .zero, _ => .inl rfl
  | _, .add p q, hu => by
    show massValue (addValue _ _) = massValue (addValue _ _) ∨ massValue (addValue _ _) = none
    rw [mass_addValue, mass_addValue]
    exact either_add (PickC.mass_either c g x p hu.1) (PickC.mass_either c g x q hu.2)
  | _, .scale r p, hu => by
    show massValue (scaleValue _ _) = massValue (scaleValue _ _) ∨ massValue (scaleValue _ _) = none
    rw [mass_scaleValue, mass_scaleValue]
    exact either_mul (r x) (PickC.mass_either c g x p hu)
  | _, .branch b p q, hu => by
    show massValue ((b x).bind _) = massValue ((b x).bind _) ∨ massValue ((b x).bind _) = none
    cases ht : b x with
    | none => exact .inl rfl
    | some t =>
      cases t with
      | false => exact PickC.mass_either c g x q hu.2
      | true => exact PickC.mass_either c g x p hu.1
  | _, .bind (γ := σ) p k, hu => by
    obtain ⟨hpu, hku, hsrc⟩ := hu
    exact PickC.mass_bind_step c g x p k (fun a => PickC.mass_either c g x (k a) (hku a))
      (PickC.mass_either c g x p hpu) hsrc
  | _, .rbind (γ := σ) p k, hu => by
    obtain ⟨hpu, hku, hsrc⟩ := hu
    have hb := PickC.mass_bind_step c g x p k (fun a => PickC.mass_either c g x (k a) (hku a))
      (PickC.mass_either c g x p hpu) hsrc
    show massValue (GraphFibre.realBindValue _ _) = massValue (GraphFibre.realBindValue _ _) ∨
      massValue (GraphFibre.realBindValue _ _) = none
    rw [PickC.realBind_mass, PickC.realBind_mass]
    exact hb
  | τ, .draw t r k, hu => by
    show massValue (bindValue (drawSource t r x) _) = massValue (bindValue (drawSource t r x) _) ∨
      massValue (bindValue (drawSource t r x) _) = none
    rw [draw_terms, draw_terms, mass_sumNatValue, mass_sumNatValue]
    refine value_either _ _ (fun n => ?_)
    cases ht : t n x with
    | none => exact .inl rfl
    | some b =>
      cases b with
      | false => exact .inl rfl
      | true =>
        show massValue (scaleValue _ _) = massValue (scaleValue _ _) ∨ massValue (scaleValue _ _) = none
        rw [mass_scaleValue, mass_scaleValue]
        exact either_mul (r n x) (PickC.mass_either c g x (k n) (hu n))
  | _, .rdraw t r k, hu => by
    show massValue (GraphFibre.realBindValue (drawSource t r x) _) = massValue (GraphFibre.realBindValue (drawSource t r x) _) ∨
      massValue (GraphFibre.realBindValue (drawSource t r x) _) = none
    rw [PickC.realDraw_terms, PickC.realDraw_terms, mass_sumNatValue, mass_sumNatValue]
    refine value_either _ _ (fun n => ?_)
    cases ht : t n x with
    | none => exact .inl rfl
    | some b =>
      cases b with
      | false => exact .inl rfl
      | true =>
        show massValue (scaleValue _ _) = massValue (scaleValue _ _) ∨ massValue (scaleValue _ _) = none
        rw [mass_scaleValue, mass_scaleValue]
        exact either_mul (r n x) (PickC.mass_either c g x (k n) (hu n))
  | τ, .sum t k, hu => by
    show massValue (sumNatValue _) = massValue (sumNatValue _) ∨ massValue (sumNatValue _) = none
    rw [mass_sumNatValue, mass_sumNatValue]
    refine value_either _ _ (fun n => ?_)
    cases ht : t n x with
    | none => exact .inl rfl
    | some b =>
      cases b with
      | false => exact .inl rfl
      | true => exact PickC.mass_either c g x (k n) (hu n)
  | _, .closed _, _ => .inl rfl

/-- The masses of a recursion whose unfolding is a program with closed draws
that reads it below its argument, and through masses, are the recursion on
masses that the unfolding at the point masses at one value with given masses
is, where the solution of that recursion is defined everywhere. -/
theorem fixed_pickC_mass (p : PickC β β) (F : (ℕ → Option (D β)) → Option (ℕ → Option (D β)))
    (hF : ∀ g, F g = some (fun x => p.eval g x)) (hR : ∀ x, p.Reads x) (c : β) (hp : p.Uniform c)
    (E : (ℕ → Option ℝ) → ℕ → Option ℝ)
    (hE : (some fun m => some fun x => massValue ((F (sections c m)).bind (fun k => k x)) :
        Option ((ℕ → Option ℝ) → Option (ℕ → Option ℝ))) = some fun m => some fun x => E m x)
    (htot' : ∀ n, ((fixedValue (some fun m => some (E m))).bind (fun M => (some n).bind M)).isSome) (a : Option ℕ) :
    massValue ((fixedValue (some F)).bind (fun H => a.bind H)) =
      (fixedValue (some fun m => some (E m))).bind (fun H => a.bind H) := by
  obtain ⟨M, hM⟩ : ∃ M, fixedValue (some fun m => some (E m)) = some M := ⟨_, rfl⟩
  have htot : ∀ n, (M n).isSome := fun n => by have h := htot' n; rw [hM] at h; exact h
  obtain ⟨H, hfix, hH⟩ := fixed_pickC p F hF hR
  have hrow : ∀ m x, E m x = massValue (p.eval (sections c m) x) := by
    intro m x
    have h := congrFun (Option.some.inj (congrFun (Option.some.inj hE) m)) x
    rw [← h, hF]; rfl
  have hEb : ∀ n (m m' : ℕ → Option ℝ), (∀ k, k < n → m k = m' k) → E m n = E m' n := by
    intro n m m' h
    rw [hrow, hrow]
    exact congrArg massValue (PickC.eval_reads (fun y hy => by unfold sections; rw [h y hy]) p (hR n))
  obtain ⟨h, hh⟩ := below_solution (fun m x => E m x) hEb
  have hMh : fixedValue (some fun m => some (E m)) = some h :=
    fixed_below _ (fun m x => E m x) (fun _ => rfl) hEb h hh
  rw [hM] at hMh
  obtain rfl : M = h := Option.some.inj hMh
  have hmass : ∀ x, massValue (H x) = M x := by
    intro x
    induction x using Nat.strong_induction_on with
    | _ x ih =>
      have hrw : massValue (p.eval (sections c (fun y => massValue (H y))) x) = M x := by
        rw [← hrow, hEb x _ M (fun k hk => ih k hk)]
        exact (hh x).symm
      rcases PickC.mass_either c H x p hp with e | e
      · rw [hH x, e, hrw]
      · rw [hrw] at e
        have := htot x
        rw [e] at this
        exact absurd this (by simp)
  rw [hfix, hM]
  cases a with
  | none => rfl
  | some n => exact hmass n

/-- The masses of such a recursion are any total solution of its recursion on
masses, as that recursion reads below the argument: one at which the rows of
the masses give the solution back. -/
theorem fixed_pickC_mass_solution (p : PickC β β) (F : (ℕ → Option (D β)) → Option (ℕ → Option (D β)))
    (hF : ∀ g, F g = some (fun x => p.eval g x)) (hR : ∀ x, p.Reads x) (c : β) (hp : p.Uniform c)
    (E : (ℕ → Option ℝ) → ℕ → Option ℝ)
    (hE : (some fun m => some fun x => massValue ((F (sections c m)).bind (fun k => k x)) :
        Option ((ℕ → Option ℝ) → Option (ℕ → Option ℝ))) = some fun m => some fun x => E m x)
    (C : ℕ → Option ℝ) (hc : (some fun x => E C x : Option (ℕ → Option ℝ)) = some C)
    (hC : ∀ n, (C n).isSome) (a : Option ℕ) :
    massValue ((fixedValue (some F)).bind (fun H => a.bind H)) = (some C).bind (fun H => a.bind H) := by
  have hrow : ∀ m x, E m x = massValue (p.eval (sections c m) x) := by
    intro m x
    have h := congrFun (Option.some.inj (congrFun (Option.some.inj hE) m)) x
    rw [← h, hF]; rfl
  have hEb : ∀ n (m m' : ℕ → Option ℝ), (∀ k, k < n → m k = m' k) → E m n = E m' n := by
    intro n m m' h
    rw [hrow, hrow]
    exact congrArg massValue (PickC.eval_reads (fun y hy => by unfold sections; rw [h y hy]) p (hR n))
  have hfixC : fixedValue (some fun m => some (E m)) = some C :=
    fixed_below _ (fun m x => E m x) (fun _ => rfl) hEb C (fun x => (congrFun (Option.some.inj hc) x).symm)
  have h := fixed_pickC_mass p F hF hR c hp E hE (fun n => by rw [hfixC]; exact hC n) a
  rw [h, hfixC]

/-! ## Certificates of programs with closed draws whose masses are read so -/

theorem PickC.call_finitary_sections (c : β) (arg : ℕ → Option ℕ) :
    ∀ m x, FinitaryValue ((PickC.call arg).eval (sections c m) x) := fun m x => by
  show FinitaryValue ((arg x).bind (sections c m))
  cases arg x with
  | none => exact finitaryValue_none
  | some y => exact sections_finitary c m y

theorem PickC.call_pointed (c : β) (arg : ℕ → Option ℕ) :
    ∀ m x e, (PickC.call arg).eval (sections c m) x = some e → Pointed e := fun m x e h => by
  change (arg x).bind (sections c m) = some e at h
  cases ha : arg x with
  | none => rw [ha] at h; exact Option.noConfusion h
  | some y => rw [ha] at h; exact sections_pointed c m y e h

theorem PickC.uniform_add {c : β} {p q : PickC β γ} (hp : p.Uniform c) (hq : q.Uniform c) :
    (PickC.add p q).Uniform c := ⟨hp, hq⟩

theorem PickC.uniform_scale {c : β} {r : ℕ → Option ℝ} {p : PickC β γ} (hp : p.Uniform c) :
    (PickC.scale r p).Uniform c := hp

theorem PickC.uniform_branch {c : β} {t : ℕ → Option Bool} {p q : PickC β γ} (hp : p.Uniform c)
    (hq : q.Uniform c) : (PickC.branch t p q).Uniform c := ⟨hp, hq⟩

theorem PickC.uniform_bind_fixed {c : β} {p : PickC β γ} {k : γ → PickC β δ} (hp : p.Uniform c)
    (hk : ∀ a, (k a).Uniform c) (hs : ∀ g g' x, p.eval g x = p.eval g' x) : (PickC.bind p k).Uniform c :=
  ⟨hp, hk, .inl hs⟩

theorem PickC.uniform_bind_call {c : β} (arg : ℕ → Option ℕ) {k : β → PickC β δ} (hk : ∀ a, (k a).Uniform c)
    (hm : ∀ m x a b, massValue ((k a).eval (sections c m) x) = massValue ((k b).eval (sections c m) x)) :
    (PickC.bind (PickC.call arg) k).Uniform c :=
  ⟨trivial, hk, .inr ⟨PickC.call_finitary_sections c arg, PickC.call_pointed c arg, hm⟩⟩

theorem PickC.uniform_draw {c : β} {t : ℕ → ℕ → Option Bool} {r : ℕ → ℕ → Option ℝ} {k : ℕ → PickC β γ}
    (hk : ∀ i, (k i).Uniform c) : (PickC.draw t r k).Uniform c := hk

theorem PickC.uniform_sum {c : β} {t : ℕ → ℕ → Option Bool} {k : ℕ → PickC β γ}
    (hk : ∀ i, (k i).Uniform c) : (PickC.sum t k).Uniform c := hk

theorem PickC.uniform_rbind_fixed {c : β} {p : PickC β γ} {k : γ → PickC β ℝ} (hp : p.Uniform c)
    (hk : ∀ a, (k a).Uniform c) (hs : ∀ g g' x, p.eval g x = p.eval g' x) : (PickC.rbind p k).Uniform c :=
  ⟨hp, hk, .inl hs⟩

theorem PickC.uniform_rbind_call {c : β} (arg : ℕ → Option ℕ) {k : β → PickC β ℝ} (hk : ∀ a, (k a).Uniform c)
    (hm : ∀ m x a b, massValue ((k a).eval (sections c m) x) = massValue ((k b).eval (sections c m) x)) :
    (PickC.rbind (PickC.call arg) k).Uniform c :=
  ⟨trivial, hk, .inr ⟨PickC.call_finitary_sections c arg, PickC.call_pointed c arg, hm⟩⟩

theorem PickC.uniform_rdraw {c : β} {t : ℕ → ℕ → Option Bool} {r : ℕ → ℕ → Option ℝ} {k : ℕ → PickC β ℝ}
    (hk : ∀ i, (k i).Uniform c) : (PickC.rdraw t r k).Uniform c := hk

end QSym.Recursion
