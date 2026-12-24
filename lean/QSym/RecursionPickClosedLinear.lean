import QSym.RecursionPickClosedMoment

/-! Moments of randomized recursions on the naturals with closed draws (`PickC`) for a
weight that the kernels of their calls multiply, as the generating function of a sum of
independent draws, whose weight z^x a kernel that adds a draw t to its point x multiplies
by the mean of z^t. They are the solution of the recursion on moments whose rows are the
moments of the unfolding at the point masses at one point of weight one with given
moments, where that solution is defined everywhere. -/

namespace QSym.Recursion
open Distribution
open SummationStrict (value_either)

variable {β γ δ : Type}

/-- A multiple of a test against any value: the multiple of its moment, where that is
defined. -/
theorem multiple_either (d : Option (D γ)) (v : γ → Option ℝ) (s : ℝ) :
    d.bind (fun e => integrate e (fun a => Value.mul (some s) (v a))) = Value.mul (some s) (momentValue v d) ∨
      Value.mul (some s) (momentValue v d) = none := by
  rw [moment_eq]
  cases d with
  | none => exact .inl rfl
  | some e =>
    show integrate e _ = Value.mul (some s) (integrate e v) ∨ Value.mul (some s) (integrate e v) = none
    by_cases hv : Value.Defined (integrate e v)
    · exact .inl (integrate_scale_defined v s e hv)
    · right; rw [undefined_none hv]; rfl

private theorem listIntegral_multiple (l : List (γ × ℝ)) (v : γ → Option ℝ) (s : ℝ) :
    listIntegral l (fun a => Value.mul (some s) (v a)) = Value.mul (some s) (listIntegral l v) := by
  induction l with
  | nil => simp [listIntegral, Value.mul]
  | cons p l ih =>
    rw [listIntegral_cons, listIntegral_cons, ih]
    cases v p.1 <;> cases listIntegral l v <;> simp [Value.add, Value.mul]
    ring

/-- Against a presentation that tests as finitely many weighted points it is that. -/
theorem finitaryValue_multiple {d : Option (D γ)} (hd : FinitaryValue d) (v : γ → Option ℝ) (s : ℝ) :
    d.bind (fun e => integrate e (fun a => Value.mul (some s) (v a))) = Value.mul (some s) (momentValue v d) := by
  rw [moment_eq]
  cases d with
  | none => rfl
  | some e =>
    show integrate e _ = Value.mul (some s) (integrate e v)
    rcases hd e rfl with ⟨l, hl⟩ | hn
    · rw [hl, hl]; exact listIntegral_multiple l v s
    · rw [hn, hn]; rfl

/-- The compositions of a program with closed draws read the recursion through its moments
for the weight `w`: their sources read no calls, or each is read with a weight `v` through a
kernel that multiplies it by one factor, at the point masses at `c` with any moments, where
its values are finitely many weighted points. -/
def PickC.Linear (w : β → Option ℝ) (c : β) : {γ : Type} → (γ → Option ℝ) → PickC β γ → Prop
  | _, _, .dirac _ => True
  | _, u, .call _ => u = w
  | _, _, .fail => True
  | _, _, .zero => True
  | _, u, .add p q => p.Linear w c u ∧ q.Linear w c u
  | _, u, .scale _ p => p.Linear w c u
  | _, u, .branch _ p q => p.Linear w c u ∧ q.Linear w c u
  | _, u, .bind (γ := σ) p k => (∀ a, (k a).Linear w c u) ∧
      ((∀ g g' x, p.eval g x = p.eval g' x) ∨
        ∃ v : σ → Option ℝ, (∀ a, ∃ r, v a = some r) ∧ p.Linear w c v ∧
          (∀ E x, FinitaryValue (p.eval (sections c E) x)) ∧
          (∀ E x e, p.eval (sections c E) x = some e → Pointed e) ∧
          (∀ E x, ∃ s, ∀ a, momentValue u ((k a).eval (sections c E) x) = Value.mul s (v a)))
  | _, u, .rbind (γ := σ) p k => (∀ y, ∃ r, u y = some r) ∧ (∀ a, (k a).Linear w c u) ∧
      ((∀ g g' x, p.eval g x = p.eval g' x) ∨
        ∃ v : σ → Option ℝ, (∀ a, ∃ r, v a = some r) ∧ p.Linear w c v ∧
          (∀ E x, FinitaryValue (p.eval (sections c E) x)) ∧
          (∀ E x e, p.eval (sections c E) x = some e → Pointed e) ∧
          (∀ E x, ∃ s, ∀ a, momentValue u ((k a).eval (sections c E) x) = Value.mul s (v a)))
  | _, u, .draw _ _ k => ∀ i, (k i).Linear w c u
  | _, u, .rdraw _ _ k => ∀ i, (k i).Linear w c u
  | _, u, .sum _ k => ∀ i, (k i).Linear w c u
  | _, _, .closed _ => True

/-- The step of `PickC.moment_either` at a composition, from those at its parts. -/
theorem PickC.moment_bind_step (w : β → Option ℝ) (c : β) (g : ℕ → Option (D β)) (x : ℕ)
    {σ γ : Type} (u : γ → Option ℝ) (p : PickC β σ) (k : σ → PickC β γ)
    (hK : ∀ a, momentValue u ((k a).eval g x) = momentValue u ((k a).eval (sections c (fun y => momentValue w (g y))) x) ∨
        momentValue u ((k a).eval (sections c (fun y => momentValue w (g y))) x) = none)
    (hP : ∀ v : σ → Option ℝ, p.Linear w c v →
      (momentValue v (p.eval g x) = momentValue v (p.eval (sections c (fun y => momentValue w (g y))) x) ∨
        momentValue v (p.eval (sections c (fun y => momentValue w (g y))) x) = none))
    (hsrc : ((∀ g g' x, p.eval g x = p.eval g' x) ∨
      ∃ v : σ → Option ℝ, (∀ a, ∃ r, v a = some r) ∧ p.Linear w c v ∧
        (∀ E x, FinitaryValue (p.eval (sections c E) x)) ∧
        (∀ E x e, p.eval (sections c E) x = some e → Pointed e) ∧
        (∀ E x, ∃ s, ∀ a, momentValue u ((k a).eval (sections c E) x) = Value.mul s (v a)))) :
    momentValue u (bindValue (p.eval g x) (some fun a => (k a).eval g x)) =
        momentValue u (bindValue (p.eval (sections c (fun y => momentValue w (g y))) x) (some fun a => (k a).eval (sections c (fun y => momentValue w (g y))) x)) ∨
      momentValue u (bindValue (p.eval (sections c (fun y => momentValue w (g y))) x) (some fun a => (k a).eval (sections c (fun y => momentValue w (g y))) x)) = none := by
  rw [moment_bindValue, moment_bindValue]
  rcases hsrc with hfix | ⟨v, hv, hpA, hfinP, hpt, hlin⟩
  · rw [← hfix g (sections c (fun y => momentValue w (g y))) x]
    exact bind_either _ _ _ hK
  · obtain ⟨s, hs⟩ := hlin (fun y => momentValue w (g y)) x
    cases s with
    | none =>
      right
      cases hd : p.eval (sections c (fun y => momentValue w (g y))) x with
      | none => rfl
      | some e =>
        show integrate e _ = none
        rw [show (fun a => momentValue u ((k a).eval (sections c (fun y => momentValue w (g y))) x)) = fun _ => none from
          funext fun a => by rw [hs a]; rfl]
        exact hpt _ x e hd
    | some s =>
      have h1 : (fun a => momentValue u ((k a).eval (sections c (fun y => momentValue w (g y))) x)) = fun a => Value.mul (some s) (v a) := funext hs
      have h2 : (fun a => momentValue u ((k a).eval g x)) = fun a => Value.mul (some s) (v a) := funext fun a => by
        rcases hK a with e | e
        · rw [e, hs a]
        · rw [hs a] at e
          obtain ⟨r, hr⟩ := hv a
          rw [hr] at e
          exact Option.noConfusion e
      rw [h1, h2, finitaryValue_multiple (hfinP _ x) v s]
      exact either_trans (multiple_either _ v s) (either_mul (some s) (hP v hpA))

/-- The moment of a program with closed draws at any recursion is that at the point masses at
`c` with the moments of the recursion, where that is defined. -/
theorem PickC.moment_either (w : β → Option ℝ) (c : β) (hc : w c = some 1) (g : ℕ → Option (D β)) (x : ℕ) :
    ∀ {γ : Type} (u : γ → Option ℝ) (p : PickC β γ), p.Linear w c u →
      (momentValue u (p.eval g x) = momentValue u (p.eval (sections c (fun y => momentValue w (g y))) x) ∨
        momentValue u (p.eval (sections c (fun y => momentValue w (g y))) x) = none)
  | _, _, .dirac _, _ => .inl rfl
  | _, u, .call a, hu => by
    have hu : u = w := hu
    subst hu
    left
    show momentValue u ((a x).bind g) = momentValue u ((a x).bind (sections c (fun y => momentValue u (g y))))
    cases a x with
    | none => rfl
    | some y =>
      show momentValue u (g y) = momentValue u (scaleValue (momentValue u (g y)) (diracValue (some c)))
      rw [moment_scale, moment_dirac, hc]
      cases momentValue u (g y) <;> simp [Value.mul]
  | _, _, .fail, _ => .inl rfl
  | _, _, .zero, _ => .inl rfl
  | _, u, .add p q, hu => by
    show momentValue u (addValue _ _) = momentValue u (addValue _ _) ∨ momentValue u (addValue _ _) = none
    rw [moment_add, moment_add]
    exact either_add (PickC.moment_either w c hc g x u p hu.1) (PickC.moment_either w c hc g x u q hu.2)
  | _, u, .scale r p, hu => by
    show momentValue u (scaleValue _ _) = momentValue u (scaleValue _ _) ∨ momentValue u (scaleValue _ _) = none
    rw [moment_scale, moment_scale]
    exact either_mul (r x) (PickC.moment_either w c hc g x u p hu)
  | _, u, .branch b p q, hu => by
    have e : ∀ (h : ℕ → Option (D β)), (PickC.branch b p q).eval h x =
        (b x).bind (fun t => if t then p.eval h x else q.eval h x) := fun _ => rfl
    rw [e, e]
    cases ht : b x with
    | none => exact .inl rfl
    | some t =>
      cases t with
      | false => exact PickC.moment_either w c hc g x u q hu.2
      | true => exact PickC.moment_either w c hc g x u p hu.1
  | _, u, .bind (γ := σ) p k, hu => by
    obtain ⟨hku, hsrc⟩ := hu
    exact PickC.moment_bind_step w c g x u p k
      (fun a => PickC.moment_either w c hc g x u (k a) (hku a)) (fun v hv => PickC.moment_either w c hc g x v p hv) hsrc
  | _, u, .rbind (γ := σ) p k, hu => by
    obtain ⟨htot, hku, hsrc⟩ := hu
    show momentValue u (GraphFibre.realBindValue _ _) = momentValue u (GraphFibre.realBindValue _ _) ∨
      momentValue u (GraphFibre.realBindValue _ _) = none
    rw [PickC.realBind_moment htot, PickC.realBind_moment htot]
    exact PickC.moment_bind_step w c g x u p k
      (fun a => PickC.moment_either w c hc g x u (k a) (hku a)) (fun v hv => PickC.moment_either w c hc g x v p hv) hsrc
  | τ, u, .draw t r k, hu => by
    have e : ∀ (h : ℕ → Option (D β)), (PickC.draw t r k).eval h x =
        bindValue (drawSource t r x) (some fun a => (k a).eval h x) := fun _ => rfl
    rw [e, e, draw_terms, draw_terms, moment_sumNatValue, moment_sumNatValue]
    refine value_either _ _ (fun n => ?_)
    cases ht : t n x with
    | none => exact .inl rfl
    | some b =>
      cases b with
      | false => exact .inl rfl
      | true =>
        show momentValue u (scaleValue _ _) = momentValue u (scaleValue _ _) ∨ momentValue u (scaleValue _ _) = none
        rw [moment_scale, moment_scale]
        exact either_mul (r n x) (PickC.moment_either w c hc g x u (k n) (hu n))
  | _, u, .rdraw t r k, hu => by
    have e : ∀ (h : ℕ → Option (D β)), (PickC.rdraw t r k).eval h x =
        GraphFibre.realBindValue (drawSource t r x) (some fun a => (k a).eval h x) := fun _ => rfl
    rw [e, e, PickC.realDraw_terms, PickC.realDraw_terms, moment_sumNatValue, moment_sumNatValue]
    refine value_either _ _ (fun n => ?_)
    cases ht : t n x with
    | none => exact .inl rfl
    | some b =>
      cases b with
      | false => exact .inl rfl
      | true =>
        show momentValue u (scaleValue _ _) = momentValue u (scaleValue _ _) ∨ momentValue u (scaleValue _ _) = none
        rw [moment_scale, moment_scale]
        exact either_mul (r n x) (PickC.moment_either w c hc g x u (k n) (hu n))
  | τ, u, .sum t k, hu => by
    have e : ∀ (h : ℕ → Option (D β)), (PickC.sum t k).eval h x =
        sumNatValue (some fun i => (t i x).bind (fun b => if b then (k i).eval h x else zeroValue)) := fun _ => rfl
    rw [e, e, moment_sumNatValue, moment_sumNatValue]
    refine value_either _ _ (fun n => ?_)
    cases ht : t n x with
    | none => exact .inl rfl
    | some b =>
      cases b with
      | false => exact .inl rfl
      | true => exact PickC.moment_either w c hc g x u (k n) (hu n)
  | _, _, .closed _, _ => .inl rfl

/-- The moments of a recursion whose unfolding is a program with closed draws that reads it
below its argument, for a weight that the kernels of its calls multiply, are the recursion on
moments whose rows are the moments of its unfolding at the point masses at a point of weight
one with given moments, where the solution of that recursion is defined everywhere. -/
theorem fixed_pickC_linear (p : PickC β β) (F : (ℕ → Option (D β)) → Option (ℕ → Option (D β)))
    (hF : ∀ g, F g = some (fun x => p.eval g x)) (hR : ∀ x, p.Reads x)
    (w : β → Option ℝ) (_hw : ∀ x, ∃ r, w x = some r) (c : β) (hc : w c = some 1) (hA : p.Linear w c w)
    (R : (ℕ → Option ℝ) → ℕ → Option ℝ)
    (hRow : (some fun E => some fun x => momentValue w ((F (fun y => scaleValue (E y) (diracValue (some c)))).bind (fun k => k x)) :
        Option ((ℕ → Option ℝ) → Option (ℕ → Option ℝ))) = some fun E => some fun x => R E x)
    (htot' : ∀ n, ((fixedValue (some fun E => some (R E))).bind (fun M => (some n).bind M)).isSome)
    (a : Option ℕ) :
    momentValue w ((fixedValue (some F)).bind (fun H => a.bind H)) =
      (fixedValue (some fun E => some (R E))).bind (fun H => a.bind H) := by
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ, fixedValue (some fun E => some (R E)) = some Ψ := ⟨_, rfl⟩
  have htot : ∀ n, (Ψ n).isSome := fun n => by have h := htot' n; rw [hΨ] at h; exact h
  obtain ⟨H, hfix, hH⟩ := fixed_pickC p F hF hR
  have hrow : ∀ E x, R E x = momentValue w (p.eval (sections c E) x) := by
    intro E x
    have h := congrFun (Option.some.inj (congrFun (Option.some.inj hRow) E)) x
    rw [← h, hF]
    rfl
  have hRb : ∀ n (E E' : ℕ → Option ℝ), (∀ k, k < n → E k = E' k) → R E n = R E' n := by
    intro n E E' h
    rw [hrow, hrow]
    exact congrArg (momentValue w) (PickC.eval_reads (fun y hy => by show scaleValue (E y) _ = scaleValue (E' y) _; rw [h y hy]) p (hR n))
  obtain ⟨h, hh⟩ := below_solution (fun E x => R E x) hRb
  have hΨh : fixedValue (some fun E => some (R E)) = some h :=
    fixed_below _ (fun E x => R E x) (fun _ => rfl) hRb h hh
  rw [hΨ] at hΨh
  obtain rfl : Ψ = h := Option.some.inj hΨh
  have hmom : ∀ x, momentValue w (H x) = Ψ x := by
    intro x
    induction x using Nat.strong_induction_on with
    | _ x ih =>
      have hrw : momentValue w (p.eval (sections c (fun y => momentValue w (H y))) x) = Ψ x := by
        rw [PickC.eval_reads (g' := sections c Ψ) (fun y hy => by show scaleValue (momentValue w (H y)) _ = scaleValue (Ψ y) _; rw [ih y hy]) p (hR x),
          ← hrow]
        exact (hh x).symm
      rcases PickC.moment_either w c hc H x w p hA with e | e
      · rw [hH x, e, hrw]
      · rw [hrw] at e
        have := htot x
        rw [e] at this
        exact absurd this (by simp)
  rw [hfix, hΨ]
  cases a with
  | none => rfl
  | some n => exact hmom n

/-! ## Certificates of such programs -/

theorem PickC.linear_add {w : β → Option ℝ} {c : β} {u : γ → Option ℝ} {p q : PickC β γ}
    (hp : p.Linear w c u) (hq : q.Linear w c u) : (PickC.add p q).Linear w c u := ⟨hp, hq⟩
theorem PickC.linear_scale {w : β → Option ℝ} {c : β} {u : γ → Option ℝ} {r : ℕ → Option ℝ} {p : PickC β γ}
    (hp : p.Linear w c u) : (PickC.scale r p).Linear w c u := hp
theorem PickC.linear_branch {w : β → Option ℝ} {c : β} {u : γ → Option ℝ} {t : ℕ → Option Bool} {p q : PickC β γ}
    (hp : p.Linear w c u) (hq : q.Linear w c u) : (PickC.branch t p q).Linear w c u := ⟨hp, hq⟩
theorem PickC.linear_bind_fixed {w : β → Option ℝ} {c : β} {u : δ → Option ℝ} {p : PickC β γ} {k : γ → PickC β δ}
    (hk : ∀ a, (k a).Linear w c u) (hs : ∀ g g' x, p.eval g x = p.eval g' x) : (PickC.bind p k).Linear w c u := ⟨hk, .inl hs⟩
theorem PickC.linear_rbind_fixed {w : β → Option ℝ} {c : β} {u : ℝ → Option ℝ} {p : PickC β γ} {k : γ → PickC β ℝ}
    (hu : ∀ y, ∃ r, u y = some r) (hk : ∀ a, (k a).Linear w c u) (hs : ∀ g g' x, p.eval g x = p.eval g' x) :
    (PickC.rbind p k).Linear w c u := ⟨hu, hk, .inl hs⟩
theorem PickC.linear_draw {w : β → Option ℝ} {c : β} {u : γ → Option ℝ} {t : ℕ → ℕ → Option Bool} {r : ℕ → ℕ → Option ℝ}
    {k : ℕ → PickC β γ} (hk : ∀ i, (k i).Linear w c u) : (PickC.draw t r k).Linear w c u := hk
theorem PickC.linear_rdraw {w : β → Option ℝ} {c : β} {u : ℝ → Option ℝ} {t : ℕ → ℕ → Option Bool} {r : ℕ → ℕ → Option ℝ}
    {k : ℕ → PickC β ℝ} (hk : ∀ i, (k i).Linear w c u) : (PickC.rdraw t r k).Linear w c u := hk
theorem PickC.linear_sum {w : β → Option ℝ} {c : β} {u : γ → Option ℝ} {t : ℕ → ℕ → Option Bool} {k : ℕ → PickC β γ}
    (hk : ∀ i, (k i).Linear w c u) : (PickC.sum t k).Linear w c u := hk

/-- A composition of a call through a kernel whose moment at each point is the weight of the
point times its moment at the point `c` of weight one. -/
theorem PickC.linear_bind_call {w : β → Option ℝ} {c : β} {u : δ → Option ℝ}
    (hw : ∀ a, ∃ r, w a = some r) (arg : ℕ → Option ℕ) {k : β → PickC β δ} (hk : ∀ a, (k a).Linear w c u)
    (ha : ∀ E x a, momentValue u ((k a).eval (sections c E) x) =
      Value.mul (w a) (momentValue u ((k c).eval (sections c E) x))) :
    (PickC.bind (PickC.call arg) k).Linear w c u := by
  refine ⟨hk, .inr ⟨w, hw, rfl, fun E x => ?_, fun E x e h => ?_, fun E x => ⟨momentValue u ((k c).eval (sections c E) x), fun a => ?_⟩⟩⟩
  · show FinitaryValue ((arg x).bind (sections c E))
    cases arg x with
    | none => exact finitaryValue_none
    | some y => exact sections_finitary c E y
  · change (arg x).bind (sections c E) = some e at h
    cases ha : arg x with
    | none => rw [ha] at h; exact Option.noConfusion h
    | some y => rw [ha] at h; exact sections_pointed c E y e h
  · rw [ha E x a]
    cases w a <;> cases momentValue u ((k c).eval (sections c E) x) <;> simp [Value.mul, mul_comm]

/-- The same with results on the real line, against a weight defined everywhere. -/
theorem PickC.linear_rbind_call {w : ℝ → Option ℝ} {c : ℝ} (hw : ∀ a, ∃ r, w a = some r) (arg : ℕ → Option ℕ)
    {k : ℝ → PickC ℝ ℝ} (hk : ∀ a, (k a).Linear w c w)
    (ha : ∀ E x a, momentValue w ((k a).eval (sections c E) x) = Value.mul (w a) (momentValue w ((k c).eval (sections c E) x))) :
    (PickC.rbind (PickC.call arg) k).Linear w c w := ⟨hw, PickC.linear_bind_call hw arg hk ha⟩

end QSym.Recursion
