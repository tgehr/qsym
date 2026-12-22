import QSym.RecursionMoment

/-! Moments of draws under a weight that the kernels of their calls multiply,
as a kernel that adds a draw t to its point x multiplies the power z^x by the
mean of z^t. The moment of a composition of a call is then that of the call
times the moment of the kernel at a point of weight one, so that the moments
of the unfolding read the results of the calls through their moments alone:
they are the recursion on moments whose rows are the moments of the unfolding
at the point masses at that point with given moments. -/

namespace QSym.Recursion
open Distribution

variable {α β γ δ : Type}

theorem sections_moment (w : β → Option ℝ) (c : β) (hc : w c = some 1) (m : α → Option ℝ) (y : α) :
    momentValue w (sections c m y) = m y := by
  show momentValue w (scaleValue (m y) (diracValue (some c))) = m y
  rw [moment_scale, moment_dirac, hc]
  cases m y <;> simp [Value.mul]

/-- A composition with a finite combination of point masses through a kernel
that multiplies the weight of its point by one factor has the moment of the
source times this factor. -/
theorem moment_bind_linear (w : δ → Option ℝ) (v : γ → Option ℝ) (hv : ∀ a, ∃ r, v a = some r)
    {d : D γ} (hd : Atoms d) (K : γ → Option (D δ)) (s : Option ℝ)
    (h : ∀ a, momentValue w (K a) = Value.mul s (v a)) :
    momentValue w (Distribution.bind d K) = Value.mul s (momentValue v (some d)) := by
  have h' := moment_bind_affine w v hv hd K s (some 0) (fun a => by
    rw [h a]; cases Value.mul s (v a) <;> simp [Value.add])
  rw [h']
  obtain ⟨m, hm⟩ := atoms_mass hd
  rw [hm]
  cases Value.mul s (momentValue v (some d)) <;> simp [Value.add, Value.mul]

/-- The compositions of a draw read the recursion through its moments for the
weight `w`: their sources read no calls, or each is a call through a kernel
that multiplies the weight of its point by one factor, at the point masses at
`c` with any moments. -/
def Draw.Linear (w : β → Option ℝ) (c : β) : {γ : Type} → (γ → Option ℝ) → Draw α β γ → Prop
  | _, _, .dirac _ => True
  | _, _, .const _ _ => True
  | _, u, .call _ => u = w
  | _, _, .fail => True
  | _, u, .add p q => p.Linear w c u ∧ q.Linear w c u
  | _, u, .scale _ p => p.Linear w c u
  | _, u, .branch _ p q => p.Linear w c u ∧ q.Linear w c u
  | _, u, .bind (γ := γ) p k => (∀ a, (k a).Linear w c u) ∧
      ((∀ g g' x, p.eval g x = p.eval g' x) ∨
        ∃ (v : γ → Option ℝ) (arg : α → Option α), (∀ a, ∃ r, v a = some r) ∧
          (∀ g x, momentValue v (p.eval g x) = momentValue w ((arg x).bind g)) ∧
          (∀ E x, ∃ s, ∀ a, momentValue u ((k a).eval (sections c E) x) = Value.mul s (v a)))

theorem Draw.linear_add {w : β → Option ℝ} {c : β} {u : γ → Option ℝ} {p q : Draw α β γ}
    (hp : p.Linear w c u) (hq : q.Linear w c u) : (Draw.add p q).Linear w c u := by
  show p.Linear w c u ∧ q.Linear w c u
  exact ⟨hp, hq⟩

theorem Draw.linear_scale {w : β → Option ℝ} {c : β} {u : γ → Option ℝ} {r : α → Option ℝ}
    {p : Draw α β γ} (hp : p.Linear w c u) : (Draw.scale r p).Linear w c u := hp

theorem Draw.linear_branch {w : β → Option ℝ} {c : β} {u : γ → Option ℝ} {t : α → Option Bool}
    {p q : Draw α β γ} (hp : p.Linear w c u) (hq : q.Linear w c u) :
    (Draw.branch t p q).Linear w c u := by
  show p.Linear w c u ∧ q.Linear w c u
  exact ⟨hp, hq⟩

theorem Draw.linear_bind_fixed {w : β → Option ℝ} {c : β} {u : δ → Option ℝ} {p : Draw α β γ}
    {k : γ → Draw α β δ} (hk : ∀ a, (k a).Linear w c u) (hs : ∀ g g' x, p.eval g x = p.eval g' x) :
    (Draw.bind p k).Linear w c u := by
  show (∀ a, (k a).Linear w c u) ∧ _
  exact ⟨hk, .inl hs⟩

/-- A composition of a call through a kernel whose moment at each point is the
weight of the point times its moment at the point `c` of weight one. -/
theorem Draw.linear_bind_call {w : β → Option ℝ} {c : β} {u : δ → Option ℝ}
    (hw : ∀ a, ∃ r, w a = some r) {arg : α → Option α} {k : β → Draw α β δ} (hk : ∀ a, (k a).Linear w c u)
    (ha : ∀ E x a, momentValue u ((k a).eval (sections c E) x) =
      Value.mul (w a) (momentValue u ((k c).eval (sections c E) x))) :
    (Draw.bind (.call arg) k).Linear w c u := by
  show (∀ a, (k a).Linear w c u) ∧ _
  refine ⟨hk, .inr ⟨w, arg, hw, fun g x => rfl, fun E x => ⟨momentValue u ((k c).eval (sections c E) x), fun a => ?_⟩⟩⟩
  rw [ha E x a]
  cases w a <;> cases momentValue u ((k c).eval (sections c E) x) <;> simp [Value.mul, mul_comm]

/-- Moments that a weight multiplies are so on equal presentations. -/
theorem linear_congr {u : δ → Option ℝ} {A A' C C' : Option (D δ)} {r : Option ℝ}
    (ha : A = A') (hc : C = C') (h : momentValue u A = Value.mul r (momentValue u C)) :
    momentValue u A' = Value.mul r (momentValue u C') := by
  subst ha hc; exact h

/-- The moment of such a draw reads the results of the calls through their
moments only. -/
theorem linear_local (w : β → Option ℝ) (hw : ∀ x, ∃ r, w x = some r) (c : β) (hc : w c = some 1)
    {g g' : α → Option (D β)} (hg : ∀ y, AtomsValue (g y)) (hg' : ∀ y, AtomsValue (g' y))
    (he : ∀ y, momentValue w (g y) = momentValue w (g' y)) (x : α) :
    ∀ {γ : Type} (u : γ → Option ℝ) (p : Draw α β γ), p.Linear w c u →
      momentValue u (p.eval g x) = momentValue u (p.eval g' x)
  | _, _, .dirac _, _ => rfl
  | _, _, .const _ _, _ => rfl
  | _, u, .call a, hu => by
    have hu : u = w := hu
    subst hu
    show momentValue u ((a x).bind g) = momentValue u ((a x).bind g')
    cases a x with
    | none => rfl
    | some y => exact he y
  | _, _, .fail, _ => rfl
  | _, u, .add p q, hpq => by
    obtain ⟨hp, hq⟩ : p.Linear w c u ∧ q.Linear w c u := hpq
    show momentValue u (addValue _ _) = momentValue u (addValue _ _)
    rw [moment_add, moment_add, linear_local w hw c hc hg hg' he x u p hp, linear_local w hw c hc hg hg' he x u q hq]
  | _, u, .scale r p, hp => by
    have hp : p.Linear w c u := hp
    show momentValue u (scaleValue _ _) = momentValue u (scaleValue _ _)
    rw [moment_scale, moment_scale, linear_local w hw c hc hg hg' he x u p hp]
  | _, u, .branch t p q, hpq => by
    obtain ⟨hp, hq⟩ : p.Linear w c u ∧ q.Linear w c u := hpq
    show momentValue u ((t x).bind _) = momentValue u ((t x).bind _)
    cases t x with
    | none => rfl
    | some b =>
      cases b
      · exact linear_local w hw c hc hg hg' he x u q hq
      · exact linear_local w hw c hc hg hg' he x u p hp
  | _, u, .bind (γ := γ) p k, hpk => by
    obtain ⟨hk, hsrc⟩ := hpk
    show momentValue u (bindValue (p.eval g x) _) = momentValue u (bindValue (p.eval g' x) _)
    rcases hsrc with hfix | ⟨v, arg, hv, hsource, hlin⟩
    · rw [← hfix g g' x]
      cases h1 : p.eval g x with
      | none => rfl
      | some d => exact moment_bind_congr u (atoms_eval g hg x p d h1) (fun a => linear_local w hw c hc hg hg' he x u (k a) (hk a))
    · -- A call: its kernel reads the results at the point masses at `c` with
      -- the moments of the results.
      let E : α → Option ℝ := fun y => momentValue w (g y)
      obtain ⟨s, hs⟩ := hlin E x
      have hK : ∀ (h : α → Option (D β)), (∀ y, AtomsValue (h y)) → (∀ y, E y = momentValue w (h y)) → ∀ a,
          momentValue u ((k a).eval h x) = Value.mul s (v a) := fun h hh hE a => by
        rw [linear_local w hw c hc hh (sections_atoms c E) (fun y => by rw [sections_moment w c hc, hE y]) x u (k a) (hk a)]
        exact hs a
      have hse : momentValue v (p.eval g x) = momentValue v (p.eval g' x) := by
        rw [hsource g x, hsource g' x]; cases arg x with
        | none => rfl
        | some y => exact he y
      cases h1 : p.eval g x with
      | none =>
        cases h2 : p.eval g' x with
        | none => rfl
        | some d' =>
          obtain ⟨r, hr⟩ := atoms_moment v hv (atoms_eval g' hg' x p d' h2)
          rw [h1, h2, hr] at hse
          exact Option.noConfusion hse
      | some d =>
        have ad := atoms_eval g hg x p d h1
        cases h2 : p.eval g' x with
        | none =>
          obtain ⟨r, hr⟩ := atoms_moment v hv ad
          rw [h1, h2, hr] at hse
          exact Option.noConfusion hse
        | some d' =>
          have ad' := atoms_eval g' hg' x p d' h2
          rw [h1, h2] at hse
          show momentValue u (Distribution.bind d _) = momentValue u (Distribution.bind d' _)
          rw [moment_bind_linear u v hv ad _ s (hK g hg (fun _ => rfl)), moment_bind_linear u v hv ad' _ s (hK g' hg' he), hse]

/-- The moments of a recursion that draws, for a weight that the kernels of
its calls multiply, are the recursion on moments whose rows are the moments of
its unfolding at the point masses at a point of weight one with given
moments. -/
theorem fixed_draw_linear (p : Draw α β β) (F : (α → Option (D β)) → Option (α → Option (D β)))
    (hF : ∀ g, (∀ y, AtomsValue (g y)) → F g = some (fun x => p.eval g x)) (w : β → Option ℝ)
    (hw : ∀ x, ∃ r, w x = some r) (c : β) (hc : w c = some 1) (hp : p.Linear w c w)
    (R : (α → Option ℝ) → α → Option ℝ)
    (hR : (some fun E => some fun x => momentValue w ((F (fun y => scaleValue (E y) (diracValue (some c)))).bind (fun k => k x)) :
        Option ((α → Option ℝ) → Option (α → Option ℝ))) = some fun E => some fun x => R E x)
    (a : Option α) :
    momentValue w ((fixedValue (some F)).bind (fun H => a.bind H)) =
      (fixedValue (some fun E => some (R E))).bind (fun H => a.bind H) := by
  have hstep : ∀ n, iterate F (n+1) = fun x => p.eval (iterate F n) x := draw_step p F hF
  have hrow : ∀ E x, R E x = momentValue w (p.eval (sections c E) x) := by
    intro E x
    have h' : (some fun x => R E x : Option (α → Option ℝ)) =
        some fun x => momentValue w ((F (sections c E)).bind (fun k => k x)) := by
      have := congrFun (Option.some.inj hR) E
      exact this.symm
    have hx := congrFun (Option.some.inj h') x
    rw [hx, hF _ (sections_atoms c E)]
    rfl
  have hiter : ∀ n, iterate (fun E => some (R E)) n = fun x => momentValue w (iterate F n x) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      funext x
      show (some (R (iterate (fun E => some (R E)) n))).bind (fun k => k x) = momentValue w (iterate F (n+1) x)
      rw [ih, Option.some_bind, hrow, hstep n]
      exact linear_local w hw c hc (sections_atoms c _) (draw_iterates p F hF n).1
        (fun y => sections_moment w c hc _ y) x w p hp
  have hfix : fixedValue (some fun E => some (R E)) =
      (fixedValue (some F)).map (fun H x => momentValue w (H x)) := by
    show some (fun x => settle (fun n => iterate (fun E => some (R E)) n x)) =
      some (fun x => momentValue w (settle (fun n => iterate F n x)))
    refine congrArg some (funext fun x => ?_)
    have h : (fun n => iterate (fun E => some (R E)) n x) = fun n => momentValue w (iterate F n x) :=
      funext fun n => congrFun (hiter n) x
    rw [h]
    exact settle_observe (momentValue w) rfl _ (draw_keeps p F hF x)
  rw [hfix]
  cases fixedValue (some F) with
  | none => rfl
  | some H => cases a <;> rfl

end QSym.Recursion
