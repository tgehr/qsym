import QSym.RecursionDraw
import QSym.Tensor

/-! First moments of draws. The integral of a weight against a finite
combination of point masses is a finite sum, so that it adds over sums and
scales over scalings. A composition reads the results of its calls through
their masses and their moments where it draws from a source that reads no
calls, or from a call through a kernel whose masses do not depend on its
point and whose moments are affine in the weight of its point. The moments of
the unfolding at two point masses with the masses of the recursion and given
moments are then a recursion on moments, whose fixed point has the moments of
the recursion. -/

namespace QSym.Recursion
open Distribution

variable {α β γ δ : Type}

/-- The integral of a weight against a presentation, as `massD(weightD(w, d))`
reads it. -/
noncomputable def momentValue (w : β → Option ℝ) (d : Option (D β)) : Option ℝ :=
  massValue (weightValue (some w) d)

theorem moment_dirac (w : β → Option ℝ) (x : β) : momentValue w (diracValue (some x)) = w x := by
  show massValue (weightValue (some w) (diracValue (some x))) = w x
  rw [mass_weight_diracValue]; rfl

theorem moment_none (w : β → Option ℝ) : momentValue w none = none := rfl

theorem moment_add (w : β → Option ℝ) (P Q : Option (D β)) :
    momentValue w (addValue P Q) = Value.add (momentValue w P) (momentValue w Q) := by
  cases P with
  | none => rfl
  | some p =>
    cases Q with
    | none =>
      show none = Value.add _ none
      cases momentValue w (some p) <;> rfl
    | some q =>
      show massValue (weight w (.add p q)) = Value.add (massValue (weight w p)) (massValue (weight w q))
      exact mass_addValue _ _

theorem moment_scale (w : β → Option ℝ) (r : Option ℝ) (P : Option (D β)) :
    momentValue w (scaleValue r P) = Value.mul r (momentValue w P) := by
  cases r with
  | none => cases P <;> rfl
  | some s =>
    cases P with
    | none => rfl
    | some p =>
      show massValue (weight w (.scale s p)) = Value.mul (some s) (massValue (weight w p))
      exact mass_scaleValue _ _

theorem atoms_moment (w : β → Option ℝ) (hw : ∀ x, ∃ r, w x = some r) {d : D β} (hd : Atoms d) :
    ∃ r, momentValue w (some d) = some r := by
  induction hd with
  | dirac x =>
    obtain ⟨r, hr⟩ := hw x
    exact ⟨r, by rw [show some (Presentation.dirac x) = diracValue (some x) from rfl, moment_dirac, hr]⟩
  | add _ _ ia ib =>
    obtain ⟨u, hu⟩ := ia
    obtain ⟨v, hv⟩ := ib
    exact ⟨u + v, by
      show momentValue w (addValue (some _) (some _)) = _
      rw [moment_add, hu, hv]; rfl⟩
  | scale r _ ih =>
    obtain ⟨u, hu⟩ := ih
    exact ⟨r * u, by
      show momentValue w (scaleValue (some r) (some _)) = _
      rw [moment_scale, hu]; rfl⟩

/-- A composition with a finite combination of point masses has the moments
that its kernel gives it. -/
theorem moment_bind_congr (w : δ → Option ℝ) {d : D γ} (hd : Atoms d) {K K' : γ → Option (D δ)}
    (h : ∀ a, momentValue w (K a) = momentValue w (K' a)) :
    momentValue w (Distribution.bind d K) = momentValue w (Distribution.bind d K') := by
  induction hd with
  | dirac x => exact h x
  | add _ _ ia ib =>
    show momentValue w (addValue _ _) = momentValue w (addValue _ _)
    rw [moment_add, moment_add, ia, ib]
  | scale r _ ih =>
    show momentValue w (scaleValue _ _) = momentValue w (scaleValue _ _)
    rw [moment_scale, moment_scale, ih]

/-- A composition with a finite combination of point masses through a kernel
whose moments are affine in the weight of its point has the moments of the
source and its masses, combined so. -/
theorem moment_bind_affine (w : δ → Option ℝ) (v : γ → Option ℝ) (hv : ∀ a, ∃ r, v a = some r)
    {d : D γ} (hd : Atoms d) (K : γ → Option (D δ)) (s o : Option ℝ)
    (h : ∀ a, momentValue w (K a) = Value.add (Value.mul s (v a)) o) :
    momentValue w (Distribution.bind d K) =
      Value.add (Value.mul s (momentValue v (some d))) (Value.mul o (massValue (some d))) := by
  induction hd with
  | dirac x =>
    show momentValue w (K x) = Value.add (Value.mul s (momentValue v (diracValue (some x))))
      (Value.mul o (massValue (diracValue (some x))))
    rw [h x, moment_dirac, mass_dirac]
    cases s <;> cases o <;> cases v x <;> simp [Value.add, Value.mul]
  | add ha hb ia ib =>
    show momentValue w (addValue _ _) = Value.add (Value.mul s (momentValue v (addValue (some _) (some _))))
      (Value.mul o (massValue (addValue (some _) (some _))))
    rw [moment_add, ia, ib, moment_add, mass_addValue]
    obtain ⟨m1, hm1⟩ := atoms_mass ha
    obtain ⟨m2, hm2⟩ := atoms_mass hb
    obtain ⟨e1, he1⟩ := atoms_moment v hv ha
    obtain ⟨e2, he2⟩ := atoms_moment v hv hb
    rw [hm1, hm2, he1, he2]
    cases s <;> cases o <;> simp [Value.add, Value.mul] <;> ring
  | scale r ha ih =>
    show momentValue w (scaleValue _ _) = Value.add (Value.mul s (momentValue v (scaleValue (some r) (some _))))
      (Value.mul o (massValue (scaleValue (some r) (some _))))
    rw [moment_scale, ih, moment_scale, mass_scaleValue]
    obtain ⟨m1, hm1⟩ := atoms_mass ha
    obtain ⟨e1, he1⟩ := atoms_moment v hv ha
    rw [hm1, he1]
    cases s <;> cases o <;> simp [Value.add, Value.mul] <;> ring

/-- Two point masses at points whose weights are 0 and 1, with given masses
and moments. -/
noncomputable def pairs (p0 p1 : β) (P : α → Option (Fin 2 → ℝ)) (y : α) : Option (D β) :=
  addValue (scaleValue (Value.add (Tensor.getValue (P y) (some 0))
        (Value.mul (some ((-1 : ℤ) : ℝ)) (Tensor.getValue (P y) (some 1))))
      (diracValue (some p0)))
    (scaleValue (Tensor.getValue (P y) (some 1)) (diracValue (some p1)))

theorem pairs_atoms (p0 p1 : β) (P : α → Option (Fin 2 → ℝ)) (y : α) : AtomsValue (pairs p0 p1 P y) := by
  intro e he
  cases h : P y with
  | none => simp [pairs, h, scaleValue, addValue, Value.add, Value.mul, Tensor.getValue] at he
  | some q =>
    simp [pairs, h, scaleValue, addValue, diracValue, Value.add, Value.mul, Tensor.getValue] at he
    subst he
    exact .add (.scale _ (.dirac p0)) (.scale _ (.dirac p1))

theorem pairs_mass (p0 p1 : β) (P : α → Option (Fin 2 → ℝ)) (y : α) :
    massValue (pairs p0 p1 P y) = Tensor.getValue (P y) (some 0) := by
  unfold pairs
  rw [mass_addValue, mass_scaleValue, mass_scaleValue, mass_dirac, mass_dirac]
  cases P y with
  | none => rfl
  | some q => simp [Value.add, Value.mul, Tensor.getValue]

theorem pairs_moment (w : β → Option ℝ) (p0 p1 : β) (hp0 : w p0 = some 0) (hp1 : w p1 = some 1)
    (P : α → Option (Fin 2 → ℝ)) (y : α) : momentValue w (pairs p0 p1 P y) = Tensor.getValue (P y) (some 1) := by
  unfold pairs
  rw [moment_add, moment_scale, moment_scale, moment_dirac, moment_dirac, hp0, hp1]
  cases P y with
  | none => rfl
  | some q => simp [Value.add, Value.mul, Tensor.getValue]

/-- The mass and the moment of a presentation. -/
noncomputable def observe (w : β → Option ℝ) (d : Option (D β)) : Option (Fin 2 → ℝ) :=
  Tensor.consValue (massValue d) (Tensor.consValue (momentValue w d) Tensor.nilValue)

theorem observe_parts (w : β → Option ℝ) (hw : ∀ x, ∃ r, w x = some r) {d : Option (D β)} (hd : AtomsValue d) :
    Tensor.getValue (observe w d) (some 0) = massValue d ∧ Tensor.getValue (observe w d) (some 1) = momentValue w d := by
  cases d with
  | none => exact ⟨rfl, rfl⟩
  | some e =>
    obtain ⟨m, hm⟩ := atoms_mass (hd e rfl)
    obtain ⟨r, hr⟩ := atoms_moment w hw (hd e rfl)
    simp [observe, hm, hr, Tensor.consValue, Tensor.nilValue, Tensor.getValue]
    rfl

/-- The compositions of a draw read the recursion through masses and moments
for the weight `u` of its results: their sources read no calls, or each is a
call through a kernel whose masses do not depend on its point and whose
moments are affine in the weight of its point, at two point masses with any
masses and moments. Its calls are read with the weight `w` of the recursion. -/
def Draw.Affine (w : β → Option ℝ) (p0 p1 : β) : {γ : Type} → (γ → Option ℝ) → Draw α β γ → Prop
  | _, _, .dirac _ => True
  | _, _, .const _ _ => True
  | _, u, .call _ => u = w
  | _, _, .fail => True
  | _, u, .add p q => p.Affine w p0 p1 u ∧ q.Affine w p0 p1 u
  | _, u, .scale _ p => p.Affine w p0 p1 u
  | _, u, .branch _ p q => p.Affine w p0 p1 u ∧ q.Affine w p0 p1 u
  | _, u, .bind (γ := γ) p k => (∀ a, (k a).Affine w p0 p1 u) ∧
      ((∀ g g' x, p.eval g x = p.eval g' x) ∨
        ∃ (v : γ → Option ℝ) (arg : α → Option α), (∀ a, ∃ r, v a = some r) ∧
          (∀ g x, massValue (p.eval g x) = massValue ((arg x).bind g) ∧
            momentValue v (p.eval g x) = momentValue w ((arg x).bind g)) ∧
          (∀ P x a b, massValue ((k a).eval (pairs p0 p1 P) x) = massValue ((k b).eval (pairs p0 p1 P) x)) ∧
          (∀ P x, ∃ s o, ∀ a, momentValue u ((k a).eval (pairs p0 p1 P) x) = Value.add (Value.mul s (v a)) o))

theorem Draw.affine_add {w : β → Option ℝ} {p0 p1 : β} {u : γ → Option ℝ} {p q : Draw α β γ}
    (hp : p.Affine w p0 p1 u) (hq : q.Affine w p0 p1 u) : (Draw.add p q).Affine w p0 p1 u := by
  show p.Affine w p0 p1 u ∧ q.Affine w p0 p1 u
  exact ⟨hp, hq⟩

theorem Draw.affine_scale {w : β → Option ℝ} {p0 p1 : β} {u : γ → Option ℝ} {r : α → Option ℝ}
    {p : Draw α β γ} (hp : p.Affine w p0 p1 u) : (Draw.scale r p).Affine w p0 p1 u := hp

theorem Draw.affine_branch {w : β → Option ℝ} {p0 p1 : β} {u : γ → Option ℝ} {t : α → Option Bool}
    {p q : Draw α β γ} (hp : p.Affine w p0 p1 u) (hq : q.Affine w p0 p1 u) :
    (Draw.branch t p q).Affine w p0 p1 u := by
  show p.Affine w p0 p1 u ∧ q.Affine w p0 p1 u
  exact ⟨hp, hq⟩

theorem Draw.affine_bind_fixed {w : β → Option ℝ} {p0 p1 : β} {u : δ → Option ℝ} {p : Draw α β γ}
    {k : γ → Draw α β δ} (hk : ∀ a, (k a).Affine w p0 p1 u) (hs : ∀ g g' x, p.eval g x = p.eval g' x) :
    (Draw.bind p k).Affine w p0 p1 u := by
  show (∀ a, (k a).Affine w p0 p1 u) ∧ _
  exact ⟨hk, .inl hs⟩

/-- A composition of a call through a kernel whose masses do not depend on its
point and whose moments, compared at the points `p0` and `p1`, are affine in
the weight of its point. -/
theorem Draw.affine_bind_call {w : β → Option ℝ} {p0 p1 : β} {u : δ → Option ℝ}
    (hw : ∀ a, ∃ r, w a = some r) (hp0 : w p0 = some 0) (hp1 : w p1 = some 1)
    {arg : α → Option α} {k : β → Draw α β δ} (hk : ∀ a, (k a).Affine w p0 p1 u)
    (hm : ∀ P x a b, massValue ((k a).eval (pairs p0 p1 P) x) = massValue ((k b).eval (pairs p0 p1 P) x))
    (ha : ∀ P x a, momentValue u ((k a).eval (pairs p0 p1 P) x) =
      Value.add (momentValue u ((k p0).eval (pairs p0 p1 P) x))
        (Value.mul (w a) (Value.add (momentValue u ((k p1).eval (pairs p0 p1 P) x))
          (Value.mul (some ((-1 : ℤ) : ℝ)) (momentValue u ((k p0).eval (pairs p0 p1 P) x)))))) :
    (Draw.bind (.call arg) k).Affine w p0 p1 u := by
  show (∀ a, (k a).Affine w p0 p1 u) ∧ _
  refine ⟨hk, .inr ⟨w, arg, hw, fun g x => ⟨rfl, rfl⟩, hm, fun P x => ?_⟩⟩
  refine ⟨Value.add (momentValue u ((k p1).eval (pairs p0 p1 P) x))
      (Value.mul (some ((-1 : ℤ) : ℝ)) (momentValue u ((k p0).eval (pairs p0 p1 P) x))),
    momentValue u ((k p0).eval (pairs p0 p1 P) x), fun a => ?_⟩
  rw [ha P x a]
  cases momentValue u ((k p0).eval (pairs p0 p1 P) x) <;>
    cases momentValue u ((k p1).eval (pairs p0 p1 P) x) <;> cases w a <;>
    simp [Value.add, Value.mul] <;> ring

/-- Moments affine in a weight are so on equal presentations. -/
theorem affine_congr {u : δ → Option ℝ} {A A' B B' C C' : Option (D δ)} {r : Option ℝ}
    (ha : A = A') (hb : B = B') (hc : C = C')
    (h : momentValue u A = Value.add (momentValue u B) (Value.mul r (Value.add (momentValue u C)
      (Value.mul (some ((-1 : ℤ) : ℝ)) (momentValue u B))))) :
    momentValue u A' = Value.add (momentValue u B') (Value.mul r (Value.add (momentValue u C')
      (Value.mul (some ((-1 : ℤ) : ℝ)) (momentValue u B')))) := by
  subst ha hb hc; exact h

/-- Where its compositions read the recursion through masses and moments, the
mass and the moment of a draw read the results of the calls through their
masses and moments only. -/
theorem moment_local (w : β → Option ℝ) (hw : ∀ x, ∃ r, w x = some r) (p0 p1 : β)
    (hp0 : w p0 = some 0) (hp1 : w p1 = some 1)
    {g g' : α → Option (D β)} (hg : ∀ y, AtomsValue (g y)) (hg' : ∀ y, AtomsValue (g' y))
    (hm : ∀ y, massValue (g y) = massValue (g' y)) (he : ∀ y, momentValue w (g y) = momentValue w (g' y))
    (x : α) : ∀ {γ : Type} (u : γ → Option ℝ) (p : Draw α β γ), p.Affine w p0 p1 u →
      massValue (p.eval g x) = massValue (p.eval g' x) ∧ momentValue u (p.eval g x) = momentValue u (p.eval g' x)
  | _, _, .dirac _, _ => ⟨rfl, rfl⟩
  | _, _, .const _ _, _ => ⟨rfl, rfl⟩
  | _, u, .call a, hu => by
    have hu : u = w := hu
    subst hu
    show massValue ((a x).bind g) = massValue ((a x).bind g') ∧ momentValue u ((a x).bind g) = momentValue u ((a x).bind g')
    cases a x with
    | none => exact ⟨rfl, rfl⟩
    | some y => exact ⟨hm y, he y⟩
  | _, _, .fail, _ => ⟨rfl, rfl⟩
  | _, u, .add p q, hpq => by
    obtain ⟨hp, hq⟩ : p.Affine w p0 p1 u ∧ q.Affine w p0 p1 u := hpq
    obtain ⟨m1, e1⟩ := moment_local w hw p0 p1 hp0 hp1 hg hg' hm he x u p hp
    obtain ⟨m2, e2⟩ := moment_local w hw p0 p1 hp0 hp1 hg hg' hm he x u q hq
    show massValue (addValue _ _) = massValue (addValue _ _) ∧ momentValue u (addValue _ _) = momentValue u (addValue _ _)
    rw [mass_addValue, mass_addValue, moment_add, moment_add, m1, m2, e1, e2]
    exact ⟨rfl, rfl⟩
  | _, u, .scale r p, hp => by
    have hp : p.Affine w p0 p1 u := hp
    obtain ⟨m1, e1⟩ := moment_local w hw p0 p1 hp0 hp1 hg hg' hm he x u p hp
    show massValue (scaleValue _ _) = massValue (scaleValue _ _) ∧ momentValue u (scaleValue _ _) = momentValue u (scaleValue _ _)
    rw [mass_scaleValue, mass_scaleValue, moment_scale, moment_scale, m1, e1]
    exact ⟨rfl, rfl⟩
  | _, u, .branch t p q, hpq => by
    obtain ⟨hp, hq⟩ : p.Affine w p0 p1 u ∧ q.Affine w p0 p1 u := hpq
    show massValue ((t x).bind _) = massValue ((t x).bind _) ∧ momentValue u ((t x).bind _) = momentValue u ((t x).bind _)
    cases t x with
    | none => exact ⟨rfl, rfl⟩
    | some b =>
      cases b
      · exact moment_local w hw p0 p1 hp0 hp1 hg hg' hm he x u q hq
      · exact moment_local w hw p0 p1 hp0 hp1 hg hg' hm he x u p hp
  | _, u, .bind (γ := γ) p k, hpk => by
    obtain ⟨hk, hsrc⟩ := hpk
    show massValue (bindValue (p.eval g x) _) = massValue (bindValue (p.eval g' x) _) ∧
      momentValue u (bindValue (p.eval g x) _) = momentValue u (bindValue (p.eval g' x) _)
    rcases hsrc with hfix | ⟨v, arg, hv, hsource, hmass, haff⟩
    · -- A source that reads no calls: the kernels give the same masses and moments.
      rw [← hfix g g' x]
      cases h1 : p.eval g x with
      | none => exact ⟨rfl, rfl⟩
      | some d =>
        have ad := atoms_eval g hg x p d h1
        exact ⟨mass_bind_congr ad (fun a => (moment_local w hw p0 p1 hp0 hp1 hg hg' hm he x u (k a) (hk a)).1),
          moment_bind_congr u ad (fun a => (moment_local w hw p0 p1 hp0 hp1 hg hg' hm he x u (k a) (hk a)).2)⟩
    · -- A call: its kernel reads the results through masses and moments at the
      -- two point masses with the masses and moments of the results.
      let P : α → Option (Fin 2 → ℝ) := fun y => observe w (g y)
      have hP : ∀ y, P y = observe w (g' y) := fun y => by
        show Tensor.consValue (massValue (g y)) (Tensor.consValue (momentValue w (g y)) Tensor.nilValue) =
          Tensor.consValue (massValue (g' y)) (Tensor.consValue (momentValue w (g' y)) Tensor.nilValue)
        rw [hm y, he y]
      have hSm : ∀ (h : α → Option (D β)), (∀ y, AtomsValue (h y)) → (∀ y, P y = observe w (h y)) →
          ∀ y, massValue (h y) = massValue (pairs p0 p1 P y) := fun h hh hPh y => by
        rw [pairs_mass, hPh y]; exact (observe_parts w hw (hh y)).1.symm
      have hSe : ∀ (h : α → Option (D β)), (∀ y, AtomsValue (h y)) → (∀ y, P y = observe w (h y)) →
          ∀ y, momentValue w (h y) = momentValue w (pairs p0 p1 P y) := fun h hh hPh y => by
        rw [pairs_moment w p0 p1 hp0 hp1, hPh y]; exact (observe_parts w hw (hh y)).2.symm
      have hS : ∀ (h : α → Option (D β)), (∀ y, AtomsValue (h y)) → (∀ y, P y = observe w (h y)) → ∀ a,
          massValue ((k a).eval h x) = massValue ((k a).eval (pairs p0 p1 P) x) ∧
            momentValue u ((k a).eval h x) = momentValue u ((k a).eval (pairs p0 p1 P) x) :=
        fun h hh hPh a => moment_local w hw p0 p1 hp0 hp1 hh (pairs_atoms p0 p1 P)
          (hSm h hh hPh) (hSe h hh hPh) x u (k a) (hk a)
      obtain ⟨s, o, hso⟩ := haff P x
      have hPg : ∀ y, P y = observe w (g y) := fun _ => rfl
      have hKm : ∀ (h : α → Option (D β)), (∀ y, AtomsValue (h y)) → (∀ y, P y = observe w (h y)) → ∀ a b,
          massValue ((k a).eval h x) = massValue ((k b).eval h x) := fun h hh hPh a b => by
        rw [(hS h hh hPh a).1, (hS h hh hPh b).1]; exact hmass P x a b
      have hKe : ∀ (h : α → Option (D β)), (∀ y, AtomsValue (h y)) → (∀ y, P y = observe w (h y)) → ∀ a,
          momentValue u ((k a).eval h x) = Value.add (Value.mul s (v a)) o := fun h hh hPh a => by
        rw [(hS h hh hPh a).2]; exact hso a
      obtain ⟨sm, se⟩ := hsource g x
      obtain ⟨sm', se'⟩ := hsource g' x
      have hsm : massValue (p.eval g x) = massValue (p.eval g' x) := by
        rw [sm, sm']; cases arg x with
        | none => rfl
        | some y => exact hm y
      have hse : momentValue v (p.eval g x) = momentValue v (p.eval g' x) := by
        rw [se, se']; cases arg x with
        | none => rfl
        | some y => exact he y
      cases h1 : p.eval g x with
      | none =>
        cases h2 : p.eval g' x with
        | none => exact ⟨rfl, rfl⟩
        | some d' =>
          obtain ⟨r, hr⟩ := atoms_mass (atoms_eval g' hg' x p d' h2)
          rw [h1, h2, hr] at hsm
          exact Option.noConfusion hsm
      | some d =>
        have ad := atoms_eval g hg x p d h1
        cases h2 : p.eval g' x with
        | none =>
          obtain ⟨r, hr⟩ := atoms_mass ad
          rw [h1, h2, hr] at hsm
          exact Option.noConfusion hsm
        | some d' =>
          have ad' := atoms_eval g' hg' x p d' h2
          rw [h1, h2] at hsm hse
          obtain ⟨a0⟩ := atoms_point ad
          show massValue (Distribution.bind d _) = massValue (Distribution.bind d' _) ∧
            momentValue u (Distribution.bind d _) = momentValue u (Distribution.bind d' _)
          refine ⟨?_, ?_⟩
          · rw [mass_bind_atoms ad _ (hKm g hg hPg) a0, mass_bind_atoms ad' _ (hKm g' hg' hP) a0, hsm,
              (moment_local w hw p0 p1 hp0 hp1 hg hg' hm he x u (k a0) (hk a0)).1]
          · rw [moment_bind_affine u v hv ad _ s o (hKe g hg hPg), moment_bind_affine u v hv ad' _ s o (hKe g' hg' hP),
              hsm, hse]

theorem pairs_keeps (p0 p1 : β) {P P' : α → Option (Fin 2 → ℝ)} (h : Below P P') :
    Below (pairs p0 p1 P) (pairs p0 p1 P') := by
  intro y e he
  cases hP : P y with
  | none => simp [pairs, hP, scaleValue, addValue, Value.add, Value.mul, Tensor.getValue] at he
  | some q =>
    have hP' : P' y = some q := h y q hP
    unfold pairs at he ⊢
    rw [hP'] ; rw [hP] at he; exact he

/-- The moments of a recursion whose results are finite combinations of point
masses, as a draw whose compositions read the recursion through masses and
moments, are the recursion on moments whose rows are the moments of its
unfolding at two point masses with the masses of the recursion and given
moments. Its approximations stay below the moments of the recursion, as the
unfolding keeps values, and reach the moments of its approximations. -/
theorem fixed_draw_moment (p : Draw α β β) (F : (α → Option (D β)) → Option (α → Option (D β)))
    (hF : ∀ g, (∀ y, AtomsValue (g y)) → F g = some (fun x => p.eval g x)) (w : β → Option ℝ) (hw : ∀ x, ∃ r, w x = some r)
    (p0 p1 : β) (hp0 : w p0 = some 0) (hp1 : w p1 = some 1) (hA : p.Affine w p0 p1 w)
    (R : (α → Option ℝ) → α → Option ℝ)
    (hR : (some fun E => some fun x => momentValue w ((F (pairs p0 p1 (fun y =>
        Tensor.consValue (massValue ((fixedValue (some F)).bind (fun H => (some y).bind H)))
          (Tensor.consValue (E y) Tensor.nilValue)))).bind (fun k => k x)) :
        Option ((α → Option ℝ) → Option (α → Option ℝ))) = some fun E => some fun x => R E x)
    (a : Option α) :
    momentValue w ((fixedValue (some F)).bind (fun H => a.bind H)) =
      (fixedValue (some fun E => some (R E))).bind (fun H => a.bind H) := by
  classical
  have hstep : ∀ n, iterate F (n+1) = fun x => p.eval (iterate F n) x := draw_step p F hF
  have hatoms : ∀ n y, AtomsValue (iterate F n y) := fun n => (draw_iterates p F hF n).1
  have hmono : ∀ n m, n ≤ m → Below (iterate F n) (iterate F m) := fun n m hnm y e he =>
    draw_keeps p F hF y n m e hnm he
  let H : α → Option (D β) := fun x => settle (fun n => iterate F n x)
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
  -- The limit is the unfolding of itself.
  have hunfold : ∀ x, H x = p.eval H x := by
    have h := draw_unfold p F hF
    have h' : some H = some (fun x => p.eval H x) := by
      show fixedValue (some F) = _
      rw [h]; show F H = _; rw [hF _ hHatoms]
    intro x
    exact congrFun (Option.some.inj h') x
  -- The masses of the recursion, and the pairs of them with given moments.
  let Q : (α → Option ℝ) → α → Option (Fin 2 → ℝ) := fun E y =>
    Tensor.consValue (massValue (H y)) (Tensor.consValue (E y) Tensor.nilValue)
  have hrow : ∀ E x, R E x = momentValue w (p.eval (pairs p0 p1 (Q E)) x) := by
    intro E x
    have h' := congrFun (Option.some.inj (congrFun (Option.some.inj hR.symm) E)) x
    rw [h']
    show momentValue w ((F (pairs p0 p1 (Q E))).bind (fun k => k x)) = _
    rw [hF _ (pairs_atoms p0 p1 _)]; rfl
  -- The observations of the limit are the pairs of its moments.
  have hobs : ∀ y, observe w (H y) = Q (fun y => momentValue w (H y)) y := fun _ => rfl
  have hHm : ∀ y, massValue (pairs p0 p1 (fun y => observe w (H y)) y) = massValue (H y) := fun y => by
    rw [pairs_mass]; exact (observe_parts w hw (hHatoms y)).1
  have hHe : ∀ y, momentValue w (pairs p0 p1 (fun y => observe w (H y)) y) = momentValue w (H y) := fun y => by
    rw [pairs_moment w p0 p1 hp0 hp1]; exact (observe_parts w hw (hHatoms y)).2
  let E : ℕ → α → Option ℝ := fun n => iterate (fun E => some (R E)) n
  have hE : ∀ n x, E (n+1) x = R (E n) x := fun _ _ => rfl
  -- The approximations stay below the moments of the limit.
  have hupper : ∀ n, Below (E n) (fun y => momentValue w (H y)) := by
    intro n
    induction n with
    | zero => intro y e he; exact Option.noConfusion he
    | succ n ih =>
      intro x e he
      rw [hE, hrow] at he
      have hQ : Below (Q (E n)) (fun y => observe w (H y)) := by
        intro y q hq
        cases hEy : E n y with
        | none =>
          have : Q (E n) y = none := by
            show Tensor.consValue _ (Tensor.consValue (E n y) Tensor.nilValue) = none
            rw [hEy]; cases massValue (H y) <;> rfl
          rw [this] at hq; exact Option.noConfusion hq
        | some e' =>
          have hm : momentValue w (H y) = some e' := ih y e' hEy
          show Tensor.consValue (massValue (H y)) (Tensor.consValue (momentValue w (H y)) Tensor.nilValue) = some q
          rw [hm, ← hEy]; exact hq
      cases hd : p.eval (pairs p0 p1 (Q (E n))) x with
      | none => rw [hd] at he; exact Option.noConfusion he
      | some d =>
        have hk := eval_keeps (pairs_atoms p0 p1 _) (pairs_keeps p0 p1 hQ) x p d hd
        obtain ⟨_, h2⟩ := moment_local w hw p0 p1 hp0 hp1 (pairs_atoms p0 p1 _) hHatoms hHm hHe x w p hA
        show momentValue w (H x) = some e
        rw [hunfold x, ← h2, hk, ← hd]; exact he
  -- And reach the moments of the approximations of the recursion.
  have hlower : ∀ n, Below (fun y => momentValue w (iterate F n y)) (E n) := by
    intro n
    induction n with
    | zero => intro y e he; exact Option.noConfusion he
    | succ n ih =>
      intro x e he
      have he' : momentValue w (p.eval (iterate F n) x) = some e := by
        have h1 : iterate F (n+1) x = p.eval (iterate F n) x := congrFun (hstep n) x
        rw [← h1]; exact he
      have hGm : ∀ y, massValue (iterate F n y) = massValue (pairs p0 p1 (fun y => observe w (iterate F n y)) y) := fun y => by
        rw [pairs_mass]; exact (observe_parts w hw (hatoms n y)).1.symm
      have hGe : ∀ y, momentValue w (iterate F n y) = momentValue w (pairs p0 p1 (fun y => observe w (iterate F n y)) y) := fun y => by
        rw [pairs_moment w p0 p1 hp0 hp1]; exact (observe_parts w hw (hatoms n y)).2.symm
      obtain ⟨_, h2⟩ := moment_local w hw p0 p1 hp0 hp1 (hatoms n) (pairs_atoms p0 p1 _) hGm hGe x w p hA
      rw [h2] at he'
      have hQ : Below (fun y => observe w (iterate F n y)) (Q (E n)) := by
        intro y q hq
        have hq' : observe w (iterate F n y) = some q := hq
        cases hG : iterate F n y with
        | none =>
          have h0 : observe w (none : Option (D β)) = none := rfl
          rw [hG, h0] at hq'; exact Option.noConfusion hq'
        | some d =>
          rw [hG] at hq'
          obtain ⟨e', he'⟩ := atoms_moment w hw (hatoms n y d hG)
          have hEn : E n y = some e' := ih y e' (by show momentValue w (iterate F n y) = some e'; rw [hG]; exact he')
          have hHy : H y = some d := hlim y d n hG
          show Tensor.consValue (massValue (H y)) (Tensor.consValue (E n y) Tensor.nilValue) = some q
          rw [hHy, hEn, ← he']; exact hq'
      rw [hE, hrow]
      cases hd : p.eval (pairs p0 p1 (fun y => observe w (iterate F n y))) x with
      | none => rw [hd] at he'; exact Option.noConfusion he'
      | some d =>
        rw [eval_keeps (pairs_atoms p0 p1 _) (pairs_keeps p0 p1 hQ) x p d hd, ← hd]; exact he'
  show momentValue w ((some H).bind (fun H => a.bind H)) =
    (some fun x => settle (fun n => E n x)).bind (fun H => a.bind H)
  cases a with
  | none => rfl
  | some y =>
    show momentValue w (H y) = settle (fun n => E n y)
    cases hm : momentValue w (H y) with
    | some v =>
      cases hHy : H y with
      | none => rw [hHy] at hm; exact Option.noConfusion hm
      | some d =>
        obtain ⟨N, hN⟩ := hH y d hHy
        refine (settle_eq_some N (fun n hn => hlower n y v ?_)).symm
        show momentValue w (iterate F n y) = some v
        rw [hmono N n hn y d hN, ← hHy]; exact hm
    | none =>
      refine (settle_eq_none ?_).symm
      rintro ⟨v, N, hN⟩
      have h : momentValue w (H y) = some v := hupper N y v (hN N le_rfl)
      rw [hm] at h; exact Option.noConfusion h

/-- The values of a draw's recursion are finite combinations of point masses
where they are defined. -/
theorem fixed_draw_atoms (p : Draw α β β) (F : (α → Option (D β)) → Option (α → Option (D β)))
    (hF : ∀ g, (∀ y, AtomsValue (g y)) → F g = some (fun x => p.eval g x)) (a : Option α) :
    AtomsValue ((fixedValue (some F)).bind (fun H => a.bind H)) := by
  classical
  have hatoms : ∀ n y, AtomsValue (iterate F n y) := fun n => (draw_iterates p F hF n).1
  intro e he
  cases a with
  | none => exact Option.noConfusion he
  | some y =>
    change settle (fun n => iterate F n y) = some e at he
    by_cases ex : ∃ v, ∃ N, ∀ n, N ≤ n → iterate F n y = some v
    · obtain ⟨v, N, hN⟩ := ex
      have hv : v = e := Option.some.inj ((settle_eq_some N hN).symm.trans he)
      subst hv
      exact hatoms N y v (hN N le_rfl)
    · rw [settle_eq_none ex] at he
      exact Option.noConfusion he

/-- A weight affine in another: its moment is the affine combination of the
moment of the other and of the mass, on a finite combination of point masses. -/
theorem moment_affine (w : β → Option ℝ) (hw : ∀ x, ∃ r, w x = some r) (c d : ℝ)
    {e : Option (D β)} (he : AtomsValue e) :
    momentValue (fun x => Value.add (Value.mul (some c) (w x)) (some d)) e =
      Value.add (Value.mul (some c) (momentValue w e)) (Value.mul (some d) (massValue e)) := by
  cases e with
  | none => rfl
  | some e =>
    have ha : Atoms e := he e rfl
    induction ha with
    | dirac x =>
      obtain ⟨r, hr⟩ := hw x
      rw [show some (Presentation.dirac x) = diracValue (some x) from rfl, moment_dirac, moment_dirac, hr]
      simp [Value.add, Value.mul, mass_diracValue]
    | @add p q hp hq ia ib =>
      obtain ⟨mp, hmp⟩ := atoms_moment w hw hp
      obtain ⟨mq, hmq⟩ := atoms_moment w hw hq
      obtain ⟨Mp, hMp⟩ := atoms_mass hp
      obtain ⟨Mq, hMq⟩ := atoms_mass hq
      have hp' := ia (fun e he => by cases he; exact hp)
      have hq' := ib (fun e he => by cases he; exact hq)
      rw [hmp, hMp] at hp'
      rw [hmq, hMq] at hq'
      show momentValue _ (addValue (some p) (some q)) = Value.add (Value.mul (some c) (momentValue w (addValue (some p) (some q))))
        (Value.mul (some d) (massValue (addValue (some p) (some q))))
      rw [moment_add, moment_add, hp', hq', hmp, hmq]
      rw [mass_addValue, hMp, hMq]
      simp only [Value.add, Value.mul, Option.some.injEq]; ring
    | @scale r q hq ih =>
      obtain ⟨mq, hmq⟩ := atoms_moment w hw hq
      obtain ⟨Mq, hMq⟩ := atoms_mass hq
      have hq' := ih (fun e he => by cases he; exact hq)
      rw [hmq, hMq] at hq'
      show momentValue _ (scaleValue (some r) (some q)) = Value.add (Value.mul (some c) (momentValue w (scaleValue (some r) (some q))))
        (Value.mul (some d) (massValue (scaleValue (some r) (some q))))
      rw [moment_scale, moment_scale, hq', hmq]
      rw [mass_scaleValue, hMq]
      simp only [Value.add, Value.mul, Option.some.injEq]; ring
/-- The moment of a draw's recursion at a weight affine in another: the
affine combination of its moment at the other and of its mass. -/
theorem fixed_draw_affine (p : Draw α β β) (F : (α → Option (D β)) → Option (α → Option (D β)))
    (hF : ∀ g, (∀ y, AtomsValue (g y)) → F g = some (fun x => p.eval g x)) (a : Option α)
    (W w : β → Option ℝ) (hw : ∀ x, ∃ r, w x = some r) (c d : ℝ)
    (hW : ∀ x, W x = Value.add (Value.mul (some c) (w x)) (some d)) :
    momentValue W ((fixedValue (some F)).bind (fun H => a.bind H)) =
      Value.add (Value.mul (some c) (momentValue w ((fixedValue (some F)).bind (fun H => a.bind H))))
        (Value.mul (some d) (massValue ((fixedValue (some F)).bind (fun H => a.bind H)))) := by
  have h : W = fun x => Value.add (Value.mul (some c) (w x)) (some d) := funext hW
  subst h
  exact moment_affine w hw c d (fixed_draw_atoms p F hF a)


/-- The real weights of natural and integer points, through their casts. -/
theorem weight_natural (x : ℕ) :
    ∃ r, Functions.castQR.apply (Functions.castZQ.apply (Functions.castNZ.apply (some x))) = some r := by
  simp [Function1.apply, Functions.castNZ, Functions.castZQ, Functions.castQR]

theorem weight_natural_zero :
    Functions.castQR.apply (Functions.castZQ.apply (Functions.castNZ.apply (some (0 : ℕ)))) = some 0 := by
  simp [Function1.apply, Functions.castNZ, Functions.castZQ, Functions.castQR]

theorem weight_natural_one :
    Functions.castQR.apply (Functions.castZQ.apply (Functions.castNZ.apply (some (1 : ℕ)))) = some 1 := by
  simp [Function1.apply, Functions.castNZ, Functions.castZQ, Functions.castQR]

theorem weight_integer (x : ℤ) : ∃ r, Functions.castQR.apply (Functions.castZQ.apply (some x)) = some r := by
  simp [Function1.apply, Functions.castZQ, Functions.castQR]

theorem weight_integer_zero : Functions.castQR.apply (Functions.castZQ.apply (some (0 : ℤ))) = some 0 := by
  simp [Function1.apply, Functions.castZQ, Functions.castQR]

theorem weight_integer_one : Functions.castQR.apply (Functions.castZQ.apply (some (1 : ℤ))) = some 1 := by
  simp [Function1.apply, Functions.castZQ, Functions.castQR]

end QSym.Recursion
