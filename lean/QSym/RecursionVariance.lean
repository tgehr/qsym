import QSym.RecursionMoment

/-! Second moments of draws. A composition reads the second moments of the
results of its calls through their masses, moments and second moments where
it draws from a source that reads no calls, or from a call through a kernel
whose masses do not depend on its point, whose moments are affine in the
weight of its point and whose second moments are quadratic in it. The second
moments of the unfolding at three point masses with the masses and moments of
the recursion and given second moments are then a recursion on second
moments, whose fixed point has the second moments of the recursion. -/

namespace QSym.Recursion
open Distribution

variable {α β γ δ : Type}

/-- The square of a weight. -/
def square (w : β → Option ℝ) : β → Option ℝ := fun x => Value.mul (w x) (w x)

theorem square_some (w : β → Option ℝ) (hw : ∀ x, ∃ r, w x = some r) : ∀ x, ∃ r, square w x = some r := by
  intro x
  obtain ⟨r, hr⟩ := hw x
  exact ⟨r * r, by simp [square, hr, Value.mul]⟩

theorem half_cast : ((((1 : ℚ)) / ((2 : ℚ)) : ℚ) : ℝ) = 1 / 2 := by push_cast; ring

/-- Three point masses at points whose weights are 0, 1 and 2, with given
masses, moments and second moments, read through a half `h`. -/
noncomputable def triples (p0 p1 p2 : β) (h : Option ℝ) (P : α → Option (Fin 3 → ℝ)) (y : α) : Option (D β) :=
  addValue (scaleValue (Value.add (Tensor.getValue (P y) (some 0))
        (Value.mul h (Value.add (Tensor.getValue (P y) (some 2))
          (Value.mul (some ((-3 : ℤ) : ℝ)) (Tensor.getValue (P y) (some 1))))))
      (diracValue (some p0)))
    (addValue (scaleValue (Value.add (Value.mul (some ((2 : ℤ) : ℝ)) (Tensor.getValue (P y) (some 1)))
          (Value.mul (some ((-1 : ℤ) : ℝ)) (Tensor.getValue (P y) (some 2))))
        (diracValue (some p1)))
      (scaleValue (Value.mul h (Value.add (Tensor.getValue (P y) (some 2))
          (Value.mul (some ((-1 : ℤ) : ℝ)) (Tensor.getValue (P y) (some 1)))))
        (diracValue (some p2))))

theorem triples_atoms (p0 p1 p2 : β) (h : Option ℝ) (hh : h = some (1 / 2)) (P : α → Option (Fin 3 → ℝ)) (y : α) :
    AtomsValue (triples p0 p1 p2 h P y) := by
  subst hh
  intro e he
  cases hP : P y with
  | none => simp [triples, hP, scaleValue, addValue, Value.add, Value.mul, Tensor.getValue] at he
  | some q =>
    simp [triples, hP, scaleValue, addValue, diracValue, Value.add, Value.mul, Tensor.getValue] at he
    subst he
    exact .add (.scale _ (.dirac p0)) (.add (.scale _ (.dirac p1)) (.scale _ (.dirac p2)))

theorem triples_mass (p0 p1 p2 : β) (h : Option ℝ) (hh : h = some (1 / 2)) (P : α → Option (Fin 3 → ℝ)) (y : α) :
    massValue (triples p0 p1 p2 h P y) = Tensor.getValue (P y) (some 0) := by
  subst hh
  unfold triples
  rw [mass_addValue, mass_addValue, mass_scaleValue, mass_scaleValue, mass_scaleValue, mass_dirac, mass_dirac, mass_dirac]
  cases P y with
  | none => rfl
  | some q => simp [Value.add, Value.mul, Tensor.getValue]; ring

theorem triples_moment (w : β → Option ℝ) (p0 p1 p2 : β) (hp0 : w p0 = some 0) (hp1 : w p1 = some 1)
    (hp2 : w p2 = some 2) (h : Option ℝ) (hh : h = some (1 / 2)) (P : α → Option (Fin 3 → ℝ)) (y : α) :
    momentValue w (triples p0 p1 p2 h P y) = Tensor.getValue (P y) (some 1) := by
  subst hh
  unfold triples
  rw [moment_add, moment_add, moment_scale, moment_scale, moment_scale, moment_dirac, moment_dirac, moment_dirac, hp0, hp1, hp2]
  cases P y with
  | none => rfl
  | some q => simp [Value.add, Value.mul, Tensor.getValue]; ring

theorem triples_square (w : β → Option ℝ) (p0 p1 p2 : β) (hp0 : w p0 = some 0) (hp1 : w p1 = some 1)
    (hp2 : w p2 = some 2) (h : Option ℝ) (hh : h = some (1 / 2)) (P : α → Option (Fin 3 → ℝ)) (y : α) :
    momentValue (square w) (triples p0 p1 p2 h P y) = Tensor.getValue (P y) (some 2) := by
  subst hh
  unfold triples
  rw [moment_add, moment_add, moment_scale, moment_scale, moment_scale, moment_dirac, moment_dirac, moment_dirac]
  simp only [square, hp0, hp1, hp2]
  cases P y with
  | none => rfl
  | some q => simp [Value.add, Value.mul, Tensor.getValue]; ring

/-- A composition with a finite combination of point masses through a kernel
whose moments are quadratic in the weight of its point has the second
moments, moments and masses of the source, combined so. -/
theorem moment_bind_quadratic (w : δ → Option ℝ) (v : γ → Option ℝ) (hv : ∀ a, ∃ r, v a = some r)
    {d : D γ} (hd : Atoms d) (K : γ → Option (D δ)) (s2 s1 o : Option ℝ)
    (h : ∀ a, momentValue w (K a) = Value.add (Value.mul s2 (square v a)) (Value.add (Value.mul s1 (v a)) o)) :
    momentValue w (Distribution.bind d K) =
      Value.add (Value.mul s2 (momentValue (square v) (some d)))
        (Value.add (Value.mul s1 (momentValue v (some d))) (Value.mul o (massValue (some d)))) := by
  induction hd with
  | dirac x =>
    show momentValue w (K x) = Value.add (Value.mul s2 (momentValue (square v) (diracValue (some x))))
      (Value.add (Value.mul s1 (momentValue v (diracValue (some x)))) (Value.mul o (massValue (diracValue (some x)))))
    rw [h x, moment_dirac, moment_dirac, mass_dirac]
    obtain ⟨r, hr⟩ := hv x
    simp only [square, hr]
    cases s2 <;> cases s1 <;> cases o <;> simp [Value.add, Value.mul]
  | add ha hb ia ib =>
    show momentValue w (addValue _ _) = Value.add (Value.mul s2 (momentValue (square v) (addValue (some _) (some _))))
      (Value.add (Value.mul s1 (momentValue v (addValue (some _) (some _)))) (Value.mul o (massValue (addValue (some _) (some _)))))
    rw [moment_add, ia, ib, moment_add, moment_add, mass_addValue]
    obtain ⟨m1, hm1⟩ := atoms_mass ha
    obtain ⟨m2, hm2⟩ := atoms_mass hb
    obtain ⟨e1, he1⟩ := atoms_moment v hv ha
    obtain ⟨e2, he2⟩ := atoms_moment v hv hb
    obtain ⟨f1, hf1⟩ := atoms_moment (square v) (square_some v hv) ha
    obtain ⟨f2, hf2⟩ := atoms_moment (square v) (square_some v hv) hb
    rw [hm1, hm2, he1, he2, hf1, hf2]
    cases s2 <;> cases s1 <;> cases o <;> simp [Value.add, Value.mul] <;> ring
  | scale r ha ih =>
    show momentValue w (scaleValue _ _) = Value.add (Value.mul s2 (momentValue (square v) (scaleValue (some r) (some _))))
      (Value.add (Value.mul s1 (momentValue v (scaleValue (some r) (some _)))) (Value.mul o (massValue (scaleValue (some r) (some _)))))
    rw [moment_scale, ih, moment_scale, moment_scale, mass_scaleValue]
    obtain ⟨m1, hm1⟩ := atoms_mass ha
    obtain ⟨e1, he1⟩ := atoms_moment v hv ha
    obtain ⟨f1, hf1⟩ := atoms_moment (square v) (square_some v hv) ha
    rw [hm1, he1, hf1]
    cases s2 <;> cases s1 <;> cases o <;> simp [Value.add, Value.mul] <;> ring

/-- The mass, the moment and the second moment of a presentation. -/
noncomputable def observe3 (w : β → Option ℝ) (d : Option (D β)) : Option (Fin 3 → ℝ) :=
  Tensor.consValue (massValue d) (Tensor.consValue (momentValue w d)
    (Tensor.consValue (momentValue (square w) d) Tensor.nilValue))

theorem observe3_parts (w : β → Option ℝ) (hw : ∀ x, ∃ r, w x = some r) {d : Option (D β)} (hd : AtomsValue d) :
    Tensor.getValue (observe3 w d) (some 0) = massValue d ∧ Tensor.getValue (observe3 w d) (some 1) = momentValue w d ∧
      Tensor.getValue (observe3 w d) (some 2) = momentValue (square w) d := by
  cases d with
  | none => exact ⟨rfl, rfl, rfl⟩
  | some e =>
    obtain ⟨m, hm⟩ := atoms_mass (hd e rfl)
    obtain ⟨r, hr⟩ := atoms_moment w hw (hd e rfl)
    obtain ⟨q, hq⟩ := atoms_moment (square w) (square_some w hw) (hd e rfl)
    refine ⟨?_, ?_, ?_⟩ <;> simp [observe3, hm, hr, hq, Tensor.consValue, Tensor.nilValue, Tensor.getValue] <;> rfl

theorem triples_keeps (p0 p1 p2 : β) (h : Option ℝ) {P P' : α → Option (Fin 3 → ℝ)} (hP : Below P P') :
    Below (triples p0 p1 p2 h P) (triples p0 p1 p2 h P') := by
  intro y e he
  cases hy : P y with
  | none => simp [triples, hy, scaleValue, addValue, Value.add, Value.mul, Tensor.getValue] at he
  | some q =>
    have hy' : P' y = some q := hP y q hy
    unfold triples at he ⊢
    rw [hy'] ; rw [hy] at he; exact he

/-- The compositions of a draw read the recursion through masses, moments and
second moments for the weight `u` of its results: their sources read no calls,
or each is a call through a kernel whose masses do not depend on its point,
whose moments are affine in the weight of its point and whose second moments
are quadratic in it, at three point masses with any masses, moments and second
moments. Its calls are read with the weight `w` of the recursion. -/
def Draw.Quadratic (w : β → Option ℝ) (p0 p1 p2 : β) (h : Option ℝ) : {γ : Type} → (γ → Option ℝ) → Draw α β γ → Prop
  | _, _, .dirac _ => True
  | _, _, .const _ _ => True
  | _, u, .call _ => u = w
  | _, _, .fail => True
  | _, u, .add p q => p.Quadratic w p0 p1 p2 h u ∧ q.Quadratic w p0 p1 p2 h u
  | _, u, .scale _ p => p.Quadratic w p0 p1 p2 h u
  | _, u, .branch _ p q => p.Quadratic w p0 p1 p2 h u ∧ q.Quadratic w p0 p1 p2 h u
  | _, u, .bind (γ := γ) p k => (∀ a, (k a).Quadratic w p0 p1 p2 h u) ∧
      ((∀ g g' x, p.eval g x = p.eval g' x) ∨
        ∃ (v : γ → Option ℝ) (arg : α → Option α), (∀ a, ∃ r, v a = some r) ∧
          (∀ g x, massValue (p.eval g x) = massValue ((arg x).bind g) ∧
            momentValue v (p.eval g x) = momentValue w ((arg x).bind g) ∧
            momentValue (square v) (p.eval g x) = momentValue (square w) ((arg x).bind g)) ∧
          (∀ P x a b, massValue ((k a).eval (triples p0 p1 p2 h P) x) = massValue ((k b).eval (triples p0 p1 p2 h P) x)) ∧
          (∀ P x, ∃ s o, ∀ a, momentValue u ((k a).eval (triples p0 p1 p2 h P) x) = Value.add (Value.mul s (v a)) o) ∧
          (∀ P x, ∃ s2 s1 o, ∀ a, momentValue (square u) ((k a).eval (triples p0 p1 p2 h P) x) =
            Value.add (Value.mul s2 (square v a)) (Value.add (Value.mul s1 (v a)) o)))

theorem Draw.quadratic_add {w : β → Option ℝ} {p0 p1 p2 : β} {h : Option ℝ} {u : γ → Option ℝ} {p q : Draw α β γ}
    (hp : p.Quadratic w p0 p1 p2 h u) (hq : q.Quadratic w p0 p1 p2 h u) : (Draw.add p q).Quadratic w p0 p1 p2 h u :=
  ⟨hp, hq⟩

theorem Draw.quadratic_scale {w : β → Option ℝ} {p0 p1 p2 : β} {h : Option ℝ} {u : γ → Option ℝ} {r : α → Option ℝ}
    {p : Draw α β γ} (hp : p.Quadratic w p0 p1 p2 h u) : (Draw.scale r p).Quadratic w p0 p1 p2 h u := hp

theorem Draw.quadratic_branch {w : β → Option ℝ} {p0 p1 p2 : β} {h : Option ℝ} {u : γ → Option ℝ} {t : α → Option Bool}
    {p q : Draw α β γ} (hp : p.Quadratic w p0 p1 p2 h u) (hq : q.Quadratic w p0 p1 p2 h u) :
    (Draw.branch t p q).Quadratic w p0 p1 p2 h u := ⟨hp, hq⟩

theorem Draw.quadratic_bind_fixed {w : β → Option ℝ} {p0 p1 p2 : β} {h : Option ℝ} {u : δ → Option ℝ}
    {p : Draw α β γ} {k : γ → Draw α β δ} (hk : ∀ a, (k a).Quadratic w p0 p1 p2 h u)
    (hs : ∀ g g' x, p.eval g x = p.eval g' x) : (Draw.bind p k).Quadratic w p0 p1 p2 h u :=
  ⟨hk, .inl hs⟩

/-- Interpolation of a quadratic through its values at 0, 1 and 2. -/
theorem quadratic_interp (m0 m1 m2 wa : Option ℝ) (r : ℝ) (hr : wa = some r) :
    Value.add m0 (Value.add (Value.mul wa (Value.add m1 (Value.mul (some ((-1 : ℤ) : ℝ)) m0)))
      (Value.mul (Value.mul (some (1 / 2)) (Value.mul wa (Value.add wa (some ((-1 : ℤ) : ℝ)))))
        (Value.add m2 (Value.add (Value.mul (some ((-2 : ℤ) : ℝ)) m1) m0)))) =
    Value.add (Value.mul (Value.mul (some (1 / 2)) (Value.add m2 (Value.add (Value.mul (some ((-2 : ℤ) : ℝ)) m1) m0)))
        (square (fun _ : Unit => wa) ()))
      (Value.add (Value.mul (Value.add (Value.add m1 (Value.mul (some ((-1 : ℤ) : ℝ)) m0))
          (Value.mul (some (-(1 / 2))) (Value.add m2 (Value.add (Value.mul (some ((-2 : ℤ) : ℝ)) m1) m0)))) wa) m0) := by
  subst hr
  cases m0 <;> cases m1 <;> cases m2 <;> simp [square, Value.add, Value.mul] <;> ring

/-- A composition of a call through a kernel whose masses do not depend on its
point, whose moments, compared at the points `p0` and `p1`, are affine in the
weight of its point, and whose second moments, compared at the points `p0`,
`p1` and `p2`, are quadratic in it. -/
theorem Draw.quadratic_bind_call {w : β → Option ℝ} {p0 p1 p2 : β} {h : Option ℝ} {u : δ → Option ℝ}
    (hw : ∀ a, ∃ r, w a = some r) (hh : h = some (1 / 2))
    {arg : α → Option α} {k : β → Draw α β δ} (hk : ∀ a, (k a).Quadratic w p0 p1 p2 h u)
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
    (Draw.bind (.call arg) k).Quadratic w p0 p1 p2 h u := by
  subst hh
  refine ⟨hk, .inr ⟨w, arg, hw, fun g x => ⟨rfl, rfl, rfl⟩, hm, fun P x => ?_, fun P x => ?_⟩⟩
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

/-- Where its compositions read the recursion through masses, moments and
second moments, the mass, the moment and the second moment of a draw read the
results of the calls through their masses, moments and second moments only. -/
theorem moment_local3 (w : β → Option ℝ) (hw : ∀ x, ∃ r, w x = some r) (p0 p1 p2 : β)
    (hp0 : w p0 = some 0) (hp1 : w p1 = some 1) (hp2 : w p2 = some 2) (h : Option ℝ) (hh : h = some (1 / 2))
    {g g' : α → Option (D β)} (hg : ∀ y, AtomsValue (g y)) (hg' : ∀ y, AtomsValue (g' y))
    (hm : ∀ y, massValue (g y) = massValue (g' y)) (he : ∀ y, momentValue w (g y) = momentValue w (g' y))
    (hs : ∀ y, momentValue (square w) (g y) = momentValue (square w) (g' y))
    (x : α) : ∀ {γ : Type} (u : γ → Option ℝ) (p : Draw α β γ), p.Quadratic w p0 p1 p2 h u →
      massValue (p.eval g x) = massValue (p.eval g' x) ∧ momentValue u (p.eval g x) = momentValue u (p.eval g' x) ∧
        momentValue (square u) (p.eval g x) = momentValue (square u) (p.eval g' x)
  | _, _, .dirac _, _ => ⟨rfl, rfl, rfl⟩
  | _, _, .const _ _, _ => ⟨rfl, rfl, rfl⟩
  | _, u, .call a, hu => by
    have hu : u = w := hu
    subst hu
    show massValue ((a x).bind g) = massValue ((a x).bind g') ∧ momentValue u ((a x).bind g) = momentValue u ((a x).bind g') ∧
      momentValue (square u) ((a x).bind g) = momentValue (square u) ((a x).bind g')
    cases a x with
    | none => exact ⟨rfl, rfl, rfl⟩
    | some y => exact ⟨hm y, he y, hs y⟩
  | _, _, .fail, _ => ⟨rfl, rfl, rfl⟩
  | _, u, .add p q, hpq => by
    obtain ⟨hp, hq⟩ : p.Quadratic w p0 p1 p2 h u ∧ q.Quadratic w p0 p1 p2 h u := hpq
    obtain ⟨m1, e1, s1⟩ := moment_local3 w hw p0 p1 p2 hp0 hp1 hp2 h hh hg hg' hm he hs x u p hp
    obtain ⟨m2, e2, s2⟩ := moment_local3 w hw p0 p1 p2 hp0 hp1 hp2 h hh hg hg' hm he hs x u q hq
    show massValue (addValue _ _) = massValue (addValue _ _) ∧ momentValue u (addValue _ _) = momentValue u (addValue _ _) ∧
      momentValue (square u) (addValue _ _) = momentValue (square u) (addValue _ _)
    rw [mass_addValue, mass_addValue, moment_add, moment_add, moment_add, moment_add, m1, m2, e1, e2, s1, s2]
    exact ⟨rfl, rfl, rfl⟩
  | _, u, .scale r p, hp => by
    have hp : p.Quadratic w p0 p1 p2 h u := hp
    obtain ⟨m1, e1, s1⟩ := moment_local3 w hw p0 p1 p2 hp0 hp1 hp2 h hh hg hg' hm he hs x u p hp
    show massValue (scaleValue _ _) = massValue (scaleValue _ _) ∧ momentValue u (scaleValue _ _) = momentValue u (scaleValue _ _) ∧
      momentValue (square u) (scaleValue _ _) = momentValue (square u) (scaleValue _ _)
    rw [mass_scaleValue, mass_scaleValue, moment_scale, moment_scale, moment_scale, moment_scale, m1, e1, s1]
    exact ⟨rfl, rfl, rfl⟩
  | _, u, .branch t p q, hpq => by
    obtain ⟨hp, hq⟩ : p.Quadratic w p0 p1 p2 h u ∧ q.Quadratic w p0 p1 p2 h u := hpq
    show massValue ((t x).bind _) = massValue ((t x).bind _) ∧ momentValue u ((t x).bind _) = momentValue u ((t x).bind _) ∧
      momentValue (square u) ((t x).bind _) = momentValue (square u) ((t x).bind _)
    cases t x with
    | none => exact ⟨rfl, rfl, rfl⟩
    | some b =>
      cases b
      · exact moment_local3 w hw p0 p1 p2 hp0 hp1 hp2 h hh hg hg' hm he hs x u q hq
      · exact moment_local3 w hw p0 p1 p2 hp0 hp1 hp2 h hh hg hg' hm he hs x u p hp
  | _, u, .bind (γ := γ) p k, hpk => by
    obtain ⟨hk, hsrc⟩ := hpk
    show massValue (bindValue (p.eval g x) _) = massValue (bindValue (p.eval g' x) _) ∧
      momentValue u (bindValue (p.eval g x) _) = momentValue u (bindValue (p.eval g' x) _) ∧
      momentValue (square u) (bindValue (p.eval g x) _) = momentValue (square u) (bindValue (p.eval g' x) _)
    rcases hsrc with hfix | ⟨v, arg, hv, hsource, hmass, haff, hquad⟩
    · -- A source that reads no calls: the kernels give the same observations.
      rw [← hfix g g' x]
      cases h1 : p.eval g x with
      | none => exact ⟨rfl, rfl, rfl⟩
      | some d =>
        have ad := atoms_eval g hg x p d h1
        have hka := fun a => moment_local3 w hw p0 p1 p2 hp0 hp1 hp2 h hh hg hg' hm he hs x u (k a) (hk a)
        exact ⟨mass_bind_congr ad (fun a => (hka a).1), moment_bind_congr u ad (fun a => (hka a).2.1),
          moment_bind_congr (square u) ad (fun a => (hka a).2.2)⟩
    · -- A call: its kernel reads the results through masses, moments and
      -- second moments at the three point masses with those of the results.
      let P : α → Option (Fin 3 → ℝ) := fun y => observe3 w (g y)
      have hP : ∀ y, P y = observe3 w (g' y) := fun y => by
        show Tensor.consValue (massValue (g y)) (Tensor.consValue (momentValue w (g y))
            (Tensor.consValue (momentValue (square w) (g y)) Tensor.nilValue)) =
          Tensor.consValue (massValue (g' y)) (Tensor.consValue (momentValue w (g' y))
            (Tensor.consValue (momentValue (square w) (g' y)) Tensor.nilValue))
        rw [hm y, he y, hs y]
      have hSm : ∀ (h' : α → Option (D β)), (∀ y, AtomsValue (h' y)) → (∀ y, P y = observe3 w (h' y)) →
          ∀ y, massValue (h' y) = massValue (triples p0 p1 p2 h P y) := fun h' hh' hPh y => by
        rw [triples_mass p0 p1 p2 h hh, hPh y]; exact (observe3_parts w hw (hh' y)).1.symm
      have hSe : ∀ (h' : α → Option (D β)), (∀ y, AtomsValue (h' y)) → (∀ y, P y = observe3 w (h' y)) →
          ∀ y, momentValue w (h' y) = momentValue w (triples p0 p1 p2 h P y) := fun h' hh' hPh y => by
        rw [triples_moment w p0 p1 p2 hp0 hp1 hp2 h hh, hPh y]; exact (observe3_parts w hw (hh' y)).2.1.symm
      have hSs : ∀ (h' : α → Option (D β)), (∀ y, AtomsValue (h' y)) → (∀ y, P y = observe3 w (h' y)) →
          ∀ y, momentValue (square w) (h' y) = momentValue (square w) (triples p0 p1 p2 h P y) := fun h' hh' hPh y => by
        rw [triples_square w p0 p1 p2 hp0 hp1 hp2 h hh, hPh y]; exact (observe3_parts w hw (hh' y)).2.2.symm
      have hS : ∀ (h' : α → Option (D β)), (∀ y, AtomsValue (h' y)) → (∀ y, P y = observe3 w (h' y)) → ∀ a,
          massValue ((k a).eval h' x) = massValue ((k a).eval (triples p0 p1 p2 h P) x) ∧
            momentValue u ((k a).eval h' x) = momentValue u ((k a).eval (triples p0 p1 p2 h P) x) ∧
            momentValue (square u) ((k a).eval h' x) = momentValue (square u) ((k a).eval (triples p0 p1 p2 h P) x) :=
        fun h' hh' hPh a => moment_local3 w hw p0 p1 p2 hp0 hp1 hp2 h hh hh' (triples_atoms p0 p1 p2 h hh P)
          (hSm h' hh' hPh) (hSe h' hh' hPh) (hSs h' hh' hPh) x u (k a) (hk a)
      obtain ⟨s, o, hso⟩ := haff P x
      obtain ⟨s2, s1, o2, hq⟩ := hquad P x
      have hPg : ∀ y, P y = observe3 w (g y) := fun _ => rfl
      have hKm : ∀ (h' : α → Option (D β)), (∀ y, AtomsValue (h' y)) → (∀ y, P y = observe3 w (h' y)) → ∀ a b,
          massValue ((k a).eval h' x) = massValue ((k b).eval h' x) := fun h' hh' hPh a b => by
        rw [(hS h' hh' hPh a).1, (hS h' hh' hPh b).1]; exact hmass P x a b
      have hKe : ∀ (h' : α → Option (D β)), (∀ y, AtomsValue (h' y)) → (∀ y, P y = observe3 w (h' y)) → ∀ a,
          momentValue u ((k a).eval h' x) = Value.add (Value.mul s (v a)) o := fun h' hh' hPh a => by
        rw [(hS h' hh' hPh a).2.1]; exact hso a
      have hKs : ∀ (h' : α → Option (D β)), (∀ y, AtomsValue (h' y)) → (∀ y, P y = observe3 w (h' y)) → ∀ a,
          momentValue (square u) ((k a).eval h' x) = Value.add (Value.mul s2 (square v a)) (Value.add (Value.mul s1 (v a)) o2) :=
        fun h' hh' hPh a => by rw [(hS h' hh' hPh a).2.2]; exact hq a
      obtain ⟨sm, se, ss⟩ := hsource g x
      obtain ⟨sm', se', ss'⟩ := hsource g' x
      have hsm : massValue (p.eval g x) = massValue (p.eval g' x) := by
        rw [sm, sm']; cases arg x with
        | none => rfl
        | some y => exact hm y
      have hse : momentValue v (p.eval g x) = momentValue v (p.eval g' x) := by
        rw [se, se']; cases arg x with
        | none => rfl
        | some y => exact he y
      have hss : momentValue (square v) (p.eval g x) = momentValue (square v) (p.eval g' x) := by
        rw [ss, ss']; cases arg x with
        | none => rfl
        | some y => exact hs y
      cases h1 : p.eval g x with
      | none =>
        cases h2 : p.eval g' x with
        | none => exact ⟨rfl, rfl, rfl⟩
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
          rw [h1, h2] at hsm hse hss
          obtain ⟨a0⟩ := atoms_point ad
          show massValue (Distribution.bind d _) = massValue (Distribution.bind d' _) ∧
            momentValue u (Distribution.bind d _) = momentValue u (Distribution.bind d' _) ∧
            momentValue (square u) (Distribution.bind d _) = momentValue (square u) (Distribution.bind d' _)
          refine ⟨?_, ?_, ?_⟩
          · rw [mass_bind_atoms ad _ (hKm g hg hPg) a0, mass_bind_atoms ad' _ (hKm g' hg' hP) a0, hsm,
              (moment_local3 w hw p0 p1 p2 hp0 hp1 hp2 h hh hg hg' hm he hs x u (k a0) (hk a0)).1]
          · rw [moment_bind_affine u v hv ad _ s o (hKe g hg hPg), moment_bind_affine u v hv ad' _ s o (hKe g' hg' hP),
              hsm, hse]
          · rw [moment_bind_quadratic (square u) v hv ad _ s2 s1 o2 (hKs g hg hPg),
              moment_bind_quadratic (square u) v hv ad' _ s2 s1 o2 (hKs g' hg' hP), hsm, hse, hss]

/-- The second moments of a recursion whose results are finite combinations of
point masses, as a draw whose compositions read the recursion through masses,
moments and second moments, are the recursion on second moments whose rows are
the second moments of its unfolding at three point masses with the masses and
moments of the recursion and given second moments. Its approximations stay
below the second moments of the recursion, as the unfolding keeps values, and
reach the second moments of its approximations. -/
theorem fixed_draw_second (p : Draw α β β) (F : (α → Option (D β)) → Option (α → Option (D β)))
    (hF : ∀ g, (∀ y, AtomsValue (g y)) → F g = some (fun x => p.eval g x)) (w : β → Option ℝ) (hw : ∀ x, ∃ r, w x = some r)
    (p0 p1 p2 : β) (hp0 : w p0 = some 0) (hp1 : w p1 = some 1) (hp2 : w p2 = some 2)
    (h : Option ℝ) (hh : h = some (1 / 2)) (hQ : p.Quadratic w p0 p1 p2 h w)
    (R : (α → Option ℝ) → α → Option ℝ)
    (hR : (some fun E => some fun x => momentValue (square w) ((F (triples p0 p1 p2 h (fun y =>
        Tensor.consValue (massValue ((fixedValue (some F)).bind (fun H => (some y).bind H)))
          (Tensor.consValue (momentValue w ((fixedValue (some F)).bind (fun H => (some y).bind H)))
            (Tensor.consValue (E y) Tensor.nilValue))))).bind (fun k => k x)) :
        Option ((α → Option ℝ) → Option (α → Option ℝ))) = some fun E => some fun x => R E x)
    (a : Option α) :
    momentValue (square w) ((fixedValue (some F)).bind (fun H => a.bind H)) =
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
    have h' := draw_unfold p F hF
    have h'' : some H = some (fun x => p.eval H x) := by
      show fixedValue (some F) = _
      rw [h']; show F H = _; rw [hF _ hHatoms]
    intro x
    exact congrFun (Option.some.inj h'') x
  -- The masses and moments of the recursion, and the triples of them with
  -- given second moments.
  let Q : (α → Option ℝ) → α → Option (Fin 3 → ℝ) := fun E y =>
    Tensor.consValue (massValue (H y)) (Tensor.consValue (momentValue w (H y)) (Tensor.consValue (E y) Tensor.nilValue))
  have hrow : ∀ E x, R E x = momentValue (square w) (p.eval (triples p0 p1 p2 h (Q E)) x) := by
    intro E x
    have h' := congrFun (Option.some.inj (congrFun (Option.some.inj hR.symm) E)) x
    rw [h']
    show momentValue (square w) ((F (triples p0 p1 p2 h (Q E))).bind (fun k => k x)) = _
    rw [hF _ (triples_atoms p0 p1 p2 h hh _)]; rfl
  have hHm : ∀ y, massValue (triples p0 p1 p2 h (fun y => observe3 w (H y)) y) = massValue (H y) := fun y => by
    rw [triples_mass p0 p1 p2 h hh]; exact (observe3_parts w hw (hHatoms y)).1
  have hHe : ∀ y, momentValue w (triples p0 p1 p2 h (fun y => observe3 w (H y)) y) = momentValue w (H y) := fun y => by
    rw [triples_moment w p0 p1 p2 hp0 hp1 hp2 h hh]; exact (observe3_parts w hw (hHatoms y)).2.1
  have hHs : ∀ y, momentValue (square w) (triples p0 p1 p2 h (fun y => observe3 w (H y)) y) = momentValue (square w) (H y) :=
    fun y => by rw [triples_square w p0 p1 p2 hp0 hp1 hp2 h hh]; exact (observe3_parts w hw (hHatoms y)).2.2
  let E : ℕ → α → Option ℝ := fun n => iterate (fun E => some (R E)) n
  have hE : ∀ n x, E (n+1) x = R (E n) x := fun _ _ => rfl
  -- The approximations stay below the second moments of the limit.
  have hupper : ∀ n, Below (E n) (fun y => momentValue (square w) (H y)) := by
    intro n
    induction n with
    | zero => intro y e he; exact Option.noConfusion he
    | succ n ih =>
      intro x e he
      rw [hE, hrow] at he
      have hQb : Below (Q (E n)) (fun y => observe3 w (H y)) := by
        intro y q hq
        cases hEy : E n y with
        | none =>
          have : Q (E n) y = none := by
            show Tensor.consValue _ (Tensor.consValue _ (Tensor.consValue (E n y) Tensor.nilValue)) = none
            rw [hEy]; cases massValue (H y) <;> cases momentValue w (H y) <;> rfl
          rw [this] at hq; exact Option.noConfusion hq
        | some e' =>
          have hm : momentValue (square w) (H y) = some e' := ih y e' hEy
          show Tensor.consValue (massValue (H y)) (Tensor.consValue (momentValue w (H y))
            (Tensor.consValue (momentValue (square w) (H y)) Tensor.nilValue)) = some q
          rw [hm, ← hEy]; exact hq
      cases hd : p.eval (triples p0 p1 p2 h (Q (E n))) x with
      | none => rw [hd] at he; exact Option.noConfusion he
      | some d =>
        have hk := eval_keeps (triples_atoms p0 p1 p2 h hh _) (triples_keeps p0 p1 p2 h hQb) x p d hd
        obtain ⟨_, _, h3⟩ := moment_local3 w hw p0 p1 p2 hp0 hp1 hp2 h hh (triples_atoms p0 p1 p2 h hh _) hHatoms
          hHm hHe hHs x w p hQ
        show momentValue (square w) (H x) = some e
        rw [hunfold x, ← h3, hk, ← hd]; exact he
  -- And reach the second moments of the approximations of the recursion.
  have hlower : ∀ n, Below (fun y => momentValue (square w) (iterate F n y)) (E n) := by
    intro n
    induction n with
    | zero => intro y e he; exact Option.noConfusion he
    | succ n ih =>
      intro x e he
      have he' : momentValue (square w) (p.eval (iterate F n) x) = some e := by
        have h1 : iterate F (n+1) x = p.eval (iterate F n) x := congrFun (hstep n) x
        rw [← h1]; exact he
      have hGm : ∀ y, massValue (iterate F n y) = massValue (triples p0 p1 p2 h (fun y => observe3 w (iterate F n y)) y) :=
        fun y => by rw [triples_mass p0 p1 p2 h hh]; exact (observe3_parts w hw (hatoms n y)).1.symm
      have hGe : ∀ y, momentValue w (iterate F n y) = momentValue w (triples p0 p1 p2 h (fun y => observe3 w (iterate F n y)) y) :=
        fun y => by rw [triples_moment w p0 p1 p2 hp0 hp1 hp2 h hh]; exact (observe3_parts w hw (hatoms n y)).2.1.symm
      have hGs : ∀ y, momentValue (square w) (iterate F n y) =
          momentValue (square w) (triples p0 p1 p2 h (fun y => observe3 w (iterate F n y)) y) :=
        fun y => by rw [triples_square w p0 p1 p2 hp0 hp1 hp2 h hh]; exact (observe3_parts w hw (hatoms n y)).2.2.symm
      obtain ⟨_, _, h3⟩ := moment_local3 w hw p0 p1 p2 hp0 hp1 hp2 h hh (hatoms n) (triples_atoms p0 p1 p2 h hh _)
        hGm hGe hGs x w p hQ
      rw [h3] at he'
      have hQb : Below (fun y => observe3 w (iterate F n y)) (Q (E n)) := by
        intro y q hq
        have hq' : observe3 w (iterate F n y) = some q := hq
        cases hG : iterate F n y with
        | none =>
          have h0 : observe3 w (none : Option (D β)) = none := rfl
          rw [hG, h0] at hq'; exact Option.noConfusion hq'
        | some d =>
          rw [hG] at hq'
          obtain ⟨e', he'⟩ := atoms_moment (square w) (square_some w hw) (hatoms n y d hG)
          have hEn : E n y = some e' := ih y e' (by show momentValue (square w) (iterate F n y) = some e'; rw [hG]; exact he')
          have hHy : H y = some d := hlim y d n hG
          show Tensor.consValue (massValue (H y)) (Tensor.consValue (momentValue w (H y))
            (Tensor.consValue (E n y) Tensor.nilValue)) = some q
          rw [hHy, hEn, ← he']; exact hq'
      rw [hE, hrow]
      cases hd : p.eval (triples p0 p1 p2 h (fun y => observe3 w (iterate F n y))) x with
      | none => rw [hd] at he'; exact Option.noConfusion he'
      | some d =>
        rw [eval_keeps (triples_atoms p0 p1 p2 h hh _) (triples_keeps p0 p1 p2 h hQb) x p d hd, ← hd]; exact he'
  show momentValue (square w) ((some H).bind (fun H => a.bind H)) =
    (some fun x => settle (fun n => E n x)).bind (fun H => a.bind H)
  cases a with
  | none => rfl
  | some y =>
    show momentValue (square w) (H y) = settle (fun n => E n y)
    cases hm : momentValue (square w) (H y) with
    | some v =>
      cases hHy : H y with
      | none => rw [hHy] at hm; exact Option.noConfusion hm
      | some d =>
        obtain ⟨N, hN⟩ := hH y d hHy
        refine (settle_eq_some N (fun n hn => hlower n y v ?_)).symm
        show momentValue (square w) (iterate F n y) = some v
        rw [hmono N n hn y d hN, ← hHy]; exact hm
    | none =>
      refine (settle_eq_none ?_).symm
      rintro ⟨v, N, hN⟩
      have h' : momentValue (square w) (H y) = some v := hupper N y v (hN N le_rfl)
      rw [hm] at h'; exact Option.noConfusion h'

/-- The moment of a finite combination of point masses at a weight quadratic
in another: the combination of its second moment, its moment and its mass. -/
theorem moment_quadratic (w : β → Option ℝ) (hw : ∀ x, ∃ r, w x = some r) (a c d : ℝ)
    {e : Option (D β)} (he : AtomsValue e) :
    momentValue (fun x => Value.add (Value.mul (some a) (square w x)) (Value.add (Value.mul (some c) (w x)) (some d))) e =
      Value.add (Value.mul (some a) (momentValue (square w) e))
        (Value.add (Value.mul (some c) (momentValue w e)) (Value.mul (some d) (massValue e))) := by
  cases e with
  | none => rfl
  | some e =>
    have ha : Atoms e := he e rfl
    induction ha with
    | dirac x =>
      obtain ⟨r, hr⟩ := hw x
      rw [show some (Presentation.dirac x) = diracValue (some x) from rfl, moment_dirac, moment_dirac, moment_dirac, hr]
      simp [square, hr, Value.add, Value.mul, mass_diracValue]
    | @add p q hp hq ia ib =>
      obtain ⟨mp, hmp⟩ := atoms_moment w hw hp
      obtain ⟨mq, hmq⟩ := atoms_moment w hw hq
      obtain ⟨sp, hsp⟩ := atoms_moment (square w) (square_some w hw) hp
      obtain ⟨sq, hsq⟩ := atoms_moment (square w) (square_some w hw) hq
      obtain ⟨Mp, hMp⟩ := atoms_mass hp
      obtain ⟨Mq, hMq⟩ := atoms_mass hq
      have hp' := ia (fun e he => by cases he; exact hp)
      have hq' := ib (fun e he => by cases he; exact hq)
      rw [hmp, hsp, hMp] at hp'
      rw [hmq, hsq, hMq] at hq'
      show momentValue _ (addValue (some p) (some q)) = Value.add (Value.mul (some a) (momentValue (square w) (addValue (some p) (some q))))
        (Value.add (Value.mul (some c) (momentValue w (addValue (some p) (some q)))) (Value.mul (some d) (massValue (addValue (some p) (some q)))))
      rw [moment_add, moment_add, moment_add, hp', hq', hmp, hmq, hsp, hsq]
      rw [mass_addValue, hMp, hMq]
      simp only [Value.add, Value.mul, Option.some.injEq]; ring
    | @scale r q hq ih =>
      obtain ⟨mq, hmq⟩ := atoms_moment w hw hq
      obtain ⟨sq, hsq⟩ := atoms_moment (square w) (square_some w hw) hq
      obtain ⟨Mq, hMq⟩ := atoms_mass hq
      have hq' := ih (fun e he => by cases he; exact hq)
      rw [hmq, hsq, hMq] at hq'
      show momentValue _ (scaleValue (some r) (some q)) = Value.add (Value.mul (some a) (momentValue (square w) (scaleValue (some r) (some q))))
        (Value.add (Value.mul (some c) (momentValue w (scaleValue (some r) (some q)))) (Value.mul (some d) (massValue (scaleValue (some r) (some q)))))
      rw [moment_scale, moment_scale, moment_scale, hq', hmq, hsq]
      rw [mass_scaleValue, hMq]
      simp only [Value.add, Value.mul, Option.some.injEq]; ring

/-- The moment of a draw's recursion at a weight quadratic in another: the
combination of its second moment and its moment at the other and of its
mass. -/
theorem fixed_draw_quadratic (p : Draw α β β) (F : (α → Option (D β)) → Option (α → Option (D β)))
    (hF : ∀ g, (∀ y, AtomsValue (g y)) → F g = some (fun x => p.eval g x)) (a : Option α)
    (W w : β → Option ℝ) (hw : ∀ x, ∃ r, w x = some r) (s c d : ℝ)
    (hW : ∀ x, W x = Value.add (Value.mul (some s) (square w x)) (Value.add (Value.mul (some c) (w x)) (some d))) :
    momentValue W ((fixedValue (some F)).bind (fun H => a.bind H)) =
      Value.add (Value.mul (some s) (momentValue (square w) ((fixedValue (some F)).bind (fun H => a.bind H))))
        (Value.add (Value.mul (some c) (momentValue w ((fixedValue (some F)).bind (fun H => a.bind H))))
          (Value.mul (some d) (massValue ((fixedValue (some F)).bind (fun H => a.bind H))))) := by
  have h : W = fun x => Value.add (Value.mul (some s) (square w x)) (Value.add (Value.mul (some c) (w x)) (some d)) := funext hW
  subst h
  exact moment_quadratic w hw s c d (fixed_draw_atoms p F hF a)

/-- A moment at a weight that agrees with another everywhere is the moment at
the other. -/
theorem moment_weight_congr {W w : β → Option ℝ} (hW : ∀ x, W x = w x) (e : Option (D β)) :
    momentValue W e = momentValue w e := by
  rw [funext hW]

theorem weight_natural_two :
    Functions.castQR.apply (Functions.castZQ.apply (Functions.castNZ.apply (some (2 : ℕ)))) = some 2 := by
  simp [Function1.apply, Functions.castNZ, Functions.castZQ, Functions.castQR]

theorem weight_integer_two : Functions.castQR.apply (Functions.castZQ.apply (some (2 : ℤ))) = some 2 := by
  simp [Function1.apply, Functions.castZQ, Functions.castQR]

theorem half_value {h : Option ℝ} (hh : h = some ((((1 : ℚ)) / ((2 : ℚ)) : ℚ) : ℝ)) : h = some (1 / 2) := by
  rw [hh, half_cast]

end QSym.Recursion
