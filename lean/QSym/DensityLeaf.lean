import QSym.DensityData

/-!
A result that is a line in one of the draws, with coefficients that read the
others, takes the place of this draw.
-/
noncomputable section
namespace QSym.Distribution.Cylinder
open MeasureTheory Set RealTerm

/-! The image of a line. -/

private theorem fibre {a b : ℝ} (ha : a ≠ 0) (φ : ℝ → ℝ) : ∫ z, |a|⁻¹ * φ ((z - b) / a) = ∫ y, φ y := by
  rw [integral_const_mul, integral_sub_right_eq_self (fun z => φ (z / a)) b, Measure.integral_comp_div φ a, smul_eq_mul, inv_mul_cancel_left₀ (abs_ne_zero.2 ha)]

private theorem fibre_integrable {a b : ℝ} (ha : a ≠ 0) {φ : ℝ → ℝ} (h : Integrable φ) : Integrable fun z => |a|⁻¹ * φ ((z - b) / a) :=
  ((h.comp_div ha).comp_sub_right b).const_mul _

/-- The value of a line in the first variable as a coordinate, in place of this variable. -/
theorem shear {U : Type} [MeasureSpace U] [SFinite (volume : Measure U)] {A B : U → ℝ} (mA : Measurable A) (mB : Measurable B) (hA : ∀ᵐ u : U, A u ≠ 0)
    {g : ℝ × U → ℝ} (mg : Measurable g) (hg : Integrable g (volume.prod volume)) :
    Integrable (fun p : ℝ × U => |A p.2|⁻¹ * g ((p.1 - B p.2) / A p.2, p.2)) (volume.prod volume) ∧
      ∫ p : ℝ × U, |A p.2|⁻¹ * g ((p.1 - B p.2) / A p.2, p.2) ∂(volume.prod volume) = ∫ p, g p ∂(volume.prod volume) := by
  have mm : Measurable fun p : ℝ × U => |A p.2|⁻¹ * g ((p.1 - B p.2) / A p.2, p.2) := by
    have mA' : Measurable fun p : ℝ × U => A p.2 := mA.comp measurable_snd
    have mB' : Measurable fun p : ℝ × U => B p.2 := mB.comp measurable_snd
    exact (continuous_abs.measurable.comp mA').inv.mul (mg.comp (((measurable_fst.sub mB').div mA').prodMk measurable_snd))
  obtain ⟨h1, h2⟩ := (integrable_prod_iff' mg.aestronglyMeasurable).1 hg
  have hm : Integrable (fun p : ℝ × U => |A p.2|⁻¹ * g ((p.1 - B p.2) / A p.2, p.2)) (volume.prod volume) := by
    refine (integrable_prod_iff' mm.aestronglyMeasurable).2 ⟨?_, h2.congr ?_⟩
    · filter_upwards [hA, h1] with u ha hu using fibre_integrable ha hu
    · filter_upwards [hA] with u ha
      refine Eq.trans (fibre (b := B u) ha fun y => ‖g (y, u)‖).symm (integral_congr_ae (.of_forall fun z => ?_))
      show |A u|⁻¹ * ‖g _‖ = ‖|A u|⁻¹ * g _‖
      rw [norm_mul, norm_inv, Real.norm_of_nonneg (abs_nonneg (A u))]
  refine ⟨hm, ?_⟩
  rw [integral_prod_symm _ hm, integral_prod_symm _ hg]
  refine integral_congr_ae ?_
  filter_upwards [hA] with u ha using fibre ha fun y => g (y, u)

/-! A leaf whose result moves with a draw. -/

/-- The variables with an expression in the place of the variable `p`, and
with one more behind the first `n`. -/
def place' (n p : ℕ) (t : Term) (i : ℕ) : Term := if i < p then .atom i else if i = p then t else if i ≤ n then .atom (i - 1) else .atom i

theorem place'_value {n p : ℕ} (hp : p < n + 1) {t : Term} {y z : ℝ} {u : Fin n → ℝ} {cs : List ℝ} (ht : t.denote (List.ofFn u ++ z :: cs) = y) (i : ℕ) :
    (place' n p t i).denote (List.ofFn u ++ z :: cs) = atomAt (List.ofFn ((⟨p, hp⟩ : Fin (n + 1)).insertNth (α := fun _ => ℝ) y u) ++ cs) i := by
  unfold place'
  rw [atom_front]
  rcases lt_trichotomy i p with h | h | h
  · rw [if_pos h, dif_pos (h.trans hp)]
    show atomAt _ i = _
    rw [atom_front, dif_pos (by omega)]
    have e : (⟨i, h.trans hp⟩ : Fin (n + 1)) = (⟨p, hp⟩ : Fin (n + 1)).succAbove ⟨i, by omega⟩ := by
      rw [Fin.succAbove_of_castSucc_lt _ _ (by simpa [Fin.lt_def] using h)]; rfl
    rw [e, Fin.insertNth_apply_succAbove]
  · subst h
    rw [if_neg (lt_irrefl _), if_pos rfl, ht, dif_pos hp]
    exact (Fin.insertNth_apply_same (α := fun _ => ℝ) ⟨i, hp⟩ y u).symm
  · rw [if_neg (by omega), if_neg (by omega)]
    by_cases hn : i ≤ n
    · rw [if_pos hn, dif_pos (by omega)]
      show atomAt _ (i - 1) = _
      rw [atom_front, dif_pos (by omega)]
      have e : (⟨i, by omega⟩ : Fin (n + 1)) = (⟨p, hp⟩ : Fin (n + 1)).succAbove ⟨i - 1, by omega⟩ := by
        rw [Fin.succAbove_of_le_castSucc _ _ (by simp [Fin.le_def]; omega)]
        exact Fin.ext (by simp; omega)
      rw [e, Fin.insertNth_apply_succAbove]
    · rw [if_neg hn, dif_neg (by omega)]
      show atomAt _ i = _
      rw [atom_front, dif_neg (by omega)]
      obtain ⟨j, rfl⟩ : ∃ j, i = n + 1 + j := ⟨i - (n + 1), by omega⟩
      rw [show n + 1 + j - n = j + 1 by omega, Nat.add_sub_cancel_left]; rfl

/-- The factors of a leaf with other expressions for its variables. -/
def factors (σ : ℕ → Term) : List (ℕ × Piece) → Piece
  | [] => .term .one
  | [(j, w)] => w.put fun i => σ (i + j)
  | (j, w) :: ws => .mul (w.put fun i => σ (i + j)) (factors σ ws)

theorem factors_value {σ : ℕ → Term} {us vs : List ℝ} (h : ∀ i, (σ i).denote us = atomAt vs i) : ∀ ws : List (ℕ × Piece), (factors σ ws).denote us = weigh ws vs
  | [] => rfl
  | [(j, w)] => by
    show _ = w.denote (vs.drop j) * 1
    rw [mul_one]; exact Piece.put_value (fun i => (h _).trans (atom_drop j vs i).symm) w
  | (j, w) :: x :: ws => congrArg₂ (· * ·) (Piece.put_value (fun i => (h _).trans (atom_drop j vs i).symm) w) (factors_value h (x :: ws))

/-- The density of the result at the variable `n`, before the first `n` are integrated. -/
def dense (n p : ℕ) (a b : Term) (ws : List (ℕ × Piece)) : Piece :=
  .mask (nonzero a) (.mul (.term (.inv (.fn .abs a))) (factors (place' n p (.div (.sub (.atom n) b) a)) ws))

/-- The result is a line in the draw `p`. Its coefficients read the others, which stand in front of one more variable. -/
structure Moves (n p : ℕ) (r a b : Term) (cs : List ℝ) : Prop where
  place : p < n + 1
  free : ∀ (u : Fin n → ℝ) (z z' : ℝ), a.denote (List.ofFn u ++ z :: cs) = a.denote (List.ofFn u ++ z' :: cs) ∧ b.denote (List.ofFn u ++ z :: cs) = b.denote (List.ofFn u ++ z' :: cs)
  value : ∀ (u : Fin n → ℝ) (y : ℝ), r.denote (List.ofFn ((⟨p, place⟩ : Fin (n + 1)).insertNth (α := fun _ => ℝ) y u) ++ cs) =
    a.denote (List.ofFn u ++ 0 :: cs) * y + b.denote (List.ofFn u ++ 0 :: cs)
  steep : ∀ᵐ u : Fin n → ℝ, a.denote (List.ofFn u ++ 0 :: cs) ≠ 0

section
variable {n p : ℕ} {r a b : Term} {cs : List ℝ} {v : Label} {ws : List (ℕ × Piece)} {f : Label → (ℕ → ℝ) → ℝ}

/-- A test of a single number. -/
def single (f : Label → (ℕ → ℝ) → ℝ) (v : Label) (z : ℝ) : ℝ := f v (numbers [.atom 0] [z])

private theorem moved (m : Moves n p r a b cs) (z : ℝ) (u : Fin n → ℝ) :
    |a.denote (List.ofFn u ++ 0 :: cs)|⁻¹ * (⟨n + 1, ws, v, [r]⟩ : Leaf).value f (List.ofFn ((⟨p, m.place⟩ : Fin (n + 1)).insertNth (α := fun _ => ℝ)
      ((z - b.denote (List.ofFn u ++ 0 :: cs)) / a.denote (List.ofFn u ++ 0 :: cs)) u) ++ cs) =
    (dense n p a b ws).denote (List.ofFn u ++ z :: cs) * single f v z := by
  have ha := (m.free u z 0).1
  have hb := (m.free u z 0).2
  by_cases h0 : a.denote (List.ofFn u ++ 0 :: cs) = 0
  · have e : (dense n p a b ws).denote (List.ofFn u ++ z :: cs) = 0 := by
      show (if (nonzero a).holds _ = true then _ else (0 : ℝ)) = 0
      rw [nonzero_holds, ha, h0]; simp
    rw [e, h0, abs_zero, inv_zero, zero_mul, zero_mul]
  · have hz : atomAt (List.ofFn u ++ z :: cs) n = z := by rw [atom_front, dif_neg (lt_irrefl _), Nat.sub_self]; rfl
    have ht : (Term.div (.sub (.atom n) b) a).denote (List.ofFn u ++ z :: cs) = (z - b.denote (List.ofFn u ++ 0 :: cs)) / a.denote (List.ofFn u ++ 0 :: cs) := by
      show (atomAt _ n - b.denote _) / a.denote _ = _
      rw [hz, ha, hb]
    have hr : r.denote (List.ofFn ((⟨p, m.place⟩ : Fin (n + 1)).insertNth (α := fun _ => ℝ) ((z - b.denote (List.ofFn u ++ 0 :: cs)) / a.denote (List.ofFn u ++ 0 :: cs)) u) ++ cs) = z := by
      rw [m.value, mul_div_cancel₀ _ h0, sub_add_cancel]
    have hn : numbers [r] (List.ofFn ((⟨p, m.place⟩ : Fin (n + 1)).insertNth (α := fun _ => ℝ) ((z - b.denote (List.ofFn u ++ 0 :: cs)) / a.denote (List.ofFn u ++ 0 :: cs)) u) ++ cs) =
        numbers [.atom 0] [z] := funext fun i => by
      cases i with
      | zero => exact hr
      | succ i => rfl
    have hw := factors_value (place'_value m.place ht) ws
    show |_|⁻¹ * (weigh ws _ * f v (numbers [r] _)) = (if (nonzero a).holds _ = true then |a.denote _|⁻¹ * (factors _ ws).denote _ else 0) * f v _
    rw [hn, hw, nonzero_holds, ha, if_pos (by simpa using h0), mul_assoc]

private theorem leaf_image (m : Moves n p r a b cs) (pos : ∀ vs, 0 ≤ weigh ws vs) (good : Good (n + 1) ((⟨n + 1, ws, v, [r]⟩ : Leaf).value one) cs) (hf : Mild f) :
    Integrable (fun q : ℝ × (Fin n → ℝ) => (dense n p a b ws).denote (List.ofFn q.2 ++ q.1 :: cs) * single f v q.1) (volume.prod volume) ∧
      over (n + 1) ((⟨n + 1, ws, v, [r]⟩ : Leaf).value f) cs =
        ∫ q : ℝ × (Fin n → ℝ), (dense n p a b ws).denote (List.ofFn q.2 ++ q.1 :: cs) * single f v q.1 ∂(volume.prod volume) := by
  let P : Fin (n + 1) := ⟨p, m.place⟩
  let l : Leaf := ⟨n + 1, ws, v, [r]⟩
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) P
  let g : ℝ × (Fin n → ℝ) → ℝ := fun q => l.value f (List.ofFn (P.insertNth (α := fun _ => ℝ) q.1 q.2) ++ cs)
  have mp : MeasurePreserving e := volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) P
  have same : (fun x : Fin (n + 1) → ℝ => l.value f (List.ofFn x ++ cs)) = g ∘ e := by
    funext x
    exact congrArg (fun y : Fin (n + 1) → ℝ => l.value f (List.ofFn y ++ cs)) (e.symm_apply_apply x).symm
  have hi : Integrable fun x : Fin (n + 1) → ℝ => l.value f (List.ofFn x ++ cs) := good_test hf pos good
  have hg : Integrable g (volume.prod volume) := by
    rw [same] at hi; exact (mp.integrable_comp_emb e.measurableEmbedding).1 hi
  have mg : Measurable g := (leaf_measurable hf.tame l (n + 1) cs).comp e.symm.measurable
  have mt : ∀ t : Term, Measurable fun u : Fin n → ℝ => t.denote (List.ofFn u ++ 0 :: cs) := term_measurable (front_measurable n (0 :: cs))
  obtain ⟨i, v'⟩ := shear (mt a) (mt b) m.steep mg hg
  refine ⟨i.congr (.of_forall fun q => moved m q.1 q.2), ?_⟩
  unfold over
  rw [same]
  refine (mp.integral_comp' (f := e) g).trans (v'.symm.trans ?_)
  exact integral_congr_ae (.of_forall fun q : ℝ × (Fin n → ℝ) => moved m q.1 q.2)

/-- The density of a leaf that moves with a draw. -/
theorem leaf_law (m : Moves n p r a b cs) (pos : ∀ vs, 0 ≤ weigh ws vs) (good : Good (n + 1) ((⟨n + 1, ws, v, [r]⟩ : Leaf).value one) cs) (hf : Mild f) :
    Integrable (fun z => over n (dense n p a b ws).denote (z :: cs) * single f v z) ∧
      over (n + 1) ((⟨n + 1, ws, v, [r]⟩ : Leaf).value f) cs = ∫ z, over n (dense n p a b ws).denote (z :: cs) * single f v z := by
  obtain ⟨i, e⟩ := leaf_image m pos good hf
  have inner : ∀ z, ∫ u : Fin n → ℝ, (dense n p a b ws).denote (List.ofFn u ++ z :: cs) * single f v z = over n (dense n p a b ws).denote (z :: cs) * single f v z :=
    fun z => integral_mul_const _ _
  exact ⟨i.integral_prod_left.congr (.of_forall inner), e.trans ((integral_prod _ i).trans (integral_congr_ae (.of_forall inner)))⟩

theorem leaf_good (m : Moves n p r a b cs) (pos : ∀ vs, 0 ≤ weigh ws vs) (good : Good (n + 1) ((⟨n + 1, ws, v, [r]⟩ : Leaf).value one) cs) : ∀ᵐ z, Good n (dense n p a b ws).denote (z :: cs) :=
  (leaf_image m pos good mild_one).1.prod_right_ae.mono fun _ h => h.congr (.of_forall fun _ => mul_one _)
end
#qsym_check_axioms leaf_law

end QSym.Distribution.Cylinder
