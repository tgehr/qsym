import QSym.CylinderData

/-!
Programs whose weights are not negative. If such a program has a mass, all of
its integrals exist, and tests of it are sums over its leaves. A leaf whose
result is a line in one of the draws has a density: the result takes the place
of this draw, and the others are integrated.
-/
set_option linter.unusedSectionVars false
noncomputable section
namespace QSym.Distribution.Cylinder
open MeasureTheory Set RealTerm
variable [Values]

/-! Integrals over some variables more. -/

/-- The first variables are as in `over`, with one more behind them. -/
private theorem split_measurable {k : ℕ} {h : List ℝ → ℝ} {xs : List ℝ} (hm : Measurable fun v : Fin (k + 1) → ℝ => h (List.ofFn v ++ xs)) :
    Measurable fun p : ℝ × (Fin k → ℝ) => h (List.ofFn p.2 ++ p.1 :: xs) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) (Fin.last k)
  have same : (fun p : ℝ × (Fin k → ℝ) => h (List.ofFn p.2 ++ p.1 :: xs)) = (fun v : Fin (k + 1) → ℝ => h (List.ofFn v ++ xs)) ∘ e.symm := by
    funext p
    show _ = h (List.ofFn ((Fin.last k).insertNth p.1 p.2) ++ xs)
    rw [List.ofFn_succ', List.concat_eq_append, List.append_assoc]
    simp [Fin.insertNth_last']
  rw [same]; exact hm.comp e.symm.measurable

theorem unpeel {k : ℕ} {h : List ℝ → ℝ} {xs : List ℝ} (hm : Measurable fun v : Fin (k + 1) → ℝ => h (List.ofFn v ++ xs)) (pos : ∀ vs, 0 ≤ h vs)
    (hy : ∀ y, Good k h (y :: xs)) (hi : Integrable fun y => over k h (y :: xs)) : Good (k + 1) h xs := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) (Fin.last k)
  let g : ℝ × (Fin k → ℝ) → ℝ := fun p => h (List.ofFn p.2 ++ p.1 :: xs)
  have mp : MeasurePreserving e := volume_preserving_piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) (Fin.last k)
  have same : (fun v : Fin (k + 1) → ℝ => h (List.ofFn v ++ xs)) = g ∘ e := by
    funext v
    show h _ = h (List.ofFn (fun j => v ((Fin.last k).succAbove j)) ++ v (Fin.last k) :: xs)
    rw [List.ofFn_succ', List.concat_eq_append, List.append_assoc]
    simp [Fin.succAbove_last]
  have hg : Integrable g (volume.prod volume) := by
    refine (integrable_prod_iff (split_measurable hm).aestronglyMeasurable).2 ⟨.of_forall hy, ?_⟩
    refine hi.congr (.of_forall fun y => ?_)
    exact integral_congr_ae (.of_forall fun v => (Real.norm_of_nonneg (pos _)).symm)
  unfold Good
  rw [same]
  exact (mp.integrable_comp_emb e.measurableEmbedding).2 hg

/-- The integral over some variables is measurable in the next one. -/
theorem over_measurable {k : ℕ} {h : List ℝ → ℝ} {xs : List ℝ} (hm : Measurable fun v : Fin (k + 1) → ℝ => h (List.ofFn v ++ xs)) :
    Measurable fun y => over k h (y :: xs) :=
  ((split_measurable hm).stronglyMeasurable.integral_prod_right).measurable

theorem good_zero (h : List ℝ → ℝ) (xs : List ℝ) : Good 0 h xs := by
  have e : (fun v : Fin 0 → ℝ => h (List.ofFn v ++ xs)) = fun _ => h xs := by funext v; simp
  unfold Good; rw [e]
  haveI : IsFiniteMeasure (volume : Measure (Fin 0 → ℝ)) := by rw [volume_pi]; infer_instance
  exact integrable_const _

/-! Programs with weights that are not negative. -/

def Program.Positive : Program → Prop
  | .point _ _ | .void => True
  | .scale w e | .draw w e => (∀ xs, 0 ≤ w.denote xs) ∧ e.Positive
  | .choose _ a b | .add a b => a.Positive ∧ b.Positive
  | .undefined => False

/-- A bounded test. -/
structure Mild (f : Label → (ℕ → ℝ) → ℝ) : Prop where
  measurable (v : Label) : Measurable (f v)
  bounded : ∃ C, ∀ v x, |f v x| ≤ C

theorem Mild.tame {f : Label → (ℕ → ℝ) → ℝ} (h : Mild f) : Tame f := ⟨h.measurable, fun v _ => h.bounded.imp fun _ hC x _ => hC v x⟩

/-- The test that finds the mass. -/
def one : Label → (ℕ → ℝ) → ℝ := fun _ _ => 1

theorem mild_one : Mild one := ⟨fun _ => measurable_const, 1, fun _ _ => by simp [one]⟩

theorem weigh_nonneg : ∀ {e : Program}, e.Positive → ∀ l ∈ e.leaves, ∀ vs, 0 ≤ weigh l.ws vs
  | .point v rs, _, l, hl, vs => by
    rw [List.mem_singleton.1 hl]; exact zero_le_one
  | .void, _, _, hl, _ => absurd hl List.not_mem_nil
  | .scale w e, h, l, hl, vs => by
    obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hl
    exact mul_nonneg (h.1 _) (weigh_nonneg h.2 m hm vs)
  | .choose c a b, h, l, hl, vs => by
    have w : ∀ (d : Cond) (us : List ℝ), 0 ≤ (when d).denote us := fun d us => by
      show 0 ≤ if d.holds us = true then (1 : ℝ) else 0
      split <;> simp
    rcases List.mem_append.1 hl with hl | hl <;> obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hl
    · exact mul_nonneg (w _ _) (weigh_nonneg h.1 m hm vs)
    · exact mul_nonneg (w _ _) (weigh_nonneg h.2 m hm vs)
  | .add a b, h, l, hl, vs => by
    rcases List.mem_append.1 hl with hl | hl
    · exact weigh_nonneg h.1 l hl vs
    · exact weigh_nonneg h.2 l hl vs
  | .draw w e, h, l, hl, vs => by
    obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hl
    exact mul_nonneg (h.1 _) (weigh_nonneg h.2 m hm vs)
  | .undefined, h, _, _, _ => h.elim

theorem leaf_measurable {f : Label → (ℕ → ℝ) → ℝ} (hf : Tame f) (l : Leaf) (n : ℕ) (xs : List ℝ) : Measurable fun v : Fin n → ℝ => l.value f (List.ofFn v ++ xs) :=
  value_measurable (front_measurable n xs) hf l

/-- A leaf that has a mass has all tests. -/
theorem good_test {f : Label → (ℕ → ℝ) → ℝ} (hf : Mild f) {l : Leaf} (pos : ∀ vs, 0 ≤ weigh l.ws vs) {n : ℕ} {xs : List ℝ} (h : Good n (l.value one) xs) :
    Good n (l.value f) xs := by
  obtain ⟨C, hC⟩ := hf.bounded
  refine (Integrable.const_mul h C).mono' (leaf_measurable hf.tame l n xs).aestronglyMeasurable (.of_forall fun v => ?_)
  show |weigh l.ws _ * f l.v _| ≤ C * (weigh l.ws _ * 1)
  rw [abs_mul, abs_of_nonneg (pos _), mul_one, mul_comm C]
  exact mul_le_mul_of_nonneg_left (hC _ _) (pos _)

private theorem times_good {f : Label → (ℕ → ℝ) → ℝ} {l : Leaf} {w : Piece} {xs : List ℝ} (h : w.denote xs ≠ 0 → Good l.k (l.value f) xs) :
    Good (l.times w).k ((l.times w).value f) xs := by
  have e : (fun v : Fin l.k → ℝ => (l.times w).value f (List.ofFn v ++ xs)) = fun v => w.denote xs * l.value f (List.ofFn v ++ xs) := funext fun v => times_value w l v xs
  show Integrable (fun v : Fin l.k → ℝ => (l.times w).value f (List.ofFn v ++ xs)) volume
  rw [e]
  by_cases h0 : w.denote xs = 0
  · simp [h0]
  · exact (h h0).const_mul _

theorem mul_defined {x : ℝ} {y : Option ℝ} {u : ℝ} (h : Value.mul (some x) y = some u) : ∃ v, y = some v ∧ u = x * v := by
  cases y with
  | none => cases h
  | some v => exact ⟨v, rfl, (Option.some.inj h).symm⟩

theorem add_defined {x y : Option ℝ} {u : ℝ} (h : Value.add x y = some u) : ∃ v w, x = some v ∧ y = some w ∧ u = v + w := by
  cases x with
  | none => cases h
  | some v => cases y with
    | none => cases h
    | some w => exact ⟨v, w, rfl, rfl, (Option.some.inj h).symm⟩

theorem integral_defined {g : ℝ → Option ℝ} {u : ℝ} (h : partialIntegral volume g = some u) :
    (∀ x, ∃ v, g x = some v) ∧ Integrable (fun x => (g x).getD 0) ∧ ∫ x, (g x).getD 0 = u := by
  unfold partialIntegral at h
  split at h
  · rename_i hd
    exact ⟨fun x => hd.1 x, hd.2, Option.some.inj h⟩
  · cases h

/-- With a mass, a program has all bounded tests, and they are sums over its leaves. -/
theorem Program.settled : ∀ {e : Program}, e.Positive → ∀ {xs : List ℝ} {u : ℝ}, e.test one xs = some u → ∀ {f : Label → (ℕ → ℝ) → ℝ}, Mild f →
    e.test f xs = some (total f e.leaves xs) ∧ ∀ l ∈ e.leaves, Good l.k (l.value f) xs
  | .point v rs, _, xs, _, _, f, _ => by
    refine ⟨?_, fun l hl => ?_⟩
    · show some _ = some (over 0 _ xs + 0)
      rw [over_zero, add_zero]; simp [Leaf.value, weigh]
    · rw [List.mem_singleton.1 hl]; exact good_zero _ _
  | .void, _, _, _, _, _, _ => ⟨rfl, fun _ hl => absurd hl List.not_mem_nil⟩
  | .scale w e, h, xs, u, hu, f, hf => by
    obtain ⟨v, hv, -⟩ := mul_defined hu
    obtain ⟨t, g⟩ := settled h.2 hv hf
    refine ⟨?_, fun l hl => ?_⟩
    · show Value.mul _ (e.test f xs) = some (total f (e.leaves.map (.times w)) xs)
      rw [t, total_times]; rfl
    · obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hl
      exact times_good fun _ => g m hm
  | .choose c a b, h, xs, u, hu, f, hf => by
    have hu : (if c.holds xs = true then a.test one xs else b.test one xs) = some u := hu
    have zero : ∀ ls : List Leaf, total f (ls.map (.times (when (.truth false)))) xs = 0 := fun ls => by
      rw [total_times]; simp [when, Piece.denote, Cond.holds]
    have eval_when : ∀ d : Cond, (when d).denote xs = if d.holds xs = true then 1 else 0 := fun _ => rfl
    cases hc : c.holds xs with
    | true =>
      rw [if_pos hc] at hu
      obtain ⟨t, g⟩ := settled h.1 hu hf
      refine ⟨?_, fun l hl => ?_⟩
      · show (if c.holds xs = true then a.test f xs else b.test f xs) = some (total f (a.leaves.map _ ++ b.leaves.map _) xs)
        rw [if_pos hc, t, total_append, total_times, total_times, eval_when, eval_when]; simp [hc, Cond.holds]
      · rcases List.mem_append.1 hl with hl | hl <;> obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hl
        · exact times_good fun _ => g m hm
        · exact times_good fun n => absurd (by rw [eval_when]; simp [hc, Cond.holds]) n
    | false =>
      rw [if_neg (by simp [hc])] at hu
      obtain ⟨t, g⟩ := settled h.2 hu hf
      refine ⟨?_, fun l hl => ?_⟩
      · show (if c.holds xs = true then a.test f xs else b.test f xs) = some (total f (a.leaves.map _ ++ b.leaves.map _) xs)
        rw [if_neg (by simp [hc]), t, total_append, total_times, total_times, eval_when, eval_when]; simp [hc, Cond.holds]
      · rcases List.mem_append.1 hl with hl | hl <;> obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hl
        · exact times_good fun n => absurd (by rw [eval_when]; simp [hc]) n
        · exact times_good fun _ => g m hm
  | .add a b, h, xs, u, hu, f, hf => by
    obtain ⟨v, w, hv, hw, -⟩ := add_defined hu
    obtain ⟨t, g⟩ := settled h.1 hv hf
    obtain ⟨t', g'⟩ := settled h.2 hw hf
    refine ⟨?_, fun l hl => (List.mem_append.1 hl).elim (g l) (g' l)⟩
    show Value.add (a.test f xs) (b.test f xs) = some (total f (a.leaves ++ b.leaves) xs)
    rw [total_append, t, t']; rfl
  | .draw w e, h, xs, u, hu, f, hf => by
    obtain ⟨d, i, -⟩ := integral_defined hu
    have inner : ∀ x, ∃ v, e.test one (x :: xs) = some v := fun x => by
      obtain ⟨v, hv⟩ := d x
      obtain ⟨v', hv', -⟩ := mul_defined hv
      exact ⟨v', hv'⟩
    have all : ∀ {g : Label → (ℕ → ℝ) → ℝ}, Mild g → ∀ x, e.test g (x :: xs) = some (total g e.leaves (x :: xs)) ∧ ∀ l ∈ e.leaves, Good l.k (l.value g) (x :: xs) :=
      fun hg x => settled h.2 (inner x).choose_spec hg
    have pos : ∀ l ∈ e.leaves, ∀ vs, 0 ≤ weigh (l.times w).ws vs := fun l hl vs => mul_nonneg (h.1 _) (weigh_nonneg h.2 l hl vs)
    have mass : ∀ l ∈ e.leaves, ∀ vs, 0 ≤ l.value one vs := fun l hl vs => mul_nonneg (weigh_nonneg h.2 l hl vs) zero_le_one
    have i : Integrable fun x => w.denote (x :: xs) * total one e.leaves (x :: xs) := i.congr (.of_forall fun x => by
      show (Value.mul (some _) (e.test one (x :: xs))).getD 0 = _
      rw [(all mild_one x).1]; rfl)
    have good : ∀ l ∈ e.leaves, Good (l.k + 1) ((l.times w).value one) xs := fun l hl => by
      refine unpeel (leaf_measurable mild_one.tame (l.times w) (l.k + 1) xs) (fun vs => mul_nonneg (pos l hl vs) zero_le_one)
        (fun y => times_good (l := l) fun _ => (all mild_one y).2 l hl) ?_
      refine i.mono' (over_measurable (leaf_measurable mild_one.tame (l.times w) (l.k + 1) xs)).aestronglyMeasurable (.of_forall fun y => ?_)
      have least : ∀ m ∈ e.leaves, 0 ≤ over m.k (m.value one) (y :: xs) := fun m hm => integral_nonneg fun v => mass m hm _
      rw [over_times, Real.norm_of_nonneg (mul_nonneg (h.1 _) (least l hl))]
      refine mul_le_mul_of_nonneg_left ?_ (h.1 _)
      exact List.single_le_sum (l := e.leaves.map fun m => over m.k (m.value one) (y :: xs)) (fun r hr => by
        obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hr; exact least m hm) _ (List.mem_map_of_mem hl)
    have good' : ∀ l ∈ e.leaves, Good (l.k + 1) ((l.times w).value f) xs := fun l hl => good_test hf (pos l hl) (good l hl)
    obtain ⟨j, v⟩ := drawn_total w xs good'
    refine ⟨?_, fun l hl => ?_⟩
    · show partialIntegral volume (fun x => Value.mul (some (w.denote (x :: xs))) (e.test f (x :: xs))) = some (total f (e.leaves.map (.drawn w)) xs)
      simp_rw [fun x => (all hf x).1]
      exact (Convolution.partial_of_integrable j).trans (congrArg some v)
    · obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hl
      exact good' m hm
  | .undefined, h, _, _, _, _, _ => h.elim
#qsym_check_axioms Program.settled

end QSym.Distribution.Cylinder
