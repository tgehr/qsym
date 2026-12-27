import QSym.OrderFold
import QSym.GaussianThird
import QSym.Folds

/-! The largest one of several real numbers that are drawn, or the smallest one,
as a loop finds it (`Folds.lean`). The densities are known, and the probability
that a number is below another one (`OrderFold.lean`). -/
noncomputable section
namespace QSym.Distribution.Rows
open RealTerm MeasureTheory Selector Gaussian.Order OrderFold Cylinder
variable {top : Bool} {p q : Profile}

/-! In a round the number stays, or the one that is drawn takes its place. -/
theorem stays_above {x y : ℝ} (h : y ≤ x) : x = rank true x y := (max_eq_left h).symm
theorem taken_above {x y : ℝ} (h : x ≤ y) : y = rank true x y := (max_eq_right h).symm
theorem stays_below {x y : ℝ} (h : x ≤ y) : x = rank false x y := (min_eq_left h).symm
theorem taken_below {x y : ℝ} (h : y ≤ x) : y = rank false x y := (min_eq_right h).symm
theorem at_most [Values] {xs : List ℝ} {s t : Term} (h : (Cond.le s t).holds xs = true) : s.denote xs ≤ t.denote xs := of_decide_eq_true h
theorem below [Values] {xs : List ℝ} {s t : Term} (h : (Cond.lt s t).holds xs = true) : s.denote xs ≤ t.denote xs := le_of_lt (of_decide_eq_true h)
/-- The result is this number. -/
theorem arrives {T : ℝ → Option ℝ} {x y : ℝ} {v : Option ℝ} (e : x = y) (h : T y = v) : T x = v := by subst e; exact h

/-! Functions that do not grow faster than a line have means. The number itself is one of them. -/

def Slow {X : Type} [MeasurableSpace X] (size f : X → ℝ) : Prop := Measurable f ∧ ∃ C, 0 ≤ C ∧ ∀ x, |f x| ≤ C * (1 + size x)

section
variable {f : ℝ → ℝ}
private theorem slow_scaled (h : Slow abs f) (c : ℝ) : Slow abs fun x => c * f x := by
  obtain ⟨m, C, h0, hC⟩ := h
  refine ⟨m.const_mul c, |c| * C, mul_nonneg (abs_nonneg _) h0, fun x => ?_⟩
  rw [abs_mul, mul_assoc]; exact mul_le_mul_of_nonneg_left (hC x) (abs_nonneg c)
private theorem slow_number (c : ℝ) : Slow abs fun x => c * x := slow_scaled ⟨measurable_id, 1, zero_le_one, fun x => by rw [one_mul]; exact le_add_of_nonneg_left zero_le_one⟩ c
private theorem slow_bounded (h : Fine false f) : Slow abs f := by
  obtain ⟨m, C, hC⟩ := h rfl
  have h0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  exact ⟨m, C, h0, fun x => (hC x).trans (le_mul_of_one_le_right h0 (le_add_of_nonneg_right (abs_nonneg x)))⟩
private theorem ranked (top : Bool) : Measurable fun x : ℝ × ℝ => rank top x.1 x.2 := by cases top <;> simp only [rank, if_true, Bool.false_eq_true, if_false] <;> fun_prop
private theorem ranked_size (top : Bool) (x y : ℝ) : |rank top x y| ≤ |x| + |y| := by
  have a := abs_nonneg x
  have b := abs_nonneg y
  cases top <;> simp only [rank, if_true, Bool.false_eq_true, if_false]
  · rcases min_choice x y with h | h <;> rw [h] <;> linarith
  · rcases max_choice x y with h | h <;> rw [h] <;> linarith
private theorem slow_ranked (h : Slow abs f) (top : Bool) : Slow (fun x : ℝ × ℝ => |x.1| + |x.2|) fun x => f (rank top x.1 x.2) := by
  obtain ⟨m, C, h0, hC⟩ := h
  exact ⟨m.comp (ranked top), C, h0, fun x => (hC _).trans (mul_le_mul_of_nonneg_left (add_le_add_left (ranked_size top _ _) 1) h0)⟩
private theorem slow_at (h : Slow abs f) (top : Bool) (s : ℝ) : Slow abs fun y => f (rank top s y) := by
  obtain ⟨m, C, h0, hC⟩ := slow_ranked h top
  refine ⟨m.comp (measurable_const.prodMk measurable_id), C * (1 + |s|), mul_nonneg h0 (by positivity), fun y => (hC (s, y)).trans ?_⟩
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ h0
  show 1 + (|s| + |y|) ≤ (1 + |s|) * (1 + |y|)
  nlinarith [mul_nonneg (abs_nonneg s) (abs_nonneg y)]
end

/-- A density under which numbers have a mean. -/
structure Weighed (g : ℝ → ℝ) : Prop where
  measurable : Measurable g
  integrable : Integrable g
  mean : Integrable fun x => g x * x

section
variable {g : ℝ → ℝ}
theorem Weighed.slow (w : Weighed g) {t : ℝ → ℝ} (h : Slow abs t) : Integrable fun x => g x * t x := by
  obtain ⟨m, C, -, hC⟩ := h
  have b : Integrable fun x => C * (|g x| + |g x * x|) := (w.integrable.abs.add w.mean.abs).const_mul C
  refine b.mono' (w.measurable.mul m).aestronglyMeasurable (.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_mul]
  calc |g x| * |t x| ≤ |g x| * (C * (1 + |x|)) := mul_le_mul_of_nonneg_left (hC x) (abs_nonneg _)
    _ = _ := by ring
/-- The mean of a function of `s` and a number that is drawn, for all `s`. -/
private theorem slow_mean (w : Weighed g) {t : ℝ × ℝ → ℝ} (h : Slow (fun x : ℝ × ℝ => |x.1| + |x.2|) t) : Slow abs fun s => ∫ x, g x * t (s, x) := by
  obtain ⟨m, C, h0, hC⟩ := h
  have sm : StronglyMeasurable fun x : ℝ × ℝ => g x.2 * t x := ((w.measurable.comp measurable_snd).mul m).stronglyMeasurable
  have n0 : 0 ≤ ∫ x, |g x| := integral_nonneg fun _ => abs_nonneg _
  have n1 : 0 ≤ ∫ x, |g x * x| := integral_nonneg fun _ => abs_nonneg _
  refine ⟨sm.integral_prod_right'.measurable, C * ((∫ x, |g x|) + ∫ x, |g x * x|), mul_nonneg h0 (add_nonneg n0 n1), fun s => ?_⟩
  have b : Integrable fun x => C * ((1 + |s|) * |g x| + |g x * x|) := ((w.integrable.abs.const_mul _).add w.mean.abs).const_mul C
  calc |∫ x, g x * t (s, x)| ≤ ∫ x, C * ((1 + |s|) * |g x| + |g x * x|) := by
        refine (abs_integral_le_integral_abs).trans (integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _) b (.of_forall fun x => ?_))
        show |g x * t (s, x)| ≤ C * ((1 + |s|) * |g x| + |g x * x|)
        rw [abs_mul, abs_mul (g x) x]
        calc |g x| * |t (s, x)| ≤ |g x| * (C * (1 + (|s| + |x|))) := mul_le_mul_of_nonneg_left (hC (s, x)) (abs_nonneg _)
          _ = _ := by ring
    _ = C * ((1 + |s|) * (∫ x, |g x|) + ∫ x, |g x * x|) := by
        rw [integral_const_mul, integral_add (w.integrable.abs.const_mul _) w.mean.abs, integral_const_mul]
    _ ≤ _ := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (by nlinarith [abs_nonneg s, mul_nonneg n1 (abs_nonneg s)]) h0
end

/-- What is drawn is a number with the density `g`. -/
def Number (S : Source ℝ) (g : ℝ → ℝ) : Prop := ∀ f, Slow abs f → ∀ u, S.tame f u ∧ S.test f u = some (∫ x, g x * f x)

/-- A program that draws a number and returns it. -/
theorem number_drawn {values : List ℝ} {w : Piece} {g : ℝ → ℝ} (hg : Weighed g) (h : ∀ x, some (@Piece.denote (.of values) [x] w) = some (g x)) : Number (.of values (.draw w (.point [] [(.atom 0)])) number) g := fun f hf u => by
  refine ⟨⟨fun v => ?_, fun v r => ?_⟩, ?_⟩
  · match v with
    | [] | [_] => exact hf.1.comp (measurable_pi_apply 0)
    | _ :: _ :: _ => exact measurable_const
  · obtain ⟨-, C, h0, hC⟩ := hf
    refine ⟨max (C * (1 + r)) |u|, fun x hx => ?_⟩
    match v with
    | _ :: _ :: _ => exact le_max_right _ _
    | [] | [_] => exact ((hC _).trans (mul_le_mul_of_nonneg_left (add_le_add_left (hx 0) 1) h0)).trans (le_max_left _ _)
  · refine Eq.trans ?_ (Convolution.partial_of_integrable (hg.slow hf))
    refine congrArg (partialIntegral volume) (funext fun x => congrArg some ?_)
    show @Piece.denote (.of values) [x] w * f x = g x * f x
    rw [Option.some.inj (h x)]

/-- A distribution with this density. -/
def dense (f : ℝ → ℝ) : D ℝ := (Convolution.law f).getD .zero

section
variable {S : Source ℝ} {g : ℝ → ℝ} {exact : Bool}
private theorem dense_test (w : Weighed g) {t : ℝ → ℝ} (h : Slow abs t) : Obs (some (dense g)) (fun v => some (t v)) (some (∫ x, g x * t x)) := Convolution.partial_of_integrable (w.slow h)
private theorem dense_closes (w : Weighed g) {P : Type} [MeasurableSpace P] {t : P × ℝ → ℝ} (ht : Fine false t) :
    Fine false fun x => ((some (dense g)).bind fun a => integrate a fun v => some (t (x, v))).getD 0 := by
  have e : (fun x => ((some (dense g)).bind fun a => integrate a fun v => some (t (x, v))).getD 0) = fun x => ∫ v, g v * t (x, v) := funext fun x => by
    rw [show ((some (dense g)).bind fun a => integrate a fun v => some (t (x, v))) = _ from dense_test w (slow_bounded (ht.comp (measurable_const.prodMk measurable_id)))]; rfl
  rw [e]
  intro _
  obtain ⟨m, C, hC⟩ := ht rfl
  have sm : StronglyMeasurable fun x : P × ℝ => g x.2 * t x := ((w.measurable.comp measurable_snd).mul m).stronglyMeasurable
  refine ⟨sm.integral_prod_right'.measurable, (∫ x, |g x|) * C, fun s => ?_⟩
  rw [← integral_mul_const]
  refine (abs_integral_le_integral_abs).trans (integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _) (w.integrable.abs.mul_const C) (.of_forall fun x => ?_))
  show |g x * t (s, x)| ≤ |g x| * C
  rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hC _) (abs_nonneg _)

/-- The law and the mean of such a number. -/
theorem Number.law (h : Number S g) (w : Weighed g) (one : (∫ x, g x) = 1) : S.Law false exact (some (dense g)) := by
  refine ⟨fun _ => (dense_test w (slow_bounded (.constant 1))).trans (by simp [one]), 1, .one, fun f hf u => (h f (slow_bounded hf) u).1, fun f hf u => ⟨_, dense_test w (slow_bounded hf), ?_⟩, fun P _ f hf => dense_closes w hf⟩
  rw [one_mul]; exact (h f (slow_bounded hf) u).2
theorem Number.mean (h : Number S g) (one : (∫ x, g x) = 1) {m : ℝ} (hm : (∫ x, g x * x) = m) : S.Mean exact (fun x => x) m := by
  refine ⟨1, ⟨.one, fun c u => ?_⟩, fun c u => ?_⟩
  · obtain ⟨a, b⟩ := h _ (slow_bounded (.constant c)) u
    exact ⟨a, b.trans (by rw [integral_mul_const, one, one_mul, mul_one])⟩
  · obtain ⟨a, b⟩ := h _ (slow_number c) u
    refine ⟨a, b.trans (congrArg some ?_)⟩
    rw [show (fun x => g x * (c * x)) = fun x => c * (g x * x) from funext fun x => by ring, integral_const_mul, hm, one_mul]
end

/-- What is drawn is the number `s` with the probability `c`, or one with the density `g`. -/
def Partly (S : Source ℝ) (c s : ℝ) (g : ℝ → ℝ) : Prop := ∀ f, Slow abs f → ∀ u, S.tame f u ∧ S.test f u = some (c * f s + ∫ x, g x * f x)
def partly (c s : ℝ) (g : ℝ → ℝ) : D ℝ := .add (.scale c (.dirac s)) (dense g)

section
variable {S : Source ℝ} {c s : ℝ} {g : ℝ → ℝ} {exact : Bool}
private theorem partly_test (w : Weighed g) {t : ℝ → ℝ} (h : Slow abs t) : Obs (some (partly c s g)) (fun v => some (t v)) (some (c * t s + ∫ x, g x * t x)) :=
  congrArg (Value.add (some (c * t s))) (dense_test w h)
theorem Partly.law (h : Partly S c s g) (w : Weighed g) (one : c + (∫ x, g x) = 1) : S.Law false exact (some (partly c s g)) := by
  refine ⟨fun _ => (partly_test w (slow_bounded (.constant 1))).trans (by simp [one]), 1, .one, fun f hf u => (h f (slow_bounded hf) u).1, fun f hf u => ⟨_, partly_test w (slow_bounded hf), ?_⟩, fun P _ f hf => ?_⟩
  · rw [one_mul]; exact (h f (slow_bounded hf) u).2
  · have at_s : Fine false fun x : P => c * f (x, s) := (hf.comp (measurable_id.prodMk measurable_const)).scaled c
    have e : (fun x => ((some (partly c s g)).bind fun a => integrate a fun v => some (f (x, v))).getD 0) = fun x => c * f (x, s) + ((some (dense g)).bind fun a => integrate a fun v => some (f (x, v))).getD 0 := funext fun x => by
      have k := slow_bounded (hf.comp (measurable_const (a := x) |>.prodMk measurable_id))
      rw [show ((some (partly c s g)).bind fun a => integrate a fun v => some (f (x, v))) = _ from partly_test w k, show ((some (dense g)).bind fun a => integrate a fun v => some (f (x, v))) = _ from dense_test w k]; rfl
    rw [e]
    intro _
    obtain ⟨m, C, hC⟩ := at_s rfl
    obtain ⟨m', C', hC'⟩ := dense_closes w hf rfl
    exact ⟨m.add m', C + C', fun x => (abs_add_le _ _).trans (add_le_add (hC x) (hC' x))⟩
theorem Partly.mean (h : Partly S c s g) (one : c + (∫ x, g x) = 1) {m : ℝ} (hm : c * s + (∫ x, g x * x) = m) : S.Mean exact (fun x => x) m := by
  refine ⟨1, ⟨.one, fun k u => ?_⟩, fun k u => ?_⟩
  · obtain ⟨a, b⟩ := h _ (slow_bounded (.constant k)) u
    exact ⟨a, b.trans (by rw [integral_mul_const, ← add_mul, one, one_mul, mul_one])⟩
  · obtain ⟨a, b⟩ := h _ (slow_number k) u
    refine ⟨a, b.trans (congrArg some ?_)⟩
    rw [show (fun x => g x * (k * x)) = fun x => k * (g x * x) from funext fun x => by ring, integral_const_mul, ← hm]; ring
end

/-! Densities of the numbers that are drawn, for which the probability that they are below another one is known. -/

structure Ranked (top : Bool) (p : Profile) : Prop extends Family top p where
  mean : Integrable fun x => p.pdf x * x
theorem Ranked.weighed (h : Ranked top p) : Weighed p.pdf := ⟨h.measurable, h.integrable, h.mean⟩
theorem bell_ranked {m v : ℝ} (h : 0 < v) : Ranked top (bell m v) := ⟨⟨bellValid m v h, chance_measurable top m h, chance_mem top m h⟩, integrable_first m h⟩
theorem box_ranked {l u : ℝ} (h : l < u) : Ranked top (box l u) := by
  refine ⟨⟨boxValid l u h, ?_, fun x => ?_⟩, ?_⟩
  · cases top <;> unfold fraction <;> simp [box] <;> fun_prop
  · have pos := sub_pos.mpr h
    have nn : 0 ≤ max (min x u - l) 0 * (u-l)⁻¹ := by positivity
    have le : max (min x u - l) 0 * (u-l)⁻¹ ≤ 1 := (mul_inv_le_iff₀ pos).mpr (by rw [one_mul]; exact max_le (sub_le_sub_right (min_le_right _ _) _) pos.le)
    cases top <;> simp only [fraction, box, Bool.false_eq_true, if_false, if_true, Set.mem_Icc] <;> constructor <;> linarith
  · have hi : IntegrableOn (fun x : ℝ => (u-l)⁻¹ * x) (Set.Icc l u) := (show Continuous fun x : ℝ => (u-l)⁻¹ * x by fun_prop).integrableOn_Icc
    refine ((integrable_indicator_iff measurableSet_Icc).mpr hi).congr (.of_forall fun x => ?_)
    by_cases hx : x ∈ Set.Icc l u <;> simp [hx, box, Uniform.pdf]
theorem extreme_weighed (h : Ranked top p) (n : ℕ) : Weighed (OrderFold.pdf top p n) :=
  ⟨(h.measurable.const_mul _).mul (h.measurableFraction.pow_const n), OrderFold.integrable h.toFamily n, OrderFold.weighted h.toFamily n h.mean⟩

/-- The mean of a function of the one that is left of `s` and `r` numbers. -/
private def left (top : Bool) (p : Profile) (f : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0, s => f s
  | r + 1, s => ∫ y, OrderFold.pdf top p r y * f (rank top s y)
private theorem left_slow (h : Ranked top p) {f : ℝ → ℝ} (hf : Slow abs f) : ∀ r, Slow abs (left top p f r)
  | 0 => hf
  | r + 1 => slow_mean (extreme_weighed h r) (slow_ranked hf top)

/-- The number that is drawn next can be one of these. -/
private theorem left_next (h : Ranked top p) {f : ℝ → ℝ} (hf : Slow abs f) (s : ℝ) : ∀ r, (∫ v, p.pdf v * left top p f r (rank top s v)) = left top p f (r+1) s
  | 0 => by
    show _ = ∫ y, OrderFold.pdf top p 0 y * f (rank top s y)
    simp [OrderFold.pdf, left]
  | r + 1 => by
    have e := OrderFold.next h.toFamily r (OrderFold.cumulative h.toFamily r) (fun y => f (rank top s y)) (h.weighed.slow (slow_at hf top s))
    have assoc (x y : ℝ) : rank top s (rank top x y) = rank top (rank top s x) y := by cases top <;> simp [rank, min_assoc, max_assoc]
    unfold draws at e
    simp_rw [assoc, fun x => Convolution.partial_of_integrable (OrderFold.weighted h.toFamily r (h.weighed.slow (slow_at hf top (rank top s x))))] at e
    exact Option.some.inj ((Convolution.partial_of_integrable (h.weighed.slow (slow_at (left_slow h hf (r+1)) top s))).symm.trans e)

section
variable {E A : Source ℝ} (hp : Ranked top p) (H : Number E p.pdf)
include hp H
private theorem extreme_worth {f : ℝ → ℝ} (hf : Slow abs f) (u : ℝ) : ∀ r, worth E (rank top) u f r = left top p f r
  | 0 => rfl
  | r + 1 => funext fun y => by
    show ((E.test (fun v => worth E (rank top) u f r (rank top y v)) u).getD 0) = _
    rw [extreme_worth hf u r, (H _ (slow_at (left_slow hp hf r) top y) u).2, Option.getD_some, left_next hp hf]
private theorem extreme_sound {f : ℝ → ℝ} (hf : Slow abs f) (u : ℝ) (r : ℕ) (y : ℝ) :
    E.tame (fun v => worth E (rank top) u f r (rank top y v)) u ∧ ∃ z, E.test (fun v => worth E (rank top) u f r (rank top y v)) u = some z := by
  rw [extreme_worth hp H hf]
  obtain ⟨a, b⟩ := H _ (slow_at (left_slow hp hf r) top y) u
  exact ⟨a, _, b⟩

/-- The density of the one that is left of a number with the density of `q` and `n+1` others. -/
def mixed (top : Bool) (q p : Profile) (n : ℕ) (x : ℝ) : ℝ := q.pdf x * fraction top p x ^ (n+1) + OrderFold.pdf top p n x * fraction top q x

omit H in
private theorem last (hq : Ranked top q) {n : ℕ} {f : ℝ → ℝ} (hf : Slow abs f) : (∫ x, q.pdf x * left top p f (n+1) x) = ∫ x, mixed top q p n x * f x ∧ Integrable (fun x => mixed top q p n x * f x) := by
  have qf := hq.weighed.slow hf
  have pf := (extreme_weighed hp n).slow hf
  have tail := OrderFold.cumulative hp.toFamily n
  have bound (h : Ranked top p) (k : ℕ) (x : ℝ) : ‖fraction top p x ^ k‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (h.bounded x).1 _)]
    exact pow_le_one₀ (h.bounded x).1 (h.bounded x).2
  have bound' (x : ℝ) : ‖fraction top q x‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (hq.bounded x).1]; exact (hq.bounded x).2
  have i : Integrable fun x => mixed top q p n x * f x := by
    refine ((qf.bdd_mul (hp.measurableFraction.pow_const (n+1)).aestronglyMeasurable ⟨1, bound hp _⟩).add (pf.bdd_mul hq.measurableFraction.aestronglyMeasurable ⟨1, bound'⟩)).congr (.of_forall fun x => ?_)
    show fraction top p x ^ (n+1) * (q.pdf x * f x) + fraction top q x * (OrderFold.pdf top p n x * f x) = mixed top q p n x * f x
    unfold mixed; ring
  refine ⟨?_, i⟩
  have e : draws q.pdf (OrderFold.pdf top p n) (rank top) f = partialIntegral volume fun x => some (mixed top q p n x * f x) := by
    cases top
    · refine integrateScore hq.integrable (OrderFold.integrable hp.toFamily n) {z | z.1 < z.2} (measurableSet_lt measurable_fst measurable_snd)
        (fun x y t => min_eq_left (le_of_lt t)) (fun x y t => min_eq_right (le_of_not_gt t)) ?_ ?_ f qf pf
      · intro x
        rw [← tail]; exact integral_Ici_eq_integral_Ioi.symm
      · intro y
        simp only [Set.mem_setOf_eq, not_lt]
        exact base hq.toFamily y
    · refine integrateScore hq.integrable (OrderFold.integrable hp.toFamily n) {z | z.2 < z.1} (measurableSet_lt measurable_snd measurable_fst)
        (fun x y t => max_eq_left (le_of_lt t)) (fun x y t => max_eq_right (le_of_not_gt t)) ?_ ?_ f qf pf
      · intro x
        rw [← tail]; exact integral_Iic_eq_integral_Iio.symm
      · intro y
        simp only [Set.mem_setOf_eq, not_lt]
        exact base hq.toFamily y
  unfold draws at e
  simp_rw [fun x => Convolution.partial_of_integrable ((extreme_weighed hp n).slow (slow_at hf top x))] at e
  exact Option.some.inj ((Convolution.partial_of_integrable (hq.weighed.slow (left_slow hp hf (n+1)))).symm.trans (e.trans (Convolution.partial_of_integrable i)))

/-- The largest or the smallest one of `n+1` numbers. The first one is drawn by itself. -/
theorem Number.extreme {n : ℕ} (a : Number A p.pdf) : Number (.fold A n E (rank top)) (OrderFold.pdf top p n) := fun f hf u => by
  refine ⟨⟨fun r _ => extreme_sound hp H hf u r, ?_⟩, ?_⟩
  · rw [extreme_worth hp H hf]; exact (a _ (left_slow hp hf n) u).1
  · show A.test (worth E (rank top) u f n) u = _
    rw [extreme_worth hp H hf, (a _ (left_slow hp hf n) u).2]
    cases n with
    | zero => simp [OrderFold.pdf, left]
    | succ n =>
      rw [(last hp hp hf).1]
      refine congrArg some (integral_congr_ae (.of_forall fun x => ?_))
      show mixed top p p n x * f x = OrderFold.pdf top p (n+1) x * f x
      simp only [mixed, OrderFold.pdf, pow_succ, Nat.cast_add, Nat.cast_one]; ring

/-- The same where the first one has another density. -/
theorem Number.extreme_of (hq : Ranked top q) {n : ℕ} (a : Number A q.pdf) : Number (.fold A (n+1) E (rank top)) (mixed top q p n) := fun f hf u => by
  refine ⟨⟨fun r _ => extreme_sound hp H hf u r, ?_⟩, ?_⟩
  · rw [extreme_worth hp H hf]; exact (a _ (left_slow hp hf _) u).1
  · show A.test (worth E (rank top) u f (n+1)) u = _
    rw [extreme_worth hp H hf, (a _ (left_slow hp hf _) u).2, (last hp hq hf).1]

/-- The same for `n+1` numbers and one that is never left. -/
theorem Number.extreme_from {s : ℝ} (hs : ∀ y, p.pdf y = 0 ∨ rank top s y = y) {n : ℕ} : Number (.fold (.point s) (n+1) E (rank top)) (OrderFold.pdf top p n) := fun f hf u => by
  refine ⟨⟨fun r _ => extreme_sound hp H hf u r, trivial⟩, ?_⟩
  show some (worth E (rank top) u f (n+1) s) = _
  rw [extreme_worth hp H hf]
  refine congrArg some (integral_congr_ae (.of_forall fun y => ?_))
  show OrderFold.pdf top p n y * f (rank top s y) = _
  rcases hs y with e | e
  · simp [OrderFold.pdf, e]
  · rw [e]
end

/-- The density of the largest or the smallest one of `n` numbers, or nothing. -/
def others (top : Bool) (p : Profile) (n : ℕ) (x : ℝ) : ℝ := (n : ℝ) * p.pdf x * fraction top p x ^ (n-1)
/-- The same where it is behind `s`. -/
def behind (top : Bool) (s : ℝ) (p : Profile) (n : ℕ) (x : ℝ) : ℝ := if (if top then s < x else x < s) then others top p n x else 0

section
variable (h : Ranked top p) (s : ℝ)
private theorem others_next (n : ℕ) : others top p (n+1) = OrderFold.pdf top p n := funext fun x => by simp [others, OrderFold.pdf]
private theorem behind_indicator (n : ℕ) (g : ℝ → ℝ) : (fun x => behind top s p n x * g x) = (side top s)ᶜ.indicator fun x => others top p n x * g x := funext fun x => by
  cases top <;> by_cases hx : s < x <;> by_cases hx' : x < s <;> simp [behind, side, Set.indicator, hx, hx']
include h
theorem behind_weighed (n : ℕ) : Weighed (behind top s p n) := by
  have b (g : ℝ → ℝ) (hg : Integrable fun x => others top p n x * g x) : Integrable fun x => behind top s p n x * g x := by
    rw [behind_indicator]; exact hg.indicator (side_set top s).compl
  have w : Weighed (others top p n) := by
    cases n with
    | zero => rw [show others top p 0 = fun _ => 0 from funext fun x => by simp [others]]; exact ⟨measurable_const, integrable_zero _ _ _, by simp⟩
    | succ n => rw [others_next]; exact extreme_weighed h n
  refine ⟨?_, by simpa using b (fun _ => 1) (by simpa using w.integrable), b _ w.mean⟩
  have e := behind_indicator (top := top) (p := p) s n fun _ => 1
  simp only [mul_one] at e
  show Measurable fun x => behind top s p n x
  rw [e]; exact w.measurable.indicator (side_set top s).compl

private theorem left_partly {f : ℝ → ℝ} (hf : Slow abs f) (n : ℕ) : left top p f n s = fraction top p s ^ n * f s + ∫ x, behind top s p n x * f x := by
  cases n with
  | zero => simp [left, behind, others]
  | succ n =>
    have i := (extreme_weighed h n).slow (slow_at hf top s)
    show (∫ y, OrderFold.pdf top p n y * f (rank top s y)) = _
    rw [← integral_add_compl (side_set top s) i, behind_indicator, integral_indicator (side_set top s).compl, others_next]
    congr 1
    · rw [← OrderFold.cumulative h.toFamily n, ← integral_mul_const]
      refine setIntegral_congr_fun (side_set top s) fun y hy => ?_
      have : rank top s y = s := by cases top <;> simp only [side, if_true, Bool.false_eq_true, if_false, Set.mem_Iic, Set.mem_Ici] at hy <;> simp [rank, hy]
      show _ * f (rank top s y) = _
      rw [this]
    · refine setIntegral_congr_fun (side_set top s).compl fun y hy => ?_
      have : rank top s y = y := by cases top <;> simp only [side, if_true, Bool.false_eq_true, if_false, Set.mem_compl_iff, Set.mem_Iic, Set.mem_Ici, not_le] at hy <;> simp [rank, le_of_lt hy]
      show _ * f (rank top s y) = _
      rw [this]
theorem behind_total (n : ℕ) : fraction top p s ^ n + (∫ x, behind top s p n x) = 1 := by
  have e := left_partly h s (f := fun _ => 1) (slow_bounded (.constant 1)) n
  simp only [mul_one] at e
  rw [← e]
  cases n with
  | zero => rfl
  | succ n => simpa [left] using OrderFold.total h.toFamily n

/-- The largest or the smallest one of `s` and `n` numbers. -/
theorem Number.extreme_with {E : Source ℝ} (H : Number E p.pdf) (n : ℕ) : Partly (.fold (.point s) n E (rank top)) (fraction top p s ^ n) s (behind top s p n) := fun f hf u => by
  refine ⟨⟨fun r _ => extreme_sound h H hf u r, trivial⟩, ?_⟩
  show some (worth E (rank top) u f n s) = _
  rw [extreme_worth h H hf, left_partly h s hf]
end

theorem mixed_weighed (hp : Ranked top p) (hq : Ranked top q) (n : ℕ) : Weighed (mixed top q p n) := by
  have w := extreme_weighed hp n
  refine ⟨((hq.measurable.mul (hp.measurableFraction.pow_const _)).add (w.measurable.mul hq.measurableFraction)), ?_, (last hp hq (f := fun x => x) (by simpa using slow_number 1)).2⟩
  simpa using (last (n := n) hp hq (f := fun _ => 1) (slow_bounded (.constant 1))).2
theorem mixed_total (hp : Ranked top p) (hq : Ranked top q) (n : ℕ) : (∫ x, mixed top q p n x) = 1 := by
  have e := (last (n := n) hp hq (f := fun _ => 1) (slow_bounded (.constant 1))).1
  have t := OrderFold.total hp.toFamily n
  simp only [mul_one, left] at e
  rw [← e, integral_mul_const, t, hq.mass, one_mul]

theorem box_from_above {l u s : ℝ} (h : s ≤ l) (y : ℝ) : (box l u).pdf y = 0 ∨ rank true s y = y := by
  by_cases hy : y ∈ Set.Icc l u
  · exact .inr (max_eq_right (h.trans hy.1))
  · exact .inl (show (Set.Icc l u).indicator (fun _ => (u - l)⁻¹) y = 0 from Set.indicator_of_not_mem hy _)
theorem box_from_below {l u s : ℝ} (h : u ≤ s) (y : ℝ) : (box l u).pdf y = 0 ∨ rank false s y = y := by
  by_cases hy : y ∈ Set.Icc l u
  · exact .inr (min_eq_right (hy.2.trans h))
  · exact .inl (show (Set.Icc l u).indicator (fun _ => (u - l)⁻¹) y = 0 from Set.indicator_of_not_mem hy _)

/-! Means. -/
theorem pair_mean_above {m v : ℝ} (h : 0 < v) : (∫ x, OrderFold.pdf true (bell m v) 1 x * x) = m + Real.sqrt (v / Real.pi) := by
  simp only [OrderFold.pdf, Nat.cast_one]; exact (pair_mean true m h).trans (by simp)
theorem pair_mean_below {m v : ℝ} (h : 0 < v) : (∫ x, OrderFold.pdf false (bell m v) 1 x * x) = m - Real.sqrt (v / Real.pi) := by
  simp only [OrderFold.pdf, Nat.cast_one]; exact (pair_mean false m h).trans (by simp [sub_eq_add_neg])
private theorem triple_mean {m v : ℝ} (h : 0 < v) : (∫ x, OrderFold.pdf top (bell m v) 2 x * x) = m + (if top then 1 else -1) * (3/2) * Real.sqrt (v / Real.pi) := by
  have mass := OrderFold.total (bell_ranked (top := top) (m := m) h).toFamily 2
  simp only [OrderFold.pdf, Nat.cast_ofNat] at mass ⊢
  exact third top m h mass
theorem triple_mean_above {m v : ℝ} (h : 0 < v) : (∫ x, OrderFold.pdf true (bell m v) 2 x * x) = m + 3 / 2 * Real.sqrt (v / Real.pi) := (triple_mean h).trans (by simp)
theorem triple_mean_below {m v : ℝ} (h : 0 < v) : (∫ x, OrderFold.pdf false (bell m v) 2 x * x) = m - 3 / 2 * Real.sqrt (v / Real.pi) := (triple_mean h).trans (by simp only [Bool.false_eq_true, if_false]; ring)

/-! The mean of the largest or the smallest one of `s` and `n` numbers between `e` and `e + c`. -/

private def between (e c : ℝ) (n : ℕ) (s : ℝ) : ℝ := e + c - c / ((n : ℝ) + 1) * (1 - ((s - e) / c) ^ (n+1))
private theorem between_next (e s : ℝ) {c : ℝ} (hc : c ≠ 0) (n : ℕ) : c⁻¹ * ((s - e) * between e c n s + ∫ v in s..(e + c), between e c n v) = between e c (n+1) s := by
  have n1 : ((n : ℝ) + 1) ≠ 0 := by positivity
  have n2 : ((n : ℝ) + 2) ≠ 0 := by positivity
  have d (v : ℝ) : HasDerivAt (fun v => (e + c) * v - c / ((n : ℝ) + 1) * (v - c / ((n : ℝ) + 2) * ((v - e) / c) ^ (n+2))) (between e c n v) v := by
    have a : HasDerivAt (fun v => ((v - e) / c) ^ (n+2)) (((n+2 : ℕ) : ℝ) * ((v - e) / c) ^ (n+1) * (1 / c)) v := (((hasDerivAt_id v).sub_const e).div_const c).pow (n+2)
    have b := ((hasDerivAt_id v).const_mul (e + c)).sub (((hasDerivAt_id v).sub (a.const_mul (c / ((n : ℝ) + 2)))).const_mul (c / ((n : ℝ) + 1)))
    convert b using 1
    unfold between
    push_cast
    field_simp
    ring
  have k : Continuous (between e c n) := by unfold between; fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ => d v) (k.intervalIntegrable _ _)]
  have one : (e + c - e) / c = 1 := by rw [add_sub_cancel_left, div_self hc]
  unfold between
  rw [one, one_pow]
  push_cast
  have p : ((s - e) / c) ^ (n + 1 + 1) = ((s - e) / c) ^ (n + 1) * ((s - e) / c) := pow_succ _ _
  rw [p]
  generalize ((s - e) / c) ^ (n + 1) = t
  field_simp
  ring

section
variable {l u : ℝ} (h : l < u)
include h
private theorem box_test (g : ℝ → ℝ) : (∫ v, (box l u).pdf v * g v) = (u - l)⁻¹ * ∫ v in l..u, g v := by
  rw [intervalIntegral.integral_of_le h.le, ← integral_Icc_eq_integral_Ioc, ← integral_const_mul, ← integral_indicator measurableSet_Icc]
  refine integral_congr_ae (.of_forall fun v => ?_)
  by_cases hv : v ∈ Set.Icc l u <;> simp [box, Uniform.pdf, hv]
private theorem above_mean : ∀ (n : ℕ) {s : ℝ}, l ≤ s → s ≤ u → left true (box l u) (fun x => x) n s = between l (u - l) n s
  | 0, s, _, _ => by
    have : u - l ≠ 0 := sub_ne_zero.2 h.ne'
    show s = _
    unfold between
    field_simp
  | n + 1, s, hs, hs' => by
    have k : Continuous (between l (u - l) n) := by unfold between; fun_prop
    rw [← left_next (box_ranked h) (by simpa using slow_number 1), box_test h, ← between_next l s (sub_ne_zero.2 h.ne') n]
    congr 1
    have a : (∫ v in l..s, left true (box l u) (fun x => x) n (rank true s v)) = (s - l) * between l (u - l) n s := by
      rw [intervalIntegral.integral_congr (g := fun _ => between l (u - l) n s) fun v hv => ?_, intervalIntegral.integral_const, smul_eq_mul]
      rw [Set.uIcc_of_le hs] at hv
      show left _ _ _ n (max s v) = _
      rw [max_eq_left hv.2, above_mean n hs hs']
    have b : (∫ v in s..u, left true (box l u) (fun x => x) n (rank true s v)) = ∫ v in s..(l + (u - l)), between l (u - l) n v := by
      rw [add_sub_cancel]
      refine intervalIntegral.integral_congr fun v hv => ?_
      rw [Set.uIcc_of_le hs'] at hv
      show left _ _ _ n (max s v) = _
      rw [max_eq_right hv.1, above_mean n (hs.trans hv.1) hv.2]
    rw [← a, ← b]
    have i (x y : ℝ) (hx : l ≤ x) (hxy : x ≤ y) (hy : y ≤ u) : IntervalIntegrable (fun v => left true (box l u) (fun x => x) n (rank true s v)) volume x y := by
      have c : Continuous fun v => between l (u - l) n (max s v) := k.comp (continuous_const.max continuous_id)
      refine (c.intervalIntegrable x y).congr ?_
      refine ae_restrict_of_forall_mem measurableSet_uIoc fun v hv => ?_
      rw [Set.uIoc_of_le hxy] at hv
      exact (above_mean n (hs.trans (le_max_left _ _)) (max_le hs' (hv.2.trans hy))).symm
    exact (intervalIntegral.integral_add_adjacent_intervals (i l s le_rfl hs hs') (i s u hs hs' le_rfl)).symm
private theorem below_mean : ∀ (n : ℕ) {s : ℝ}, l ≤ s → s ≤ u → left false (box l u) (fun x => x) n s = between u (l - u) n s
  | 0, s, _, _ => by
    have : l - u ≠ 0 := sub_ne_zero.2 h.ne
    show s = _
    unfold between
    field_simp
  | n + 1, s, hs, hs' => by
    have k : Continuous (between u (l - u) n) := by unfold between; fun_prop
    rw [← left_next (box_ranked h) (by simpa using slow_number 1), box_test h, ← between_next u s (sub_ne_zero.2 h.ne) n, show (l - u)⁻¹ = -(u - l)⁻¹ by rw [← inv_neg, neg_sub], neg_mul, ← mul_neg]
    congr 1
    have a : (∫ v in s..u, left false (box l u) (fun x => x) n (rank false s v)) = (u - s) * between u (l - u) n s := by
      rw [intervalIntegral.integral_congr (g := fun _ => between u (l - u) n s) fun v hv => ?_, intervalIntegral.integral_const, smul_eq_mul]
      rw [Set.uIcc_of_le hs'] at hv
      show left _ _ _ n (min s v) = _
      rw [min_eq_left hv.1, below_mean n hs hs']
    have b : (∫ v in l..s, left false (box l u) (fun x => x) n (rank false s v)) = ∫ v in l..s, between u (l - u) n v := by
      refine intervalIntegral.integral_congr fun v hv => ?_
      rw [Set.uIcc_of_le hs] at hv
      show left _ _ _ n (min s v) = _
      rw [min_eq_right hv.2, below_mean n hv.1 (hv.2.trans hs')]
    have r : (∫ v in s..(u + (l - u)), between u (l - u) n v) = -∫ v in l..s, between u (l - u) n v := by
      rw [add_sub_cancel]; exact intervalIntegral.integral_symm _ _
    rw [r, ← b, show (s - u) * between u (l - u) n s = -((u - s) * between u (l - u) n s) by ring, ← a, neg_add, neg_neg, neg_neg, add_comm]
    have i (x y : ℝ) (hx : l ≤ x) (hxy : x ≤ y) (hy : y ≤ u) : IntervalIntegrable (fun v => left false (box l u) (fun x => x) n (rank false s v)) volume x y := by
      have c : Continuous fun v => between u (l - u) n (min s v) := k.comp (continuous_const.min continuous_id)
      refine (c.intervalIntegrable x y).congr ?_
      refine ae_restrict_of_forall_mem measurableSet_uIoc fun v hv => ?_
      rw [Set.uIoc_of_le hxy] at hv
      exact (below_mean n (le_min hs (hx.trans hv.1.le)) ((min_le_left _ _).trans hs')).symm
    exact (intervalIntegral.integral_add_adjacent_intervals (i l s le_rfl hs hs') (i s u hs hs' le_rfl)).symm

omit h in
private theorem left_all {s : ℝ} (hs : ∀ y, (box l u).pdf y = 0 ∨ rank top s y = y) (n : ℕ) : (∫ x, OrderFold.pdf top (box l u) n x * x) = left top (box l u) (fun x => x) (n+1) s :=
  integral_congr_ae (.of_forall fun y => by
    show OrderFold.pdf top (box l u) n y * y = OrderFold.pdf top (box l u) n y * rank top s y
    rcases hs y with e | e
    · simp [OrderFold.pdf, e]
    · rw [e])
theorem box_mean_above (n : ℕ) : (∫ x, OrderFold.pdf true (box l u) n x * x) = u - (u - l) / ((n : ℝ) + 2) := by
  rw [left_all (box_from_above le_rfl), above_mean h _ le_rfl h.le, between, sub_self, zero_div, zero_pow (Nat.succ_ne_zero _)]
  push_cast; ring
theorem box_mean_below (n : ℕ) : (∫ x, OrderFold.pdf false (box l u) n x * x) = l + (u - l) / ((n : ℝ) + 2) := by
  rw [left_all (box_from_below le_rfl), below_mean h _ h.le le_rfl, between, sub_self, zero_div, zero_pow (Nat.succ_ne_zero _)]
  push_cast; ring
theorem box_mean_with_above {s : ℝ} (hs : l ≤ s) (hs' : s ≤ u) (n : ℕ) : fraction true (box l u) s ^ n * s + (∫ x, behind true s (box l u) n x * x) = u - (u - l) / ((n : ℝ) + 1) * (1 - ((s - l) / (u - l)) ^ (n+1)) := by
  rw [← left_partly (box_ranked h) s (f := fun x => x) (by simpa using slow_number 1), above_mean h n hs hs', between, add_sub_cancel]
theorem box_mean_with_below {s : ℝ} (hs : l ≤ s) (hs' : s ≤ u) (n : ℕ) : fraction false (box l u) s ^ n * s + (∫ x, behind false s (box l u) n x * x) = l + (u - l) / ((n : ℝ) + 1) * (1 - ((u - s) / (u - l)) ^ (n+1)) := by
  rw [← left_partly (box_ranked h) s (f := fun x => x) (by simpa using slow_number 1), below_mean h n hs hs', between, add_sub_cancel, show (s - u) / (l - u) = (u - s) / (u - l) by rw [← neg_sub u s, ← neg_sub u l, neg_div_neg_eq]]
  ring
end

/-- The constant never comes back once a number is drawn. -/
theorem mean_outside (h : Ranked top p) {s : ℝ} (hs : ∀ y, p.pdf y = 0 ∨ rank top s y = y) {m : ℕ → ℝ} (hm : ∀ n, (∫ x, OrderFold.pdf top p n x * x) = m n) (n : ℕ) :
    fraction top p s ^ n * s + (∫ x, behind top s p n x * x) = if n = 0 then s else m (n-1) := by
  rw [← left_partly h s (f := fun x => x) (by simpa using slow_number 1)]
  cases n with
  | zero => rfl
  | succ n =>
    rw [if_neg (Nat.succ_ne_zero n), Nat.add_sub_cancel, ← hm]
    refine integral_congr_ae (.of_forall fun y => ?_)
    show OrderFold.pdf top p n y * rank top s y = _
    rcases hs y with e | e
    · simp [OrderFold.pdf, e]
    · rw [e]
/-- The constant always stays. -/
theorem mean_beyond (h : Ranked top p) {s : ℝ} (hs : ∀ y, p.pdf y = 0 ∨ rank top s y = s) (n : ℕ) : fraction top p s ^ n * s + (∫ x, behind top s p n x * x) = s := by
  rw [← left_partly h s (f := fun x => x) (by simpa using slow_number 1)]
  cases n with
  | zero => rfl
  | succ n =>
    show (∫ y, OrderFold.pdf top p n y * rank top s y) = s
    rw [show (fun y => OrderFold.pdf top p n y * rank top s y) = fun y => OrderFold.pdf top p n y * s from funext fun y => ?_, integral_mul_const, OrderFold.total h.toFamily, one_mul]
    rcases hs y with e | e
    · simp [OrderFold.pdf, e]
    · rw [e]
theorem box_beyond_above {l u s : ℝ} (h : u ≤ s) (y : ℝ) : (box l u).pdf y = 0 ∨ rank true s y = s := by
  by_cases hy : y ∈ Set.Icc l u
  · exact .inr (max_eq_left (hy.2.trans h))
  · exact .inl (show (Set.Icc l u).indicator (fun _ => (u - l)⁻¹) y = 0 from Set.indicator_of_not_mem hy _)
theorem box_beyond_below {l u s : ℝ} (h : s ≤ l) (y : ℝ) : (box l u).pdf y = 0 ∨ rank false s y = s := by
  by_cases hy : y ∈ Set.Icc l u
  · exact .inr (min_eq_left (h.trans hy.1))
  · exact .inl (show (Set.Icc l u).indicator (fun _ => (u - l)⁻¹) y = 0 from Set.indicator_of_not_mem hy _)

#qsym_check_axioms mean_outside
#qsym_check_axioms mean_beyond
#qsym_check_axioms box_mean_with_above
#qsym_check_axioms box_mean_with_below
#qsym_check_axioms number_drawn
#qsym_check_axioms Number.law
#qsym_check_axioms Number.mean
#qsym_check_axioms Number.extreme
#qsym_check_axioms Number.extreme_of
#qsym_check_axioms Number.extreme_from
#qsym_check_axioms Number.extreme_with
#qsym_check_axioms Partly.law
#qsym_check_axioms Partly.mean
end QSym.Distribution.Rows
