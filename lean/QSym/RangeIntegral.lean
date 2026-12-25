import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Topology.Order.ExtendFrom
import QSym.AxiomCheck

/-!
The integral of a function over an open range, which can be infinite in both
directions, by an antiderivative with limits at the ends. If the function is
not negative, its integral exists.
-/
noncomputable section
namespace QSym.Distribution.Range
open MeasureTheory Set Filter Topology

/-- The numbers between two ends, of which either can be missing. -/
def Between (lo hi : Option ℝ) : Set ℝ := {x | (∀ a, lo = some a → a < x) ∧ ∀ b, hi = some b → x < b}

/-- The approach to the lower end from above, and to the upper one from below. -/
def start : Option ℝ → Filter ℝ
  | some a => 𝓝[>] a
  | none => atBot
def stop : Option ℝ → Filter ℝ
  | some b => 𝓝[<] b
  | none => atTop

theorem between_some (a b : ℝ) : Between (some a) (some b) = Ioo a b := by ext x; simp [Between]
theorem between_above (a : ℝ) : Between (some a) none = Ioi a := by ext x; simp [Between]
theorem between_below (b : ℝ) : Between none (some b) = Iio b := by ext x; simp [Between]
theorem between_none : Between none none = univ := by ext x; simp [Between]

theorem between_measurable : ∀ lo hi : Option ℝ, MeasurableSet (Between lo hi)
  | some a, some b => by rw [between_some]; exact measurableSet_Ioo
  | some a, none => by rw [between_above]; exact measurableSet_Ioi
  | none, some b => by rw [between_below]; exact measurableSet_Iio
  | none, none => by rw [between_none]; exact MeasurableSet.univ

theorem between_open : ∀ lo hi : Option ℝ, IsOpen (Between lo hi)
  | some a, some b => by rw [between_some]; exact isOpen_Ioo
  | some a, none => by rw [between_above]; exact isOpen_Ioi
  | none, some b => by rw [between_below]; exact isOpen_Iio
  | none, none => by rw [between_none]; exact isOpen_univ

theorem between_nonempty : ∀ {lo hi : Option ℝ}, (∀ a b, lo = some a → hi = some b → a < b) → (Between lo hi).Nonempty
  | some a, some b, h => by rw [between_some]; exact nonempty_Ioo.2 (h a b rfl rfl)
  | some a, none, _ => by rw [between_above]; exact nonempty_Ioi
  | none, some b, _ => by rw [between_below]; exact nonempty_Iio
  | none, none, _ => by rw [between_none]; exact univ_nonempty

/-- The integral of `g` over a set is `v`. -/
def Integral (g : ℝ → ℝ) (s : Set ℝ) (v : ℝ) : Prop := IntegrableOn g s ∧ ∫ x in s, g x = v

variable {g F : ℝ → ℝ} {A B : ℝ}

theorem Integral.congr {s t : Set ℝ} {v : ℝ} (h : Integral g s v) (e : s =ᵐ[volume] t) : Integral g t v :=
  ⟨h.1.congr_set_ae e.symm, (setIntegral_congr_set e.symm).trans h.2⟩

theorem Integral.union {s t : Set ℝ} {u v : ℝ} (hs : Integral g s u) (ht : Integral g t v) (d : Disjoint s t) (m : MeasurableSet t) : Integral g (s ∪ t) (u + v) :=
  ⟨hs.1.union ht.1, by rw [setIntegral_union d m hs.1 ht.1, hs.2, ht.2]⟩

/-- What is known of the function. -/
def Fit (g : ℝ → ℝ) (s : Set ℝ) : Prop := (∀ x ∈ s, 0 ≤ g x) ∨ IntegrableOn g s

theorem Fit.mono {s t : Set ℝ} (h : Fit g t) (l : s ⊆ t) : Fit g s := h.imp (fun h x hx => h x (l hx)) fun h => h.mono_set l

private theorem finite {a b : ℝ} (hab : a < b) (hd : ∀ x ∈ Ioo a b, HasDerivAt F (g x) x) (hn : Fit g (Ioo a b))
    (hA : Tendsto F (𝓝[>] a) (𝓝 A)) (hB : Tendsto F (𝓝[<] b) (𝓝 B)) : Integral g (Ioo a b) (B - A) := by
  have c : ContinuousOn F (Ioo a b) := fun x hx => (hd x hx).continuousAt.continuousWithinAt
  have e : ∀ x ∈ Ioo a b, HasDerivAt (extendFrom (Ioo a b) F) (g x) x := fun x hx =>
    (hd x hx).congr_of_eventuallyEq <| by
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
      exact extendFrom_eq (subset_closure hy) (c y hy)
  have i : IntegrableOn g (Ioc a b) := hn.elim (intervalIntegral.integrableOn_deriv_of_nonneg (continuousOn_Icc_extendFrom_Ioo hab.ne c hA hB) e) integrableOn_Ioc_iff_integrableOn_Ioo.2
  refine ⟨i.mono_set Ioo_subset_Ioc_self, ?_⟩
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab.le]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hab hd ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).2 i) hA hB

private theorem above {a : ℝ} (hd : ∀ x ∈ Ici a, HasDerivAt F (g x) x) (hn : Fit g (Ioi a)) (hB : Tendsto F atTop (𝓝 B)) : Integral g (Ioi a) (B - F a) := by
  have i : IntegrableOn g (Ioi a) := hn.elim (fun hn => integrableOn_Ioi_deriv_of_nonneg' hd hn hB) id
  exact ⟨i, integral_Ioi_of_hasDerivAt_of_tendsto' hd i hB⟩

private theorem below {b : ℝ} (hd : ∀ x ∈ Iic b, HasDerivAt F (g x) x) (hn : Fit g (Iio b)) (hA : Tendsto F atBot (𝓝 A)) : Integral g (Iio b) (F b - A) := by
  have d : ∀ x ∈ Ici (-b), HasDerivAt (fun x => -F (-x)) (g (-x)) x := fun x hx => by
    have := ((hd (-x) (by simpa [neg_le] using hx)).comp x (hasDerivAt_neg x)).neg
    simpa using this
  have i' : IntegrableOn g (Iio b) := hn.elim (fun hn => by
    have i := integrableOn_Ioi_deriv_of_nonneg' d (fun x hx => hn (-x) (by have : -b < x := hx; show -x < b; linarith)) ((hA.comp tendsto_neg_atTop_atBot).neg)
    simpa using i.comp_neg_Iio) id
  refine ⟨i', ?_⟩
  rw [← integral_Iic_eq_integral_Iio]
  exact integral_Iic_of_hasDerivAt_of_tendsto' hd (integrableOn_Iic_iff_integrableOn_Iio.2 i') hA

/-- The fundamental theorem for such ranges. -/
theorem antiderivative : ∀ {lo hi : Option ℝ}, (∀ a b, lo = some a → hi = some b → a < b) → (∀ x ∈ Between lo hi, HasDerivAt F (g x) x) →
    Fit g (Between lo hi) → Tendsto F (start lo) (𝓝 A) → Tendsto F (stop hi) (𝓝 B) → Integral g (Between lo hi) (B - A)
  | some a, some b, ne, hd, hn, hA, hB => by
    rw [between_some] at hd hn ⊢
    exact finite (ne a b rfl rfl) hd hn hA hB
  | some a, none, _, hd, hn, hA, hB => by
    rw [between_above] at hd hn ⊢
    have l : a < a + 1 := lt_add_one a
    have p := finite l (fun x hx => hd x hx.1) (hn.mono fun x hx => hx.1) hA ((hd (a + 1) l).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    have q := above (a := a + 1) (fun x hx => hd x (l.trans_le hx)) (hn.mono fun x hx => l.trans hx) hB
    have u := p.union q (disjoint_left.2 fun x hx hy => absurd hx.2 (not_lt.2 (le_of_lt hy))) measurableSet_Ioi
    rw [show F (a + 1) - A + (B - F (a + 1)) = B - A by ring] at u
    refine u.congr ?_
    have e : Ioi a = Ioo a (a + 1) ∪ Ici (a + 1) := (Ioo_union_Ici_eq_Ioi l).symm
    rw [e]; exact (ae_eq_refl _).union Ioi_ae_eq_Ici
  | none, some b, _, hd, hn, hA, hB => by
    rw [between_below] at hd hn ⊢
    have l : b - 1 < b := sub_one_lt b
    have p := finite l (fun x hx => hd x hx.2) (hn.mono fun x hx => hx.2) ((hd (b - 1) l).continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hB
    have q := below (b := b - 1) (fun x hx => hd x (lt_of_le_of_lt hx l)) (hn.mono fun x hx => lt_trans hx l) hA
    have u := q.union p (disjoint_left.2 fun x hx hy => absurd hx (not_lt.2 (le_of_lt hy.1))) measurableSet_Ioo
    rw [show F (b - 1) - A + (B - F (b - 1)) = B - A by ring] at u
    refine u.congr ?_
    have e : Iio b = Iic (b - 1) ∪ Ioo (b - 1) b := (Iic_union_Ioo_eq_Iio l).symm
    rw [e]; exact Iio_ae_eq_Iic.union (ae_eq_refl _)
  | none, none, _, hd, hn, hA, hB => by
    rw [between_none] at hd hn ⊢
    have p := below (b := 0) (fun x _ => hd x trivial) (hn.mono (subset_univ _)) hA
    have q := above (a := 0) (fun x _ => hd x trivial) (hn.mono (subset_univ _)) hB
    have u := p.union q (disjoint_left.2 fun x hx hy => absurd (show x < 0 from hx) (not_lt.2 (le_of_lt hy))) measurableSet_Ioi
    rw [show F 0 - A + (B - F 0) = B - A by ring] at u
    refine u.congr ?_
    have e : (univ : Set ℝ) = Iic 0 ∪ Ioi 0 := Iic_union_Ioi.symm
    rw [e]; exact Iio_ae_eq_Iic.union (ae_eq_refl _)
#qsym_check_axioms antiderivative

/-- A range that is cut in two. -/
theorem Integral.cut {lo hi : Option ℝ} {e u v : ℝ} (hl : ∀ a, lo = some a → a ≤ e) (hr : ∀ b, hi = some b → e ≤ b)
    (hu : Integral g (Between lo (some e)) u) (hv : Integral g (Between (some e) hi) v) : Integral g (Between lo hi) (u + v) := by
  have d : Disjoint (Between lo (some e)) (Between (some e) hi) := disjoint_left.2 fun x hx hy => absurd (hx.2 e rfl) (not_lt.2 (hy.1 e rfl).le)
  refine (hu.union hv d (between_measurable _ _)).congr ?_
  have s : Between lo (some e) ∪ Between (some e) hi ⊆ Between lo hi := by
    rintro x (hx | hx)
    · exact ⟨hx.1, fun b hb => (hx.2 e rfl).trans_le (hr b hb)⟩
    · exact ⟨fun a ha => (hl a ha).trans_lt (hx.1 e rfl), hx.2⟩
  refine (s.eventuallyLE).antisymm ?_
  have n : ∀ᵐ x : ℝ, x ≠ e := by simp [ae_iff, measure_singleton]
  filter_upwards [n] with x hx h
  rcases lt_or_gt_of_ne hx with l | l
  · exact Or.inl ⟨h.1, fun b hb => by cases hb; exact l⟩
  · exact Or.inr ⟨fun a ha => by cases ha; exact l, h.2⟩
#qsym_check_axioms Integral.cut

end QSym.Distribution.Range
