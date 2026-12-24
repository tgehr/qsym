import QSym.GaussianAffine
import QSym.Projected
import QSym.ProjectionExt
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Rows of real numbers that depend affinely on independent normal draws. For
bounded measurable tests, and for the means of the entries, the law of such a
row is given by its centre and by the covariances of its entries. -/
noncomputable section
namespace QSym.Distribution.Normal
open MeasureTheory Gaussian
variable {n : ℕ}

/-- A row of numbers, where missing ones are zero. -/
def rowOf : (n : ℕ) → List ℝ → Fin n → ℝ
  | 0, _ => Fin.elim0
  | n + 1, [] => Fin.cases 0 (rowOf n [])
  | n + 1, x :: xs => Fin.cases x (rowOf n xs)

theorem rowOf_apply : ∀ {n : ℕ} (l : List ℝ) (i : Fin n), rowOf n l i = l.getD i 0
  | 0, _, i => i.elim0
  | n + 1, [], i => by
    refine Fin.cases rfl (fun j => ?_) i
    exact rowOf_apply [] j
  | n + 1, x :: xs, i => by
    refine Fin.cases rfl (fun j => ?_) i
    exact rowOf_apply xs j

/-- A row after the draw `u`, which moves its entries by the slopes `a`. -/
def moved (a : Fin n → ℝ) (u : ℝ) (c : Fin n → ℝ) : Fin n → ℝ := fun i => a i * u + c i

/-- The mean of a test over independent draws around zero, of which the first
one is the outermost. Each has its slopes and its variance. -/
def spread (f : (Fin n → ℝ) → Option ℝ) : List ((Fin n → ℝ) × ℝ) → (Fin n → ℝ) → Option ℝ
  | [], c => f c
  | b :: bs, c => Affine.predict 0 b.2 fun u => spread f bs (moved b.1 u c)

/-- No variance is negative. -/
def Proper (bs : List ((Fin n → ℝ) × ℝ)) : Prop := ∀ b ∈ bs, 0 ≤ b.2

theorem Proper.head {b : (Fin n → ℝ) × ℝ} {bs : List ((Fin n → ℝ) × ℝ)} (h : Proper (b :: bs)) : 0 ≤ b.2 := h b List.mem_cons_self
theorem Proper.tail {b : (Fin n → ℝ) × ℝ} {bs : List ((Fin n → ℝ) × ℝ)} (h : Proper (b :: bs)) : Proper bs := fun x hx => h x (List.mem_cons_of_mem _ hx)

/-- The covariance of two entries. -/
def cov : List ((Fin n → ℝ) × ℝ) → Fin n → Fin n → ℝ
  | [], _, _ => 0
  | b :: bs, i, j => b.2 * (b.1 i * b.1 j) + cov bs i j

theorem cov_comm (i j : Fin n) : ∀ bs : List ((Fin n → ℝ) × ℝ), cov bs i j = cov bs j i
  | [] => rfl
  | b :: bs => congrArg₂ (fun x y => b.2 * x + y) (mul_comm _ _) (cov_comm i j bs)

theorem predict_constant {s : ℝ} (hs : 0 ≤ s) (t : Option ℝ) : Affine.predict 0 s (fun _ => t) = t := by
  unfold Affine.predict
  split_ifs with h
  · rfl
  · exact Affine.constant 0 (lt_of_le_of_ne hs (Ne.symm h)) t

/-- The slopes and the variance of a draw can have another scale. -/
theorem predict_scaled {s : ℝ} (hs : 0 ≤ s) (a : ℝ) (t : ℝ → Option ℝ) :
    Affine.predict 0 s (fun u => t (a * u)) = Affine.predict 0 (a ^ 2 * s) t := by
  by_cases h : s = 0
  · subst h; simp [Affine.predict]
  have pos := lt_of_le_of_ne hs (Ne.symm h)
  by_cases ha : a = 0
  · subst ha
    simp only [zero_mul, zero_pow two_ne_zero, Affine.predict, if_neg h, if_true]
    exact Affine.constant 0 pos _
  have p : a ^ 2 * s ≠ 0 := by positivity
  have e := Affine.change_axis 0 0 pos ha t
  simp only [add_zero, mul_zero] at e
  rw [Affine.predict, if_neg h, Affine.predict, if_neg p, e]

/-! Tests that every such row has a mean for. -/

theorem spread_one : ∀ (bs : List ((Fin n → ℝ) × ℝ)) (c : Fin n → ℝ), Proper bs → spread (fun _ => some 1) bs c = some 1
  | [], _, _ => rfl
  | b :: bs, c, h => by
    show Affine.predict 0 b.2 (fun u => spread _ bs _) = _
    simp_rw [spread_one bs _ h.tail]
    exact predict_constant h.head _

theorem predict_affine {s : ℝ} (hs : 0 ≤ s) (a c : ℝ) : Affine.predict 0 s (fun u => some (a * u + c)) = some c := by
  unfold Affine.predict
  split_ifs with h
  · exact congrArg some (by rw [mul_zero, zero_add])
  have hs := lt_of_le_of_ne hs (Ne.symm h)
  by_cases ha : a = 0
  · subst ha; simp only [zero_mul, zero_add]; exact Affine.constant 0 hs _
  show partialIntegral volume (fun u => Value.mul (some (pdf 0 s u)) (some (a * u + c))) = some c
  have h := shift_mean 0 hs (c / a)
  have e : (fun u => Value.mul (some (pdf 0 s u)) (some (a * u + c))) =
      fun u => Value.mul (some a) (some (pdf 0 s u * (u + c / a))) := funext fun u => by
    show some (pdf 0 s u * (a * u + c)) = some (a * (pdf 0 s u * (u + c / a)))
    have : a * (c / a) = c := mul_div_cancel₀ c ha
    exact congrArg some (by linear_combination -(pdf 0 s u) * this)
  rw [e, partialIntegral_scale_nonzero volume a ha, h, zero_add]
  show some (a * (c / a)) = some c
  rw [mul_div_cancel₀ c ha]

theorem spread_entry (i : Fin n) : ∀ (bs : List ((Fin n → ℝ) × ℝ)) (c : Fin n → ℝ), Proper bs → spread (fun x => some (x i)) bs c = some (c i)
  | [], _, _ => rfl
  | b :: bs, c, h => by
    show Affine.predict 0 b.2 (fun u => spread _ bs _) = _
    simp_rw [spread_entry i bs _ h.tail]
    exact predict_affine h.head _ _

/-! A measure for the law of a row: that of an image of independent draws. -/

open Projected

section
variable {α β : Type} [MeasurableSpace α] [MeasurableSpace β]

private def Represented (q : Option (D α)) : Prop :=
  ∃ μ : Measure α, IsFiniteMeasure μ ∧ ∀ f : α → ℝ, Measurable f →
    (∃ C, ∀ x, ‖f x‖ ≤ C) → pair q f = some (∫ x, f x ∂μ)

/-- An image with a parameter for previous draws. The noise space and
its law are independent of the parameter. -/
private def ParamImage (q : β → Option (D α)) : Prop :=
  ∃ (σ : Type) (_ : MeasurableSpace σ) (μ : Measure σ) (g : β × σ → α),
    IsProbabilityMeasure μ ∧ Measurable g ∧
      ∀ (b : β) (f : α → ℝ), Measurable f → (∃ C, ∀ x, ‖f x‖ ≤ C) →
        pair (q b) f = some (∫ w, f (g (b,w)) ∂μ)

private theorem represented {q : Option (D α)} (h : ParamImage (fun _ : Unit => q)) :
    Represented q := by
  obtain ⟨σ, _, μ, g, hμ, hg, he⟩ := h
  have hm : Measurable (fun w => g ((),w)) := hg.comp (measurable_const.prodMk measurable_id)
  refine ⟨μ.map (fun w => g ((),w)), inferInstance, fun f hf hb => ?_⟩
  rw [integral_map hm.aemeasurable hf.aestronglyMeasurable]
  exact he () f hf hb

private theorem imagePoint {p : β → α} (hp : Measurable p) :
    ParamImage (fun b => some (.dirac (p b)) : β → Option (D α)) := by
  refine ⟨Unit, inferInstance, Measure.dirac (), fun z => p z.1,
    inferInstance, hp.comp measurable_fst, ?_⟩
  intro b f _ _
  rw [integral_dirac]
  rfl

private def noise (v : ℝ) := volume.withDensity (fun z => ENNReal.ofReal (pdf 0 v z))

private theorem noise_probability {v : ℝ} (hv : 0 < v) : IsProbabilityMeasure (noise v) := by
  have h : 0 ≤ᵐ[volume] pdf 0 v :=
    Filter.Eventually.of_forall fun z => show 0 ≤ pdf 0 v z by unfold pdf; positivity
  constructor
  rw [noise, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (integrable 0 hv) h, integral 0 hv, ENNReal.ofReal_one]

private theorem noise_pair {v : ℝ} (hv : 0 < v) {u : ℝ → ℝ} (hu : Measurable u)
    (hb : ∃ C, ∀ x, ‖u x‖ ≤ C) :
    Affine.expect 0 v (fun x => some (u x)) = some (∫ z, u z ∂noise v) := by
  have hi : Integrable (fun z => pdf 0 v z * u z) :=
    ((integrable 0 hv).bdd_mul hu.aestronglyMeasurable hb).congr
      (Filter.Eventually.of_forall fun z => mul_comm _ _)
  have hp (z : ℝ) : 0 ≤ pdf 0 v z := by unfold pdf; positivity
  have hm : Measurable (fun z => ENNReal.ofReal (pdf 0 v z)) := by unfold pdf; fun_prop
  change partialIntegral volume (fun z => some (pdf 0 v z * u z)) = _
  rw [Convolution.partial_of_integrable hi, noise,
    integral_withDensity_eq_integral_toReal_smul hm
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) u]
  simp only [ENNReal.toReal_ofReal (hp _), smul_eq_mul]

private theorem imageDraw {v : ℝ} {k : β → ℝ → Option (D α)} (hv : 0 < v) (hk : ParamImage (fun z : β × ℝ => k z.1 z.2)) :
    ParamImage (fun b => bindValue (Convolution.law (pdf 0 v)) (some (k b))) := by
  obtain ⟨σ, _, μ, g, hμ, hg, he⟩ := hk
  letI := noise_probability hv
  let out (z : β × ℝ × σ) := g ((z.1, z.2.1), z.2.2)
  have ho : Measurable out := by unfold out; fun_prop
  refine ⟨ℝ × σ, inferInstance, (noise v).prod μ, out, inferInstance, ho, ?_⟩
  intro b f hf hb
  obtain ⟨C,hC⟩ := hb
  let F (z : ℝ × σ) := f (out (b,z))
  have hF : Measurable F := hf.comp (ho.comp (measurable_const.prodMk measurable_id))
  have hi : Integrable F ((noise v).prod μ) :=
    (integrable_const C).mono' hF.aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => hC _)
  let U (z : ℝ) := ∫ w, F (z,w) ∂μ
  have hU : Measurable U :=
    (StronglyMeasurable.integral_prod_right
      (f := fun z w => F (z,w)) hF.stronglyMeasurable).measurable
  have bound : ∃ C, ∀ z, ‖U z‖ ≤ C := by
    refine ⟨C, fun z => ?_⟩
    have h := norm_integral_le_of_norm_le_const (μ := μ) (f := fun w => F (z,w))
      (Filter.Eventually.of_forall fun w => hC _)
    simpa [U] using h
  change pair (bindValue (Convolution.law (pdf 0 v)) (some (k b))) f = _
  rw [pairing]
  change Affine.expect 0 v (fun x => pair (k b x) f) = some (∫ z, F z ∂(noise v).prod μ)
  rw [integral_prod _ hi]
  have step (z : ℝ) : pair (k b z) f = some (U z) := he (b,z) f hf ⟨C,hC⟩
  simp_rw [step]
  exact noise_pair hv hU bound

end

private def law : List ((Fin n → ℝ) × ℝ) → (Fin n → ℝ) → Option (D (Fin n → ℝ))
  | [], c => some (.dirac c)
  | b :: bs, c => if b.2 = 0 then law bs (moved b.1 0 c) else bindValue (Convolution.law (pdf 0 b.2)) (some fun u => law bs (moved b.1 u c))

private theorem law_pair (f : (Fin n → ℝ) → ℝ) : ∀ (bs : List ((Fin n → ℝ) × ℝ)) (c : Fin n → ℝ), pair (law bs c) f = spread (some ∘ f) bs c
  | [], _ => rfl
  | b :: bs, c => by
    unfold law spread Affine.predict
    split_ifs with h
    · exact law_pair f bs _
    · rw [pairing]
      simp_rw [law_pair f bs]
      rfl

private theorem image_comp {α β γ : Type} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] {q : β → Option (D α)} (h : ParamImage q)
    {g : γ → β} (hg : Measurable g) : ParamImage fun c => q (g c) := by
  obtain ⟨σ, m, μ, k, hμ, hk, he⟩ := h
  exact ⟨σ, m, μ, fun z => k (g z.1, z.2), hμ, by fun_prop, fun c f hf hb => he (g c) f hf hb⟩

private theorem law_image : ∀ (bs : List ((Fin n → ℝ) × ℝ)), Proper bs → ParamImage (law bs)
  | [], _ => imagePoint measurable_id
  | b :: bs, h => by
    have ih := law_image bs h.tail
    by_cases hb : b.2 = 0
    · have e : law (b :: bs) = fun c => law bs (moved b.1 0 c) := funext fun c => if_pos hb
      rw [e]
      exact image_comp ih (by unfold moved; fun_prop)
    · have e : law (b :: bs) = fun c => bindValue (Convolution.law (pdf 0 b.2)) (some fun u => law bs (moved b.1 u c)) := funext fun c => if_neg hb
      rw [e]
      exact imageDraw (lt_of_le_of_ne h.head (Ne.symm hb))
        (image_comp (g := fun z : (Fin n → ℝ) × ℝ => moved b.1 z.2 z.1) ih (by unfold moved; fun_prop))

private theorem line_square (t : Fin n → ℝ) (b : (Fin n → ℝ) × ℝ) (bs : List ((Fin n → ℝ) × ℝ)) :
    ∑ i, ∑ j, t i * t j * cov (b :: bs) i j = (∑ i, t i * b.1 i) ^ 2 * b.2 + ∑ i, ∑ j, t i * t j * cov bs i j := by
  rw [sq, Finset.sum_mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  show t i * t j * (b.2 * (b.1 i * b.1 j) + cov bs i j) = _
  ring

private theorem line_nonneg (t : Fin n → ℝ) : ∀ bs : List ((Fin n → ℝ) × ℝ), Proper bs → 0 ≤ ∑ i, ∑ j, t i * t j * cov bs i j
  | [], _ => by simp [cov]
  | b :: bs, h => by rw [line_square]; exact add_nonneg (mul_nonneg (sq_nonneg _) h.head) (line_nonneg t bs h.tail)

/-- The projection of a row on a line is one normal number. -/
private theorem spread_line (t : Fin n → ℝ) (g : ℝ → ℝ) (hg : Measurable g) (hb : ∃ C, ∀ x, ‖g x‖ ≤ C) : ∀ (bs : List ((Fin n → ℝ) × ℝ)) (c : Fin n → ℝ), Proper bs →
    spread (some ∘ fun x => g (∑ i, t i * x i)) bs c = Affine.predict (∑ i, t i * c i) (∑ i, ∑ j, t i * t j * cov bs i j) (some ∘ g)
  | [], c, _ => by
    simp only [cov, mul_zero, Finset.sum_const_zero]
    exact (if_pos rfl).symm
  | b :: bs, c, h => by
    have line (u : ℝ) : ∑ i, t i * moved b.1 u c i = (∑ i, t i * b.1 i) * u + ∑ i, t i * c i := by
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by unfold moved; ring
    show Affine.predict 0 b.2 (fun u => spread _ bs (moved b.1 u c)) = _
    simp_rw [spread_line t g hg hb bs _ h.tail, line, line_square]
    by_cases hv : b.2 = 0
    · rw [Affine.predict, if_pos hv, hv, mul_zero, mul_zero, zero_add, zero_add]
    · rw [Affine.predict, if_neg hv, Affine.fold 0 _ _ (lt_of_le_of_ne h.head (Ne.symm hv)) (line_nonneg t bs h.tail) g hg hb, mul_zero, zero_add]

private theorem spread_unique (f : (Fin n → ℝ) → ℝ) (hf : Measurable f) (hb : ∃ C, ∀ x, ‖f x‖ ≤ C) {bs bs' : List ((Fin n → ℝ) × ℝ)}
    (h : Proper bs) (h' : Proper bs') (e : cov bs = cov bs') (c : Fin n → ℝ) : spread (some ∘ f) bs c = spread (some ∘ f) bs' c := by
  obtain ⟨μ, _, hμ⟩ := represented (image_comp (g := fun _ : Unit => c) (law_image bs h) measurable_const)
  obtain ⟨ν, _, hν⟩ := represented (image_comp (g := fun _ : Unit => c) (law_image bs' h') measurable_const)
  have same : μ = ν := by
    refine projection_ext fun t g hg gb => Option.some.inj ?_
    have m : Measurable fun x : Fin n → ℝ => g (∑ i, t i * x i) := hg.comp (by fun_prop)
    have b : ∃ C, ∀ x : Fin n → ℝ, ‖g (∑ i, t i * x i)‖ ≤ C := ⟨gb.choose, fun x => gb.choose_spec _⟩
    rw [← hμ _ m b, ← hν _ m b, law_pair, law_pair, spread_line t g hg gb bs c h, spread_line t g hg gb bs' c h', e]
  rw [← law_pair, ← law_pair, hμ f hf hb, hν f hf hb, same]

/-- The mean of a bounded measurable test. -/
def average (f : (Fin n → ℝ) → ℝ) (c : Fin n → ℝ) (V : Fin n → Fin n → ℝ) : ℝ :=
  open Classical in if h : ∃ bs, Proper bs ∧ cov bs = V then (spread (some ∘ f) h.choose c).getD 0 else 0

theorem spread_average (f : (Fin n → ℝ) → ℝ) (hf : Measurable f) (hb : ∃ C, ∀ x, ‖f x‖ ≤ C) (bs : List ((Fin n → ℝ) × ℝ)) (c : Fin n → ℝ)
    (h : Proper bs) : spread (some ∘ f) bs c = some (average f c (cov bs)) := by
  have ex : ∃ bs', Proper bs' ∧ cov bs' = cov bs := ⟨bs, h, rfl⟩
  have e := spread_unique f hf hb h ex.choose_spec.1 ex.choose_spec.2.symm c
  obtain ⟨μ, _, hμ⟩ := represented (image_comp (g := fun _ : Unit => c) (law_image bs h) measurable_const)
  have v := hμ f hf hb
  rw [law_pair] at v
  unfold average
  rw [dif_pos ex, ← e, v]; rfl

/-- Where at most one draw moves a row, its covariances give all tests. -/
theorem spread_alone (f : (Fin n → ℝ) → Option ℝ) {bs bs' : List ((Fin n → ℝ) × ℝ)} (h : Proper bs) (h' : Proper bs')
    (l : bs.length ≤ 1) (l' : bs'.length ≤ 1) (e : cov bs = cov bs') (c : Fin n → ℝ) : spread f bs c = spread f bs' c := by
  -- Every such row has the form of a draw.
  have one : ∀ bs : List ((Fin n → ℝ) × ℝ), Proper bs → bs.length ≤ 1 → ∃ b : (Fin n → ℝ) × ℝ, 0 ≤ b.2 ∧ (∀ i j, cov bs i j = b.2 * (b.1 i * b.1 j)) ∧
      spread f bs c = Affine.predict 0 b.2 fun u => f (moved b.1 u c)
    | [], _, _ => ⟨(0, 0), le_rfl, fun _ _ => (zero_mul _).symm, by
        rw [Affine.predict, if_pos rfl]
        exact congrArg f (funext fun i => by simp [moved])⟩
    | [b], h, _ => ⟨b, h.head, fun _ _ => add_zero _, rfl⟩
    | _ :: _ :: _, _, l => absurd l (by simp)
  obtain ⟨⟨a, s⟩, hs, hv, hf⟩ := one bs h l
  obtain ⟨⟨a', s'⟩, hs', hv', hf'⟩ := one bs' h' l'
  have same (i j : Fin n) : s * (a i * a j) = s' * (a' i * a' j) := by rw [← hv, ← hv', e]
  rw [hf, hf']
  -- A row that does not move.
  have still {a : Fin n → ℝ} {s : ℝ} (hs : 0 ≤ s) (h : ∀ i, s * (a i * a i) = 0) : Affine.predict 0 s (fun u => f (moved a u c)) = f c := by
    by_cases h0 : s = 0
    · subst h0
      rw [Affine.predict, if_pos rfl]
      exact congrArg f (funext fun i => by simp [moved])
    · have z (i : Fin n) : a i = 0 := by simpa [h0] using h i
      have : (fun u => f (moved a u c)) = fun _ => f c := funext fun u => congrArg f (funext fun i => by simp [moved, z i])
      rw [this]; exact predict_constant hs _
  by_cases all : ∀ i, s * (a i * a i) = 0
  · rw [still hs all, still hs' fun i => (same i i).symm.trans (all i)]
  -- The slopes of both are multiples of each other.
  obtain ⟨k, hk⟩ := not_forall.1 all
  have hk' : s' * (a' k * a' k) ≠ 0 := same k k ▸ hk
  have ak : a k ≠ 0 := fun h => hk (by rw [h]; ring)
  have ak' : a' k ≠ 0 := fun h => hk' (by rw [h]; ring)
  have s0 : s ≠ 0 := fun h => hk (by rw [h]; ring)
  have s0' : s' ≠ 0 := fun h => hk' (by rw [h]; ring)
  have slope (i : Fin n) : a' i = a k * s / (a' k * s') * a i := by
    have := same k i
    field_simp
    linear_combination -this
  have scale : (a k * s / (a' k * s')) ^ 2 * s' = s := by
    have := same k k
    field_simp
    linear_combination (s * s') * this
  have rows : (fun u => f (moved a' u c)) = fun u => (fun u => f (moved a u c)) (a k * s / (a' k * s') * u) := funext fun u =>
    congrArg f (funext fun i => by unfold moved; rw [slope]; ring)
  exact (((congrArg (Affine.predict 0 s') rows).trans (predict_scaled hs' _ fun u => f (moved a u c))).trans (congrArg (Affine.predict 0 · _) scale)).symm

#qsym_check_axioms spread_alone
#qsym_check_axioms spread_average
end QSym.Distribution.Normal
