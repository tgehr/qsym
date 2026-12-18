import QSym.GaussianAffine
import QSym.UniformPartition
import QSym.MixedConvolution

/-! Push a Gaussian through a finite partition. The source kernel must
return a point at every coordinate, including the boundaries. Each
nonconstant affine branch transports its own portion of the density. -/
noncomputable section
namespace QSym.Distribution.Gaussian.Partition
open MeasureTheory Set

/-- Retain the input cell as well as its image. Different images may
overlap even when the input cells are disjoint. -/
structure Piece (m v : ℝ) (k : ℝ → Option (D ℝ)) (s : Set ℝ) (d : D ℝ) : Prop where
  total : ∀ x ∈ s, ∃ y, k x = some (.dirac y)
  pairing : ∀ f : ℝ → ℝ, Measurable f → (∃ C, ∀ y, ‖f y‖ ≤ C) →
    ∃ g : ℝ → ℝ, Integrable g ∧
      (∀ x ∈ s, Value.mul (some (pdf m v x))
        ((k x).bind fun p => integrate p (fun y => some (f y))) = some (g x)) ∧
      (∀ x ∉ s, g x = 0) ∧
      integrate d (fun y => some (f y)) = some (∫ x, g x)

variable {m v : ℝ} {k : ℝ → Option (D ℝ)} {s : Set ℝ} {d : D ℝ}

theorem split (l r : Set ℝ) {e : D ℝ}
    (partition : ∀ x, (x ∈ s ↔ x ∈ l ∨ x ∈ r) ∧ ¬(x ∈ l ∧ x ∈ r))
    (left : Piece m v k l d) (right : Piece m v k r e) :
    Piece m v k s (.add d e) := by
  constructor
  · intro x hx
    exact ((partition x).1.mp hx).elim (left.total x) (right.total x)
  intro f hf hb
  obtain ⟨g,hg,gl,gr,hd⟩ := left.pairing f hf hb
  obtain ⟨h,hh,hr,hl,he⟩ := right.pairing f hf hb
  refine ⟨fun x => g x + h x, hg.add hh, ?_, ?_, ?_⟩
  · intro x hx
    dsimp
    rcases (partition x).1.mp hx with l | r
    · rw [hl x (fun r => (partition x).2 ⟨l,r⟩), add_zero, gl x l]
    · rw [gr x (fun l => (partition x).2 ⟨l,r⟩), zero_add, hr x r]
  · intro x hx
    dsimp
    rw [gr x (fun h => hx ((partition x).1.mpr (.inl h))),
      hl x (fun h => hx ((partition x).1.mpr (.inr h))), zero_add]
  · rw [integrate, hd, he, integral_add hg hh]
    rfl

def restricted (m v : ℝ) (s : Set ℝ) : D ℝ :=
  .density (fun x => some (s.indicator (pdf m v) x)) some

theorem affine (a b : ℝ) {c w : ℝ} {t : Set ℝ}
    (hv : 0 < v) (ha : a ≠ 0) (hs : MeasurableSet s)
    (center : a*m+b = c) (variance : a^2*v = w)
    (image : ∀ x, x ∈ s ↔ a*x+b ∈ t)
    (hk : ∀ x ∈ s, k x = some (.dirac (a*x+b))) :
    Piece m v k s (restricted c w t) := by
  subst c w
  refine ⟨fun x hx => ⟨_, hk x hx⟩, ?_⟩
  intro f hf hb
  let g := s.indicator (fun x => pdf m v x * f (a*x+b))
  have hi : Integrable g := by
    have hj : Integrable (fun x => f (a*x+b) * pdf m v x) := by
      obtain ⟨C,hC⟩ := hb
      exact (integrable m hv).bdd_mul (hf.comp (by fun_prop : Measurable (fun x => a*x+b))).aestronglyMeasurable
        ⟨C, fun x => hC _⟩
    exact (hj.congr (Filter.Eventually.of_forall fun x => mul_comm _ _)).indicator hs
  refine ⟨g, hi, ?_, fun x hx => by simp [g,hx], ?_⟩
  · intro x hx
    rw [hk x hx, show g x = _ from indicator_of_mem hx _]
    rfl
  rw [← Convolution.partial_of_integrable hi]
  have eq := Affine.change_axis m b hv ha (some ∘ t.indicator f)
  unfold Affine.expect at eq
  apply Eq.trans _ (eq.symm.trans _)
  · change partialIntegral volume (fun y => some (t.indicator (pdf (a*m+b) (a^2*v)) y * f y)) = _
    apply congrArg (partialIntegral volume)
    funext y
    by_cases hy : y ∈ t <;> simp [hy, Value.mul]
  · apply congrArg (partialIntegral volume)
    funext x
    by_cases hx : x ∈ s <;> simp [g,hx,← image x,Value.mul]

theorem point {p y : ℝ} (hv : 0 < v) (hs : MeasurableSet s)
    (hp : (∫ x in s, pdf m v x) = p) (hk : ∀ x ∈ s, k x = some (.dirac y)) :
    Piece m v k s (.scale p (.dirac y)) := by
  refine ⟨fun x hx => ⟨y,hk x hx⟩, ?_⟩
  intro f _ _
  refine ⟨s.indicator (fun x => pdf m v x * f y),
    ((integrable m hv).mul_const _).indicator hs, ?_, fun x hx => by simp [hx], ?_⟩
  · intro x hx
    rw [hk x hx, indicator_of_mem hx]
    rfl
  · rw [integral_indicator hs, integral_mul_const, hp]
    rfl

theorem report (m v : ℝ) (hv : 0 < v) {p : ℝ → Option ℝ}
    (hp : ∀ x, p x = some (pdf m v x)) (h : Piece m v k univ d) :
    BoundedNormalized (GraphFibre.realBindValue (weightValue (some p) lebesgueValue) (some k)) (some d) := by
  rw [Convolution.weight_law hp]
  refine ⟨1, one_pos, ?_, ?_⟩
  · unfold massValue
    rw [Convolution.applyLaw]
    have ho (x : ℝ) : ((k x).bind fun d => integrate d fun _ => some 1) = some 1 := by
      obtain ⟨y,hy⟩ := h.total x trivial
      rw [hy]
      rfl
    simp_rw [ho]
    exact mass_one m hv
  · intro f hf hb
    rw [integrate_scaleValue, inv_one, Value.mul_one_left, Convolution.applyLaw]
    obtain ⟨g,hg,e,_,gint⟩ := h.pairing f hf hb
    simp_rw [fun x => e x trivial, Convolution.partial_of_integrable hg]
    exact gint.symm

private theorem lower_half (m : ℝ) {v : ℝ} (hv : 0 < v) :
    (∫ x in Iic m, pdf m v x) = 1/2 := by
  have eq : (∫ x in Iic m, pdf m v x) = ∫ x in Ioi m, pdf m v x := by
    rw [integral_Iic_eq_integral_Iio, ← integral_indicator measurableSet_Iio,
      ← integral_indicator measurableSet_Ioi, ← integral_sub_left_eq_self _ volume (2*m)]
    apply integral_congr_ae
    refine Filter.Eventually.of_forall fun x => ?_
    have e : 2*m-x ∈ Iio m ↔ x ∈ Ioi m := by
      simp only [mem_Iio, mem_Ioi]
      constructor <;> intro <;> linarith
    simp only [indicator_apply, e]
    unfold pdf
    rw [show 2*m-x-m = -(x-m) by ring, neg_sq]
  have h := integral_add_compl (s := Iic m) measurableSet_Iic (integrable m hv)
  rw [compl_Iic, integral m hv] at h
  linarith

/-- The mass of a collapsed cell is the difference of two CDF values. -/
def cdf (m v x : ℝ) : ℝ := 1/2 + primitive m v x

private theorem diff (m : ℝ) {v : ℝ} (hv : 0 < v) {a b : ℝ} (h : a ≤ b) :
    (∫ x in Iic b, pdf m v x) = (∫ x in Iic a, pdf m v x) + ∫ x in Ioc a b, pdf m v x := by
  have hd : Disjoint (Iic a) (Ioc a b) :=
    Set.disjoint_left.mpr fun _ ha hb => (not_lt_of_ge ha) hb.1
  have he := setIntegral_union hd measurableSet_Ioc
    (integrable m hv).integrableOn (integrable m hv).integrableOn
  rwa [Iic_union_Ioc_eq_Iic h] at he

theorem lower (m : ℝ) {v : ℝ} (hv : 0 < v) (x : ℝ) :
    (∫ y in Iic x, pdf m v y) = cdf m v x := by
  have mid : (∫ y in Iic x, pdf m v y) = 1/2 + ∫ y in m..x, pdf m v y := by
    rcases le_total m x with h | h
    · rw [intervalIntegral.integral_of_le h, diff m hv h, lower_half m hv]
    rw [intervalIntegral.integral_of_ge h, ← lower_half m hv, diff m hv h]
    ring
  rw [mid, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => hasDerivAt_primitive m hv x) (integrable m hv).intervalIntegrable]
  simp [cdf, primitive, Functions.erfR]

theorem upper (m : ℝ) {v : ℝ} (hv : 0 < v) (x : ℝ) :
    (∫ y in Ioi x, pdf m v y) = 1 - cdf m v x := by
  have h := integral_add_compl (s := Iic x) measurableSet_Iic (integrable m hv)
  rw [compl_Iic, integral m hv, lower m hv x] at h
  linarith

theorem between (m : ℝ) {v : ℝ} (hv : 0 < v) {a b : ℝ} (h : a ≤ b) :
    (∫ y in Ioc a b, pdf m v y) = cdf m v b - cdf m v a := by
  have eq := diff m hv h
  rw [lower m hv a, lower m hv b] at eq
  linarith

@[simp] theorem cdf_center (m v : ℝ) : cdf m v m = 1/2 := by
  simp [cdf, primitive, Functions.erfR]

theorem divide (t : Set ℝ) {e : D ℝ}
    (left : Piece m v k (s ∩ t) d) (right : Piece m v k (s ∩ tᶜ) e) :
    Piece m v k s (.add d e) := by
  apply split _ _ _ left right
  intro x
  simp only [mem_inter_iff,mem_compl_iff]
  tauto

theorem point_cell (t : Set ℝ) {p y : ℝ} (hv : 0 < v) (hs : MeasurableSet t)
    (h : ∀ x, x ∈ s ↔ x ∈ t) (hp : (∫ x in t, pdf m v x) = p)
    (hk : ∀ x ∈ s, k x = some (.dirac y)) :
    Piece m v k s (.scale p (.dirac y)) := by
  have ht := Set.ext h
  subst s
  exact point hv hs hp hk

macro "qsym_gauss_partition " m:term:max v:term:max : tactic => `(tactic| (
  qsym_gauss_eval
  try
    apply Uniform.Partition.checked_real
    · intro x
      unfold Uniform.Partition.Success
      norm_num [Bool.cond_eq_ite, Binding.conditionalValue, Functions.castQR, Functions.castZQ,
        Functions.castNZ, Function1.apply, Value.lt, Value.le, Value.not, Value.nonzero, Value.mul]
      all_goals try split_ifs
      all_goals exact ⟨_,rfl⟩
  apply report $m $v (by norm_num)
  · intro x
    qsym_gauss_weight
))

macro "qsym_gauss_cell" : tactic => `(tactic| (
  intro x
  simp only [Set.mem_inter_iff, Set.mem_univ, Set.mem_compl_iff,
    Set.mem_Iio, Set.mem_Iic, Set.mem_Ioi, Set.mem_Ici, Set.mem_Icc, Set.mem_Ico,
    Set.mem_Ioc, Set.mem_Ioo, not_le, not_lt, true_and]
  all_goals constructor <;> intro <;> (repeat' constructor) <;> linarith
))

macro "qsym_gauss_branch" : tactic => `(tactic| (
  intro x hx
  norm_num [Uniform.Partition.project, Bool.cond_eq_ite, Binding.conditionalValue,
    Functions.castQR, Functions.castZQ, Functions.castNZ, Function1.apply,
    Value.lt, Value.le, Value.not, Value.nonzero, Value.mul] at hx ⊢
  all_goals try split_ifs
  all_goals first
    | (intros; linarith)
    | ring1
    | (simp <;> ring1)
    | (simp <;> intros <;> linarith)
))

macro "qsym_gauss_affine " a:term:max b:term:max : tactic => `(tactic| (
  apply affine $a $b (by norm_num) (by norm_num) (by measurability) (by norm_num) (by norm_num)
  · qsym_gauss_cell
  · qsym_gauss_branch
))

macro "qsym_gauss_atom " t:term:max : tactic => `(tactic| (
  apply point_cell $t (by norm_num) (by measurability)
  · qsym_gauss_cell
  · first
    | rw [← integral_Iic_eq_integral_Iio, lower _ (by norm_num)]
    | rw [lower _ (by norm_num)]
    | rw [integral_Ici_eq_integral_Ioi, upper _ (by norm_num)]
    | rw [upper _ (by norm_num)]
    | rw [← integral_Icc_eq_integral_Ioo, integral_Icc_eq_integral_Ioc, between _ (by norm_num) (by norm_num)]
    | rw [integral_Ico_eq_integral_Ioo, ← integral_Icc_eq_integral_Ioo, integral_Icc_eq_integral_Ioc, between _ (by norm_num) (by norm_num)]
    | rw [integral_Icc_eq_integral_Ioc, between _ (by norm_num) (by norm_num)]
    | rw [between _ (by norm_num) (by norm_num)]
    all_goals norm_num
  · qsym_gauss_branch
))

end QSym.Distribution.Gaussian.Partition

namespace QSym.Distribution
/-- A positive constant factor changes evidence but not the normalized
law. This only uses unit mass on the bounded-equivalent presentation. -/
theorem BoundedEq.normalize_scaled (q : ℝ) {c : Option ℝ} {d e : Option (D ℝ)}
    (hc : c = some q) (hq : 0 < q) (hd : BoundedEq d e) (hm : massValue e = some 1) :
    BoundedNormalized (scaleValue c d) e := by
  subst c
  refine ⟨q, hq, ?_, ?_⟩
  · rw [mass_scaleValue, hd.mass, hm]
    simp [Value.mul]
  intro f hf hb
  rw [integrate_scaleValue, integrate_scaleValue, hd f hf hb]
  cases e.bind (fun a => integrate a (fun x => some (f x))) <;> simp [Value.mul, ← mul_assoc, hq.ne']


theorem BoundedEq.normalize_scale_expr (q : ℝ) {Γ} {ξ : Env} {ρ : Binding.Env Γ}
    {c : Binding.Expr Γ (.scalar .real)} {d : Binding.Expr Γ (.distribution (.scalar .real))}
    {e : Option (D ℝ)} (hc : c.evalDirect ξ ρ = some q) (hq : 0 < q)
    (hd : BoundedEq (d.evalDirect ξ ρ) e) (hm : massValue e = some 1) :
    BoundedNormalized ((Readable.scaleD c d).evalDirect ξ ρ) e :=
  BoundedEq.normalize_scaled q hc hq hd hm

end QSym.Distribution
