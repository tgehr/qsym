import QSym.GaussianGraph
import QSym.Projected

/-! Normalize a triangular Gaussian density against the original ordered
draws. A comparison carries the two products of factors read so far.
It never interchanges the order of two integrals. -/

noncomputable section
namespace QSym.Distribution.Gaussian.Chain
open MeasureTheory Projected
variable {α : Type} {p q : Option (D α)} {a b : ℝ}

-- Evaluate the weights on the all-zero path. This number only provides
-- a candidate normalizer. Both positivity and agreement at *every*
-- coordinate are required before the candidate is used.
def origin : D α → ℝ
  | .dirac _ => 1
  | .integral f => origin (f 0)
  | .scale c d => c * origin d
  | _ => 0

def atZero (p : Option (D α)) := origin (p.getD .invalid)

def Balance (a : ℝ) (p : Option (D α)) (b : ℝ) (q : Option (D α)) : Prop :=
  massValue q = some 1 ∧ ∀ f : α → ℝ,
    Value.mul (some a) (pair p f) = Value.mul (some b) (pair q f)

theorem normalizeAt (ha : 0 < a) (hb : 0 < b)
    (h : Balance a p b q) : Normalized p q := by
  have eq : TotalEq p (scaleValue (some (b / a)) q) := by
    intro f
    rw [integrate_scaleValue]
    change pair p f = Value.mul _ (pair q f)
    have hx := h.2 f
    cases hp : pair p f <;> cases hq : pair q f <;> simp [hp,hq,Value.mul] at hx ⊢
    field_simp
    linear_combination hx
  have hz := div_pos hb ha
  refine ⟨_, hz, ?_, ?_⟩
  · rw [eq.mass, mass_scaleValue, h.1]
    simp [Value.mul]
  · intro f
    rw [integrate_scaleValue, eq f, integrate_scaleValue]
    change Value.mul _ (Value.mul _ (pair q f)) = pair q f
    cases pair q f <;> simp [Value.mul, ← mul_assoc, hz.ne'] <;> field_simp

theorem normalize (ha : 0 < atZero q) (hb : 0 < atZero p)
    (h : Balance (atZero q) p (atZero p) q) : Normalized p q :=
  normalizeAt ha hb h

theorem step {w : ℝ → Option ℝ} {k l : ℝ → Option (D α)}
    {m v : ℝ} (hv : 0 < v) (ha : 0 < a) (hb : 0 < b)
    (hw : ∀ x, Value.Defined (w x))
    (h : ∀ x, Balance (a * (w x).getD 0) (k x) (b * pdf m v x) (l x)) :
    Balance a (bindValue (weightValue (some w) lebesgueValue) (some k)) b
      (bindValue (Convolution.law (pdf m v)) (some l)) := by
  constructor
  · change pair _ (fun _ => 1) = _
    rw [pairing]
    have mass (x : ℝ) : pair (l x) (fun _ => 1) = some 1 := (h x).1
    simp only [avg, mass, Value.mul, mul_one]
    rw [Convolution.partial_of_integrable (integrable m hv), integral m hv]
  · intro f
    have vals (x : ℝ) : w x = some ((w x).getD 0) := by
      obtain ⟨_,hx⟩ := hw x
      simp [hx]
    rw [Convolution.weight_law (p := fun x => (w x).getD 0) vals, pairing, pairing]
    unfold avg
    rw [← partialIntegral_scale_nonzero volume _ ha.ne', ← partialIntegral_scale_nonzero volume _ hb.ne']
    apply congrArg (partialIntegral volume)
    funext x
    have hf := (h x).2 f
    cases hx : pair (k x) f <;> cases hy : pair (l x) f <;>
      simpa only [hx,hy,Value.mul,mul_assoc] using hf

theorem factor {c : Option ℝ} (hc : Value.Defined c)
    (h : Balance (a * c.getD 0) p b q) : Balance a (scaleValue c p) b q := by
  refine ⟨h.1, fun f => ?_⟩
  obtain ⟨w,rfl⟩ := hc
  have he := h.2 f
  unfold pair
  rw [integrate_scaleValue]
  change Value.mul _ (Value.mul _ (pair p f)) = Value.mul (some b) (pair q f)
  cases hx : pair p f <;> simpa only [hx,Value.mul,mul_assoc,Option.getD_some] using he

theorem point {x y : α} (hxy : x = y) (hab : a = b) :
    Balance a (some (.dirac x)) b (some (.dirac y)) := by
  subst hxy hab
  exact ⟨rfl,fun _ => rfl⟩

#qsym_check_axioms normalize
#qsym_check_axioms step
#qsym_check_axioms factor
#qsym_check_axioms point

macro "qsym_chain_simp" : tactic => `(tactic| (
  norm_num [origin, atZero, Value.Defined, Value.inv, Value.mul, Value.add, Tensor.consValue,
    Tensor.nilValue, pdf, Convolution.law, weightValue, lebesgueValue, densityValue, weight, scaleValue,
    bindValue, Distribution.bind, Functions.castNZ, Functions.castZQ, Functions.castQR, Functions.sqrtR,
    Functions.expR, Functions.pi, Function1.apply, Real.pi_pos.le, Real.pi_pos.ne']
))

macro "qsym_chain" : tactic => `(tactic| (
  try simp only [Readable.vector, Readable.consV, Readable.nilV]
  qsym_gauss_eval
  apply normalize
  · qsym_chain_simp <;> positivity
  · qsym_chain_simp <;> positivity
))
macro "qsym_chain_step " z:ident : tactic => `(tactic| (
  apply step
  · norm_num
  · qsym_chain_simp <;> positivity
  · qsym_chain_simp <;> positivity
  · intro; qsym_chain_simp
  intro $z:ident
))
macro "qsym_chain_factor" : tactic => `(tactic| (
  apply factor
  · qsym_chain_simp
))
macro "qsym_chain_point" : tactic => `(tactic| (
  apply point
  · first | rfl | (funext i; fin_cases i <;> qsym_chain_simp <;> norm_num [eval_product_cons] <;> ring1)
  qsym_chain_simp
  simp only [factor_exp, factor_left, factor_right, factor_pair, factor_flat]
  congr 1 <;> ring
))
/-- A finite mixture may branch below a common prefix of random draws.
Keep those draws shared and preserve the original order of the remaining
binds. Compute branch masses alongside the equality proof. -/
def Mixture (p q : Option (D α)) (t : ℝ) := p = q ∧ massValue q = some t

theorem mixture (h : Mixture p q 1) : Normalized p q := by
  rw [h.1]
  refine ⟨1, one_pos, h.2, fun f => ?_⟩
  rw [integrate_scaleValue, inv_one, Value.mul_one_left]

theorem branch (x y : ℝ) {p' q' : Option (D α)} {t : ℝ}
    (total : x+y = t) (hl : Mixture p q x) (hr : Mixture p' q' y) :
    Mixture (addValue p p') (addValue q q') t := by
  refine ⟨by rw [hl.1, hr.1], ?_⟩
  rw [mass_addValue, hl.2, hr.2, ← total]
  rfl

theorem choose (x : ℝ) {u : Option ℝ} {t c : ℝ}
    (hu : u = some c) (total : c*x = t) (h : Mixture p q x) :
    Mixture (scaleValue u p) (scaleValue (some c) q) t := by
  refine ⟨by rw [hu, h.1], ?_⟩
  rw [mass_scaleValue, h.2, ← total]
  rfl

theorem draw {t m v : ℝ} {w : ℝ → Option ℝ} {k l : ℝ → Option (D α)}
    (hv : 0 < v) (hw : ∀ y, w y = some (pdf m v y))
    (h : ∀ x, Mixture (k x) (l x) t) :
    Mixture (bindValue (weightValue (some w) lebesgueValue) (some k))
      (bindValue (Convolution.law (pdf m v)) (some l)) t := by
  refine ⟨by rw [Convolution.weight_law hw, funext fun x => (h x).1], ?_⟩
  change pair _ (fun _ => 1) = _
  rw [pairing]
  have mass (x : ℝ) : pair (l x) (fun _ => 1) = some t := (h x).2
  simp only [avg, mass, Value.mul]
  rw [Convolution.partial_of_integrable ((integrable m hv).mul_const t), integral_mul_const,
    integral m hv, one_mul]

theorem leaf {x y : α} {t : ℝ} (hxy : x = y) (ht : t = 1) :
    Mixture (some (.dirac x)) (some (.dirac y)) t := ⟨by rw [hxy], by rw [ht]; rfl⟩

#qsym_check_axioms mixture
#qsym_check_axioms branch
#qsym_check_axioms choose
#qsym_check_axioms draw
#qsym_check_axioms leaf

macro "qsym_chain_mixture" : tactic => `(tactic| (
  try simp only [Readable.vector, Readable.consV, Readable.nilV]
  qsym_gauss_eval
  apply mixture
))
macro "qsym_chain_draw " z:ident : tactic => `(tactic| (
  apply draw
  · norm_num
  · intro u
    qsym_gauss_weight
  intro $z:ident
))
macro "qsym_chain_leaf" : tactic => `(tactic| (
  apply leaf
  · first | rfl | (funext i; fin_cases i <;> qsym_chain_simp <;> norm_num [eval_product_cons] <;> ring1)
  norm_num
))
end QSym.Distribution.Gaussian.Chain
