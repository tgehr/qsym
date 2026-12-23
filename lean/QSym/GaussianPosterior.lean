import QSym.GaussianChain
import QSym.GaussianMoment

/-! A noisy observation can reweight any prefix of a Gaussian chain.
Compare the ordered integrals first, including the zero-weight error
branches. Project the resulting posterior separately. This permits
discarded and shared coordinates and scores that are not bounded. -/
noncomputable section
namespace QSym.Distribution.Gaussian.Posterior
open MeasureTheory Projected

variable {α : Type} {p : Option (D (D α))} {q : Option (D α)} {a b : ℝ}

def draw (m v : ℝ) (k : ℝ → Option (D α)) :=
  bindValue (Convolution.law (pdf m v)) (some k)

def point (x : α) : Option (D α) := some (.dirac x)

-- A positive candidate ratio is obtained by taking the zero path in
-- both models. Agreement is then checked for all values of all draws.
def origin : D α → ℝ
  | .dirac _ => 1
  | .integral f => origin (f 0)
  | .scale c d => c * origin d
  | .add x y => origin x + origin y
  | _ => 0

def base (p : Option (D α)) := origin (p.getD .invalid)

def run (p : Option (D α)) (f : α → Option ℝ) :=
  p.bind fun d => integrate d f

def Balance (a : ℝ) (p : Option (D (D α))) (b : ℝ) (q : Option (D α)) : Prop :=
  massValue q = some 1 ∧
  ∀ (f : D α → Option ℝ) (g : α → ℝ), Value.Defined (f .zero) →
    (∀ x, f (.dirac x) = some (g x)) →
    Value.mul (some a) (run p f) = Value.mul (some b) (pair q g)

theorem leaf {x y : α} (h : x = y) (e : a = b) :
    Balance a (some (.dirac (.dirac x))) b (point y) := by
  subst y b
  exact ⟨rfl, fun f g _ hfg => congrArg (Value.mul (some a)) (hfg x)⟩

theorem zeroLeft {c : Option ℝ} (hc : c = some 0) (h : Balance a p b q) :
    Balance a (addValue (scaleValue c (some (.dirac .zero))) p) b q := by
  refine ⟨h.1, fun f g hf e => ?_⟩
  rw [← h.2 f g hf e, hc]
  unfold run
  rw [integrate_addValue]
  change Value.mul _ (Value.add (Value.mul (some 0) (f .zero)) _) = _
  obtain ⟨u,hu⟩ := hf
  rw [hu]
  simp only [Value.mul, zero_mul, Value.add_zero_left]

theorem zeroRight {c : Option ℝ} (hc : c = some 0) (h : Balance a p b q) :
    Balance a (addValue p (scaleValue c (some (.dirac .zero)))) b q := by
  refine ⟨h.1, fun f g hf e => ?_⟩
  rw [← h.2 f g hf e, hc]
  unfold run
  rw [integrate_addValue]
  change Value.mul _ (Value.add _ (Value.mul (some 0) (f .zero))) = _
  obtain ⟨u,hu⟩ := hf
  rw [hu]
  simp only [Value.mul, zero_mul, Value.add_zero_right]

theorem factor {c : Option ℝ} (hc : Value.Defined c)
    (h : Balance (a*c.getD 0) p b q) : Balance a (scaleValue c p) b q := by
  refine ⟨h.1, fun f g hf e => ?_⟩
  rw [← h.2 f g hf e]
  obtain ⟨w,rfl⟩ := hc
  unfold run
  rw [integrate_scaleValue]
  cases p.bind (fun d => integrate d f) <;> simp [Value.mul, mul_assoc]

theorem step {w : ℝ → Option ℝ} {k : ℝ → Option (D (D α))} {l : ℝ → Option (D α)}
    {m v : ℝ} (hv : 0 < v) (ha : 0 < a) (hb : 0 < b)
    (hw : ∀ x, Value.Defined (w x))
    (h : ∀ x, Balance (a*(w x).getD 0) (k x) (b*pdf m v x) (l x)) :
    Balance a (bindValue (weightValue (some w) lebesgueValue) (some k)) b (draw m v l) := by
  unfold draw
  constructor
  · change pair _ (fun _ => 1) = _
    rw [pairing]
    have mass (x : ℝ) : pair (l x) (fun _ => 1) = some 1 := (h x).1
    simp only [avg, mass, Value.mul, mul_one]
    rw [Convolution.partial_of_integrable (integrable m hv), integral m hv]
  · intro f g hf e
    have vals (x : ℝ) : w x = some ((w x).getD 0) := by
      obtain ⟨_,hx⟩ := hw x
      simp [hx]
    rw [Convolution.weight_law (p := fun x => (w x).getD 0) vals, pairing]
    have lhs (s : ℝ → ℝ) : run (bindValue (Convolution.law s) (some k)) f =
        avg s (fun x => run (k x) f) :=
      integrate_bind (.density (fun x => some (s x)) some) k f
    rw [lhs]
    unfold avg
    rw [← partialIntegral_scale_nonzero volume _ ha.ne', ← partialIntegral_scale_nonzero volume _ hb.ne']
    apply congrArg (partialIntegral volume)
    funext x
    have ht := (h x).2 f g hf e
    cases hx : run (k x) f <;> cases hy : pair (l x) g <;>
      simpa only [hx,hy,Value.mul,mul_assoc] using ht

def Matches (p : Option (D (D α))) (q : Option (D α)) :=
  Normalized p (withFailure q 0) ∧ Normalized (bindValue p (some some)) q

theorem matchLaw (ha : 0 < base q) (hb : 0 < base p)
    (h : Balance (base q) p (base p) q) : Matches p q := by
  let z := base p / base q
  have hz : 0 < z := div_pos hb ha
  have scale (f : D α → Option ℝ) (g : α → ℝ) (hf : Value.Defined (f .zero))
      (e : ∀ x, f (.dirac x) = some (g x)) :
      run p f = Value.mul (some z) (pair q g) := by
    have ht := h.2 f g hf e
    cases hx : run p f <;> cases hy : pair q g <;> simp [hx,hy,Value.mul,z] at ht ⊢
    field_simp
    linear_combination ht
  have mass : massValue p = some z := by
    have one : pair q (fun _ => 1) = some 1 := h.1
    have hs := scale (fun _ => some 1) (fun _ => 1) ⟨_,rfl⟩ (fun _ => rfl)
    rw [one] at hs
    simpa [run,Value.mul] using hs
  have cancel (u : Option ℝ) :
      Value.mul (some z⁻¹) (Value.mul (some z) u) = u := by
    cases u <;> simp [Value.mul, ← mul_assoc, hz.ne']
  have proj (g : α → ℝ) : pair (bindValue p (some some)) g = Value.mul (some z) (pair q g) := by
    rw [← scale (fun d => integrate d (fun x => some (g x))) g ⟨0,rfl⟩ (fun _ => rfl)]
    cases p with
    | none => rfl
    | some d => exact integrate_bind d some (fun x => some (g x))
  refine ⟨⟨z,hz,mass,?_⟩, z,hz,?_,?_⟩
  · intro f
    rw [integrate_scaleValue]
    change Value.mul _ (run p _) = pair _ f
    rw [scale _ (f ∘ Presentation.dirac) ⟨_,rfl⟩ (fun _ => rfl), cancel, mark]
  · have one : pair q (fun _ => 1) = some 1 := h.1
    change pair _ (fun _ => 1) = _
    rw [proj, one]
    simp [Value.mul]
  · intro g
    rw [integrate_scaleValue]
    change Value.mul _ (pair _ g) = _
    rw [proj, cancel]
    rfl

-- A projection is an ordinary scalar pushforward. Walk.Represents
-- includes the unbounded affine tests needed to certify means.
def image (d : Option (D α)) (g : α → ℝ) :=
  bindValue d (some fun x => point (g x))

def Line (d : Option (D α)) (g : α → ℝ) (m v : ℝ) :=
  Walk.Represents (image d g) id m v

theorem image_pair (d : Option (D α)) (g : α → ℝ) (f : ℝ → ℝ) :
    pair (image d g) f = pair d (f ∘ g) := by
  cases d with
  | none => rfl
  | some d => exact integrate_bind d (fun x => point (g x)) (fun x => some (f x))

theorem linePoint {x : α} {g : α → ℝ} {m : ℝ} (e : g x = m) :
    Line (point x) g m 0 := by
  subst m
  exact Walk.point rfl

theorem reflectLine {u v : Option (D ℝ)} {m s : ℝ}
    (h : TotalEq u v) (r : Walk.Represents v id m s) :
    Walk.Represents u id m s := by
  exact ⟨fun f hf hb => (h f).trans (r.1 f hf hb), fun a b => (h _).trans (r.2 a b)⟩

theorem standard (m : ℝ) {v : ℝ} (hv : 0 < v) :
    Walk.Represents (Convolution.law (pdf m v)) id m v := by
  have e : weightValue (some fun x => some (pdf m v x)) lebesgueValue =
      Convolution.law (pdf m v) := Convolution.weight_law (fun _ => rfl)
  rw [← e]
  exact Walk.normal hv fun _ => rfl

theorem lineStep (a b w : ℝ) {m v m' v' : ℝ} {k : ℝ → Option (D α)} {g : α → ℝ}
    (hv : 0 < v) (hw : 0 ≤ w) (hm : a*m+b = m') (hs : a^2*v+w = v')
    (h : ∀ x, Line (k x) g (a*x+b) w) :
    Line (draw m v k) g m' v' := by
  refine reflectLine ?_ (Walk.realCompose (k := fun x => image (k x) g)
    m v a b w hv.le hw hm hs (standard m hv) h)
  intro f
  rw [GraphFibre.realBind_total]
  change pair (image _ _) _ = pair _ _
  rw [image_pair, draw, pairing, pairing]
  simp_rw [image_pair]

theorem lineMean {d : Option (D α)} {g : α → ℝ} {m v : ℝ} (h : Line d g m v) :
    pair d g = some m := by
  have hm : pair (image d g) (fun x => 1*x+0) = some (1*m+0) := h.2 1 0
  simpa [image_pair, Function.comp_def] using hm

def Scalar (m : ℝ) (p r : Option (D (D ℝ))) :=
  (∃ z, 0 < z ∧ massValue p = some z ∧ MarkedBoundedEq (scaleValue (some z⁻¹) p) r) ∧
    ConditionalMean (bindValue p (some some)) id m

theorem scalar {p : Option (D (D ℝ))} {m v : ℝ} (q : Option (D ℝ))
    (hp : Matches p q) (hv : 0 < v) (hl : Line q id m v) :
    Scalar m p (withFailure (Convolution.law (pdf m v)) 0) := by
  refine ⟨?_, hp.2.mean _ _ (lineMean hl)⟩
  obtain ⟨z,hz,hm,he⟩ := hp.1
  refine ⟨z,hz,hm,fun f hf hb => (he f).trans ?_⟩
  change pair _ _ = pair _ _
  rw [mark, mark]
  refine (image_pair q id (f ∘ Presentation.dirac)).symm.trans ?_
  exact Affine.scalar hv hl.1 _ hf hb

#qsym_check_axioms matchLaw
#qsym_check_axioms lineStep
#qsym_check_axioms scalar
end QSym.Distribution.Gaussian.Posterior
