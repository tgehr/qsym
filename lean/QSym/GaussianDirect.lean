import QSym.GaussianJoint

/-! Unmarked Gaussian observations. A bind returning a scalar can take
a real fibre chart in the source semantics. Only use the equality of
integrals against total tests. Never identify its internal representation
with that of an ordinary bind. -/
noncomputable section
namespace QSym.Distribution.Gaussian.Posterior.Direct
open MeasureTheory Projected

variable {α : Type} {p q : Option (D α)} {a b : ℝ}

-- Evaluate a candidate coefficient on the zero path without looking
-- inside the real fibre implementation. No property of this candidate
-- is assumed. The proof still needs positive weights and balance.
inductive Candidate (d : Option (D α)) (P : ℝ → Prop) : Prop where
  | chosen (c : ℝ) (proof : P c)

theorem beginPath (h : Candidate p (fun c => 0 < base q ∧ 0 < c ∧ Chain.Balance (base q) p c q)) :
    Normalized p q := by
  obtain ⟨c,ha,hb,h⟩ := h
  exact Chain.normalizeAt ha hb h

variable {P : ℝ → Prop}

theorem pathDraw {w : ℝ → ℝ} {k : ℝ → Option (D α)}
    (h : Candidate (k 0) (fun c => P (w 0*c))) :
    Candidate (bindValue (weightValue (some fun x => some (w x)) lebesgueValue) (some k)) P := by
  obtain ⟨c,e⟩ := h
  exact ⟨_,e⟩

theorem pathReal {w : ℝ → ℝ} {k : ℝ → Option (D ℝ)}
    (h : Candidate (k 0) (fun c => P (w 0*c))) :
    Candidate (GraphFibre.realBindValue (weightValue (some fun x => some (w x)) lebesgueValue) (some k)) P := by
  obtain ⟨c,e⟩ := h
  exact ⟨_,e⟩

theorem pathScale {c : ℝ} (h : Candidate p (fun a => P (c*a))) :
    Candidate (scaleValue (some c) p) P := by
  obtain ⟨u,e⟩ := h
  exact ⟨_,e⟩

theorem pathPoint {x : α} (h : P 1) : Candidate (some (.dirac x)) P := ⟨_,h⟩

theorem realBalance {d : Option (D ℝ)} {k : ℝ → Option (D ℝ)} {r : Option (D ℝ)}
    (h : Chain.Balance a (bindValue d (some k)) b r) :
    Chain.Balance a (GraphFibre.realBindValue d (some k)) b r := by
  refine ⟨h.1, fun f => ?_⟩
  unfold pair
  rw [GraphFibre.realBind_total]
  exact h.2 f

def Scalar (m : ℝ) (p r : Option (D ℝ)) :=
  BoundedNormalized p r ∧ ConditionalMean p id m

theorem scalar {p : Option (D ℝ)} {m v : ℝ} (q : Option (D ℝ))
    (hp : Normalized p q) (hv : 0 < v) (hl : Line q id m v) :
    Scalar m p (Convolution.law (pdf m v)) := by
  refine ⟨?_, hp.mean _ _ (lineMean hl)⟩
  obtain ⟨z,hz,hm,he⟩ := hp
  refine ⟨z,hz,hm,fun f hf hb => (he f).trans ?_⟩
  exact (image_pair q id f).symm.trans (Affine.scalar hv hl.1 f hf hb)

variable {n : ℕ}
private abbrev Row (n : ℕ) := Fin n → ℝ

def Joint (center : Row n) (p r : Option (D (Row n))) : Prop :=
  (∃ z, 0 < z ∧ massValue p = some z ∧
    ∀ f : Row n → ℝ, Measurable f → (∃ C, ∀ x, ‖f x‖ ≤ C) →
      pair (scaleValue (some z⁻¹) p) f = pair r f) ∧
  ∀ i : Fin n, ConditionalMean p (fun x => x i) (center i)

theorem joint {center : Row n} {p r : Option (D (Row n))}
    (q : Option (D (Row n))) (hp : Normalized p q) (hq : Represented q) (hr : Represented r)
    (h : ∀ t : Row n, ∃ v : ℝ, Line q (dot t) (dot t center) v ∧ Line r (dot t) (dot t center) v) :
    Joint center p r := by
  constructor
  · obtain ⟨z,hz,hm,he⟩ := hp
    refine ⟨z,hz,hm,fun f hf hb => (he f).trans ?_⟩
    exact equalProjections hq hr h f hf hb
  · exact projectionMeans hp h

#qsym_check_axioms scalar
#qsym_check_axioms joint

end QSym.Distribution.Gaussian.Posterior.Direct
