import QSym.DistributionModelBridge
import QSym.DistributionRadius
import QSym.DistributionCountableGraph

/-! Local certificates for the two scalar components of a real density query.
An undefined distribution or query makes the charge check fail. Once that
check succeeds the regular component retains its full pointwise partiality. -/
noncomputable section
namespace QSym.Distribution

def FibreCertificate (d : Option (D ℝ)) (x c w : Option ℝ) : Prop :=
  match d, x with
  | some v, some y => c = some (realFibre v y).charge ∧ w = (realFibre v y).regular
  | _, _ => c = none

namespace FibreCertificate

theorem extract {d x c w} (h : FibreCertificate d x c w) :
    densityAtValue d x = Binding.guardValue (Value.not (Value.nonzero c)) w := by
  cases d <;> cases x <;> simp only [FibreCertificate] at h
  all_goals try (rw [h]; rfl)
  obtain ⟨rfl, rfl⟩ := h
  change (realFibre _ _).density = _
  have law (s : RealDensityFibre) : s.density = (if s.charge = 0 then s.regular else none) := by qsym_rule
  rw [law]
  simp [Value.not, Value.nonzero, Binding.guardValue]

theorem dirac (a x : Option ℝ) :
    FibreCertificate (diracValue a) x
      (Value.mask (Value.not (Value.nonzero (Value.add x (Value.mul (some ((-1 : ℤ) : ℝ)) a))))
        (some ((1 : ℤ) : ℝ))) (some ((0 : ℤ) : ℝ)) := by
  cases a with
  | none => cases x <;> rfl
  | some a =>
    cases x with
    | none => rfl
    | some x =>
      by_cases h : x = a <;>
        simp [FibreCertificate, diracValue, realFibre, Value.mask, Value.not,
          Value.nonzero, Value.add, Value.mul, ← sub_eq_add_neg, sub_eq_zero, h]

theorem missing (x : Option ℝ) : FibreCertificate none x none (some 0) := by
  cases x <;> rfl

theorem zero (x : Option ℝ) :
    FibreCertificate zeroValue x (x.bind (fun _ => some ((0 : ℤ) : ℝ))) (some ((0 : ℤ) : ℝ)) := by
  cases x <;> simp [FibreCertificate, zeroValue, realFibre]

theorem chart (p : DensityProgram) (x : Option ℝ) :
    FibreCertificate p.presentation x (x.bind (fun _ => some ((0 : ℤ) : ℝ)))
      (x.bind p.extractedWeight) := by
  rw [p.presentation_eq]
  cases x <;> simp [FibreCertificate, densityValue, realFibre, DensityProgram.extractedWeight_eq]

theorem add {a b x c e w v} (ha : FibreCertificate a x c w) (hb : FibreCertificate b x e v) :
    FibreCertificate (addValue a b) x (Value.add c e) (Value.add w v) := by
  cases a <;> cases b <;> cases x <;>
    simp_all [FibreCertificate, addValue, realFibre, RealDensityFibre.add, Value.add]

theorem scale (r : Option ℝ) {a x c w} (h : FibreCertificate a x c w) :
    FibreCertificate (scaleValue r a) x (Value.mul r c) (Value.mul r w) := by
  cases r <;> cases a <;> cases x <;>
    simp_all [FibreCertificate, scaleValue, realFibre, RealDensityFibre.scale, Value.mul]

theorem weightDirac (f : Option (ℝ → Option ℝ)) (a x : Option ℝ) :
    FibreCertificate (weightValue f (diracValue a)) x
      (Value.mul (f.bind (fun g => a.bind g))
        (Value.mask (Value.not (Value.nonzero (Value.add x (Value.mul (some ((-1 : ℤ) : ℝ)) a))))
          (some ((1 : ℤ) : ℝ))))
      (Value.mul (f.bind (fun g => a.bind g)) (some ((0 : ℤ) : ℝ))) := by
  have h : weightValue f (diracValue a) = scaleValue (f.bind (fun g => a.bind g)) (diracValue a) := by
    cases f with
    | none => rfl
    | some f =>
      cases a with
      | none => rfl
      | some a => cases hw : f a <;> simp [weightValue, weight, diracValue, scaleValue, hw]
  rw [h]
  exact scale _ (dirac a x)

/-- A graph with null singleton preimages has a regular density query and
zero signed singleton charge. Record its parameter-space property together
with the pointwise certificate. -/
structure NullFibreGraph (f : ℝ → Option ℝ) (d : Option (D ℝ)) : Prop where
  null_fibre (y : ℝ) : MeasureTheory.volume {z | f z = some y} = 0
  charge (v : D ℝ) (present : d = some v) (y : ℝ) : (realFibre v y).charge = 0

theorem NullFibreGraph.pushforward (p : Option (ℝ → Option Bool)) (f : ℝ → Option ℝ)
    (null_fibre : ∀ y, MeasureTheory.volume {z | f z = some y} = 0) :
    NullFibreGraph f (GraphFibre.realPushforwardOnValue p (some f)) := by
  refine ⟨null_fibre, ?_⟩
  intro v hv y
  rcases p with _ | p
  · cases hv
  · cases Option.some.inj hv
    change (realFibre (GraphFibre.inLebesgueCoordinates (.density (fun z => Value.mask (p z) (some 1)) f)) y).charge = 0
    unfold GraphFibre.inLebesgueCoordinates
    split <;> rfl

theorem NullFibreGraph.fibre {f d} (h : NullFibreGraph f d) (x : Option ℝ) :
    FibreCertificate d x (d.bind fun _ => x.bind fun _ => some ((0 : ℤ) : ℝ)) (densityAtValue d x) := by
  cases d with
  | none => cases x <;> rfl
  | some v =>
    cases x with
    | none => rfl
    | some y =>
      change some ((0 : ℤ) : ℝ) = some (realFibre v y).charge ∧ densityAt v y = (realFibre v y).regular
      simp [h.charge v rfl y, densityAt, RealDensityFibre.density]

/-- A radius chart retains its pointwise regular term even at a critical
value. Its signed singleton charge vanishes across both coordinate sheets. -/
theorem radiusImage (c : Option ℝ) (r : Option (ℝ → Option ℝ)) (x : Option ℝ) :
    FibreCertificate (GraphFibre.radiusImageValue c r) x
      ((GraphFibre.radiusImageValue c r).bind fun _ => x.bind fun _ => some ((0 : ℤ) : ℝ))
      (densityAtValue (GraphFibre.radiusImageValue c r) x) := by
  rcases c with _ | c
  · cases x <;> rfl
  rcases r with _ | r
  · cases x <;> rfl
  exact (NullFibreGraph.pushforward (some (fun _ => some true)) _ (GraphFibre.radiusOutput_null_fibre c r)).fibre x

theorem countableGraph (guard : Option (ℝ → Option Bool)) (f : ℝ → Option ℝ)
    (fibres : CountableFibres f) (x : Option ℝ) :
    FibreCertificate (GraphFibre.realPushforwardOnValue guard (some f)) x
      ((GraphFibre.realPushforwardOnValue guard (some f)).bind fun _ => x.bind fun _ => some ((0 : ℤ) : ℝ))
      (densityAtValue (GraphFibre.realPushforwardOnValue guard (some f)) x) :=
  (NullFibreGraph.pushforward guard f (fun y => (fibres y).measure_zero _)).fibre x

theorem polynomialGraph (guard : Option (ℝ → Option Bool)) (f : ℝ → Option ℝ) (p : List ℚ)
    (poly : StepSource.PolynomialOn (fun _ => True) f p)
    (a : ℚ) (different : StepSource.polyEvalQ p 0 ≠ StepSource.polyEvalQ p a) (x : Option ℝ) :
    FibreCertificate (GraphFibre.realPushforwardOnValue guard (some f)) x
      ((GraphFibre.realPushforwardOnValue guard (some f)).bind fun _ => x.bind fun _ => some ((0 : ℤ) : ℝ))
      (densityAtValue (GraphFibre.realPushforwardOnValue guard (some f)) x) :=
  (NullFibreGraph.pushforward guard f (poly.null_fibre a different)).fibre x

end FibreCertificate
end QSym.Distribution
