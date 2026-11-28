import QSym.DistributionPolynomialFibre

noncomputable section
namespace QSym.Distribution.GraphFibre
open Set MeasureTheory StepSource

private theorem observeIdentity (w : ℝ → Option ℝ) (y : ℝ) :
    (fibreOn {x | w x ≠ some 0} id y).bind (fun atoms => observe atoms w) = w y := by
  by_cases h : w y = some 0
  · have miss : y ∉ id '' {x | w x ≠ some 0} := by simpa using h
    rw [fibreOn_of_notMem_image miss, h]; rfl
  · have inj : InjOn id {x | w x ≠ some 0} := fun _ _ _ _ eq => eq
    rw [show fibreOn {x | w x ≠ some 0} id y = _ from
      fibreOn_of_injOn inj h (hasStrictDerivAt_id y) one_ne_zero]
    simp [observe, Value.add_zero_right, Value.mul_one_left]

/-- Pointwise density uses the active inverse fibre even for the identity coordinate. -/
theorem activeObservation (w : ℝ → Option ℝ) (f : ℝ → ℝ) (meas : Measurable f) (y : ℝ) :
    densityAt (inLebesgueCoordinates (.density w (fun x => some (f x)))) y =
      (fibreOn {x | w x ≠ some 0} f y).bind (fun atoms => observe atoms w) := by
  rw [coordinates_density]
  by_cases identity : (fun x => some (f x)) = some
  · have eq : f = id := funext fun t => Option.some.inj (congrFun identity t)
    rw [identity, densityAt_density, eq, observeIdentity]
  simp only [densityAt, realFibre, identity, if_false, RealDensityFibre.density, chartDensity,
    Option.getD_some, Value.Defined, Option.some.injEq, exists_eq', implies_true, meas, and_self, if_true]

namespace PointSupport

def At (a : ℚ) (p : ℝ → Option Bool) : Prop := ∀ x : ℝ, x ≠ (a : ℝ) → p x = some false

theorem guardedFalse {a : ℚ} (p : ℝ → Option Bool) (h : At a (fun x => Value.not (p x))) :
    At a (fun x => Binding.guardValue (p x) (some false)) := by
  intro x hx
  have absent := h x hx
  cases hv : p x with
  | none => simp [hv, Value.not] at absent
  | some v => cases v <;> simp_all [Value.not, Binding.guardValue]

theorem andLeft {a : ℚ} {p : ℝ → Option Bool} (q : ℝ → Option Bool) (h : At a p) :
    At a (fun x => Value.and (p x) (q x)) :=
  fun x hx => by simp [h x hx, Value.and]

theorem andRight {a : ℚ} (p : ℝ → Option Bool) {q : ℝ → Option Bool}
    (defined : ∀ x, Value.Defined (p x)) (h : At a q) : At a (fun x => Value.and (p x) (q x)) := by
  intro x hx
  obtain ⟨v, hv⟩ := defined x
  cases v <;> simp [hv, h x hx, Value.and]

/-- All other preimages are inactive. Only the derivative at the guarded point is used. -/
theorem observation (p : ℝ → Option Bool) (f : ℝ → ℝ) (a : ℚ) (supported : At a p)
    (meas : Measurable f) (m y : ℝ) (hd : HasStrictDerivAt f m a) :
    densityAtValue (realPushforwardOnValue (some p) (some fun x => some (f x))) (some y) =
      (if y = f a then Value.mask (p a) (Value.inv (some |m|)) else some 0) := by
  classical
  let w := fun t => Value.mask (p t) (some (1 : ℝ))
  change densityAt (inLebesgueCoordinates (.density w (fun x => some (f x)))) y = _
  rw [activeObservation _ _ meas]
  have only (x : ℝ) (hx : w x ≠ some 0) : x = a := by
    by_contra h
    exact hx (by simp [w, supported x h, Value.mask])
  by_cases hit : y = f a
  · subst y
    rw [if_pos rfl]
    by_cases inactive : p a = some false
    · have miss : f a ∉ f '' {x | w x ≠ some 0} := by
        rintro ⟨x, hx, _⟩; exact hx (by simp [only x hx, w, inactive, Value.mask])
      rw [fibreOn_of_notMem_image miss]
      simp [inactive, Value.mask, observe]
    · have ha : w a ≠ some 0 := by
        cases h : p a with
        | none => simp [w, h, Value.mask]
        | some b => cases b <;> simp_all [w, Value.mask]
      by_cases hz : m = 0
      · rw [fibreOn_of_critical (x := (a : ℝ)) ha rfl (hd.hasDerivAt.deriv.trans hz)]
        cases h : p a with
        | none => simp [h, Value.mask]
        | some b => cases b <;> simp_all [Value.mask, Value.inv]
      · have inj : InjOn f {x | w x ≠ some 0} := fun x hx z hz _ => (only x hx).trans (only z hz).symm
        rw [fibreOn_of_injOn inj ha hd hz]
        cases h : p a with
        | none => simp [w, observe, h, Value.mul, Value.add, Value.mask]
        | some b => cases b <;> simp_all [w, observe, Value.mul, Value.add, Value.mask, Value.inv]
  · have miss : y ∉ f '' {x | w x ≠ some 0} := by
      rintro ⟨x,hx,eq⟩; exact hit (by simpa [only x hx] using eq.symm)
    rw [fibreOn_of_notMem_image miss, if_neg hit]; rfl

theorem polynomialEquality {f : ℝ → Option ℝ} {p : List ℚ} (a : ℚ)
    (form : PolynomialOn (fun _ => True) f p)
    (root : RootCover univ (polyEval p) (0 : ℚ) ([(a : ℝ)])) :
    At a (fun x => Value.not (Value.nonzero (f x))) := by
  intro x hx
  have nz : polyEval p x ≠ 0 := by
    intro h
    apply hx
    simpa using (root.complete x).mpr ⟨mem_univ x, by simpa using h⟩
  simp [form.equation x trivial, Value.not, Value.nonzero, nz]

theorem polynomial {pred : ℝ → Option Bool} {f : ℝ → Option ℝ} {p : List ℚ}
    (a v m : ℚ) (u location query : Option ℝ) {j : Option ℝ}
    (single : At a pred) (source : PolynomialOn (fun _ => True) f p)
    (eval : polyEvalQ p a = v) (slope : RationalLevel.SlopeAt p a m) (weight : RationalLevel.Jacobian m j)
    (point : u = some (a : ℝ)) (hit : location = some (v : ℝ)) :
    densityAtValue (realPushforwardOnValue (some pred) (some f)) query =
      Value.mask (Value.not (Value.nonzero (Value.add query (Value.mul (some ((-1 : ℤ) : ℝ)) location))))
        (Value.mask (u.bind pred) j) := by
  subst u location
  rw [funext (fun x => source.equation x trivial)]
  cases query with
  | none => rfl
  | some y =>
    rw [observation pred _ a single (polyEval_continuous p).measurable _ _ slope.strict]
    have e : polyEval p (a : ℝ) = (v : ℝ) := by rw [← polyEvalQ_cast, eval]
    unfold RationalLevel.Jacobian at weight
    rw [e, weight]
    by_cases same : y = (v : ℝ)
    · simp [same, Value.not, Value.nonzero, Value.add, Value.mul, Value.mask]
    · have diff : y + -(v : ℝ) ≠ 0 := by intro z; apply same; linarith
      simp [same, diff, Value.not, Value.nonzero, Value.add, Value.mul, Value.mask]

/-- A finite support certificate gives mass zero exactly when every exceptional
value exists. The integral uses the ordinary finite-probe semantics. -/
theorem finiteMass (f : ℝ → Option ℝ) (xs : List ℝ) (off : ∀ x, x ∉ xs → f x = some 0) :
    partialIntegral volume f = zeroOnProbes f xs := by
  apply NullSupportCertificate.integrate (points := xs)
  constructor
  · intro on x
    by_cases h : x ∈ xs
    · exact on x h
    · exact ⟨_, off x h⟩
  · exact fun _ x away => off x (fun hx => away x hx rfl)

theorem maskedMass {a : ℚ} (p : ℝ → Option Bool) (w : ℝ → Option ℝ) (support : At a p)
    (u : Option ℝ) (sample : u = some (a : ℝ)) :
    massValue (weightValue (some fun x => Value.mask (p x) (w x)) lebesgueValue) =
      (u.bind fun x => Value.mask (p x) (w x)).bind fun _ => some ((0 : ℤ) : ℝ) := by
  subst u
  rw [weighted_lebesgue_mass_bridge, Model.densityMassValue_eq]
  change partialIntegral volume (fun x => Value.mask (p x) (w x)) = _
  rw [finiteMass _ [(a : ℝ)] (fun x hx => by simp [support x (by simpa using hx), Value.mask])]
  simp [zeroOnProbes]

end PointSupport
end QSym.Distribution.GraphFibre
