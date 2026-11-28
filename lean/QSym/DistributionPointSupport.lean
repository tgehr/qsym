import QSym.DistributionPolynomialFibre

noncomputable section
namespace QSym.Distribution.GraphFibre
open Set MeasureTheory StepSource

namespace PointSupport

def At (a : ℚ) (p : ℝ → Option Bool) : Prop := ∀ x : ℝ, x ≠ (a : ℝ) → p x = some false

/-- A finite list covers all source points where the mask can be true or missing. -/
def Covers (rs : List ℚ) (p : ℝ → Option Bool) : Prop :=
  ∀ x : ℝ, x ∉ rs.map (fun r : ℚ => (r : ℝ)) → p x = some false

theorem Covers.equality {f : ℝ → Option ℝ} {p rs : List ℚ}
    (form : PolynomialOn (fun _ => True) f p)
    (roots : RootCover univ (polyEval p) (0 : ℚ) (rs.map fun r : ℚ => (r : ℝ))) :
    Covers rs (fun x => Value.not (Value.nonzero (f x))) := by
  intro x hx
  have nz : polyEval p x ≠ 0 := fun h => hx ((roots.complete x).mpr ⟨mem_univ x, by simpa using h⟩)
  simp [form.equation x trivial, Value.not, Value.nonzero, nz]

theorem Covers.or {ls rs : List ℚ} {p q : ℝ → Option Bool}
    (l : Covers ls p) (r : Covers rs q) : Covers (ls ++ rs) (fun x => Value.or (p x) (q x)) := by
  intro x hx
  simp only [List.map_append, List.mem_append, not_or] at hx
  simp [l x hx.1, r x hx.2, Value.or]

theorem Covers.andLeft {rs : List ℚ} {p : ℝ → Option Bool} (q : ℝ → Option Bool)
    (h : Covers rs p) : Covers rs (fun x => Value.and (p x) (q x)) :=
  fun x hx => by simp [h x hx, Value.and]

theorem Covers.andRight {rs : List ℚ} (p : ℝ → Option Bool) {q : ℝ → Option Bool}
    (defined : ∀ x, Value.Defined (p x)) (h : Covers rs q) : Covers rs (fun x => Value.and (p x) (q x)) := by
  intro x hx
  obtain ⟨v, hv⟩ := defined x
  cases v <;> simp [hv, h x hx, Value.and]

theorem Covers.guardedFalse {rs : List ℚ} (p : ℝ → Option Bool) (h : Covers rs (fun x => Value.not (p x))) :
    Covers rs (fun x => Binding.guardValue (p x) (some false)) := by
  intro x hx
  have absent := h x hx
  cases hv : p x with
  | none => simp [hv, Value.not] at absent
  | some v => cases v <;> simp_all [Value.not, Binding.guardValue]

private theorem covers_singleton {a : ℚ} {p : ℝ → Option Bool} : Covers [a] p ↔ At a p := by
  simp [Covers, At]

theorem guardedFalse {a : ℚ} (p : ℝ → Option Bool) (h : At a (fun x => Value.not (p x))) :
    At a (fun x => Binding.guardValue (p x) (some false)) :=
  covers_singleton.mp (Covers.guardedFalse p (covers_singleton.mpr h))

theorem andLeft {a : ℚ} {p : ℝ → Option Bool} (q : ℝ → Option Bool) (h : At a p) :
    At a (fun x => Value.and (p x) (q x)) :=
  covers_singleton.mp (Covers.andLeft q (covers_singleton.mpr h))

theorem andRight {a : ℚ} (p : ℝ → Option Bool) {q : ℝ → Option Bool}
    (defined : ∀ x, Value.Defined (p x)) (h : At a q) : At a (fun x => Value.and (p x) (q x)) :=
  covers_singleton.mp (Covers.andRight p defined (covers_singleton.mpr h))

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
    At a (fun x => Value.not (Value.nonzero (f x))) :=
  covers_singleton.mp (Covers.equality form root)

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

/-- Sequence the partial coefficient at the certified points before returning zero. -/
def Probes (w : ℝ → Option ℝ) (rs : List ℚ) (out : Option ℝ) : Prop :=
  zeroOnProbes w (rs.map fun r : ℚ => (r : ℝ)) = out

theorem probesNil (w : ℝ → Option ℝ) : Probes w [] (some ((0 : ℤ) : ℝ)) := by simp [Probes, zeroOnProbes]

theorem probesCons {w : ℝ → Option ℝ} {rs : List ℚ} {out : Option ℝ} (a : ℚ) (u : Option ℝ)
    (hu : u = some (a : ℝ)) (tail : Probes w rs out) :
    Probes w (a::rs) ((u.bind w).bind fun _ => out) := by
  subst u
  unfold Probes at tail ⊢
  simp only [List.map_cons, zeroOnProbes, Option.some_bind, tail]

theorem maskedMassFinite (p : ℝ → Option Bool) (w : ℝ → Option ℝ) {rs : List ℚ} (support : Covers rs p)
    {out : Option ℝ} (result : Probes (fun x => Value.mask (p x) (w x)) rs out) :
    massValue (weightValue (some fun x => Value.mask (p x) (w x)) lebesgueValue) = out := by
  rw [weighted_lebesgue_mass_bridge, Model.densityMassValue_eq]
  exact (finiteMass _ _ (fun x hx => by simp [support x hx, Value.mask])).trans result

theorem Covers.enlarge {rs zs : List ℚ} {p : ℝ → Option Bool} (h : Covers rs p)
    (included : ∀ r ∈ rs, r ∈ zs) : Covers zs p := by
  intro x outside
  apply h x
  rintro hx
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
  exact outside (List.mem_map.mpr ⟨r,included r hr,rfl⟩)

private theorem filterSum (xs : List ℝ) (f : ℝ → ℝ) (y : ℝ) (w : ℝ → Option ℝ)
    [DecidableEq ℝ] :
    (xs.filter fun x => decide (f x = y)).foldr (fun x acc => Value.add (w x) acc) (some 0) =
      xs.foldr (fun x acc => Value.add (if f x = y then w x else some 0) acc) (some 0) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => by_cases h : f x = y <;> simp [h, ih, Value.add_zero_left]

/-- Source support may be finite even when the unmasked graph has infinitely
many preimages. Only the listed preimages at the observed target contribute. -/
theorem finiteObservation (p : ℝ → Option Bool) (f : ℝ → ℝ) (xs : List ℝ)
    (off : ∀ x, x ∉ xs → p x = some false) (sorted : xs.Sorted (· < ·))
    (meas : Measurable f) (d : ℝ → ℝ) (smooth : ∀ x ∈ xs, p x ≠ some false → HasStrictDerivAt f (d x) x)
    (y : ℝ) :
    densityAtValue (realPushforwardOnValue (some p) (some fun x => some (f x))) (some y) =
      xs.foldr (fun x acc => Value.add
        (if f x = y then Value.mask (p x) (Value.inv (some |d x|)) else some 0) acc) (some 0) := by
  classical
  let w := fun x => Value.mask (p x) (some (1 : ℝ))
  change densityAt (inLebesgueCoordinates (.density w _)) y = _
  rw [activeObservation _ _ meas]
  have cover : RootCover {x | x ∈ xs} f y (xs.filter fun x => decide (f x = y)) :=
    ⟨sorted.filter _, fun x => by simp⟩
  have inside : {x | w x ≠ some 0} ⊆ {x | x ∈ xs} := by
    intro x hx
    by_contra missing
    exact hx (by simp [w,off x missing,Value.mask])
  rw [cover.observe_weightedOn w inside d (fun x hx nz => smooth x (List.mem_filter.mp hx).1
    (fun excluded => nz (by simp [w,excluded,Value.mask])))]
  have weight (x : ℝ) : (if w x = some 0 then some 0 else Value.mul (Value.inv (some |d x|)) (w x)) =
      Value.mask (p x) (Value.inv (some |d x|)) := by
    cases h : p x with
    | none => cases Value.inv (some |d x|) <;> simp [w, h, Value.mask, Value.mul]
    | some b => cases b <;> simp [w, h, Value.mask, Value.mul_one_right]
  simp only [weight]
  exact filterSum _ _ _ _

/-- Carry a possibly missing target through a strict sum, testing each image
before querying its source mask or reciprocal derivative. -/
def ImageSum (p : List ℚ) (pred : ℝ → Option Bool) (q : Option ℝ) (rs : List ℚ) (out : Option ℝ) : Prop :=
  (q.bind fun y => (rs.map fun r : ℚ => (r : ℝ)).foldr (fun x acc => Value.add
    (if polyEval p x = y then Value.mask (pred x) (Value.inv (some |deriv (polyEval p) x|)) else some 0)
    acc) (some 0)) = out

theorem imageNil (p : List ℚ) (pred : ℝ → Option Bool) (q : Option ℝ) :
    ImageSum p pred q [] (q.bind fun _ => some ((0 : ℤ) : ℝ)) := by
  cases q <;> simp [ImageSum]

theorem imageCons {p rs : List ℚ} {pred : ℝ → Option Bool} {q out : Option ℝ} (a v m : ℚ)
    (u location : Option ℝ) (sample : u = some (a : ℝ)) (value : location = some (v : ℝ))
    (eval : polyEvalQ p a = v) (slope : RationalLevel.SlopeAt p a m) {j : Option ℝ} (jac : RationalLevel.Jacobian m j)
    (tail : ImageSum p pred q rs out) :
    ImageSum p pred q (a::rs) (Value.add
      (Value.mask (Value.not (Value.nonzero (Value.add q (Value.mul (some ((-1 : ℤ) : ℝ)) location))))
        (Value.mask (u.bind pred) j)) out) := by
  subst u location
  unfold RationalLevel.SlopeAt at slope
  unfold RationalLevel.Jacobian at jac
  unfold ImageSum at tail ⊢
  rw [←tail]
  have e : polyEval p (a : ℝ) = (v : ℝ) := by rw [←polyEvalQ_cast,eval]
  cases q with
  | none => rfl
  | some y =>
    simp only [Option.some_bind,List.map_cons,List.foldr_cons, e, slope, jac]
    by_cases same : y = (v : ℝ)
    · simp [same,Value.mask,Value.not,Value.nonzero,Value.add,Value.mul]
    · have ne : y + -(v : ℝ) ≠ 0 := by intro h; apply same; linarith
      simp [Ne.symm same,ne,Value.mask, Value.not,Value.nonzero,Value.add,Value.mul]

theorem polynomialFinite {pred : ℝ → Option Bool} {f : ℝ → Option ℝ} {p rs : List ℚ}
    (supported : Covers rs pred) (sorted : rs.Sorted (· < ·)) (source : PolynomialOn (fun _ => True) f p)
    (q : Option ℝ) {out : Option ℝ} (result : ImageSum p pred q rs out) :
    densityAtValue (realPushforwardOnValue (some pred) (some f)) q = out := by
  rw [←result, funext (fun x => source.equation x trivial)]
  cases q with
  | none => rfl
  | some y =>
    apply finiteObservation
    · exact supported
    · exact sorted.map _ (fun _ _ h => Rat.cast_lt.mpr h)
    · exact (polyEval_continuous p).measurable
    · intro x _ _
      rw [(polyEval_hasDerivAt p x).deriv]
      exact hasStrictDerivAt_of_hasDerivAt_of_continuousAt (Filter.Eventually.of_forall (polyEval_hasDerivAt p))
        (polyEval_continuous _).continuousAt

end PointSupport
end QSym.Distribution.GraphFibre
