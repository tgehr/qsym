import QSym.DistributionGaussianSymbolic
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

/-- A missing coordinate invalidates the mask. A present coordinate bounds every
true or missing source weight to that single point. -/
structure ParameterPoint (u : Option ℝ) (p : ℝ → Option Bool) : Prop where
  absent : u = none → ∀ x, p x = none
  off : ∀ a, u = some a → ∀ x, x ≠ a → p x = some false

theorem ParameterPoint.andLeft {u : Option ℝ} {p : ℝ → Option Bool} (r : ℝ → Option Bool)
    (h : ParameterPoint u p) : ParameterPoint u (fun x => Value.and (p x) (r x)) :=
  ⟨fun hu x => by simp [h.absent hu x,Value.and],fun a hu x hx => by simp [h.off a hu x hx,Value.and]⟩

/-- The independent offset may be the result of an arbitrary partial binding term. -/
theorem ParameterPoint.affine {axis : ℝ → Option ℝ} (s b k : ℚ) (line : Affine axis s b)
    (inverse : k*s = -1) (offset scale shift : Option ℝ) (swap : Bool)
    (gain : scale = some (k : ℝ)) (constant : shift = some (b : ℝ)) :
    ParameterPoint (Value.mul scale (Value.add shift offset)) (fun x =>
      Value.not (Value.nonzero (if swap then Value.add offset (axis x) else Value.add (axis x) offset))) := by
  subst scale shift
  cases offset with
  | none =>
    constructor
    · intro _ x
      cases swap <;> simp [line.equation x,Value.add,Value.not,Value.nonzero]
    · simp [Value.mul,Value.add]
  | some c =>
    constructor
    · simp [Value.mul,Value.add]
    · intro a h x hx
      have point : (k : ℝ)*((b : ℝ)+c) = a := Option.some.inj h
      have coeff : (k : ℝ)*(s : ℝ) = -1 := by exact_mod_cast inverse
      have nz : (s : ℝ)*x+(b : ℝ)+c ≠ 0 := by
        intro eq
        apply hx
        rw [←point]
        calc
          x = -((k : ℝ)*(s : ℝ))*x := by rw [coeff]; ring
          _ = (k : ℝ)*((b : ℝ)+c) := by linear_combination -(k : ℝ)*eq
      cases swap <;> simp [line.equation x,Value.add,Value.nonzero,Value.not,nz,add_comm c]

private theorem parameterMassCover (p : ℝ → Option Bool) (w : ℝ → Option ℝ) (u : Option ℝ) (h : ParameterPoint u p) :
    massValue (weightValue (some fun x => Value.mask (p x) (w x)) lebesgueValue) =
      (u.bind fun x => Value.mask (p x) (w x)).bind fun _ => some ((0 : ℤ) : ℝ) := by
  rw [weighted_lebesgue_mass_bridge, Model.densityMassValue_eq]
  change partialIntegral volume (fun x => Value.mask (p x) (w x)) = _
  cases u with
  | none =>
    apply if_neg
    intro total
    obtain ⟨_,hx⟩ := total.1 0
    simp [h.absent rfl 0,Value.mask] at hx
  | some a =>
    rw [finiteMass _ [a] (fun x hx => by simp [h.off a rfl x (by simpa using hx), Value.mask])]
    simp [zeroOnProbes]


/-- On a present parameter, the determining equality can be omitted at the
selected point. Further conjuncts keep their order and partiality. -/
structure ParameterSelection (u : Option ℝ) (p r : ℝ → Option Bool) : Prop where
  cover : ParameterPoint u p
  selected : ∀ a, u = some a → p a = r a

theorem ParameterSelection.affine {axis : ℝ → Option ℝ} (s b k : ℚ) (line : Affine axis s b)
    (inverse : k*s = -1) (offset scale shift : Option ℝ) (swap : Bool)
    (gain : scale = some (k : ℝ)) (constant : shift = some (b : ℝ)) :
    ParameterSelection (Value.mul scale (Value.add shift offset)) (fun x =>
      Value.not (Value.nonzero (if swap then Value.add offset (axis x) else Value.add (axis x) offset)))
      (fun _ => some true) := by
  refine ⟨ParameterPoint.affine s b k line inverse offset scale shift swap gain constant, ?_⟩
  subst scale shift
  intro a ha
  cases offset with
  | none => simp [Value.add, Value.mul] at ha
  | some c =>
    have point : (k : ℝ)*((b : ℝ)+c) = a := Option.some.inj ha
    have coeff : (k : ℝ)*(s : ℝ) = -1 := by exact_mod_cast inverse
    have zero : (s : ℝ)*a+(b : ℝ)+c = 0 := by
      rw [←point]
      calc
        _ = ((k : ℝ)*(s : ℝ))*((b : ℝ)+c)+(b : ℝ)+c := by ring
        _ = 0 := by rw [coeff]; ring
    cases swap <;> simp [line.equation a,Value.add,Value.not,Value.nonzero,zero,add_comm c]

theorem ParameterSelection.andLeft {u : Option ℝ} {p r : ℝ → Option Bool} (q : ℝ → Option Bool)
    (h : ParameterSelection u p r) :
    ParameterSelection u (fun x => Value.and (p x) (q x)) (fun x => Value.and (r x) (q x)) :=
  ⟨h.cover.andLeft q,fun a ha => congrArg (fun b => Value.and b (q a)) (h.selected a ha)⟩

theorem parameterMass (p : ℝ → Option Bool) (w : ℝ → Option ℝ) (u : Option ℝ)
    {r : ℝ → Option Bool} (h : ParameterSelection u p r) :
    massValue (weightValue (some fun x => Value.mask (p x) (w x)) lebesgueValue) =
      (u.bind fun x => Value.mask (r x) (w x)).bind fun _ => some ((0 : ℤ) : ℝ) := by
  rw [parameterMassCover p w u h.cover]
  cases u with
  | none => rfl
  | some a => simp only [Option.some_bind,h.selected a rfl]

/-- Outside the listed present coordinates a mask is false, or missing if
any listed coordinate is missing. This distinction is visible to strict integration. -/
def ParameterCover (us : List (Option ℝ)) (p : ℝ → Option Bool) : Prop :=
  ∀ x, some x ∉ us → p x = if none ∈ us then none else some false

theorem ParameterCover.single {u : Option ℝ} {p : ℝ → Option Bool} (h : ParameterPoint u p) :
    ParameterCover [u] p := by
  intro x away
  cases u with
  | none => simp [h.absent rfl x]
  | some a => simp [h.off a rfl x (by simpa using away)]

theorem ParameterCover.constants {rs : List ℚ} {p : ℝ → Option Bool} (h : Covers rs p) :
    ParameterCover (rs.map fun r : ℚ => some (r : ℝ)) p := by
  intro x away
  have off : x ∉ rs.map (fun r : ℚ => (r : ℝ)) := by
    rintro hx
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hx
    exact away (List.mem_map.mpr ⟨r,hr,rfl⟩)
  simp [h x off]

theorem ParameterCover.points {rs : List ℚ} {us : List (Option ℝ)} {p : ℝ → Option Bool} (h : Covers rs p)
    (eq : us = rs.map fun r : ℚ => some (r : ℝ)) : ParameterCover us p :=
  eq ▸ ParameterCover.constants h

theorem parameterCons {rs : List ℚ} {us : List (Option ℝ)} (r : ℚ) (u : Option ℝ)
    (point : u = some (r : ℝ)) (tail : us = rs.map fun a : ℚ => some (a : ℝ)) :
    u :: us = (r :: rs).map fun a : ℚ => some (a : ℝ) := by rw [point, tail]; rfl

theorem ParameterCover.or {us vs : List (Option ℝ)} {p q : ℝ → Option Bool}
    (l : ParameterCover us p) (r : ParameterCover vs q) :
    ParameterCover (us++vs) (fun x => Value.or (p x) (q x)) := by
  intro x away
  simp only [List.mem_append,not_or] at away
  change Value.or (p x) (q x) = _
  rw [l x away.1,r x away.2]
  by_cases a : none ∈ us <;> by_cases b : none ∈ vs <;> simp [a,b,Value.or]

theorem ParameterCover.andLeft {us : List (Option ℝ)} {p : ℝ → Option Bool} (q : ℝ → Option Bool)
    (h : ParameterCover us p) : ParameterCover us (fun x => Value.and (p x) (q x)) := by
  intro x away
  change Value.and (p x) (q x) = _
  rw [h x away]
  by_cases a : none ∈ us <;> simp [a,Value.and]

def parameterProbes (w : ℝ → Option ℝ) : List (Option ℝ) → Option ℝ
  | [] => some ((0 : ℤ) : ℝ)
  | u :: us => (u.bind w).bind fun _ => parameterProbes w us

private theorem parameterProbes_eq (w : ℝ → Option ℝ) (us : List (Option ℝ)) :
    parameterProbes w us = if none ∈ us then none else zeroOnProbes w (us.filterMap id) := by
  induction us with
  | nil => simp [parameterProbes,zeroOnProbes]
  | cons u us ih =>
    cases u with
    | none => simp [parameterProbes]
    | some a =>
      by_cases missing : none ∈ us <;> cases h : w a <;> simp [parameterProbes, ih, missing, h, zeroOnProbes]

theorem parameterCoverMass (p : ℝ → Option Bool) (w : ℝ → Option ℝ)
    (us : List (Option ℝ)) (h : ParameterCover us p) :
    massValue (weightValue (some fun x => Value.mask (p x) (w x)) lebesgueValue) =
      parameterProbes (fun x => Value.mask (p x) (w x)) us := by
  rw [weighted_lebesgue_mass_bridge, Model.densityMassValue_eq,parameterProbes_eq]
  change partialIntegral volume (fun x => Value.mask (p x) (w x)) = _
  classical
  have mem (x : ℝ) : x ∈ us.filterMap id ↔ some x ∈ us := by simp
  by_cases missing : none ∈ us
  · rw [if_pos missing]
    obtain ⟨x,hx⟩ := Infinite.exists_not_mem_finset (us.filterMap id).toFinset
    apply if_neg
    intro total
    obtain ⟨v,hv⟩ := total.1 x
    have off := h x (fun m => hx (List.mem_toFinset.mpr ((mem x).mpr m)))
    simp [missing] at off
    simp [off,Value.mask] at hv
  · rw [if_neg missing]
    exact finiteMass _ _ (fun x away => by simp [h x (fun m => away ((mem x).mpr m)),missing,Value.mask])

/-- At the listed coordinates the determining predicate may be replaced by
its residual. A missing coordinate is handled by the strict probe sequence. -/
structure ParameterMask (us : List (Option ℝ)) (p r : ℝ → Option Bool) : Prop where
  cover : ParameterCover us p
  selected : none ∉ us → ∀ x, some x ∈ us → p x = r x

theorem ParameterMask.single {u : Option ℝ} {p r : ℝ → Option Bool} (h : ParameterSelection u p r) :
    ParameterMask [u] p r := by
  refine ⟨ParameterCover.single h.cover, ?_⟩
  intro _ x hx
  exact h.selected x (by simpa [eq_comm] using hx)

theorem ParameterMask.polynomial {f : ℝ → Option ℝ} {p rs : List ℚ} {us : List (Option ℝ)}
    (form : PolynomialOn (fun _ => True) f p)
    (root : RootCover Set.univ (polyEval p) (0 : ℚ) (rs.map fun r : ℚ => (r : ℝ)))
    (eq : us = rs.map fun a : ℚ => some (a : ℝ)) :
    ParameterMask us (fun x => Value.not (Value.nonzero (f x))) (fun _ => some true) := by
  refine ⟨ParameterCover.points (Covers.equality form root) eq, ?_⟩
  subst us
  intro _ x hx
  obtain ⟨a, ha, he⟩ := List.mem_map.mp hx
  have hr : x ∈ rs.map (fun r : ℚ => (r : ℝ)) := List.mem_map.mpr ⟨a,ha,Option.some.inj he⟩
  have hz : polyEval p x = 0 := by simpa using ((root.complete x).mp hr).2
  simp [form.equation x trivial, hz, Value.nonzero, Value.not]

theorem ParameterMask.or {us vs : List (Option ℝ)} {p q : ℝ → Option Bool}
    (l : ParameterMask us p (fun _ => some true)) (r : ParameterMask vs q (fun _ => some true)) :
    ParameterMask (us++vs) (fun x => Value.or (p x) (q x)) (fun _ => some true) := by
  refine ⟨ParameterCover.or l.cover r.cover, ?_⟩
  intro present x hx
  simp only [List.mem_append,not_or] at present
  change Value.or (p x) (q x) = some true
  by_cases left : some x ∈ us
  · rw [l.selected present.1 x left]; rfl
  · rw [l.cover x left,if_neg present.1,r.selected present.2 x ((List.mem_append.mp hx).resolve_left left)]
    rfl

theorem ParameterMask.andLeft {us : List (Option ℝ)} {p r : ℝ → Option Bool} (q : ℝ → Option Bool)
    (h : ParameterMask us p r) :
    ParameterMask us (fun x => Value.and (p x) (q x)) (fun x => Value.and (r x) (q x)) :=
  ⟨h.cover.andLeft q,fun hu x hx => congrArg (fun b => Value.and b (q x)) (h.selected hu x hx)⟩

private theorem zeroOnProbes_agree {w v : ℝ → Option ℝ} (xs : List ℝ)
    (on : ∀ x ∈ xs, w x = v x) : zeroOnProbes w xs = zeroOnProbes v xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [zeroOnProbes,on a List.mem_cons_self,ih (fun x hx => on x (List.mem_cons_of_mem _ hx))]

theorem parameterSelectedMass (p : ℝ → Option Bool) (w : ℝ → Option ℝ) (us : List (Option ℝ))
    {r : ℝ → Option Bool} (h : ParameterMask us p r) :
    massValue (weightValue (some fun x => Value.mask (p x) (w x)) lebesgueValue) =
      parameterProbes (fun x => Value.mask (r x) (w x)) us := by
  rw [parameterCoverMass p w us h.cover,parameterProbes_eq,parameterProbes_eq]
  split
  · rfl
  · rename_i present
    exact zeroOnProbes_agree _ fun x hx =>
      congrArg (fun b => Value.mask b (w x)) (h.selected present x (by simpa using hx))

/-- A partial quadratic level set. Its squared radius can be negative, zero,
positive or missing. A source guard may have a different value at each root. -/
structure QuadraticMask (centre radius : Option ℝ) (p r : ℝ → Option Bool) : Prop where
  missing : radius = none → ∀ x, p x = none
  atRadius : ∀ d, radius = some d → ∃ m, centre = some m ∧
    ∀ x, p x = if (x-m)^2 = d then r x else some false

theorem QuadraticMask.andLeft {u v : Option ℝ} {p r : ℝ → Option Bool} (q : ℝ → Option Bool)
    (h : QuadraticMask u v p r) :
    QuadraticMask u v (fun x => Value.and (p x) (q x)) (fun x => Value.and (r x) (q x)) := by
  refine ⟨fun hv x => by simp [h.missing hv x,Value.and], ?_⟩
  intro d hd
  obtain ⟨m,hm,eq⟩ := h.atRadius d hd
  exact ⟨m,hm,fun x => by rw [eq x]; split <;> rfl⟩

theorem coefficientAbsent (zero : Option ℝ) (hz : zero = some 0) : coefValue none = zero := by
  simp [coefValue,hz]

theorem QuadraticMask.form {f : ℝ → Option ℝ} {c0 c1 c2 : Option (Option ℝ)}
    (src : Quadratic f c0 c1 c2) (a k l l2 : ℚ) (inverse : k*a = -1) (half : 2*l = k) (square : l*l = l2)
    (b c scale midScale squareScale : Option ℝ)
    (hc : coefValue c0 = c) (hb : coefValue c1 = b) (ha : coefValue c2 = some (a : ℝ))
    (hk : scale = some (k : ℝ)) (hl : midScale = some (l : ℝ)) (hs : squareScale = some (l2 : ℝ)) :
    let m := Value.mul midScale b
    QuadraticMask m (Value.add (Value.mul (Value.mul b b) squareScale) (Value.mul scale c))
      (fun x => Value.not (Value.nonzero (f x))) (fun _ => some true) := by
  subst scale midScale squareScale l2
  have expr (x : ℝ) := (src.equation x).trans (show _ =
      Value.add c (Value.add (Value.mul b (some x)) (Value.mul (some (a : ℝ)) (some (x^2)))) by rw [hc,hb,ha])
  cases b with
  | none =>
    refine ⟨fun _ x => ?_,by simp [Value.mul, Value.add]⟩
    cases c <;> simp [expr x,Value.add,Value.mul,Value.not,Value.nonzero]
  | some b =>
    cases c with
    | none =>
      exact ⟨fun _ x => by simp [expr x,Value.add,Value.nonzero,Value.not],by simp [Value.mul,Value.add]⟩
    | some c =>
      have inv : (k : ℝ)*(a : ℝ) = -1 := by exact_mod_cast inverse
      have bisect : (2:ℝ)*(l : ℝ) = (k : ℝ) := by exact_mod_cast half
      have mid : -(2:ℝ)*a*l = 1 := by linear_combination -inv - (a : ℝ)*bisect
      have nz : (a : ℝ) ≠ 0 := by intro eq; simp [eq] at inv
      refine ⟨by simp [Value.mul,Value.add], ?_⟩
      intro d hd
      have radius : b*b*((l*l : ℚ) : ℝ)+k*c = d := Option.some.inj hd
      refine ⟨(l : ℝ)*b,rfl,?_⟩
      intro x
      have identity : (a : ℝ)*((x-l*b)^2-d) = c+(b*x+a*x^2) := by
        rw [←radius,Rat.cast_mul]
        calc
          _ = a*x^2+(-(2:ℝ)*a*l)*(b*x)-(k*a)*c := by ring
          _ = _ := by rw [mid, inv]; ring
      have eq : c+(b*x+a*x^2) = 0 ↔ (x-l*b)^2 = d := by rw [←identity,mul_eq_zero]; simp [nz,sub_eq_zero]
      by_cases hit : (x-l*b)^2 = d
      · simp [expr x,Value.nonzero,Value.not,Value.mul,Value.add,eq.mpr hit,hit]
      · have miss : c+(b*x+a*x^2) ≠ 0 := fun he => hit (eq.mp he)
        simp [expr x,Value.nonzero,Value.not,Value.mul,Value.add,miss,hit]

private theorem quadraticProbeDomain (v left right : Option ℝ) :
    Binding.conditionalValue (Value.le (some 0) v)
      (left.bind fun _ => right.bind fun _ => some (0 : ℝ)) (some 0) =
    Binding.guardValue (Value.or (Value.lt v (some 0))
      (Value.and (Binding.definedValue left) (Binding.definedValue right))) (some 0) := by
  cases v with
  | none => rfl
  | some d =>
    by_cases hn : d < 0 <;> cases left <;> cases right <;>
      simp [Value.le,Value.lt,Binding.conditionalValue,Binding.guardValue,Binding.definedValue,
        Value.or,Value.and,hn,not_le.mpr,le_of_not_gt]

theorem quadraticMaskMass (p : ℝ → Option Bool) (w : ℝ → Option ℝ) (u v zero minus : Option ℝ)
    (hz : zero = some 0) (hn : minus = some (-1)) {r : ℝ → Option Bool} (h : QuadraticMask u v p r) :
    let root := Functions.sqrtR.apply v
    let row x := Value.mask (r x) (w x)
    let left := Value.add u (Value.mul minus root)
    let right := Value.add u root
    massValue (weightValue (some fun x => Value.mask (p x) (w x)) lebesgueValue) =
      Binding.guardValue (Value.or (Value.lt v zero)
        (Value.and (Binding.definedValue (left.bind row)) (Binding.definedValue (right.bind row)))) zero := by
  subst zero minus
  dsimp only
  rw [←quadraticProbeDomain]
  rw [weighted_lebesgue_mass_bridge,Model.densityMassValue_eq]
  change partialIntegral volume (fun x => Value.mask (p x) (w x)) = _
  cases v with
  | none =>
    apply if_neg
    intro total
    obtain ⟨_,hx⟩ := total.1 0
    simp [h.missing rfl 0,Value.mask] at hx
  | some d =>
    obtain ⟨m,hm,eq⟩ := h.atRadius d rfl
    subst u
    by_cases pos : 0 ≤ d
    · have sq := Real.sq_sqrt pos
      have roots (x : ℝ) : (x-m)^2 = d ↔ x = m-√d ∨ x = m+√d := by
        constructor
        · intro hx
          have prod : (x-(m-√d))*(x-(m+√d)) = 0 := by nlinarith
          rcases mul_eq_zero.mp prod with hl | hr
          · exact Or.inl (sub_eq_zero.mp hl)
          · exact Or.inr (sub_eq_zero.mp hr)
        · rintro (rfl|rfl) <;> nlinarith
      rw [finiteMass _ [m-√d,m+√d] (fun x away => by
        have off : ¬(x-m)^2 = d := fun hx => away (by simpa using (roots x).mp hx)
        simp [eq x,off,Value.mask])]
      have left := (roots _).mpr (Or.inl rfl)
      have right := (roots _).mpr (Or.inr rfl)
      simp [zeroOnProbes,Value.le,Value.add,Value.mul,Functions.sqrtR,Function1.apply,
        Binding.conditionalValue,pos,sub_eq_add_neg,eq _,left,right]
    · rw [finiteMass _ [] (fun x _ => by
        have miss : (x-m)^2 ≠ d := fun he => pos (he ▸ sq_nonneg (x-m))
        simp [eq x,miss,Value.mask])]
      simp [zeroOnProbes,Value.le,Binding.conditionalValue,pos]

end PointSupport
end QSym.Distribution.GraphFibre
