import QSym.DistributionGraph
import QSym.DistributionMaskedGraph
import QSym.DistributionBorel
import QSym.DistributionCoordinateDomain

noncomputable section
namespace QSym.Distribution.GraphFibre
open Set MeasureTheory

/-- Discharge a missing graph operand for either possible state of its companion. -/
theorem absentArgument (f : Option α → Option β) (absent : f none = none)
    (present : ∀ x, f (some x) = none) (arg : Option α) : f arg = none := by
  cases arg with
  | none => exact absent
  | some x => exact present x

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

/-- A pointwise density is zero if every preimage at the requested target is
excluded by its source weight. No regularity at the excluded points is needed. -/
theorem densityInactive (p : ℝ → Option Bool) (f : ℝ → Option ℝ) (q : Option ℝ)
    (total : ∀ x, Value.Defined (f x)) (borel : BorelReal f)
    (inactive : ∀ x y, q = some y → f x = some y → p x = some false) :
    densityAtValue (realPushforwardOnValue (some p) (some f)) q =
      q.bind fun _ => some ((0 : ℤ) : ℝ) := by
  cases q with
  | none => rfl
  | some y =>
    let g := fun x => (f x).getD 0
    have rep (x : ℝ) : f x = some (g x) := by
      obtain ⟨v,h⟩ := total x
      simp [g,h]
    let w := fun x => Value.mask (p x) (some (1 : ℝ))
    rw [funext rep]
    change densityAt (inLebesgueCoordinates (.density w (fun x => some (g x)))) y = _
    rw [activeObservation _ _ borel.val]
    have miss : y ∉ g '' {x | w x ≠ some 0} := by
      rintro ⟨x,hx,eq⟩
      have h := inactive x y rfl ((rep x).trans (congrArg some eq))
      exact hx (by simp [w, h, Value.mask])
    rw [fibreOn_of_notMem_image miss]
    simp [observe]

theorem densityFalse (f : ℝ → Option ℝ) (q : Option ℝ) (total : ∀ x, Value.Defined (f x)) (borel : BorelReal f) :
    densityAtValue (realPushforwardOnValue (some fun _ => some false) (some f)) q =
      q.bind fun _ => some ((0 : ℤ) : ℝ) :=
  densityInactive _ f q total borel (fun _ _ _ _ => rfl)

/-- A target outside a total measurable output has an empty regular fibre, even if the
source predicate is partial. An absent predicate or query still propagates. -/
theorem densityOutside (p : Option (ℝ → Option Bool)) (f : ℝ → Option ℝ) (q : Option ℝ)
    (total : ∀ x, Value.Defined (f x)) (borel : BorelReal f)
    (outside : ∀ x y, q = some y → f x ≠ some y) :
    densityAtValue (realPushforwardOnValue p (some f)) q =
      p.bind fun _ => q.bind fun _ => some ((0 : ℤ) : ℝ) := by
  cases p with
  | none => rfl
  | some p => exact densityInactive p f q total borel (fun x y hq hf => (outside x y hq hf).elim)

theorem densityOutsideDifference (p : Option (ℝ → Option Bool)) (f : ℝ → Option ℝ) (q : Option ℝ)
    (total : ∀ x, Value.Defined (f x)) (borel : BorelReal f)
    (apart : Coordinates.Grid.Nonzero (fun x => Value.add (f x) (Value.mul (some ((-1 : ℤ) : ℝ)) q))) :
    densityAtValue (realPushforwardOnValue p (some f)) q =
      p.bind fun _ => q.bind fun _ => some ((0 : ℤ) : ℝ) :=
  densityOutside p f q total borel (fun x y hq hf => apart x 0 (by simp [hq, hf, Value.add, Value.mul]) rfl)

/-- One active critical preimage obstructs the regular fibre, including when the
same target also has regular preimages. -/
theorem densityCritical (p : ℝ → Option Bool) (f : ℝ → ℝ) (x y : ℝ)
    (meas : Measurable f) (hit : f x = y) (active : p x ≠ some false) (critical : deriv f x = 0) :
    densityAtValue (realPushforwardOnValue (some p) (some fun t => some (f t))) (some y) = none := by
  classical
  let w := fun t => Value.mask (p t) (some (1 : ℝ))
  change densityAt (inLebesgueCoordinates (.density w (fun t => some (f t)))) y = none
  rw [congrFun (coordinates_density _) y]
  have hi : (fun t => some (f t)) ≠ some := by
    intro eq
    have h : f = id := funext (fun t => Option.some.inj (congrFun eq t))
    simp [h] at critical
  have hw : w x ≠ some 0 := by
    rcases h : p x with _ | (_ | _) <;> simp_all [w, Value.mask]
  simp only [densityAt, realFibre, hi, if_false, RealDensityFibre.density, chartDensity,
    Value.Defined, Option.some.injEq, exists_eq', implies_true, Option.getD_some, meas, and_self, if_true]
  rw [fibreOn_of_critical (s := {t | w t ≠ some 0}) hw hit critical]
  rfl

/-- The value and derivative of a total measurable chart at one rational input. -/
def ValueAndDerivative (a : ℚ) (f : ℝ → Option ℝ) (v m : ℚ) : Prop :=
  ∃ g : ℝ → ℝ, Measurable g ∧ (∀ x, f x = some (g x)) ∧
    g a = v ∧ HasDerivAt g (m : ℝ) (a : ℝ)

namespace ValueAndDerivative
variable {a v w m n : ℚ} {f g : ℝ → Option ℝ}

theorem constant (a v : ℚ) (c : Option ℝ) (h : c = some (v : ℝ)) :
    ValueAndDerivative a (fun _ => c) v 0 :=
  ⟨_, measurable_const, fun _ => h, rfl, by simpa using hasDerivAt_const (a : ℝ) (v : ℝ)⟩

theorem variableAt (a : ℚ) : ValueAndDerivative a (fun x => some x) a 1 :=
  ⟨id, measurable_id, fun _ => rfl, rfl, by simpa using hasDerivAt_id (a : ℝ)⟩

theorem add (hf : ValueAndDerivative a f v m) (hg : ValueAndDerivative a g w n) :
    ValueAndDerivative a (fun x => Value.add (f x) (g x)) (v+w) (m+n) := by
  obtain ⟨u, hu, fu, uv, du⟩ := hf
  obtain ⟨z, hz, gz, zw, dz⟩ := hg
  exact ⟨_, hu.add hz, fun x => by simp [fu, gz, Value.add, Value.mul], by simp [uv, zw],
    by simpa only [Rat.cast_add] using du.add dz⟩

theorem mul (hf : ValueAndDerivative a f v m) (hg : ValueAndDerivative a g w n) :
    ValueAndDerivative a (fun x => Value.mul (f x) (g x)) (v*w) (m*w+v*n) := by
  obtain ⟨u, hu, fu, uv, du⟩ := hf
  obtain ⟨z, hz, gz, zw, dz⟩ := hg
  exact ⟨_, hu.mul hz, fun x => by simp [fu, gz, Value.add, Value.mul], by simp [uv, zw],
    by simpa only [Rat.cast_add, Rat.cast_mul, uv, zw] using du.mul dz⟩

theorem pow (k : ℕ) (hf : ValueAndDerivative a f v m) :
    ValueAndDerivative a (fun x => (f x).map (· ^ k)) (v^k) ((k : ℚ)*v^(k-1)*m) := by
  obtain ⟨u, hu, fu, uv, du⟩ := hf
  exact ⟨_, hu.pow_const k, fun x => by simp [fu], by simp [uv],
    by simpa [uv] using du.pow k⟩

theorem critical (p : ℝ → Option Bool) {f : ℝ → Option ℝ} (q : Option ℝ) {a v : ℚ}
    (witness : ValueAndDerivative a f v 0) (query : q = some (v : ℝ))
    (flag : Option Bool) (selected : p a = flag) (active : flag ≠ some false) :
    densityAtValue (realPushforwardOnValue (some p) (some f)) q = none := by
  obtain ⟨g, hg, source, hit, slope⟩ := witness
  rw [funext source, query]
  exact densityCritical p g a v hg hit (selected ▸ active) (by simpa using slope.deriv)

end ValueAndDerivative
private theorem totalOutput {f : ℝ → Option ℝ} (total : ∀ x, Value.Defined (f x)) :
    f = fun x => some ((f x).getD 0) :=
  funext fun x => by obtain ⟨t, h⟩ := total x; simp [h]

private theorem avoidsTarget {f : ℝ → Option ℝ} {q : Option ℝ}
    (apart : Coordinates.Grid.Nonzero (fun x => Value.add (f x) (Value.mul (some ((-1 : ℤ) : ℝ)) q)))
    {x y} (hq : q = some y) (hf : f x = some y) : False :=
  apart x 0 (by simp [hq, hf, Value.add, Value.mul]) rfl

private theorem noOutputRoots {f : ℝ → Option ℝ} (total : ∀ x, Value.Defined (f x)) {y : ℝ}
    (apart : Coordinates.Grid.Nonzero (fun x => Value.add (f x) (Value.mul (some ((-1 : ℤ) : ℝ)) (some y)))) :
    ∀ x, (f x).getD 0 ≠ y := by
  intro x eq
  exact avoidsTarget apart rfl ((congrFun (totalOutput total) x).trans (congrArg some eq))

private theorem atomsOutsideDifference (f : ℝ → Option ℝ) (q : Option ℝ)
    (total : ∀ x, Value.Defined (f x)) (borel : BorelReal f)
    (apart : Coordinates.Grid.Nonzero (fun x => Value.add (f x) (Value.mul (some ((-1 : ℤ) : ℝ)) q))) :
    atomsValue (some f) q = q.map (fun _ => []) := by
  rcases q with _ | y
  · rfl
  calc
    _ = atomsValue (some fun x => some ((f x).getD 0)) (some y) :=
      congrArg (fun v => atomsValue (some v) (some y)) (totalOutput total)
    _ = fibreOn univ _ y := by rw [atomsValue_total _ borel.val, fibreOn_univ]
    _ = some [] := fibreOn_of_notMem_image (fun ⟨x, _, eq⟩ => noOutputRoots total apart x eq)

theorem fibreOutsideDifference (f : ℝ → Option ℝ) (q : Option ℝ)
    (total : ∀ x, Value.Defined (f x)) (borel : BorelReal f)
    (apart : Coordinates.Grid.Nonzero (fun x => Value.add (f x) (Value.mul (some ((-1 : ℤ) : ℝ)) q))) :
    value (some f) q = q.bind fun _ => zeroValue := by
  rw [value, atomsOutsideDifference f q total borel apart]
  cases q <;> rfl

theorem marginalOutsideDifference (f : ℝ → Option ℝ) (q : Option ℝ)
    (total : ∀ x, Value.Defined (f x)) (borel : BorelReal f)
    (apart : Coordinates.Grid.Nonzero (fun x => Value.add (f x) (Value.mul (some ((-1 : ℤ) : ℝ)) q))) :
    marginal (some f) q = q.bind fun _ => some ((0 : ℤ) : ℝ) := by
  rw [marginal, atomsOutsideDifference f q total borel apart]
  cases q <;> simp [observe]

theorem maskedOutsideDifference (p : Option (ℝ → Option Bool)) (f : ℝ → Option ℝ) (q : Option ℝ)
    (total : ∀ x, Value.Defined (f x)) (borel : BorelReal f)
    (apart : Coordinates.Grid.Nonzero (fun x => Value.add (f x) (Value.mul (some ((-1 : ℤ) : ℝ)) q))) :
    ((maskedKernel p (some f)).bind fun k => q.bind k) =
      p.bind fun _ => q.bind fun _ => zeroValue := by
  rcases p with _ | p
  · rfl
  rcases q with _ | y
  · rfl
  have roots := maskedAtoms_of_roots p (f := fun x => (f x).getD 0) (y := y) (xs := [])
    (by simp [List.Sorted]) (fun x => by simp [noOutputRoots total apart x])
  simp [maskedKernel, total, borel.val, roots, presentation, zeroValue]

private theorem atomsCritical {f : ℝ → Option ℝ} {q : Option ℝ} {a v : ℚ}
    (witness : ValueAndDerivative a f v 0) (query : q = some (v : ℝ)) :
    atomsValue (some f) q = none := by
  obtain ⟨g, hg, source, hit, slope⟩ := witness
  rw [funext source, query, atomsValue_total _ hg, ← fibreOn_univ]
  exact fibreOn_of_critical (x := (a:ℝ)) (mem_univ _) hit (by simpa using slope.deriv)

theorem ValueAndDerivative.fibreCritical {f : ℝ → Option ℝ} (q : Option ℝ) {a v : ℚ}
    (witness : ValueAndDerivative a f v 0) (query : q = some (v : ℝ)) :
    value (some f) q = none := by rw [value, atomsCritical witness query]; rfl

theorem ValueAndDerivative.marginalCritical {f : ℝ → Option ℝ} (q : Option ℝ) {a v : ℚ}
    (witness : ValueAndDerivative a f v 0) (query : q = some (v : ℝ)) :
    marginal (some f) q = none := by rw [marginal, atomsCritical witness query]; rfl

private theorem mapM_absent {f : α → Option β} {xs : List α} {x : α}
    (mem : x ∈ xs) (absent : f x = none) : xs.mapM f = none := by
  induction xs with
  | nil => simp at mem
  | cons t ts ih =>
    rcases List.mem_cons.mp mem with rfl | ht
    · simp [List.mapM_cons, absent]
    · cases h : f t <;> simp [List.mapM_cons, h, ih ht]

theorem ValueAndDerivative.maskedCritical (p : ℝ → Option Bool) {f : ℝ → Option ℝ} (q : Option ℝ) {a v : ℚ}
    (witness : ValueAndDerivative a f v 0) (query : q = some (v : ℝ))
    (flag : Option Bool) (selected : p a = flag) (active : flag ≠ some false) :
    ((maskedKernel (some p) (some f)).bind fun k => q.bind k) = none := by
  classical
  obtain ⟨g, hg, source, hit, slope⟩ := witness
  rw [funext source, query, maskedKernel_total _ _ hg]
  have failed : maskedAtom p g a = none := by
    have crit : deriv g a = 0 := by simpa using slope.deriv
    cases flag with
    | none => simp [maskedAtom, selected]
    | some b => cases b <;> simp_all [maskedAtom, crit]
  have missing : maskedAtoms p g v = none := by
    unfold maskedAtoms
    split
    · rename_i roots
      exact mapM_absent ((roots.choose_spec.2 a).mpr hit) failed
    · rfl
  simp [missing]

theorem fibreOn_congrAt {s t : Set ℝ} {f : ℝ → ℝ} {y : ℝ}
    (same : ∀ x, f x = y → (x ∈ s ↔ x ∈ t)) : fibreOn s f y = fibreOn t f y := by
  unfold fibreOn
  congr 1
  funext x
  exact propext ⟨fun h => ⟨(same x h.2).mp h.1,h.2⟩, fun h => ⟨(same x h.2).mpr h.1,h.2⟩⟩

private theorem fibreOn_output {s f y atoms} (h : fibreOn s f y = some atoms)
    {a : ℝ × ℝ} (ha : a ∈ atoms) : f a.1 = y := by
  have same : fibreOn s f y = fibreOn (s ∩ {x | f x = y}) f y :=
    fibreOn_congrAt fun x hx => by simp [hx]
  have hm := fibreOn_mem (same.symm.trans h) ha
  exact hm.2

/-- At one target only the source weights on that target's preimage enter the
density. This includes missing weights and critical preimages. -/
theorem densityCongrAt (p q : ℝ → Option Bool) (f : ℝ → ℝ) (meas : Measurable f) (y : ℝ)
    (same : ∀ x, f x = y → p x = q x) :
    densityAtValue (realPushforwardOnValue (some p) (some fun x => some (f x))) (some y) =
      densityAtValue (realPushforwardOnValue (some q) (some fun x => some (f x))) (some y) := by
  let w := fun x => Value.mask (p x) (some (1 : ℝ))
  let t := fun x => Value.mask (q x) (some (1 : ℝ))
  change densityAt (inLebesgueCoordinates (.density w _)) y = densityAt (inLebesgueCoordinates (.density t _)) y
  rw [activeObservation w f meas, activeObservation t f meas]
  have weights (x : ℝ) (hx : f x = y) : w x = t x := by simp [w,t,same x hx]
  rw [fibreOn_congrAt (s := {x | w x ≠ some 0}) (t := {x | t x ≠ some 0})
    (fun x hx => by simp [weights x hx])]
  cases h : fibreOn {x | t x ≠ some 0} f y with
  | none => rfl
  | some xs => exact observe_congr fun a ha => weights a.1 (fibreOn_output h ha)

theorem guardedValueDefined {c : Option Bool} {v : Option α} (yes : c = some true) (h : Value.Defined v) :
    Value.Defined (Binding.guardValue c v) := by simpa [yes, Binding.guardValue] using h

theorem definedGuardAt (test : ℝ → Option Bool) (r : ℚ) (q : Option ℝ) (hq : q = some (r : ℝ))
    (hd : Value.Defined (test r)) (y : ℝ) (hy : q = some y) : Value.Defined (test y) :=
  (Option.some.inj (hq.symm.trans hy)) ▸ hd

/-- A target guard can factor out of a graph density while the residual source
predicate stays under the integral. Only comparisons on the queried fibre enter. -/
theorem densityOutputFilter (p r : ℝ → Option Bool) (f : ℝ → Option ℝ) (test : ℝ → Option Bool)
    (q : Option ℝ) (total : ∀ x, Value.Defined (f x)) (borel : BorelReal f)
    (source : ∀ x y b, q = some y → f x = some y → test y = some b → p x = if b then r x else some false)
    (defined : ∀ y, q = some y → Value.Defined (test y)) :
    densityAtValue (realPushforwardOnValue (some p) (some f)) q =
      Value.mask (q.bind test) (densityAtValue (realPushforwardOnValue (some r) (some f)) q) := by
  cases q with
  | none => rfl
  | some y =>
    obtain ⟨b,hb⟩ := defined y rfl
    cases b with
    | false =>
      have zero := densityInactive p f (some y) total borel (fun x t ht hf =>
        by cases ht; exact source x y false rfl hf hb)
      simpa [hb, Value.mask] using zero
    | true =>
      let g := fun x => (f x).getD 0
      have rep (x : ℝ) : f x = some (g x) := by
        obtain ⟨v,h⟩ := total x
        simp [g,h]
      rw [funext rep]
      simp only [Option.some_bind, hb, Value.mask]
      exact densityCongrAt p r g borel.val y
        (fun x h => source x y true rfl ((rep x).trans (congrArg some h)) hb)

theorem outputFilterLeft {c : ℝ → Option Bool} (r : ℝ → Option Bool) {f : ℝ → Option ℝ}
    {test : ℝ → Option Bool} (eq : ∀ x y, f x = some y → c x = test y) (q : Option ℝ) :
    ∀ x y b, q = some y → f x = some y → test y = some b →
      Value.and (c x) (r x) = if b then r x else some false := by
  intro x y b _ hit value
  rw [eq x y hit, value]
  cases b <;> rfl

theorem outputFilterRight {c r : ℝ → Option Bool} {f : ℝ → Option ℝ}
    {test : ℝ → Option Bool} (eq : ∀ x y, f x = some y → c x = test y) (q : Option ℝ)
    (present : ∀ x y, q = some y → f x = some y → test y = some false → Value.Defined (r x)) :
    ∀ x y b, q = some y → f x = some y → test y = some b →
      Value.and (r x) (c x) = if b then r x else some false := by
  intro x y b hq hit value
  rw [eq x y hit, value]
  cases b with
  | true => cases h : r x with
    | none => rfl
    | some v => cases v <;> rfl
  | false =>
    obtain ⟨v,h⟩ := present x y hq hit value
    cases v <;> simp [h, Value.and]

theorem outputGuardTrue {test : ℝ → Option Bool} {q : Option ℝ} (r : ℚ) (hq : q = some (r : ℝ))
    (atTarget : test r = some true) : q.bind test = some true := by simp [hq, atTarget]

theorem outputFilterActive (r : ℝ → Option Bool) (f : ℝ → Option ℝ) (test : ℝ → Option Bool)
    (q : Option ℝ) (active : q.bind test = some true) :
    ∀ x y, q = some y → f x = some y → test y = some false → Value.Defined (r x) := by
  intro x y hq _ no
  simp [hq, no] at active

/-- A guard that factors through the output can be evaluated at the queried target.
Definedness of that guard is required only at a present query. -/
theorem densityOutputGuard (p : ℝ → Option Bool) (f : ℝ → Option ℝ) (test : ℝ → Option Bool)
    (q : Option ℝ) (total : ∀ x, Value.Defined (f x)) (borel : BorelReal f)
    (source : ∀ x y, f x = some y → p x = test y)
    (defined : ∀ y, q = some y → Value.Defined (test y)) :
    densityAtValue (realPushforwardOnValue (some p) (some f)) q =
      Value.mask (q.bind test) (densityAtValue (realPushforwardOnValue (some fun _ => some true) (some f)) q) :=
  densityOutputFilter p (fun _ => some true) f test q total borel
    (fun x y b _ hf hb => by rw [source x y hf,hb]; cases b <;> rfl) defined

end QSym.Distribution.GraphFibre
