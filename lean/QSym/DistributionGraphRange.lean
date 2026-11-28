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

/-- A target outside a total measurable output has an empty regular fibre, even if the
source predicate is partial. An absent predicate or query still propagates. -/
theorem densityOutside (p : Option (ℝ → Option Bool)) (f : ℝ → Option ℝ) (q : Option ℝ)
    (total : ∀ x, Value.Defined (f x)) (borel : BorelReal f)
    (outside : ∀ x y, q = some y → f x ≠ some y) :
    densityAtValue (realPushforwardOnValue p (some f)) q =
      p.bind fun _ => q.bind fun _ => some ((0 : ℤ) : ℝ) := by
  classical
  rcases p with _ | p
  · rfl
  rcases q with _ | y
  · rfl
  simp only [Option.some_bind, Int.cast_zero]
  let w := fun x => Value.mask (p x) (some (1 : ℝ))
  change densityAt (inLebesgueCoordinates (.density w f)) y = some 0
  rw [congrFun (coordinates_density _) y]
  have different : f ≠ some := fun eq => outside y y rfl (congrFun eq y)
  have empty : y ∉ (fun x => (f x).getD 0) '' {x | w x ≠ some 0} := by
    rintro ⟨x, _, hy⟩
    obtain ⟨t, ht⟩ := total x
    exact outside x y rfl (ht.trans (congrArg some (by simpa [ht] using hy)))
  simp [densityAt, realFibre, different, RealDensityFibre.density, chartDensity,
    total, borel.val, fibreOn_of_notMem_image empty, observe]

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

end QSym.Distribution.GraphFibre
