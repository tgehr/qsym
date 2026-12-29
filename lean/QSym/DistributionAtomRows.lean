import QSym.DistributionGraph
import QSym.DistributionAcceptedRayBase

noncomputable section
namespace QSym.Distribution.GraphFibre

/-- A single real output and its signed coefficient. A zero coefficient still
retains the output needed by a strict partial test. -/
def atomRow : D ℝ → Option (ℝ × ℝ)
  | .dirac y => some (1, y)
  | .scale c d => (atomRow d).map (fun a => (c * a.1, a.2))
  | _ => none

private theorem atomRow_test {d : D ℝ} {a : ℝ × ℝ} (h : atomRow d = some a)
    (t : ℝ → Option ℝ) : integrate d t = Value.mul (some a.1) (t a.2) := by
  induction d generalizing a with
  | dirac y =>
    obtain rfl : (1, y) = a := Option.some.inj h
    exact (Value.mul_one_left _).symm
  | scale c d ih =>
    cases hd : atomRow d with
    | none => simp [atomRow, hd] at h
    | some b =>
      obtain rfl : (c * b.1, b.2) = a := by simpa [atomRow, hd] using h
      change Value.mul (some c) (integrate d t) = _
      rw [ih hd]
      cases t b.2 <;> simp [Value.mul, mul_assoc]
  | invalid | zero | add | density | integral | sum => simp [atomRow] at h

/-- Each empty row skips every test. A scaled Dirac retains its visit even
when its coefficient is zero, and an invalid row remains invalid. -/
inductive EmptyRow : D ℝ → Prop where
  | zero : EmptyRow .zero
  | scale (c : ℝ) {d} (empty : EmptyRow d) : EmptyRow (.scale c d)

theorem EmptyRow.atom {d} (h : EmptyRow d) : atomRow d = none := by
  induction h with
  | zero => rfl
  | scale _ _ ih => simp [atomRow, ih]

theorem EmptyRow.test {d} (h : EmptyRow d) (t : ℝ → Option ℝ) : integrate d t = some 0 := by
  induction h with
  | zero => rfl
  | scale _ _ ih => simp [integrate, ih, Value.mul]

def rowWeight (rows : ℝ → D ℝ) (x : ℝ) : ℝ := ((atomRow (rows x)).getD (0, 0)).1

/-- The endpoint is determined by visits, independently of their signed
coefficients. This criterion never discards a zero-weight visit. -/
structure IdentityRay (rows : ℝ → D ℝ) (b : ℝ) : Prop where
  accepted : ∀ x < b, atomRow (rows x) = some (rowWeight rows x, x)
  rejected : ∀ x, b ≤ x → EmptyRow (rows x)

theorem IdentityRay.unique {rows b c} (hb : IdentityRay rows b) (hc : IdentityRay rows c) : b = c := by
  apply le_antisymm
  · by_contra! h
    simpa [(hc.rejected c le_rfl).atom] using hb.accepted c h
  · by_contra! h
    simpa [(hb.rejected b le_rfl).atom] using hc.accepted b h

theorem IdentityRay.test {rows b} (hr : IdentityRay rows b) (t : ℝ → Option ℝ) :
    integrate (AcceptedRay.chart b (rowWeight rows)) t = integrate (.integral rows) t := by
  rw [AcceptedRay.test]
  apply congrArg (partialIntegral MeasureTheory.volume)
  funext x
  by_cases h : x < b
  · rw [if_pos h, atomRow_test (hr.accepted x h)]
  · rw [if_neg h, (hr.rejected x (le_of_not_gt h)).test]

/-- The domain records visits, regardless of their coefficients. -/
def visits (rows : ℝ → D ℝ) : Set ℝ := {x | (atomRow (rows x)).isSome}

structure IdentityFilter (rows : ℝ → D ℝ) : Prop where
  nonempty : (visits rows).Nonempty
  measurable : MeasurableSet (visits rows)
  accepted : ∀ x ∈ visits rows, atomRow (rows x) = some (rowWeight rows x, x)
  rejected : ∀ x ∉ visits rows, EmptyRow (rows x)

namespace IdentityFilter
variable {rows : ℝ → D ℝ}

/-- Keep every visited parameter. Send unused slots to a point that
already receives a visit, with weight zero. This also works for partial
tests, which must be defined on *every* visited row, even at weight zero. -/
def project (h : IdentityFilter rows) : ℝ → ℝ := by
  classical
  exact fun x => if x ∈ visits rows then x else h.nonempty.choose

theorem inside (h : IdentityFilter rows) {x} (hx : x ∈ visits rows) : h.project x = x := by
  simp [project, hx]

theorem outside (h : IdentityFilter rows) {x} (hx : x ∉ visits rows) : rowWeight rows x = 0 := by
  simp [rowWeight,(h.rejected x hx).atom]

def chart (h : IdentityFilter rows) : D ℝ :=
  .density (fun x => some (rowWeight rows x)) (fun x => some (h.project x))

private theorem missing {f : ℝ → Option ℝ} {x} (hx : f x = none) :
    partialIntegral MeasureTheory.volume f = none := by
  cases e : partialIntegral MeasureTheory.volume f with
  | none => rfl
  | some c =>
    obtain ⟨_,eq⟩ := ((partialIntegral_defined_iff _ _).mp ⟨c,e⟩).1 x
    simp [hx] at eq

theorem test (h : IdentityFilter rows) (t : ℝ → Option ℝ) :
    integrate h.chart t = integrate (.integral rows) t := by
  let a := h.nonempty.choose
  have ha : a ∈ visits rows := h.nonempty.choose_spec
  change partialIntegral MeasureTheory.volume
    (fun x => Value.mul (some (rowWeight rows x)) (t (h.project x))) =
    partialIntegral MeasureTheory.volume (fun x => integrate (rows x) t)
  cases e : t a with
  | none =>
    exact (missing (x := a) (by simp [h.inside ha, e, Value.mul])).trans
      (missing (x := a) (by rw [atomRow_test (h.accepted a ha)]; simp [e,Value.mul])).symm
  | some c =>
    apply congrArg (partialIntegral MeasureTheory.volume)
    funext x
    by_cases hx : x ∈ visits rows
    · rw [h.inside hx, atomRow_test (h.accepted x hx)]
    · rw [h.outside hx, (h.rejected x hx).test]
      have he : h.project x = a := by simp [project,hx,a]
      simp [he, e, Value.mul]

end IdentityFilter

/-- Keep full atom charts and open-ray charts. Also recover a measurable
identity restriction when the other rows skip their continuation. -/
def realIntegralRows (rows : ℝ → D ℝ) : D ℝ := by
  classical
  exact if ∀ r, (atomRow (rows r)).isSome then
    let a := fun r => (atomRow (rows r)).getD (0, 0)
    inLebesgueCoordinates (.density (fun r => some (a r).1) (fun r => some (a r).2))
  else if h : ∃ b, IdentityRay rows b then AcceptedRay.chart h.choose (rowWeight rows)
  else if h : IdentityFilter rows then h.chart
  else .integral rows

theorem realIntegralRows_of_atoms (rows : ℝ → D ℝ) (w f : ℝ → ℝ)
    (h : ∀ r, atomRow (rows r) = some (w r, f r)) :
    realIntegralRows rows = inLebesgueCoordinates (.density (fun r => some (w r)) (fun r => some (f r))) := by
  simp [realIntegralRows, h]

theorem realIntegralRows_of_ray {rows b} (h : IdentityRay rows b) :
    realIntegralRows rows = AcceptedRay.chart b (rowWeight rows) := by
  classical
  have notAtoms : ¬∀ r, (atomRow (rows r)).isSome := fun all =>
    by simpa [(h.rejected b le_rfl).atom] using all b
  have existsRay : ∃ c, IdentityRay rows c := ⟨b,h⟩
  rw [realIntegralRows, if_neg notAtoms, dif_pos existsRay, existsRay.choose_spec.unique h]

/-- Invalid, mixed, or otherwise non-atomic rows that do not skip their
continuation keep the original ordered integral. -/
theorem realIntegralRows_of_unsupported {rows : ℝ → D ℝ} {r : ℝ} (ha : atomRow (rows r) = none)
    (he : ¬ EmptyRow (rows r)) : realIntegralRows rows = .integral rows := by
  classical
  have hn : ¬∀ s, (atomRow (rows s)).isSome := fun all => by simpa [ha] using all r
  have noRay : ¬∃ b, IdentityRay rows b := by
    rintro ⟨b,ray⟩
    by_cases hr : r < b
    · simpa [ha] using ray.accepted r hr
    · exact he (ray.rejected r (le_of_not_gt hr))
  have noFilter : ¬IdentityFilter rows := fun h =>
    he (h.rejected r (by simp [visits, ha]))
  simp [realIntegralRows, hn, noRay, noFilter]

theorem realIntegralRows_of_invalid {rows : ℝ → D ℝ} {r : ℝ} (h : rows r = .invalid) :
    realIntegralRows rows = .integral rows := by
  apply realIntegralRows_of_unsupported (r := r)
  · rw [h]; rfl
  · rw [h]; intro he; cases he

/-- A non-atomic row rules out total atom coordinates. Both an ordered
integral and a restricted ray then preserve every strict partial test. -/
theorem realIntegralRows_missing_test {rows : ℝ → D ℝ} {r : ℝ} (h : atomRow (rows r) = none)
    (t : ℝ → Option ℝ) : integrate (realIntegralRows rows) t = integrate (.integral rows) t := by
  have hn : ¬∀ s, (atomRow (rows s)).isSome := fun all => by simpa [h] using all r
  rw [realIntegralRows, if_neg hn]
  split
  · rename_i ex
    exact ex.choose_spec.test t
  · split
    · rename_i h
      exact h.test t
    · rfl

/-- Before choosing coordinates the recovered parameter space agrees with
the ordered integral on every partial test, even at zero-weight rows. -/
private theorem atomRows_test {rows : ℝ → D ℝ} {w f : ℝ → ℝ}
    (h : ∀ r, atomRow (rows r) = some (w r, f r)) (t : ℝ → Option ℝ) :
    integrate (.density (fun r => some (w r)) (fun r => some (f r))) t = integrate (.integral rows) t := by
  apply congrArg (partialIntegral MeasureTheory.volume)
  funext r
  exact (atomRow_test (h r) t).symm

private theorem row_getD {rows : ℝ → D ℝ} (h : ∀ r, (atomRow (rows r)).isSome) (r : ℝ) :
    atomRow (rows r) = some ((atomRow (rows r)).getD (0, 0)) := by
  cases hr : atomRow (rows r) with
  | some a => rfl
  | none => simpa [hr] using h r

theorem realIntegralRows_total (rows : ℝ → D ℝ) (t : ℝ → ℝ) :
    integrate (realIntegralRows rows) (fun y => some (t y)) =
      integrate (.integral rows) (fun y => some (t y)) := by
  unfold realIntegralRows
  split
  · rename_i h
    rw [coordinates_test]
    exact atomRows_test (row_getD h) _
  · split
    · rename_i ex
      exact ex.choose_spec.test _
    · split
      · rename_i h
        exact h.test _
      · rfl

theorem realIntegralRows_partial (rows : ℝ → D ℝ) (t : ℝ → Option ℝ) :
    Value.Refines (integrate (realIntegralRows rows) t) (integrate (.integral rows) t) := by
  unfold realIntegralRows
  split
  · rename_i h
    rw [← atomRows_test (row_getD h) t]
    exact coordinates_partial _ _
  · split
    · rename_i ex
      rw [ex.choose_spec.test]
      exact fun _ ha => ha
    · split
      · rename_i h
        rw [h.test]
        exact fun _ ha => ha
      · exact fun _ ha => ha

def realIntegralValue (k : Option (ℝ → Option (D ℝ))) : Option (D ℝ) :=
  k.map (fun f => realIntegralRows (fun r => (f r).getD .invalid))

/-- A real-valued bind uses the row interpreter of a real integral for every
parameter chart of its source, including explicit real integrals. Point masses
carried through an intermediate output type can therefore recover their chart. -/
def realBind {α : Type} : D α → (α → Option (D ℝ)) → Option (D ℝ)
  | .density w v, k => some (realIntegralRows (fun r => (scaleValue (w r) ((v r).bind k)).getD .invalid))
  | .add a b, k => addValue (realBind a k) (realBind b k)
  | .scale r a, k => scaleValue (some r) (realBind a k)
  | .invalid, _ => none
  | .zero, _ => some .zero
  | .dirac a, k => k a
  | .integral f, k => some (realIntegralRows (fun r => (bind (f r) k).getD .invalid))
  | .sum f, k => some (.sum (fun i => (realBind (f i) k).getD .invalid))

def realBindValue {α : Type} (d : Option (D α)) (k : Option (α → Option (D ℝ))) : Option (D ℝ) := do
  realBind (← d) (← k)

private theorem add_test {β : Type} (x y : Option (D β)) (f : β → Option ℝ) :
    (addValue x y).bind (fun a => integrate a f) =
      Value.add (x.bind (fun a => integrate a f)) (y.bind (fun a => integrate a f)) := by
  cases x with
  | none => rfl
  | some a =>
    cases y with
    | some b => rfl
    | none =>
      change none = Value.add (integrate a f) none
      cases integrate a f <;> rfl

private theorem scale_test {β : Type} (r : ℝ) (x : Option (D β)) (f : β → Option ℝ) :
    (scaleValue (some r) x).bind (fun a => integrate a f) =
      Value.mul (some r) (x.bind (fun a => integrate a f)) := by
  cases x <;> rfl

private theorem missing_test {β : Type} (x : Option (D β)) (f : β → Option ℝ) :
    integrate (x.getD .invalid) f = x.bind (fun a => integrate a f) := by
  cases x <;> rfl

theorem realBind_test {α : Type} (d : D α) (k : α → Option (D ℝ)) (t : ℝ → ℝ) :
    (realBind d k).bind (fun a => integrate a (fun y => some (t y))) =
      (bind d k).bind (fun a => integrate a (fun y => some (t y))) := by
  induction d with
  | density w v => exact realIntegralRows_total _ t
  | add a b iha ihb =>
    change (addValue (realBind a k) (realBind b k)).bind _ = (addValue (bind a k) (bind b k)).bind _
    rw [add_test, add_test, iha, ihb]
  | scale r a ih =>
    change (scaleValue (some r) (realBind a k)).bind _ = (scaleValue (some r) (bind a k)).bind _
    rw [scale_test, scale_test, ih]
  | sum f ih =>
    change partialSum (fun i => integrate ((realBind (f i) k).getD .invalid) _) =
      partialSum (fun i => integrate ((bind (f i) k).getD .invalid) _)
    congr 1
    funext i
    rw [missing_test, missing_test]
    exact ih i
  | integral f _ => exact realIntegralRows_total _ t
  | invalid | zero | dirac => rfl

theorem realBind_total {α : Type} (d : Option (D α)) (k : Option (α → Option (D ℝ))) (t : ℝ → ℝ) :
    (realBindValue d k).bind (fun a => integrate a (fun y => some (t y))) =
      (bindValue d k).bind (fun a => integrate a (fun y => some (t y))) := by
  cases d with
  | none => rfl
  | some d =>
    cases k with
    | none => rfl
    | some k => exact realBind_test d k t

theorem realBind_mass {α : Type} (d : Option (D α)) (k : Option (α → Option (D ℝ))) :
    massValue (realBindValue d k) = massValue (bindValue d k) :=
  realBind_total d k (fun _ => 1)

theorem realIntegral_mass (k : Option (ℝ → Option (D ℝ))) :
    massValue (realIntegralValue k) = massValue (integralValue k) := by
  cases k with
  | none => rfl
  | some k => exact realIntegralRows_total _ (fun _ => 1)

/-- The real integral and both placements of a source weight build the same
parameter chart for any total signed weight and total output. -/
theorem realIntegral_dirac (w f : ℝ → ℝ) :
    realIntegralValue (some fun x => scaleValue (some (w x)) (diracValue (some (f x)))) =
      some (inLebesgueCoordinates (.density (fun x => some (w x)) (fun x => some (f x)))) := by
  apply congrArg some
  apply realIntegralRows_of_atoms
  intro x
  simp [scaleValue, diracValue, atomRow]

theorem realBind_dirac (w f : ℝ → ℝ) :
    realBindValue lebesgueValue (some fun x => scaleValue (some (w x)) (diracValue (some (f x)))) =
      some (inLebesgueCoordinates (.density (fun x => some (w x)) (fun x => some (f x)))) := by
  apply congrArg some
  apply realIntegralRows_of_atoms
  intro x
  simp [scaleValue, diracValue, atomRow]

theorem realBind_weight_dirac (w f : ℝ → ℝ) :
    realBindValue (weightValue (some fun x => some (w x)) lebesgueValue)
      (some fun x => diracValue (some (f x))) =
      some (inLebesgueCoordinates (.density (fun x => some (w x)) (fun x => some (f x)))) := by
  simp only [weightValue, lebesgueValue, densityValue, Option.some_bind, weight, Value.mul_one_left]
  apply congrArg some
  apply realIntegralRows_of_atoms
  intro x
  simp [scaleValue, diracValue, atomRow, Value.mul]

/-- A continuous value may be stored in a Dirac success marker and later
sampled from that marker. The real-valued bind recovers the original weighted
parameter chart, including when its coefficient is zero or negative. -/
theorem realBind_unwrap_dirac (w f : ℝ → ℝ) :
    realBindValue (bindValue (some (.density (fun r => some (w r)) (fun r => some (f r))))
        (some fun x => some (.dirac (.dirac x)))) (some some) =
      some (inLebesgueCoordinates (.density (fun r => some (w r)) (fun r => some (f r)))) := by
  apply congrArg some
  apply realIntegralRows_of_atoms
  intro r
  simp [bind, scaleValue, atomRow]

/-- Putting values of an identity chart into Dirac markers and sampling
them back preserves the distribution itself, hence also each pointwise
density and every partial test. Totality is required only of the score. -/
theorem unwrap_weighted_lebesgue (w : ℝ → Option ℝ) (ht : ∀ x, Value.Defined (w x)) :
    realBindValue (bindValue (weightValue (some w) lebesgueValue)
      (some fun x => diracValue (diracValue (some x)))) (some some) =
    weightValue (some w) lebesgueValue := by
  obtain ⟨u,hu⟩ := Classical.axiomOfChoice ht
  rw [funext hu]
  have weighted : weightValue (some fun x => some (u x)) lebesgueValue =
      some (.density (fun x => some (u x)) some) := by
    change some (Presentation.density (fun x => Value.mul (some 1) (some (u x))) some) = _
    simp [Value.mul]
  rw [weighted]
  exact (realBind_unwrap_dirac u (fun x => x)).trans (congrArg some (coordinates_identity _))

theorem unwrap_lebesgue :
    realBindValue (bindValue lebesgueValue (some fun x => diracValue (diracValue (some x))))
      (some some) = lebesgueValue :=
  (realBind_unwrap_dirac (fun _ => 1) (fun x => x)).trans (congrArg some (coordinates_identity _))

end QSym.Distribution.GraphFibre
