import QSym.Collected

/-!
An observer of a returned law may depend on its integrals, but not on how
a sum of atoms was parenthesized. The equality below is only a terminal
observation. In particular it cannot be used to change the argument of
a partial function in a program.
-/
namespace QSym.Distribution

/-- Normalize the outer computation, retaining its distribution-valued
result. The tests are total and respect observational equality of laws. -/
def NestedNormalized {α : Type} (a b : Option (D (D α))) : Prop :=
  ∃ z : ℝ, 0 < z ∧ massValue a = some z ∧
    ∀ f : D α → ℝ, (∀ x y, TotalEq (some x) (some y) → f x = f y) →
      ((scaleValue (some z⁻¹) a).bind fun d => integrate d (fun x => some (f x))) =
      (b.bind fun d => integrate d (fun x => some (f x)))

/-- Every outer path returns the same law, possibly with different syntax. -/
def ReturnsLaw {α : Type} (y : D α) : D (D α) → Prop
  | .dirac x => TotalEq (some x) (some y)
  | .zero => True
  | .add a b => ReturnsLaw y a ∧ ReturnsLaw y b
  | .scale _ a => ReturnsLaw y a
  | _ => False

theorem ReturnsLaw.pairing {α : Type} {d : D (D α)} {y : D α} (h : ReturnsLaw y d)
    (f : D α → ℝ) (respects : ∀ x y, TotalEq (some x) (some y) → f x = f y) :
    integrate d (fun x => some (f x)) =
      Value.mul (integrate d (fun _ => some 1)) (some (f y)) := by
  induction d with
  | dirac x => simp [integrate, respects x y h, Value.mul]
  | zero => simp [integrate, Value.mul]
  | add a b ha hb =>
    simp only [ReturnsLaw] at h
    rw [integrate, ha h.1, hb h.2, integrate]
    cases integrate a (fun _ => some 1) <;> cases integrate b (fun _ => some 1) <;>
      simp [Value.add, Value.mul, add_mul]
  | scale r d ih =>
    rw [integrate, ih h, integrate]
    cases integrate d (fun _ => some 1) <;> simp [Value.mul, mul_assoc]
  | _ => contradiction

theorem NestedNormalized.ofPoint {α : Type} {d : D (D α)} {y : D α} {z : ℝ}
    (hz : 0 < z) (hm : massValue (some d) = some z) (h : ReturnsLaw y d) :
    NestedNormalized (some d) (some (.dirac y)) := by
  refine ⟨z, hz, hm, ?_⟩
  intro f respects
  change integrate d (fun _ => some 1) = some z at hm
  change Value.mul (some z⁻¹) (integrate d (fun x => some (f x))) = some (f y)
  rw [h.pairing f respects, hm]
  simp [Value.mul, ← mul_assoc, hz.ne']

/-- Check outer mass and every returned inner law separately. -/
macro "qsym_nested " z:term : tactic => `(tactic| (
  qsym_collect_casts
  refine NestedNormalized.ofPoint (z := $z) ?_ ?_ ?_
  · norm_num
  · qsym_collect_pairing
  · repeat' first | apply And.intro | exact True.intro | qsym_collect
))

/-- Observe a first-class measure by its integrals against every total score
of the observed elements. Iterating this operator exposes arbitrarily many
layers, without identifying measures inside an arbitrary program. -/
noncomputable def lawView {α β : Type} (key : α → β) (d : D α) : (β → ℝ) → Option ℝ :=
  fun f => integrate d (fun x => some (f (key x)))

def ViewEq {α β : Type} (key : α → β) (a b : Option (D α)) : Prop :=
  ∀ f : β → ℝ, (a.bind fun d => lawView key d f) = (b.bind fun d => lawView key d f)

theorem ViewEq.mass {α β : Type} {key : α → β} {a b : Option (D α)} (h : ViewEq key a b) :
    massValue a = massValue b := by
  exact h (fun _ => 1)

def ViewNormalized {α β : Type} (key : α → β) (a b : Option (D α)) : Prop :=
  ∃ z : ℝ, 0 < z ∧ massValue a = some z ∧ ViewEq key (scaleValue (some z⁻¹) a) b

/-- Reinsert a success marker on every point of a finite returned law. -/
def successes {α : Type} (d : D α) : D (D α) :=
  (bind d (fun x => some (.dirac (.dirac x)))).getD .invalid

macro "qsym_view" : tactic => `(tactic| (
  qsym_collect_casts
  intro f
  unfold lawView
  repeat' simp only [withFailure, successes, diracValue, addValue, scaleValue, zeroValue,
    bindValue, Distribution.bind, Option.map_some, Option.getD_some, Option.some_bind, integrate,
    Value.add, Value.mul, id_eq]
  <;> norm_num <;> ring_nf
))
macro "qsym_view_normalize " z:term : tactic => `(tactic| (
  qsym_collect_casts
  refine ⟨$z, ?_, ?_, ?_⟩
  · norm_num
  · qsym_collect_pairing
  · qsym_view
))


/-- A success marker preserves the returned value, including higher-order
values. Unit mass rules out an undefined payload. -/
theorem checkedPoint {α : Type} {x : Option α}
    (hm : massValue (diracValue (diracValue x)) = some 1) :
    Normalized (diracValue (diracValue x)) (withFailure (diracValue x) 0) ∧
    TotalEq (diracValue (diracValue x)) (withFailure (diracValue x) 0) := by
  cases x with
  | none => contradiction
  | some x =>
    constructor
    · qsym_normalize (1)
    · qsym_collect

/-- Restore success markers on an arbitrary returned law without changing
the returned law into a draw from it. -/
def tagSuccess {α : Type} (d : Option (D α)) : Option (D (D α)) :=
  bindValue d (some fun x => some (.dirac (.dirac x)))

theorem view_unit_scale {α : Type} (d : Option (D α)) {w : Option ℝ} (hw : w = some 1) :
    (scaleValue w d).map (lawView id) = d.map (lawView id) := by
  subst w
  cases d with
  | none => rfl
  | some d =>
    apply congrArg Option.some
    funext t
    exact Value.mul_one_left _

/-- Terminal checked points may expose equal inner laws. The two views
retain the marker and the returned measure as distinct observations. -/
theorem checkedViewPoint {α β : Type} {key : α → β} {x y : Option α}
    (hm : massValue (diracValue (diracValue x)) = some 1)
    (h : x.map key = y.map key) :
    ViewNormalized (lawView key) (diracValue (diracValue x)) (withFailure (diracValue y) 0) ∧
    ViewEq (lawView key) (diracValue (diracValue x)) (withFailure (diracValue y) 0) := by
  cases x with
  | none => contradiction
  | some x =>
    cases y with
    | none => contradiction
    | some y =>
      have hxy : key x = key y := Option.some.inj h
      have hk : lawView key (.dirac x) = lawView key (.dirac y) := by
        funext f
        exact congrArg (fun a => some (f a)) hxy
      constructor
      · refine ⟨1, by norm_num, hm, ?_⟩
        intro f
        change some ((1 : ℝ)⁻¹ * f (lawView key (.dirac x))) =
          some (f (lawView key (.dirac y)) + 0 * f (lawView key .zero))
        simp [hk]
      · intro f
        change some (f (lawView key (.dirac x))) =
          some (f (lawView key (.dirac y)) + 0 * f (lawView key .zero))
        simp [hk]

theorem checkedLawPoint {α : Type} {x y : Option (D α)}
    (hm : massValue (diracValue (diracValue x)) = some 1)
    (h : x.map (lawView id) = y.map (lawView id)) :
    ViewNormalized (lawView (lawView id)) (diracValue (diracValue x)) (withFailure (diracValue y) 0) ∧
    ViewEq (lawView (lawView id)) (diracValue (diracValue x)) (withFailure (diracValue y) 0) :=
  checkedViewPoint hm h

/-- A terminal observer of a returned function can query its law at every
argument. A missing result stays distinct from a defined zero measure. -/
noncomputable def kernelView {α β γ : Type} (key : β → γ) (f : α → Option (D β)) :
    α → Option ((γ → ℝ) → Option ℝ) :=
  fun x => (f x).map (lawView key)

end QSym.Distribution
