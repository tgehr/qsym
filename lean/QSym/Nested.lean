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

end QSym.Distribution
