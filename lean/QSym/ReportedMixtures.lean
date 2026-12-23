import QSym.ReportedStatistics
import QSym.MixtureObservation
import QSym.PointSupport

/-! Mixtures of densities and points, and laws on the truth values with
symbolic weights, as terms. A factor before a sum moves into its summands,
where a component without mass may be left out. -/
noncomputable section
namespace QSym.Distribution.Reported
variable {α β : Type}

/-- The integral of a score against an outcome, and against the outcomes
behind a marker. -/
def plain (f : α → ℝ) (x : α) : Option ℝ := some (f x)
def live (f : α → ℝ) (d : D α) : Option ℝ := integrate d fun x => some (f x)

/-- The outcomes of `a`, as `t` reads them, are those of `b`. -/
def Outcomes (t : (α → ℝ) → β → Option ℝ) (a : Option (D β)) (b : Option (D α)) : Prop :=
  ∀ f, (a.bind fun d => integrate d (t f)) = b.bind fun d => integrate d fun x => some (f x)

/-- The same with a factor. -/
def Spread (t : (α → ℝ) → β → Option ℝ) (c : ℝ) (a : Option (D β)) (b : Option (D α)) : Prop :=
  ∀ f, Value.mul (some c) (a.bind fun d => integrate d (t f)) = b.bind fun d => integrate d fun x => some (f x)

namespace Outcomes

theorem same (a : Option (D α)) : Outcomes plain a a := fun _ => rfl
theorem point (x : Option α) : Outcomes live (diracValue (diracValue x)) (diracValue x) := by
  cases x <;> exact fun _ => rfl
theorem failure : Outcomes (α := α) live (diracValue zeroValue) zeroValue := fun _ => rfl
theorem none_ : Outcomes (α := α) (β := D α) live zeroValue zeroValue := fun _ => rfl
theorem drawn (d : Option (D α)) : Outcomes live (bindValue d (some fun x => diracValue (diracValue (some x)))) d := by
  intro f
  rw [MixtureObservation.bind_test]
  rfl
theorem unit {t : (α → ℝ) → β → Option ℝ} {a : Option (D β)} {b : Option (D α)} {w : Option ℝ} (hw : w = some 1)
    (h : Outcomes t a b) : Outcomes t (scaleValue w a) b := by
  subst hw
  intro f
  rw [integrate_scaleValue, h f, Value.mul_one_left]

end Outcomes

namespace Spread
variable {t : (α → ℝ) → β → Option ℝ} {a a' : Option (D β)} {b b' : Option (D α)} {c : ℝ}

theorem one (h : Outcomes t a b) : Spread t 1 a b := fun f => by rw [h f, Value.mul_one_left]
theorem leaf {w : Option ℝ} (hw : w = some c) (h : Outcomes t a b) : Spread t c a (scaleValue w b) := by
  subst hw
  intro f
  rw [integrate_scaleValue, h f]
theorem null (h : Outcomes t a zeroValue) : Spread t c a zeroValue := fun f => by
  rw [h f]; exact congrArg some (mul_zero c)
theorem scale {w : Option ℝ} {v c' : ℝ} (hw : w = some v) (hc : c * v = c') (h : Spread t c' a b) :
    Spread t c (scaleValue w a) b := by
  subst hw hc
  intro f
  rw [← h f, integrate_scaleValue]
  exact (Value.mul_assoc (some c) (some v) _).symm
theorem add (h : Spread t c a b) (h' : Spread t c a' b') : Spread t c (addValue a a') (addValue b b') := by
  intro f
  rw [integrate_addValue, integrate_addValue, ← h f, ← h' f, Value.mul_add]
theorem left (h : Spread t c a b) (h' : Spread t c a' zeroValue) : Spread t c (addValue a a') b := by
  intro f
  rw [integrate_addValue, Value.mul_add, h f, h' f]
  exact Value.add_zero_right _
theorem right (h : Spread t c a zeroValue) (h' : Spread t c a' b) : Spread t c (addValue a a') b := by
  intro f
  rw [integrate_addValue, Value.mul_add, h f, h' f]
  exact Value.add_zero_left _

theorem raw {a b : Option (D α)} (h : Spread plain 1 a b) : TotalEq a b := by
  intro f
  have e := h f
  rwa [Value.mul_one_left] at e
private theorem success {a : Option (D (D ℝ))} (f : ℝ → ℝ) :
    ((GraphFibre.realBindValue a (some some)).bind fun d => integrate d fun x => some (f x)) =
      a.bind fun d => integrate d (live f) := by
  rw [GraphFibre.realBind_total, MixtureObservation.bind_test]; rfl
theorem raw_live {a : Option (D (D ℝ))} {b : Option (D ℝ)} (h : Spread live 1 a b) :
    TotalEq (GraphFibre.realBindValue a (some some)) b := by
  intro f
  have e := h f
  rw [Value.mul_one_left] at e
  exact (success f).trans e
theorem normalized {a b : Option (D α)} {z : ℝ} (hz : massValue a = some z) (positive : 0 < z) (hc : z⁻¹ = c)
    (h : Spread plain c a b) : TotalEq (normalizeAgainst a a) b := by
  subst hc
  intro f
  rw [normalizeAgainst, hz, Option.some_bind, if_neg positive.ne', integrate_scaleValue]
  exact h f
theorem normalized_live {a : Option (D (D ℝ))} {b : Option (D ℝ)} {z : ℝ} (hz : massValue a = some z) (positive : 0 < z)
    (hc : z⁻¹ = c) (h : Spread live c a b) : TotalEq (normalizeAgainst a (GraphFibre.realBindValue a (some some))) b := by
  subst hc
  intro f
  rw [normalizeAgainst, hz, Option.some_bind, if_neg positive.ne', integrate_scaleValue, success]
  exact h f

end Spread

/-- A law on the truth values: `yes` is the certified weight of true, and `no`
that of false, its complement in the mass. -/
theorem complemented {s : Option (D Bool)} {m k yes no v w : Option ℝ} {u : ℝ}
    (hs : massValue s = some u)
    (ht : massValue (weightValue (some fun x : Bool => some (if x then 1 else 0)) s) = m)
    (hk : k = some 1) (hv : Value.mul m k = yes) (hd : Binding.definedValue yes = some true)
    (h1 : v = some u) (h2 : w = some (-1)) (hn : Value.add v (Value.mul yes w) = no) :
    TotalEq s (no.bind fun f => yes.bind fun t => some (.add (.scale f (.dirac false)) (.scale t (.dirac true)))) := by
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp (Option.some.inj hd)
  subst hk h1 h2 hn
  have hm : m = some p := by
    rw [← hp, ← hv]
    cases m with
    | none => rfl
    | some x => exact congrArg some (mul_one x).symm
  rw [hm] at ht
  rw [hp]
  intro f
  rw [bool_pairing s _ _ hs ht f]
  change _ = some ((u + p * -1) * f false + p * f true)
  congr 1; ring

theorem complemented_normalized {a : Option (D α)} {s : Option (D Bool)} {m k yes no v w : Option ℝ} {z u : ℝ}
    (hz : massValue a = some z) (positive : 0 < z) (hs : massValue s = some u)
    (ht : massValue (weightValue (some fun x : Bool => some (if x then 1 else 0)) s) = m)
    (hk : k = some 1) (hv : Value.mul m k = yes) (hd : Binding.definedValue yes = some true)
    (h1 : v = some u) (h2 : w = some (-1)) (hn : Value.add v (Value.mul yes w) = no) :
    TotalEq (normalizeAgainst a s) (no.bind fun f => yes.bind fun t =>
      some (.scale z⁻¹ (.add (.scale f (.dirac false)) (.scale t (.dirac true))))) := by
  have h := complemented hs ht hk hv hd h1 h2 hn
  intro f
  rw [normalizeAgainst, hz, Option.some_bind, if_neg positive.ne', integrate_scaleValue, h f]
  cases no <;> cases yes <;> rfl

theorem complemented_unit {a : Option (D α)} {s : Option (D Bool)} {m k yes no v w : Option ℝ} {u : ℝ}
    (hz : massValue a = some 1) (hs : massValue s = some u)
    (ht : massValue (weightValue (some fun x : Bool => some (if x then 1 else 0)) s) = m)
    (hk : k = some 1) (hv : Value.mul m k = yes) (hd : Binding.definedValue yes = some true)
    (h1 : v = some u) (h2 : w = some (-1)) (hn : Value.add v (Value.mul yes w) = no) :
    TotalEq (normalizeAgainst a s) (no.bind fun f => yes.bind fun t =>
      some (.add (.scale f (.dirac false)) (.scale t (.dirac true)))) := by
  have h := complemented hs ht hk hv hd h1 h2 hn
  intro f
  rw [normalizeAgainst, hz, Option.some_bind, if_neg one_ne_zero, integrate_scaleValue, h f, inv_one,
    Value.mul_one_left]

#qsym_check_axioms Spread.normalized
#qsym_check_axioms Spread.normalized_live
#qsym_check_axioms complemented
#qsym_check_axioms complemented_normalized
#qsym_check_axioms complemented_unit
end QSym.Distribution.Reported
