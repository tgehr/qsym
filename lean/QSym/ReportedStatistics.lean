import QSym.FiniteLaw
import QSym.KnownValue
import QSym.LinearTests
import QSym.DiscardedEvent
import QSym.ConstantKernel

/-! Terminal statements from the values of masses and moments. The values are
real expressions, written as data over a list of atoms, and a computation on
these data checks what the statement asks of them. -/
noncomputable section
namespace QSym.Distribution.Reported
open RealTerm (Term)

variable {α β : Type}

theorem failureShare {all : Option (D α)} {success : Option (D β)} (xs : List ℝ) (z s p : Term)
    (hz : massValue all = some (z.denote xs)) (hs : massValue success = some (s.denote xs))
    (positive : 0 < z.denote xs) (nonnegative : 0 ≤ s.denote xs) (most : s.denote xs ≤ z.denote xs)
    (h : (Term.mul p z).same (.sub z s) = true) : FailureShare all success (p.denote xs) := by
  have e := RealTerm.equal xs _ _ h
  simp only [RealTerm.Term.denote] at e
  refine ⟨_, _, hz, hs, nonnegative, most, ?_⟩
  rw [if_neg positive.ne', eq_sub_iff_add_eq, ← eq_sub_iff_add_eq', eq_comm, eq_div_iff positive.ne',
    sub_mul, one_mul, e, sub_sub_cancel]

/-- Without evidence every outcome is a failure, by convention. -/
theorem failureShare_none {all : Option (D α)} {success : Option (D β)}
    (hz : massValue all = some 0) (hs : massValue success = some 0) : FailureShare all success 1 :=
  ⟨0, 0, hz, hs, le_rfl, le_rfl, (if_pos rfl).symm⟩

theorem failureMass {all : Option (D α)} {success : Option (D β)} (xs : List ℝ) (z s p : Term)
    (hz : massValue all = some (z.denote xs)) (hs : massValue success = some (s.denote xs))
    (nonnegative : 0 ≤ s.denote xs) (most : s.denote xs ≤ z.denote xs)
    (h : p.same (.sub z s) = true) : FailureMass all success (p.denote xs) :=
  ⟨_, _, hz, hs, nonnegative, most, RealTerm.equal xs _ _ h⟩

theorem mean {d : Option (D α)} {f : α → ℝ} (xs : List ℝ) (z m v : Term)
    (hz : massValue d = some (z.denote xs))
    (hm : massValue (weightValue (some fun x => some (f x)) d) = some (m.denote xs))
    (positive : 0 < z.denote xs) (h : m.same (.mul z v) = true) : ConditionalMean d f (v.denote xs) :=
  mean_of_masses _ _ hz hm positive (RealTerm.equal xs _ _ h)

theorem integral {d : Option (D α)} {f : α → ℝ} (xs : List ℝ) (m v : Term)
    (hm : massValue (weightValue (some fun x => some (f x)) d) = some (m.denote xs))
    (h : m.same v = true) : RawIntegral d f (v.denote xs) :=
  rawIntegral_of_mass (hm.trans (congrArg some (RealTerm.equal xs _ _ h)))

/-- The integral of a score that the reduction reads through embeddings. -/
theorem scored {d : Option (D α)} {f g : α → Option ℝ} {x y : Option ℝ}
    (moment : massValue (weightValue (some g) d) = x) (cast : ∀ a, f a = g a) (value : x = y) :
    massValue (weightValue (some f) d) = y := by
  rw [show f = g from funext cast]; exact moment.trans value

theorem natural (n : ℕ) : some (n : ℝ) =
    Functions.castQR.apply (Functions.castZQ.apply (Functions.castNZ.apply (some n))) := congrFun nat_score n
theorem integer (n : ℤ) : some (n : ℝ) = Functions.castQR.apply (Functions.castZQ.apply (some n)) := congrFun int_score n
theorem rational (q : ℚ) : some (q : ℝ) = Functions.castQR.apply (some q) := congrFun rat_score q
theorem truth (p : Bool) : some (if p then (1 : ℝ) else 0) = Value.mask (some p) (some ((1 : ℤ) : ℝ)) :=
  congrFun bool_score p

/-! Without markers every outcome succeeds. -/

theorem noFailure {a : Option (D α)} {Q : ℝ → Prop} (h : ∃ z : ℝ, 0 < z ∧ massValue a = some z ∧ Q z) :
    FailureShare a a 0 := by
  obtain ⟨z, hz, h, _⟩ := h
  exact ⟨z, z, h, h, hz.le, le_rfl, by rw [if_neg hz.ne', div_self hz.ne', sub_self]⟩

theorem wholeMass {a : Option (D α)} {z : ℝ} (h : massValue a = some z) (nonnegative : 0 ≤ z) : FailureMass a a 0 :=
  ⟨z, z, h, h, nonnegative, le_rfl, (sub_self z).symm⟩

/-- A law of mass one has no failure, where nothing marks one. -/
theorem wholeShare {a : Option (D α)} (h : massValue a = some 1) : FailureShare a a 0 :=
  noFailure (Q := fun _ => True) ⟨1, one_pos, h, trivial⟩

/-- The integral over a law of mass one is its mean. -/
theorem _root_.QSym.Distribution.ConditionalMean.unit {a : Option (D α)} {f : α → ℝ} {v : ℝ} (h : ConditionalMean a f v)
    (mass : massValue a = some 1) : RawIntegral a f v := by
  obtain ⟨z, _, hz, hv⟩ := h
  have e : z = 1 := Option.some.inj (hz.symm.trans mass)
  subst e
  rwa [one_mul] at hv

theorem allFailure {a : Option (D α)} (h : TotalEq a zeroValue) : FailureShare a a 1 :=
  failureShare_none h.mass h.mass

theorem noFailure_raw {a : Option (D α)} (xs : List ℝ) (qs : List α) (e : FiniteLaw) (z : Term)
    (nonnegative : 0 ≤ z.denote xs) (h : TotalEq a (some (e.denote xs qs)))
    (hz : (e.within xs.length qs.length && e.mass.same z) = true) : FailureMass a a 0 := by
  rw [Bool.and_eq_true] at hz
  have mass := h.mass.trans (FiniteLaw.mass_denote xs qs e hz.1)
  rw [RealTerm.equal xs _ _ hz.2] at mass
  exact ⟨_, _, mass, mass, nonnegative, le_rfl, (sub_self _).symm⟩

/-- Conditioning on nothing leaves nothing, by convention. -/
theorem noEvidence {a : Option (D α)} (s : Option (D β)) (h : massValue a = some 0) :
    massValue a = some 0 ∧ normalizeAgainst a s = zeroValue ∧ (1 : ℝ) = 1 :=
  ⟨h, normalizeAgainst_zero s h, rfl⟩

/-- A mean that is left as an expression of the binding language, and that is
known to be defined. -/
theorem mean_defined {d : Option (D α)} {f : α → ℝ} {average m k : Option ℝ} (z : ℝ)
    (domain : Binding.definedValue average = some true) (division : Value.mul m k = average)
    (hz : massValue d = some z) (hm : massValue (weightValue (some fun x => some (f x)) d) = m)
    (factor : k = some z⁻¹) (positive : 0 < z) :
    ∃ v : ℝ, average = some v ∧ ConditionalMean d f v := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (Option.some.inj domain)
  exact ⟨v, hv, mean_of_measurement z (division.trans hv) hz hm factor positive⟩

theorem integral_defined {d : Option (D α)} {f : α → ℝ} {average m k : Option ℝ}
    (domain : Binding.definedValue average = some true) (division : Value.mul m k = average)
    (hm : massValue (weightValue (some fun x => some (f x)) d) = m) (factor : k = some 1) :
    ∃ v : ℝ, average = some v ∧ RawIntegral d f v := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (Option.some.inj domain)
  exact ⟨v, hv, rawIntegral_of_mass (measurement_unit (division.trans hv) hm factor)⟩

/-- The inverse of a mass, as the expression that divides by it. -/
theorem factor {k : Option ℝ} (xs : List ℝ) (z q : Term) (hk : k = some (q.denote xs))
    (positive : 0 < z.denote xs) (h : (Term.mul q z).same .one = true) : k = some (z.denote xs)⁻¹ := by
  have e := RealTerm.equal xs _ _ h
  simp only [RealTerm.Term.denote] at e
  rw [hk, eq_inv_of_mul_eq_one_left e]

private theorem normalizeAgainst_known {a : Option (D α)} {z : ℝ} (hz : massValue a = some z) (positive : 0 < z)
    (s : Option (D β)) (f : β → ℝ) :
    (normalizeAgainst a s).bind (fun d => integrate d (fun x => some (f x))) =
      Value.mul (some z⁻¹) (s.bind fun d => integrate d (fun x => some (f x))) := by
  rw [normalizeAgainst, hz, Option.some_bind, if_neg positive.ne', integrate_scaleValue]

private theorem scaled_shown (xs ys : List ℝ) (z s t : Term) (positive : 0 < z.denote xs) (hw : z.within xs.length = true)
    (h : s.same (.mul z t) = true) :
    (z.denote xs)⁻¹ * s.denote (xs ++ ys) = t.denote (xs ++ ys) := by
  have e := RealTerm.equal (xs ++ ys) _ _ h
  simp only [RealTerm.Term.denote] at e
  rw [e, FiniteLaw.denote_append xs ys z hw, inv_mul_cancel_left₀ positive.ne']

/-- A Boolean law has the weights that its mass and that of the true event
give. The points are the false and the true one, in this order. -/
theorem boolean (xs : List ℝ) {a : Option (D α)} {s : Option (D Bool)} (z u m : Term) (e : FiniteLaw)
    (hz : massValue a = some (z.denote xs)) (hs : massValue s = some (u.denote xs))
    (hm : massValue (weightValue (some fun x : Bool => some (if x then 1 else 0)) s) = some (m.denote xs))
    (positive : 0 < z.denote xs)
    (h : (z.within xs.length && u.within xs.length && m.within xs.length && e.within xs.length 2 &&
      (Term.add (.mul (.sub u m) (.atom xs.length)) (.mul m (.atom (xs.length + 1)))).same
        (.mul z (e.integral fun i => .atom (xs.length + i)))) = true) :
    TotalEq (normalizeAgainst a s) (some (e.denote xs [false, true])) := by
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨hzw, huw⟩, hmw⟩, he⟩, h⟩ := h
  intro f
  show _ = integrate _ _
  rw [normalizeAgainst_known hz positive, bool_pairing s _ _ hs hm f, FiniteLaw.integrate_denote f xs [false, true] e he]
  refine congrArg some ((congrArg _ ?_).trans (scaled_shown xs _ z _ _ positive hzw h))
  have f0 := FiniteLaw.atomAt_beyond xs ([false, true].map f) 0
  have f1 := FiniteLaw.atomAt_beyond xs ([false, true].map f) 1
  simp only [RealTerm.Term.denote, FiniteLaw.denote_append xs _ _ huw, FiniteLaw.denote_append xs _ _ hmw]
  rw [Nat.add_zero] at f0
  rw [f0, f1]; rfl

theorem boolean_raw (xs : List ℝ) {s : Option (D Bool)} (u m : Term) (e : FiniteLaw)
    (hs : massValue s = some (u.denote xs))
    (hm : massValue (weightValue (some fun x : Bool => some (if x then 1 else 0)) s) = some (m.denote xs))
    (h : (u.within xs.length && m.within xs.length && e.within xs.length 2 &&
      (Term.add (.mul (.sub u m) (.atom xs.length)) (.mul m (.atom (xs.length + 1)))).same
        (e.integral fun i => .atom (xs.length + i))) = true) :
    TotalEq s (some (e.denote xs [false, true])) := by
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨huw, hmw⟩, he⟩, h⟩ := h
  intro f
  show _ = integrate _ _
  rw [bool_pairing s _ _ hs hm f, FiniteLaw.integrate_denote f xs [false, true] e he]
  refine congrArg some (Eq.trans ?_ (RealTerm.equal (xs ++ [false, true].map f) _ _ h))
  have f0 := FiniteLaw.atomAt_beyond xs ([false, true].map f) 0
  have f1 := FiniteLaw.atomAt_beyond xs ([false, true].map f) 1
  simp only [RealTerm.Term.denote, FiniteLaw.denote_append xs _ _ huw, FiniteLaw.denote_append xs _ _ hmw]
  rw [Nat.add_zero] at f0
  rw [f0, f1]; rfl

/-- A law on a single point has all of its mass there. -/
theorem single [Subsingleton β] (x : β) (xs : List ℝ) {a : Option (D α)} {s : Option (D β)} (z u : Term) (e : FiniteLaw)
    (hz : massValue a = some (z.denote xs)) (hs : massValue s = some (u.denote xs)) (positive : 0 < z.denote xs)
    (h : (z.within xs.length && u.within xs.length && e.within xs.length 1 &&
      (Term.mul u (.atom xs.length)).same (.mul z (e.integral fun i => .atom (xs.length + i)))) = true) :
    TotalEq (normalizeAgainst a s) (some (e.denote xs [x])) := by
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨hzw, huw⟩, he⟩, h⟩ := h
  intro f
  show _ = integrate _ _
  rw [normalizeAgainst_known hz positive, subsingleton_pairing x s _ hs f, FiniteLaw.integrate_denote f xs [x] e he]
  refine congrArg some ((congrArg _ ?_).trans (scaled_shown xs _ z _ _ positive hzw h))
  have f0 := FiniteLaw.atomAt_beyond xs ([x].map f) 0
  simp only [RealTerm.Term.denote, FiniteLaw.denote_append xs _ _ huw]
  rw [Nat.add_zero] at f0
  rw [f0]; rfl

theorem single_raw [Subsingleton β] (x : β) (xs : List ℝ) {s : Option (D β)} (u : Term) (e : FiniteLaw)
    (hs : massValue s = some (u.denote xs))
    (h : (u.within xs.length && e.within xs.length 1 &&
      (Term.mul u (.atom xs.length)).same (e.integral fun i => .atom (xs.length + i))) = true) :
    TotalEq s (some (e.denote xs [x])) := by
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨huw, he⟩, h⟩ := h
  intro f
  show _ = integrate _ _
  rw [subsingleton_pairing x s _ hs f, FiniteLaw.integrate_denote f xs [x] e he]
  refine congrArg some (Eq.trans ?_ (RealTerm.equal (xs ++ [x].map f) _ _ h))
  have f0 := FiniteLaw.atomAt_beyond xs ([x].map f) 0
  simp only [RealTerm.Term.denote, FiniteLaw.denote_append xs _ _ huw]
  rw [Nat.add_zero] at f0
  rw [f0]; rfl

/-- A law of unit mass is normalized as it stands. -/
theorem unitLaw {a b : Option (D α)} (h : massValue a = some 1) (e : TotalEq a b) : Normalized a b := by
  obtain ⟨z, hz, hm, eq⟩ := normalized_self_of_unit h
  exact ⟨z, hz, hm, fun f => (eq f).trans (e f)⟩

/-- Where nothing succeeds, conditioning scales the empty law. -/
theorem noSuccess {a : Option (D α)} {s : Option (D β)} {z : ℝ} (hz : massValue a = some z) (positive : 0 < z)
    (h : TotalEq s zeroValue) : TotalEq (normalizeAgainst a s) zeroValue := by
  intro f
  rw [normalizeAgainst_known hz positive, h f]
  exact congrArg some (mul_zero z⁻¹)

#qsym_check_axioms failureShare
#qsym_check_axioms failureMass
#qsym_check_axioms mean
#qsym_check_axioms integral
#qsym_check_axioms mean_defined
#qsym_check_axioms boolean
#qsym_check_axioms boolean_raw
#qsym_check_axioms single
#qsym_check_axioms single_raw
#qsym_check_axioms unitLaw
#qsym_check_axioms noSuccess
end QSym.Distribution.Reported
