import QSym.ReportedStatistics
import QSym.LinearObservation
import QSym.FlatObservation

/-! Finite laws that a reduction of the integral of an arbitrary test shows,
and those behind a kernel that ignores its argument. The reduction ends in an
expression that is linear in the values of the test at the points. -/
noncomputable section
namespace QSym.Distribution.Reported
open RealTerm (Term)
variable {α β : Type}

private theorem unit_mass (xs : List ℝ) (qs : List α) (e : FiniteLaw) (he : e.within xs.length qs.length = true)
    (h : e.mass.same .one = true) :
    (e.integral fun i => .atom (xs.length + i)).denote (xs ++ qs.map fun _ => (1 : ℝ)) = 1 := by
  have a := FiniteLaw.integrate_denote (fun _ : α => (1 : ℝ)) xs qs e he
  have b := FiniteLaw.mass_denote xs qs e he
  rw [RealTerm.equal xs _ _ h] at b
  exact Option.some.inj (a.symm.trans b)

section Probe
variable (xs : List ℝ) (qs : List α) {rhs : Option ((α → Option ℝ) → Option ℝ)} (s : Term) (e : FiniteLaw)

/-- The value of the reduced probe at every total test is the integral over
the shown law. -/
theorem probe_points
    (values : ∀ f : α → ℝ, rhs.bind (· (fun x => some (f x))) = some (s.denote (xs ++ qs.map f)))
    (h : (e.within xs.length qs.length && s.same (e.integral fun i => .atom (xs.length + i))) = true) (f : α → ℝ) :
    rhs.bind (· (fun x => some (f x))) =
      (some (e.denote xs qs)).bind fun d => integrate d fun x => some (f x) := by
  rw [Bool.and_eq_true] at h
  rw [values f, RealTerm.equal _ _ _ h.2]
  exact (FiniteLaw.integrate_denote f xs qs e h.1).symm

theorem probe_total {a : Option (D α)} (red : observeWith a = rhs)
    (values : ∀ f : α → ℝ, rhs.bind (· (fun x => some (f x))) = some (s.denote (xs ++ qs.map f)))
    (h : (e.within xs.length qs.length && s.same (e.integral fun i => .atom (xs.length + i))) = true) :
    TotalEq a (some (e.denote xs qs)) :=
  raw_of_linear red (probe_points xs qs s e values h)

private theorem probe_scaled (z : Term) (positive : 0 < z.denote xs)
    (values : ∀ f : α → ℝ, rhs.bind (· (fun x => some (f x))) = some (s.denote (xs ++ qs.map f)))
    (h : (z.within xs.length && e.within xs.length qs.length && e.mass.same .one &&
      s.same (.mul z (e.integral fun i => .atom (xs.length + i)))) = true) :
    rhs.bind (· (fun _ => some 1)) = some (z.denote xs) ∧ ∀ f : α → ℝ,
      rhs.bind (· (fun x => some (f x))) =
        Value.mul (some (z.denote xs)) ((some (e.denote xs qs)).bind fun d => integrate d fun x => some (f x)) := by
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨hz, he⟩, unit⟩, h⟩ := h
  have eq (f : α → ℝ) := RealTerm.equal (xs ++ qs.map f) _ _ h
  simp only [RealTerm.Term.denote, FiniteLaw.denote_append xs _ z hz] at eq
  constructor
  · rw [values (fun _ => 1), eq, unit_mass xs qs e he unit, mul_one]
  · intro f
    show _ = Value.mul _ (integrate _ _)
    rw [values f, FiniteLaw.integrate_denote f xs qs e he, eq f]; rfl

theorem probe_normalized {a : Option (D α)} (red : observeWith a = rhs) (z : Term) (positive : 0 < z.denote xs)
    (values : ∀ f : α → ℝ, rhs.bind (· (fun x => some (f x))) = some (s.denote (xs ++ qs.map f)))
    (h : (z.within xs.length && e.within xs.length qs.length && e.mass.same .one &&
      s.same (.mul z (e.integral fun i => .atom (xs.length + i)))) = true) :
    Normalized a (some (e.denote xs qs)) := by
  obtain ⟨mass, points⟩ := probe_scaled xs qs s e z positive values h
  refine normalized_of_linear _ red positive mass fun f => ?_
  rw [points f]
  cases (some (e.denote xs qs)).bind (fun d => integrate d fun x => some (f x)) with
  | none => rfl
  | some v => exact congrArg some (inv_mul_cancel_left₀ positive.ne' v)
end Probe

/-- The mean over the outcomes behind the markers, from the two integrals of
the reduced probe that it is the quotient of. -/
theorem probe_mean {a : Option (D (D β))} {rhs : Option ((D β → Option ℝ) → Option ℝ)} {score : β → ℝ}
    (xs : List ℝ) (z s m v : Term) (red : observeWith a = rhs)
    (mass : rhs.bind (· (fun x => massValue (some x))) = some (s.denote xs))
    (moment : rhs.bind (· (fun x => (some x).bind fun d => integrate d fun y => some (score y))) = some (m.denote xs))
    (positive : 0 < z.denote xs) (h : (s.same z && m.same (.mul z v)) = true) :
    ConditionalMean (bindValue a (some some)) score (v.denote xs) := by
  rw [Bool.and_eq_true] at h
  exact mean_of_linear_bind _ red positive (mass.trans (congrArg some (RealTerm.equal xs _ _ h.1)))
    (moment.trans (congrArg some (RealTerm.equal xs _ _ h.2)))

theorem probe_integral {a : Option (D (D β))} {rhs : Option ((D β → Option ℝ) → Option ℝ)} {score : β → ℝ}
    (xs : List ℝ) (m v : Term) (red : observeWith a = rhs)
    (moment : rhs.bind (· (fun x => (some x).bind fun d => integrate d fun y => some (score y))) = some (m.denote xs))
    (h : m.same v = true) : RawIntegral (bindValue a (some some)) score (v.denote xs) :=
  rawIntegral_of_linear_bind red (moment.trans (congrArg some (RealTerm.equal xs _ _ h)))

/-! The probe of a law of laws, for the law of their outcomes. -/
section Flat
variable (xs : List ℝ) (qs : List α) {rhs : Option ((D α → Option ℝ) → Option ℝ)} (s : Term) (e : FiniteLaw)

theorem flat_total {a : Option (D (D α))} (red : observeWith a = rhs)
    (values : ∀ f : α → ℝ, rhs.bind (· (fun d => integrate d fun y => some (f y))) = some (s.denote (xs ++ qs.map f)))
    (h : (e.within xs.length qs.length && s.same (e.integral fun i => .atom (xs.length + i))) = true) :
    TotalEq (bindValue a (some some)) (some (e.denote xs qs)) := by
  rw [Bool.and_eq_true] at h
  refine raw_flat_bind red fun f => ?_
  rw [values f, RealTerm.equal _ _ _ h.2]
  exact (FiniteLaw.integrate_denote f xs qs e h.1).symm
end Flat

theorem flat_total_real (xs : List ℝ) (qs : List ℝ) {rhs : Option ((D ℝ → Option ℝ) → Option ℝ)} (s : Term) (e : FiniteLaw)
    {a : Option (D (D ℝ))} (red : observeWith a = rhs)
    (values : ∀ f : ℝ → ℝ, rhs.bind (· (fun d => integrate d fun y => some (f y))) = some (s.denote (xs ++ qs.map f)))
    (h : (e.within xs.length qs.length && s.same (e.integral fun i => .atom (xs.length + i))) = true) :
    TotalEq (GraphFibre.realBindValue a (some some)) (some (e.denote xs qs)) := by
  rw [Bool.and_eq_true] at h
  refine raw_flat_linear red fun f => ?_
  rw [values f, RealTerm.equal _ _ _ h.2]
  exact (FiniteLaw.integrate_denote f xs qs e h.1).symm

theorem flat_normalized (xs : List ℝ) (qs : List ℝ) {rhs : Option ((D ℝ → Option ℝ) → Option ℝ)} (s : Term) (e : FiniteLaw)
    {a : Option (D (D ℝ))} (red : observeWith a = rhs) (z : Term) (positive : 0 < z.denote xs)
    (values : ∀ f : ℝ → ℝ, rhs.bind (· (fun d => integrate d fun y => some (f y))) = some (s.denote (xs ++ qs.map f)))
    (h : (z.within xs.length && e.within xs.length qs.length && e.mass.same .one &&
      s.same (.mul z (e.integral fun i => .atom (xs.length + i)))) = true) :
    Normalized (GraphFibre.realBindValue a (some some)) (some (e.denote xs qs)) := by
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨hz, he⟩, unit⟩, h⟩ := h
  have eq (f : ℝ → ℝ) := RealTerm.equal (xs ++ qs.map f) _ _ h
  simp only [RealTerm.Term.denote, FiniteLaw.denote_append xs _ z hz] at eq
  refine normalize_flat_linear red _ positive ?_ fun f => ?_
  · have one := values fun _ => 1
    rw [eq, unit_mass xs qs e he unit, mul_one] at one
    exact one
  · show _ = Value.mul _ (integrate _ _)
    rw [values f, FiniteLaw.integrate_denote f xs qs e he, eq f]; rfl

/-! A kernel that ignores its argument scales its law by the mass before it. -/
section Constant
variable (xs : List ℝ) (qs : List β) {d : Option (D α)} {k : Option (D β)} (law e : FiniteLaw) (m : Term)

private theorem tests_defined (hk : k = some (law.denote xs qs)) (hw : law.within xs.length qs.length = true)
    (t : β → ℝ) : Value.Defined (k.bind fun e => integrate e fun y => some (t y)) := by
  subst hk
  exact ⟨_, FiniteLaw.integrate_denote t xs qs law hw⟩

theorem constant_total (hm : massValue d = some (m.denote xs)) (hk : k = some (law.denote xs qs))
    (h : (law.within xs.length qs.length && ((FiniteLaw.scale m law).within xs.length qs.length &&
      e.within xs.length qs.length && FiniteLaw.sameTests xs.length id id (.scale m law) e)) = true) :
    TotalEq (bindValue d (some fun _ => k)) (some (e.denote xs qs)) := by
  rw [Bool.and_eq_true] at h
  refine transfer_raw (const_bind_eq d k _ hm (tests_defined xs qs law hk h.1)) ?_
  subst hk
  exact FiniteLaw.totalEq xs qs qs rfl (.scale m law) e h.2

theorem constant_normalized (z : Term) (positive : 0 < z.denote xs)
    (hm : massValue d = some (m.denote xs)) (hk : k = some (law.denote xs qs))
    (h : (law.within xs.length qs.length && (z.within xs.length && (FiniteLaw.scale m law).within xs.length qs.length &&
      e.within xs.length qs.length && (FiniteLaw.scale m law).mass.same z &&
      FiniteLaw.sameTests xs.length id (.mul z) (.scale m law) e)) = true) :
    Normalized (bindValue d (some fun _ => k)) (some (e.denote xs qs)) := by
  rw [Bool.and_eq_true] at h
  refine transfer_normalized (const_bind_eq d k _ hm (tests_defined xs qs law hk h.1)) ?_
  subst hk
  exact FiniteLaw.normalized xs qs qs rfl (.scale m law) e z positive h.2

end Constant

theorem constant_real_total (xs qs : List ℝ) {d : Option (D α)} {k : Option (D ℝ)} (law e : FiniteLaw) (m : Term)
    (hm : massValue d = some (m.denote xs)) (hk : k = some (law.denote xs qs))
    (h : (law.within xs.length qs.length && ((FiniteLaw.scale m law).within xs.length qs.length &&
      e.within xs.length qs.length && FiniteLaw.sameTests xs.length id id (.scale m law) e)) = true) :
    TotalEq (GraphFibre.realBindValue d (some fun _ => k)) (some (e.denote xs qs)) :=
  transfer_raw (GraphFibre.realBind_total _ _) (constant_total xs qs law e m hm hk h)

theorem constant_real_normalized (xs qs : List ℝ) {d : Option (D α)} {k : Option (D ℝ)} (law e : FiniteLaw) (m z : Term)
    (positive : 0 < z.denote xs) (hm : massValue d = some (m.denote xs)) (hk : k = some (law.denote xs qs))
    (h : (law.within xs.length qs.length && (z.within xs.length && (FiniteLaw.scale m law).within xs.length qs.length &&
      e.within xs.length qs.length && (FiniteLaw.scale m law).mass.same z &&
      FiniteLaw.sameTests xs.length id (.mul z) (.scale m law) e)) = true) :
    Normalized (GraphFibre.realBindValue d (some fun _ => k)) (some (e.denote xs qs)) :=
  transfer_normalized (GraphFibre.realBind_total _ _) (constant_normalized xs qs law e m z positive hm hk h)

section Success
variable (xs : List ℝ) (qs : List β) {d : Option (D α)} {k : Option (D (D β))} (law : FiniteLaw) (m : Term)
  (hm : massValue d = some (m.denote xs)) (hk : k = some (law.denote xs (FiniteLaw.markers qs)))
include hm hk

private theorem successes (hw : law.within xs.length (qs.length + 1) = true)
    (hl : (law.live qs.length).within xs.length qs.length = true) :
    TotalEq (bindValue (bindValue d (some fun _ => k)) (some some))
      (some ((FiniteLaw.scale m law).denote xs (FiniteLaw.markers qs)) |> (bindValue · (some some))) := by
  refine transfer_raw (const_success_eq d k _ hm fun t => ?_) ?_
  · subst hk
    rw [FiniteLaw.markers, FiniteLaw.live_denote xs qs _ law hw]
    exact ⟨_, FiniteLaw.integrate_denote t xs qs _ hl⟩
  · subst hk; intro f; rfl

/-- The mean of the outcomes behind the markers. -/
theorem constant_mean (score : β → ℝ) (vs : List Term) (values : qs.map score = vs.map (Term.denote xs))
    (z v : Term) (positive : 0 < z.denote xs)
    (h : (law.within xs.length (qs.length + 1) && (law.live qs.length).within xs.length qs.length &&
      ((FiniteLaw.scale m law).within xs.length (qs.length + 1) && (((FiniteLaw.scale m law).live qs.length).within xs.length qs.length &&
      ((FiniteLaw.scale m law).live qs.length).mass.same z &&
      (((FiniteLaw.scale m law).live qs.length).integral (FiniteLaw.valueAt vs)).same (.mul z v)))) = true) :
    ConditionalMean (bindValue (bindValue d (some fun _ => k)) (some some)) score (v.denote xs) := by
  rw [Bool.and_eq_true, Bool.and_eq_true] at h
  exact transfer_mean (successes xs qs law m hm hk h.1.1 h.1.2)
    (FiniteLaw.conditionalMean_live xs qs score vs values (.scale m law) z v positive h.2)

theorem constant_integral (score : β → ℝ) (vs : List Term) (values : qs.map score = vs.map (Term.denote xs)) (v : Term)
    (h : (law.within xs.length (qs.length + 1) && (law.live qs.length).within xs.length qs.length &&
      ((FiniteLaw.scale m law).within xs.length (qs.length + 1) && (((FiniteLaw.scale m law).live qs.length).within xs.length qs.length &&
      (((FiniteLaw.scale m law).live qs.length).integral (FiniteLaw.valueAt vs)).same v))) = true) :
    RawIntegral (bindValue (bindValue d (some fun _ => k)) (some some)) score (v.denote xs) := by
  rw [Bool.and_eq_true, Bool.and_eq_true] at h
  exact transfer_integral (successes xs qs law m hm hk h.1.1 h.1.2)
    (FiniteLaw.rawIntegral_live xs qs score vs values (.scale m law) v h.2)
end Success

#qsym_check_axioms probe_total
#qsym_check_axioms probe_normalized
#qsym_check_axioms probe_mean
#qsym_check_axioms probe_integral
#qsym_check_axioms flat_total
#qsym_check_axioms flat_total_real
#qsym_check_axioms flat_normalized
#qsym_check_axioms constant_total
#qsym_check_axioms constant_normalized
#qsym_check_axioms constant_real_total
#qsym_check_axioms constant_real_normalized
#qsym_check_axioms constant_mean
#qsym_check_axioms constant_integral
end QSym.Distribution.Reported
