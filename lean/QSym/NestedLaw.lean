import QSym.FiniteLaw

/-! Finite laws whose outcomes are laws or functions again. An outcome is
known up to a key, which keeps what tests of its outcomes can observe. -/
noncomputable section
namespace QSym.Distribution.FiniteLaw
open RealTerm (Term)
variable {α β γ : Type}

/-- A node has a value, which `key` does not tell from the point with number `i`. -/
abbrev Seen (key : α → β) (qs : List α) (p : Option α) (i : ℕ) : Prop :=
  p.map key = valueOf (qs.map fun q => some (key q)) i

private theorem seen_point {key : α → β} : ∀ {qs : List α} {i : ℕ} {p : Option α}, Seen key qs p i → i < qs.length →
    ∃ v, diracValue p = some v ∧ lawView key v = lawView key (pointAt qs i)
  | [], _, _, _, h => by simp at h
  | q :: _, 0, some p, e, _ => ⟨.dirac p, rfl, funext fun f => congrArg (fun k => some (f k)) (Option.some.inj e)⟩
  | _ :: _, 0, none, e, _ => by simp [Seen, valueOf] at e
  | _ :: qs, i+1, p, e, h => seen_point (qs := qs) (i := i) (p := p) e (by simpa using h)

private theorem seen_at {key : α → β} {qs : List α} : ∀ {ps : List (Option α)} {place : List ℕ},
    List.Forall₂ (Seen key qs) ps place → ∀ i, i < place.length → Seen key qs (valueOf ps i) (numberAt place i)
  | _, _, .nil, _, h => by simp at h
  | _, _, .cons h _, 0, _ => h
  | _, _, .cons _ hs, i+1, h => seen_at hs i (by simpa using h)

private theorem look_known (key : α → β) (xs : List ℝ) {ws : List (Option ℝ)} (ts : List Term) {ps : List (Option α)}
    {place : List ℕ} (qs : List α) (weights : ws = ts.map fun t => some (t.denote xs))
    (points : List.Forall₂ (Seen key qs) ps place) (d : FiniteLaw) (h : d.listed ts.length place qs.length = true) :
    ∃ v, d.evaluate ws ps = some v ∧ lawView key v = lawView key ((d.known ts place).denote xs qs) := by
  subst weights
  induction d with
  | zero => exact ⟨.zero, rfl, rfl⟩
  | point i =>
    simp only [listed, Bool.and_eq_true, decide_eq_true_eq] at h
    exact seen_point (seen_at points i h.1) h.2
  | scale w d ih =>
    simp only [listed, Bool.and_eq_true] at h
    obtain ⟨v, e, k⟩ := ih h.2
    refine ⟨.scale ((weightIn ts w).denote xs) v, ?_, ?_⟩
    · rw [evaluate, weightOf_known xs ts w h.1, e]; rfl
    · funext f; exact congrArg (Value.mul (some _)) (congrFun k f)
  | add d e ihd ihe =>
    simp only [listed, Bool.and_eq_true] at h
    obtain ⟨v, ev, kv⟩ := ihd h.1
    obtain ⟨w, ew, kw⟩ := ihe h.2
    refine ⟨.add v w, ?_, ?_⟩
    · rw [evaluate, ev, ew]; rfl
    · funext f; exact congrArg₂ Value.add (congrFun kv f) (congrFun kw f)

section
variable (key : α → β) (xs : List ℝ) {ws : List (Option ℝ)} (ts : List Term) {ps : List (Option α)}
  (place : List ℕ) (qs : List α) (weights : ws = ts.map fun t => some (t.denote xs))
  (points : List.Forall₂ (Seen key qs) ps place) (d e : FiniteLaw)
include weights points

/-- A law that returns such outcomes, as the key of the next layer sees it. -/
theorem look (h : (d.listed ts.length place qs.length && ((d.known ts place).within xs.length qs.length &&
      e.within xs.length qs.length && sameTests xs.length id id (d.known ts place) e)) = true) :
    (d.evaluate ws ps).map (lawView key) = some (lawView key (e.denote xs qs)) := by
  rw [Bool.and_eq_true] at h
  obtain ⟨v, hv, k⟩ := look_known key xs ts qs weights points d h.1
  rw [hv]
  exact congrArg some (k.trans (funext (viewEq key xs qs qs rfl _ e h.2)))

theorem look_total (h : (d.listed ts.length place qs.length && ((d.known ts place).within xs.length qs.length &&
      e.within xs.length qs.length && sameTests xs.length id id (d.known ts place) e)) = true) :
    ViewEq key (d.evaluate ws ps) (some (e.denote xs qs)) := by
  have s := look key xs ts place qs weights points d e h
  obtain ⟨v, hv, k⟩ := Option.map_eq_some'.mp s
  rw [hv]
  exact fun f => congrFun k f

theorem look_normalized (z : Term) (positive : 0 < z.denote xs)
    (h : (d.listed ts.length place qs.length && (z.within xs.length && (d.known ts place).within xs.length qs.length &&
      e.within xs.length qs.length && (d.known ts place).mass.same z &&
      sameTests xs.length id (.mul z) (d.known ts place) e)) = true) :
    ViewNormalized key (d.evaluate ws ps) (some (e.denote xs qs)) := by
  rw [Bool.and_eq_true] at h
  obtain ⟨v, hv, k⟩ := look_known key xs ts qs weights points d h.1
  obtain ⟨z', hz, hm, view⟩ := viewNormalized key xs qs qs rfl _ e z positive h.2
  have same : ViewEq key (some v) (some ((d.known ts place).denote xs qs)) := fun f => congrFun k f
  rw [hv]
  exact ⟨z', hz, same.mass.trans hm, fun f => (congrArg (Value.mul (some z'⁻¹)) (same f)).trans (view f)⟩

/-- Without mass the law vanishes on every test, also on those that are no
functions of the key. -/
theorem look_empty (h : (place.all (fun i => decide (i < qs.length)) &&
      (d.listed ts.length (List.range place.length) place.length &&
        ((d.known ts (List.range place.length)).within xs.length place.length && zero.within xs.length place.length &&
          sameTests xs.length id id (d.known ts (List.range place.length)) .zero))) = true) :
    TotalEq (d.evaluate ws ps) zeroValue := by
  rw [Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨vs, hvs, size⟩ : ∃ vs : List α, ps = vs.map some ∧ vs.length = place.length := by
    obtain ⟨inside, -⟩ := h
    clear * - points inside
    induction points with
    | nil => exact ⟨[], rfl, rfl⟩
    | @cons p i ps place e _ ih =>
      rw [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at inside
      obtain ⟨vs, hvs, size⟩ := ih inside.2
      obtain ⟨v, hv⟩ : ∃ v, p = some v := by
        cases p with
        | some v => exact ⟨v, rfl⟩
        | none => obtain ⟨_, h, _⟩ := seen_point e inside.1; cases h
      exact ⟨v :: vs, by rw [hv, hvs]; rfl, congrArg (· + 1) size⟩
  have own : ps = (List.range place.length).map (valueOf (vs.map some)) := by
    rw [hvs, ← size]
    clear * -
    induction vs with
    | nil => rfl
    | cons v vs ih =>
      rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_cons, List.map_map]
      exact congrArg _ ih
  rw [evaluate_known xs ts (List.range place.length) vs weights own d (size ▸ h.2.1)]
  exact totalEq xs vs vs rfl _ .zero (size ▸ h.2.2)

end

theorem wholeMass_view (xs : List ℝ) (qs : List α) (e : FiniteLaw) (z : Term) (nonnegative : 0 ≤ z.denote xs)
    {key : α → β} {a : Option (D α)} (view : ViewEq key a (some (e.denote xs qs)))
    (h : (e.within xs.length qs.length && e.mass.same z) = true) : FailureMass a a 0 := by
  rw [Bool.and_eq_true] at h
  have m := view.mass.trans (mass_denote xs qs e h.1)
  rw [RealTerm.equal xs _ _ h.2] at m
  exact ⟨_, _, m, m, nonnegative, le_rfl, (sub_self _).symm⟩

/-- A success marker around such an outcome. -/
theorem Seen.point {key : α → β} {p : Option α} {q : α} (h : p.map key = some (key q)) :
    (diracValue p).map (lawView key) = some (lawView key (.dirac q)) := by
  cases p with
  | none => cases h
  | some p => exact congrArg some (funext fun f => congrArg (fun k => some (f k)) (Option.some.inj h))

/-- A function that returns the same law everywhere. -/
theorem Seen.kernel {key : β → γ} {k : α → Option (D β)} {q : D β} (h : ∀ x, (k x).map (lawView key) = some (lawView key q)) :
    (some k).map (kernelView key) = some (kernelView key fun _ => some q) :=
  congrArg some (funext h)

end QSym.Distribution.FiniteLaw
