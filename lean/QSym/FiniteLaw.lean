import QSym.RealTerm
import QSym.Collected
import QSym.Statistics
import QSym.Nested
import QSym.RawObservation

/-! Finite laws as data: points by their number in a list, with real weights as
they are written. An integral against such a law is a real expression whose
atoms are the values of the test at the points, so one computation compares
two laws on every test, and checks a mass and a mean. -/
noncomputable section
namespace QSym.Distribution
open RealTerm (Term atomAt)

inductive FiniteLaw where
  | zero
  | point (i : ℕ)
  | scale (w : Term) (d : FiniteLaw)
  | add (d e : FiniteLaw)

namespace FiniteLaw
variable {α β : Type}

/-- The point at an index, and none beyond the list. -/
def pointAt : List α → ℕ → D α
  | [], _ => .zero
  | x :: _, 0 => .dirac x
  | _ :: ps, i+1 => pointAt ps i

/-- The law with given real atoms in its weights and given points. -/
def denote (xs : List ℝ) (ps : List α) : FiniteLaw → D α
  | zero => .zero
  | point i => pointAt ps i
  | scale w d => .scale (w.denote xs) (d.denote xs ps)
  | add d e => .add (d.denote xs ps) (e.denote xs ps)

/-- The integral of a test with the values `v` at the points. -/
def integral (v : ℕ → Term) : FiniteLaw → Term
  | zero => .zero
  | point i => v i
  | scale w d => .mul w (d.integral v)
  | add d e => .add (d.integral v) (e.integral v)

/-- The points and the atoms that a law reads are in the lists. -/
def within (n k : ℕ) : FiniteLaw → Bool
  | zero => true
  | point i => decide (i < k)
  | scale w d => w.within n && d.within n k
  | add d e => d.within n k && e.within n k

private theorem atomAt_append (xs ys : List ℝ) : ∀ i, i < xs.length → atomAt (xs ++ ys) i = atomAt xs i := by
  induction xs with
  | nil => intro i h; simp at h
  | cons x xs ih =>
    intro i h
    cases i with
    | zero => rfl
    | succ i => exact ih i (by simpa using h)

theorem atomAt_beyond (xs ys : List ℝ) : ∀ i, atomAt (xs ++ ys) (xs.length + i) = atomAt ys i := by
  induction xs with
  | nil => intro i; simp
  | cons x xs ih =>
    intro i
    rw [List.length_cons, show xs.length + 1 + i = (xs.length + i) + 1 by omega]
    exact ih i

theorem denote_append (xs ys : List ℝ) (t : Term) (h : t.within xs.length = true) :
    t.denote (xs ++ ys) = t.denote xs := by
  induction t with
  | atom i => exact atomAt_append xs ys i (by simpa [RealTerm.Term.within] using h)
  | neg a iha => simp only [RealTerm.Term.within] at h; simp only [RealTerm.Term.denote, iha h]
  | inv a iha => simp only [RealTerm.Term.within] at h; simp only [RealTerm.Term.denote, iha h]
  | pow a n iha => simp only [RealTerm.Term.within] at h; simp only [RealTerm.Term.denote, iha h]
  | fn f a iha => simp only [RealTerm.Term.within] at h; simp only [RealTerm.Term.denote, iha h]
  | add a b iha ihb | sub a b iha ihb | mul a b iha ihb | div a b iha ihb =>
    simp only [RealTerm.Term.within, Bool.and_eq_true] at h
    simp only [RealTerm.Term.denote, iha h.1, ihb h.2]
  | _ => rfl

private theorem integrate_point (f : α → ℝ) : ∀ (ps : List α) (i : ℕ), i < ps.length →
    integrate (pointAt ps i) (fun x => some (f x)) = some (atomAt (ps.map f) i)
  | [], _, h => by simp at h
  | x :: ps, 0, _ => rfl
  | x :: ps, i+1, h => integrate_point f ps i (by simpa using h)

/-- The integral of a test whose values are atoms behind those of the weights. -/
theorem integrate_denote (f : α → ℝ) (xs : List ℝ) (ps : List α) (d : FiniteLaw)
    (h : d.within xs.length ps.length = true) :
    integrate (d.denote xs ps) (fun x => some (f x)) =
      some ((d.integral fun i => .atom (xs.length + i)).denote (xs ++ ps.map f)) := by
  induction d with
  | zero => rfl
  | point i =>
    rw [denote, integrate_point f ps i (by simpa [within] using h)]
    exact congrArg some (atomAt_beyond xs _ i).symm
  | scale w d ih =>
    simp only [within, Bool.and_eq_true] at h
    rw [denote, integrate, ih h.2]
    show some (w.denote xs * _) = some (w.denote _ * _)
    rw [denote_append xs _ w h.1]
  | add d e ihd ihe =>
    simp only [within, Bool.and_eq_true] at h
    rw [denote, integrate, ihd h.1, ihe h.2]
    rfl

/-- The integral of a test with known values at the points. -/
theorem integrate_known (f : α → ℝ) (xs : List ℝ) (ps : List α) (v : ℕ → Term)
    (hv : ∀ i, i < ps.length → integrate (pointAt ps i) (fun x => some (f x)) = some ((v i).denote xs))
    (d : FiniteLaw) (h : d.within xs.length ps.length = true) :
    integrate (d.denote xs ps) (fun x => some (f x)) = some ((d.integral v).denote xs) := by
  induction d with
  | zero => rfl
  | point i => exact hv i (by simpa [within] using h)
  | scale w d ih =>
    simp only [within, Bool.and_eq_true] at h
    rw [denote, integrate, ih h.2]; rfl
  | add d e ihd ihe =>
    simp only [within, Bool.and_eq_true] at h
    rw [denote, integrate, ihd h.1, ihe h.2]; rfl

/-- The mass of a law, as an expression in the atoms of its weights. -/
def mass (d : FiniteLaw) : Term := d.integral fun _ => .one

private theorem atomAt_ones : ∀ (ps : List α) (i : ℕ), i < ps.length → atomAt (ps.map fun _ => (1 : ℝ)) i = 1
  | [], _, h => by simp at h
  | _ :: _, 0, _ => rfl
  | _ :: ps, i+1, h => atomAt_ones ps i (by simpa using h)

theorem mass_denote (xs : List ℝ) (ps : List α) (d : FiniteLaw)
    (h : d.within xs.length ps.length = true) : massValue (some (d.denote xs ps)) = some (d.mass.denote xs) :=
  integrate_known (fun _ => (1 : ℝ)) xs ps (fun _ => .one)
    (fun i hi => (integrate_point _ ps i hi).trans (congrArg some (atomAt_ones ps i hi))) d h

/-- The integrals of an arbitrary test are atoms with one expression. -/
def sameTests (n : ℕ) (s t : Term → Term) (d e : FiniteLaw) : Bool :=
  (s (d.integral fun i => .atom (n + i))).same (t (e.integral fun i => .atom (n + i)))

private theorem observed (key : α → β) (f : β → ℝ) {ps qs : List α} (points : ps.map key = qs.map key) :
    ps.map (fun x => f (key x)) = qs.map (fun x => f (key x)) := by
  simpa only [List.map_map] using congrArg (List.map f) points

/-- Two laws that agree on every test of what `key` shows of a point. -/
theorem viewEq (key : α → β) (xs : List ℝ) (ps qs : List α) (points : ps.map key = qs.map key) (d e : FiniteLaw)
    (h : (d.within xs.length ps.length && e.within xs.length ps.length && sameTests xs.length id id d e) = true) :
    ViewEq key (some (d.denote xs ps)) (some (e.denote xs qs)) := by
  have size : ps.length = qs.length := by simpa using congrArg List.length points
  simp only [Bool.and_eq_true] at h
  intro f
  show integrate _ _ = integrate _ _
  rw [integrate_denote _ xs ps d h.1.1, integrate_denote _ xs qs e (size ▸ h.1.2), observed key f points]
  exact congrArg some (RealTerm.equal _ _ _ h.2)

/-- A law normalized by its mass `z`, for every test of what `key` shows. -/
theorem viewNormalized (key : α → β) (xs : List ℝ) (ps qs : List α) (points : ps.map key = qs.map key)
    (d e : FiniteLaw) (z : Term) (positive : 0 < z.denote xs)
    (h : (z.within xs.length && d.within xs.length ps.length && e.within xs.length ps.length &&
      d.mass.same z && sameTests xs.length id (.mul z) d e) = true) :
    ViewNormalized key (some (d.denote xs ps)) (some (e.denote xs qs)) := by
  have size : ps.length = qs.length := by simpa using congrArg List.length points
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨hw, hd⟩, he⟩, hm⟩, ht⟩ := h
  refine ⟨z.denote xs, positive, ?_, fun f => ?_⟩
  · rw [mass_denote xs ps d hd, RealTerm.equal xs _ _ hm]
  · show Value.mul (some (z.denote xs)⁻¹) (integrate _ _) = integrate _ _
    rw [integrate_denote _ xs ps d hd, integrate_denote _ xs qs e (size ▸ he), observed key f points]
    refine congrArg some ?_
    have hs := RealTerm.equal (xs ++ qs.map fun x => f (key x)) _ _ ht
    simp only [id, RealTerm.Term.denote] at hs
    rw [hs, denote_append xs _ z hw, inv_mul_cancel_left₀ positive.ne']

/-- Two laws that agree on every test. The points of the second one may be
written in another way. -/
theorem totalEq (xs : List ℝ) (ps qs : List α) (points : ps = qs) (d e : FiniteLaw)
    (h : (d.within xs.length ps.length && e.within xs.length ps.length && sameTests xs.length id id d e) = true) :
    TotalEq (some (d.denote xs ps)) (some (e.denote xs qs)) :=
  viewEq id xs ps qs (congrArg _ points) d e h

/-- A law normalized by its mass `z`. -/
theorem normalized (xs : List ℝ) (ps qs : List α) (points : ps = qs) (d e : FiniteLaw) (z : Term)
    (positive : 0 < z.denote xs)
    (h : (z.within xs.length && d.within xs.length ps.length && e.within xs.length ps.length &&
      d.mass.same z && sameTests xs.length id (.mul z) d e) = true) :
    Normalized (some (d.denote xs ps)) (some (e.denote xs qs)) :=
  viewNormalized id xs ps qs (congrArg _ points) d e z positive h

/-- The values of a score at the points. -/
def valueAt : List Term → ℕ → Term
  | [], _ => .zero
  | v :: _, 0 => v
  | _ :: vs, i+1 => valueAt vs i

theorem score_at (score : α → ℝ) (xs : List ℝ) : ∀ (ps : List α) (vs : List Term),
    ps.map score = vs.map (Term.denote xs) → ∀ i, i < ps.length →
    integrate (pointAt ps i) (fun x => some (score x)) = some ((valueAt vs i).denote xs)
  | [], _, _, _, h => by simp at h
  | p :: ps, [], hs, _, _ => by simp at hs
  | p :: ps, v :: vs, hs, i, h => by
    simp only [List.map_cons, List.cons.injEq] at hs
    cases i with
    | zero => exact congrArg some hs.1
    | succ i => exact score_at score xs ps vs hs.2 i (by simpa using h)

/-- The integral of a score with known values at the points. -/
theorem rawIntegral (xs : List ℝ) (ps : List α) (score : α → ℝ) (vs : List Term)
    (values : ps.map score = vs.map (Term.denote xs)) (d : FiniteLaw) (m : Term)
    (h : (d.within xs.length ps.length && (d.integral (valueAt vs)).same m) = true) :
    RawIntegral (some (d.denote xs ps)) score (m.denote xs) := by
  simp only [Bool.and_eq_true] at h
  show integrate _ _ = _
  rw [integrate_known score xs ps _ (score_at score xs ps vs values) d h.1, RealTerm.equal xs _ _ h.2]

/-- The mean of a score with known values at the points. -/
theorem conditionalMean (xs : List ℝ) (ps : List α) (score : α → ℝ) (vs : List Term)
    (values : ps.map score = vs.map (Term.denote xs)) (d : FiniteLaw) (z m : Term)
    (positive : 0 < z.denote xs)
    (h : (d.within xs.length ps.length && d.mass.same z && (d.integral (valueAt vs)).same (.mul z m)) = true) :
    ConditionalMean (some (d.denote xs ps)) score (m.denote xs) := by
  simp only [Bool.and_eq_true] at h
  refine ⟨z.denote xs, positive, ?_, ?_⟩
  · rw [mass_denote xs ps d h.1.1, RealTerm.equal xs _ _ h.1.2]
  · show integrate _ _ = _
    rw [integrate_known score xs ps _ (score_at score xs ps vs values) d h.1.1, RealTerm.equal xs _ _ h.2]
    rfl

/-! A closed law evaluates its weights and its points, which are partial. -/

/-- The value at an index, and a missing one beyond the list. -/
def valueOf : List (Option β) → ℕ → Option β
  | [], _ => none
  | v :: _, 0 => v
  | _ :: vs, i+1 => valueOf vs i

/-- A weight is a number, or the value at the index of its atom. -/
def weightOf (ws : List (Option ℝ)) : Term → Option ℝ
  | .atom i => valueOf ws i
  | t => some (t.denote [])

def evaluate (ws : List (Option ℝ)) (ps : List (Option α)) : FiniteLaw → Option (D α)
  | zero => zeroValue
  | point i => diracValue (valueOf ps i)
  | scale w d => scaleValue (weightOf ws w) (d.evaluate ws ps)
  | add d e => addValue (d.evaluate ws ps) (e.evaluate ws ps)

/-- The weight that is known as an expression. -/
def weightIn (ts : List Term) : Term → Term
  | .atom i => valueAt ts i
  | t => t

/-- The number at an index. -/
def numberAt : List ℕ → ℕ → ℕ
  | [], _ => 0
  | n :: _, 0 => n
  | _ :: ns, i+1 => numberAt ns i

/-- The law with the known expressions as its weights, and with points of
equal value under one number. -/
def known (ts : List Term) (place : List ℕ) : FiniteLaw → FiniteLaw
  | zero => .zero
  | point i => .point (numberAt place i)
  | scale w d => .scale (weightIn ts w) (d.known ts place)
  | add d e => .add (d.known ts place) (e.known ts place)

/-- A weight is one of the list, or has no atoms. -/
def plain (n : ℕ) : Term → Bool
  | .atom i => decide (i < n)
  | t => t.within 0

/-- The weights and the points that a law reads are in the lists. -/
def listed (n : ℕ) (place : List ℕ) (k : ℕ) : FiniteLaw → Bool
  | zero => true
  | point i => decide (i < place.length) && decide (numberAt place i < k)
  | scale w d => plain n w && d.listed n place k
  | add d e => d.listed n place k && e.listed n place k

private theorem value_at (vs : List (Option α)) : ∀ (place : List ℕ) (i : ℕ), i < place.length →
    valueOf (place.map (valueOf vs)) i = valueOf vs (numberAt place i)
  | [], _, h => by simp at h
  | _ :: _, 0, _ => rfl
  | _ :: place, i+1, h => value_at vs place i (by simpa using h)

private theorem point_value : ∀ (ps : List α) (i : ℕ), i < ps.length →
    diracValue (valueOf (ps.map some) i) = some (pointAt ps i)
  | [], _, h => by simp at h
  | p :: ps, 0, _ => rfl
  | p :: ps, i+1, h => point_value ps i (by simpa using h)

private theorem weight_value (xs : List ℝ) : ∀ (ts : List Term) (i : ℕ), i < ts.length →
    valueOf (ts.map fun t => some (t.denote xs)) i = some ((valueAt ts i).denote xs)
  | [], _, h => by simp at h
  | t :: ts, 0, _ => rfl
  | t :: ts, i+1, h => weight_value xs ts i (by simpa using h)

theorem weightOf_known (xs : List ℝ) (ts : List Term) (w : Term) (h : plain ts.length w = true) :
    weightOf (ts.map fun t => some (t.denote xs)) w = some ((weightIn ts w).denote xs) := by
  cases w with
  | atom i => exact weight_value xs ts i (by simpa [plain] using h)
  | _ => exact congrArg some (denote_append [] xs _ h).symm

/-- A law with known weights and points is defined. The points are given by
their numbers in a list without repetition. -/
theorem evaluate_known (xs : List ℝ) {ws : List (Option ℝ)} (ts : List Term) {ps : List (Option α)}
    (place : List ℕ) (qs : List α) (weights : ws = ts.map fun t => some (t.denote xs))
    (points : ps = place.map (valueOf (qs.map some))) (d : FiniteLaw)
    (h : d.listed ts.length place qs.length = true) :
    d.evaluate ws ps = some ((d.known ts place).denote xs qs) := by
  subst weights points
  induction d with
  | zero => rfl
  | point i =>
    simp only [listed, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [evaluate, value_at _ place i h.1]; exact point_value qs _ h.2
  | scale w d ih =>
    simp only [listed, Bool.and_eq_true] at h
    rw [evaluate, ih h.2, weightOf_known xs ts w h.1]; rfl
  | add d e ihd ihe =>
    simp only [listed, Bool.and_eq_true] at h
    rw [evaluate, ihd h.1, ihe h.2]; rfl

/-- The law of the outcomes behind the markers. The points from `k` on are
failures. -/
def live (k : ℕ) : FiniteLaw → FiniteLaw
  | zero => .zero
  | point i => if i < k then .point i else .zero
  | scale w d => .scale w (d.live k)
  | add d e => .add (d.live k) (e.live k)

private theorem marked_point : ∀ (qs : List α) (i : ℕ), i < qs.length + 1 →
    bind (pointAt (qs.map Presentation.dirac ++ [Presentation.zero]) i) some =
      some (if i < qs.length then pointAt qs i else .zero)
  | [], 0, _ => rfl
  | [], i+1, h => by simp at h
  | q :: qs, 0, _ => by simp [pointAt, bind]
  | q :: qs, i+1, h => by
    have := marked_point qs i (by simpa using h)
    simpa [pointAt] using this

theorem live_denote (xs : List ℝ) (qs : List α) (n : ℕ) (d : FiniteLaw)
    (h : d.within n (qs.length + 1) = true) :
    bindValue (some (d.denote xs (qs.map Presentation.dirac ++ [Presentation.zero]))) (some some) =
      some ((d.live qs.length).denote xs qs) := by
  show bind _ some = _
  induction d with
  | zero => rfl
  | point i =>
    rw [denote, marked_point qs i (by simpa [within] using h), live]
    split <;> rfl
  | scale w d ih =>
    simp only [within, Bool.and_eq_true] at h
    rw [denote, bind, ih h.2]; rfl
  | add d e ihd ihe =>
    simp only [within, Bool.and_eq_true] at h
    rw [denote, bind, ihd h.1, ihe h.2]; rfl

/-- The points of a marked law with the outcomes `qs`: a marker around each
one, and an empty marker for the failures. -/
def markers (qs : List α) : List (D α) := qs.map .dirac ++ [.zero]

/-- The mean of a score over the outcomes that are no failures. -/
theorem conditionalMean_live (xs : List ℝ) (qs : List α) (score : α → ℝ) (vs : List Term)
    (values : qs.map score = vs.map (Term.denote xs)) (d : FiniteLaw) (z m : Term) (positive : 0 < z.denote xs)
    (h : (d.within xs.length (qs.length + 1) && ((d.live qs.length).within xs.length qs.length &&
      (d.live qs.length).mass.same z && ((d.live qs.length).integral (valueAt vs)).same (.mul z m))) = true) :
    ConditionalMean (bindValue (some (d.denote xs (markers qs))) (some some)) score (m.denote xs) := by
  rw [Bool.and_eq_true] at h
  rw [markers, live_denote xs qs _ d h.1]
  exact conditionalMean xs qs score vs values _ z m positive h.2

theorem rawIntegral_live (xs : List ℝ) (qs : List α) (score : α → ℝ) (vs : List Term)
    (values : qs.map score = vs.map (Term.denote xs)) (d : FiniteLaw) (m : Term)
    (h : (d.within xs.length (qs.length + 1) && ((d.live qs.length).within xs.length qs.length &&
      ((d.live qs.length).integral (valueAt vs)).same m)) = true) :
    RawIntegral (bindValue (some (d.denote xs (markers qs))) (some some)) score (m.denote xs) := by
  rw [Bool.and_eq_true] at h
  rw [markers, live_denote xs qs _ d h.1]
  exact rawIntegral xs qs score vs values _ m h.2

/-- The whole mass of a law succeeds where no point is a failure. -/
theorem failureMass (xs : List ℝ) (ps : List α) (d : FiniteLaw) (z : Term) (nonnegative : 0 ≤ z.denote xs)
    (h : (d.within xs.length ps.length && d.mass.same z) = true) :
    FailureMass (some (d.denote xs ps)) (some (d.denote xs ps)) 0 := by
  rw [Bool.and_eq_true] at h
  have mass := mass_denote xs ps d h.1
  rw [RealTerm.equal xs _ _ h.2] at mass
  exact ⟨_, _, mass, mass, nonnegative, le_rfl, (sub_self _).symm⟩

/-- The share of the failures is then zero, and one by convention where there
is no mass. -/
theorem failureShare (xs : List ℝ) (ps : List α) (d : FiniteLaw) (z : Term) (positive : 0 < z.denote xs)
    (h : (d.within xs.length ps.length && d.mass.same z) = true) :
    FailureShare (some (d.denote xs ps)) (some (d.denote xs ps)) 0 := by
  rw [Bool.and_eq_true] at h
  have mass := mass_denote xs ps d h.1
  rw [RealTerm.equal xs _ _ h.2] at mass
  exact ⟨_, _, mass, mass, positive.le, le_rfl, by rw [if_neg positive.ne', div_self positive.ne', sub_self]⟩

theorem failureShare_empty (xs : List ℝ) (ps : List α) (d : FiniteLaw)
    (h : (d.within xs.length ps.length && d.mass.same .zero) = true) :
    FailureShare (some (d.denote xs ps)) (some (d.denote xs ps)) 1 := by
  rw [Bool.and_eq_true] at h
  have mass := mass_denote xs ps d h.1
  rw [RealTerm.equal xs _ _ h.2] at mass
  exact ⟨_, _, mass, mass, le_rfl, le_rfl, (if_pos rfl).symm⟩

#qsym_check_axioms viewEq
#qsym_check_axioms viewNormalized
#qsym_check_axioms totalEq
#qsym_check_axioms normalized
#qsym_check_axioms rawIntegral
#qsym_check_axioms conditionalMean
#qsym_check_axioms evaluate_known
#qsym_check_axioms conditionalMean_live
#qsym_check_axioms rawIntegral_live
#qsym_check_axioms failureMass
#qsym_check_axioms failureShare
#qsym_check_axioms failureShare_empty
end FiniteLaw
end QSym.Distribution
