import QSym.OpenValue
import QSym.SplineProjection
import QSym.MarkedSpline
import QSym.BlockWalk

/-! The conditions of the reports on sums of uniform draws, as computations on
rational numbers, and other forms of the laws and means that they show. -/
noncomputable section
namespace QSym.Distribution.Uniform.Spline
open MeasureTheory
open RealTerm (Term)

abbrev Range := Term × Term
def boxOf (w : Range) : Box := (w.1.denote [], w.2.denote [])
def boxes (ts : List Range) : List Box := ts.map boxOf

def ascends (w : Range) : Bool := w.1.test (fun p q => decide (p < q)) w.2
theorem ascending {w : Range} (h : ascends w = true) : (boxOf w).1 < (boxOf w).2 := RealTerm.less [] _ _ h

theorem ranges (ts : List Range) (h : ts.all ascends = true) : valid (boxes ts) := by
  intro w hw
  obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hw
  exact ascending (List.all_eq_true.1 h v hv)

/-- The mean of a sum of draws. -/
def middle : List Range → Term
  | [] => .zero
  | w :: ws => .add (.div (.add w.1 w.2) (.nat 2)) (middle ws)

theorem middle_eq : ∀ ts : List Range, (middle ts).denote [] = mean (boxes ts)
  | [] => rfl
  | w :: ws => by
    show (w.1.denote [] + w.2.denote []) / ((2 : ℕ) : ℝ) + (middle ws).denote [] = _
    rw [middle_eq ws]; norm_num [boxes, mean, boxOf]

/-- The density of a sum of draws has mass one. -/
theorem unit (ws : List Range) (p q : Range) (h : (p :: q :: ws).all ascends = true) :
    massValue (Convolution.law (density (boxes ws) (boxOf p) (boxOf q))) = some 1 := by
  simp only [List.all_cons, Bool.and_eq_true] at h
  exact conserved (ascending h.1) (ascending h.2.1) (ranges ws h.2.2)

namespace Tree

/-- The law of a program, of which the last two ranges are apart. -/
theorem law (ws : List Range) (p q : Range) (h : (p :: q :: ws).all ascends = true) {d : Option (D ℝ)}
    (hd : Model d (boxes (ws ++ [p, q])) (fun x => x) 0) :
    BoundedEq d (Convolution.law (density (boxes ws) (boxOf p) (boxOf q))) := by
  simp only [List.all_cons, Bool.and_eq_true] at h
  rw [boxes, List.map_append] at hd
  exact tree_report (ascending h.1) (ascending h.2.1) (ranges ws h.2.2) hd

theorem average (ws : List Range) (p q : Range) (v : Term) (h : (p :: q :: ws).all ascends = true) (hv : (middle (ws ++ [p, q])).same v = true)
    {d : Option (D ℝ)} (hd : Model d (boxes (ws ++ [p, q])) (fun x => x) 0) : ConditionalMean d (fun x => x) (v.denote []) := by
  simp only [List.all_cons, Bool.and_eq_true] at h
  have hv := (middle_eq _).symm.trans (RealTerm.equal [] _ _ hv)
  rw [boxes, List.map_append] at hd hv
  exact tree_mean (ascending h.1) (ascending h.2.1) (ranges ws h.2.2) hv hd

/-- The law of a program with one range. -/
theorem single (w : Range) {d : Option (D ℝ)} (hd : Model d (boxes [w]) (fun x => x) 0) :
    BoundedEq d (Convolution.law (Uniform.pdf (w.1.denote []) (w.2.denote []))) := by
  intro f hf hc
  refine (hd f (Or.inl ⟨hf, hc⟩)).trans ?_
  show ((GraphFibre.realBindValue (Convolution.law (Uniform.pdf (w.1.denote []) (w.2.denote [])))
    (some fun x => some (.dirac (0 + x)))).bind fun d => integrate d fun y => some (f y)) = _
  rw [Convolution.applyLaw]
  simp only [zero_add]
  rfl

theorem single_unit (w : Range) (h : ascends w = true) :
    massValue (Convolution.law (Uniform.pdf (w.1.denote []) (w.2.denote []))) = some 1 := Uniform.mass_one (ascending h)

#qsym_check_axioms single
#qsym_check_axioms law
#qsym_check_axioms average
end Tree
#qsym_check_axioms unit

/-! Counted loops: when their laws have mass one, and other forms of the laws. -/
variable {n : ℕ}

def away (m : Term) : Bool := m.test (fun p q => decide (p ≠ q)) .zero
theorem not_zero {m : Term} (h : away m = true) : m.denote [] ≠ 0 := RealTerm.differ [] m .zero h

namespace Counted
theorem reset_unit (r : Range) (h : ascends r = true) (n : ℕ) (s : ℝ) : massValue (resetLaw n s (boxOf r)) = some 1 := reset_mass (ascending h) n s
theorem unit (m : Term) (r : Range) (hm : away m = true) (h : ascends r = true) (n : ℕ) (s : ℝ) :
    massValue (walkLaw n s (m.denote []) (boxOf r)) = some 1 := walk_mass (not_zero hm) (ascending h) s n

/-- The forms of the law that are shown. -/
theorem many (r : Range) (m : ℝ) (hn : 2 ≤ n) (s : ℝ) : Convolution.law (repeated n s m (boxOf r)) = walkLaw n s m (boxOf r) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn; rfl
theorem chosen (r : Range) (h : ascends r = true) (hn : 2 ≤ n) (s : ℝ) :
    Convolution.law (chooseDensity n s (boxOf r)) = walkLaw n s 1 (boxOf r) := by
  rw [chooseDensity_eq (ascending h) hn]; exact many r 1 hn s
theorem choice (r : Range) (h : ascends r = true) (n : ℕ) (s : ℝ) : chooseLaw n s (boxOf r) = walkLaw n s 1 (boxOf r) := chooseLaw_eq (ascending h) n s
end Counted

/-- Another way to write the law that is shown. -/
theorem _root_.QSym.Distribution.BoundedEq.show {d e e' : Option (D ℝ)} (h : BoundedEq d e) (he : e' = e) : BoundedEq d e' := he ▸ h

theorem Terminal.unit (r : Range) (ws : List Range) (h : ascends r = true) (hy : ws.all ascends = true) (n : ℕ) (s m c e : ℝ) :
    massValue (terminalLaw n s m (boxOf r) c e (boxes ws)) = some 1 := terminal_mass (ascending h) (ranges ws hy) s

/-! The means as numbers, for a given number of rounds. -/

theorem resetMean (n : ℕ) (s : ℝ) (a b v : Term) (hn : n ≠ 0) (h : (Term.div (.add a b) (.nat 2)).same v = true) :
    (if n = 0 then s else (a.denote [] + b.denote []) / 2) = v.denote [] := by
  rw [if_neg hn]; exact RealTerm.equal [] _ _ h

/-- The sum of the powers of `m` below `n`. -/
def powers (n : ℕ) (m : Term) : Term := if m.same .one then .nat n else .div (.sub (.pow m n) .one) (.sub m .one)
theorem powers_eq (n : ℕ) (m : Term) (h : (m.number.isSome) = true) : (powers n m).denote [] = drift n (m.denote []) := by
  unfold powers drift
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (RealTerm.equal [] _ _ h1) h2
  · exfalso
    obtain ⟨q, hq⟩ := Option.isSome_iff_exists.1 h
    obtain ⟨t, ht, hn⟩ := Option.bind_eq_some_iff.1 hq
    have e : (q : ℝ) = 1 := (RealTerm.number_eq [] hq).symm.trans h2
    have e : q = 1 := by exact_mod_cast e
    subst e
    apply h1
    have : t = [([], 1)] := by
      unfold RealTerm.number at hn
      split at hn <;> simp_all
    unfold Term.same
    rw [ht, this]; rfl
  · rfl

theorem countedMean (n : ℕ) (s m a b v : Term) (h : m.number.isSome = true)
    (e : (Term.add (.mul (.pow m n) s) (.mul (powers n m) (.div (.add a b) (.nat 2)))).same v = true) :
    m.denote [] ^ n * s.denote [] + drift n (m.denote []) * ((a.denote [] + b.denote []) / 2) = v.denote [] := by
  rw [← RealTerm.equal [] _ _ e, ← powers_eq n m h]; rfl

theorem terminalMean_eq (n : ℕ) (s m : Term) (r : Range) (c d : Term) (ws : List Range) (v : Term) (h : m.number.isSome = true)
    (e : (Term.add (.add (.mul c (.add (.mul (.pow m n) s) (.mul (powers n m) (.div (.add r.1 r.2) (.nat 2))))) d) (middle ws)).same v = true) :
    terminalMean n (s.denote []) (m.denote []) (boxOf r) (c.denote []) (d.denote []) (boxes ws) = v.denote [] := by
  rw [← RealTerm.equal [] _ _ e]
  unfold terminalMean
  rw [← powers_eq n m h, ← middle_eq]; rfl

#qsym_check_axioms Counted.unit
#qsym_check_axioms Counted.chosen
#qsym_check_axioms countedMean
#qsym_check_axioms terminalMean_eq
end QSym.Distribution.Uniform.Spline

namespace QSym.Distribution.Marks

/-- A program whose results are marked as successes, after the marks are taken off. -/
theorem unmarked {m : Option (D (D ℝ))} {d e : Option (D ℝ)} (h : Marks m d) (hb : BoundedEq d e) :
    BoundedEq (GraphFibre.realBindValue m (some some)) e := fun f hf hc => (h.projectReal f).trans (hb f hf hc)

theorem unmarked_mean {m : Option (D (D ℝ))} {d : Option (D ℝ)} (h : Marks m d) {g : ℝ → ℝ} {v : ℝ} (hc : ConditionalMean d g v) :
    ConditionalMean (GraphFibre.realBindValue m (some some)) g v := by
  obtain ⟨z, hz, mass, moment⟩ := hc
  exact ⟨z, hz, (h.projectReal fun _ => 1).trans mass, (h.projectReal g).trans moment⟩

/-- The mass of the shown law, whose failures have the share zero. -/
theorem unit {d : Option (D ℝ)} (h : massValue d = some 1) : massValue (withFailure d 0) = some 1 := mass.trans h

#qsym_check_axioms unmarked
#qsym_check_axioms unmarked_mean
end QSym.Distribution.Marks

namespace QSym.Distribution
/-- Another way to write a mean. -/
theorem ConditionalMean.show {α : Type} {d : Option (D α)} {f : α → ℝ} {v w : ℝ} (h : ConditionalMean d f v) (e : v = w) :
    ConditionalMean d f w := e ▸ h
end QSym.Distribution
