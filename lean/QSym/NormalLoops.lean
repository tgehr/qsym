import QSym.DrawData
import QSym.GaussianWalk
import QSym.NormalData
import QSym.ProjectedWalk

/-! Counted loops with normal draws. The body of a loop is two programs: that of
the last rank, and that of a round, which calls the loop at its results. If both
of them move the state by a normal draw, then the loop does so, too. -/
noncomputable section
namespace QSym.Distribution.Normal
open MeasureTheory Gaussian GraphFibre
open Uniform.Spline (rational rational_value affine_test Tree.Advance Tree.observe)
open RealTerm (Term)

namespace Program
variable {ι : Type}

/-- The program with a call of `g` at each of its results. -/
def calls (g : ℝ → Option (D ℝ)) : Program → List ℝ → Option (D ℝ)
  | point t, xs => g (t.denote xs)
  | bind d k, xs => realBindValue (d.run xs) (some fun y => k.calls g (y :: xs))
  | add d e, xs => addValue (d.calls g xs) (e.calls g xs)
  | scale w d, xs => scaleValue (some (w.at xs)) (d.calls g xs)
  | void, _ => some .zero
  | row _, _ | draw _, _ | fail, _ => none

/-- Every result is a point that the program returns. -/
def returns : Program → Bool
  | point _ | void => true
  | bind _ k => k.returns
  | add d e => d.returns && e.returns
  | scale _ d => d.returns
  | row _ | draw _ | fail => false

theorem advance (σ : ℝ → ι) : ∀ (p : Program) (xs : List ℝ), p.returns = true → Tree.Advance (fun g => p.calls (fun y => g (σ y)) xs) σ (p.run xs)
  | point _, _, _ => .call rfl
  | void, _, _ => ⟨fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩
  | bind _ k, xs, h => .bind fun y => advance σ k (y :: xs) h
  | add d e, xs, h => by
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h
    have hd := advance σ d xs h1
    have he := advance σ e xs h2
    refine ⟨fun g k hg => congrArg₂ addValue (hd.reads g k hg) (he.reads g k hg), fun g f t ht => ?_⟩
    have h1 := hd.test g f t ht
    have h2 := he.test g f t ht
    unfold Tree.observe at h1 h2 ⊢
    simp only [calls, run, integrate_addValue, h1, h2]
  | scale w d, xs, h => by
    have hd := advance σ d xs h
    refine ⟨fun g k hg => congrArg (scaleValue _) (hd.reads g k hg), fun g f t ht => ?_⟩
    have h1 := hd.test g f t ht
    unfold Tree.observe at h1 ⊢
    simp only [calls, run, integrate_scaleValue, h1]
  | row _, _, h | draw _, _, h | fail, _, h => by cases h

/-- It has one leaf, which moves a number `x` to `a·x + b` with the variance `w`.
The weight of the leaf is `√(q·πⁿ)` times a constant. -/
def moves (p : Program) (a b w : Term) (q : ℚ) (n : ℕ) : Bool := match rational a, rational b, rational w with
  | some _, some _, some r => decide (0 ≤ r) && p.fits 1 false false [⟨q, n, .zero, some [.add (.mul a (.atom 0)) b], [[w]]⟩]
  | _, _, _ => false
end Program

/-- A program that moves a number `x` to `a·x + b`, and by a normal draw with the variance `w`. -/
structure Moves (p : Program) (a b w : Term) : Prop where
  law : ∀ x : ℝ, Mixed number none (p.run [x]) [⟨1, some ([a.denote [] * x + b.denote []], [[w.denote []]])⟩]
  least : 0 ≤ w.denote []

theorem Moves.of {p : Program} {a b w : Term} (q : ℚ) (n : ℕ) {c : ℝ} (h : p.moves a b w q n = true) (hc : p.constants [1] = [c])
    (hw : c * Real.sqrt (q * Real.pi ^ n) * Real.exp 0 = 1) : Moves p a b w := by
  unfold Program.moves at h
  split at h
  · rename_i u v r ha hb hr
    obtain ⟨least, fit⟩ := Bool.and_eq_true_iff.1 h
    refine ⟨fun x => p.mixed [x] _ rfl fit ?_, ?_⟩
    · rw [hc]
      refine ⟨hw, congrArg some (Prod.ext ?_ ?_), trivial⟩
      · show [a.denote [x] * x + b.denote [x]] = _
        rw [rational_value ha, rational_value hb, rational_value ha, rational_value hb]
      · show [[w.denote [x]]] = _
        rw [rational_value hr, rational_value hr]
    · rw [rational_value hr]; exact Rat.cast_nonneg.2 (of_decide_eq_true least)
  · cases h

/-- All tests of a normal law have a mean. -/
private theorem predicted {m v : ℝ} (hv : 0 ≤ v) {f : ℝ → ℝ} (hf : Measurable f) (hb : ∃ C, ∀ x, ‖f x‖ ≤ C) : Value.Defined (Affine.predict m v (some ∘ f)) := by
  rcases hv.eq_or_lt with rfl | hv
  · exact ⟨f m, if_pos rfl⟩
  · exact ⟨_, (if_neg hv.ne').trans (Convolution.partial_of_integrable
      (((integrable m hv).bdd_mul hf.aestronglyMeasurable hb).congr (.of_forall fun x => mul_comm _ _)))⟩

theorem Mixed.represents {d : Option (D ℝ)} {m v : ℝ} (hv : 0 ≤ v) (h : Mixed number none d [⟨1, some ([m], [[v]])⟩]) : Walk.Represents d id m v := by
  have mass : massValue d = some 1 := h.mass.trans (congrArg some (by simp [value]))
  have mean : RawIntegral d (fun x => x) m := h.raw (by simp [value, rowOf])
  refine ⟨?_, fun a b => affine_test mean mass a b⟩
  rcases hv.eq_or_lt with rfl | hv
  · exact fun f hf hb => (h.number_same id (Drawn.mixed_atom Drawn.atom) (fun _ _ => rfl) f hf hb).trans (Affine.point rfl f hf hb)
  · have shown := (Walk.normal (m := m) (p := fun x => some (pdf m v x)) hv fun _ => rfl).1
    rw [Convolution.weight_law fun _ => rfl] at shown
    exact fun f hf hb => (h.number_same id (Drawn.mixed_bell (Drawn.bell hv)) (fun _ _ => rfl) f hf hb).trans (shown f hf hb)

/-- A program that runs a loop with a real number as its state from `s`, with `n`
rounds to go. The body of the loop is `stop` at the last rank, and before it
`step`, with a call at each of its results. -/
def Counts (p : Option (D ℝ)) (n : ℕ) (s : ℝ) (stop step : Program) : Prop :=
  ∃ (ι : Type) (F : Uniform.Spline.Walk ι) (σ : ℕ → ℝ → ι), p = (Atomic.functionValue (some F)).bind (fun f => (some (σ n s)).bind f) ∧
    (∀ g x, (F g).bind (· (σ 0 x)) = stop.run [x]) ∧ ∀ i g x, (F g).bind (· (σ (i+1) x)) = step.calls (fun y => g (σ i y)) [x]

namespace Counts
variable {p : Option (D ℝ)} {n : ℕ} {s : ℝ} {stop step : Program} {a b w c d v : Term}

theorem of {ι : Type} {F : Uniform.Spline.Walk ι} {input : Option ι} (σ : ℕ → ℝ → ι) (hp : p = (Atomic.functionValue (some F)).bind fun f => input.bind f) (hi : input = some (σ n s))
    (last : ∀ g x, (F g).bind (· (σ 0 x)) = stop.run [x]) (next : ∀ i g x, (F g).bind (· (σ (i+1) x)) = step.calls (fun y => g (σ i y)) [x]) :
    Counts p n s stop step := ⟨ι, F, σ, hi ▸ hp, last, next⟩

private theorem represents (h : Counts p n s stop step) (r : step.returns = true) (S : Moves step a b w) (E : Moves stop c d v) :
    Walk.Represents p id (Walk.center n s (a.denote []) (b.denote []) (c.denote []) (d.denote [])) (Walk.variance n (a.denote []) (w.denote []) (c.denote []) (v.denote [])) := by
  obtain ⟨ι, F, σ, rfl, last, next⟩ := h
  have least i := Walk.nonneg i (a.denote []) (c.denote []) S.least E.least
  refine Ranked.realBind_induction (terminal := fun x => stop.run [x]) (step := fun x => step.run [x])
    (fun i x p => Walk.Represents p id (Walk.center i x (a.denote []) (b.denote []) (c.denote []) (d.denote [])) (Walk.variance i (a.denote []) (w.denote []) (c.denote []) (v.denote [])))
    s last (fun i _ x => ?_) (fun x => ?_) (fun i _ x k p ih he => ?_) fun p hp => ⟨_, hp.unit⟩
  · rw [show (fun g => (F g).bind (· (σ (i+1) x))) = fun g => step.calls (fun y => g (σ i y)) [x] from funext fun g => next i g x]
    exact step.advance (σ i) [x] r
  · simpa [Walk.center, Walk.variance, Uniform.Spline.drift] using (E.law x).represents E.least
  · have composed := Walk.realCompose (m' := Walk.center (i+1) x (a.denote []) (b.denote []) (c.denote []) (d.denote []))
      (v' := Walk.variance (i+1) (a.denote []) (w.denote []) (c.denote []) (v.denote [])) (k := k) _ _ (c.denote [] * a.denote [] ^ i) (c.denote [] * (Uniform.Spline.drift i (a.denote []) * b.denote []) + d.denote [])
      (Walk.variance i (a.denote []) (w.denote []) (c.denote []) (v.denote [])) S.least (least i)
      (by rw [Walk.center, Uniform.Spline.drift_succ, pow_succ]; ring) (by rw [Walk.variance, Walk.variance, Uniform.Spline.drift_succ, ← pow_mul, Nat.mul_comm 2 i, pow_mul]; ring) ((S.law x).represents S.least) fun y => by
        rw [show c.denote [] * a.denote [] ^ i * y + (c.denote [] * (Uniform.Spline.drift i (a.denote []) * b.denote []) + d.denote []) = Walk.center i y (a.denote []) (b.denote []) (c.denote []) (d.denote []) by
          unfold Walk.center; ring]
        exact ih y
    exact ⟨fun f hf hb => (he f fun y => let ⟨u, hu⟩ := predicted (least i) hf hb; ⟨u, ((ih y).1 f hf hb).trans hu⟩).trans (composed.1 f hf hb),
      fun a b => (he (fun x => a * x + b) fun y => ⟨_, (ih y).2 a b⟩).trans (composed.2 a b)⟩

theorem reported (h : Counts p n s stop step) (r : step.returns = true) (S : Moves step a b w) (E : Moves stop c d v) :
    BoundedEq p (Walk.law n s (a.denote []) (b.denote []) (w.denote []) (c.denote []) (d.denote []) (v.denote [])) := by
  have r := (h.represents r S E).1
  unfold Walk.law
  dsimp only
  split
  · rename_i he
    rw [he] at r
    exact fun f hf hb => (r f hf hb).trans (Affine.point (embed := id) rfl f hf hb).symm
  · exact Affine.scalar ((Walk.nonneg n _ _ S.least E.least).lt_of_ne' (by assumption)) r

theorem average (h : Counts p n s stop step) (r : step.returns = true) (S : Moves step a b w) (E : Moves stop c d v) :
    ConditionalMean p (fun x => x) (Walk.center n s (a.denote []) (b.denote []) (c.denote []) (d.denote [])) := by
  have r := h.represents r S E
  refine ⟨1, one_pos, r.unit, ?_⟩
  simpa using r.2 1 0

theorem unit (n : ℕ) (s : ℝ) (S : Moves step a b w) (E : Moves stop c d v) :
    massValue (Walk.law n s (a.denote []) (b.denote []) (w.denote []) (c.denote []) (d.denote []) (v.denote [])) = some 1 := Walk.mass S.least E.least
end Counts

#qsym_check_axioms Moves.of
#qsym_check_axioms Counts.reported
#qsym_check_axioms Counts.average
end QSym.Distribution.Normal
