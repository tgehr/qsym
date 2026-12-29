import QSym.DistributionAtomRows
import QSym.IncrementLaw

/-! Continuous recursive kernels. A conservative extension of the existing
partial evaluator, stated separately so existing kernel identities retain
their domains. This is a semantic definition on arbitrary bodies. It neither
inspects the program syntax nor assumes a proposed answer.

A positive bounded test must have a nonnegative series of increments of
bounded sum. Every finite prefix must be the strict observation of the actual
finite unfolding. Signed and partial tests still use the original strict
increment series, with absolute summability tested after grouping per round.
-/
noncomputable section
namespace QSym.Distribution.Integrated
open Atomic Set Filter
open scoped Classical

variable {α σ : Type}

/-- The subprobability bound is uniform in the number of unfoldings.
All functions into the unit interval are tested. This suffices for countable
outputs and does not presume a measurable-space instance on an arbitrary α. -/
def Increasing (v : ℕ → Option (D α)) : Prop :=
  ∀ t : α → ℝ, (∀ x, t x ∈ Icc (0:ℝ) 1) →
    ∃ f : ℕ → ℝ, Prefixes v (fun y => some (t y)) f ∧
      (∀ i, 0 ≤ f i) ∧ ∃ r ≤ (1:ℝ), HasSum f r

/-- The established distribution kernel at one input, including ordinary
completion before any appeal to the zero-initialized approximations. -/
def prior (body : (σ → Option (D α)) → σ → Option (D α)) (s : σ) :=
  (functionValue (some fun k => some (body k))).bind (· s)

def stages (body : (σ → Option (D α)) → σ → Option (D α)) (s : σ) (n : ℕ) :=
  iterateKernel body n s

def value (body : (σ → Option (D α)) → σ → Option (D α)) (s : σ) :=
  (prior body s).orElse fun _ =>
    if Increasing (stages body s) then incrementSeries (stages body s) else none

variable {v : ℕ → Option (D α)} {body : (σ → Option (D α)) → σ → Option (D α)} {s : σ}

theorem preserves {d : D α} (h : prior body s = some d) : value body s = some d := by
  rw [value, h]; rfl

theorem of_increasing (h : prior body s = none) (p : Increasing (stages body s)) :
    value body s = incrementSeries (stages body s) := by simp [value, h, p]

theorem Increasing.defined (p : Increasing v) (n : ℕ) : (v n).isSome := by
  obtain ⟨f,h,_⟩ := p (fun _ => 0) (fun _ => ⟨le_rfl, zero_le_one⟩)
  have hn := h n
  cases eq : v n with
  | some _ => rfl
  | none => rw [eq] at hn; cases hn

theorem missing (h : prior body s = none) {n : ℕ} (hn : stages body s n = none) :
    value body s = none := by
  have bad : ¬ Increasing (stages body s) := by
    intro p
    have := p.defined n
    simp [hn] at this
  simp [value, h, bad]

/-- An observable of the extension is the least upper bound of its actual
stage observations. In particular a decreasing or oscillating positive test
cannot justify the extension. -/
theorem Increasing.least (p : Increasing v) (t : α → ℝ) (ht : ∀ y, t y ∈ Icc (0:ℝ) 1) :
    ∃ r ≤ (1:ℝ), probe (incrementSeries v) (fun y => some (t y)) = some r ∧
      IsLUB (range (fun n => (probe (v n) (fun y => some (t y))).getD 0)) r ∧
      Monotone (fun n => (probe (v n) (fun y => some (t y))).getD 0) := by
  obtain ⟨f,h,hf,r,hr,sum⟩ := p t ht
  refine ⟨r,hr,h.total sum,?_⟩
  simp only [h _, Option.getD_some]
  have mono : Monotone (fun n => ∑ i ∈ Finset.range n, f i) :=
    monotone_nat_of_le_succ (by intro n; simp only [Finset.sum_range_succ]; exact le_add_of_nonneg_right (hf _))
  exact ⟨isLUB_of_tendsto_atTop mono sum.tendsto_sum_nat, mono⟩

/-- The new case has exactly the least observations, with no syntactic
choice of distributions, stopping boundaries or update formulas. -/
theorem least (h : prior body s = none) (hd : (value body s).isSome)
    (t : α → ℝ) (ht : ∀ y, t y ∈ Icc (0:ℝ) 1) :
    ∃ r ≤ (1:ℝ), probe (value body s) (fun y => some (t y)) = some r ∧
      IsLUB (range (fun n => (probe (stages body s n) (fun y => some (t y))).getD 0)) r := by
  by_cases ok : Increasing (stages body s)
  · rw [of_increasing h ok]
    obtain ⟨r,hr,e,u,_⟩ := ok.least t ht
    exact ⟨r,hr,e,u⟩
  · simp [value, h, ok] at hd

open UniformExit in
theorem passage {gap : σ → ℝ} {emit : σ → ℕ → α} (K : ℕ) (b : gap s ≤ K+1)
    (step : ∀ t : α → ℝ, Follows body gap (fun y i => t (emit y i)) (fun y => some (t y))) :
    Increasing (stages body s) := by
  intro t ht
  let f := fun i => exitAt K i (gap s) * t (emit s i)
  have m := exit_mass K (gap s)
  have pos (i : ℕ) : 0 ≤ f i := mul_nonneg (exit_nonneg K i b) (ht _).1
  have dom (i : ℕ) : f i ≤ exitAt K i (gap s) :=
    mul_le_of_le_one_right (exit_nonneg K i b) (ht _).2
  have sum := Summable.of_nonneg_of_le pos dom m.summable
  exact ⟨f,(step t).stages s K b,pos,_,hasSum_le dom sum.hasSum m,sum.hasSum⟩

/-- At every live state the next presentation is present and its syntax
retains a recursive call at another live state. This concerns presentation
equality, not what an integration over that presentation can observe. -/
def Retains (body : (σ → Option (D α)) → σ → Option (D α)) (live : σ → Prop) :=
  ∀ x, live x → (∀ k, body k x ≠ none) ∧
    ∃ y, live y ∧ ∀ k g, body k x = body g x → k y = g y

variable {live : σ → Prop}

theorem Retains.unsettled (step : Retains body live) (hs : live s) :
    Recursion.settle (fun n => Recursion.iterate (fun k => some (body k)) n s) = none := by
  let u := Recursion.iterate (fun k => some (body k))
  have diff (n : ℕ) (x : σ) (hx : live x) : u n x ≠ u (n+1) x := by
    induction n generalizing x with
    | zero => exact Ne.symm ((step x hx).1 (u 0))
    | succ n ih =>
      obtain ⟨y,hy,e⟩ := (step x hx).2
      exact fun a => ih y hy (e (u n) (u (n+1)) a)
  apply Recursion.settle_eq_none
  rintro ⟨_,n,h⟩
  exact diff n s hs ((h n le_rfl).trans (h (n+1) (Nat.le_succ _)).symm)

theorem Retains.prior_none (step : Retains body live) (hs : live s)
    (bad : limitValue (stages body s) = none) : prior body s = none := by
  change (Recursion.settle (fun n => Recursion.iterate (fun k => some (body k)) n s)).orElse
    (fun _ => limitValue (stages body s)) = none
  rw [step.unsettled hs, bad]
  rfl

/-- Even a row of weight zero retains the recursive continuation in the
integrand. No assumption on positive mass at an individual point is needed. -/
theorem retains_row {w : ℝ → Option ℝ} {v : ℝ → Option ℝ} {r y : ℝ}
    (hw : Value.Defined (w r)) (hv : v r = some y) (next : ℝ → σ)
    (hy : live (next y))
    (hb : ∀ k, body k s = bindValue (some (.density w v)) (some fun z => k (next z))) :
    (∀ k, body k s ≠ none) ∧ ∃ x, live x ∧ ∀ k g, body k s = body g s → k x = g x := by
  refine ⟨fun k => by rw [hb]; exact Option.some_ne_none _, next y, hy, ?_⟩
  intro k g e
  simp [hb, bindValue, Option.some_bind, Distribution.bind, Option.some.injEq,
    Presentation.integral.injEq] at e
  obtain ⟨a,ha⟩ := hw
  have h := congrFun e r
  rw [ha,hv,Option.some_bind,Option.some_bind] at h
  cases hk : k (next y) <;> cases hg : g (next y) <;> simp [hk,hg,scaleValue] at h ⊢
  exact h

theorem retains_coordinates {weight move : ℝ → ℝ} (next : ℝ → σ) {r : ℝ}
    (hy : live (next (move r)))
    (hb : ∀ k, body k s = bindValue (some (GraphFibre.inLebesgueCoordinates
        (.density (fun t => some (weight t)) (fun t => some (move t))))) (some fun z => k (next z))) :
    (∀ k, body k s ≠ none) ∧ ∃ x, live x ∧ ∀ k g, body k s = body g s → k x = g x := by
  unfold GraphFibre.inLebesgueCoordinates at hb
  split at hb
  · rename_i h
    exact retains_row (h.total (move r)) rfl next hy hb
  · exact retains_row (r := r) (v := fun t => some (move t)) (w := fun t => some (weight t)) ⟨weight r,rfl⟩ rfl next hy hb

/-- A step along a live path is a deterministic update after a real draw.
The weight, displacement and state transport can all vary with the state.
The witness only needs to keep the *syntax* of the recursive call alive. -/
structure DrawStep (body : (σ → Option (D α)) → σ → Option (D α))
    (live : σ → Prop) (s : σ) where
  weight : ℝ → ℝ
  move : ℝ → ℝ
  next : ℝ → σ
  row : ℝ
  stays : live (next (move row))
  unfold_body : ∀ k, body k s = bindValue (GraphFibre.realBindValue
    (some (.density (fun t => some (weight t)) some)) (some fun u => some (.dirac (move u))))
    (some fun y => k (next y))

namespace DrawStep

theorem chart (p : DrawStep body live s) (k) :
    body k s = bindValue (some (GraphFibre.inLebesgueCoordinates
      (.density (fun t => some (p.weight t)) (fun t => some (p.move t)))))
      (some fun y => k (p.next y)) := by
  rw [p.unfold_body]
  have e : GraphFibre.realBindValue (some (.density (fun t => some (p.weight t)) some))
      (some fun u => some (.dirac (p.move u))) = some (GraphFibre.inLebesgueCoordinates
        (.density (fun t => some (p.weight t)) (fun t => some (p.move t)))) := by
    apply congrArg some
    apply GraphFibre.realIntegralRows_of_atoms _ p.weight p.move
    intro t
    simp [scaleValue, GraphFibre.atomRow, Value.mul]
  rw [e]

theorem untracked (p : DrawStep body live s) : limitValue (stages body s) = none := by
  have h : stages body s 1 = _ := p.chart (fun _ => some .zero)
  unfold GraphFibre.inLebesgueCoordinates at h
  split at h <;> simp only [bindValue, Option.some_bind, Distribution.bind] at h <;>
    exact limitValue_unrepresented h (fun _ bad => by cases bad)

theorem prior_none (step : ∀ x, live x → DrawStep body live x) (hs : live s) :
    prior body s = none := by
  have h : Retains body live := by
    intro x hx
    let p := step x hx
    exact retains_coordinates (weight := p.weight) (move := p.move) p.next p.stays p.chart
  exact h.prior_none hs (step s hs).untracked

end DrawStep

#qsym_check_axioms DrawStep.untracked
#qsym_check_axioms DrawStep.prior_none
#qsym_check_axioms Retains.prior_none
#qsym_check_axioms retains_coordinates

#qsym_check_axioms preserves
#qsym_check_axioms missing
#qsym_check_axioms least
#qsym_check_axioms passage
end QSym.Distribution.Integrated
