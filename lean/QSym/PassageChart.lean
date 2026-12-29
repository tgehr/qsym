import QSym.IntegratedKernel

/-! Factor a first passage kernel into its real chart and the state left
over after the draw. Only these two coordinates are constrained. The state
representation, carried data and result type are arbitrary. -/
noncomputable section
namespace QSym.Distribution.UniformExit
open Set Atomic

variable {σ α : Type}

def flat (w : ℝ) : Option (D ℝ) :=
  some (.density (fun t => some ((Icc 0 w).indicator (fun _ => w⁻¹) t)) some)

structure Chart (σ α : Type) where
  width : ℝ
  gap : σ → ℝ
  emit : σ → ℕ → α
  move : σ → ℝ → ℝ
  next : σ → ℝ → σ
  positive : 0 < width
  advance : ∀ s u, gap (next s (move s (width*u))) = gap s - u
  retain : ∀ s u i, emit (next s (move s u)) i = emit s (i+1)

/-- A real can be consumed at once, assigned through a chart, or copied
through a second real assignment before the recursive call. -/
inductive Route where
  | chart
  | direct
  | copied

def transition (route : Route) (draw : Option (D ℝ)) (move : ℝ → ℝ) (next : ℝ → σ)
    (k : σ → Option (D α)) : Option (D α) :=
  match route with
  | .direct => bindValue draw (some fun u => k (next (move u)))
  | .chart => bindValue (GraphFibre.realBindValue draw (some fun u => some (.dirac (move u))))
      (some fun y => k (next y))
  | .copied => bindValue (GraphFibre.realBindValue
      (GraphFibre.realBindValue draw (some fun u => some (.dirac (move u))))
      (some fun y => some (.dirac y))) (some fun y => k (next y))

open GraphFibre in
private theorem map_chart (w v f : ℝ → ℝ) :
    realBindValue (some (.density (fun r => some (w r)) (fun r => some (v r))))
      (some fun u => some (.dirac (f u))) =
      some (inLebesgueCoordinates (.density (fun r => some (w r)) (fun r => some (f (v r))))) := by
  apply congrArg some
  apply realIntegralRows_of_atoms _ w (fun r => f (v r))
  intro t
  simp [scaleValue, atomRow, Value.mul]

open GraphFibre in
/-- Copying a total chart preserves its exact presentation. When the first
bind switched to Lebesgue coordinates the second one sees an identity chart.
Otherwise it rebuilds the very same parameter chart. -/
private theorem copy_chart (w move : ℝ → ℝ) :
    let m := realBindValue (some (.density (fun r => some (w r)) some))
      (some fun u => some (.dirac (move u)))
    realBindValue m (some fun y => some (.dirac y)) = m := by
  dsimp only
  rw [map_chart w (fun t => t) move]
  unfold inLebesgueCoordinates
  split
  · rename_i h
    choose weight hw using h.total
    rw [funext hw]
    exact (map_chart weight id id).trans (congrArg some (coordinates_identity _))
  · rename_i h
    apply (map_chart w move id).trans
    simp [inLebesgueCoordinates, h]

private theorem probe_bind {β : Type} (v : Option (D β)) (k : β → Option (D α))
    (t : α → Option ℝ) :
    probe (bindValue v (some k)) t = probe v (fun y => probe (k y) t) := by
  cases v with
  | none => rfl
  | some d => exact integrate_bind d k t

/-- Direct consumption can change the presentation. Only compare probes
after establishing that each continuation has a defined observation. -/
private theorem direct_probe (draw : Option (D ℝ)) (move : ℝ → ℝ) (next : ℝ → σ)
    (k : σ → Option (D α)) (t : α → Option ℝ) (h : ∀ y, ∃ r, probe (k y) t = some r) :
    probe (transition .direct draw move next k) t = probe (transition .chart draw move next k) t := by
  let update := some fun u => some (Presentation.dirac (move u))
  let test := fun y => probe (k (next y)) t
  have e : probe (GraphFibre.realBindValue draw update) test = probe (bindValue draw update) test := by
    choose g hg using h
    rw [show test = (fun y => some (g (next y))) from funext fun y => hg (next y)]
    exact GraphFibre.realBind_total _ _ _
  change probe (bindValue draw (some fun u => k (next (move u)))) t =
    probe (bindValue (GraphFibre.realBindValue draw update) (some fun y => k (next y))) t
  rw [probe_bind, probe_bind, e]
  exact (probe_bind draw (fun u => some (.dirac (move u))) test).symm

namespace Chart
variable (p : Chart σ α)

def body (route : Route) (k : σ → Option (D α)) (s : σ) : Option (D α) :=
  if 0 < p.gap s then transition route (flat p.width) (p.move s) (p.next s) k
  else some (.dirac (p.emit s 0))

private theorem copied_body : p.body .copied = p.body .chart := by
  funext k s
  simp only [body, transition, flat, copy_chart]

private theorem direct_escape {s : σ} (hs : 0 < p.gap s) :
    Integrated.prior (p.body .direct) s = none := by
  have keep : Integrated.Retains (p.body .direct) (fun s => 0 < p.gap s) := by
    intro x hx
    apply Integrated.retains_row (r := p.width * 0) (v := some)
      (w := fun t => some ((Icc 0 p.width).indicator (fun _ => p.width⁻¹) t)) ⟨_,rfl⟩ rfl
      (fun y => p.next x (p.move x y))
    · simpa only [p.advance, sub_zero] using hx
    · intro k
      rw [body, if_pos hx]
      rfl
  apply keep.prior_none hs
  have e : Integrated.stages (p.body .direct) s 1 =
      transition .direct (flat p.width) (p.move s) (p.next s) (fun _ => some .zero) :=
    if_pos hs
  simp only [transition, flat, bindValue, Option.some_bind, Distribution.bind] at e
  exact limitValue_unrepresented e (fun _ bad => by cases bad)

theorem escape (route : Route) {s : σ} (hs : 0 < p.gap s) :
    Integrated.prior (p.body route) s = none := by
  have standard : Integrated.prior (p.body .chart) s = none := by
    apply Integrated.DrawStep.prior_none (live := fun s => 0 < p.gap s) _ hs
    intro x hx
    refine ⟨(Icc 0 p.width).indicator (fun _ => p.width⁻¹), p.move x, p.next x,
      p.width*0, ?_, fun k => if_pos hx⟩
    simpa only [p.advance, sub_zero] using hx
  cases route with
  | direct => exact p.direct_escape hs
  | chart => exact standard
  | copied => rw [p.copied_body]; exact standard

theorem follows (route : Route) (f : α → ℝ) :
    Follows (p.body route) p.gap (fun s i => f (p.emit s i)) (fun y => some (f y)) := by
  constructor
  · intro k s hs
    rw [body, if_neg (not_lt.mpr hs)]
    rfl
  · intro k s h hs
    refine ⟨fun u => p.next s (p.move s (p.width*u)),
      fun u _ => ⟨p.advance s u, fun i => congrArg f (p.retain s _ i)⟩, ?_⟩
    have standard : probe (transition .chart (flat p.width) (p.move s) (p.next s) k)
        (fun y => some (f y)) = _ :=
      chart p.positive _ (fun _ => rfl) (p.move s) (fun y => k (p.next s y)) _
        (fun y => h (p.next s y))
    cases route with
    | chart => rw [body, if_pos hs]; exact standard
    | copied => rw [p.copied_body, body, if_pos hs]; exact standard
    | direct =>
      rw [body, if_pos hs]
      exact (direct_probe _ _ _ _ _ h).trans standard

end Chart

/-- The literal real used in a density retains the integer form for
integral endpoints. -/
def literal (q : ℚ) : ℝ := if q.den = 1 then (q.num : ℝ) else (q : ℝ)

private theorem literal_eq (q : ℚ) : literal q = (q : ℝ) := by
  unfold literal
  split
  · rename_i h
    rw [Rat.cast_def, h]
    simp
  · rfl

/-- Normalize a nonsingular uniform chart. Preserve the atomic rule at
equal endpoints in the input to this lemma. -/
def interval (a b : ℝ) : Option (D ℝ) :=
  let neg := ((-1 : ℤ) : ℝ)
  Binding.conditionalValue (Value.not (Value.nonzero (some (a + neg*b))))
    (diracValue (some a)) (weightValue (some fun x =>
      Value.mask (Value.and (Value.le (some a) (some x)) (Value.le (some x) (some b)))
        (Value.mul (some ((1 : ℤ) : ℝ)) (Value.inv (some (b + neg*a))))) lebesgueValue)

theorem interval_eq {w : ℚ} (hw : 0 < w) :
    interval (literal 0) (literal w) = flat w := by
  have hp : 0 < (w:ℝ) := by exact_mod_cast hw
  simp only [literal_eq, Rat.cast_zero, interval, Int.cast_neg, Int.cast_one,
    zero_add, neg_one_mul, neg_ne_zero, hp.ne', Value.not, Value.nonzero,
    Option.map, ne_eq, not_false_eq_true, decide_true, Bool.not_true,
    Binding.conditionalValue, Option.bind, Bool.false_eq_true, if_false,
    neg_zero, add_zero, weightValue, weight, lebesgueValue, densityValue, flat]
  apply congrArg (fun d : ℝ → Option ℝ => some (Presentation.density d some))
  funext t
  by_cases a : 0 ≤ t <;> by_cases b : t ≤ (w:ℝ) <;>
    simp [Value.le, Value.mask, Value.mul, Value.inv, Value.and, a, b,
      hp.ne', indicator, mem_Icc]

#qsym_check_axioms interval_eq
#qsym_check_axioms Chart.follows
#qsym_check_axioms Chart.escape
end QSym.Distribution.UniformExit
