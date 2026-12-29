import QSym.MarkedSpline
import QSym.RawObservation

/-! Reassociate source draws at the level of individual tests. A returned
point can be passed through a checked bind even when the rest of the test
is partial. No interchange of integrations or assumption about the score
off the support is needed. -/
noncomputable section
namespace QSym.Distribution.SampleTrace

def run {α : Type} (d : Option (D α)) (f : α → Option ℝ) : Option ℝ :=
  d.bind fun a => integrate a f

theorem step {α β : Type} {d : Option (D α)} {k : α → Option (D β)}
    {f : β → Option ℝ} {z : Option ℝ} (h : run d (fun x => run (k x) f) = z) :
    run (bindValue d (some k)) f = z := by
  cases d with
  | none => exact h
  | some d => exact (integrate_bind d k f).trans h

theorem realStep {α : Type} {d : Option (D α)} {k : α → Option (D ℝ)}
    {f : ℝ → ℝ} {z : Option ℝ}
    (h : run d (fun x => run (k x) (fun u => some (f u))) = z) :
    run (GraphFibre.realBindValue d (some k)) (fun u => some (f u)) = z :=
  (GraphFibre.realBind_total d (some k) f).trans (step h)

theorem draw {β : Type} {p : ℝ → Option ℝ} {w : ℝ → ℝ} {f : ℝ → Option ℝ}
    {k : ℝ → Option (D β)} {g : β → Option ℝ}
    (hp : ∀ t, p t = some (w t)) (h : ∀ t, f t = run (k t) g) :
    run (weightValue (some p) lebesgueValue) f = run (bindValue (Convolution.law w) (some k)) g := by
  rw [Convolution.weight_law hp, funext h]
  exact (step rfl).symm

theorem give {α : Type} {d : Option (D α)} {f : α → Option ℝ} {x : α} {z : Option ℝ}
    (hd : d = some (.dirac x)) (h : f x = z) : run d f = z := by rw [hd]; exact h

theorem resume {α β : Type} {y : β} {k : β → Option (D α)} {f : α → Option ℝ}
    {bad : Option (D α)} {z : Option ℝ} (h : run (k y) f = z) :
    run (Binding.conditionalValue (Value.not (Value.nonzero (massValue (some (.dirac y)))))
      bad (bindValue (some (.dirac y)) (some k))) f = z := by
  rw [show massValue (some (.dirac y)) = some 1 by rfl]
  simpa [Value.nonzero, Value.not, Binding.conditionalValue, bindValue, Distribution.bind] using h

theorem marked {d : Option (D (D ℝ))} {e : Option (D ℝ)}
    (h : ∀ (f : D ℝ → Option ℝ) (g : ℝ → ℝ), (∀ x, f (.dirac x) = some (g x)) →
      run d f = run e (fun x => some (g x))) : Marks d e := h

theorem plain {d e : Option (D ℝ)}
    (h : ∀ g : ℝ → ℝ, run d (fun x => some (g x)) = run e (fun x => some (g x))) :
    TotalEq d e := h

theorem bounded {d e u : Option (D ℝ)} (h : TotalEq d e) (b : BoundedEq e u) :
    BoundedEq d u := fun g m c => (h g).trans (b g m c)

theorem mean {d e : Option (D ℝ)} {v : ℝ} (h : TotalEq d e)
    (hm : massValue e = some 1) (hf : RawIntegral e id v) : ConditionalMean d id v :=
  ⟨1, one_pos, h.mass.trans hm, by rw [one_mul]; exact (h id).trans hf⟩

theorem raw {d e : Option (D ℝ)} {v : ℝ} (h : TotalEq d e)
    (hf : RawIntegral e id v) : RawIntegral d id v := (h id).trans hf

theorem choose {α : Type} {p : Option Bool} {x y : Option (D α)}
    {f : α → Option ℝ} {z : Option ℝ} (hp : p = some true) (h : run x f = z) :
    run (Binding.conditionalValue p x y) f = z := by
  rw [hp]
  exact h

theorem nonnegative {a b : Option ℝ} (x y : ℝ)
    (ha : a = some 0) (hb : b = some (x^2+y^2)) : Value.le a b = some true := by
  rw [ha, hb]
  simp [Value.le, add_nonneg (sq_nonneg x) (sq_nonneg y)]

theorem norm {s : Option ℝ} (x y : ℝ) (h : s = some (x^2+y^2)) :
    Functions.sqrtR.apply s = some (Real.sqrt (x^2+y^2)) := by
  rw [h]
  simp [Function1.apply, Functions.sqrtR, add_nonneg (sq_nonneg x) (sq_nonneg y)]

/-- Retain equality on partial probes through the trace. This is stronger
than testing only total marker scores, which cannot detect a nested invalid
measure under a zero weight. -/
def Same {α : Type} (d e : Option (D α)) := ∀ f, run d f = run e f

theorem same {α : Type} {d e : Option (D α)}
    (h : ∀ f, run d f = run e f) : Same d e := h

def Supported (e : Option (D (D ℝ))) :=
  ∀ f g : D ℝ → Option ℝ, f .zero = g .zero →
    (∀ x, f (.dirac x) = g (.dirac x)) → run e f = run e g

theorem Supported.bind {α : Type} (d : Option (D α)) {k : α → Option (D (D ℝ))}
    (h : ∀ x, Supported (k x)) : Supported (bindValue d (some k)) := by
  intro f g hz hd
  refine step (Eq.trans ?_ (step rfl).symm)
  exact congrArg (run d) (funext (fun x => h x f g hz hd))

theorem Supported.point (p : Prop) [Decidable p] (x : ℝ) :
    Supported (some (.dirac (if p then .zero else .dirac x))) := by
  intro f g hz hd
  split
  · exact hz
  · exact hd x

theorem Same.success {d e : Option (D (D ℝ))} {u : Option (D ℝ)}
    (h : Same d e) (s : Supported e) (k : MarkedBoundedEq e (withFailure u 0)) :
    BoundedEq (bindValue d (some some)) u := by
  intro f hf hb
  let score : D ℝ → ℝ := fun z => match z with
    | .dirac x => f x
    | _ => 0
  refine step ((h _).trans ((s _ (fun z => some (score z)) rfl (fun _ => rfl)).trans ?_))
  exact (k score hf hb).trans (Marks.with_failure_zero u score)

#qsym_check_axioms Same.success
#qsym_check_axioms resume
#qsym_check_axioms draw
#qsym_check_axioms mean
#qsym_check_axioms norm

theorem total {α : Type} {d e : Option (D α)}
    (h : ∀ g : α → ℝ, run d (fun x => some (g x)) = run e (fun x => some (g x))) :
    TotalEq d e := h

theorem finish {α : Type} {d e : Option (D α)} {f : α → Option ℝ}
    (h : d = e) : run d f = run e f := by rw [h]

end QSym.Distribution.SampleTrace
