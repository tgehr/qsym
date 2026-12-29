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

namespace Chart
variable (p : Chart σ α)

def body (k : σ → Option (D α)) (s : σ) : Option (D α) :=
  if 0 < p.gap s then
    bindValue (GraphFibre.realBindValue (flat p.width)
      (some fun u => some (.dirac (p.move s u)))) (some fun y => k (p.next s y))
  else some (.dirac (p.emit s 0))

theorem escape {s : σ} (hs : 0 < p.gap s) : Integrated.prior p.body s = none := by
  apply Integrated.DrawStep.prior_none (live := fun s => 0 < p.gap s) _ hs
  intro x hx
  refine ⟨(Icc 0 p.width).indicator (fun _ => p.width⁻¹), p.move x, p.next x,
    p.width*0, ?_, fun k => if_pos hx⟩
  simpa only [p.advance, sub_zero] using hx

theorem follows (f : α → ℝ) :
    Follows p.body p.gap (fun s i => f (p.emit s i)) (fun y => some (f y)) := by
  constructor
  · intro k s hs
    rw [body, if_neg (not_lt.mpr hs)]
    rfl
  · intro k s h hs
    refine ⟨fun u => p.next s (p.move s (p.width*u)),
      fun u _ => ⟨p.advance s u, fun i => congrArg f (p.retain s _ i)⟩, ?_⟩
    rw [body, if_pos hs]
    exact chart p.positive _ (fun _ => rfl) (p.move s) (fun y => k (p.next s y)) _
      (fun y => h (p.next s y))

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
