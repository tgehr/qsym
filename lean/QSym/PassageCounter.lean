import QSym.PassageChart
import QSym.PassageLaw

/-! Uniform progress in either direction with an affine counter. The
layout specifies how the two evolving coordinates are stored. Theorems
about the underlying draw are independent of this layout. -/
noncomputable section
namespace QSym.Distribution.UniformExit

variable {σ : Type}

structure Layout (σ : Type) where
  pack : ℝ → ℕ → σ
  position : σ → ℝ
  count : σ → ℕ
  read_position : ∀ x n, position (pack x n) = x
  read_count : ∀ x n, count (pack x n) = n

def realFirst : Layout (ℝ × (Fin 1 → ℕ)) :=
  ⟨fun x n => (x, Fin.cases n Fin.elim0), Prod.fst, fun a => a.2 0,
   fun _ _ => rfl, fun _ _ => rfl⟩

def countFirst : Layout (ℕ × (Fin 1 → ℝ)) :=
  ⟨fun x n => (n, Fin.cases x Fin.elim0), fun a => a.2 0, Prod.fst,
   fun _ _ => rfl, fun _ _ => rfl⟩

def evalAt {α : Type} (complete : Bool) (body : (σ → Option (D α)) → σ → Option (D α)) :=
  if complete then Integrated.value body else Integrated.prior body

/-- Express both interpreters using the same loop body. The law and
moment refer only to the extended evaluator. -/
structure Solution (run : Bool → Option (D ℕ)) (off : ℕ) (weight : ℕ → ℝ)
    (avg : ℝ) (initial stride : ℕ) : Prop where
  prior : run false = none
  result : Report (run true) off weight avg (fun i => initial + stride * i)

namespace Solution
variable {run run' : Bool → Option (D ℕ)} {off initial stride : ℕ}
    {weight : ℕ → ℝ} {avg : ℝ}

theorem transport (h : Solution run off weight avg initial stride) (e : run' = run) :
    Solution run' off weight avg initial stride := e.symm ▸ h

theorem expectation (h : Solution run off weight avg initial stride) :
    ConditionalMean (run true) (fun n => (n:ℝ)) (initial + stride * avg) :=
  h.result.expectation _ initial stride (fun _ => by push_cast; rfl)

theorem moment (h : Solution run off weight avg initial stride) :
    (run true).bind (fun d => integrate d (fun n => some (n:ℝ))) =
      some (initial + stride * avg) :=
  h.result.moment _ initial stride (fun _ => by push_cast; rfl)
end Solution

namespace Layout

variable (l : Layout σ) (up : Bool) (start cut w : ℚ) (c d : ℕ)

def shift (x u : ℝ) : ℝ :=
  if up then x+u else x+((-1:ℤ):ℝ)*u

/-- The original density, guard and assignment chart, before changing
to unit-width coordinates. -/
def kernel (k : σ → Option (D ℕ)) (s : σ) : Option (D ℕ) :=
  let x := l.position s
  let n := l.count s
  let cond := if up then Value.lt (some x) (some (cut:ℝ))
              else Value.lt (some (cut:ℝ)) (some x)
  Binding.conditionalValue cond
    (bindValue (GraphFibre.realBindValue (interval (literal 0) (literal w))
      (some fun u => some (.dirac (shift up x u))))
      (some fun y => k (l.pack y (n+d))))
    (some (.dirac n))

def run (complete : Bool) :=
  evalAt complete (l.kernel up cut w d) (l.pack start c)

def distance : ℚ := (if up then cut - start else start - cut) / w

def track (hw : 0 < w) : Chart σ ℕ where
  width := w
  gap := fun s => (if up then cut - l.position s else l.position s - cut) / (w:ℝ)
  emit := fun s i => l.count s + d * i
  move := fun s => shift up (l.position s)
  next := fun s y => l.pack y (l.count s+d)
  positive := by exact_mod_cast hw
  advance := by
    intro s u
    have h : (w:ℝ) ≠ 0 := by exact_mod_cast hw.ne'
    cases up <;> simp [read_position, shift] <;> field_simp <;> ring
  retain := by
    intro s u i
    rw [read_count, Nat.mul_add, Nat.mul_one]
    omega

theorem kernel_eq (hw : 0 < w) :
    l.kernel up cut w d = (l.track up cut w d hw).body := by
  have hp : (0:ℝ) < w := by exact_mod_cast hw
  funext k s
  unfold kernel Chart.body
  rw [interval_eq hw]
  cases up <;> simp [track, Value.lt, Binding.conditionalValue, lt_div_iff₀ hp,
    sub_pos, Option.bind, pure]

theorem solve {K off : ℕ} {weight : ℕ → ℝ} {avg : ℝ} (hw : 0 < w)
    (formula : Display (distance up start cut w) K off weight avg) :
    Solution (l.run up start cut w c d) off weight avg c d := by
  let p := l.track up cut w d hw
  let s := l.pack start c
  have g : p.gap s = (distance up start cut w : ℚ) := by
    cases up <;> simp [p, s, track, read_position, distance]
  have out : p.emit s = (fun i => c + d*i) := by
    simp [p, s, track, read_count]
  rw [← g] at formula
  have escape := p.escape formula.pos
  unfold run
  rw [kernel_eq l up cut w d hw]
  refine ⟨escape, ?_⟩
  exact out ▸ report (emit := p.emit) formula escape p.follows

/-- Verify the numerical reduction in ℚ before inserting it under real
powers and exponentials. This keeps reduction of the observer separate
from reduction of closed arithmetic. -/
theorem atDistance (x : ℚ) {K off : ℕ} {weight : ℕ → ℝ} {avg : ℝ} (hw : 0 < w)
    (hx : distance up start cut w = x) (formula : Display x K off weight avg) :
    Solution (l.run up start cut w c d) off weight avg c d :=
  l.solve up start cut w c d hw (hx.symm ▸ formula)

end Layout

theorem one {x : ℚ} (hx : 0 < x) (h : x ≤ 1) :
    Display x 0 1 (fun i => (x:ℝ)^i * (i + (1-(x:ℝ))) / (i+1).factorial)
      (Real.exp x) :=
  display_one (by exact_mod_cast hx) (by exact_mod_cast h)

theorem two {x : ℚ} (hx : 1 < x) (h : x ≤ 2) :
    Display x 1 2 (fun i => (i + (2-(x:ℝ))) * ((x:ℝ)^(i+1) -
      (i + 2) * ((x:ℝ)-1)^(i+1)) / (i+2).factorial)
      (Real.exp x - ((x:ℝ)-1) * Real.exp ((x:ℝ)-1)) :=
  display_two (by exact_mod_cast hx) (by exact_mod_cast h)

theorem many (K : ℕ) {x : ℚ} (hx : (K:ℚ) < x) (h : x ≤ K+1) :
    Display x K (K+1) (fun i =>
      let m := K+1+i
      ((m : ℝ)-x) / m.factorial *
        ∑ k ∈ Finset.range (K+1), (-1 : ℝ)^k * (m.choose k : ℝ) * ((x:ℝ)-k)^(m-1))
      (mean K x) :=
  display_many K (by exact_mod_cast hx) (by exact_mod_cast h)

#qsym_check_axioms Layout.solve
#qsym_check_axioms Layout.atDistance
#qsym_check_axioms Solution.transport
#qsym_check_axioms Solution.expectation
#qsym_check_axioms Solution.moment
#qsym_check_axioms one
#qsym_check_axioms two
#qsym_check_axioms many
end QSym.Distribution.UniformExit
