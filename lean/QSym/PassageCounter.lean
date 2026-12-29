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
    (avg : ℝ) (emit : ℕ → ℕ) (value : ℝ) : Prop where
  prior : run false = none
  result : Report (run true) off weight avg emit
  moment : (run true).bind (fun d => integrate d (fun n => some (n:ℝ))) = some value

namespace Solution
variable {run run' : Bool → Option (D ℕ)} {off : ℕ} {emit : ℕ → ℕ}
    {weight : ℕ → ℝ} {avg value : ℝ}

theorem transport (h : Solution run off weight avg emit value) (e : run' = run) :
    Solution run' off weight avg emit value := e.symm ▸ h

theorem expectation (h : Solution run off weight avg emit value) :
    ConditionalMean (run true) (fun n => (n:ℝ)) value :=
  ⟨1, one_pos, h.result.mass, (h.moment.trans (congrArg some (one_mul value).symm))⟩
end Solution

namespace Layout

variable (l : Layout σ) (up : Bool) (start cut w : ℚ) (c d : ℕ)
  (left : Bool) (cost : ℕ → ℕ) (route : Route) (drawFirst : Bool)

def shift (x u : ℝ) : ℝ :=
  let delta := if up then u else ((-1:ℤ):ℝ)*u
  if drawFirst then delta+x else x+delta

/-- The original density, guard and assignment chart, before changing
to unit-width coordinates. -/
def kernel (k : σ → Option (D ℕ)) (s : σ) : Option (D ℕ) :=
  let x := l.position s
  let n := l.count s
  let cond := if up then Value.lt (some x) (some (cut:ℝ))
              else Value.lt (some (cut:ℝ)) (some x)
  Binding.conditionalValue cond
    (transition route (interval (literal 0) (literal w)) (shift up drawFirst x)
      (fun y => l.pack y (if left then d+n else n+d)) k)
    (some (.dirac (cost n)))

def run (complete : Bool) :=
  evalAt complete (l.kernel up cut w d left cost route drawFirst) (l.pack start c)

def distance : ℚ := (if up then cut - start else start - cut) / w

def track (hw : 0 < w) : Chart σ ℕ where
  width := w
  gap := fun s => (if up then cut - l.position s else l.position s - cut) / (w:ℝ)
  emit := fun s i => cost (l.count s + d * i)
  move := fun s => shift up drawFirst (l.position s)
  next := fun s y => l.pack y (l.count s+d)
  positive := by exact_mod_cast hw
  advance := by
    intro s u
    have h : (w:ℝ) ≠ 0 := by exact_mod_cast hw.ne'
    cases up <;> cases drawFirst <;> simp [read_position, shift] <;> field_simp <;> ring
  retain := by
    intro s u i
    rw [read_count, Nat.mul_add, Nat.mul_one]
    congr 1
    omega

theorem kernel_eq (hw : 0 < w) :
    l.kernel up cut w d left cost route drawFirst = (l.track up cut w d cost drawFirst hw).body route := by
  have hp : (0:ℝ) < w := by exact_mod_cast hw
  funext k s
  unfold kernel Chart.body
  rw [interval_eq hw]
  have inc : ∀ n : ℕ, (if left then d+n else n+d) = n+d :=
    fun n => by split <;> simp [Nat.add_comm]
  cases up <;> simp [track, Value.lt, Binding.conditionalValue, lt_div_iff₀ hp,
    sub_pos, Option.bind, pure, inc]

/-- Keep the progress coordinate independent of the terminal cost.
The series proof for the requested score can be supplied separately. -/
theorem atDistance (x : ℚ) (value : ℝ) {K off : ℕ} {weight : ℕ → ℝ} {avg : ℝ}
    (hw : 0 < w) (hx : distance up start cut w = x)
    (formula : Display x K off weight avg)
    (moment : HasSum (fun i => exitAt K i x * (cost (c+d*i) : ℝ)) value) :
    Solution (l.run up start cut w c d left cost route drawFirst) off weight avg (fun i => cost (c+d*i)) value := by
  let p := l.track up cut w d cost drawFirst hw
  let s := l.pack start c
  have g : p.gap s = (x : ℝ) := by
    rw [← hx]
    cases up <;> simp [p, s, track, read_position, distance]
  have out : p.emit s = (fun i => cost (c + d*i)) := by
    simp [p, s, track, read_count]
  rw [← g] at formula moment
  have escape := p.escape route formula.pos
  unfold run
  rw [kernel_eq l up cut w d left cost route drawFirst hw]
  refine ⟨escape, out ▸ report (emit := p.emit) formula escape (p.follows route), ?_⟩
  change Atomic.probe (Integrated.value (p.body route) s) (fun n => some (n : ℝ)) = _
  rw [Integrated.of_increasing escape
    (Integrated.passage (emit := p.emit) K formula.bound (p.follows route))]
  apply ((p.follows route fun n => (n : ℝ)).stages s K formula.bound).total
  rw [out]
  exact moment

theorem counter_sum (x : ℚ) (c d : ℕ) {K off : ℕ} {weight : ℕ → ℝ} {avg : ℝ}
    (formula : Display x K off weight avg) :
    HasSum (fun i => exitAt K i x * ((c+d*i : ℕ) : ℝ)) (c + d * avg) := by
  rw [← formula.mean_eq]
  simpa only [Nat.cast_add, Nat.cast_mul] using exit_affine K x c d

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

#qsym_check_axioms Layout.counter_sum
#qsym_check_axioms Layout.atDistance
#qsym_check_axioms Solution.transport
#qsym_check_axioms Solution.expectation
#qsym_check_axioms one
#qsym_check_axioms two
#qsym_check_axioms many
end QSym.Distribution.UniformExit
