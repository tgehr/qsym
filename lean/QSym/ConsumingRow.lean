import QSym.AutomatonPath
import QSym.StagedRow
import QSym.AutomatonWalk
import QSym.ChooseSupport

noncomputable section
namespace QSym.Distribution.Automaton
open IndependentProduct BinaryWalk Tensor

variable {α β : Type}

abbrev ScanState (α : Type) := ℤ × Row × (Fin 1 → α)
abbrev ScanKernel (α β : Type) := ScanState α → Option (D (D β))

def consumeStep (more : ℤ → Option Bool)
    (step : α → Bool → (α → Option (D (D β))) → Option (D (D β)))
    (finish : α → Option (D (D β))) (g : ScanKernel α β) : ScanKernel α β := fun st =>
  let xs := st.2.1
  let f := xs.2 0
  let current := st.2.2 0
  let len := Functions.subN.apply (some xs.1) (some 1)
  Binding.conditionalValue (more st.1)
    (Binding.conditionalValue (Functions.nonzeroN.apply (some xs.1))
      ((consValue (f 0) nilValue).bind fun bits =>
        (pairValue len (consValue (some fun j =>
          Binding.conditionalValue (Functions.ltN.apply (some j) len)
            ((Functions.addN.apply (some 1) (some j)).bind f) none) nilValue)).bind fun ys =>
          step current (bits 0) fun x =>
            (pairValue (Functions.addZ.apply (some st.1) (some 1))
              (pairValue (some ys) (consValue (some x) nilValue))).bind g)
      (diracValue zeroValue))
    (Binding.conditionalValue (Value.not (Functions.nonzeroN.apply (some xs.1)))
      (finish current) (diracValue zeroValue))

def consumeBy (fuel : Option ℕ) (more : ℤ → Option Bool) (s : Option α)
    (step : α → Bool → (α → Option (D (D β))) → Option (D (D β)))
    (finish : α → Option (D (D β))) (d : D Row) : Option (D (D β)) :=
  Binding.conditionalValue (Value.not (Value.nonzero (massValue (some d))))
    (diracValue zeroValue)
    (bindValue (some d) (some fun xs =>
      bindValue ((Recursion.fixedValue (some fun prev => some fun i =>
        Binding.conditionalValue (Value.not (Functions.nonzeroZ.apply (Functions.castNZ.apply (some i))))
          (diracValue (some fun _ => zeroValue))
          (bindValue ((Functions.subN.apply (some i) (some 1)).bind prev)
            (some fun x => diracValue (some (consumeStep more step finish x)))))).bind
          (fun f => fuel.bind f))
        (some fun g => (pairValue (Functions.castNZ.apply (some 0))
          (pairValue (some xs) (consValue s nilValue))).bind g)))


def consume {β : Type} (n : ℕ) (s : α) :=
  @consumeBy α β (Functions.addN.apply (some n) (some 1))
    (fun i => Functions.ltZ.apply (some i) (Functions.castNZ.apply (some n))) (some s)

def consumeCountRow (n s : ℕ) := consume (β := ℕ) n s
  (fun t bit k => (Functions.addN.apply (some t) (Value.mask (some bit) (some 1))).bind k)
  (fun t => diracValue (diracValue (some t)))

theorem consumeCount (n s : ℕ) :
    ∀ xs : List Bool, xs.length = n →
      consumeCountRow n s (.dirac (row xs)) =
        some (.dirac (.dirac (walkValue 1 0 n (xs.foldl (walkStep false 1 1) s)))) := by
  unfold consumeCountRow consume consumeBy consumeStep diracValue
  qsym_verify_walk n s 1 0 1 false

#qsym_check_axioms consumeCount

def countFair (n s : ℕ) := chooseAtoms n (fun _ => (1/2)^n) (fun k => s+1*k)

theorem stagedFair (n : ℕ) :
    StagedRow.sampledBits n (1/2) (1/2) = sampled n (1/2) (1/2) row := by
  simpa using StagedRow.draw n (1/2) (1/2) (by norm_num)

theorem countLaw (n s : ℕ) {d : Option (D (D Row))}
    (draw : d = sampled n (1/2) (1/2) row) :
    BinaryWalk.Marked 0 (bindValue d (some (consumeCountRow n s))) (countFair n s) := by
  apply markedChoose
  exact report_marked
    (walk_law n (1/2) (1/2) s 1 0 1 false (by norm_num) (count_half s 1 n))
    (by norm_num) (image_rows n (1/2) (1/2) _ draw (consumeCount n s))

/-- Literal bounds may normalize the strict guard to an inclusive upper endpoint. -/
def literalCount (n s : ℕ) := consumeBy (some (n+1))
  (fun i => Functions.leZ.apply (some i) (some ((n:ℤ)-1))) (some s)
  (fun t bit k => (Functions.addN.apply (some t) (Value.mask (some bit) (some 1))).bind k)
  (fun t => diracValue (diracValue (some t)))

theorem literalCountLaw (n s : ℕ) {d : Option (D (D Row))}
    (draw : d = sampled n (1/2) (1/2) row) :
    BinaryWalk.Marked 0 (bindValue d (some (literalCount n s))) (countFair n s) := by
  have bound : (fun i => Functions.leZ.apply (some i) (some ((n:ℤ)-1))) =
      (fun i => Functions.ltZ.apply (some i) (Functions.castNZ.apply (some n))) := by
    funext i
    simp [Functions.leZ, Functions.ltZ, Function2.apply, Functions.castNZ, Function1.apply]
    omega
  rw [literalCount, bound, ← StagedRow.successor]
  exact countLaw n s draw

theorem countMean (n s : ℕ) {d : Option (D (D ℕ))}
    (law : BinaryWalk.Marked 0 d (countFair n s)) (hz : (0:ℝ) = 0) :
    ConditionalMean (bindValue d (some some)) (fun x => (x : ℝ)) ((s:ℝ) + 1*(1/2)*n) := by
  refine BinaryWalk.projectedMean law hz ?_
  rw [countFair, pair_chooseAtoms, ← count_half, mean_one]
  norm_num

#qsym_check_axioms literalCountLaw
#qsym_check_axioms countLaw
#qsym_check_axioms countMean
end QSym.Distribution.Automaton

namespace QSym.Distribution.IndependentProduct
open Tensor

def checkedAppend (xs : Row) (bit : Bool) : Option (D (D Row)) :=
  let len := Functions.addN.apply (some xs.1) (some 1)
  let cells := fun j =>
    let i := Functions.subN.apply (some j) (some xs.1)
    Binding.guardValue (Functions.ltN.apply (some j) len)
      (Value.or (Value.and (Functions.ltN.apply (some j) (some xs.1)) (xs.2 0 j))
        (Value.and (Functions.leN.apply (some xs.1) (some j))
           (Binding.guardValue (Value.not (Functions.nonzeroN.apply i))
             (getValue (consValue (some bit) nilValue) i))))
  diracValue (diracValue (pairValue len (consValue (some cells) nilValue)))

def appendStep (q p : ℚ) : BinaryWalk.Body ℕ (D Row) := fun prev => some fun n =>
  let i := Functions.castNZ.apply (some n)
  let z := Functions.castNZ.apply (some 0)
  let k := Functions.subN.apply (some n) (some 1)
  let copy := fun d => StagedRow.check d (fun xs : Row => some (.dirac (.dirac xs)))
  bindValue (Binding.conditionalValue
    (Value.not (Functions.nonzeroZ.apply (Functions.addZ.apply i z)))
    (Binding.conditionalValue
       (Value.not (Functions.nonzeroZ.apply (Functions.addZ.apply z (Functions.mulZ.apply (some (-1)) i))))
       (some (.dirac (.dirac (row [])))) (some (.dirac .zero)))
    (bindValue (Binding.guardValue (Binding.definedValue k)
      (bindValue (k.bind prev) (some fun d => StagedRow.check d (fun xs =>
        addValue (scaleValue (some q) (checkedAppend xs false))
                 (scaleValue (some p) (checkedAppend xs true)))))) (some copy))) (some copy)

def appendBits (n : ℕ) (q p : ℚ) :=
  (Atomic.functionValue (some (appendStep q p))).bind (fun f => (some n).bind f)

theorem drawAppend (n : ℕ) (q p : ℚ) : appendBits n q p = sampled n q p row := by
  unfold appendBits appendStep StagedRow.check checkedAppend diracValue
  refine countdown_source n q p false true (fun xs => .dirac (row xs)) ?_ ?_
  qsym_countdown_source_steps

#qsym_check_axioms drawAppend

theorem appendFair (n : ℕ) : appendBits n (1/2) (1/2) = sampled n (1/2) (1/2) row := by
  simpa using drawAppend n (1/2) (1/2)

end QSym.Distribution.IndependentProduct
namespace QSym.Distribution.Automaton
open IndependentProduct

def pathMove (rev : Bool) (t : ℤ) (bit : Bool)
    (k : ℤ → Option (D (D Bool))) : Option (D (D Bool)) :=
  let draw := Binding.conditionalValue (some bit)
    (diracValue (diracValue (Functions.castNZ.apply (some 1))))
    (some (.dirac (.dirac (-1))))
  let shifted := bindValue draw (some fun delta => StagedRow.check delta (fun x =>
    diracValue (diracValue (if rev then Functions.addZ.apply (some x) (some t)
      else Functions.addZ.apply (some t) (some x)))))
  let next := if rev then bindValue shifted
    (some fun d => StagedRow.check d (fun x => some (.dirac (.dirac x)))) else shifted
  bindValue next (some fun d => StagedRow.check d (fun x =>
    (Functions.leZ.apply (some x) (some (-1))).bind fun stop =>
      Binding.conditionalValue (some stop) (some (.dirac (.dirac false))) (k x)))

def pathRow (n : ℕ) (rev : Bool) (accept : ℤ → Option (D (D Bool))) :=
  consumeBy (Functions.addN.apply (some n) (some 1))
    (fun i => Functions.ltZ.apply (some i) (Functions.castNZ.apply (some n)))
    (Functions.castNZ.apply (some 0)) (pathMove rev) accept

def pathTarget (k : ℕ) (t : ℤ) : Option (D (D Bool)) :=
  some (.dirac (.dirac (decide (t = (k:ℤ)))))

def pathZero (t : ℤ) :=
  diracValue (diracValue (Value.not (Functions.nonzeroZ.apply (some t))))

def pathScaled (a c t : ℤ) :=
  (Functions.mulZ.apply (some a) (some t)).bind fun x =>
    diracValue (diracValue (Value.not (Functions.nonzeroZ.apply (Functions.addZ.apply (some x) (some c)))))

theorem pathEq (n : ℕ) (rev : Bool) (k : ℕ) :
    ∀ xs : List Bool, xs.length = n →
      pathRow n rev (pathTarget k) (.dirac (row xs)) =
        some (.dirac (.dirac (Ballot.accept k (xs.foldl Ballot.step (some 0))))) := by
  unfold pathRow pathTarget consumeBy consumeStep pathMove StagedRow.check diracValue
  cases rev <;> qsym_verify_path 0 Ballot.step (Ballot.accept k) 0

def pathDistribution (p : ℝ) := some (two (1-p) p false true)

variable {d : Option (D (D Row))} {q p : ℝ}

theorem pathLaw (n : ℕ) (rev : Bool) (k : ℕ)
    (draw : d = sampled n q p row) (sum : q+p = 1) :
    Marked 0 (bindValue d (some (pathRow n rev (pathTarget k))))
      (pathDistribution (Ballot.probability n 0 k q p)) :=
  report_marked (Ballot.law n 0 k q p sum) sum (image_rows n q p _ draw (pathEq n rev k))

theorem zeroLaw (n : ℕ) (rev : Bool) (draw : d = sampled n (1/2) (1/2) row) :
    Marked 0 (bindValue d (some (pathRow n rev pathZero)))
      (pathDistribution (Ballot.balanced n (1/2) (1/2))) := by
  have eq : pathZero = pathTarget 0 := by
    funext t
    simp [pathZero, pathTarget, Value.not, Function1.apply, Functions.nonzeroZ, diracValue]
  rw [eq, ← Ballot.probability_balanced]
  exact pathLaw n rev 0 draw (by norm_num)

theorem scaledLaw (n : ℕ) (rev : Bool) (k : ℕ) (a c : ℤ)
    (nonzero : a ≠ 0) (root : a*(k:ℤ) + c = 0)
    (draw : d = sampled n (1/2) (1/2) row) :
    Marked 0 (bindValue d (some (pathRow n rev (pathScaled a c))))
      (pathDistribution (Ballot.probability n 0 k (1/2) (1/2))) := by
  have eq : pathScaled a c = pathTarget k := by
    funext t
    have test : a*t + c = 0 ↔ t = (k:ℤ) := by
      rw [show c = -(a*(k:ℤ)) from by omega, ← sub_eq_add_neg, ← mul_sub, mul_eq_zero]
      simp [nonzero, sub_eq_zero]
    simp [pathScaled, pathTarget, Value.not, Function1.apply, Function2.apply, Functions.nonzeroZ,
      Functions.addZ, Functions.mulZ, diracValue, test]
  rw [eq]
  exact pathLaw n rev k draw (by norm_num)

#qsym_check_axioms pathEq
#qsym_check_axioms zeroLaw
#qsym_check_axioms scaledLaw
end QSym.Distribution.Automaton

namespace QSym.Distribution.Automaton
open IndependentProduct

def streakStep (threshold increment reset t : ℕ) (bit : Bool)
    (k : ℕ → Option (D (D Bool))) :=
  bindValue (Binding.conditionalValue (some bit)
    ((Functions.addN.apply (some t) (some increment)).bind fun x => some (.dirac (.dirac x)))
    (some (.dirac (.dirac reset))))
    (some fun d => StagedRow.check d fun x =>
      (Functions.leN.apply (some threshold) (some x)).bind fun stop =>
        Binding.conditionalValue (some stop) (some (.dirac (.dirac true))) (k x))

def streakRow (n s threshold increment reset : ℕ) :=
  consume (β := Bool) n s (streakStep threshold increment reset) (fun _ => some (.dirac (.dirac false)))

def streakAdvance (increment reset t : ℕ) (bit : Bool) := if bit then t+increment else reset

variable {m : ℕ} (n s threshold increment reset : ℕ)
    (step : Fin m → Bool → Fin m) (accept : Fin m → Bool) (code : Fin m → ℕ) (start : Fin m)
    (initial : accept start = false) (seed : code start = s)
    (sink : ∀ i b, accept i = true → step i b = i)
    (move : ∀ i b, accept i = false →
      (accept (step i b) = decide (threshold ≤ streakAdvance increment reset (code i) b)) ∧
      (accept (step i b) = false → code (step i b) = streakAdvance increment reset (code i) b))

include initial seed sink move in
theorem streakEq :
    ∀ xs : List Bool, xs.length = n →
      streakRow n s threshold increment reset (.dirac (row xs)) =
        some (.dirac (.dirac (accept (xs.foldl step start)))) := by
  subst s
  unfold streakRow consume consumeBy consumeStep streakStep StagedRow.check diracValue
  intro xs h
  qsym_loop_open
  qsym_verify_loop xs step accept accept start (scanState code) (fun _ i => code i) initial sink
  · intro g i hi
    qsym_loop_exit xs
    rw [hi]
  · intro g i b j hj hi hb
    qsym_loop_advance xs i b hi hb
    obtain ⟨hit, next⟩ := move j b hj
    cases stop : accept (step j b)
    · rw [next stop]
      rw [stop] at hit
      have hlt := of_decide_eq_false hit.symm
      cases b <;>
        simp [streakAdvance, Option.map, integrate, BinaryWalk.point_bind, Functions.addN,
          Functions.leN, Function2.apply] at hlt ⊢
      all_goals intro hbad; omega
    · rw [stop] at hit
      have hge := of_decide_eq_true hit.symm
      cases b <;>
        simp [streakAdvance, Option.map, integrate, BinaryWalk.point_bind, Functions.addN,
          Functions.leN, Function2.apply] at hge ⊢
      all_goals simp [hge]

#qsym_check_axioms streakEq

include initial seed sink move in
theorem streakLaw {q p : ℝ} {d : Option (D (D Row))} {reported : Option (D Bool)}
    (draw : d = sampled n q p row) (sum : q+p = 1)
    (law : TotalEq (product n q p false true (fun xs => accept (xs.foldl step start))) reported) :
    Marked 0 (bindValue d (some (streakRow n s threshold increment reset))) reported :=
  report_marked law sum (image_rows n q p _ draw
    (streakEq n s threshold increment reset step accept code start initial seed sink move))

theorem ratioDraw {n : ℕ} {d : Option (D (D Row))} {q p : ℚ} (a b den : ℕ)
    (draw : d = sampled n q p row) (hq : q = a / (den : ℚ)) (hp : p = b / (den : ℚ)) :
    d = sampled n ((a:ℝ)/den) ((b:ℝ)/den) row := by
  simpa [hq, hp] using draw

#qsym_check_axioms streakLaw
#qsym_check_axioms ratioDraw
end QSym.Distribution.Automaton
