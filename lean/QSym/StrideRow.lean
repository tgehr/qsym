import QSym.ConsumingRow

/-! Count a bit row with a fixed drift and an arbitrary jump. Consumers
prove just their fold, independently of how the row was constructed. -/
noncomputable section
namespace QSym.Distribution.Automaton.Stride
open IndependentProduct BinaryWalk Tensor

abbrev Consumer := D Row → Option (D (D ℕ))

abbrev Reads (n s a b : ℕ) (f : Consumer) :=
  ∀ xs : List Bool, xs.length = n →
    f (.dirac (row xs)) =
      some (.dirac (.dirac (walkValue 1 a n (xs.foldl (walkStep false 1 b) s))))

def result (n s a b : ℕ) :=
  chooseAtoms n (fun _ => (1/2)^n) (fun k => walkValue 1 a n (s+b*k))

theorem law {n s a b : ℕ} {d : Option (D (D Row))} {f : Consumer}
    (draw : d = sampled n (1/2) (1/2) row) (h : Reads n s a b f) :
    BinaryWalk.Marked 0 (bindValue d (some f)) (result n s a b) := by
  apply markedChoose
  exact report_marked
    (walk_law n (1/2) (1/2) s 1 a b false (by norm_num) (count_half s b n))
    (by norm_num) (image_rows n (1/2) (1/2) _ draw h)

theorem mean (n s a b : ℕ) {d : Option (D (D ℕ))}
    (h : BinaryWalk.Marked 0 d (result n s a b)) (hz : (0:ℝ) = 0) :
    ConditionalMean (bindValue d (some some)) (fun x => (x : ℝ))
      ((s:ℝ) + ((a:ℝ)+(b:ℝ)*(1/2))*n) := by
  refine BinaryWalk.projectedMean h hz ?_
  rw [result, pair_chooseAtoms]
  simp only [walkValue_eq]
  rw [← count_half s b n (fun x => ((shift 1 a n + x : ℕ) : ℝ)), shift_mean_one]

def accumulated (n s b : ℕ) := consume (β := ℕ) n s
  (fun t bit k =>
    bindValue ((Value.mask (some bit) (some b)).bind fun y =>
      diracValue (diracValue (Functions.addN.apply (some t) (some y))))
      (some fun v => StagedRow.check v k))
  (fun t => diracValue (diracValue (some t)))

theorem accumulate (n s b : ℕ) : Reads n s 0 b (accumulated n s b) := by
  unfold Reads accumulated consume consumeBy consumeStep StagedRow.check diracValue
  qsym_verify_walk n s 1 0 b false

abbrev ReverseState := ℤ × ℕ × (Fin 1 → Row)

def advance (n a b : ℕ) (g : ReverseState → Option (D (D ℕ))) (st : ReverseState) :=
  let xs := st.2.2 0
  let f := xs.2 0
  let len := Functions.subN.apply (some xs.1) (some 1)
  Binding.conditionalValue (Functions.ltZ.apply (some st.1) (Functions.castNZ.apply (some n)))
    ((Functions.addN.apply (some st.2.1) (some a)).bind fun t =>
      Binding.conditionalValue (Functions.nonzeroN.apply (some xs.1))
        ((consValue (f 0) nilValue).bind fun bits =>
          (pairValue len (consValue (some fun j =>
            Binding.conditionalValue (Functions.ltN.apply (some j) len)
              ((Functions.addN.apply (some 1) (some j)).bind f) none) nilValue)).bind fun ys =>
            (Functions.addN.apply (some t) (Value.mask (some (bits 0)) (some b))).bind fun next =>
              (pairValue (Functions.addZ.apply (some st.1) (some 1))
                (pairValue (some next) (consValue (some ys) nilValue))).bind g)
        (diracValue zeroValue))
    (diracValue (diracValue (some st.2.1)))

def reversed (n s a b : ℕ) (d : D Row) : Option (D (D ℕ)) :=
  StagedRow.check d (fun xs =>
    bindValue ((Recursion.fixedValue (some fun prev => some fun i =>
      Binding.conditionalValue (Value.not (Functions.nonzeroZ.apply (Functions.castNZ.apply (some i))))
        (diracValue (some fun _ => zeroValue))
        (bindValue ((Functions.subN.apply (some i) (some 1)).bind prev)
          (some fun x => diracValue (some (advance n a b x)))))).bind
        (fun f => (Functions.addN.apply (some n) (some 1)).bind f))
      (some fun g => (pairValue (Functions.castNZ.apply (some 0))
        (pairValue (some s) (consValue (some xs) nilValue))).bind g))

theorem drift (n s a b : ℕ) : Reads n s a b (reversed n s a b) := by
  unfold Reads reversed advance StagedRow.check diracValue
  intro xs h
  qsym_loop_open
  refine scan_staged_eq xs (walkStep false 1 b) (walkValue 1 a n) (fun _ => false) s
    (splitStateRev xs (fun i x => x + a*i)) (by omega) rfl (by simp) ?_ ?_
  · intro g x hx
    qsym_loop_exit xs
    simp [walkValue_eq, shift_eq, h, add_comm]
  · intro g i bit x hx hi hb
    qsym_loop_advance xs i bit hi hb
    cases bit <;> norm_num [consSome, Option.map, Functions.addN, Functions.leN, Functions.ltN,
      Functions.nonzeroN, Functions.subN, Function1.apply, Function2.apply, walkStep,
      Binding.guardValue, Value.mask] <;> ring_nf

-- Strictly unpacking a pair requires both fields before either
-- destination can be used. The two projections then retain each
-- other's domain guard even when the bit is used more than once.
def sharedStep (packed : Bool) (n s : ℕ) (d : D Row) : Option (D (D ℕ)) :=
  StagedRow.check d (fun ys =>
    (Atomic.functionValue (some fun g => some fun st : ScanState ℕ =>
      let xs := st.2.1
      let f := xs.2 0
      let len := Functions.subN.apply (some xs.1) (some 1)
      let valid := Binding.memberValue (Binding.inputDomain (some f)) (some 0)
      let ok := Binding.definedValue (Value.mask (f 0) (some (1:ℕ)))
      let head := if packed then Binding.guardValue (Binding.definedValue len) (f 0) else f 0
      let bit := Value.mask head (some (1:ℕ))
      let tail := pairValue len (consValue (some fun j =>
        Binding.guardValue (Functions.ltN.apply (some j) len)
          ((Functions.addN.apply (some 1) (some j)).bind f)) nilValue)
      let rest := if packed then Binding.guardValue valid tail else tail
      Binding.conditionalValue (Functions.ltZ.apply (some st.1) (Functions.castNZ.apply (some n)))
        (Binding.conditionalValue (Functions.leN.apply (some 1) (some xs.1))
          (Binding.guardValue (Value.and (Value.and valid (Binding.definedValue len)) ok)
            (Binding.conditionalValue
              (Value.not (Value.nonzero (Binding.guardValue (Binding.definedValue bit) (some ((1:ℤ):ℝ)))))
              (diracValue zeroValue)
              ((pairValue (Functions.addZ.apply (some st.1) (some 1))
                (pairValue rest
                  (consValue (Functions.addN.apply (some (st.2.2 0)) (Functions.addN.apply bit bit)) nilValue))).bind g)))
          (diracValue zeroValue))
        (Binding.conditionalValue (Value.not (Functions.nonzeroZ.apply (Functions.castNZ.apply (some xs.1))))
          (diracValue (diracValue (some (st.2.2 0)))) (diracValue zeroValue)))).bind fun g =>
      (pairValue (Functions.castNZ.apply (some 0))
        (pairValue (some ys) (consValue (some s) nilValue))).bind g)

theorem sharedLaw (packed : Bool) (n s : ℕ) : Reads n s 0 2 (sharedStep packed n s) := by
  unfold Reads sharedStep StagedRow.check diracValue
  cases packed <;> qsym_verify_walk n s 1 0 2 false

#qsym_check_axioms sharedLaw

abbrev shared := sharedStep false
theorem twice (n s : ℕ) : Reads n s 0 2 (shared n s) := sharedLaw false n s

#qsym_check_axioms law
#qsym_check_axioms mean
#qsym_check_axioms accumulate
#qsym_check_axioms drift
#qsym_check_axioms twice
end QSym.Distribution.Automaton.Stride
