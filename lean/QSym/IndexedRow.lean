import QSym.ConsumingRow
/-! Indexed consumers scan a previously sampled row. Keep the indexing and
the update separate, so that alternative placements of a checked bind use
the same traversal proof. -/

noncomputable section
namespace QSym.Distribution.Automaton.Indexed
open IndependentProduct BinaryWalk Tensor

abbrev Update := Option Bool → Option Bool → Option Bool → Option ℕ → Option (D (D ℕ))

def run (n s : ℕ) (step : Update) (d : D Row) :=
  StagedRow.check d (fun xs =>
    (Atomic.functionValue (some fun g => some fun t : ℤ × (Fin 1 → ℕ) =>
      let i := Functions.floorN.apply (Functions.castQR.apply (Functions.castZQ.apply (some t.1)))
      let x := getValue (some t.2) (some 0)
      let lookup := getValue (some xs.2) (some 0)
      let valid := Binding.memberValue (Binding.inputDomain lookup) i
      Binding.conditionalValue (Functions.ltZ.apply (some t.1) (Functions.castNZ.apply (some n)))
        (bindValue (step (Functions.ltN.apply i (some xs.1)) valid
          (lookup.bind fun f => i.bind f) x) (some fun v => StagedRow.check v (fun next =>
            (pairValue (Functions.addZ.apply (some t.1) (some 1))
              (consValue (some next) nilValue)).bind g)))
        (diracValue (diracValue x)))).bind fun f =>
          (pairValue (Functions.castNZ.apply (some 0)) (consValue (some s) nilValue)).bind f)

def Valid (step : Update) (m b : ℕ) :=
  ∀ x bit, step (some true) (some true) (some bit) (some x) =
    some (.dirac (.dirac (walkStep false m b x bit)))

theorem verify (n s m b : ℕ) (step : Update) (ok : Valid step m b) :
    ∀ xs : List Bool, xs.length = n →
      run n s step (.dirac (row xs)) =
        some (.dirac (.dirac (walkValue m 0 n (xs.foldl (walkStep false m b) s)))) := by
  intro xs h
  unfold run StagedRow.check diracValue
  qsym_loop_open
  qsym_verify_loop xs (walkStep false m b) (walkValue m 0 n) (fun _ => false) s
    (walkState m 0) (walkValue m 0) rfl (by simp)
  · intro g x hx
    qsym_loop_exit xs
    rfl
  · intro g i bit x hx hi hb
    qsym_loop_advance xs i bit hi hb
    rw [ok]
    simp [integrate, BinaryWalk.point_bind, walkValue]

#qsym_check_axioms verify

def checked (present : Option Bool) (value : Option ℕ) :=
  Binding.guardValue present
    (Binding.conditionalValue (Value.not (Value.nonzero (Binding.guardValue present (some ((1:ℤ):ℝ)))))
      (diracValue zeroValue)
      (Binding.guardValue present (diracValue (diracValue value))))

def scale (m : ℕ) (x : Option ℕ) : Option ℕ :=
  if m = 1 then x else Functions.mulN.apply (some m) x

def direct (m b : ℕ) : Update := fun inside present bit x =>
  Binding.conditionalValue inside
    (checked present (Functions.addN.apply (scale m x) (Value.mask bit (some b))))
    (diracValue zeroValue)

def bound (m b : ℕ) : Update := fun inside present bit x =>
  bindValue (Binding.conditionalValue inside
    (bindValue (checked present (Value.mask bit (some b)))
      (some fun d => StagedRow.check d (fun y =>
        diracValue (diracValue (Functions.addN.apply (scale m x) (some y))))))
    (diracValue zeroValue))
    (some fun d => StagedRow.check d (fun y => diracValue (diracValue (some y))))

private theorem scaled (m x : ℕ) : scale m (some x) = some (m*x) := by
  by_cases h : m = 1 <;> simp [scale,h,Functions.mulN,Function2.apply]

theorem inlineUpdate (m b : ℕ) : Valid (direct m b) m b := by
  intro x bit
  cases bit <;> simp [direct,checked,scaled,Binding.conditionalValue,Binding.guardValue,
    Value.not,Value.mask,Value.nonzero,walkStep,addLength,diracValue]

theorem boundUpdate (m b : ℕ) : Valid (bound m b) m b := by
  intro x bit
  cases bit <;> simp [bound,checked,scaled,Binding.conditionalValue,Binding.guardValue,
    Value.not,Value.mask,Value.nonzero,walkStep,addLength,diracValue,bindValue,StagedRow.check,
    massValue,integrate,Distribution.bind]

theorem fractions (n a c d : ℕ) (hs : (a:ℚ)/d + c/d = 1) :
    StagedRow.sampledBits n ((a:ℚ)/d) (c/d) =
      sampled n (1-(c:ℝ)/d) (c/d) row := by
  rw [StagedRow.draw _ _ _ hs]
  push_cast
  have h := congrArg (fun q : ℚ => (q:ℝ)) (eq_sub_of_add_eq hs)
  push_cast at h
  rw [h]

theorem fair (n : ℕ) :
    StagedRow.sampledBits n (1/2) (1/2) = sampled n (1-(1/2)) (1/2) row := by
  simpa only [show (1-1/2:ℝ) = 1/2 by norm_num] using stagedFair n

variable {n s m b : ℕ} {p : ℝ} {d : Option (D (D Row))} {step : Update}
  {N : ℕ} {w : ℕ → ℝ} {v : ℕ → ℕ}
  (weights : ∀ t, moments s m b p n t = ∑ k ∈ Finset.range N, w k * t (v k))

theorem law (n s m b : ℕ) (p : ℝ)
    (draw : d = sampled n (1-p) p row) (ok : Valid step m b)
    (hw : ∀ t, moments s m b p n t = ∑ k ∈ Finset.range N, w k * t (v k)) :
    BinaryWalk.Marked 0 (bindValue d (some (run n s step))) (atoms N w v) :=
  report_marked
    (walk_law n (1-p) p s m 0 b false (sub_add_cancel _ _) hw)
    (sub_add_cancel _ _) (image_rows n (1-p) p _ draw (verify n s m b step ok))

include weights in
theorem mean {a : Option (D (D ℕ))} {y : ℝ} (h : BinaryWalk.Marked 0 a (atoms N w v))
    (hy : moments s m b p n (fun x => (x:ℝ)) = y) (hz : (0:ℝ) = 0) :
    ConditionalMean (bindValue a (some some)) (fun x => (x:ℝ)) y := by
  refine BinaryWalk.projectedMean h hz ?_
  rw [pair_atoms, ← weights, hy]

#qsym_check_axioms law
#qsym_check_axioms mean
end QSym.Distribution.Automaton.Indexed
