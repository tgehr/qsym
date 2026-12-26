import QSym.BinaryWalk

/-! A checked path forwards a real parameter unchanged while its natural
argument descends by a shifted quotient. Admissibility of a flip is tested
only on levels actually visited. -/
noncomputable section
namespace QSym.Distribution.BinaryWalk.ShiftedTrials

def checkedBind {α β : Type} (d : Option (D (D α)))
    (f : α → Option (D (D β))) : Option (D (D β)) :=
  bindValue d (some fun x =>
    Binding.conditionalValue (Value.not (Value.nonzero (massValue (some x))))
      (some (.dirac .zero)) (bindValue (some x) (some f)))

def castNat (n : ℕ) : Option ℝ :=
  Functions.castQR.apply (Functions.castZQ.apply (Functions.castNZ.apply (some n)))

def toss (p : Option ℝ) : Option (D (D Bool)) :=
  Binding.conditionalValue (Value.and (Value.le (castNat 0) p) (Value.le p (castNat 1)))
    (addValue
      (scaleValue (Value.add (some ((1:ℤ):ℝ)) (Value.mul (some ((-1:ℤ):ℝ)) p))
        (some (.dirac (.dirac false))))
      (scaleValue p (some (.dirac (.dirac true)))))
    (some (.dirac .zero))

abbrev State := ℕ × (Fin 1 → ℝ)

def next (b r : ℕ) (left : Bool) (i : ℕ) : Option ℕ :=
  let a := if left then Functions.addN.apply (some r) (some i)
    else Functions.addN.apply (some i) (some r)
  Functions.divN.apply a (some b)

def state (n : ℕ) (p : ℝ) : State := (n, Fin.cases p Fin.elim0)

def step (b k r s j : ℕ) (left : Bool) : Body State (D ℕ) :=
  fun g => some fun v =>
    let p := Tensor.getValue (some v.2) (some 0)
    Binding.conditionalValue (Functions.ltN.apply (some v.1) (some k))
      (some (.dirac (.dirac s)))
      (checkedBind ((Tensor.pairValue (next b r left v.1)
        (Tensor.consValue p Tensor.nilValue)).bind g) fun x =>
        checkedBind (toss p) fun bit =>
          diracValue (diracValue (Functions.addN.apply (some x) (Value.mask (some bit) (some j)))))

def run (b k r s j : ℕ) (left : Bool) (n : ℕ) (p : ℝ) : Option (D (D ℕ)) :=
  (Atomic.functionValue (some (step b k r s j left))).bind fun f => f (state n p)

def counts (n s j : ℕ) (p : ℝ) :=
  atoms (n+1) (fun i => (n.choose i : ℝ) * p^i * (1-p)^(n-i)) (fun i => s+j*i)

theorem law (b k r s j : ℕ) (left : Bool) (n : ℕ) (p : ℝ)
    (hb : 1 < b) (hr : r < (b-1)*k) :
    Marked (if n < k ∨ 0 ≤ p ∧ p ≤ 1 then 0 else 1)
      (run b k r s j left n p)
      (if n < k ∨ 0 ≤ p ∧ p ≤ 1 then
        counts (DivideConquer.shiftedDepth b k r n) s j p else zeroValue) := by
  let a := DivideConquer.shiftPlan b k r hb hr
  unfold run counts
  refine checkedAlong a s 1 j p n (fun i => state i p) (a.height n) rfl
    (F := step b k r s j left) (count s j p _) ?_ ?_
  · intro i hi g
    simp [step, state, Functions.ltN, Function2.apply, hi, Binding.conditionalValue]
  intro i hi
  have hnext : next b r left i = some ((i+r)/b) := by
    cases left <;>
      simp [next, Function2.apply, Functions.addN, Functions.divN, Nat.add_comm,
        show b ≠ 0 by omega] <;> rfl
  refine ⟨_, by
    intro g
    simp [step, state, Functions.ltN, Function2.apply, Nat.not_lt.mpr hi, Binding.conditionalValue,
      Tensor.getValue, Tensor.pairValue, Tensor.consValue, Tensor.nilValue, hnext, checkedBind,
      a, DivideConquer.shiftPlan, toss, castNat, Function1.apply, Functions.castQR,
      Functions.castZQ, Functions.castNZ, Functions.addN, diracValue, Value.mask,
      massValue, integrate, Value.nonzero, Value.not]
    rfl, ?_⟩
  qsym_checked_points 1 j p (a.height (a.next i))

#qsym_check_axioms law

theorem mean (b k r s j n : ℕ) (p : ℝ) {d : Option (D (D ℕ))}
    (h : Marked (if n < k ∨ 0 ≤ p ∧ p ≤ 1 then 0 else 1) d
      (if n < k ∨ 0 ≤ p ∧ p ≤ 1 then
        counts (DivideConquer.shiftedDepth b k r n) s j p else zeroValue))
    (hz : (if n < k ∨ 0 ≤ p ∧ p ≤ 1 then 0 else 1 : ℝ) = 0) :
    ConditionalMean (bindValue d (some some)) (fun x => (x:ℝ))
      ((s:ℝ)+j*p*(DivideConquer.shiftedDepth b k r n)) := by
  apply projectedMean h hz
  split_ifs at hz ⊢
  · rw [counts, pair_atoms, ← count s j p, mean_one]
  · exact absurd hz one_ne_zero

#qsym_check_axioms mean
end QSym.Distribution.BinaryWalk.ShiftedTrials
