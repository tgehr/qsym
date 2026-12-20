import QSym.CellWrite

/-! Ordered products for forward writes. A partial factor is evaluated only
when the corresponding position is visited. The checked product additionally
keeps the source's failure markers and short-circuit behavior. -/
noncomputable section
namespace QSym.Distribution.IndependentProduct

variable {α β : Type}

section
variable (n : ℕ) (d : ℕ → Option (D α))

def cellProduct : Option (D (PointRow α)) :=
  independent n (fun i => (d i).getD .invalid) cellRow

theorem cell_product_bind (seed : ℕ → Option α)
    {F : BinaryWalk.Body (PointState α) β} {k : PointRow α → Option (D β)}
    (finish : ∀ g (xs : List α), xs.length = n →
      (F g).bind (· (cellState n seed xs)) = k (cellRow xs))
    (step : ∀ g (xs : List α), xs.length < n →
      (F g).bind (· (cellState n seed xs)) = bindValue (d xs.length)
        (some fun x => g (cellState n seed (xs ++ [x])))) :
    ((Atomic.functionValue (some F)).bind (fun f => (some (cellState n seed [])).bind f)) =
      bindValue (cellProduct n d) (some k) := by
  refine prefix_bind n (fun i => (d i).getD .invalid) (cellState n seed) cellRow finish ?_
  intro g xs h
  rw [step g xs h]
  dsimp only
  cases d xs.length <;> rfl

private theorem present {m : Option (D α)} (h : massValue m = some 1) :
    some (m.getD .invalid) = m := by
  cases m with
  | none => contradiction
  | some _ => rfl

theorem cell_product_mass (unit : ∀ i < n, massValue (d i) = some 1) :
    massValue (cellProduct n d) = some 1 := by
  refine independent_mass n (fun i => (d i).getD .invalid) cellRow ?_
  intro i hi
  rw [present (unit i hi)]
  exact unit i hi

theorem cell_product_moment (score : α → ℝ) (unit : ∀ i < n, massValue (d i) = some 1)
    (i : Fin n) {value : ℝ} (one : RawIntegral (d i) score value) :
    RawIntegral (cellProduct n d) (pointAt score i) value := by
  refine independent_coordinate n (fun j => (d j).getD .invalid) cellRow i _ score _ ?_ ?_ ?_
  · intro j hj
    rw [present (unit j hj)]
    exact unit j hj
  · intro xs x _ hx
    change (xs[i.val]?.map score).getD 0 = _
    rw [hx]
    rfl
  · rw [present (unit i i.isLt)]
    exact one

end

/-- Consume a single checked result. An undefined mass test stays undefined.
A zero marker bypasses the continuation, including all later cells. -/
def cellChecked (d : Option (D (D α))) (k : α → Option (D (D β))) : Option (D (D β)) :=
  bindValue d (some fun m =>
    Binding.conditionalValue (Value.not (Value.nonzero (massValue (some m))))
      (some (.dirac .zero)) (bindValue (some m) (some k)))

variable (n : ℕ) (d : ℕ → Option (D (D α)))

def checkedExtend (k : PointRow α → Option (D (D β))) : ℕ → List α → Option (D (D β))
  | 0, xs => k (cellRow xs)
  | r+1, xs => cellChecked (d xs.length) (fun x => checkedExtend k r (xs ++ [x]))

def checkedRows (k : PointRow α → Option (D (D β))) : Option (D (D β)) :=
  checkedExtend d k n []

theorem cell_checked_bind (seed : ℕ → Option α)
    {F : BinaryWalk.Body (PointState α) (D β)} {k : PointRow α → Option (D (D β))}
    (finish : ∀ g (xs : List α), xs.length = n →
      (F g).bind (· (cellState n seed xs)) = k (cellRow xs))
    (step : ∀ g (xs : List α), xs.length < n →
      (F g).bind (· (cellState n seed xs)) = cellChecked (d xs.length)
        (fun x => g (cellState n seed (xs ++ [x])))) :
    ((Atomic.functionValue (some F)).bind (fun f => (some (cellState n seed [])).bind f)) =
      checkedRows n d k := by
  let rank (xs : List α) := n - xs.length
  let value (xs : List α) := checkedExtend d k (rank xs) xs
  suffices ∀ xs, xs.length ≤ n →
      ((Atomic.functionValue (some F)).bind (fun f => (some (cellState n seed xs)).bind f)) =
        value xs by
    simpa only [value, rank, List.length_nil, Nat.sub_zero, checkedRows] using this [] (by simp)
  refine ranked_kernel F (cellState n seed) rank (fun xs => xs.length ≤ n) value ?_
  intro g xs live recur
  rcases eq_or_lt_of_le live with h|h
  · rw [finish g xs h]
    simp only [value, rank, h, Nat.sub_self, checkedExtend]
  · rw [step g xs h]
    unfold value
    rw [show rank xs = n - xs.length - 1 + 1 by unfold rank; omega, checkedExtend]
    apply congrArg (cellChecked (d xs.length))
    funext x
    rw [recur _ (by simp; omega) (by simp [rank]; omega)]
    simp [value, rank, Nat.sub_sub]

#qsym_check_axioms cell_product_bind
#qsym_check_axioms cell_product_mass
#qsym_check_axioms cell_product_moment
#qsym_check_axioms cell_checked_bind

end QSym.Distribution.IndependentProduct
