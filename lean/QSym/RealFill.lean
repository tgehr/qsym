import QSym.CellWrite
import QSym.FillExit
import QSym.UniformProduct
import QSym.RowBind

/-! Forward writes into a real array. The initialized cells remain available
until overwritten. The loop can have an arbitrary partial exit kernel. -/
noncomputable section
namespace QSym.Distribution.IndependentProduct

def realFillLookup (n : ℕ) (seed : ℝ) (xs : List ℝ) (i : ℕ) : Option ℝ :=
  if i < n then xs[i]?.orElse (fun _ => some seed) else none

def realFillRow (n : ℕ) (seed : ℝ) (xs : List ℝ) : RealRow :=
  (n, Fin.cases (motive := fun _ : Fin 1 => ℕ → Option ℝ) (realFillLookup n seed xs) Fin.elim0)

theorem real_fill_init (n : ℕ) (seed : ℝ) (f : ℕ → Option ℝ)
    (start : ∀ i, f i = realFillLookup n seed [] i) :
    ((0:ℤ), ![((n, ![f]) : RealRow)]) =
      (0, ![realFillRow n seed []]) := by
  rw [funext start]
  rfl

theorem real_fill_done (n : ℕ) (seed : ℝ) (xs : List ℝ) (h : xs.length = n) :
    realFillLookup n seed xs = fun i => xs[i]? := by
  subst n
  funext i
  by_cases hi : i < xs.length
  · simp [realFillLookup, hi, List.getElem?_eq_getElem hi]
  · simp [realFillLookup, hi, List.getElem?_eq_none (Nat.le_of_not_gt hi)]

theorem real_fill_mask (b : Bool) (x : ℝ) :
    some (bif b then x else 0) = Value.mask (some b) (some x) := by cases b <;> rfl

theorem real_fill_put (n : ℕ) (seed : ℝ) (xs : List ℝ) (h : xs.length < n)
    (x : ℝ) (i : ℕ) :
    (if i < n then Value.add (some (bif decide (i = xs.length) then x else 0))
      (Value.mask (some (!decide (i = xs.length))) (realFillLookup n seed xs i))
    else none) = realFillLookup n seed (xs ++ [x]) i := by
  rcases lt_trichotomy i xs.length with hi|hi|hi
  · simp [realFillLookup, lt_trans hi h, ne_of_lt hi, List.getElem?_append_left hi,
       Value.mask, Value.add_zero_left]
  · subst i
    simp [realFillLookup, h, List.getElem?_append, Value.mask, Value.add]
  · by_cases hin : i < n <;>
      simp [realFillLookup, hin, ne_of_gt hi, List.getElem?_eq_none (Nat.le_of_lt hi),
        List.getElem?_eq_none (show (xs ++ [x]).length ≤ i by simp; omega),
        Value.mask, Value.add_zero_left]

/-- Every successor appends its sample before the next recursive call.
The rank argument is pointwise in that sample, with no support or
integrability assumption on the remaining computation. -/
theorem real_fill_bind {S β : Type} (n : ℕ) (d : ℕ → D ℝ) (σ : List ℝ → S)
    {F : BinaryWalk.Body S β} {k : RealRow → Option (D β)}
    {init : S} (start : init = σ [])
    (finish : ∀ g (xs : List ℝ), xs.length = n →
      (F g).bind (· (σ xs)) = k (realRow xs))
    (step : ∀ g (xs : List ℝ), xs.length < n →
      (F g).bind (· (σ xs)) = bind (d xs.length) (fun x => g (σ (xs ++ [x])))) :
    ((Atomic.functionValue (some F)).bind (· init)) =
      bindValue (independent n d realRow) (some k) := by
  subst init
  exact prefix_bind n d σ realRow finish step

#qsym_check_axioms real_fill_bind

macro "qsym_real_fill_direct " n:term:max lo:term:max hi:term:max seed:term:max : tactic => `(tactic| (
  try qsym_indexed_expression
  try simp (disch := positivity) only [addLength, mulLength, powLength, divLength]
  try simp only [initial, Tensor.pairValue, Tensor.nilValue,
    consSome, Option.map_some, Option.some_bind]
  refine real_fill_bind $n (fun i => realFactor (Uniform.pdf ($lo i) ($hi i)))
    (fun xs => ((xs.length : ℤ), Fin.cases (motive := fun _ : Fin 1 => RealRow)
      (realFillRow $n $seed xs) Fin.elim0)) ?_ ?_ ?_
  · refine real_fill_init $n $seed _ ?_
    intro i
    -- An earlier cell step may already have exposed this empty prefix.
    norm_num [realFillLookup, cellLookup, Binding.guardValue, Function2.apply, Functions.ltN,
      Functions.leN, Value.mask, Function1.apply, Functions.castNZ, Functions.castZQ, Functions.castQR]
    -- A guarded integer or rational initializer exposes its cast only
    -- after the lookup has been split on the array bound.
    all_goals split_ifs <;> first
      | rfl
      | omega
      | norm_num [Function1.apply, Functions.castNZ, Functions.castZQ, Functions.castQR] <;> try ring_nf
  all_goals
    intro g xs h
    try simp only [StepSource.cast_mask_rational]
    norm_num [realFillRow, Binding.guardValue, diracValue, consSome, Tensor.getValue,
      Tensor.nilValue, Tensor.pairValue, Value.mask_false, Function1.apply, Function2.apply,
      Functions.floorN, Functions.castNZ, Functions.castZQ, Functions.castQR, Functions.addZ,
      Functions.mulZ, Functions.ltN, Functions.leN, Functions.subN, Functions.addN,
      Functions.mulN, Binding.conditionalValue, Value.not, Functions.nonzeroZ,
      Functions.ltZ, Functions.leZ, h, max_eq_right, Nat.cast_nonneg, add_neg_eq_zero]
  -- A cast of a successor bound can be distributed over the addition.
  -- Discharge its signed comparison from the natural prefix length.
  all_goals try simp (disch := omega) only [if_pos, if_neg]
  try swap
  · refine (real_bind (Uniform.pdf ($lo xs.length) ($hi xs.length)) ?_).trans ?_
    · qsym_uniform_weight ($lo xs.length) ($hi xs.length)
      all_goals norm_num [Value.inv, Value.add, Value.mul, add_right_comm]
    apply congrArg (Distribution.bind _)
    funext x
    rw [← funext (real_fill_put _ _ _ h x)] <;>
      first | rfl | (simp only [real_fill_mask] <;> rfl)
  try simp only [realRow, h, real_fill_done _ _ _ h]
))

-- A Boolean seed is promoted to a real cell by masking the real unit.
macro "qsym_real_fill " n:term:max lo:term:max hi:term:max seed:term:max : tactic => `(tactic| (
  qsym_real_fill_direct $n $lo $hi (bif $seed then (1 : ℝ) else 0)
))

end QSym.Distribution.IndependentProduct
