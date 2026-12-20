import QSym.FillExit
import QSym.RowBind

/-! A deterministic array fill has just one reachable prefix at each
position. A ranked kernel can pass the completed row directly to any
subsequent computation. -/
noncomputable section
namespace QSym.Distribution.IndependentProduct

/-- Only the sequence of reachable states and its exit matter. A
continuation can launch another kernel and need not be total. -/
theorem point_bind {S α β : Type} (n : ℕ) (σ : ℕ → S) (out : α)
    {F : BinaryWalk.Body S β} {k : α → Option (D β)}
    (finish : ∀ g, (F g).bind (· (σ n)) = k out)
    (advance : ∀ g i, i < n → (F g).bind (· (σ i)) = g (σ (i+1))) :
    ((Atomic.functionValue (some F)).bind (fun g => (some (σ 0)).bind g)) =
      bindValue (some (.dirac out)) (some k) := by
  refine ranked_kernel F σ (fun i => n-i) (fun i => i ≤ n) (fun _ => k out) ?_ 0 (Nat.zero_le _)
  intro g i hi recur
  rcases hi.eq_or_lt with rfl|h
  · exact finish g
  · exact (advance g i h).trans (recur (i+1) h (by change n - (i+1) < n-i; omega))

/-- The expression constructing the initial row may use a different
encoding of tuples or finite vectors from the displayed result. -/
theorem point_bind_init {S α β : Type} (n : ℕ) (σ : ℕ → S) (out : α)
    {F : BinaryWalk.Body S β} {k : α → Option (D β)} {initial : Option S}
    (init : initial = some (σ 0))
    (finish : ∀ g, (F g).bind (· (σ n)) = k out)
    (advance : ∀ g i, i < n → (F g).bind (· (σ i)) = g (σ (i+1))) :
    ((Atomic.functionValue (some F)).bind (fun g => initial.bind g)) =
      bindValue (some (.dirac out)) (some k) := by
  rw [init]
  exact point_bind n σ out finish advance

theorem point_cons {α : Type} {m : ℕ} (x : α) (xs : Fin m → α) :
    Matrix.vecCons x xs = Fin.cases (motive := fun _ : Fin (m+1) => α) x xs := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp

theorem point_empty {α : Type} : (Matrix.vecEmpty : Fin 0 → α) = Fin.elim0 := by
  funext i
  exact Fin.elim0 i

abbrev PointRow (α : Type) := ℕ × (Fin 1 → ℕ → Option α)
abbrev PointState (α : Type) := ℤ × (Fin 1 → PointRow α)

section
variable {α : Type} (n : ℕ) (f : ℕ → α) (seed : α)

def pointRow : PointRow α :=
  (n, Fin.cases (motive := fun _ : Fin 1 => ℕ → Option α)
    (fun i => if i < n then some (f i) else none) Fin.elim0)

def pointLookup (k i : ℕ) : Option α :=
  if i < n then some (if i < k then f i else seed) else none

def pointState (k : ℕ) : PointState α :=
  (k, Fin.cases (motive := fun _ : Fin 1 => PointRow α)
    (n, Fin.cases (motive := fun _ : Fin 1 => ℕ → Option α)
      (pointLookup n f seed k) Fin.elim0) Fin.elim0)

theorem point_start :
    pointLookup n f seed 0 = fun i => if i < n then some seed else none := by
  funext i
  simp [pointLookup]

theorem point_done :
    pointLookup n f seed n = fun i => if i < n then some (f i) else none := by
  funext i
  by_cases h : i < n <;> simp [pointLookup, h]

theorem point_put (k : ℕ) (h : k < n) :
    (fun i => if i = k then some (f k) else pointLookup n f seed k i) =
      pointLookup n f seed (k+1) := by
  funext i
  rcases lt_trichotomy i k with hi|hi|hi
  · simp [pointLookup, hi, Nat.lt_succ_of_lt hi, ne_of_lt hi]
  · subst i; simp [pointLookup, h]
  · simp [pointLookup, not_lt.mpr hi.le, not_lt.mpr (Nat.succ_le_of_lt hi), ne_of_gt hi]

/-- A guarded write is characterized by its value at the current
position and its action on the rest of the allocated row. This covers
conditional, Boolean and arithmetic encodings of the same operation. -/
theorem point_update (k : ℕ) (h : k < n) {step : ℕ → Option α}
    (hit : step k = some (f k))
    (keep : ∀ i, i < n → i ≠ k → step i = pointLookup n f seed k i) :
    (fun i => if i < n then step i else none) = pointLookup n f seed (k+1) := by
  rw [← point_put n f seed k h]
  funext i
  by_cases hi : i = k
  · subst i
    simp [h, hit]
  · by_cases hin : i < n
    · simp [hin, hi, keep i hin hi]
    · simp [hin, hi, pointLookup]

def pointAt (score : α → ℝ) (i : ℕ) (r : PointRow α) : ℝ :=
  ((r.2 0 i).map score).getD 0

theorem point_coordinate (score : α → ℝ) (i : Fin n) :
    RawIntegral (some (.dirac (pointRow n f))) (pointAt score i) (score (f i)) := by
  change some (((if i.val < n then some (f i) else none).map score).getD 0) = _
  rw [if_pos i.isLt]
  rfl

/-- A directly typed seed has the same partial domain as the final row. -/
theorem point_initial_direct :
    (fun i => Binding.guardValue (Functions.ltN.apply (some i) (some n)) (some seed)) =
      pointLookup n f seed 0 := by
  rw [point_start]
  funext i
  by_cases h : i < n <;> simp [Binding.guardValue, Function2.apply, Functions.ltN, h]

theorem point_initial_direct_le (m : ℕ) :
    (fun i => Binding.guardValue (Functions.leN.apply (some i) (some m)) (some seed)) =
      pointLookup (m+1) f seed 0 := by
  rw [point_start]
  funext i
  by_cases h : i ≤ m <;>
    simp [Binding.guardValue, Function2.apply, Functions.leN, h, Nat.lt_succ_iff]

/-- A Boolean initializer is converted to the numeric type of the writes.
Only the domain guard is observable outside the allocated row. -/
theorem point_initial [Zero α] [One α] (b : Bool) :
    (fun i => Binding.guardValue (Functions.ltN.apply (some i) (some n))
      (Value.mask (Binding.guardValue (Functions.ltN.apply (some i) (some n)) (some b))
        (some (1 : α)))) = pointLookup n f (if b then 1 else 0) 0 := by
  rw [point_start]
  funext i
  cases b <;> by_cases h : i < n <;>
    simp [Binding.guardValue, Function2.apply, Functions.ltN, h, Value.mask]

theorem point_initial_le [Zero α] [One α] (b : Bool) (m : ℕ) :
    (fun i => Binding.guardValue (Functions.leN.apply (some i) (some m))
      (Value.mask (Binding.guardValue (Functions.leN.apply (some i) (some m)) (some b))
        (some (1 : α)))) = pointLookup (m+1) f (if b then 1 else 0) 0 := by
  rw [point_start]
  funext i
  cases b <;> by_cases h : i ≤ m <;>
    simp [Binding.guardValue, Function2.apply, Functions.leN, h, Value.mask, Nat.lt_succ_iff]

/-- The two masked operands implement a single overwrite. Only the
identity laws for zero are needed for the element type. -/
theorem point_mask_put [AddZeroClass α] (k : ℕ) (h : k < n) :
    (fun i => if i < n then
      (Value.mask (some (decide (i = k))) (some (f k))).bind fun a =>
        (Value.mask (some !decide (i = k)) (pointLookup n f seed k i)).bind fun c => some (a+c)
    else none) = pointLookup n f seed (k+1) := by
  apply point_update n f seed k h
  · simp [Value.mask]
  · intro i hin hi
    simp [pointLookup, hin, hi, Value.mask]

theorem point_add [Add α] (x y : Option α) :
    Value.add x y = x.bind (fun a => y.bind fun c => some (a+c)) := by
  cases x <;> cases y <;> rfl

end

abbrev NatRow := PointRow ℕ
abbrev NatState := PointState ℕ
abbrev natRow (n : ℕ) (f : ℕ → ℕ) := pointRow n f
abbrev natState (n : ℕ) (f : ℕ → ℕ) (b : Bool) := pointState n f (if b then 1 else 0)
abbrev natAt := pointAt (fun x : ℕ => (x : ℝ))

variable (n : ℕ) (f : ℕ → ℕ) (b : Bool)

theorem nat_coordinate (i : Fin n) :
    RawIntegral (some (.dirac (natRow n f))) (natAt i) (f i) :=
  point_coordinate n f _ i

theorem nat_fill_bind {β : Type} {F : BinaryWalk.Body NatState β} {k : NatRow → Option (D β)}
    (finish : ∀ g, (F g).bind (· (natState n f b n)) = k (natRow n f))
    (advance : ∀ g i, i < n →
      (F g).bind (· (natState n f b i)) = g (natState n f b (i+1))) :
    ((Atomic.functionValue (some F)).bind (fun g => (some (natState n f b 0)).bind g)) =
      bindValue (some (.dirac (natRow n f))) (some k) :=
  point_bind n (natState n f b) (natRow n f) finish advance

/-- Remove the terminal test without opening the continuation. -/
theorem point_exit {α : Type} (go stop : Option α) :
    Binding.conditionalValue (Functions.ltZ.apply (some (n : ℤ))
      (Functions.castNZ.apply (some n))) go stop = stop := by
  simp [Binding.conditionalValue, Functions.ltZ, Functions.castNZ, Function1.apply, Function2.apply]

#qsym_check_axioms point_bind
#qsym_check_axioms point_bind_init
#qsym_check_axioms point_cons
#qsym_check_axioms point_empty
#qsym_check_axioms point_put
#qsym_check_axioms point_update
#qsym_check_axioms point_done
#qsym_check_axioms point_start
#qsym_check_axioms point_initial_direct
#qsym_check_axioms point_initial_direct_le
#qsym_check_axioms nat_coordinate
#qsym_check_axioms nat_fill_bind
#qsym_check_axioms point_mask_put
#qsym_check_axioms point_coordinate

macro "qsym_point_fill_step " n:term:max f:term:max seed:term:max
    start:term:max startLe:term:max : tactic => `(tactic| (
  try qsym_indexed_expression
  try simp only [initial, addLength, mulLength, powLength, Tensor.pairValue, Tensor.nilValue, consSome,
    Option.map_some, Option.some_bind]
  refine point_bind_init $n (pointState $n $f $seed) (pointRow $n $f) ?_ ?_ ?_
  · solve
    | simp only [pointState, Int.cast_one, Rat.cast_one, Int.cast_ofNat, Rat.cast_ofNat,
        Int.cast_neg, ($start), ($startLe)]
      try rfl
    | simp [pointState, point_start, Binding.guardValue, Function2.apply, Functions.ltN, Functions.leN,
        Nat.lt_succ_iff, Tensor.consValue, point_cons, point_empty]
  swap
  · intro g i h
    have hi := (Nat.cast_lt (α := ℤ)).mpr h
    norm_num at hi
    norm_num [pointState, Binding.guardValue, diracValue, consSome, Tensor.getValue,
      Tensor.nilValue, Tensor.pairValue, Function1.apply, Function2.apply, Functions.floorN,
      Functions.castNZ, Functions.castZQ, Functions.castQR, Functions.addZ, Functions.mulZ,
      Functions.ltN, Functions.leN, Functions.subN, Functions.addN, Functions.mulN,
      Functions.addQ, Functions.mulQ, Functions.invQ, point_add, Value.mul, Value.inv,
      Functions.powNN, Binding.conditionalValue, Value.not, Functions.nonzeroZ,
      Functions.nonzeroN, Functions.ltZ, Functions.leZ, h, hi, add_neg_eq_zero]
    rw [point_update $n $f $seed i h]
    case hit => simp [Value.mask, or_false, Value.and, pointLookup, h, point_cons, point_empty]
    case keep =>
      intro j hj hne
      simp [Value.mask, Value.or, Value.and, hne, pointLookup, hj]
    all_goals try simp
  all_goals
    intro g
    simp only [pointState, point_done, mapSome, Option.some_bind]
    rw [point_exit $n]
))

macro "qsym_point_fill " n:term:max f:term:max b:term:max : tactic =>
  `(tactic| qsym_point_fill_step $n $f (if ($b : Bool) then 1 else 0)
    (point_initial $n $f $b) (point_initial_le $f $b))

macro "qsym_point_fill_direct " n:term:max f:term:max seed:term:max : tactic =>
  `(tactic| qsym_point_fill_step $n $f $seed
    (point_initial_direct $n $f $seed) (point_initial_direct_le $f $seed))

macro "qsym_nat_fill " n:term:max f:term:max b:term:max : tactic =>
  `(tactic| qsym_point_fill $n ($f : ℕ → ℕ) $b)

end QSym.Distribution.IndependentProduct
