import QSym.IndexedStep
import QSym.DistributionInterval
import QSym.UniformLaw

/-!
A real comprehension stores each fresh value at its current index.
The coordinate laws need not share their density or their parameters.
-/
noncomputable section
namespace QSym.Distribution.IndependentProduct

abbrev RealRow := ℕ × (Fin 1 → ℕ → Option ℝ)
def realRow (xs : List ℝ) : RealRow :=
  (xs.length, Fin.cases (motive := fun _ : Fin 1 => ℕ → Option ℝ) (fun i => xs[i]?) Fin.elim0)

abbrev RealBuffer := ℕ × (Fin 1 → RealRow)
def realBuffer (n : ℕ) (xs : List ℝ) : RealBuffer :=
  (xs.length, Fin.cases (motive := fun _ : Fin 1 => RealRow) (n, (realRow xs).2) Fin.elim0)

def realFactor (p : ℝ → ℝ) : D ℝ := .density (fun x => some (p x)) some

theorem uniform_mass {a b : ℝ} (hab : a < b) :
    massValue (some (realFactor (Uniform.pdf a b))) = some 1 := Uniform.mass_one hab

theorem real_write (n : ℕ) (xs : List ℝ) (h : xs.length < n) (x : ℝ) (i : ℕ) :
    Value.add
      (Value.mask (some (decide (i < n)))
        (Value.add (some (bif decide (i = xs.length) then x else 0))
          (Value.mask (some (!decide (i = xs.length))) xs[i]?)))
      (Value.mask (some (!decide (i < n))) none) = (xs ++ [x])[i]? := by
  by_cases hi : i < n
  · by_cases eq : i = xs.length
    · subst i
      simp [h, List.getElem?_append, Value.mask, Value.add]
    · rw [List.getElem?_append]
      simp [hi, eq, Value.mask, Value.add_zero_left]
      rcases lt_or_gt_of_ne eq with lo|gt
      · simp [lo, Value.add, List.getElem?_eq_getElem]
      · simp [List.getElem?_eq_none (Nat.le_of_lt gt), Value.add,
          List.getElem?_eq_none (show [x].length ≤ i - xs.length by simp; omega), not_lt.mpr gt.le]
  · simp [hi, Value.mask, Value.add, List.getElem?_eq_none (show (xs ++ [x]).length ≤ i by simp; omega)]

theorem real_bind (p : ℝ → ℝ) {f : ℝ → Option ℝ} {k : ℝ → Option (D α)}
    (hf : ∀ x, f x = some (p x)) :
    bindValue (weightValue (some f) lebesgueValue) (some k) = bind (realFactor p) k := by
  rw [Convolution.weight_law hf]
  rfl

#qsym_check_axioms real_write
#qsym_check_axioms real_bind
#qsym_check_axioms uniform_mass

macro "qsym_real_evaluate" : tactic => `(tactic| (
  qsym_indexed_expression
  simp only [diracValue]
  try simp (disch := positivity) only [initial, addLength, mulLength, powLength, divLength]
))

macro "qsym_real_steps" : tactic => `(tactic| (
  all_goals
    intro g xs h
    try simp only [StepSource.cast_mask_rational]
    norm_num [realBuffer, realRow, consSome, Tensor.getValue, Tensor.nilValue, Tensor.pairValue,
      Value.mask_false, Function1.apply, Function2.apply, Functions.floorN, Functions.castNZ,
      Functions.castZQ, Functions.castQR, Functions.maxR, Functions.addZ, Functions.mulZ,
      Functions.ltN, Functions.addN, Functions.mulN, Binding.conditionalValue, Value.not,
      Functions.nonzeroZ, h, max_eq_right, Nat.cast_nonneg, add_neg_eq_zero]
    all_goals simp only [real_write _ _ h]
))

macro "qsym_real_product " n:term:max pdf:term:max : tactic => `(tactic| (
  qsym_real_evaluate
  first
  | refine independent_normalized_plain $n (fun i => realFactor ($pdf i)) realRow realRow ?_ (by intros; rfl) ?_
  | refine independent_raw_plain $n (fun i => realFactor ($pdf i)) realRow realRow ?_ (by intros; rfl)
  focus
    qsym_stage_open
    refine staged_independent $n (fun i => realFactor ($pdf i)) (realBuffer $n) realRow ?_ ?_
    qsym_real_steps
    refine real_bind _ ?_
))

macro "qsym_uniform_product " n:term:max a:term:max b:term:max : tactic => `(tactic| (
  qsym_real_product $n (fun _ : ℕ => Uniform.pdf $a $b)
  · qsym_uniform_weight $a $b
  all_goals intro i hi; exact uniform_mass (by norm_num)
))

theorem or_known (b : Bool) : Value.or (some b) (some true) = some true := by cases b <;> rfl

theorem guard_le (a b : ℝ) (hab : a ≤ b) : Value.le (some a) (some b) = some true := by
  simp [Value.le, hab]

-- A reachable index witnesses a positive denominator even when the
-- original program also admits an empty vector. Resolve the checked
-- arithmetic on the parameters before combining the continuous binds.
macro "checked_real_step " i:term:max h:term:max : tactic => `(tactic| (
  have hn := Nat.ne_of_gt (Nat.zero_lt_of_lt $h)
  have hp := (Nat.cast_pos (α := ℝ)).mpr (Nat.zero_lt_of_lt $h)
  have hs := Nat.succ_le_of_lt $h
  have hr := (Nat.cast_le (α := ℝ)).mpr hs
  have hq := (Nat.cast_le (α := ℚ)).mpr hs
  have hz : (0:ℝ) ≤ $i := Nat.cast_nonneg _
  have hz' : (0:ℚ) ≤ $i := Nat.cast_nonneg _
  norm_num at hr hq
  norm_num [Functions.leN, Functions.leQ, Functions.addQ, Functions.mulQ, Functions.invQ,
    Functions.nonzeroN, Function2.apply, ($h), Nat.le_of_lt $h, hn, massValue, integrate,
    Value.nonzero, Value.not, Binding.conditionalValue, BinaryWalk.point_bind, Binding.guardValue,
    or_known, Value.add, Value.mul]
  try rw [guard_le _ _ (by linarith only [hr,hz])]; simp
  try rw [if_pos (by linarith only [hq,hz'])]
  rw [bindValue_assoc]
  simp [massValue, integrate, Value.nonzero, Value.not, Binding.conditionalValue,
    BinaryWalk.point_bind, Value.add, Value.mul, add_neg_eq_zero]
  try rw [if_neg (by linarith only [hr,hz])]
))

-- The source can compute the reciprocal before or after coercion.
-- In the latter case its argument must also be nonzero.
theorem real_inverse {w c d : ℝ} (hw : w = d - c) (h : 0 < w) :
    Value.inv (some w) = some (d-c)⁻¹ := by
  simp [Value.inv, h.ne', hw.symm]

-- Check the endpoint and width identities separately. This permits normal
-- forms such as (n+i)/n in place of i/n + 1 on every reachable index.
theorem real_uniform_factor {a b c d : ℝ} {w : Option ℝ} (ha : a = c) (hb : b = d)
    (hw : w = some (d-c)⁻¹) (x : ℝ) :
    Value.mask (Value.and (Value.le (some a) (some x)) (Value.le (some x) (some b))) w =
      some (Uniform.pdf c d x) := by
  subst c d
  by_cases lo : a ≤ x <;> by_cases hi : x ≤ b <;>
    simp [Value.le, Value.and, Value.mask, hw, lo, hi, Uniform.pdf, Set.indicator]

#qsym_check_axioms real_uniform_factor
#qsym_check_axioms real_inverse

macro "qsym_uniform_ring" : tactic => `(tactic| (first | ring1 | field_simp <;> ring))
macro "checked_uniform_step" : tactic => `(tactic| (
  refine real_bind _ ?_
  intro x
  refine real_uniform_factor (by qsym_uniform_ring) (by qsym_uniform_ring) ?_ x
  first
  | refine real_inverse (by qsym_uniform_ring) ?_; linarith
  | congr 1; qsym_uniform_ring
))

-- Checked draws return point masses in the outcome distribution. Compose the
-- binds before exposing the density so the interpreter's failure branch is
-- discharged pointwise, without requiring the row length to be positive.
macro "qsym_real_indexed " n:term:max pdf:term:max : tactic => `(tactic| (
  qsym_real_evaluate
  first
  | refine independent_normalized $n (fun i => realFactor ($pdf i)) realRow realRow ?_ ?_ ?_
  | refine independent_raw $n (fun i => realFactor ($pdf i)) realRow realRow ?_ ?_
  | refine independent_image $n (fun i => realFactor ($pdf i)) realRow realRow ?_ ?_
  swap
  · intro xs h; simp [massValue, integrate, Value.nonzero, Value.not,
       Binding.conditionalValue, BinaryWalk.point_bind] <;> rfl
  focus
    qsym_stage_open
    refine staged_independent $n (fun i => realFactor ($pdf i)) (realBuffer $n)
      (fun xs => Presentation.dirac (realRow xs)) ?_ ?_
    qsym_real_steps
    rename_i g xs h
    checked_real_step xs.length h
))

-- Bounds matter only at visited positions. In particular i < n supplies
-- the nonzero denominator for indexed comprehensions involving i/n.
macro "qsym_uniform_bound_at " i:term:max hi:term:max : tactic => `(tactic| (
  have hr := (Nat.cast_lt (α := ℝ)).mpr $hi
  have hp := (Nat.cast_pos (α := ℝ)).mpr (Nat.zero_lt_of_lt $hi)
  have hz : (0 : ℝ) ≤ $i := Nat.cast_nonneg _
  norm_num [div_lt_div_iff_of_pos_right hp, add_div, div_self hp.ne'] <;>
    first | linarith | positivity | field_simp <;> linarith
))

macro "qsym_uniform_bounds" : tactic => `(tactic| (
  intro i hi
  qsym_uniform_bound_at i hi
))

macro "qsym_uniform_indexed " n:term:max a:term:max b:term:max : tactic => `(tactic| (
  qsym_real_indexed $n (fun i : ℕ => Uniform.pdf ($a i) ($b i))
  · checked_uniform_step
  all_goals
    intro i hi
    exact uniform_mass (by qsym_uniform_bound_at i hi)
))

end QSym.Distribution.IndependentProduct
