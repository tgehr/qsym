import QSym.UniformPartition
import QSym.DistributionBindObservation
import QSym.NatFill
import QSym.IndexedStep

/-! Backwards evaluation on the reachable states of a finite chain. Intermediate
tests can be partial. Each row establishes the values needed by its predecessor. -/
noncomputable section
namespace QSym.Distribution.TransitionTable
open MeasureTheory Set

def read (d : Option (D α)) (f : α → Option ℝ) := d.bind fun p => integrate p f

def Rows (t : α → Option ℝ) : List (α × ℝ) → Prop
  | [] => True
  | (x,v)::xs => t x = some v ∧ Rows t xs

theorem read_bind (d : Option (D α)) (k : α → Option (D β)) (f : β → Option ℝ) :
    read (bindValue d (some k)) f = read d (fun x => read (k x) f) := by
  cases d with
  | none => rfl
  | some d => exact integrate_bind d k f

theorem start {d : Option (D α)} {k : α → Option (D β)} {f : β → Option ℝ} {v : ℝ}
    (table : List (α × ℝ)) (h : ∀ t, Rows t table → read d t = some v)
    (tail : Rows (fun x => read (k x) f) table) :
    read (bindValue d (some k)) f = some v := by
  rw [read_bind]
  exact h _ tail

theorem step {a : ι → Option (D α)} {k : α → Option (D β)} {f : β → Option ℝ}
    {prior : List (ι × ℝ)} (table : List (α × ℝ))
    (h : ∀ t, Rows t table → Rows (fun i => read (a i) t) prior)
    (tail : Rows (fun x => read (k x) f) table) :
    Rows (fun i => read (bindValue (a i) (some k)) f) prior := by
  simp_rw [read_bind]
  exact h _ tail

-- A chart for a real-valued return need agree only on the final total
-- test. The inner table test is still partial in all of the lemmas.
theorem startReal {d : Option (D α)} {k : α → Option (D ℝ)} {f : ℝ → ℝ} {v : ℝ}
    (table : List (α × ℝ)) (h : ∀ t, Rows t table → read d t = some v)
    (tail : Rows (fun x => read (k x) (fun y => some (f y))) table) :
    read (GraphFibre.realBindValue d (some k)) (fun y => some (f y)) = some v :=
  (GraphFibre.realBind_total _ _ f).trans (start table h tail)

theorem stepReal {a : ι → Option (D α)} {k : α → Option (D ℝ)} {f : ℝ → ℝ}
    {prior : List (ι × ℝ)} (table : List (α × ℝ))
    (h : ∀ t, Rows t table → Rows (fun i => read (a i) t) prior)
    (tail : Rows (fun x => read (k x) (fun y => some (f y))) table) :
    Rows (fun i => read (GraphFibre.realBindValue (a i) (some k)) (fun y => some (f y))) prior := by
  have eq (i : ι) : read (GraphFibre.realBindValue (a i) (some k)) (fun y => some (f y)) =
      read (bindValue (a i) (some k)) (fun y => some (f y)) := GraphFibre.realBind_total _ _ f
  simp_rw [eq]
  exact step table h tail

theorem weightedOn (a b c l r : ℝ) (p : ℝ → Prop) [DecidablePred p]
    (hac : a ≤ c) (hcb : c ≤ b) (hl : ∀ x, a < x → x < c → p x) (hr : ∀ x, c < x → x < b → ¬p x) :
    partialIntegral volume (fun x => some (Uniform.pdf a b x * (if p x then l else r))) =
      some ((b-a)⁻¹ * ((c-a)*l + (b-c)*r)) := by
  let g (x : ℝ) := if p x then l else r
  have cell (u v t : ℝ) (huv : u ≤ v) (he : EqOn g (fun _ => t) (Ioo u v)) :
      IntervalIntegrable g volume u v ∧ (∫ x in u..v, g x) = (v-u)*t := by
    constructor
    · rw [intervalIntegrable_iff_integrableOn_Ioo_of_le huv]
      exact (integrableOn_const.mpr (Or.inr measure_Ioo_lt_top)).congr_fun he.symm measurableSet_Ioo
    · rw [intervalIntegral.integral_of_le huv, integral_Ioc_eq_integral_Ioo,
        setIntegral_congr_fun measurableSet_Ioo he, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le huv, intervalIntegral.integral_const, smul_eq_mul]
  obtain ⟨hi,hi'⟩ := cell a c l hac (fun x hx => if_pos (hl x hx.1 hx.2))
  obtain ⟨hj,hj'⟩ := cell c b r hcb (fun x hx => if_neg (hr x hx.1 hx.2))
  rw [Convolution.partial_of_integrable (Uniform.Partition.pdf_int (hac.trans hcb) (hi.trans hj)),
    Uniform.pairing (hac.trans hcb), ← intervalIntegral.integral_add_adjacent_intervals hi hj, hi', hj']

theorem weighted (a b c l r : ℝ) (p : ℝ → Prop) [DecidablePred p]
    (hac : a ≤ c) (hcb : c ≤ b) (hl : ∀ x, x < c → p x) (hr : ∀ x, c < x → ¬p x) :
    partialIntegral volume (fun x => some (Uniform.pdf a b x * (if p x then l else r))) =
      some ((b-a)⁻¹ * ((c-a)*l + (b-c)*r)) := by
  exact weightedOn a b c l r p hac hcb (fun x _ => hl x) (fun x h _ => hr x h)

theorem split (a b c l r : ℝ) (strict : Bool) {w : ℝ → Option ℝ} {k : ℝ → Option (D α)}
    {f : α → Option ℝ} {v : ℝ} (hac : a ≤ c) (hcb : c ≤ b)
    (hv : (b-a)⁻¹ * ((c-a)*l + (b-c)*r) = v)
    (hw : ∀ x, w x = some (Uniform.pdf a b x))
    (hk : ∀ x, read (k x) f = some (if (if strict then x < c else x ≤ c) then l else r)) :
    read (bindValue (weightValue (some w) lebesgueValue) (some k)) f = some v := by
  rw [read_bind, Convolution.weight_law hw, ← hv]
  change partialIntegral volume (fun x => Value.mul (some (Uniform.pdf a b x)) (read (k x) f)) = _
  simp_rw [hk]
  apply weighted a b c l r (fun x => if strict then x < c else x ≤ c) hac hcb
  · intro x h; cases strict <;> simp [h,h.le]
  · intro x h; cases strict <;> simp [h,h.le]

theorem normalize {a b : Option (D α)} (h : TotalEq a b) (hm : massValue b = some 1) :
    Normalized a b := by
  refine ⟨1,one_pos,h.mass.trans hm,fun f => ?_⟩
  rw [inv_one, integrate_scaleValue, Value.mul_one_left]
  exact h f

#qsym_check_axioms start
#qsym_check_axioms step
#qsym_check_axioms startReal
#qsym_check_axioms stepReal
#qsym_check_axioms split
#qsym_check_axioms normalize

theorem nil {α : Type} : @Tensor.nilValue α = some Matrix.vecEmpty := by
  rw [IndependentProduct.point_empty]
  rfl

theorem cons {α : Type} {m : ℕ} (x : α) (xs : Fin m → α) :
    Tensor.consValue (some x) (some xs) = some (Matrix.vecCons x xs) := by
  rw [IndependentProduct.point_cons]
  rfl

theorem read_point (x : α) (k : α → Option ℝ) : read (some (.dirac x)) k = k x := rfl

macro "qsym_table_guard" : tactic => `(tactic| (
  norm_num [Tensor.getValue, Tensor.pairValue, TransitionTable.nil, TransitionTable.cons,
    Function1.apply, Function2.apply, Functions.castNZ, Functions.castZQ, Functions.castQR,
    Functions.addN, Functions.mulN, Functions.subN, Functions.ltN, Functions.leN,
    Functions.addZ, Functions.mulZ, Functions.ltZ, Functions.leZ,
    Functions.addQ, Functions.mulQ, Functions.ltQ, Functions.leQ,
    Value.not, Value.and, Value.or, Binding.conditionalValue]
))

macro "qsym_table_split " a:term:max b:term:max c:term:max l:term:max r:term:max
    s:term:max left:term:max right:term:max : tactic => `(tactic| (
  apply TransitionTable.split $a $b $c $l $r $s (by norm_num) (by norm_num) (by ring)
  · qsym_uniform_weight $a $b
  intro x
  norm_num [Value.le, Value.lt, Binding.conditionalValue, TransitionTable.nil, TransitionTable.cons,
    TransitionTable.read_point, Tensor.pairValue, Value.add, Value.mul]
  try split_ifs
  all_goals first
  | exact $left
  | exact $right
  | simpa [TransitionTable.read, integrate, Binding.conditionalValue,
      TransitionTable.nil, TransitionTable.cons] using $left
  | simpa [TransitionTable.read, integrate, Binding.conditionalValue,
      TransitionTable.nil, TransitionTable.cons] using $right
  | linarith
))
end QSym.Distribution.TransitionTable
