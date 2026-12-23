import QSym.Collected
import QSym.DistributionWeightObservation

/-! A mass or first moment may be computable even when the full pushforward
measure cannot be presented in closed form. These statements use the
original measure, with no density reconstruction assumption. -/
namespace QSym.Distribution

theorem mean_of_masses {d : Option (D α)} {f : α → ℝ} {v : ℝ} (z m : ℝ)
    (mass : massValue d = some z)
    (moment : massValue (weightValue (some fun x => some (f x)) d) = some m)
    (positive : 0 < z) (result : m = z * v) : ConditionalMean d f v := by
  rw [mass_weight_test, result] at moment
  exact ⟨z, positive, mass, moment⟩

/-- Transport a weighted score through the certified scalar product that
computes its reported value. The denominator is independently established. -/
theorem mean_of_measurement {d : Option (D α)} {f : α → ℝ} {v : ℝ}
    {m k : Option ℝ} (z : ℝ) (computed : Value.mul m k = some v)
    (mass : massValue d = some z)
    (moment : massValue (weightValue (some fun x => some (f x)) d) = m)
    (factor : k = some z⁻¹) (positive : 0 < z) : ConditionalMean d f v := by
  subst k
  cases m with
  | none => contradiction
  | some m =>
    apply mean_of_masses z m mass moment positive
    change some (m * z⁻¹) = some v at computed
    rw [← Option.some.inj computed, mul_left_comm, mul_inv_cancel₀ positive.ne', mul_one]

theorem measurement_unit {m k x : Option ℝ} {v : ℝ}
    (computed : Value.mul m k = some v) (moment : x = m) (factor : k = some 1) :
    x = some v := by
  rw [moment]
  subst k
  cases m <;> simpa [Value.mul] using computed

/-- Both successes and errors survive conditioning. The fraction of failures
is one minus the surviving success fraction. For a zero measure PSI uses the
separate convention that the error probability is one. -/
def FailureShare (all : Option (D α)) (success : Option (D β)) (p : ℝ) : Prop :=
  ∃ z s : ℝ, massValue all = some z ∧ massValue success = some s ∧
    0 ≤ s ∧ s ≤ z ∧ p = if z = 0 then 1 else 1 - s / z

/-- Normalize a projected law by the evidence of its source. For marked
outputs, errors contribute to the evidence but not to the projected law.
A defined zero denominator selects the empty law, as in the binding query.
An undefined denominator is still undefined. -/
noncomputable def normalizeAgainst (source : Option (D α)) (projected : Option (D β)) :
    Option (D β) :=
  (massValue source).bind fun z =>
    if z = 0 then zeroValue else scaleValue (some z⁻¹) projected

theorem normalizeAgainst_zero {source : Option (D α)} (projected : Option (D β))
    (h : massValue source = some 0) :
    normalizeAgainst source projected = zeroValue := by
  simp [normalizeAgainst, h]

/-- Relate an ordinary score in the statement of the mean to the chain
of partial operations in the checked weight expression. -/
theorem score_mass {d : Option (D α)} {f g : α → Option ℝ} {x y : Option ℝ}
    (cast : f = g) (moment : massValue (weightValue (some g) d) = x)
    (value : x = y) : massValue (weightValue (some f) d) = y := by
  rw [cast]
  exact moment.trans value

theorem nat_score : (fun x : ℕ => some (x : ℝ)) =
    (fun x => Functions.castQR.apply (Functions.castZQ.apply (Functions.castNZ.apply (some x)))) := by
  funext x
  simp [Functions.castQR, Functions.castZQ, Functions.castNZ, Function1.apply]

theorem int_score : (fun x : ℤ => some (x : ℝ)) =
    (fun x => Functions.castQR.apply (Functions.castZQ.apply (some x))) := by
  funext x
  simp [Functions.castQR, Functions.castZQ, Function1.apply]

theorem rat_score : (fun x : ℚ => some (x : ℝ)) =
    (fun x => Functions.castQR.apply (some x)) := by
  funext x
  simp [Functions.castQR, Function1.apply]

theorem bool_score : (fun x : Bool => some (if x then (1 : ℝ) else 0)) =
    (fun x => Value.mask (some x) (some ((1 : ℤ) : ℝ))) := by
  funext x
  cases x <;> simp [Value.mask]

/-- Compute a projection by peeling one element off the binding language's
vector literal. The index is a concrete natural with a bound proof. -/
theorem eval_product_cons {α : Type} {n : ℕ} (a : α) (f : Fin n → α) (i : Fin (n+1)) :
    Fin.cases (motive := fun _ => α) a f i =
      if h : i.val = 0 then a else f ⟨i.val - 1, by omega⟩ := by
  cases i using Fin.cases <;> simp

-- Match a projected score pointwise. The carrier of the source can be
-- a tuple even when the score itself only casts one scalar projection.
macro "qsym_stat_endpoint " h:ident : tactic => `(tactic| (
  first
    | refine Eq.trans $h:ident ?_
    | refine score_mass ?_ $h:ident ?_
      · funext x
        first
        | exact congrFun nat_score _
        | exact congrFun int_score _
        | exact congrFun rat_score _
        | exact congrFun bool_score _
))

macro "qsym_stat " proof:term:arg eqn:term:arg value:ident : tactic => `(tactic| (
  have h := $proof
  first
  | (
      -- A shared constant can already be specialized to its closed context.
      -- In that case use the reduction endpoint directly.
      try rw [← $eqn] at h
      try unfold $value at h
      qsym_stat_endpoint h
      qsym_collect_casts
      qsym_collect_pairing
    )
  -- A reduction can specialize a closed scalar to a shared term before
  -- the pretty-printer gives it an alias with a globals argument. In that
  -- case rewriting by the alias fails. Definitional equality checks that
  -- the endpoint really is the closed readable value before normalization.
  | (change _ = Binding.Expr.evalDirect _ _ ($value Binding.Globals.choose) at h
     unfold $value at h
     qsym_stat_endpoint h
     norm_num [Readable.natR, Readable.intR, Readable.fracR, Binding.Expr.evalDirect_eq,
       Binding.Expr.eval, Expr.eval, Functions.castQR, Functions.castNZ, Functions.castZQ,
       Function1.apply] <;> done)
  -- For a symbolic first moment the denominator proof may refer to the
  -- very same endpoint. Check that equality directly, without evaluating
  -- powers or casts inside the expression that computes the moment.
  | exact h
  | exact score_mass nat_score h rfl
  | exact score_mass int_score h rfl
  | exact score_mass rat_score h rfl
  | exact score_mass bool_score h rfl
))

end QSym.Distribution
