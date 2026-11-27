import QSym.DistributionAtomicOrbit

/-! A translation stays in a half-line forever precisely when its initial
state belongs to the half-line and its stride points into it or is zero. -/
noncomputable section
namespace QSym.Distribution.Atomic
open scoped Classical

private def side (strict : Bool) (u v : ℝ) : Prop := if strict then u < v else u ≤ v

private theorem side_ray (strict : Bool) (a d : ℝ) :
    (∀ n : ℕ, side strict 0 (a+n*d)) ↔ side strict 0 a ∧ 0 ≤ d := by
  constructor
  · intro h
    refine ⟨by simpa using h 0, ?_⟩
    by_contra! neg
    obtain ⟨n, hn⟩ := exists_nat_gt (a / -d)
    have beyond := (div_lt_iff₀ (neg_pos.mpr neg)).mp hn
    rw [mul_neg] at beyond
    have hit := h n
    cases strict <;> simp only [side, Bool.false_eq_true, if_false, if_true] at hit <;> linarith
  · rintro ⟨ha, hd⟩ n
    have drift : 0 ≤ (n:ℝ)*d := mul_nonneg (Nat.cast_nonneg _) hd
    cases strict <;> simp only [side, Bool.false_eq_true, if_false, if_true] at ha ⊢ <;> linarith

def raySide (lower strict : Bool) (bound x : Option ℝ) : Option Bool :=
  let cmp := if strict then Value.lt else Value.le
  if lower then cmp bound x else cmp x bound

def rayDirection (lower : Bool) (delta : Option ℝ) : Option Bool :=
  if lower then Value.le (some ((0 : ℤ) : ℝ)) delta else Value.le delta (some ((0 : ℤ) : ℝ))

private def ordered (lower strict : Bool) (b x : ℝ) : Prop :=
  if lower then side strict b x else side strict x b

private theorem raySide_true (lower strict : Bool) (b x : ℝ) :
    raySide lower strict (some b) (some x) = some (decide (ordered lower strict b x)) := by
  cases lower <;> cases strict <;> simp [raySide, ordered, side, Value.lt, Value.le]

private theorem ray_all (lower strict : Bool) (b d x : ℝ) :
    (∀ n : ℕ, ordered lower strict b (x+n*d)) ↔ ordered lower strict b x ∧ (if lower then 0 ≤ d else d ≤ 0) := by
  cases lower with
  | true =>
    have norm (z : ℝ) : ordered true strict b z ↔ side strict 0 (z-b) := by
      cases strict <;> simp [ordered, side]
    simp_rw [norm]
    simpa only [add_sub_right_comm] using side_ray strict (x-b) d
  | false =>
    have norm (z : ℝ) : ordered false strict b z ↔ side strict 0 (b-z) := by
      cases strict <;> simp [ordered, side]
    simp_rw [norm]
    simpa [sub_add_eq_sub_sub, mul_neg, ← sub_eq_add_neg] using side_ray strict (b-x) (-d)

def rayTransition (lower strict left : Bool) (bound delta : Option ℝ) (x : ℝ) : Option ℝ :=
  Binding.guardValue (raySide lower strict bound (some x)) (if left then Value.add delta (some x) else Value.add (some x) delta)

private theorem missing_side (lower strict : Bool) (x : ℝ) : raySide lower strict none (some x) = none := by
  cases lower <;> cases strict <;> rfl

private theorem guard_none (p : Option Bool) : Binding.guardValue p (none : Option γ) = none := by
  rcases p with _ | _ | _ <;> rfl

/-- Both parameters may be partial and captured at run time. -/
theorem functionValue_forward_halfline (lower strict left : Bool) (bound delta : Option ℝ)
    {f : (ℝ → Option (D α)) → Option (ℝ → Option (D α))}
    (source : ∀ k, f k = some (fun x => (rayTransition lower strict left bound delta x).bind k)) :
    functionValue (some f) = some (fun x => Binding.guardValue
      (Value.and (raySide lower strict bound (some x)) (rayDirection lower delta)) zeroValue) := by
  let step := rayTransition lower strict left bound delta
  have absent (h : ∀ x, step x = none) (out : ∀ x, Binding.guardValue
      (Value.and (raySide lower strict bound (some x)) (rayDirection lower delta)) (zeroValue (α := α)) = none) :
      functionValue (some f) = some (fun x => Binding.guardValue
        (Value.and (raySide lower strict bound (some x)) (rayDirection lower delta)) zeroValue) := by
    rw [functionValue_forward step source]
    apply congrArg some
    funext x
    have failed : ¬ ∀ n, (followInput step n x).isSome := fun all => by simpa [followInput, h] using all 1
    exact (if_neg failed).trans (out x).symm
  cases bound with
  | none =>
    exact absent (fun x => by simp [step, rayTransition, missing_side, Binding.guardValue])
      (fun x => by simp [missing_side, Value.and, Binding.guardValue])
  | some b =>
    cases delta with
    | none =>
      apply absent
      · intro x; cases left <;> simp [step, rayTransition, Value.add, guard_none]
      · intro x
        rw [raySide_true]
        by_cases good : ordered lower strict b x <;> cases lower <;>
          simp_all [rayDirection, Value.le, Value.and, Binding.guardValue]
    | some d =>
      have transition (x : ℝ) : rayTransition lower strict left (some b) (some d) x =
          if ordered lower strict b x then some (x+d) else none := by
        rw [rayTransition, raySide_true]
        cases left <;> by_cases good : ordered lower strict b x <;> simp [Binding.guardValue, Value.add, good, add_comm]
      rw [functionValue_forward_guarded _ _ transition source]
      apply congrArg some
      funext x
      have point (n : ℕ) : (fun z : ℝ => z+d)^[n] x = x+n*d := by
        induction n with
        | zero => simp
        | succ n ih => rw [Function.iterate_succ_apply', ih, Nat.cast_succ, add_mul, one_mul]; ring
      simp_rw [point]
      rw [if_congr (ray_all lower strict b d x) rfl rfl, raySide_true]
      by_cases good : ordered lower strict b x <;> cases lower <;> simp_all [rayDirection, Value.and, Value.le, Binding.guardValue]

theorem reduce_forward_halfline {b : Binding.Ty} (lower strict left : Bool)
    (src : Binding.Expr (.arrow (.scalar .real) (.distribution b) :: Γ) (.arrow (.scalar .real) (.distribution b)))
    (bound delta : Binding.Expr Γ (.scalar .real)) (out : Binding.Expr (.scalar .real :: Γ) (.distribution b))
    (source : ∀ ξ (ρ : Binding.Env Γ) k, src.eval ξ (ρ.cons (some k)) = some (fun x =>
      (rayTransition lower strict left (bound.eval ξ ρ) (delta.eval ξ ρ) x).bind k))
    (result : ∀ ξ (ρ : Binding.Env Γ) x, out.eval ξ (ρ.cons (some x)) = Binding.guardValue
      (Value.and (raySide lower strict (bound.eval ξ ρ) (some x)) (rayDirection lower (delta.eval ξ ρ))) zeroValue) :
    Binding.Reduction (.unary (a := .arrow (.arrow (.scalar .real) (.distribution b)) (.arrow (.scalar .real) (.distribution b)))
      (b := .arrow (.scalar .real) (.distribution b)) functionValue (.lam src)) (.lam out) :=
  reduceFunction src out functionValue
    (fun ξ ρ x => Binding.guardValue (Value.and (raySide lower strict (bound.eval ξ ρ) (some x))
      (rayDirection lower (delta.eval ξ ρ))) zeroValue)
    (fun ξ ρ => functionValue_forward_halfline lower strict left _ _ (source ξ ρ)) result

end QSym.Distribution.Atomic
