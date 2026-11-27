import QSym.DistributionForwardDomain

/-! A real ranking function with a positive minimum decrease witnesses
finite failure of a silent transition from every input. -/
noncomputable section
namespace QSym.Distribution.Atomic
variable {ι α : Type}
open scoped Classical

/-- Only successful transitions must satisfy the bounds on the rank. -/
theorem forward_rank_fails (next : ι → Option ι) (rank : ι → Option ℝ) (δ : ℝ) (pos : 0 < δ)
    (drops : ∀ x y, next x = some y → ∃ u v, rank x = some u ∧ rank y = some v ∧ 0 ≤ u ∧ v + δ ≤ u)
    (x : ι) : ¬ ∀ n, (followInput next n x).isSome := by
  have bound (n : ℕ) (y : ι) (path : (followInput next (n+1) y).isSome) :
      ∃ u, rank y = some u ∧ (n : ℝ)*δ ≤ u := by
    cases step : next y with
    | none => simp [followInput, step] at path
    | some z =>
      obtain ⟨u, v, hu, hv, nonneg, less⟩ := drops y z step
      refine ⟨u, hu, ?_⟩
      induction n generalizing y z u v with
      | zero => simpa only [Nat.cast_zero, zero_mul] using nonneg
      | succ n ih =>
        have tail : (followInput next (n+1) z).isSome := by simpa only [followInput, step, Option.some_bind] using path
        cases after : next z with
        | none => simp [followInput, after] at tail
        | some w =>
          obtain ⟨p, t, hp, ht, lo, decrease⟩ := drops z w after
          cases Option.some.inj (hv.symm.trans hp)
          have h := ih z tail w after v t hv ht lo decrease
          rw [Nat.cast_succ, add_mul, one_mul]
          linarith
  intro all
  obtain ⟨u, hu, _⟩ := bound 0 x (all 1)
  obtain ⟨n, hn⟩ := exists_nat_gt (u / δ)
  obtain ⟨v, hv, h⟩ := bound n x (all (n+1))
  cases Option.some.inj (hu.symm.trans hv)
  exact (not_lt_of_ge h) ((div_lt_iff₀ pos).mp hn)

def rankCheck (u v δ : Option ℝ) : Option Bool :=
  Value.and (Value.le (some ((0 : ℤ) : ℝ)) u) (Value.le (Value.add v δ) u)

private theorem rankCheck_true (u v : Option ℝ) (d : ℝ) (h : rankCheck u v (some d) = some true) :
    ∃ r t, u = some r ∧ v = some t ∧ 0 ≤ r ∧ t + d ≤ r := by
  cases u with
  | none => simp [rankCheck, Value.and, Value.le] at h
  | some r =>
    cases v with
    | none => by_cases nonneg : 0 ≤ r <;> simp [rankCheck, Value.and, Value.add, Value.le, nonneg] at h
    | some t =>
      by_cases nonneg : 0 ≤ r <;> simp_all [rankCheck, Value.and, Value.add, Value.le]

theorem rank_after {input : Option ι} {y : ι} (rank : ι → Option ℝ) (move : input = some y) :
    input.bind rank = rank y := by rw [move]; rfl

theorem rankCheck_literal (u v : Option ℝ) (d : ℚ) {w : Option ℝ} (hw : w = some (d : ℝ)) :
    rankCheck u v w = rankCheck u v (some (d : ℝ)) := congrArg (rankCheck u v) hw

theorem reduce_forward_rank {a b : Binding.Ty}
    (src : Binding.Expr (.arrow a (.distribution b) :: Γ) (.arrow a (.distribution b)))
    (step : Binding.Expr (a :: Γ) a) (rank test : Binding.Expr (a :: Γ) (.scalar .real))
    (condition : Binding.Expr (a :: Γ) (.scalar .bool)) (δ : ℚ) (pos : 0 < δ)
    (check : Binding.Reduction (.lam (.conditional (.defined step) condition (.scalar (.bool true)))) (.lam (.scalar (.bool true))))
    (after : ∀ ξ (ρ : Binding.Env Γ) (x y : a.denote), step.eval ξ (ρ.cons (some x)) = some y →
      test.eval ξ (ρ.cons (some x)) = rank.eval ξ (ρ.cons (some y)))
    (render : ∀ ξ (ρ : Binding.Env Γ) (x : a.denote), condition.eval ξ (ρ.cons (some x)) =
      rankCheck (rank.eval ξ (ρ.cons (some x))) (test.eval ξ (ρ.cons (some x))) (some (δ : ℝ)))
    (source : ∀ ξ (ρ : Binding.Env Γ) k, src.eval ξ (ρ.cons (some k)) = some (fun x =>
      (step.eval ξ (ρ.cons (some x))).bind k)) :
    Binding.Reduction (.unary (a := .arrow (.arrow a (.distribution b)) (.arrow a (.distribution b)))
      (b := .arrow a (.distribution b)) functionValue (.lam src)) (.lam (.constant (a := .distribution b) none)) := by
  apply reduceFunction src _ functionValue (fun _ _ _ => none) _ (fun _ _ _ => rfl)
  intro ξ ρ
  rw [functionValue_forward _ (source ξ ρ)]
  apply congrArg some
  funext x
  apply if_neg
  apply forward_rank_fails _ (fun y => rank.eval ξ (ρ.cons (some y))) (δ : ℝ) (by exact_mod_cast pos)
  intro y z move
  have h := congrFun (Option.some.inj (check.sound ξ ρ)) y
  change Binding.conditionalValue (Binding.definedValue (step.eval ξ (ρ.cons (some y)))) _ _ = some true at h
  rw [move] at h
  change condition.eval ξ (ρ.cons (some y)) = some true at h
  rw [render, after ξ ρ y z move] at h
  exact rankCheck_true _ _ _ h

end QSym.Distribution.Atomic
