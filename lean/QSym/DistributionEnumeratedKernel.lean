import QSym.DistributionKernelRateDomain
import QSym.SummationRealSelector

/-! An explicit sequence of source inputs can eliminate a recursive
distribution observation. The proof includes the input checks and the
ordinary syntax of the sum presented to the scalar simplifier. -/
noncomputable section
namespace QSym.Distribution.Atomic

def realRay (d x : ℝ) (n : ℕ) : ℝ := x + n*d
def natRay (d x n : ℕ) : ℕ := x + n*d

theorem realRay_start (d x : ℝ) : realRay d x 0 = x := by simp [realRay]
theorem natRay_start (d x : ℕ) : natRay d x 0 = x := by simp [natRay]

theorem realRay_step (left : Bool) {d : ℝ} {v : Option ℝ} (hd : v = some d) (x : ℝ) (n : ℕ) :
    (if left then Value.add v (some (realRay d x n)) else Value.add (some (realRay d x n)) v) =
      some (realRay d x (n+1)) := by
  cases left <;> simp [hd, realRay, Value.add, Nat.cast_succ] <;> ring

theorem natRay_step (left : Bool) {d : ℕ} {v : Option ℕ} (hd : v = some d) (x n : ℕ) :
    (if left then Functions.addN.apply v (some (natRay d x n)) else Functions.addN.apply (some (natRay d x n)) v) =
      some (natRay d x (n+1)) := by
  cases left <;> simp [hd, natRay, Functions.addN, Function2.apply, Nat.succ_mul] <;> omega

theorem realRay_index {x d : ℝ} {start stride : Option ℝ} (hx : start = some x) (hd : stride = some d) (n : ℕ) :
    Value.add start (Value.mul (Summation.realIndexN (some n)) stride) = some (realRay d x n) := by
  simp [hx, hd, Summation.realIndexN, Summation.realIndexZ, Functions.castNZ, Functions.castZQ,
    Functions.castQR, Function1.apply, realRay, Value.add, Value.mul]

theorem natRay_index {x d : ℕ} {start stride : Option ℕ} (hx : start = some x) (hd : stride = some d) (n : ℕ) :
    Functions.addN.apply start (Functions.mulN.apply (some n) stride) = some (natRay d x n) := by
  simp [hx, hd, Functions.addN, Functions.mulN, Function2.apply, natRay]

theorem reduce_enumerated_with_domain {a b : Binding.Ty}
    (src : Binding.Expr (.arrow a (.distribution b) :: Γ) (.arrow a (.distribution b)))
    (seed : Binding.Expr (a :: Γ) (.distribution b)) (step : Binding.Expr (a :: Γ) a)
    (rate : Binding.Expr Γ (.scalar .real)) (arg : Binding.Expr Γ a) (index : Binding.Expr (.scalar .natural :: Γ) a)
    (observe : Binding.Expr (.distribution b :: Γ) (.scalar .real))
    (row : Binding.Expr (.scalar .natural :: Γ) (.scalar .real)) (input total out : Binding.Expr Γ (.scalar .real))
    (path : a.denote → ℕ → a.denote) (start : ∀ x, path x 0 = x)
    (advance : ∀ ξ (ρ : Binding.Env Γ) x n, step.eval ξ (ρ.cons (some (path x n))) = some (path x (n+1)))
    (enumerate : ∀ ξ (ρ : Binding.Env Γ) x, arg.eval ξ ρ = some x → ∀ n, index.eval ξ (ρ.cons (some n)) = some (path x n))
    (admit : ∀ ξ (ρ : Binding.Env (a :: Γ)), Admissible (seed.eval ξ ρ))
    (countable : ∀ ξ (ρ : Binding.Env Γ), CountableObservation (fun d => observe.eval ξ (ρ.cons d)))
    (source : ∀ ξ (ρ : Binding.Env Γ) k, src.eval ξ (ρ.cons (some k)) = some (fun y =>
      affineRow false (seed.eval ξ (ρ.cons (some y))) (rate.eval ξ ρ) ((step.eval ξ (ρ.cons (some y))).bind k)))
    (original : ∀ ξ (ρ : Binding.Env Γ), input.eval ξ ρ = observe.eval ξ (ρ.cons (a := .distribution b)
      ((functionValue (some (fun k => src.eval ξ (ρ.cons (some k))))).bind (fun k => (arg.eval ξ ρ).bind k))))
    (terms : ∀ ξ (ρ : Binding.Env Γ) n, row.eval ξ (ρ.cons (some n)) =
      Value.mul (Functions.powRN.apply (rate.eval ξ ρ) (some n))
        (observe.eval ξ (ρ.cons (a := .distribution b) ((index.eval ξ (ρ.cons (some n))).bind (fun y => seed.eval ξ (ρ.cons (some y)))))))
    (sum : ∀ ξ (ρ : Binding.Env Γ), total.eval ξ ρ = Summation.value norm (some (fun n => row.eval ξ (ρ.cons (some n)))))
    (domain : ∀ ξ (ρ : Binding.Env Γ), Binding.guardValue (Value.le (some ((0 : ℤ) : ℝ)) (rate.eval ξ ρ))
      (total.eval ξ ρ) = out.eval ξ ρ) : Binding.Reduction input (.seq arg out) := by
  apply Binding.Reduction.ofEq
  intro ξ ρ
  rw [original]
  change _ = (arg.eval ξ ρ).bind (fun _ => out.eval ξ ρ)
  cases hx : arg.eval ξ ρ with
  | none => cases functionValue (some (fun k => src.eval ξ (ρ.cons (some k)))) <;> exact (countable ξ ρ).finite.missing
  | some x =>
    let s := fun y => seed.eval ξ (ρ.cons (some y))
    let t := fun y => step.eval ξ (ρ.cons (some y))
    have observed := (countable ξ ρ).constant_index s (rate.eval ξ ρ) t (path x)
      (fun _ => admit ξ _) (advance ξ ρ x) (source ξ ρ)
    simp only [start] at observed
    simp only [Option.some_bind]
    rw [observed, ← domain, sum]
    apply congrArg (Binding.guardValue _)
    congr 2
    funext n
    simp only [s, terms, enumerate ξ ρ x hx n, Option.some_bind]

theorem reduce_enumerated_kernel {a b : Binding.Ty}
    (src : Binding.Expr (.arrow a (.distribution b) :: Γ) (.arrow a (.distribution b)))
    (seed : Binding.Expr (a :: Γ) (.distribution b)) (step : Binding.Expr (a :: Γ) a)
    (rate : Binding.Expr Γ (.scalar .real)) (arg : Binding.Expr Γ a) (index : Binding.Expr (.scalar .natural :: Γ) a)
    (observe : Binding.Expr (.distribution b :: Γ) (.scalar .real))
    (row : Binding.Expr (.scalar .natural :: Γ) (.scalar .real)) (input total : Binding.Expr Γ (.scalar .real))
    (path : a.denote → ℕ → a.denote) (start : ∀ x, path x 0 = x)
    (advance : ∀ ξ (ρ : Binding.Env Γ) x n, step.eval ξ (ρ.cons (some (path x n))) = some (path x (n+1)))
    (enumerate : ∀ ξ (ρ : Binding.Env Γ) x, arg.eval ξ ρ = some x → ∀ n, index.eval ξ (ρ.cons (some n)) = some (path x n))
    (q : ℚ) (hq : 0 ≤ q) (ratio : ∀ ξ ρ, rate.eval ξ ρ = some (q : ℝ))
    (admit : ∀ ξ (ρ : Binding.Env (a :: Γ)), Admissible (seed.eval ξ ρ))
    (countable : ∀ ξ (ρ : Binding.Env Γ), CountableObservation (fun d => observe.eval ξ (ρ.cons d)))
    (source : ∀ ξ (ρ : Binding.Env Γ) k, src.eval ξ (ρ.cons (some k)) = some (fun y =>
      affineRow false (seed.eval ξ (ρ.cons (some y))) (rate.eval ξ ρ) ((step.eval ξ (ρ.cons (some y))).bind k)))
    (original : ∀ ξ (ρ : Binding.Env Γ), input.eval ξ ρ = observe.eval ξ (ρ.cons (a := .distribution b)
      ((functionValue (some (fun k => src.eval ξ (ρ.cons (some k))))).bind (fun k => (arg.eval ξ ρ).bind k))))
    (terms : ∀ ξ (ρ : Binding.Env Γ) n, row.eval ξ (ρ.cons (some n)) =
      Value.mul (Functions.powRN.apply (rate.eval ξ ρ) (some n))
        (observe.eval ξ (ρ.cons (a := .distribution b) ((index.eval ξ (ρ.cons (some n))).bind (fun y => seed.eval ξ (ρ.cons (some y)))))))
    (sum : ∀ ξ (ρ : Binding.Env Γ), total.eval ξ ρ = Summation.value norm (some (fun n => row.eval ξ (ρ.cons (some n))))) :
    Binding.Reduction input (.seq arg total) := by
  apply reduce_enumerated_with_domain src seed step rate arg index observe row input total total path start advance enumerate
    admit countable source original terms sum
  intro ξ ρ
  have nonneg : 0 ≤ (q : ℝ) := by exact_mod_cast hq
  simp [ratio, Value.le, Binding.guardValue, nonneg]

end QSym.Distribution.Atomic
