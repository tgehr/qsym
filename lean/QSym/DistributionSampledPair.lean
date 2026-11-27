import QSym.DistributionPhaseRates

/-! A two-state loop needs atomic presentations only for the two emissions
that its checked transitions reach. Each full source emission is simplified
at its own input before testing this condition. -/
noncomputable section
namespace QSym.Distribution.Atomic

def AdmissibleExpr {b : Binding.Ty} (e : Binding.Expr Γ (.distribution b)) : Prop :=
  ∀ ξ (ρ : Binding.Env Γ), Admissible (e.eval ξ ρ)

theorem checked_sample_rate {a : Binding.Ty} (rate : Binding.Expr (a :: Γ) (.scalar .real)) (arg : Binding.Expr Γ a) (r : ℝ)
    (checked : ∀ ξ ρ, (Binding.Expr.app (.lam rate) arg).eval ξ ρ = some r) (ξ : QSym.Env) (ρ : Binding.Env Γ)
    (x : a.denote) (present : arg.eval ξ ρ = some x) : rate.eval ξ (ρ.cons (some x)) = some r := by
  have value := checked ξ ρ
  change (arg.eval ξ ρ).bind (fun y => rate.eval ξ (ρ.cons (some y))) = some r at value
  simpa only [present, Option.some_bind] using value

def phaseRate (q r : ℚ) (j : Bool) : ℝ := cond j (r : ℝ) (q : ℝ)

theorem phaseRate_nonnegative (q r : ℚ) (hq : 0 ≤ q) (hr : 0 ≤ r) (j : Bool) : 0 ≤ phaseRate q r j := by
  cases j
  · change 0 ≤ (q : ℝ); exact_mod_cast hq
  · change 0 ≤ (r : ℝ); exact_mod_cast hr

theorem sampled_pair_sum {b : Binding.Ty} (left right : Binding.Expr Γ (.distribution b))
    (observe : Binding.Expr (.distribution b :: Γ) (.scalar .real)) (out even odd : Binding.Expr Γ (.scalar .real))
    (q r u v : ℚ) (hq : 0 ≤ q) (hr : 0 ≤ r) (small : q*r < 1) (hu : u = (1-q*r)⁻¹) (hv : v = q*u)
    (ur : ∀ ξ ρ, even.eval ξ ρ = some (u : ℝ)) (vr : ∀ ξ ρ, odd.eval ξ ρ = some (v : ℝ))
    (law : ∀ ξ (ρ : Binding.Env Γ), CountableObservation (fun d => observe.eval ξ (ρ.cons d)))
    (render : ∀ ξ (ρ : Binding.Env Γ), out.eval ξ ρ = observe.eval ξ (ρ.cons (a := .distribution b)
      (addValue (scaleValue (even.eval ξ ρ) (left.eval ξ ρ)) (scaleValue (odd.eval ξ ρ) (right.eval ξ ρ))))) :
    ∀ ξ (ρ : Binding.Env Γ), observe.eval ξ (ρ.cons (a := .distribution b) (orbitSeries
      (fun j => cond j (right.eval ξ ρ) (left.eval ξ ρ)) (phaseRate q r) Bool.not false)) = out.eval ξ ρ := by
  subst v u
  intro ξ ρ
  rw [render, ur, vr]
  have contracts : phaseRate q r false * phaseRate q r true < 1 := by change (q : ℝ)*(r : ℝ) < 1; exact_mod_cast small
  simpa only [Rat.cast_mul, Rat.cast_inv, Rat.cast_sub, Rat.cast_one] using
    (law ξ ρ).pair_rates_contract (fun j => cond j (right.eval ξ ρ) (left.eval ξ ρ)) (phaseRate q r) (phaseRate_nonnegative q r hq hr) contracts

theorem sampled_pair_unbounded {b : Binding.Ty} (left right : Binding.Expr Γ (.distribution b))
    (observe : Binding.Expr (.distribution b :: Γ) (.scalar .real)) (out : Binding.Expr Γ (.scalar .real))
    (q r : ℚ) (large : 1 ≤ q*r)
    (law : ∀ ξ (ρ : Binding.Env Γ), CountableObservation (fun d => observe.eval ξ (ρ.cons d)))
    (render : ∀ ξ (ρ : Binding.Env Γ), out.eval ξ ρ =
      let test := fun d => Binding.guardValue (Value.not (Value.nonzero (observe.eval ξ (ρ.cons d)))) (some ((0 : ℤ) : ℝ))
      Value.add (test (left.eval ξ ρ)) (test (right.eval ξ ρ))) :
    ∀ ξ (ρ : Binding.Env Γ), observe.eval ξ (ρ.cons (a := .distribution b) (orbitSeries
      (fun j => cond j (right.eval ξ ρ) (left.eval ξ ρ)) (phaseRate q r) Bool.not false)) = out.eval ξ ρ := by
  intro ξ ρ
  rw [render]
  have big : 1 ≤ phaseRate q r false * phaseRate q r true := by change 1 ≤ (q : ℝ)*(r : ℝ); exact_mod_cast large
  simpa only [Int.cast_zero] using
    (law ξ ρ).pair_rates_unbounded (fun j => cond j (right.eval ξ ρ) (left.eval ξ ρ)) (phaseRate q r) big

theorem reduce_sampled_pair {a b : Binding.Ty} (src : Binding.Expr (.arrow a (.distribution b) :: Γ) (.arrow a (.distribution b)))
    (seed : Binding.Expr (a :: Γ) (.distribution b)) (step : Binding.Expr (a :: Γ) a) (rate : Binding.Expr (a :: Γ) (.scalar .real))
    (arg other : Binding.Expr Γ a) (left right : Binding.Expr Γ (.distribution b)) (observe : Binding.Expr (.distribution b :: Γ) (.scalar .real))
    (input output : Binding.Expr Γ (.scalar .real)) (r : Bool → ℝ) (nonneg : ∀ j, 0 ≤ r j)
    (rx : ∀ ξ (ρ : Binding.Env Γ) x, arg.eval ξ ρ = some x → rate.eval ξ (ρ.cons (some x)) = some (r false))
    (ry : ∀ ξ (ρ : Binding.Env Γ) y, other.eval ξ ρ = some y → rate.eval ξ (ρ.cons (some y)) = some (r true))
    (first : Binding.Reduction (.app (.lam step) arg) other) (back : Binding.Reduction (.app (.lam step) other) arg)
    (leftRow : Binding.Reduction (.app (.lam seed) arg) left) (rightRow : Binding.Reduction (.app (.lam seed) other) right)
    (validLeft : AdmissibleExpr left) (validRight : AdmissibleExpr right)
    (countable : ∀ ξ (ρ : Binding.Env Γ), CountableObservation (fun d => observe.eval ξ (ρ.cons d)))
    (source : ∀ ξ (ρ : Binding.Env Γ) k, src.eval ξ (ρ.cons (some k)) = some (fun y =>
      affineRow false (seed.eval ξ (ρ.cons (some y))) (rate.eval ξ (ρ.cons (some y))) ((step.eval ξ (ρ.cons (some y))).bind k)))
    (original : ∀ ξ (ρ : Binding.Env Γ), input.eval ξ ρ = observe.eval ξ (ρ.cons (a := .distribution b)
      ((functionValue (some (fun k => src.eval ξ (ρ.cons (some k))))).bind (fun k => (arg.eval ξ ρ).bind k))))
    (answer : ∀ ξ (ρ : Binding.Env Γ), observe.eval ξ (ρ.cons (a := .distribution b)
      (orbitSeries (fun j => cond j (right.eval ξ ρ) (left.eval ξ ρ)) r Bool.not false)) = output.eval ξ ρ) :
    Binding.Reduction input (.seq arg output) := by
  apply Binding.Reduction.ofEq
  intro ξ ρ
  rw [original]
  change _ = (arg.eval ξ ρ).bind fun _ => output.eval ξ ρ
  let f := fun k => src.eval ξ (ρ.cons (some k))
  cases ax : arg.eval ξ ρ with
  | none =>
    cases functionValue (some f) <;> exact (countable ξ ρ).finite.missing
  | some x =>
    let s := fun y => seed.eval ξ (ρ.cons (some y))
    let t := fun y => step.eval ξ (ρ.cons (some y))
    have xy : (arg.eval ξ ρ).bind t = other.eval ξ ρ := first.sound ξ ρ
    have yx : (other.eval ξ ρ).bind t = arg.eval ξ ρ := back.sound ξ ρ
    have lx : (arg.eval ξ ρ).bind s = left.eval ξ ρ := leftRow.sound ξ ρ
    have ly : (other.eval ξ ρ).bind s = right.eval ξ ρ := rightRow.sound ξ ρ
    cases oy : other.eval ξ ρ with
    | none => simp only [oy, ax, Option.none_bind] at yx; contradiction
    | some y =>
      simp only [ax, oy, Option.some_bind] at xy yx lx ly
      have observed := (countable ξ ρ).function_pair_rates s (fun z => rate.eval ξ (ρ.cons (some z)))
        t x y r nonneg (rx ξ ρ x ax) (ry ξ ρ y oy)
        (lx.symm ▸ validLeft ξ ρ) (ly.symm ▸ validRight ξ ρ) xy yx (source ξ ρ)
      have agree : (fun j => s (cond j y x)) = (fun j => cond j (right.eval ξ ρ) (left.eval ξ ρ)) := by
        funext j
        cases j
        · exact lx
        · exact ly
      rw [agree] at observed
      exact observed.trans (answer ξ ρ)

end QSym.Distribution.Atomic
