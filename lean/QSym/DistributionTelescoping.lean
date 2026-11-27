import QSym.DistributionFactorModel
import QSym.DistributionReachWeights
import QSym.DistributionEnumeratedKernel

/-! Source-checked telescoping continuation factors for countable atomic kernels. -/
noncomputable section
namespace QSym.Distribution.Atomic
variable {ι α : Type}

/-- The same orientation is used for a one-step ratio and for the whole prefix. -/
def pathRatio (reverse : Bool) (a b : Option ℝ) : Option ℝ :=
  if reverse then Value.mul a (Value.inv b) else Value.mul b (Value.inv a)

/-- Normalizing a continuation can move its product and reciprocal into ℚ.
The embedding preserves every defined ratio and its missing denominator. -/
theorem cast_quotient (swap : Bool) (a b : Option ℚ) :
    Functions.castQR.apply (if swap then Functions.mulQ.apply (Functions.invQ.apply b) a
      else Functions.mulQ.apply a (Functions.invQ.apply b)) =
      (if swap then Value.mul (Value.inv (Functions.castQR.apply b)) (Functions.castQR.apply a)
       else Value.mul (Functions.castQR.apply a) (Value.inv (Functions.castQR.apply b))) := by
  cases a <;> cases b with
  | none => cases swap <;> simp [Functions.castQR, Functions.invQ, Functions.mulQ, Function1.apply, Function2.apply, Value.mul, Value.inv]
  | some q =>
    by_cases h : q = 0 <;> cases swap <;>
      simp [Functions.castQR, Functions.invQ, Functions.mulQ, Function1.apply, Function2.apply, Value.mul, Value.inv, h]

private def ratio (reverse : Bool) (a b : ℝ) : ℝ := if reverse then a / b else b / a

private theorem ratio_some (reverse : Bool) (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    pathRatio reverse (some a) (some b) = some (ratio reverse a b) := by
  cases reverse <;> simp [pathRatio, ratio, Value.mul, Value.inv, ha.ne', hb.ne', div_eq_mul_inv]

theorem CountableObservation.positive_quotient {o : Option (D α) → Option ℝ} (obs : CountableObservation o)
    (s : ι → Option (D α)) (rate : ι → Option ℝ) (next : ι → Option ι) (index : ℕ → ι)
    (reverse : Bool) (g : ℕ → Option ℝ)
    (admit : ∀ n, Admissible (s (index n))) (pos : ∀ n, ∃ a, g n = some a ∧ 0 < a)
    (form : ∀ n, rate (index n) = pathRatio reverse (g n) (g (n+1)))
    (move : ∀ n, next (index n) = some (index (n+1)))
    {f : (ι → Option (D α)) → Option (ι → Option (D α))}
    (source : ∀ k, f k = some (fun z => affineRow false (s z) (rate z) ((next z).bind k))) :
    o ((functionValue (some f)).bind (· (index 0))) = Summation.value norm (some (fun n =>
      Value.mul (pathRatio reverse (g 0) (g n)) (o (s (index n))))) := by
  choose v gv hv using pos
  let r := fun n => ratio reverse (v n) (v (n+1))
  have positive (n : ℕ) : 0 ≤ r n := by
    cases reverse
    · exact div_nonneg (hv (n+1)).le (hv n).le
    · exact div_nonneg (hv n).le (hv (n+1)).le
  have rates (n : ℕ) : rate (index n) = some (r n) := by
    rw [form, gv, gv, ratio_some _ _ _ (hv n) (hv (n+1))]
  have law : ReachWeights (rate ∘ index) (fun n => pathRatio reverse (g 0) (g n)) := by
    constructor
    · change pathRatio reverse (g 0) (g 0) = some 1
      rw [gv, ratio_some _ _ _ (hv 0) (hv 0)]
      cases reverse <;> simp [ratio, (hv 0).ne']
    · intro n
      simp only [Function.comp_apply, rates, gv, ratio_some _ _ _ (hv 0) (hv n), ratio_some _ _ _ (hv 0) (hv (n+1)), Value.mul]
      congr 1
      cases reverse <;> simp only [r, ratio, Bool.false_eq_true, ↓reduceIte] <;>
        field_simp [(hv 0).ne', (hv n).ne', (hv (n+1)).ne'] <;> ring
  simpa only [law.unique r rates] using obs.indexed_kernel s rate next index r admit positive rates move source

theorem checked_true_at {a : Binding.Ty} (p : Binding.Expr (a :: Γ) (.scalar .bool))
    (h : Binding.Reduction (.lam p) (.lam (.scalar (.bool true)))) (ξ : QSym.Env) (ρ : Binding.Env Γ) (x : a.denote) :
    p.eval ξ (ρ.cons (some x)) = some true :=
  congrFun (Option.some.inj (h.sound ξ ρ)) x

private theorem positive_of_lt (x : Option ℝ) (h : Value.lt (some 0) x = some true) : ∃ a, x = some a ∧ 0 < a := by
  cases x with
  | none => cases h
  | some a => exact ⟨a, rfl, by simpa [Value.lt] using h⟩

def quotientMatch {a : Binding.Ty} (pot other : Binding.Expr (a :: Γ) (.scalar .real)) (step : Binding.Expr (a :: Γ) a)
    (ξ : QSym.Env) (ρ : Binding.Env Γ) (i : Option a.denote) : Option Bool :=
  Summation.realMatch (other.eval ξ (ρ.cons i)) (pot.eval ξ (ρ.cons (step.eval ξ (ρ.cons i))))

theorem quotientMatch.at_state {a : Binding.Ty} (pot other : Binding.Expr (a :: Γ) (.scalar .real)) (step : Binding.Expr (a :: Γ) a)
    (ξ : QSym.Env) (ρ : Binding.Env Γ) {i : Option a.denote} {y} (h : i = some y)
    (checked : quotientMatch pot other step ξ ρ i = some true) : quotientMatch pot other step ξ ρ (some y) = some true :=
  h ▸ checked

/-- Positivity can be checked on the enumerated execution, or at every
present source state independently of the expression that supplies the start. -/
def QuotientPositive {a : Binding.Ty} (byState : Bool)
    (pot : Binding.Expr (a :: Γ) (.scalar .real)) (index : Binding.Expr (.scalar .natural :: Γ) a) : Prop :=
  if byState then ∀ ξ (ρ : Binding.Env Γ) y, Value.lt (some ((0 : ℤ) : ℝ)) (pot.eval ξ (ρ.cons (some y))) = some true
  else ∀ ξ (ρ : Binding.Env Γ) n, Value.lt (some ((0 : ℤ) : ℝ)) (pot.eval ξ (ρ.cons (index.eval ξ (ρ.cons (some n))))) = some true

theorem reduce_enumerated_quotient_with {a b : Binding.Ty} (byState : Bool)
    (src : Binding.Expr (.arrow a (.distribution b) :: Γ) (.arrow a (.distribution b)))
    (seed : Binding.Expr (a :: Γ) (.distribution b)) (step : Binding.Expr (a :: Γ) a)
    (rate pot other : Binding.Expr (a :: Γ) (.scalar .real))
    (arg : Binding.Expr Γ a) (index : Binding.Expr (.scalar .natural :: Γ) a)
    (observe : Binding.Expr (.distribution b :: Γ) (.scalar .real))
    (row : Binding.Expr (.scalar .natural :: Γ) (.scalar .real)) (input total : Binding.Expr Γ (.scalar .real))
    (reverse swap : Bool) (path : a.denote → ℕ → a.denote) (start : ∀ x, path x 0 = x)
    (advance : ∀ ξ (ρ : Binding.Env Γ) x n, step.eval ξ (ρ.cons (some (path x n))) = some (path x (n+1)))
    (enumerate : ∀ ξ (ρ : Binding.Env Γ) x, arg.eval ξ ρ = some x → ∀ n, index.eval ξ (ρ.cons (some n)) = some (path x n))
    (pos : QuotientPositive byState pot index)
    (same : ∀ ξ (ρ : Binding.Env Γ) n y, index.eval ξ (ρ.cons (some n)) = some y →
      quotientMatch pot other step ξ ρ (some y) = some true)
    (admit : ∀ ξ (ρ : Binding.Env (a :: Γ)), Admissible (seed.eval ξ ρ))
    (countable : ∀ ξ (ρ : Binding.Env Γ), CountableObservation (fun d => observe.eval ξ (ρ.cons d)))
    (factor : ∀ ξ (ρ : Binding.Env (a :: Γ)), let old := pot.eval ξ ρ; let new := other.eval ξ ρ
      let numerator := if reverse then old else new; let denom := if reverse then new else old
      rate.eval ξ ρ = if swap then Value.mul (Value.inv denom) numerator else Value.mul numerator (Value.inv denom))
    (source : ∀ ξ (ρ : Binding.Env Γ) k, src.eval ξ (ρ.cons (some k)) = some (fun y =>
      affineRow false (seed.eval ξ (ρ.cons (some y))) (rate.eval ξ (ρ.cons (some y))) ((step.eval ξ (ρ.cons (some y))).bind k)))
    (original : ∀ ξ (ρ : Binding.Env Γ), input.eval ξ ρ = observe.eval ξ (ρ.cons (a := .distribution b)
      ((functionValue (some (fun k => src.eval ξ (ρ.cons (some k))))).bind (fun k => (arg.eval ξ ρ).bind k))))
    (terms : ∀ ξ (ρ : Binding.Env Γ) n, let i := index.eval ξ (ρ.cons (some n))
      let g := fun z => pot.eval ξ (ρ.cons (some z))
      row.eval ξ (ρ.cons (some n)) = Value.mul (pathRatio reverse ((arg.eval ξ ρ).bind g) (i.bind g))
        (observe.eval ξ (ρ.cons (a := .distribution b) (i.bind (fun z => seed.eval ξ (ρ.cons (some z)))))))
    (sum : ∀ ξ (ρ : Binding.Env Γ), total.eval ξ ρ = Summation.value norm (some (fun n => row.eval ξ (ρ.cons (some n))))) :
    Binding.Reduction input (.seq arg total) := by
  apply Binding.Reduction.ofEq
  intro ξ ρ
  rw [original]
  change _ = (arg.eval ξ ρ).bind (fun _ => total.eval ξ ρ)
  cases hx : arg.eval ξ ρ with
  | none => cases functionValue (some (fun k => src.eval ξ (ρ.cons (some k)))) <;> exact (countable ξ ρ).finite.missing
  | some x =>
    let g := fun n => pot.eval ξ (ρ.cons (some (path x n)))
    have form (n : ℕ) : rate.eval ξ (ρ.cons (some (path x n))) = pathRatio reverse (g n) (g (n+1)) := by
      have eq := Summation.eq_of_realMatch (same ξ ρ n _ (enumerate ξ ρ x hx n))
      simp only [advance] at eq
      dsimp only [g]
      rw [factor, eq]
      cases reverse <;> cases swap <;> simp only [pathRatio, Bool.false_eq_true, ↓reduceIte] <;> try rfl
      all_goals apply Value.mul_comm
    have positive (n : ℕ) : ∃ z, g n = some z ∧ 0 < z := by
      apply positive_of_lt
      cases byState with
      | false =>
        simpa only [g, enumerate ξ ρ x hx n, Int.cast_zero] using pos ξ ρ n
      | true =>
        simpa only [g, Int.cast_zero] using pos ξ ρ (path x n)
    have observed := (countable ξ ρ).positive_quotient _ _ _ (path x) reverse g
      (fun _ => admit ξ _) positive form (advance ξ ρ x) (source ξ ρ)
    rw [start] at observed
    simp only [Option.some_bind]
    rw [observed, sum]
    congr 2
    funext n
    simp only [terms, enumerate ξ ρ x hx n, Option.some_bind, hx, g, start]

abbrev reduce_enumerated_quotient {a b : Binding.Ty} {Γ : List Binding.Ty} :=
  reduce_enumerated_quotient_with (a := a) (b := b) (Γ := Γ) false

end QSym.Distribution.Atomic
