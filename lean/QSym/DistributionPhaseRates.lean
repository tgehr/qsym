import QSym.DistributionKernelPair

/-! Each state in a two-cycle can have its own continuation coefficient.
One full traversal multiplies the two coefficients. -/
noncomputable section
namespace QSym.Distribution.Atomic

private theorem reach_pair_even (r : Bool → ℝ) (n : ℕ) (j : Bool) :
    reachWeight r Bool.not (2*n) j = (r j * r (!j))^n := by
  induction n with
  | zero => simp [reachWeight]
  | succ n ih =>
    rw [Nat.mul_succ]
    change r j * (r (!j) * reachWeight r Bool.not (2*n) (!(!j))) = _
    rw [Bool.not_not, ih, pow_succ]; ring

private theorem phase_sums (r : Bool → ℝ) (t : Bool → Option ℝ) :
    Summation.value norm (some (fun n : ℕ => Value.mul (some (reachWeight r Bool.not n false)) (t (Bool.not^[n] false)))) =
    Value.add (Summation.value norm (some (fun n : ℕ => Value.mul (some ((r false * r true)^n)) (t false))))
      (Summation.value norm (some (fun n : ℕ => Value.mul (some ((r false * r true)^n)) (Value.mul (some (r false)) (t true))))) := by
  rw [Summation.even_odd]
  have inv : Function.Involutive Bool.not := Bool.not_not
  have even (n : ℕ) : Value.mul (some (reachWeight r Bool.not (2*n) false)) (t (Bool.not^[2*n] false)) =
      Value.mul (some ((r false*r true)^n)) (t false) := by rw [reach_pair_even, inv.iterate_two_mul]; rfl
  have odd (n : ℕ) : Value.mul (some (reachWeight r Bool.not (2*n+1) false)) (t (Bool.not^[2*n+1] false)) =
      Value.mul (some ((r false*r true)^n)) (Value.mul (some (r false)) (t true)) := by
    rw [reachWeight, reach_pair_even, inv.iterate_bit1]
    change Value.mul (some (r false * (r true * r false)^n)) (t true) = _
    cases t true <;> simp [Value.mul, mul_left_comm, mul_comm, mul_assoc]
  simp_rw [even, odd]

theorem CountableObservation.pair_rates_contract {o : Option (D α) → Option ℝ} (h : CountableObservation o)
    (s : Bool → Option (D α)) (r : Bool → ℝ) (nonneg : ∀ j, 0 ≤ r j) (small : r false * r true < 1) :
    o (orbitSeries s r Bool.not false) = o (addValue (scaleValue (some (1-r false*r true)⁻¹) (s false))
      (scaleValue (some (r false*(1-r false*r true)⁻¹)) (s true))) := by
  have contracts : ‖r false*r true‖ < 1 := by
    rwa [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (nonneg false) (nonneg true))]
  cases h.finite with
  | absent missing => rw [missing, missing]
  | linear p =>
    rw [orbitSeries, h.natSum, p.add]
    simp only [p.scale]
    rw [phase_sums r (fun j => o (s j)), weighted_geometric contracts, weighted_geometric contracts]
    cases o (s true) <;> simp [Value.mul, mul_left_comm, mul_assoc]

theorem CountableObservation.pair_rates_unbounded {o : Option (D α) → Option ℝ} (h : CountableObservation o)
    (s : Bool → Option (D α)) (r : Bool → ℝ) (large : 1 ≤ r false * r true) :
    o (orbitSeries s r Bool.not false) = Value.add
      (Binding.guardValue (Value.not (Value.nonzero (o (s false)))) (some (0 : ℝ)))
      (Binding.guardValue (Value.not (Value.nonzero (o (s true)))) (some (0 : ℝ))) := by
  rw [guard_zero, guard_zero]
  cases h.finite with
  | absent missing => simp [missing, Value.add]
  | linear p =>
    rw [orbitSeries, h.natSum]
    simp only [p.scale]
    rw [phase_sums r (fun j => o (s j)), geometric_noncontracting _ large, geometric_noncontracting _ large]
    have different : r false ≠ 0 := by
      intro zero
      rw [zero, zero_mul] at large
      exact (not_le_of_gt (zero_lt_one : (0 : ℝ) < 1)) large
    have test : Value.mul (some (r false)) (o (s true)) = some 0 ↔ o (s true) = some 0 := by
      cases o (s true) <;> simp [Value.mul, different]
    rw [if_congr test rfl rfl]

theorem CountableObservation.function_pair_rates_q {o : Option (D α) → Option ℝ} (h : CountableObservation o)
    (s : ι → Option (D α)) (rate : ι → Option ℝ) (next : ι → Option ι) (arg other : Option ι) (q r u v : ℚ)
    (hq : 0 ≤ q) (hr : 0 ≤ r) (small : q*r < 1) (hu : u = (1-q*r)⁻¹) (hv : v = q*u)
    (rq : arg.bind rate = some (q : ℝ)) (rr : other.bind rate = some (r : ℝ)) {a b : Option ℝ}
    (ha : a = some (u : ℝ)) (hb : b = some (v : ℝ)) (admit : ∀ z, Admissible (s z))
    (first : arg.bind next = other) (back : other.bind next = arg)
    {f : (ι → Option (D α)) → Option (ι → Option (D α))}
    (source : ∀ k, f k = some (fun z => affineRow false (s z) (rate z) ((next z).bind k))) :
    o ((functionValue (some f)).bind (fun k => arg.bind k)) =
      o (addValue (scaleValue a (arg.bind s)) (scaleValue b (other.bind s))) := by
  subst a b v u
  cases arg with
  | none => cases rq
  | some x =>
    cases other with
    | none => cases rr
    | some y =>
      let phases := fun j => cond j (r : ℝ) (q : ℝ)
      have nn : ∀ j, 0 ≤ phases j := by
        intro j
        cases j
        · change 0 ≤ (q : ℝ); exact_mod_cast hq
        · change 0 ≤ (r : ℝ); exact_mod_cast hr
      have contracts : phases false * phases true < 1 := by change (q : ℝ) * (r : ℝ) < 1; exact_mod_cast small
      have observed := h.function_pair_rates s rate next x y phases nn rq rr (admit x) (admit y) first back source
      rw [h.pair_rates_contract _ phases nn contracts] at observed
      simpa only [Rat.cast_mul, Rat.cast_inv, Rat.cast_sub, Rat.cast_one] using observed

theorem CountableObservation.function_pair_rates_unbounded {o : Option (D α) → Option ℝ} (h : CountableObservation o)
    (s : ι → Option (D α)) (rate : ι → Option ℝ) (next : ι → Option ι) (arg other : Option ι) (q r : ℚ)
    (hq : 0 ≤ q) (hr : 0 ≤ r) (large : 1 ≤ q*r)
    (rq : arg.bind rate = some (q : ℝ)) (rr : other.bind rate = some (r : ℝ))
    (admit : ∀ z, Admissible (s z))
    (first : arg.bind next = other) (back : other.bind next = arg)
    {f : (ι → Option (D α)) → Option (ι → Option (D α))}
    (source : ∀ k, f k = some (fun z => affineRow false (s z) (rate z) ((next z).bind k))) :
    o ((functionValue (some f)).bind (fun k => arg.bind k)) =
      Value.add (Binding.guardValue (Value.not (Value.nonzero (o (arg.bind s)))) (some ((0 : ℤ) : ℝ)))
        (Binding.guardValue (Value.not (Value.nonzero (o (other.bind s)))) (some ((0 : ℤ) : ℝ))) := by
  cases arg with
  | none => cases rq
  | some x =>
    cases other with
    | none => cases rr
    | some y =>
      let phases := fun j => cond j (r : ℝ) (q : ℝ)
      have nn : ∀ j, 0 ≤ phases j := by
        intro j
        cases j
        · change 0 ≤ (q : ℝ); exact_mod_cast hq
        · change 0 ≤ (r : ℝ); exact_mod_cast hr
      have diverges : 1 ≤ phases false * phases true := by change 1 ≤ (q : ℝ) * (r : ℝ); exact_mod_cast large
      have observed := h.function_pair_rates s rate next x y phases nn rq rr (admit x) (admit y) first back source
      rw [h.pair_rates_unbounded _ phases diverges] at observed
      simpa only [Int.cast_zero] using observed

theorem reduce_pair_rates {a b : Binding.Ty} (src : Binding.Expr (.arrow a (.distribution b) :: Γ) (.arrow a (.distribution b)))
    (point : Binding.Expr (a :: Γ) b) (step : Binding.Expr (a :: Γ) a) (arg other : Binding.Expr Γ a)
    (rate : Binding.Expr (a :: Γ) (.scalar .real)) (even odd : Binding.Expr Γ (.scalar .real))
    (observe : Binding.Expr (.distribution b :: Γ) (.scalar .real)) (input output : Binding.Expr Γ (.scalar .real)) (q r u v : ℚ)
    (hq : 0 ≤ q) (hr : 0 ≤ r) (small : q*r < 1) (hu : u = (1-q*r)⁻¹) (hv : v = q*u)
    (rq : ∀ ξ ρ, (Binding.Expr.app (.lam rate) arg).eval ξ ρ = some (q : ℝ))
    (rr : ∀ ξ ρ, (Binding.Expr.app (.lam rate) other).eval ξ ρ = some (r : ℝ))
    (ur : ∀ ξ ρ, even.eval ξ ρ = some (u : ℝ)) (vr : ∀ ξ ρ, odd.eval ξ ρ = some (v : ℝ))
    (first : Binding.Reduction (.app (.lam step) arg) other) (back : Binding.Reduction (.app (.lam step) other) arg)
    (countable : ∀ ξ (ρ : Binding.Env Γ), CountableObservation (fun d => observe.eval ξ (ρ.cons d)))
    (source : ∀ ξ (ρ : Binding.Env Γ) k, src.eval ξ (ρ.cons (some k)) = some (fun y =>
      affineRow false (diracValue (point.eval ξ (ρ.cons (some y)))) (rate.eval ξ (ρ.cons (some y))) ((step.eval ξ (ρ.cons (some y))).bind k)))
    (original : ∀ ξ (ρ : Binding.Env Γ), input.eval ξ ρ = observe.eval ξ (ρ.cons (a := .distribution b)
      ((functionValue (some (fun k => src.eval ξ (ρ.cons (some k))))).bind (fun k => (arg.eval ξ ρ).bind k))))
    (result : ∀ ξ (ρ : Binding.Env Γ), output.eval ξ ρ = observe.eval ξ (ρ.cons (a := .distribution b) (addValue
      (scaleValue (even.eval ξ ρ) ((arg.eval ξ ρ).bind fun y => diracValue (point.eval ξ (ρ.cons (some y)))))
      (scaleValue (odd.eval ξ ρ) ((other.eval ξ ρ).bind fun y => diracValue (point.eval ξ (ρ.cons (some y)))))))) :
    Binding.Reduction input output := by
  apply Binding.Reduction.ofEq
  intro ξ ρ
  rw [original, result]
  exact (countable ξ ρ).function_pair_rates_q (fun y => diracValue (point.eval ξ (ρ.cons (some y))))
    (fun y => rate.eval ξ (ρ.cons (some y))) (fun y => step.eval ξ (ρ.cons (some y)))
    (arg.eval ξ ρ) (other.eval ξ ρ) q r u v hq hr small hu hv (rq ξ ρ) (rr ξ ρ) (ur ξ ρ) (vr ξ ρ)
    (fun y => admissible_dirac (point.eval ξ (ρ.cons (some y)))) (first.sound ξ ρ) (back.sound ξ ρ) (source ξ ρ)

theorem reduce_unbounded_pair_rates {a b : Binding.Ty} (src : Binding.Expr (.arrow a (.distribution b) :: Γ) (.arrow a (.distribution b)))
    (point : Binding.Expr (a :: Γ) b) (step : Binding.Expr (a :: Γ) a) (arg other : Binding.Expr Γ a)
    (rate : Binding.Expr (a :: Γ) (.scalar .real)) (observe : Binding.Expr (.distribution b :: Γ) (.scalar .real))
    (input output : Binding.Expr Γ (.scalar .real)) (q r : ℚ)
    (hq : 0 ≤ q) (hr : 0 ≤ r) (large : 1 ≤ q*r)
    (rq : ∀ ξ ρ, (Binding.Expr.app (.lam rate) arg).eval ξ ρ = some (q : ℝ))
    (rr : ∀ ξ ρ, (Binding.Expr.app (.lam rate) other).eval ξ ρ = some (r : ℝ))
    (first : Binding.Reduction (.app (.lam step) arg) other) (back : Binding.Reduction (.app (.lam step) other) arg)
    (countable : ∀ ξ (ρ : Binding.Env Γ), CountableObservation (fun d => observe.eval ξ (ρ.cons d)))
    (source : ∀ ξ (ρ : Binding.Env Γ) k, src.eval ξ (ρ.cons (some k)) = some (fun y =>
      affineRow false (diracValue (point.eval ξ (ρ.cons (some y)))) (rate.eval ξ (ρ.cons (some y))) ((step.eval ξ (ρ.cons (some y))).bind k)))
    (original : ∀ ξ (ρ : Binding.Env Γ), input.eval ξ ρ = observe.eval ξ (ρ.cons (a := .distribution b)
      ((functionValue (some (fun k => src.eval ξ (ρ.cons (some k))))).bind (fun k => (arg.eval ξ ρ).bind k))))
    (result : ∀ ξ (ρ : Binding.Env Γ), output.eval ξ ρ =
      let probe := fun (i : Option a.denote) => observe.eval ξ (ρ.cons (a := .distribution b)
        (i.bind fun y => diracValue (point.eval ξ (ρ.cons (some y)))))
      let requireZero := fun value => Binding.guardValue (Value.not (Value.nonzero value)) (some ((0 : ℤ) : ℝ))
      Value.add (requireZero (probe (arg.eval ξ ρ))) (requireZero (probe (other.eval ξ ρ)))) :
    Binding.Reduction input output := by
  apply Binding.Reduction.ofEq
  intro ξ ρ
  rw [original, result]
  exact (countable ξ ρ).function_pair_rates_unbounded (fun y => diracValue (point.eval ξ (ρ.cons (some y))))
    (fun y => rate.eval ξ (ρ.cons (some y))) (fun y => step.eval ξ (ρ.cons (some y)))
    (arg.eval ξ ρ) (other.eval ξ ρ) q r hq hr large (rq ξ ρ) (rr ξ ρ)
    (fun y => admissible_dirac (point.eval ξ (ρ.cons (some y)))) (first.sound ξ ρ) (back.sound ξ ρ) (source ξ ρ)

end QSym.Distribution.Atomic
