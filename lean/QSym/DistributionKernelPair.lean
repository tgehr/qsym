import QSym.DistributionPartialOrbit

/-! A checked cycle of two recursive states can be observed by summing its
even and odd emissions. The transition may be partial everywhere else. -/
noncomputable section
namespace QSym.Distribution.Atomic
variable {ι κ α : Type}

/-- Agreement after a change of state index at every finite round gives
equality of the entire reified distribution, including visited points. -/
theorem kernelValueAt_reindex (left : (ι → Option (D α)) → ι → Option (D α))
    (right : (κ → Option (D α)) → κ → Option (D α)) (index : κ → ι)
    (same : ∀ k l, (∀ j, k (index j) = l j) → ∀ j, left k (index j) = right l j) (j : κ) :
    kernelValueAt left (index j) = kernelValueAt right j := by
  have stages (n : ℕ) : ∀ i, iterateKernel left n (index i) = iterateKernel right n i := by
    induction n with
    | zero => exact fun _ => rfl
    | succ n ih => exact same _ _ ih
  exact congrArg limitValue (funext fun n => stages n j)

private theorem bool_kernel_series {o : Option (D α) → Option ℝ} (h : CountableObservation o)
    (s : Bool → Option (D α)) (admit : ∀ j, Admissible (s j)) (rate : Bool → ℝ) (nonneg : ∀ j, 0 ≤ rate j) :
    o (kernelValueAt (orbitBody s rate Bool.not) false) = o (orbitSeries s rate Bool.not false) := by
  classical
  by_cases all : ∀ j, (s j).isSome
  · choose d hd using fun j => Option.isSome_iff_exists.mp (all j)
    choose m hm using fun j => admit j (d j) (hd j)
    exact h.kernel_orbit_on s _ _ m Set.univ (Set.mapsTo_univ _ _) (fun j _ => ⟨d j, hd j, hm j⟩)
      (fun j _ => nonneg j) (Set.mem_univ false)
  · obtain ⟨j, hj⟩ := not_forall.mp all
    have absent := Option.not_isSome_iff_eq_none.mp hj
    have fail : ∃ n, iterateKernel (orbitBody s rate Bool.not) n false = none := by
      cases j with
      | false => exact ⟨1, by change addValue (s false) _ = none; rw [absent]; rfl⟩
      | true =>
        refine ⟨2, ?_⟩
        change addValue (s false) (scaleValue (some (rate false)) (addValue (s true) _)) = none
        rw [absent, add_none_left, scale_none_right, add_none_right]
    obtain ⟨n, hn⟩ := fail
    rw [kernelValueAt, limitValue_missing hn, h.finite.missing, orbitSeries, h.natSum]
    obtain ⟨i, hit⟩ : ∃ i : ℕ, Bool.not^[i] false = j := by cases j <;> first | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩
    symm
    apply Summation.undefined_term norm _ i
    change o (scaleValue _ (s (Bool.not^[i] false))) = none
    rw [hit, absent, scale_none_right, h.finite.missing]

theorem CountableObservation.function_pair_rates {o : Option (D α) → Option ℝ} (h : CountableObservation o)
    (s : ι → Option (D α)) (sourceRate : ι → Option ℝ) (next : ι → Option ι) (x y : ι) (r : Bool → ℝ) (nonneg : ∀ j, 0 ≤ r j)
    (rx : sourceRate x = some (r false)) (ry : sourceRate y = some (r true))
    (sx : Admissible (s x)) (sy : Admissible (s y)) (xy : next x = some y) (yx : next y = some x)
    {f : (ι → Option (D α)) → Option (ι → Option (D α))}
    (source : ∀ k, f k = some (fun z => affineRow false (s z) (sourceRate z) ((next z).bind k))) :
    o ((functionValue (some f)).bind (· x)) = o (orbitSeries (fun j => s (cond j y x)) r Bool.not false) := by
  let index := fun j => cond j y x
  have same : kernelValueAt (fun k z => affineRow false (s z) (sourceRate z) ((next z).bind k)) x =
      kernelValueAt (orbitBody (fun j => s (index j)) r Bool.not) false := by
    apply kernelValueAt_reindex _ _ index _ false
    intro k l agree j
    cases j with
    | false => change addValue (s x) (scaleValue (sourceRate x) ((next x).bind k)) = addValue (s x) (scaleValue (some (r false)) (l true))
               rw [rx, xy, Option.some_bind, ← agree true]; rfl
    | true => change addValue (s y) (scaleValue (sourceRate y) ((next y).bind k)) = addValue (s y) (scaleValue (some (r true)) (l false))
              rw [ry, yx, Option.some_bind, ← agree false]; rfl
  rw [functionValue_affine_kernel false s sourceRate next source, Option.some_bind]
  exact (congrArg o same).trans (bool_kernel_series h _ (fun j => by cases j <;> assumption) r nonneg)

theorem CountableObservation.function_pair_series {o : Option (D α) → Option ℝ} (h : CountableObservation o)
    (s : ι → Option (D α)) (next : ι → Option ι) (x y : ι) {q : ℝ} (hq : 0 ≤ q)
    (sx : Admissible (s x)) (sy : Admissible (s y)) (xy : next x = some y) (yx : next y = some x)
    {f : (ι → Option (D α)) → Option (ι → Option (D α))}
    (source : ∀ k, f k = some (fun z => affineRow false (s z) (some q) ((next z).bind k))) :
    o ((functionValue (some f)).bind (· x)) = o (orbitSeries (fun j => s (cond j y x)) (fun _ => q) Bool.not false) :=
  h.function_pair_rates s (fun _ => some q) next x y (fun _ => q) (fun _ => hq) rfl rfl sx sy xy yx source

theorem CountableObservation.function_pair_q {o : Option (D α) → Option ℝ} (h : CountableObservation o)
    (s : ι → Option (D α)) (next : ι → Option ι) (arg other : Option ι) (q a b : ℚ)
    (h0 : 0 ≤ q) (h1 : q < 1) (ha : a = (1-q^2)⁻¹) (hb : b = q*a)
    {r u v : Option ℝ} (hr : r = some (q : ℝ)) (hu : u = some (a : ℝ)) (hv : v = some (b : ℝ))
    (admit : ∀ z, Admissible (s z)) (first : arg.bind next = other) (back : other.bind next = arg)
    {f : (ι → Option (D α)) → Option (ι → Option (D α))}
    (source : ∀ k, f k = some (fun z => affineRow false (s z) r ((next z).bind k))) :
    o ((functionValue (some f)).bind (fun k => arg.bind k)) =
      o (addValue (scaleValue u (arg.bind s)) (scaleValue v (other.bind s))) := by
  subst r u v b a
  cases arg with
  | none => subst other; cases functionValue (some f) <;> rfl
  | some x =>
    cases other with
    | none => cases back
    | some y =>
      change next x = some y at first
      change next y = some x at back
      rw [show (some x).bind s = s x from rfl, show (some y).bind s = s y from rfl]
      have series := h.function_pair_series s next x y (q := (q : ℝ)) (by exact_mod_cast h0) (admit x) (admit y) first back source
      rw [h.orbit_pair _ (by exact_mod_cast h0) (by exact_mod_cast h1) (fun j => Bool.not_not j) false] at series
      simpa only [Rat.cast_mul, Rat.cast_inv, Rat.cast_sub, Rat.cast_one, Rat.cast_pow] using series

/-- The source observer is a term under one distribution binder. Naming it
and both endpoints keeps conversion away from the definition of functionValue
while elaborating a front-end certificate. -/
theorem reduce_observed_pair {a b : Binding.Ty} (src : Binding.Expr (.arrow a (.distribution b) :: Γ) (.arrow a (.distribution b)))
    (point : Binding.Expr (a :: Γ) b) (step : Binding.Expr (a :: Γ) a) (arg other : Binding.Expr Γ a)
    (rate even odd : Binding.Expr Γ (.scalar .real)) (observe : Binding.Expr (.distribution b :: Γ) (.scalar .real))
    (input output : Binding.Expr Γ (.scalar .real)) (q u v : ℚ) (h0 : 0 ≤ q) (h1 : q < 1)
    (hu : u = (1-q^2)⁻¹) (hv : v = q*u)
    (qr : ∀ ξ ρ, rate.eval ξ ρ = some (q : ℝ)) (ur : ∀ ξ ρ, even.eval ξ ρ = some (u : ℝ)) (vr : ∀ ξ ρ, odd.eval ξ ρ = some (v : ℝ))
    (first : Binding.Reduction (.app (.lam step) arg) other) (back : Binding.Reduction (.app (.lam step) other) arg)
    (countable : ∀ ξ (ρ : Binding.Env Γ), CountableObservation (fun d => observe.eval ξ (ρ.cons d)))
    (source : ∀ ξ (ρ : Binding.Env Γ) k, src.eval ξ (ρ.cons (some k)) = some (fun y =>
      affineRow false (diracValue (point.eval ξ (ρ.cons (some y)))) (rate.eval ξ ρ) ((step.eval ξ (ρ.cons (some y))).bind k)))
    (original : ∀ ξ (ρ : Binding.Env Γ), input.eval ξ ρ = observe.eval ξ (ρ.cons (a := .distribution b)
      ((functionValue (some (fun k => src.eval ξ (ρ.cons (some k))))).bind (fun k => (arg.eval ξ ρ).bind k))))
    (result : ∀ ξ (ρ : Binding.Env Γ), output.eval ξ ρ = observe.eval ξ (ρ.cons (a := .distribution b) (addValue
      (scaleValue (even.eval ξ ρ) ((arg.eval ξ ρ).bind fun y => diracValue (point.eval ξ (ρ.cons (some y)))))
      (scaleValue (odd.eval ξ ρ) ((other.eval ξ ρ).bind fun y => diracValue (point.eval ξ (ρ.cons (some y)))))))) :
    Binding.Reduction input output := by
  apply Binding.Reduction.ofEq
  intro ξ ρ
  rw [original, result]
  exact (countable ξ ρ).function_pair_q (fun y => diracValue (point.eval ξ (ρ.cons (some y))))
    (fun y => step.eval ξ (ρ.cons (some y))) (arg.eval ξ ρ) (other.eval ξ ρ) q u v h0 h1 hu hv (qr ξ ρ) (ur ξ ρ) (vr ξ ρ)
    (fun y => admissible_dirac (point.eval ξ (ρ.cons (some y)))) (first.sound ξ ρ) (back.sound ξ ρ) (source ξ ρ)

/-- For a noncontracting cycle each phase has to have zero observation.
The two checks keep missing probes strict even when their atom has zero weight. -/
theorem CountableObservation.function_pair_noncontracting {o : Option (D α) → Option ℝ} (h : CountableObservation o)
    (s : ι → Option (D α)) (next : ι → Option ι) (arg other : Option ι) (q : ℚ)
    (h1 : 1 ≤ q) {r : Option ℝ} (hr : r = some (q : ℝ))
    (admit : ∀ z, Admissible (s z)) (first : arg.bind next = other) (back : other.bind next = arg)
    {f : (ι → Option (D α)) → Option (ι → Option (D α))}
    (source : ∀ k, f k = some (fun z => affineRow false (s z) r ((next z).bind k))) :
    o ((functionValue (some f)).bind (fun k => arg.bind k)) = Value.add
      (Binding.guardValue (Value.not (Value.nonzero (o (arg.bind s)))) (some ((0 : ℤ) : ℝ)))
      (Binding.guardValue (Value.not (Value.nonzero (o (other.bind s)))) (some ((0 : ℤ) : ℝ))) := by
  subst r
  cases arg with
  | none =>
    subst other
    cases functionValue (some f) <;> simp only [Option.none_bind, Option.some_bind, h.finite.missing] <;> rfl
  | some x =>
    cases other with
    | none => cases back
    | some y =>
      change next x = some y at first
      change next y = some x at back
      have pos : 1 ≤ (q : ℝ) := by exact_mod_cast h1
      have series := h.function_pair_series s next x y (zero_le_one.trans pos) (admit x) (admit y) first back source
      rw [h.orbit_pair_noncontracting _ pos (fun j => Bool.not_not j) false] at series
      simpa only [Int.cast_zero] using series

theorem reduce_noncontracting_pair {a b : Binding.Ty} (src : Binding.Expr (.arrow a (.distribution b) :: Γ) (.arrow a (.distribution b)))
    (point : Binding.Expr (a :: Γ) b) (step : Binding.Expr (a :: Γ) a) (arg other : Binding.Expr Γ a)
    (rate : Binding.Expr Γ (.scalar .real)) (observe : Binding.Expr (.distribution b :: Γ) (.scalar .real))
    (input output : Binding.Expr Γ (.scalar .real)) (q : ℚ) (h1 : 1 ≤ q) (qr : ∀ ξ ρ, rate.eval ξ ρ = some (q : ℝ))
    (first : Binding.Reduction (.app (.lam step) arg) other) (back : Binding.Reduction (.app (.lam step) other) arg)
    (countable : ∀ ξ (ρ : Binding.Env Γ), CountableObservation (fun d => observe.eval ξ (ρ.cons d)))
    (source : ∀ ξ (ρ : Binding.Env Γ) k, src.eval ξ (ρ.cons (some k)) = some (fun y =>
      affineRow false (diracValue (point.eval ξ (ρ.cons (some y)))) (rate.eval ξ ρ) ((step.eval ξ (ρ.cons (some y))).bind k)))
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
  exact (countable ξ ρ).function_pair_noncontracting (fun y => diracValue (point.eval ξ (ρ.cons (some y))))
    (fun y => step.eval ξ (ρ.cons (some y))) (arg.eval ξ ρ) (other.eval ξ ρ) q h1 (qr ξ ρ)
    (fun y => admissible_dirac (point.eval ξ (ρ.cons (some y)))) (first.sound ξ ρ) (back.sound ξ ρ) (source ξ ρ)

end QSym.Distribution.Atomic
