import QSym.DistributionEnumeratedKernel

/-! Positive atomic charge along an orbit obstructs its Lebesgue density at
exactly those points. On an arithmetic progression, a single inverse index
test decides membership even when the total mass diverges. -/
noncomputable section
namespace QSym.Distribution.Atomic
open scoped ENNReal Classical

theorem density_kernelValueAt {body : (ι → Option (D ℝ)) → ι → Option (D ℝ)} {x : ι} {m : Model ℝ}
    (limit : kernelModelAt body x = some m) (y : ℝ) :
    densityAtValue (kernelValueAt body x) (some y) = if m.1 y = 0 then some 0 else none := by
  obtain ⟨s, hs, hx⟩ := limitModel_eq_some_iff.mp limit
  obtain ⟨d, hd, hp⟩ := hs.2 0
  have same : (.zero : D ℝ) = d := Option.some.inj hd
  subst d
  have bot : Presents (.zero : D ℝ) (⊥ : Model ℝ) := ⟨Represents.zero, visited_zero⟩
  have initial : s 0 = ⊥ := (hp.eq_iff bot).mpr (fun _ => rfl)
  rw [kernelValueAt, limitValue_eq hs, hx, density_realizeChain hs hx y (by rw [initial]; rfl)]

theorem density_orbit_on (b : ι → Option (D ℝ)) (r : ι → ℝ) (next : ι → ι) (m : Kernel ι ℝ)
    (live : Set ι) (closed : Set.MapsTo next live live)
    (seed : ∀ z ∈ live, ∃ d, b z = some d ∧ Presents d (m z)) (rate : ∀ z ∈ live, 0 ≤ r z) {x : ι} (hx : x ∈ live) (y : ℝ) :
    densityAtValue (kernelValueAt (orbitBody b r next) x) (some y) =
      if ∀ n, reachWeight (fun z => ENNReal.ofReal (r z)) next n x ≠ 0 → (m (next^[n] x)).1 y = 0
      then some 0 else none := by
  rw [density_kernelValueAt (orbit_limit_on b r next m live closed seed rate hx), kernel_lfp_weight]
  apply if_congr _ rfl rfl
  rw [ENNReal.tsum_eq_zero]
  apply forall_congr'; intro n
  by_cases zero : reachWeight (fun z => ENNReal.ofReal (r z)) next n x = 0 <;> simp [zero]

/-- The enumeration may revisit an atom. One positive contribution already
obstructs the density there. A zero-weight visit alone leaves density zero. -/
theorem density_indexed_diracs {s : ι → Option (D ℝ)} {rate : ι → Option ℝ} {next : ι → Option ι}
    (index : ℕ → ι) (p : ℕ → ℝ) (r : ℕ → ℝ) (nonneg : ∀ n, 0 ≤ r n)
    (emit : ∀ n, s (index n) = diracValue (some (p n))) (rates : ∀ n, rate (index n) = some (r n))
    (move : ∀ n, next (index n) = some (index (n+1))) {f : (ι → Option (D ℝ)) → Option (ι → Option (D ℝ))}
    (source : ∀ k, f k = some (fun z => affineRow false (s z) (rate z) ((next z).bind k))) (y : ℝ) :
    densityAtValue ((functionValue (some f)).bind (· (index 0))) (some y) =
      if ∀ n, reachWeight (fun i => ENNReal.ofReal (r i)) Nat.succ n 0 ≠ 0 → y ≠ p n then some 0 else none := by
  let b := fun n => diracValue (some (p n))
  let m : Kernel ℕ ℝ := fun n => (atom (p n), {p n})
  have same : kernelValueAt (fun k z => affineRow false (s z) (rate z) ((next z).bind k)) (index 0) =
      kernelValueAt (orbitBody b r Nat.succ) 0 := by
    apply kernelValueAt_reindex _ _ index _ 0
    intro k l agree n
    change addValue (s (index n)) (scaleValue (rate (index n)) ((next (index n)).bind k)) = addValue (b n) (scaleValue (some (r n)) (l (n+1)))
    rw [emit, rates, move, Option.some_bind, agree]
  simp only [functionValue_affine_kernel false s rate next source, Option.some_bind]
  rw [same, density_orbit_on b r Nat.succ m Set.univ (Set.mapsTo_univ _ _) (fun n _ =>
    ⟨.dirac (p n), rfl, Represents.dirac _, visited_dirac _⟩) (fun n _ => nonneg n) (Set.mem_univ 0)]
  simp [m, atom, Nat.succ_iterate]

def offRealRay (start query reciprocal : Option ℝ) : Option Bool :=
  let i := Value.mul (Value.add query (Value.mul (some ((-1 : ℤ) : ℝ)) start)) reciprocal
  awayFromAtom (Summation.realIndexN (Functions.floorN.apply i)) i

private theorem off_real_ray (x y d : ℝ) (hd : d ≠ 0) :
    (∀ n : ℕ, y ≠ realRay d x n) ↔ (y-x)*d⁻¹ ≠ (⌊(y-x)*d⁻¹⌋₊ : ℝ) := by
  have eq (n : ℕ) : y = realRay d x n ↔ (y-x)*d⁻¹ = n := by
    rw [← div_eq_mul_inv, div_eq_iff hd]
    dsimp [realRay]; constructor <;> intro h <;> linarith
  constructor
  · intro avoid hit; exact avoid _ ((eq _).mpr hit)
  · intro avoid n hit
    have exactIndex := (eq n).mp hit
    exact avoid (by rw [exactIndex, Nat.floor_natCast])

theorem density_real_ray_guard (x y d : ℝ) (hd : d ≠ 0) :
    Binding.guardValue (offRealRay (some x) (some y) (some d⁻¹)) (some ((0 : ℤ) : ℝ)) =
      if ∀ n : ℕ, y ≠ realRay d x n then some 0 else none := by
  rw [if_congr (off_real_ray x y d hd) rfl rfl]
  simp [offRealRay, awayFromAtom, Summation.realIndexN, Summation.realIndexZ, Functions.floorN, Functions.castNZ,
    Functions.castZQ, Functions.castQR, Function1.apply, Value.mul, Value.add, Value.nonzero, Binding.guardValue,
    ← sub_eq_add_neg, sub_eq_zero]

private theorem ray_guard (first : Bool) (q d x y : ℝ) (hq : 0 ≤ q)
    (kind : if first then q=0 ∨ d=0 else q≠0 ∧ d≠0) :
    (if ∀ n : ℕ, ENNReal.ofReal q ^ n ≠ 0 → y ≠ realRay d x n then some 0 else none) =
      Binding.guardValue (if first then awayFromAtom (some x) (some y) else offRealRay (some x) (some y) (some d⁻¹))
        (some ((0 : ℤ) : ℝ)) := by
  cases first with
  | false =>
    obtain ⟨qn, dn⟩ := kind
    have nz := ENNReal.ofReal_ne_zero_iff.mpr (lt_of_le_of_ne hq qn.symm)
    simpa [pow_ne_zero _ nz] using (density_real_ray_guard x y d dn).symm
  | true =>
    have all : (∀ n : ℕ, ENNReal.ofReal q ^ n ≠ 0 → y ≠ realRay d x n) ↔ y ≠ x := by
      constructor
      · intro h; simpa [realRay] using h 0 (by simp)
      · intro different n hn
        rcases kind with rfl | rfl
        · cases n <;> simp_all [realRay]
        · simpa [realRay] using different
    rw [if_congr all rfl rfl]
    by_cases hit : y=x <;> simp [hit, awayFromAtom, Value.nonzero, Value.add, Value.mul,
      Binding.guardValue, ← sub_eq_add_neg, sub_eq_zero]

theorem ray_reciprocal (d e : ℚ) (eq : e = d⁻¹) {v : Option ℝ} (value : v = some (e : ℝ)) :
    v = some ((d : ℝ)⁻¹) := by simpa only [eq, Rat.cast_inv] using value

theorem natRay_point (d x n : ℕ) : Summation.realIndexN (some (natRay d x n)) = some (realRay (d : ℝ) (x : ℝ) n) := by
  simp [Summation.realIndexN, Summation.realIndexZ, Functions.castNZ, Functions.castZQ, Functions.castQR, Function1.apply, realRay, natRay]

theorem natRay_point_rat (k : ℕ) (d : ℚ) (eq : d = (k : ℚ)) (x n : ℕ) :
    Summation.realIndexN (some (natRay k x n)) = some (realRay (d : ℝ) (x : ℝ) n) := by
  subst d
  simpa using natRay_point k x n

theorem natRay_origin {v : Option ℕ} {x : ℕ} (present : v = some x) :
    Summation.realIndexN v = some (x : ℝ) := by
  simp [present, Summation.realIndexN, Summation.realIndexZ, Functions.castNZ, Functions.castZQ, Functions.castQR, Function1.apply]

private theorem indexed_ray_guard {s : ι → Option (D ℝ)} {next : ι → Option ι}
    (index : ℕ → ι) (first : Bool) (q d x y : ℝ) (hq : 0 ≤ q)
    (kind : if first then q=0 ∨ d=0 else q≠0 ∧ d≠0)
    (emits : ∀ n, s (index n) = diracValue (some (realRay d x n)))
    (move : ∀ n, next (index n) = some (index (n+1)))
    {f : (ι → Option (D ℝ)) → Option (ι → Option (D ℝ))}
    (source : ∀ k, f k = some (fun z => affineRow false (s z) (some q) ((next z).bind k))) :
    densityAtValue ((functionValue (some f)).bind (· (index 0))) (some y) = Binding.guardValue
      (if first then awayFromAtom (some x) (some y) else offRealRay (some x) (some y) (some d⁻¹))
      (some ((0 : ℤ) : ℝ)) := by
  have obs := density_indexed_diracs (rate := fun _ => some q) index (realRay d x) (fun _ => q)
    (fun _ => hq) emits (fun _ => rfl) move source y
  simp only [reachWeight_const] at obs
  exact obs.trans (ray_guard first q d x y hq kind)

/-- A re-encoded natural index tests the whole positive-weight support. An
initial zero rate or a stationary output reduces the check to the first atom. -/
theorem reduce_ray_density {a : Binding.Ty}
    (src : Binding.Expr (.arrow a (.distribution (.scalar .real)) :: Γ) (.arrow a (.distribution (.scalar .real))))
    (point : Binding.Expr (a :: Γ) (.scalar .real)) (step : Binding.Expr (a :: Γ) a)
    (rate : Binding.Expr Γ (.scalar .real)) (arg : Binding.Expr Γ a)
    (start query inverse input out : Binding.Expr Γ (.scalar .real))
    (path : a.denote → ℕ → a.denote) (origin : a.denote → ℝ) (initial : ∀ x, path x 0 = x)
    (advance : ∀ ξ (ρ : Binding.Env Γ) x n, step.eval ξ (ρ.cons (some (path x n))) = some (path x (n+1)))
    (d q : ℚ) (first : Bool) (hq : 0 ≤ q) (kind : if first then q=0 ∨ d=0 else q≠0 ∧ d≠0)
    (ratio : ∀ ξ ρ, rate.eval ξ ρ = some (q : ℝ)) (reciprocal : ∀ ξ ρ, inverse.eval ξ ρ = some ((d : ℝ)⁻¹))
    (startAt : ∀ ξ (ρ : Binding.Env Γ) x, arg.eval ξ ρ = some x → start.eval ξ ρ = some (origin x))
    (emits : ∀ ξ (ρ : Binding.Env Γ) x n, point.eval ξ (ρ.cons (some (path x n))) = some (realRay d (origin x) n))
    (source : ∀ ξ (ρ : Binding.Env Γ) k, src.eval ξ (ρ.cons (some k)) = some (fun y =>
      affineRow false (diracValue (point.eval ξ (ρ.cons (some y)))) (rate.eval ξ ρ) ((step.eval ξ (ρ.cons (some y))).bind k)))
    (original : ∀ ξ (ρ : Binding.Env Γ), input.eval ξ ρ = densityAtValue
      ((functionValue (some (fun k => src.eval ξ (ρ.cons (some k))))).bind (fun k => (arg.eval ξ ρ).bind k)) (query.eval ξ ρ))
    (render : ∀ ξ (ρ : Binding.Env Γ), out.eval ξ ρ = Binding.guardValue
      (if first then awayFromAtom (start.eval ξ ρ) (query.eval ξ ρ) else offRealRay (start.eval ξ ρ) (query.eval ξ ρ) (inverse.eval ξ ρ))
        (some ((0 : ℤ) : ℝ))) : Binding.Reduction input (.seq arg out) := by
  apply Binding.Reduction.ofEq
  intro ξ ρ
  rw [original]
  change _ = (arg.eval ξ ρ).bind (fun _ => out.eval ξ ρ)
  cases ax : arg.eval ξ ρ with
  | none => cases functionValue (some (fun k => src.eval ξ (ρ.cons (some k)))) <;> rfl
  | some x =>
    simp only [Option.some_bind, render, startAt ξ ρ x ax, reciprocal]
    cases py : query.eval ξ ρ with
    | none =>
      generalize (functionValue _).bind _ = v
      cases v <;> cases first <;> rfl
    | some y =>
      have nonneg : 0 ≤ (q : ℝ) := by exact_mod_cast hq
      have hr : (if first then (q : ℝ)=0 ∨ (d : ℝ)=0 else (q : ℝ)≠0 ∧ (d : ℝ)≠0) := by
        cases first <;> simpa using kind
      have observed := indexed_ray_guard (path x) first q d (origin x) y nonneg hr
        (fun n => congrArg diracValue (emits ξ ρ x n)) (advance ξ ρ x) (by simpa only [ratio] using source ξ ρ)
      simpa only [initial] using observed

/-- A positive captured rate visits the whole ray with positive charge. A
zero rate charges its initial atom. Missing and negative rates fail before
any density can be read, including queries away from the ray. -/
theorem reduce_ray_density_parameter {a : Binding.Ty}
    (src : Binding.Expr (.arrow a (.distribution (.scalar .real)) :: Γ) (.arrow a (.distribution (.scalar .real))))
    (point : Binding.Expr (a :: Γ) (.scalar .real)) (step : Binding.Expr (a :: Γ) a)
    (rate : Binding.Expr Γ (.scalar .real)) (arg : Binding.Expr Γ a)
    (start query inverse input out : Binding.Expr Γ (.scalar .real))
    (path : a.denote → ℕ → a.denote) (origin : a.denote → ℝ) (initial : ∀ x, path x 0 = x)
    (advance : ∀ ξ (ρ : Binding.Env Γ) x n, step.eval ξ (ρ.cons (some (path x n))) = some (path x (n+1)))
    (d : ℚ) (stationary : Bool) (axis : stationary = decide (d=0))
    (reciprocal : ∀ ξ ρ, inverse.eval ξ ρ = some ((d : ℝ)⁻¹))
    (startAt : ∀ ξ (ρ : Binding.Env Γ) x, arg.eval ξ ρ = some x → start.eval ξ ρ = some (origin x))
    (emits : ∀ ξ (ρ : Binding.Env Γ) x n, point.eval ξ (ρ.cons (some (path x n))) = some (realRay d (origin x) n))
    (source : ∀ ξ (ρ : Binding.Env Γ) k, src.eval ξ (ρ.cons (some k)) = some (fun y =>
      affineRow false (diracValue (point.eval ξ (ρ.cons (some y)))) (rate.eval ξ ρ) ((step.eval ξ (ρ.cons (some y))).bind k)))
    (original : ∀ ξ (ρ : Binding.Env Γ), input.eval ξ ρ = densityAtValue
      ((functionValue (some (fun k => src.eval ξ (ρ.cons (some k))))).bind (fun k => (arg.eval ξ ρ).bind k)) (query.eval ξ ρ))
    (render : ∀ ξ (ρ : Binding.Env Γ), out.eval ξ ρ = Binding.guardValue
      (Value.le (some ((0 : ℤ) : ℝ)) (rate.eval ξ ρ)) (Binding.guardValue
        (if stationary then awayFromAtom (start.eval ξ ρ) (query.eval ξ ρ) else
          Binding.conditionalValue (Value.nonzero (rate.eval ξ ρ)) (offRealRay (start.eval ξ ρ) (query.eval ξ ρ) (inverse.eval ξ ρ))
            (awayFromAtom (start.eval ξ ρ) (query.eval ξ ρ))) (some ((0 : ℤ) : ℝ)))) : Binding.Reduction input (.seq arg out) := by
  apply Binding.Reduction.ofEq
  intro ξ ρ
  rw [original]
  change _ = (arg.eval ξ ρ).bind (fun _ => out.eval ξ ρ)
  rcases ax : arg.eval ξ ρ with _ | x
  · cases functionValue (some (fun k => src.eval ξ (ρ.cons (some k)))) <;> rfl
  simp only [Option.some_bind, render, startAt ξ ρ x ax, reciprocal]
  by_cases accept : ∃ v, rate.eval ξ ρ = some v ∧ 0 ≤ v
  · obtain ⟨q, hq, positive⟩ := accept
    have gate : Value.le (some ((0 : ℤ) : ℝ)) (some q) = some true := by simp [Value.le, positive]
    have keep (z : Option ℝ) : Binding.guardValue (some true) z = z := rfl
    rw [hq, gate, keep]
    rcases py : query.eval ξ ρ with _ | y
    · generalize (functionValue _).bind _ = v
      cases v <;> cases stationary <;> by_cases qz : q=0 <;>
        simp [qz, densityAtValue, offRealRay, awayFromAtom, Binding.conditionalValue, Value.nonzero, Binding.guardValue, Summation.realIndexN, Summation.realIndexZ, Function1.apply, Value.add, Value.mul]
    · let first := decide (q=0 ∨ (d : ℝ)=0)
      have kind : (if first then q=0 ∨ (d : ℝ)=0 else q≠0 ∧ (d : ℝ)≠0) := by simp [first]
      have observed := indexed_ray_guard (path x) first q d (origin x) y positive kind
        (fun n => congrArg diracValue (emits ξ ρ x n)) (advance ξ ρ x) (by simpa only [hq] using source ξ ρ)
      rw [initial] at observed
      rw [observed]
      by_cases dz : d=0 <;> by_cases qz : q=0 <;>
        simp [axis, first, dz, qz, Value.nonzero, Binding.conditionalValue, Binding.guardValue]
  · simp only [functionValue_affine_kernel false _ (fun _ => rate.eval ξ ρ) _ (source ξ ρ), Option.some_bind]
    rw [kernel_invalid_rate _ (fun _ => rate.eval ξ ρ) _ x accept]
    rcases hq : rate.eval ξ ρ with _ | q
    · rfl
    · have neg : ¬ 0 ≤ q := fun hn => accept ⟨q, hq, hn⟩
      simp [Value.le, Binding.guardValue, neg, densityAtValue]

end QSym.Distribution.Atomic
