import QSym.SummationAlgebra

noncomputable section
namespace QSym.SummationLinearity
open Summation
variable {ι α : Type} [NormedAddCommGroup α]

private theorem norm_add (f g : ι → α) (hf : Summable (fun i => ‖f i‖))
    (hg : Summable (fun i => ‖g i‖)) : Summable (fun i => ‖f i+g i‖) :=
  (hf.add hg).of_nonneg_of_le (fun _ => norm_nonneg _) (fun _ => norm_add_le _ _)

theorem add_known (op : Option α → Option α → Option α)
    (hop : ∀ a b, op a b = a.bind (fun a => b.map (fun b => a+b)))
    (f g : ι → Option α) (hknown : (value norm (some f)).isSome) :
    value norm (some (fun i => op (f i) (g i))) = op (value norm (some f)) (value norm (some g)) := by
  classical
  have hop' : op = Value.add := by funext a b; rw [hop,Summation.add]
  subst op
  have hf : (∀ i, (f i).isSome) ∧ Summable (fun i => ‖(f i).getD 0‖) ∧ Summable (fun i => (f i).getD 0) := by
    by_contra h; simp [value,h] at hknown
  by_cases hg : ∀ i, (g i).isSome
  · have he (i : ι) : (Value.add (f i) (g i)).getD 0 = (f i).getD 0 + (g i).getD 0 := by
      have hfi0 := hf.1 i; have hgi0 := hg i
      cases hfi : f i <;> cases hgi : g i <;> simp_all [Value.add]
    have ht : ∀ i, (Value.add (f i) (g i)).isSome := by
      intro i; have hfi0 := hf.1 i; have hgi0 := hg i
      cases hfi : f i <;> cases hgi : g i <;> simp_all [Value.add]
    have hs : Summable (fun i => (f i).getD 0 + (g i).getD 0) ↔ Summable (fun i => (g i).getD 0) := by
      constructor
      · intro h; simpa using h.sub hf.2.2
      · exact hf.2.2.add
    have hn : Summable (fun i => ‖(f i).getD 0 + (g i).getD 0‖) ↔ Summable (fun i => ‖(g i).getD 0‖) := by
      constructor
      · intro h
        have hneg : Summable (fun i => ‖-((f i).getD 0)‖) := by simpa using hf.2.1
        simpa using norm_add (fun i => -((f i).getD 0)) (fun i => (f i).getD 0 + (g i).getD 0) hneg h
      · exact norm_add _ _ hf.2.1
    simp only [value,Option.bind,if_pos hf]
    simp only [ht,hg,true_and,he,hn,hs]
    split_ifs with h
    · simp only [Value.add,Option.bind,Option.map_some,Option.some.injEq]
      exact hf.2.2.tsum_add h.2.2
    · rfl
  · have ht : ¬ ∀ i, (Value.add (f i) (g i)).isSome := by
      intro h; apply hg; intro i
      have hi := h i
      cases hfi : f i <;> cases hgi : g i <;> simp_all [Value.add]
    simp only [value,Option.bind,if_neg (not_and_of_not_left _ ht),if_neg (not_and_of_not_left _ hg),if_pos hf]
    rfl

theorem add_known_right (op : Option α → Option α → Option α)
    (hop : ∀ a b, op a b = a.bind (fun a => b.map (fun b => a+b)))
    (f g : ι → Option α) (hknown : (value norm (some g)).isSome) :
    value norm (some (fun i => op (f i) (g i))) = op (value norm (some f)) (value norm (some g)) := by
  have hc (a b : Option α) : op a b = op b a := by cases a <;> cases b <;> simp [hop,_root_.add_comm]
  simp_rw [hc (f _) (g _)]
  rw [add_known op hop g f hknown, hc]

/-- A nonzero constant preserves and reflects absolute convergence, even for
partial summands. A zero multiplier still checks each term and need not
reflect divergence. -/
theorem scale_nonzero {K : Type} [NormedDivisionRing K] (c : K) (hc : c ≠ 0) (f : ι → Option K) :
    value norm (some (fun i => Value.mul (some c) (f i))) = Value.mul (some c) (value norm (some f)) := by
  classical
  have ht (i : ι) : (Value.mul (some c) (f i)).isSome = (f i).isSome := by
    cases f i <;> rfl
  have hv (i : ι) : (Value.mul (some c) (f i)).getD 0 = c * (f i).getD 0 := by
    cases f i <;> simp [Value.mul]
  simp only [value, Option.bind, ht, hv, norm_mul, summable_mul_left_iff (norm_ne_zero_iff.mpr hc),
    summable_mul_left_iff hc, tsum_mul_left]
  split <;> rfl

theorem mul_missing {R : Type} [Mul R] (op : Option R → Option R → Option R)
    (hm : op = Value.mul) (left : Bool) (x : Option R) :
    (if left then op none x else op x none) = none := by
  subst op; cases left <;> cases x <;> rfl

theorem distribute {R : Type} [Semiring R]
    (add mul : Option R → Option R → Option R) (ha : add = Value.add) (hm : mul = Value.mul)
    (a b c : Option R) (reverse : Bool) :
    (if reverse then mul c (add a b) else mul (add a b) c) =
    add (if reverse then mul c a else mul a c) (if reverse then mul c b else mul b c) := by
  rw [ha,hm]
  cases a <;> cases b <;> cases c <;> cases reverse <;> simp [Value.add,Value.mul,mul_add,add_mul]

/-- One failed strict guard witnesses that the whole partial sum is missing. -/
theorem missing_guard {R : Type} [AddCommMonoid R] [TopologicalSpace R] [T2Space R] (weight : R → ℝ)
    (p : ι → Option Bool) (f : ι → Option R) (i : ι) (hi : p i = some false) :
    value weight (some (fun j => Binding.guardValue (p j) (f j))) = none :=
  undefined_term weight _ i (by rw [hi]; rfl)

theorem missing_at_application {I A : Type} (f : I → Option A) (i : I) {arg : Option I}
    (index : arg = some i) (h : Binding.definedValue (arg.bind f) = some false) : f i = none := by
  subst arg
  cases e : f i <;> simp_all [Binding.definedValue]

theorem range_undefined_term {R : Type} [AddCommMonoid R] (f : ℕ → Option R) (i : ℕ) (hi : f i = none)
    (n : ℕ) (lt : i < n) {bound : Option ℕ} (hb : bound = some n) : rangeValue (some f) bound = none := by
  subst bound
  have h : ¬ ∀ j ∈ Finset.range n, (f j).isSome = true := by
    intro h
    simpa [hi] using h i (Finset.mem_range.mpr lt)
  simp only [rangeValue, Option.bind, finite, if_neg h]

theorem range_missing_guard {R : Type} [AddCommMonoid R] (p : ℕ → Option Bool) (f : ℕ → Option R)
    (i : ℕ) (hi : p i = some false) (n : ℕ) (lt : i < n) {bound : Option ℕ} (hb : bound = some n) :
    rangeValue (some (fun j => Binding.guardValue (p j) (f j))) bound = none :=
  range_undefined_term _ i (by rw [hi]; rfl) n lt hb

theorem undefined_bound {R : Type} [AddCommMonoid R]
    (f : Option (ℕ → Option R)) (n : Option ℕ) (h : Domain.Correct n (some false)) :
    rangeValue f n = none := by
  cases n with
  | none => cases f <;> rfl
  | some n => simp [Domain.Correct] at h

/-- Removing an index-independent factor from a strict product. -/
def Factored {K : Type} [Mul K] (c : Option K) (f g : ℕ → Option K) : Prop :=
  ∀ n, f n = Value.mul c (g n)

theorem Factored.left {K : Type} [Mul K] (c : Option K) (g : ℕ → Option K) :
    Factored c (fun n => Value.mul c (g n)) g := fun _ => rfl

theorem Factored.right {K : Type} [CommSemigroup K] (c : Option K) (g : ℕ → Option K) :
    Factored c (fun n => Value.mul (g n) c) g := by
  intro n; dsimp only; cases c <;> cases g n <;> simp [Value.mul, mul_comm]

theorem Factored.mul_left {K : Type} [CommSemigroup K] {c : Option K} {f g : ℕ → Option K}
    (h : Factored c f g) (s : ℕ → Option K) :
    Factored c (fun n => Value.mul (f n) (s n)) (fun n => Value.mul (g n) (s n)) := by
  intro n; dsimp only; rw [h n]; cases c <;> cases g n <;> cases s n <;> simp [Value.mul, mul_assoc]

theorem Factored.mul_right {K : Type} [CommSemigroup K] {c : Option K} {f g : ℕ → Option K}
    (h : Factored c f g) (s : ℕ → Option K) :
    Factored c (fun n => Value.mul (s n) (f n)) (fun n => Value.mul (s n) (g n)) := by
  intro n; dsimp only; rw [h n]; cases c <;> cases g n <;> cases s n <;> simp [Value.mul, mul_left_comm]

/-- The presence test for the remaining row is needed at coefficient zero,
where the weighted sum can exist even when the unweighted series diverges. -/
theorem factor_present {K τ : Type} [NormedField K] (token : Option τ) (c : Option K) {f g : ℕ → Option K}
    (h : Factored c f g) (present : ∀ n, (g n).isSome = token.isSome) :
    value norm (some f) = token.bind (fun _ => Value.mask (Value.nonzero c) (Value.mul c (value norm (some g)))) := by
  rw [funext h]
  cases token with
  | none =>
    apply undefined_term norm _ 0
    have h0 := present 0
    cases c <;> cases hrow : g 0 <;> simp_all [Value.mul]
  | some token =>
    cases c with
    | none => exact undefined_term norm _ 0 rfl
    | some c =>
      by_cases hc : c = 0
      · subst c
        have zeroRow : (fun n => Value.mul (some (0 : K)) (g n)) = (fun _ => some 0) := by
          funext n; have hn := present n
          cases hr : g n <;> simp_all [Value.mul]
        rw [zeroRow]
        simpa [Value.nonzero, Value.mask] using (Summation.zero (ι := ℕ) norm (norm_zero : ‖(0 : K)‖ = 0))
      · rw [scale_nonzero c hc]
        simp [hc, Value.nonzero, Value.mask]

/-- A zero coefficient annihilates every row exactly when the ratio is
present. A nonzero coefficient can pass through the convergence check. -/
theorem factor_geometric {K : Type} [NormedField K] (left : Bool) (c r : Option K)
    (power : ℕ → Option K) (hp : ∀ n, power n = r.map (fun x => x^n)) :
    value norm (some (fun n => if left then Value.mul c (power n) else Value.mul (power n) c)) =
      r.bind (fun _ => Value.mask (Value.nonzero c) (Value.mul c (value norm (some power)))) := by
  apply factor_present r c (g := power)
  · cases left
    · exact Factored.right c power
    · exact Factored.left c power
  · intro n; rw [hp]; cases r <;> rfl

theorem factor_geometricR (left : Bool) (c r : Option ℝ) :
    value norm (some (fun n : ℕ => if left then Value.mul c (Functions.powRN.apply r (some n))
      else Value.mul (Functions.powRN.apply r (some n)) c)) =
    r.bind (fun _ => Value.mask (Value.nonzero c) (Value.mul c
      (value norm (some (fun n : ℕ => Functions.powRN.apply r (some n)))))) :=
  factor_geometric left c r _ (fun n => by cases r <;> simp [Functions.powRN, Function2.apply])

theorem factor_geometricC (left : Bool) (c r : Option ℂ) :
    value norm (some (fun n : ℕ => if left then Value.mul c (Functions.powCN.apply r (some n))
      else Value.mul (Functions.powCN.apply r (some n)) c)) =
    r.bind (fun _ => Value.mask (Value.nonzero c) (Value.mul c
      (value norm (some (fun n : ℕ => Functions.powCN.apply r (some n)))))) :=
  factor_geometric left c r _ (fun n => by cases r <;> simp [Functions.powCN, Function2.apply])

theorem factor_geometricQ (left : Bool) (c r : Option ℚ) :
    value norm (some (fun n : ℕ => if left then Functions.mulQ.apply c (Functions.powQN.apply r (some n))
      else Functions.mulQ.apply (Functions.powQN.apply r (some n)) c)) =
    r.bind (fun _ => Value.mask (Functions.nonzeroQ.apply c) (Functions.mulQ.apply c
      (value norm (some (fun n : ℕ => Functions.powQN.apply r (some n)))))) := by
  have mul : Functions.mulQ.apply = Value.mul := by
    funext a b; cases a <;> cases b <;> simp [Function2.apply, Functions.mulQ, Value.mul]
  rw [Summation.nonzeroQ, mul]
  exact factor_geometric left c r _ (fun n => by cases r <;> simp [Functions.powQN, Function2.apply])

private theorem cast_power (q : Option ℚ) (i : ℕ) :
    Functions.castQR.apply (Functions.powQN.apply q (some i)) = Functions.powRN.apply (Functions.castQR.apply q) (some i) := by
  cases q <;> simp [Functions.castQR, Functions.powQN, Functions.powRN, Function1.apply, Function2.apply]

theorem factor_geometricQR (left : Bool) (c : Option ℝ) (q : Option ℚ) :
    let power := fun i : ℕ => Functions.castQR.apply (Functions.powQN.apply q (some i))
    value norm (some (fun i => if left then Value.mul c (power i) else Value.mul (power i) c)) =
      (Functions.castQR.apply q).bind (fun _ => Value.mask (Value.nonzero c) (Value.mul c (value norm (some power)))) := by
  dsimp only
  simp_rw [cast_power]
  exact factor_geometricR left c (Functions.castQR.apply q)

theorem geometricQR_literals (q : Option ℚ) (one minus : Option ℝ) (ho : one = some 1) (hm : minus = some (-1)) :
    value norm (some (fun n : ℕ => Functions.castQR.apply (Functions.powQN.apply q (some n)))) =
      Binding.guardValue (Value.lt (Value.abs (Functions.castQR.apply q)) one)
        (Value.inv (Value.add one (Value.mul minus (Functions.castQR.apply q)))) := by
  simp_rw [cast_power]
  exact geometricR_literals (Functions.castQR.apply q) one minus ho hm

theorem complement_weight (oneFirst minusFirst : Bool) (r : Option ℝ) {one minus : Option ℝ}
    (h1 : one = some ((1 : ℚ) : ℝ)) (hm : minus = some ((-1 : ℚ) : ℝ)) :
    (let neg := if minusFirst then Value.mul minus r else Value.mul r minus
     if oneFirst then Value.add one neg else Value.add neg one) = r.map (fun x => 1-x) := by
  subst one minus
  cases r <;> cases oneFirst <;> cases minusFirst <;> simp [Value.mul, Value.add, sub_eq_add_neg, _root_.add_comm]

/-- The normalized geometric series also has a value at ratio one. Every
term is zero there. At minus one the nonzero terms fail to be summable. -/
theorem normalized_geometricR (left : Bool) (q : Option ℝ) {c : Option ℝ}
    (hc : c = q.map (fun x => 1-x)) :
    value norm (some (fun n : ℕ => if left then Value.mul c (Functions.powRN.apply q (some n))
      else Value.mul (Functions.powRN.apply q (some n)) c)) =
      Binding.guardValue (Value.and (Value.lt (some ((-1 : ℚ) : ℝ)) q) (Value.le q (some ((1 : ℚ) : ℝ))))
        (Value.mask (Value.lt q (some ((1 : ℚ) : ℝ))) (some ((1 : ℚ) : ℝ))) := by
  rw [hc, factor_geometricR, geometricR]
  cases q with
  | none => rfl
  | some q =>
    rcases lt_trichotomy q 1 with hi | rfl | hi
    · have nz := sub_ne_zero.mpr (ne_of_gt hi)
      by_cases lo : -1 < q
      · have inside := abs_lt.mpr ⟨lo, hi⟩
        simp [lo, hi, hi.le, inside, nz, ← sub_eq_add_neg, Value.lt, Value.le, Value.and, Value.nonzero,
          Value.mask, Value.mul, Value.inv, Value.add, Value.abs, Binding.guardValue]
      · have outside : ¬ |q| < 1 := fun h => lo (abs_lt.mp h).1
        simp [lo, hi, hi.le, outside, nz, Value.lt, Value.le, Value.and, Value.nonzero,
          Value.mask, Value.mul, Value.abs, Binding.guardValue]
    · simp [Value.lt, Value.le, Value.and, Value.nonzero, Value.mask, Binding.guardValue]
    · have nz := sub_ne_zero.mpr (ne_of_lt hi)
      have lo : -1 < q := by linarith
      have outside : ¬ |q| < 1 := fun h => (not_lt_of_gt hi) (abs_lt.mp h).2
      simp [lo, not_le_of_gt hi, outside, nz, Value.lt, Value.le, Value.and, Value.nonzero,
        Value.mask, Value.mul, Value.abs, Binding.guardValue]

theorem normalized_geometricQR (left : Bool) (q : Option ℚ) {c : Option ℝ}
    (hc : c = (Functions.castQR.apply q).map (fun x => 1-x)) :
    let r := Functions.castQR.apply q
    let power := fun n : ℕ => Functions.castQR.apply (Functions.powQN.apply q (some n))
    value norm (some (fun n => if left then Value.mul c (power n) else Value.mul (power n) c)) =
      Binding.guardValue (Value.and (Value.lt (some ((-1 : ℚ) : ℝ)) r) (Value.le r (some ((1 : ℚ) : ℝ))))
        (Value.mask (Value.lt r (some ((1 : ℚ) : ℝ))) (some ((1 : ℚ) : ℝ))) := by
  dsimp only
  simp_rw [cast_power]
  exact normalized_geometricR left (Functions.castQR.apply q) hc

/-- The first moment of the real geometric series, with the same absolute
convergence requirement as the source summation. -/
private theorem first_moment (q : ℝ) :
    value norm (some (fun n : ℕ => some ((n : ℝ) * q ^ n))) =
      if ‖q‖ < 1 then some (q / (1-q)^2) else none := by
  classical
  by_cases h : ‖q‖ < 1
  · rw [if_pos h]
    apply of_hasSum _ _ _ _ (fun _ => rfl) _ (hasSum_coe_mul_geometric_of_norm_lt_one h)
    simpa only [pow_one] using summable_norm_pow_mul_geometric_of_norm_lt_one 1 h
  · have hn : ¬ Summable (fun n : ℕ => ‖(n : ℝ) * q^n‖) := by
      intro hs
      apply h
      apply summable_geometric_iff_norm_lt_one.mp
      apply Summable.of_norm_bounded_eventually_nat _ hs
      filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with n hn
      rw [norm_mul, Real.norm_natCast]
      exact le_mul_of_one_le_left (norm_nonneg _) (by exact_mod_cast hn)
    simp only [Real.norm_eq_abs] at h hn
    simp [value, Real.norm_eq_abs, h, hn]

private def firstValue (q one minus : Option ℝ) : Option ℝ :=
  Binding.guardValue (Value.lt (Value.abs q) one) (Value.mul q
    ((Value.inv (Value.add one (Value.mul minus q))).map (fun x => x^2)))

private theorem first_rows (q one minus : Option ℝ) (h1 : one = some 1) (hm : minus = some (-1))
    (row : ℕ → Option ℝ) (h : ∀ n, row n = q.map (fun r => (n : ℝ) * r^n)) :
    value norm (some row) = firstValue q one minus := by
  subst one minus
  cases q with
  | none => exact undefined_term _ _ 0 (h 0)
  | some r =>
    rw [funext h]
    change value norm (some (fun n : ℕ => some ((n : ℝ) * r^n))) = _
    rw [first_moment]
    rw [Real.norm_eq_abs]
    by_cases hr : |r| < 1
    · have ne : 1-r ≠ 0 := by
        intro hz
        have : r = 1 := by linarith
        simp [this] at hr
      simp [firstValue, Value.abs, Value.lt, Value.mul, Value.inv, Value.add, Binding.guardValue,
        Real.norm_eq_abs, ← sub_eq_add_neg, ne, hr, div_eq_mul_inv]
    · simp [firstValue, Value.abs, Value.lt, Binding.guardValue, hr]

private def natIndex (n : ℕ) : Option ℝ :=
  Functions.castQR.apply (Functions.castZQ.apply (Functions.castNZ.apply (some n)))

theorem first_geometricR (left : Bool) (q one minus : Option ℝ)
    (h1 : one = some 1) (hm : minus = some (-1)) :
    value norm (some (fun n : ℕ => if left then Value.mul (natIndex n) (Functions.powRN.apply q (some n))
      else Value.mul (Functions.powRN.apply q (some n)) (natIndex n))) = firstValue q one minus := by
  apply first_rows _ _ _ h1 hm
  intro n
  cases left <;> cases q <;> simp [natIndex, Value.mul, Functions.powRN, Function2.apply,
    Functions.castQR, Functions.castZQ, Functions.castNZ, Function1.apply, mul_comm]

theorem first_geometricQR (left : Bool) (q : Option ℚ) (one minus : Option ℝ)
    (h1 : one = some 1) (hm : minus = some (-1)) :
    let power := fun n : ℕ => Functions.castQR.apply (Functions.powQN.apply q (some n))
    value norm (some (fun n : ℕ => if left then Value.mul (natIndex n) (power n)
      else Value.mul (power n) (natIndex n))) = firstValue (Functions.castQR.apply q) one minus := by
  dsimp only
  simp_rw [cast_power]
  exact first_geometricR left _ one minus h1 hm

theorem first_geometric_cast_row (left : Bool) (q : Option ℚ) (one minus : Option ℝ)
    (h1 : one = some 1) (hm : minus = some (-1)) :
    let index := fun n : ℕ => Functions.castZQ.apply (Functions.castNZ.apply (some n))
    let power := fun n : ℕ => Functions.powQN.apply q (some n)
    value norm (some (fun n : ℕ => Functions.castQR.apply
      (if left then Functions.mulQ.apply (index n) (power n) else Functions.mulQ.apply (power n) (index n)))) =
      firstValue (Functions.castQR.apply q) one minus := by
  apply first_rows _ _ _ h1 hm
  intro n
  cases left <;> cases q <;> simp [Functions.castQR, Functions.castZQ, Functions.castNZ, Functions.powQN,
    Functions.mulQ, Function1.apply, Function2.apply, mul_comm]

private def integerReal (v : Option ℤ) : Option ℝ := Functions.castQR.apply (Functions.castZQ.apply v)
private def naturalReal (v : Option ℕ) : Option ℝ := integerReal (Functions.castNZ.apply v)

private theorem firstValue_integer (q : Option ℤ) :
    firstValue (integerReal q) (some 1) (some (-1)) =
      Binding.guardValue (Value.not (Value.nonzero (integerReal q))) (some ((0 : ℤ) : ℝ)) := by
  cases q with
  | none => rfl
  | some k =>
    have onlyZero (h : |(k : ℝ)| < 1) : k = 0 := by
      obtain ⟨hl, hu⟩ := abs_lt.mp h
      have lower : -1 < k := by exact_mod_cast hl
      have upper : k < 1 := by exact_mod_cast hu
      omega
    by_cases hz : k = 0
    · subst k
      norm_num [integerReal, firstValue, Functions.castQR, Functions.castZQ, Function1.apply,
        Value.nonzero, Value.not, Value.lt, Value.abs, Value.mul, Value.add, Value.inv, Binding.guardValue]
    · have outside := mt onlyZero hz
      simp [integerReal, firstValue, Functions.castQR, Functions.castZQ, Function1.apply,
        Value.nonzero, Value.not, Value.lt, Value.abs, Binding.guardValue, hz, outside]

/-- At an integral ratio the absolute first moment converges precisely at zero. -/
theorem first_geometric_nat_row (left : Bool) (q : Option ℕ) :
    value norm (some (fun n : ℕ => naturalReal (if left then Functions.mulN.apply (some n) (Functions.powNN.apply q (some n))
      else Functions.mulN.apply (Functions.powNN.apply q (some n)) (some n)))) =
      Binding.guardValue (Value.not (Value.nonzero (naturalReal q))) (some ((0 : ℤ) : ℝ)) := by
  refine Eq.trans (first_rows _ _ _ rfl rfl _ ?_) (firstValue_integer _)
  intro n
  cases left <;> cases q <;> simp [naturalReal, integerReal, Functions.castQR, Functions.castZQ, Functions.castNZ,
    Functions.powNN, Functions.mulN, Function1.apply, Function2.apply, mul_comm]

theorem first_geometric_int_row (left : Bool) (q : Option ℤ) :
    value norm (some (fun n : ℕ => integerReal (if left then Functions.mulZ.apply (Functions.castNZ.apply (some n)) (Functions.powZN.apply q (some n))
      else Functions.mulZ.apply (Functions.powZN.apply q (some n)) (Functions.castNZ.apply (some n))))) =
      Binding.guardValue (Value.not (Value.nonzero (integerReal q))) (some ((0 : ℤ) : ℝ)) := by
  refine Eq.trans (first_rows _ _ _ rfl rfl _ ?_) (firstValue_integer _)
  intro n
  cases left <;> cases q <;> simp [integerReal, Functions.castQR, Functions.castZQ, Functions.castNZ,
    Functions.powZN, Functions.mulZ, Function1.apply, Function2.apply, mul_comm]

end QSym.SummationLinearity
