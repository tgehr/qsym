import QSym.RecursionMoment
import QSym.RecursionGiven
import QSym.Summation

/-! The probabilities of the points of a recursion on distributions of naturals
as a recursion on the argument and the point, by the forward equation: the
probability that the value is k is that of the rows, where a composition with a
call sums over the results of the call the probability of each times what its
kernel gives it. Where the recursion is defined, its values are finite
combinations of point masses, whose moments are sums of the probabilities of
points. -/

namespace QSym.Recursion
open Distribution

variable {α β γ δ σ : Type}

/-- The moments of a finite combination of point masses are sums over points. -/
theorem atoms_sum {d : D β} (hd : Atoms d) :
    ∃ f : β →₀ ℝ, ∀ U : β → ℝ, momentValue (fun a => some (U a)) (some d) = some (f.sum fun a r => r * U a) := by
  classical
  induction hd with
  | dirac x =>
    refine ⟨Finsupp.single x 1, fun U => ?_⟩
    rw [show some (Presentation.dirac x) = diracValue (some x) from rfl, moment_dirac, Finsupp.sum_single_index (by simp)]
    simp
  | @add a b _ _ ia ib =>
    obtain ⟨f, hf⟩ := ia
    obtain ⟨g, hg⟩ := ib
    refine ⟨f + g, fun U => ?_⟩
    show momentValue _ (addValue (some a) (some b)) = _
    rw [moment_add, hf, hg, Finsupp.sum_add_index' (by simp) (by intros; ring)]
    rfl
  | @scale r a _ ih =>
    obtain ⟨f, hf⟩ := ih
    refine ⟨f.mapRange (fun x => r * x) (by simp), fun U => ?_⟩
    show momentValue _ (scaleValue (some r) (some a)) = _
    rw [moment_scale, hf, Finsupp.sum_mapRange_index (by simp)]
    simp [Value.mul, Finsupp.mul_sum, mul_assoc]

/-- The weight that is one at a point. -/
noncomputable def pointWeight (k x : ℕ) : Option ℝ := some (if x = k then 1 else 0)

/-- What an observation of a presentation reads, where it is a finite
combination of point masses. -/
def Reads (u : γ → Option ℝ) (e : Option (D γ)) (r : Option ℝ) : Prop :=
  ∀ d, e = some d → Atoms d ∧ momentValue u (some d) = r

theorem reads_value {u : γ → Option ℝ} {e : Option (D γ)} {r s : Option ℝ} (h : Reads u e r) (hr : r = s) : Reads u e s := hr ▸ h

theorem reads_weight {u v : γ → Option ℝ} {e : Option (D γ)} {r : Option ℝ} (h : Reads v e r) (hu : ∀ a, u a = v a) : Reads u e r := by
  rw [show u = v from funext hu]; exact h

theorem reads_missing {u : γ → Option ℝ} {r : Option ℝ} : Reads u none r := fun _ h => Option.noConfusion h

theorem reads_dirac {u : γ → Option ℝ} (v : Option γ) : Reads u (diracValue v) (v.bind u) := by
  intro d hd
  cases v with
  | none => exact Option.noConfusion hd
  | some x => cases hd; exact ⟨.dirac x, moment_dirac u x⟩

theorem reads_add {u : γ → Option ℝ} {e e' : Option (D γ)} {r r' : Option ℝ} (h : Reads u e r) (h' : Reads u e' r') :
    Reads u (addValue e e') (Value.add r r') := by
  intro d hd
  cases e with
  | none => exact Option.noConfusion hd
  | some a =>
    cases e' with
    | none => exact Option.noConfusion hd
    | some b =>
      cases hd
      refine ⟨.add (h a rfl).1 (h' b rfl).1, ?_⟩
      show momentValue u (addValue (some a) (some b)) = _
      rw [moment_add, (h a rfl).2, (h' b rfl).2]

theorem reads_scale {u : γ → Option ℝ} {e : Option (D γ)} {r : Option ℝ} (c : Option ℝ) (h : Reads u e r) :
    Reads u (scaleValue c e) (Value.mul c r) := by
  intro d hd
  cases c with
  | none => cases e <;> exact Option.noConfusion hd
  | some s =>
    cases e with
    | none => exact Option.noConfusion hd
    | some a =>
      cases hd
      refine ⟨.scale s (h a rfl).1, ?_⟩
      show momentValue u (scaleValue (some s) (some a)) = _
      rw [moment_scale, (h a rfl).2]

theorem reads_guard {u : γ → Option ℝ} {e : Option (D γ)} {r : Option ℝ} (t : Option Bool) (h : Reads u e r) :
    Reads u (Binding.guardValue t e) r := by
  rcases t with _ | _ | _
  · exact reads_missing
  · exact reads_missing
  · exact h

theorem reads_branch {u : γ → Option ℝ} {e e' : Option (D γ)} {r r' : Option ℝ} (t : Option Bool) (h : Reads u e r) (h' : Reads u e' r') :
    Reads u (Binding.conditionalValue t e e') (Binding.conditionalValue t r r') := by
  rcases t with _ | _ | _
  · exact reads_missing
  · exact h'
  · exact h

theorem moment_support {u : δ → Option ℝ} {K : γ → Option (D δ)} {r : γ → Option ℝ} (hK : ∀ a, Reads u (K a) (r a)) {d : D γ} (hd : Atoms d) :
    Reads u (Distribution.bind d K) (momentValue r (some d)) := by
  induction hd with
  | dirac x => exact reads_value (hK x) (moment_dirac r x).symm
  | @add a b _ _ ia ib => exact reads_value (reads_add ia ib) (moment_add r (some a) (some b)).symm
  | @scale s a _ ih => exact reads_value (reads_scale (some s) ih) (moment_scale r (some s) (some a)).symm

theorem reads_bind {u : δ → Option ℝ} {e : Option (D γ)} {K : γ → Option (D δ)} {r : γ → Option ℝ} {s : Option ℝ}
    (hK : ∀ a, Reads u (K a) (r a)) (h : Reads r e s) : Reads u (bindValue e (some K)) s := by
  cases e with
  | none => exact reads_missing
  | some d => exact reads_value (moment_support hK (h d rfl).1) (h d rfl).2

/-- A sum of weights reads as the sum of what these read. -/
theorem reads_weights {u v w : γ → Option ℝ} {e : Option (D γ)} {r s : Option ℝ} (hu : ∀ a, u a = Value.add (v a) (w a))
    (hv : Reads v e r) (hw : Reads w e s) : Reads u e (Value.add r s) := by
  intro d hd
  obtain ⟨ha, hr⟩ := hv d hd
  refine ⟨ha, ?_⟩
  rw [← hr, ← (hw d hd).2]
  clear hr hv hw hd
  induction ha with
  | dirac x =>
    show momentValue u (diracValue (some x)) = Value.add (momentValue v (diracValue (some x))) (momentValue w (diracValue (some x)))
    rw [moment_dirac, moment_dirac, moment_dirac, hu]
  | @add a b _ _ ia ib =>
    show momentValue u (addValue (some a) (some b)) = Value.add (momentValue v (addValue (some a) (some b))) (momentValue w (addValue (some a) (some b)))
    rw [moment_add, moment_add, moment_add, ia, ib]
    cases momentValue v (some a) <;> cases momentValue v (some b) <;> cases momentValue w (some a) <;> cases momentValue w (some b) <;>
      simp [Value.add, add_add_add_comm]
  | @scale c a _ ih =>
    show momentValue u (scaleValue (some c) (some a)) = Value.add (momentValue v (scaleValue (some c) (some a))) (momentValue w (scaleValue (some c) (some a)))
    rw [moment_scale, moment_scale, moment_scale, ih]
    cases momentValue v (some a) <;> cases momentValue w (some a) <;> simp [Value.add, Value.mul, mul_add]

/-- The value of another program that draws. -/
theorem reads_known {u : γ → Option ℝ} {e : Option (D γ)} (h : AtomsValue e) : Reads u e (momentValue u e) :=
  fun d hd => ⟨h d hd, by rw [hd]⟩

/-- A table of the probabilities of the points of the values of a function,
where it has values, at the states of an argument and a point; and these are
those of a second function. -/
structure Points (put : α → ℕ → σ) (H : Option (α → Option (D ℕ))) (g : α → Option (D ℕ)) (Q : σ → Option ℝ) : Prop where
  atoms : ∀ y d, g y = some d → Atoms d
  table : ∀ y d, g y = some d → ∀ k, Q (put y k) = momentValue (pointWeight k) (some d)
  value : ∀ y d, g y = some d → (H.bind fun h => h y) = some d

/-- A call under a weight that is the same at every point: the multiple of the
mass of the value. -/
theorem reads_constant {put : α → ℕ → σ} {H : Option (α → Option (D ℕ))} {g : α → Option (D ℕ)} {Q : σ → Option ℝ} (hg : Points put H g Q) (y : Option α)
    {m : Option ℝ} (hm : m = massValue (H.bind fun h => y.bind h)) {u : ℕ → Option ℝ} {c : Option ℝ} (hu : ∀ a, u a = c) :
    Reads u (y.bind g) (Value.mul c m) := by
  intro d hd
  cases y with
  | none => exact Option.noConfusion hd
  | some z =>
    have ha := hg.atoms z d hd
    refine ⟨ha, ?_⟩
    rw [hm, show (H.bind fun h => (some z).bind h) = some d from hg.value z d hd, show u = fun _ => c from funext hu]
    clear hm hd
    induction ha with
    | dirac x =>
      show momentValue _ (diracValue (some x)) = Value.mul c (massValue (diracValue (some x)))
      rw [moment_dirac, mass_diracValue]
      cases c <;> simp [Value.mul]
    | @add a b ha hb ia ib =>
      show momentValue _ (addValue (some a) (some b)) = Value.mul c (massValue (addValue (some a) (some b)))
      rw [moment_add, mass_addValue, ia, ib]
      obtain ⟨p, hp⟩ := atoms_mass ha
      obtain ⟨q, hq⟩ := atoms_mass hb
      rw [hp, hq]
      cases c <;> simp [Value.mul, Value.add, mul_add]
    | @scale r a ha ih =>
      show momentValue _ (scaleValue (some r) (some a)) = Value.mul c (massValue (scaleValue (some r) (some a)))
      rw [moment_scale, mass_scaleValue, ih]
      obtain ⟨p, hp⟩ := atoms_mass ha
      rw [hp]
      cases c <;> simp [Value.mul, mul_left_comm]

/-- A call under a weight that vanishes unless a test on the result holds: the
sum over the results of the probability of each times the weight, read where
the test holds only. -/
theorem reads_call {put : α → ℕ → σ} {H : Option (α → Option (D ℕ))} {g : α → Option (D ℕ)} {Q : σ → Option ℝ} (hg : Points put H g Q) (y : Option α)
    {read : ℕ → Option ℝ} (hread : ∀ z, y = some z → ∀ a, read a = Q (put z a)) {u : ℕ → Option ℝ} {p : ℕ → Option Bool} {c : ℕ → Option ℝ}
    (hu : ∀ a, u a = Value.mask (p a) (c a)) (there : ∀ a, ∃ r, u a = some r) :
    Reads u (y.bind g) (Summation.value norm (some fun a => Value.mask (p a) (Value.mul (read a) (c a)))) := by
  classical
  intro d hd
  cases y with
  | none => exact Option.noConfusion hd
  | some z =>
    have ha := hg.atoms z d hd
    have hq := hg.table z d hd
    refine ⟨ha, ?_⟩
    obtain ⟨f, hf⟩ := atoms_sum ha
    choose U hU using there
    rw [show u = fun a => some (U a) from funext hU, hf U]
    have hp : ∀ a, read a = some (f a) := fun a => by
      rw [hread z rfl a, hq a, show pointWeight a = fun x => some (if x = a then 1 else 0) from rfl, hf]
      refine congrArg some ?_
      simp only [mul_ite, mul_one, mul_zero]
      rw [Finsupp.sum_ite_eq']
      by_cases h : a ∈ f.support
      · simp [h]
      · simp [h, Finsupp.not_mem_support_iff.mp h]
    refine (Summation.of_hasSum norm _ (fun a => f a * U a) _ (fun a => ?_) ?_ ?_).symm
    · have h := (hu a).symm.trans (hU a)
      rw [hp a]
      rcases hpa : p a with _ | _ | _
      · rw [hpa] at h; exact Option.noConfusion h
      · rw [hpa] at h
        have h0 : (0 : ℝ) = U a := Option.some.inj h
        show some (0 : ℝ) = some (f a * U a)
        rw [← h0, mul_zero]
      · rw [hpa] at h
        have hc : c a = some (U a) := h
        show Value.mul (some (f a)) (c a) = _
        rw [hc]; rfl
    · exact summable_of_ne_finset_zero (s := f.support) (fun a ha => by simp [Finsupp.not_mem_support_iff.mp ha])
    · exact hasSum_sum_of_ne_finset_zero (fun a ha => by simp [Finsupp.not_mem_support_iff.mp ha])

/-- The test whether a natural is k, as it is written, has the weight of the
point k. -/
theorem point_test {one : Option ℝ} (h1 : one = some 1) (K : Option ℕ) (x : ℕ) :
    Value.mask (Value.not (Functions.nonzeroZ.apply (Functions.addZ.apply (Functions.castNZ.apply (some x))
      (Functions.mulZ.apply (some (-1)) (Functions.castNZ.apply K))))) one = K.bind fun k => pointWeight k x := by
  subst h1
  cases K with
  | none => simp [Function1.apply, Function2.apply, Functions.nonzeroZ, Functions.addZ, Functions.mulZ, Functions.castNZ, Value.not, Value.mask]
  | some k =>
    show _ = pointWeight k x
    by_cases h : x = k
    · subst h
      simp [Function1.apply, Function2.apply, Functions.nonzeroZ, Functions.addZ, Functions.mulZ, Functions.castNZ, Value.not, Value.mask, pointWeight]
    · have h' : ((x : ℤ) + -(k : ℤ)) ≠ 0 := by omega
      simp [Function1.apply, Function2.apply, Functions.nonzeroZ, Functions.addZ, Functions.mulZ, Functions.castNZ, Value.not, Value.mask, pointWeight, h, h']

/-- A test in front of the terms that it masks: out of a product with a factor
that is there, of a sum, of another mask and of an embedding. -/
theorem front_times {c d : Option ℝ} (p : Option Bool) (h : ∃ r, c = some r) : Value.mul c (Value.mask p d) = Value.mask p (Value.mul c d) := by
  obtain ⟨r, rfl⟩ := h
  rcases p with _ | _ | _ <;> cases d <;> simp [Value.mul, Value.mask]
theorem front_timed {c d : Option ℝ} (p : Option Bool) (h : ∃ r, c = some r) : Value.mul (Value.mask p d) c = Value.mask p (Value.mul d c) := by
  obtain ⟨r, rfl⟩ := h
  rcases p with _ | _ | _ <;> cases d <;> simp [Value.mul, Value.mask]
theorem front_spread (c x y : Option ℝ) : Value.mul c (Value.add x y) = Value.add (Value.mul c x) (Value.mul c y) := by
  cases c <;> cases x <;> cases y <;> simp [Value.mul, Value.add, mul_add]
theorem front_spreads (c x y : Option ℝ) : Value.mul (Value.add x y) c = Value.add (Value.mul x c) (Value.mul y c) := by
  cases c <;> cases x <;> cases y <;> simp [Value.mul, Value.add, add_mul]
theorem front_sum (p : Option Bool) (x y : Option ℝ) : Value.mask p (Value.add x y) = Value.add (Value.mask p x) (Value.mask p y) := by
  rcases p with _ | _ | _ <;> cases x <;> cases y <;> simp [Value.mask, Value.add]
theorem front_mask (p q : Option Bool) (d : Option ℝ) : Value.mask p (Value.mask q d) = Value.mask (Value.and p q) d := by
  rcases p with _ | _ | _ <;> rcases q with _ | _ | _ <;> rfl
theorem front_castNZ (p : Option Bool) (d : Option ℕ) : Functions.castNZ.apply (Value.mask p d) = Value.mask p (Functions.castNZ.apply d) := by
  rcases p with _ | _ | _ <;> simp [Value.mask, Function1.apply, Functions.castNZ]
theorem front_castZQ (p : Option Bool) (d : Option ℤ) : Functions.castZQ.apply (Value.mask p d) = Value.mask p (Functions.castZQ.apply d) := by
  rcases p with _ | _ | _ <;> simp [Value.mask, Function1.apply, Functions.castZQ]
theorem front_castQR (p : Option Bool) (d : Option ℚ) : Functions.castQR.apply (Value.mask p d) = Value.mask p (Functions.castQR.apply d) := by
  rcases p with _ | _ | _ <;> simp [Value.mask, Function1.apply, Functions.castQR]
theorem front_sumNZ (x y : Option ℕ) : Functions.castNZ.apply (Functions.addN.apply x y) = Functions.addZ.apply (Functions.castNZ.apply x) (Functions.castNZ.apply y) := by
  cases x <;> cases y <;> simp [Function1.apply, Function2.apply, Functions.castNZ, Functions.addN, Functions.addZ]
theorem front_sumZQ (x y : Option ℤ) : Functions.castZQ.apply (Functions.addZ.apply x y) = Functions.addQ.apply (Functions.castZQ.apply x) (Functions.castZQ.apply y) := by
  cases x <;> cases y <;> simp [Function1.apply, Function2.apply, Functions.castZQ, Functions.addZ, Functions.addQ]
theorem front_sumQR (x y : Option ℚ) : Functions.castQR.apply (Functions.addQ.apply x y) = Value.add (Functions.castQR.apply x) (Functions.castQR.apply y) := by
  cases x <;> cases y <;> simp [Function1.apply, Function2.apply, Functions.castQR, Functions.addQ, Value.add]

/-- The components of a state of two naturals. -/
theorem state_first (n k : ℕ) : Tensor.getValue (some (Accumulate.vectorState n k)) (some 0) = some n := by simp [Tensor.getValue, Accumulate.vectorState]
theorem state_second (n k : ℕ) : Tensor.getValue (some (Accumulate.vectorState n k)) (some 1) = some k := by
  simp [Tensor.getValue, Accumulate.vectorState]; rfl
theorem state_pair (a K : Option ℕ) : Tensor.consValue a (Tensor.consValue K Tensor.nilValue) = a.bind fun y => K.map (Accumulate.vectorState y) := by
  cases a <;> cases K <;> rfl

theorem there_of_defined {x : Option ℝ} (h : Binding.definedValue x = some true) : ∃ r, x = some r := by
  cases x with
  | none => exact Bool.noConfusion (Option.some.inj h)
  | some r => exact ⟨r, rfl⟩

theorem there_masked {p : Option Bool} {x : Option ℝ} (hp : Binding.definedValue p = some true) (hx : Binding.definedValue x = some true) :
    ∃ r, Value.mask p x = some r := by
  obtain ⟨r, rfl⟩ := there_of_defined hx
  rcases p with _ | _ | _
  · exact Bool.noConfusion (Option.some.inj hp)
  · exact ⟨0, rfl⟩
  · exact ⟨r, rfl⟩

/-- The table of the probabilities of the points of a recursion that draws is the
recursion on the argument and the point whose rows are what the weight of a
point reads of the rows, for any function on distributions and the table of its
probabilities. -/
theorem fixed_draw_table (p : Draw α ℕ ℕ) (F : (α → Option (D ℕ)) → Option (α → Option (D ℕ)))
    (hF : ∀ g, (∀ y, AtomsValue (g y)) → F g = some (fun x => p.eval g x)) (put : α → ℕ → σ)
    (R : (σ → Option ℝ) → σ → Option ℝ)
    (hR : ∀ g Q, Points put (fixedValue (some F)) g Q → ∀ y k, Reads (pointWeight k) ((F g).bind fun h => h y) (R Q (put y k))) :
    Points put (fixedValue (some F)) (fun y => (fixedValue (some F)).bind fun H => H y)
      (fun s => (fixedValue (some fun Q => some (R Q))).bind fun H => H s) := by
  classical
  have limit : ∀ N y d, iterate F N y = some d → settle (fun n => iterate F n y) = some d := fun N y d h =>
    settle_eq_some N (fun n hn => draw_keeps p F hF y N n d hn h)
  have table : ∀ n, Points put (fixedValue (some F)) (iterate F n) (iterate (fun Q => some (R Q)) n) := by
    intro n
    induction n with
    | zero => exact ⟨fun _ _ h => Option.noConfusion h, fun _ _ h => Option.noConfusion h, fun _ _ h => Option.noConfusion h⟩
    | succ n ih =>
      have h := fun y d hd k => hR _ _ ih y k d hd
      exact ⟨fun y d hd => (h y d hd 0).1, fun y d hd k => (h y d hd k).2.symm, fun y d hd => limit (n+1) y d hd⟩
  -- A value of the recursion is one of its approximations.
  have reached : ∀ y d, settle (fun n => iterate F n y) = some d → ∃ N, iterate F N y = some d := by
    intro y d hd
    by_cases ex : ∃ e, ∃ N, iterate F N y = some e
    · obtain ⟨e, N, h⟩ := ex
      exact ⟨N, h.trans ((limit N y e h).symm.trans hd)⟩
    · have none_ : ∀ n, iterate F n y = none := fun n => by
        cases h : iterate F n y with
        | none => rfl
        | some d => exact (ex ⟨d, n, h⟩).elim
      rw [show (settle fun n => iterate F n y) = none from
        settle_eq_none (by rintro ⟨d, N, h⟩; have := h N le_rfl; rw [none_ N] at this; exact Option.noConfusion this)] at hd
      exact Option.noConfusion hd
  refine ⟨fun y d hd => ?_, fun y d hd k => ?_, fun y d hd => hd⟩
  · obtain ⟨N, h⟩ := reached y d hd
    exact (table N).atoms y d h
  · obtain ⟨N, h⟩ := reached y d hd
    obtain ⟨r, hr⟩ := atoms_moment (pointWeight k) (fun x => ⟨_, rfl⟩) ((table N).atoms y d h)
    rw [hr]
    show settle (fun n => iterate (fun Q => some (R Q)) n (put y k)) = some r
    exact settle_eq_some N (fun n hn => ((table n).table y d (draw_keeps p F hF y N n d hn h) k).trans hr)

/-- What a weight reads is its moment, where the distribution is defined. -/
theorem observed {u : γ → Option ℝ} {e : Option (D γ)} {r : Option ℝ} (h : Reads u e r) :
    momentValue u e = Binding.guardValue (Binding.definedValue e) r := by
  cases e with
  | none => rfl
  | some d => exact (h d rfl).2

theorem reads_same {u : γ → Option ℝ} {e e' : Option (D γ)} {r : Option ℝ} (h : Reads u e r) (he : e = e') : Reads u e' r := he ▸ h

/-- A call, with the function and the argument that are there in either order. -/
theorem call_order {β : Type} (H : Option (α → Option β)) (a : Option α) : (a.bind fun y => H.bind fun h => h y) = H.bind fun h => a.bind h := by
  cases a <;> cases H <;> rfl

end QSym.Recursion
