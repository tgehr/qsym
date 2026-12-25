import QSym.RecursionMoving
import QSym.RecursionPick
import QSym.Binomial

/-! A recursion on the naturals that takes one of two steps from the value
before, drawn with fixed masses, where the steps lead to the same value in any
order: what a weight gives its value is a binomial sum over the steps of the
first kind. -/
namespace QSym.Recursion.Walk
open Distribution Value Summation

variable {β : Type}

private theorem moment_step {γ δ : Type} (w : δ → Option ℝ) (d : Option (D γ)) (K : γ → Option (D δ)) :
    momentValue w (bindValue d (some K)) = momentValue (fun x => momentValue w (K x)) d := by
  rw [moment_bindValue, moment_eq]
private theorem moment_point (w : β → Option ℝ) (x : Option β) : momentValue w (diracValue x) = x.bind w := by
  cases x with
  | none => rfl
  | some x => exact moment_dirac w x

private theorem finite_none {s : Finset ℕ} {f : ℕ → Option ℝ} {i : ℕ} (hi : i ∈ s) (h : f i = none) : finite s f = none := by
  rw [finite, if_neg]
  intro all
  have := all i hi
  rw [h] at this; exact absurd this (by simp)
private theorem finite_values {s : Finset ℕ} {f : ℕ → Option ℝ} {v : ℕ → ℝ} (h : ∀ i ∈ s, f i = some (v i)) :
    finite s f = some (∑ i ∈ s, v i) := by
  rw [finite, if_pos (fun i hi => by rw [h i hi]; rfl)]
  exact congrArg some (Finset.sum_congr rfl fun i hi => by rw [h i hi]; rfl)
private theorem finite_same {s : Finset ℕ} {f g : ℕ → Option ℝ} (h : ∀ i ∈ s, f i = g i) : finite s f = finite s g := by
  unfold finite
  have e : (∀ i ∈ s, (f i).isSome) ↔ (∀ i ∈ s, (g i).isSome) :=
    ⟨fun k i hi => by rw [← h i hi]; exact k i hi, fun k i hi => by rw [h i hi]; exact k i hi⟩
  by_cases k : ∀ i ∈ s, (f i).isSome
  · rw [if_pos k, if_pos (e.mp k)]; exact congrArg some (Finset.sum_congr rfl fun i hi => by rw [h i hi])
  · rw [if_neg k, if_neg (fun k' => k (e.mpr k'))]

/-- The values at j steps of one kind and n-j of the other, with their masses. -/
noncomputable def total (p q : ℝ) (v : ℕ → ℕ → Option ℝ) (n : ℕ) : Option ℝ :=
  finite (Finset.range (n+1)) (fun j => mul (some ((n.choose j : ℝ) * p ^ j * q ^ (n-j))) (v j (n-j)))

private theorem total_zero (p q : ℝ) (v : ℕ → ℕ → Option ℝ) : total p q v 0 = v 0 0 := by
  cases h : v 0 0 with
  | none => exact finite_none (i := 0) (by simp) (by show mul _ (v 0 0) = none; rw [h]; rfl)
  | some r =>
    have e : ∀ i ∈ Finset.range (0+1), mul (some (((0 : ℕ).choose i : ℝ) * p ^ i * q ^ (0-i))) (v i (0-i)) = some r := by
      intro i hi
      have : i = 0 := by have := Finset.mem_range.mp hi; omega
      subst this; show mul _ (v 0 0) = _; rw [h]; simp [mul]
    exact (finite_values (v := fun _ => r) e).trans (by simp)

private theorem pascal (p q : ℝ) (r : ℕ → ℕ → ℝ) (n : ℕ) :
    ∑ j ∈ Finset.range (n+1), (n.choose j : ℝ) * p ^ j * q ^ (n-j) * (p * r (j+1) (n-j) + q * r j (n-j+1)) =
      ∑ j ∈ Finset.range (n+2), ((n+1).choose j : ℝ) * p ^ j * q ^ (n+1-j) * r j (n+1-j) := by
  rw [Finset.sum_range_succ' _ (n+1)]
  have up : ∀ j ∈ Finset.range (n+1), ((n+1).choose (j+1) : ℝ) * p ^ (j+1) * q ^ (n+1-(j+1)) * r (j+1) (n+1-(j+1)) =
      (n.choose j : ℝ) * p ^ j * q ^ (n-j) * (p * r (j+1) (n-j)) + (n.choose (j+1) : ℝ) * p ^ (j+1) * q ^ (n-j) * r (j+1) (n-j) := by
    intro j _
    rw [Nat.choose_succ_succ, show n+1-(j+1) = n-j by omega]; push_cast; ring
  rw [Finset.sum_congr rfl up, Finset.sum_add_distrib]
  have split : ∀ j ∈ Finset.range (n+1), (n.choose j : ℝ) * p ^ j * q ^ (n-j) * (p * r (j+1) (n-j) + q * r j (n-j+1)) =
      (n.choose j : ℝ) * p ^ j * q ^ (n-j) * (p * r (j+1) (n-j)) + (n.choose j : ℝ) * p ^ j * q ^ (n+1-j) * r j (n+1-j) := by
    intro j hj
    have := Finset.mem_range.mp hj
    rw [show n+1-j = n-j+1 by omega, pow_succ]; ring
  rw [Finset.sum_congr rfl split, Finset.sum_add_distrib, _root_.add_assoc]
  congr 1
  rw [Finset.sum_range_succ' (fun j => (n.choose j : ℝ) * p ^ j * q ^ (n+1-j) * r j (n+1-j)) n, Finset.sum_range_succ (fun j => (n.choose (j+1) : ℝ) * p ^ (j+1) * q ^ (n-j) * r (j+1) (n-j)) n]
  rw [Nat.choose_succ_self]
  have last : ∀ j ∈ Finset.range n, (n.choose (j+1) : ℝ) * p ^ (j+1) * q ^ (n+1-(j+1)) * r (j+1) (n+1-(j+1)) = (n.choose (j+1) : ℝ) * p ^ (j+1) * q ^ (n-j) * r (j+1) (n-j) := by
    intro j _; rw [show n+1-(j+1) = n-j by omega]
  rw [Finset.sum_congr rfl last]
  simp

private theorem total_step (p q : ℝ) (v : ℕ → ℕ → Option ℝ) (n : ℕ) :
    total p q (fun j m => Value.add (mul (some p) (v (j+1) m)) (mul (some q) (v j (m+1)))) n = total p q v (n+1) := by
  classical
  by_cases h : ∀ j ∈ Finset.range (n+2), (v j (n+1-j)).isSome
  · have all : ∀ j m, j + m = n+1 → v j m = some ((v j m).getD 0) := by
      intro j m e
      have := h j (Finset.mem_range.mpr (by omega))
      rw [show n+1-j = m by omega] at this
      obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp this
      rw [hr]; rfl
    have left : total p q (fun j m => Value.add (mul (some p) (v (j+1) m)) (mul (some q) (v j (m+1)))) n =
        some (∑ j ∈ Finset.range (n+1), (n.choose j : ℝ) * p ^ j * q ^ (n-j) * (p * (v (j+1) (n-j)).getD 0 + q * (v j (n-j+1)).getD 0)) := by
      refine finite_values fun j hj => ?_
      have hj := Finset.mem_range.mp hj
      show mul _ (Value.add (mul _ (v (j+1) (n-j))) (mul _ (v j (n-j+1)))) = _
      rw [all (j+1) (n-j) (by omega), all j (n-j+1) (by omega)]; rfl
    have right : total p q v (n+1) = some (∑ j ∈ Finset.range (n+2), ((n+1).choose j : ℝ) * p ^ j * q ^ (n+1-j) * (v j (n+1-j)).getD 0) := by
      refine finite_values fun j hj => ?_
      have hj := Finset.mem_range.mp hj
      rw [all j (n+1-j) (by omega)]; rfl
    rw [left, right, pascal p q (fun j m => (v j m).getD 0)]
  · push_neg at h
    obtain ⟨j, hj, hn⟩ := h
    have hn : v j (n+1-j) = none := by simpa using hn
    have right : total p q v (n+1) = none := finite_none hj (by show mul _ (v j (n+1-j)) = none; rw [hn]; rfl)
    have hj := Finset.mem_range.mp hj
    rw [right]
    cases j with
    | zero =>
      refine finite_none (i := 0) (by simp) ?_
      show mul _ (Value.add (mul _ (v 1 (n-0))) (mul _ (v 0 (n-0+1)))) = none
      rw [show n-0+1 = n+1-0 by omega, hn]; cases v 1 (n-0) <;> rfl
    | succ j =>
      refine finite_none (i := j) (Finset.mem_range.mpr (by omega)) ?_
      show mul _ (Value.add (mul _ (v (j+1) (n-j))) _) = none
      rw [show n-j = n+1-(j+1) by omega, hn]; rfl

/-! ## Rows that read one call -/

private theorem atoms_list {e : D β} (h : Atoms e) : ∃ l : List (β × ℝ), l ≠ [] ∧ ∀ f, integrate e f = listIntegral l f := by
  induction h with
  | dirac x => exact ⟨[(x, 1)], List.cons_ne_nil _ _, fun f => by
      show f x = Value.add (Value.mul (some 1) (f x)) (some 0)
      rw [Value.mul_one_left, Value.add_zero_right]⟩
  | add _ _ ia ib =>
    obtain ⟨l, hl, il⟩ := ia
    obtain ⟨l', _, il'⟩ := ib
    exact ⟨l ++ l', fun h => hl (List.append_eq_nil_iff.mp h).1, fun f => by
      show Value.add (integrate _ f) (integrate _ f) = _
      rw [il, il', listIntegral_append]⟩
  | scale r _ ih =>
    obtain ⟨l, hl, il⟩ := ih
    exact ⟨scaleList r l, fun h => hl (List.map_eq_nil_iff.mp h), fun f => by
      show Value.mul (some r) (integrate _ f) = _
      rw [il, listIntegral_scale]⟩

private theorem list_add (l : List (β × ℝ)) (a b : β → Option ℝ) :
    listIntegral l (fun x => Value.add (a x) (b x)) = Value.add (listIntegral l a) (listIntegral l b) := by
  induction l with
  | nil => simp [listIntegral_nil, Value.add]
  | cons p l ih =>
    rw [listIntegral_cons, listIntegral_cons, listIntegral_cons, ih]
    cases a p.1 <;> cases b p.1 <;> cases listIntegral l a <;> cases listIntegral l b <;>
      simp [Value.add, Value.mul, mul_add, add_add_add_comm]

private theorem list_mul {l : List (β × ℝ)} (hl : l ≠ []) (r : Option ℝ) (a : β → Option ℝ) :
    listIntegral l (fun x => Value.mul r (a x)) = Value.mul r (listIntegral l a) := by
  cases r with
  | none =>
    cases l with
    | nil => exact (hl rfl).elim
    | cons p l => rfl
  | some r =>
    clear hl
    induction l with
    | nil => simp [listIntegral_nil, Value.mul]
    | cons p l ih =>
      rw [listIntegral_cons, listIntegral_cons, ih]
      cases a p.1 <;> cases listIntegral l a <;> simp [Value.add, Value.mul, mul_add, _root_.mul_left_comm]

private theorem moment_some (w : β → Option ℝ) (e : D β) : momentValue w (some e) = integrate e w := moment_eq w (some e)

private theorem atoms_add {e : D β} (h : Atoms e) (a b : β → Option ℝ) :
    momentValue (fun x => Value.add (a x) (b x)) (some e) = Value.add (momentValue a (some e)) (momentValue b (some e)) := by
  obtain ⟨l, _, il⟩ := atoms_list h
  rw [moment_some, moment_some, moment_some, il, il, il, list_add]
private theorem atoms_mul {e : D β} (h : Atoms e) (r : Option ℝ) (a : β → Option ℝ) :
    momentValue (fun x => Value.mul r (a x)) (some e) = Value.mul r (momentValue a (some e)) := by
  obtain ⟨l, hl, il⟩ := atoms_list h
  rw [moment_some, moment_some, il, il, list_mul hl]

/-- What a distribution of the points of another one gives a weight is what the
other one gives to what its points give to the weight. -/
def Linear {γ : Type} (T : D β → Option (D γ)) : Prop :=
  ∀ e, Atoms e → ∀ w, momentValue w (T e) = momentValue (fun x => momentValue w (T (.dirac x))) (some e)

theorem linear_call : Linear (fun e : D β => some e) := fun e _ w => by
  show momentValue w (some e) = momentValue (fun x => momentValue w (diracValue (some x))) (some e)
  rw [show (fun x => momentValue w (diracValue (some x))) = w from funext fun x => moment_dirac w x]
theorem linear_add {γ : Type} {T S : D β → Option (D γ)} (hT : Linear T) (hS : Linear S) : Linear (fun e => addValue (T e) (S e)) := fun e he w => by
  show momentValue w (addValue (T e) (S e)) = momentValue (fun x => momentValue w (addValue (T (.dirac x)) (S (.dirac x)))) (some e)
  rw [moment_add, hT e he, hS e he, ← atoms_add he]
  exact congrArg (fun f => momentValue f (some e)) (funext fun x => (moment_add _ _ _).symm)
theorem linear_scale {γ : Type} (r : Option ℝ) {T : D β → Option (D γ)} (hT : Linear T) : Linear (fun e => scaleValue r (T e)) := fun e he w => by
  show momentValue w (scaleValue r (T e)) = momentValue (fun x => momentValue w (scaleValue r (T (.dirac x)))) (some e)
  rw [moment_scale, hT e he, ← atoms_mul he]
  exact congrArg (fun f => momentValue f (some e)) (funext fun x => (moment_scale _ _ _).symm)
theorem linear_bind {γ δ : Type} (K : γ → Option (D δ)) {T : D β → Option (D γ)} (hT : Linear T) : Linear (fun e => bindValue (T e) (some K)) := fun e he w => by
  show momentValue w (bindValue (T e) (some K)) = momentValue (fun x => momentValue w (bindValue (T (.dirac x)) (some K))) (some e)
  rw [moment_step, hT e he]
  exact congrArg (fun f => momentValue f (some e)) (funext fun x => (moment_step _ _ _).symm)

/-- The same with the composition of real numbers, after the call. -/
theorem linear_bind_real (K : β → Option (D ℝ)) : Linear (fun e : D β => GraphFibre.realBindValue (some e) (some K)) := fun e he w => by
  have same : ∀ {d : D β}, Atoms d → GraphFibre.realBindValue (some d) (some K) = bindValue (some d) (some K) :=
    fun h => realBindValue_atoms (fun _ e => Option.some.inj e ▸ h) _
  show momentValue w (GraphFibre.realBindValue (some e) (some K)) = momentValue (fun x => momentValue w (GraphFibre.realBindValue (some (.dirac x)) (some K))) (some e)
  rw [same he, show (fun x => momentValue w (GraphFibre.realBindValue (some (.dirac x)) (some K))) = fun x => momentValue w (bindValue (some (.dirac x)) (some K)) from
    funext fun x => congrArg (momentValue w) (same (.dirac x))]
  exact linear_bind K linear_call e he w

/-- The observation by a weight of the recursion from A whose rows at n+1 are a
linear function of its value at n that takes a point x to the masses P and Q at
g x and h x; G j m is the value after j steps of the first kind and m of the
second. -/
theorem solution (draws : Draw ℕ β β) {F : (ℕ → Option (D β)) → Option (ℕ → Option (D β))}
    (hF : ∀ g, (∀ y, AtomsValue (g y)) → F g = some (fun x => draws.eval g x))
    {R : (ℕ → Option (D β)) → ℕ → Option (D β)} (hR : ∀ H, F H = some (R H)) {T : D β → Option (D β)} (hT : Linear T)
    {A : Option β} {P Q : Option ℝ} {g h : β → Option β} {G : ℕ → ℕ → Option β} {one : Option ℕ}
    (hP : Binding.definedValue P = some true) (hQ : Binding.definedValue Q = some true) (h1 : one = some 1)
    (start : ∀ H, R H 0 = diracValue A) (next : ∀ H n, (Functions.addN.apply (some n) one).bind (R H) = (H n).bind T)
    (step : ∀ W x, momentValue W (T (.dirac x)) = Value.add (mul P ((g x).bind W)) (mul Q ((h x).bind W)))
    (origin : G 0 0 = A) (left : ∀ j m : ℕ, (G j m).bind g = ((Functions.addN.apply (some j) one).bind (fun j => some (G j))).bind (fun f => f m))
    (right : ∀ j m : ℕ, (G j m).bind h = (Functions.addN.apply (some m) one).bind (G j)) (w : β → Option ℝ) (X : Option ℕ) :
    momentValue w ((fixedValue (some F)).bind (fun H => X.bind H)) =
      rangeValue (some (fun j => mul (mul (mul (Functions.castQR.apply (Functions.castZQ.apply (Functions.castNZ.apply (Binding.chooseValue X (some j)))))
        (Functions.powRN.apply P (some j))) (Functions.powRN.apply Q (Functions.subN.apply X (some j))))
        (((Functions.subN.apply X (some j)).bind (G j)).bind w))) (Functions.addN.apply X one) := by
  subst h1
  obtain ⟨p, rfl⟩ := Option.isSome_iff_exists.mp (Option.some.inj hP)
  obtain ⟨q, rfl⟩ := Option.isSome_iff_exists.mp (Option.some.inj hQ)
  have more (n : ℕ) : Functions.addN.apply (some n) (some 1) = some (n+1) := by simp [Function2.apply, Functions.addN]
  have less {n k : ℕ} (h : k ≤ n) : Functions.subN.apply (some n) (some k) = some (n-k) := by simp [Function2.apply, Functions.subN, h]
  have next : ∀ H n, R H (n+1) = (H n).bind T := fun H n => by have := next H n; rwa [more] at this
  have left : ∀ j m, (G j m).bind g = G (j+1) m := fun j m => by have := left j m; rwa [more] at this
  have right : ∀ j m, (G j m).bind h = G j (m+1) := fun j m => by have := right j m; rwa [more] at this
  obtain ⟨chain, fixed⟩ : ∃ c, fixedValue (some F) = some c := ⟨_, rfl⟩
  have atoms : ∀ n, AtomsValue (chain n) := fun n => by
    have := fixed_draw_atoms draws F hF (some n)
    rwa [fixed] at this
  have rows : ∀ n, chain n = R chain n := fun n => by
    have := draw_unfold draws F hF
    rw [fixed, Option.some_bind, hR] at this
    exact congrFun (Option.some.inj this) n
  have key : ∀ n w, momentValue w (chain n) = total p q (fun j m => (G j m).bind w) n := by
    intro n
    induction n with
    | zero => intro w; rw [rows, start, total_zero, origin]; exact moment_point w A
    | succ n ih =>
      intro w
      have through : momentValue w (chain (n+1)) = momentValue (fun x => momentValue w (T (.dirac x))) (chain n) := by
        rw [rows, next]
        cases e : chain n with
        | none => rfl
        | some d => exact hT d (atoms n d e) w
      rw [through, ih, ← total_step]
      refine congrArg (fun v => total p q v n) (funext fun j => funext fun m => ?_)
      have l := left j m
      have r := right j m
      cases e : G j m with
      | none =>
        rw [e] at l
        show none = Value.add (mul (some p) ((G (j+1) m).bind w)) _
        rw [← l]; rfl
      | some x =>
        rw [e] at l r
        show momentValue w (T (.dirac x)) = Value.add (mul (some p) ((G (j+1) m).bind w)) (mul (some q) ((G j (m+1)).bind w))
        rw [step, ← l, ← r]; rfl
  rw [fixed]
  cases X with
  | none => rfl
  | some n =>
    show momentValue w (chain n) = _
    rw [key, more]
    refine finite_same fun j hj => ?_
    have hj := Finset.mem_range.mp hj
    rw [less (by omega)]
    simp [Function1.apply, Function2.apply, Functions.castNZ, Functions.castZQ, Functions.castQR, Binding.chooseValue, Functions.powRN, mul]

end QSym.Recursion.Walk
