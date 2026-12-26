import QSym.RecursionIterated
import QSym.SummationElementary
import QSym.Binomial

/-! Recursions on a counter and more whose rows at n+1 are a number times the value
at n for one change of the rest and another number times that for another one,
where the two changes lead to the same in any order: the value at n is a binomial
sum over the times that the first one is taken of what the rows at 0 make of the
rest after them. -/
namespace QSym.Recursion.Shifts
open Value Summation

variable {σ τ K : Type} [CommSemiring K]

private theorem finite_none {s : Finset ℕ} {f : ℕ → Option K} {i : ℕ} (hi : i ∈ s) (h : f i = none) : finite s f = none := by
  rw [finite, if_neg]
  intro all
  have := all i hi
  rw [h] at this; exact absurd this (by simp)
private theorem finite_values {s : Finset ℕ} {f : ℕ → Option K} {v : ℕ → K} (h : ∀ i ∈ s, f i = some (v i)) :
    finite s f = some (∑ i ∈ s, v i) := by
  rw [finite, if_pos (fun i hi => by rw [h i hi]; rfl)]
  exact congrArg some (Finset.sum_congr rfl fun i hi => by rw [h i hi]; rfl)
private theorem finite_same {s : Finset ℕ} {f g : ℕ → Option K} (h : ∀ i ∈ s, f i = g i) : finite s f = finite s g := by
  unfold finite
  have e : (∀ i ∈ s, (f i).isSome) ↔ (∀ i ∈ s, (g i).isSome) :=
    ⟨fun k i hi => by rw [← h i hi]; exact k i hi, fun k i hi => by rw [h i hi]; exact k i hi⟩
  by_cases k : ∀ i ∈ s, (f i).isSome
  · rw [if_pos k, if_pos (e.mp k)]; exact congrArg some (Finset.sum_congr rfl fun i hi => by rw [h i hi])
  · rw [if_neg k, if_neg (fun k' => k (e.mpr k'))]

/-- The values after j changes of the first kind and n-j of the second, with their
numbers. -/
noncomputable def total (p q : K) (v : ℕ → ℕ → Option K) (n : ℕ) : Option K :=
  finite (Finset.range (n+1)) (fun j => mul (some ((n.choose j : K) * p ^ j * q ^ (n-j))) (v j (n-j)))

private theorem total_zero (p q : K) (v : ℕ → ℕ → Option K) : total p q v 0 = v 0 0 := by
  cases h : v 0 0 with
  | none => exact finite_none (i := 0) (by simp) (by show mul _ (v 0 0) = none; rw [h]; rfl)
  | some r =>
    have e : ∀ i ∈ Finset.range (0+1), mul (some (((0 : ℕ).choose i : K) * p ^ i * q ^ (0-i))) (v i (0-i)) = some r := by
      intro i hi
      have : i = 0 := by have := Finset.mem_range.mp hi; omega
      subst this; show mul _ (v 0 0) = _; rw [h]; simp [mul]
    exact (finite_values (v := fun _ => r) e).trans (by simp)

private theorem pascal (p q : K) (r : ℕ → ℕ → K) (n : ℕ) :
    p * (∑ j ∈ Finset.range (n+1), (n.choose j : K) * p ^ j * q ^ (n-j) * r (j+1) (n-j)) + q * (∑ j ∈ Finset.range (n+1), (n.choose j : K) * p ^ j * q ^ (n-j) * r j (n-j+1)) =
      ∑ j ∈ Finset.range (n+2), ((n+1).choose j : K) * p ^ j * q ^ (n+1-j) * r j (n+1-j) := by
  rw [Finset.sum_range_succ' _ (n+1)]
  have up : ∀ j ∈ Finset.range (n+1), ((n+1).choose (j+1) : K) * p ^ (j+1) * q ^ (n+1-(j+1)) * r (j+1) (n+1-(j+1)) =
      p * ((n.choose j : K) * p ^ j * q ^ (n-j) * r (j+1) (n-j)) + (n.choose (j+1) : K) * p ^ (j+1) * q ^ (n-j) * r (j+1) (n-j) := by
    intro j _
    rw [Nat.choose_succ_succ, show n+1-(j+1) = n-j by omega]; push_cast; ring
  rw [Finset.sum_congr rfl up, Finset.sum_add_distrib, Finset.mul_sum, _root_.add_assoc]
  congr 1
  have down : ∀ j ∈ Finset.range (n+1), q * ((n.choose j : K) * p ^ j * q ^ (n-j) * r j (n-j+1)) = (n.choose j : K) * p ^ j * q ^ (n+1-j) * r j (n+1-j) := by
    intro j hj
    have := Finset.mem_range.mp hj
    rw [show n+1-j = n-j+1 by omega, pow_succ]; ring
  rw [Finset.mul_sum, Finset.sum_congr rfl down, Finset.sum_range_succ' (fun j => (n.choose j : K) * p ^ j * q ^ (n+1-j) * r j (n+1-j)) n,
    Finset.sum_range_succ (fun j => (n.choose (j+1) : K) * p ^ (j+1) * q ^ (n-j) * r (j+1) (n-j)) n, Nat.choose_succ_self]
  have last : ∀ j ∈ Finset.range n, (n.choose (j+1) : K) * p ^ (j+1) * q ^ (n+1-(j+1)) * r (j+1) (n+1-(j+1)) = (n.choose (j+1) : K) * p ^ (j+1) * q ^ (n-j) * r (j+1) (n-j) := by
    intro j _; rw [show n+1-(j+1) = n-j by omega]
  rw [Finset.sum_congr rfl last]
  simp

private theorem total_step (p q : K) (v : ℕ → ℕ → Option K) (n : ℕ) :
    Value.add (mul (some p) (total p q (fun j m => v (j+1) m) n)) (mul (some q) (total p q (fun j m => v j (m+1)) n)) = total p q v (n+1) := by
  classical
  by_cases h : ∀ j ∈ Finset.range (n+2), (v j (n+1-j)).isSome
  · have all : ∀ j m, j + m = n+1 → v j m = some ((v j m).getD 0) := by
      intro j m e
      have := h j (Finset.mem_range.mpr (by omega))
      rw [show n+1-j = m by omega] at this
      obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp this
      rw [hr]; rfl
    have one : total p q (fun j m => v (j+1) m) n = some (∑ j ∈ Finset.range (n+1), (n.choose j : K) * p ^ j * q ^ (n-j) * (v (j+1) (n-j)).getD 0) := by
      refine finite_values fun j hj => ?_
      have hj := Finset.mem_range.mp hj
      show mul _ (v (j+1) (n-j)) = _
      rw [all (j+1) (n-j) (by omega)]; rfl
    have two : total p q (fun j m => v j (m+1)) n = some (∑ j ∈ Finset.range (n+1), (n.choose j : K) * p ^ j * q ^ (n-j) * (v j (n-j+1)).getD 0) := by
      refine finite_values fun j hj => ?_
      have hj := Finset.mem_range.mp hj
      show mul _ (v j (n-j+1)) = _
      rw [all j (n-j+1) (by omega)]; rfl
    have right : total p q v (n+1) = some (∑ j ∈ Finset.range (n+2), ((n+1).choose j : K) * p ^ j * q ^ (n+1-j) * (v j (n+1-j)).getD 0) := by
      refine finite_values fun j hj => ?_
      have hj := Finset.mem_range.mp hj
      rw [all j (n+1-j) (by omega)]; rfl
    rw [one, two, right, ← pascal p q (fun j m => (v j m).getD 0)]; rfl
  · push_neg at h
    obtain ⟨j, hj, hn⟩ := h
    have hn : v j (n+1-j) = none := by simpa using hn
    have right : total p q v (n+1) = none := finite_none hj (by show mul _ (v j (n+1-j)) = none; rw [hn]; rfl)
    have hj := Finset.mem_range.mp hj
    rw [right]
    cases j with
    | zero =>
      have : total p q (fun j m => v j (m+1)) n = none := finite_none (i := 0) (by simp) (by
        show mul _ (v 0 (n-0+1)) = none
        rw [show n-0+1 = n+1-0 by omega, hn]; rfl)
      rw [this]; cases total p q (fun j m => v (j+1) m) n <;> rfl
    | succ j =>
      have : total p q (fun j m => v (j+1) m) n = none := finite_none (i := j) (Finset.mem_range.mpr (by omega)) (by
        show mul _ (v (j+1) (n-j)) = none
        rw [show n-j = n+1-(j+1) by omega, hn]; rfl)
      rw [this]; rfl

theorem value {H : σ → Option K} {R : (σ → Option K) → σ → Option K} (same : H = R H) {S : ℕ → τ → Option σ} {B : τ → Option K}
    {g h : τ → Option τ} {G : ℕ → ℕ → τ → Option τ} {p q : K} (base : ∀ v, (S 0 v).bind (R H) = B v)
    (rows : ∀ n v, (S (n+1) v).bind (R H) = Value.add (mul (some p) ((g v).bind (fun u => (S n u).bind H))) (mul (some q) ((h v).bind (fun u => (S n u).bind H))))
    (origin : ∀ v, G 0 0 v = some v) (left : ∀ j m v, (g v).bind (G j m) = G (j+1) m v) (right : ∀ j m v, (h v).bind (G j m) = G j (m+1) v) :
    ∀ n v, (S n v).bind H = total p q (fun j m => (G j m v).bind B) n := by
  intro n
  induction n with
  | zero => intro v; rw [total_zero, origin]; exact (congrArg _ same).trans (base v)
  | succ n ih =>
    intro v
    rw [show (S (n+1) v).bind H = (S (n+1) v).bind (R H) from congrArg _ same, rows, ← total_step]
    have along {f : τ → Option τ} {a b : ℕ → ℕ} (e : ∀ j m v, (f v).bind (G j m) = G (a j) (b m) v) :
        (f v).bind (fun u => (S n u).bind H) = total p q (fun j m => (G (a j) (b m) v).bind B) n := by
      cases x : f v with
      | none =>
        refine (finite_none (i := 0) (by simp) ?_).symm
        show mul _ ((G (a 0) (b (n-0)) v).bind B) = none
        rw [← e, x]; rfl
      | some u =>
        show (S n u).bind H = _
        rw [ih]
        refine congrArg (fun w => total p q w n) (funext fun j => funext fun m => ?_)
        rw [← e, x]; rfl
    rw [along (a := fun j => j+1) (b := fun m => m) left, along (a := fun j => j) (b := fun m => m+1) right]

private theorem more (a b : ℕ) : Functions.addN.apply (some a) (some b) = some (a+b) := by simp [Function2.apply, Functions.addN]
private theorem less {n k : ℕ} (h : k ≤ n) : Functions.subN.apply (some n) (some k) = some (n-k) := by simp [Function2.apply, Functions.subN, h]
private theorem there {α : Type} {x : Option α} (h : Binding.definedValue x = some true) : ∃ a, x = some a :=
  Option.isSome_iff_exists.mp (Option.some.inj h)

/-- With the numbers, the states and the terms of the sum as they are written. -/
theorem solution {H : σ → Option K} {R : (σ → Option K) → σ → Option K} (unfold : some H = some (R H))
    {S : Option ℕ → τ → Option σ} {B : τ → Option K} {g h : τ → Option τ} {G : ℕ → ℕ → τ → Option τ} {P Q : Option K}
    {O I : Option ℕ} (hO : O = some 0) (hI : I = some 1) (hP : Binding.definedValue P = some true) (hQ : Binding.definedValue Q = some true)
    {C : σ → Option ℕ} {c : σ → ℕ} (hC : ∀ s, C s = some (c s)) {V : σ → Option τ} (whole : ∀ s, (V s).bind (S (some (c s))) = some s)
    {add times : Option K → Option K → Option K} (ha : add = Value.add) (hm : times = Value.mul)
    {cast : Option ℕ → Option K} (hcast : ∀ n : ℕ, cast (some n) = some (n : K))
    {pow : Option K → Option ℕ → Option K} (hpow : ∀ (p : K) (j : ℕ), pow (some p) (some j) = some (p ^ j))
    (base : ∀ k v, (S O v).bind (R k) = B v)
    (rows : ∀ k n v, (S (Functions.addN.apply (some n) I) v).bind (R k) =
      add (times P ((g v).bind (fun u => (S (some n) u).bind k))) (times Q ((h v).bind (fun u => (S (some n) u).bind k))))
    (origin : ∀ v, G 0 0 v = some v)
    (left : ∀ j m v, (g v).bind (G j m) = (((Functions.addN.apply (some j) I).bind (fun j => some (fun m => some (G j m)))).bind (fun f => f m)).bind (fun f => f v))
    (right : ∀ j m v, (h v).bind (G j m) = ((Functions.addN.apply (some m) I).bind (fun m => some (G j m))).bind (fun f => f v)) :
    some H = some (fun s => rangeValue (some (fun j => times (times (times (cast (Binding.chooseValue (C s) (some j))) (pow P (some j))) (pow Q (Functions.subN.apply (C s) (some j))))
      ((((Functions.subN.apply (C s) (some j)).bind (fun m => some (G j m))).bind (fun f => (V s).bind f)).bind B))) (Functions.addN.apply (C s) I)) := by
  subst hO hI ha hm
  obtain ⟨p, rfl⟩ := there hP
  obtain ⟨q, rfl⟩ := there hQ
  have key := value (Option.some.inj unfold) (S := fun n => S (some n)) (B := B) (g := g) (h := h) (G := G) (p := p) (q := q)
    (base H) (fun n v => by have e := rows H n v; rwa [more] at e) origin
    (fun j m v => by have e := left j m v; rwa [more] at e) (fun j m v => by have e := right j m v; rwa [more] at e)
  refine congrArg some (funext fun s => ?_)
  obtain ⟨v, hv⟩ : ∃ v, V s = some v := by
    have w := whole s
    cases x : V s with
    | none => rw [x] at w; exact absurd w (by simp)
    | some v => exact ⟨v, rfl⟩
  have w := whole s
  rw [hv, Option.some_bind] at w
  have e : H s = (S (some (c s)) v).bind H := by rw [w]; rfl
  rw [e, key, hC, more]
  refine finite_same fun j hj => ?_
  have hj := Finset.mem_range.mp hj
  rw [less (by omega), hv, hpow, hpow, show Binding.chooseValue (some (c s)) (some j) = some ((c s).choose j) by simp [Binding.chooseValue], hcast]
  rfl

theorem castN (n : ℕ) : some n = some ((n : ℕ) : ℕ) := rfl
theorem castZ (n : ℕ) : Functions.castNZ.apply (some n) = some (n : ℤ) := by simp [Function1.apply, Functions.castNZ]
theorem castQ (n : ℕ) : Functions.castZQ.apply (Functions.castNZ.apply (some n)) = some (n : ℚ) := by simp [Function1.apply, Functions.castNZ, Functions.castZQ]
theorem castR (n : ℕ) : Functions.castQR.apply (Functions.castZQ.apply (Functions.castNZ.apply (some n))) = some (n : ℝ) := by
  simp [Function1.apply, Functions.castNZ, Functions.castZQ, Functions.castQR]
theorem powN (p j : ℕ) : Functions.powNN.apply (some p) (some j) = some (p ^ j) := by simp [Function2.apply, Functions.powNN]
theorem powZ (p : ℤ) (j : ℕ) : Functions.powZN.apply (some p) (some j) = some (p ^ j) := by simp [Function2.apply, Functions.powZN]
theorem powQ (p : ℚ) (j : ℕ) : Functions.powQN.apply (some p) (some j) = some (p ^ j) := by simp [Function2.apply, Functions.powQN]
theorem powR (p : ℝ) (j : ℕ) : Functions.powRN.apply (some p) (some j) = some (p ^ j) := by simp [Function2.apply, Functions.powRN]

end QSym.Recursion.Shifts
