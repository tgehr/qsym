import QSym.SummationFactorial
import QSym.SummationComplement
import QSym.Binomial
import Mathlib.Data.Nat.Choose.Sum

/-! The sum of a polynomial in the index with binomial weights: ∑ P(k)·C(n,k)·x^k·y^(n-k)
over k ≤ n is ∑ c_j·C(n,j)·x^j·(x+y)^(n-j), for the coefficients c_j of P in the basis of
the binomials. -/
noncomputable section
namespace QSym.GeometricMoments.Newton
open Distribution.StepSource Summation Nat

/-- What the sum is, from the place j of the coefficients on. -/
def binomialEval (n : ℕ) (x s : ℝ) : List ℚ → ℕ → ℝ
  | [], _ => 0
  | c :: cs, j => (c : ℝ) * ((n.choose j : ℝ) * (x^j * s^(n-j))) + binomialEval n x s cs (j+1)

private theorem choose_weights (x y : ℝ) (n j : ℕ) :
    ∑ k ∈ Finset.range (n+1), (k.choose j : ℝ) * ((n.choose k : ℝ) * (x^k * y^(n-k))) =
      (n.choose j : ℝ) * (x^j * (x+y)^(n-j)) := by
  by_cases h : j ≤ n
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [show j + m + 1 = j + (m+1) by ring, Finset.sum_range_add]
    have low : ∑ k ∈ Finset.range j, (k.choose j : ℝ) * (((j+m).choose k : ℝ) * (x^k * y^(j+m-k))) = 0 :=
      Finset.sum_eq_zero fun k hk => by rw [Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hk)]; simp
    rw [low, _root_.zero_add, Nat.add_sub_cancel_left, add_pow, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi : i ≤ m := by have := Finset.mem_range.mp hi; omega
    have e : ((j+m).choose (j+i) : ℝ) * ((j+i).choose j : ℝ) = ((j+m).choose j : ℝ) * (m.choose i : ℝ) := by
      have := Nat.choose_mul (n := j+m) (k := j+i) (s := j) (by omega) (by omega)
      rw [Nat.add_sub_cancel_left, Nat.add_sub_cancel_left] at this
      exact_mod_cast this
    rw [show j+m-(j+i) = m-i by omega, pow_add]
    linear_combination (x^j*x^i*y^(m-i)) * e
  · have zero : ∀ k ∈ Finset.range (n+1), (k.choose j : ℝ) * ((n.choose k : ℝ) * (x^k * y^(n-k))) = 0 := fun k hk => by
      rw [Nat.choose_eq_zero_of_lt (show k < j by have := Finset.mem_range.mp hk; omega)]; simp
    rw [Finset.sum_eq_zero zero, Nat.choose_eq_zero_of_lt (show n < j by omega)]; simp

private theorem newton_weights (x y : ℝ) (n : ℕ) (cs : List ℚ) (j : ℕ) :
    ∑ k ∈ Finset.range (n+1), newton cs j k * ((n.choose k : ℝ) * (x^k * y^(n-k))) = binomialEval n x (x+y) cs j := by
  induction cs generalizing j with
  | nil => simp [newton, binomialEval]
  | cons c cs ih =>
    simp only [newton, binomialEval, add_mul, Finset.sum_add_distrib, ih]
    congr 1
    rw [← choose_weights, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring

/-- What the sum reads, written out: the weights of the places from j on. -/
def BinomialAt (N : Option ℕ) (X S : Option ℝ) (cs : List ℚ) (j : ℕ) (v : Option ℝ) : Prop :=
  ∀ n x s, N = some n → X = some x → S = some s → v = some (binomialEval n x s cs j)

/-- The product n·(n-1)⋯ of j factors. -/
def Falling (N : Option ℕ) (j : ℕ) (v : Option ℝ) : Prop := ∀ n, N = some n → v = some (n.descFactorial j : ℝ)

theorem Falling.one (N : Option ℕ) :
    Falling N 1 (Functions.castQR.apply (Functions.castZQ.apply (Functions.castNZ.apply N))) := by
  rintro n rfl; simp [Function1.apply, Functions.castNZ, Functions.castZQ, Functions.castQR, Nat.descFactorial]

theorem Falling.next {N : Option ℕ} {j : ℕ} {v m : Option ℝ} {q : ℚ} (h : Falling N j v) (hm : m = some (q : ℝ))
    (hq : decide (q.num = -(j : ℤ) ∧ q.den = 1) = true) :
    Falling N (j+1) (Value.mul v (Value.add (Functions.castQR.apply (Functions.castZQ.apply (Functions.castNZ.apply N))) m)) := by
  rintro n rfl
  have hq := of_decide_eq_true hq
  have hv : (q : ℝ) = -(j : ℝ) := by rw [Rat.cast_def, hq.1, hq.2]; simp
  subst hm
  rw [h n rfl, hv]
  have e : ((n.descFactorial (j+1) : ℕ) : ℝ) = (n.descFactorial j : ℝ) * ((n : ℝ) + -(j : ℝ)) := by
    rw [Nat.descFactorial_succ]
    by_cases hj : j ≤ n
    · push_cast [Nat.cast_sub hj]; ring
    · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)]; simp
  rw [e]
  simp [Function1.apply, Functions.castNZ, Functions.castZQ, Functions.castQR, Value.mul, Value.add]

private theorem weight_eq {c q : ℚ} {j : ℕ} (h : factorialChecks [c] [q] j = true) (n : ℕ) (x s : ℝ) :
    (c : ℝ) * ((n.choose j : ℝ) * (x^j * s^(n-j))) = q * ((n.descFactorial j : ℝ) * (x^j * s^(n-j))) := by
  simp only [factorialChecks, Bool.and_true, decide_eq_true_eq] at h
  have hj : ((j ! : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  rw [coefficient_eq h, Nat.descFactorial_eq_factorial_mul_choose]; push_cast; field_simp; ring

/-- The place 0: the power of the sum alone. -/
theorem BinomialAt.start {N : Option ℕ} {X S l : Option ℝ} {c : ℚ} (hl : l = some (c : ℝ)) :
    BinomialAt N X S [c] 0 (Value.mul l (Functions.powRN.apply S N)) := by
  rintro n x s rfl rfl rfl
  subst hl; simp [binomialEval, Value.mul, Functions.powRN, Function2.apply]

theorem BinomialAt.place {N j' : Option ℕ} {X S l f p : Option ℝ} {c q : ℚ} {j : ℕ} (hq : factorialChecks [c] [q] j = true) (hl : l = some (q : ℝ))
    (hj : j' = some j) (hf : Falling N j f) (hp : ∀ x, X = some x → p = some (x^j)) :
    BinomialAt N X S [c] j (Value.mask (Functions.leN.apply j' N)
      (Value.mul l (Value.mul f (Value.mul p (Functions.powRN.apply S (Functions.subN.apply N j')))))) := by
  rintro n x s rfl rfl rfl
  subst hl hj
  rw [hf n rfl, hp x rfl]
  simp only [binomialEval, add_zero, weight_eq hq]
  by_cases h : j ≤ n
  · simp [Value.mask, Value.mul, Functions.leN, Functions.subN, Functions.powRN, Function2.apply, h]
  · simp [Value.mask, Functions.leN, Function2.apply, h, Nat.descFactorial_eq_zero_iff_lt.mpr (Nat.lt_of_not_le h)]

theorem power_one (X : Option ℝ) : ∀ x, X = some x → X = some (x^1) := by rintro x rfl; simp
theorem power_map (X : Option ℝ) (j : ℕ) : ∀ x, X = some x → X.map (fun x => x^j) = some (x^j) := by rintro x rfl; rfl

/-- The sum is missing where the number of its terms or the sum of the bases is. -/
theorem start_missing {N : Option ℕ} {S l w : Option ℝ} (h : S = none ∨ N = none) : Value.add (Value.mul l (Functions.powRN.apply S N)) w = none := by
  rcases h with rfl | rfl <;> cases l <;> (try cases S) <;> simp [Value.add, Value.mul, Functions.powRN, Function2.apply]
theorem start_missing_alone {N : Option ℕ} {S l : Option ℝ} (h : S = none ∨ N = none) : Value.mul l (Functions.powRN.apply S N) = none := by
  rcases h with rfl | rfl <;> cases l <;> (try cases S) <;> simp [Value.mul, Functions.powRN, Function2.apply]

theorem BinomialAt.add {N : Option ℕ} {X S v w : Option ℝ} {c : ℚ} {cs : List ℚ} {j : ℕ}
    (h : BinomialAt N X S [c] j v) (ht : BinomialAt N X S cs (j+1) w) : BinomialAt N X S (c :: cs) j (Value.add v w) := by
  intro n x s hn hx hs
  rw [h n x s hn hx hs, ht n x s hn hx hs]
  simp [Value.add, binomialEval]

theorem BinomialAt.skip {N : Option ℕ} {X S w : Option ℝ} {cs : List ℚ} {j : ℕ}
    (ht : BinomialAt N X S cs (j+1) w) : BinomialAt N X S (0 :: cs) j w := by
  intro n x s hn hx hs
  rw [ht n x s hn hx hs]
  simp [binomialEval]

/-- The powers that are written: of the index, of what it leaves of n and of n. -/
theorem written_rest {Y : Option ℝ} {N : Option ℕ} : ∀ n k, N = some n → k ≤ n →
    Functions.powRN.apply Y (Functions.subN.apply N (some k)) = Y.map (fun q => q^(n-k)) := by
  rintro n k rfl h
  rw [show Functions.subN.apply (some n) (some k) = some (n-k) by simp [Function2.apply, Functions.subN, h]]; exact powerR Y (n-k)
theorem written_scale {W : Option ℝ} {N : Option ℕ} : ∀ n, N = some n → Functions.powRN.apply W N = W.map (fun q => q^n) := by
  rintro n rfl; exact powerR W n

/-- Those that are not: 1 as the powers of 1; and products of such powers. -/
theorem unit_rest {u : Option ℝ} {N : Option ℕ} (h : u = some 1) : ∀ n k, N = some n → k ≤ n → u = u.map (fun q => q^(n-k)) := by
  subst h; intros; simp
theorem unit_scale {u : Option ℝ} {N : Option ℕ} (h : u = some 1) : ∀ n, N = some n → u = u.map (fun q => q^n) := by subst h; intros; simp
theorem product_rest {f g : ℕ → Option ℝ} {x y : Option ℝ} {N : Option ℕ} (hf : ∀ n k, N = some n → k ≤ n → f k = x.map (fun q => q^(n-k)))
    (hg : ∀ n k, N = some n → k ≤ n → g k = y.map (fun q => q^(n-k))) :
    ∀ n k, N = some n → k ≤ n → Value.mul (f k) (g k) = (Value.mul x y).map (fun q => q^(n-k)) := by
  intro n k hn hk; rw [hf n k hn hk, hg n k hn hk]; cases x <;> cases y <;> simp [Value.mul, mul_pow]
theorem product_scale {a b x y : Option ℝ} {N : Option ℕ} (ha : ∀ n, N = some n → a = x.map (fun q => q^n))
    (hb : ∀ n, N = some n → b = y.map (fun q => q^n)) : ∀ n, N = some n → Value.mul a b = (Value.mul x y).map (fun q => q^n) := by
  intro n hn; rw [ha n hn, hb n hn]; cases x <;> cases y <;> simp [Value.mul, mul_pow]

/-- What a sum over the k≤n reads; where that is missing, so is n or a term. -/
def ReadsUpTo (N : Option ℕ) (f : ℕ → Option ℝ) (v : Option ℝ) : Prop :=
  rangeValue (some f) (Functions.addN.apply N (some 1)) = v ∧ (v = none → N = none ∨ ∃ n k, N = some n ∧ k ≤ n ∧ f k = none)

private theorem up_to (n : ℕ) (f : ℕ → Option ℝ) :
    rangeValue (some f) (Functions.addN.apply (some n) (some 1)) = finite (Finset.range (n+1)) f := by
  rw [show Functions.addN.apply (some n) (some 1) = some (n+1) by simp [Function2.apply, Functions.addN]]; rfl
private theorem missing {n k : ℕ} {f : ℕ → Option ℝ} (hk : k ≤ n) (hf : f k = none) : finite (Finset.range (n+1)) f = none := by
  unfold finite; exact if_neg fun h => by have := h k (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)); simp [hf] at this
private theorem there {n : ℕ} {f : ℕ → Option ℝ} {s : ℝ} (h : finite (Finset.range (n+1)) f = some s) :
    (∀ k ∈ Finset.range (n+1), f k = some ((f k).getD 0)) ∧ ∑ k ∈ Finset.range (n+1), (f k).getD 0 = s := by
  unfold finite at h
  split at h
  · rename_i k
    exact ⟨fun i hi => by obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp (k i hi); rw [ha]; rfl, Option.some.inj h⟩
  · exact absurd h (by simp)
private theorem finite_present {n : ℕ} {f : ℕ → Option ℝ} (g : ℕ → ℝ) (h : ∀ k ∈ Finset.range (n+1), f k = some (g k)) :
    finite (Finset.range (n+1)) f = some (∑ k ∈ Finset.range (n+1), g k) := by
  rw [finite_same h]; unfold finite; exact if_pos fun _ _ => rfl

theorem ReadsUpTo.add {N : Option ℕ} {f g : ℕ → Option ℝ} {u v : Option ℝ} (hf : ReadsUpTo N f u) (hg : ReadsUpTo N g v) :
    ReadsUpTo N (fun k => Value.add (f k) (g k)) (Value.add u v) := by
  cases N with
  | none => obtain ⟨rfl, _⟩ := hf; exact ⟨by cases v <;> rfl, fun _ => Or.inl rfl⟩
  | some n =>
    unfold ReadsUpTo at hf hg ⊢
    rw [up_to] at hf hg ⊢
    cases u with
    | none =>
      obtain h | ⟨m, k, hm, hk, e⟩ := hf.2 rfl
      · cases h
      · cases hm; have e' : Value.add (f k) (g k) = none := by rw [e]; rfl
        exact ⟨missing hk e', fun _ => Or.inr ⟨n, k, rfl, hk, e'⟩⟩
    | some s => cases v with
      | none =>
        obtain h | ⟨m, k, hm, hk, e⟩ := hg.2 rfl
        · cases h
        · cases hm; have e' : Value.add (f k) (g k) = none := by rw [e]; cases f k <;> rfl
          exact ⟨missing hk e', fun _ => Or.inr ⟨n, k, rfl, hk, e'⟩⟩
      | some t =>
        obtain ⟨af, sf⟩ := there hf.1
        obtain ⟨ag, sg⟩ := there hg.1
        refine ⟨(finite_present (fun k => (f k).getD 0 + (g k).getD 0) fun k hk => ?_).trans ?_, fun h => absurd h (by simp [Value.add])⟩
        · conv_lhs => rw [af k hk, ag k hk]
          rfl
        · rw [Finset.sum_add_distrib, sf, sg]; rfl

theorem ReadsUpTo.scale {N : Option ℕ} {f : ℕ → Option ℝ} {u : Option ℝ} (c : Option ℝ) (hf : ReadsUpTo N f u) :
    ReadsUpTo N (fun k => Value.mul c (f k)) (Value.mul c u) := by
  cases N with
  | none => obtain ⟨rfl, _⟩ := hf; exact ⟨by cases c <;> rfl, fun _ => Or.inl rfl⟩
  | some n =>
    unfold ReadsUpTo at hf ⊢
    rw [up_to] at hf ⊢
    cases c with
    | none => exact ⟨missing (Nat.zero_le n) rfl, fun _ => Or.inr ⟨n, 0, rfl, Nat.zero_le n, rfl⟩⟩
    | some c => cases u with
      | none =>
        obtain h | ⟨m, k, hm, hk, e⟩ := hf.2 rfl
        · cases h
        · cases hm; have e' : Value.mul (some c) (f k) = none := by rw [e]; rfl
          exact ⟨missing hk e', fun _ => Or.inr ⟨n, k, rfl, hk, e'⟩⟩
      | some s =>
        obtain ⟨af, sf⟩ := there hf.1
        refine ⟨(finite_present (fun k => c * (f k).getD 0) fun k hk => ?_).trans ?_, fun h => absurd h (by simp [Value.mul])⟩
        · conv_lhs => rw [af k hk]
          rfl
        · rw [← Finset.mul_sum, sf]; rfl

private theorem scaled (n : ℕ) (x s w : ℝ) (cs : List ℚ) (j : ℕ) :
    w^n * binomialEval n x s cs j = binomialEval n (x*w) (s*w) cs j := by
  induction cs generalizing j with
  | nil => simp [binomialEval]
  | cons c cs ih =>
    simp only [binomialEval, mul_add, ih]
    congr 1
    by_cases h : j ≤ n
    · rw [show w^n = w^j * w^(n-j) by rw [← pow_add]; congr 1; omega, mul_pow, mul_pow]; ring
    · rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_le h)]; simp

/-- The terms w^n·(P(k)·(C(n,k)·(x^k·y^(n-k)))) below n+1. -/
theorem binomial_reads {p : SampledPolynomial} {cs : List ℚ} (h : checks p cs = true) {test power rest : ℕ → Option ℝ} (ht : NatTest test p)
    {N : Option ℕ} {X Y W scale v : Option ℝ} (hp : ∀ k, power k = X.map (fun q => q^k))
    (hr : ∀ n k, N = some n → k ≤ n → rest k = Y.map (fun q => q^(n-k))) (hw : ∀ n, N = some n → scale = W.map (fun q => q^n))
    (hv : BinomialAt N (Value.mul X W) (Value.mul (Value.add X Y) W) cs 0 v) (hn : Value.mul (Value.add X Y) W = none ∨ N = none → v = none) :
    ReadsUpTo N (fun k => Value.mul scale (Value.mul (test k) (Value.mul
      (Functions.castQR.apply (Functions.castZQ.apply (Functions.castNZ.apply (Binding.chooseValue N (some k)))))
      (Value.mul (power k) (rest k))))) v := by
  cases N with
  | none => rw [hn (Or.inr rfl)]; exact ⟨rfl, fun _ => Or.inl rfl⟩
  | some n =>
    unfold ReadsUpTo
    rw [up_to, hw n rfl]
    have first := hr n 0 rfl (Nat.zero_le n)
    have none_at (e : v = none) (h0 : Value.mul (W.map (fun q => q^n)) (Value.mul (test 0) (Value.mul
        (Functions.castQR.apply (Functions.castZQ.apply (Functions.castNZ.apply (Binding.chooseValue (some n) (some 0)))))
        (Value.mul (power 0) (rest 0)))) = none) :
        finite (Finset.range (n+1)) (fun k => Value.mul (W.map (fun q => q^n)) (Value.mul (test k) (Value.mul
          (Functions.castQR.apply (Functions.castZQ.apply (Functions.castNZ.apply (Binding.chooseValue (some n) (some k)))))
          (Value.mul (power k) (rest k))))) = v ∧ (v = none → some n = none ∨ ∃ m k, some n = some m ∧ k ≤ m ∧
          Value.mul (W.map (fun q => q^n)) (Value.mul (test k) (Value.mul
            (Functions.castQR.apply (Functions.castZQ.apply (Functions.castNZ.apply (Binding.chooseValue (some n) (some k)))))
            (Value.mul (power k) (rest k)))) = none) := by
      rw [e]; exact ⟨missing (Nat.zero_le n) h0, fun _ => Or.inr ⟨n, 0, rfl, Nat.zero_le n, h0⟩⟩
    cases X with
    | none => exact none_at (hn (Or.inl rfl)) (by rw [hp 0]; cases W <;> cases test 0 <;> simp [Value.mul])
    | some x => cases Y with
      | none => exact none_at (hn (Or.inl rfl)) (by rw [first]; cases W <;> cases test 0 <;> simp [Value.mul])
      | some y => cases W with
        | none => exact none_at (hn (Or.inl rfl)) rfl
        | some w =>
          rw [hv n (x*w) ((x+y)*w) rfl rfl rfl, ← scaled, ← newton_weights]
          refine ⟨(finite_present (fun k => w^n * (newton cs 0 k * ((n.choose k : ℝ) * (x^k * y^(n-k))))) fun k hk => ?_).trans ?_, fun h => absurd h (by simp)⟩
          · have hk : k ≤ n := by have := Finset.mem_range.mp hk; omega
            rw [hp k, hr n k rfl hk, ht k, checks_newton h k]
            simp [Value.mul, Binding.chooseValue, Function1.apply, Functions.castNZ, Functions.castZQ, Functions.castQR]
          · rw [Finset.mul_sum]

/-- The powers of what the index leaves of n and of n, embedded from the rationals. -/
theorem written_restQ {Y : Option ℚ} {N : Option ℕ} : ∀ n k, N = some n → k ≤ n →
    Functions.castQR.apply (Functions.powQN.apply Y (Functions.subN.apply N (some k))) = (Functions.castQR.apply Y).map (fun q => q^(n-k)) := by
  rintro n k rfl h
  rw [show Functions.subN.apply (some n) (some k) = some (n-k) by simp [Function2.apply, Functions.subN, h]]; exact powerQR Y (n-k)
theorem written_scaleQ {W : Option ℚ} {N : Option ℕ} : ∀ n, N = some n →
    Functions.castQR.apply (Functions.powQN.apply W N) = (Functions.castQR.apply W).map (fun q => q^n) := by
  rintro n rfl; exact powerQR W n

/-- And from the integers and the naturals. -/
theorem powerZR (r : Option ℤ) (n : ℕ) : Functions.castQR.apply (Functions.castZQ.apply (Functions.powZN.apply r (some n))) =
    (Functions.castQR.apply (Functions.castZQ.apply r)).map (fun q => q^n) := by
  cases r <;> simp [Functions.castQR, Functions.castZQ, Functions.powZN, Function1.apply, Function2.apply]
theorem powerNR (r : Option ℕ) (n : ℕ) : Functions.castQR.apply (Functions.castZQ.apply (Functions.castNZ.apply (Functions.powNN.apply r (some n)))) =
    (Functions.castQR.apply (Functions.castZQ.apply (Functions.castNZ.apply r))).map (fun q => q^n) := by
  cases r <;> simp [Functions.castQR, Functions.castZQ, Functions.castNZ, Functions.powNN, Function1.apply, Function2.apply]
theorem written_restZ {Y : Option ℤ} {N : Option ℕ} : ∀ n k, N = some n → k ≤ n →
    Functions.castQR.apply (Functions.castZQ.apply (Functions.powZN.apply Y (Functions.subN.apply N (some k)))) = (Functions.castQR.apply (Functions.castZQ.apply Y)).map (fun q => q^(n-k)) := by
  rintro n k rfl h
  rw [show Functions.subN.apply (some n) (some k) = some (n-k) by simp [Function2.apply, Functions.subN, h]]; exact powerZR Y (n-k)
theorem written_scaleZ {W : Option ℤ} {N : Option ℕ} : ∀ n, N = some n →
    Functions.castQR.apply (Functions.castZQ.apply (Functions.powZN.apply W N)) = (Functions.castQR.apply (Functions.castZQ.apply W)).map (fun q => q^n) := by
  rintro n rfl; exact powerZR W n
theorem written_restN {Y : Option ℕ} {N : Option ℕ} : ∀ n k, N = some n → k ≤ n →
    Functions.castQR.apply (Functions.castZQ.apply (Functions.castNZ.apply (Functions.powNN.apply Y (Functions.subN.apply N (some k))))) =
      (Functions.castQR.apply (Functions.castZQ.apply (Functions.castNZ.apply Y))).map (fun q => q^(n-k)) := by
  rintro n k rfl h
  rw [show Functions.subN.apply (some n) (some k) = some (n-k) by simp [Function2.apply, Functions.subN, h]]; exact powerNR Y (n-k)
theorem written_scaleN {W : Option ℕ} {N : Option ℕ} : ∀ n, N = some n →
    Functions.castQR.apply (Functions.castZQ.apply (Functions.castNZ.apply (Functions.powNN.apply W N))) =
      (Functions.castQR.apply (Functions.castZQ.apply (Functions.castNZ.apply W))).map (fun q => q^n) := by
  rintro n rfl; exact powerNR W n

/-- The sum over all k is that over the k≤n: the binomials vanish above n. -/
theorem binomial_series {p : SampledPolynomial} {cs : List ℚ} (h : checks p cs = true) {test power : ℕ → Option ℝ} (ht : NatTest test p)
    {N : Option ℕ} {X u W scale v : Option ℝ} (hp : ∀ k, power k = X.map (fun q => q^k)) (hu : u = some 1)
    (hw : ∀ n, N = some n → scale = W.map (fun q => q^n))
    (hv : BinomialAt N (Value.mul X W) (Value.mul (Value.add X u) W) cs 0 v) (hn : Value.mul (Value.add X u) W = none ∨ N = none → v = none) :
    Reads (fun k => Value.mul scale (Value.mul (test k) (Value.mul
      (Functions.castQR.apply (Functions.castZQ.apply (Functions.castNZ.apply (Binding.chooseValue N (some k)))))
      (Value.mul (power k) u)))) v := by
  have r := binomial_reads h ht hp (unit_rest hu) hw hv hn
  cases N with
  | none =>
    have e : Value.mul scale (Value.mul (test 0) (Value.mul
      (Functions.castQR.apply (Functions.castZQ.apply (Functions.castNZ.apply (Binding.chooseValue none (some 0)))))
      (Value.mul (power 0) u))) = none := by cases scale <;> cases test 0 <;> rfl
    rw [hn (Or.inr rfl)]; exact ⟨undefined_term norm _ 0 e, fun _ => ⟨0, e⟩⟩
  | some n =>
    unfold ReadsUpTo at r
    rw [up_to] at r
    refine ⟨?_, fun k => ?_⟩
    · rw [← r.1]
      cases X with
      | none =>
        have e : Value.mul scale (Value.mul (test 0) (Value.mul
          (Functions.castQR.apply (Functions.castZQ.apply (Functions.castNZ.apply (Binding.chooseValue (some n) (some 0)))))
          (Value.mul (power 0) u))) = none := by rw [hp 0]; cases scale <;> cases test 0 <;> simp [Value.mul]
        rw [undefined_term norm _ 0 e, missing (Nat.zero_le n) e]
      | some x => cases W with
        | none =>
          have e : Value.mul scale (Value.mul (test 0) (Value.mul
            (Functions.castQR.apply (Functions.castZQ.apply (Functions.castNZ.apply (Binding.chooseValue (some n) (some 0)))))
            (Value.mul (power 0) u))) = none := by rw [hw n rfl]; rfl
          rw [undefined_term norm _ 0 e, missing (Nat.zero_le n) e]
        | some w =>
          refine finite_support norm norm_zero _ _ fun k hk => ?_
          have hk : n < k := Nat.lt_of_not_le fun h => hk (Finset.mem_range.mpr (Nat.lt_succ_of_le h))
          rw [hw n rfl, hp k, ht k, hu]
          simp [Value.mul, Binding.chooseValue, Function1.apply, Functions.castNZ, Functions.castZQ, Functions.castQR, Nat.choose_eq_zero_of_lt hk]
    · obtain h | ⟨m, i, _, _, e⟩ := r.2 k
      · cases h
      · exact ⟨i, e⟩

end QSym.GeometricMoments.Newton
