import QSym.TrialRead
import Mathlib.Data.Nat.Choose.Cast

/-! Joint moments for a fixed number of Bernoulli trials. Distinguish
successes and failures but choose the visits that supply them together.
The length can itself be a symbolic expression or a previous sample. -/
noncomputable section
namespace QSym.WalkBinomialMean
open GeometricScope Distribution Distribution.Atomic GeometricBind TrialMoments WalkTrials

/-- Mixed factorial moments of a binomial count and its complement. -/
theorem joint (p : ℝ) (n r t : ℕ) :
    bin p n (fun i => (i.choose r:ℝ) * (n-i).choose t) =
      (n.choose (r+t):ℝ) * (r+t).choose r * p^r * (1-p)^t := by
  by_cases h : r ≤ n
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
    unfold bin
    rw [show r+m+1 = r+(m+1) by omega, Finset.sum_range_add]
    have low : ∑ i ∈ Finset.range r, ((r+m).choose i:ℝ) * p^i * (1-p)^(r+m-i) *
        ((i.choose r:ℝ) * (r+m-i).choose t) = 0 :=
      Finset.sum_eq_zero fun i hi => by simp [Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hi)]
    rw [low, zero_add]
    have dual : ∑ i ∈ Finset.range (m+1), (m.choose i:ℝ) * p^i * (1-p)^(m-i) *
        (m-i).choose t = m.choose t * (1-p)^t := by
      rw [← Finset.sum_range_reflect]
      simp only [Nat.add_sub_cancel]
      rw [← bin_choose (1-p) m t]
      unfold bin
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' : i ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      rw [Nat.sub_sub_self hi', Nat.choose_symm hi', sub_sub_cancel]
      ring
    have join : ((r+m).choose (r+t):ℝ) * (r+t).choose r =
        ((r+m).choose r:ℝ) * m.choose t := by
      by_cases e : t ≤ m
      · have := Nat.choose_mul (n := r+m) (k := r+t) (s := r) (by omega) (by omega)
        rw [Nat.add_sub_cancel_left, Nat.add_sub_cancel_left] at this
        exact_mod_cast this
      · simp [Nat.choose_eq_zero_of_lt (show r+m < r+t by omega), Nat.choose_eq_zero_of_lt (show m < t by omega)]
    rw [join, show ((r+m).choose r:ℝ)*m.choose t*p^r*(1-p)^t =
      (r+m).choose r * p^r * (m.choose t * (1-p)^t) by ring, ← dual, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have ii := Finset.mem_range.mp hi
    have e : ((r+m).choose (r+i):ℝ) * (r+i).choose r =
        ((r+m).choose r:ℝ) * m.choose i := by
      have := Nat.choose_mul (n := r+m) (k := r+i) (s := r) (by omega) (by omega)
      rw [Nat.add_sub_cancel_left, Nat.add_sub_cancel_left] at this
      exact_mod_cast this
    dsimp only
    rw [show r+m-(r+i) = m-i by omega, pow_add]
    linear_combination (p^r*p^i*(1-p)^(m-i)*(m-i).choose t) * e
  · unfold bin
    rw [Nat.choose_eq_zero_of_lt (show n < r+t by omega), Nat.cast_zero]
    simp only [zero_mul]
    exact Finset.sum_eq_zero fun i hi => by
      have := Finset.mem_range.mp hi
      simp [Nat.choose_eq_zero_of_lt (show i < r by omega)]

/-- Evaluate products in the binomial basis. In particular an ordinary
power of degree s is represented by s copies of order one. -/
def productAt (n : ℕ) : List ℕ → ℝ
  | [] => 1
  | r :: rs => (n.choose r:ℝ) * productAt n rs

private def total (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => total f k + f k

private theorem total_eq (f : ℕ → ℕ) (d : ℕ) :
    total f d = ∑ i ∈ Finset.range d, f i := by
  induction d with
  | zero => simp [total]
  | succ d ih => rw [total, ih, Finset.sum_range_succ]

private def choose (n r : ℕ) := n.descFactorial r / r.factorial

private theorem choose_eq (n r : ℕ) : choose n r = n.choose r :=
  (Nat.choose_eq_descFactorial_div_factorial n r).symm

private def sample (n : ℕ) : List ℕ → ℕ
  | [] => 1
  | r :: rs => choose n r * sample n rs

private def result (n : ℕ) (xs : List ℕ) : ℕ :=
  total (fun j => choose n j * xs.getD j 0) xs.length

private def matched (rs xs : List ℕ) : Bool :=
  decide (xs.length = rs.sum + 1) && (List.range xs.length).all fun n =>
    decide (sample n rs = result n xs)

section
open Polynomial

private def basis (k : ℕ) : Polynomial ℝ :=
  C (k.factorial : ℝ)⁻¹ * descPochhammer ℝ k

private theorem degree (k : ℕ) : (basis k).natDegree ≤ k :=
  (natDegree_C_mul_le _ _).trans (descPochhammer_natDegree ℝ k).le

private theorem basisEval (k n : ℕ) :
    (basis k).eval (n : ℝ) = (choose n k : ℝ) := by
  simp [basis, choose_eq, Nat.cast_choose_eq_descPochhammer_div ℝ,
    div_eq_mul_inv, mul_comm]

private def poly : List ℕ → Polynomial ℝ
  | [] => 1
  | r :: rs => basis r * poly rs

private theorem polyDegree (rs : List ℕ) : (poly rs).natDegree ≤ rs.sum := by
  induction rs with
  | nil => simp [poly]
  | cons r rs ih =>
    rw [poly, List.sum_cons]
    exact natDegree_mul_le.trans (Nat.add_le_add (degree _) ih)

private theorem polyEval (rs : List ℕ) (n : ℕ) :
    (poly rs).eval (n:ℝ) = (sample n rs:ℝ) := by
  induction rs with
  | nil => simp [poly, sample]
  | cons r rs ih => simp [poly, basisEval, sample, ih]

private def series (xs : List ℕ) : Polynomial ℝ :=
  ∑ j ∈ Finset.range xs.length, basis j * C (xs.getD j 0 : ℝ)

private theorem seriesEval (xs : List ℕ) (n : ℕ) :
    (series xs).eval (n:ℝ) = (result n xs:ℝ) := by
  simp [series, eval_finset_sum, basisEval, result, total_eq]

private theorem interpolation {rs xs : List ℕ} (h : matched rs xs = true) :
    poly rs = series xs := by
  simp only [matched, Bool.and_eq_true, decide_eq_true_eq] at h
  apply sub_eq_zero.mp
  apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _
    (f := fun i : Fin xs.length => (i.val : ℝ))
  · intro i j he
    exact Fin.ext (Nat.cast_injective he)
  · intro i
    have e := of_decide_eq_true ((List.all_eq_true.mp h.2) i.val (List.mem_range.mpr i.isLt))
    rw [eval_sub, polyEval, seriesEval, e, sub_self]
  · simp only [Fintype.card_fin]
    apply lt_of_le_of_lt (natDegree_sub_le _ _)
    apply max_lt
    · rw [h.1]
      exact Nat.lt_succ_of_le (polyDegree rs)
    · rw [h.1]
      apply Nat.lt_succ_of_le
      apply natDegree_sum_le_of_forall_le
      intro j hj
      exact (natDegree_mul_C_le _ _).trans ((degree j).trans
        (Nat.le_of_lt_succ (by simpa [h.1] using Finset.mem_range.mp hj)))

end

private theorem factors {rs xs : List ℕ} (h : matched rs xs = true) (n : ℕ) :
    productAt n rs = ∑ j ∈ Finset.range (rs.sum+1), (n.choose j:ℝ) * xs.getD j 0 := by
  have a : productAt n rs = (sample n rs:ℝ) := by
    clear h
    induction rs with
    | nil => simp [productAt, sample]
    | cons r rs ih => simp [productAt, sample, choose_eq, ih]
  rw [a, ← polyEval, interpolation h, seriesEval]
  simp only [matched, Bool.and_eq_true, decide_eq_true_eq] at h
  have b := h.1
  simp [result, total_eq, choose_eq, b]

private theorem collect (d : ℕ) (F : ℕ → ℕ → ℝ) :
    ∑ r ∈ Finset.range (d+1), ∑ t ∈ Finset.range (d-r+1), F r t =
    ∑ k ∈ Finset.range (d+1), ∑ r ∈ Finset.range (k+1), F r (k-r) := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij' (fun i _ => ⟨i.1+i.2, i.1⟩) (fun i _ => ⟨i.2, i.1-i.2⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨r,t⟩ h
    have := Finset.mem_sigma.mp h
    simp only [Finset.mem_sigma, Finset.mem_range] at this ⊢
    omega
  · rintro ⟨k,r⟩ h
    have := Finset.mem_sigma.mp h
    simp only [Finset.mem_sigma, Finset.mem_range] at this ⊢
    omega
  · rintro ⟨r,t⟩ _
    simp
  · rintro ⟨k,r⟩ h
    simp only [Finset.mem_sigma, Finset.mem_range] at h
    simp [Nat.add_sub_of_le (show r ≤ k by omega)]
  · rintro ⟨r,t⟩ _
    simp

private theorem diagonal (s u : ℕ) (F : ℕ → ℕ → ℝ)
    (h : ∀ r t, s < r ∨ u < t → F r t = 0) :
    ∑ r ∈ Finset.range (s+1), ∑ t ∈ Finset.range (u+1), F r t =
    ∑ k ∈ Finset.range (s+u+1), ∑ r ∈ Finset.range (k+1), F r (k-r) := by
  rw [← collect]
  trans ∑ r ∈ Finset.range (s+1), ∑ t ∈ Finset.range (s+u-r+1), F r t
  · refine Finset.sum_congr rfl fun r hr => ?_
    have := Finset.mem_range.mp hr
    apply Finset.sum_subset (Finset.range_mono (by omega))
    intro t _ ht
    apply h
    simp only [Finset.mem_range] at ht
    omega
  · apply Finset.sum_subset (Finset.range_mono (by omega))
    intro r _ hr
    simp only [Finset.mem_range] at hr
    exact Finset.sum_eq_zero fun t _ => h r t (by omega)

def moment (n a b : ℕ) (rs ts : List ℕ) :=
  bin (rate a b) n (fun i => productAt i rs * productAt (n-i) ts)

private def cell (a b : ℕ) (xs ys : List ℕ) (r t : ℕ) :=
  choose (r+t) r * a^r * b^t * xs.getD r 0 * ys.getD t 0

private def num (a b : ℕ) (xs ys : List ℕ) (k : ℕ) : ℕ :=
  total (fun r => cell a b xs ys r (k-r)) (k+1)

private def term (n a b : ℕ) (xs ys : List ℕ) (k : ℕ) :=
  (n.choose k:ℝ) * ratio (num a b xs ys k) ((a+b)^k)

private theorem cell_eq (n a b : ℕ) (hb : 0 < b) (xs ys : List ℕ) (r t : ℕ) :
    bin (rate a b) n (fun i => (i.choose r:ℝ) * xs.getD r 0 * ((n-i).choose t * (ys.getD t 0:ℝ))) =
    (n.choose (r+t):ℝ) * ratio (cell a b xs ys r t) ((a+b)^(r+t)) := by
  have p : (rate a b:ℝ) = (a:ℝ) / (a+b:ℕ) := by simp [rate]
  have q : 1-(rate a b:ℝ) = (b:ℝ) / (a+b:ℕ) := by
    have ne := Nat.cast_ne_zero (R := ℝ) |>.mpr (Nat.add_pos_right a hb).ne'
    rw [p, ← div_self ne, ← sub_div, Nat.cast_add, add_sub_cancel_left]
  trans bin (rate a b) n (fun i => (i.choose r:ℝ) * (n-i).choose t) * xs.getD r 0 * ys.getD t 0
  · simp only [bin, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [joint, q, p]
  simp only [ratio, cell, choose_eq, Nat.cast_pow, Nat.cast_mul, pow_add, div_pow, div_eq_mul_inv, mul_inv]
  ring

private theorem polynomial (n a b : ℕ) (hb : 0 < b) {rs ts xs ys : List ℕ}
    (hx : matched rs xs = true) (hy : matched ts ys = true) :
    moment n a b rs ts = ∑ k ∈ Finset.range (rs.sum+ts.sum+1), term n a b xs ys k := by
  let F (r t : ℕ) := (n.choose (r+t):ℝ) * ratio (cell a b xs ys r t) ((a+b)^(r+t))
  have h : ∀ r t, rs.sum < r ∨ ts.sum < t → F r t = 0 := by
    simp only [matched, Bool.and_eq_true, decide_eq_true_eq] at hx hy
    intro r t h
    rcases h with h|h
    · have e : xs.length ≤ r := by omega
      simp [F, cell, ratio, List.getElem?_eq_none e]
    · have e : ys.length ≤ t := by omega
      simp [F, cell, ratio, List.getElem?_eq_none e]
  trans ∑ r ∈ Finset.range (rs.sum+1), ∑ t ∈ Finset.range (ts.sum+1), F r t
  · simp only [moment, factors hx, factors hy]
    unfold bin
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun r _ => cell_eq n a b hb xs ys r t
  rw [diagonal _ _ _ h]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [term, ratio, num, total_eq, Nat.cast_sum, Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r hr => ?_
  have := Finset.mem_range.mp hr
  simp [F, ratio, Nat.add_sub_of_le (show r ≤ k by omega)]

private def validRow (a b : ℕ) (xs ys : List ℕ) : ℕ → List (ℕ × ℕ) → Bool
  | _, [] => true
  | k, c :: cs => decide (0 < c.2) && decide (num a b xs ys k * c.2 = c.1 * (a+b)^k)
      && validRow a b xs ys (k+1) cs

private def accumulate (n : ℕ) : ℕ → ℝ → List (ℕ × ℕ) → ℝ
  | _, z, [] => z
  | k, z, c :: cs => accumulate n (k+1) (z + n.choose k * ratio c.1 c.2) cs

def evaluate (n : ℕ) : List (ℕ × ℕ) → ℝ
  | [] => ratio 1 1
  | c :: cs => accumulate n 2 (n * ratio c.1 c.2) cs

def checks (a b : ℕ) (rs ts xs ys : List ℕ) (cs : List (ℕ × ℕ)) : Bool :=
  matched rs xs && matched ts ys && decide (cs.length = rs.sum+ts.sum) &&
    decide (num a b xs ys 0 = if cs.isEmpty then 1 else 0) && validRow a b xs ys 1 cs

private theorem accumulated (n a b : ℕ) (hb : 0 < b) (xs ys : List ℕ)
    (k : ℕ) (z : ℝ) (cs : List (ℕ × ℕ)) (h : validRow a b xs ys k cs = true) :
    accumulate n k z cs = z + ∑ i ∈ Finset.range cs.length, term n a b xs ys (i+k) := by
  induction cs generalizing k z with
  | nil => simp [accumulate]
  | cons c cs ih =>
    simp only [validRow, Bool.and_eq_true, decide_eq_true_eq] at h
    have e := (Fraction.rat _ _ (pow_pos (Nat.add_pos_right a hb) k)).showAs _ _ h.1.1 h.1.2
    rw [accumulate, ih _ _ h.2, List.length_cons, Finset.sum_range_succ']
    simp only [Nat.zero_add, Nat.succ_add, Nat.add_succ, term, e]
    ring

/-- Check each Newton coefficient on integers only. All trial lengths
then share the same proof of the displayed polynomial. -/
theorem expand (n a b : ℕ) (rs ts : List ℕ) (hb : 0 < b) (xs ys : List ℕ)
    (cs : List (ℕ × ℕ)) (h : checks a b rs ts xs ys cs = true) :
    moment n a b rs ts = evaluate n cs := by
  simp only [checks, Bool.and_eq_true, decide_eq_true_eq] at h
  rw [polynomial n a b hb h.1.1.1.1 h.1.1.1.2, ← h.1.1.2, Finset.sum_range_succ']
  have e := accumulated n a b hb xs ys 1 0 cs h.2
  rw [zero_add] at e
  rw [← e]
  have t0 := h.1.2
  cases cs with
  | nil => simp [evaluate, accumulate, term, t0, ratio]
  | cons c cs =>
    simp only [term, t0, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, Nat.choose_zero_right,
      Nat.cast_one, pow_zero, accumulate, Nat.choose_one_right, evaluate, zero_add]
    simp [ratio]

abbrev Table := List ℕ → List ℕ → ℝ

def Valid (n a b : ℕ) (f : ℕ → ℝ) (G : Table) : Prop :=
  ∀ rs ts, bin (rate a b) n (fun j => productAt j rs * productAt (n-j) ts * f j) = G rs ts

def Factor (n : ℕ) (f : ℕ → ℝ) (T : Table → Table) : Prop :=
  ∀ (a b : ℕ) (g : ℕ → ℝ) (G : Table), Valid n a b g G →
    Valid n a b (fun j => f j * g j) (T G)

variable {n : ℕ} {f g : ℕ → ℝ} {T U : Table → Table}

theorem Factor.fixed (n : ℕ) (c : ℝ) :
    Factor n (fun _ => c) (fun G rs ts => c * G rs ts) := by
  intro a b v G h rs ts
  dsimp only
  rw [← h]
  simp only [bin, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem Factor.chooseHits (n k : ℕ) :
    Factor n (fun j => (j.choose k:ℝ)) (fun G rs ts => G (k :: rs) ts) := by
  intro a b v G h rs ts
  dsimp only
  rw [← h]
  simp only [bin, productAt]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem Factor.chooseMisses (n k : ℕ) :
    Factor n (fun j => ((n-j).choose k:ℝ)) (fun G rs ts => G rs (k :: ts)) := by
  intro a b v G h rs ts
  dsimp only
  rw [← h]
  simp only [bin, productAt]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem Factor.hits (n : ℕ) :
    Factor n (fun j => (j:ℝ)) (fun G rs ts => G (1 :: rs) ts) := by
  simpa using chooseHits n 1

theorem Factor.misses (n : ℕ) :
    Factor n (fun j => ((n-j:ℕ):ℝ)) (fun G rs ts => G rs (1 :: ts)) := by
  simpa using chooseMisses n 1

theorem Factor.add (x : Factor n f T) (y : Factor n g U) :
    Factor n (fun j => f j + g j) (fun G rs ts => T G rs ts + U G rs ts) := by
  intro a b v G h rs ts
  dsimp only
  rw [← x a b v G h rs ts, ← y a b v G h rs ts]
  simp only [bin, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem Factor.right (x : Factor n f T) (c : ℝ) :
    Factor n (fun j => f j * c) (fun G rs ts => T G rs ts * c) := by
  intro a b v G h rs ts
  dsimp only
  rw [← x a b v G h rs ts]
  simp only [bin, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem Factor.mul (x : Factor n f T) (y : Factor n g U) :
    Factor n (fun j => f j * g j) (fun G => T (U G)) := by
  intro a b v G h
  simpa only [mul_assoc] using x a b _ _ (y a b _ _ h)

theorem reads {α : Type} (n a b : ℕ) (_hb : 0 < b) (g : ℕ → C α) (t : α → Option ℝ)
    (h : Factor n f T) (hg : ∀ j, Reads (g j) t (f j)) :
    Reads (trials n (rate a b) g) t (T (moment n a b) [] []) := by
  have init : Valid n a b (fun _ => 1) (moment n a b) := by
    intro rs ts
    simp only [moment, mul_one]
  have h0 := h _ _ _ _ init [] []
  simp only [productAt, mul_one, one_mul] at h0
  unfold Reads at *
  rw [probe_trials, ← h0]
  unfold Recursion.Walk.total bin
  apply Recursion.Walk.finite_values
  intro j _
  dsimp only
  rw [hg]
  rfl

#qsym_check_axioms joint
#qsym_check_axioms reads
#qsym_check_axioms expand
#qsym_check_axioms Factor.hits
#qsym_check_axioms Factor.misses
#qsym_check_axioms Factor.chooseHits
#qsym_check_axioms Factor.chooseMisses
#qsym_check_axioms Factor.fixed
#qsym_check_axioms Factor.add
#qsym_check_axioms Factor.right
#qsym_check_axioms Factor.mul
end QSym.WalkBinomialMean
