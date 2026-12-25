import QSym.EvidentTerm
import Mathlib.Data.ZMod.Basic

/-!
Expressions that are built from variables by the four operations are compared
by one computation with large natural numbers.

Such an expression is a quotient of two sums of products of variables and
their reciprocals, with integer coefficients. Its numerator is zero if it is
zero at one point, when the coordinates of this point are powers of a number
that is larger than the sum of the absolute values of all coefficients, and
the exponents tell the products apart: the coefficients are the digits of the
value then. The numbers are taken modulo the first power that is too large for
all exponents, less one. A reciprocal is a power there, too. The first pass over
an expression bounds the coefficients and the degree in each variable, and the
second one computes the numerator and the denominator at the point.

Some of the variables can be a group of which every product has one at most, as
the functions in a linear combination. All of them together need only as many
digits as there are variables in the group.
-/
noncomputable section
namespace QSym.RealTerm
namespace Point
variable {n : ℕ}

/-! Polynomials, for the proofs. -/

/-- Products of variables, given by the exponents, with their coefficients. -/
abbrev Sums := List ((ℕ → ℕ) × ℤ)

section
variable {R : Type*} [CommRing R] (n) (v : ℕ → R)

/-- The value of a product of the first `n` variables. -/
def product (m : ℕ → ℕ) : R := ∏ i ∈ Finset.range n, v i ^ m i
def worth : Sums → R
  | [] => 0
  | x :: P => x.2 * product n v x.1 + worth P

def shifted (x : (ℕ → ℕ) × ℤ) : Sums → Sums
  | [] => []
  | y :: P => (x.1 + y.1, x.2 * y.2) :: shifted x P
def joined : Sums → Sums → Sums
  | [], _ => []
  | x :: P, Q => shifted x Q ++ joined P Q
def whole (z : ℤ) : Sums := [(0, z)]
def raised (P : Sums) : ℕ → Sums
  | 0 => whole 1
  | n + 1 => joined (raised P n) P

theorem product_zero : product n v 0 = 1 := by simp [product]
theorem product_add (m k : ℕ → ℕ) : product n v (m + k) = product n v m * product n v k := by
  simp only [product, Pi.add_apply, pow_add, Finset.prod_mul_distrib]

theorem worth_whole (z : ℤ) : worth n v (whole z) = z := by simp [whole, worth, product_zero]
theorem worth_append : ∀ P Q : Sums, worth n v (P ++ Q) = worth n v P + worth n v Q
  | [], Q => (zero_add _).symm
  | x :: P, Q => by rw [List.cons_append, worth, worth_append P Q, worth, add_assoc]
theorem worth_shifted (x : (ℕ → ℕ) × ℤ) : ∀ P : Sums, worth n v (shifted x P) = x.2 * product n v x.1 * worth n v P
  | [] => (mul_zero _).symm
  | y :: P => by rw [shifted, worth, worth_shifted x P, worth, product_add, Int.cast_mul]; ring
theorem worth_joined : ∀ P Q : Sums, worth n v (joined P Q) = worth n v P * worth n v Q
  | [], Q => (zero_mul _).symm
  | x :: P, Q => by rw [joined, worth_append, worth_shifted, worth_joined P Q, worth, add_mul]
theorem worth_raised (P : Sums) : ∀ k, worth n v (raised P k) = worth n v P ^ k
  | 0 => by rw [raised, worth_whole, Int.cast_one, pow_zero]
  | k + 1 => by rw [raised, worth_joined, worth_raised P k, pow_succ]
end

/-- The sum of the absolute values of the coefficients. -/
def norm : Sums → ℕ
  | [] => 0
  | x :: P => x.2.natAbs + norm P

theorem norm_append : ∀ P Q : Sums, norm (P ++ Q) = norm P + norm Q
  | [], Q => (Nat.zero_add _).symm
  | x :: P, Q => by rw [List.cons_append, norm, norm_append P Q, norm, Nat.add_assoc]
theorem norm_shifted (x : (ℕ → ℕ) × ℤ) : ∀ P : Sums, norm (shifted x P) = x.2.natAbs * norm P
  | [] => rfl
  | y :: P => by rw [shifted, norm, norm_shifted x P, norm, Int.natAbs_mul, Nat.mul_add]
theorem norm_joined : ∀ P Q : Sums, norm (joined P Q) = norm P * norm Q
  | [], Q => (Nat.zero_mul _).symm
  | x :: P, Q => by rw [joined, norm_append, norm_shifted, norm_joined P Q, norm, Nat.add_mul]
theorem norm_raised (P : Sums) : ∀ n, norm (raised P n) = norm P ^ n
  | 0 => rfl
  | n + 1 => by rw [raised, norm_joined, norm_raised P n, pow_succ]

/-- The degrees in a product. The first `l` variables are a group and have one degree. -/
def gather (l : ℕ) (m : ℕ → ℕ) : ℕ → ℕ
  | 0 => ∑ i ∈ Finset.range l, m i
  | k + 1 => m (l + k)

theorem gather_zero (l : ℕ) : gather l 0 = 0 := funext fun i => by cases i <;> simp [gather]
theorem gather_add (l : ℕ) (m k : ℕ → ℕ) : gather l (m + k) = gather l m + gather l k := funext fun i => by cases i <;> simp [gather, Finset.sum_add_distrib]
theorem gather_unit (l i j : ℕ) : gather l (fun j => if i = j then 1 else 0) j = if i + 1 - l = j then 1 else 0 := by
  cases j with
  | zero =>
    show ∑ j ∈ Finset.range l, (if i = j then 1 else 0) = _
    rw [Finset.sum_ite_eq]
    simp only [Finset.mem_range]
    exact if_congr (by omega) rfl rfl
  | succ k => exact if_congr (by omega) rfl rfl

/-- The degrees are bounded. -/
def Within (l : ℕ) (P : Sums) (d : ℕ → ℕ) : Prop := ∀ x ∈ P, ∀ i, gather l x.1 i ≤ d i

section
variable {l : ℕ}
theorem Within.mono {P : Sums} {d e : ℕ → ℕ} (h : Within l P d) (k : ∀ i, d i ≤ e i) : Within l P e := fun x hx i => (h x hx i).trans (k i)
theorem Within.append {P Q : Sums} {d : ℕ → ℕ} (h : Within l P d) (k : Within l Q d) : Within l (P ++ Q) d := fun x hx => (List.mem_append.1 hx).elim (h x) (k x)
theorem Within.shifted {y : (ℕ → ℕ) × ℤ} {d e : ℕ → ℕ} (h : ∀ i, gather l y.1 i ≤ d i) : ∀ {Q : Sums}, Within l Q e → Within l (shifted y Q) (d + e)
  | [], _ => fun x hx => by cases hx
  | z :: Q, k => fun x hx i => by
    rcases List.mem_cons.1 hx with rfl | hx
    · rw [gather_add]; exact Nat.add_le_add (h i) (k z (List.mem_cons_self ..) i)
    · exact Within.shifted h (fun x hx => k x (List.mem_cons_of_mem _ hx)) x hx i
theorem Within.joined {P Q : Sums} {d e : ℕ → ℕ} (h : Within l P d) (k : Within l Q e) : Within l (joined P Q) (d + e) := by
  induction P with
  | nil => intro x hx; cases hx
  | cons y P ih => exact (Within.shifted (h y (List.mem_cons_self ..)) k).append (ih fun x hx => h x (List.mem_cons_of_mem _ hx))
theorem Within.whole (z : ℤ) (d : ℕ → ℕ) : Within l (whole z) d := fun x hx i => by rw [List.mem_singleton.1 hx]; show gather l 0 i ≤ _; rw [gather_zero]; exact Nat.zero_le _
theorem Within.scaled {P : Sums} {d : ℕ → ℕ} (z : ℤ) (h : Within l P d) : Within l (Point.shifted (0, z) P) d :=
  (Within.shifted (y := (0, z)) (d := 0) (fun i => by rw [show ((0 : ℕ → ℕ), z).1 = 0 from rfl, gather_zero]) h).mono fun i => (Nat.zero_add _).le
theorem Within.raised {P : Sums} {d : ℕ → ℕ} (h : Within l P d) : ∀ n, Within l (raised P n) (fun i => n * d i)
  | 0 => Within.whole _ _
  | n + 1 => ((Within.raised h n).joined h).mono fun i => by simp [Nat.succ_mul]
end

/-! The digits of the value. -/

/-- The exponent for a variable, where these are the degrees. -/
def place (D : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | i + 1 => place D i * (D i + 1)

/-- The number of a monomial. -/
def index (D m : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => index D m i + m i * place D i

theorem index_lt {D m : ℕ → ℕ} : ∀ {n : ℕ}, (∀ i < n, m i ≤ D i) → index D m n < place D n
  | 0, _ => Nat.one_pos
  | n + 1, h => by
    have := index_lt fun i hi => h i (Nat.lt_succ_of_lt hi)
    have := Nat.mul_le_mul_right (place D n) (h n (Nat.lt_succ_self n))
    rw [index, place, Nat.mul_add, Nat.mul_one, Nat.mul_comm (place D n)]; omega

theorem index_injective {D m k : ℕ → ℕ} : ∀ {n : ℕ}, (∀ i < n, m i ≤ D i) → (∀ i < n, k i ≤ D i) → index D m n = index D k n → ∀ i < n, m i = k i
  | 0, _, _, _, i, hi => absurd hi (Nat.not_lt_zero i)
  | n + 1, hm, hk, e, i, hi => by
    have hm' : ∀ i < n, m i ≤ D i := fun i hi => hm i (Nat.lt_succ_of_lt hi)
    have hk' : ∀ i < n, k i ≤ D i := fun i hi => hk i (Nat.lt_succ_of_lt hi)
    have a := index_lt hm'
    have b := index_lt hk'
    have p : 0 < place D n := Nat.zero_lt_of_lt a
    simp only [index] at e
    have q : m n = k n := by
      have := congrArg (· / place D n) e
      simpa only [Nat.add_mul_div_right _ _ p, Nat.div_eq_of_lt a, Nat.div_eq_of_lt b, Nat.zero_add] using this
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with l | rfl
    · exact index_injective hm' hk' (Nat.add_right_cancel (q ▸ e)) i l
    · exact q

/-- Digits that are smaller than the base are zero if the number is. -/
theorem digits_zero {B : ℕ} : ∀ {n : ℕ} {c : ℕ → ℤ}, (∀ k, (c k).natAbs < B) → (B : ℤ) ^ n ∣ ∑ k ∈ Finset.range n, c k * (B : ℤ) ^ k → ∀ k < n, c k = 0
  | 0, _, _, _, k, hk => absurd hk (Nat.not_lt_zero k)
  | n + 1, c, hc, h, k, hk => by
    have B0 : (B : ℤ) ≠ 0 := Int.natCast_ne_zero.2 (Nat.ne_zero_of_lt (hc 0))
    have e : ∑ k ∈ Finset.range (n + 1), c k * (B : ℤ) ^ k = (∑ k ∈ Finset.range n, c (k + 1) * (B : ℤ) ^ k) * B + c 0 := by
      rw [Finset.sum_range_succ', pow_zero, mul_one, Finset.sum_mul]
      congr 1; exact Finset.sum_congr rfl fun k _ => by rw [pow_succ, mul_assoc]
    rw [e] at h
    have z : c 0 = 0 := by
      have : (B : ℤ) ∣ c 0 := (Int.dvd_add_right (Dvd.intro_left _ rfl)).1 ((dvd_pow_self _ n.succ_ne_zero).trans h)
      exact Int.eq_zero_of_abs_lt_dvd this (by have := hc 0; rw [Int.abs_eq_natAbs]; exact_mod_cast this)
    rw [z, add_zero, pow_succ] at h
    cases k with
    | zero => exact z
    | succ k => exact digits_zero (c := fun k => c (k + 1)) (fun k => hc _) (Int.dvd_of_mul_dvd_mul_right B0 h) k (Nat.lt_of_succ_lt_succ hk)

/-- The sum of the coefficients of all products with this number. -/
def digitOf (ι : (ℕ → ℕ) → ℕ) (k : ℕ) : Sums → ℤ
  | [] => 0
  | x :: P => (if ι x.1 = k then x.2 else 0) + digitOf ι k P

theorem digitOf_le (ι : (ℕ → ℕ) → ℕ) (k : ℕ) : ∀ P : Sums, (digitOf ι k P).natAbs ≤ norm P
  | [] => le_rfl
  | x :: P => by
    have := digitOf_le ι k P
    unfold digitOf norm
    refine (Int.natAbs_add_le _ _).trans (Nat.add_le_add ?_ this)
    split <;> simp

theorem collected {R : Type*} [CommRing R] {ι : (ℕ → ℕ) → ℕ} {N : ℕ} (φ : ℕ → R) : ∀ {P : Sums}, (∀ x ∈ P, ι x.1 < N) →
    (P.map fun x => (x.2 : R) * φ (ι x.1)).sum = ∑ k ∈ Finset.range N, (digitOf ι k P : R) * φ k
  | [], _ => by simp [digitOf]
  | x :: P, h => by
    rw [List.map_cons, List.sum_cons, collected φ fun y hy => h y (List.mem_cons_of_mem _ hy)]
    simp only [digitOf, Int.cast_add, add_mul, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single (ι x.1)]
    · rw [if_pos rfl]
    · intro k _ hk; rw [if_neg (Ne.symm hk), Int.cast_zero, zero_mul]
    · intro hk; exact absurd (Finset.mem_range.2 (h x (List.mem_cons_self ..))) hk

theorem worth_sum {R : Type*} [CommRing R] (n : ℕ) (w : ℕ → R) : ∀ P : Sums, worth n w P = (P.map fun x => (x.2 : R) * product n w x.1).sum
  | [] => rfl
  | x :: P => by rw [worth, worth_sum n w P, List.map_cons, List.sum_cons]

theorem size_of_sum {B N : ℕ} {ι : (ℕ → ℕ) → ℕ} (hB : 0 < B) : ∀ {P : Sums}, (∀ x ∈ P, ι x.1 < N + 1) → |(P.map fun x => x.2 * (B : ℤ) ^ ι x.1).sum| ≤ norm P * (B : ℤ) ^ N
  | [], _ => by simp [norm]
  | x :: P, h => by
    have e : |x.2 * (B : ℤ) ^ ι x.1| ≤ x.2.natAbs * (B : ℤ) ^ N := by
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ (B : ℤ) ^ ι x.1), Int.abs_eq_natAbs]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by exact_mod_cast hB) (Nat.le_of_lt_succ (h x (List.mem_cons_self ..)))) (Int.natCast_nonneg _)
    rw [List.map_cons, List.sum_cons, norm, Nat.cast_add, add_mul]
    exact (abs_add_le _ _).trans (add_le_add e (size_of_sum hB fun y hy => h y (List.mem_cons_of_mem _ hy)))

/-- A sum of products is zero everywhere if it is zero at one point, whose products are different powers modulo the first power that is too large, less one. The products can have a common factor there. -/
theorem zero_of_point {P : Sums} {B N M S : ℕ} {ι : (ℕ → ℕ) → ℕ} (small : norm P + 2 ≤ B) (below : ∀ x ∈ P, ι x.1 < N) (hM : M + 1 = B ^ N) {ξ : ℕ → ZMod M}
    (point : ∀ x ∈ P, product n ξ x.1 * (B : ZMod M) ^ S = (B : ZMod M) ^ ι x.1) (zero : worth n ξ P = 0) {v : ℕ → ℝ}
    (same : ∀ x ∈ P, ∀ y ∈ P, ι x.1 = ι y.1 → product n v x.1 = product n v y.1) : worth n v P = 0 := by
  have B0 : 0 < B := by omega
  have exact : (P.map fun x => x.2 * (B : ℤ) ^ ι x.1).sum = 0 := by
    have cast : (((P.map fun x => x.2 * (B : ℤ) ^ ι x.1).sum : ℤ) : ZMod M) = worth n ξ P * (B : ZMod M) ^ S := by
      rw [worth_sum, ← List.sum_map_mul_right, Int.cast_list_sum, List.map_map]
      refine congrArg List.sum (List.map_congr_left fun x hx => ?_)
      show ((x.2 * (B : ℤ) ^ ι x.1 : ℤ) : ZMod M) = _
      rw [mul_assoc, point x hx]; push_cast; rfl
    rw [zero, zero_mul, ZMod.intCast_zmod_eq_zero_iff_dvd] at cast
    cases N with
    | zero =>
      cases P with
      | nil => rfl
      | cons x P => exact absurd (below x (List.mem_cons_self ..)) (Nat.not_lt_zero _)
    | succ N =>
      refine Int.eq_zero_of_abs_lt_dvd cast ((size_of_sum B0 below).trans_lt ?_)
      have a : (norm P + 2) * B ^ N ≤ B * B ^ N := Nat.mul_le_mul_right _ small
      have b : 0 < B ^ N := Nat.pow_pos B0
      have c : M + 1 = B * B ^ N := by rw [hM, pow_succ, Nat.mul_comm]
      have : norm P * B ^ N < M := by rw [Nat.add_mul] at a; omega
      exact_mod_cast this
  have digits : ∀ k < N, digitOf ι k P = 0 := digits_zero (B := B) (c := fun k => digitOf ι k P) (fun k => (digitOf_le ι k P).trans_lt (by omega)) (by
    have := collected (R := ℤ) (fun k => (B : ℤ) ^ k) below
    simp only [Int.cast_id] at this
    rw [← this, exact]; exact dvd_zero _)
  classical
  let φ : ℕ → ℝ := fun k => if h : ∃ x ∈ P, ι x.1 = k then product n v h.choose.1 else 0
  have hφ : ∀ x ∈ P, φ (ι x.1) = product n v x.1 := fun x hx => by
    have e : ∃ y ∈ P, ι y.1 = ι x.1 := ⟨x, hx, rfl⟩
    simp only [φ, dif_pos e]
    exact same _ e.choose_spec.1 _ hx e.choose_spec.2
  rw [worth_sum, show (P.map fun x => (x.2 : ℝ) * product n v x.1) = P.map fun x => (x.2 : ℝ) * φ (ι x.1) from List.map_congr_left fun x hx => by rw [hφ x hx], collected φ below]
  exact Finset.sum_eq_zero fun k hk => by rw [digits k (Finset.mem_range.1 hk), Int.cast_zero, zero_mul]
#qsym_check_axioms zero_of_point

/-! Degrees in several variables as one number. -/

/-- The degree in a variable. -/
def digit (v i : ℕ) : ℕ := v / 65536 ^ i % 65536

theorem digit_zero (v : ℕ) : digit v 0 = v % 65536 := by rw [digit, pow_zero, Nat.div_one]
theorem digit_succ (v i : ℕ) : digit v (i + 1) = digit (v / 65536) i := by rw [digit, digit, Nat.div_div_eq_div_mul, pow_succ']
theorem digit_none (i : ℕ) : digit 0 i = 0 := by rw [digit, Nat.zero_div, Nat.zero_mod]

theorem digit_add : ∀ (i : ℕ) {v w : ℕ}, (∀ j, digit v j + digit w j < 65536) → digit (v + w) i = digit v i + digit w i
  | 0, v, w, h => by
    have := h 0
    simp only [digit_zero] at this ⊢; omega
  | i + 1, v, w, h => by
    have := h 0
    simp only [digit_zero] at this
    rw [digit_succ, digit_succ, digit_succ, show (v + w) / 65536 = v / 65536 + w / 65536 by omega]
    exact digit_add i fun j => by rw [← digit_succ, ← digit_succ]; exact h (j + 1)

theorem digit_mul {v : ℕ} : ∀ (n : ℕ), (∀ j, n * digit v j < 65536) → ∀ i, digit (n * v) i = n * digit v i
  | 0, _, i => by rw [Nat.zero_mul, Nat.zero_mul, digit_none]
  | n + 1, h, i => by
    have k : ∀ j, digit (n * v) j = n * digit v j := digit_mul n fun j => (Nat.mul_le_mul_right _ n.le_succ).trans_lt (h j)
    rw [Nat.succ_mul, digit_add i fun j => by rw [k, ← Nat.succ_mul]; exact h j, k, Nat.succ_mul]

theorem digit_or (v w i : ℕ) : digit (v ||| w) i = digit v i ||| digit w i := by
  unfold digit
  rw [show (65536 : ℕ) ^ i = 2 ^ (16 * i) by rw [pow_mul]; norm_num, show (65536 : ℕ) = 2 ^ 16 from rfl, Nat.or_div_two_pow, Nat.or_mod_two_pow]

theorem or_le_add : ∀ v w : ℕ, v ||| w ≤ v + w := fun v => by
  induction v using Nat.strong_induction_on with
  | _ v ih =>
    intro w
    by_cases z : v = 0
    · rw [z, Nat.zero_or, Nat.zero_add]
    · have a := ih (v / 2) (by omega) (w / 2)
      rw [← Nat.or_div_two] at a
      have b : (v ||| w) % 2 = v % 2 ||| w % 2 := Nat.or_mod_two_pow (n := 1)
      have c : v % 2 ||| w % 2 ≤ v % 2 + w % 2 := by
        rcases Nat.mod_two_eq_zero_or_one v with e | e <;> rcases Nat.mod_two_eq_zero_or_one w with f | f <;> rw [e, f] <;> decide
      omega

theorem digit_unit (i j : ℕ) : digit (65536 ^ i) j = if i = j then 1 else 0 := by
  unfold digit
  split_ifs with h
  · subst h; rw [Nat.div_self (Nat.pow_pos (by decide))]
  · rcases Nat.lt_or_gt_of_ne h with l | l
    · rw [Nat.div_eq_of_lt (Nat.pow_lt_pow_right (by decide) l)]
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt l
      rw [Nat.pow_div (by omega) (by decide), show j + k + 1 - j = k + 1 by omega, pow_succ, Nat.mul_mod_left]

/-! The coordinates of the point. -/

/-- The powers for the variables with these degrees, and with these degrees of their reciprocals. -/
def coordinates : ℕ → ℕ → ℕ → ℕ → List ℕ
  | 0, _, _, _ => []
  | n + 1, x, v, w => match Nat.beq (Nat.add v w) 0 with
    | true => []
    | false => x :: coordinates n (Nat.pow x (Nat.succ (Nat.add (Nat.mod v 65536) (Nat.mod w 65536)))) (Nat.div v 65536) (Nat.div w 65536)
/-- The first power that is not needed. -/
def last : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, x, _, _ => x
  | n + 1, x, v, w => match Nat.beq (Nat.add v w) 0 with
    | true => x
    | false => last n (Nat.pow x (Nat.succ (Nat.add (Nat.mod v 65536) (Nat.mod w 65536)))) (Nat.div v 65536) (Nat.div w 65536)
/-- The powers for a group stand in front. -/
def powers (B : ℕ) : ℕ → ℕ → List ℕ → List ℕ
  | 0, _, p => p
  | l + 1, x, p => x :: powers B l (Nat.mul x B) p

def look : List ℕ → ℕ → ℕ
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: p, i + 1 => look p i

theorem place_succ (D : ℕ → ℕ) : ∀ i, place D (i + 1) = (D 0 + 1) * place (fun i => D (i + 1)) i
  | 0 => by simp [place]
  | i + 1 => by rw [place, place_succ D i, place, Nat.mul_assoc]

theorem place_none {D : ℕ → ℕ} (h : ∀ i, D i = 0) : ∀ i, place D i = 1
  | 0 => rfl
  | i + 1 => by rw [place, place_none h i, h i]

theorem place_le (D : ℕ → ℕ) {i j : ℕ} (h : i ≤ j) : place D i ≤ place D j := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (by rw [place]; exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _))

/-- The degrees of a variable and its reciprocal together. -/
def both (v w i : ℕ) : ℕ := digit v i + digit w i
theorem both_succ (v w : ℕ) : (fun i => both v w (i + 1)) = both (v / 65536) (w / 65536) := funext fun i => by rw [both, digit_succ, digit_succ]; rfl

theorem look_value : ∀ {n x v w i : ℕ}, i < n → both v w i ≠ 0 → look (coordinates n x v w) i = x ^ place (both v w) i
  | 0, _, _, _, _, h, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, x, v, w, i, h, d => by
    have z : Nat.beq (Nat.add v w) 0 = false := by
      cases e : Nat.beq (Nat.add v w) 0
      · rfl
      · obtain ⟨rfl, rfl⟩ := Nat.add_eq_zero_iff.1 (Nat.eq_of_beq_eq_true e)
        exact absurd (by rw [both, digit_none]) d
    rw [coordinates, z]
    cases i with
    | zero => rw [look, place, pow_one]
    | succ i =>
      show look (coordinates n (x ^ (v % 65536 + w % 65536 + 1)) (v / 65536) (w / 65536)) i = _
      rw [look_value (Nat.lt_of_succ_lt_succ h) (by rw [← both_succ]; exact d), ← pow_mul, place_succ, both_succ, both, digit_zero, digit_zero]

theorem last_value : ∀ {n x v w : ℕ}, last n x v w = x ^ place (both v w) n
  | 0, x, v, w => by rw [last, place, pow_one]
  | n + 1, x, v, w => by
    rw [last]
    split
    · rename_i z
      obtain ⟨rfl, rfl⟩ := Nat.add_eq_zero_iff.1 (Nat.eq_of_beq_eq_true z)
      rw [place_none (fun i => by rw [both, digit_none]), pow_one]
    · show last n (x ^ (v % 65536 + w % 65536 + 1)) (v / 65536) (w / 65536) = _
      rw [last_value, ← pow_mul, place_succ, both_succ, both, digit_zero, digit_zero]

theorem look_powers (B : ℕ) (p : List ℕ) : ∀ {l x i : ℕ}, look (powers B l x p) i = if i < l then x * B ^ i else look p (i - l)
  | 0, x, i => by rw [powers, if_neg (Nat.not_lt_zero i), Nat.sub_zero]
  | l + 1, x, 0 => by rw [powers, look, if_pos (Nat.succ_pos l), pow_zero, Nat.mul_one]
  | l + 1, x, i + 1 => by
    rw [powers, look, look_powers B p]
    refine if_congr (Nat.succ_lt_succ_iff.symm) ?_ (by rw [Nat.succ_sub_succ])
    show x * B * B ^ i = _
    rw [pow_succ']; ring

/-! Products at the point. -/

/-- The digits for a product: one number for the group, and the degree in every other variable, to which that of its reciprocal is added. -/
def digitsOf (l w : ℕ) (m : ℕ → ℕ) : ℕ → ℕ
  | 0 => ∑ i ∈ Finset.range l, m i * (i + 1)
  | j + 1 => m (l + j) + digit w j - m (64 + (l + j))
/-- Their bounds. -/
def bounds (l v w : ℕ) : ℕ → ℕ
  | 0 => l
  | j + 1 => both v w j

/-- The products that are read right with these degrees. -/
structure Small (l v w : ℕ) (m : ℕ → ℕ) : Prop where
  group : ∑ i ∈ Finset.range l, m i ≤ 1
  up : ∀ j < 64 - l, m (l + j) ≤ digit v j
  down : ∀ j < 64 - l, m (64 + (l + j)) ≤ digit w j
  none : ∀ i < l, m (64 + i) = 0

theorem group_bound (m : ℕ → ℕ) : ∀ l, ∑ i ∈ Finset.range l, m i * (i + 1) ≤ l * ∑ i ∈ Finset.range l, m i
  | 0 => le_rfl
  | l + 1 => by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Nat.mul_comm (m l), Nat.mul_add]
    exact Nat.add_le_add ((group_bound m l).trans (Nat.mul_le_mul_right _ l.le_succ)) le_rfl

theorem group_same {m k : ℕ → ℕ} : ∀ {l : ℕ}, ∑ i ∈ Finset.range l, m i ≤ 1 → ∑ i ∈ Finset.range l, k i ≤ 1 →
    ∑ i ∈ Finset.range l, m i * (i + 1) = ∑ i ∈ Finset.range l, k i * (i + 1) → ∀ i < l, m i = k i
  | 0, _, _, _, i, hi => absurd hi (Nat.not_lt_zero i)
  | l + 1, hm, hk, e, i, hi => by
    have a := group_bound m l
    have b := group_bound k l
    rw [Finset.sum_range_succ] at hm hk
    rw [Finset.sum_range_succ, Finset.sum_range_succ] at e
    have q : m l = k l := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 ((Nat.le_add_left _ _).trans hm) with h | h <;> rcases Nat.le_one_iff_eq_zero_or_eq_one.1 ((Nat.le_add_left _ _).trans hk) with h' | h'
      · rw [h, h']
      · rw [h, h'] at e
        have : ∑ i ∈ Finset.range l, m i ≤ 1 := by omega
        have := a.trans (Nat.mul_le_mul_left l this)
        omega
      · rw [h, h'] at e
        have : ∑ i ∈ Finset.range l, k i ≤ 1 := by omega
        have := b.trans (Nat.mul_le_mul_left l this)
        omega
      · rw [h, h']
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | rfl
    · exact group_same (by omega) (by omega) (by rw [q] at e; exact Nat.add_right_cancel e) i h
    · exact q

section
variable {l v w : ℕ}

theorem Small.digits {m : ℕ → ℕ} (h : Small l v w m) : ∀ i < 65 - l, digitsOf l w m i ≤ bounds l v w i
  | 0, _ => (group_bound m l).trans ((Nat.mul_le_mul_left l h.group).trans (Nat.mul_one l).le)
  | j + 1, hj => by
    have := h.up j (by omega)
    show m (l + j) + digit w j - _ ≤ digit v j + digit w j
    omega

theorem product_pairs {R : Type*} [CommRing R] (v : ℕ → R) (m : ℕ → ℕ) : product 128 v m = ∏ i ∈ Finset.range 64, v i ^ m i * v (64 + i) ^ m (64 + i) := by
  rw [product, show 128 = 64 + 64 from rfl, Finset.prod_range_add, Finset.prod_mul_distrib]

/-- Products with the same digits have the same value. -/
theorem same_product {m k : ℕ → ℕ} (hl : l ≤ 64) (hm : Small l v w m) (hk : Small l v w k) {x : ℕ → ℝ} (hx : ∀ i < 64, x (64 + i) = (x i)⁻¹) (zm : ∀ i < 64, m (64 + i) ≠ 0 → x i ≠ 0) (zk : ∀ i < 64, k (64 + i) ≠ 0 → x i ≠ 0)
    (e : ∀ i < 65 - l, digitsOf l w m i = digitsOf l w k i) : product 128 x m = product 128 x k := by
  rw [product_pairs, product_pairs]
  refine Finset.prod_congr rfl fun i hi => ?_
  have hi := Finset.mem_range.1 hi
  by_cases h : i < l
  · rw [hm.none i h, hk.none i h, group_same hm.group hk.group (e 0 (by omega)) i h]
  · obtain ⟨j, rfl⟩ : ∃ j, i = l + j := ⟨i - l, by omega⟩
    have d : m (l + j) + digit w j - m (64 + (l + j)) = k (l + j) + digit w j - k (64 + (l + j)) := e (j + 1) (by omega)
    have a := hm.down j (by omega)
    have b := hk.down j (by omega)
    rw [hx _ hi]
    by_cases z : x (l + j) = 0
    · have a' : m (64 + (l + j)) = 0 := by by_contra h; exact zm _ hi h z
      have b' : k (64 + (l + j)) = 0 := by by_contra h; exact zk _ hi h z
      rw [a', b'] at d ⊢
      rw [show m (l + j) = k (l + j) by omega]
    · rw [inv_pow, inv_pow, ← div_eq_mul_inv, ← div_eq_mul_inv, div_eq_div_iff (pow_ne_zero _ z) (pow_ne_zero _ z), ← pow_add, ← pow_add]
      congr 1; omega

/-- The exponents that are added so that none is negative. -/
def lift (l v w : ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => lift l v w j + digit w j * place (bounds l v w) (j + 1)

theorem point_product {R : Type*} [CommRing R] {m : ℕ → ℕ} (hm : Small l v w m) (β : R) {ξ : ℕ → R} (group : ∀ i < l, ξ i = β ^ (i + 1))
    (up : ∀ j < 64 - l, both v w j ≠ 0 → ξ (l + j) = β ^ place (bounds l v w) (j + 1)) (down : ∀ j < 64 - l, both v w j ≠ 0 → ξ (64 + (l + j)) * β ^ place (bounds l v w) (j + 1) = 1) :
    ∀ n ≤ 64 - l, (∏ i ∈ Finset.range (l + n), ξ i ^ m i * ξ (64 + i) ^ m (64 + i)) * β ^ lift l v w n = β ^ index (bounds l v w) (digitsOf l w m) (n + 1)
  | 0, _ => by
    show (∏ i ∈ Finset.range l, _) * β ^ 0 = β ^ (0 + (∑ i ∈ Finset.range l, m i * (i + 1)) * 1)
    rw [pow_zero, mul_one, Nat.mul_one, Nat.zero_add, ← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_congr rfl fun i hi => ?_
    have hi := Finset.mem_range.1 hi
    rw [hm.none i hi, pow_zero, mul_one, group i hi, ← pow_mul, Nat.mul_comm]
  | n + 1, hn => by
    have ih := point_product hm β group up down n (by omega)
    have a := hm.up n (by omega)
    have b := hm.down n (by omega)
    rw [← Nat.add_assoc, Finset.prod_range_succ, lift, index, pow_add, pow_add, ← ih]
    have : ξ (l + n) ^ m (l + n) * ξ (64 + (l + n)) ^ m (64 + (l + n)) * β ^ (digit w n * place (bounds l v w) (n + 1)) = β ^ (digitsOf l w m (n + 1) * place (bounds l v w) (n + 1)) := by
      by_cases z : both v w n = 0
      · obtain ⟨z, z'⟩ := Nat.add_eq_zero_iff.1 z
        show _ = β ^ ((m (l + n) + digit w n - m (64 + (l + n))) * _)
        rw [show m (l + n) = 0 by omega, show m (64 + (l + n)) = 0 by omega, z']; simp
      · have u := up n (by omega) z
        have d := down n (by omega) z
        have s : digit w n = m (64 + (l + n)) + (digit w n - m (64 + (l + n))) := by omega
        have t : digitsOf l w m (n + 1) = m (l + n) + (digit w n - m (64 + (l + n))) := by show m (l + n) + digit w n - _ = _; omega
        have p : ∀ k, β ^ (k * place (bounds l v w) (n + 1)) = ξ (l + n) ^ k := fun k => by rw [u, Nat.mul_comm, pow_mul]
        rw [← u] at d
        rw [t, p, p, pow_add]
        conv_lhs => rw [s, pow_add]
        have o : ξ (64 + (l + n)) ^ m (64 + (l + n)) * ξ (l + n) ^ m (64 + (l + n)) = 1 := by rw [← mul_pow, d, one_pow]
        linear_combination (ξ (l + n) ^ m (l + n) * ξ (l + n) ^ (digit w n - m (64 + (l + n)))) * o
    rw [← this]; ring
end

end Point

open Point

/-! The passes over an expression. -/

/-- An expression in variables. Behind the 64 variables stand their reciprocals. -/
inductive Shape where
  | whole (n : ℕ)
  /-- The reciprocal of a number. -/
  | part (n : ℕ)
  | atom (i : ℕ)
  | neg (a : Shape)
  | inv (a : Shape)
  | add (a b : Shape)
  | sub (a b : Shape)
  | mul (a b : Shape)
  | pow (a : Shape) (n : ℕ)

namespace Shape

def value (v : ℕ → ℝ) : Shape → ℝ
  | whole n => n
  | part n => (n : ℝ)⁻¹
  | atom i => v i
  | neg a => -a.value v
  | inv a => (a.value v)⁻¹
  | add a b => a.value v + b.value v
  | sub a b => a.value v - b.value v
  | mul a b => a.value v * b.value v
  | pow a n => a.value v ^ n

/-- An expression is a sum of products over another one and over a whole
number `den`. These are bounds for the sums of the absolute values of the
coefficients in both, and for the degrees, which have 16 bits for each
variable. No degree is larger than `high` or `low`. -/
structure Size where
  top : ℕ
  bottom : ℕ
  den : ℕ
  up : ℕ
  down : ℕ
  high : ℕ
  low : ℕ

/-- Over the least common multiple of the numbers. -/
def Size.sum (x y : Size) : Size := match Nat.beq x.den y.den with
  | true => ⟨Nat.add (Nat.mul x.top y.bottom) (Nat.mul y.top x.bottom), Nat.mul x.bottom y.bottom, x.den, Nat.lor (Nat.add x.up y.down) (Nat.add y.up x.down), Nat.add x.down y.down,
      Nat.add (Nat.add x.high y.low) (Nat.add y.high x.low), Nat.add x.low y.low⟩
  | false => ⟨Nat.add (Nat.mul (Nat.div y.den (Nat.gcd x.den y.den)) (Nat.mul x.top y.bottom)) (Nat.mul (Nat.div x.den (Nat.gcd x.den y.den)) (Nat.mul y.top x.bottom)), Nat.mul x.bottom y.bottom,
      Nat.mul x.den (Nat.div y.den (Nat.gcd x.den y.den)), Nat.lor (Nat.add x.up y.down) (Nat.add y.up x.down), Nat.add x.down y.down, Nat.add (Nat.add x.high y.low) (Nat.add y.high x.low), Nat.add x.low y.low⟩

/-- The degree of a variable has its place. The first `l` ones have a common place. -/
def size (l : ℕ) (t : Shape) : Size := Shape.rec (motive := fun _ => Size)
  (whole := fun n => ⟨n, 1, 1, 0, 0, 0, 0⟩) (part := fun n => ⟨1, 1, n, 0, 0, 0, 0⟩) (atom := fun i => ⟨1, 1, 1, Nat.pow 65536 (Nat.sub (Nat.succ i) l), 0, 1, 0⟩)
  (neg := fun _ x => x)
  (inv := fun _ x => ⟨Nat.mul x.den x.bottom, x.top, 1, x.down, x.up, x.low, x.high⟩)
  (add := fun _ _ x y => x.sum y)
  (sub := fun _ _ x y => x.sum y)
  (mul := fun _ _ x y => ⟨Nat.mul x.top y.top, Nat.mul x.bottom y.bottom, Nat.mul x.den y.den, Nat.add x.up y.up, Nat.add x.down y.down, Nat.add x.high y.high, Nat.add x.low y.low⟩)
  (pow := fun _ n x => ⟨Nat.pow x.top n, Nat.pow x.bottom n, Nat.pow x.den n, Nat.mul n x.up, Nat.mul n x.down, Nat.mul n x.high, Nat.mul n x.low⟩) t

/-- The same expression at a point, modulo `M`. -/
structure Code where
  top : ℕ
  bottom : ℕ
  den : ℕ

def Code.sum (M : ℕ) (x y : Code) : Code := match Nat.beq x.den y.den with
  | true => ⟨Nat.mod (Nat.add (Nat.mul x.top y.bottom) (Nat.mul y.top x.bottom)) M, Nat.mod (Nat.mul x.bottom y.bottom) M, x.den⟩
  | false => ⟨Nat.mod (Nat.add (Nat.mul (Nat.div y.den (Nat.gcd x.den y.den)) (Nat.mul x.top y.bottom)) (Nat.mul (Nat.div x.den (Nat.gcd x.den y.den)) (Nat.mul y.top x.bottom))) M,
      Nat.mod (Nat.mul x.bottom y.bottom) M, Nat.mul x.den (Nat.div y.den (Nat.gcd x.den y.den))⟩

def code (M : ℕ) (p : List ℕ) (t : Shape) : Code := Shape.rec (motive := fun _ => Code)
  (whole := fun n => ⟨n, 1, 1⟩) (part := fun n => ⟨1, 1, n⟩)
  (atom := fun i => ⟨bif Nat.blt i 64 then look p i else Nat.div (Nat.succ M) (look p (Nat.sub i 64)), 1, 1⟩)
  (neg := fun _ x => ⟨Nat.sub M (Nat.mod x.top M), x.bottom, x.den⟩)
  (inv := fun _ x => ⟨Nat.mod (Nat.mul x.den x.bottom) M, x.top, 1⟩)
  (add := fun _ _ x y => x.sum M y)
  (sub := fun _ _ x y => x.sum M ⟨Nat.sub M (Nat.mod y.top M), y.bottom, y.den⟩)
  (mul := fun _ _ x y => ⟨Nat.mod (Nat.mul x.top y.top) M, Nat.mod (Nat.mul x.bottom y.bottom) M, Nat.mul x.den y.den⟩)
  (pow := fun _ n x => ⟨Nat.mod (Nat.pow x.top n) M, Nat.mod (Nat.pow x.bottom n) M, Nat.pow x.den n⟩) t

/-- Whether a number is a multiple of the modulus, for degrees `v` of variables and `w` of their reciprocals. -/
def vanishes (l B v w : ℕ) (t : Shape) : Bool :=
  Nat.beq (Nat.mod (t.code (Nat.sub (last (Nat.sub 64 l) (Nat.pow B (Nat.succ l)) v w) 1) (powers B l B (coordinates (Nat.sub 64 l) (Nat.pow B (Nat.succ l)) v w))).top
    (Nat.sub (last (Nat.sub 64 l) (Nat.pow B (Nat.succ l)) v w) 1)) 0

/-- Whether an expression is zero where its denominators are not. The first `l`
variables are a group. No product may have two of them or their reciprocals. -/
def nil (l : ℕ) (t : Shape) : Bool :=
  Nat.ble l 64 && Nat.blt (Nat.add (t.size l).high (t.size l).low) 65536 && Nat.ble (Nat.mod (t.size l).up 65536) 1 &&
    Nat.blt (Nat.mod (t.size l).up (Nat.pow 65536 65)) (Nat.pow 65536 (Nat.sub 65 l)) &&
    vanishes l (Nat.add (t.size l).top 2) (Nat.div (Nat.mod (t.size l).up (Nat.pow 65536 65)) 65536) (Nat.div (t.size l).up (Nat.pow 65536 65)) t

/-! Why this is right. -/

/-- No denominator is zero, and there are no other variables. -/
def Proper (v : ℕ → ℝ) : Shape → Prop
  | whole _ => True
  | part n => n ≠ 0
  | atom i => i < 128 ∧ (64 ≤ i → v (i - 64) ≠ 0)
  | neg a | pow a _ => a.Proper v
  | inv a => a.Proper v ∧ a.value v ≠ 0
  | add a b | sub a b | mul a b => a.Proper v ∧ b.Proper v

/-- An expression as such a quotient. -/
structure Parts where
  top : Sums
  bottom : Sums
  den : ℕ

def Parts.sum (x y : Parts) : Parts :=
  if x.den = y.den then ⟨joined x.top y.bottom ++ joined y.top x.bottom, joined x.bottom y.bottom, x.den⟩
  else ⟨shifted (0, ((y.den / Nat.gcd x.den y.den : ℕ) : ℤ)) (joined x.top y.bottom) ++ shifted (0, ((x.den / Nat.gcd x.den y.den : ℕ) : ℤ)) (joined y.top x.bottom), joined x.bottom y.bottom,
    x.den * (y.den / Nat.gcd x.den y.den)⟩

def parts : Shape → Parts
  | whole n => ⟨Point.whole n, Point.whole 1, 1⟩
  | part n => ⟨Point.whole 1, Point.whole 1, n⟩
  | atom i => ⟨[(fun j => if i = j then 1 else 0, 1)], Point.whole 1, 1⟩
  | neg a => ⟨shifted (0, -1) a.parts.top, a.parts.bottom, a.parts.den⟩
  | inv a => ⟨shifted (0, (a.parts.den : ℤ)) a.parts.bottom, a.parts.top, 1⟩
  | add a b => a.parts.sum b.parts
  | sub a b => a.parts.sum ⟨shifted (0, -1) b.parts.top, b.parts.bottom, b.parts.den⟩
  | mul a b => ⟨joined a.parts.top b.parts.top, joined a.parts.bottom b.parts.bottom, a.parts.den * b.parts.den⟩
  | pow a n => ⟨raised a.parts.top n, raised a.parts.bottom n, a.parts.den ^ n⟩

end Shape

theorem Point.worth_atom {R : Type*} [CommRing R] {n i : ℕ} (h : i < n) (v : ℕ → R) : worth n v [(fun j => if i = j then 1 else 0, 1)] = v i := by
  rw [worth, worth, Int.cast_one, one_mul, add_zero, product, Finset.prod_eq_single i]
  · dsimp only; rw [if_pos rfl, pow_one]
  · intro j _ hj; dsimp only; rw [if_neg (Ne.symm hj), pow_zero]
  · intro k; exact absurd (Finset.mem_range.2 h) k

theorem Point.worth_scaled {R : Type*} [CommRing R] {n : ℕ} (v : ℕ → R) (z : ℤ) (P : Sums) : worth n v (shifted (0, z) P) = z * worth n v P := by
  rw [worth_shifted]; simp [product_zero]

/-- A reciprocal of a variable occurs only where this is not zero. -/
def Point.Sure (v : ℕ → ℝ) (P : Sums) : Prop := ∀ x ∈ P, ∀ i < 64, x.1 (64 + i) ≠ 0 → v i ≠ 0

section
variable {v : ℕ → ℝ}
theorem Point.Sure.append {P Q : Sums} (h : Sure v P) (k : Sure v Q) : Sure v (P ++ Q) := fun x hx => (List.mem_append.1 hx).elim (h x) (k x)
theorem Point.Sure.shifted {y : (ℕ → ℕ) × ℤ} (h : ∀ i < 64, y.1 (64 + i) ≠ 0 → v i ≠ 0) : ∀ {Q : Sums}, Sure v Q → Sure v (shifted y Q)
  | [], _ => fun x hx => by cases hx
  | z :: Q, k => fun x hx i hi e => by
    rcases List.mem_cons.1 hx with rfl | hx
    · by_cases c : y.1 (64 + i) = 0
      · exact k z (List.mem_cons_self ..) i hi fun d => e (by show y.1 _ + z.1 _ = 0; rw [c, d])
      · exact h i hi c
    · exact Sure.shifted h (fun x hx => k x (List.mem_cons_of_mem _ hx)) x hx i hi e
theorem Point.Sure.scaled {P : Sums} (z : ℤ) (h : Sure v P) : Sure v (Point.shifted (0, z) P) := Sure.shifted (fun _ _ e => absurd rfl e) h
theorem Point.Sure.joined {P Q : Sums} (h : Sure v P) (k : Sure v Q) : Sure v (joined P Q) := by
  induction P with
  | nil => intro x hx; cases hx
  | cons y P ih => exact (Sure.shifted (h y (List.mem_cons_self ..)) k).append (ih fun x hx => h x (List.mem_cons_of_mem _ hx))
theorem Point.Sure.whole (z : ℤ) : Sure v (whole z) := fun x hx i _ e => absurd (by rw [List.mem_singleton.1 hx]; rfl) e
theorem Point.Sure.raised {P : Sums} (h : Sure v P) : ∀ n, Sure v (raised P n)
  | 0 => Sure.whole _
  | n + 1 => (Sure.raised h n).joined h
end

namespace Shape

/-- These parts are right. -/
structure Stands (v : ℕ → ℝ) (x : Parts) (r : ℝ) : Prop where
  top : Sure v x.top
  bottom : Sure v x.bottom
  apart : worth 128 v x.bottom ≠ 0
  den : x.den ≠ 0
  value : r * (worth 128 v x.bottom * x.den) = worth 128 v x.top

section
variable {v : ℕ → ℝ}

theorem Stands.sum {x y : Parts} {r s : ℝ} (h : Stands v x r) (k : Stands v y s) : Stands v (x.sum y) (r + s) := by
  have a := h.value
  have b := k.value
  unfold Parts.sum
  split_ifs with e
  · refine ⟨(h.top.joined k.bottom).append (k.top.joined h.bottom), h.bottom.joined k.bottom, by rw [worth_joined]; exact mul_ne_zero h.apart k.apart, h.den, ?_⟩
    rw [← e] at b
    show (r + s) * (worth 128 v (joined _ _) * (x.den : ℝ)) = worth 128 v (_ ++ _)
    rw [worth_append, worth_joined, worth_joined, worth_joined, ← a, ← b]; ring
  · set g := Nat.gcd x.den y.den
    have g0 : 0 < g := Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero h.den)
    have e1 : g * (y.den / g) = y.den := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
    have e2 : g * (x.den / g) = x.den := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
    have n : y.den / g ≠ 0 := fun z => k.den (by rw [← e1, z, Nat.mul_zero])
    refine ⟨((h.top.joined k.bottom).scaled _).append ((k.top.joined h.bottom).scaled _), h.bottom.joined k.bottom, by rw [worth_joined]; exact mul_ne_zero h.apart k.apart, Nat.mul_ne_zero h.den n, ?_⟩
    show (r + s) * (worth 128 v (joined _ _) * ((x.den * (y.den / g) : ℕ) : ℝ)) = worth 128 v (_ ++ _)
    have c : ((x.den * (y.den / g) : ℕ) : ℝ) = ((y.den * (x.den / g) : ℕ) : ℝ) := by
      congr 1
      rw [← e2, ← e1, Nat.mul_div_cancel_left _ g0, Nat.mul_div_cancel_left _ g0]; ring
    rw [worth_append, worth_scaled, worth_scaled, worth_joined, worth_joined, worth_joined, ← a, ← b, Int.cast_natCast, Int.cast_natCast, add_mul]
    congr 1
    · push_cast; ring
    · rw [c]; push_cast; ring

theorem parts_value : ∀ {t : Shape}, t.Proper v → Stands v t.parts (t.value v)
  | whole n, _ => ⟨Sure.whole _, Sure.whole _, by simp [parts, worth_whole], one_ne_zero, by simp [parts, worth_whole, value]⟩
  | part n, h => ⟨Sure.whole _, Sure.whole _, by simp [parts, worth_whole], h, by
      have : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 h
      simp [parts, worth_whole, value, inv_mul_cancel₀ this]⟩
  | atom i, h => by
    refine ⟨fun x hx j hj e => ?_, Sure.whole _, by simp [parts, worth_whole], one_ne_zero, ?_⟩
    · rw [List.mem_singleton.1 hx] at e
      dsimp only at e
      split_ifs at e with c
      · subst c
        have := h.2 (by omega)
        rwa [Nat.add_sub_cancel_left] at this
      · exact absurd rfl e
    · show v i * (worth 128 v (Point.whole 1) * ((1 : ℕ) : ℝ)) = worth 128 v [(fun j => if i = j then 1 else 0, 1)]
      rw [worth_atom h.1, worth_whole]; simp
  | neg a, h => by
    have k := parts_value (t := a) h
    refine ⟨k.top.scaled _, k.bottom, k.apart, k.den, ?_⟩
    show -a.value v * (worth 128 v a.parts.bottom * (a.parts.den : ℝ)) = worth 128 v (shifted (0, -1) a.parts.top)
    rw [worth_scaled, ← k.value]; push_cast; ring
  | inv a, h => by
    have k := parts_value (t := a) h.1
    have n : worth 128 v a.parts.top ≠ 0 := by
      rw [← k.value]; exact mul_ne_zero h.2 (mul_ne_zero k.apart (Nat.cast_ne_zero.2 k.den))
    refine ⟨k.bottom.scaled _, k.top, n, one_ne_zero, ?_⟩
    show (a.value v)⁻¹ * (worth 128 v a.parts.top * ((1 : ℕ) : ℝ)) = worth 128 v (shifted (0, (a.parts.den : ℤ)) a.parts.bottom)
    rw [worth_scaled, ← k.value, Nat.cast_one, mul_one, inv_mul_cancel_left₀ h.2, Int.cast_natCast, mul_comm]
  | add a b, h => (parts_value (t := a) h.1).sum (parts_value (t := b) h.2)
  | sub a b, h => by
    have k := parts_value (t := b) h.2
    have := (parts_value (t := a) h.1).sum (y := ⟨shifted (0, -1) b.parts.top, b.parts.bottom, b.parts.den⟩) (s := -b.value v)
      ⟨k.top.scaled _, k.bottom, k.apart, k.den, by show -b.value v * _ = worth 128 v (shifted (0, -1) b.parts.top); rw [worth_scaled, ← k.value]; push_cast; ring⟩
    rwa [← sub_eq_add_neg] at this
  | mul a b, h => by
    have k := parts_value (t := a) h.1
    have k' := parts_value (t := b) h.2
    refine ⟨k.top.joined k'.top, k.bottom.joined k'.bottom, by simp only [parts]; rw [worth_joined]; exact mul_ne_zero k.apart k'.apart, Nat.mul_ne_zero k.den k'.den, ?_⟩
    show a.value v * b.value v * (worth 128 v (joined _ _) * ((a.parts.den * b.parts.den : ℕ) : ℝ)) = worth 128 v (joined _ _)
    rw [worth_joined, worth_joined, ← k.value, ← k'.value]; push_cast; ring
  | pow a n, h => by
    have k := parts_value (t := a) h
    refine ⟨k.top.raised n, k.bottom.raised n, by simp only [parts]; rw [worth_raised]; exact pow_ne_zero n k.apart, pow_ne_zero n k.den, ?_⟩
    show a.value v ^ n * (worth 128 v (raised _ n) * ((a.parts.den ^ n : ℕ) : ℝ)) = worth 128 v (raised _ n)
    rw [worth_raised, worth_raised, ← k.value, mul_pow, mul_pow, Nat.cast_pow]
end

end Shape

/-- The first pass agrees with the parts. -/
structure Point.Fits (l : ℕ) (P : Sums) (a v T : ℕ) : Prop where
  norm : norm P ≤ a
  within : Within l P (digit v)
  small : ∀ i, digit v i ≤ T

section
variable {l : ℕ}

theorem Point.Fits.joined {P Q : Sums} {a b v w T U : ℕ} (h : Fits l P a v T) (k : Fits l Q b w U) (s : T + U < 65536) : Fits l (joined P Q) (Nat.mul a b) (Nat.add v w) (Nat.add T U) := by
  have d : ∀ i, digit (v + w) i = digit v i + digit w i := fun i => digit_add i fun j => (Nat.add_le_add (h.small j) (k.small j)).trans_lt s
  exact ⟨by rw [norm_joined]; exact Nat.mul_le_mul h.norm k.norm, (h.within.joined k.within).mono fun i => (d i).symm.le, fun i => (d i).le.trans (Nat.add_le_add (h.small i) (k.small i))⟩

theorem Point.Fits.add {P Q : Sums} {a b v w T U : ℕ} (h : Fits l P a v T) (k : Fits l Q b w U) : Fits l (P ++ Q) (Nat.add a b) (Nat.lor v w) (Nat.add T U) := by
  have d : ∀ i, digit (Nat.lor v w) i = digit v i ||| digit w i := digit_or v w
  refine ⟨by rw [norm_append]; exact Nat.add_le_add h.norm k.norm, (h.within.mono fun i => ?_).append (k.within.mono fun i => ?_), fun i => ?_⟩
  · rw [d]; exact Nat.left_le_or
  · rw [d]; exact Nat.right_le_or
  · rw [d]; exact (or_le_add _ _).trans (Nat.add_le_add (h.small i) (k.small i))

theorem Point.Fits.raised {P : Sums} {a v T : ℕ} (h : Fits l P a v T) (n : ℕ) (s : n * T < 65536) : Fits l (raised P n) (Nat.pow a n) (Nat.mul n v) (Nat.mul n T) := by
  have d : ∀ i, digit (n * v) i = n * digit v i := digit_mul n fun j => (Nat.mul_le_mul_left n (h.small j)).trans_lt s
  exact ⟨by rw [norm_raised]; exact Nat.pow_le_pow_left h.norm n, (h.within.raised n).mono fun i => (d i).symm.le, fun i => (d i).le.trans (Nat.mul_le_mul_left n (h.small i))⟩

theorem Point.Fits.whole (n : ℕ) : Fits l (whole n) n 0 0 := ⟨le_rfl, Within.whole _ _, fun i => (digit_none i).le⟩

theorem Point.Fits.scaled {P : Sums} {a v T : ℕ} (h : Fits l P a v T) (z : ℤ) : Fits l (shifted (0, z) P) (Nat.mul z.natAbs a) v T :=
  ⟨by rw [norm_shifted]; exact Nat.mul_le_mul_left _ h.norm, h.within.scaled z, h.small⟩

theorem Point.Fits.opposite {P : Sums} {a v T : ℕ} (h : Fits l P a v T) : Fits l (shifted (0, -1) P) a v T :=
  ⟨by rw [norm_shifted]; simpa using h.norm, h.within.scaled _, h.small⟩
end

namespace Shape

theorem beq_cases (a b : ℕ) : (a = b ∧ Nat.beq a b = true) ∨ (a ≠ b ∧ Nat.beq a b = false) := by
  cases h : Nat.beq a b
  · exact .inr ⟨Nat.ne_of_beq_eq_false h, rfl⟩
  · exact .inl ⟨Nat.eq_of_beq_eq_true h, rfl⟩

/-- Bounds for these parts. -/
structure Bounded (l : ℕ) (x : Parts) (s : Size) : Prop where
  top : Fits l x.top s.top s.up s.high
  bottom : Fits l x.bottom s.bottom s.down s.low
  den : x.den = s.den

theorem Bounded.sum {l : ℕ} {x y : Parts} {s t : Size} (h : s.high + s.low < 65536 → Bounded l x s) (k : t.high + t.low < 65536 → Bounded l y t)
    (e : (s.sum t).high + (s.sum t).low < 65536) : Bounded l (x.sum y) (s.sum t) := by
  have e : (s.high + t.low) + (t.high + s.low) + (s.low + t.low) < 65536 := by
    unfold Size.sum at e
    split at e <;> exact e
  have h := h (by omega)
  have k := k (by omega)
  have l1 : s.high + t.low < 65536 := by omega
  have l2 : t.high + s.low < 65536 := by omega
  have l3 : s.low + t.low < 65536 := by omega
  unfold Parts.sum Size.sum
  rw [h.den, k.den]
  rcases beq_cases s.den t.den with ⟨b, b'⟩ | ⟨b, b'⟩
  · rw [if_pos b, b']
    exact ⟨(h.top.joined k.bottom l1).add (k.top.joined h.bottom l2), h.bottom.joined k.bottom l3, rfl⟩
  · rw [if_neg b, b']
    exact ⟨((h.top.joined k.bottom l1).scaled _).add ((k.top.joined h.bottom l2).scaled _), h.bottom.joined k.bottom l3, rfl⟩

theorem size_bounded (l : ℕ) (t : Shape) : (t.size l).high + (t.size l).low < 65536 → Bounded l t.parts (t.size l) := by
  induction t with
  | whole n => exact fun _ => ⟨Fits.whole n, Fits.whole 1, rfl⟩
  | part n => exact fun _ => ⟨Fits.whole 1, Fits.whole 1, rfl⟩
  | atom i =>
    refine fun _ => ⟨⟨le_rfl, fun x hx j => ?_, fun j => ?_⟩, Fits.whole 1, rfl⟩
    · rw [List.mem_singleton.1 hx]; exact ((gather_unit l i j).trans (digit_unit (i + 1 - l) j).symm).le
    · refine (digit_unit (i + 1 - l) j).le.trans ?_
      show _ ≤ 1
      split <;> simp
  | neg a ih => exact fun h => ⟨(ih h).top.opposite, (ih h).bottom, (ih h).den⟩
  | inv a ih =>
    intro h
    have k := ih ((Nat.add_comm _ _).trans_lt h)
    refine ⟨?_, k.top, rfl⟩
    have := k.bottom.scaled (a.parts.den : ℤ)
    rw [Int.natAbs_natCast, k.den] at this
    show Fits l (shifted (0, (a.parts.den : ℤ)) a.parts.bottom) (Nat.mul (a.size l).den (a.size l).bottom) _ _
    rw [k.den]; exact this
  | add a b iha ihb => exact Bounded.sum iha ihb
  | sub a b iha ihb => exact Bounded.sum iha (y := ⟨shifted (0, -1) b.parts.top, b.parts.bottom, b.parts.den⟩) fun h => ⟨(ihb h).top.opposite, (ihb h).bottom, (ihb h).den⟩
  | mul a b iha ihb =>
    intro h
    have h : ((a.size l).high + (b.size l).high) + ((a.size l).low + (b.size l).low) < 65536 := h
    have k := iha (by omega)
    have k' := ihb (by omega)
    have l1 : (a.size l).high + (b.size l).high < 65536 := by omega
    have l2 : (a.size l).low + (b.size l).low < 65536 := by omega
    exact ⟨k.top.joined k'.top l1, k.bottom.joined k'.bottom l2, congrArg₂ (· * ·) k.den k'.den⟩
  | pow a n ih =>
    intro h
    have h : n * (a.size l).high + n * (a.size l).low < 65536 := h
    cases n with
    | zero =>
      refine ⟨⟨le_rfl, Within.whole _ _, fun i => ?_⟩, ⟨le_rfl, Within.whole _ _, fun i => ?_⟩, rfl⟩
      · exact (show digit (0 * _) i ≤ 0 * _ by rw [Nat.zero_mul, digit_none]; exact Nat.zero_le _)
      · exact (show digit (0 * _) i ≤ 0 * _ by rw [Nat.zero_mul, digit_none]; exact Nat.zero_le _)
    | succ n =>
      have s : (a.size l).high + (a.size l).low < 65536 := by
        have := Nat.mul_le_mul_right ((a.size l).high + (a.size l).low) (Nat.succ_pos n)
        rw [Nat.one_mul] at this
        exact this.trans_lt ((Nat.mul_add _ _ _).trans_lt h)
      have l1 : (n + 1) * (a.size l).high < 65536 := by omega
      have l2 : (n + 1) * (a.size l).low < 65536 := by omega
      exact ⟨(ih s).top.raised _ l1, (ih s).bottom.raised _ l2, congrArg (· ^ (n + 1)) (ih s).den⟩

/-- The coordinates of a point, those of the reciprocals behind. -/
def coordinate (M : ℕ) (p : List ℕ) (i : ℕ) : ℕ := bif Nat.blt i 64 then look p i else Nat.div (Nat.succ M) (look p (Nat.sub i 64))

/-- The second pass agrees with the parts. -/
structure Coded (M : ℕ) (p : List ℕ) (x : Parts) (c : Code) : Prop where
  top : (c.top : ZMod M) = worth 128 (fun i => (coordinate M p i : ZMod M)) x.top
  bottom : (c.bottom : ZMod M) = worth 128 (fun i => (coordinate M p i : ZMod M)) x.bottom
  den : x.den = c.den

section
variable {M : ℕ} {p : List ℕ}

theorem Coded.sum {x y : Parts} {c d : Code} (h : Coded M p x c) (k : Coded M p y d) : Coded M p (x.sum y) (c.sum M d) := by
  unfold Parts.sum Code.sum
  rw [h.den, k.den]
  rcases beq_cases c.den d.den with ⟨b, b'⟩ | ⟨b, b'⟩
  · rw [if_pos b, b']
    refine ⟨?_, ?_, rfl⟩
    · show ((c.top * d.bottom + d.top * c.bottom) % M : ℕ) = (_ : ZMod M)
      rw [ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, h.top, h.bottom, k.top, k.bottom, worth_append, worth_joined, worth_joined]
    · show ((c.bottom * d.bottom) % M : ℕ) = (_ : ZMod M)
      rw [ZMod.natCast_mod, Nat.cast_mul, h.bottom, k.bottom, worth_joined]
  · rw [if_neg b, b']
    refine ⟨?_, ?_, rfl⟩
    · show ((d.den / Nat.gcd c.den d.den * (c.top * d.bottom) + c.den / Nat.gcd c.den d.den * (d.top * c.bottom)) % M : ℕ) = (_ : ZMod M)
      rw [ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, h.top, h.bottom, k.top, k.bottom, worth_append, worth_scaled, worth_scaled, worth_joined, worth_joined,
        Int.cast_natCast, Int.cast_natCast]
    · show ((c.bottom * d.bottom) % M : ℕ) = (_ : ZMod M)
      rw [ZMod.natCast_mod, Nat.cast_mul, h.bottom, k.bottom, worth_joined]

theorem code_opposite (hM : 0 < M) {a : ℕ} : ((Nat.sub M (Nat.mod a M) : ℕ) : ZMod M) = -a := by
  show ((M - a % M : ℕ) : ZMod M) = -a
  rw [Nat.cast_sub (Nat.mod_lt _ hM).le, ZMod.natCast_self, ZMod.natCast_mod, zero_sub]

theorem code_value (hM : 0 < M) {v : ℕ → ℝ} (t : Shape) : t.Proper v → Coded M p t.parts (t.code M p) := by
  have unit : ((1 : ℕ) : ZMod M) = worth 128 (fun i => (coordinate M p i : ZMod M)) (Point.whole 1) := by rw [worth_whole]; simp
  have opposite : ∀ {x : Parts} {c : Code}, Coded M p x c → Coded M p ⟨shifted (0, -1) x.top, x.bottom, x.den⟩ ⟨Nat.sub M (Nat.mod c.top M), c.bottom, c.den⟩ := fun h =>
    ⟨by rw [code_opposite hM, worth_scaled, h.top]; push_cast; ring, h.bottom, h.den⟩
  induction t with
  | whole n => exact fun _ => ⟨by rw [parts, worth_whole, Int.cast_natCast]; rfl, unit, rfl⟩
  | part n => exact fun _ => ⟨unit, unit, rfl⟩
  | atom i => exact fun h => ⟨by rw [parts, worth_atom h.1]; rfl, unit, rfl⟩
  | neg a ih => exact fun h => opposite (ih h)
  | inv a ih =>
    intro h
    have k := ih h.1
    refine ⟨?_, k.top, rfl⟩
    show (((a.code M p).den * (a.code M p).bottom) % M : ℕ) = (_ : ZMod M)
    rw [ZMod.natCast_mod, Nat.cast_mul, k.bottom, parts, worth_scaled, Int.cast_natCast, k.den]
  | add a b iha ihb => exact fun h => (iha h.1).sum (ihb h.2)
  | sub a b iha ihb => exact fun h => (iha h.1).sum (opposite (ihb h.2))
  | mul a b iha ihb =>
    intro h
    have k := iha h.1
    have k' := ihb h.2
    refine ⟨?_, ?_, congrArg₂ (· * ·) k.den k'.den⟩
    · show (((a.code M p).top * (b.code M p).top) % M : ℕ) = (_ : ZMod M)
      rw [ZMod.natCast_mod, Nat.cast_mul, k.top, k'.top, parts, worth_joined]
    · show (((a.code M p).bottom * (b.code M p).bottom) % M : ℕ) = (_ : ZMod M)
      rw [ZMod.natCast_mod, Nat.cast_mul, k.bottom, k'.bottom, parts, worth_joined]
  | pow a n ih =>
    intro h
    have k := ih h
    refine ⟨?_, ?_, congrArg (· ^ n) k.den⟩
    · show (((a.code M p).top ^ n) % M : ℕ) = (_ : ZMod M)
      rw [ZMod.natCast_mod, Nat.cast_pow, k.top, parts, worth_raised]
    · show (((a.code M p).bottom ^ n) % M : ℕ) = (_ : ZMod M)
      rw [ZMod.natCast_mod, Nat.cast_pow, k.bottom, parts, worth_raised]
end

/-- The degrees that are read. -/
theorem small_of_digits {l v : ℕ} (hl : l ≤ 64) (h0 : v % 65536 ≤ 1) (h1 : v % 65536 ^ 65 < 65536 ^ (65 - l)) {m : ℕ → ℕ} (h : ∀ i, gather l m i ≤ digit v i) :
    Small l (v % 65536 ^ 65 / 65536) (v / 65536 ^ 65) m := by
  have low : ∀ i < 65, digit (v % 65536 ^ 65) i = digit v i := fun i hi => by
    unfold digit
    obtain ⟨k, hk⟩ : ∃ k, 65 = i + (k + 1) := ⟨64 - i, by omega⟩
    rw [hk, pow_add, Nat.mod_mul_right_div_self, pow_succ', Nat.mod_mul_right_mod]
  have high : ∀ i, digit (v / 65536 ^ 65) i = digit v (i + 65) := fun i => by
    unfold digit
    rw [Nat.div_div_eq_div_mul, ← pow_add, Nat.add_comm]
  refine ⟨(h 0).trans ((digit_zero v).le.trans h0), fun j hj => ?_, fun j hj => ?_, fun i hi => ?_⟩
  · rw [← digit_succ, low _ (by omega)]; exact h (j + 1)
  · rw [high]
    have := h (j + 65)
    rwa [show gather l m (j + 65) = m (l + (j + 64)) from rfl, show l + (j + 64) = 64 + (l + j) by omega] at this
  · have := h (i + 65 - l)
    rw [show i + 65 - l = (i + 64 - l) + 1 by omega, show gather l m (i + 64 - l + 1) = m (l + (i + 64 - l)) from rfl, show l + (i + 64 - l) = 64 + i by omega, ← low _ (by omega)] at this
    refine Nat.le_zero.1 (this.trans (le_of_eq ?_))
    unfold digit
    rw [Nat.div_eq_of_lt (h1.trans_le (Nat.pow_le_pow_right (by decide) (by omega))), Nat.zero_mod]

theorem nil_value {l : ℕ} {v : ℕ → ℝ} {t : Shape} (hv : ∀ i < 64, v (64 + i) = (v i)⁻¹) (p : t.Proper v) (h : t.nil l = true) : t.value v = 0 := by
  unfold nil at h
  obtain ⟨h, z⟩ := Bool.and_eq_true_iff.1 h
  obtain ⟨h, c3⟩ := Bool.and_eq_true_iff.1 h
  obtain ⟨h, c2⟩ := Bool.and_eq_true_iff.1 h
  obtain ⟨c0, c1⟩ := Bool.and_eq_true_iff.1 h
  have c0 : l ≤ 64 := Nat.le_of_ble_eq_true c0
  have c1 : (t.size l).high + (t.size l).low < 65536 := Nat.le_of_ble_eq_true c1
  have c2 : (t.size l).up % 65536 ≤ 1 := Nat.le_of_ble_eq_true c2
  have c3 : (t.size l).up % 65536 ^ 65 < 65536 ^ (65 - l) := Nat.le_of_ble_eq_true c3
  have f := (size_bounded l t c1).top
  have s := parts_value p
  have small : ∀ x ∈ t.parts.top, Small l ((t.size l).up % 65536 ^ 65 / 65536) ((t.size l).up / 65536 ^ 65) x.1 := fun x hx => small_of_digits c0 c2 c3 (f.within x hx)
  replace z : vanishes l ((t.size l).top + 2) ((t.size l).up % 65536 ^ 65 / 65536) ((t.size l).up / 65536 ^ 65) t = true := z
  generalize (t.size l).up % 65536 ^ 65 / 65536 = a at small z
  generalize (t.size l).up / 65536 ^ 65 = b at small z
  have f : norm t.parts.top + 2 ≤ (t.size l).top + 2 := Nat.add_le_add_right f.norm 2
  generalize (t.size l).top + 2 = B at f z
  set D := bounds l a b with hD
  set N := place D (65 - l) with hN
  have B0 : 0 < B := by omega
  have N0 : 1 ≤ N := place_le D (Nat.zero_le _)
  have split : 65 - l = (64 - l) + 1 := by omega
  have places : ∀ j, (l + 1) * place (both a b) j = place D (j + 1) := fun j => (place_succ D j).symm
  have total : last (64 - l) (B ^ (l + 1)) a b = B ^ N := by rw [last_value, ← pow_mul, places, hN, split]
  unfold vanishes at z
  replace z : (t.code (last (64 - l) (B ^ (l + 1)) a b - 1) (powers B l B (coordinates (64 - l) (B ^ (l + 1)) a b))).top % (last (64 - l) (B ^ (l + 1)) a b - 1) = 0 := Nat.eq_of_beq_eq_true z
  rw [total] at z
  obtain ⟨M, hM⟩ : ∃ M, M + 1 = B ^ N := ⟨B ^ N - 1, Nat.sub_add_cancel (Nat.pow_pos B0)⟩
  rw [← hM, Nat.add_sub_cancel] at z
  have M0 : 0 < M := by
    have : B ≤ M + 1 := by rw [hM]; simpa using Nat.pow_le_pow_right B0 N0
    omega
  set q := powers B l B (coordinates (64 - l) (B ^ (l + 1)) a b) with hq
  have one : (B : ZMod M) ^ N = 1 := by rw [← Nat.cast_pow, ← hM, Nat.cast_add, ZMod.natCast_self, zero_add, Nat.cast_one]
  have front : ∀ i < 64, coordinate M q i = look q i := fun i hi => by
    unfold coordinate
    rw [show Nat.blt i 64 = true from Nat.ble_eq_true_of_le hi]; rfl
  have back : ∀ i, coordinate M q (64 + i) = B ^ N / look q i := fun i => by
    unfold coordinate
    rw [show Nat.blt (64 + i) 64 = false from by cases e : Nat.blt (64 + i) 64; exacts [rfl, absurd (Nat.le_of_ble_eq_true e) (by omega)]]
    show (M + 1) / look q (64 + i - 64) = _
    rw [hM, Nat.add_sub_cancel_left]
  have group : ∀ i < l, look q i = B ^ (i + 1) := fun i hi => by rw [hq, look_powers, if_pos hi, pow_succ']
  have rest : ∀ j < 64 - l, both a b j ≠ 0 → look q (l + j) = B ^ place D (j + 1) := fun j hj e => by
    rw [hq, look_powers, if_neg (by omega), Nat.add_sub_cancel_left, look_value hj e, ← pow_mul, places]
  have zero : worth 128 (fun i => (coordinate M q i : ZMod M)) t.parts.top = 0 := by
    rw [← (code_value M0 t p).top, ← ZMod.natCast_mod, z, Nat.cast_zero]
  have top : worth 128 v t.parts.top = 0 := by
    refine zero_of_point (N := N) (S := lift l a b (64 - l)) (ι := fun m => index D (digitsOf l b m) (65 - l)) f (fun x hx => index_lt (small x hx).digits) hM (fun x hx => ?_) zero fun x hx y hy e =>
      same_product c0 (small x hx) (small y hy) hv (s.top x hx) (s.top y hy) (index_injective (small x hx).digits (small y hy).digits e)
    have := point_product (small x hx) (B : ZMod M) (ξ := fun i => (coordinate M q i : ZMod M)) (fun i hi => by dsimp only; rw [front i (by omega), group i hi, Nat.cast_pow])
      (fun j hj e => by dsimp only; rw [front _ (by omega), rest j hj e, Nat.cast_pow])
      (fun j hj e => by
        have w : place D (j + 1) ≤ N := place_le D (by omega)
        dsimp only
        rw [back, rest j hj e, Nat.pow_div w B0, Nat.cast_pow, ← pow_add, Nat.sub_add_cancel w, one]) (64 - l) le_rfl
    rw [Nat.add_sub_cancel' c0, ← product_pairs, ← split] at this
    exact this
  have := s.value
  rw [top] at this
  exact (mul_eq_zero.1 this).resolve_right (mul_ne_zero s.apart (Nat.cast_ne_zero.2 s.den))
#qsym_check_axioms nil_value
end Shape
end QSym.RealTerm
