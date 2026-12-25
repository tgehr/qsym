import QSym.EvidentTerm
import Mathlib.Data.ZMod.Basic

/-!
Expressions that are built from variables by the four operations are compared
by one computation with large natural numbers.

Such an expression is a quotient of two polynomials with integer coefficients.
Its numerator is zero if it is zero at one point, when the coordinates of
this point are powers of a number that is larger than the sum of the absolute
values of all coefficients, and the exponents tell the monomials apart: the
coefficients are the digits of the value then. The first pass over an
expression bounds the coefficients and the degree in each variable, and the
second one computes the numerator and the denominator at the point, modulo a
raised that is large enough for all digits.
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
theorem worth_cast {S : Type*} [CommRing S] (f : R →+* S) : ∀ P : Sums, worth n (fun i => f (v i)) P = f (worth n v P)
  | [] => (map_zero f).symm
  | x :: P => by rw [worth, worth, worth_cast f P, map_add, map_mul, map_intCast]; congr 2; simp [product, map_prod, map_pow]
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

/-- The degree in every variable is bounded. -/
def Within (P : Sums) (d : ℕ → ℕ) : Prop := ∀ x ∈ P, ∀ i, x.1 i ≤ d i

theorem Within.mono {P : Sums} {d e : ℕ → ℕ} (h : Within P d) (l : ∀ i, d i ≤ e i) : Within P e := fun x hx i => (h x hx i).trans (l i)
theorem Within.append {P Q : Sums} {d : ℕ → ℕ} (h : Within P d) (k : Within Q d) : Within (P ++ Q) d := fun x hx => (List.mem_append.1 hx).elim (h x) (k x)
theorem Within.joined {P Q : Sums} {d e : ℕ → ℕ} (h : Within P d) (k : Within Q e) : Within (joined P Q) (d + e) := by
  induction P with
  | nil => intro x hx; cases hx
  | cons y P ih =>
    refine Within.append (fun x hx i => ?_) (ih fun x hx => h x (List.mem_cons_of_mem _ hx))
    have : ∀ Q : Sums, Within Q e → ∀ x ∈ shifted y Q, x.1 i ≤ d i + e i := fun Q => by
      induction Q with
      | nil => intro _ x hx; cases hx
      | cons z Q ih =>
        intro k x hx
        rcases List.mem_cons.1 hx with rfl | hx
        · exact Nat.add_le_add (h y (List.mem_cons_self ..) i) (k z (List.mem_cons_self ..) i)
        · exact ih (fun x hx => k x (List.mem_cons_of_mem _ hx)) x hx
    exact this Q k x hx
theorem Within.whole (z : ℤ) (d : ℕ → ℕ) : Within (whole z) d := fun x hx i => by rw [List.mem_singleton.1 hx]; exact Nat.zero_le _
theorem Within.raised {P : Sums} {d : ℕ → ℕ} (h : Within P d) : ∀ n, Within (raised P n) (fun i => n * d i)
  | 0 => Within.whole _ _
  | n + 1 => ((Within.raised h n).joined h).mono fun i => by simp [Nat.succ_mul]

/-! The digits of the value. -/

/-- The exponent for a variable, where these are the degrees. -/
def place (D : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | i + 1 => place D i * (D i + 1)

/-- The number of a monomial. -/
def index (D m : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => index D m i + m i * place D i

theorem index_lt {D m : ℕ → ℕ} (h : ∀ i, m i ≤ D i) : ∀ n, index D m n < place D n
  | 0 => Nat.one_pos
  | n + 1 => by
    have := index_lt h n
    have := Nat.mul_le_mul_right (place D n) (h n)
    rw [index, place, Nat.mul_add, Nat.mul_one, Nat.mul_comm (place D n)]; omega

theorem index_injective {D m k : ℕ → ℕ} (hm : ∀ i, m i ≤ D i) (hk : ∀ i, k i ≤ D i) : ∀ {n : ℕ}, index D m n = index D k n → ∀ i < n, m i = k i
  | 0, _, i, hi => absurd hi (Nat.not_lt_zero i)
  | n + 1, e, i, hi => by
    have a := index_lt hm n
    have b := index_lt hk n
    have p : 0 < place D n := Nat.zero_lt_of_lt a
    simp only [index] at e
    have q : m n = k n := by
      have := congrArg (· / place D n) e
      simpa only [Nat.add_mul_div_right _ _ p, Nat.div_eq_of_lt a, Nat.div_eq_of_lt b, Nat.zero_add] using this
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with l | rfl
    · exact index_injective hm hk (Nat.add_right_cancel (q ▸ e)) i l
    · exact q

theorem product_point {R : Type*} [CommRing R] {D m : ℕ → ℕ} (hm : ∀ i, m i ≤ D i) (B : R) {ξ : ℕ → R} : ∀ n, (∀ i < n, D i ≠ 0 → ξ i = B ^ place D i) → ∏ i ∈ Finset.range n, ξ i ^ m i = B ^ index D m n
  | 0, _ => by rw [Finset.prod_range_zero, index, pow_zero]
  | n + 1, h => by
    rw [Finset.prod_range_succ, product_point hm B n fun i hi => h i (Nat.lt_succ_of_lt hi), index, pow_add]
    congr 1
    by_cases z : D n = 0
    · rw [show m n = 0 from Nat.le_zero.1 (z ▸ hm n), pow_zero, Nat.zero_mul, pow_zero]
    · rw [h n (Nat.lt_succ_self n) z, ← pow_mul, Nat.mul_comm]

/-- The sum of the coefficients of all products with this number. -/
def digitOf (n : ℕ) (D : ℕ → ℕ) (k : ℕ) : Sums → ℤ
  | [] => 0
  | x :: P => (if index D x.1 n = k then x.2 else 0) + digitOf n D k P

theorem digitOf_le (D : ℕ → ℕ) (k : ℕ) : ∀ P : Sums, (digitOf n D k P).natAbs ≤ norm P
  | [] => le_rfl
  | x :: P => by
    have := digitOf_le D k P
    unfold digitOf norm
    refine (Int.natAbs_add_le _ _).trans (Nat.add_le_add ?_ this)
    split <;> simp

theorem collected {R : Type*} [CommRing R] {D : ℕ → ℕ} (φ : ℕ → R) : ∀ {P : Sums}, Within P D →
    (P.map fun x => (x.2 : R) * φ (index D x.1 n)).sum = ∑ k ∈ Finset.range (place D n), (digitOf n D k P : R) * φ k
  | [], _ => by simp [digitOf]
  | x :: P, h => by
    rw [List.map_cons, List.sum_cons, collected φ fun y hy => h y (List.mem_cons_of_mem _ hy)]
    simp only [digitOf, Int.cast_add, add_mul, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single (index D x.1 n)]
    · rw [if_pos rfl]
    · intro k _ hk; rw [if_neg (Ne.symm hk), Int.cast_zero, zero_mul]
    · intro hk; exact absurd (Finset.mem_range.2 (index_lt (h x (List.mem_cons_self ..)) n)) hk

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

/-- A polynomial is zero everywhere if it is zero at this point, even modulo the first raised that no digit has. -/
theorem zero_of_point {P : Sums} {B : ℕ} {D : ℕ → ℕ} (hn : norm P < B) (hd : Within P D) {ξ : ℕ → ℤ} (hξ : ∀ i < n, D i ≠ 0 → ξ i = (B : ℤ) ^ place D i)
    (h : (B : ℤ) ^ place D n ∣ worth n ξ P) (v : ℕ → ℝ) : worth n v P = 0 := by
  have sums : ∀ {R : Type} [CommRing R] (w : ℕ → R) (P : Sums), worth n w P = (P.map fun x => (x.2 : R) * product n w x.1).sum := fun w P => by
    induction P with
    | nil => rfl
    | cons x P ih => rw [worth, ih, List.map_cons, List.sum_cons]
  have small : ∀ k, (digitOf n D k P).natAbs < B := fun k => (digitOf_le D k P).trans_lt hn
  have at_ : worth n ξ P = ∑ k ∈ Finset.range (place D n), digitOf n D k P * (B : ℤ) ^ k := by
    have := collected (n := n) (R := ℤ) (fun k => (B : ℤ) ^ k) hd
    simp only [Int.cast_id] at this
    rw [← this, sums ξ P]
    refine congrArg List.sum (List.map_congr_left fun x hx => ?_)
    rw [Int.cast_id, product, product_point (hd x hx) (B : ℤ) n hξ]
  have zero := digits_zero small (at_ ▸ h)
  classical
  let φ : ℕ → ℝ := fun k => if h : ∃ m : ℕ → ℕ, (∀ i, m i ≤ D i) ∧ index D m n = k then product n v h.choose else 0
  have hφ : ∀ m : ℕ → ℕ, (∀ i, m i ≤ D i) → φ (index D m n) = product n v m := fun m hm => by
    have e : ∃ k : ℕ → ℕ, (∀ i, k i ≤ D i) ∧ index D k n = index D m n := ⟨m, hm, rfl⟩
    simp only [φ, dif_pos e]
    exact Finset.prod_congr rfl fun i hi => by rw [index_injective e.choose_spec.1 hm e.choose_spec.2 i (Finset.mem_range.1 hi)]
  rw [sums v P, show (P.map fun x => (x.2 : ℝ) * product n v x.1) = P.map fun x => (x.2 : ℝ) * φ (index D x.1 n) from List.map_congr_left fun x hx => by rw [hφ _ (hd x hx)],
    collected φ hd]
  exact Finset.sum_eq_zero fun k hk => by rw [zero k (Finset.mem_range.1 hk), Int.cast_zero, zero_mul]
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

/-- The powers for the variables with these degrees, and the first one that is not needed. -/
def coordinates : ℕ → ℕ → ℕ → List ℕ
  | 0, _, _ => []
  | n + 1, x, v => match Nat.beq v 0 with
    | true => []
    | false => x :: coordinates n (Nat.pow x (Nat.succ (Nat.mod v 65536))) (Nat.div v 65536)
def last : ℕ → ℕ → ℕ → ℕ
  | 0, x, _ => x
  | n + 1, x, v => match Nat.beq v 0 with
    | true => x
    | false => last n (Nat.pow x (Nat.succ (Nat.mod v 65536))) (Nat.div v 65536)

def look : List ℕ → ℕ → ℕ
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: p, i + 1 => look p i

theorem place_succ (D : ℕ → ℕ) : ∀ i, place D (i + 1) = (D 0 + 1) * place (fun i => D (i + 1)) i
  | 0 => by simp [place]
  | i + 1 => by rw [place, place_succ D i, place, Nat.mul_assoc]

theorem place_none : ∀ i, place (digit 0) i = 1
  | 0 => rfl
  | i + 1 => by rw [place, place_none i, digit_none]

theorem look_value : ∀ {n x v i : ℕ}, i < n → digit v i ≠ 0 → look (coordinates n x v) i = x ^ place (digit v) i
  | 0, _, _, _, h, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, x, v, i, h, d => by
    have z : Nat.beq v 0 = false := by
      cases e : Nat.beq v 0
      · rfl
      · exact absurd (Nat.eq_of_beq_eq_true e ▸ digit_none i) d
    rw [coordinates, z]
    cases i with
    | zero => rw [look, place, pow_one]
    | succ i =>
      show look (coordinates n (x ^ (v % 65536 + 1)) (v / 65536)) i = _
      rw [look_value (Nat.lt_of_succ_lt_succ h) (by rwa [← digit_succ]), ← pow_mul, place_succ, digit_zero]
      congr 2; exact congrArg (place · i) (funext fun j => (digit_succ v j).symm)

theorem last_value : ∀ {n x v : ℕ}, last n x v = x ^ place (digit v) n
  | 0, x, v => by rw [last, place, pow_one]
  | n + 1, x, v => by
    rw [last]
    split
    · rename_i z; rw [Nat.eq_of_beq_eq_true z, place_none, pow_one]
    · show last n (x ^ (v % 65536 + 1)) (v / 65536) = _
      rw [last_value, ← pow_mul, place_succ, digit_zero]
      congr 2; exact congrArg (place · n) (funext fun j => (digit_succ v j).symm)

end Point

open Point

/-! The passes over an expression. -/

/-- Bounds for the numerator and the denominator: the sums of the absolute values of the coefficients, the degrees, and one number that is at least as large as each degree. -/
structure Size where
  top : ℕ
  bottom : ℕ
  up : ℕ
  down : ℕ
  high : ℕ
  low : ℕ

def Size.sum (x y : Size) : Size := ⟨Nat.add (Nat.mul x.top y.bottom) (Nat.mul y.top x.bottom), Nat.mul x.bottom y.bottom, Nat.lor (Nat.add x.up y.down) (Nat.add y.up x.down), Nat.add x.down y.down,
  Nat.add (Nat.add x.high y.low) (Nat.add y.high x.low), Nat.add x.low y.low⟩

def Term.size (t : Term) : Size := Term.rec (motive := fun _ => Size)
  (zero := ⟨0, 1, 0, 0, 0, 0⟩) (one := ⟨1, 1, 0, 0, 0, 0⟩) (nat := fun n => ⟨n, 1, 0, 0, 0, 0⟩) (int := fun z => ⟨z.natAbs, 1, 0, 0, 0, 0⟩) (rat := fun q => ⟨q.num.natAbs, q.den, 0, 0, 0, 0⟩)
  (atom := fun i => ⟨1, 1, Nat.pow 65536 i, 0, 1, 0⟩)
  (neg := fun _ x => x)
  (inv := fun _ x => ⟨x.bottom, x.top, x.down, x.up, x.low, x.high⟩)
  (add := fun _ _ x y => x.sum y)
  (sub := fun _ _ x y => x.sum y)
  (mul := fun _ _ x y => ⟨Nat.mul x.top y.top, Nat.mul x.bottom y.bottom, Nat.add x.up y.up, Nat.add x.down y.down, Nat.add x.high y.high, Nat.add x.low y.low⟩)
  (div := fun _ _ x y => ⟨Nat.mul x.top y.bottom, Nat.mul x.bottom y.top, Nat.add x.up y.down, Nat.add x.down y.up, Nat.add x.high y.low, Nat.add x.low y.high⟩)
  (pow := fun _ n x => ⟨Nat.pow x.top n, Nat.pow x.bottom n, Nat.mul n x.up, Nat.mul n x.down, Nat.mul n x.high, Nat.mul n x.low⟩)
  (fn := fun _ _ _ => ⟨0, 1, 0, 0, 0, 0⟩) t

/-- The numerator and the denominator at a point, modulo `M`. -/
structure Code where
  top : ℕ
  bottom : ℕ

def Term.code (M : ℕ) (p : List ℕ) (t : Term) : Code := Term.rec (motive := fun _ => Code)
  (zero := ⟨0, 1⟩) (one := ⟨1, 1⟩) (nat := fun n => ⟨n, 1⟩) (int := fun z => ⟨if z < 0 then Nat.mul (Nat.sub M 1) z.natAbs else z.natAbs, 1⟩)
  (rat := fun q => ⟨if q.num < 0 then Nat.mul (Nat.sub M 1) q.num.natAbs else q.num.natAbs, q.den⟩)
  (atom := fun i => ⟨look p i, 1⟩)
  (neg := fun _ x => ⟨Nat.mod (Nat.mul (Nat.sub M 1) x.top) M, x.bottom⟩)
  (inv := fun _ x => ⟨x.bottom, x.top⟩)
  (add := fun _ _ x y => ⟨Nat.mod (Nat.add (Nat.mul x.top y.bottom) (Nat.mul y.top x.bottom)) M, Nat.mod (Nat.mul x.bottom y.bottom) M⟩)
  (sub := fun _ _ x y => ⟨Nat.mod (Nat.add (Nat.mul x.top y.bottom) (Nat.mul (Nat.sub M 1) (Nat.mul y.top x.bottom))) M, Nat.mod (Nat.mul x.bottom y.bottom) M⟩)
  (mul := fun _ _ x y => ⟨Nat.mod (Nat.mul x.top y.top) M, Nat.mod (Nat.mul x.bottom y.bottom) M⟩)
  (div := fun _ _ x y => ⟨Nat.mod (Nat.mul x.top y.bottom) M, Nat.mod (Nat.mul x.bottom y.top) M⟩)
  (pow := fun _ n x => ⟨Nat.mod (Nat.pow x.top n) M, Nat.mod (Nat.pow x.bottom n) M⟩)
  (fn := fun _ _ _ => ⟨0, 1⟩) t

/-- Whether an expression without functions is zero, where its denominators are not. -/
def Term.nil (t : Term) : Bool :=
  Nat.blt (Nat.add t.size.high t.size.low) 65536 && Nat.blt t.size.up (Nat.pow 65536 32) &&
    Nat.beq (Nat.mod (t.code (last 32 (Nat.succ t.size.top) t.size.up) (coordinates 32 (Nat.succ t.size.top) t.size.up)).top (last 32 (Nat.succ t.size.top) t.size.up)) 0

/-! Why this is right. -/

/-- No denominator is zero, no function occurs, and the variables are not too many. -/
def Term.Proper (xs : List ℝ) : Term → Prop
  | .atom i => i < 32
  | .neg a | .pow a _ => a.Proper xs
  | .inv a => a.Proper xs ∧ a.denote xs ≠ 0
  | .add a b | .sub a b | .mul a b => a.Proper xs ∧ b.Proper xs
  | .div a b => a.Proper xs ∧ b.Proper xs ∧ b.denote xs ≠ 0
  | .fn _ _ => False
  | _ => True

/-- The numerator and the denominator as polynomials. -/
def Term.fraction : Term → Sums × Sums
  | .zero => ([], whole 1)
  | .one => (whole 1, whole 1)
  | .nat n => (whole n, whole 1)
  | .int z => (whole z, whole 1)
  | .rat q => (whole q.num, whole q.den)
  | .atom i => ([(fun j => if i = j then 1 else 0, 1)], whole 1)
  | .neg a => (shifted (0, -1) a.fraction.1, a.fraction.2)
  | .inv a => (a.fraction.2, a.fraction.1)
  | .add a b => (joined a.fraction.1 b.fraction.2 ++ joined b.fraction.1 a.fraction.2, joined a.fraction.2 b.fraction.2)
  | .sub a b => (joined a.fraction.1 b.fraction.2 ++ shifted (0, -1) (joined b.fraction.1 a.fraction.2), joined a.fraction.2 b.fraction.2)
  | .mul a b => (joined a.fraction.1 b.fraction.1, joined a.fraction.2 b.fraction.2)
  | .div a b => (joined a.fraction.1 b.fraction.2, joined a.fraction.2 b.fraction.1)
  | .pow a n => (raised a.fraction.1 n, raised a.fraction.2 n)
  | .fn _ _ => ([], whole 1)

theorem Point.worth_atom {R : Type*} [CommRing R] {n i : ℕ} (h : i < n) (v : ℕ → R) : worth n v [(fun j => if i = j then 1 else 0, 1)] = v i := by
  rw [worth, worth, Int.cast_one, one_mul, add_zero, product, Finset.prod_eq_single i]
  · dsimp only; rw [if_pos rfl, pow_one]
  · intro j _ hj; dsimp only; rw [if_neg (Ne.symm hj), pow_zero]
  · intro k; exact absurd (Finset.mem_range.2 h) k

theorem Point.worth_opposite {R : Type*} [CommRing R] {n : ℕ} (v : ℕ → R) (P : Sums) : worth n v (shifted (0, -1) P) = -worth n v P := by
  rw [worth_shifted]; simp [product_zero]

/-- An expression is the quotient. -/
theorem Term.fraction_value {xs : List ℝ} : ∀ {t : Term}, t.Proper xs →
    worth 32 (atomAt xs) t.fraction.2 ≠ 0 ∧ t.denote xs = worth 32 (atomAt xs) t.fraction.1 / worth 32 (atomAt xs) t.fraction.2
  | .zero, _ => by simp [fraction, worth_whole, worth, denote]
  | .one, _ => by simp [fraction, worth_whole, denote]
  | .nat n, _ => by simp [fraction, worth_whole, denote]
  | .int n, _ => by simp [fraction, worth_whole, denote]
  | .rat q, _ => by
    simp only [fraction, worth_whole, denote]
    exact ⟨by simp, by rw [Int.cast_natCast]; exact Rat.cast_def q⟩
  | .atom i, h => by rw [fraction, worth_atom h]; simp [worth_whole, denote]
  | .neg a, h => by
    obtain ⟨d, e⟩ := fraction_value (t := a) h
    refine ⟨d, ?_⟩
    show -a.denote xs = _
    simp only [fraction]; rw [worth_opposite, e, neg_div]
  | .inv a, h => by
    obtain ⟨d, e⟩ := fraction_value (t := a) h.1
    have n : worth 32 (atomAt xs) a.fraction.1 ≠ 0 := fun z => h.2 (by rw [e, z, zero_div])
    refine ⟨n, ?_⟩
    show (a.denote xs)⁻¹ = _
    rw [e, inv_div]; rfl
  | .add a b, h => by
    obtain ⟨d, e⟩ := fraction_value (t := a) h.1
    obtain ⟨d', e'⟩ := fraction_value (t := b) h.2
    simp only [fraction]
    refine ⟨by rw [worth_joined]; exact mul_ne_zero d d', ?_⟩
    show a.denote xs + b.denote xs = _
    rw [worth_append, worth_joined, worth_joined, worth_joined, e, e', div_add_div _ _ d d']; ring
  | .sub a b, h => by
    obtain ⟨d, e⟩ := fraction_value (t := a) h.1
    obtain ⟨d', e'⟩ := fraction_value (t := b) h.2
    simp only [fraction]
    refine ⟨by rw [worth_joined]; exact mul_ne_zero d d', ?_⟩
    show a.denote xs - b.denote xs = _
    rw [worth_append, worth_opposite, worth_joined, worth_joined, worth_joined, e, e', div_sub_div _ _ d d']; ring
  | .mul a b, h => by
    obtain ⟨d, e⟩ := fraction_value (t := a) h.1
    obtain ⟨d', e'⟩ := fraction_value (t := b) h.2
    simp only [fraction]
    refine ⟨by rw [worth_joined]; exact mul_ne_zero d d', ?_⟩
    show a.denote xs * b.denote xs = _
    rw [worth_joined, worth_joined, e, e', div_mul_div_comm]
  | .div a b, h => by
    obtain ⟨d, e⟩ := fraction_value (t := a) h.1
    obtain ⟨d', e'⟩ := fraction_value (t := b) h.2.1
    have n : worth 32 (atomAt xs) b.fraction.1 ≠ 0 := fun z => h.2.2 (by rw [e', z, zero_div])
    simp only [fraction]
    refine ⟨by rw [worth_joined]; exact mul_ne_zero d n, ?_⟩
    show a.denote xs / b.denote xs = _
    rw [worth_joined, worth_joined, e, e', div_div_div_eq]
  | .pow a n, h => by
    obtain ⟨d, e⟩ := fraction_value (t := a) h
    simp only [fraction]
    refine ⟨by rw [worth_raised]; exact pow_ne_zero n d, ?_⟩
    show a.denote xs ^ n = _
    rw [worth_raised, worth_raised, e, div_pow]
  | .fn _ _, h => h.elim

/-- The passes agree with the polynomials. -/
structure Point.Fits (P : Sums) (a v T : ℕ) : Prop where
  norm : norm P ≤ a
  within : Within P (digit v)
  small : ∀ i, digit v i ≤ T

theorem Point.Fits.joined {P Q : Sums} {a b v w T U : ℕ} (h : Fits P a v T) (k : Fits Q b w U) (l : T + U < 65536) : Fits (joined P Q) (Nat.mul a b) (Nat.add v w) (Nat.add T U) := by
  have d : ∀ i, digit (v + w) i = digit v i + digit w i := fun i => digit_add i fun j => (Nat.add_le_add (h.small j) (k.small j)).trans_lt l
  exact ⟨by rw [norm_joined]; exact Nat.mul_le_mul h.norm k.norm, (h.within.joined k.within).mono fun i => (d i).symm.le, fun i => (d i).le.trans (Nat.add_le_add (h.small i) (k.small i))⟩

theorem Point.Fits.add {P Q : Sums} {a b v w T U : ℕ} (h : Fits P a v T) (k : Fits Q b w U) : Fits (P ++ Q) (Nat.add a b) (Nat.lor v w) (Nat.add T U) := by
  have d : ∀ i, digit (Nat.lor v w) i = digit v i ||| digit w i := digit_or v w
  refine ⟨by rw [norm_append]; exact Nat.add_le_add h.norm k.norm, (h.within.mono fun i => ?_).append (k.within.mono fun i => ?_), fun i => ?_⟩
  · rw [d]; exact Nat.left_le_or
  · rw [d]; exact Nat.right_le_or
  · rw [d]; exact (or_le_add _ _).trans (Nat.add_le_add (h.small i) (k.small i))

theorem Point.Fits.raised {P : Sums} {a v T : ℕ} (h : Fits P a v T) (n : ℕ) (l : n * T < 65536) : Fits (raised P n) (Nat.pow a n) (Nat.mul n v) (Nat.mul n T) := by
  have d : ∀ i, digit (n * v) i = n * digit v i := digit_mul n fun j => (Nat.mul_le_mul_left n (h.small j)).trans_lt l
  exact ⟨by rw [norm_raised]; exact Nat.pow_le_pow_left h.norm n, (h.within.raised n).mono fun i => (d i).symm.le, fun i => (d i).le.trans (Nat.mul_le_mul_left n (h.small i))⟩

theorem Point.Fits.whole (z : ℤ) : Fits (whole z) z.natAbs 0 0 := ⟨le_rfl, Within.whole _ _, fun i => (digit_none i).le⟩

theorem Point.Fits.opposite {P : Sums} {a v T : ℕ} (h : Fits P a v T) : Fits (shifted (0, -1) P) a v T := by
  refine ⟨by rw [norm_shifted]; simpa using h.norm, ?_, h.small⟩
  have : ∀ Q : Sums, Within Q (digit v) → Within (shifted (0, -1) Q) (digit v) := fun Q => by
    induction Q with
    | nil => intro _ x hx; cases hx
    | cons y Q ih =>
      intro k x hx i
      rcases List.mem_cons.1 hx with rfl | hx
      · exact (Nat.zero_add _).le.trans (k y (List.mem_cons_self ..) i)
      · exact ih (fun x hx => k x (List.mem_cons_of_mem _ hx)) x hx i
  exact this P h.within

theorem Term.size_fits (t : Term) : t.size.high + t.size.low < 65536 → Fits t.fraction.1 t.size.top t.size.up t.size.high ∧ Fits t.fraction.2 t.size.bottom t.size.down t.size.low := by
  induction t with
  | zero => exact fun _ => ⟨⟨le_rfl, fun x hx => absurd hx List.not_mem_nil, fun i => (digit_none i).le⟩, Fits.whole 1⟩
  | one => exact fun _ => ⟨Fits.whole 1, Fits.whole 1⟩
  | nat n => exact fun _ => ⟨Fits.whole n, Fits.whole 1⟩
  | int n => exact fun _ => ⟨Fits.whole n, Fits.whole 1⟩
  | rat q => exact fun _ => ⟨Fits.whole q.num, Fits.whole q.den⟩
  | atom i =>
    refine fun _ => ⟨⟨le_rfl, fun x hx j => ?_, fun j => ?_⟩, Fits.whole 1⟩
    · rw [List.mem_singleton.1 hx]; exact (digit_unit i j).symm.le
    · refine (digit_unit i j).le.trans ?_
      show _ ≤ 1
      split <;> simp
  | neg a ih => exact fun h => ⟨(ih h).1.opposite, (ih h).2⟩
  | inv a ih => exact fun h => ⟨(ih ((Nat.add_comm _ _).trans_lt h)).2, (ih ((Nat.add_comm _ _).trans_lt h)).1⟩
  | add a b iha ihb =>
    intro h
    have h : (a.size.high + b.size.low) + (b.size.high + a.size.low) + (a.size.low + b.size.low) < 65536 := h
    obtain ⟨a1, a2⟩ := iha (by omega)
    obtain ⟨b1, b2⟩ := ihb (by omega)
    have l1 : a.size.high + b.size.low < 65536 := by omega
    have l2 : b.size.high + a.size.low < 65536 := by omega
    have l3 : a.size.low + b.size.low < 65536 := by omega
    exact ⟨(a1.joined b2 l1).add (b1.joined a2 l2), a2.joined b2 l3⟩
  | sub a b iha ihb =>
    intro h
    have h : (a.size.high + b.size.low) + (b.size.high + a.size.low) + (a.size.low + b.size.low) < 65536 := h
    obtain ⟨a1, a2⟩ := iha (by omega)
    obtain ⟨b1, b2⟩ := ihb (by omega)
    have l1 : a.size.high + b.size.low < 65536 := by omega
    have l2 : b.size.high + a.size.low < 65536 := by omega
    have l3 : a.size.low + b.size.low < 65536 := by omega
    exact ⟨(a1.joined b2 l1).add (b1.joined a2 l2).opposite, a2.joined b2 l3⟩
  | mul a b iha ihb =>
    intro h
    have h : (a.size.high + b.size.high) + (a.size.low + b.size.low) < 65536 := h
    obtain ⟨a1, a2⟩ := iha (by omega)
    obtain ⟨b1, b2⟩ := ihb (by omega)
    have l1 : a.size.high + b.size.high < 65536 := by omega
    have l2 : a.size.low + b.size.low < 65536 := by omega
    exact ⟨a1.joined b1 l1, a2.joined b2 l2⟩
  | div a b iha ihb =>
    intro h
    have h : (a.size.high + b.size.low) + (a.size.low + b.size.high) < 65536 := h
    obtain ⟨a1, a2⟩ := iha (by omega)
    obtain ⟨b1, b2⟩ := ihb (by omega)
    have l1 : a.size.high + b.size.low < 65536 := by omega
    have l2 : a.size.low + b.size.high < 65536 := by omega
    exact ⟨a1.joined b2 l1, a2.joined b1 l2⟩
  | pow a n ih =>
    intro h
    have h : n * a.size.high + n * a.size.low < 65536 := h
    cases n with
    | zero =>
      refine ⟨⟨le_rfl, Within.whole _ _, fun i => ?_⟩, ⟨le_rfl, Within.whole _ _, fun i => ?_⟩⟩
      · exact (show digit (0 * _) i ≤ 0 * _ by rw [Nat.zero_mul, digit_none]; exact Nat.zero_le _)
      · exact (show digit (0 * _) i ≤ 0 * _ by rw [Nat.zero_mul, digit_none]; exact Nat.zero_le _)
    | succ n =>
      have l : a.size.high + a.size.low < 65536 := by
        have := Nat.mul_le_mul_right (a.size.high + a.size.low) (Nat.succ_pos n)
        rw [Nat.one_mul] at this
        exact this.trans_lt ((Nat.mul_add _ _ _).trans_lt h)
      have l1 : (n + 1) * a.size.high < 65536 := by omega
      have l2 : (n + 1) * a.size.low < 65536 := by omega
      exact ⟨(ih l).1.raised _ l1, (ih l).2.raised _ l2⟩
  | fn f a _ => exact fun _ => ⟨⟨Nat.zero_le _, fun x hx => absurd hx List.not_mem_nil, fun i => (digit_none i).le⟩, Fits.whole 1⟩

/-- The variables are not too many. -/
theorem Term.code_value {M : ℕ} (hM : 0 < M) (p : List ℕ) {xs : List ℝ} (t : Term) : t.Proper xs →
    ((t.code M p).top : ZMod M) = worth 32 (fun i => (look p i : ZMod M)) t.fraction.1 ∧ ((t.code M p).bottom : ZMod M) = worth 32 (fun i => (look p i : ZMod M)) t.fraction.2 := by
  have minus : ((Nat.sub M 1 : ℕ) : ZMod M) = -1 := by
    show ((M - 1 : ℕ) : ZMod M) = -1
    rw [Nat.cast_sub hM, ZMod.natCast_self, Nat.cast_one, zero_sub]
  have signed : ∀ z : ℤ, ((if z < 0 then Nat.mul (Nat.sub M 1) z.natAbs else z.natAbs : ℕ) : ZMod M) = z := fun z => by
    split_ifs with h
    · show ((Nat.sub M 1 * z.natAbs : ℕ) : ZMod M) = z
      rw [Nat.cast_mul, minus, neg_one_mul, ← Int.cast_natCast, Int.natCast_natAbs, abs_of_neg h, Int.cast_neg, neg_neg]
    · rw [← Int.cast_natCast, Int.natCast_natAbs, abs_of_nonneg (not_lt.1 h)]
  have unit : ((1 : ℕ) : ZMod M) = worth 32 (fun i => (look p i : ZMod M)) (whole 1) := by rw [worth_whole]; simp
  induction t with
  | zero => exact fun _ => ⟨Nat.cast_zero, unit⟩
  | one => exact fun _ => ⟨unit, unit⟩
  | nat n => exact fun _ => ⟨by rw [fraction, worth_whole, Int.cast_natCast]; rfl, unit⟩
  | int n => exact fun _ => ⟨by rw [fraction, worth_whole]; exact signed n, unit⟩
  | rat q => exact fun _ => ⟨by rw [fraction, worth_whole]; exact signed q.num, by rw [fraction, worth_whole, Int.cast_natCast]; rfl⟩
  | atom i => exact fun h => ⟨by rw [fraction, worth_atom h]; rfl, unit⟩
  | neg a ih =>
    intro h
    refine ⟨?_, (ih h).2⟩
    show ((Nat.sub M 1 * (a.code M p).top % M : ℕ) : ZMod M) = _
    rw [ZMod.natCast_mod, Nat.cast_mul, minus, neg_one_mul, (ih h).1]; exact (worth_opposite _ _).symm
  | inv a ih => exact fun h => ⟨(ih h.1).2, (ih h.1).1⟩
  | add a b iha ihb =>
    intro h
    refine ⟨?_, ?_⟩
    · show (((a.code M p).top * (b.code M p).bottom + (b.code M p).top * (a.code M p).bottom) % M : ℕ) = (_ : ZMod M)
      rw [ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, (iha h.1).1, (iha h.1).2, (ihb h.2).1, (ihb h.2).2, fraction, worth_append, worth_joined, worth_joined]
    · show (((a.code M p).bottom * (b.code M p).bottom) % M : ℕ) = (_ : ZMod M)
      rw [ZMod.natCast_mod, Nat.cast_mul, (iha h.1).2, (ihb h.2).2, fraction, worth_joined]
  | sub a b iha ihb =>
    intro h
    refine ⟨?_, ?_⟩
    · show (((a.code M p).top * (b.code M p).bottom + Nat.sub M 1 * ((b.code M p).top * (a.code M p).bottom)) % M : ℕ) = (_ : ZMod M)
      rw [ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, minus, neg_one_mul, (iha h.1).1, (iha h.1).2, (ihb h.2).1, (ihb h.2).2, fraction, worth_append, worth_opposite, worth_joined, worth_joined]
    · show (((a.code M p).bottom * (b.code M p).bottom) % M : ℕ) = (_ : ZMod M)
      rw [ZMod.natCast_mod, Nat.cast_mul, (iha h.1).2, (ihb h.2).2, fraction, worth_joined]
  | mul a b iha ihb =>
    intro h
    refine ⟨?_, ?_⟩
    · show (((a.code M p).top * (b.code M p).top) % M : ℕ) = (_ : ZMod M)
      rw [ZMod.natCast_mod, Nat.cast_mul, (iha h.1).1, (ihb h.2).1, fraction, worth_joined]
    · show (((a.code M p).bottom * (b.code M p).bottom) % M : ℕ) = (_ : ZMod M)
      rw [ZMod.natCast_mod, Nat.cast_mul, (iha h.1).2, (ihb h.2).2, fraction, worth_joined]
  | div a b iha ihb =>
    intro h
    refine ⟨?_, ?_⟩
    · show (((a.code M p).top * (b.code M p).bottom) % M : ℕ) = (_ : ZMod M)
      rw [ZMod.natCast_mod, Nat.cast_mul, (iha h.1).1, (ihb h.2.1).2, fraction, worth_joined]
    · show (((a.code M p).bottom * (b.code M p).top) % M : ℕ) = (_ : ZMod M)
      rw [ZMod.natCast_mod, Nat.cast_mul, (iha h.1).2, (ihb h.2.1).1, fraction, worth_joined]
  | pow a n ih =>
    intro h
    refine ⟨?_, ?_⟩
    · show (((a.code M p).top ^ n) % M : ℕ) = (_ : ZMod M)
      rw [ZMod.natCast_mod, Nat.cast_pow, (ih h).1, fraction, worth_raised]
    · show (((a.code M p).bottom ^ n) % M : ℕ) = (_ : ZMod M)
      rw [ZMod.natCast_mod, Nat.cast_pow, (ih h).2, fraction, worth_raised]
  | fn f a _ => exact fun h => h.elim

theorem Term.nil_value {xs : List ℝ} {t : Term} (p : t.Proper xs) (h : t.nil = true) : t.denote xs = 0 := by
  unfold Term.nil at h
  obtain ⟨h, z⟩ := Bool.and_eq_true_iff.1 h
  obtain ⟨c, u⟩ := Bool.and_eq_true_iff.1 h
  have c : t.size.high + t.size.low < 65536 := Nat.le_of_ble_eq_true c
  have u : t.size.up < 65536 ^ 32 := Nat.le_of_ble_eq_true u
  obtain ⟨f, -⟩ := t.size_fits c
  set B := Nat.succ t.size.top with hB
  set M := last 32 B t.size.up with hM
  have M0 : 0 < M := by rw [hM, last_value]; exact Nat.pow_pos (Nat.succ_pos _)
  have k : ((t.code M (coordinates 32 B t.size.up)).top : ZMod M) = 0 := by
    rw [← ZMod.natCast_mod, show (t.code M (coordinates 32 B t.size.up)).top % M = 0 from Nat.eq_of_beq_eq_true z, Nat.cast_zero]
  rw [(t.code_value M0 _ p).1] at k
  have cast : worth 32 (fun i => (look (coordinates 32 B t.size.up) i : ZMod M)) t.fraction.1 = ((worth 32 (fun i => (look (coordinates 32 B t.size.up) i : ℤ)) t.fraction.1 : ℤ) : ZMod M) := by
    have := worth_cast 32 (fun i => (look (coordinates 32 B t.size.up) i : ℤ)) (Int.castRingHom (ZMod M)) t.fraction.1
    simpa using this
  rw [cast, ZMod.intCast_zmod_eq_zero_iff_dvd, hM, last_value, Nat.cast_pow] at k
  rw [(Term.fraction_value p).2, zero_of_point (Nat.lt_succ_of_le f.norm) f.within (fun i hi hd => by rw [look_value hi hd, Nat.cast_pow]) k, zero_div]
#qsym_check_axioms Term.nil_value

end QSym.RealTerm
