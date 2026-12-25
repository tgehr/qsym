import QSym.OrderArithmetic

/-! A polynomial in a natural whose coefficients in the binomials of it are
naturals takes naturals as values, and one whose coefficients are integers
takes integers: such a polynomial is its own floor, and a quotient of naturals
that is one needs no floor. -/
namespace QSym.Value
open OrderArithmetic Functions

namespace WholeValues
theorem castNZ_some (m : ℕ) : castNZ.apply (some m) = some (m : ℤ) := by simp [castNZ, Function1.apply]
theorem castZQ_some (m : ℤ) : castZQ.apply (some m) = some (m : ℚ) := by simp [castZQ, Function1.apply]
theorem castQR_some (x : ℚ) : castQR.apply (some x) = some (x : ℝ) := by simp [castQR, Function1.apply]
theorem floorN_some (x : ℝ) : floorN.apply (some x) = some ⌊x⌋₊ := by simp [floorN, Function1.apply]
theorem floorR_some (x : ℝ) : floorR.apply (some x) = some ⌊x⌋ := by simp [floorR, Function1.apply]
theorem equal_of {x y : ℝ} {u v : Option ℝ} (h : Refines (not (nonzero (add u (mul (some (((-1) : Int) : ℝ)) v)))) (some true))
    (hu : u = some x) (hv : v = some y) : x = y := by
  subst hu hv; rw [mul_some, add_some] at h
  have h := zero_of h
  push_cast at h; linarith

/-- The binomials of a natural as polynomials in it. -/
theorem choose_next (n k : ℕ) : ((n.choose (k+1) : ℕ) : ℝ) * (k+1) = n.choose k * (n - k) := by
  rcases le_or_lt k n with h | h
  · have e : ((n.choose (k+1) * (k+1) : ℕ) : ℝ) = (n.choose k * (n - k) : ℕ) := by rw [Nat.choose_succ_right_eq]
    push_cast [Nat.cast_sub h] at e; exact e
  · simp [Nat.choose_eq_zero_of_lt h, Nat.choose_eq_zero_of_lt (Nat.lt_succ_of_lt h)]
theorem choose2 (n : ℕ) : ((n.choose 2 : ℕ) : ℝ) = 1 / 2 * (n * (n - 1)) := by
  have h := choose_next n 1; rw [Nat.choose_one_right] at h; push_cast at h; linarith
theorem choose3 (n : ℕ) : ((n.choose 3 : ℕ) : ℝ) = 1 / 6 * (n * (n - 1) * (n - 2)) := by
  have h := choose_next n 2; rw [choose2] at h; push_cast at h; linarith
theorem choose4 (n : ℕ) : ((n.choose 4 : ℕ) : ℝ) = 1 / 24 * (n * (n - 1) * (n - 2) * (n - 3)) := by
  have h := choose_next n 3; rw [choose3] at h; push_cast at h; linarith
theorem choose5 (n : ℕ) : ((n.choose 5 : ℕ) : ℝ) = 1 / 120 * (n * (n - 1) * (n - 2) * (n - 3) * (n - 4)) := by
  have h := choose_next n 4; rw [choose4] at h; push_cast at h; linarith
end WholeValues
open WholeValues

theorem refines_rational_whole_natural (q : Option ℚ) (n : Option ℕ) (a : Option ℕ) (b : Option ℕ) (c : Option ℕ) (d : Option ℕ) (g : Option ℕ) (h : Option ℕ)
    (hp0 : Refines (not (nonzero (add (castQR.apply q) (mul (some (((-1) : Int) : ℝ)) (add (castQR.apply (castZQ.apply (castNZ.apply a))) (mul (castQR.apply (castZQ.apply (castNZ.apply n))) (add (castQR.apply (castZQ.apply (castNZ.apply b))) (mul (add (castQR.apply (castZQ.apply (castNZ.apply n))) (mul (some (((-1) : Int) : ℝ)) (some (((1) : Int) : ℝ)))) (add (mul (some ((((1) : ℚ) / (2) : ℚ) : ℝ)) (castQR.apply (castZQ.apply (castNZ.apply c)))) (mul (add (castQR.apply (castZQ.apply (castNZ.apply n))) (mul (some (((-1) : Int) : ℝ)) (some (((2) : Int) : ℝ)))) (add (mul (some ((((1) : ℚ) / (6) : ℚ) : ℝ)) (castQR.apply (castZQ.apply (castNZ.apply d)))) (mul (add (castQR.apply (castZQ.apply (castNZ.apply n))) (mul (some (((-1) : Int) : ℝ)) (some (((3) : Int) : ℝ)))) (add (mul (some ((((1) : ℚ) / (24) : ℚ) : ℝ)) (castQR.apply (castZQ.apply (castNZ.apply g)))) (mul (add (castQR.apply (castZQ.apply (castNZ.apply n))) (mul (some (((-1) : Int) : ℝ)) (some (((4) : Int) : ℝ)))) (mul (some ((((1) : ℚ) / (120) : ℚ) : ℝ)) (castQR.apply (castZQ.apply (castNZ.apply h)))))))))))))))))) (some true))
    (hp1 : Defined n)
    (hp2 : Defined a)
    (hp3 : Defined b)
    (hp4 : Defined c)
    (hp5 : Defined d)
    (hp6 : Defined g)
    (hp7 : Defined h) :
    Refines (castZQ.apply (castNZ.apply (floorN.apply (castQR.apply q)))) q := by
  obtain ⟨n, rfl⟩ := hp1; obtain ⟨a, rfl⟩ := hp2; obtain ⟨b, rfl⟩ := hp3; obtain ⟨c, rfl⟩ := hp4; obtain ⟨d, rfl⟩ := hp5; obtain ⟨g, rfl⟩ := hp6; obtain ⟨h, rfl⟩ := hp7
  rcases q with _ | q
  · exact missing _
  have e := equal_of hp0 (castQR_some q) (by simp only [castNZ_some, castZQ_some, castQR_some, mul_some, add_some]; rfl)
  have e : (q : ℝ) = ((a + b * n + c * n.choose 2 + d * n.choose 3 + g * n.choose 4 + h * n.choose 5 : ℕ) : ℝ) := by rw [e]; push_cast; rw [choose2, choose3, choose4, choose5]; ring
  have e : q = ((a + b * n + c * n.choose 2 + d * n.choose 3 + g * n.choose 4 + h * n.choose 5 : ℕ) : ℚ) := by exact_mod_cast e
  subst e
  rw [castQR_some, Rat.cast_natCast, floorN_some, Nat.floor_natCast, castNZ_some, castZQ_some, Int.cast_natCast]; exact refines_refl _

theorem refines_rational_whole_quotient (m : Option ℕ) (k : Option ℕ) (n : Option ℕ) (a : Option ℕ) (b : Option ℕ) (c : Option ℕ) (d : Option ℕ) (g : Option ℕ) (h : Option ℕ)
    (hp0 : Refines (not (nonzero (add (mul (castQR.apply (castZQ.apply (castNZ.apply m))) (inv (castQR.apply (castZQ.apply (castNZ.apply k))))) (mul (some (((-1) : Int) : ℝ)) (add (castQR.apply (castZQ.apply (castNZ.apply a))) (mul (castQR.apply (castZQ.apply (castNZ.apply n))) (add (castQR.apply (castZQ.apply (castNZ.apply b))) (mul (add (castQR.apply (castZQ.apply (castNZ.apply n))) (mul (some (((-1) : Int) : ℝ)) (some (((1) : Int) : ℝ)))) (add (mul (some ((((1) : ℚ) / (2) : ℚ) : ℝ)) (castQR.apply (castZQ.apply (castNZ.apply c)))) (mul (add (castQR.apply (castZQ.apply (castNZ.apply n))) (mul (some (((-1) : Int) : ℝ)) (some (((2) : Int) : ℝ)))) (add (mul (some ((((1) : ℚ) / (6) : ℚ) : ℝ)) (castQR.apply (castZQ.apply (castNZ.apply d)))) (mul (add (castQR.apply (castZQ.apply (castNZ.apply n))) (mul (some (((-1) : Int) : ℝ)) (some (((3) : Int) : ℝ)))) (add (mul (some ((((1) : ℚ) / (24) : ℚ) : ℝ)) (castQR.apply (castZQ.apply (castNZ.apply g)))) (mul (add (castQR.apply (castZQ.apply (castNZ.apply n))) (mul (some (((-1) : Int) : ℝ)) (some (((4) : Int) : ℝ)))) (mul (some ((((1) : ℚ) / (120) : ℚ) : ℝ)) (castQR.apply (castZQ.apply (castNZ.apply h)))))))))))))))))) (some true))
    (hp1 : Defined n)
    (hp2 : Defined a)
    (hp3 : Defined b)
    (hp4 : Defined c)
    (hp5 : Defined d)
    (hp6 : Defined g)
    (hp7 : Defined h) :
    Refines (castZQ.apply (castNZ.apply (divN.apply m k))) (mulQ.apply (castZQ.apply (castNZ.apply m)) (invQ.apply (castZQ.apply (castNZ.apply k)))) := by
  obtain ⟨n, rfl⟩ := hp1; obtain ⟨a, rfl⟩ := hp2; obtain ⟨b, rfl⟩ := hp3; obtain ⟨c, rfl⟩ := hp4; obtain ⟨d, rfl⟩ := hp5; obtain ⟨g, rfl⟩ := hp6; obtain ⟨h, rfl⟩ := hp7
  rcases m with _ | m
  · exact missing _
  rcases k with _ | k
  · exact missing _
  by_cases hk : k = 0
  · subst hk
    have z : divN.apply (some m) (some 0) = none := by simp [divN, Function2.apply]
    rw [z]; exact missing _
  have hq : ((k : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hk
  have i : inv (castQR.apply (castZQ.apply (castNZ.apply (some k)))) = some ((k : ℕ) : ℝ)⁻¹ := by
    rw [castNZ_some, castZQ_some, castQR_some, Int.cast_natCast, Rat.cast_natCast]; simp [inv, hk]
  have e := equal_of hp0 (by rw [i]; simp only [castNZ_some, castZQ_some, castQR_some, mul_some]; rfl) (by simp only [castNZ_some, castZQ_some, castQR_some, mul_some, add_some]; rfl)
  have e : (((m : ℤ) : ℚ) : ℝ) * (k : ℝ)⁻¹ = ((a + b * n + c * n.choose 2 + d * n.choose 3 + g * n.choose 4 + h * n.choose 5 : ℕ) : ℝ) := by rw [e]; push_cast; rw [choose2, choose3, choose4, choose5]; ring
  have w : m = (a + b * n + c * n.choose 2 + d * n.choose 3 + g * n.choose 4 + h * n.choose 5 : ℕ) * k := by
    have e := congrArg (fun x : ℝ => x * k) e; simp only [mul_assoc, inv_mul_cancel₀ hq, mul_one] at e; exact_mod_cast e
  have v : divN.apply (some m) (some k) = some (a + b * n + c * n.choose 2 + d * n.choose 3 + g * n.choose 4 + h * n.choose 5 : ℕ) := by
    have d : m / k = (a + b * n + c * n.choose 2 + d * n.choose 3 + g * n.choose 4 + h * n.choose 5 : ℕ) := by rw [w]; exact Nat.mul_div_cancel _ (Nat.pos_of_ne_zero hk)
    simp only [divN, Function2.apply]; exact (if_pos hk).trans (congrArg some d)
  have hz : ((k : ℕ) : ℚ) ≠ 0 := by exact_mod_cast hk
  have j : invQ.apply (some ((k : ℕ) : ℚ)) = some ((k : ℕ) : ℚ)⁻¹ := by simp [invQ, Function1.apply, hk]
  have p (x y : ℚ) : mulQ.apply (some x) (some y) = some (x * y) := by simp [mulQ, Function2.apply]
  rw [v]; simp only [castNZ_some, castZQ_some, Int.cast_natCast, j, p]
  refine refines_of_eq (congrArg some ?_); rw [w]; push_cast; rw [mul_assoc, mul_inv_cancel₀ hz, mul_one]

theorem refines_rational_whole_integer (q : Option ℚ) (n : Option ℕ) (a : Option ℤ) (b : Option ℤ) (c : Option ℤ) (d : Option ℤ) (g : Option ℤ) (h : Option ℤ)
    (hp0 : Refines (not (nonzero (add (castQR.apply q) (mul (some (((-1) : Int) : ℝ)) (add (castQR.apply (castZQ.apply a)) (mul (castQR.apply (castZQ.apply (castNZ.apply n))) (add (castQR.apply (castZQ.apply b)) (mul (add (castQR.apply (castZQ.apply (castNZ.apply n))) (mul (some (((-1) : Int) : ℝ)) (some (((1) : Int) : ℝ)))) (add (mul (some ((((1) : ℚ) / (2) : ℚ) : ℝ)) (castQR.apply (castZQ.apply c))) (mul (add (castQR.apply (castZQ.apply (castNZ.apply n))) (mul (some (((-1) : Int) : ℝ)) (some (((2) : Int) : ℝ)))) (add (mul (some ((((1) : ℚ) / (6) : ℚ) : ℝ)) (castQR.apply (castZQ.apply d))) (mul (add (castQR.apply (castZQ.apply (castNZ.apply n))) (mul (some (((-1) : Int) : ℝ)) (some (((3) : Int) : ℝ)))) (add (mul (some ((((1) : ℚ) / (24) : ℚ) : ℝ)) (castQR.apply (castZQ.apply g))) (mul (add (castQR.apply (castZQ.apply (castNZ.apply n))) (mul (some (((-1) : Int) : ℝ)) (some (((4) : Int) : ℝ)))) (mul (some ((((1) : ℚ) / (120) : ℚ) : ℝ)) (castQR.apply (castZQ.apply h))))))))))))))))) (some true))
    (hp1 : Defined n)
    (hp2 : Defined a)
    (hp3 : Defined b)
    (hp4 : Defined c)
    (hp5 : Defined d)
    (hp6 : Defined g)
    (hp7 : Defined h) :
    Refines (castZQ.apply (floorR.apply (castQR.apply q))) q := by
  obtain ⟨n, rfl⟩ := hp1; obtain ⟨a, rfl⟩ := hp2; obtain ⟨b, rfl⟩ := hp3; obtain ⟨c, rfl⟩ := hp4; obtain ⟨d, rfl⟩ := hp5; obtain ⟨g, rfl⟩ := hp6; obtain ⟨h, rfl⟩ := hp7
  rcases q with _ | q
  · exact missing _
  have e := equal_of hp0 (castQR_some q) (by simp only [castNZ_some, castZQ_some, castQR_some, mul_some, add_some]; rfl)
  have e : (q : ℝ) = ((a + b * n + c * n.choose 2 + d * n.choose 3 + g * n.choose 4 + h * n.choose 5 : ℤ) : ℝ) := by rw [e]; push_cast; rw [choose2, choose3, choose4, choose5]; ring
  have e : q = ((a + b * n + c * n.choose 2 + d * n.choose 3 + g * n.choose 4 + h * n.choose 5 : ℤ) : ℚ) := by exact_mod_cast e
  subst e
  rw [castQR_some, Rat.cast_intCast, floorR_some, Int.floor_intCast, castZQ_some]; exact refines_refl _

theorem refines_real_whole_natural (x : Option ℝ) (n : Option ℕ) (a : Option ℕ) (b : Option ℕ) (c : Option ℕ) (d : Option ℕ) (g : Option ℕ) (h : Option ℕ)
    (hp0 : Refines (not (nonzero (add x (mul (some (((-1) : Int) : ℝ)) (add (castQR.apply (castZQ.apply (castNZ.apply a))) (mul (castQR.apply (castZQ.apply (castNZ.apply n))) (add (castQR.apply (castZQ.apply (castNZ.apply b))) (mul (add (castQR.apply (castZQ.apply (castNZ.apply n))) (mul (some (((-1) : Int) : ℝ)) (some (((1) : Int) : ℝ)))) (add (mul (some ((((1) : ℚ) / (2) : ℚ) : ℝ)) (castQR.apply (castZQ.apply (castNZ.apply c)))) (mul (add (castQR.apply (castZQ.apply (castNZ.apply n))) (mul (some (((-1) : Int) : ℝ)) (some (((2) : Int) : ℝ)))) (add (mul (some ((((1) : ℚ) / (6) : ℚ) : ℝ)) (castQR.apply (castZQ.apply (castNZ.apply d)))) (mul (add (castQR.apply (castZQ.apply (castNZ.apply n))) (mul (some (((-1) : Int) : ℝ)) (some (((3) : Int) : ℝ)))) (add (mul (some ((((1) : ℚ) / (24) : ℚ) : ℝ)) (castQR.apply (castZQ.apply (castNZ.apply g)))) (mul (add (castQR.apply (castZQ.apply (castNZ.apply n))) (mul (some (((-1) : Int) : ℝ)) (some (((4) : Int) : ℝ)))) (mul (some ((((1) : ℚ) / (120) : ℚ) : ℝ)) (castQR.apply (castZQ.apply (castNZ.apply h)))))))))))))))))) (some true))
    (hp1 : Defined n)
    (hp2 : Defined a)
    (hp3 : Defined b)
    (hp4 : Defined c)
    (hp5 : Defined d)
    (hp6 : Defined g)
    (hp7 : Defined h) :
    Refines (castQR.apply (castZQ.apply (castNZ.apply (floorN.apply x)))) x := by
  obtain ⟨n, rfl⟩ := hp1; obtain ⟨a, rfl⟩ := hp2; obtain ⟨b, rfl⟩ := hp3; obtain ⟨c, rfl⟩ := hp4; obtain ⟨d, rfl⟩ := hp5; obtain ⟨g, rfl⟩ := hp6; obtain ⟨h, rfl⟩ := hp7
  rcases x with _ | x
  · exact missing _
  have e := equal_of hp0 rfl (by simp only [castNZ_some, castZQ_some, castQR_some, mul_some, add_some]; rfl)
  have e : x = ((a + b * n + c * n.choose 2 + d * n.choose 3 + g * n.choose 4 + h * n.choose 5 : ℕ) : ℝ) := by rw [e]; push_cast; rw [choose2, choose3, choose4, choose5]; ring
  subst e
  rw [floorN_some, Nat.floor_natCast, castNZ_some, castZQ_some, castQR_some, Int.cast_natCast, Rat.cast_natCast]; exact refines_refl _

theorem refines_real_whole_integer (x : Option ℝ) (n : Option ℕ) (a : Option ℤ) (b : Option ℤ) (c : Option ℤ) (d : Option ℤ) (g : Option ℤ) (h : Option ℤ)
    (hp0 : Refines (not (nonzero (add x (mul (some (((-1) : Int) : ℝ)) (add (castQR.apply (castZQ.apply a)) (mul (castQR.apply (castZQ.apply (castNZ.apply n))) (add (castQR.apply (castZQ.apply b)) (mul (add (castQR.apply (castZQ.apply (castNZ.apply n))) (mul (some (((-1) : Int) : ℝ)) (some (((1) : Int) : ℝ)))) (add (mul (some ((((1) : ℚ) / (2) : ℚ) : ℝ)) (castQR.apply (castZQ.apply c))) (mul (add (castQR.apply (castZQ.apply (castNZ.apply n))) (mul (some (((-1) : Int) : ℝ)) (some (((2) : Int) : ℝ)))) (add (mul (some ((((1) : ℚ) / (6) : ℚ) : ℝ)) (castQR.apply (castZQ.apply d))) (mul (add (castQR.apply (castZQ.apply (castNZ.apply n))) (mul (some (((-1) : Int) : ℝ)) (some (((3) : Int) : ℝ)))) (add (mul (some ((((1) : ℚ) / (24) : ℚ) : ℝ)) (castQR.apply (castZQ.apply g))) (mul (add (castQR.apply (castZQ.apply (castNZ.apply n))) (mul (some (((-1) : Int) : ℝ)) (some (((4) : Int) : ℝ)))) (mul (some ((((1) : ℚ) / (120) : ℚ) : ℝ)) (castQR.apply (castZQ.apply h))))))))))))))))) (some true))
    (hp1 : Defined n)
    (hp2 : Defined a)
    (hp3 : Defined b)
    (hp4 : Defined c)
    (hp5 : Defined d)
    (hp6 : Defined g)
    (hp7 : Defined h) :
    Refines (castQR.apply (castZQ.apply (floorR.apply x))) x := by
  obtain ⟨n, rfl⟩ := hp1; obtain ⟨a, rfl⟩ := hp2; obtain ⟨b, rfl⟩ := hp3; obtain ⟨c, rfl⟩ := hp4; obtain ⟨d, rfl⟩ := hp5; obtain ⟨g, rfl⟩ := hp6; obtain ⟨h, rfl⟩ := hp7
  rcases x with _ | x
  · exact missing _
  have e := equal_of hp0 rfl (by simp only [castNZ_some, castZQ_some, castQR_some, mul_some, add_some]; rfl)
  have e : x = ((a + b * n + c * n.choose 2 + d * n.choose 3 + g * n.choose 4 + h * n.choose 5 : ℤ) : ℝ) := by rw [e]; push_cast; rw [choose2, choose3, choose4, choose5]; ring
  subst e
  rw [floorR_some, Int.floor_intCast, castZQ_some, castQR_some, Rat.cast_intCast]; exact refines_refl _

end QSym.Value
