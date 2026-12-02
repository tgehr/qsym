import QSym.RefinementBase

/-!
The Gamma function as the rules state it: it has no zeros, so where it is
defined it is not zero, and one step of its functional equation takes it down
by one, at the cast of a natural number plus an offset above one or at any
value above one. The statements are those of the fact `real_gamma_nonzero`,
the rule `real_gamma_shift` and the lemma `real_gamma_step`, as the rule
compiler writes them. At a positive literal, or at the cast of a natural
number plus one, it is defined, which identities of fractions take as an
opaque atom.
-/

namespace QSym.Value

/-- The Gamma function has no zeros: where it is defined it is not zero. -/
theorem refines_gamma_nonzero (v_x : Option (Ty.denote .real)) :
    Refines (nonzero (Functions.gammaR.apply v_x)) (some true) := by
  classical
  intro v hv
  cases v_x with
  | none => simp [Function1.apply, nonzero] at hv
  | some x =>
    by_cases hd : ∀ n : ℕ, x ≠ -(n : ℝ)
    · have he : Functions.gammaR.apply (some x) = some (Real.Gamma x) := by
        simp [Function1.apply, Functions.gammaR, hd]
      rw [he] at hv
      simp only [nonzero, Option.map_some', Option.some.injEq] at hv
      rw [← hv]
      simp [Real.Gamma_ne_zero hd]
    · have he : Functions.gammaR.apply (some x) = none := by
        simp [Function1.apply, Functions.gammaR, hd]
      rw [he] at hv
      simp [nonzero] at hv

private theorem gamma_some {v : ℝ} (h : 0 < v) :
    Functions.gammaR.apply (some v) = some (Real.Gamma v) := by
  classical
  have hd : ∀ n : ℕ, v ≠ -(n : ℝ) := fun n hn => by
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  simp [Function1.apply, Functions.gammaR, hd]

private theorem cast_some (n : ℕ) :
    Functions.castQR.apply (Functions.castZQ.apply (Functions.castNZ.apply (some n))) =
      some ((n : ℝ)) := by
  simp [Function1.apply, Functions.castQR, Functions.castZQ, Functions.castNZ]

/-- One step of the functional equation of Gamma at the cast of a natural
number plus an offset above one: `Γ(n+q) = (n+q-1)·Γ(n+q-1)`. The statement
is that of the rule `real_gamma_shift`, as the rule compiler writes it. -/
theorem refines_gamma_shift (v_n : Option (Ty.denote .natural)) (v_q : Option (Ty.denote .real))
    (hp0 : Refines (lt (some (((1) : Int) : ℝ)) v_q) (some true))
    (hp1 : Refines (le v_q (some (((16) : Int) : ℝ))) (some true)) :
    Refines (Functions.gammaR.apply (add (Functions.castQR.apply (Functions.castZQ.apply (Functions.castNZ.apply v_n))) v_q)) (mul (add (add (Functions.castQR.apply (Functions.castZQ.apply (Functions.castNZ.apply v_n))) v_q) (mul (some (((-1) : Int) : ℝ)) (some (((1) : Int) : ℝ)))) (Functions.gammaR.apply (add (add (Functions.castQR.apply (Functions.castZQ.apply (Functions.castNZ.apply v_n))) v_q) (mul (some (((-1) : Int) : ℝ)) (some (((1) : Int) : ℝ)))))) := by
  intro v hv
  cases v_n with
  | none => simp [Function1.apply, add] at hv
  | some n =>
    cases v_q with
    | none => simp [Function1.apply, add] at hv
    | some q =>
      have hq : 1 < q := by
        have := hp0 _ rfl
        simpa [lt] using this
      have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have hw : (n : ℝ) + q + (((-1) : Int) : ℝ) * (((1) : Int) : ℝ) = (n : ℝ) + q - 1 := by
        push_cast; ring
      have h1 : 0 < (n : ℝ) + q + (((-1) : Int) : ℝ) * (((1) : Int) : ℝ) := by rw [hw]; linarith
      have h0 : 0 < (n : ℝ) + q := by linarith
      rw [cast_some] at hv ⊢
      simp only [add, mul] at hv ⊢
      rw [gamma_some h0] at hv
      rw [gamma_some h1]
      rw [← hv]
      have e : (n : ℝ) + q = ((n : ℝ) + q + (((-1) : Int) : ℝ) * (((1) : Int) : ℝ)) + 1 := by
        rw [hw]; ring
      rw [e, Real.Gamma_add_one (ne_of_gt h1)]
      rw [← e]

private theorem gamma_defined_shift (n : ℕ) (q : ℝ) (hq : 0 < q) :
    Defined (Functions.gammaR.apply (some ((n : ℝ) + q))) := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  exact ⟨_, gamma_some (by linarith)⟩

/-- The Gamma function at a positive literal, or at the cast of a natural
number plus a positive literal either way round, is defined: an opaque atom of
identities of fractions. The sign of the literal, an integer or a fraction, is
a decidable fact, so certificates state it without tactics. -/
theorem gamma_defined_int (z : ℤ) (hz : 0 < z) : Defined (Functions.gammaR.apply (some (z : ℝ))) :=
  ⟨_, gamma_some (Int.cast_pos.mpr hz)⟩

theorem gamma_defined_rat (q : ℚ) (hq : 0 < q) : Defined (Functions.gammaR.apply (some (q : ℝ))) :=
  ⟨_, gamma_some (Rat.cast_pos.mpr hq)⟩

theorem gamma_defined_cast_add_int (n : ℕ) (z : ℤ) (hz : 0 < z) :
    Defined (Functions.gammaR.apply (add (Functions.castQR.apply (Functions.castZQ.apply (Functions.castNZ.apply (some n)))) (some (z : ℝ)))) := by
  rw [cast_some]; exact gamma_defined_shift n _ (Int.cast_pos.mpr hz)

theorem gamma_defined_cast_add_rat (n : ℕ) (q : ℚ) (hq : 0 < q) :
    Defined (Functions.gammaR.apply (add (Functions.castQR.apply (Functions.castZQ.apply (Functions.castNZ.apply (some n)))) (some (q : ℝ)))) := by
  rw [cast_some]; exact gamma_defined_shift n _ (Rat.cast_pos.mpr hq)

theorem gamma_defined_add_cast_int (n : ℕ) (z : ℤ) (hz : 0 < z) :
    Defined (Functions.gammaR.apply (add (some (z : ℝ)) (Functions.castQR.apply (Functions.castZQ.apply (Functions.castNZ.apply (some n)))))) := by
  rw [cast_some, show add (some (z : ℝ)) (some (n : ℝ)) = some ((n : ℝ) + z) from by simp [add, add_comm]]
  exact gamma_defined_shift n _ (Int.cast_pos.mpr hz)

theorem gamma_defined_add_cast_rat (n : ℕ) (q : ℚ) (hq : 0 < q) :
    Defined (Functions.gammaR.apply (add (some (q : ℝ)) (Functions.castQR.apply (Functions.castZQ.apply (Functions.castNZ.apply (some n)))))) := by
  rw [cast_some, show add (some (q : ℝ)) (some (n : ℝ)) = some ((n : ℝ) + q) from by simp [add, add_comm]]
  exact gamma_defined_shift n _ (Rat.cast_pos.mpr hq)

/-- One step of the functional equation of Gamma at a value above one:
`Γ(x) = y·Γ(y)` where `x = y+1` and `y > 0` is defined. The statement is that of the
rule `real_gamma_step`, as the rule compiler writes it. -/
theorem refines_gamma_step (v_x : Option (Ty.denote .real)) (v_y : Option (Ty.denote .real))
    (hp0 : Refines (not (nonzero (add v_x (mul (some (((-1) : Int) : ℝ)) (add v_y (some (((1) : Int) : ℝ))))))) (some true))
    (hp1 : Refines (lt (some (((0) : Int) : ℝ)) v_y) (some true))
    (hp2 : Defined v_y) :
    Refines (Functions.gammaR.apply v_x) (mul v_y (Functions.gammaR.apply v_y)) := by
  intro v hv
  obtain ⟨y, rfl⟩ := hp2
  cases v_x with
  | none => simp [Function1.apply] at hv
  | some x =>
    have hy : 0 < y := by
      have := hp1 _ rfl
      simpa [lt] using this
    have hxy : x = y + 1 := by
      have := hp0 _ rfl
      simp [not, nonzero, add, mul] at this
      linarith
    subst hxy
    rw [gamma_some (by linarith)] at hv
    rw [← hv, gamma_some hy]
    simp only [mul]
    rw [Real.Gamma_add_one (ne_of_gt hy)]

end QSym.Value
