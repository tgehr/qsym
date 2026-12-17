import QSym.CFiniteStride

/- Repeat each term of a linearly represented sequence k times. Block i
   carries the state floor((n+i)/k) steps into the original system.
   Blocks rotate on each tick. Only the wrapping block applies M. -/
namespace QSym.CFinite
variable {R : Type} [CommSemiring R]

def Sequence.dilate (s : Sequence R) (k : ℕ) : Sequence R :=
  ⟨k * s.size,
    fun i j =>
      if i.divNat.val + 1 < k then
        if j.divNat.val = i.divNat.val + 1 then (1 : Matrix (Fin s.size) (Fin s.size) R) i.modNat j.modNat else 0
      else if j.divNat.val = 0 then s.matrix i.modNat j.modNat else 0,
    fun i => s.initial i.modNat,
    fun i => if i.divNat.val = 0 then s.output i.modNat else 0⟩

theorem Sequence.dilate_state (s : Sequence R) (k n : ℕ) (hk : 0 < k) :
    (s.dilate k).state n = fun i : Fin (k * s.size) =>
      s.state ((n + i.divNat.val)/k) i.modNat := by
  induction n with
  | zero =>
    rw [state_zero]
    funext i
    rw [zero_add, Nat.div_eq_of_lt i.divNat.isLt, state_zero]
    rfl
  | succ n ih =>
    rw [state_succ, ih]
    funext i
    obtain ⟨⟨t,r⟩,rfl⟩ := (finProdFinEquiv (m := k) (n := s.size)).surjective i
    simp only [dilate, Matrix.mulVec, dotProduct, sum_product, product_div, product_mod]
    by_cases h : t.val + 1 < k
    · let u : Fin k := ⟨t.val+1,h⟩
      have eq : ∀ j : Fin k, j.val = t.val+1 ↔ j=u := by intro j; rw [Fin.ext_iff]
      simp [h, eq, Matrix.one_apply, u, show n+1+t.val = n+(t.val+1) by omega]
    · let z : Fin k := ⟨0,hk⟩
      have eq : ∀ j : Fin k, j.val = 0 ↔ j=z := by intro j; rw [Fin.ext_iff]
      have hn : (n+1+t.val)/k = n/k+1 := by
        rw [show n+1+t.val = n+k by omega, Nat.add_div_right _ hk]
      simp [h, eq, z, hn, state_succ, Matrix.mulVec, dotProduct]

theorem Sequence.dilate_value (s : Sequence R) (k n : ℕ) (hk : 0 < k) :
    (s.dilate k).value n = s.value (n/k) := by
  rw [value, dilate_state _ _ _ hk, value, dot_eq, dot_eq]
  let z : Fin k := ⟨0,hk⟩
  have eq : ∀ j : Fin k, j.val = 0 ↔ j=z := by intro j; rw [Fin.ext_iff]
  simp only [dilate, sum_product, product_div, product_mod]
  simp [eq, z]

#qsym_check_axioms Sequence.dilate_value

theorem divide (n k : ℕ) (hk : 0 < k) :
    Functions.divN.apply (some n) (some k) = some (n/k) := by
  simp [Functions.divN, Function2.apply, hk.ne']
  rfl

/-- The rational presentation of natural division is common under casts. -/
noncomputable def asRat (n : ℕ) := Functions.castZQ.apply (Functions.castNZ.apply (some n))
noncomputable def floorQ (x : Option ℚ) := Functions.floorN.apply (Functions.castQR.apply x)

theorem reciprocal (k : ℕ) (hk : 0 < k) {e : Option ℚ} (h : e = some (k : ℚ)) :
    Functions.invQ.apply e = some ((k : ℚ)⁻¹) := by
  simp [Function1.apply, Functions.invQ, h, hk.ne']

#qsym_check_axioms reciprocal

theorem divide_right (n k : ℕ) {e : Option ℚ} (h : e = some ((k : ℚ)⁻¹)) :
    floorQ (Functions.mulQ.apply (asRat n) e) = some (n/k) := by
  simp [h, asRat, floorQ, Function1.apply, Function2.apply, Functions.castNZ,
    Functions.castZQ, Functions.mulQ, Functions.castQR, Functions.floorN,
    ← div_eq_mul_inv, Nat.floor_div_eq_div]

theorem divide_left (n k : ℕ) {e : Option ℚ} (h : e = some ((k : ℚ)⁻¹)) :
    floorQ (Functions.mulQ.apply e (asRat n)) = some (n/k) := by
  rw [show Functions.mulQ.apply e (asRat n) = Functions.mulQ.apply (asRat n) e by
    rw [h]; simp [asRat, Functions.mulQ, Function2.apply, Function1.apply, Functions.castNZ,
      Functions.castZQ, mul_comm]]
  exact divide_right _ _ h

theorem at_index (s : Sequence R) (k n : ℕ) (hk : 0 < k) {e : Option ℕ}
    (he : e = some (n/k)) {v : Option R}
    (hv : ∀ j, e = some j → v = some (s.value j)) :
    v = some ((s.dilate k).value n) := by
  rw [Sequence.dilate_value _ _ _ hk]
  exact hv _ he

/-- Sample any realization after an affine change of index. In particular
    sampling a dilated sequence gives floor((r*n+c)/k) as a single index. -/
theorem at_progression (s : Sequence R) {n r c : ℕ} {e : Option ℕ}
    (he : AffineIndex n e r c) {v : Option R}
    (hv : ∀ i, e = some i → v = some (s.value i)) :
    v = some ((s.progression r c).value n) := by
  rw [Sequence.progression_value]
  exact hv _ he

#qsym_check_axioms at_progression

theorem geometric_at (op : Option R → Option ℕ → Option R)
    (hop : ∀ a n, op (some a) (some n) = some (a^n))
    (a : R) {v : Option R} (h : v=some a) {i : Option ℕ} (j : ℕ) (hi : i=some j) :
    op v i=some ((Sequence.geometric a).value j) := by
  rw [hi]
  exact geometric_eq op hop a j h

theorem coordinate_at (add mul : Option R → Option R → Option R)
    (ha : add=Value.add) (hm : mul=Value.mul) (z o : R) (hz : z=0) (ho : o=1)
    (d : ℕ) (m : Option (Matrix (Fin d) (Fin d) R)) (v : Option (Fin d → R))
    (M : Matrix (Fin d) (Fin d) R) (V : Fin d → R) (i : Fin d)
    (hmat : m=some M) (hv : v=some V) {e : Option ℕ} (n : ℕ) (he : e=some n) :
    Tensor.getValue (Tensor.matvecValue add mul z d d
      (Tensor.matrixPowerValue add mul z o d m e) v) (some i.val) =
      some ((Sequence.coordinate M V i).value n) := by
  rw [he]
  exact coordinate_eq add mul ha hm z o hz ho d m v M V i hmat hv n

#qsym_check_axioms divide_left
#qsym_check_axioms at_index
#qsym_check_axioms geometric_at
#qsym_check_axioms coordinate_at

/-- Periodically sample the first k terms. Only the finite table is retained
    after compiling the inner sequence, even when its matrix is larger. -/
def Sequence.cycle (s : Sequence R) (k : ℕ) : Sequence R :=
  ⟨k, fun i j => if j.val = (i.val + 1) % k then 1 else 0,
    fun i => dot s.output (advanceVector s.matrix s.initial i.val),
    fun i => if i.val = 0 then 1 else 0⟩

theorem Sequence.cycle_state (s : Sequence R) (k n : ℕ) (hk : 0 < k) :
    (s.cycle k).state n = fun i : Fin k => s.value ((n + i.val) % k) := by
  induction n with
  | zero =>
    rw [state_zero]
    funext i
    rw [zero_add, Nat.mod_eq_of_lt (show i.val < k from i.isLt)]
    simp only [cycle, advanceVector_eq, value, state]
  | succ n ih =>
    rw [state_succ, ih]
    funext i
    let u : Fin k := ⟨(i.val+1)%k, Nat.mod_lt _ hk⟩
    have eq : ∀ j : Fin k, j.val = (i.val+1)%k ↔ j = u := by intro j; rw [Fin.ext_iff]
    simp [cycle, Matrix.mulVec, dotProduct, eq, u, Nat.add_mod_mod,
      show n+1+i.val = n+(i.val+1) by omega]

theorem Sequence.cycle_value (s : Sequence R) (k n : ℕ) (hk : 0 < k) :
    (s.cycle k).value n = s.value (n%k) := by
  rw [value, cycle_state _ _ _ hk, dot_eq]
  let z : Fin k := ⟨0,hk⟩
  have eq : ∀ j : Fin k, j.val = 0 ↔ j = z := by intro j; rw [Fin.ext_iff]
  simp [cycle, eq, z]

theorem at_residue (s : Sequence R) (k n : ℕ) (hk : 0 < k) {e : Option ℕ}
    (he : e = some (n%k)) {v : Option R}
    (hv : ∀ j, e = some j → v = some (s.value j)) :
    v = some ((s.cycle k).value n) := by
  rw [Sequence.cycle_value _ _ _ hk]
  exact hv _ he

/-- Checked natural subtraction implements the same integer remainder when
    the subtrahend really is the largest multiple below the argument. -/
noncomputable def remainder (n : Option ℕ) (k : ℕ) :=
  Functions.subN.apply n (Functions.mulN.apply (Functions.divN.apply n (some k)) (some k))

theorem remainder_eq (n k : ℕ) (hk : 0 < k) :
    remainder (some n) k = some (n%k) := by
  rw [remainder, divide n k hk]
  simp [Function2.apply, Functions.subN, Functions.mulN,
    Nat.div_mul_le_self, Nat.mod_eq_sub_div_mul]

/-- The signed presentation keeps the subtraction in ℤ until the final cast. -/
noncomputable def floorRemainder (n : Option ℕ) (e : Option ℚ) (d : Option ℤ) :=
  let z := Functions.castNZ.apply n
  let q := Functions.floorR.apply (Functions.castQR.apply
    (Functions.mulQ.apply (Functions.castZQ.apply z) e))
  let diff := Functions.addZ.apply z (Functions.mulZ.apply (some (-1)) (Functions.mulZ.apply q d))
  floorQ (Functions.castZQ.apply diff)

theorem floorRemainder_eq (n k : ℕ) {e : Option ℚ} {d : Option ℤ}
    (he : e = some ((k : ℚ)⁻¹)) (hd : d = some (k : ℤ)) :
    floorRemainder (some n) e d = some (n%k) := by
  have hdiv : ⌊(n:ℝ) / (k:ℝ)⌋ = ((n/k:ℕ):ℤ) := by
    rw [← Int.natCast_floor_eq_floor (by positivity), Nat.floor_div_eq_div]
  have hmod : (n:ℤ) - ↑(n/k) * ↑k = ↑(n%k) := by
    rw [Nat.mod_eq_sub_div_mul, Nat.cast_sub (Nat.div_mul_le_self _ _), Nat.cast_mul]
  simp only [floorRemainder, he, hd, floorQ, Function1.apply, Function2.apply, Functions.castNZ,
    Functions.castZQ, Functions.castQR, Functions.floorR, Functions.floorN, Functions.mulQ,
    Functions.addZ, Functions.mulZ, Option.some_bind, if_true]
  have hcast := congrArg (fun z : ℤ => (z:ℝ)) hmod
  push_cast at hcast
  simp [← div_eq_mul_inv, ← sub_eq_add_neg]
  rw [hdiv]
  push_cast
  rw [hcast, ← Int.natCast_emod, Int.cast_natCast, Nat.floor_natCast]

#qsym_check_axioms at_residue
#qsym_check_axioms remainder_eq
#qsym_check_axioms floorRemainder_eq

end QSym.CFinite
