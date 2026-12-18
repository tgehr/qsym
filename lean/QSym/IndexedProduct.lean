import QSym.RowConcat

/-!
An indexed product draws coordinate `i` after a prefix of length `i`.
The kernel at that coordinate may depend on external parameters and on the
index. Its law must be independent of the values in the prefix. All side
conditions concern visited indices, so a product of length zero never has to
evaluate a factor.
-/
noncomputable section
namespace QSym.Distribution.IndependentProduct

variable {S α β γ : Type}

/-- Identify a staged computation from its behavior at reachable lengths.
The buffer representation, terminal image and factor laws are arbitrary. -/
theorem staged_independent (n : ℕ) (d : ℕ → D α) (σ : List α → S) (v : List α → β)
    {seed : S → Option (D β)} {step : (S → Option (D β)) → S → Option (D β)}
    (finish : ∀ g (xs : List α), xs.length = n → step g (σ xs) = some (.dirac (v xs)))
    (advance : ∀ g (xs : List α), xs.length < n →
      step g (σ xs) = bind (d xs.length) (fun x => g (σ (xs ++ [x])))) :
    step^[n+1] seed (σ []) = independent n d v := by
  have aux (r : ℕ) (xs : List α) (h : xs.length + r = n) :
      step^[r+1] seed (σ xs) = extend d v r xs := by
    induction r generalizing xs with
    | zero => exact finish seed xs h
    | succ r ih =>
      rw [Function.iterate_succ_apply', advance _ _ (by omega), extend]
      exact congrArg (bind (d xs.length)) (funext fun _ => ih _ (by simp; omega))
  exact aux n [] (by simp)

/-- Project the tuple only at full length. This uses associativity of ordered
composition, without interchanging any sums or integrals. -/
theorem independent_bind (n : ℕ) (d : ℕ → D α) (v : List α → β) (w : List α → γ)
    (k : β → Option (D γ))
    (applied : ∀ xs : List α, xs.length = n → k (v xs) = some (.dirac (w xs))) :
    bindValue (independent n d v) (some k) = independent n d w := by
  have aux (r : ℕ) (xs : List α) (h : xs.length + r = n) :
      (extend d v r xs).bind (fun e => bind e k) = extend d w r xs := by
    induction r generalizing xs with
    | zero => exact applied xs h
    | succ r ih =>
      rw [extend, extend, Distribution.bind_assoc]
      exact congrArg (bind (d xs.length)) (funext fun _ => ih _ (by simp; omega))
  exact aux n [] (by simp)

theorem independent_mass (n : ℕ) (d : ℕ → D α) (v : List α → β)
    (unit : ∀ i < n, massValue (some (d i)) = some 1) :
    massValue (independent n d v) = some 1 := by
  have aux (r : ℕ) (xs : List α) (h : xs.length + r = n) :
      massValue (extend d v r xs) = some 1 := by
    induction r generalizing xs with
    | zero => rfl
    | succ r ih =>
      rw [extend, massValue, integrate_bind]
      refine Eq.trans ?_ (unit xs.length (by omega))
      exact congrArg (integrate (d xs.length)) (funext fun _ => ih _ (by simp; omega))
  exact aux n [] (by simp)

/-- Success markers represent a checked product with zero failure mass. -/
theorem independent_mark (n : ℕ) (d : ℕ → D α) (v : List α → β) :
    TotalEq (independent n d (fun xs => Presentation.dirac (v xs)))
      (withFailure (independent n d v) 0) := by
  intro t
  rw [withFailure, independent_bind n d v (fun xs => .dirac (v xs)) _ (by intros; rfl),
      integrate_addValue]
  let m := independent n d (fun xs => Presentation.dirac (v xs))
  change m.bind _ = Value.add (m.bind _) (some (0 * t .zero))
  cases m.bind (fun a => integrate a (fun x => some (t x))) <;> simp [Value.add]

section
variable (n : ℕ) (d : ℕ → D α) (v : List α → β) (w : List α → γ)
    {lhs : Option (D β)} {k : β → Option (D γ)}
    (draw : lhs = independent n d v)
    (applied : ∀ xs : List α, xs.length = n → k (v xs) = some (.dirac (w xs)))
    (unit : ∀ i < n, massValue (some (d i)) = some 1)

include draw applied in
theorem independent_raw_plain :
    TotalEq (bindValue lhs (some k)) (independent n d w) := by
  rw [draw, independent_bind n d v w k applied]
  intro t
  rfl

include draw applied unit in
theorem independent_normalized_plain :
    Normalized (bindValue lhs (some k)) (independent n d w) := by
  apply BinaryWalk.normalize (independent_raw_plain n d v w draw applied)
  rw [draw, independent_bind n d v w k applied]
  exact independent_mass n d w unit
end

section
variable (n : ℕ) (d : ℕ → D α) (v : List α → β) (w : List α → γ)
    {lhs : Option (D (D β))} {k : D β → Option (D (D γ))}
    (draw : lhs = independent n d (fun xs => Presentation.dirac (v xs)))
    (applied : ∀ xs : List α, xs.length = n →
      k (.dirac (v xs)) = some (.dirac (.dirac (w xs))))
    (unit : ∀ i < n, massValue (some (d i)) = some 1)

include draw applied in
theorem independent_image :
    bindValue lhs (some k) = independent n d (fun xs => Presentation.dirac (w xs)) := by
  rw [draw]
  exact independent_bind n d (fun xs => .dirac (v xs)) _ k applied

include draw applied in
theorem independent_raw :
    TotalEq (bindValue lhs (some k)) (withFailure (independent n d w) 0) := by
  rw [independent_image n d v w draw applied]
  exact independent_mark n d w

include draw applied unit in
theorem independent_normalized :
    Normalized (bindValue lhs (some k)) (withFailure (independent n d w) 0) := by
  apply BinaryWalk.normalize (independent_raw n d v w draw applied)
  rw [independent_image n d v w draw applied]
  exact independent_mass n d _ unit
end

#qsym_check_axioms staged_independent
#qsym_check_axioms independent_raw_plain
#qsym_check_axioms independent_normalized_plain
#qsym_check_axioms independent_raw
#qsym_check_axioms independent_normalized

abbrev coins (p : ℕ → ℝ) (i : ℕ) := two (1-p i) (p i) false true

theorem staged_indexed (n : ℕ) (p : ℕ → ℝ)
    {seed : Buffer → Option (D (D Row))}
    {step : (Buffer → Option (D (D Row))) → Buffer → Option (D (D Row))}
    (finish : ∀ g (xs : List Bool), xs.length = n →
      step g (buffer n xs) = some (.dirac (.dirac (row xs))))
    (advance : ∀ g (xs : List Bool), xs.length < n → step g (buffer n xs) =
      addValue (scaleValue (some (1-p xs.length)) (g (buffer n (xs ++ [false]))))
               (scaleValue (some (p xs.length)) (g (buffer n (xs ++ [true]))))) :
    step^[n+1] seed (buffer n []) =
      independent n (coins p) (fun xs => Presentation.dirac (row xs)) := by
  refine staged_independent n (coins p) (buffer n) _ finish ?_
  exact advance

section
variable (n : ℕ) (p : ℕ → ℝ) (v : List Bool → β)
    {lhs : Option (D (D Row))} {k : D Row → Option (D (D β))}
    (draw : lhs = independent n (coins p) (fun xs => Presentation.dirac (row xs)))
    (applied : ∀ xs : List Bool, xs.length = n →
      k (.dirac (row xs)) = some (.dirac (.dirac (v xs))))

include draw applied in
theorem indexed_raw :
    TotalEq (bindValue lhs (some k)) (withFailure (independent n (coins p) v) 0) :=
  independent_raw n (coins p) row v draw applied

include draw applied in
theorem indexed_normalized :
    Normalized (bindValue lhs (some k)) (withFailure (independent n (coins p) v) 0) := by
  refine independent_normalized n (coins p) row v draw applied ?_
  intro i _
  simp [massValue, coins, two, integrate, Value.add, Value.mul]
end

#qsym_check_axioms staged_indexed
#qsym_check_axioms indexed_raw
#qsym_check_axioms indexed_normalized

end QSym.Distribution.IndependentProduct
