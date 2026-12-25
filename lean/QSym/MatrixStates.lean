import QSym.AffineRecurrence
import QSym.Binding
import QSym.AxiomCheck
import QSym.Numeric

/-! A component of the powers of a matrix applied to a vector reads only the
states that it reaches: those of a set of states whose rows are 0 at all others
follow from the rows and the first values of this set alone. -/
namespace QSym.MatrixStates

variable {R : Type}

theorem head_of {α : Type} {n : ℕ} {x : Option α} {xs : Option (Fin n → α)} {f : Fin (n+1) → α}
    (h : Tensor.consValue x xs = some f) : x = some (f 0) := by
  cases x with
  | none => cases xs <;> simp [Tensor.consValue] at h
  | some x => cases xs with
    | none => simp [Tensor.consValue] at h
    | some xs => rw [← Option.some.inj h]; rfl

theorem rest_of {α : Type} {n : ℕ} {x : Option α} {xs : Option (Fin n → α)} {f : Fin (n+1) → α}
    (h : Tensor.consValue x xs = some f) : xs = some (fun i => f i.succ) := by
  cases x with
  | none => cases xs <;> simp [Tensor.consValue] at h
  | some x => cases xs with
    | none => simp [Tensor.consValue] at h
    | some xs => rw [← Option.some.inj h]; rfl

theorem cons_of {α : Type} {n : ℕ} {x : Option α} {xs : Option (Fin n → α)} {f : Fin (n+1) → α}
    (h0 : x = some (f 0)) (h : xs = some (fun i => f i.succ)) : Tensor.consValue x xs = some f := by
  subst h0 h
  exact congrArg some (funext fun i => Fin.cases rfl (fun _ => rfl) i)

theorem nil_of {α : Type} {f : Fin 0 → α} : (Tensor.nilValue : Option (Fin 0 → α)) = some f :=
  congrArg some (funext fun i => Fin.elim0 i)

/-- An entry that is there and 0. -/
theorem zero_of [Zero R] {x : Option R} {v z : R} (hz : z = 0) (h : x = some v) (h0 : x = some z) : v = 0 := by
  subst hz; exact Option.some.inj (h.symm.trans h0)

/-- And one whose number is computed to be 0. -/
theorem zero_real {x : Option ℝ} {v : ℝ} (h : x = some v) (h0 : x = some (Numeric.denote (s := .real) (0 : ℚ))) : v = 0 :=
  zero_of (z := Numeric.denote (s := .real) (0 : ℚ)) (by simp [Numeric.denote]) h h0
theorem zero_complex {x : Option ℂ} {v : ℂ} (h : x = some v) (h0 : x = some (Numeric.denote (s := .complex) ((0, 0) : ℚ × ℚ))) : v = 0 :=
  zero_of (z := Numeric.denote (s := .complex) ((0, 0) : ℚ × ℚ)) (by simp [Numeric.denote, Numeric.complex]) h h0

theorem restricted [CommSemiring R] {d e : ℕ} (a : Matrix (Fin d) (Fin d) R) (s : Fin e → Fin d) (hs : Function.Injective s)
    (h0 : ∀ i j, (∀ k, s k ≠ j) → a (s i) j = 0) (v : Fin d → R) (n : ℕ) (i : Fin e) :
    (a^n).mulVec v (s i) = ((a.submatrix s s)^n).mulVec (fun k => v (s k)) i := by
  induction n generalizing i with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, pow_succ', ← Matrix.mulVec_mulVec]
    show ∑ j, a (s i) j * (a^n).mulVec v j = ∑ k, a (s i) (s k) * ((a.submatrix s s)^n).mulVec (fun k => v (s k)) k
    simp only [← ih]
    refine (Fintype.sum_of_injective s hs _ _ ?_ (fun _ => rfl)).symm
    intro j hj
    rw [h0 i j (fun k hk => hj ⟨k, hk⟩), zero_mul]

/-- A component of the powers of a matrix applied to a vector by those of the
states of a set that holds this one and whose rows are 0 outside of it. -/
theorem reached [CommSemiring R] (add mul : Option R → Option R → Option R) (ha : add = Value.add) (hu : mul = Value.mul)
    (z o : R) (hz : z = 0) (ho : o = 1) {d e : ℕ} (s : Fin e → Fin d) (hs : Function.Injective s)
    {m : Option (Matrix (Fin d) (Fin d) R)} {x : Option (Fin d → R)} {m' : Option (Matrix (Fin e) (Fin e) R)} {x' : Option (Fin e → R)}
    (hm : m ≠ none) (hx : x ≠ none) (cells : ∀ a, m = some a → m' = some (fun i k => a (s i) (s k)))
    (zeros : ∀ a, m = some a → ∀ i j, (∀ k, s k ≠ j) → a (s i) j = 0) (starts : ∀ v, x = some v → x' = some (fun k => v (s k)))
    {i i' : Option ℕ} {k : Fin e} {l : ℕ} (hi : i = some l) (hl : l = (s k).val) (hk : i' = some k.val) (n : Option ℕ) :
    Tensor.getValue (Tensor.matvecValue add mul z d d (Tensor.matrixPowerValue add mul z o d m n) x) i =
      Tensor.getValue (Tensor.matvecValue add mul z e e (Tensor.matrixPowerValue add mul z o e m' n) x') i' := by
  subst ha hu hz ho hi hl hk
  obtain ⟨a, rfl⟩ := Option.ne_none_iff_exists'.mp hm
  obtain ⟨v, rfl⟩ := Option.ne_none_iff_exists'.mp hx
  rw [cells a rfl, starts v rfl]
  cases n with
  | none => rfl
  | some n =>
    rw [AffineRecurrence.power_some, AffineRecurrence.power_some, Tensor.matvecValue_some Value.add Value.mul (fun _ _ => rfl) (fun _ _ => rfl),
      Tensor.matvecValue_some Value.add Value.mul (fun _ _ => rfl) (fun _ _ => rfl)]
    simp only [Tensor.getValue, Option.some_bind, Fin.is_lt, dif_pos, Fin.eta]
    exact congrArg some (restricted a s hs (zeros a rfl) v n k)

#qsym_check_axioms reached

end QSym.MatrixStates
