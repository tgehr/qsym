import QSym.MatrixStates

/-! A component of the powers of a matrix applied to a vector that no other
component reads is a recursion on its own values, with a summand in the others,
which do not depend on it. -/
namespace QSym.MatrixStages

variable {R : Type}

theorem term_of [Mul R] {mul : Option R → Option R → Option R} (hu : mul = Value.mul) {x y : Option R} {u v : R}
    (hx : x = some u) (hy : y = some v) : mul x y = some (u*v) := by subst hu hx hy; rfl

theorem sum_of [Add R] {add : Option R → Option R → Option R} (ha : add = Value.add) {x y : Option R} {u v : R}
    (hx : x = some u) (hy : y = some v) : add x y = some (u+v) := by subst ha hx hy; rfl

theorem get_of [CommSemiring R] {add mul : Option R → Option R → Option R} (ha : add = Value.add) (hu : mul = Value.mul)
    {z o : R} (hz : z = 0) (ho : o = 1) {d : ℕ} {m : Option (Matrix (Fin d) (Fin d) R)} {x : Option (Fin d → R)}
    {a : Matrix (Fin d) (Fin d) R} {v : Fin d → R} (hm : m = some a) (hx : x = some v) (n : ℕ) (j : Fin d) :
    Tensor.getValue (Tensor.matvecValue add mul z d d (Tensor.matrixPowerValue add mul z o d m (some n)) x) (some j.val) =
      some ((a^n).mulVec v j) := by
  subst ha hu hz ho hm hx
  rw [AffineRecurrence.power_some, Tensor.matvecValue_some Value.add Value.mul (fun _ _ => rfl) (fun _ _ => rfl)]
  simp only [Tensor.getValue, Option.some_bind, Fin.is_lt, dif_pos, Fin.eta]
  rfl

theorem zero_times [CommSemiring R] {x y : R} (h : x = 0) : x*y = 0 := by rw [h, zero_mul]

/-- The sum of the values at some indices, from the first one on. -/
def chain [Add R] {d : ℕ} (f : Fin d → R) : Fin d → List (Fin d) → R
  | j, [] => f j
  | j, k :: l => f j + chain f k l

theorem chain_sum [AddCommMonoid R] {d : ℕ} (f : Fin d → R) (j : Fin d) (l : List (Fin d)) (h : (j :: l).Nodup)
    (h0 : ∀ k, k ∉ j :: l → f k = 0) : chain f j l = ∑ k, f k := by
  have e : ∀ (l : List (Fin d)) (j : Fin d), chain f j l = ((j :: l).map f).sum := by
    intro l
    induction l with
    | nil => intro j; simp [chain]
    | cons k l ih => intro j; rw [chain, ih k]; simp
  rw [e, ← List.sum_toFinset f h]
  exact Finset.sum_subset (Finset.subset_univ _) (fun k _ hk => h0 k (fun hm => hk (List.mem_toFinset.mpr hm)))

theorem staged [CommSemiring R] (add mul : Option R → Option R → Option R) (ha : add = Value.add) (hu : mul = Value.mul)
    (z o : R) (hz : z = 0) (ho : o = 1) {d : ℕ} (i : Fin d) {m : Option (Matrix (Fin d) (Fin d) R)} {x : Option (Fin d → R)}
    (hm : m ≠ none) (hx : x ≠ none) {E : ℕ → Option R} {B : (ℕ → Option R) → ℕ → Option R} (unfold : some E = some (B E))
    {one : Option ℕ} (h1 : one = some 1) {s c : Option R} {F : Option ℕ → Option R}
    (rows : ∀ h k, B h k = Binding.conditionalValue (Value.not (Functions.nonzeroN.apply (some k))) s
      (add (mul c ((Functions.subN.apply (some k) one).bind h)) (F (Functions.subN.apply (some k) one))))
    (start : ∀ v, x = some v → s = some (v i))
    (row : ∀ a v, m = some a → x = some v → ∀ n, add (mul c (some ((a^n).mulVec v i))) (F (some n)) = some (∑ j, a i j * (a^n).mulVec v j))
    {I : Option ℕ} (hI : I = some i.val) (n : Option ℕ) :
    Tensor.getValue (Tensor.matvecValue add mul z d d (Tensor.matrixPowerValue add mul z o d m n) x) I =
      (some E).bind (fun f => n.bind f) := by
  subst h1 hI
  obtain ⟨a, rfl⟩ := Option.ne_none_iff_exists'.mp hm
  obtain ⟨v, rfl⟩ := Option.ne_none_iff_exists'.mp hx
  cases n with
  | none => rfl
  | some n =>
    rw [get_of ha hu hz ho rfl rfl n i]
    show _ = E n
    symm
    induction n with
    | zero =>
      rw [congrFun (Option.some.inj unfold) 0, rows, start v rfl]
      simp [Function1.apply, Functions.nonzeroN, Value.not, Binding.conditionalValue]
    | succ n ih =>
      have back : Functions.subN.apply (some (n+1)) (some 1) = some n := by simp [Function2.apply, Functions.subN]
      have test : Value.not (Functions.nonzeroN.apply (some (n+1))) = some false := by simp [Function1.apply, Functions.nonzeroN, Value.not]
      rw [congrFun (Option.some.inj unfold) (n+1), rows, back, test]
      show add (mul c (E n)) (F (some n)) = _
      rw [ih, row a v rfl rfl n, pow_succ', ← Matrix.mulVec_mulVec]
      rfl

#qsym_check_axioms staged

end QSym.MatrixStages
