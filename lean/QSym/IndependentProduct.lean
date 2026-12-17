import QSym.BinaryWalk

/-! Independent finite products. The list records the sampled coordinates in
order. Neither the number of factors nor the individual component laws have
to be known when the product is formed. -/
noncomputable section
namespace QSym.Distribution.IndependentProduct

variable {α β S : Type}

/-- Evaluate the remaining independent factors starting after a prefix. -/
def extend (d : ℕ → D α) (v : List α → β) : ℕ → List α → Option (D β)
  | 0, xs => some (.dirac (v xs))
  | r+1, xs => bind (d xs.length) (fun x => extend d v r (xs ++ [x]))

/-- The image of an indexed product under a total function on its tuple. -/
def independent (n : ℕ) (d : ℕ → D α) (v : List α → β) : Option (D β) :=
  extend d v n []

def two (q p : ℝ) (a b : α) : D α :=
  .add (.scale q (.dirac a)) (.scale p (.dirac b))

def product (n : ℕ) (q p : ℝ) (a b : α) (v : List α → β) : Option (D β) :=
  independent n (fun _ => two q p a b) v

/-- A binary factor has an explicitly defined presentation at every prefix. -/
def tree (q p : ℝ) (a b : α) (v : List α → β) : ℕ → List α → D β
  | 0, xs => .dirac (v xs)
  | r+1, xs => .add (.scale q (tree q p a b v r (xs ++ [a])))
                     (.scale p (tree q p a b v r (xs ++ [b])))

theorem extend_two (q p : ℝ) (a b : α) (v : List α → β) (r : ℕ) (xs : List α) :
    extend (fun _ => two q p a b) v r xs = some (tree q p a b v r xs) := by
  induction r generalizing xs with
  | zero => rfl
  | succ r ih =>
    change addValue (scaleValue (some q) (extend (fun _ => two q p a b) v r (xs ++ [a])))
      (scaleValue (some p) (extend (fun _ => two q p a b) v r (xs ++ [b]))) = _
    rw [ih, ih]
    rfl

theorem product_eq (n : ℕ) (q p : ℝ) (a b : α) (v : List α → β) :
    product n q p a b v = some (tree q p a b v n []) :=
  extend_two q p a b v n []

theorem tree_mass (q p : ℝ) (a b : α) (v : List α → β) (sum : q+p = 1)
    (r : ℕ) (xs : List α) :
    integrate (tree q p a b v r xs) (fun _ => some 1) = some 1 := by
  induction r generalizing xs with
  | zero => rfl
  | succ r ih => simp [tree, integrate, ih, Value.add, Value.mul, sum]

/-- A continuation need only succeed on lists of the final length. -/
theorem tree_bind {γ : Type} (n : ℕ) (q p : ℝ) (a b : α) (v : List α → β)
    (w : List α → γ) (k : β → Option (D γ))
    (applied : ∀ xs : List α, xs.length = n → k (v xs) = some (.dirac (w xs)))
    (r : ℕ) (xs : List α) (len : xs.length + r = n) :
    bind (tree q p a b v r xs) k = some (tree q p a b w r xs) := by
  induction r generalizing xs with
  | zero => exact applied xs len
  | succ r ih =>
    simp only [tree, bind]
    rw [ih (xs ++ [a]) (by simp; omega), ih (xs ++ [b]) (by simp; omega)]
    rfl

theorem mark_eq (n : ℕ) (q p : ℝ) (a b : α) (v : List α → β) :
    TotalEq (some (tree q p a b (fun ys => Presentation.dirac (v ys)) n []))
      (withFailure (product n q p a b v) 0) := by
  intro t
  rw [product_eq, withFailure]
  change _ = (addValue (bind _ _) _).bind _
  rw [tree_bind n q p a b v (fun ys => Presentation.dirac (v ys)) _ (by intros; rfl) n []
      (by simp), integrate_addValue]
  change integrate _ _ = Value.add (integrate _ _) (some (0 * t .zero))
  cases integrate (tree q p a b (fun ys => Presentation.dirac (v ys)) n []) (fun x => some (t x)) <;>
    simp [Value.add]

section
variable (n : ℕ) (q p : ℝ) (a b : α) (σ : List α → S) (v : List α → β)
    {F : BinaryWalk.Body S (D β)}
    (finish : ∀ g (xs : List α), xs.length = n →
      (F g).bind (· (σ xs)) = some (.dirac (.dirac (v xs))))
    (step : ∀ g (xs : List α), xs.length < n →
      (F g).bind (· (σ xs)) = addValue
        (scaleValue (some q) (g (σ (xs ++ [a]))))
        (scaleValue (some p) (g (σ (xs ++ [b])))))

include finish step in
theorem iterate (r : ℕ) (xs : List α) (len : xs.length + r = n)
    (j : ℕ) (hj : r < j) :
    Recursion.iterate F j (σ xs) = some (tree q p a b (fun ys => Presentation.dirac (v ys)) r xs) := by
  induction r generalizing xs j with
  | zero =>
    cases j with
    | zero => omega
    | succ j => exact finish _ xs len
  | succ r ih =>
    cases j with
    | zero => omega
    | succ j =>
      simp only [Recursion.iterate]
      rw [step _ xs (by omega),
          ih (xs ++ [a]) (by simp; omega) j (by omega),
          ih (xs ++ [b]) (by simp; omega) j (by omega)]
      rfl

include finish step in
theorem forward_eq :
    ((Atomic.functionValue (some F)).bind (fun f => (some (σ [])).bind f)) =
      some (tree q p a b (fun ys => Presentation.dirac (v ys)) n []) := by
  change (Recursion.settle (fun j => Recursion.iterate F j (σ []))).orElse
    (fun _ => Atomic.kernelValueAt (fun k y => (F k).bind (· y)) (σ [])) = _
  rw [Recursion.settle_eq_some (n+1)
    (iterate n q p a b σ v finish step n [] (by simp))]
  rfl

include finish step in
theorem forward_raw :
    TotalEq ((Atomic.functionValue (some F)).bind (fun f => (some (σ [])).bind f))
      (withFailure (product n q p a b v) 0) := by
  rw [forward_eq n q p a b σ v finish step]
  exact mark_eq n q p a b v

end

theorem forward (n : ℕ) (q p : ℝ) (a b : α) (σ : List α → S) (v : List α → β)
    {F : BinaryWalk.Body S (D β)} (sum : q+p = 1)
    (finish : ∀ g (xs : List α), xs.length = n →
      (F g).bind (· (σ xs)) = some (.dirac (.dirac (v xs))))
    (step : ∀ g (xs : List α), xs.length < n →
      (F g).bind (· (σ xs)) = addValue
        (scaleValue (some q) (g (σ (xs ++ [a]))))
        (scaleValue (some p) (g (σ (xs ++ [b]))))) :
    Normalized ((Atomic.functionValue (some F)).bind (fun f => (some (σ [])).bind f))
      (withFailure (product n q p a b v) 0) := by
  apply BinaryWalk.normalize (forward_raw n q p a b σ v finish step)
  rw [forward_eq n q p a b σ v finish step]
  exact tree_mass q p a b _ sum n []

section
variable {γ : Type}
    (n : ℕ) (q p : ℝ) (a b : α) (σ : List α → S) (v : List α → β) (w : List α → γ)
    {F : BinaryWalk.Body S (D β)} {k : D β → Option (D (D γ))}
    (sum : q + p = 1)
    (finish : ∀ g (xs : List α), xs.length = n →
      (F g).bind (· (σ xs)) = some (.dirac (.dirac (v xs))))
    (step : ∀ g (xs : List α), xs.length < n →
      (F g).bind (· (σ xs)) = addValue
        (scaleValue (some q) (g (σ (xs ++ [a]))))
        (scaleValue (some p) (g (σ (xs ++ [b])))))
    (applied : ∀ xs : List α, xs.length = n → k (.dirac (v xs)) = some (.dirac (.dirac (w xs))))

include finish step applied in
theorem forward_bind_eq :
    bindValue ((Atomic.functionValue (some F)).bind (fun f => (some (σ [])).bind f)) (some k) =
      some (tree q p a b (fun ys => Presentation.dirac (w ys)) n []) := by
  rw [forward_eq n q p a b σ v finish step]
  exact tree_bind n q p a b (fun ys => Presentation.dirac (v ys))
    (fun ys => Presentation.dirac (w ys)) k applied n [] (by simp)

include finish step applied in
theorem forward_bind_raw :
    TotalEq (bindValue ((Atomic.functionValue (some F)).bind (fun f => (some (σ [])).bind f)) (some k))
      (withFailure (product n q p a b w) 0) := by
  rw [forward_bind_eq n q p a b σ v w finish step applied]
  exact mark_eq n q p a b w

include sum finish step applied in
theorem forward_bind :
    Normalized (bindValue ((Atomic.functionValue (some F)).bind (fun f => (some (σ [])).bind f)) (some k))
      (withFailure (product n q p a b w) 0) := by
  apply BinaryWalk.normalize (forward_bind_raw n q p a b σ v w finish step applied)
  rw [forward_bind_eq n q p a b σ v w finish step applied]
  exact tree_mass q p a b _ sum n []

end

#qsym_check_axioms forward_bind_raw
#qsym_check_axioms forward_bind
#qsym_check_axioms forward_raw
#qsym_check_axioms forward

end QSym.Distribution.IndependentProduct
