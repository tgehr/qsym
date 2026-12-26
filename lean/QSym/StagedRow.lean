import QSym.RealMean

/-! A finite callback that visits every address once. The proof is independent
of the element carrier and of the law at any address. The selector, callback
and the observation of one draw have separate proof obligations. -/
noncomputable section
namespace QSym.Distribution.IndependentProduct.StagedRow
open Functions

abbrev Cells (α : Type) := ℕ → Option α
abbrev Pack (α : Type) := ℕ × (Fin 1 → α)
abbrev ArrayOf (α : Type) := Pack (Cells α)
abbrev State (α : Type) := Pack (ArrayOf α)
abbrev Write (α : Type) := ℕ → ℕ → α → Cells α → Cells α
abbrev Continue (α β : Type) := α → Option (D β)

variable {α β : Type}

def pack (i : ℕ) (x : α) : Pack α :=
  (i, Fin.cases (motive := fun _ : Fin 1 => α) x Fin.elim0)

def view (xs : List α) : ArrayOf α := pack xs.length (fun i => xs[i]?)

def buffer (n : ℕ) (xs : List α) : State α :=
  pack xs.length (pack n (fun j => xs[j]?))

def Extends (write : Write α) := ∀ n (xs : List α), xs.length < n → ∀ x j,
  write n xs.length x (fun k => xs[k]?) j = (xs ++ [x])[j]?

def different (i j : ℕ) :=
  nonzeroZ.apply (addZ.apply (castNZ.apply (some j)) (mulZ.apply (some (-1)) (castNZ.apply (some i))))

def writeBool : Write Bool := fun n i x old j =>
  Binding.conditionalValue (ltN.apply (some j) (some n))
    (Value.or (Value.and (Value.not (different i j)) (some x))
      (Value.and (different i j) (old j))) none

def writeReal : Write ℝ := fun n i x old j =>
  Value.add (Value.mask (ltN.apply (some j) (some n))
    (Value.add (Value.mask (Value.not (different i j)) (some x))
      (Value.mask (different i j) (old j))))
    (Value.mask (leN.apply (some n) (some j)) none)

private theorem diff (i j : ℕ) : different i j = some (!decide (j = i)) := by
  simp [different, nonzeroZ, addZ, mulZ, castNZ, Function1.apply, Function2.apply]
  omega

theorem boolExtends : Extends writeBool := by
  intro n xs h x j
  simpa [writeBool, diff, Function2.apply, ltN, Binding.conditionalValue,
    Value.not, stagedAnd] using put n xs h x j

theorem realExtends : Extends writeReal := by
  intro n xs h x j
  by_cases hj : j < n <;> by_cases he : j = xs.length <;>
    simpa [writeReal, diff, Function2.apply, ltN, leN, Value.not, Value.mask, h, not_le_of_gt h, hj, he,
      show (n ≤ j) ↔ ¬ j < n from not_lt.symm] using real_write n xs h x j

-- Keep the lookup domain and the initial length partial until evidence
-- for the bound has been supplied. This also covers computed sizes.
def stepAt (n : Option ℕ) (write : Write α)
    (sample : ℕ → Continue α β → Option (D β)) (done : ArrayOf α → β)
    (next : Continue (State α) β) (s : State α) : Option (D β) :=
  Binding.conditionalValue (ltN.apply (some s.1) n)
    (sample s.1 fun x =>
      (Tensor.pairValue (addN.apply (some s.1) (some 1))
        (Tensor.consValue (some (pack (s.2 0).1 (write (s.2 0).1 s.1 x ((s.2 0).2 0)))) Tensor.nilValue)).bind next)
    (some (.dirac (done (s.2 0))))

def runAt (fuel n : Option ℕ) (write : Write α)
    (sample : ℕ → Continue α β → Option (D β)) (done : ArrayOf α → β) : Option (D β) :=
  let init := Tensor.pairValue (some 0) (Tensor.consValue
    (Tensor.pairValue n (Tensor.consValue (some (fun _ : ℕ => (none : Option α))) Tensor.nilValue))
    Tensor.nilValue)
  let seed := fun _ : State α => (zeroValue : Option (D β))
  let build := Recursion.fixedValue (some fun prev => some fun i =>
    Binding.conditionalValue (Value.not (nonzeroZ.apply (castNZ.apply (some i))))
      (Option.map Presentation.dirac (some seed))
      (bindValue ((subN.apply (some i) (some 1)).bind prev)
        (some fun x => Option.map Presentation.dirac (some (stepAt n write sample done x)))))
  bindValue (build.bind fun f => fuel.bind f)
    (some fun f => init.bind f)

def step (n : ℕ) (write : Write α)
    (sample : ℕ → Continue α β → Option (D β)) (done : ArrayOf α → β) :=
  stepAt (some n) write sample done

def run (fuel : Option ℕ) (n : ℕ) (write : Write α)
    (sample : ℕ → Continue α β → Option (D β)) (done : ArrayOf α → β) :=
  runAt fuel (some n) write sample done

theorem successor (n : ℕ) : addN.apply (some n) (some 1) = some (n + 1) := by
  simp [Function2.apply, addN]

theorem factors {n : ℕ} {write : Write α} (hw : Extends write) {fuel : Option ℕ} (he : fuel = some (n + 1))
    {sample : ℕ → Continue α β → Option (D β)} {done : ArrayOf α → β}
    {d : ℕ → D α} (hd : ∀ i < n, ∀ k, sample i k = bind (d i) k) :
    run fuel n write sample done = independent n d (fun xs => done (view xs)) := by
  simp only [run, runAt]
  rw [callback (stepAt (some n) write sample done) (fun _ => zeroValue)]
  rw [he]
  apply staged_independent n d (buffer n) (fun xs => done (view xs))
    (step := step n write sample done) (seed := fun _ => zeroValue)
  · intro g xs h
    simp [step, stepAt, buffer, pack, ltN, Function2.apply, Binding.conditionalValue, view, h]
  · intro g xs h
    simp only [step, stepAt, buffer, pack, Fin.cases_zero, ltN, Function2.apply, h, ↓reduceIte,
      decide_true, Binding.conditionalValue, Option.some_bind]
    rw [hd _ h]
    apply congrArg (bind (d xs.length))
    funext x
    simp [Tensor.pairValue, Tensor.nilValue, consSome, Function2.apply, addN, funext (hw n xs h x), pack]

#qsym_check_axioms factors
#qsym_check_axioms boolExtends
#qsym_check_axioms realExtends

/-- A law can be recognized separately from its role in the loop. -/
structure Factors (n : ℕ) (f : ℕ → Option (D α)) (d : ℕ → D α) : Prop where
  read : ∀ i < n, f i = some (d i)
  unit : ∀ i < n, massValue (some (d i)) = some 1

def plain (fuel : Option ℕ) (n : ℕ) (write : Write α) (f : ℕ → Option (D α)) :=
  bindValue (run fuel n write (fun i k => bindValue (f i) (some k)) id)
    (some fun x => some (.dirac x))

def check (m : D α) (k : Continue α (D β)) : Option (D (D β)) :=
  Binding.conditionalValue (Value.not (Value.nonzero (massValue (some m))))
    (some (.dirac .zero)) (bindValue (some m) (some k))

def marked (fuel : Option ℕ) (n : ℕ) (write : Write α) (f : ℕ → Option (D (D α))) :=
  bindValue (run fuel n write (fun i k => bindValue (f i) (some fun m => check m k)) Presentation.dirac)
    (some fun m => check m (fun x => some (.dirac (.dirac x))))

def mark (d : D α) : Option (D (D α)) := bind d (fun x => some (.dirac (.dirac x)))

structure MarkedFactors (n : ℕ) (f : ℕ → Option (D (D α))) (d : ℕ → D α) : Prop where
  read : ∀ i < n, f i = mark (d i)
  unit : ∀ i < n, massValue (some (d i)) = some 1

theorem check_dirac (x : α) (k : Continue α (D β)) : check (.dirac x) k = k x := by
  simp [check, Binding.conditionalValue, Value.not, Value.nonzero, massValue, integrate]
  rfl

theorem plainEq {n : ℕ} {write : Write α} (hw : Extends write) {fuel : Option ℕ} (he : fuel = some (n + 1))
    {f : ℕ → Option (D α)} {d : ℕ → D α} (hf : Factors n f d) :
    plain fuel n write f = independent n d view := by
  have fac := factors (n := n) (d := d) hw he (done := id)
    (sample := fun i k => bindValue (f i) (some k)) (fun i hi k => by dsimp only; rw [hf.read i hi]; rfl)
  rw [plain, fac]
  exact independent_bind n d view view _ (fun _ _ => rfl)

-- Separate traversal from the final success projection. A consumer
-- may make arbitrary further uses of the same row.
theorem markedPrefix {n : ℕ} {write : Write α} (hw : Extends write) {fuel : Option ℕ} (he : fuel = some (n + 1))
    {f : ℕ → Option (D (D α))} {d : ℕ → D α} (hf : MarkedFactors n f d) :
    run fuel n write (fun i k => bindValue (f i) (some fun m => check m k)) Presentation.dirac =
      independent n d (fun xs => Presentation.dirac (view xs)) := by
  exact factors (n := n) (d := d) hw he (done := Presentation.dirac)
    (sample := fun i k => bindValue (f i) (some fun m => check m k))
    (fun i hi k => by
      dsimp only
      rw [hf.read i hi]
      change (mark (d i)).bind (fun p => bind p (fun m => check m k)) = _
      rw [mark, Distribution.bind_assoc]
      exact congrArg (bind (d i)) (funext fun x => check_dirac x k))

theorem markedEq {n : ℕ} {write : Write α} (hw : Extends write) {fuel : Option ℕ} (he : fuel = some (n + 1))
    {f : ℕ → Option (D (D α))} {d : ℕ → D α} (hf : MarkedFactors n f d) :
    marked fuel n write f = independent n d (fun xs => Presentation.dirac (view xs)) := by
  rw [marked, markedPrefix hw he hf]
  exact independent_bind n d _ _ _ (fun xs _ => check_dirac (view xs) _)

def sampledBits (n : ℕ) (q p : ℚ) :=
  run (addN.apply (some n) (some 1)) n writeBool
    (fun _ k => bindValue (some (two q p (.dirac false) (.dirac true)))
      (some fun m => check m k)) Presentation.dirac

theorem draw (n : ℕ) (q p : ℚ) (sum : q+p = 1) :
    sampledBits n q p = sampled n q p row := by
  have hf : MarkedFactors n
      (fun _ => some (two q p (.dirac false) (.dirac true)))
      (fun _ => two q p false true) := by
    refine ⟨fun _ _ => rfl, fun i hi => ?_⟩
    have h : (q:ℝ) = 1 - (p:ℝ) := by exact_mod_cast (eq_sub_of_add_eq sum)
    rw [h]
    exact bit_mass _
  exact (markedPrefix boolExtends (successor n) hf).trans (product_eq _ _ _ _ _ _)

#qsym_check_axioms markedPrefix
#qsym_check_axioms draw
#qsym_check_axioms plainEq
#qsym_check_axioms markedEq

end QSym.Distribution.IndependentProduct.StagedRow
