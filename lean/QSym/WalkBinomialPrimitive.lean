import QSym.GeometricPrimitive
import QSym.WalkTrials
import QSym.Binomial

/-! The checked binomial sampler as a finite trial row. The source checks
the real-valued size before forming the row and uses partial natural
subtraction in its weights. Only indices inside the range are evaluated. -/
noncomputable section
namespace QSym.WalkBinomialPrimitive
open Distribution Distribution.Atomic GeometricBind WalkTrials
open GeometricPrimitive (checked success errorPr)

variable {α : Type}

private def ok {β : Type} (x : β) : C (D β) := some (.dirac (.dirac x))

private def natReal (n : Option ℕ) :=
  Functions.castQR.apply (Functions.castZQ.apply (Functions.castNZ.apply n))

private def endpoint (b : Bool) := natReal (Value.mask (some b) (some 1))

private def sub (x y : Option ℝ) :=
  Value.add x (Value.mul (some ((-1 : ℤ) : ℝ)) y)

private def bounds (n p : ℝ) : C (D Bool) :=
  let valid := (Value.le (endpoint false) (some p)).bind fun lo =>
    (Value.le (some p) (endpoint true)).bind fun hi =>
      diracValue (diracValue (Value.and (some lo) (some hi)))
  checked valid fun b =>
    (Value.le (endpoint false) (some n)).bind fun lo =>
      diracValue (diracValue (Value.and (some b) (some lo)))

private def integral (n : ℝ) : C (D Bool) :=
  checked (bindValue (diracValue (Functions.floorR.apply (some n))) (some ok)) fun k =>
    let restored := Functions.castQR.apply (Functions.castZQ.apply (some k))
    diracValue (diracValue (Value.not (Value.nonzero (sub (some n) restored))))

private def count (n p : ℝ) : C ℕ :=
  let size := Functions.floorN.apply (some n)
  rangeValue (Functions.addN.apply size (some 1)) (some fun i =>
    let remaining := Functions.subN.apply size (some i)
    let choose := natReal (Binding.chooseValue size (some i))
    let weight := Value.mul (Value.mul choose (Functions.powRN.apply (some p) (some i)))
      (Functions.powRN.apply (sub (some ((1 : ℤ) : ℝ)) (some p)) remaining)
    scaleValue weight (diracValue (some i)))

def primitive (n : ℕ) (p : ℚ) : C (D ℕ) :=
  let valid := checked (bounds n p) fun b =>
    checked (integral n) fun k => diracValue (diracValue (Value.and (some b) (some k)))
  checked valid fun accepted =>
    Binding.conditionalValue (some accepted) (bindValue (count n p) (some ok)) (some (.dirac .zero))

private theorem failed_dirac (x : α) :
    Value.not (Value.nonzero (massValue (some (.dirac x)))) = some false := by
  change Value.not (Value.nonzero (some (1 : ℝ))) = some false
  simp [Value.nonzero, Value.not]

private theorem checked_ok {β : Type} (x : α) (k : α → C (D β)) :
    checked (ok x) k = k x := by
  change Binding.conditionalValue (Value.not (Value.nonzero (massValue (some (.dirac x)))))
    (some (.dirac .zero)) (k x) = k x
  rw [failed_dirac]
  rfl

private theorem bounds_eq (n : ℕ) (p : ℚ) (hp : 0 ≤ p ∧ p < 1) :
    bounds n p = ok true := by
  have h : 0 ≤ (p:ℝ) ∧ (p:ℝ) < 1 := by exact_mod_cast hp
  have lo : Value.le (endpoint false) (some (p:ℝ)) = some true := by
    simp [Value.le, endpoint, natReal, Function1.apply, Functions.castQR,
      Functions.castZQ, Functions.castNZ, Value.mask, h.1]
  have hi : Value.le (some (p:ℝ)) (endpoint true) = some true := by
    simp [Value.le, endpoint, natReal, Function1.apply, Functions.castQR,
      Functions.castZQ, Functions.castNZ, Value.mask, h.2.le]
  have pos : Value.le (endpoint false) (some (n:ℝ)) = some true := by
    simp [Value.le, endpoint, natReal, Function1.apply, Functions.castQR,
      Functions.castZQ, Functions.castNZ, Value.mask]
  simp only [bounds, lo, hi, pos, Option.some_bind]
  exact checked_ok true _

private theorem integral_eq (n : ℕ) : integral n = ok true := by
  have h : Functions.floorR.apply (some (n:ℝ)) = some (n:ℤ) := by
    simp [Function1.apply, Functions.floorR]
  unfold integral
  rw [h]
  change checked (ok (n:ℤ)) _ = _
  rw [checked_ok]
  simp [sub, Value.not, Value.nonzero, Value.add, Value.mul, Function1.apply,
    Functions.castQR, Functions.castZQ, diracValue, ok]

private theorem inside {f g : ℕ → C ℕ} (n : ℕ) (h : ∀ i, i ≤ n → f i = g i) :
    rangeRows f (n+1) = rangeRows g (n+1) := by
  induction n with
  | zero => exact h 0 le_rfl
  | succ n ih =>
    rw [rangeRows, rangeRows, ih (fun i hi => h i (Nat.le_succ_of_le hi)), h _ le_rfl]

private theorem count_eq (n : ℕ) (p : ℚ) :
    count n p = trials n p (fun i => some (.dirac i)) := by
  have size : Functions.floorN.apply (some (n:ℝ)) = some n := by
    simp [Function1.apply, Functions.floorN]
  have len : Functions.addN.apply (some n) (some 1) = some (n+1) := by
    simp [Function2.apply, Functions.addN]
  simp only [count, size, len, rangeValue, Option.some_bind, trials]
  apply inside
  intro i hi
  simp [Function1.apply, Function2.apply, Functions.subN, hi, natReal,
    Functions.castNZ, Functions.castZQ, Functions.castQR, Functions.powRN,
    Value.mul, Value.add, sub, Binding.chooseValue, diracValue, sub_eq_add_neg]

private theorem primitive_eq (n : ℕ) (p : ℚ) (hp : 0 ≤ p ∧ p < 1) :
    primitive n p = bindValue (trials n p (fun i => some (.dirac i))) (some ok) := by
  simp only [primitive, bounds_eq n p hp, integral_eq, checked_ok, count_eq]
  exact checked_ok true _

theorem compose (n m : ℕ) (hn : n = m) (p : ℚ) (hp : 0 ≤ p ∧ p < 1)
    (k g : ℕ → C α) (hk : ∀ i, Same (k i) (g i)) :
    Same (bindValue (success (primitive n p)) (some k)) (trials m p g) := by
  subst m
  intro t
  rw [probe_bind, success, primitive_eq n p hp, probe_bind, probe_bind,
    probe_trials, probe_trials]
  exact congrArg (fun f => Recursion.Walk.total (p:ℝ) (1-(p:ℝ)) f n)
    (funext fun i => funext fun _ => hk i t)

theorem drop (n : ℕ) (p : ℚ) (hp : 0 ≤ p ∧ p < 1) (z : C α) :
    Same (bindValue (success (primitive n p)) (some fun _ => z)) z :=
  (compose n n rfl p hp (fun _ => z) (fun _ => z) (fun _ => Same.refl _)).trans
    (trials_const n p z)

theorem no_error (n : ℕ) (p : ℚ) (hp : 0 ≤ p ∧ p < 1) :
    errorPr (primitive n p) = some 0 := by
  rw [errorPr, primitive_eq n p hp, mass_weight_test]
  change probe (bindValue _ _) _ = _
  rw [probe_bind]
  apply fixed
  intro i
  change Value.mask (Value.not (Value.nonzero (massValue (some (.dirac i)))))
    (some ((1:ℤ):ℝ)) = some 0
  rw [failed_dirac]
  exact Value.mask_false _

#qsym_check_axioms compose
#qsym_check_axioms drop
#qsym_check_axioms no_error

end QSym.WalkBinomialPrimitive
