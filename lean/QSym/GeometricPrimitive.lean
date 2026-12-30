import QSym.GeometricBind

/-! The checked sampler counts failures until a success. First evaluate its
parameter guard and success markers. Its downstream observations are then
governed by the same stopping-time series as a geometric loop. -/
noncomputable section
namespace QSym.GeometricPrimitive

open Distribution Distribution.Atomic GeometricBind
variable {α β : Type}

def success (d : C (D α)) : C α := bindValue d (some some)

private def failed (m : D α) := Value.not (Value.nonzero (massValue (some m)))

def errorPr (d : C (D α)) : Option ℝ :=
  massValue (weightValue (some fun m => Value.mask (failed m) (some ((1:ℤ):ℝ))) d)

private def ok (x : α) : C (D α) := some (.dirac (.dirac x))
private def fault : C (D α) := some (.dirac .zero)

def checked (d : C (D α)) (k : α → C (D β)) : C (D β) :=
  bindValue d (some fun m =>
    Binding.conditionalValue (failed m) fault (bindValue (some m) (some k)))

private def endpoint (b : Bool) :=
  Functions.castQR.apply (Functions.castZQ.apply (Functions.castNZ.apply
    (Value.mask (some b) (some (1:ℕ)))))

private def count (p : ℝ) : C ℕ :=
  sumNatValue (some fun i =>
    let q := Value.add (some ((1:ℤ):ℝ)) (Value.mul (some ((-1:ℤ):ℝ)) (some p))
    scaleValue (Value.mul (some p) (Functions.powRN.apply q (some i))) (diracValue (some i)))

def primitive (probability : Option ℝ) : C (D ℕ) :=
  probability.bind fun p =>
    let valid := (Value.lt (endpoint false) (some p)).bind fun pos =>
      (Value.le (some p) (endpoint true)).bind fun bounded =>
        diracValue (diracValue (Value.and (some pos) (some bounded)))
    checked valid fun accepted =>
      Binding.conditionalValue (some accepted) (bindValue (count p) (some ok)) fault

private theorem failed_dirac (x : α) : failed (.dirac x) = some false := by
  change Value.not (Value.nonzero (some (1 : ℝ))) = some false
  simp [Value.nonzero, Value.not]

private theorem checked_ok (x : α) (k : α → C (D β)) : checked (ok x) k = k x := by
  change Binding.conditionalValue (failed (.dirac x)) fault (k x) = k x
  rw [failed_dirac]
  rfl

private theorem count_eq (q : ℚ) : count (1-(q:ℝ)) = draw q (fun i => some (.dirac i)) := by
  unfold count draw
  congr 2
  funext i
  simp [Value.add, Value.mul, Function2.apply, Functions.powRN, diracValue, sub_eq_add_neg]

theorem primitive_eq (q : ℚ) (hq : 0 ≤ q ∧ q < 1)
    (p : Option ℝ) (hp : p = some (1-(q:ℝ))) :
    primitive p = bindValue (draw q (fun i => some (.dirac i))) (some ok) := by
  have h : 0 ≤ (q:ℝ) ∧ (q:ℝ) < 1 := by exact_mod_cast hq
  have pos : Value.lt (endpoint false) (some (1-(q:ℝ))) = some true := by
    simp [Value.lt, endpoint, Function1.apply, Functions.castQR, Functions.castZQ,
      Functions.castNZ, Value.mask, sub_pos.mpr h.2]
  have bounded : Value.le (some (1-(q:ℝ))) (endpoint true) = some true := by
    simp [Value.le, endpoint, Function1.apply, Functions.castQR, Functions.castZQ,
      Functions.castNZ, Value.mask, h.1]
  simp only [primitive, hp, Option.some_bind, pos, bounded, count_eq]
  exact checked_ok true _

theorem successes (q : ℚ) (hq : 0 ≤ q ∧ q < 1)
    (p : Option ℝ) (hp : p = some (1-(q:ℝ))) :
    Same (success (primitive p)) (draw q (fun i => some (.dirac i))) := by
  intro t
  rw [success, primitive_eq q hq p hp, probe_bind, probe_bind]
  rfl

theorem compose (q : ℚ) (hq : 0 ≤ q ∧ q < 1)
    (p : Option ℝ) (hp : p = some (1-(q:ℝ)))
    (k g : ℕ → C α) (hk : ∀ i, Same (k i) (g i)) :
    Same (bindValue (success (primitive p)) (some k)) (draw q g) := by
  intro t
  rw [probe_bind, successes q hq p hp, draw_probe, draw_probe]
  congr 2
  funext i
  exact congrArg (Value.mul _) (hk i t)

theorem no_error (q : ℚ) (hq : 0 ≤ q ∧ q < 1)
    (p : Option ℝ) (hp : p = some (1-(q:ℝ))) : errorPr (primitive p) = some 0 := by
  rw [errorPr, primitive_eq q hq p hp, mass_weight_test]
  change probe (bindValue _ _) _ = _
  rw [probe_bind]
  change probe (draw q (fun i => some (.dirac i))) (fun i =>
    Value.mask (failed (.dirac i)) (some ((1:ℤ):ℝ))) = _
  simp only [failed_dirac, Value.mask_false, draw_probe]
  exact Summation.of_hasSum _ _ (fun _ => 0) _ (fun i => by
    change some (_ * (0:ℝ)) = some 0
    rw [mul_zero]) (by simpa using summable_zero) hasSum_zero

#qsym_check_axioms successes
#qsym_check_axioms compose
#qsym_check_axioms no_error

end QSym.GeometricPrimitive
