import QSym.SampleTrace

/-! Images into arbitrary carriers, including rows with partial lookups.
A test follows the draws in their original order. No coordinate
independence is needed in the resulting value. -/
noncomputable section
namespace QSym.Distribution.RowImage
open SampleTrace
variable {α β : Type}

/-- A marked law agrees even for partial tests on its success markers. -/
def Maps (d : Option (D (D α))) (e : Option (D α)) :=
  ∀ (f : D α → Option ℝ) (g : α → ℝ), (∀ x, f (.dirac x) = some (g x)) →
    run d f = run e (fun x => some (g x))

theorem capture {d : Option (D (D α))} {e : Option (D α)}
    (h : ∀ (f : D α → Option ℝ) (g : α → ℝ), (∀ x, f (.dirac x) = some (g x)) →
      run d f = run e (fun x => some (g x))) : Maps d e := h

theorem Maps.success {d : Option (D (D α))} {e : Option (D α)}
    (h : Maps d e) : TotalEq (bindValue d (some some)) e :=
  fun g => step (h (fun t => integrate t (fun x => some (g x))) g (fun _ => rfl))

theorem marked {d : Option (D (D α))} {e : Option (D α)}
    (h : Maps d e) : TotalEq d (withFailure e 0) := by
  intro f
  refine (h (fun t => some (f t)) (fun x => f (.dirac x)) (fun _ => rfl)).trans ?_
  rw [withFailure, integrate_addValue]
  change _ = Value.add _ (some (0 * f .zero))
  rw [zero_mul, Value.add_zero_right]
  symm
  exact step rfl

theorem unit {d : Option (D α)} {k : α → Option (D β)}
    (hd : massValue d = some 1) (hk : ∀ x, massValue (k x) = some 1) :
    massValue (bindValue d (some k)) = some 1 := by
  rw [mass_bind_test, funext hk, mass_weight_test]
  exact hd

theorem marked_unit {e : Option (D α)} (he : massValue e = some 1) :
    massValue (withFailure e 0) = some 1 := by
  unfold massValue withFailure
  rw [integrate_addValue]
  have h := unit (k := fun x => some (.dirac (.dirac x : D α))) he (fun _ => rfl)
  unfold massValue at h
  rw [h]
  change Value.add (some 1) (some (0 * 1)) = _
  rw [zero_mul, Value.add_zero_right]

open MeasureTheory

/-- Eliminate one draw in place. The slope and offset may depend on
all earlier draws, so this includes cross-products of distinct variables. -/
theorem affine {p : ℝ → ℝ} {m : ℝ} (u : massValue (Convolution.law p) = some 1)
    (hm : ∀ t, partialIntegral volume (fun x => some (p x * (x+t))) = some (m+t))
    (a b : ℝ) {k : ℝ → Option (D α)} {f : α → ℝ}
    (h : ∀ x, RawIntegral (k x) f (a*x+b)) :
    RawIntegral (bindValue (Convolution.law p) (some k)) f (a*m+b) := by
  refine step ?_
  change run (Convolution.law p) (fun x => run (k x) (fun t => some (f t))) = _
  unfold RawIntegral at h
  unfold run
  rw [funext h]
  change partialIntegral volume (fun x => some (p x * (a*x+b))) = _
  change partialIntegral volume (fun x => some (p x * 1)) = some 1 at u
  simp only [mul_one] at u
  have hx := hm 0
  simp only [add_zero] at hx
  have ha := partialIntegral_scale_defined volume a _ ⟨_,hx⟩
  have hb := partialIntegral_scale_defined volume b _ ⟨_,u⟩
  rw [hx] at ha
  rw [u] at hb
  have hadd := partialIntegral_add_defined volume _ _ ⟨_,ha⟩ ⟨_,hb⟩
  rw [ha,hb] at hadd
  change partialIntegral volume (fun x => some (a*(p x*x)+b*p x)) = some (a*m+b*1) at hadd
  simpa only [mul_add, mul_left_comm a, mul_comm b, one_mul, mul_one] using hadd

theorem convert {d : Option (D α)} {f : α → ℝ} {v w : ℝ} (e : v = w)
    (h : RawIntegral d f v) : RawIntegral d f w := e ▸ h

theorem raw {d e : Option (D α)} {f : α → ℝ} {m : ℝ}
    (h : TotalEq d e) (hf : RawIntegral e f m) : RawIntegral d f m := (h f).trans hf

theorem mean {d e : Option (D α)} {f : α → ℝ} {m : ℝ}
    (h : TotalEq d e) (hu : massValue e = some 1) (hf : RawIntegral e f m) :
    ConditionalMean d f m := ⟨1, one_pos, h.mass.trans hu, by rw [one_mul]; exact raw h hf⟩

#qsym_check_axioms Maps.success
#qsym_check_axioms affine
#qsym_check_axioms convert
#qsym_check_axioms raw
#qsym_check_axioms mean
#qsym_check_axioms marked
#qsym_check_axioms unit
#qsym_check_axioms marked_unit

end QSym.Distribution.RowImage
