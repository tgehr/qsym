import QSym.UniformMellin
import QSym.LogPowerCDF

/-! Terminal threshold tests on uniform products. -/
noncomputable section
namespace QSym.Distribution.Uniform.Mellin
open MeasureTheory Set

def test (strict : Bool) (t x : ℝ) : Bool :=
  if strict then decide (t < x) else decide (t ≤ x)

def Threshold (d : Option (D Bool)) (n : ℕ) (s : ℝ) (strict : Bool) (t : ℝ)
    (label : Bool → Bool) :=
  ∀ f : Bool → ℝ, (d.bind fun m => integrate m (fun x => some (f x))) =
    some (average^[n] (fun x => f (label (test strict t x))) s)

theorem Bounded.test (f : Bool → ℝ) (strict : Bool) (t : ℝ) :
    Bounded (fun x => f (Mellin.test strict t x)) := by
  refine ⟨?_, max ‖f false‖ ‖f true‖, fun x => ?_⟩
  · have h (x : ℝ) : f (Mellin.test strict t x) =
        if Mellin.test strict t x then f true else f false := by
      cases Mellin.test strict t x <;> simp
    simp_rw [h]
    refine Measurable.ite ?_ measurable_const measurable_const
    cases strict
    · simpa [Mellin.test] using (measurableSet_le (measurable_const (a := t)) measurable_id)
    · simpa [Mellin.test] using (measurableSet_lt (measurable_const (a := t)) measurable_id)
  · dsimp only
    cases Mellin.test strict t x
    · exact le_max_left _ _
    · exact le_max_right _ _

theorem integral_pdf (n : ℕ) : (∫ x, pdf n x) = 1 := by
  have fixed : average (fun _ => 1) = fun _ => 1 := by
    funext t
    rw [average, Uniform.pairing zero_le_one, intervalIntegral.integral_const]
    simp
  have eq := average_pdf n (f := fun _ => 1)
    ⟨measurable_const, ‖(1 : ℝ)‖, fun _ => le_rfl⟩
  simpa [Function.iterate_fixed fixed] using eq.symm

/-- Split a total Boolean score into its false value and the signed
increment for the upper tail. The scale changes only the threshold. -/
theorem threshold_average (n : ℕ) (s : ℝ) (strict : Bool) (t : ℝ) (f : Bool → ℝ)
    (hs : 0 < s) (ht : 0 < t/s) (ht' : t/s ≤ 1) :
    average^[n+1] (fun x => f (test strict t x)) s =
      cdf n (t/s) * f false + (1-cdf n (t/s)) * f true := by
  have adjust (x : ℝ) : test strict t (s*x) = test strict (t/s) x := by
    simp [test, div_lt_iff₀ hs, div_le_iff₀ hs, mul_comm s x]
  let χ (b : Bool) : ℝ := if b then 1 else 0
  let g (x : ℝ) := pdf n x * χ (test strict (t/s) x)
  have ig : Integrable g := (Bounded.test χ strict (t/s)).pair (integrable n)
  have hg : (∫ x, g x) = 1 - cdf n (t/s) := tail_bool n strict ht ht'
  have split (x : ℝ) : pdf n x * f (test strict (t/s) x) =
      pdf n x * f false + g x * (f true - f false) := by
    unfold g χ
    cases test strict (t/s) x <;> simp
    ring
  have integral := average_pdf n ((Bounded.test f strict t).scale s)
  rw [scale_iterate (fun x => f (test strict t x)) (n+1) s 1, mul_one] at integral
  simp_rw [adjust, split] at integral
  rw [integral, integral_add ((integrable n).mul_const _) (ig.mul_const _),
      integral_mul_const, integral_mul_const, integral_pdf, hg]
  ring

theorem Threshold.report (n : ℕ) (s : ℝ) (strict : Bool) (t : ℝ) (label : Bool → Bool)
    {d : Option (D Bool)} (hs : 0 < s) (ht : 0 < t/s) (ht' : t/s ≤ 1)
    (h : Threshold d (n+1) s strict t label) :
    TotalEq d (some (cdf n (t/s) •ᵐ δᵐ (label false) +ᵐ
      (1-cdf n (t/s)) •ᵐ δᵐ (label true))) := by
  intro f
  rw [h]
  exact congrArg some (threshold_average n s strict t (fun b => f (label b)) hs ht ht')

#qsym_check_axioms Bounded.test
#qsym_check_axioms Threshold.report
end QSym.Distribution.Uniform.Mellin
