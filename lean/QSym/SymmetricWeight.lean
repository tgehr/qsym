import QSym.SymmetricIntegral
import QSym.DistributionErrorGaussian
import QSym.ErrorBounds

/-! Build the hypotheses for a symmetric mean from products of likelihoods.
Reflection can exchange two factors even when neither one is symmetric. -/
noncomputable section
namespace QSym.Distribution.SymmetricIntegral

structure Weight (m n : ℝ) where
  val : ℝ → ℝ → ℝ
  cont : Continuous (Function.uncurry val)
  pos : ∀ x y, 0 < val x y
  bounded : ∃ K, ∀ x y, val x y ≤ K
  symm : ∀ x y, val (2*m-x) (2*n-y) = val x y

def Weight.scale (m n c : ℝ) (hc : 0 < c) : Weight m n where
  val _ _ := c
  cont := continuous_const
  pos _ _ := hc
  bounded := ⟨c, fun _ _ => le_rfl⟩
  symm _ _ := rfl

def Weight.unit (m n : ℝ) : Weight m n := Weight.scale m n 1 one_pos

def Weight.mul {m n : ℝ} (u v : Weight m n) : Weight m n where
  val x y := u.val x y * v.val x y
  cont := u.cont.mul v.cont
  pos x y := mul_pos (u.pos x y) (v.pos x y)
  bounded := by
    obtain ⟨K,hK⟩ := u.bounded
    obtain ⟨L,hL⟩ := v.bounded
    exact ⟨K*L, fun x y => mul_le_mul (hK x y) (hL x y) (v.pos x y).le
      ((u.pos x y).le.trans (hK x y))⟩
  symm x y := congrArg₂ (· * ·) (u.symm x y) (v.symm x y)

def Weight.pair (m n : ℝ) (f g : ℝ → ℝ → ℝ)
    (hf : Continuous (Function.uncurry f)) (hg : Continuous (Function.uncurry g))
    (h : ∀ x y, f (2*m-x) (2*n-y) = g x y) : Weight m n where
  val x y := Functions.erfcR.value (f x y) * Functions.erfcR.value (g x y)
  cont := by
    have hc : Continuous Functions.erfcR.value := StepSource.errValue_continuous true
    exact (hc.comp hf).mul (hc.comp hg)
  pos x y := mul_pos (FunctionOrder.erfc_pos _) (FunctionOrder.erfc_pos _)
  bounded := by
    have ub (t : ℝ) : Functions.erfcR.value t ≤ 2 := (abs_le.mp (StepSource.erfc_abs_le t)).2
    exact ⟨2*2, fun x y => mul_le_mul (ub _) (ub _) (FunctionOrder.erfc_pos _).le zero_le_two⟩
  symm x y := by
    have h' : g (2*m-x) (2*n-y) = f x y := by
      simpa only [sub_sub_cancel] using (h (2*m-x) (2*n-y)).symm
    rw [h, h', mul_comm]

#qsym_check_axioms Weight.unit
#qsym_check_axioms Weight.scale
#qsym_check_axioms Weight.mul
#qsym_check_axioms Weight.pair
end QSym.Distribution.SymmetricIntegral
