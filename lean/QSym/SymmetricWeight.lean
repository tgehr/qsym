import QSym.SymmetricIntegral
import QSym.DistributionErrorGaussian
import QSym.ErrorBounds

/-! Build the hypotheses for a symmetric mean from sums and products of likelihoods.
Reflection can exchange two factors even when neither one is symmetric. -/
noncomputable section
namespace QSym.Distribution.SymmetricIntegral

structure Weight (m n : ℝ) where
  val : ℝ → ℝ → ℝ
  cont : Continuous (Function.uncurry val)
  pos : ∀ x y, 0 < val x y
  bounded : ∃ K, ∀ x y, val x y ≤ K
  symm : ∀ x y, val (2*m-x) (2*n-y) = val x y

/-- Carry the reflected expression through the likelihood. Only the
complete expression needs to agree with its reflection. -/
structure Factor (m n : ℝ) where
  val : ℝ → ℝ → ℝ
  mirror : ℝ → ℝ → ℝ
  cont : Continuous (Function.uncurry val)
  pos : ∀ x y, 0 < val x y
  bounded : ∃ K, ∀ x y, val x y ≤ K
  reflect : ∀ x y, mirror x y = val (2*m-x) (2*n-y)

def Factor.scale (m n c : ℝ) (hc : 0 < c) : Factor m n where
  val _ _ := c
  mirror _ _ := c
  cont := continuous_const
  pos _ _ := hc
  bounded := ⟨c, fun _ _ => le_rfl⟩
  reflect _ _ := rfl

def Factor.erfc (m n : ℝ) (f g : ℝ → ℝ → ℝ)
    (hf : Continuous (Function.uncurry f))
    (h : ∀ x y, f (2*m-x) (2*n-y) = g x y) : Factor m n where
  val x y := Functions.erfcR.value (f x y)
  mirror x y := Functions.erfcR.value (g x y)
  cont := (show Continuous Functions.erfcR.value from StepSource.errValue_continuous true).comp hf
  pos _ _ := FunctionOrder.erfc_pos _
  bounded := ⟨2, fun _ _ => (abs_le.mp (StepSource.erfc_abs_le _)).2⟩
  reflect x y := congrArg Functions.erfcR.value (h x y).symm

/-- Reflection commutes with exponentiation. Any finite upper bound on the
exponent suffices, independently of the form of the likelihood. -/
def Factor.boundedExp (m n : ℝ) (f g : ℝ → ℝ → ℝ)
    (hf : Continuous (Function.uncurry f))
    (h : ∀ x y, f (2*m-x) (2*n-y) = g x y)
    (c : ℝ) (hb : ∀ x y, f x y ≤ c) : Factor m n where
  val x y := Real.exp (f x y)
  mirror x y := Real.exp (g x y)
  cont := hf.rexp
  pos _ _ := Real.exp_pos _
  bounded := ⟨Real.exp c, fun x y => Real.exp_le_exp.mpr (hb x y)⟩
  reflect x y := congrArg Real.exp (h x y).symm

/-- Complete one square at a time. The residual exponent can have its
own upper bound, including one obtained by another such step. -/
theorem Factor.square_bound (f g p : ℝ → ℝ → ℝ) (c a : ℝ) (ha : 0 < a)
    (hg : ∀ x y, g x y ≤ c)
    (he : ∀ x y, f x y = g x y + -a * p x y ^ 2) : ∀ x y, f x y ≤ c := by
  intro x y
  rw [he]
  exact (add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr ha.le) (sq_nonneg _))).trans (hg x y)

def Factor.mul {m n : ℝ} (u v : Factor m n) : Factor m n where
  val x y := u.val x y * v.val x y
  mirror x y := u.mirror x y * v.mirror x y
  cont := u.cont.mul v.cont
  pos x y := mul_pos (u.pos x y) (v.pos x y)
  bounded := by
    obtain ⟨K,hK⟩ := u.bounded
    obtain ⟨L,hL⟩ := v.bounded
    exact ⟨K*L, fun x y => mul_le_mul (hK x y) (hL x y) (v.pos x y).le
      ((u.pos x y).le.trans (hK x y))⟩
  reflect x y := congrArg₂ (· * ·) (u.reflect x y) (v.reflect x y)

def Factor.add {m n : ℝ} (u v : Factor m n) : Factor m n where
  val x y := u.val x y + v.val x y
  mirror x y := u.mirror x y + v.mirror x y
  cont := u.cont.add v.cont
  pos x y := add_pos (u.pos x y) (v.pos x y)
  bounded := by
    obtain ⟨K,hK⟩ := u.bounded
    obtain ⟨L,hL⟩ := v.bounded
    exact ⟨K+L, fun x y => add_le_add (hK x y) (hL x y)⟩
  reflect x y := congrArg₂ (· + ·) (u.reflect x y) (v.reflect x y)

def Factor.close {m n : ℝ} (s : Factor m n)
    (h : ∀ x y, s.mirror x y = s.val x y) : Weight m n :=
  ⟨s.val, s.cont, s.pos, s.bounded, fun x y => (s.reflect x y).symm.trans (h x y)⟩

#qsym_check_axioms Factor.scale
#qsym_check_axioms Factor.erfc
#qsym_check_axioms Factor.boundedExp
#qsym_check_axioms Factor.square_bound
#qsym_check_axioms Factor.mul
#qsym_check_axioms Factor.add
#qsym_check_axioms Factor.close
end QSym.Distribution.SymmetricIntegral
