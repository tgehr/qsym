import QSym.PrefixSpline

/-! An affine starting register is a change of coordinates on the first
uniform draw. Establish it on all total tests before folding the interval
into the remaining spline. -/
noncomputable section
namespace QSym.Distribution.Uniform.Spline.Mixture

@[simp] def drawAffine (l r : ℝ) (n : ℕ) (q s m : ℝ) (w : Box) (a : Exit) :=
  drawScaled (min (q*l+s) (q*r+s)) (max (q*l+s) (q*r+s)) n m w a

theorem Model.drawAffine {l r : ℝ} {n : ℕ} {q s m : ℝ} {w : Box} {a : Exit}
    {p : ℝ → Option ℝ} {k : ℝ → Option (D ℝ)}
    (hq : q ≠ 0)
    (hl : min (q*l+s) (q*r+s) < max (q*l+s) (q*r+s))
    (width : (max (q*l+s) (q*r+s) - min (q*l+s) (q*r+s))⁻¹ = |q|⁻¹ * (r-l)⁻¹)
    (support : ∀ x, q*x+s ∈ Set.Icc (min (q*l+s) (q*r+s)) (max (q*l+s) (q*r+s)) ↔ x ∈ Set.Icc l r)
    (hw : w.1 < w.2) (ha : a.good)
    (hp : ∀ x, p x = some (Uniform.pdf l r x))
    (hk : ∀ x, Model (k x) (.walk n (q*x+s) m w a)) :
    Model (GraphFibre.realBindValue (weightValue (some p) lebesgueValue) (some k))
      (.drawAffine l r n q s m w a) := by
  let g (z : ℝ) := k ((z-s)/q)
  have hg (z : ℝ) : Model (g z) (.walk n z m w a) := by
    simpa only [show q*((z-s)/q)+s = z by field_simp] using hk ((z-s)/q)
  have h := Model.drawScaled hl hw ha (fun x => rfl) hg
  rw [Convolution.weight_law (fun x => rfl)] at h
  have e := affine_rows hq width support g
  have inv (x : ℝ) : g (q*x+s) = k x := by
    unfold g
    rw [add_sub_cancel_right,mul_div_cancel_left₀ _ hq]
  simp_rw [inv] at e
  rw [Convolution.weight_law hp]
  exact ⟨fun f hf hb => (e f).trans (h.1 f hf hb), (e id).trans h.2⟩

#qsym_check_axioms Model.drawAffine

macro "qsym_mix_affine " name:ident a:term:max b:term:max : tactic => `(tactic| (
  apply Model.drawAffine
  · norm_num
  · norm_num
  · norm_num [abs_div]
  · intro x
    simp only [Set.mem_Icc]
    constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> norm_num at h₁ h₂ ⊢ <;> linarith
  · norm_num
  · qsym_mix_valid
  · qsym_uniform_weight $a $b
  intro $name:ident
))
end QSym.Distribution.Uniform.Spline.Mixture
