import QSym.IntervalSweep

/-! A partition performed before normalization preserves its original mass.
This lets us combine differently filtered affine images of independent
uniform draws, then normalize once for the whole observation. -/

namespace QSym.Distribution.Uniform.Partition

open MeasureTheory IntervalSweep
noncomputable section

theorem image (a b : ℝ) {q : ℝ → Option ℝ} {k : ℝ → Option (D ℝ)}
    {d : D ℝ} {p : ℝ → ℝ} {m : ℝ} (h : Presents (some d) p m)
    (hab : a < b) (hq : ∀ x, q x = some (pdf a b x)) (hk : Total k)
    (pieces : ∀ f, Probe f → Piece k f ((1 : ℝ)⁻¹ * (b-a)⁻¹) a b d) :
    Presents (GraphFibre.realBindValue (weightValue (some q) lebesgueValue) (some k)) p m := by
  refine of_eq ?_ h
  intro f hf hb
  rw [GraphFibre.realBind_total, evaluate (by norm_num : (0 : ℝ) < 1) hab hq hk
    (pieces f (bounded hf hb))]
  change Value.mul (some 1) (integrate d (fun x => some (f x))) = integrate d (fun x => some (f x))
  cases integrate d (fun x => some (f x)) <;> simp [Value.mul]

theorem strip (w a b : ℝ) (hab : a < b) :
    Presents (some (slab w a b)) (fun x => w * pdf a b x) (w * 1) :=
  IntervalSweep.scale w (box a b hab)

theorem combine {d e : D ℝ} {p q : ℝ → ℝ} {m n : ℝ}
    (l : Presents (some d) p m) (r : Presents (some e) q n) :
    Presents (some (.add d e)) (fun x => p x + q x) (m + n) := IntervalSweep.add l r

end
#qsym_check_axioms image
#qsym_check_axioms strip
#qsym_check_axioms combine

end QSym.Distribution.Uniform.Partition

namespace QSym.Distribution.IntervalSweep

open MeasureTheory
variable {d : Option (D ℝ)} {p y : ℝ → ℝ} {m : ℝ}

theorem report_ae (h : Presents d p m) (e : ∀ᵐ x ∂volume, p x = y x) :
    BoundedEq d (Convolution.law y) := (alter h e).bounded

theorem normalized_ae (h : Presents d p m) (hm : 0 < m)
    (e : ∀ᵐ x ∂volume, m⁻¹ * p x = y x) :
    BoundedNormalized d (Convolution.law y) :=
  ⟨m, hm, h.mass, report_ae (scale m⁻¹ h) e⟩

#qsym_check_axioms report_ae
#qsym_check_axioms normalized_ae

end QSym.Distribution.IntervalSweep
