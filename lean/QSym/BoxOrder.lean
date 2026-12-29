import QSym.BoxObservation

/-! Independent compact draws may be interleaved. Exchange adjacent
integrals only after constructing a bound for the entire section that
moves, including any draws it still integrates. -/
noncomputable section
namespace QSym.Distribution.BoxRadius
open MeasureTheory Set Real

/-- A compact rectangle is enough for Fubini. No global bound on the
score is required, which allows the same proof to handle moments. -/
theorem Controlled.on_rectangle {g : ℝ × ℝ → ℝ} (hg : Controlled g) (l h u v : ℝ) :
    Integrable g ((volume.restrict (Icc l h)).prod (volume.restrict (Icc u v))) := by
  have hk : IsCompact (Icc l h ×ˢ Icc u v) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨C,hC⟩ := hg.bound _ hk
  rw [Measure.prod_restrict]
  exact Measure.integrableOn_of_bounded hk.measure_lt_top.ne hg.meas.aestronglyMeasurable
    ((ae_restrict_mem hk.measurableSet).mono hC)

theorem Controlled.swap_intervals {g : ℝ × ℝ → ℝ} (hg : Controlled g) (l h u v : ℝ) :
    (∫ x in Icc l h, ∫ y in Icc u v, g (x,y)) =
      ∫ y in Icc u v, ∫ x in Icc l h, g (x,y) :=
  integral_integral_swap (f := fun x y => g (x,y)) (hg.on_rectangle l h u v)

/-- Move the third draw past the second, retaining the final draw under
both integrals. All four intervals are independent. -/
theorem Controlled.interleave {g : ((ℝ × ℝ) × ℝ) × ℝ → ℝ} (hg : Controlled g)
    (l h u v i j k m : ℝ) :
    (∫ x in Icc l h, ∫ z in Icc i j, ∫ y in Icc u v, ∫ w in Icc k m, g (((x,y),z),w)) =
      ∫ x in Icc l h, ∫ y in Icc u v, ∫ z in Icc i j, ∫ w in Icc k m, g (((x,y),z),w) := by
  refine setIntegral_congr_fun measurableSet_Icc fun x _ => ?_
  have hc : Continuous (fun p : (ℝ × ℝ) × ℝ => (((x,p.1.2),p.1.1),p.2)) := by fun_prop
  exact ((hg.comp_continuous hc).integral_right k m).swap_intervals i j u v

/-- Move the innermost draw to second position via two adjacent exchanges. -/
theorem Controlled.unnest {g : ((ℝ × ℝ) × ℝ) × ℝ → ℝ} (hg : Controlled g)
    (l h u v i j k m : ℝ) :
    (∫ x in Icc l h, ∫ z in Icc i j, ∫ w in Icc k m, ∫ y in Icc u v, g (((x,y),z),w)) =
      ∫ x in Icc l h, ∫ y in Icc u v, ∫ z in Icc i j, ∫ w in Icc k m, g (((x,y),z),w) := by
  refine Eq.trans ?_ (hg.interleave l h u v i j k m)
  refine setIntegral_congr_fun measurableSet_Icc fun x _ =>
    setIntegral_congr_fun measurableSet_Icc fun z _ => ?_
  have hc : Continuous (fun p : ℝ × ℝ => (((x,p.2),z),p.1)) := by fun_prop
  exact (hg.comp_continuous hc).swap_intervals k m u v

def interleaved (l h u v : ℝ) : Option (D ℝ) :=
  four l h u v l h u v fun p => √((p.1.1.1-p.1.2)^2 + (p.1.1.2-p.2)^2)

def nested (l h u v : ℝ) : Option (D ℝ) :=
  four l h u v u v l h fun p => √((p.1.1.1-p.2)^2 + (p.1.1.2-p.1.2)^2)

private theorem radius_continuous : Continuous
    (fun p : ((ℝ × ℝ) × ℝ) × ℝ => √((p.1.1.1-p.1.1.2)^2 + (p.1.2-p.2)^2)) := by
  fun_prop

/-- The sample identities transport the density, unit mass and first
moment through a single proof of the order change. -/
theorem interleaved_samples (l h u v : ℝ) : Samples (interleaved l h u v) l h u v := by
  intro f hf
  have eq := sampleFour l h u v l h u v
    (fun p => √((p.1.1.1-p.1.2)^2 + (p.1.1.2-p.2)^2)) (by fun_prop) f hf
  unfold RawIntegral at eq ⊢
  refine eq.trans (congrArg some (congrArg₂ (· * ·) ?_ ?_))
  · ring
  · exact (hf.comp_continuous radius_continuous).interleave l h l h u v u v

theorem nested_samples (l h u v : ℝ) : Samples (nested l h u v) l h u v := by
  intro f hf
  have eq := sampleFour l h u v u v l h
    (fun p => √((p.1.1.1-p.2)^2 + (p.1.1.2-p.1.2)^2)) (by fun_prop) f hf
  unfold RawIntegral at eq ⊢
  refine eq.trans (congrArg some (congrArg₂ (· * ·) ?_ ?_))
  · ring
  · exact (hf.comp_continuous radius_continuous).unnest l h l h u v u v

#qsym_check_axioms interleaved_samples
#qsym_check_axioms nested_samples
end QSym.Distribution.BoxRadius
