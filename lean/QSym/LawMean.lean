import QSym.Convolution
import QSym.RawObservation
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
First moments of probability laws observed by bounded probes. Every truncation
must be defined for the original program under strict integration. Requiring
a finite limit for the absolute moments rules out principal values. This does
not assert that the unbounded probe is valid inside each nested source bind.
-/
namespace QSym.Distribution
open MeasureTheory Set Filter
open scoped Topology
noncomputable section

/-- The mean of the output law, with both limits taken on the source. -/
def LawMean (d : Option (D ℝ)) (m : ℝ) : Prop :=
  massValue d = some 1 ∧
  ∃ (s a : ℕ → ℝ) (A : ℝ), 0 ≤ A ∧
    (∀ n : ℕ, RawIntegral d ((Icc (-(n:ℝ)) n).indicator fun x => x) (s n)) ∧
    (∀ n : ℕ, RawIntegral d ((Icc (-(n:ℝ)) n).indicator fun x => |x|) (a n)) ∧
    Tendsto s atTop (𝓝 m) ∧ Tendsto a atTop (𝓝 A)

theorem LawMean.unique {d : Option (D ℝ)} {m m' : ℝ}
    (h : LawMean d m) (h' : LawMean d m') : m = m' := by
  obtain ⟨_, s, _, _, _, hs, _, ht, _⟩ := h
  obtain ⟨_, s', _, _, _, hs', _, ht', _⟩ := h'
  have e : s = s' := funext fun n => Option.some.inj ((hs n).symm.trans (hs' n))
  exact tendsto_nhds_unique (e ▸ ht : Tendsto s' atTop (𝓝 m)) ht'

private theorem tendsto_truncations {g : ℝ → ℝ} (hi : Integrable g) :
    Tendsto (fun n : ℕ => ∫ x in Icc (-(n:ℝ)) n, g x) atTop (𝓝 (∫ x, g x)) := by
  let s (n : ℕ) := Icc (-(n:ℝ)) n
  have h : Monotone s := fun _ _ hij =>
    Icc_subset_Icc (neg_le_neg (Nat.cast_le.mpr hij)) (Nat.cast_le.mpr hij)
  have e : ⋃ n, s n = univ := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨n, hn⟩ := exists_nat_gt |x|
    exact mem_iUnion.mpr ⟨n, abs_le.mp hn.le⟩
  have t := tendsto_setIntegral_of_monotone (fun _ => measurableSet_Icc) h hi.integrableOn
  rwa [e, setIntegral_univ] at t

private theorem truncated_integral {d : Option (D ℝ)} {p : ℝ → ℝ}
    (h : BoundedEq d (Convolution.law p)) (ip : Integrable p) (g : ℝ → ℝ)
    (hg : Measurable g) (hb : ∀ x, ‖g x‖ ≤ |x|) (n : ℕ) :
    RawIntegral d ((Icc (-(n:ℝ)) n).indicator g) (∫ r in Icc (-(n:ℝ)) n, p r * g r) := by
  let f := (Icc (-(n:ℝ)) n).indicator g
  have hf : Measurable f := hg.indicator measurableSet_Icc
  have bound : ∃ C, ∀ x, ‖f x‖ ≤ C := by
    refine ⟨n, fun x => ?_⟩
    by_cases hx : x ∈ Icc (-(n:ℝ)) n
    · rw [show f x = g x from indicator_of_mem hx _]
      exact (hb x).trans (abs_le.mpr hx)
    · simp [f, hx]
  have hi : Integrable (fun r => p r * f r) := (ip.bdd_mul hf.aestronglyMeasurable bound).congr
    (Eventually.of_forall fun _ => mul_comm _ _)
  unfold RawIntegral
  refine (h f hf bound).trans ?_
  change partialIntegral volume (fun r => some (p r * f r)) = _
  rw [Convolution.partial_of_integrable hi]
  simp only [f, ← indicator_mul_right, integral_indicator measurableSet_Icc]

/-- Transport an integrable density's mean through bounded observation equivalence. -/
theorem lawMean {d : Option (D ℝ)} {p : ℝ → ℝ} {m : ℝ}
    (h : BoundedEq d (Convolution.law p)) (unit : massValue d = some 1)
    (ip : Integrable p) (hpos : ∀ r, 0 ≤ p r)
    (hm : RawIntegral (Convolution.law p) (fun r => r) m) : LawMean d m := by
  change partialIntegral volume (fun r => some (p r * r)) = some m at hm
  have im : Integrable (fun r => p r * r) :=
    ((partialIntegral_defined_iff volume _).mp ⟨m, hm⟩).2
  rw [Convolution.partial_of_integrable im] at hm
  have ia : Integrable (fun r => p r * |r|) :=
    im.abs.congr (Eventually.of_forall fun r => by
      dsimp only
      rw [abs_mul, abs_of_nonneg (hpos r)])
  refine ⟨unit, (fun n => ∫ r in Icc (-(n:ℝ)) n, p r * r),
    (fun n => ∫ r in Icc (-(n:ℝ)) n, p r * |r|), (∫ r, p r * |r|),
    integral_nonneg (fun r => mul_nonneg (hpos r) (abs_nonneg r)),
    truncated_integral h ip (fun x => x) measurable_id (fun x => (Real.norm_eq_abs x).le),
    truncated_integral h ip (fun x => |x|) (by fun_prop) (fun x => by simp),
    ?_, tendsto_truncations ia⟩
  rw [← Option.some.inj hm]
  exact tendsto_truncations im

#qsym_check_axioms lawMean
#qsym_check_axioms LawMean.unique

end
end QSym.Distribution
