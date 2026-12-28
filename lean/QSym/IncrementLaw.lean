import QSym.DistributionBindObservation
import QSym.IntegrationAxisChange
import QSym.DistributionAtomicSeries
import QSym.UniformExit

/-! Derive a law and moments from a sequence of actual finite presentations.
Only the observer, not the syntax of a stage, needs to have a simple form.
In particular `iterateKernel` may build an integral at every visit. -/
noncomputable section
namespace QSym.Distribution
open Atomic

/-- Finite unrollings count the exits at strictly smaller depths. This
hypothesis concerns a single test, which may be partial or unbounded. -/
def Prefixes (v : ℕ → Option (D α)) (t : α → Option ℝ) (f : ℕ → ℝ) :=
  ∀ n, probe (v n) t = some (∑ i ∈ Finset.range n, f i)

theorem Prefixes.series {v : ℕ → Option (D α)} {t : α → Option ℝ} {f : ℕ → ℝ}
    (h : Prefixes v t f) :
    probe (incrementSeries v) t = Summation.value norm (some (fun n => some (f n))) := by
  rw [probe_incrementSeries]
  congr 2
  funext n
  simp only [h (n+1), h n, Value.mul, Value.add, Finset.sum_range_succ]
  congr 1
  ring

theorem Prefixes.total {v : ℕ → Option (D α)} {t : α → Option ℝ} {f : ℕ → ℝ} {r : ℝ}
    (h : Prefixes v t f) (hs : HasSum f r) : probe (incrementSeries v) t = some r := by
  rw [h.series]
  simp [Summation.value, hs.summable, hs.summable.norm, hs.tsum_eq]
  simpa using hs.summable.norm

theorem Prefixes.law {v : ℕ → Option (D α)} {t : α → Option ℝ} {p g : ℕ → ℝ}
    {out : ℕ → Option (D α)} (h : Prefixes v t (fun i => p i * g i))
    (hout : ∀ i, probe (out i) t = some (g i)) :
    probe (incrementSeries v) t =
      probe (sumNatValue (some fun i => scaleValue (some (p i)) (out i))) t := by
  simp only [h.series, probe_nat_sum, probe_scale, hout, Value.mul]

namespace UniformExit
open Set MeasureTheory

def unitDraw : D ℝ :=
  .density (fun u => some ((Icc 0 1).indicator (fun _ => (1 : ℝ)) u)) some

/-- The strict observer still visits the continuation outside the support.
Definedness is needed there even though the actual value is immaterial. -/
theorem probe_draw {k : ℝ → Option (D α)} {t : α → Option ℝ} {x : ℝ} {f : ℝ → ℝ}
    (total : ∀ u, ∃ r, probe (k u) t = some r)
    (on : ∀ u ∈ Icc (0:ℝ) 1, probe (k u) t = some (f (x-u)))
    (hi : IntervalIntegrable f volume (x-1) x) :
    probe (bind unitDraw k) t = some (∫ y in (x-1)..x, f y) := by
  let w := (Icc (0:ℝ) 1).indicator (fun _ => (1 : ℝ))
  let g := (Icc (0:ℝ) 1).indicator (fun u => f (x-u))
  have e : (fun u => integrate ((scaleValue (some (w u)) (k u)).getD .invalid) t) =
      fun u => some (g u) := by
    funext u
    have first : integrate ((scaleValue (some (w u)) (k u)).getD .invalid) t =
        Value.mul (some (w u)) (probe (k u) t) := by cases k u <;> rfl
    rw [first]
    by_cases hu : u ∈ Icc (0:ℝ) 1
    · simp [on u hu, g, w, hu, Value.mul]
    · obtain ⟨r, hr⟩ := total u
      simp [hr, g, w, hu, Value.mul]
  have int : IntervalIntegrable (fun u => f (x-u)) volume 0 1 := by
    simpa using hi.symm.comp_sub_left x
  have gi : Integrable g := (integrableOn_Icc_iff_integrableOn_Ioc.mpr
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp int)).integrable_indicator measurableSet_Icc
  change partialIntegral volume (fun u => integrate ((scaleValue (some (w u)) (k u)).getD .invalid) t) = _
  rw [e, partialIntegral_valid _ _ (by intro u; exact ⟨_, rfl⟩) (by simpa using gi)]
  simp only [Option.getD_some, g, integral_indicator measurableSet_Icc,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (zero_le_one : (0:ℝ) ≤ 1),
    intervalIntegral.integral_comp_sub_left, sub_zero]

private theorem compose (v : Option (D β)) (k : β → Option (D α)) (t : α → Option ℝ) :
    probe (bindValue v (some k)) t = probe v (fun y => probe (k y) t) := by
  cases v with
  | none => rfl
  | some d => exact integrate_bind d k t

/-- A real assignment between the draw and the recursive call keeps a
chart. Move through it only when the next stage has a total test. Normalize
any positive width before checking the transition in gap coordinates. -/
theorem chart {w : ℝ} (hw : 0 < w) (density : ℝ → Option ℝ)
    (hd : ∀ y, density y = some ((Icc 0 w).indicator (fun _ => w⁻¹) y))
    (update : ℝ → ℝ) (k : ℝ → Option (D α)) (t : α → Option ℝ)
    (total : ∀ y, ∃ r, probe (k y) t = some r) :
    probe (bindValue (GraphFibre.realBindValue (some (.density density some))
      (some fun u => some (.dirac (update u)))) (some k)) t =
    probe (bind unitDraw (fun u => k (update (w*u)))) t := by
  choose g hg using total
  rw [compose, show (fun y => probe (k y) t) = (fun y => some (g y)) from funext hg]
  unfold probe
  rw [GraphFibre.realBind_total]
  let f := fun u => Value.mul
    (some ((Icc (0:ℝ) 1).indicator (fun _ => (1:ℝ)) u)) (some (g (update (w*u))))
  have b : probe (bind unitDraw (fun u => k (update (w*u)))) t = partialIntegral volume f := by
    rw [show probe (bind unitDraw (fun u => k (update (w*u)))) t = _ from
      compose (some unitDraw) (fun u => k (update (w*u))) t]
    simp_rw [hg]
    rfl
  rw [show (bind unitDraw (fun u => k (update (w*u)))).bind (fun d => integrate d t) = _ from b,
    ← StepSource.partialIntegral_scaled (inv_ne_zero hw.ne') 0]
  change probe (bindValue (some (.density density some))
    (some fun u => some (.dirac (update u)))) (fun y => some (g y)) = _
  rw [compose]
  change partialIntegral volume (fun u => Value.mul (density u) (some (g (update u)))) = _
  congr 1
  funext u
  have ar : w * (w⁻¹ * u) = u := by field_simp
  have iff : w⁻¹ * u ∈ Icc (0:ℝ) 1 ↔ u ∈ Icc 0 w := by
    simp [Set.mem_Icc, inv_mul_le_iff₀ hw, le_inv_mul_iff₀ hw]
  simp only [hd, f, sub_zero, ar, abs_of_pos (inv_pos.mpr hw), indicator, iff]
  split <;> simp [Value.mul]

/-- The state and the exit expression are arbitrary. The amount still needed
decreases by one uniform draw in units of the step width. The tested part of
the continuation advances once and does not read the overshoot. -/
structure Follows (body : (σ → Option (D α)) → σ → Option (D α))
    (gap : σ → ℝ) (read : σ → ℕ → ℝ) (t : α → Option ℝ) : Prop where
  stop : ∀ k s, gap s ≤ 0 → probe (body k s) t = some (read s 0)
  step : ∀ k s, (∀ y, ∃ r, probe (k y) t = some r) → 0 < gap s → ∃ next : ℝ → σ,
    (∀ u ∈ Icc (0:ℝ) 1, gap (next u) = gap s - u ∧ ∀ i, read (next u) i = read s (i+1)) ∧
    probe (body k s) t = probe (bind unitDraw (fun u => k (next u))) t

variable {body : (σ → Option (D α)) → σ → Option (D α)}
  {gap : σ → ℝ} {read : σ → ℕ → ℝ} {t : α → Option ℝ}

theorem Follows.stages (h : Follows body gap read t) (s : σ) (K : ℕ) (b : gap s ≤ K+1) :
    Prefixes (fun n => iterateKernel body n s) t (fun i => exitAt K i (gap s) * read s i) := by
  intro n
  induction n generalizing s K with
  | zero => simp [iterateKernel, probe, integrate]
  | succ n ih =>
    change probe (body (iterateKernel body n) s) t = some (∑ i ∈ Finset.range (n+1), exitAt K i (gap s) * read s i)
    rw [Finset.sum_range_succ']
    by_cases pos : 0 < gap s
    · have all (y : σ) : ∃ r, probe (iterateKernel body n y) t = some r := by
        obtain ⟨j, hj⟩ := exists_nat_ge (gap y)
        exact ⟨_, ih y j (by linarith)⟩
      obtain ⟨next, advance, obs⟩ := h.step (iterateKernel body n) s all pos
      rw [obs]
      let f := fun y => ∑ i ∈ Finset.range n, exitAt K i y * read s (i+1)
      have on (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) :
          probe (iterateKernel body n (next u)) t = some (f (gap s-u)) := by
        obtain ⟨g, r⟩ := advance u hu
        rw [ih (next u) K (by rw [g]; exact (sub_le_self _ hu.1).trans b)]
        simp only [g, r, f]
      have term (i : ℕ) (_ : i ∈ Finset.range n) :=
        (exit_integrable K i (by linarith : gap s-1 ≤ gap s)).mul_const (read s (i+1))
      have int : IntervalIntegrable f volume (gap s-1) (gap s) := by
        convert IntervalIntegrable.sum _ term using 1
        funext y
        simp [f]
      rw [probe_draw (fun u => all (next u)) on int]
      unfold f
      rw [intervalIntegral.integral_finset_sum term]
      have hz : exitAt K 0 (gap s) = 0 := by simp [exitAt, tail_initial, pos]
      simp only [intervalIntegral.integral_mul_const, integral_exit K _ b pos, hz, zero_mul, add_zero]
    · rw [h.stop _ _ (le_of_not_gt pos)]
      simp [exit_nonpos K _ (le_of_not_gt pos)]

/-- With any defined exit continuation, the contribution at each depth is
the probability of first exit times the law returned by the continuation.
This also compares undefined sums, without assuming a finite moment. -/
theorem Follows.law (h : Follows body gap read t) (s : σ) (K : ℕ) (b : gap s ≤ K+1)
    (out : ℕ → Option (D α)) (hout : ∀ i, probe (out i) t = some (read s i)) :
    probe (incrementSeries (fun n => iterateKernel body n s)) t =
      probe (sumNatValue (some fun i => scaleValue (some (exitAt K i (gap s))) (out i))) t :=
  (h.stages s K b).law hout

theorem Follows.affine (h : Follows body gap read t) (s : σ) (K : ℕ) (b : gap s ≤ K+1)
    (a d : ℝ) (r : ∀ i : ℕ, read s i = a + d*i) :
    probe (incrementSeries (fun n => iterateKernel body n s)) t = some (a + d * mean K (gap s)) := by
  apply (h.stages s K b).total
  simp_rw [r]
  exact exit_affine K _ a d

/-- Every bounded observation of the emitted values converges to its
increment-series integral. No uniform bound on the stopping time is needed.
The mass missing after the partial sum through depth n is exactly tail K n. -/
theorem Follows.bounded (h : Follows body gap read t) (s : σ) (K : ℕ) (b : gap s ≤ K+1)
    (C : ℝ) (bound : ∀ i, ‖read s i‖ ≤ C) :
    ∃ r, probe (incrementSeries (fun n => iterateKernel body n s)) t = some r ∧
      Filter.Tendsto (fun n => (probe (iterateKernel body n s) t).getD 0)
        Filter.atTop (nhds r) ∧
      ∀ n, ‖r - (probe (iterateKernel body (n+1) s) t).getD 0‖ ≤ tail K n (gap s) * C := by
  let f := fun i => exitAt K i (gap s) * read s i
  have m := exit_mass K (gap s)
  have dom (i : ℕ) : ‖f i‖ ≤ exitAt K i (gap s) * C := by
    unfold f
    rw [norm_mul, Real.norm_of_nonneg (exit_nonneg K i b)]
    exact mul_le_mul_of_nonneg_left (bound i) (exit_nonneg K i b)
  have sum : Summable f := Summable.of_norm_bounded _ (m.summable.mul_right C) dom
  refine ⟨_, (h.stages s K b).total sum.hasSum, ?_, ?_⟩
  · have e := h.stages s K b
    simp only [e _, Option.getD_some]
    exact sum.hasSum.tendsto_sum_nat
  · intro n
    have partialMass : ∑ i ∈ Finset.range (n+1), exitAt K i (gap s) = 1 - tail K n (gap s) := by
      induction n with
      | zero => simp [exitAt]
      | succ n ih => rw [Finset.sum_range_succ, ih, exitAt]; ring
    have z := (hasSum_nat_add_iff' (n+1)).mpr m
    rw [partialMass, sub_sub_cancel] at z
    have w := (hasSum_nat_add_iff' (n+1)).mpr sum.hasSum
    have hn := w.summable.norm
    have e := h.stages s K b (n+1)
    rw [e, Option.getD_some]
    change ‖(∑' i, f i) - ∑ i ∈ Finset.range (n+1), f i‖ ≤ _
    rw [← w.tsum_eq, ← (z.mul_right C).tsum_eq]
    exact (norm_tsum_le_tsum_norm hn).trans
      (Summable.tsum_le_tsum (fun i => dom _) hn (z.mul_right C).summable)

#qsym_check_axioms Follows.bounded
#qsym_check_axioms chart
#qsym_check_axioms Follows.stages
#qsym_check_axioms Follows.law
#qsym_check_axioms Follows.affine
end UniformExit
end QSym.Distribution
