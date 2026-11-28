import QSym.DistributionProjection
import QSym.DistributionStoppedKernel
import QSym.DistributionDelayedObservation
import QSym.DistributionKernelEquivalence
import QSym.AxiomCheck

noncomputable section
namespace BranchingKernelTest
open QSym.Distribution QSym.Distribution.Atomic
open scoped ENNReal

/- A state-indexed program with two distinct recursive calls. -/
private def body (k : Bool → Option (D Unit)) (stop : Bool) : Option (D Unit) :=
  (some stop).bind fun done => if done then diracValue (some ()) else
    addValue (scaleValue (some (1/2)) (k false)) (scaleValue (some (1/4)) (k true))

private def atomAtStop : Kernel Bool Unit := fun _ => (atom (), {()})

private def step : KernelMap Bool Unit := KernelMap.branch id (OrderHom.const _ atomAtStop)
  ((KernelMap.scale (fun _ => ENNReal.ofReal (1/2 : ℝ)) (KernelMap.call fun _ => false)).add
   (KernelMap.scale (fun _ => ENNReal.ofReal (1/4 : ℝ)) (KernelMap.call fun _ => true)))

theorem source : KernelRule Set.univ Set.univ body step := by
  refine KernelRule.branch id (fun _ _ => rfl) ?_ ?_
  · exact KernelRule.seed fun x _ => ⟨_, rfl, Represents.dirac (), visited_dirac ()⟩
  · apply KernelRule.add
    · exact (KernelRule.call (fun _ => false) (fun _ _ => Set.mem_univ _)).scale (fun _ => 1/2)
        (fun _ _ => ⟨rfl, by norm_num⟩)
    · exact (KernelRule.call (fun _ => true) (fun _ _ => Set.mem_univ _)).scale (fun _ => 1/4)
        (fun _ _ => ⟨rfl, by norm_num⟩)

theorem semantics (stop : Bool) : kernelModelAt body stop = some (step.lfp stop) :=
  source.lfp (Set.mem_univ stop)

/-- The terminal call contributes 1/4 at each retry. Eliminating that state
gives the one-state geometric kernel, including its visited outcomes. -/
private theorem false_model : step.lfp false =
    (strictRetryStep (scaleModel (ENNReal.ofReal (1/4 : ℝ)) (atomAtStop true)) (ENNReal.ofReal (1/2 : ℝ))).lfp :=
  KernelMap.stopped_retry_lfp step true (atomAtStop true) _ _ (fun _ => rfl) (fun _ =>
    Prod.ext (funext (fun _ => add_comm _ _)) (Set.union_comm _ _))

theorem false_mass : (step.lfp false).1 () = 1/2 := by
  rw [false_model, strictRetry_lfp]
  change (retryStep _ _).lfp () = _
  rw [lfp_retry]
  norm_num [scaleModel, atomAtStop, atom, ENNReal.ofReal_div_of_pos]
  apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
  norm_num [ENNReal.toReal_mul, ENNReal.toReal_inv]

/-- The extra round of the source is observable neither by signed weights
nor by a partial continuation. Compare all countable scalar observations. -/
theorem ordinary_retry_observations {o : Option (D Unit) → Option ℝ} (obs : CountableObservation o) :
    o (kernelValueAt body false) = o (limitValue fun n => some (approximate (.scale (1/4) (.dirac ())) (1/2) n)) := by
  have hd : Presents (.dirac ()) (atomAtStop true) := ⟨Represents.dirac (), visited_dirac ()⟩
  have hw := presents_scale hd (by norm_num : (0 : ℝ) ≤ 1/4)
  apply obs.delayed (source.approximates (Set.mem_univ false))
    (hw.approximates_retry (by norm_num : (0 : ℝ) ≤ 1/2)) rfl rfl 1
  exact KernelMap.stopped_retry_stages step true (atomAtStop true) _ _ (fun _ => rfl)
    (fun _ => Prod.ext (funext (fun _ => add_comm _ _)) (Set.union_comm _ _))

theorem observed_mass : massValue (kernelSeriesAt body false) = some (1/2) := by
  rw [kernel_mass (semantics false), tsum_eq_single () (fun y hy => (hy (Subsingleton.elim y ())).elim), false_mass]
  norm_num [finiteReal, ENNReal.toReal_div]

theorem negative_reward : probe (kernelSeriesAt body false) (fun _ => some (-3)) = some (-3/2) := by
  have charge (v : ℝ) : positiveCharge (step.lfp false).1 (fun _ => v) =
      (1/2) * ENNReal.ofReal v := by
    rw [positiveCharge, tsum_eq_single () (fun y hy => (hy (Subsingleton.elim y ())).elim), false_mass]
  have finite (v : ℝ) : (1/2 : ℝ≥0∞) * ENNReal.ofReal v ≠ ∞ :=
    ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top
  rw [kernel_partial_signed (semantics false) _ (Or.inl (by rw [charge]; exact finite _))]
  simp only [Option.getD_some, charge, finiteReal, if_neg (finite _), ENNReal.toReal_mul]
  norm_num [ENNReal.toReal_div, ENNReal.ofReal_of_nonpos (by norm_num : (-3 : ℝ) ≤ 0),
    QSym.Value.add, QSym.Value.mul]

#qsym_check_axioms negative_reward
#qsym_check_axioms probe_increments_presents

private def zeroBody (_ : Unit → Option (D Bool)) (_ : Unit) : Option (D Bool) := scaleValue (some 0) (diracValue (some true))
private def zeroKernel : Kernel Unit Bool := fun _ => scaleModel 0 (atom true, {true})
private theorem zero_limit : kernelModelAt zeroBody () = some (zeroKernel ()) := by
  have rule : KernelRule Set.univ Set.univ zeroBody (OrderHom.const _ zeroKernel) := by
    apply KernelRule.seed
    intro _ _
    exact ⟨_, rfl, by simpa [zeroKernel] using
      (presents_scale (c := 0) (show Presents (.dirac true) (atom true, {true}) from
        ⟨Represents.dirac _, visited_dirac _⟩) le_rfl)⟩
  have e : (OrderHom.const (Kernel Unit Bool) zeroKernel).lfp = zeroKernel :=
    (OrderHom.const _ zeroKernel).map_lfp.symm
  simpa [e] using rule.lfp (Set.mem_univ ())

theorem missing_at_zero_weight : probe (kernelSeriesAt zeroBody ()) (fun a => if a then none else some 1) = none := by
  rw [kernel_fill zero_limit]
  simp [zeroKernel, scaleModel]

theorem missing_outside_visits : probe (kernelSeriesAt zeroBody ()) (fun a => if a then some 2 else none) = some 0 := by
  rw [kernel_partial_nonnegative zero_limit _ (fun a => by cases a <;> norm_num)]
  simp [zeroKernel, scaleModel, finiteReal]

#qsym_check_axioms observed_mass
#qsym_check_axioms missing_at_zero_weight
#qsym_check_axioms missing_outside_visits
-- A missing argument at the unreachable state does not prevent a call.
theorem partial_argument : KernelRule (α := Unit) {true} {true}
    (fun k x => (if x then some true else none).bind k) (KernelMap.call id) :=
  KernelRule.applyAt id (fun _ hx => hx) (fun x hx => by cases x <;> simp_all)

#qsym_check_axioms partial_argument
#qsym_check_axioms QSym.Distribution.Atomic.KernelRule.lfp
#qsym_check_axioms source
#qsym_check_axioms semantics
#qsym_check_axioms kernelValueAt_of_realize
#qsym_check_axioms programValueAt_of_strict_self
/-- Inserting a unit scale on a call preserves even an untracked kernel.
An arbitrary terminal seed may have no finite atomic presentation. -/
theorem unit_on_recursive_call (s : Option (D α)) (r : Option ℝ) :
    kernelValueAt (fun k (b : Bool) => if b then s else addValue (k false) (scaleValue r (k true))) false =
    kernelValueAt (fun k (b : Bool) => if b then s else addValue (scaleValue (some 1) (k false)) (scaleValue r (k true))) false := by
  apply kernelValueAt_same_models_on _ _ Set.univ _ (Set.mem_univ false)
  intro k l h b _
  cases b with
  | true => exact SameModels.refl _
  | false => exact ((h false (Set.mem_univ _)).trans (SameModels.unit_scale _)).add ((h true (Set.mem_univ _)).scale r)

#qsym_check_axioms unit_on_recursive_call
#qsym_check_axioms ordinary_retry_observations
#qsym_check_axioms density_limitValue_delayed
#qsym_check_axioms false_mass
end BranchingKernelTest

namespace ProjectedProgramTest
open QSym QSym.Distribution QSym.Distribution.Atomic

private def project : ℕ → Option Bool
  | 0 => none
  | 1 => some true
  | _+2 => some false

private def classified {ι α : Type} (decide : ι → Option Bool) (last : ι) (seed : Option (D α)) :
    Recursion.Program ι (D α) (D α) :=
  .branch (.constant decide) (.constant (fun _ => seed))
    (.binary addValue (fun _ => rfl) add_none_right (.call (.constant some)) (.call (.constant (fun _ => some last))))

/-- Zero has a missing guard. One returns an arbitrary seed. All larger
inputs have two recursive calls, to their own state and to state one. -/
theorem projected (s : Option (D α)) :
    let p := classified project 1 s
    let q := classified some true s
    functionValue (some (fun k => some (fun x => p.eval k x))) =
      (functionValue (some (fun l => some (fun b => q.eval l b)))).map (fun small x => (project x).bind small) := by
  apply functionValue_partial_projection project (classified project 1 s) (classified some true s) _ _ (fun _ => rfl) (fun _ => rfl)
  · intro k l agree x b h
    cases b with
    | true => simp [classified, Recursion.Program.eval, h]
    | false => simpa [classified, Recursion.Program.eval, h] using congrArg₂ addValue (agree x false h) (agree 1 true rfl)
  · intro k x h
    simp [classified, Recursion.Program.eval, h]

#qsym_check_axioms projected
end ProjectedProgramTest
