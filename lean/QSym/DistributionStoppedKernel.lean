import QSym.DistributionAtomicKernelRules
import QSym.DistributionForwardReturn

/-! Eliminate a terminal row from a recursive kernel. The remaining equation
can use both rows, with arbitrary monotone dependence on the continuation. -/
noncomputable section
namespace QSym.Distribution.Atomic
open scoped ENNReal

/-- Restore the terminal row while varying the other row. -/
def KernelMap.withTerminal (stop : Bool) (seed : Model α) : Model α →o Kernel Bool α where
  toFun k b := if b = stop then seed else k
  monotone' _ _ h b := by by_cases e : b = stop <;> simp [e, h]

/-- A terminal boolean state reduces a two-row system to the least fixed point
of its other row with the terminal value substituted for every call to it. -/
theorem KernelMap.twoRow_lfp (step : KernelMap Bool α) (stop : Bool) (seed : Model α)
    (done : ∀ k, step k stop = seed) :
    let extend := withTerminal stop seed
    let row := (Pi.evalOrderHom (!stop)).comp step
    step.lfp = extend (row.comp extend).lfp := by
  let extend := withTerminal stop seed
  let row := (Pi.evalOrderHom (!stop)).comp step
  have splitStep : extend.comp row = step := by
    apply OrderHom.ext
    funext k b
    by_cases h : b = stop
    · simp [extend, withTerminal, h, done]
    · have other : b = !stop := by cases b <;> cases stop <;> simp_all
      simp [extend, withTerminal, row, h, other]
  exact (congrArg OrderHom.lfp splitStep.symm).trans (extend.map_lfp_comp row).symm

/-- A weighted call to the terminal state contributes the same seed at each
retry. Both coefficients can be unbounded in the model. -/
theorem KernelMap.stopped_retry_lfp (step : KernelMap Bool α) (stop : Bool) (seed : Model α)
    (rate weight : ℝ≥0∞) (done : ∀ k, step k stop = seed)
    (again : ∀ k, step k (!stop) = strictRetryStep (scaleModel weight (k stop)) rate (k (!stop))) :
    step.lfp (!stop) = (strictRetryStep (scaleModel weight seed) rate).lfp := by
  let extend := withTerminal stop seed
  let row := (Pi.evalOrderHom (!stop)).comp step
  have closed : row.comp extend = strictRetryStep (scaleModel weight seed) rate := by
    apply OrderHom.ext
    funext k
    exact (again (extend k)).trans (by simp [extend, withTerminal])
  rw [twoRow_lfp step stop seed done]
  change extend (row.comp extend).lfp (!stop) = _
  rw [closed]
  simp [extend, withTerminal]

/-- The first retry row sees an empty terminal call. Once this round is
removed, every stage is the ordinary single-state retry stage. -/
theorem KernelMap.stopped_retry_stages (step : KernelMap Bool α) (stop : Bool) (seed : Model α)
    (rate weight : ℝ≥0∞) (done : ∀ k, step k stop = seed)
    (again : ∀ k, step k (!stop) = strictRetryStep (scaleModel weight (k stop)) rate (k (!stop))) (n : ℕ) :
    (step^[n+1] ⊥) (!stop) = (strictRetryStep (scaleModel weight seed) rate)^[n] ⊥ := by
  induction n with
  | zero =>
    change step ⊥ (!stop) = ⊥
    rw [again]
    exact Prod.ext (funext fun y => by change weight * 0 + rate * 0 = 0; simp)
      (Set.union_self _)
  | succ n ih =>
    have terminal : (step^[n+1] ⊥) stop = seed := by rw [Function.iterate_succ_apply', done]
    rw [Function.iterate_succ_apply' _ (n+1), again, terminal, ih, Function.iterate_succ_apply']

/-- A realized limit is the ordinary kernel value regardless of how many
finite stages were needed to reach the same outcome weights and visits. -/
theorem kernelValueAt_of_realize {body : (ι → Option (D α)) → ι → Option (D α)} {x : ι}
    {m : Model α} {d : D α} (limit : kernelModelAt body x = some m) (present : realize m = some d) :
    kernelValueAt body x = some d := by
  obtain ⟨s, hs, eq⟩ := limitModel_eq_some_iff.mp limit
  rw [kernelValueAt, limitValue_eq hs, eq, realizeChain_of_some present]

/-- If a missing continuation throughout a closed set leaves every row
missing there, the flat computation cannot complete at any of its states. -/
theorem programValueAt_of_strict_on (p : Recursion.Program ι (D α) (D α)) (live : Set ι)
    (strict : ∀ k, (∀ y ∈ live, k y = none) → ∀ x ∈ live, p.eval k x = none) {x : ι} (hx : x ∈ live) :
    programValueAt p x = kernelValueAt (fun k y => p.eval k y) x := by
  classical
  have stages (n : ℕ) : ∀ y ∈ live, (FixedPoint.approx p.functional n y).toOption = none := by
    induction n with
    | zero => exact fun _ _ => Part.toOption_eq_none_iff.mpr (fun h => h.elim)
    | succ n ih =>
      intro y hy
      rw [FixedPoint.approx, Function.iterate_succ_apply']
      exact (p.toOption_continuous y _).trans (strict _ ih y hy)
  cases h : FixedPoint.value p.functional x with
  | none => rw [programValueAt, h]; rfl
  | some d =>
    obtain ⟨n, hn⟩ := (FixedPoint.value_eq_some_iff _ _ _).mp h
    exact Option.noConfusion ((Part.toOption_eq_some_iff.mpr hn).symm.trans (stages n x hx))

/-- If any recursive call at this state must already have returned at this
same state, no finite unfolding can produce a completed flat value there. -/
theorem programValueAt_of_strict_self (p : Recursion.Program ι (D α) (D α)) (x : ι)
    (strict : ∀ k, k x = none → p.eval k x = none) :
    programValueAt p x = kernelValueAt (fun k y => p.eval k y) x :=
  programValueAt_of_strict_on p {x} (fun k absent y hy => by
    have eq : y = x := Set.mem_singleton_iff.mp hy
    subst y
    exact strict k (absent x rfl)) rfl

end QSym.Distribution.Atomic
