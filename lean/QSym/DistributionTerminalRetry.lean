import QSym.DistributionStoppedKernel
import QSym.DistributionUniformKernel
import QSym.DistributionDelayedObservation

/-! Ordinary function fixed points with two recursive calls from one state.
One call retries and the other returns its terminal seed after one step. -/
noncomputable section
namespace QSym.Distribution.Atomic
open scoped ENNReal

private def twoCalls (stop first : Bool) (seed : Option (D α)) (rate weight : Option ℝ) :
    Recursion.Program Bool (D α) (D α) :=
  let scaled (r : Option ℝ) (b : Bool) : Recursion.Program Bool (D α) (D α) :=
    .binary scaleValue (fun _ => rfl) scale_none_right (.constant fun _ => r) (.call (.constant fun _ => some b))
  let add (a b : Recursion.Program Bool (D α) (D α)) :=
    Recursion.Program.binary addValue (fun _ => rfl) add_none_right a b
  let r := scaled rate (!stop)
  let w := scaled weight stop
  let row := if first then add r w else add w r
  if stop then .branch (.constant some) (.constant fun _ => seed) row
  else .branch (.constant some) row (.constant fun _ => seed)

private theorem twoCalls_done (stop first : Bool) (seed : Option (D α)) (rate weight : Option ℝ)
    (k : Bool → Option (D α)) : (twoCalls stop first seed rate weight).eval k stop = seed := by
  cases stop <;> rfl

private theorem twoCalls_again (stop first : Bool) (seed : Option (D α)) (rate weight : Option ℝ)
    (k : Bool → Option (D α)) : (twoCalls stop first seed rate weight).eval k (!stop) =
    affineRow first (scaleValue weight (k stop)) rate (k (!stop)) := by
  cases stop <;> cases first <;> rfl

private def twoCallMap (stop : Bool) (seed : Model α) (rate weight : ℝ≥0∞) : KernelMap Bool α :=
  KernelMap.branch (fun b => b == stop) (OrderHom.const _ (fun _ => seed))
    ((KernelMap.scale (fun _ => weight) (KernelMap.call fun _ => stop)).add
     (KernelMap.scale (fun _ => rate) (KernelMap.call fun _ => !stop)))

private theorem twoCallMap_done (stop : Bool) (m : Model α) (r q : ℝ≥0∞) (k : Kernel Bool α) :
    twoCallMap stop m r q k stop = m := by simp [twoCallMap, KernelMap.branch]

private theorem twoCallMap_again (stop : Bool) (m : Model α) (r q : ℝ≥0∞) (k : Kernel Bool α) :
    twoCallMap stop m r q k (!stop) = strictRetryStep (scaleModel q (k stop)) r (k (!stop)) := by
  cases stop <;> rfl

private theorem twoCallRule (stop first : Bool) (d : D α) (m : Model α) (hd : Presents d m)
    (r q : ℝ) (r0 : 0 ≤ r) (q0 : 0 ≤ q) :
    KernelRule Set.univ Set.univ
      (fun k b => (twoCalls stop first (some d) (some r) (some q)).eval k b)
      (twoCallMap stop m (ENNReal.ofReal r) (ENNReal.ofReal q)) := by
  refine ⟨KernelMap.branch_continuous _ OmegaCompletePartialOrder.ωScottContinuous.const
    (KernelMap.add_continuous (KernelMap.scale_continuous _ ?_) (KernelMap.scale_continuous _ ?_)), ?_⟩
  · exact (KernelRule.call (fun _ => stop) (Set.mapsTo_univ _ _ : Set.MapsTo _ Set.univ Set.univ)).continuous
  · exact (KernelRule.call (fun _ => !stop) (Set.mapsTo_univ _ _ : Set.MapsTo _ Set.univ Set.univ)).continuous
  intro k a ha b _
  by_cases terminal : b = stop
  · subst b
    exact ⟨d, twoCalls_done .., (twoCallMap_done ..).symm ▸ hd⟩
  · have other : b = !stop := by cases b <;> cases stop <;> simp_all
    subst b
    obtain ⟨e, he, pe⟩ := ha stop (Set.mem_univ _)
    obtain ⟨s, hs, ps⟩ := ha (!stop) (Set.mem_univ _)
    rw [twoCalls_again, twoCallMap_again, he, hs]
    have exit := presents_scale pe q0
    have retry := presents_scale ps r0
    cases first with
    | false => exact ⟨_, rfl, presents_sum exit retry⟩
    | true =>
      refine ⟨_, rfl, ?_⟩
      have order := presents_sum retry exit
      exact (show sumModel (scaleModel (ENNReal.ofReal r) (a (!stop))) (scaleModel (ENNReal.ofReal q) (a stop)) =
        strictRetryStep (scaleModel (ENNReal.ofReal q) (a stop)) (ENNReal.ofReal r) (a (!stop)) from
        Prod.ext (funext fun _ => add_comm _ _) (Set.union_comm _ _)) ▸ order

private theorem twoCalls_kernel (stop first : Bool) (seed : Option (D α)) (r q : Option ℝ) :
    let p := twoCalls stop first seed r q
    programValueAt p (!stop) = kernelValueAt (fun k b => p.eval k b) (!stop) := by
  apply programValueAt_of_strict_self
  intro k h
  rw [twoCalls_again, h, affineRow_missing]

private theorem twoCalls_missing_seed (stop first : Bool) (r q : Option ℝ) :
    kernelValueAt (fun k b => (twoCalls stop first (none : Option (D α)) r q).eval k b) (!stop) = none := by
  apply limitValue_missing (n := 2)
  rw [iterateKernel, twoCalls_again]
  have missing : iterateKernel (fun k b => (twoCalls stop first (none : Option (D α)) r q).eval k b) 1 stop = none :=
    twoCalls_done ..
  rw [missing, scale_none_right]
  cases first <;> simp only [affineRow, Bool.false_eq_true, if_false, if_true, add_none_left, add_none_right]

private theorem twoCalls_value (stop first : Bool) (seed : Option (D α)) (r q : ℝ)
    (r0 : 0 ≤ r) (r1 : r < 1) (q0 : 0 ≤ q) (adm : Admissible seed) :
    programValueAt (twoCalls stop first seed (some r) (some q)) (!stop) =
      retryValue (some r) (scaleValue (some q) seed) := by
  rw [twoCalls_kernel]
  cases seed with
  | none => exact twoCalls_missing_seed ..
  | some d =>
    obtain ⟨m, hd⟩ := adm d rfl
    let g := twoCallMap stop m (ENNReal.ofReal r) (ENNReal.ofReal q)
    have limit := (twoCallRule stop first d m hd r q r0 q0).lfp (Set.mem_univ (!stop))
    have reduced := KernelMap.stopped_retry_lfp g stop m _ _ (fun k => twoCallMap_done _ _ _ _ k) (fun k => twoCallMap_again _ _ _ _ k)
    have hw := presents_scale hd q0
    obtain ⟨e, he, _⟩ := realize_presents (hw.retry r0 r1)
    change kernelValueAt _ (!stop) = retryValue (some r) (some (.scale q d))
    rw [retry_eq_chain hw r0, realizeChain_of_some he]
    apply kernelValueAt_of_realize limit
    exact reduced.symm ▸ he

private theorem functionValue_twoCalls (stop first : Bool) (seed : Option (D α)) (rate weight : Option ℝ)
    (body : (Bool → Option (D α)) → Bool → Option (D α)) (done : ∀ k, body k stop = seed)
    (again : ∀ k, body k (!stop) = affineRow first (scaleValue weight (k stop)) rate (k (!stop))) :
    functionValue (some (fun k => some (body k))) = some (programValueAt (twoCalls stop first seed rate weight)) := by
  apply functionValue_program
  intro k
  apply congrArg some
  funext b
  by_cases h : b = stop
  · subst b; exact (done k).trans (twoCalls_done ..).symm
  · have other : b = !stop := by cases b <;> cases stop <;> simp_all
    exact other ▸ (again k).trans (twoCalls_again ..).symm

/-- The source can provide its two rows separately. A completed terminal
distribution keeps its presentation. The retrying row uses the model limit. -/
theorem functionValue_terminal_retry (stop first : Bool) (seed : Option (D α)) (rate weight : Option ℝ)
    (r q : ℚ) (r0 : 0 ≤ r) (r1 : r < 1) (q0 : 0 ≤ q)
    (hr : rate = some (r : ℝ)) (hq : weight = some (q : ℝ)) (adm : Admissible seed)
    (body : (Bool → Option (D α)) → Bool → Option (D α))
    (done : ∀ k, body k stop = seed)
    (again : ∀ k, body k (!stop) = affineRow first (scaleValue weight (k stop)) rate (k (!stop))) :
    functionValue (some (fun k => some (body k))) = some (fun b =>
      returnChoice stop (some b) seed (retryValue rate (scaleValue weight seed))) := by
  subst rate weight
  rw [functionValue_twoCalls stop first seed _ _ body done again]
  apply congrArg some
  funext b
  by_cases h : b = stop
  · subst b
    rw [ForwardTrace.value (ForwardTrace.stop (twoCalls_done stop first seed _ _))]
    cases stop <;> rfl
  · have other : b = !stop := by cases b <;> cases stop <;> simp_all
    subst b
    rw [twoCalls_value stop first seed _ _ (by exact_mod_cast r0) (by exact_mod_cast r1) (by exact_mod_cast q0) adm]
    cases stop <;> rfl

/-- Negative coefficients already invalidate the first zero-initialized row,
even if all the atomic charges in that row happen to vanish. -/
private theorem twoCalls_negative (stop first : Bool) (seed : Option (D α)) (r q : ℝ)
    (bad : ¬ (0 ≤ r ∧ 0 ≤ q)) :
    kernelValueAt (fun k b => (twoCalls stop first seed (some r) (some q)).eval k b) (!stop) = none := by
  let d : D α := if first then .add (.scale r .zero) (.scale q .zero) else .add (.scale q .zero) (.scale r .zero)
  have signs {a b : ℝ} {k : Weights α} (h : Represents (.add (.scale a .zero) (.scale b .zero)) k) : 0 ≤ a ∧ 0 ≤ b := by
    cases h with | add u v => cases u with | scale ha _ => cases v with | scale hb _ => exact ⟨ha, hb⟩
  apply limitValue_unrepresented (n := 1) (d := d)
  · rw [iterateKernel, twoCalls_again]; cases first <;> rfl
  · intro _ h
    cases first with
    | false => exact bad ⟨(signs h).2, (signs h).1⟩
    | true => exact bad (signs h)

private theorem one_round_missing (stop first : Bool) (seed : Option (D α)) (r q : Option ℝ)
    (bad : r = none ∨ q = none) :
    kernelValueAt (fun k b => (twoCalls stop first seed r q).eval k b) (!stop) = none := by
  apply limitValue_missing (n := 1)
  rw [iterateKernel, twoCalls_again]
  rcases bad with h | h <;> subst_vars <;> cases first <;>
    simp [affineRow, scaleValue, add_none_right, add_none_left]

private def DelayInvariant (o : Option (D α) → β) : Prop :=
  ∀ {u v : ℕ → Option (D α)} {s t : ℕ → Model α}, Approximates u s → Approximates v t →
    u 0 = some .zero → v 0 = some .zero → (∀ n, s (n+1) = t n) → o (limitValue u) = o (limitValue v)

private theorem observed_twoCalls (o : Option (D α) → β) (delay : DelayInvariant o) (stop first : Bool)
    (s : Option (D α)) (r q : Option ℝ) (adm : Admissible s) :
    o (programValueAt (twoCalls stop first s r q) (!stop)) = o (retryValue r (scaleValue q s)) := by
  rw [twoCalls_kernel]
  cases r with
  | none => rw [one_round_missing _ _ _ _ _ (Or.inl rfl)]; rfl
  | some r =>
    cases q with
    | none => rw [one_round_missing _ _ _ _ _ (Or.inr rfl)]; rfl
    | some q =>
      by_cases r0 : 0 ≤ r
      · by_cases q0 : 0 ≤ q
        · cases s with
          | none => rw [twoCalls_missing_seed]; rfl
          | some d =>
            obtain ⟨m, hd⟩ := adm d rfl
            have hw := presents_scale hd q0
            have hr := hw.approximates_retry r0
            let g := twoCallMap stop m (ENNReal.ofReal r) (ENNReal.ofReal q)
            have stages := KernelMap.stopped_retry_stages g stop m _ _
              (fun k => twoCallMap_done _ _ _ _ k) (fun k => twoCallMap_again _ _ _ _ k)
            have left := (twoCallRule stop first d m hd r q r0 q0).approximates (Set.mem_univ (!stop))
            have target : retryValue (some r) (some (.scale q d)) = limitValue (fun n => some (approximate (.scale q d) r n)) := by
              rw [retry_eq_chain hw r0, limitValue_eq hr, fixedPoints.lfp_eq_sSup_iterate _ (strictRetry_continuous ..)]
            exact (delay left hr rfl rfl stages).trans (congrArg o target.symm)
        · rw [twoCalls_negative _ _ _ _ _ (fun h => q0 h.2)]
          cases s with
          | none => rfl
          | some d =>
            change o none = o (retryValue _ (some (.scale q d)))
            rw [retry_unrepresented _ (fun _ h => by cases h with | scale le _ => exact q0 le)]
      · rw [twoCalls_negative _ _ _ _ _ (fun h => r0 h.1), retry_negative (lt_of_not_ge r0)]

private theorem apply_twoCalls_observed (o : Option (D α) → β) (delay : DelayInvariant o)
    (stop first : Bool) (seed : Option (D α)) (rate weight : Option ℝ) (adm : Admissible seed)
    (body : (Bool → Option (D α)) → Bool → Option (D α))
    (done : ∀ k, body k stop = seed)
    (again : ∀ k, body k (!stop) = affineRow first (scaleValue weight (k stop)) rate (k (!stop))) (input : Option Bool) :
    o ((functionValue (some (fun k => some (body k)))).bind (fun f => input.bind f)) =
    o (input.bind (fun b => returnChoice stop (some b) seed (retryValue rate (scaleValue weight seed)))) := by
  rw [functionValue_twoCalls stop first seed rate weight body done again]
  cases input with
  | none => rfl
  | some b =>
    by_cases h : b = stop
    · subst b
      simp only [Option.some_bind, ForwardTrace.value (ForwardTrace.stop (twoCalls_done stop first seed rate weight))]
      cases stop <;> rfl
    · have other : b = !stop := by cases b <;> cases stop <;> simp_all
      subst b
      simpa only [Option.some_bind, show returnChoice stop (some (!stop)) seed (retryValue rate (scaleValue weight seed)) =
        retryValue rate (scaleValue weight seed) by cases stop <;> rfl] using observed_twoCalls o delay stop first seed rate weight adm

/-- Weighting and binding can query a two-call loop at any partial real rates.
For a noncontracting loop the relative grouping of signed outcomes is preserved. -/
theorem CountableObservation.terminal_retry {o : Option (D α) → Option ℝ} (obs : CountableObservation o)
    (stop first : Bool) (seed : Option (D α)) (rate weight : Option ℝ) (adm : Admissible seed)
    (body : (Bool → Option (D α)) → Bool → Option (D α))
    (done : ∀ k, body k stop = seed)
    (again : ∀ k, body k (!stop) = affineRow first (scaleValue weight (k stop)) rate (k (!stop))) (input : Option Bool) :
    o ((functionValue (some (fun k => some (body k)))).bind (fun f => input.bind f)) =
    o (input.bind (fun b => returnChoice stop (some b) seed (retryValue rate (scaleValue weight seed)))) :=
  apply_twoCalls_observed o (fun a b az bz => obs.delayed a b az bz 1) stop first seed rate weight adm body done again input

theorem density_terminal_retry (x : Option ℝ) (stop first : Bool) (seed : Option (D ℝ)) (rate weight : Option ℝ)
    (adm : Admissible seed) (body : (Bool → Option (D ℝ)) → Bool → Option (D ℝ)) (done : ∀ k, body k stop = seed)
    (again : ∀ k, body k (!stop) = affineRow first (scaleValue weight (k stop)) rate (k (!stop))) (input : Option Bool) :
    densityAtValue ((functionValue (some (fun k => some (body k)))).bind (fun f => input.bind f)) x =
    densityAtValue (input.bind (fun b => returnChoice stop (some b) seed (retryValue rate (scaleValue weight seed)))) x :=
  apply_twoCalls_observed (fun d => densityAtValue d x) (fun a b az bz shift => density_limitValue_delayed a b az bz 1 shift x)
    stop first seed rate weight adm body done again input

end QSym.Distribution.Atomic
