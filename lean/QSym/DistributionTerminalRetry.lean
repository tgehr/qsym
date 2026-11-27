import QSym.DistributionStoppedKernel
import QSym.DistributionUniformKernel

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

private theorem twoCalls_value (stop first : Bool) (seed : Option (D α)) (r q : ℝ)
    (r0 : 0 ≤ r) (r1 : r < 1) (q0 : 0 ≤ q) (adm : Admissible seed) :
    programValueAt (twoCalls stop first seed (some r) (some q)) (!stop) =
      retryValue (some r) (scaleValue (some q) seed) := by
  let p := twoCalls stop first seed (some r) (some q)
  have strict (k : Bool → Option (D α)) (h : k (!stop) = none) : p.eval k (!stop) = none := by
    rw [twoCalls_again, h, affineRow_missing]
  rw [programValueAt_of_strict_self p (!stop) strict]
  dsimp only [p]
  cases seed with
  | none =>
    apply limitValue_missing (n := 2)
    rw [iterateKernel, twoCalls_again]
    have missing : iterateKernel (fun k b => (twoCalls stop first (none : Option (D α)) (some r) (some q)).eval k b) 1 stop = none :=
      twoCalls_done ..
    rw [missing, scale_none_right]
    cases first <;> simp only [affineRow, Bool.false_eq_true, if_false, if_true, add_none_left, add_none_right]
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
  let p := twoCalls stop first seed (some (r : ℝ)) (some (q : ℝ))
  have source (k) : some (body k) = some (fun b => p.eval k b) := by
    apply congrArg some
    funext b
    by_cases h : b = stop
    · subst b; exact (done k).trans (twoCalls_done ..).symm
    · have other : b = !stop := by cases b <;> cases stop <;> simp_all
      exact other ▸ (again k).trans (twoCalls_again ..).symm
  rw [functionValue_program p _ source]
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

end QSym.Distribution.Atomic
