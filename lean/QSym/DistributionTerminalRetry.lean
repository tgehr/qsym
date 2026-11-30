import QSym.DistributionStoppedKernel
import QSym.DistributionUniformKernel
import QSym.DistributionProjection
import QSym.DistributionKernelEquivalence
import QSym.DistributionDelayedObservation

/-! Ordinary function fixed points with two recursive calls from one state.
One call retries and the other returns its terminal seed after one step. -/
noncomputable section
namespace QSym.Distribution.Atomic
open scoped ENNReal

def callWithScale (explicit : Bool) (r : Option ℝ) (d : Option (D α)) :=
  if explicit then scaleValue r d else d

def branchSum (retryFirst : Bool) (retry exit : Option (D α)) :=
  if retryFirst then addValue retry exit else addValue exit retry

/-- A terminal branch and a pair of optionally scaled recursive calls. The
conditional keeps a missing classifier separate from either Boolean class. -/
def classifiedCalls (stop first sr se : Bool) (test : Option Bool) (seed : Option (D α))
    (r q : Option ℝ) (retry exit : Option (D α)) : Option (D α) :=
  let live := branchSum first (callWithScale sr r retry) (callWithScale se q exit)
  if stop then Binding.conditionalValue test seed live else Binding.conditionalValue test live seed

private def classifiedProgram (stop first sr se : Bool) (test : ι → Option Bool) (retry exit : ι → Option ι)
    (seed : ι → Option (D α)) (r q : Option ℝ) : Recursion.Program ι (D α) (D α) :=
  let recur (scaled : Bool) (w : Option ℝ) (next : ι → Option ι) : Recursion.Program ι (D α) (D α) :=
    let call := Recursion.Program.call (.constant next)
    if scaled then .binary scaleValue (fun _ => rfl) scale_none_right (.constant fun _ => w) call else call
  let add (a b : Recursion.Program ι (D α) (D α)) := Recursion.Program.binary addValue (fun _ => rfl) add_none_right a b
  let a := recur sr r retry
  let b := recur se q exit
  let live := if first then add a b else add b a
  if stop then .branch (.constant test) (.constant seed) live
  else .branch (.constant test) live (.constant seed)

private theorem classifiedProgram_eval (stop first sr se : Bool) (test : ι → Option Bool)
    (retry exit : ι → Option ι) (seed : ι → Option (D α)) (r q : Option ℝ) (k : ι → Option (D α)) (x : ι) :
    (classifiedProgram stop first sr se test retry exit seed r q).eval k x =
    classifiedCalls stop first sr se (test x) (seed x) r q ((retry x).bind k) ((exit x).bind k) := by
  cases stop <;> cases first <;> cases sr <;> cases se <;> rfl

private abbrev twoCallsProgram (stop first sr se : Bool) (s : Option (D α)) (r q : Option ℝ) :=
  classifiedProgram stop first sr se some (fun _ => some (!stop)) (fun _ => some stop) (fun _ => s) r q

private abbrev twoCalls (stop first : Bool) (seed : Option (D α)) (rate weight : Option ℝ) :=
  twoCallsProgram stop first true true seed rate weight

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

private theorem optionalCalls_done (stop first sr se : Bool) (s : Option (D α)) (r q : Option ℝ)
    (k : Bool → Option (D α)) : (twoCallsProgram stop first sr se s r q).eval k stop = s := by
  cases stop <;> rfl

private theorem optionalCalls_again (stop first sr se : Bool) (s : Option (D α)) (r q : Option ℝ)
    (k : Bool → Option (D α)) : (twoCallsProgram stop first sr se s r q).eval k (!stop) =
      branchSum first (callWithScale sr r (k (!stop))) (callWithScale se q (k stop)) := by
  cases stop <;> cases first <;> cases sr <;> cases se <;> rfl

/-- Inserting a unit scale on a bare recursive call preserves the whole function.
At the terminal row this keeps the exact returned distribution. At the live row
it preserves every atomic model and visited point of each approximation. -/
theorem functionValue_explicit_calls (stop first sr se : Bool) (s : Option (D α)) (r q : Option ℝ)
    (f g : (Bool → Option (D α)) → Bool → Option (D α))
    (fd : ∀ k, f k stop = s) (gd : ∀ k, g k stop = s)
    (fa : ∀ k, f k (!stop) = branchSum first (callWithScale sr r (k (!stop))) (callWithScale se q (k stop)))
    {unit : Option ℝ} (ga : ∀ k, g k (!stop) = branchSum first (scaleValue (if sr then r else unit) (k (!stop)))
      (scaleValue (if se then q else unit) (k stop))) (unit_eq : unit = some 1 := by rfl) :
    functionValue (some (fun k => some (f k))) = functionValue (some (fun k => some (g k))) := by
  subst unit
  let p := twoCallsProgram stop first sr se s r q
  let t := twoCallsProgram stop first true true s (if sr then r else some 1) (if se then q else some 1)
  have other {b : Bool} (h : b ≠ stop) : b = !stop := by cases b <;> cases stop <;> simp_all
  have fp (k) : some (f k) = some (fun b => p.eval k b) := by
    apply congrArg some; funext b
    by_cases h : b = stop
    · subst b; exact (fd k).trans (optionalCalls_done ..).symm
    · rw [other h]; exact (fa k).trans (optionalCalls_again ..).symm
  have gp (k) : some (g k) = some (fun b => t.eval k b) := by
    apply congrArg some; funext b
    by_cases h : b = stop
    · subst b; exact (gd k).trans (optionalCalls_done ..).symm
    · rw [other h]; exact (ga k).trans (optionalCalls_again stop first true true s _ _ k).symm
  rw [functionValue_program p _ fp, functionValue_program t _ gp]
  apply congrArg some; funext b
  by_cases terminal : b = stop
  · subst b; exact (ForwardTrace.stop (p := p) (optionalCalls_done stop first sr se s r q)).value.trans
      (ForwardTrace.stop (p := t) (optionalCalls_done stop first true true s _ _)).value.symm
  rw [other terminal]
  have strict (a e : Bool) (u v : Option ℝ) (k : Bool → Option (D α)) (h : k (!stop) = none) :
      (twoCallsProgram stop first a e s u v).eval k (!stop) = none := by
    rw [optionalCalls_again, h]; cases a <;> cases first <;> simp [branchSum, callWithScale, scale_none_right, add_none_left, add_none_right]
  rw [programValueAt_of_strict_self p _ (strict sr se r q), programValueAt_of_strict_self t _ (strict true true _ _)]
  apply kernelValueAt_same_models_on _ _ Set.univ _ (Set.mem_univ _)
  intro k l agree x _
  by_cases h : x = stop
  · subst x; rw [show p.eval k stop = s from optionalCalls_done .., show t.eval l stop = s from optionalCalls_done ..]; exact SameModels.refl _
  rw [other h, show p.eval k (!stop) = _ from optionalCalls_again stop first sr se s r q k, show t.eval l (!stop) = _ from optionalCalls_again stop first true true s _ _ l]
  have call (flag : Bool) (w : Option ℝ) (b : Bool) : SameModels (callWithScale flag w (k b))
      (scaleValue (if flag then w else some 1) (l b)) := by
    cases flag with
    | false => exact (agree b (Set.mem_univ _)).trans (SameModels.unit_scale _)
    | true => exact (agree b (Set.mem_univ _)).scale w
  cases first with
  | true => exact (call sr r (!stop)).add (call se q stop)
  | false => exact (call se q stop).add (call sr r (!stop))

/-- Compare the two predicates on the live branch. A missing input or an
unused terminal transition places no demand on the successor. -/
theorem class_preserved_on_retry (stop : Bool) (test after : Option Bool)
    (check : (if stop then Binding.conditionalValue test (some true) after
      else Binding.conditionalValue test after (some false)) = test)
    (live : test = some (!stop)) : after = some (!stop) := by
  subst test
  cases stop <;> exact check

/-- A partial successor has the same class as its unguarded value if the
guard is true on the live branch. The certificate remains partial wherever
the classifier itself is missing. -/
theorem classify_guard_on_retry (stop : Bool) (p c : Option Bool) (v : Option ι) (test : ι → Option Bool)
    (admitted : (if stop then Binding.conditionalValue p (some true) c
      else Binding.conditionalValue p c (some true)) = p.bind (fun _ => some true))
    (live : p = some (!stop)) : (Binding.guardValue c v).bind test = v.bind test := by
  have present : c = some true := by subst p; cases stop <;> exact admitted
  rw [present]
  rfl

/-- Quotient a branching program by a partial Boolean classifier. The two
successor classes need to be certified only on the live branch. -/
theorem functionValue_classified_calls (stop first sr se : Bool) (test : ι → Option Bool)
    (retry exit : ι → Option ι) (s : Option (D α)) (r q : Option ℝ)
    (f : (ι → Option (D α)) → ι → Option (D α)) (g : (Bool → Option (D α)) → Bool → Option (D α))
    (source : ∀ k x, f k x = classifiedCalls stop first sr se (test x) s r q ((retry x).bind k) ((exit x).bind k))
    (target : ∀ l b, g l b = classifiedCalls stop first sr se (some b) s r q (l b) (l stop))
    (retries : ∀ x, test x = some (!stop) → (retry x).bind test = some (!stop))
    (exits : ∀ x, test x = some (!stop) → (exit x).bind test = some stop) :
    functionValue (some (fun k => some (f k))) = some (fun x =>
      (functionValue (some (fun l => some (g l)))).bind (fun small => (test x).bind small)) := by
  let p := classifiedProgram stop first sr se test retry exit (fun _ => s) r q
  let t := classifiedProgram stop first sr se some some (fun _ => some stop) (fun _ => s) r q
  have left (k) : some (f k) = some (fun x => p.eval k x) :=
    congrArg some (funext fun x => (source k x).trans (classifiedProgram_eval stop first sr se test retry exit (fun _ => s) r q k x).symm)
  have right (l) : some (g l) = some (fun b => t.eval l b) :=
    congrArg some (funext fun b => (target l b).trans (classifiedProgram_eval stop first sr se some some (fun _ => some stop) (fun _ => s) r q l b).symm)
  have eqn := functionValue_partial_projection test p t _ _ left right
  apply Eq.trans (eqn ?_ ?_)
  · rw [functionValue_program t _ right]
    rfl
  · intro k l agree x b hx
    have atInput (u : Option ι) (j : Bool) (h : u.bind test = some j) : u.bind k = l j := by
      cases u with
      | none => contradiction
      | some z => exact agree z j h
    rw [classifiedProgram_eval, classifiedProgram_eval, hx]
    by_cases done : b = stop
    · subst b
      cases stop <;> rfl
    · have other : b = !stop := by cases b <;> cases stop <;> simp_all
      subst b
      rw [atInput _ _ (retries x hx), atInput _ _ (exits x hx)]
      rfl
  · intro k x missing
    rw [classifiedProgram_eval, missing]
    cases stop <;> rfl

/-- A live state may have its own terminal successor. If retrying preserves
the distribution sampled at that successor, the live computation reduces to
a Boolean retry with that state's sample. Terminal states keep their own return. -/
theorem functionValue_classified_samples (stop first sr se : Bool) (test : ι → Option Bool)
    (retry exit : ι → Option ι) (seed sample : ι → Option (D α)) (r q : Option ℝ)
    (f : (ι → Option (D α)) → ι → Option (D α)) (g : ι → (Bool → Option (D α)) → Bool → Option (D α))
    (source : ∀ k i, f k i = classifiedCalls stop first sr se (test i) (seed i) r q
      ((retry i).bind k) ((exit i).bind k))
    (target : ∀ i l b, g i l b = classifiedCalls stop first sr se (some b) (sample i) r q (l b) (l stop))
    (retries : ∀ i, test i = some (!stop) → (retry i).bind test = some (!stop))
    (exits : ∀ i, test i = some (!stop) → (exit i).bind test = some stop)
    (sampled : ∀ i, test i = some (!stop) → (exit i).bind seed = sample i)
    (invariant : ∀ i, test i = some (!stop) → (retry i).bind sample = sample i) :
    functionValue (some (fun k => some (f k))) = some (fun i =>
      let live := (functionValue (some (fun l => some (g i l)))).bind (fun small => small (!stop))
      if stop then Binding.conditionalValue (test i) (seed i) live
      else Binding.conditionalValue (test i) live (seed i)) := by
  let p := classifiedProgram stop first sr se test retry exit seed r q
  have body (k) : some (f k) = some (fun i => p.eval k i) :=
    congrArg some (funext fun i => (source k i).trans
      (classifiedProgram_eval stop first sr se test retry exit seed r q k i).symm)
  rw [functionValue_program p _ body]
  apply congrArg some
  funext x
  let t := classifiedProgram stop first sr se some some (fun _ => some stop) (fun _ => sample x) r q
  have smallBody (l) : some (g x l) = some (fun b => t.eval l b) :=
    congrArg some (funext fun b => (target x l b).trans
      (classifiedProgram_eval stop first sr se some some (fun _ => some stop) (fun _ => sample x) r q l b).symm)
  rw [functionValue_program t _ smallBody]
  change programValueAt p x = if stop then Binding.conditionalValue (test x) (seed x) (programValueAt t (!stop))
    else Binding.conditionalValue (test x) (programValueAt t (!stop)) (seed x)
  cases hx : test x with
  | none =>
    have done (k) : p.eval k x = none := by rw [classifiedProgram_eval, hx]; cases stop <;> rfl
    cases stop <;> exact (ForwardTrace.stop done).value
  | some side =>
    by_cases terminal : side = stop
    · subst side
      have done (k) : p.eval k x = seed x := by rw [classifiedProgram_eval, hx]; cases stop <;> rfl
      cases stop <;> exact (ForwardTrace.stop done).value
    · have other : side = !stop := by cases side <;> cases stop <;> simp_all
      subst side
      have different : (!stop) ≠ stop := by cases stop <;> decide
      let rel (i : ι) (b : Bool) := test i = some b ∧ (if b = stop then seed i else sample i) = sample x
      have rows (k l) (agree : ∀ i b, rel i b → k i = l b) (i b) (h : rel i b) : p.eval k i = t.eval l b := by
        rw [classifiedProgram_eval, classifiedProgram_eval, h.1]
        by_cases ended : b = stop
        · subst b
          have same : seed i = sample x := by simpa only [if_pos rfl] using h.2
          cases stop <;> exact same
        · have active : b = !stop := by cases b <;> cases stop <;> simp_all
          subst b
          have same : sample i = sample x := by simpa only [if_neg different] using h.2
          have recClass := retries i h.1
          have recSample := invariant i h.1
          have again : (retry i).bind k = l (!stop) := by
            cases jump : retry i with
            | none => simp [jump] at recClass
            | some j =>
              have saved : sample j = sample i := by simpa [jump] using recSample
              exact agree j (!stop) ⟨by simpa [jump] using recClass, by simpa only [if_neg different] using saved.trans same⟩
          have endClass := exits i h.1
          have endSample := sampled i h.1
          have last : (exit i).bind k = l stop := by
            cases jump : exit i with
            | none => simp [jump] at endClass
            | some j =>
              have saved : seed j = sample i := by simpa [jump] using endSample
              exact agree j stop ⟨by simpa [jump] using endClass, by simpa only [if_pos rfl] using saved.trans same⟩
          rw [again, last]
          cases stop <;> rfl
      have result := programValueAt_related p t rel rows (x := x) (y := !stop) ⟨hx, by simp only [if_neg different]⟩
      cases stop <;> exact result

/-- When all exit calls use one representative, terminal inputs may each
return their own distribution. A live run sees only the representative's
return. A direct terminal call keeps its full original presentation. -/
theorem functionValue_classified_returns (stop first sr se : Bool) (test : ι → Option Bool)
    (retry : ι → Option ι) (last : Option ι) (seed : ι → Option (D α)) (sample : Option (D α)) (r q : Option ℝ)
    (f : (ι → Option (D α)) → ι → Option (D α)) (g : (Bool → Option (D α)) → Bool → Option (D α))
    (source : ∀ k x, f k x = classifiedCalls stop first sr se (test x) (seed x) r q ((retry x).bind k) (last.bind k))
    (target : ∀ l b, g l b = classifiedCalls stop first sr se (some b) sample r q (l b) (l stop))
    (retries : ∀ x, test x = some (!stop) → (retry x).bind test = some (!stop))
    (exits : last.bind test = some stop) (sampled : last.bind seed = sample) :
    functionValue (some (fun k => some (f k))) = some (fun x =>
      let live := (functionValue (some (fun l => some (g l)))).bind (fun small => small (!stop))
      if stop then Binding.conditionalValue (test x) (seed x) live
      else Binding.conditionalValue (test x) live (seed x)) := by
  apply functionValue_classified_samples stop first sr se test retry (fun _ => last) seed
    (fun _ => sample) r q f (fun _ => g) source (fun _ => target) retries
    (fun _ _ => exits) (fun _ _ => sampled)
  intro i hi
  have classified := retries i hi
  cases h : retry i with
  | none => simp [h] at classified
  | some _ => rfl

/-- On a live input both calls either go missing or reach a terminal return.
Two unfoldings then give the original weighted sum of those returns, including
each return's pointwise presentation. -/
theorem functionValue_terminal_transitions (stop first sr se : Bool) (test : ι → Option Bool)
    (a b : ι → Option ι) (seed : ι → Option (D α)) (r q : Option ℝ)
    (f : (ι → Option (D α)) → ι → Option (D α))
    (source : ∀ k x, f k x = classifiedCalls stop first sr se (test x) (seed x) r q ((a x).bind k) ((b x).bind k))
    (left : ∀ x, test x = some (!stop) → (a x).bind test = (a x).bind (fun _ => some stop))
    (right : ∀ x, test x = some (!stop) → (b x).bind test = (b x).bind (fun _ => some stop)) :
    functionValue (some (fun k => some (f k))) = some (fun x =>
      classifiedCalls stop first sr se (test x) (seed x) r q ((a x).bind seed) ((b x).bind seed)) := by
  let p := classifiedProgram stop first sr se test a b seed r q
  have body (k) : some (f k) = some (fun x => p.eval k x) :=
    congrArg some (funext fun x => (source k x).trans
      (classifiedProgram_eval stop first sr se test a b seed r q k x).symm)
  apply functionValue_two_rounds p _ body
  intro k
  apply congrArg some
  funext x
  rw [source]
  cases hx : test x with
  | none => cases stop <;> rfl
  | some side =>
    by_cases done : side = stop
    · subst side; cases stop <;> rfl
    · have other : side = !stop := by cases side <;> cases stop <;> simp_all
      subst side
      have call (next : Option ι) (h : next.bind test = next.bind (fun _ => some stop)) :
          next.bind (f k) = next.bind seed := by
        cases next with
        | none => rfl
        | some j =>
          change test j = some stop at h
          change f k j = seed j
          rw [source, h]
          cases stop <;> rfl
      rw [call _ (left x hx), call _ (right x hx)]

theorem terminal_class_of_landing (stop : Bool) (test : ι → Option Bool) (v : Option ι)
    (landed : v.bind test = some stop) : v.bind test = v.bind (fun _ => some stop) := by
  cases v with
  | none => contradiction
  | some _ => exact landed

/-- A guard or a preceding partial computation can remove a successor.
Every successor that remains still reaches the same terminal class. -/
theorem terminal_class_guard (c : Option Bool) (v : Option ι) (test : ι → Option Bool) (stop : Bool)
    (h : v.bind test = v.bind (fun _ => some stop)) :
    (Binding.guardValue c v).bind test = (Binding.guardValue c v).bind (fun _ => some stop) := by
  cases c with
  | none => rfl
  | some b => cases b <;> first | rfl | exact h

theorem terminal_class_seq (c : Option β) (v : Option ι) (test : ι → Option Bool) (stop : Bool)
    (h : v.bind test = v.bind (fun _ => some stop)) :
    (c.bind (fun _ => v)).bind test = (c.bind (fun _ => v)).bind (fun _ => some stop) := by
  cases c with
  | none => rfl
  | some _ => exact h

/-- Compare two observations only on inputs for which a retry is taken. -/
theorem value_agreement_on_retry (stop : Bool) (p : Option Bool) (inactive a b : Option β)
    (agree : (if stop then Binding.conditionalValue p inactive a else Binding.conditionalValue p a inactive) =
      (if stop then Binding.conditionalValue p inactive b else Binding.conditionalValue p b inactive))
    (live : p = some (!stop)) : a = b := by
  subst p
  cases stop <;> exact agree

/-- Compare optional successor classes only on inputs that actually recurse. -/
theorem successor_agreement_on_retry (stop : Bool) (p a b : Option Bool)
    (agree : (if stop then Binding.conditionalValue p (some stop) a else Binding.conditionalValue p a (some stop)) =
      (if stop then Binding.conditionalValue p (some stop) b else Binding.conditionalValue p b (some stop)))
    (live : p = some (!stop)) : a = b :=
  value_agreement_on_retry stop p (some stop) a b agree live

/-- Two calls that remain in the live class have the same approximant at
every round. Collapse that class to one distribution fixed point, retaining
the partial coefficients, the original addition order and each terminal return. -/
theorem functionValue_closed_transitions (stop first sr se : Bool) (test : ι → Option Bool) (a b : ι → Option ι)
    (seed : ι → Option (D α)) (r q : Option ℝ) (f : (ι → Option (D α)) → ι → Option (D α))
    (source : ∀ k x, f k x = classifiedCalls stop first sr se (test x) (seed x) r q ((a x).bind k) ((b x).bind k))
    (left : ∀ x, test x = some (!stop) → (a x).bind test = some (!stop))
    (right : ∀ x, test x = some (!stop) → (b x).bind test = some (!stop)) :
    functionValue (some (fun k => some (f k))) = some (fun x => returnChoice stop (test x) (seed x)
      (fixedValue (some (fun d => branchSum first (callWithScale sr r (some d)) (callWithScale se q (some d)))))) := by
  let p := classifiedProgram stop first sr se test a b seed r q
  let live := {i | test i = some (!stop)}
  let step (d : D α) := branchSum first (callWithScale sr r (some d)) (callWithScale se q (some d))
  have body (k) : some (f k) = some (fun x => p.eval k x) :=
    congrArg some (funext fun x => (source k x).trans
      (classifiedProgram_eval stop first sr se test a b seed r q k x).symm)
  have uniform (k) (v : Option (D α)) (same : ∀ i ∈ live, k i = v) (i : ι) (hi : i ∈ live) :
      p.eval k i = v.bind step := by
    rw [classifiedProgram_eval, show test i = some (!stop) from hi]
    have call (next : Option ι) (h : next.bind test = some (!stop)) : next.bind k = v := by
      cases next with
      | none => contradiction
      | some j => exact same j h
    rw [call _ (left i hi), call _ (right i hi)]
    cases v with
    | none =>
      cases stop <;> cases first <;> cases sr <;> cases se <;>
        simp [classifiedCalls, Binding.conditionalValue, branchSum, callWithScale, scale_none_right, add_none_left]
    | some d => cases stop <;> rfl
  rw [functionValue_program p _ body]
  apply congrArg some
  funext x
  change programValueAt p x = returnChoice stop (test x) (seed x) (fixedValue (some step))
  cases hx : test x with
  | none =>
    have missing (k) : p.eval k x = none := by rw [classifiedProgram_eval, hx]; cases stop <;> rfl
    cases stop <;> exact (ForwardTrace.stop missing).value
  | some side =>
    by_cases done : side = stop
    · subst side
      have returned (k) : p.eval k x = seed x := by rw [classifiedProgram_eval, hx]; cases stop <;> rfl
      cases stop <;> exact (ForwardTrace.stop returned).value
    · have other : side = !stop := by cases side <;> cases stop <;> simp_all
      subst side
      have empty := programValueAt_of_strict_on p live (fun k h i hi => uniform k none h i hi) hx
      have result := empty.trans (kernelValueAt_uniform_on _ step live uniform hx)
      cases stop <;> exact result

/-- A pair of captured destinations is a constant transition on the live class. -/
theorem functionValue_closed_calls (stop first sr se : Bool) (test : ι → Option Bool) (a b : Option ι)
    (seed : ι → Option (D α)) (r q : Option ℝ) (f : (ι → Option (D α)) → ι → Option (D α))
    (source : ∀ k x, f k x = classifiedCalls stop first sr se (test x) (seed x) r q (a.bind k) (b.bind k))
    (left : a.bind test = some (!stop)) (right : b.bind test = some (!stop)) :
    functionValue (some (fun k => some (f k))) = some (fun x => returnChoice stop (test x) (seed x)
      (fixedValue (some (fun d => branchSum first (callWithScale sr r (some d)) (callWithScale se q (some d)))))) :=
  functionValue_closed_transitions stop first sr se test (fun _ => a) (fun _ => b) seed r q f source
    (fun _ _ => left) (fun _ _ => right)

private def retryCountdownMap (seed : Model α) (r q : ℝ≥0∞) : KernelMap ℕ α :=
  KernelMap.branch (fun n => n == 0) (OrderHom.const _ (fun _ => seed))
    ((KernelMap.scale (fun _ => q) (KernelMap.call Nat.pred)).add
     (KernelMap.scale (fun _ => r) (KernelMap.call id)))

private theorem countdownRule (first scaledExit : Bool) (d : D α) (m : Model α) (hd : Presents d m)
    {r q : ℝ} (r0 : 0 ≤ r) (q0 : 0 ≤ q) (unit : scaledExit = true ∨ q = 1) (p : Recursion.Program ℕ (D α) (D α))
    (done : ∀ k, p.eval k 0 = some d)
    (step : ∀ k n, p.eval k (n+1) = affineRow first (callWithScale scaledExit (some q) (k n)) (some r) (k (n+1))) :
    KernelRule Set.univ Set.univ (fun k n => p.eval k n) (retryCountdownMap m (ENNReal.ofReal r) (ENNReal.ofReal q)) := by
  refine ⟨KernelMap.branch_continuous _ OmegaCompletePartialOrder.ωScottContinuous.const
    (KernelMap.add_continuous (KernelMap.scale_continuous _ ?_) (KernelMap.scale_continuous _ ?_)), ?_⟩
  · exact (KernelRule.call Nat.pred (Set.mapsTo_univ _ _ : Set.MapsTo _ Set.univ Set.univ)).continuous
  · exact (KernelRule.call (id : ℕ → ℕ) (Set.mapsTo_univ _ _ : Set.MapsTo _ Set.univ Set.univ)).continuous
  intro k a ha x _
  cases x with
  | zero => exact ⟨d,done k,hd⟩
  | succ n =>
    obtain ⟨e, he, pe⟩ := ha n (Set.mem_univ _)
    obtain ⟨s, hs, ps⟩ := ha (n+1) (Set.mem_univ _)
    rw [step, he, hs]
    have packed : ∃ t, callWithScale scaledExit (some q) (some e) = some t ∧
        Presents t (scaleModel (ENNReal.ofReal q) (a n)) := by
      cases scaledExit with
      | true => exact ⟨_,rfl,presents_scale pe q0⟩
      | false =>
        have one : q = 1 := unit.resolve_left (by decide)
        exact ⟨_,rfl,by simpa [one,scaleModel] using pe⟩
    obtain ⟨t, ht, exit⟩ := packed
    rw [ht]
    have retry := presents_scale ps r0
    change ∃ _, affineRow first _ _ _ = some _ ∧ Presents _ (strictRetryStep _ _ _)
    cases first with
    | false => exact ⟨_, rfl,presents_sum exit retry⟩
    | true =>
      refine ⟨_, rfl, ?_⟩
      exact (show sumModel (scaleModel (ENNReal.ofReal r) (a (n+1))) (scaleModel (ENNReal.ofReal q) (a n)) =
        strictRetryStep (scaleModel (ENNReal.ofReal q) (a n)) (ENNReal.ofReal r) (a (n+1)) from
        Prod.ext (funext fun _ => add_comm _ _) (Set.union_comm _ _)) ▸ presents_sum retry exit

/-- A retry at each positive state amplifies the exit by its local geometric
factor. At zero the ordinary terminating computation returns its given seed. -/
private theorem retryCountdown_value (p : Recursion.Program ℕ (D α) (D α)) (first scaledExit : Bool)
    (s : Option (D α)) {r q gain : ℝ} (r0 : 0 ≤ r) (r1 : r < 1) (q0 : 0 ≤ q) (unit : scaledExit = true ∨ q = 1)
    (hg : gain = (1-r)⁻¹*q) (adm : Admissible s) (done : ∀ k, p.eval k 0 = s)
    (step : ∀ k n, p.eval k (n+1) = affineRow first (callWithScale scaledExit (some q) (k n)) (some r) (k (n+1))) (n : ℕ) :
    programValueAt p (n+1) = retryValue (some 0) (scaleValue (some (gain^(n+1))) s) := by
  rw [programValueAt_of_strict_self p (n+1) (fun k h => by rw [step,h,affineRow_missing])]
  cases s with
  | none =>
    have missing (x : ℕ) : iterateKernel (fun k y => p.eval k y) (x+1) x = none := by
      induction x with
      | zero => exact done _
      | succ x ih =>
        have absent : callWithScale scaledExit (some q) (none : Option (D α)) = none := by cases scaledExit <;> rfl
        rw [iterateKernel,step,ih,absent]
        cases first <;> simp [affineRow,add_none_right,add_none_left]
    exact limitValue_missing (missing (n+1))
  | some d =>
    obtain ⟨m, hd⟩ := adm d rfl
    let g := retryCountdownMap m (ENNReal.ofReal r) (ENNReal.ofReal q)
    have limit := (countdownRule first scaledExit d m hd r0 q0 unit p done step).lfp (Set.mem_univ (n+1))
    have weights := KernelMap.countdown_retry g m (fun _ => ENNReal.ofReal r) (fun _ => ENNReal.ofReal q)
      (fun _ => rfl) (fun _ _ => rfl) (n+1)
    have gain0 : 0 ≤ gain := hg ▸ mul_nonneg (inv_nonneg.mpr (sub_nonneg.mpr r1.le)) q0
    have cast : ENNReal.ofReal gain = (1-ENNReal.ofReal r)⁻¹*ENNReal.ofReal q := by
      rw [hg, ENNReal.ofReal_mul (inv_nonneg.mpr (sub_nonneg.mpr r1.le)),ENNReal.ofReal_inv_of_pos (sub_pos.mpr r1),
        ENNReal.ofReal_sub _ r0,ENNReal.ofReal_one]
    have scaled := presents_scale hd (pow_nonneg gain0 (n+1))
    obtain ⟨e, he, _⟩ := realize_presents scaled
    have reduced : g.lfp (n+1) = scaleModel (ENNReal.ofReal (gain^(n+1))) m := by
      simpa [ENNReal.ofReal_pow gain0,cast] using weights
    change kernelValueAt _ _ = retryValue (some 0) (some (.scale _ d))
    rw [retry_eq_chain scaled (le_refl 0)]
    have identity (b : Model α) : (strictRetryStep b (ENNReal.ofReal 0)).lfp = b := by
      rw [strictRetry_lfp]
      exact Prod.ext (funext fun x => by simp [lfp_retry]) rfl
    rw [identity,realizeChain_of_some he]
    exact kernelValueAt_of_realize limit (reduced.symm ▸ he)

/-- The two source presentations of the zero test, including a terminal else arm. -/
def retryCountdownTest (stop : Bool) (n : ℕ) : Option Bool :=
  let nonzero := Functions.nonzeroZ.apply (Functions.castNZ.apply (some n))
  if stop then Value.not nonzero else nonzero

private theorem retryCountdownTest_zero (stop : Bool) : retryCountdownTest stop 0 = some stop := by
  cases stop <;> simp [retryCountdownTest,Functions.castNZ,Functions.nonzeroZ,Function1.apply,Value.not]

private theorem retryCountdownTest_succ (stop : Bool) (n : ℕ) : retryCountdownTest stop (n+1) = some (!stop) := by
  have nz : (n : ℤ)+1 ≠ 0 := by omega
  cases stop <;> simp [retryCountdownTest,Functions.castNZ,Functions.nonzeroZ,Function1.apply,Value.not,nz]

theorem functionValue_countdown_calls (stop first scaledExit : Bool) (seed : ℕ → Option (D α))
    (rate weight gain zero : Option ℝ) (r q c : ℚ) (r0 : 0 ≤ r) (r1 : r < 1) (q0 : 0 ≤ q) (unit : scaledExit = true ∨ q = 1)
    (hc : c = (1-r)⁻¹*q) (hr : rate = some (r : ℝ)) (hq : weight = some (q : ℝ))
    (hg : gain = some (c : ℝ)) (hz : zero = some 0) (adm : Admissible (seed 0))
    (body : (ℕ → Option (D α)) → ℕ → Option (D α))
    (source : ∀ k n, body k n = classifiedCalls stop first true scaledExit (retryCountdownTest stop n) (seed n)
      rate weight (k n) ((Functions.subN.apply (some n) (some 1)).bind k)) :
    functionValue (some (fun k => some (body k))) = some (fun n =>
      let v := retryValue zero (scaleValue (Functions.powRN.apply gain (some n)) (seed 0))
      if stop then Binding.conditionalValue (retryCountdownTest stop n) (seed n) v
      else Binding.conditionalValue (retryCountdownTest stop n) v (seed n)) := by
  subst rate weight gain zero
  let p := classifiedProgram stop first true scaledExit (retryCountdownTest stop) some
    (fun n => Functions.subN.apply (some n) (some 1)) seed (some (r : ℝ)) (some (q : ℝ))
  have rows (k n) := classifiedProgram_eval stop first true scaledExit (retryCountdownTest stop) some
    (fun n => Functions.subN.apply (some n) (some 1)) seed (some (r : ℝ)) (some (q : ℝ)) k n
  rw [functionValue_program p _ (fun k => congrArg some (funext fun n => (source k n).trans (rows k n).symm))]
  congr 1
  funext n
  have test0 := retryCountdownTest_zero stop
  have testS := retryCountdownTest_succ stop
  have done (k) : p.eval k 0 = seed 0 := by
    rw [rows,test0]; cases stop <;> rfl
  have step (k x) : p.eval k (x+1) = affineRow first (callWithScale scaledExit (some (q : ℝ)) (k x)) (some (r : ℝ)) (k (x+1)) := by
    rw [rows,testS,show Functions.subN.apply (some (x+1)) (some 1) = some x by simp [Function2.apply,Functions.subN]]
    cases stop <;> cases first <;> rfl
  cases n with
  | zero => rw [ForwardTrace.value (ForwardTrace.stop done),test0]; cases stop <;> rfl
  | succ n =>
    have uq : scaledExit = true ∨ (q : ℝ) = 1 := unit.imp id (fun h => by exact_mod_cast h)
    rw [retryCountdown_value p first scaledExit (seed 0) (by exact_mod_cast r0) (by exact_mod_cast r1)
      (by exact_mod_cast q0) uq (gain := (c : ℝ)) (by exact_mod_cast hc) adm done step,testS]
    cases stop <;> simp [Binding.conditionalValue,Function2.apply,Functions.powRN]

theorem functionValue_countdown_retry (stop first : Bool) (seed : ℕ → Option (D α))
    (rate weight gain zero : Option ℝ) (r q c : ℚ) (r0 : 0 ≤ r) (r1 : r < 1) (q0 : 0 ≤ q)
    (hc : c = (1-r)⁻¹*q) (hr : rate = some (r : ℝ)) (hq : weight = some (q : ℝ))
    (hg : gain = some (c : ℝ)) (hz : zero = some 0) (adm : Admissible (seed 0))
    (body : (ℕ → Option (D α)) → ℕ → Option (D α))
    (source : ∀ k n, body k n = classifiedCalls stop first true true (retryCountdownTest stop n) (seed n)
      rate weight (k n) ((Functions.subN.apply (some n) (some 1)).bind k)) :
    functionValue (some (fun k => some (body k))) = some (fun n =>
      let v := retryValue zero (scaleValue (Functions.powRN.apply gain (some n)) (seed 0))
      if stop then Binding.conditionalValue (retryCountdownTest stop n) (seed n) v
      else Binding.conditionalValue (retryCountdownTest stop n) v (seed n)) :=
  functionValue_countdown_calls stop first true seed rate weight gain zero r q c r0 r1 q0 (Or.inl rfl)
    hc hr hq hg hz adm body source

/-- A scalar observer sees the same exit gain at the terminal state and on
every retrying row. The identity holds for signed tests and missing inputs. -/
theorem Observation.countdown_retry {o : Option (D α) → Option ℝ} (h : Observation o)
    (stop : Bool) (seed : ℕ → Option (D α)) (gain zero : Option ℝ) (c : ℚ)
    (c0 : 0 ≤ c) (hg : gain = some (c : ℝ)) (hz : zero = some 0) (adm : Admissible (seed 0))
    {f : Option (ℕ → Option (D α))} (closed : f = some (fun n =>
      let v := retryValue zero (scaleValue (Functions.powRN.apply gain (some n)) (seed 0))
      if stop then Binding.conditionalValue (retryCountdownTest stop n) (seed n) v
      else Binding.conditionalValue (retryCountdownTest stop n) v (seed n))) (x : Option ℕ) :
    o (f.bind (fun k => x.bind k)) = Value.mul (Functions.powRN.apply gain x) (o (seed 0)) := by
  subst f gain zero
  cases x with
  | none => simp [h.missing,Function2.apply,Value.mul]
  | some n =>
    cases n with
    | zero =>
      have test := retryCountdownTest_zero stop
      cases stop <;> cases hs : o (seed 0) <;>
        simp [test,hs,Binding.conditionalValue,Functions.powRN,Function2.apply,Value.mul]
    | succ n =>
      have test := retryCountdownTest_succ stop n
      let s := scaleValue (some ((c : ℝ)^(n+1))) (seed 0)
      have nonneg : 0 ≤ (c : ℝ)^(n+1) := pow_nonneg (by exact_mod_cast c0) _
      have ok : Admissible s := admissible_scale_lower false (fun v hv => Option.some.inj hv ▸ nonneg) adm
      have evaluated := h.retry_real (r := 0) (le_refl _) zero_lt_one ok
      have live : o (retryValue (some 0) s) = Value.mul (some ((c : ℝ)^(n+1))) (o (seed 0)) := by
        rw [evaluated,h.scale,show (1-(0:ℝ))⁻¹ = 1 by norm_num]
        have unit (v : Option ℝ) : Value.mul (some 1) v = v := by cases v <;> simp [Value.mul]
        rw [unit]
        exact h.scale _ _
      cases stop <;> simpa [test,Binding.conditionalValue,Functions.powRN,Function2.apply,s] using live

/-- Divide a state by the stride only when every countdown step can reach zero. -/
def strideQuotient (s : Option ℕ) (x : ℕ) : Option ℕ :=
  let n := some x
  let q := Functions.divN.apply n s
  Binding.guardValue (Functions.leN.apply n (Functions.mulN.apply s q)) q

private theorem strideQuotient_eq (s x : ℕ) (hs : 0 < s) :
    strideQuotient (some s) x = if s ∣ x then some (x/s) else none := by
  have iff : x ≤ s*(x/s) ↔ s ∣ x := by
    constructor
    · intro h; exact ⟨x/s,le_antisymm h (by simpa [mul_comm] using Nat.div_mul_le_self x s)⟩
    · intro h; rw [Nat.mul_div_cancel' h]
  simp [strideQuotient,Functions.divN,Functions.mulN,Functions.leN,Function2.apply,
    Binding.guardValue,hs.ne']
  change (if x ≤ s*(x/s) then some (x/s) else none) = _
  by_cases d : s ∣ x
  · simp [d,iff.mpr d]
  · simp [d,mt iff.mp d]

private theorem countdown_miss_stages (s : ℕ) (hs : 0 < s) (p : Recursion.Program ℕ (D α) (D α))
    (gap : ∀ k x, 0 < x → x < s → p.eval k x = none)
    (down : ∀ k x, s ≤ x → k (x-s) = none → p.eval k x = none) (x : ℕ) (bad : ¬s ∣ x) :
    ∃ n, ∀ k, (fun g i => p.eval g i)^[n] k x = none := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    have pos : 0 < x := Nat.pos_of_ne_zero (fun z => bad (z ▸ dvd_zero _))
    by_cases step : s ≤ x
    · have next : ¬ s ∣ x-s := fun h => bad (Nat.sub_add_cancel step ▸ dvd_add h (dvd_refl s))
      obtain ⟨n,hn⟩ := ih (x-s) (Nat.sub_lt pos hs) next
      exact ⟨n+1, fun k => by rw [Function.iterate_succ_apply']; exact down _ x step (hn k)⟩
    · exact ⟨1,fun k => gap k x pos (lt_of_not_ge step)⟩

private theorem strideQuotient_some (s x y : ℕ) (hs : 0 < s) :
    strideQuotient (some s) x = some y ↔ x = s*y := by
  rw [strideQuotient_eq _ _ hs]
  by_cases d : s ∣ x
  · rw [if_pos d,Option.some.injEq]
    constructor
    · intro h; rw [←h,Nat.mul_div_cancel' d]
    · intro h; simp [h,hs]
  · rw [if_neg d]
    exact ⟨fun h => Option.noConfusion h,fun h => False.elim (d ⟨y,h⟩)⟩

private theorem strideRow (stop first sr se : Bool) (seed : ℕ → Option (D α)) (r w : Option ℝ)
    (k : ℕ → Option (D α)) (n : ℕ) (prev : Option ℕ) :
    classifiedCalls stop first sr se (retryCountdownTest stop n) (seed n) r w (k n) (prev.bind k) =
      if n = 0 then seed n else branchSum first (callWithScale sr r (k n)) (callWithScale se w (prev.bind k)) := by
  cases n with
  | zero => rw [retryCountdownTest_zero]; cases stop <;> rfl
  | succ n => rw [retryCountdownTest_succ]; cases stop <;> rfl

private theorem branchMissingExit (first sr se : Bool) (r w : Option ℝ) (v : Option (D α)) :
    branchSum first (callWithScale sr r v) (callWithScale se w none) = none := by
  have absent : callWithScale se w (none : Option (D α)) = none := by cases se <;> simp [callWithScale,scale_none_right]
  rw [absent]; cases first <;> simp [branchSum,add_none_left,add_none_right]

/-- A positive stride decomposes the state space into the multiples that
reach the terminal state and the other states that eventually underflow.
Rates, tests and terminal values retain their original partial semantics. -/
theorem functionValue_stride_calls (stop first sr se : Bool) (seed : ℕ → Option (D α)) (r w : Option ℝ)
    (stride : Option ℕ) (s : ℕ) (hs : 0 < s) (value : stride = some s)
    (f g : (ℕ → Option (D α)) → ℕ → Option (D α))
    (source : ∀ k n, f k n = classifiedCalls stop first sr se (retryCountdownTest stop n) (seed n) r w (k n)
      ((Functions.subN.apply (some n) stride).bind k))
    (target : ∀ k n, g k n = classifiedCalls stop first sr se (retryCountdownTest stop n) (seed n) r w (k n)
      ((Functions.subN.apply (some n) (some 1)).bind k)) :
    functionValue (some (fun k => some (f k))) = some (fun x =>
      (functionValue (some (fun k => some (g k)))).bind (fun small => (strideQuotient stride x).bind small)) := by
  subst stride
  let program (v : ℕ) := classifiedProgram stop first sr se (retryCountdownTest stop) some
    (fun x => Functions.subN.apply (some x) (some v)) seed r w
  have eval (v k x) := classifiedProgram_eval stop first sr se (retryCountdownTest stop) some
    (fun n => Functions.subN.apply (some n) (some v)) seed r w k x
  have row (v k x) : (program v).eval k x = if x = 0 then seed x else branchSum first
      (callWithScale sr r (k x)) (callWithScale se w ((Functions.subN.apply (some x) (some v)).bind k)) :=
    (eval v k x).trans (strideRow stop first sr se seed r w k x _)
  have left (k) : some (f k) = some (fun n => (program s).eval k n) :=
    congrArg some (funext fun n => (source k n).trans (eval s k n).symm)
  have right (k) : some (g k) = some (fun n => (program 1).eval k n) :=
    congrArg some (funext fun n => (target k n).trans (eval 1 k n).symm)
  have reduced := functionValue_eventual_projection (strideQuotient (some s)) (program s) (program 1)
    (fun k => some (f k)) (fun k => some (g k)) left right
  rw [reduced]
  · rw [functionValue_program (program 1) _ right]; rfl
  · intro k l related x y xy
    obtain rfl := (strideQuotient_some s x y hs).mp xy
    rw [row,row]
    cases y with
    | zero => simp
    | succ y =>
      have same (n : ℕ) := related (s*n) n ((strideQuotient_some s (s*n) n hs).mpr rfl)
      have positive : 0 < s*(y+1) := Nat.mul_pos hs (Nat.succ_pos _)
      have leftPred : Functions.subN.apply (some (s*(y+1))) (some s) = some (s*y) := by
        simp [Function2.apply,Functions.subN,Nat.mul_succ]
      have rightPred : Functions.subN.apply (some (y+1)) (some 1) = some y := by simp [Function2.apply,Functions.subN]
      simp [positive.ne',leftPred,rightPred,same]
  · intro x missing
    have bad : ¬ s ∣ x := by intro d; simp [strideQuotient_eq _ _ hs,d] at missing
    apply countdown_miss_stages s hs (program s) _ _ x bad
    · intro k y hy low
      rw [row,if_neg hy.ne']
      have absent : Functions.subN.apply (some y) (some s) = none := by simp [Functions.subN,Function2.apply,not_le.mpr low]
      rw [absent]
      exact branchMissingExit ..
    · intro k y lower absent
      have pos := lt_of_lt_of_le hs lower
      rw [row,if_neg pos.ne']
      have prev : Functions.subN.apply (some y) (some s) = some (y-s) := by simp [Functions.subN,Function2.apply,lower]
      rw [prev,Option.some_bind,absent]
      exact branchMissingExit ..


/-- A literal threshold test on a natural state. Every state at or below the
threshold selects the terminal branch. -/
def thresholdValue (stop : Bool) (b x : ℕ) : Bool := if x ≤ b then stop else !stop

theorem threshold_le (b : ℕ) (c : Option ℕ) (hc : c = some b) (x : ℕ) :
    Functions.leN.apply (some x) c = some (thresholdValue true b x) := by
  subst hc
  by_cases h : x ≤ b <;> simp [Function2.apply, Functions.leN, thresholdValue, h]

theorem threshold_lt (b : ℕ) (c : Option ℕ) (hc : c = some (b+1)) (x : ℕ) :
    Functions.ltN.apply (some x) c = some (thresholdValue true b x) := by
  subst hc
  by_cases h : x ≤ b <;> simp [Function2.apply, Functions.ltN, thresholdValue, h, Nat.lt_succ_iff]

theorem threshold_gt (b : ℕ) (c : Option ℕ) (hc : c = some b) (x : ℕ) :
    Functions.ltN.apply c (some x) = some (thresholdValue false b x) := by
  subst hc
  by_cases h : x ≤ b
  · simp [Function2.apply, Functions.ltN, thresholdValue, h]
  · simp [Function2.apply, Functions.ltN, thresholdValue, h, Nat.lt_of_not_le h]

theorem threshold_ge (b : ℕ) (c : Option ℕ) (hc : c = some (b+1)) (x : ℕ) :
    Functions.leN.apply c (some x) = some (thresholdValue false b x) := by
  subst hc
  by_cases h : x ≤ b
  · simp [Function2.apply, Functions.leN, thresholdValue, h, Nat.lt_succ_of_le h]
  · simp [Function2.apply, Functions.leN, thresholdValue, h, Nat.succ_le_of_lt (Nat.lt_of_not_le h)]

/-- Literal thresholds. States at or below the threshold return their own seed
without consulting the recursion. Every larger state counts down through the
states above the threshold, so subtracting the threshold leaves an ordinary
zero-based countdown that reads its terminal seed at the threshold. The rates,
the seed and every missing input keep their partial semantics. -/
theorem functionValue_threshold_calls (stop first sr se : Bool) (b : ℕ) (offset : Option ℕ) (hb : offset = some b)
    (test : ℕ → Option Bool) (threshold : ∀ x, test x = some (thresholdValue stop b x))
    (seed : Option ℕ → Option (D α)) (r w : Option ℝ) (f g : (ℕ → Option (D α)) → ℕ → Option (D α))
    (source : ∀ k x, f k x = classifiedCalls stop first sr se (test x) (seed (some x)) r w (k x)
      ((Functions.subN.apply (some x) (some 1)).bind k))
    (target : ∀ k y, g k y = classifiedCalls stop first sr se (retryCountdownTest stop y)
      (seed (Functions.addN.apply (some y) offset)) r w (k y) ((Functions.subN.apply (some y) (some 1)).bind k)) :
    functionValue (some (fun k => some (f k))) = some (fun x => returnChoice stop (test x) (seed (some x))
      ((functionValue (some (fun k => some (g k)))).bind (fun small => (Functions.subN.apply (some x) offset).bind small))) := by
  subst offset
  let p := classifiedProgram stop first sr se test some (fun x => Functions.subN.apply (some x) (some 1))
    (fun x => seed (some x)) r w
  let q := classifiedProgram stop first sr se (retryCountdownTest stop) some
    (fun y => Functions.subN.apply (some y) (some 1)) (fun y => seed (Functions.addN.apply (some y) (some b))) r w
  have pe (k x) := classifiedProgram_eval stop first sr se test some (fun x => Functions.subN.apply (some x) (some 1))
    (fun x => seed (some x)) r w k x
  have qe (k y) := classifiedProgram_eval stop first sr se (retryCountdownTest stop) some
    (fun y => Functions.subN.apply (some y) (some 1)) (fun y => seed (Functions.addN.apply (some y) (some b))) r w k y
  have left (k) : some (f k) = some (fun x => p.eval k x) :=
    congrArg some (funext fun x => (source k x).trans (pe k x).symm)
  have right (k) : some (g k) = some (fun y => q.eval k y) :=
    congrArg some (funext fun y => (target k y).trans (qe k y).symm)
  rw [functionValue_program p _ left, functionValue_program q _ right]
  apply congrArg some
  funext x
  have shift (y : ℕ) : Functions.addN.apply (some y) (some b) = some (y+b) := by
    simp [Function2.apply, Functions.addN]
  have rows : ∀ k l, (∀ x y, x = y+b → k x = l y) → ∀ x y, x = y+b → p.eval k x = q.eval l y := by
    intro k l related x y hxy
    subst hxy
    rw [pe, qe, threshold, shift]
    cases y with
    | zero =>
      have low : thresholdValue stop b (0+b) = stop := by simp [thresholdValue]
      rw [low, retryCountdownTest_zero, Nat.zero_add]
      cases stop <;> rfl
    | succ y =>
      have high : thresholdValue stop b (y+1+b) = !stop := by
        simp only [thresholdValue]; rw [if_neg (by omega)]
      have pred : (Functions.subN.apply (some (y+1+b)) (some 1)).bind k =
          (Functions.subN.apply (some (y+1)) (some 1)).bind l := by
        have a : Functions.subN.apply (some (y+1+b)) (some 1) = some (y+b) := by
          simp [Function2.apply, Functions.subN]; try omega
        have c : Functions.subN.apply (some (y+1)) (some 1) = some y := by
          simp [Function2.apply, Functions.subN]
        rw [a, c, Option.some_bind, Option.some_bind]
        exact related _ _ rfl
      rw [high, retryCountdownTest_succ, Option.some_bind, Option.some_bind, related (y+1+b) (y+1) rfl, pred]
  by_cases low : x ≤ b
  · have done : ∀ k, p.eval k x = seed (some x) := by
      intro k
      rw [pe, threshold]
      simp only [thresholdValue, if_pos low]
      cases stop <;> rfl
    rw [(ForwardTrace.stop done).value, threshold]
    simp only [thresholdValue, if_pos low]
    cases stop <;> rfl
  · have split : x = (x-b)+b := by omega
    have related := programValueAt_related p q (fun x y => x = y+b) rows split
    have drop : Functions.subN.apply (some x) (some b) = some (x-b) := by
      simp [Function2.apply, Functions.subN]; try omega
    rw [related, threshold, drop]
    simp only [thresholdValue, if_neg low, Option.some_bind]
    cases stop <;> rfl


/-- A literal equality test on a natural state. Only the state at the
threshold takes the terminal branch. -/
def offsetValue (stop : Bool) (b x : ℕ) : Bool := if x = b then stop else !stop

private theorem nonzero_offset (b x : ℕ) (z : Option ℤ) (hz : z = some ((x : ℤ) - b)) :
    Functions.nonzeroZ.apply z = some (!decide (x = b)) := by
  subst hz
  by_cases h : x = b
  · subst h; simp [Function1.apply, Functions.nonzeroZ]
  · have ne : (x : ℤ) - b ≠ 0 := by omega
    simp [Function1.apply, Functions.nonzeroZ, ne, h]

private theorem offset_choice (stop : Bool) (b x : ℕ) (z : Option ℤ) (hz : z = some ((x : ℤ) - b)) :
    (if stop then Value.not (Functions.nonzeroZ.apply z) else Functions.nonzeroZ.apply z) =
      some (offsetValue stop b x) := by
  rw [nonzero_offset b x z hz]
  by_cases h : x = b <;> cases stop <;> simp [offsetValue, h, Value.not]

/-- The counter minus a literal, as in `n = b`. -/
theorem offset_sub (stop : Bool) (b : ℕ) (c : Option ℤ) (hc : c = some (-(b : ℤ))) (x : ℕ) :
    (if stop then Value.not (Functions.nonzeroZ.apply (Functions.addZ.apply (Functions.castNZ.apply (some x)) c))
      else Functions.nonzeroZ.apply (Functions.addZ.apply (Functions.castNZ.apply (some x)) c)) =
      some (offsetValue stop b x) :=
  offset_choice stop b x _ (by subst hc; simp [Function1.apply, Function2.apply, Functions.castNZ, Functions.addZ]; omega)

/-- A literal minus the counter, as in `b = n`. -/
theorem offset_rsub (stop : Bool) (b : ℕ) (c m : Option ℤ) (hc : c = some (b : ℤ)) (hm : m = some (-1)) (x : ℕ) :
    (if stop then Value.not (Functions.nonzeroZ.apply (Functions.addZ.apply c (Functions.mulZ.apply m (Functions.castNZ.apply (some x)))))
      else Functions.nonzeroZ.apply (Functions.addZ.apply c (Functions.mulZ.apply m (Functions.castNZ.apply (some x))))) =
      some (offsetValue stop b x) := by
  have flip : Functions.addZ.apply c (Functions.mulZ.apply m (Functions.castNZ.apply (some x))) = some ((b : ℤ) - x) := by
    subst hc hm; simp [Function1.apply, Function2.apply, Functions.castNZ, Functions.addZ, Functions.mulZ]; omega
  have same : Functions.nonzeroZ.apply (some ((b : ℤ) - x)) = Functions.nonzeroZ.apply (some ((x : ℤ) - b)) := by
    simp [Function1.apply, Functions.nonzeroZ, sub_eq_zero, eq_comm]
  rw [flip, same]
  exact offset_choice stop b x _ rfl

private theorem offset_miss_stages (b : ℕ) (p : Recursion.Program ℕ (D α) (D α))
    (bottom : ∀ k, p.eval k 0 = none ∨ b = 0)
    (down : ∀ k x, x+1 < b → k x = none → p.eval k (x+1) = none) (x : ℕ) (low : x < b) :
    ∃ n, ∀ k, (fun g i => p.eval g i)^[n] k x = none := by
  induction x with
  | zero => exact ⟨1, fun k => (bottom k).resolve_right (by omega)⟩
  | succ x ih =>
    obtain ⟨n, hn⟩ := ih (by omega)
    exact ⟨n+1, fun k => by rw [Function.iterate_succ_apply']; exact down _ x low (hn k)⟩

/-- Literal equality tests. The threshold state returns its seed and every
larger state counts down to it, while every smaller state underflows after
finitely many steps without reaching a return. -/
theorem functionValue_offset_calls (stop first sr se : Bool) (b : ℕ) (offset : Option ℕ) (hb : offset = some b)
    (test : ℕ → Option Bool) (exact : ∀ x, test x = some (offsetValue stop b x))
    (seed : Option ℕ → Option (D α)) (r w : Option ℝ) (f g : (ℕ → Option (D α)) → ℕ → Option (D α))
    (source : ∀ k x, f k x = classifiedCalls stop first sr se (test x) (seed (some x)) r w (k x)
      ((Functions.subN.apply (some x) (some 1)).bind k))
    (target : ∀ k y, g k y = classifiedCalls stop first sr se (retryCountdownTest stop y)
      (seed (Functions.addN.apply (some y) offset)) r w (k y) ((Functions.subN.apply (some y) (some 1)).bind k)) :
    functionValue (some (fun k => some (f k))) = some (fun x =>
      (functionValue (some (fun k => some (g k)))).bind (fun small => (Functions.subN.apply (some x) offset).bind small)) := by
  subst offset
  let p := classifiedProgram stop first sr se test some (fun x => Functions.subN.apply (some x) (some 1))
    (fun x => seed (some x)) r w
  let q := classifiedProgram stop first sr se (retryCountdownTest stop) some
    (fun y => Functions.subN.apply (some y) (some 1)) (fun y => seed (Functions.addN.apply (some y) (some b))) r w
  have pe (k x) := classifiedProgram_eval stop first sr se test some (fun x => Functions.subN.apply (some x) (some 1))
    (fun x => seed (some x)) r w k x
  have qe (k y) := classifiedProgram_eval stop first sr se (retryCountdownTest stop) some
    (fun y => Functions.subN.apply (some y) (some 1)) (fun y => seed (Functions.addN.apply (some y) (some b))) r w k y
  have left (k) : some (f k) = some (fun x => p.eval k x) :=
    congrArg some (funext fun x => (source k x).trans (pe k x).symm)
  have right (k) : some (g k) = some (fun y => q.eval k y) :=
    congrArg some (funext fun y => (target k y).trans (qe k y).symm)
  have project (x y : ℕ) : Functions.subN.apply (some x) (some b) = some y ↔ x = y+b := by
    simp only [Function2.apply, Functions.subN, Option.some_bind]
    constructor
    · intro h; split_ifs at h with hle
      · simp at h; omega
    · intro h; subst h; simp
  have shift (y : ℕ) : Functions.addN.apply (some y) (some b) = some (y+b) := by
    simp [Function2.apply, Functions.addN]
  have reduced := functionValue_eventual_projection (fun x => Functions.subN.apply (some x) (some b)) p q
    (fun k => some (f k)) (fun k => some (g k)) left right
  rw [reduced]
  · rw [functionValue_program q _ right]; rfl
  · intro k l related x y xy
    obtain rfl := (project x y).mp xy
    rw [pe, qe, exact, shift]
    cases y with
    | zero =>
      have hit : offsetValue stop b (0+b) = stop := by simp [offsetValue]
      rw [hit, retryCountdownTest_zero, Nat.zero_add]
      cases stop <;> rfl
    | succ y =>
      have miss : offsetValue stop b (y+1+b) = !stop := by
        simp only [offsetValue]; rw [if_neg (by omega)]
      have pred : (Functions.subN.apply (some (y+1+b)) (some 1)).bind k =
          (Functions.subN.apply (some (y+1)) (some 1)).bind l := by
        have a : Functions.subN.apply (some (y+1+b)) (some 1) = some (y+b) := by
          simp [Function2.apply, Functions.subN]; try omega
        have c : Functions.subN.apply (some (y+1)) (some 1) = some y := by
          simp [Function2.apply, Functions.subN]
        rw [a, c, Option.some_bind, Option.some_bind]
        exact related _ _ ((project _ _).mpr rfl)
      rw [miss, retryCountdownTest_succ, Option.some_bind, Option.some_bind,
        related (y+1+b) (y+1) ((project _ _).mpr rfl), pred]
  · intro x missing
    have low : x < b := by
      by_contra h
      have hit : Functions.subN.apply (some x) (some b) = some (x-b) := (project x (x-b)).mpr (by omega)
      have gone : Functions.subN.apply (some x) (some b) = none := missing
      rw [hit] at gone; exact Option.noConfusion gone
    have exitMissing (v : Option (D α)) :
        branchSum first (callWithScale sr r v) (callWithScale se w none) = none := by
      have absent : callWithScale se w (none : Option (D α)) = none := by
        cases se <;> simp [callWithScale, scale_none_right]
      rw [absent]; cases first <;> simp [branchSum, add_none_left, add_none_right]
    apply offset_miss_stages b p _ _ x low
    · intro k
      by_cases hb : b = 0
      · exact Or.inr hb
      · left
        rw [pe, exact]
        have off : offsetValue stop b 0 = !stop := by simp only [offsetValue]; rw [if_neg (by omega)]
        have under : Functions.subN.apply (some 0) (some 1) = none := by simp [Function2.apply, Functions.subN]
        rw [off, under, Option.none_bind]
        cases stop <;> exact exitMissing _
    · intro k y hy absent
      rw [pe, exact]
      have off : offsetValue stop b (y+1) = !stop := by simp only [offsetValue]; rw [if_neg (by omega)]
      have prev : Functions.subN.apply (some (y+1)) (some 1) = some y := by simp [Function2.apply, Functions.subN]
      rw [off, prev, Option.some_bind, Option.some_bind, absent]
      cases stop <;> exact exitMissing _


/-- A literal ceiling on a natural state that counts upward. Every state at or
above the ceiling selects the terminal branch. -/
def ascentValue (stop : Bool) (c x : ℕ) : Bool := if c ≤ x then stop else !stop

theorem ascent_ge (c : ℕ) (v : Option ℕ) (hv : v = some c) (x : ℕ) :
    Functions.leN.apply v (some x) = some (ascentValue true c x) := by
  subst hv
  by_cases h : c ≤ x <;> simp [Function2.apply, Functions.leN, ascentValue, h]

theorem ascent_gt (b : ℕ) (v : Option ℕ) (hv : v = some b) (x : ℕ) :
    Functions.ltN.apply v (some x) = some (ascentValue true (b+1) x) := by
  subst hv
  by_cases h : b+1 ≤ x
  · simp [Function2.apply, Functions.ltN, ascentValue, h, Nat.lt_of_succ_le h]
  · simp [Function2.apply, Functions.ltN, ascentValue, h, Nat.le_of_lt_succ (Nat.lt_of_not_le h)]

theorem ascent_lt (c : ℕ) (v : Option ℕ) (hv : v = some c) (x : ℕ) :
    Functions.ltN.apply (some x) v = some (ascentValue false c x) := by
  subst hv
  by_cases h : c ≤ x
  · simp [Function2.apply, Functions.ltN, ascentValue, h]
  · simp [Function2.apply, Functions.ltN, ascentValue, h, Nat.lt_of_not_le h]

theorem ascent_le (b : ℕ) (v : Option ℕ) (hv : v = some b) (x : ℕ) :
    Functions.leN.apply (some x) v = some (ascentValue false (b+1) x) := by
  subst hv
  by_cases h : b+1 ≤ x
  · simp [Function2.apply, Functions.leN, ascentValue, h, Nat.not_le_of_lt (Nat.lt_of_succ_le h)]
  · simp [Function2.apply, Functions.leN, ascentValue, h, Nat.le_of_lt_succ (Nat.lt_of_not_le h)]

/-- Literal ceilings. States at or above the ceiling return their own seed. A
smaller state retries in place or climbs by one, so measuring the remaining
distance to the ceiling turns the climb into a zero-based countdown whose
terminal seed is read at the ceiling. -/
theorem functionValue_ascent_calls (stop first sr se : Bool) (c : ℕ) (ceiling : Option ℕ) (hc : ceiling = some c)
    (test : ℕ → Option Bool) (threshold : ∀ x, test x = some (ascentValue stop c x))
    (seed : Option ℕ → Option (D α)) (r w : Option ℝ) (f g : (ℕ → Option (D α)) → ℕ → Option (D α))
    (source : ∀ k x, f k x = classifiedCalls stop first sr se (test x) (seed (some x)) r w (k x)
      ((Functions.addN.apply (some x) (some 1)).bind k))
    (target : ∀ k y, g k y = classifiedCalls stop first sr se (retryCountdownTest stop y)
      (seed (Functions.subN.apply ceiling (some y))) r w (k y) ((Functions.subN.apply (some y) (some 1)).bind k)) :
    functionValue (some (fun k => some (f k))) = some (fun x => returnChoice stop (test x) (seed (some x))
      ((functionValue (some (fun k => some (g k)))).bind (fun small => (Functions.subN.apply ceiling (some x)).bind small))) := by
  subst ceiling
  let p := classifiedProgram stop first sr se test some (fun x => Functions.addN.apply (some x) (some 1))
    (fun x => seed (some x)) r w
  let q := classifiedProgram stop first sr se (retryCountdownTest stop) some
    (fun y => Functions.subN.apply (some y) (some 1)) (fun y => seed (Functions.subN.apply (some c) (some y))) r w
  have pe (k x) := classifiedProgram_eval stop first sr se test some (fun x => Functions.addN.apply (some x) (some 1))
    (fun x => seed (some x)) r w k x
  have qe (k y) := classifiedProgram_eval stop first sr se (retryCountdownTest stop) some
    (fun y => Functions.subN.apply (some y) (some 1)) (fun y => seed (Functions.subN.apply (some c) (some y))) r w k y
  have left (k) : some (f k) = some (fun x => p.eval k x) :=
    congrArg some (funext fun x => (source k x).trans (pe k x).symm)
  have right (k) : some (g k) = some (fun y => q.eval k y) :=
    congrArg some (funext fun y => (target k y).trans (qe k y).symm)
  rw [functionValue_program p _ left, functionValue_program q _ right]
  apply congrArg some
  funext x
  have rows : ∀ k l, (∀ x y, x+y = c → k x = l y) → ∀ x y, x+y = c → p.eval k x = q.eval l y := by
    intro k l related x y hxy
    rw [pe, qe, threshold]
    cases y with
    | zero =>
      have top : ascentValue stop c x = stop := by simp only [ascentValue]; rw [if_pos (by omega)]
      have at_top : Functions.subN.apply (some c) (some 0) = some x := by
        simp [Function2.apply, Functions.subN]; omega
      rw [top, retryCountdownTest_zero, at_top]
      cases stop <;> rfl
    | succ y =>
      have low : ascentValue stop c x = !stop := by simp only [ascentValue]; rw [if_neg (by omega)]
      have up : Functions.addN.apply (some x) (some 1) = some (x+1) := by simp [Function2.apply, Functions.addN]
      have down : Functions.subN.apply (some (y+1)) (some 1) = some y := by simp [Function2.apply, Functions.subN]
      rw [low, retryCountdownTest_succ, up, down, Option.some_bind, Option.some_bind, Option.some_bind, Option.some_bind,
        related x (y+1) hxy, related (x+1) y (by omega)]
      cases stop <;> rfl
  by_cases high : c ≤ x
  · have done : ∀ k, p.eval k x = seed (some x) := by
      intro k
      rw [pe, threshold]
      simp only [ascentValue, if_pos high]
      cases stop <;> rfl
    rw [(ForwardTrace.stop done).value, threshold]
    simp only [ascentValue, if_pos high]
    cases stop <;> rfl
  · have related := programValueAt_related p q (fun x y => x+y = c) rows (show x+(c-x) = c by omega)
    have distance : Functions.subN.apply (some c) (some x) = some (c-x) := by
      simp [Function2.apply, Functions.subN]; omega
    rw [related, threshold, distance]
    simp only [ascentValue, if_neg high, Option.some_bind]
    cases stop <;> rfl


private def sharedProgram (seedFirst first distributed : Bool) (test : ι → Option Bool) (retry exit : ι → Option ι)
    (seed : ι → Option (D α)) (c : ι → Option ℝ) : Recursion.Program ι (D α) (D α) :=
  let call (next : ι → Option ι) : Recursion.Program ι (D α) (D α) := .call (.constant next)
  let scale (a : Recursion.Program ι (D α) (D α)) : Recursion.Program ι (D α) (D α) :=
    .binary scaleValue (fun _ => rfl) scale_none_right (.constant c) a
  let add (a b : Recursion.Program ι (D α) (D α)) : Recursion.Program ι (D α) (D α) :=
    .binary addValue (fun _ => rfl) add_none_right a b
  let sum (a b : Recursion.Program ι (D α) (D α)) := if first then add a b else add b a
  let live := if distributed then sum (scale (call retry)) (scale (call exit)) else scale (sum (call retry) (call exit))
  if seedFirst then .branch (.constant test) (.constant seed) live else .branch (.constant test) live (.constant seed)

private theorem sharedProgram_eval (seedFirst first distributed : Bool) (test : ι → Option Bool) (retry exit : ι → Option ι)
    (seed : ι → Option (D α)) (c : ι → Option ℝ) (k : ι → Option (D α)) (x : ι) :
    (sharedProgram seedFirst first distributed test retry exit seed c).eval k x =
      returnChoice seedFirst (test x) (seed x) (if distributed
        then branchSum first (scaleValue (c x) ((retry x).bind k)) (scaleValue (c x) ((exit x).bind k))
        else scaleValue (c x) (branchSum first ((retry x).bind k) ((exit x).bind k))) := by
  cases seedFirst <;> cases first <;> cases distributed <;> rfl

/-- A common scale on two bare recursive calls of a live row. Distributing it
presents the same atomic model at every approximation. As one of the calls
retries the current state, no live state completes, so the whole function,
including its terminal and missing rows, is unchanged. -/
theorem functionValue_shared_scale (seedFirst first : Bool) (test : ι → Option Bool) (retry exit : ι → Option ι)
    (self : ∀ x, test x = some (!seedFirst) → retry x = some x)
    (seed : ι → Option (D α)) (c : ι → Option ℝ) (f g : (ι → Option (D α)) → ι → Option (D α))
    (source : ∀ k x, f k x = returnChoice seedFirst (test x) (seed x)
      (scaleValue (c x) (branchSum first ((retry x).bind k) ((exit x).bind k))))
    (target : ∀ k x, g k x = returnChoice seedFirst (test x) (seed x)
      (branchSum first (scaleValue (c x) ((retry x).bind k)) (scaleValue (c x) ((exit x).bind k)))) :
    functionValue (some (fun k => some (f k))) = functionValue (some (fun k => some (g k))) := by
  let p := sharedProgram seedFirst first false test retry exit seed c
  let t := sharedProgram seedFirst first true test retry exit seed c
  have pe (k x) := sharedProgram_eval seedFirst first false test retry exit seed c k x
  have te (k x) := sharedProgram_eval seedFirst first true test retry exit seed c k x
  have left (k) : some (f k) = some (fun x => p.eval k x) :=
    congrArg some (funext fun x => (source k x).trans (pe k x).symm)
  have right (k) : some (g k) = some (fun x => t.eval k x) :=
    congrArg some (funext fun x => (target k x).trans (te k x).symm)
  rw [functionValue_program p _ left, functionValue_program t _ right]
  apply congrArg some
  funext x
  have done (v : Option (D α)) (h : ∀ k, p.eval k x = v) (h' : ∀ k, t.eval k x = v) :
      programValueAt p x = programValueAt t x :=
    (ForwardTrace.stop h).value.trans (ForwardTrace.stop h').value.symm
  cases hx : test x with
  | none =>
    apply done none
    · intro k; rw [pe, hx]; cases seedFirst <;> rfl
    · intro k; rw [te, hx]; cases seedFirst <;> rfl
  | some b =>
    by_cases terminal : b = seedFirst
    · subst b
      apply done (seed x)
      · intro k; rw [pe, hx]; cases seedFirst <;> rfl
      · intro k; rw [te, hx]; cases seedFirst <;> rfl
    · have live : b = !seedFirst := by cases b <;> cases seedFirst <;> simp_all
      subst b
      have here := self x hx
      have strict (distributed : Bool) (k : ι → Option (D α)) (h : k x = none) :
          (sharedProgram seedFirst first distributed test retry exit seed c).eval k x = none := by
        rw [sharedProgram_eval, hx, here, Option.some_bind, h]
        cases seedFirst <;> cases first <;> cases distributed <;>
          simp [returnChoice, Binding.conditionalValue, branchSum, scale_none_right, add_none_left, add_none_right]
      rw [programValueAt_of_strict_self p x (strict false), programValueAt_of_strict_self t x (strict true)]
      apply kernelValueAt_same_models_on _ _ Set.univ _ (Set.mem_univ x)
      intro k l agree y _
      rw [pe, te]
      have call (next : ι → Option ι) : SameModels ((next y).bind k) ((next y).bind l) := by
        cases next y with
        | none => exact SameModels.refl _
        | some z => exact agree z (Set.mem_univ z)
      have shared : SameModels (scaleValue (c y) (branchSum first ((retry y).bind k) ((exit y).bind k)))
          (branchSum first (scaleValue (c y) ((retry y).bind l)) (scaleValue (c y) ((exit y).bind l))) := by
        cases first
        · exact (((call exit).add (call retry)).scale (c y)).trans (SameModels.scale_add _ _ _)
        · exact (((call retry).add (call exit)).scale (c y)).trans (SameModels.scale_add _ _ _)
      cases ht : test y with
      | none => cases seedFirst <;> exact SameModels.refl _
      | some e =>
        cases seedFirst <;> cases e
        all_goals first
          | exact SameModels.refl _
          | exact shared


/-- A common scale on an emission and a bare recursive call of an affine row.
Every row is strict in its call, so both functions are their kernel limits,
and distributing the scale presents the same atomic model at every
approximation. -/
theorem functionValue_shared_affine (swap : Bool) (seed : ι → Option (D α)) (c : ι → Option ℝ) (next : ι → Option ι)
    (f g : (ι → Option (D α)) → ι → Option (D α))
    (source : ∀ k x, f k x = scaleValue (c x)
      (if swap then addValue ((next x).bind k) (seed x) else addValue (seed x) ((next x).bind k)))
    (target : ∀ k x, g k x = affineRow swap (scaleValue (c x) (seed x)) (c x) ((next x).bind k)) :
    functionValue (some (fun k => some (f k))) = functionValue (some (fun k => some (g k))) := by
  let call : Recursion.Program ι (D α) (D α) := .call (.constant next)
  let add (a b : Recursion.Program ι (D α) (D α)) : Recursion.Program ι (D α) (D α) :=
    .binary addValue (fun _ => rfl) add_none_right a b
  let p : Recursion.Program ι (D α) (D α) := .binary scaleValue (fun _ => rfl) scale_none_right (.constant c)
    (if swap then add call (.constant seed) else add (.constant seed) call)
  have row (k x) : p.eval k x = scaleValue (c x)
      (if swap then addValue ((next x).bind k) (seed x) else addValue (seed x) ((next x).bind k)) := by
    cases swap <;> rfl
  have missing (x) : p.eval (fun _ => none) x = none := by
    rw [row]; cases next x <;> cases swap <;> simp [add_none_left, add_none_right, scale_none_right]
  rw [functionValue_strict p _ (fun k => congrArg some (funext fun x => (source k x).trans (row k x).symm)) missing,
    functionValue_affine_kernel swap (fun x => scaleValue (c x) (seed x)) c next (fun k => congrArg some (funext (target k)))]
  apply congrArg some; funext x
  apply kernelValueAt_same_models_on _ _ Set.univ _ (Set.mem_univ x)
  intro k l agree y _
  have tail : SameModels ((next y).bind k) ((next y).bind l) := by
    cases next y with
    | none => exact SameModels.refl _
    | some z => exact agree z (Set.mem_univ _)
  rw [row]
  cases swap
  · exact (((SameModels.refl (seed y)).add tail).scale (c y)).trans (SameModels.scale_add _ _ _)
  · exact ((tail.add (SameModels.refl (seed y))).scale (c y)).trans (SameModels.scale_add _ _ _)

end QSym.Distribution.Atomic
