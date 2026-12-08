import QSym.DistributionAbsorptionProbe
import QSym.DistributionAbsorptionStalled

/-! A finite recursive kernel with a reachable cycle cannot return a finite
flat unfolding. When it reaches at most one output, the atomic completion
has a canonical presentation, including a zero-weight visited output. -/
noncomputable section
namespace QSym.Distribution.Atomic
open scoped ENNReal

def AbsorptionRow.agreesWith : AbsorptionRow n α → Option α → Prop
  | .stop a, common => some a = common
  | .fork .., _ | .reject, _ | .advance .., _ => True

def absorptionSingletonCheck (rows : Fin n → AbsorptionRow n α) (start : Fin n)
    (v w : Fin n → ℚ) (c : ℚ) (stalled : Fin n → Bool) : Bool :=
  absorptionCovers rows start && absorptionCheck rows v w c && stalled start &&
    decide (∀ i, stalled i = true → (rows i).stalledStep stalled = true)

def singletonAnswer (out : Option α) (q : ℚ) : Option (D α) :=
  match out with
  | none => some .zero
  | some a => some (if q = 1 then .dirac a else .scale (q : ℝ) (.dirac a))

private theorem single_weights (rows : Fin n → AbsorptionRow n α) (out : Option α)
    (agree : ∀ j, (rows j).agreesWith out) (pos : ∀ j, (rows j).positive)
    (d : ℕ) (i : Fin n) (x : α) :
    let u := Absorption.approx (fun j => (rows j).coefficient) (fun j => ((rows j).immediate 1 : ℝ))
    (∀ d j, 0 ≤ u d j) → (rowModel rows d i).1 x = ENNReal.ofReal (u d i) * outputAtom out x := by
  intro u h0
  induction d generalizing i with
  | zero => simp [rowModel, u, Absorption.approx]
  | succ d ih =>
    have step : u (d+1) i = ((rows i).immediate 1 : ℝ) + match rows i with
        | .stop _ | .reject => 0
        | .advance q l => (q.getD 1 : ℚ)*u d l
        | .fork p q l r => (p:ℝ)*u d l + (q:ℝ)*u d r :=
      congrArg₂ HAdd.hAdd rfl (AbsorptionRow.rowStep rows i _)
    rw [step, rowModel]
    cases hr : rows i with
    | advance q l =>
      have hq : 0 ≤ q.getD 1 := by simpa [hr, AbsorptionRow.positive] using pos i
      have qr : 0 ≤ ((q.getD 1 : ℚ) : ℝ) := by exact_mod_cast hq
      simp only [AbsorptionRow.model, AbsorptionRow.immediate, Rat.cast_zero, zero_add,
        ENNReal.ofReal_mul qr, mul_assoc, ih]
    | reject => simp [AbsorptionRow.model, AbsorptionRow.immediate]
    | stop a =>
      have h := agree i
      rw [hr] at h
      change some a = out at h
      simp [AbsorptionRow.model, AbsorptionRow.immediate, ← h, outputAtom]
    | fork p q l r =>
      have hpos := pos i
      rw [hr] at hpos
      obtain ⟨hp,hq⟩ := hpos
      have p0 : 0 ≤ (p : ℝ) := by exact_mod_cast hp
      have q0 : 0 ≤ (q : ℝ) := by exact_mod_cast hq
      simp only [AbsorptionRow.model, AbsorptionRow.immediate, Rat.cast_zero, zero_add,
        ENNReal.ofReal_add (mul_nonneg p0 (h0 _ _)) (mul_nonneg q0 (h0 _ _)),
        ENNReal.ofReal_mul p0, ENNReal.ofReal_mul q0, add_mul, mul_assoc, ih]

private theorem single_visits (rows : Fin n → AbsorptionRow n α) (anchor : Option (Fin n))
    (same : ∀ j, (rows j).agreesWith (anchor.bind (fun k => (rows k).output))) :
    {a | ∃ j, (rows j).output = some a} = {a | anchor.bind (fun k => (rows k).output) = some a} := by
  ext a
  constructor
  · rintro ⟨i, hi⟩
    have h := same i
    cases e : rows i <;> simp_all [AbsorptionRow.output, AbsorptionRow.agreesWith]
  · intro h
    cases anchor with
    | none => contradiction
    | some i => exact ⟨i, h⟩

theorem functionValue_absorption_singleton {ι α : Type}
    (f : (ι → Option (D α)) → Option (ι → Option (D α)))
    (states : Fin n → ι) (rows : Fin n → AbsorptionRow n α) (start : Fin n)
    (anchor : Option (Fin n)) (v w : Fin n → ℚ) (c : ℚ) (stalled : Fin n → Bool)
    (valid : absorptionSingletonCheck rows start v w c stalled = true)
    (same : ∀ j, (rows j).agreesWith (anchor.bind (fun k => (rows k).output)))
    (source : ∀ k i, (f k).bind (· (states i)) = (rows i).run (fun j => k (states j))) :
    (functionValue (some f)).bind (· (states start)) =
      singletonAnswer (anchor.bind (fun k => (rows k).output)) (v start) := by
  simp only [absorptionSingletonCheck, Bool.and_eq_true, decide_eq_true_eq] at valid
  obtain ⟨⟨⟨cover, mass⟩, startStalled⟩, closed⟩ := valid
  let u := Absorption.approx (fun j => (rows j).coefficient) (fun j => ((rows j).immediate 1 : ℝ))
  obtain ⟨pos,v0,mono,sup⟩ := absorption_stages rows _ v w c mass start
  have u0 d i : 0 ≤ u d i := (mono i (Nat.zero_le d) : u 0 i ≤ u d i)
  let out := anchor.bind (fun k => (rows k).output)
  have weights x : (⨆ d, rowModel rows d start).1 x = ENNReal.ofReal (v start : ℝ) * outputAtom out x := by
    rw [Prod.fst_iSup, iSup_apply]
    simp_rw [single_weights rows out same pos _ _ x u0]
    rw [← ENNReal.iSup_mul, sup]
  have lim : (⨆ d, rowModel rows d start) =
      ((fun x => ENNReal.ofReal (v start : ℝ) * outputAtom out x), {a | out = some a}) :=
    Prod.ext (funext weights) ((absorption_visits rows start cover).trans (single_visits rows anchor same))
  change (Recursion.settle (fun d => Recursion.iterate f d (states start))).orElse _ = _
  rw [Recursion.settle_eq_none (fun ⟨z,N,h⟩ => by
    have hz := h N le_rfl
    rw [absorption_stalled f states rows source stalled closed N start startStalled] at hz
    contradiction)]
  change limitValue _ = singletonAnswer out _
  rw [limitValue_eq (absorption_source_tracks f states rows source pos start), lim]
  cases out with
  | none => simpa [singletonAnswer, outputAtom] using (realizeChain_zero (fun d => rowModel rows d start))
  | some a =>
    have e : ((v start : ℝ) = 1) ↔ v start = 1 := by exact_mod_cast Iff.rfl
    simpa [singletonAnswer, outputAtom, e, eq_comm (a := a)] using
      (realizeChain_singleton a (v0 start) (fun d => rowModel rows d start))

theorem reduce_absorption_singleton {i o : Binding.Ty}
    (src : Binding.Expr (.arrow i (.distribution o) :: Γ) (.arrow i (.distribution o)))
    (arg : Binding.Expr Γ i) (ans : Binding.Expr Γ (.distribution o))
    (states : Fin n → i.denote) (rows : Fin n → AbsorptionRow n o.denote) (start : Fin n)
    (anchor : Option (Fin n)) (v w : Fin n → ℚ) (c : ℚ) (stalled : Fin n → Bool)
    (valid : absorptionSingletonCheck rows start v w c stalled = true)
    (same : ∀ j, (rows j).agreesWith (anchor.bind (fun k => (rows k).output)))
    (atArg : ∀ ξ (ρ : Binding.Env Γ), arg.eval ξ ρ = some (states start))
    (source : ∀ ξ (ρ : Binding.Env Γ) k j,
      (src.eval ξ (ρ.cons (some k))).bind (· (states j)) = (rows j).run (fun i => k (states i)))
    (atAns : ∀ ξ (ρ : Binding.Env Γ), ans.eval ξ ρ =
      singletonAnswer (anchor.bind (fun k => (rows k).output)) (v start)) :
    Binding.Reduction (.app (.unary (a := .arrow (.arrow i (.distribution o)) (.arrow i (.distribution o)))
      (b := .arrow i (.distribution o)) functionValue (.lam src)) arg) ans :=
  .ofEq (fun ξ ρ => by
    simp only [Binding.Expr.eval, atArg, Option.some_bind, atAns]
    exact functionValue_absorption_singleton (fun k => src.eval ξ (ρ.cons (some k))) states rows start
      anchor v w c stalled valid same (source ξ ρ))

/-- Replace each terminating output with the given value. The graph, its
weights and the paths on which the flat iteration stalls stay the same. -/
def AbsorptionRow.fill (r : AbsorptionRow n Unit) (a : α) : AbsorptionRow n α :=
  match r with
  | .advance q j => .advance q j
  | .reject => .reject
  | .stop _ => .stop a
  | .fork p q l r => .fork p q l r

theorem absorptionCovers_fill (rows : Fin n → AbsorptionRow n Unit) (values : Fin n → α) (start : Fin n) :
    absorptionCovers (fun j => (rows j).fill (values j)) start = absorptionCovers rows start := by
  have edge (j l) : ((rows j).fill (values j)).edge l ↔ (rows j).edge l := by cases rows j <;> rfl
  apply Bool.eq_iff_iff.mpr
  simp only [absorptionCovers, decide_eq_true_eq, edge]

theorem absorptionCheckFor_fill (rows : Fin n → AbsorptionRow n Unit) (values : Fin n → α)
    (reward v w : Fin n → ℚ) (c : ℚ) :
    absorptionCheckFor (fun j => (rows j).fill (values j)) reward v w c = absorptionCheckFor rows reward v w c := by
  have positive (j) : ((rows j).fill (values j)).positive ↔ (rows j).positive := by cases rows j <;> rfl
  have immediate (j t) : ((rows j).fill (values j)).immediate t = (rows j).immediate t := by cases rows j <;> rfl
  have next (j f) : ((rows j).fill (values j)).next f = (rows j).next f := by cases rows j <;> rfl
  apply Bool.eq_iff_iff.mpr
  simp only [absorptionCheckFor, decide_eq_true_eq, positive, immediate, next]

private theorem absorption_fill_check (rows : Fin n → AbsorptionRow n Unit)
    (a : α) (start : Fin n) (v w : Fin n → ℚ) (c : ℚ) (stalled : Fin n → Bool) :
    absorptionSingletonCheck (fun j => (rows j).fill a) start v w c stalled =
      absorptionSingletonCheck rows start v w c stalled := by
  have steps (j) : ((rows j).fill a).stalledStep stalled = (rows j).stalledStep stalled := by cases rows j <;> rfl
  simp only [absorptionSingletonCheck, absorptionCheck, absorptionCovers_fill rows (fun _ => a),
    absorptionCheckFor_fill rows (fun _ => a), steps]

/-- Each stop demands the same possibly missing value. Both children of a fork
are evaluated, including edges of weight zero. -/
def AbsorptionRow.runPoint (r : AbsorptionRow n Unit) (point : Option α) (k : Fin n → Option (D α)) : Option (D α) :=
  match r with
  | .advance q j => (AbsorptionRow.advance q j : AbsorptionRow n α).run k
  | .reject => some .zero
  | .stop _ => diracValue point
  | .fork p q i j => addValue (scaleValue (some (p : ℝ)) (k i)) (scaleValue (some (q : ℝ)) (k j))

private theorem missing_reachable (rows : Fin n → AbsorptionRow n Unit) (start anchor : Fin n)
    (cover : absorptionCovers rows start = true) (stop : rows anchor = .stop ())
    (points : Fin n → Option α) (absent : points anchor = none)
    (u : ℕ → Fin n → Option (D α)) (step : ∀ d i, u (d+1) i = (rows i).runPoint (points i) (u d)) :
    ∃ N, ∀ d ≥ N, u d start = none := by
  have reachable : ∀ j, j = start ∨ ∃ i < j, (rows i).edge j := of_decide_eq_true cover
  let missing (j : Fin n) := ∃ N, ∀ d ≥ N, u d j = none
  have back (j : Fin n) : missing j → missing start := by
    apply (measure (fun k : Fin n => k.val)).wf.induction j
    intro j ih h
    rcases reachable j with rfl | ⟨i, lt, edge⟩
    · exact h
    · apply ih i lt
      obtain ⟨N, bad⟩ := h
      refine ⟨N+1, ?_⟩
      intro d hd
      cases d with
      | zero => omega
      | succ d =>
        rw [step]
        have hj := bad d (by omega)
        cases hr : rows i with
        | stop | reject => simp [hr, AbsorptionRow.edge] at edge
        | advance q l =>
          obtain rfl : j = l := by simpa [hr, AbsorptionRow.edge] using edge
          cases q <;> simp [AbsorptionRow.runPoint, AbsorptionRow.run, hj, scaleValue]
        | fork p q l r =>
          rcases (show j = l ∨ j = r by simpa [hr, AbsorptionRow.edge] using edge) with rfl | rfl
          · simp [AbsorptionRow.runPoint, hj, scaleValue, addValue]
          · cases u d l <;> simp [AbsorptionRow.runPoint, hj, scaleValue, addValue, *]
  apply back anchor
  refine ⟨1, ?_⟩
  intro d hd
  cases d with
  | zero => omega
  | succ d => rw [step, stop, absent]; rfl

/-- A single missing exit reached along strict transitions makes the result
missing, including when one of those transitions has zero coefficient. -/
theorem functionValue_missing_output {ι α : Type} (f : (ι → Option (D α)) → Option (ι → Option (D α)))
    (states : Fin n → ι) (rows : Fin n → AbsorptionRow n Unit) (start anchor : Fin n)
    (cover : absorptionCovers rows start = true) (stop : rows anchor = .stop ())
    (points : Fin n → Option α) (absent : points anchor = none)
    (source : ∀ k j, (f k).bind (· (states j)) = (rows j).runPoint (points j) (fun i => k (states i))) :
    (functionValue (some f)).bind (· (states start)) = none := by
  have strict (u : ℕ → ι → Option (D α)) (step : ∀ d x, u (d+1) x = (f (u d)).bind (· x)) :=
    missing_reachable rows start anchor cover stop points absent (fun d j => u d (states j))
      (fun d j => (step d _).trans (source (u d) j))
  obtain ⟨N,flat⟩ := strict (Recursion.iterate f) (fun _ _ => rfl)
  obtain ⟨M,atomic⟩ := strict (iterateKernel (fun k y => (f k).bind (· y))) (fun _ _ => rfl)
  change (Recursion.settle (fun d => Recursion.iterate f d (states start))).orElse _ = _
  rw [Recursion.settle_eq_none (fun ⟨v,K,stable⟩ =>
    Option.noConfusion ((stable (max N K) (le_max_right _ _)).symm.trans (flat (max N K) (le_max_left _ _))))]
  exact limitValue_missing (atomic M le_rfl)

def pointAnswer (point : Option α) (q : ℚ) : Option (D α) :=
  if q = 1 then diracValue point else scaleValue (some (q : ℝ)) (diracValue point)

/-- A captured function, distribution, type or scalar can itself be the
unique output. A missing terminal makes the root missing at all sufficiently
deep unfoldings, even if its probability of being sampled is zero. -/
theorem reduce_absorption_value {i o : Binding.Ty}
    (src : Binding.Expr (.arrow i (.distribution o) :: Γ) (.arrow i (.distribution o)))
    (arg : Binding.Expr Γ i) (point : Binding.Expr Γ o) (ans : Binding.Expr Γ (.distribution o))
    (states : Fin n → i.denote) (rows : Fin n → AbsorptionRow n Unit) (start anchor : Fin n)
    (v w : Fin n → ℚ) (c : ℚ) (stalled : Fin n → Bool)
    (valid : absorptionSingletonCheck rows start v w c stalled = true) (stop : rows anchor = .stop ())
    (atArg : ∀ ξ (ρ : Binding.Env Γ), arg.eval ξ ρ = some (states start))
    (source : ∀ ξ (ρ : Binding.Env Γ) k j,
      (src.eval ξ (ρ.cons (some k))).bind (· (states j)) = (rows j).runPoint (point.eval ξ ρ) (fun i => k (states i)))
    (atAns : ∀ ξ (ρ : Binding.Env Γ), ans.eval ξ ρ = pointAnswer (point.eval ξ ρ) (v start)) :
    Binding.Reduction (.app (.unary (a := .arrow (.arrow i (.distribution o)) (.arrow i (.distribution o)))
      (b := .arrow i (.distribution o)) functionValue (.lam src)) arg) ans :=
  .ofEq (fun ξ ρ => by
    let f := fun k => src.eval ξ (ρ.cons (some k))
    simp only [Binding.Expr.eval, atArg, Option.some_bind, atAns]
    cases h : point.eval ξ ρ with
    | none =>
      simp only [absorptionSingletonCheck, Bool.and_eq_true, decide_eq_true_eq] at valid
      rw [show pointAnswer (none : Option o.denote) (v start) = none by simp [pointAnswer, diracValue, scaleValue]]
      exact functionValue_missing_output f states rows start anchor valid.1.1.1 stop (fun _ => none) rfl
        (fun k j => by simpa only [h] using source ξ ρ k j)
    | some a =>
      have ha : ((rows anchor).fill a).output = some a := by rw [stop]; rfl
      have eq : pointAnswer (some a) (v start) = singletonAnswer (some a) (v start) := by
        by_cases hv : v start = 1 <;> simp [pointAnswer, singletonAnswer, hv, diracValue, scaleValue]
      rw [eq, ← ha]
      apply functionValue_absorption_singleton f states (fun j => (rows j).fill a) start (some anchor) v w c stalled
      · exact (absorption_fill_check rows a start v w c stalled).trans valid
      · intro j
        change ((rows j).fill a).agreesWith (((rows anchor).fill a).output)
        rw [ha]
        cases rows j <;> first | exact rfl | trivial
      · intro k j
        rw [show (f k).bind (· (states j)) = _ from source ξ ρ k j, h]
        cases rows j <;> rfl)

end QSym.Distribution.Atomic
