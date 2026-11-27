import QSym.DistributionAtomicDivergence
import QSym.DistributionAtomicOrbit
import QSym.DistributionAtomicLimit
import QSym.DistributionAtomicAffine

/-! Transport the recursive distribution before adding this round's emission.
For example, mapping every emitted natural number to its successor produces
a geometric distribution over the counter. -/
noncomputable section
namespace QSym.Distribution.Atomic
open scoped ENNReal Classical
variable {ι α : Type}

/-- A distribution transformer preserves the operations appearing in the
finite source unfoldings. Its action on increments does not assume continuity. -/
structure Transport (push : Option (D α) → Option (D α)) : Prop where
  missing : push none = none
  zero : push zeroValue = zeroValue
  add (a b) : push (addValue a b) = addValue (push a) (push b)
  scale (r : ℝ) (a) : push (scaleValue (some r) a) = scaleValue (some r) (push a)

theorem Transport.bind (k : α → Option (D α)) : Transport (fun d => bindValue d (some k)) :=
  ⟨rfl, rfl, fun _ _ => bind_addValue _ _ _, fun _ _ => bind_scaleValue _ _ _⟩

theorem Transport.realBind (k : ℝ → Option (D ℝ)) : Transport (fun d => GraphFibre.realBindValue d (some k)) :=
  ⟨rfl, rfl, fun _ _ => GraphFibre.realBind_addValue _ _ _, fun _ _ => GraphFibre.realBind_scaleValue _ _ _⟩

theorem Transport.reemit {push : Option (D α) → Option (D α)} (tr : Transport push)
    (point : ∀ a, push (some (.dirac a)) = some (.dirac a)) {d : D α} {k : Weights α}
    (hd : Represents d k) : push (some d) = some d := by
  induction hd with
  | zero => exact tr.zero
  | dirac a => exact point a
  | add _ _ ih jh =>
    change push (addValue (some _) (some _)) = _
    rw [tr.add, ih, jh]; rfl
  | scale hr _ ih =>
    change push (scaleValue (some _) (some _)) = _
    rw [tr.scale, ih]; rfl

private theorem Affine.reemit {f : D α → Option (D α)} {s q u} (h : Affine f s q u)
    {push : Option (D α) → Option (D α)} (tr : Transport push)
    (point : ∀ a, push (some (.dirac a)) = some (.dirac a)) :
    Affine (fun d => push (f d)) s q u := by
  refine ⟨h.nonneg, ?_⟩
  cases h.behavior with
  | missing hs step => exact .missing hs (fun d => by rw [step, tr.missing])
  | present hs hb step =>
    apply AffineBehavior.present hs hb
    intro d k hd
    obtain ⟨e, he, pe⟩ := step d k hd
    exact ⟨e, he ▸ tr.reemit point pe.1, pe⟩

/-- Binding a finite atomic approximation to its own Dirac preserves its
weights and visits, including inside a recursive affine expression. -/
theorem Affine.bind_self {f : D α → Option (D α)} {s q u} (h : Affine f s q u)
    {k : α → Option (D α)} (point : ∀ a, k a = some (.dirac a)) :
    Affine (fun d => bindValue (f d) (some k)) s q u :=
  h.reemit (Transport.bind k) point

theorem Affine.realBind_self {f : D ℝ → Option (D ℝ)} {s q u} (h : Affine f s q u)
    {k : ℝ → Option (D ℝ)} (point : ∀ a, k a = some (.dirac a)) :
    Affine (fun d => GraphFibre.realBindValue (f d) (some k)) s q u :=
  h.reemit (Transport.realBind k) point

theorem reemit_nat_zero (left : Bool) {v : Option ℕ} (zero : v = some 0) (a : ℕ) :
    diracValue (if left then Functions.addN.apply v (some a) else Functions.addN.apply (some a) v) = some (.dirac a) := by
  cases left <;> simp [zero, Functions.addN, Function2.apply, diracValue]

private theorem Transport.orbit_stages {push : Option (D α) → Option (D α)} (hp : Transport push)
    (b : ι → Option (D α)) (r : ℝ) (next : ι → ι) (states : Set ι) (closed : Set.MapsTo next states states)
    (move : ∀ a ∈ states, push (b a) = b (next a)) (n : ℕ) {x : ι} (hx : x ∈ states) :
    push (iterateKernel (orbitBody b (fun _ => r) next) n x) =
      iterateKernel (orbitBody b (fun _ => r) next) n (next x) := by
  induction n generalizing x with
  | zero => exact hp.zero
  | succ n ih => simp only [iterateKernel, orbitBody, hp.add, hp.scale, move x hx, ih (closed hx)]

theorem Transport.fixed_stages {push : Option (D α) → Option (D α)} (hp : Transport push)
    (b : ι → Option (D α)) (r : ℝ) (next : ι → ι) (states : Set ι) (closed : Set.MapsTo next states states)
    (move : ∀ a ∈ states, push (b a) = b (next a)) {x : ι} (hx : x ∈ states)
    {f : D α → Option (D α)} (body : ∀ d, f d = addValue (b x) (scaleValue (some r) (push (some d)))) (n : ℕ) :
    iterateBody f n = iterateKernel (orbitBody b (fun _ => r) next) n x := by
  have lift (v : Option (D α)) : v.bind f = addValue (b x) (scaleValue (some r) (push v)) := by
    cases v with
    | none => rw [hp.missing]; cases b x <;> rfl
    | some d => exact body d
  induction n with
  | zero => rfl
  | succ n ih => rw [iterateBody, ih, lift, hp.orbit_stages b r next states closed move n hx]; rfl

/-- Transport commutes with the whole source chain, so the reified distribution
agrees even for observations that distinguish visits with zero weight. -/
theorem Transport.kernelValueAt_fixed {push : Option (D α) → Option (D α)} (hp : Transport push)
    (b : ι → Option (D α)) (r : ℝ) (next : ι → ι) (states : Set ι) (closed : Set.MapsTo next states states)
    (move : ∀ a ∈ states, push (b a) = b (next a)) {x : ι} (hx : x ∈ states)
    {f : D α → Option (D α)} (body : ∀ d, f d = addValue (b x) (scaleValue (some r) (push (some d)))) :
    kernelValueAt (orbitBody b (fun _ => r) next) x = fixedValue (some f) :=
  congrArg limitValue (funext fun n => (hp.fixed_stages b r next states closed move hx body n).symm)

theorem Transport.functionValue_fixed {push : Option (D α) → Option (D α)} (hp : Transport push)
    (b : ι → Option (D α)) (r : Option ℝ) (next : ι → ι) (move : ∀ x, push (b x) = b (next x))
    {f : (ι → Option (D α)) → Option (ι → Option (D α))}
    (source : ∀ k, f k = some (fun x => addValue (b x) (scaleValue r (k (next x)))))
    {row : ι → D α → Option (D α)}
    (step : ∀ x d, row x d = addValue (b x) (scaleValue r (push (some d)))) :
    functionValue (some f) = some (fun x => fixedValue (some (row x))) := by
  let p : Recursion.Program ι (D α) (D α) :=
    .binary addValue (fun _ => rfl) add_none_right (.constant b)
      (.unary (scaleValue r) (scale_none_right r) (.call (.constant (fun x => some (next x)))))
  have noReturn (x : ι) : p.eval (fun _ => none) x = none := by
    change addValue (b x) (scaleValue r none) = none
    rw [scale_none_right, add_none_right]
  rw [functionValue_strict p f source noReturn]
  apply congrArg some
  funext x
  cases r with
  | none =>
    have missing (v : Option (D α)) : addValue (b x) (scaleValue none v) = none := add_none_right _
    exact (limitValue_missing (n := 1) (v := fun n => iterateKernel (fun k y => p.eval k y) n x)
      (missing _)).trans (fixed_missing (n := 1) ((step x .zero).trans (missing _))).symm
  | some r =>
    exact hp.kernelValueAt_fixed b r next Set.univ (fun _ _ => Set.mem_univ _)
      (fun a _ => move a) (Set.mem_univ x) (step x)

theorem Represents.finite_visits {d : D α} {w : Weights α} (p : Represents d w) : (visited d).Finite := by
  induction p with
  | zero => simp
  | dirac => simp
  | add _ _ ih jh => simpa only [visited_add] using ih.union jh
  | scale _ _ ih => simpa only [visited_scale] using ih

theorem realize_of_infinite_visits {m : Model α} (h : m.2.Infinite) : realize m = none := by
  rcases realize_cases m with ⟨_, _, hd⟩ | ⟨_, rfl, _⟩ | e
  · exact False.elim (h (hd.2 ▸ hd.1.finite_visits))
  · exact False.elim (h (Set.finite_singleton _))
  · exact e

/-- Observe the reified state of a kernel through its explicit orbit sum.
The observation agrees for both finite-support and countably supported limits. -/
theorem CountableObservation.kernel_orbit_on {o : Option (D α) → Option ℝ} (h : CountableObservation o)
    (b : ι → Option (D α)) (r : ι → ℝ) (next : ι → ι) (m : Kernel ι α) (states : Set ι)
    (closed : Set.MapsTo next states states) (seed : ∀ a ∈ states, ∃ d, b a = some d ∧ Presents d (m a))
    (nonneg : ∀ a ∈ states, 0 ≤ r a) {x : ι} (hx : x ∈ states) :
    o (kernelValueAt (orbitBody b r next) x) = o (orbitSeries b r next x) := by
  obtain ⟨s, hs, _⟩ := limitModel_eq_some_iff.mp (orbit_limit_on b r next m states closed seed nonneg hx)
  cases h.finite with
  | absent absent => rw [absent, absent]
  | linear p =>
    rw [kernelValueAt, limitValue_eq hs, h.at_chain p _ hs, probe_realizeChain_limit hs rfl rfl, probe_orbit_increments]
    rw [orbitSeries, probe_nat_sum, h.natSum]
    congr 1
    congr 1
    funext n
    obtain ⟨d, hd, pres⟩ := seed (next^[n] x) (closed.iterate n hx)
    rw [probe_scale, p.scale, hd]
    exact congrArg (QSym.Value.mul _) (p.atoms pres.1).symm

/-- Moving the recursive value along an orbit gives the explicit countable sum
under every supported scalar observer, including when states repeat. -/
theorem CountableObservation.forward_orbit_on {o : Option (D α) → Option ℝ} (h : CountableObservation o)
    {push : Option (D α) → Option (D α)} (hp : Transport push) (b : ι → Option (D α)) (r : ℝ)
    (hr : 0 ≤ r) (next : ι → ι) (m : Kernel ι α) (states : Set ι) (closed : Set.MapsTo next states states)
    (seed : ∀ a ∈ states, ∃ d, b a = some d ∧ Presents d (m a)) (move : ∀ a ∈ states, push (b a) = b (next a))
    {x : ι} (hx : x ∈ states)
    {f : D α → Option (D α)} (body : ∀ d, f d = addValue (b x) (scaleValue (some r) (push (some d)))) :
    o (fixedValue (some f)) = o (orbitSeries b (fun _ => r) next x) := by
  exact (congrArg (fun v => o (limitValue v)) (funext (hp.fixed_stages b r next states closed move hx body))).trans
    (h.kernel_orbit_on b (fun _ => r) next m states closed seed (fun _ _ => hr) hx)

/-- Compatibility with certificates that provide an infinite-visit witness. -/
theorem CountableObservation.forward_orbit {o : Option (D α) → Option ℝ} (h : CountableObservation o)
    {push : Option (D α) → Option (D α)} (hp : Transport push) (b : ι → Option (D α)) (r : ℝ)
    (hr : 0 ≤ r) (next : ι → ι) (m : Kernel ι α) (states : Set ι) (closed : Set.MapsTo next states states)
    (seed : ∀ a ∈ states, ∃ d, b a = some d ∧ Presents d (m a)) (move : ∀ a ∈ states, push (b a) = b (next a))
    {x : ι} (hx : x ∈ states) (_infinite : (⋃ n : ℕ, (m (next^[n] x)).2).Infinite)
    {f : D α → Option (D α)} (body : ∀ d, f d = addValue (b x) (scaleValue (some r) (push (some d)))) :
    o (fixedValue (some f)) = o (orbitSeries b (fun _ => r) next x) :=
  h.forward_orbit_on hp b r hr next m states closed seed move hx body

end QSym.Distribution.Atomic
