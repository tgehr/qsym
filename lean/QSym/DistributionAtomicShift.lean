import QSym.DistributionAtomicTransport
import QSym.DistributionForwardDomain
import QSym.DistributionUniformKernel
import QSym.DistributionForwardBound
import QSym.DistributionForwardComparison
import QSym.DistributionForwardEquality
import QSym.DistributionForwardCycle
import QSym.DistributionForwardCountdown
import QSym.SummationLinearity

/-! Source certificates for an atomic fixed point that shifts each recursively
emitted natural by a positive stride. The starting point may be partial. -/
noncomputable section
namespace QSym.Distribution.Atomic
open scoped ENNReal Classical

def shiftEmission (weighted : Bool) (p : Option ℝ) (a : Option ℕ) : Option (D ℕ) :=
  if weighted then scaleValue p (diracValue a) else diracValue a

def shiftKernel (left : Bool) (stride i : ℕ) : Option (D ℕ) := diracValue (shiftInput left stride i)

def shiftBody (weighted left : Bool) (p r : Option ℝ) (a : Option ℕ) (stride : ℕ) (d : D ℕ) :=
  addValue (shiftEmission weighted p a) (scaleValue r (bindValue (some d) (some (shiftKernel left stride))))

theorem functionValue_shift (weighted left : Bool) (w r : Option ℝ) (stride : ℕ)
    {f : (ℕ → Option (D ℕ)) → Option (ℕ → Option (D ℕ))}
    (source : ∀ k, f k = some (fun x => addValue (shiftEmission weighted w (some x))
      (scaleValue r ((shiftInput left stride x).bind k)))) :
    functionValue (some f) = some (fun x => fixedValue (some (shiftBody weighted left w r (some x) stride))) := by
  let b := fun x => shiftEmission weighted w (some x)
  let next := fun x => x+stride
  have input (x : ℕ) : shiftInput left stride x = some (next x) := shiftInput_add left stride x
  have move (x : ℕ) : bindValue (b x) (some (shiftKernel left stride)) = b (next x) := by
    cases weighted with
    | false => exact congrArg diracValue (input x)
    | true =>
      cases w with
      | none => rfl
      | some w =>
        change scaleValue (some w) (diracValue (shiftInput left stride x)) = _
        rw [input]; rfl
  apply (Transport.bind _).functionValue_fixed b r next move _ (fun _ _ => rfl)
  intro k
  simpa only [input, Option.some_bind] using source k

/-- Keep the two fixed-point operators opaque to conversion in an exported
proof. The certificate identifies only the source application and one row. -/
theorem functionValue_shift_source (weighted left : Bool) (w r : Option ℝ) (stride : ℕ)
    (f : (ℕ → Option (D ℕ)) → Option (ℕ → Option (D ℕ))) (row : ℕ → D ℕ → Option (D ℕ))
    (source : ∀ k, f k = some (fun x => addValue (shiftEmission weighted w (some x))
      (scaleValue r ((shiftInput left stride x).bind k))))
    (output : ∀ x d, row x d = shiftBody weighted left w r (some x) stride d) :
    functionValue (some f) = some (fun x => fixedValue (some (row x))) :=
  (functionValue_shift weighted left w r stride source).trans
    (congrArg some (funext fun x => congrArg (fun g => fixedValue (some g)) (funext fun d => (output x d).symm)))

section
local notation "NatDist" => Binding.Ty.distribution (Binding.Ty.scalar QSym.Ty.natural)
local notation "NatKernel" => Binding.Ty.arrow (Binding.Ty.scalar QSym.Ty.natural) NatDist

-- Abstract the two semantic operators while aligning binders. This lets the
-- kernel reduce Expr.eval without unfolding either fixed-point construction.
private theorem reduce_function_rows {a b : Binding.Ty} (src : Binding.Expr (.arrow a b :: Γ) (.arrow a b))
    (row : Binding.Expr (b :: a :: Γ) b)
    (fixFunction : Option ((a.denote → Option b.denote) → Option (a.denote → Option b.denote)) →
      Option (a.denote → Option b.denote))
    (fixRow : Option (b.denote → Option b.denote) → Option b.denote)
    (h : ∀ ξ (ρ : Binding.Env Γ), fixFunction (some fun k => src.eval ξ (ρ.cons (some k))) =
      some (fun x => fixRow (some fun d => row.eval ξ (Binding.Env.cons (a := b) (some d)
        (Binding.Env.cons (a := a) (some x) ρ))))) :
    Binding.Reduction (.unary (a := .arrow (.arrow a b) (.arrow a b)) (b := .arrow a b) fixFunction (.lam src))
      (.lam (.unary (a := .arrow b b) (b := b) fixRow (.lam row))) := .ofEq h

theorem reduce_uniform_affine {a b : Binding.Ty} (swap : Bool)
    (src : Binding.Expr (.arrow a (.distribution b) :: Γ) (.arrow a (.distribution b)))
    (seed : Binding.Expr Γ (.distribution b)) (rate : Binding.Expr Γ (.scalar .real))
    (step : Binding.Expr (a :: Γ) a) (row : Binding.Expr (.distribution b :: a :: Γ) (.distribution b))
    (total : Binding.Reduction (.lam (.defined step)) (.lam (.scalar (.bool true))))
    (source : ∀ ξ (ρ : Binding.Env Γ) k, src.eval ξ (ρ.cons (some k)) = some (fun x =>
      affineRow swap (seed.eval ξ ρ) (rate.eval ξ ρ) ((step.eval ξ (ρ.cons (some x))).bind k)))
    (output : ∀ ξ (ρ : Binding.Env Γ) (x : a.denote) (d : D b.denote),
      row.eval ξ (Binding.Env.cons (a := .distribution b) (some d) (Binding.Env.cons (a := a) (some x) ρ)) =
        retryBody swap false (rate.eval ξ ρ) (seed.eval ξ ρ) d) :
    Binding.Reduction (.unary (a := .arrow (.arrow a (.distribution b)) (.arrow a (.distribution b)))
      (b := .arrow a (.distribution b)) functionValue (.lam src))
      (.lam (.unary (a := .arrow (.distribution b) (.distribution b)) (b := .distribution b) fixedValue (.lam row))) := by
  apply reduce_function_rows src row functionValue fixedValue
  intro ξ ρ
  have closed (x : a.denote) (_ : x ∈ (Set.univ : Set a.denote)) :
      (seed.eval ξ ρ = seed.eval ξ ρ) ∧ (rate.eval ξ ρ = rate.eval ξ ρ) ∧
        ∃ y ∈ (Set.univ : Set a.denote), step.eval ξ (ρ.cons (some x)) = some y := by
    obtain ⟨y, eq⟩ := total_of_forward_check step total ξ ρ x
    exact ⟨rfl, rfl, y, Set.mem_univ _, eq⟩
  obtain ⟨value, hv, rows⟩ := functionValue_affine_on swap (fun _ => seed.eval ξ ρ) (fun _ => rate.eval ξ ρ) _
    Set.univ _ _ closed (source ξ ρ)
  rw [hv]
  apply congrArg some
  funext x
  exact (rows x (Set.mem_univ _)).trans (congrArg (fun g => fixedValue (some g)) (funext fun d => (output ξ ρ x d).symm))

/-- Check the domain via the ordinary reduction of a silent kernel with the
same state update. Conversion only needs the two source rows and the bare
fixed-point row. -/
theorem reduce_uniform_paths {a b : Binding.Ty} (swap : Bool)
    (src forward : Binding.Expr (.arrow a (.distribution b) :: Γ) (.arrow a (.distribution b)))
    (seed : Binding.Expr Γ (.distribution b)) (rate : Binding.Expr Γ (.scalar .real))
    (step : Binding.Expr (a :: Γ) a) (gate : Binding.Expr (a :: Γ) (.distribution b))
    (row : Binding.Expr (.distribution b :: a :: Γ) (.distribution b))
    (paths : Binding.Reduction (.unary (a := .arrow (.arrow a (.distribution b)) (.arrow a (.distribution b)))
      (b := .arrow a (.distribution b)) functionValue (.lam forward)) (.lam gate))
    (source : ∀ ξ (ρ : Binding.Env Γ) k, src.eval ξ (ρ.cons (some k)) = some (fun x =>
      affineRow swap (seed.eval ξ ρ) (rate.eval ξ ρ) ((step.eval ξ (ρ.cons (some x))).bind k)))
    (silent : ∀ ξ (ρ : Binding.Env Γ) k, forward.eval ξ (ρ.cons (some k)) = some (fun x =>
      (step.eval ξ (ρ.cons (some x))).bind k))
    (output : ∀ ξ (ρ : Binding.Env Γ) (x : a.denote) (d : D b.denote),
      row.eval ξ (Binding.Env.cons (a := .distribution b) (some d) (Binding.Env.cons (a := a) (some x) ρ)) =
        retryBody swap false (rate.eval ξ ρ) (seed.eval ξ ρ) d) :
    Binding.Reduction (.unary (a := .arrow (.arrow a (.distribution b)) (.arrow a (.distribution b)))
      (b := .arrow a (.distribution b)) functionValue (.lam src))
      (.lam (.seq gate (.unary (a := .arrow (.distribution b) (.distribution b)) (b := .distribution b) fixedValue (.lam row)))) := by
  apply reduceFunction src _ functionValue (fun ξ ρ x => (gate.eval ξ (ρ.cons (some x))).bind fun _ =>
    fixedValue (some (fun d => row.eval ξ (Binding.Env.cons (a := .distribution b) (some d) (Binding.Env.cons (a := a) (some x) ρ))))) _ (fun _ _ _ => rfl)
  intro ξ ρ
  have checked : functionValue (some (fun k => forward.eval ξ (ρ.cons (some k)))) =
      some (fun x => gate.eval ξ (ρ.cons (some x))) := Binding.Reduction.sound paths ξ ρ
  rw [functionValue_affine_paths swap (seed.eval ξ ρ) (rate.eval ξ ρ) _ (source ξ ρ) (silent ξ ρ), checked]
  apply congrArg some
  funext x
  apply congrArg ((gate.eval ξ (ρ.cons (some x))).bind)
  funext _
  exact congrArg (fun h => fixedValue (some h)) (funext fun d => (output ξ ρ x d).symm)

/-- Equality of a possibly partial observation across every defined step. -/
def PreservedBy {a c : Binding.Ty} (step : Binding.Expr (a :: Γ) a) (obs : Binding.Expr (a :: Γ) c) : Prop :=
  ∀ ξ (ρ : Binding.Env Γ) (x y : a.denote), step.eval ξ (ρ.cons (some x)) = some y →
    obs.eval ξ (ρ.cons (some y)) = obs.eval ξ (ρ.cons (some x))

theorem preserved_guard {a c : Binding.Ty} (p : Binding.Expr (a :: Γ) (.scalar .bool))
    (raw : Binding.Expr (a :: Γ) a) (obs : Binding.Expr (a :: Γ) c) (h : PreservedBy raw obs) :
    PreservedBy (.guard p raw) obs := fun ξ ρ x y next =>
  h ξ ρ x y (guard_payload (p := p.eval ξ (ρ.cons (some x))) next)

theorem preserved_unary {a b c : Binding.Ty} (step : Binding.Expr (a :: Γ) a)
    (op : Option b.denote → Option c.denote) (arg : Binding.Expr (a :: Γ) b) (h : PreservedBy step arg) :
    PreservedBy step (.unary op arg) := fun ξ ρ x y hx => congrArg op (h ξ ρ x y hx)

theorem preserved_binary {a b c e : Binding.Ty} (step : Binding.Expr (a :: Γ) a)
    (op : Option b.denote → Option c.denote → Option e.denote)
    (u : Binding.Expr (a :: Γ) b) (v : Binding.Expr (a :: Γ) c) (hu : PreservedBy step u) (hv : PreservedBy step v) :
    PreservedBy step (.binary op u v) := fun ξ ρ x y hx => congrArg₂ op (hu ξ ρ x y hx) (hv ξ ρ x y hx)

/-- The two checked observations share a normal form. Sequencing the
current observation makes the certificate applicable to partial updates. -/
theorem preserved_by_checks {a c : Binding.Ty} (step : Binding.Expr (a :: Γ) a)
    (obs after : Binding.Expr (a :: Γ) c) (normal : Binding.Expr Γ (.arrow a c))
    (left : Binding.Reduction (.lam after) normal) (right : Binding.Reduction (.lam (.seq step obs)) normal)
    (composed : ∀ ξ (ρ : Binding.Env Γ) (x : a.denote), after.eval ξ (ρ.cons (some x)) =
      (step.eval ξ (ρ.cons (some x))).bind (fun y => obs.eval ξ (ρ.cons (some y)))) : PreservedBy step obs := by
  intro ξ ρ x y h
  have eq := congrFun (Option.some.inj ((left.sound ξ ρ).trans (right.sound ξ ρ).symm)) x
  change after.eval ξ (ρ.cons (some x)) = (step.eval ξ (ρ.cons (some x))).bind (fun _ => obs.eval ξ (ρ.cons (some x))) at eq
  simpa only [composed, h, Option.some_bind] using eq

theorem reduce_invariant_paths {a b : Binding.Ty} (swap : Bool)
    (src forward : Binding.Expr (.arrow a (.distribution b) :: Γ) (.arrow a (.distribution b)))
    (seed : Binding.Expr (a :: Γ) (.distribution b)) (rate : Binding.Expr (a :: Γ) (.scalar .real))
    (step : Binding.Expr (a :: Γ) a) (gate : Binding.Expr (a :: Γ) (.distribution b))
    (row : Binding.Expr (.distribution b :: a :: Γ) (.distribution b))
    (paths : Binding.Reduction (.unary (a := .arrow (.arrow a (.distribution b)) (.arrow a (.distribution b)))
      (b := .arrow a (.distribution b)) functionValue (.lam forward)) (.lam gate))
    (stableSeed : PreservedBy step seed) (stableRate : PreservedBy step rate)
    (source : ∀ ξ (ρ : Binding.Env Γ) k, src.eval ξ (ρ.cons (some k)) = some (fun x =>
      affineRow swap (seed.eval ξ (ρ.cons (some x))) (rate.eval ξ (ρ.cons (some x))) ((step.eval ξ (ρ.cons (some x))).bind k)))
    (silent : ∀ ξ (ρ : Binding.Env Γ) k, forward.eval ξ (ρ.cons (some k)) = some (fun x =>
      (step.eval ξ (ρ.cons (some x))).bind k))
    (output : ∀ ξ (ρ : Binding.Env Γ) (x : a.denote) (d : D b.denote),
      row.eval ξ (Binding.Env.cons (a := .distribution b) (some d) (Binding.Env.cons (a := a) (some x) ρ)) =
        retryBody swap false (rate.eval ξ (ρ.cons (some x))) (seed.eval ξ (ρ.cons (some x))) d) :
    Binding.Reduction (.unary (a := .arrow (.arrow a (.distribution b)) (.arrow a (.distribution b)))
      (b := .arrow a (.distribution b)) functionValue (.lam src))
      (.lam (.seq gate (.unary (a := .arrow (.distribution b) (.distribution b)) (b := .distribution b) fixedValue (.lam row)))) := by
  apply reduceFunction src _ functionValue (fun ξ ρ x => (gate.eval ξ (ρ.cons (some x))).bind fun _ =>
    fixedValue (some (fun d => row.eval ξ (Binding.Env.cons (a := .distribution b) (some d) (Binding.Env.cons (a := a) (some x) ρ))))) _ (fun _ _ _ => rfl)
  intro ξ ρ
  have checked : functionValue (some (fun k => forward.eval ξ (ρ.cons (some k)))) =
      some (fun x => gate.eval ξ (ρ.cons (some x))) := Binding.Reduction.sound paths ξ ρ
  rw [functionValue_affine_invariant swap (fun x => seed.eval ξ (ρ.cons (some x))) (fun x => rate.eval ξ (ρ.cons (some x))) _
    (fun x y h => ⟨stableSeed ξ ρ x y h, stableRate ξ ρ x y h⟩) (source ξ ρ) (silent ξ ρ), checked]
  apply congrArg some
  funext x
  apply congrArg ((gate.eval ξ (ρ.cons (some x))).bind)
  funext _
  exact congrArg (fun h => fixedValue (some h)) (funext fun d => (output ξ ρ x d).symm)

set_option maxHeartbeats 1600000 in
theorem reduce_function_shift (src : Binding.Expr (NatKernel :: Γ) NatKernel)
    (row : Binding.Expr (NatDist :: .scalar .natural :: Γ) NatDist)
    (weighted left : Bool) (stride : ℕ) (w r : Env → Binding.Env Γ → Option ℝ)
    (input : ∀ ξ ρ k, src.eval ξ (ρ.cons (some k)) = some (fun x =>
      addValue (shiftEmission weighted (w ξ ρ) (some x)) (scaleValue (r ξ ρ) ((shiftInput left stride x).bind k))))
    (output : ∀ ξ (ρ : Binding.Env Γ) x d,
      row.eval ξ (Binding.Env.cons (a := NatDist) (some d) (Binding.Env.cons (a := .scalar .natural) (some x) ρ)) =
        shiftBody weighted left (w ξ ρ) (r ξ ρ) (some x) stride d) :
    Binding.Reduction (.unary (a := .arrow NatKernel NatKernel) (b := NatKernel) functionValue (.lam src))
      (.lam (.unary (a := .arrow NatDist NatDist) (b := NatDist) fixedValue (.lam row))) :=
  reduce_function_rows src row functionValue fixedValue fun ξ ρ =>
    functionValue_shift_source weighted left (w ξ ρ) (r ξ ρ) stride
      (fun k => src.eval ξ (ρ.cons (some k)))
      (fun x d => row.eval ξ (Binding.Env.cons (a := NatDist) (some d) (Binding.Env.cons (a := .scalar .natural) (some x) ρ)))
      (input ξ ρ) (output ξ ρ)
end

private def aboveCounter (last : ℕ) : Binding.Expr (.scalar .natural :: Γ) (.scalar .bool) :=
  .binary Functions.ltN.apply (.scalar (.nat last)) (.var .here)

private theorem aboveCounter_eval (last x : ℕ) (ξ : Env) (ρ : Binding.Env Γ) :
    (aboveCounter last).eval ξ (ρ.cons (some x)) = some (decide (last < x)) := by
  simp [aboveCounter, Binding.Expr.eval, Binding.Env.cons, Expr.eval, Functions.ltN, Function2.apply]

theorem forward_after_guard (p : Binding.Expr (.scalar .natural :: Γ) (.scalar .bool)) (last : ℕ)
    (tail : Binding.Reduction (.lam (.conditional (aboveCounter last) (.unary Binding.holdsValue p) (.scalar (.bool true))))
      (.lam (.scalar (.bool true)))) (ξ : Env) (ρ : Binding.Env Γ) (x : ℕ) (hx : last < x) :
    p.eval ξ (ρ.cons (some x)) = some true := by
  have h := congrFun (Option.some.inj (Binding.Reduction.sound tail ξ ρ)) x
  change Binding.conditionalValue ((aboveCounter last).eval ξ (ρ.cons (some x)))
    (Binding.holdsValue (p.eval ξ (ρ.cons (some x)))) (some true) = some true at h
  rw [aboveCounter_eval] at h
  simpa [hx, Binding.conditionalValue, Binding.holdsValue] using h

theorem forward_after_offset (p q : Binding.Expr (.scalar .natural :: Γ) (.scalar .bool)) (last : ℕ)
    (tail : Binding.Reduction (.lam (.unary Binding.holdsValue q)) (.lam (.scalar (.bool true))))
    (shift : ∀ ξ (ρ : Binding.Env Γ) i, q.eval ξ (ρ.cons (some i)) =
      (Functions.addN.apply (some (last+1)) (some i)).bind fun y => p.eval ξ (ρ.cons (some y)))
    (ξ : Env) (ρ : Binding.Env Γ) (x : ℕ) (hx : last < x) : p.eval ξ (ρ.cons (some x)) = some true := by
  have h := congrFun (Option.some.inj (Binding.Reduction.sound tail ξ ρ)) (x-(last+1))
  change Binding.holdsValue (q.eval ξ (ρ.cons (some (x-(last+1))))) = some true at h
  simpa [shift, Functions.addN, Function2.apply, Nat.add_sub_of_le (Nat.succ_le_of_lt hx), Binding.holdsValue] using h

/-- A failure at the proposed cut and a proof of success strictly above it
suffice. The guard may fail or be missing at any number of smaller inputs. -/
theorem reduce_forward_last_failure {b : Binding.Ty}
    (src : Binding.Expr (.arrow (.scalar .natural) (.distribution b) :: Γ) (.arrow (.scalar .natural) (.distribution b)))
    (p : Binding.Expr (.scalar .natural :: Γ) (.scalar .bool)) (left : Bool) (last : ℕ)
    (blocked : Binding.Reduction (.unary Binding.holdsValue (.app (.lam p) (.scalar (.nat last)))) (.scalar (.bool false)))
    (after : ∀ ξ (ρ : Binding.Env Γ) x, last < x → p.eval ξ (ρ.cons (some x)) = some true)
    (source : ∀ ξ (ρ : Binding.Env Γ) k, src.eval ξ (ρ.cons (some k)) = some (fun x =>
      (Binding.guardValue (p.eval ξ (ρ.cons (some x))) (shiftInput left 1 x)).bind k)) :
    Binding.Reduction (.unary (a := .arrow (.arrow (.scalar .natural) (.distribution b)) (.arrow (.scalar .natural) (.distribution b)))
      (b := .arrow (.scalar .natural) (.distribution b)) functionValue (.lam src))
      (.lam (.binary Binding.guardValue (aboveCounter last) (.constant (a := .distribution b) zeroValue))) := by
  apply reduceFunction src _ functionValue (fun _ _ x => if last < x then zeroValue else none)
  · intro ξ ρ
    let pred := fun x : ℕ => p.eval ξ (ρ.cons (some x))
    have bad : pred last ≠ some true := by
      have h := Binding.Reduction.sound blocked ξ ρ
      change Binding.holdsValue (pred last) = some false at h
      intro good
      rw [good] at h
      contradiction
    apply functionValue_forward_last_failure (fun x => pred x = some true) last bad (after ξ ρ) _ (source ξ ρ)
    intro x
    have advance := shiftInput_add left 1 x
    change Binding.guardValue (pred x) (shiftInput left 1 x) = _
    rw [advance]
    by_cases h : pred x = some true <;> simp [Binding.guardValue, h]
  · intro ξ ρ x
    change Binding.guardValue ((aboveCounter last).eval ξ (ρ.cons (some x))) zeroValue = _
    rw [aboveCounter_eval]
    by_cases h : last < x <;> simp [Binding.guardValue, h]

def ShiftIndex (a : Option ℕ) (stride : ℕ) (index : ℕ → Option ℕ) : Prop :=
  ∀ i, index i = a.map (fun v => v+i*stride)

theorem ShiftIndex.add_mul (a : Option ℕ) (k : ℕ) : ShiftIndex a k (fun i =>
    Functions.addN.apply a (Functions.mulN.apply (some i) (some k))) := by
  intro i; cases a <;> simp [Functions.addN, Functions.mulN, Function2.apply]

theorem ShiftIndex.add (a : Option ℕ) : ShiftIndex a 1 (fun i => Functions.addN.apply a (some i)) := by
  intro i; cases a <;> simp [Functions.addN, Function2.apply]

theorem ShiftIndex.mul (k : ℕ) : ShiftIndex (some 0) k (fun i => Functions.mulN.apply (some i) (some k)) := by
  intro i; simp [Functions.mulN, Function2.apply]

theorem ShiftIndex.self : ShiftIndex (some 0) 1 some := by intro i; simp

def shiftObservation (o : Option (D ℕ) → Option ℝ) (weighted : Bool) (p r : Option ℝ) (index : ℕ → Option ℕ) (i : ℕ) :=
  Value.mul (if weighted then Value.mul p (Functions.powRN.apply r (some i)) else Functions.powRN.apply r (some i))
    (o (diracValue (index i)))

private theorem iterate_shift (k n a : ℕ) : (fun i => i+k)^[n] a = a+n*k := by
  induction n with
  | zero => simp
  | succ n ih => simp [Function.iterate_succ_apply', ih, Nat.add_mul, Nat.add_assoc]

theorem CountableObservation.nat_shift_real {o : Option (D ℕ) → Option ℝ} (ho : CountableObservation o)
    (weighted left : Bool) (stride : ℕ) (hk : 0 < stride) (w q : ℝ) (hw : 0 ≤ w) (hq : 0 ≤ q)
    {p r : Option ℝ} (hp : p = some w) (hr : r = some q) (a : Option ℕ)
    {index : ℕ → Option ℕ} (hi : ShiftIndex a stride index) {f : D ℕ → Option (D ℕ)} (body : ∀ d, f d = shiftBody weighted left p r a stride d)
    {rows : ℕ → Option ℝ} (row : ∀ i, rows i = shiftObservation o weighted p r index i) :
    o (fixedValue (some f)) = a.bind (fun _ => Summation.value norm (some rows)) := by
  subst p r
  cases a with
  | none =>
    have no : iterateBody f 1 = none := by
      change f .zero = none
      rw [body, shiftBody]
      cases weighted <;> rfl
    rw [fixed_missing no]
    exact ho.finite.missing
  | some a =>
    let b := fun i : ℕ => shiftEmission weighted (some w) (some i)
    let next := fun i : ℕ => i+stride
    let m : Kernel ℕ ℕ := fun i =>
      (fun x => (if weighted then ENNReal.ofReal w else 1) * atom i x, {i})
    have seed (i : ℕ) (_ : i ∈ (Set.univ : Set ℕ)) : ∃ d, b i = some d ∧ Presents d (m i) := by
      cases weighted with
      | false => exact ⟨_, rfl, by simpa [m] using Represents.dirac i, visited_dirac i⟩
      | true => exact ⟨_, rfl, (Represents.dirac i).scale (r := w) hw, by simp [m]⟩
    have kernel (i : ℕ) : shiftKernel left stride i = some (.dirac (next i)) := by
      cases left <;> simp [shiftKernel, shiftInput, next, Functions.addN, Function2.apply, diracValue, Nat.add_comm]
    have move (i : ℕ) (_ : i ∈ (Set.univ : Set ℕ)) :
        bindValue (b i) (some (shiftKernel left stride)) = b (next i) := by
      cases weighted with
      | false => exact kernel i
      | true =>
        change scaleValue (some w) (shiftKernel left stride i) = _
        rw [kernel]; rfl
    have infinite : (⋃ n : ℕ, (m (next^[n] a)).2).Infinite := by
      change (⋃ n : ℕ, {next^[n] a}).Infinite
      rw [Set.iUnion_singleton_eq_range]
      apply Set.infinite_range_of_injective
      intro i j eq
      simpa [next, iterate_shift, Nat.mul_right_cancel_iff hk] using eq
    rw [ho.forward_orbit (Transport.bind (shiftKernel left stride)) b q hq
      next m Set.univ (fun _ _ => Set.mem_univ _) seed move (Set.mem_univ a) infinite body]
    rw [orbitSeries, ho.natSum]
    change Summation.value norm (some _) = Summation.value norm (some rows)
    congr 2
    funext i
    rw [row, reachWeight_const, shiftObservation, hi]
    cases ho.finite with
    | absent absent =>
      rw [absent, absent]
      cases weighted <;> simp [Functions.powRN, Function2.apply, Value.mul]
    | linear linear =>
      have power : Functions.powRN.apply (some q) (some i) = some (q^i) := by
        simp [Functions.powRN, Function2.apply]
      rw [power]
      change _ = Value.mul _ (o (diracValue (some (a+i*stride))))
      cases weighted
      · simp only [b, next, iterate_shift, shiftEmission, Bool.false_eq_true, if_false, linear.scale]
      · simp only [b, next, iterate_shift, shiftEmission, if_true, linear.scale]
        cases o (diracValue (some (a+i*stride))) <;> simp [Value.mul, mul_comm, mul_left_comm, mul_assoc]

theorem CountableObservation.nat_shift {o : Option (D ℕ) → Option ℝ} (ho : CountableObservation o)
    (weighted left : Bool) (stride : ℕ) (hk : 0 < stride) (w q : ℚ) (hw : 0 ≤ w) (hq : 0 ≤ q)
    {p r : Option ℝ} (hp : p = some (w : ℝ)) (hr : r = some (q : ℝ)) (a : Option ℕ)
    {index : ℕ → Option ℕ} (hi : ShiftIndex a stride index) {f : D ℕ → Option (D ℕ)} (body : ∀ d, f d = shiftBody weighted left p r a stride d)
    {rows : ℕ → Option ℝ} (row : ∀ i, rows i = shiftObservation o weighted p r index i) :
    o (fixedValue (some f)) = a.bind (fun _ => Summation.value norm (some rows)) :=
  ho.nat_shift_real weighted left stride hk (w : ℝ) (q : ℝ) (by exact_mod_cast hw) (by exact_mod_cast hq)
    hp hr a hi body row

private theorem shift_first_coefficients (weighted left : Bool) (p r : Option ℝ) (a : Option ℕ) (stride : ℕ)
    {d : D ℕ} {k : Weights ℕ} (eq : shiftBody weighted left p r a stride .zero = some d) (hd : Represents d k) :
    ∃ w q : ℝ, (if weighted then p else some ((1 : ℚ) : ℝ)) = some w ∧ r = some q ∧ 0 ≤ w ∧ 0 ≤ q := by
  cases r with
  | none => cases weighted <;> cases a <;> cases p <;> cases eq
  | some q =>
    cases a with
    | none => cases weighted <;> cases p <;> cases eq
    | some a =>
      cases weighted with
      | false =>
        change some (.add (.dirac a) (.scale q .zero)) = some d at eq
        cases eq
        cases hd with | add _ tail => cases tail with | scale hq _ => exact ⟨_, q, rfl, rfl, by norm_num, hq⟩
      | true =>
        cases p with
        | none => cases eq
        | some w =>
          change some (.add (.scale w (.dirac a)) (.scale q .zero)) = some d at eq
          cases eq
          cases hd with
          | add seed tail =>
            cases seed with
            | scale hw _ => cases tail with | scale hq _ => exact ⟨w, q, rfl, rfl, hw, hq⟩

private theorem shift_coefficients_iff (p r : Option ℝ) :
    Value.and (Value.le (some ((0 : ℚ) : ℝ)) p) (Value.le (some ((0 : ℚ) : ℝ)) r) = some true ↔
    ∃ w q : ℝ, p = some w ∧ r = some q ∧ 0 ≤ w ∧ 0 ≤ q := by
  cases p with
  | none => simp [Value.le, Value.and]
  | some w =>
    by_cases hw : 0 ≤ w <;> cases r <;> simp [hw, Value.le, Value.and]

/-- Guard a symbolic shift series by exactly the coefficient checks required
at its first approximation. The initial point remains strict inside the guard. -/
theorem CountableObservation.nat_shift_parameter {o : Option (D ℕ) → Option ℝ} (ho : CountableObservation o)
    (weighted left : Bool) (stride : ℕ) (hk : 0 < stride) (p r : Option ℝ) (a : Option ℕ)
    {index : ℕ → Option ℕ} (hi : ShiftIndex a stride index) {f : D ℕ → Option (D ℕ)}
    (body : ∀ d, f d = shiftBody weighted left p r a stride d)
    {rows : ℕ → Option ℝ} (row : ∀ i, rows i = shiftObservation o weighted p r index i) :
    o (fixedValue (some f)) = Binding.guardValue
      (Value.and (Value.le (some ((0 : ℚ) : ℝ)) (if weighted then p else some ((1 : ℚ) : ℝ)))
        (Value.le (some ((0 : ℚ) : ℝ)) r)) (a.bind fun _ => Summation.value norm (some rows)) := by
  let weight : Option ℝ := if weighted then p else some ((1 : ℚ) : ℝ)
  let gate := Value.and (Value.le (some ((0 : ℚ) : ℝ)) weight) (Value.le (some ((0 : ℚ) : ℝ)) r)
  change _ = Binding.guardValue gate _
  by_cases accept : gate = some true
  · obtain ⟨w, q, hp, hr, hw, hq⟩ := (shift_coefficients_iff weight r).mp accept
    rw [accept]
    apply ho.nat_shift_real weighted left stride hk w q hw hq hp hr a hi
    · intro d; rw [body]; cases weighted <;> rfl
    · intro i; rw [row]; cases weighted <;> rfl
  · have missing : fixedValue (some f) = none := by
      apply fixed_first_unrepresented
      intro d k eq hd
      exact accept ((shift_coefficients_iff weight r).mpr
        (shift_first_coefficients weighted left p r a stride ((body _).symm.trans eq) hd))
    rw [missing, ho.finite.missing]
    simp [Binding.guardValue, accept]

/-- Extract a nonzero emission weight once, before taking the infinite sum. -/
theorem CountableObservation.nat_shift_factored {o : Option (D ℕ) → Option ℝ} (ho : CountableObservation o)
    (left : Bool) (stride : ℕ) (hk : 0 < stride) (w q : ℚ) (hw : 0 < w) (hq : 0 ≤ q)
    {p r : Option ℝ} (hp : p = some (w : ℝ)) (hr : r = some (q : ℝ)) (a : Option ℕ)
    {index : ℕ → Option ℕ} (hi : ShiftIndex a stride index) {f : D ℕ → Option (D ℕ)}
    (body : ∀ d, f d = shiftBody true left p r a stride d)
    {rows : ℕ → Option ℝ} (row : ∀ i, rows i = shiftObservation o false p r index i) :
    o (fixedValue (some f)) = a.bind (fun _ => Value.mul p (Summation.value norm (some rows))) := by
  have h := ho.nat_shift true left stride hk w q hw.le hq hp hr a hi body
    (rows := fun i => Value.mul p (rows i)) (fun i => by
      change Value.mul p (rows i) = _
      rw [row, shiftObservation, shiftObservation]
      cases p <;> cases Functions.powRN.apply r (some i) <;> cases o (diracValue (index i)) <;>
        simp [Value.mul, mul_assoc])
  subst p
  rwa [SummationLinearity.scale_nonzero _ (by exact_mod_cast hw.ne')] at h

def shiftMassTotal (w q : ℚ) : Option ℚ :=
  if w = 0 then some 0 else if q < 1 then some (w/(1-q)) else none

private theorem shift_geometric_mass (w q : ℚ) (hq : 0 ≤ q) :
    Summation.value norm (some (fun i : ℕ => Value.mul (some (w : ℝ)) (some ((q : ℝ)^i)))) =
      (shiftMassTotal w q).map (fun t => (t : ℝ)) := by
  by_cases zero : w = 0
  · subst w
    simpa [shiftMassTotal, Value.mul] using (Summation.zero (ι := ℕ) norm (norm_zero : ‖(0 : ℝ)‖ = 0))
  · rw [SummationLinearity.scale_nonzero _ (by exact_mod_cast zero), Summation.geometric, Real.norm_eq_abs,
      abs_of_nonneg (by exact_mod_cast hq)]
    by_cases lt : q < 1
    · simp [shiftMassTotal, zero, lt, show (q : ℝ) < 1 by exact_mod_cast lt, Value.mul, div_eq_mul_inv]
    · simp [shiftMassTotal, zero, lt, show ¬ (q : ℝ) < 1 by exact_mod_cast lt, Value.mul]

theorem nat_shift_mass (weighted left : Bool) (stride : ℕ) (hk : 0 < stride) (w q : ℚ) (hw : 0 ≤ w) (hq : 0 ≤ q)
    {p r : Option ℝ} (hp : p = some (w : ℝ)) (hr : r = some (q : ℝ)) (a : Option ℕ)
    {f : D ℕ → Option (D ℕ)} (body : ∀ d, f d = shiftBody weighted left p r a stride d)
    (total : Option ℚ) (check : shiftMassTotal (if weighted then w else 1) q = total)
    {result : Option ℝ} (out : result = total.map (fun t => (t : ℝ))) :
    massValue (fixedValue (some f)) = a.bind (fun _ => result) := by
  subst p r result total
  let index := fun i : ℕ => a.map (fun v => v+i*stride)
  rw [CountableObservation.mass.nat_shift weighted left stride hk w q hw hq rfl rfl a (index := index)
    (fun _ => rfl) body (fun _ => rfl)]
  cases a with
  | none => rfl
  | some a =>
    simp only [Option.bind]
    rw [← shift_geometric_mass _ _ hq]
    congr 2
    funext i
    cases weighted <;> simp [index, shiftObservation, Functions.powRN, Function2.apply,
      mass_dirac, Value.mul]

end QSym.Distribution.Atomic
