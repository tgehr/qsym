import QSym.DistributionAtomicKernel

/-! Source-checkable bounds and progress for pure distribution forwarding. -/
noncomputable section
namespace QSym.Distribution.Atomic

/-- In each environment, the natural counter states at which a guard succeeds
have an upper bound. The bound may depend on captured partial values. -/
def ForwardBound (p : Binding.Expr (.scalar .natural :: Γ) (.scalar .bool)) : Prop :=
  ∀ ξ (ρ : Binding.Env Γ), ∃ m : ℕ, ∀ x : ℕ, p.eval ξ (ρ.cons (some x)) = some true → x ≤ m

namespace ForwardBound

abbrev Counter (Γ : List Binding.Ty) := Binding.Expr (.scalar .natural :: Γ) (.scalar .natural)
abbrev Pred (Γ : List Binding.Ty) := Binding.Expr (.scalar .natural :: Γ) (.scalar .bool)

theorem empty : ForwardBound (.scalar (.bool false) : Pred Γ) :=
  fun _ _ => ⟨0, fun _ h => nomatch h⟩

theorem missing : ForwardBound (.constant none : Pred Γ) :=
  fun _ _ => ⟨0, fun _ h => nomatch h⟩

theorem compare (rhs : Counter Γ) (strict : Bool)
    (same : ∀ ξ (ρ : Binding.Env Γ) (x : ℕ), rhs.eval ξ (ρ.cons (some x)) = rhs.eval ξ (ρ.cons (some (0 : ℕ)))) :
    ForwardBound (.binary (if strict then Functions.ltN.apply else Functions.leN.apply) (.var .here) rhs) := by
  intro ξ ρ
  refine ⟨(rhs.eval ξ (ρ.cons (some (0 : ℕ)))).getD 0, ?_⟩
  intro x h
  change (if strict then Functions.ltN.apply else Functions.leN.apply) (some x) (rhs.eval ξ (ρ.cons (some x))) = some true at h
  rw [same] at h
  cases v : rhs.eval ξ (ρ.cons (some (0 : ℕ))) with
  | none => cases strict <;> simp [v, Functions.ltN, Functions.leN, Function2.apply] at h
  | some m =>
    change x ≤ m
    cases strict with
    | false => simpa [v, Functions.leN, Function2.apply] using h
    | true => exact Nat.le_of_lt (by simpa [v, Functions.ltN, Function2.apply] using h)

private theorem and_live {a b : Option Bool} (h : Value.and a b = some true) : a = some true ∧ b = some true := by
  cases a with
  | none => contradiction
  | some a => cases a <;> simp_all [Value.and]

theorem andLeft {p : Pred Γ} (q : Pred Γ) (hp : ForwardBound p) : ForwardBound (.binary Value.and p q) := by
  intro ξ ρ
  obtain ⟨m, live⟩ := hp ξ ρ
  exact ⟨m, fun x h => live x (and_live h).1⟩

theorem andRight (p : Pred Γ) {q : Pred Γ} (hq : ForwardBound q) : ForwardBound (.binary Value.and p q) := by
  intro ξ ρ
  obtain ⟨m, live⟩ := hq ξ ρ
  exact ⟨m, fun x h => live x (and_live h).2⟩

private theorem union {p q t : Pred Γ} (hp : ForwardBound p) (hq : ForwardBound q)
    (live : ∀ ξ (ρ : Binding.Env Γ) (x : ℕ), t.eval ξ (ρ.cons (some x)) = some true →
      p.eval ξ (ρ.cons (some x)) = some true ∨ q.eval ξ (ρ.cons (some x)) = some true) : ForwardBound t := by
  intro ξ ρ
  obtain ⟨a, ha⟩ := hp ξ ρ
  obtain ⟨b, hb⟩ := hq ξ ρ
  exact ⟨max a b, fun x h => (live ξ ρ x h).elim
    (fun yes => (ha x yes).trans (le_max_left _ _)) (fun yes => (hb x yes).trans (le_max_right _ _))⟩

theorem or {p q : Pred Γ} (hp : ForwardBound p) (hq : ForwardBound q) : ForwardBound (.binary Value.or p q) := by
  apply union hp hq
  intro ξ ρ x h
  change Value.or _ _ = some true at h
  cases v : p.eval ξ (ρ.cons (some x)) with
  | none => simp [v, Value.or] at h
  | some a => cases a <;> simp_all [Value.or]

theorem conditional (test : Pred Γ) {p q : Pred Γ} (hp : ForwardBound p) (hq : ForwardBound q) :
    ForwardBound (.conditional test p q) := by
  apply union hp hq
  intro ξ ρ x h
  change Binding.conditionalValue _ _ _ = some true at h
  cases v : test.eval ξ (ρ.cons (some x)) with
  | none => simp [v, Binding.conditionalValue] at h
  | some a => cases a <;> simp_all [Binding.conditionalValue]

theorem conditionalTest {test q : Pred Γ} (p : Pred Γ) (ht : ForwardBound test) (hq : ForwardBound q) :
    ForwardBound (.conditional test p q) := by
  apply union ht hq
  intro ξ ρ x h
  change Binding.conditionalValue _ _ _ = some true at h
  cases v : test.eval ξ (ρ.cons (some x)) with
  | none => simp [v, Binding.conditionalValue] at h
  | some a => cases a <;> simp_all [Binding.conditionalValue]

end ForwardBound

/-- The next counter may be missing. Every successful update must advance. -/
def ForwardProgress (step : ForwardBound.Counter Γ) : Prop :=
  ∀ ξ (ρ : Binding.Env Γ) (x y : ℕ), step.eval ξ (ρ.cons (some x)) = some y → x < y

theorem ForwardProgress.stride (left : Bool) (k : ℕ) (pos : 0 < k) :
    ForwardProgress (if left then .binary Functions.addN.apply (.scalar (.nat k)) (.var .here)
      else .binary Functions.addN.apply (.var .here) (.scalar (.nat k)) : ForwardBound.Counter Γ) := by
  intro ξ ρ x y h
  cases left <;> simp [Binding.Expr.eval, Binding.Env.cons, Expr.eval, Functions.addN, Function2.apply] at h <;> omega

theorem reduce_forward_bounded {b : Binding.Ty}
    (src : Binding.Expr (.arrow (.scalar .natural) (.distribution b) :: Γ) (.arrow (.scalar .natural) (.distribution b)))
    (p : ForwardBound.Pred Γ) (step : ForwardBound.Counter Γ) (bound : ForwardBound p) (advance : ForwardProgress step)
    (source : ∀ ξ (ρ : Binding.Env Γ) k, src.eval ξ (ρ.cons (some k)) = some (fun x =>
      (Binding.guardValue (p.eval ξ (ρ.cons (some x))) (step.eval ξ (ρ.cons (some x)))).bind k)) :
    Binding.Reduction (.unary (a := .arrow (.arrow (.scalar .natural) (.distribution b)) (.arrow (.scalar .natural) (.distribution b)))
      (b := .arrow (.scalar .natural) (.distribution b)) functionValue (.lam src))
      (.lam (.constant (a := .distribution b) none)) := by
  apply reduceFunction src _ functionValue (fun _ _ _ => none) _ (fun _ _ _ => rfl)
  intro ξ ρ
  obtain ⟨m, bounded⟩ := bound ξ ρ
  apply functionValue_forward_bounded _ id m _ (source ξ ρ)
  intro x y h
  by_cases yes : p.eval ξ (ρ.cons (some x)) = some true
  · exact ⟨advance ξ ρ x y (by simpa [Binding.guardValue, yes] using h), bounded x yes⟩
  · simp [Binding.guardValue, yes] at h

end QSym.Distribution.Atomic
