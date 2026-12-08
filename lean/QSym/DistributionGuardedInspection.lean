import QSym.DistributionInspectionWorlds

/-! A guarded interpretation for recursive inspection at finite depths.
A body may inspect earlier observations discontinuously or keep a shared
history. Every causal body has a unique stream of exact answers. -/
namespace QSym.Distribution.RecursiveInspection.Guarded

abbrev Trace (α : Type) := ℕ → α

def Causal (f : Trace α → Trace β) : Prop :=
  ∀ n x y, (∀ i, i ≤ n → x i = y i) → f x n = f y n

def delay (seed : α) (u : Trace α) : Trace α
  | 0 => seed
  | n+1 => u n

private def finitePrefix (seed : α) (body : Trace α → Trace α) : ℕ → Trace α
  | 0 => fun _ => seed
  | n+1 => fun i => if i = n+1 then body (finitePrefix seed body n) n else finitePrefix seed body n i

def fixed (seed : α) (body : Trace α → Trace α) : Trace α :=
  fun n => finitePrefix seed body n n

private theorem retains (seed : α) (body : Trace α → Trace α) (n : ℕ) :
    ∀ i ≤ n, finitePrefix seed body n i = fixed seed body i := by
  induction n with
  | zero =>
    intro i hi
    have e : i = 0 := Nat.eq_zero_of_le_zero hi
    subst i
    rfl
  | succ n ih =>
    intro i hi
    by_cases e : i = n+1
    · subst i; rfl
    · simpa [finitePrefix,e] using ih i (by omega)

theorem unfold (seed : α) {body : Trace α → Trace α} (h : Causal body) :
    fixed seed body = delay seed (body (fixed seed body)) := by
  funext n
  cases n with
  | zero => rfl
  | succ n =>
    change (if n+1 = n+1 then _ else _) = _
    rw [if_pos rfl]
    exact h n _ _ (retains seed body n)

theorem unique (seed : α) {body : Trace α → Trace α} (h : Causal body)
    {u : Trace α} (hu : u = delay seed (body u)) : u = fixed seed body := by
  funext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => exact congrFun hu 0
    | succ n =>
      calc u (n+1) = body u n := congrFun hu _
           _ = body (fixed seed body) n := h n _ _ fun i hi => ih i (Nat.lt_succ_of_le hi)
           _ = fixed seed body (n+1) := (congrFun (unfold seed h) (n+1)).symm

theorem pointwise (f : α → β) : Causal (fun u n => f (u n)) :=
  fun n _ _ agree => congrArg f (agree n le_rfl)

theorem combine {a : Trace α → Trace β} {b : Trace α → Trace γ}
    (ha : Causal a) (hb : Causal b) (f : β → γ → δ) :
    Causal (fun w n => f (a w n) (b w n)) :=
  fun n x y agree => congrArg₂ f (ha n x y agree) (hb n x y agree)

theorem finite_unfoldings (seed : α) (f : α → α) :
    stages f seed = fixed seed (fun u n => f (u n)) := by
  apply unique seed (pointwise f)
  funext n
  cases n <;> rfl

/-- Common eventual value of the entire recursion gives an ordinary solution.
Agreement of a projection alone need not produce such a value. -/
theorem settled_fixed {seed a : α} {f : α → α}
    (h : Settles id (stages f seed) a) : f a = a := by
  obtain ⟨n,hn⟩ := h
  have prev : stages f seed n = a := hn n le_rfl
  have next : f (stages f seed n) = a := hn (n+1) (Nat.le_succ _)
  exact prev ▸ next

noncomputable section
open QSym.Binding

/-- Sampling and its continuation use the same depth, including when the
continuation captures the recursive approximation. -/
theorem sample {d : Trace σ → Trace (Option (D α))}
    {k : Trace σ → Trace (Option (α → Option (D β)))} (hd : Causal d) (hk : Causal k) :
    Causal (fun w n => bindValue (d w n) (k w n)) := combine hd hk bindValue

theorem apply {f : Trace σ → Trace (Option (α → Option β))}
    {x : Trace σ → Trace (Option α)} (hf : Causal f) (hx : Causal x) :
    Causal (fun w n => (f w n).bind fun g => (x w n).bind g) :=
  combine hf hx (fun fn arg => fn.bind fun g => arg.bind g)

end
end QSym.Distribution.RecursiveInspection.Guarded
