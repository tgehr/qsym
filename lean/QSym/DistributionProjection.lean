import QSym.DistributionForwardReturn

/-! Changing the state space of a recursive distribution program. A state relation
preserves completed returns and every zero-initialized kernel approximation. -/
namespace QSym.Recursion

/-- Programs with different state spaces have equal completed returns at related
states if their rows agree whenever the recursive continuations agree there. -/
theorem Program.value_related (p : Program ι β β) (q : Program κ β β) (rel : ι → κ → Prop)
    (rows : ∀ k l, (∀ x y, rel x y → k x = l y) → ∀ x y, rel x y → p.eval k x = q.eval l y)
    {x y} (h : rel x y) : FixedPoint.value p.functional x = FixedPoint.value q.functional y := by
  classical
  have finite (n : ℕ) : ∀ i j, rel i j →
      (FixedPoint.approx p.functional n i).toOption = (FixedPoint.approx q.functional n j).toOption := by
    induction n with
    | zero => exact fun _ _ _ => rfl
    | succ n ih =>
      intro i j hij
      simp only [FixedPoint.approx, Function.iterate_succ_apply']
      exact (p.toOption_continuous i _).trans ((rows _ _ ih i j hij).trans (q.toOption_continuous j _).symm)
  apply Option.ext
  intro a
  change FixedPoint.value p.functional x = some a ↔ FixedPoint.value q.functional y = some a
  rw [FixedPoint.value_eq_some_iff, FixedPoint.value_eq_some_iff]
  apply exists_congr
  intro n
  simpa only [Part.toOption_eq_some_iff] using
    (show (FixedPoint.approx p.functional n x).toOption = some a ↔
      (FixedPoint.approx q.functional n y).toOption = some a from (finite n x y h) ▸ Iff.rfl)

end QSym.Recursion

noncomputable section
namespace QSym.Distribution.Atomic
variable {ι κ α : Type}

/-- Relating program rows preserves the entire zero-initialized kernel value,
including all pointwise and signed observations of an infinite run. -/
theorem kernelValueAt_related (left : (ι → Option (D α)) → ι → Option (D α))
    (right : (κ → Option (D α)) → κ → Option (D α)) (rel : ι → κ → Prop)
    (rows : ∀ k l, (∀ x y, rel x y → k x = l y) → ∀ x y, rel x y → left k x = right l y)
    {x y} (h : rel x y) : kernelValueAt left x = kernelValueAt right y := by
  have stages (n : ℕ) : ∀ i j, rel i j → iterateKernel left n i = iterateKernel right n j := by
    induction n with
    | zero => exact fun _ _ _ => rfl
    | succ n ih => exact rows _ _ ih
  exact congrArg limitValue (funext (fun n => stages n x y h))

theorem programValueAt_related (p : Recursion.Program ι (D α) (D α)) (q : Recursion.Program κ (D α) (D α))
    (rel : ι → κ → Prop) (rows : ∀ k l, (∀ x y, rel x y → k x = l y) → ∀ x y, rel x y → p.eval k x = q.eval l y)
    {x y} (h : rel x y) : programValueAt p x = programValueAt q y := by
  unfold programValueAt
  rw [p.value_related q rel rows h, kernelValueAt_related _ _ rel rows h]

/-- A partial state projection can take several strict steps to fail. A finite
failure depth may depend on the input. -/
theorem functionValue_eventual_projection (project : ι → Option κ) (p : Recursion.Program ι (D α) (D α))
    (q : Recursion.Program κ (D α) (D α))
    (f : (ι → Option (D α)) → Option (ι → Option (D α))) (g : (κ → Option (D α)) → Option (κ → Option (D α)))
    (source : ∀ k, f k = some (fun x => p.eval k x)) (target : ∀ l, g l = some (fun y => q.eval l y))
    (rows : ∀ k l, (∀ x y, project x = some y → k x = l y) →
      ∀ x y, project x = some y → p.eval k x = q.eval l y)
    (missing : ∀ x, project x = none → ∃ n, ∀ k, (fun g i => p.eval g i)^[n] k x = none) :
    functionValue (some f) = (functionValue (some g)).map (fun small x => (project x).bind small) := by
  rw [functionValue_program p f source,functionValue_program q g target]
  apply congrArg some
  funext x
  change programValueAt p x = (project x).bind (programValueAt q)
  cases e : project x with
  | none =>
    obtain ⟨n,hn⟩ := missing x e
    exact programValueAt_stable p x none n hn
  | some y => exact programValueAt_related p q (fun i j => project i = some j) rows e

/-- Project a large state space onto a smaller one. A failed projection is
an immediate missing return. The recursive calls in defined classes need
only stay related. -/
theorem functionValue_partial_projection (project : ι → Option κ) (p : Recursion.Program ι (D α) (D α))
    (q : Recursion.Program κ (D α) (D α))
    (f : (ι → Option (D α)) → Option (ι → Option (D α))) (g : (κ → Option (D α)) → Option (κ → Option (D α)))
    (source : ∀ k, f k = some (fun x => p.eval k x)) (target : ∀ l, g l = some (fun y => q.eval l y))
    (rows : ∀ k l, (∀ x y, project x = some y → k x = l y) →
      ∀ x y, project x = some y → p.eval k x = q.eval l y)
    (missing : ∀ k x, project x = none → p.eval k x = none) :
    functionValue (some f) = (functionValue (some g)).map (fun small x => (project x).bind small) :=
  functionValue_eventual_projection project p q f g source target rows
    (fun x hx => ⟨1,fun k => missing k x hx⟩)

end QSym.Distribution.Atomic
