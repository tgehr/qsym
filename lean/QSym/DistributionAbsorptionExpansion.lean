import QSym.DistributionAbsorptionProbe

/-! A single call of a recursive kernel can choose among many outcomes,
some of which return immediately. Factor its decision tree into binary
absorption rows. Only active rows are recursive entry points. The others
are local subexpressions evaluated before the next call.

A source step must be independent of every auxiliary value left at the
expansion boundary. Thus sharing local subexpressions needs neither a
trusted acyclicity check nor an assumption that partial probes are total. -/
noncomputable section
namespace QSym.Distribution.Atomic

namespace Expansion

variable {n : ℕ} {α β γ : Type}

def sweep (active : Fin n → Bool) (step : Fin n → (Fin n → β) → β)
    (seed : Fin n → β) : ℕ → Fin n → β
  | 0 => seed
  | d+1 => fun i => if active i then seed i else step i (sweep active step seed d)

def advance (active : Fin n → Bool) (step : Fin n → (Fin n → β) → β)
    (seed : Fin n → β) (i : Fin n) : β :=
  step i (sweep active step seed n)

private theorem advance_rel (active : Fin n → Bool)
    (r : β → γ → Prop) (s : Fin n → (Fin n → β) → β) (t : Fin n → (Fin n → γ) → γ)
    (pres : ∀ x y, (∀ j, r (x j) (y j)) → ∀ i, r (s i x) (t i y))
    {v : Fin n → β} {w : Fin n → γ} (h : ∀ j, r (v j) (w j)) :
    ∀ i, r (advance active s v i) (advance active t w i) := by
  have aux d : ∀ i, r (sweep active s v d i) (sweep active t w d i) := by
    induction d with
    | zero => exact h
    | succ d ih =>
      intro i
      simp only [sweep]
      split
      · exact h i
      · exact pres _ _ ih i
  exact pres _ _ (aux n)

variable (rows : Fin n → AbsorptionRow n α) (active : Fin n → Bool)

private def models : ℕ → Fin n → Model α
  | 0 => ⊥
  | d+1 => advance active (fun i => (rows i).model) (models d)

private def values : ℕ → Fin n → Option (D α)
  | 0 => fun _ => some .zero
  | d+1 => advance active (fun i => (rows i).run) (values d)

private theorem advance_mono :
    Monotone (advance active (fun i => (rows i).model)) := by
  intro x y h
  exact advance_rel active (· ≤ ·) _ _ (fun _ _ h i => (rows i).model_mono h) h

private theorem models_mono : Monotone (models rows active) := by
  apply monotone_nat_of_le_succ
  intro d
  induction d with
  | zero => exact bot_le
  | succ d ih => exact advance_mono rows active ih

-- Each expanded step makes at least one and at most n+1 steps of the
-- original row iteration. Compare both mass and visits in the same order.
private theorem cofinal (i : Fin n) :
    (⨆ d, models rows active d i) = ⨆ d, rowModel rows d i := by
  let step := fun i => (rows i).model
  have bound (a d : ℕ) :
      rowModel rows a ≤ sweep active step (rowModel rows a) d ∧
      sweep active step (rowModel rows a) d ≤ rowModel rows (a+d) := by
    induction d with
    | zero => exact ⟨le_rfl,le_rfl⟩
    | succ d ih =>
      constructor
      · intro j
        simp only [sweep]
        split
        · exact le_rfl
        · exact (rowModel_mono rows j (Nat.le_succ a)).trans ((rows j).model_mono ih.1)
      · intro j
        simp only [sweep]
        split
        · exact rowModel_mono rows j (Nat.le_add_right _ _)
        · exact (rows j).model_mono ih.2
  apply le_antisymm
  · apply iSup_le
    intro d
    have upper : ∃ a, models rows active d ≤ rowModel rows a := by
      induction d with
      | zero => exact ⟨0,le_rfl⟩
      | succ d ih =>
        obtain ⟨a,h⟩ := ih
        exact ⟨a+n+1, (advance_mono rows active h).trans
          (fun j => (rows j).model_mono (bound a n).2)⟩
    obtain ⟨a,h⟩ := upper
    exact le_iSup_of_le a (h i)
  · apply iSup_le
    intro d
    have lower : rowModel rows d ≤ models rows active d := by
      induction d with
      | zero => exact le_rfl
      | succ d ih =>
        exact le_trans (fun j => (rows j).model_mono (bound d n).1)
          (advance_mono rows active ih)
    exact le_iSup_of_le d (lower i)

private theorem represented (pos : ∀ i, (rows i).positive) (d : ℕ) :
    ∀ i, ∃ v, values rows active d i = some v ∧ Presents v (models rows active d i) := by
  induction d with
  | zero => exact fun _ => ⟨_, rfl, Represents.zero, visited_zero⟩
  | succ d ih =>
    exact advance_rel active (fun x m => ∃ v, x = some v ∧ Presents v m) _ _
      (fun _ _ h => absorption_row_model (rows := rows) pos h) ih

variable {ι : Type} (f : (ι → Option (D α)) → Option (ι → Option (D α))) (states : Fin n → ι)

def sourceStep (k : ι → Option (D α)) (j : Fin n) : Prop :=
  if active j then ∀ aux : Fin n → Option (D α),
    (f k).bind (· (states j)) = advance active (fun i => (rows i).run)
      (fun i => if active i then k (states i) else aux i) j
  else True

variable (source : ∀ k j, sourceStep rows active f states k j)
include source

private theorem onActive (k : ι → Option (D α)) (j : Fin n) (hj : active j = true)
    (aux : Fin n → Option (D α)) :
    (f k).bind (· (states j)) = advance active (fun i => (rows i).run)
      (fun i => if active i then k (states i) else aux i) j := by
  have h := source k j
  simp only [sourceStep, hj, if_true] at h
  exact h aux

private theorem matches_kernel (d : ℕ) (j : Fin n) (hj : active j = true) :
    iterateKernel (fun k x => (f k).bind (· x)) d (states j) = values rows active d j := by
  induction d generalizing j with
  | zero => rfl
  | succ d ih =>
    rw [iterateKernel, onActive rows active f states source _ j hj (values rows active d), values]
    congr 2
    funext i
    split
    · exact ih i ‹_›
    · rfl

private theorem matches_flat (d : ℕ) (j : Fin n) (hj : active j = true)
    (a : D α) (ha : Recursion.iterate f d (states j) = some a) :
    values rows active d j = some a := by
  induction d generalizing j a with
  | zero => contradiction
  | succ d ih =>
    simp only [Recursion.iterate] at ha
    rw [onActive rows active f states source _ j hj (values rows active d)] at ha
    refine advance_rel active (fun x y => ∀ z, x = some z → y = some z)
      (fun i => (rows i).run) (fun i => (rows i).run)
      (fun _ _ h i => absorption_row_refines _ h)
      (v := fun i => if active i then Recursion.iterate f d (states i) else values rows active d i)
      (w := values rows active d) ?_ j a ha
    intro i
    dsimp only
    split
    · exact ih i ‹_›
    · exact fun _ h => h

theorem absorption_atoms (start : Fin n) (columns : Fin n → Fin n → ℚ) (w : Fin n → ℚ) (c : ℚ)
    (valid : absorptionColumnsCheck rows start columns w c = true) (root : active start = true) :
    Admissible ((functionValue (some f)).bind (· (states start))) ∧
    ∀ t, probe ((functionValue (some f)).bind (· (states start))) t =
      terminalProbe rows (fun j => columns j start) t := by
  refine functionValue_absorption_atoms_of_track f (states start) rows start columns w c valid
    (fun d => models rows active d start) ?_ ?_ (cofinal rows active start)
  · simp only [absorptionColumnsCheck, Bool.and_eq_true, decide_eq_true_eq] at valid
    have pos := (absorption_stages rows _ (columns start) w c (valid.2 start) start).1
    refine ⟨fun _ _ h => models_mono rows active h start, ?_⟩
    intro d
    simp only [matches_kernel rows active f states source d start root]
    exact represented rows active pos d start
  · intro d a ha
    simp only [matches_kernel rows active f states source d start root]
    exact matches_flat rows active f states source d start root a ha

end Expansion

theorem reduce_absorption_expanded_probe {i o : Binding.Ty}
    (src : Binding.Expr (.arrow i (.distribution o) :: Γ) (.arrow i (.distribution o)))
    (test : Binding.Expr (o :: Γ) (.scalar .real))
    (arg : Binding.Expr Γ i) (ans : Binding.Expr Γ (.scalar .real))
    (states : Fin n → i.denote) (rows : Fin n → AbsorptionRow n o.denote) (start : Fin n)
    (active : Fin n → Bool)
    (columns : Fin n → Fin n → ℚ) (w : Fin n → ℚ) (c : ℚ)
    (valid : absorptionColumnsCheck rows start columns w c = true)
    (root : active start = true)
    (atArg : ∀ ξ (ρ : Binding.Env Γ), arg.eval ξ ρ = some (states start))
    (source : ∀ ξ (ρ : Binding.Env Γ) k j, Expansion.sourceStep rows active
      (fun k => src.eval ξ (ρ.cons (some k))) states k j)
    (atAns : ∀ ξ (ρ : Binding.Env Γ), ans.eval ξ ρ = terminalProbe rows
      (fun j => columns j start) (fun a => test.eval ξ (ρ.cons (some a)))) :
    Binding.Reduction (.unary (a := .distribution o) massValue
      (.binary (a := .arrow o (.scalar .real)) (b := .distribution o) weightValue (.lam test)
        (.app (.unary (a := .arrow (.arrow i (.distribution o)) (.arrow i (.distribution o)))
          (b := .arrow i (.distribution o)) functionValue (.lam src)) arg))) ans :=
  .ofEq (fun ξ ρ => by
    simp only [Binding.Expr.eval, atArg, Option.some_bind, atAns, mass_weight_test]
    exact (Expansion.absorption_atoms rows active (fun k => src.eval ξ (ρ.cons (some k))) states
      (source ξ ρ) start columns w c valid root).2 _)

theorem reduce_absorption_expanded_mass {i o : Binding.Ty}
    (src : Binding.Expr (.arrow i (.distribution o) :: Γ) (.arrow i (.distribution o)))
    (arg : Binding.Expr Γ i) (ans : Binding.Expr Γ (.scalar .real))
    (states : Fin n → i.denote) (rows : Fin n → AbsorptionRow n o.denote) (start : Fin n)
    (active : Fin n → Bool)
    (columns : Fin n → Fin n → ℚ) (w : Fin n → ℚ) (c : ℚ)
    (valid : absorptionColumnsCheck rows start columns w c = true)
    (root : active start = true)
    (atArg : ∀ ξ (ρ : Binding.Env Γ), arg.eval ξ ρ = some (states start))
    (source : ∀ ξ (ρ : Binding.Env Γ) k j, Expansion.sourceStep rows active
      (fun k => src.eval ξ (ρ.cons (some k))) states k j)
    (atAns : ∀ ξ (ρ : Binding.Env Γ), ans.eval ξ ρ = terminalProbe rows
      (fun j => columns j start) (fun _ => some 1)) :
    Binding.Reduction (.unary (a := .distribution o) massValue
      (.app (.unary (a := .arrow (.arrow i (.distribution o)) (.arrow i (.distribution o)))
          (b := .arrow i (.distribution o)) functionValue (.lam src)) arg)) ans :=
  .ofEq (fun ξ ρ => by
    simp only [Binding.Expr.eval, atArg, Option.some_bind, atAns]
    exact (Expansion.absorption_atoms rows active (fun k => src.eval ξ (ρ.cons (some k))) states
      (source ξ ρ) start columns w c valid root).2 (fun _ => some 1))

end QSym.Distribution.Atomic
