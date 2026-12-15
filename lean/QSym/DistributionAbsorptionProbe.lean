import QSym.DistributionAbsorptionVisits
import QSym.DistributionAbsorptionAtoms

/-! Integrate an arbitrary signed, partial, or parameter-dependent test over
a finite absorbing kernel. The right-hand side visits every reachable terminal
atom even when the corresponding absorption probability is zero. -/
noncomputable section
namespace QSym.Distribution.Atomic
open scoped ENNReal

private def columnStages (rows : Fin n → AbsorptionRow n α) (j : Fin n) :=
  Absorption.approx (fun i => (rows i).coefficient)
    (fun i => ((rows i).immediate (if i=j then 1 else 0) : ℝ))

private theorem rowWeights (rows : Fin n → AbsorptionRow n α)
    (pos : ∀ i, (rows i).positive) (nn : ∀ j d i, 0 ≤ columnStages rows j d i)
    (d : ℕ) (i : Fin n) (x : α) :
    (rowModel rows d i).1 x = ∑ j, ENNReal.ofReal (columnStages rows j d i) *
      outputAtom (rows j).output x := by
  induction d generalizing i with
  | zero => simp [rowModel, columnStages, Absorption.approx]
  | succ d ih =>
    have step j : columnStages rows j (d+1) i =
        ((rows i).immediate (if i=j then 1 else 0) : ℝ) +
        match rows i with
        | .stop _ | .reject => 0
        | .advance q l => (q.getD 1 : ℚ)*columnStages rows j d l
        | .fork p q l r => (p:ℝ)*columnStages rows j d l + (q:ℝ)*columnStages rows j d r := by
      apply congrArg₂ HAdd.hAdd rfl (AbsorptionRow.rowStep rows i _)
    simp_rw [step]
    cases h : rows i with
    | advance q l =>
      have hq : 0 ≤ q.getD 1 := by simpa [h, AbsorptionRow.positive] using pos i
      have q0 : 0 ≤ (q.getD 1 : ℚ) := hq
      have qr : 0 ≤ ((q.getD 1 : ℚ) : ℝ) := by exact_mod_cast q0
      simp only [rowModel, h, AbsorptionRow.model, AbsorptionRow.immediate, Rat.cast_zero, zero_add]
      simp_rw [ENNReal.ofReal_mul qr, mul_assoc]
      rw [← Finset.mul_sum, ← ih l]
    | reject => simp [rowModel, h, AbsorptionRow.model, AbsorptionRow.immediate]
    | stop a =>
      rw [rowModel, h]
      simp [AbsorptionRow.model, AbsorptionRow.immediate, ite_mul, Finset.sum_ite_eq,
        h, AbsorptionRow.output, outputAtom, apply_ite]
    | fork p q l r =>
      have hpq := pos i
      rw [h] at hpq
      obtain ⟨hp,hq⟩ := hpq
      have p0 : 0 ≤ (p:ℝ) := by exact_mod_cast hp
      have q0 : 0 ≤ (q:ℝ) := by exact_mod_cast hq
      simp only [rowModel, h, AbsorptionRow.model, AbsorptionRow.immediate, Rat.cast_zero, zero_add]
      simp_rw [ENNReal.ofReal_add (mul_nonneg p0 (nn _ _ _)) (mul_nonneg q0 (nn _ _ _)),
        ENNReal.ofReal_mul p0, ENNReal.ofReal_mul q0, add_mul, mul_assoc]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← ih l, ← ih r]

private theorem limitWeights (rows : Fin n → AbsorptionRow n α) (start : Fin n)
    (columns : Fin n → Fin n → ℚ) (w : Fin n → ℚ) (c : ℚ)
    (checks : ∀ j, absorptionCheckFor rows (fun i => if i=j then 1 else 0) (columns j) w c = true)
    (x : α) :
    (⨆ d, rowModel rows d start).1 x =
      ∑ j, ENNReal.ofReal (columns j start : ℝ) * outputAtom (rows j).output x := by
  have cert j := absorption_stages rows _ (columns j) w c (checks j) start
  have mono j i : Monotone (fun d => columnStages rows j d i) := (cert j).2.2.1 i
  have nn j d i : 0 ≤ columnStages rows j d i := (mono j i (Nat.zero_le d) :
    columnStages rows j 0 i ≤ columnStages rows j d i)
  rw [Prod.fst_iSup, iSup_apply]
  simp_rw [rowWeights rows (cert start).1 nn]
  rw [← ENNReal.finsetSum_iSup_of_monotone (fun j d k h => mul_le_mul_right'
    (ENNReal.ofReal_le_ofReal (mono j start h)) (outputAtom (rows j).output x))]
  apply Finset.sum_congr rfl
  intro j _
  rw [← ENNReal.iSup_mul, show (⨆ d, ENNReal.ofReal (columnStages rows j d start)) =
    ENNReal.ofReal (columns j start : ℝ) from (cert j).2.2.2]

private theorem settled_model {v : ℕ → Option (D α)} {s : ℕ → Model α} (track : Approximates v s)
    {a : D α}
    (N : ℕ) (stable : ∀ d ≥ N, v d = some a) : Presents a (⨆ n,s n) := by
  have same (d) (hd : N ≤ d) : Presents a (s d) := by
    obtain ⟨u, eu, hu⟩ := track.2 d
    obtain rfl := Option.some.inj (eu.symm.trans (stable d hd))
    exact hu
  have eq (d) (hd : N ≤ d) : s d = s N :=
    ((same d hd).eq_iff (same N le_rfl)).mpr (fun _ => rfl)
  have lim : (⨆ d,s d) = s N := le_antisymm (iSup_le fun d =>
    (track.1 (le_max_left d N)).trans_eq (eq _ (le_max_right d N))) (le_iSup s N)
  exact lim.symm ▸ same N le_rfl

private theorem actual_witness {ι α : Type}
    (f : (ι → Option (D α)) → Option (ι → Option (D α)))
    (x : ι) (s : ℕ → Model α)
    (track : Approximates (fun d => iterateKernel (fun k y => (f k).bind (· y)) d x) s)
    (agree : ∀ d a, Recursion.iterate f d x = some a →
      iterateKernel (fun k y => (f k).bind (· y)) d x = some a)
    (answer : D α) (witness : Presents answer (⨆ d, s d)) :
    ∃ a, (functionValue (some f)).bind (· x) = some a ∧ Presents a (⨆ d, s d) := by
  let body := fun k y => (f k).bind (· y)
  let flat := fun d => Recursion.iterate f d x
  change ∃ a, ((Recursion.settle flat).orElse fun _ => kernelValueAt body x) = some a ∧ _
  by_cases completed : ∃ a, ∃ N, ∀ d ≥ N, flat d = some a
  · obtain ⟨a,N,final⟩ := completed
    rw [Recursion.settle_eq_some N final]
    exact ⟨a, rfl, settled_model track N (fun d h => agree d a (final d h))⟩
  · rw [Recursion.settle_eq_none completed]
    change ∃ a, limitValue (fun d => iterateKernel body d x) = some a ∧ _
    obtain ⟨z,ez,hz⟩ := realize_presents witness
    rw [limitValue_eq track, realizeChain_of_some ez]
    exact ⟨z,rfl,hz⟩

def absorptionColumnsCheck (rows : Fin n → AbsorptionRow n α) (start : Fin n)
    (columns : Fin n → Fin n → ℚ) (w : Fin n → ℚ) (c : ℚ) : Bool :=
  absorptionCovers rows start && decide (∀ j,
    absorptionCheckFor rows (fun i => if i=j then 1 else 0) (columns j) w c = true)

/-- Only returning rows have an immediate reward. The remaining columns all
have the same zero check. A parent witness also avoids a quadratic search
through the graph for the incoming edges. -/
theorem absorptionTerminalColumns (rows : Fin n → AbsorptionRow n α) (start : Fin n)
    (columns : Fin n → Fin n → ℚ) (w : Fin n → ℚ) (c : ℚ) (parent : Fin n → Fin n)
    (cover : decide (∀ j, j = start ∨ (parent j < j ∧ (rows (parent j)).edge j)) = true)
    (zero : absorptionCheckFor rows (fun _ => 0) (fun _ => 0) w c = true)
    (stops : decide (∀ j, (rows j).output.isSome = true →
      absorptionCheckFor rows (fun i => if i=j then 1 else 0) (columns j) w c = true) = true) :
    absorptionColumnsCheck rows start
      (fun j => if (rows j).output.isSome then columns j else fun _ => 0) w c = true := by
  simp only [absorptionColumnsCheck, absorptionCovers, Bool.and_eq_true,
    decide_eq_true_eq] at cover stops ⊢
  constructor
  · intro j
    rcases cover j with h | ⟨hlt, he⟩
    · exact Or.inl h
    · exact Or.inr ⟨parent j, hlt, he⟩
  intro j
  by_cases hj : (rows j).output.isSome = true
  · rw [if_pos hj]
    exact stops j hj
  rw [if_neg hj]
  simp only [absorptionCheckFor, decide_eq_true_eq] at zero ⊢
  refine ⟨zero.1, zero.2.1, ?_⟩
  intro i
  have reward : (rows i).immediate (if i = j then 1 else 0) = (rows i).immediate 0 := by
    by_cases h : i = j
    · subst i
      cases he : rows j <;> simp [he, AbsorptionRow.output, AbsorptionRow.immediate] at hj ⊢
    · rw [if_neg h]
  rw [reward]
  exact zero.2.2 i

def terminalProbe (rows : Fin n → AbsorptionRow n α) (p : Fin n → ℚ) (t : α → Option ℝ) : Option ℝ :=
  foldProbe (fun j => (rows j).output) p t

theorem functionValue_absorption_atoms_of_track {ι α : Type}
    (f : (ι → Option (D α)) → Option (ι → Option (D α)))
    (x : ι) (rows : Fin n → AbsorptionRow n α) (start : Fin n)
    (columns : Fin n → Fin n → ℚ) (w : Fin n → ℚ) (c : ℚ)
    (valid : absorptionColumnsCheck rows start columns w c = true)
    (s : ℕ → Model α)
    (track : Approximates (fun d => iterateKernel (fun k y => (f k).bind (· y)) d x) s)
    (agree : ∀ d a, Recursion.iterate f d x = some a →
      iterateKernel (fun k y => (f k).bind (· y)) d x = some a)
    (limEq : (⨆ d, s d) = ⨆ d, rowModel rows d start)
    : Admissible ((functionValue (some f)).bind (· x)) ∧ ∀ t, probe ((functionValue (some f)).bind (· x)) t =
      terminalProbe rows (fun j => columns j start) t := by
  simp only [absorptionColumnsCheck, Bool.and_eq_true, decide_eq_true_eq] at valid
  obtain ⟨cover, checked⟩ := valid
  have cert j := absorption_stages rows _ (columns j) w c (checked j) start
  let out := fun j => (rows j).output
  let p := fun j => columns j start
  have pos j : 0 ≤ p j := by exact_mod_cast (cert j).2.1 start
  have witness := foldAtoms_presents out p pos
  have lim : (⨆ d, rowModel rows d start) = ((fun x => ∑ j, ENNReal.ofReal (p j : ℝ) *
    outputAtom (out j) x), {a | ∃ j, out j = some a}) :=
    Prod.ext (funext (limitWeights rows start columns w c checked)) (absorption_visits rows start cover)
  rw [← lim, ← limEq] at witness
  obtain ⟨a,ea,pa⟩ := actual_witness f x s track agree _ witness
  rw [ea]
  refine ⟨fun b h => ?_, fun t => ((pa.eq_iff witness).mp rfl t).trans (probe_foldAtoms out p t)⟩
  obtain rfl := Option.some.inj h
  exact ⟨_, pa⟩

theorem functionValue_absorption_atoms {ι α : Type}
    (f : (ι → Option (D α)) → Option (ι → Option (D α)))
    (states : Fin n → ι) (rows : Fin n → AbsorptionRow n α) (start : Fin n)
    (columns : Fin n → Fin n → ℚ) (w : Fin n → ℚ) (c : ℚ)
    (valid : absorptionColumnsCheck rows start columns w c = true)
    (source : ∀ k i, (f k).bind (· (states i)) = (rows i).run (fun j => k (states j)))
    : Admissible ((functionValue (some f)).bind (· (states start))) ∧ ∀ t, probe ((functionValue (some f)).bind (· (states start))) t =
      terminalProbe rows (fun j => columns j start) t := by
  have cert := valid
  simp only [absorptionColumnsCheck, Bool.and_eq_true, decide_eq_true_eq] at cert
  have pos := (absorption_stages rows _ (columns start) w c (cert.2 start) start).1
  exact functionValue_absorption_atoms_of_track f (states start) rows start columns w c valid _
    (absorption_source_tracks f states rows source pos start)
    (fun d => absorption_flat_agrees f states rows source d start) rfl

theorem functionValue_absorption_probe {ι α : Type}
    (f : (ι → Option (D α)) → Option (ι → Option (D α)))
    (states : Fin n → ι) (rows : Fin n → AbsorptionRow n α) (start : Fin n)
    (columns : Fin n → Fin n → ℚ) (w : Fin n → ℚ) (c : ℚ)
    (valid : absorptionColumnsCheck rows start columns w c = true)
    (source : ∀ k i, (f k).bind (· (states i)) = (rows i).run (fun j => k (states j)))
    (t : α → Option ℝ) :
    probe ((functionValue (some f)).bind (· (states start))) t =
      terminalProbe rows (fun j => columns j start) t :=
  (functionValue_absorption_atoms f states rows start columns w c valid source).2 t

theorem reduce_absorption_probe {i o : Binding.Ty}
    (src : Binding.Expr (.arrow i (.distribution o) :: Γ) (.arrow i (.distribution o)))
    (test : Binding.Expr (o :: Γ) (.scalar .real))
    (arg : Binding.Expr Γ i) (ans : Binding.Expr Γ (.scalar .real))
    (states : Fin n → i.denote) (rows : Fin n → AbsorptionRow n o.denote) (start : Fin n)
    (columns : Fin n → Fin n → ℚ) (w : Fin n → ℚ) (c : ℚ)
    (valid : absorptionColumnsCheck rows start columns w c = true)
    (atArg : ∀ ξ (ρ : Binding.Env Γ), arg.eval ξ ρ = some (states start))
    (source : ∀ ξ (ρ : Binding.Env Γ) k j,
      (src.eval ξ (ρ.cons (some k))).bind (· (states j)) = (rows j).run (fun i => k (states i)))
    (atAns : ∀ ξ (ρ : Binding.Env Γ), ans.eval ξ ρ = terminalProbe rows
      (fun j => columns j start) (fun a => test.eval ξ (ρ.cons (some a)))) :
    Binding.Reduction (.unary (a := .distribution o) massValue
      (.binary (a := .arrow o (.scalar .real)) (b := .distribution o) weightValue (.lam test)
        (.app (.unary (a := .arrow (.arrow i (.distribution o)) (.arrow i (.distribution o)))
          (b := .arrow i (.distribution o)) functionValue (.lam src)) arg))) ans :=
  .ofEq (fun ξ ρ => by
    simp only [Binding.Expr.eval, atArg, Option.some_bind, atAns, mass_weight_test]
    exact functionValue_absorption_probe (fun k => src.eval ξ (ρ.cons (some k))) states rows start
      columns w c valid (source ξ ρ) _)
/-- A missing callback makes weighting undefined even when the distribution
has no visits. Sequencing it before eta expansion preserves that strictness. -/
theorem reduce_mass_weight_eta {o : Binding.Ty}
    (t : Binding.Expr Γ (.arrow o (.scalar .real))) (d : Binding.Expr Γ (.distribution o)) :
    Binding.Reduction (.unary (a := .distribution o) (b := .scalar .real) massValue (.binary (a := .arrow o (.scalar .real)) (b := .distribution o) (c := .distribution o) weightValue t d))
      (.seq t (.unary (a := .distribution o) (b := .scalar .real) massValue (.binary (a := .arrow o (.scalar .real)) (b := .distribution o) (c := .distribution o) weightValue
        (.lam (.app (t.rename Binding.Var.there) (.var .here))) d))) := by
  apply Binding.Reduction.ofEq
  intro ξ ρ
  cases ht : t.eval ξ ρ with
  | none => simp [Binding.Expr.eval, ht, weightValue, massValue]
  | some g =>
    have access (x : o.denote) :
        (t.rename (Δ := o :: Γ) Binding.Var.there).eval ξ (ρ.cons (some x)) = some g := by
      rw [Binding.Expr.eval_rename]
      exact ht
    simp only [Binding.Expr.eval, ht, Option.some_bind, Binding.Env.cons, access]

end QSym.Distribution.Atomic
