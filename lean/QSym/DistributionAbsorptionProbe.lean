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
        | .stop _ => 0
        | .fork p q l r => (p:ℝ)*columnStages rows j d l + (q:ℝ)*columnStages rows j d r := by
      apply congrArg₂ HAdd.hAdd rfl (AbsorptionRow.rowStep rows i _)
    simp_rw [step]
    cases h : rows i with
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
    {answer a : D α} (witness : Presents answer (⨆ n,s n))
    (N : ℕ) (stable : ∀ d ≥ N, v d = some a) (t : α → Option ℝ) :
    probe (some a) t = probe (some answer) t := by
  have same (d) (hd : N ≤ d) : Presents a (s d) := by
    obtain ⟨u, eu, hu⟩ := track.2 d
    obtain rfl := Option.some.inj (eu.symm.trans (stable d hd))
    exact hu
  have eq (d) (hd : N ≤ d) : s d = s N :=
    ((same d hd).eq_iff (same N le_rfl)).mpr (fun _ => rfl)
  have lim : (⨆ d,s d) = s N := le_antisymm (iSup_le fun d =>
    (track.1 (le_max_left d N)).trans_eq (eq _ (le_max_right d N))) (le_iSup s N)
  exact ((same N le_rfl).eq_iff witness).mp lim.symm t

private theorem observe_witness {ι α : Type}
    (f : (ι → Option (D α)) → Option (ι → Option (D α)))
    (states : Fin n → ι) (rows : Fin n → AbsorptionRow n α) (start : Fin n)
    (source : ∀ k i, (f k).bind (· (states i)) = (rows i).run (fun j => k (states j)))
    (pos : ∀ i, (rows i).positive) (answer : D α)
    (witness : Presents answer (⨆ d, rowModel rows d start)) (t : α → Option ℝ) :
    probe ((functionValue (some f)).bind (· (states start))) t = probe (some answer) t := by
  let body := fun k x => (f k).bind (· x)
  let stages := fun d i => iterateKernel body d (states i)
  have models (d i) : ∃ a, stages d i = some a ∧ Presents a (rowModel rows d i) := by
    induction d generalizing i with
    | zero => exact ⟨_,rfl,Represents.zero,visited_zero⟩
    | succ d ih =>
      change ∃ a, body (iterateKernel body d) (states i) = some a ∧ _
      rw [show body (iterateKernel body d) (states i) = _ from source _ i]
      exact absorption_row_model pos ih i
  have track : Approximates (fun d => stages d start) (fun d => rowModel rows d start) :=
    ⟨rowModel_mono rows start, fun d => models d start⟩
  let flat := fun d i => Recursion.iterate f d (states i)
  have agree (d i a) (ha : flat d i = some a) : stages d i = some a := by
    induction d generalizing i a with
    | zero => contradiction
    | succ d ih =>
      change (f (Recursion.iterate f d)).bind (· (states i)) = some a at ha
      rw [source] at ha
      change (f (iterateKernel body d)).bind (· (states i)) = some a
      rw [source]
      exact absorption_row_refines _ ih a ha
  change probe ((Recursion.settle (fun d => flat d start)).orElse fun _ => kernelValueAt body (states start)) t = _
  by_cases completed : ∃ a, ∃ N, ∀ d ≥ N, flat d start = some a
  · obtain ⟨a,N,final⟩ := completed
    rw [Recursion.settle_eq_some N final]
    exact settled_model track witness N (fun d h => agree d start a (final d h)) t
  · rw [Recursion.settle_eq_none completed]
    change probe (limitValue (fun d => stages d start)) t = _
    obtain ⟨z,ez,hz⟩ := realize_presents witness
    rw [limitValue_eq track, realizeChain_of_some ez]
    exact (hz.eq_iff witness).mp rfl t

def absorptionColumnsCheck (rows : Fin n → AbsorptionRow n α) (start : Fin n)
    (columns : Fin n → Fin n → ℚ) (w : Fin n → ℚ) (c : ℚ) : Bool :=
  absorptionCovers rows start && decide (∀ j,
    absorptionCheckFor rows (fun i => if i=j then 1 else 0) (columns j) w c = true)

def terminalProbe (rows : Fin n → AbsorptionRow n α) (p : Fin n → ℚ) (t : α → Option ℝ) : Option ℝ :=
  foldProbe (fun j => (rows j).output) p t

theorem functionValue_absorption_probe {ι α : Type}
    (f : (ι → Option (D α)) → Option (ι → Option (D α)))
    (states : Fin n → ι) (rows : Fin n → AbsorptionRow n α) (start : Fin n)
    (columns : Fin n → Fin n → ℚ) (w : Fin n → ℚ) (c : ℚ)
    (valid : absorptionColumnsCheck rows start columns w c = true)
    (source : ∀ k i, (f k).bind (· (states i)) = (rows i).run (fun j => k (states j)))
    (t : α → Option ℝ) :
    probe ((functionValue (some f)).bind (· (states start))) t =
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
  rw [← lim] at witness
  exact (observe_witness f states rows start source (cert start).1 _ witness t).trans
    (probe_foldAtoms out p t)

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
