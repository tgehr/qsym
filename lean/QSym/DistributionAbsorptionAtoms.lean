import QSym.DistributionAbsorption
import QSym.DistributionAtomicAffine

/-! A finite list of exits retains every visited point, including exits with
zero coefficient. Evaluating a partial test at this presentation uses the
same order as the scalar expression exported by the simplifier. -/

noncomputable section
namespace QSym.Distribution.Atomic
open scoped ENNReal

def outputAtom : Option α → Weights α
  | none => fun _ => 0
  | some a => atom a

def foldAtoms : {n : ℕ} → (Fin n → Option α) → (Fin n → ℚ) → D α
  | 0, _, _ => .zero
  | n+1, out, p =>
    let tail := foldAtoms (fun i : Fin n => out i.succ) (fun i => p i.succ)
    match out 0 with
    | none => tail
    | some a => .add (.scale (p 0 : ℝ) (.dirac a)) tail

def foldProbe : {n : ℕ} → (Fin n → Option α) → (Fin n → ℚ) → (α → Option ℝ) → Option ℝ
  | 0, _, _, _ => some 0
  | n+1, out, p, t =>
    let tail := foldProbe (fun i : Fin n => out i.succ) (fun i => p i.succ) t
    match out 0 with
    | none => tail
    | some a => Value.add (Value.mul (some (p 0 : ℝ)) (t a)) tail

theorem foldAtoms_presents (out : Fin n → Option α) (p : Fin n → ℚ) (positive : ∀ j, 0 ≤ p j) :
    Presents (foldAtoms out p)
      ((fun x => ∑ j, ENNReal.ofReal (p j : ℝ) * outputAtom (out j) x), {a | ∃ j, out j = some a}) := by
  induction n with
  | zero =>
    simpa [foldAtoms] using (show Presents (.zero : D α) (⊥ : Model α) from ⟨.zero, visited_zero⟩)
  | succ n ih =>
    have tail := ih (fun i : Fin n => out i.succ) (fun i => p i.succ) (fun i => positive i.succ)
    rw [foldAtoms]
    cases h : out 0 with
    | none =>
      simpa [Fin.sum_univ_succ, Fin.exists_fin_succ, h, outputAtom] using tail
    | some a =>
      have head : Presents (.dirac a) (atom a, {a}) := ⟨.dirac a, visited_dirac a⟩
      have scale : (0 : ℝ) ≤ (p 0 : ℝ) := by exact_mod_cast positive 0
      have both := presents_sum (presents_scale head scale) tail
      convert both using 1
      apply Prod.ext
      · funext x
        simp [Fin.sum_univ_succ, h, outputAtom, sumModel, scaleModel]
      · ext x
        simp [Fin.exists_fin_succ, h, sumModel, scaleModel, eq_comm]

theorem probe_foldAtoms (out : Fin n → Option α) (p : Fin n → ℚ) (t : α → Option ℝ) :
    probe (some (foldAtoms out p)) t = foldProbe out p t := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [foldAtoms, foldProbe]
    cases h : out 0 with
    | none => exact ih _ _
    | some a =>
      change Value.add (Value.mul (some (p 0 : ℝ)) (t a))
        (probe (some (foldAtoms _ _)) t) = _
      rw [ih]

end QSym.Distribution.Atomic
