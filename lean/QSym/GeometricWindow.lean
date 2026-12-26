import QSym.CylinderLaw
import QSym.SummationPrefix

/-! Programs that draw a natural number and only compare it. What follows is the
same for all numbers between two ends, so the sum has finitely many parts, and
each of them is one program with the mass of its interval as the weight. -/
noncomputable section
set_option linter.unusedSectionVars false
namespace QSym.Distribution.Cylinder.Interval
open RealTerm Atomic Summation Finset
variable [Values] {β : Type} {t : β → Option ℝ} {F : Label → (ℕ → ℝ) → ℝ} {xs : List ℝ} {f : ℕ → Option (D β)} {u v : Option ℝ} {lo m hi : ℕ}

/-- The test of the laws of the numbers that are not less than `lo`, and of those among them that are less than `hi`. -/
def From (f : ℕ → Option (D β)) (t : β → Option ℝ) (lo : ℕ) (u : Option ℝ) : Prop := value norm (some fun i => probe (f (i + lo)) t) = u
def Before (f : ℕ → Option (D β)) (t : β → Option ℝ) (lo hi : ℕ) (u : Option ℝ) : Prop := finite (range (hi - lo)) (fun i => probe (f (i + lo)) t) = u

/-- All numbers. -/
theorem all (h : From f t 0 u) : Obs (sumNatValue (some f)) t u := (probe_nat_sum f t).trans h
/-- The numbers on both sides of another one. -/
theorem parts {e e' : Program} (m : ℕ) (l : Nat.ble lo m = true) (h : Before f t lo m (e.test F xs)) (h' : From f t m (e'.test F xs)) : From f t lo ((Program.add e e').test F xs) := by
  have l := Nat.le_of_ble_eq_true l
  unfold From
  rw [SummationPrefix.split_prefix _ _ (m - lo)]
  refine congrArg₂ Value.add h ?_
  rw [← h']
  exact congrArg (fun g => value norm (some g)) (funext fun i => by rw [show i + (m - lo) + lo = i + m by omega])
theorem inner {e e' : Program} (m : ℕ) (l : Nat.ble lo m = true) (r : Nat.ble m hi = true) (h : Before f t lo m (e.test F xs)) (h' : Before f t m hi (e'.test F xs)) :
    Before f t lo hi ((Program.add e e').test F xs) := by
  have l := Nat.le_of_ble_eq_true l
  have r := Nat.le_of_ble_eq_true r
  unfold Before
  rw [← range_mask norm norm_zero, SummationPrefix.split_prefix _ _ (m - lo)]
  refine congrArg₂ Value.add (Eq.trans (finite_congr _ fun i hi => ?_) h) (Eq.trans ?_ h')
  · exact if_pos (by have := mem_range.1 hi; omega)
  · rw [← range_mask norm norm_zero]
    refine congrArg (fun g => value norm (some g)) (funext fun i => ?_)
    rw [show i + (m - lo) + lo = i + m by omega]
    exact if_congr (by omega) rfl rfl
/-- Only one number. -/
theorem alone (h : Obs (f lo) t u) (hu : hi = lo + 1) : Before f t lo hi u := by
  subst hu
  unfold Before
  rw [show lo + 1 - lo = 0 + 1 by omega, Summation.range_succ, Finset.range_zero, finite_empty, Nat.zero_add]
  show (some 0 : Option ℝ).bind (fun a => (probe (f lo) t).map fun b => a + b) = u
  rw [show probe (f lo) t = u from h]
  cases u <;> simp

private theorem constant (c : ℕ → ℝ) (s : Finset ℕ) (some_ : s.Nonempty) (y : Option ℝ) : finite s (fun i => Value.mul (some (c i)) y) = Value.mul (some (∑ i ∈ s, c i)) y := by
  cases y with
  | none => exact if_neg fun h => by obtain ⟨i, hi⟩ := some_; exact Bool.false_ne_true (h i hi)
  | some y => exact (if_pos fun _ _ => rfl).trans (congrArg some (sum_mul s c y).symm)
private theorem series (c : ℕ → ℝ) (C : ℝ) (hc : HasSum c C) (y : Option ℝ) : value norm (some fun i => Value.mul (some (c i)) y) = Value.mul (some C) y := by
  cases y with
  | none => exact undefined_term norm _ 0 rfl
  | some y => exact of_hasSum norm _ (fun i => c i * y) _ (fun _ => rfl) (hc.summable.mul_right y).norm (hc.mul_right y)

/-- A term with its weight. -/
theorem weighed {w : Option ℝ} {c : ℝ} {d : Option (D β)} (hw : w = some c) (h : Obs d t u) : Obs (scaleValue w d) t (Value.mul (some c) u) := by
  subst hw; exact (integrate_scaleValue _ _ _).trans (congrArg (Value.mul _) h)

/-- No law behind the weights. -/
theorem nothing {w : Option ℝ} {c : ℝ} {d : Option (D β)} (hw : w = some c) (h : Obs d t (Program.void.test F xs)) : Obs (scaleValue w d) t (Program.void.test F xs) :=
  (weighed hw h).trans (congrArg some (mul_zero c))
theorem nothing_from (h : ∀ i, lo ≤ i → Obs (f i) t (Program.void.test F xs)) : From f t lo (Program.void.test F xs) :=
  (congrArg (fun g => value norm (some g)) (funext fun i => h (i + lo) (Nat.le_add_left _ _))).trans (Summation.zero norm norm_zero)
theorem nothing_before (h : ∀ i, lo ≤ i → i < hi → Obs (f i) t (Program.void.test F xs)) : Before f t lo hi (Program.void.test F xs) := by
  refine (finite_congr _ fun i hi => h (i + lo) (Nat.le_add_left _ _) (by have := mem_range.1 hi; omega)).trans ?_
  exact (if_pos fun _ _ => rfl).trans (congrArg some (sum_const_zero))

/-- Geometric weights, with this mass for all numbers together. -/
theorem geometric_before {W : Piece} {e : Program} (k q : ℝ) (l : Nat.blt lo hi = true) (h : ∀ i, lo ≤ i → i < hi → Obs (f i) t (Value.mul (some (k * (1 - q) * q ^ i)) (e.test F xs)))
    (hW : k * (q ^ lo - q ^ hi) = W.denote xs) : Before f t lo hi ((Program.scale W e).test F xs) := by
  replace l : lo < hi := Nat.blt_eq ▸ l
  refine Eq.trans (finite_congr _ fun i hi => h (i + lo) (Nat.le_add_left _ _) (by have := mem_range.1 hi; omega)) ?_
  refine (constant (fun i => k * (1 - q) * q ^ (i + lo)) _ ⟨0, mem_range.2 (by omega)⟩ _).trans (congrArg (fun z => Value.mul (some z) _) (Eq.trans ?_ hW))
  obtain ⟨n, rfl⟩ : ∃ n, hi = lo + n := ⟨hi - lo, by omega⟩
  rw [Nat.add_sub_cancel_left]
  clear h hW l
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih, pow_add, pow_add, pow_add, pow_succ]; ring
theorem geometric_from {W : Piece} {e : Program} (k q : ℝ) (hq : 0 ≤ q) (h1 : 0 < 1 - q) (h : ∀ i, lo ≤ i → Obs (f i) t (Value.mul (some (k * (1 - q) * q ^ i)) (e.test F xs)))
    (hW : k * q ^ lo = W.denote xs) : From f t lo ((Program.scale W e).test F xs) := by
  refine Eq.trans (congrArg (fun g => value norm (some g)) (funext fun i => h (i + lo) (Nat.le_add_left _ _))) ?_
  refine series (fun i => k * (1 - q) * q ^ (i + lo)) _ ?_ _
  rw [← hW]
  have s := (hasSum_geometric_of_lt_one hq (sub_pos.1 h1)).mul_left (k * (1 - q) * q ^ lo)
  rw [show k * (1 - q) * q ^ lo * (1 - q)⁻¹ = k * q ^ lo by rw [mul_right_comm k, mul_inv_cancel_right₀ h1.ne']] at s
  exact s.congr_fun fun i => by rw [pow_add]; ring

#qsym_check_axioms all
#qsym_check_axioms parts
#qsym_check_axioms inner
#qsym_check_axioms alone
#qsym_check_axioms weighed
#qsym_check_axioms nothing
#qsym_check_axioms nothing_from
#qsym_check_axioms nothing_before
#qsym_check_axioms geometric_before
#qsym_check_axioms geometric_from
end QSym.Distribution.Cylinder.Interval
