import QSym.RoundLaws

/-! Loops that are written as sums over a range: with binomial weights such a sum
is a loop that counts how many of `n` coins fall on one side. And loops that are
reached under a condition on the parameters only, behind which everything fails. -/
noncomputable section
namespace QSym.Distribution.Rounds
open RealTerm Cylinder Finset
variable [Values] {α A R : Type}

/-! Binomial weights. -/

/-- A coin as a round. The number stays the same with the first weight, or the next one follows with the second. -/
def coin (w₀ w₁ : Term) : Program := .add (.scale (.term w₀) (.point [(true, 0)] [])) (.scale (.term w₁) (.point [(true, 1)] []))
def flip : Label → ℕ → ℕ := steps [fun y => y, fun y => y + 1]

private theorem coin_ahead (w₀ w₁ : Term) (u : ℝ) (f : ℕ → ℝ) (y : ℕ) : ahead flip (coin w₀ w₁) u f y = 1 * (w₀.denote [] * f y + w₁.denote [] * f (y + 1) + 0 * u) := by
  rw [one_mul, zero_mul, add_zero]; rfl

private theorem coins (w₀ w₁ : Term) : Two (coin w₀ w₁) flip .nat (fun y => y) (fun y => y + 1) 1 1 0 1 (w₀.denote []) (w₁.denote []) 0 :=
  ⟨coin_ahead w₀ w₁, fun y => by show (y : ℝ) = 1 * (y : ℝ) + 0; ring, fun y => by show ((y + 1 : ℕ) : ℝ) = 1 * (y : ℝ) + (0 + 1); push_cast; ring⟩

/-- The power of a weight that can be missing. -/
def raised : Option Term → ℕ → ℝ
  | none, _ => 1
  | some t, k => t.denote [] ^ k
def base (t : Option Term) : Term := t.getD .one
private theorem raised_base (t : Option Term) (k : ℕ) : raised t k = (base t).denote [] ^ k := by
  cases t with
  | none => exact (one_pow k).symm
  | some t => rfl

private theorem weights (a b : Option Term) (c : Term) {n k : ℕ} (h : k ≤ n) : c.denote [] ^ n * (raised a k * raised b (n - k)) =
    (c.times (base a)).denote [] ^ k * (c.times (base b)).denote [] ^ (n - k) := by
  rw [Term.times_value, Term.times_value, mul_pow, mul_pow, raised_base, raised_base]
  conv_lhs => rw [← Nat.add_sub_of_le h, pow_add]
  rw [Nat.add_sub_cancel_left]; ring

omit [Values] in
/-- A power of a root. -/
theorem root {d q : ℝ} (j m : ℕ) (h : d ^ j = q) : q ^ m = d ^ (j * m) := by rw [pow_mul, h]

/-- A point `a` with the weight `w`. -/
def Weighs (d : Option (D α)) (w : ℝ) (a : α) : Prop := ∀ (T : α → Option ℝ) (r : ℝ), T a = some r → Obs d T (some (w * r))

omit [Values] in
theorem Weighs.guard {g : Option Bool} {d : Option (D α)} {w : ℝ} {a : α} (hg : g = some true) (h : Weighs d w a) :
    Weighs (Binding.guardValue g d) w a := Eq.mpr (congrArg (fun g => Weighs (Binding.guardValue g d) w a) hg) h

omit [Values] in
theorem Weighs.scale {x : Option ℝ} {w : ℝ} {d : Option (D α)} {a : α} (hx : x = some w) (hd : d = some (.dirac a)) : Weighs (scaleValue x d) w a := fun T r h => by
  subst hx hd
  show Value.mul (some w) (T a) = _
  rw [h]; rfl

/-- A sum over a range with the weights `choose n k · cⁿ · aᵏ · bⁿ⁻ᵏ`, where `m` is another spelling of `n`. -/
theorem Repeats.binomial {N : Option ℕ} {n m : ℕ} {f : ℕ → Option (D α)} {out : ℕ → α} {fail : Option α} (a b : Option Term) (c : Term) {C : ℝ} (hm : m = n) (hC : C = c.denote [] ^ m) (hN : N = some (n + 1))
    (hf : ∀ k, k ≤ n → Weighs (f k) (((m.choose k : ℕ) : ℝ) * (C * (raised a k * raised b (n - k)))) (out k)) :
    Repeats (rangeValue N (some f)) out fail n 0 flip (coin (c.times (base b)) (c.times (base a))) := by
  subst hm hN hC
  intro _ T g u _ ht _
  show (rangeRows f (m + 1)).bind _ = _
  rw [pair_range, Summation.finite_congr (range (m + 1)) fun k hk => hf k (Nat.le_of_lt_succ (mem_range.1 hk)) T _ (ht k), (coins _ _).tests (.inl rfl), paths_count]
  simp only [Summation.finite, Option.isSome_some, implies_true, dite_true]
  refine congrArg some ((sum_congr rfl fun k hk => ?_).trans (by rw [one_pow, one_mul, zero_mul, zero_mul, add_zero]))
  rw [weights a b c (Nat.le_of_lt_succ (mem_range.1 hk)), mul_assoc (((m.choose k : ℕ) : ℝ)) _ (_ ^ (m - k))]
  refine congrArg (_ * ·) (congrArg g ?_)
  show k = OrbitView.nat.read (((0 : ℕ) : ℝ) + m * 0 + 1 * k)
  rw [Nat.cast_zero, mul_zero, zero_add, zero_add, one_mul]
  exact (OrbitView.nat.recover k).symm

/-! Conditions in front of a loop. -/

/-- One thing is said under a condition, and another one without it. -/
def Gated (c : Cond) (P Q : Prop) : Prop := (c.holds [] = true → P) ∧ (c.holds [] = false → Q)

section
variable {Γ : List Binding.Ty} {B : Binding.Ty} {p l r : Binding.Expr Γ (.distribution B)} {t : Binding.Expr Γ (.scalar .bool)} {ξ : Env} {ρ : Binding.Env Γ}
  {c : Cond} {out : R → B.denote} {fail : Option B.denote} {n : ℕ} {s : R} {next : Label → R → R} {e : Program} {v : Option (D B.denote)}

theorem Gated.choose (hp : p = .conditional t l r) (ht : t.evalDirect ξ ρ = some (c.holds [])) (h : c.holds [] = true → Repeats (l.evalDirect ξ ρ) out fail n s next e)
    (h' : r.evalDirect ξ ρ = v) : Gated c (Repeats (p.evalDirect ξ ρ) out fail n s next e) (p.evalDirect ξ ρ = v) := by
  subst hp
  show Gated c (Repeats (Binding.conditionalValue (t.evalDirect ξ ρ) (l.evalDirect ξ ρ) (r.evalDirect ξ ρ)) out fail n s next e) (Binding.conditionalValue (t.evalDirect ξ ρ) (l.evalDirect ξ ρ) (r.evalDirect ξ ρ) = v)
  rw [ht]
  exact ⟨fun e => by rw [e]; exact h e, fun e => by rw [e]; exact h'⟩
/-- The same where the loop is reached if a test fails. -/
theorem Gated.other (hp : p = .conditional t l r) (ht : t.evalDirect ξ ρ = some (c.holds [])) (h : (Cond.not c).holds [] = true → Repeats (r.evalDirect ξ ρ) out fail n s next e)
    (h' : l.evalDirect ξ ρ = v) : Gated (.not c) (Repeats (p.evalDirect ξ ρ) out fail n s next e) (p.evalDirect ξ ρ = v) := by
  subst hp
  show Gated (.not c) (Repeats (Binding.conditionalValue (t.evalDirect ξ ρ) (l.evalDirect ξ ρ) (r.evalDirect ξ ρ)) out fail n s next e) (Binding.conditionalValue (t.evalDirect ξ ρ) (l.evalDirect ξ ρ) (r.evalDirect ξ ρ) = v)
  rw [ht]
  refine ⟨fun e => ?_, fun e => ?_⟩
  · have := h e
    rw [show c.holds [] = false by simpa [Cond.holds] using e]; exact this
  · rw [show c.holds [] = true by simpa [Cond.holds] using e]; exact h'
end

/-! A program without mass. -/

theorem empty_mass {d : Option (D α)} (h : d = some .zero) : Cells.Massive d .zero [] := ⟨by subst h; rfl, fun _ h => absurd h List.not_mem_nil⟩
theorem empty_meets {make : Label → (ℕ → ℝ) → α} {d : Option (D α)} (h : d = some .zero) : Cells.Meets make d .void [] := fun _ _ _ _ _ => by subst h; rfl
theorem empty_reads {make : Label → (ℕ → ℝ) → α} {d : Option (D α)} (h : d = some .zero) : Reads make d .void [] := fun _ _ _ _ => by subst h; rfl

section
omit [Values]
variable {d : Option (D (D A))} {score : A → ℝ}
theorem empty_raw {d : Option (D α)} (h : d = some .zero) : TotalEq d zeroValue := fun _ => by subst h; rfl
theorem empty_moment {d : Option (D α)} {score : α → ℝ} (h : d = some .zero) : RawIntegral d score 0 := by subst h; rfl
theorem empty_marked (h : d = some .zero) : TotalEq d (withFailure (zeroValue (α := A)) 0) := fun T => by
  subst h
  show some 0 = some (0 + 0 * T .zero)
  rw [zero_mul, add_zero]
theorem empty_marked_moment (h : d = some .zero) : RawIntegral (bindValue d (some some)) score 0 := by subst h; rfl
theorem empty_failures (h : d = some .zero) : FailureMass d (bindValue d (some some)) 0 := by subst h; exact ⟨0, 0, rfl, rfl, le_rfl, le_rfl, (sub_zero 0).symm⟩
end

variable {d : Option (D (D A))}

/-! A program that fails. -/
omit [Values]

theorem fails_raw (h : d = some (.dirac .zero)) : TotalEq d (withFailure (zeroValue (α := A)) 1) := fun T => by
  subst h
  show some (T .zero) = some (0 + 1 * T .zero)
  rw [zero_add, one_mul]
theorem fails_normalized (h : d = some (.dirac .zero)) : Normalized d (withFailure (zeroValue (α := A)) 1) :=
  ⟨1, one_pos, by subst h; rfl, fun T => by
    rw [← fails_raw h T]; subst h
    show some (1⁻¹ * T .zero) = some (T .zero)
    rw [inv_one, one_mul]⟩
private theorem fails_parts (h : d = some (.dirac .zero)) : massValue d = some 1 ∧ massValue (bindValue d (some some)) = some 0 := by subst h; exact ⟨rfl, rfl⟩
theorem fails_share (h : d = some (.dirac .zero)) : FailureShare d (bindValue d (some some)) 1 :=
  ⟨1, 0, (fails_parts h).1, (fails_parts h).2, le_rfl, zero_le_one, by simp⟩
theorem fails_mass (h : d = some (.dirac .zero)) : FailureMass d (bindValue d (some some)) 1 :=
  ⟨1, 0, (fails_parts h).1, (fails_parts h).2, le_rfl, zero_le_one, (sub_zero 1).symm⟩
theorem fails_mean {score : A → ℝ} (h : d = some (.dirac .zero)) : ConditionedMean (bindValue d (some some)) score 0 := .inr ⟨(fails_parts h).2, rfl⟩
theorem fails_moment {score : A → ℝ} (h : d = some (.dirac .zero)) : RawIntegral (bindValue d (some some)) score 0 := by subst h; rfl

#qsym_check_axioms root
#qsym_check_axioms Repeats.binomial
#qsym_check_axioms Gated.choose
#qsym_check_axioms Gated.other
#qsym_check_axioms empty_mass
#qsym_check_axioms empty_meets
#qsym_check_axioms empty_reads
#qsym_check_axioms empty_marked
#qsym_check_axioms empty_marked_moment
#qsym_check_axioms empty_failures
#qsym_check_axioms fails_normalized
#qsym_check_axioms fails_share
#qsym_check_axioms fails_mass
#qsym_check_axioms fails_mean
#qsym_check_axioms fails_moment
end QSym.Distribution.Rounds
