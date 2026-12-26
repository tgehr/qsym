import QSym.SummationLinearity
import QSym.Functions
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

/-! Series over the naturals whose terms are a polynomial of the index times a factor.
Where the series with the highest power of the index converges, so do those with the
lower ones, and it converges where the whole one does. So the series is the sum of the
series of its parts, each times its coefficient, wherever one of the two is defined. -/

noncomputable section
namespace QSym.SeriesParts
open Summation Filter Asymptotics

/-- The factor times a power of the index. -/
def part (u : ℕ → Option ℝ) (e i : ℕ) : Option ℝ := Value.mul (some ((i:ℝ)^e)) (u i)

/-- The terms by the coefficients of the powers. -/
def terms (u : ℕ → Option ℝ) : Option ℝ × ℕ → List (Option ℝ × ℕ) → ℕ → Option ℝ
  | p, [], i => Value.mul p.1 (part u p.2 i)
  | p, q :: cs, i => Value.add (Value.mul p.1 (part u p.2 i)) (terms u q cs i)

/-- The sum of the series of the parts. -/
def total (u : ℕ → Option ℝ) : Option ℝ × ℕ → List (Option ℝ × ℕ) → Option ℝ
  | p, [] => Value.mul p.1 (value norm (some (part u p.2)))
  | p, q :: cs => Value.add (Value.mul p.1 (value norm (some (part u p.2)))) (total u q cs)

def Known (u : ℕ → Option ℝ) (e : ℕ) : Prop := (value norm (some (part u e))).isSome = true

theorem known_iff {v : ℕ → ℝ} {e : ℕ} : Known (fun i => some (v i)) e ↔ Summable (fun i : ℕ => (i:ℝ)^e * v i) := by
  classical
  have h : ∀ i, part (fun i => some (v i)) e i = some ((i:ℝ)^e * v i) := fun _ => rfl
  constructor
  · intro k
    by_contra n
    have : value norm (some (part (fun i => some (v i)) e)) = none := by
      show (if _ then _ else none) = none
      exact if_neg (fun x => n x.2.2)
    simp [Known, this] at k
  · intro s
    show (value norm (some (part (fun i => some (v i)) e))).isSome = true
    rw [of_hasSum norm _ (fun i : ℕ => (i:ℝ)^e * v i) _ h s.norm s.hasSum]; rfl

theorem known_lower {v : ℕ → ℝ} {d e : ℕ} (h : d ≤ e) (k : Known (fun i => some (v i)) e) : Known (fun i => some (v i)) d := by
  rw [known_iff] at k ⊢
  refine Summable.of_norm_bounded_eventually_nat _ k.norm ?_
  filter_upwards [eventually_ge_atTop 1] with i hi
  rw [norm_mul, norm_mul]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  rw [norm_pow, norm_pow]
  exact pow_le_pow_right₀ (by simpa using (by exact_mod_cast hi : (1:ℝ) ≤ i)) h

theorem scaled {v : ℕ → ℝ} {e : ℕ} (k : Known (fun i => some (v i)) e) (c : Option ℝ) :
    value norm (some (fun i => Value.mul c (part (fun i => some (v i)) e i))) = Value.mul c (value norm (some (part (fun i => some (v i)) e))) := by
  cases c with
  | none => rw [undefined_term norm _ 0 rfl]; rfl
  | some c =>
    by_cases hc : c = 0
    · subst hc
      obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp k
      rw [hw]
      show value norm (some fun i : ℕ => some ((0:ℝ) * ((i:ℝ)^e * v i))) = some (0*w)
      simp only [zero_mul]
      exact of_hasSum norm _ (fun _ => 0) 0 (fun _ => rfl) (by simpa using summable_zero) hasSum_zero
    · exact SummationLinearity.scale_nonzero c hc _

theorem apart {v : ℕ → ℝ} : ∀ (cs : List (Option ℝ × ℕ)) (p : Option ℝ × ℕ), Known (fun i => some (v i)) p.2 → (∀ q ∈ cs, Known (fun i => some (v i)) q.2) →
    value norm (some (terms (fun i => some (v i)) p cs)) = total (fun i => some (v i)) p cs
  | [], p, k, _ => scaled k p.1
  | q :: cs, p, k, h => by
    have ih := apart cs q (h q List.mem_cons_self) (fun r hr => h r (List.mem_cons_of_mem _ hr))
    show value norm (some fun i => Value.add (Value.mul p.1 (part _ p.2 i)) (terms _ q cs i)) = Value.add _ (total _ q cs)
    rw [← ih, ← scaled k p.1]
    rcases hp : p.1 with _ | c
    · rw [undefined_term norm _ 0 rfl, undefined_term norm _ 0 rfl]; rfl
    · refine SummationLinearity.add_known Value.add Summation.add _ _ ?_
      rw [scaled k (some c)]
      obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp k
      rw [hw]; rfl

/-- The coefficients of terms that are defined at an index. -/
theorem lower_terms {v : ℕ → ℝ} (e : ℕ) : ∀ (cs : List (Option ℝ × ℕ)) (p : Option ℝ × ℕ), p.2 < e → (∀ q ∈ cs, q.2 < e) →
    (∀ i, (terms (fun i => some (v i)) p cs i).isSome = true) →
    ∃ w : ℕ → ℝ, (∀ i, terms (fun i => some (v i)) p cs i = some (w i * v i)) ∧ w =o[atTop] (fun i : ℕ => (i:ℝ)^e)
  | [], p, lt, _, h => by
    rcases hp : p.1 with _ | c
    · have := h 0; simp [terms, hp, Value.mul] at this
    · refine ⟨fun i => c * (i:ℝ)^p.2, fun i => by simp [terms, part, hp, Value.mul, mul_assoc], ?_⟩
      exact ((Asymptotics.isLittleO_pow_pow_atTop_of_lt lt).comp_tendsto tendsto_natCast_atTop_atTop).const_mul_left c
  | q :: cs, p, lt, all, h => by
    have rest (i) : (terms (fun i => some (v i)) q cs i).isSome = true := by
      have := h i
      cases hr : terms (fun i => some (v i)) q cs i with
      | none => simp only [terms, hr] at this; cases hl : Value.mul p.1 (part (fun i => some (v i)) p.2 i) <;> simp [hl, Value.add] at this
      | some _ => rfl
    obtain ⟨w, hw, o⟩ := lower_terms e cs q (all q List.mem_cons_self) (fun r hr => all r (List.mem_cons_of_mem _ hr)) rest
    rcases hp : p.1 with _ | c
    · have := h 0; simp [terms, hp, Value.mul, Value.add] at this
    · refine ⟨fun i => c * (i:ℝ)^p.2 + w i, fun i => ?_, ?_⟩
      · simp only [terms, hw, hp, part]; simp [Value.mul, Value.add]; ring
      · exact (((Asymptotics.isLittleO_pow_pow_atTop_of_lt lt).comp_tendsto tendsto_natCast_atTop_atTop).const_mul_left c).add o

theorem highest {v : ℕ → ℝ} {c : ℝ} (hc : c ≠ 0) (e : ℕ) {w : ℕ → ℝ} (o : w =o[atTop] (fun i : ℕ => (i:ℝ)^e))
    (s : Summable (fun i : ℕ => (c * (i:ℝ)^e + w i) * v i)) : Summable (fun i : ℕ => (i:ℝ)^e * v i) := by
  have hc' : 0 < |c| := abs_pos.mpr hc
  refine Summable.of_norm_bounded_eventually_nat _ (s.norm.mul_left (2/|c|)) ?_
  filter_upwards [o.bound (half_pos hc')] with i hi
  rw [norm_mul, norm_mul, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  have t : ‖c * (i:ℝ)^e‖ - ‖w i‖ ≤ ‖c * (i:ℝ)^e + w i‖ := by
    have := norm_sub_norm_le (c * (i:ℝ)^e) (-w i); simpa using this
  rw [norm_mul, Real.norm_eq_abs c] at t
  have : |c|/2 * ‖(i:ℝ)^e‖ ≤ ‖c * (i:ℝ)^e + w i‖ := by linarith
  calc ‖(i:ℝ)^e‖ = 2/|c| * (|c|/2 * ‖(i:ℝ)^e‖) := by field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left this (by positivity)

theorem parts (u : ℕ → Option ℝ) {c : Option ℝ} (hc : ∃ v : ℝ, c = some v ∧ v ≠ 0) (e : ℕ) (cs : List (Option ℝ × ℕ)) (lower : ∀ q ∈ cs, q.2 < e) :
    value norm (some (terms u (c, e) cs)) = total u (c, e) cs := by
  classical
  obtain ⟨c, rfl, hc⟩ := hc
  by_cases hu : ∀ i, (u i).isSome = true
  · obtain ⟨v, rfl⟩ : ∃ v : ℕ → ℝ, u = fun i => some (v i) := ⟨fun i => (u i).get (hu i), funext fun i => (Option.some_get (hu i)).symm⟩
    by_cases k : Known (fun i => some (v i)) e
    · exact apart cs (some c, e) k (fun q hq => known_lower (lower q hq).le k)
    · have right : total (fun i => some (v i)) (some c, e) cs = none := by
        have n : value norm (some (part (fun i => some (v i)) e)) = none := by
          cases h : value norm (some (part (fun i => some (v i)) e)) with
          | none => rfl
          | some _ => exact (k (by simp [Known, h])).elim
        cases cs with
        | nil => show Value.mul (some c) _ = none; rw [n]; rfl
        | cons q cs => show Value.add (Value.mul (some c) _) _ = none; rw [n]; rfl
      rw [right]
      by_contra defined_
      obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.mp defined_
      have whole : (∀ i, (terms (fun i => some (v i)) (some c, e) cs i).isSome = true) ∧
          Summable (fun i => (terms (fun i => some (v i)) (some c, e) cs i).getD 0) := by
        by_contra bad
        have : value norm (some (terms (fun i => some (v i)) (some c, e) cs)) = none := by
          show (if _ then _ else none) = none
          rw [if_neg (fun h => bad ⟨h.1, h.2.2⟩)]
        rw [this] at hw; exact Option.noConfusion hw
      apply k; rw [known_iff]
      cases cs with
      | nil =>
        have := whole.2
        have s : Summable (fun i : ℕ => c * ((i:ℝ)^e * v i)) := this
        exact (summable_mul_left_iff hc).mp s
      | cons q cs =>
        have rest (i) : (terms (fun i => some (v i)) q cs i).isSome = true := by
          have := whole.1 i
          cases hr : terms (fun i => some (v i)) q cs i with
          | none => simp [terms, hr, part, Value.mul, Value.add] at this
          | some _ => rfl
        obtain ⟨w, hw, o⟩ := lower_terms e cs q (lower q List.mem_cons_self) (fun r hr => lower r (List.mem_cons_of_mem _ hr)) rest
        refine highest hc e o (whole.2.congr fun i => ?_)
        simp only [terms, hw, part]; simp [Value.mul, Value.add]; ring
  · obtain ⟨i, hi⟩ := not_forall.mp hu
    have hi : u i = none := by simpa using hi
    have none_part (d) : part u d i = none := by simp [part, hi, Value.mul]
    have left : terms u (some c, e) cs i = none := by
      cases cs with
      | nil => show Value.mul _ (part u e i) = none; rw [none_part]; rfl
      | cons q cs => show Value.add (Value.mul _ (part u e i)) _ = none; rw [none_part]; rfl
    have right : value norm (some (part u e)) = none := undefined_term norm _ i (none_part e)
    rw [undefined_term norm _ i left]
    cases cs with
    | nil => show none = Value.mul _ (value norm (some (part u e))); rw [right]; rfl
    | cons q cs => show none = Value.add (Value.mul _ (value norm (some (part u e)))) _; rw [right]; rfl

/-- The parts as the engine writes them. -/
theorem part_zero (u : ℕ → Option ℝ) (i : ℕ) : u i = part u 0 i := by
  cases h : u i <;> simp [part, h, Value.mul]
theorem index_real (i : ℕ) : Functions.castQR.apply (Functions.castZQ.apply (Functions.castNZ.apply (some i))) = some (i:ℝ) := by
  simp [Function1.apply, Functions.castNZ, Functions.castZQ, Functions.castQR]
theorem part_next (u : ℕ → Option ℝ) {e i : ℕ} {x : Option ℝ} (h : x = part u e i) :
    Value.mul (Functions.castQR.apply (Functions.castZQ.apply (Functions.castNZ.apply (some i)))) x = part u (e+1) i := by
  rw [h, index_real]
  cases h : u i <;> simp [part, h, Value.mul]; ring
theorem nonzero_literal {c : Option ℝ} {q : ℚ} (h : c = some (q:ℝ)) (hq : decide (q ≠ 0) = true) : ∃ v : ℝ, c = some v ∧ v ≠ 0 :=
  ⟨q, h, by exact_mod_cast of_decide_eq_true hq⟩

end QSym.SeriesParts
