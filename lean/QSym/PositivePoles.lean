import QSym.RationalCertificate

/-! A polynomial in naturals with coefficients that are not negative and a
positive constant is not zero. -/
namespace QSym.RationalCertificate
open AlgebraCertificate

/-- The value of an atom that is a natural number. -/
abbrev Counts (σ : ℕ → ℂ) (i : ℕ) : Prop := ∃ n : ℕ, σ i = (n : ℂ)

/-- Whether the atoms of a monomial are among these. -/
def among (ns : List ℕ) : Monomial → Bool
  | [] => true
  | (i, _) :: m => ns.contains i && among ns m

/-- Whether the coefficients are not negative and the atoms among these; and
whether one of the coefficients is a positive constant. -/
def upward (ns : List ℕ) : Polynomial → Bool
  | [] => true
  | (m, c) :: p => decide (0 ≤ c.1) && decide (c.2 = 0) && among ns m && upward ns p
def grounded : Polynomial → Bool
  | [] => false
  | (m, c) :: p => (m.isEmpty && decide (0 < c.1)) || grounded p

theorem monomial_counts {σ : ℕ → ℂ} {ns : List ℕ} (h : ∀ i ∈ ns, Counts σ i) : ∀ m, among ns m = true → ∃ r : ℝ, 0 ≤ r ∧ monomialValue σ m = (r : ℂ)
  | [], _ => ⟨1, zero_le_one, by simp [monomialValue]⟩
  | (i, k) :: m, hm => by
    simp only [among, Bool.and_eq_true, List.contains_iff_mem] at hm
    obtain ⟨n, hn⟩ := h i hm.1
    obtain ⟨r, hr, e⟩ := monomial_counts h m hm.2
    exact ⟨(n : ℝ)^k * r, by positivity, by simp [monomialValue, hn, e]⟩

theorem upward_value {σ : ℕ → ℂ} {ns : List ℕ} (h : ∀ i ∈ ns, Counts σ i) :
    ∀ p, upward ns p = true → ∃ r : ℝ, 0 ≤ r ∧ (grounded p = true → 0 < r) ∧ value σ p = (r : ℂ)
  | [], _ => ⟨0, le_rfl, by simp [grounded], by simp [value]⟩
  | (m, c) :: p, hp => by
    simp only [upward, Bool.and_eq_true, decide_eq_true_eq] at hp
    obtain ⟨⟨⟨h0, h1⟩, hm⟩, hp⟩ := hp
    obtain ⟨s, hs, hpos, e⟩ := upward_value h p hp
    obtain ⟨r, hr, f⟩ := monomial_counts h m hm
    have hc : (0 : ℝ) ≤ (c.1 : ℝ) := by exact_mod_cast h0
    refine ⟨(c.1 : ℝ) * r + s, by positivity, fun g => ?_, ?_⟩
    · simp only [grounded, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff] at g
      rcases g with ⟨hm, hc⟩ | g
      · subst hm
        have : r = 1 := by simpa [monomialValue] using f.symm
        have hc : (0 : ℝ) < (c.1 : ℝ) := by exact_mod_cast hc
        subst this; linarith
      · have := hpos g; positivity
    · obtain ⟨a, b⟩ := c
      simp only at h1; subst h1
      simp [value, Numeric.complex, f, e]

theorem positive_nonzero (σ : ℕ → ℂ) {p : Polynomial} (ns : List ℕ) (h : ∀ i ∈ ns, Counts σ i) (hu : upward ns p = true) (hg : grounded p = true) :
    value σ p ≠ 0 := by
  obtain ⟨r, _, hpos, e⟩ := upward_value h p hu
  rw [e]; exact_mod_cast (hpos hg).ne'

theorem counts_none (σ : ℕ → ℂ) : ∀ i ∈ ([] : List ℕ), Counts σ i := fun _ h => absurd h List.not_mem_nil
theorem counts_more {σ : ℕ → ℂ} {i : ℕ} {ns : List ℕ} (hi : Counts σ i) (h : ∀ j ∈ ns, Counts σ j) : ∀ j ∈ i :: ns, Counts σ j := by
  intro j hj; rcases List.mem_cons.1 hj with rfl | hj
  · exact hi
  · exact h j hj

end QSym.RationalCertificate
