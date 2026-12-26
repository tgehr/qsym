import QSym.StagedRow

/-! Report the law, successful mass, and expectations of a row from a
single proof of its transition. -/
noncomputable section
namespace QSym.Distribution.IndependentProduct.StagedRow

variable {α β : Type} {n : ℕ} {write : Write α}
  {a b : Option (D β)} {s t : Option (D α)}

structure Evidence (a b : Option (D β)) (s t : Option (D α)) : Prop where
  raw : TotalEq a b
  mass : massValue a = some 1
  success : s = t
  live : massValue t = some 1

theorem Evidence.normalized (h : Evidence a b s t) : Normalized a b :=
  BinaryWalk.normalize h.raw h.mass

theorem Evidence.error (h : Evidence a b s t) : FailureShare a s 0 :=
  ⟨1, 1, h.mass, h.success.symm ▸ h.live, zero_le_one, le_rfl, by norm_num⟩

theorem Evidence.rawError (h : Evidence a b s t) : FailureMass a s 0 :=
  ⟨1, 1, h.mass, h.success.symm ▸ h.live, zero_le_one, le_rfl, (sub_self _).symm⟩

theorem Evidence.integral (h : Evidence a b s t) {g : α → ℝ} {r : ℝ}
    (m : RawIntegral t g r) : RawIntegral s g r :=
  h.success.symm ▸ m

theorem Evidence.mean (h : Evidence a b s t) {g : α → ℝ} {r : ℝ}
    (m : RawIntegral t g r) : ConditionalMean s g r :=
  h.success.symm ▸ moment_mean h.live m

theorem plainEvidence (hw : Extends write) {fuel : Option ℕ} (he : fuel = some (n + 1))
    {f : ℕ → Option (D α)} {d : ℕ → D α}
    (hf : Factors n f d) :
    Evidence (plain fuel n write f) (independent n d view) (plain fuel n write f) (independent n d view) := by
  rw [plainEq hw he hf]
  have u := independent_mass n d view hf.unit
  exact ⟨fun _ => rfl, u, rfl, u⟩

theorem markedEvidence (hw : Extends write) {fuel : Option ℕ} (he : fuel = some (n + 1))
    {f : ℕ → Option (D (D α))} {d : ℕ → D α}
    (hf : MarkedFactors n f d) :
    Evidence (marked fuel n write f) (withFailure (independent n d view) 0)
      (bindValue (marked fuel n write f) (some some)) (independent n d view) := by
  rw [markedEq hw he hf]
  exact ⟨independent_mark n d view, independent_mass n d _ hf.unit,
    independent_bind n d _ _ _ (fun _ _ => rfl), independent_mass n d view hf.unit⟩

theorem bitFactors (n : ℕ) (q p : ℚ) (h : q+p = 1) :
    Factors n (fun _ => some (two (q:ℝ) (p:ℝ) false true)) (coins (fun _ => (p:ℝ))) := by
  refine ⟨fun _ _ => ?_, fun _ _ => bit_mass _⟩
  have hs : (q:ℝ) = 1 - (p:ℝ) := by exact_mod_cast (eq_sub_of_add_eq h)
  rw [hs]

#qsym_check_axioms plainEvidence
#qsym_check_axioms markedEvidence

-- Fix the source term before kernel conversion. Comparing two complete
-- normalized measures can otherwise unfold a concrete iterator before
-- the elaborator has matched the two callbacks.
theorem Evidence.atSource {a b : Option (D (D α))} {t : Option (D α)}
    (h : Evidence a b (bindValue a (some some)) t)
    (m : Option (D (D α))) (eq : m = a) :
    Evidence m b (bindValue m (some some)) t := eq.symm ▸ h

#qsym_check_axioms Evidence.atSource
#qsym_check_axioms bitFactors
#qsym_check_axioms Evidence.normalized
#qsym_check_axioms Evidence.mean
#qsym_check_axioms Evidence.error
#qsym_check_axioms Evidence.rawError
#qsym_check_axioms Evidence.integral
end QSym.Distribution.IndependentProduct.StagedRow
