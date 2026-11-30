import QSym.DistributionAtomicKernelRules
import QSym.DistributionMixture

/-! Compositional equivalence of atomic approximants. Reification reads the
models presented at each stage, including their visited outcomes. -/
noncomputable section
namespace QSym.Distribution.Atomic
open scoped ENNReal

def PresentsValue (v : Option (D α)) (m : Model α) := ∃ d, v = some d ∧ Presents d m

def SameModels (u v : Option (D α)) := ∀ m, PresentsValue u m ↔ PresentsValue v m

theorem SameModels.refl (v : Option (D α)) : SameModels v v := fun _ => Iff.rfl

theorem SameModels.trans {a b c : Option (D α)} (ab : SameModels a b) (bc : SameModels b c) :
    SameModels a c := fun m => (ab m).trans (bc m)

private theorem value_add_models (u v : Option (D α)) (m : Model α) :
    PresentsValue (addValue u v) m ↔ ∃ a b, PresentsValue u a ∧ PresentsValue v b ∧ sumModel a b = m := by
  cases u with
  | none => simp [PresentsValue, add_none_left]
  | some d =>
    cases v with
    | none => simp [PresentsValue, add_none_right]
    | some e =>
      change PresentsValue (some (.add d e)) m ↔ _
      simp only [PresentsValue, Option.some.injEq, exists_eq_left']
      constructor
      · rcases m with ⟨w, live⟩
        rintro ⟨rep, visits⟩
        cases rep with
        | add hl hr =>
          exact ⟨(_, visited d), (_, visited e), ⟨hl, rfl⟩, ⟨hr, rfl⟩,
            Prod.ext rfl ((visited_add _ _).symm.trans visits)⟩
      · rintro ⟨a, b, ha, hb, rfl⟩; exact presents_sum ha hb

private theorem value_scale_models (q : Option ℝ) (u : Option (D α)) (m : Model α) :
    PresentsValue (scaleValue q u) m ↔ ∃ r a, q = some r ∧ 0 ≤ r ∧ PresentsValue u a ∧ scaleModel (ENNReal.ofReal r) a = m := by
  cases q with
  | none => simp [PresentsValue, scaleValue]
  | some r =>
    cases u with
    | none => simp [PresentsValue, scale_none_right]
    | some d =>
      change PresentsValue (some (.scale r d)) m ↔ _
      simp only [PresentsValue, Option.some.injEq, exists_eq_left']
      constructor
      · rcases m with ⟨w, live⟩
        rintro ⟨rep, visits⟩
        cases rep with
        | scale hr hd =>
          exact ⟨r, (_, visited d), rfl, hr, ⟨hd, rfl⟩, Prod.ext rfl ((visited_scale _ _).symm.trans visits)⟩
      · rintro ⟨_, a, rfl, hr, hd, rfl⟩; exact presents_scale hd hr

theorem SameModels.add {u v x y : Option (D α)} (hu : SameModels u v) (hx : SameModels x y) :
    SameModels (addValue u x) (addValue v y) := by
  intro m
  rw [value_add_models, value_add_models]
  exact exists_congr fun a => exists_congr fun b => and_congr (hu a) (and_congr (hx b) Iff.rfl)

theorem SameModels.scale (q : Option ℝ) {u v : Option (D α)} (h : SameModels u v) :
    SameModels (scaleValue q u) (scaleValue q v) := by
  intro m
  rw [value_scale_models, value_scale_models]
  exact exists_congr fun _ => exists_congr fun a => and_congr Iff.rfl (and_congr Iff.rfl (and_congr (h a) Iff.rfl))

theorem SameModels.add_comm (u v : Option (D α)) : SameModels (addValue u v) (addValue v u) := by
  intro m
  have commute (a b : Model α) : sumModel a b = sumModel b a :=
    Prod.ext (funext fun _ => _root_.add_comm _ _) (Set.union_comm _ _)
  rw [value_add_models, value_add_models]
  constructor <;> rintro ⟨a,b,ha,hb,rfl⟩ <;> exact ⟨b,a,hb,ha,commute b a⟩

theorem SameModels.unit_scale (v : Option (D α)) : SameModels v (scaleValue (some 1) v) := by
  intro m
  rw [value_scale_models]
  have unit (a : Model α) : scaleModel (ENNReal.ofReal 1) a = a := by
    exact Prod.ext (funext fun _ => by simp [scaleModel]) rfl
  constructor
  · intro h; exact ⟨1, m, rfl, zero_le_one, h, unit m⟩
  · rintro ⟨r, a, eq, _, ha, rfl⟩; cases Option.some.inj eq; rwa [unit]

/-- A common scale distributes over a sum of two approximants. A missing or
negative factor leaves no model on either side. -/
theorem SameModels.scale_add (q : Option ℝ) (u v : Option (D α)) :
    SameModels (scaleValue q (addValue u v)) (addValue (scaleValue q u) (scaleValue q v)) := by
  intro m
  rw [value_scale_models, value_add_models]
  constructor
  · rintro ⟨r, s, rfl, hr, hs, rfl⟩
    rw [value_add_models] at hs
    obtain ⟨a, b, ha, hb, rfl⟩ := hs
    refine ⟨scaleModel (ENNReal.ofReal r) a, scaleModel (ENNReal.ofReal r) b, ?_, ?_, ?_⟩
    · rw [value_scale_models]; exact ⟨r, a, rfl, hr, ha, rfl⟩
    · rw [value_scale_models]; exact ⟨r, b, rfl, hr, hb, rfl⟩
    · exact Prod.ext (funext fun _ => (mul_add _ _ _).symm) rfl
  · rintro ⟨a', b', ha', hb', rfl⟩
    rw [value_scale_models] at ha' hb'
    obtain ⟨r, a, hq, hr, ha, rfl⟩ := ha'
    obtain ⟨r', b, hq', _, hb, rfl⟩ := hb'
    subst hq
    cases Option.some.inj hq'
    refine ⟨r, sumModel a b, rfl, hr, ?_, ?_⟩
    · rw [value_add_models]; exact ⟨a, b, ha, hb, rfl⟩
    · exact Prod.ext (funext fun _ => mul_add _ _ _) rfl

/-- Only the reachable states must present the same models at corresponding
rounds. A missing or unrepresentable stage on either side is preserved. -/
theorem kernelValueAt_same_models_on (left right : (ι → Option (D α)) → ι → Option (D α)) (live : Set ι)
    (rows : ∀ k l, (∀ a ∈ live, SameModels (k a) (l a)) → ∀ a ∈ live, SameModels (left k a) (right l a))
    {x : ι} (hx : x ∈ live) : kernelValueAt left x = kernelValueAt right x := by
  have stages (n : ℕ) : ∀ a ∈ live, SameModels (iterateKernel left n a) (iterateKernel right n a) := by
    induction n with
    | zero => exact fun _ _ => SameModels.refl _
    | succ n ih => exact rows _ _ ih
  apply limitValue_congr_chains
  intro s
  exact and_congr_right (fun _ => forall_congr' (fun n => stages n x hx (s n)))

end QSym.Distribution.Atomic
