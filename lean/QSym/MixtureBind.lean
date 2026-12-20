import QSym.MixtureSpline
import QSym.LinearTests

/-! Finite sums and constant factors can occur under a chain of real binds.
An unexamined row need not itself admit a total observation. First establish
a refinement through the chain, then use the existence of the summands to
obtain equality on each score needed by the walk. -/
noncomputable section
namespace QSym.Distribution
open MeasureTheory

/-- Filling in values of a partial test preserves each existing integral. -/
theorem integrate_test_refines (d : D α) {f g : α → Option ℝ}
    (h : ∀ x, Value.Refines (f x) (g x)) :
    Value.Refines (integrate d f) (integrate d g) := by
  have cont {u v : ℝ → Option ℝ} (e : ∀ x, Value.Refines (u x) (v x)) :
      Value.Refines (partialIntegral volume u) (partialIntegral volume v) := by
    intro z hz
    have hu := ((partialIntegral_defined_iff volume u).mp ⟨z,hz⟩).1
    rw [← funext (fun x => (e x).eq_of_defined (hu x)),hz]
  induction d with
  | invalid | zero => exact Value.refines_refl _
  | dirac x => exact h x
  | add a b ih jh => exact Value.refines_add ih jh
  | scale r d ih => exact Value.refines_mul (Value.refines_refl _) ih
  | integral k ih => exact cont ih
  | density w v =>
    apply cont
    exact fun x => Value.refines_mul (Value.refines_refl _) (Value.refines_bind (Value.refines_refl _) h)
  | sum k ih =>
    intro z hz
    rw [integrate] at hz ⊢
    have hu (i : ℤ) : Value.Defined (integrate (k i) f) := by
      unfold partialSum at hz
      split at hz
      · rename_i hs
        exact Option.isSome_iff_exists.mp (hs.1 i)
      · contradiction
    rw [← funext (fun i => (ih i).eq_of_defined (hu i)),hz]

/-- A scalar of zero may be taken outside an integral already known to
exist. This follows from the sum of a test and its negative. -/
theorem integrate_scale_test_defined (d : D α) (c : ℝ) (f : α → Option ℝ)
    (h : Value.Defined (integrate d f)) :
    integrate d (fun x => Value.mul (some c) (f x)) = Value.mul (some c) (integrate d f) := by
  by_cases hc : c ≠ 0
  · exact integrate_scale_test d c hc f
  push_neg at hc
  subst c
  have e := integrate_scale_test d (-1) (by norm_num) f
  have hn : Value.Defined (integrate d (fun x => Value.mul (some (-1)) (f x))) := by
    rw [e, Value.defined_mul]
    exact ⟨⟨_,rfl⟩,h⟩
  have t := integrate_test_add d f _ h hn
  have cancel (v : Option ℝ) : Value.add v (Value.mul (some (-1)) v) = Value.mul (some 0) v := by
    cases v <;> simp [Value.add,Value.mul]
  simpa only [e,cancel] using t

namespace Uniform.Spline
open GraphFibre

private theorem row (d : Option (D ℝ)) (k : ℝ → Option (D ℝ)) (f : ℝ → ℝ) :
    Tree.observe (realBindValue d (some k)) f =
      d.bind (fun m => integrate m (fun x => Tree.observe (k x) f)) := by
  unfold Tree.observe
  rw [realBind_total]
  cases d with
  | none => rfl
  | some d => exact integrate_bind d k _

def Joined (p q u : Option (D ℝ)) :=
  ∀ f, Value.Refines (Value.add (Tree.observe q f) (Tree.observe u f)) (Tree.observe p f)

def Factored (p : Option (D ℝ)) (r : ℝ) (q : Option (D ℝ)) :=
  ∀ f, Value.Refines (Value.mul (some r) (Tree.observe q f)) (Tree.observe p f)

variable {d p q u : Option (D ℝ)} {k g v : ℝ → Option (D ℝ)}
  {t : Option ℝ} {r x : ℝ} {a b : Exit}

theorem Joined.direct : Joined (addValue p q) p q := by
  intro f
  unfold Tree.observe
  rw [integrate_addValue]
  exact Value.refines_refl _

theorem Joined.input : Joined (realBindValue (addValue p q) (some k))
    (realBindValue p (some k)) (realBindValue q (some k)) := by
  intro f
  rw [row,row,row,integrate_addValue]
  exact Value.refines_refl _

theorem Joined.bind (h : ∀ y, Joined (k y) (g y) (v y)) :
    Joined (realBindValue d (some k)) (realBindValue d (some g)) (realBindValue d (some v)) := by
  intro f
  rw [row,row,row]
  cases d with
  | none => exact Value.refines_refl _
  | some d =>
    simp only [Option.some_bind]
    intro z hz
    obtain ⟨hg,hv⟩ := (Value.defined_add _ _).mp ⟨z,hz⟩
    rw [← integrate_test_add d _ _ hg hv] at hz
    exact integrate_test_refines d (fun y => h y f) z hz

theorem Factored.direct (ht : t = some r) : Factored (scaleValue t p) r p := by
  intro f
  unfold Tree.observe
  rw [ht,integrate_scaleValue]
  exact Value.refines_refl _

theorem Factored.input (ht : t = some r) :
    Factored (realBindValue (scaleValue t p) (some k)) r (realBindValue p (some k)) := by
  intro f
  rw [row,row,ht,integrate_scaleValue]
  exact Value.refines_refl _

theorem Factored.bind (h : ∀ y, Factored (k y) r (g y)) :
    Factored (realBindValue d (some k)) r (realBindValue d (some g)) := by
  intro f
  rw [row,row]
  cases d with
  | none => exact Value.refines_refl _
  | some d =>
    simp only [Option.some_bind]
    intro z hz
    have hg := ((Value.defined_mul _ _).mp ⟨z,hz⟩).2
    rw [← integrate_scale_test_defined d _ _ hg] at hz
    exact integrate_test_refines d (fun y => h y f) z hz

theorem Stop.join (h : Joined p q u) (ha : a.good) (hb : b.good)
    (hq : Stop q x a) (hu : Stop u x b) : Stop p x (.add a b) := by
  intro f hf
  have e := h f
  rw [hq f hf,hu f hf] at e
  refine (e.eq_of_defined ((Value.defined_add _ _).mpr
      ⟨Exit.defined (w := (0,1)) zero_lt_one ha hf _ _ _,
       Exit.defined (w := (0,1)) zero_lt_one hb hf _ _ _⟩)).symm.trans ?_
  simp only [Exit.run,Exit.fold,Tree.observe,integrate_addValue]

theorem Stop.factor (h : Factored p r q) (ha : a.good) (hq : Stop q x a) :
    Stop p x (.scale r a) := by
  intro f hf
  have e := h f
  rw [hq f hf] at e
  refine (e.eq_of_defined ((Value.defined_mul _ _).mpr
      ⟨⟨_,rfl⟩,Exit.defined (w := (0,1)) zero_lt_one ha hf _ _ _⟩)).symm.trans ?_
  simp only [Exit.run,Exit.fold,Tree.observe,integrate_scaleValue]

namespace Mixture

/-- These reports have no residual parameter integrals. Their bounded
observations exist on each branch, even for signed coefficients. -/
@[simp] def collapsed : Mixture → Prop
  | .walk .. | .point .. => True
  | .add a b => collapsed a ∧ collapsed b
  | .scale _ a => collapsed a
  | .draw .. => False

theorem bounded_defined {s : Mixture} (h : s.good ∧ s.collapsed)
    {f : ℝ → ℝ} (hf : Measurable f) (hb : ∃ C, ∀ x, ‖f x‖ ≤ C) :
    Value.Defined (Tree.observe s.law f) := by
  induction s with
  | walk n x m w a =>
    rw [law, ← show Tree.observe (a.run n x m w) f = Tree.observe (a.model n x m w) f
      from Exit.report h.1.1 h.1.2 n x m f hf hb]
    exact Exit.defined h.1.1 h.1.2 (Or.inl ⟨hf,hb⟩) n x m
  | point x a =>
    rw [law, ← show Tree.observe (a.run 0 x 1 (0,1)) f = Tree.observe (a.model 0 x 1 (0,1)) f
      from Exit.report (w := (0,1)) zero_lt_one h.1 0 x 1 f hf hb]
    exact Exit.defined (w := (0,1)) zero_lt_one h.1 (Or.inl ⟨hf,hb⟩) 0 x 1
  | add a b ih jh =>
    rw [law,Tree.observe,integrate_addValue,Value.defined_add]
    exact ⟨ih ⟨h.1.1,h.2.1⟩,jh ⟨h.1.2,h.2.2⟩⟩
  | scale r a ih =>
    rw [law,Tree.observe,integrate_scaleValue,Value.defined_mul]
    exact ⟨⟨_,rfl⟩,ih ⟨h.1,h.2⟩⟩
  | draw => exact False.elim h.2

theorem Model.join {s t : Mixture} (h : Joined p q u)
    (hs : s.good ∧ s.collapsed) (ht : t.good ∧ t.collapsed) (hq : Model q s) (hu : Model u t) :
    Model p (.add s t) := by
  constructor
  · intro f hf hb
    have e := h f
    unfold Tree.observe at e
    rw [hq.1 f hf hb,hu.1 f hf hb] at e
    rw [law,integrate_addValue]
    exact (e.eq_of_defined ((Value.defined_add _ _).mpr
      ⟨bounded_defined hs hf hb,bounded_defined ht hf hb⟩)).symm
  · have e := h id
    rw [hq.2,hu.2] at e
    exact e _ rfl

theorem Model.factor {s : Mixture} (h : Factored p r q)
    (hs : s.good ∧ s.collapsed) (hq : Model q s) : Model p (.scale r s) := by
  constructor
  · intro f hf hb
    have e := h f
    unfold Tree.observe at e
    rw [hq.1 f hf hb] at e
    rw [law,integrate_scaleValue]
    exact (e.eq_of_defined ((Value.defined_mul _ _).mpr
      ⟨⟨_,rfl⟩,bounded_defined hs hf hb⟩)).symm
  · have e := h id
    rw [hq.2] at e
    exact e _ rfl
end Mixture

#qsym_check_axioms Mixture.Model.join
#qsym_check_axioms Mixture.Model.factor

#qsym_check_axioms Joined.bind
#qsym_check_axioms Factored.bind
#qsym_check_axioms Stop.join
#qsym_check_axioms Stop.factor

macro "qsym_joined" : tactic => `(tactic| (
  repeat' first
    | with_reducible apply Joined.direct
    | with_reducible apply Joined.input
    | (with_reducible apply Joined.bind; intro)
))

macro "qsym_factored" : tactic => `(tactic| (
  repeat' first
    | with_reducible apply Factored.direct
    | with_reducible apply Factored.input
    | (with_reducible apply Factored.bind; intro)
  norm_num [Functions.castNZ, Functions.castZQ, Functions.castQR, Function1.apply]
))

macro "qsym_mix_bind_add" : tactic => `(tactic| (
  first | apply Stop.join | apply Mixture.Model.join
  · qsym_joined
  · qsym_mix_valid
  · qsym_mix_valid
))

macro "qsym_mix_bind_scale" : tactic => `(tactic| (
  first | apply Stop.factor | apply Mixture.Model.factor
  · qsym_factored
  · qsym_mix_valid
))
end Uniform.Spline
end QSym.Distribution
