import QSym.CylinderLaw
import QSym.NormalData

/-!
Rows of numbers that programs of bounded draws return. The law that is shown
draws some of the entries one after the other, with a joint density in the
last of these draws. The others are affine expressions in them.
-/
noncomputable section
namespace QSym.Distribution.Cylinder
open MeasureTheory RealTerm

/-- The first `n` numbers in a row. -/
def entries : (n : ℕ) → (ℕ → ℝ) → Fin n → ℝ
  | 0, _ => ![]
  | n + 1, x => Matrix.vecCons (x 0) (entries n fun i => x (i + 1))

theorem entries_apply : ∀ {n : ℕ} (x : ℕ → ℝ) (i : Fin n), entries n x i = x i
  | n + 1, x, i => by
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · exact entries_apply (fun i => x (i + 1)) j

def row (n : ℕ) (_ : Label) (x : ℕ → ℝ) : Fin n → ℝ := entries n x

theorem row_measurable (n : ℕ) (v : Label) : Measurable (row n v) :=
  measurable_pi_iff.2 fun i => by simp only [row, entries_apply]; exact measurable_pi_apply _

namespace Obs
variable {β : Type} {t : β → Option ℝ} {F : Label → (ℕ → ℝ) → ℝ} {xs : List ℝ}

/-- A draw with a density, as it is shown. -/
theorem law {g : ℝ → ℝ} {t : ℝ → Option ℝ} {W : Piece} {e : Program} (hg : ∀ x, g x = W.shown (x :: xs)) (h : ∀ x, t x = e.test F (x :: xs)) :
    Obs (Convolution.law g) t ((Program.draw W e).test F xs) :=
  congrArg (partialIntegral volume) (funext fun x => congrArg₂ Value.mul (congrArg some ((hg x).trans (W.shown_eq _))) (h x))

/-- The mass of the failures beside a law. -/
theorem failing {d : Option (D β)} {t : D β → Option ℝ} {p : ℝ} {P : Term} {e : Program} (hp : p = P.denote xs) (h : Obs d (fun a => t (.dirac a)) (e.test F xs))
    (h0 : t .zero = some (F [] (numbers [] xs))) : Obs (withFailure d p) t ((Program.add e (.scale (.term P) (.point [] []))).test F xs) := by
  show ((addValue _ _).bind _) = _
  rw [integrate_addValue]
  exact congrArg₂ Value.add ((MixtureObservation.bind_test _ _ _).trans h) (congrArg₂ Value.mul (congrArg some hp) h0)
end Obs

section
variable {α : Type} [MeasurableSpace α] {make : Label → (ℕ → ℝ) → α} {e e' : Program} {p : Plan}

private theorem image_tame (hm : ∀ v, Measurable (make v)) {f : α → ℝ} (hf : Measurable f) (hb : ∃ C, ∀ x, ‖f x‖ ≤ C) : Tame fun v x => f (make v x) :=
  ⟨fun v => hf.comp (hm v), fun _ _ => hb.imp fun _ h _ _ => h _⟩

private theorem flagged_image_tame (hm : ∀ v, Measurable (make v)) {f : D α → ℝ} (hf : Measurable fun x => f (.dirac x)) (hb : ∃ C, ∀ x, ‖f (.dirac x)‖ ≤ C) :
    Tame fun v x => f (flagged make v x) where
  measurable v := by
    cases v with
    | nil => exact (measurable_const : Measurable fun _ : ℕ → ℝ => f .zero)
    | cons a v => exact hf.comp (hm _)
  bounded v R := by
    cases v with
    | nil => exact ⟨|f .zero|, fun _ _ => le_rfl⟩
    | cons a v => exact hb.imp fun _ h x _ => h _

theorem image_report {d s : Option (D α)} (hm : ∀ v, Measurable (make v)) (hd : Reads make d e []) (hs : Reads make s e' []) (h : p.same e e' = true) (Ts : List (Tree Term))
    (hw : whole e' p.q (trees Ts) = true) : ImageNormalized d s := by
  obtain ⟨z, hz, hd, ht⟩ := alike_normalized hd hs h hw
  exact ⟨z, hz, hd, fun f hf hb => ht f (image_tame hm hf hb)⟩

theorem image_raw {d s : Option (D α)} (hm : ∀ v, Measurable (make v)) (hd : Reads make d e []) (hs : Reads make s e' []) (h : p.same e e' = true) (hq : p.q = 1) : ImageEq d s :=
  fun f hf hb => alike_equal hd hs (Plan.plain hq h) f (image_tame hm hf hb)

theorem marked_image_report {d s : Option (D (D α))} (hm : ∀ v, Measurable (make v)) (hd : Reads (flagged make) d e []) (hs : Reads (flagged make) s e' [])
    (h : p.same e e' = true) (Ts : List (Tree Term)) (hw : whole e' p.q (trees Ts) = true) : MarkedImageNormalized d s := by
  obtain ⟨z, hz, hd, ht⟩ := alike_normalized hd hs h hw
  exact ⟨z, hz, hd, fun f hf hb => ht f (flagged_image_tame hm hf hb)⟩

theorem marked_image_raw {d s : Option (D (D α))} (hm : ∀ v, Measurable (make v)) (hd : Reads (flagged make) d e []) (hs : Reads (flagged make) s e' [])
    (h : p.same e e' = true) (hq : p.q = 1) : MarkedImageEq d s :=
  fun f hf hb => alike_equal hd hs (Plan.plain hq h) f (flagged_image_tame hm hf hb)
end

/-! The means of the entries. -/

section
variable {n : ℕ} {e e' : Program} {p : Plan}

/-- All entries have these means. -/
def averages (e' : Program) (q : ℚ) (keep : Label → Bool) (Ts : List (Tree Poly)) : ℕ → List Term → Bool
  | _, [] => true
  | i, v :: vs => average e' q keep i Ts Ts v && averages e' q keep Ts (i + 1) vs
def integrals (e' : Program) (keep : Label → Bool) (Ts : List (Tree Poly)) : ℕ → List Term → Bool
  | _, [] => true
  | i, v :: vs => integral e' keep i Ts v && integrals e' keep Ts (i + 1) vs

private theorem averages_get {q : ℚ} {keep : Label → Bool} {Ts : List (Tree Poly)} : ∀ {vs : List Term} {j : ℕ}, averages e' q keep Ts j vs = true →
    ∀ i < vs.length, average e' q keep (j + i) Ts Ts (vs.getD i .zero) = true
  | [], _, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | v :: vs, j, h, i, hi => by
    obtain ⟨a, b⟩ := Bool.and_eq_true_iff.1 h
    cases i with
    | zero => exact a
    | succ i => rw [← Nat.succ_add_eq_add_succ]; exact averages_get b i (Nat.lt_of_succ_lt_succ hi)
private theorem integrals_get {keep : Label → Bool} {Ts : List (Tree Poly)} : ∀ {vs : List Term} {j : ℕ}, integrals e' keep Ts j vs = true →
    ∀ i < vs.length, integral e' keep (j + i) Ts (vs.getD i .zero) = true
  | [], _, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | v :: vs, j, h, i, hi => by
    obtain ⟨a, b⟩ := Bool.and_eq_true_iff.1 h
    cases i with
    | zero => exact a
    | succ i => rw [← Nat.succ_add_eq_add_succ]; exact integrals_get b i (Nat.lt_of_succ_lt_succ hi)

/-- These numbers as a row. -/
def values (n : ℕ) (vs : List Term) : Fin n → ℝ := entries n (numbers vs [])

theorem means {d : Option (D (Fin n → ℝ))} (hd : Reads (row n) d e []) (h : p.same e e' = true) (Ts : List (Tree Term)) (vs : List Term)
    (ha : (decide (vs.length = n) && averages e' p.q everyone (trees Ts) 0 vs) = true) (i : Fin n) : ConditionalMean d (fun x => x i) (values n vs i) := by
  rw [Bool.and_eq_true, decide_eq_true_eq] at ha
  have a := averages_get ha.2 i (ha.1 ▸ i.2)
  rw [Nat.zero_add] at a
  rw [values, entries_apply]
  exact average_spec hd h a (fun _ _ => rfl) fun _ x => congrArg some (entries_apply x i)

theorem moments {d : Option (D (Fin n → ℝ))} (hd : Reads (row n) d e []) (h : p.same e e' = true) (Ts : List (Tree Term)) (vs : List Term)
    (ha : (decide (p.q = 1) && decide (vs.length = n) && integrals e' everyone (trees Ts) 0 vs) = true) (i : Fin n) : RawIntegral d (fun x => x i) (values n vs i) := by
  rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at ha
  have a := integrals_get ha.2 i (ha.1.2 ▸ i.2)
  rw [Nat.zero_add] at a
  rw [values, entries_apply]
  exact integral_spec hd (Plan.plain ha.1.1 h) a fun _ x => congrArg some (entries_apply x i)

private theorem success_rows (d : Option (D (D (Fin n → ℝ)))) (f : (Fin n → ℝ) → ℝ) : ((bindValue d (some some)).bind fun a => integrate a fun x => some (f x)) =
    d.bind fun a => integrate a fun b => integrate b fun x => some (f x) := MixtureObservation.bind_test d some _

theorem marked_means {d : Option (D (D (Fin n → ℝ)))} (hd : Reads (flagged (row n)) d e []) (h : p.same e e' = true) (Ts : List (Tree Term)) (vs : List Term)
    (ha : (decide (vs.length = n) && averages e' p.q succeeds (trees Ts) 0 vs) = true) (i : Fin n) :
    ConditionalMean (bindValue d (some some)) (fun x => x i) (values n vs i) := by
  rw [Bool.and_eq_true, decide_eq_true_eq] at ha
  have a := averages_get ha.2 i (ha.1 ▸ i.2)
  rw [Nat.zero_add] at a
  rw [values, entries_apply]
  obtain ⟨z, hz, h1, h2⟩ := average_spec hd h a (t := fun b => integrate b fun _ => some 1) (t' := fun b => integrate b fun x => some (x i))
    (fun v x => by cases v <;> rfl) (fun v x => by cases v; rfl; exact congrArg some (entries_apply x i))
  exact ⟨z, hz, (success_rows d fun _ => 1).trans h1, (success_rows d fun x => x i).trans h2⟩

theorem marked_moments {d : Option (D (D (Fin n → ℝ)))} (hd : Reads (flagged (row n)) d e []) (h : p.same e e' = true) (Ts : List (Tree Term)) (vs : List Term)
    (ha : (decide (p.q = 1) && decide (vs.length = n) && integrals e' succeeds (trees Ts) 0 vs) = true) (i : Fin n) :
    RawIntegral (bindValue d (some some)) (fun x => x i) (values n vs i) := by
  rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at ha
  have a := integrals_get ha.2 i (ha.1.2 ▸ i.2)
  rw [Nat.zero_add] at a
  rw [values, entries_apply]
  exact (success_rows d fun x => x i).trans (integral_spec hd (Plan.plain ha.1.1 h) a fun v x => by cases v; rfl; exact congrArg some (entries_apply x i))
end
#qsym_check_axioms image_report
#qsym_check_axioms image_raw
#qsym_check_axioms marked_image_report
#qsym_check_axioms marked_image_raw
#qsym_check_axioms means
#qsym_check_axioms moments
#qsym_check_axioms marked_means
#qsym_check_axioms marked_moments

end QSym.Distribution.Cylinder
