import QSym.Batch
import QSym.TrialPath
import QSym.WalkChoice

/-! Move a guard from a whole computation to the value consumed by its
continuation. A skipped computation returns the fallback immediately.
Sampling it unconditionally is justified by a discard law on all partial
probes, including probes undefined at the fallback. -/
noncomputable section
namespace QSym.WalkGate
open Distribution Distribution.Atomic GeometricBind
open GeometricScope (rate)

variable {σ τ α : Type}

theorem lift (active : Bool) (fallback : σ) (d : C σ) (k : σ → C α) (g : C α)
    (mask : σ → σ) (hm : ∀ y, mask y = if active then y else fallback)
    (drop : ∀ z : C α, Same (bindValue d (some fun _ => z)) z)
    (h : Same (bindValue d (some fun y => k (mask y))) g) :
    Same (bindValue (if active then d else some (.dirac fallback)) (some k)) g := by
  have m : mask = fun y => if active then y else fallback := funext hm
  subst mask
  cases active with
  | true => exact h
  | false =>
    intro t
    rw [probe_bind]
    exact (drop (k fallback) t).symm.trans (h t)

theorem nat (i : ℕ) : ∀ y : ℕ, TrialPath.select i y 0 = if decide (i ≠ 0) then y else 0 := by
  simp [TrialPath.select]

theorem unit (i : ℕ) : ∀ y : Unit, () = if decide (i ≠ 0) then y else () := by
  intro y
  rfl

theorem pair {active : Bool} {a : σ} {b : τ} {m : σ → σ} {n : τ → τ}
    (h : ∀ x, m x = if active then x else a) (k : ∀ y, n y = if active then y else b) :
    ∀ z : σ × τ, (m z.1, n z.2) = if active then z else (a,b) := by
  intro z
  rw [h,k]
  cases active <;> rfl

/-- Dropping every bit gives the empty batch. Both branches are retained
until they have been shown to yield the same partial probe. -/
private theorem empty (ps : List ℚ) (test : Batch.Bits [] → Option ℝ) :
    Batch.eval ps (fun _ => test ()) = Batch.eval [] test := by
  induction ps with
  | nil => rfl
  | cons p ps ih => exact (Batch.avg_diag p (Batch.eval ps (fun _ => test ()))).trans ih

theorem dropBatch (q : ℚ) (ps : List ℚ) (hq : 0 ≤ q ∧ q < 1) (hp : Batch.Good ps)
    (f : Batch.Bits ps → σ → σ) (x : σ) (z : C α) :
    Same (bindValue (Batch.loop q ps f x) (some fun _ => z)) z :=
  (Batch.projectMap q ps [] (fun _ => ()) (empty ps) hq hp f x
    (fun _ => ()) (fun _ _ => ()) (fun _ _ => rfl) (fun _ => z)
    (fun _ _ => ()) rfl (fun _ _ _ _ => rfl) (fun _ _ => z)
    (fun _ _ _ _ => Same.refl z)).trans (draw_const q hq z)

theorem dropMask (q : ℚ) (ps : List ℚ) (hq : 0 ≤ q ∧ q < 1) (hp : Batch.Good ps)
    (plan : Mask.Plan ps) (f : Batch.Bits ps → σ → σ) (x : σ) (z : C α) :
    Same (bindValue (Mask.loop q ps plan f x) (some fun _ => z)) z :=
  ((Batch.masked q ps hq hp plan f x).bind (fun _ => Same.refl z)).trans
    (dropBatch q ps hq hp (fun b => f (Mask.force ps plan b)) x z)

/-- The zero- and one-draw loops are instances of the same batch law. -/
theorem dropLoop (q : ℚ) (hq : 0 ≤ q ∧ q < 1) (f : σ → σ) (x : σ) (z : C α) :
    Same (bindValue (loop q f x) (some fun _ => z)) z :=
  dropBatch q [] hq trivial (fun _ => f) x z

theorem dropTrial (q p : ℚ) (hq : 0 ≤ q ∧ q < 1) (hp : 0 ≤ p ∧ p ≤ 1)
    (f : Bool → σ → σ) (x : σ) (z : C α) :
    Same (bindValue (WalkTrials.loop q p f x) (some fun _ => z)) z :=
  dropBatch q [p] hq ⟨hp,trivial⟩ (fun b => f b.1) x z

theorem dropPrimitive (q : ℚ) (hq : 0 ≤ q ∧ q < 1) (z : C α) :
    Same (bindValue (GeometricPrimitive.success (GeometricPrimitive.primitive
      (some (1-(q:ℝ))))) (some fun _ => z)) z :=
  (GeometricPrimitive.compose q hq _ rfl (fun _ => z) (fun _ => z)
    (fun _ => Same.refl z)).trans (draw_const q hq z)

theorem dropCoin (a b : ℕ) (hb : 0 < b) (z : C α) :
    Same (bindValue (coin (rate a b)) (some fun _ => z)) z :=
  WalkChoice.discard a b hb (fun _ => z) z (fun _ => Same.refl z)

/-- Read a Boolean as a natural immediately after sampling. The false
fallback and the masked natural both give zero on the inactive arm. -/
theorem liftBit (i a b : ℕ) (hb : 0 < b) (k : ℕ → C α) (g : C α)
    (h : Same (bindValue (coin (rate a b)) (some fun y => k (TrialPath.select i y.toNat 0))) g) :
    Same (bindValue (if decide (i ≠ 0) then coin (rate a b) else some (.dirac false))
      (some fun y => k y.toNat)) g := by
  refine lift (decide (i ≠ 0)) false _ (fun y : Bool => k y.toNat) g
    (fun y => if decide (i ≠ 0) then y else false) (fun _ => rfl) (dropCoin a b hb) ?_
  simpa only [nat i, apply_ite Bool.toNat, Bool.toNat_false] using h

#qsym_check_axioms lift
#qsym_check_axioms nat
#qsym_check_axioms unit
#qsym_check_axioms pair
#qsym_check_axioms dropBatch
#qsym_check_axioms dropMask
#qsym_check_axioms dropLoop
#qsym_check_axioms dropTrial
#qsym_check_axioms dropPrimitive
#qsym_check_axioms dropCoin
#qsym_check_axioms liftBit
end QSym.WalkGate
