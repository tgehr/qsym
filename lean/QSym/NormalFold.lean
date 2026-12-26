import QSym.NormalData
import QSym.GaussianFold
import QSym.KnownValue

/-! Terminal readouts of affine Gaussian programs.  Keep the readout in
the embedding so completion of squares only encounters affine returns. -/
noncomputable section
namespace QSym

theorem Known.abs_mul_right {x y : Option ℝ} {a b : ℝ}
    (hx : x = some |a|) (hy : y = some b) (hb : 0 < b) :
    Value.mul x y = some |a * b| := by rw [Known.mul hx hy, abs_mul, abs_of_pos hb]

theorem Known.abs_mul_left {x y : Option ℝ} {a b : ℝ}
    (hx : x = some a) (hy : y = some |b|) (ha : 0 < a) :
    Value.mul x y = some |a * b| := by rw [Known.mul hx hy, abs_mul, abs_of_pos ha]

namespace Distribution.Normal

/-- Use the scalar binding operator when the answer still has real type.
It agrees with ordinary binding on total tests, not on arbitrary partial ones. -/
def Program.realInto (g : (Fin 1 → ℝ) → ℝ) : Program → List ℝ → Option (D ℝ)
  | .bind d k, xs => GraphFibre.realBindValue (d.run xs) (some fun x => k.realInto g (x :: xs))
  | .add d e, xs => addValue (d.realInto g xs) (e.realInto g xs)
  | .scale w d, xs => scaleValue (some (w.at xs)) (d.realInto g xs)
  | p, xs => p.into g none xs

theorem Program.realInto_total (g : (Fin 1 → ℝ) → ℝ) (p : Program) (xs : List ℝ) :
    TotalEq (p.realInto g xs) (p.into g none xs) := by
  intro f
  induction p generalizing xs with
  | bind d k _ ih =>
    rw [realInto, into, GraphFibre.realBind_total, pairing, pairing]
    simp_rw [ih]
  | add d e hd he =>
    rw [realInto, into, integrate_addValue, integrate_addValue, hd, he]
  | scale w d hd =>
    rw [realInto, into, integrate_scaleValue, integrate_scaleValue, hd]
  | _ => rfl

def MixedReal (g : (Fin 1 → ℝ) → ℝ) (d : Option (D ℝ)) (ps : List Part) : Prop :=
  ∃ e, TotalEq d e ∧ Mixed g none e ps

theorem Program.mixed_real (g : (Fin 1 → ℝ) → ℝ) (xs : List ℝ) (p : Program) (ks : List Key)
    {ps : List Part} {d : Option (D ℝ)} (h : d = p.realInto g xs)
    (fit : p.fits 1 true false ks = true) (shown : Shown xs (p.constants [1]) ks ps) :
    MixedReal g d ps :=
  ⟨_, h.symm ▸ p.realInto_total g xs, Program.mixed_into g none xs p ks rfl fit shown⟩

end Distribution.Normal

namespace Distribution.Normal.Mixed
open Gaussian MeasureTheory

variable {α β : Type} {ps : List Part} {n : ℕ} {bad : Option β}

/-- An arbitrary terminal function is allowed before the family of tests
is chosen. No claim about measurability or integrability is needed here. -/
theorem readout {d : Option (D α)} {embed : (Fin n → ℝ) → α}
    (g : α → β) (h : Mixed embed none d ps) :
    Mixed (g ∘ embed) bad (ImageEq.image g d) ps := fun f G b hG _ => by
  have test : ((ImageEq.image g d).bind fun a => integrate a f) =
      d.bind fun a => integrate a fun x => f (g x) := by
    cases d with
    | none => rfl
    | some a => exact integrate_bind a _ f
  exact test.trans (h _ G b hG fun _ h => by cases h)

variable {v : ℝ} {d : Option (D β)}

private theorem fold_test (mark : ℝ → β) (hv : 0 < v)
    (h : Mixed (mark ∘ abs ∘ number) bad d ps)
    (agree : ∀ G b, value G b ps = value G b [⟨1, some ([0], [[v]])⟩])
    (f : β → ℝ) (hf : Measurable fun x => f (mark x)) (hb : ∃ C, ∀ x, ‖f (mark x)‖ ≤ C) :
    (d.bind fun a => integrate a fun x => some (f x)) =
      (Convolution.law (Fold.density v)).bind fun a => integrate a fun x => some (f (mark x)) :=
  (number_same (mark ∘ abs) h (readout (mark ∘ abs) (Drawn.mixed_bell (Drawn.bell (m := 0) hv)))
    agree f (hf.comp continuous_abs.measurable) ⟨hb.choose, fun x => hb.choose_spec |x|⟩).trans
    (Fold.folded hv _ hf hb)

theorem folded {d : Option (D ℝ)} (hv : 0 < v) (h : MixedReal (abs ∘ number) d ps)
    (agree : ∀ G b, value G b ps = value G b [⟨1, some ([0], [[v]])⟩]) :
    BoundedEq d (Convolution.law (Fold.density v)) :=
  fun f hf hb => (h.choose_spec.1 f).trans (fold_test id hv h.choose_spec.2 agree f hf hb)

theorem marked_folded {d : Option (D (D ℝ))} (hv : 0 < v)
    (h : Mixed (Presentation.dirac ∘ abs ∘ number) (some .zero) d ps)
    (agree : ∀ G b, value G b ps = value G b [⟨1, some ([0], [[v]])⟩]) :
    MarkedBoundedEq d (withFailure (Convolution.law (Fold.density v)) 0) := by
  intro f hf hb
  rw [Marks.with_failure_zero]
  exact fold_test Presentation.dirac hv h agree f hf hb

#qsym_check_axioms folded
#qsym_check_axioms marked_folded

end Distribution.Normal.Mixed
end QSym
