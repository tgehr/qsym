import QSym.MixedSection
import QSym.DistributionBindObservation

/-! Pull deterministic return maps through a pair of draws. A projection
of the second sample may refer to the first sample. This argument is
about total terminal tests, and is independent of the final density. -/
noncomputable section
namespace QSym.Distribution.PairTransport
open Plane MeasureTheory Set Convolution GraphFibre

def From (d : Option (D ℝ)) (p φ : ℝ → ℝ) : Prop :=
  ∀ t : ℝ → ℝ, (d.bind fun a => integrate a (fun x => some (t x))) =
    partialIntegral volume (fun x => some (p x * t (φ x)))

variable {u : ℝ → Option ℝ} {p q φ : ℝ → ℝ} {d : Option (D ℝ)}

theorem draw (hp : ∀ x, u x = some (p x)) :
    From (weightValue (some u) lebesgueValue) p id := by
  rw [weight_law hp]
  exact fun _ => rfl

theorem shift (m v c : ℝ) (hv : 0 < v)
    (hp : ∀ x, u x = some (Gaussian.pdf (m+c) v x)) :
    From (weightValue (some u) lebesgueValue) (Gaussian.pdf m v) (fun x => x+c) := by
  rw [weight_law hp]
  intro t
  have H := Gaussian.Affine.change_axis m c hv one_ne_zero (fun y => some (t y))
  norm_num at H
  exact H.symm

theorem From.bind {k : ℝ → Option (D ℝ)} {t w : ℝ → ℝ} (hd : From d p φ)
    (hk : ∀ x, (k x).bind (fun a => integrate a (fun y => some (t y))) = some (w x)) :
    ((realBindValue d (some k)).bind fun a => integrate a (fun y => some (t y))) =
      partialIntegral volume (fun x => some (p x * w (φ x))) := by
  rw [realBind_total, ← hd w]
  cases d with
  | none => rfl
  | some a =>
    change (Distribution.bind a k).bind _ = _
    rw [integrate_bind]
    simp_rw [hk]
    rfl

theorem project {k : ℝ → Option (D ℝ)} (g : ℝ → ℝ) (hd : From d p φ)
    (hk : ∀ x, k x = some (.dirac (g x))) :
    From (realBindValue d (some k)) p (fun x => g (φ x)) := by
  intro t
  exact hd.bind (w:=t ∘ g) (by intro x; rw [hk]; rfl)

variable {out : D ℝ} {k : ℝ → ℝ → Option (D ℝ)}

theorem transport {row : ℝ → Option (D ℝ)} {ψ : ℝ → ℝ → ℝ} (g : ℝ → ℝ → ℝ)
    (iq : Integrable q)
    (hd : From d p φ) (hr : ∀ x, From (row x) q (ψ x))
    (hk : ∀ x y, k x y = some (.dirac (g x y)))
    (mg : ∀ x, Measurable (fun y => g x (ψ x y)))
    (h : Mixed.Section.Result (draws p q (fun x y => some (.dirac (g (φ x) (ψ (φ x) y))))) (some out)) :
    Mixed.Section.Result (realBindValue d (some fun x =>
      realBindValue (row x) (some (k x)))) (some out) := by
  have H : BoundedEq (realBindValue d (some fun x => realBindValue (row x) (some (k x))))
      (draws p q (fun x y => some (.dirac (g (φ x) (ψ (φ x) y))))) := by
    intro f hf hb
    let w (x : ℝ) := ∫ y, q y * f (g x (ψ x y))
    have hi (x : ℝ) :
        partialIntegral volume (fun y => some (q y * f (g x (ψ x y)))) = some (w x) :=
      partial_of_integrable (test iq (mg x) hf hb)
    refine (hd.bind (w:=w) ?_).trans ?_
    · intro x
      rw [(hr x).bind (w:=f ∘ g x) (by intro y; rw [hk]; rfl)]
      exact hi x
    · unfold draws
      rw [applyLaw]
      simp_rw [applyLaw]
      apply congrArg (partialIntegral volume)
      funext x
      change _ = Value.mul (some (p x)) (partialIntegral volume
        (fun y => some (q y * f (g (φ x) (ψ (φ x) y)))))
      rw [hi]
      rfl
  exact ⟨fun f hf hb => (H f hf hb).trans (h.1 f hf hb), H.mass.trans h.2⟩

theorem direct (ip : Integrable p) (iq : Integrable q)
    (hp : massValue (law p) = some 1) (hq : massValue (law q) = some 1)
    (h : Cell p q k univ out) :
    Mixed.Section.Result (draws p q k) (some out) := by
  refine ⟨forward ip iq h, Plane.mass hp hq ?_⟩
  obtain ⟨g,_,hg,_⟩ := h
  exact fun x y => ⟨_, hg x y trivial⟩

theorem reverse (ip : Integrable p) (iq : Integrable q)
    (hp : massValue (law p) = some 1) (hq : massValue (law q) = some 1)
    (h : Cell q p (fun x y => k y x) univ out) :
    Mixed.Section.Result (draws p q k) (some out) := by
  refine ⟨backward iq ip h, Plane.mass hp hq ?_⟩
  obtain ⟨g,_,hg,_⟩ := h
  exact fun x y => ⟨_, hg y x trivial⟩

open scoped QSym.Readable
macro "qsym_row_point" : tactic => `(tactic| (
  norm_num [Functions.castQR, Functions.castZQ, Functions.castNZ,
    Function1.apply, Function2.apply, Functions.powRN, Value.mul, Value.add] <;> ring
  all_goals simp
))

#qsym_check_axioms transport
end QSym.Distribution.PairTransport
