import QSym.DrawLoops
import QSym.OrbitInput
import QSym.AffinePrefix

/-! The steps of the reports on mixtures of uniform sums. Each names the
operation of the program that it is about by an equation, which holds by
definition. The conditions on numbers are computations. -/
noncomputable section
namespace QSym.Distribution.Uniform.Spline
open RealTerm (Term)
open GraphFibre

variable {p q u d : Option (D ℝ)} {k g v : ℝ → Option (D ℝ)} {t : Option ℝ} {r : ℝ} {a : Exit}

/-! Sums and factors below binds. -/

theorem Joined.sum (e : p = addValue q u) : Joined p q u := e ▸ Joined.direct
theorem Joined.source (e : p = realBindValue (addValue q u) (some k)) : Joined p (realBindValue q (some k)) (realBindValue u (some k)) :=
  e ▸ Joined.input
theorem Joined.under (e : p = realBindValue d (some k)) (h : ∀ y, Joined (k y) (g y) (v y)) :
    Joined p (realBindValue d (some g)) (realBindValue d (some v)) := e ▸ Joined.bind h
theorem Factored.scale (e : p = scaleValue t q) (ht : t = some r) : Factored p r q := e ▸ Factored.direct ht
theorem Factored.source (e : p = realBindValue (scaleValue t q) (some k)) (ht : t = some r) : Factored p r (realBindValue q (some k)) :=
  e ▸ Factored.input ht
theorem Factored.under (e : p = realBindValue d (some k)) (h : ∀ y, Factored (k y) r (g y)) : Factored p r (realBindValue d (some g)) :=
  e ▸ Factored.bind h

namespace Mixture
variable {m₁ m₂ : Mixture} {n : ℕ} {s : ℝ}

theorem Model.sum (e : p = addValue q u) (hq : Model q m₁) (hu : Model u m₂) : Model p (.add m₁ m₂) := e ▸ hq.add hu
theorem Model.scaled (e : p = scaleValue t q) (ht : t = some r) (hq : Model q m₁) : Model p (.scale r m₁) := e ▸ hq.scale ht

private theorem walk_affine (n : ℕ) (m : ℝ) (w : Box) (a : Exit) (x : ℝ) : Exit.score (terminalMean n x m w) a =
    Exit.score (terminalMean n 0 m w) a + (Exit.score (terminalMean n 1 m w) a - Exit.score (terminalMean n 0 m w) a) * x := by
  induction a with
  | leaf c d ws => simp only [Exit.score, terminalMean]; ring
  | add a b iha ihb => simp only [Exit.score]; rw [iha, ihb]; ring
  | scale r a ih => simp only [Exit.score]; rw [ih]; ring

section
variable {f : ℝ → Option ℝ}

/-- A loop that starts at a draw. -/
theorem Model.started (d : Input) (m : ℝ) (w : Box) (hp : p = realBindValue (weightValue (some f) lebesgueValue) (some k)) (hd : d.good)
    (hf : ∀ x, f x = some (d.density x)) (hk : ∀ y, Model (k y) (.walk n y m w a)) : Model p (.draw d fun y => .walk n y m w a) :=
  hp ▸ Model.draw hd hf (fun x => walk_affine n m w a x) hk

theorem Model.boxed (r w : Range) (hr : ascends r = true) (hw : ascends w = true) (ha : a.good)
    (hp : p = realBindValue (weightValue (some f) lebesgueValue) (some k))
    (hf : ∀ x, f x = some (Uniform.pdf (r.1.denote []) (r.2.denote []) x)) (hk : ∀ y, Model (k y) (.walk n y 1 (boxOf w) a)) :
    Model p (.drawBox (r.1.denote []) (r.2.denote []) n (boxOf w) a) :=
  hp ▸ Model.drawScaled (ascending hr) (ascending hw) ha hf hk

private theorem ends {l r q s : ℝ} (hq : q ≠ 0) (h : l < r) : min (q*l+s) (q*r+s) < max (q*l+s) (q*r+s) ∧
    (max (q*l+s) (q*r+s) - min (q*l+s) (q*r+s))⁻¹ = |q|⁻¹ * (r-l)⁻¹ ∧
    ∀ x, q*x+s ∈ Set.Icc (min (q*l+s) (q*r+s)) (max (q*l+s) (q*r+s)) ↔ x ∈ Set.Icc l r := by
  rcases lt_or_gt_of_ne hq with hq | hq
  · have h' : q * r + s < q * l + s := by nlinarith
    rw [min_eq_right h'.le, max_eq_left h'.le, abs_of_neg hq, ← mul_inv]
    refine ⟨h', by congr 1; ring, fun x => ?_⟩
    rw [Set.mem_Icc, Set.mem_Icc, add_le_add_iff_right, add_le_add_iff_right, mul_le_mul_left_of_neg hq, mul_le_mul_left_of_neg hq, and_comm]
  · have h' : q * l + s < q * r + s := by nlinarith
    rw [min_eq_left h'.le, max_eq_right h'.le, abs_of_pos hq, ← mul_inv]
    refine ⟨h', by congr 1; ring, fun x => ?_⟩
    rw [Set.mem_Icc, Set.mem_Icc, add_le_add_iff_right, add_le_add_iff_right, mul_le_mul_left hq, mul_le_mul_left hq]

theorem Model.shifted (r w : Range) (c : Term) (e m : ℝ) (hc : away c = true) (hr : ascends r = true) (hw : ascends w = true) (ha : a.good)
    (hp : p = realBindValue (weightValue (some f) lebesgueValue) (some k))
    (hf : ∀ x, f x = some (Uniform.pdf (r.1.denote []) (r.2.denote []) x))
    (hk : ∀ y, Model (k y) (.walk n (c.denote [] * y + e) m (boxOf w) a)) :
    Model p (.drawAffine (r.1.denote []) (r.2.denote []) n (c.denote []) e m (boxOf w) a) :=
  have h := ends (s := e) (not_zero hc) (ascending hr)
  hp ▸ Model.drawAffine (not_zero hc) h.1 h.2.1 h.2.2 (ascending hw) ha hf hk

theorem Model.circling (r : Range) (c e m d : ℝ) (hr : ascends r = true) (ha : a.good)
    (hp : p = realBindValue (weightValue (some f) lebesgueValue) (some k))
    (hf : ∀ x, f x = some (Uniform.pdf (r.1.denote []) (r.2.denote []) x))
    (hk : ∀ y, Model (k y) (.point (Spline.orbit n (c * y + e) m d) a)) :
    Model p (.drawOrbit (r.1.denote []) (r.2.denote []) n c e m d a) :=
  hp ▸ Model.drawOrbit (ascending hr) ha hf hk
end

/-! That the parts of a mixture are laws, and that they do not contain draws. -/

theorem good_add (h : m₁.good) (h' : m₂.good) : (Mixture.add m₁ m₂).good := ⟨h, h'⟩
theorem good_scale (h : m₁.good) : (Mixture.scale r m₁).good := h
theorem good_point (h : a.good) : (Mixture.point s a).good := h
theorem good_walk {n : ℕ} {s m : ℝ} (w : Range) (hw : ascends w = true) (ha : a.good) : (Mixture.walk n s m (boxOf w) a).good := ⟨ascending hw, ha⟩
theorem good_scaled {n : ℕ} {m : ℝ} (r w : Range) (hr : ascends r = true) (hw : ascends w = true) (ha : a.good) :
    (Mixture.drawScaled (r.1.denote []) (r.2.denote []) n m (boxOf w) a).good := ⟨ascending hw, Exit.good_prepend (p := boxOf r) (ascending hr) ha _⟩
theorem good_affine {n : ℕ} {e m : ℝ} (r w : Range) (c : Term) (hc : away c = true) (hr : ascends r = true) (hw : ascends w = true) (ha : a.good) :
    (Mixture.drawAffine (r.1.denote []) (r.2.denote []) n (c.denote []) e m (boxOf w) a).good :=
  ⟨ascending hw, Exit.good_prepend (p := (_, _)) (ends (s := e) (not_zero hc) (ascending hr)).1 ha _⟩
theorem good_orbit {n : ℕ} {c e m d : ℝ} (r : Range) (hr : ascends r = true) (ha : a.good) :
    (Mixture.drawOrbit (r.1.denote []) (r.2.denote []) n c e m d a).good := ⟨ascending hr, (Exit.good_pull a _ _).2 ha⟩
theorem good_draw {n : ℕ} {m : ℝ} (d : Input) (w : Range) (hd : d.good) (hw : ascends w = true) (ha : a.good) :
    (Mixture.draw d fun y => .walk n y m (boxOf w) a).good := ⟨hd, fun _ => ⟨ascending hw, ha⟩, fun _ => rfl⟩

theorem average (u : Mixture) (h : Model p u) (hg : u.good) (hw : u.weight = 1) : ConditionalMean p (fun x => x) u.mean := expected u h hg hw rfl

#qsym_check_axioms Model.started
#qsym_check_axioms Model.boxed
#qsym_check_axioms Model.shifted
#qsym_check_axioms Model.circling
#qsym_check_axioms average
end Mixture
end QSym.Distribution.Uniform.Spline
