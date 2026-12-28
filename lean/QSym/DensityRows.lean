import QSym.UniformSpline
import QSym.DistributionWeightedAffine
import QSym.OpenValue

/-! Pointwise observations of independent real rows. A bounded-test identity
does not determine the density on a prescribed fibre. Keep the original rows
until the innermost affine chart has been evaluated, then integrate outward,
including points at either endpoint of an interval. -/

noncomputable section
namespace QSym.Distribution.DensityRows
open MeasureTheory GraphFibre Convolution Uniform.Spline

structure Reads (d : Option (D ℝ)) (f : ℝ → ℝ) : Prop where
  nonatom : atomRow (d.getD .invalid) = none
  nonempty : ¬ EmptyRow (d.getD .invalid)
  defined : d ≠ none
  fibre : ∀ y, realFibre (d.getD .invalid) y = ⟨0, some (f y)⟩

theorem Reads.point {d f} (h : Reads d f) (y : ℝ) :
    densityAtValue d (some y) = some (f y) := by
  cases d with
  | none => exact (h.defined rfl).elim
  | some d =>
    change (realFibre d y).density = _
    rw [show realFibre d y = _ from h.fibre y]
    simp [RealDensityFibre.density]

theorem Reads.bind {p : ℝ → ℝ} {k : ℝ → Option (D ℝ)} {f : ℝ → ℝ → ℝ}
    (hk : ∀ x, Reads (k x) (f x)) {g : ℝ → ℝ}
    (int : ∀ y, Integrable (fun x => p x * f x y))
    (conv : ∀ y, (∫ x, p x * f x y) = g y) :
    Reads (realBindValue (law p) (some k)) g := by
  let row (x : ℝ) := (scaleValue (some (p x)) (k x)).getD .invalid
  have eq (x) : row x = .scale (p x) ((k x).getD .invalid) := by
    obtain ⟨d, hd⟩ := Option.ne_none_iff_exists'.mp (hk x).defined
    simp [row, hd, scaleValue]
  change Reads (some (realIntegralRows row)) g
  have ordinary : realIntegralRows row = .integral row := by
    apply realIntegralRows_of_unsupported (r := 0)
    · rw [eq, atomRow, (hk 0).nonatom]; rfl
    · rw [eq]
      intro e
      cases e with
      | scale _ h => exact (hk 0).nonempty h
  rw [ordinary]
  refine ⟨rfl, fun h => ?_, by simp, fun y => ?_⟩
  · cases h
  · have obs (x) : (realFibre (row x) y).density = some (p x * f x y) := by
      rw [eq, realFibre, (hk x).fibre]
      simp [RealDensityFibre.density, RealDensityFibre.scale, Value.mul]
    change realFibre (.integral row) y = _
    rw [realFibre, funext obs, partial_of_integrable (int y), conv y]

private theorem single (q : Box) (t : ℝ) :
    Reads (program [q] t) (fun y => Uniform.pdf q.1 q.2 (y-t)) := by
  have eq : program [q] t = law (fun y => Uniform.pdf q.1 q.2 (y-t)) := by
    let w := Uniform.pdf q.1 q.2
    have h := affine_weighted_coordinates w 1 t one_ne_zero
    simp only [one_mul, div_one, abs_one, inv_one, mul_one] at h
    change realBindValue (law w) (some fun x => some (.dirac (t+x))) = _
    rw [show (fun x => some (.dirac (t+x) : D ℝ)) = (fun x => diracValue (some (x+t))) by
      funext x; rw [add_comm]; rfl]
    change some (realIntegralRows _) = _
    rw [realIntegralRows_of_atoms _ w (fun x => x+t) (by intro r; simp [scaleValue, atomRow, diracValue]), h]
    rfl
  rw [eq]
  refine ⟨rfl, fun h => ?_, by simp [law], fun y => ?_⟩
  · cases h
  · simp [law, realFibre]

private theorem avg {a b : ℝ} {g f : ℝ → ℝ} (t : ℝ)
    {k : ℝ → Option (D ℝ)} (hk : ∀ x, Reads (k x) (fun y => f (y-(t+x))))
    (hi : Integrable f) (conv : ∀ z, (∫ x, Uniform.pdf a b x * f (z-x)) = g z) :
    Reads (realBindValue (law (Uniform.pdf a b)) (some k)) (fun y => g (y-t)) := by
  apply Reads.bind hk
  · intro y
    simp only [← sub_sub]
    have h := hi.comp_sub_left (y-t)
    convert (h.const_mul ((b-a)⁻¹)).indicator (measurableSet_Icc (a := a) (b := b)) using 1
    funext x
    by_cases hx : x ∈ Set.Icc a b <;> simp [Uniform.pdf, hx]
  · intro y
    simp only [← sub_sub]
    exact conv (y-t)

theorem spline {ws : List Box} {p q : Box} (hp : p.1 < p.2) (hq : q.1 < q.2)
    (hw : valid ws) (t : ℝ) :
    Reads (program (ws ++ [p,q]) t) (fun y => pdf ws p q (y-t)) := by
  induction ws generalizing t with
  | nil =>
    rw [pair hp hq]
    exact avg t (fun x => single q (t+x)) (Uniform.integrable ..) (Uniform.convolution p.1 p.2 q.1 q.2)
  | cons w ws ih =>
    obtain ⟨h,hs⟩ := List.forall_mem_cons.mp hw
    exact avg t (fun x => ih hs (t+x)) (integrable_of_mass (mass_one hp hq hs))
      (Uniform.convolution_of_primitive h.le (integrable_of_mass (mass_one hp hq hs))
        (differences_deriv (ws ++ [p,q]) ws.length))

#qsym_check_axioms spline

/-- Evaluate a finite difference without rounding at the knots. -/
abbrev Segment := ℚ × ℚ
def box (p : Segment) : Box := (p.1, p.2)

def eval (k : ℕ) : List Segment → ℚ → ℚ
  | [], z => max z 0 ^ (k+1) / (k+1).factorial
  | w :: ws, z => (w.2-w.1)⁻¹ * (eval k ws (z-w.1) - eval k ws (z-w.2))

private theorem cast_eval (k : ℕ) (ws : List Segment) (z : ℚ) :
    (eval k ws z : ℝ) = differences (ws.map box) k z := by
  induction ws generalizing z with
  | nil => simp [eval, differences, power, Rat.cast_max]
  | cons w ws ih =>
    change (_ : ℝ) = diff (box w) (differences (ws.map box) k) z
    simp [eval, ih, diff, box]

def increasing (w : Segment) : Bool := decide (w.1 < w.2)
private theorem increasing_box {w : Segment} (h : increasing w = true) :
    (box w).1 < (box w).2 := Rat.cast_lt.mpr (of_decide_eq_true h)

open RealTerm (Term)
theorem weight (w : Segment) (a b : Term)
    (ha : a.number = some w.1) (hb : b.number = some w.2)
    {f : ℝ → Option ℝ} (hp : ∀ x, f x = some (Uniform.pdf (a.denote [x]) (b.denote [x]) x)) :
    ∀ x, f x = some (Uniform.pdf (box w).1 (box w).2 x) := by
  intro x
  rw [hp, RealTerm.number_eq [x] ha, RealTerm.number_eq [x] hb]
  rfl

theorem draw (w : Segment) (ws : List Segment) (t : ℝ)
    {f : ℝ → Option ℝ} {k : ℝ → Option (D ℝ)}
    (hp : ∀ x, f x = some (Uniform.pdf (box w).1 (box w).2 x))
    (hk : ∀ x, k x = program (ws.map box) (t+x)) :
    realBindValue (weightValue (some f) lebesgueValue) (some k) =
      program ((w::ws).map box) t := identify hp hk

theorem value (ws : List Segment) (p q : Segment) (z v : ℚ)
    (h : (p :: q :: ws).all increasing = true)
    (e : eval ws.length (ws ++ [p,q]) z = v)
    {d : Option (D ℝ)} {y out : Option ℝ}
    (hd : d = program ((ws ++ [p,q]).map box) 0)
    (hy : y = some (z:ℝ)) (ho : out = some (v:ℝ)) : densityAtValue d y = out := by
  simp only [List.all_cons, Bool.and_eq_true] at h
  have hw : valid (ws.map box) := by
    intro w hw
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hw
    exact increasing_box (List.all_eq_true.mp h.2.2 r hr)
  rw [hd, hy, ho, List.map_append, ← e, cast_eval, List.map_append]
  have hread := (spline (increasing_box h.1) (increasing_box h.2.1) hw 0).point z
  simpa [pdf] using hread

#qsym_check_axioms draw
#qsym_check_axioms value
end QSym.Distribution.DensityRows
