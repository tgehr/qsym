import QSym.PairTransport
import QSym.NormalProduct
import QSym.UniformScale

/-! Use the same polynomial identity for a product, its transposition
and a triangular change of variables in the second draw. -/
noncomputable section
namespace QSym.Distribution.PairTransport
open MeasureTheory Plane Set Convolution GraphFibre Gaussian.Fibre

structure Product (p q : ℝ → ℝ) (f : ℝ → ℝ → ℝ) (out : D ℝ) : Prop where
  first : Integrable p
  second : Integrable q
  regular : Measurable (Function.uncurry f)
  result : Mixed.Section.Result (draws p q (fun x y => some (.dirac (f x y)))) (some out)

variable {p q : ℝ → ℝ} {f : ℝ → ℝ → ℝ} {out : D ℝ}

theorem product (ip : Integrable p) (iq : Integrable q)
    (hp : massValue (law p) = some 1) (hq : massValue (law q) = some 1)
    (mg : Measurable (Function.uncurry f))
    (h : Cell p q (fun x y => some (.dirac (f x y))) univ out) :
    Product p q f out ∧ Product q p (fun y x => f x y) out :=
  ⟨⟨ip, iq, mg, direct ip iq hp hq h⟩, ⟨iq, ip, mg.comp measurable_swap,
    reverse iq ip hq hp h⟩⟩

def normals (m n t v e c h : ℝ) (ht : 0 < t) (hv : 0 < v) (he : e ≠ 0) :=
  product (Gaussian.integrable m ht) (Gaussian.integrable n hv)
    (Gaussian.mass_one m ht) (Gaussian.mass_one n hv)
    (f := fun x y => e*(x-m)*(y-n) + (c*(x-m)^2+h))
    (by unfold Function.uncurry; fun_prop) (normalProduct e c h ht hv he (fun _ _ => rfl))

def scaled (a b m n v e h : ℝ) (hab : a < b) (hv : 0 < v) (he : e ≠ 0) :=
  product (Uniform.integrable a b) (Gaussian.integrable n hv)
    (Uniform.mass_one hab) (Gaussian.mass_one n hv)
    (f := fun x y => e*(x-m)*(y-n) + h)
    (by unfold Function.uncurry; fun_prop) (uniformScale m e h hab hv he (fun _ _ => rfl))

variable {d : Option (D ℝ)} {row : ℝ → Option (D ℝ)} {k : ℝ → ℝ → Option (D ℝ)}

theorem Product.apply (h : Product p q f out) (hd : From d p id)
    (hr : ∀ x, From (row x) q id) (hk : ∀ x y, k x y = some (.dirac (f x y))) :
    Mixed.Section.Result (realBindValue d (some fun x =>
      realBindValue (row x) (some (k x)))) (some out) :=
  transport f h.second hd hr hk
    (fun x => h.regular.comp (measurable_const (a := x) |>.prodMk measurable_id)) h.result

theorem Product.shear (h : Product p q f out) (s : ℝ) (hd : From d p id)
    (hr : ∀ x, From (row x) q (fun y => y+s*x))
    (hk : ∀ x y, k x y = some (.dirac (f x (y-s*x)))) :
    Mixed.Section.Result (realBindValue d (some fun x =>
      realBindValue (row x) (some (k x)))) (some out) := by
  refine transport (fun x y => f x (y-s*x)) h.second hd hr hk ?_ ?_
  · intro x
    simp only [add_sub_cancel_right]
    exact h.regular.comp (measurable_const (a := x) |>.prodMk measurable_id)
  · simpa only [id_eq, add_sub_cancel_right] using h.result

/-- A deterministic assignment after the second draw may shift it by the
first sample as well as scale and translate it. Invert this map only in
the polynomial witness, without commuting the two samplers. -/
theorem Product.triangular (h : Product p q f out) (a s c : ℝ) (ha : a ≠ 0)
    (hd : From d p id) (hr : ∀ x, From (row x) q (fun y => a*y+(s*x+c)))
    (hk : ∀ x y, k x y = some (.dirac (f x ((y-(s*x+c))/a)))) :
    Mixed.Section.Result (realBindValue d (some fun x =>
      realBindValue (row x) (some (k x)))) (some out) := by
  refine transport (fun x y => f x ((y-(s*x+c))/a)) h.second hd hr hk ?_ ?_
  · intro x
    simp only [add_sub_cancel_right, mul_div_cancel_left₀ _ ha]
    exact h.regular.comp (measurable_const (a := x) |>.prodMk measurable_id)
  · simpa only [id_eq, add_sub_cancel_right, mul_div_cancel_left₀ _ ha] using h.result

#qsym_check_axioms Product.triangular
#qsym_check_axioms normals
#qsym_check_axioms scaled
#qsym_check_axioms Product.apply
#qsym_check_axioms Product.shear
end QSym.Distribution.PairTransport
