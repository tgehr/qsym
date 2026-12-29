import QSym.ShiftTables
import QSym.OpenValue
import QSym.GaussianAffine
import QSym.GaussianRadius
import QSym.DrawImage

/-! Finite translations through an affine Gaussian draw. Tests are evaluated
in source order, including all checks for partiality. The discrete suffix
is collected before integrating the continuous source. -/
noncomputable section
namespace QSym.Distribution.Shift
open MeasureTheory Gaussian SampleTrace
variable {α : Type}

def Atoms (a : α → ℝ) (d : Option (D α)) (p : Table) :=
  ∀ (g : α → Option ℝ) (f : ℝ → ℝ), (∀ x, g x = some (f (a x))) →
    run d g = some (eval f p)

theorem fraction (n d : ℕ) {z : ℝ} (h : z = (n:ℝ)/d) :
    z = (((n:ℚ)/d:ℚ):ℝ) := by simp [h]
theorem negFraction (n d : ℕ) {z : ℝ} (h : z = -(n:ℝ)/d) :
    z = ((-(n:ℚ)/d:ℚ):ℝ) := by simp [h]

theorem atom (a : α → ℝ) (gain : ℝ) {d : Option α} {x : ℚ} {y : ℝ}
    (h : Known.Reads a d y) (e : gain*y = x) :
    Atoms (fun u => gain * a u) (diracValue d) [(1,x)] := by
  obtain ⟨u,rfl,hy⟩ := h
  intro g f hf
  change g u = _
  simp [hf,hy,e,eval]

theorem realRead {x : Option ℝ} {y : ℝ} (h : x = some y) : Known.Reads id x y :=
  ⟨y,h,rfl⟩

theorem atomScale {a : α → ℝ} {d : Option (D α)} {p : Table} {r : Option ℝ}
    {k : ℚ} {y : ℝ} (hr : r = some y) (he : y = k) (h : Atoms a d p) :
    Atoms a (scaleValue r d) (scale k p) := by
  intro g f hf
  have e := h g f hf
  unfold run at e ⊢
  rw [integrate_scaleValue, hr, he, e, eval_scale]
  rfl

theorem atomSum {a : α → ℝ} {d e : Option (D α)} {p q : Table}
    (h : Atoms a d p) (k : Atoms a e q) :
    Atoms a (addValue d e) (p ++ q) := by
  intro g f hf
  have x := h g f hf
  have y := k g f hf
  unfold run at x y ⊢
  rw [integrate_addValue, x, y, eval_append]
  rfl

def bit (b : Bool) : ℝ := if b then 1 else 0

theorem bitFalse {x : Option Bool} (h : x = some false) : Known.Reads bit x 0 := ⟨false,h,rfl⟩
theorem bitTrue {x : Option Bool} (h : x = some true) : Known.Reads bit x 1 := ⟨true,h,rfl⟩

theorem bitMask (b : Bool) {p : Option ℕ} {y : ℝ} (h : Known.Reads Nat.cast p y) (he : y = 1) :
    Known.Reads Nat.cast (Value.mask (some b) p) (bit b) := by
  obtain ⟨y,rfl,hy⟩ := h
  cases b
  · exact ⟨0,rfl,Nat.cast_zero⟩
  · exact ⟨y,rfl,hy.trans he⟩

def Point (d : Option (D (D ℝ))) (c : ℝ) (p : Table) :=
  ∀ (f : D ℝ → Option ℝ) (g : ℝ → ℝ), (∀ x, f (.dirac x) = some (g x)) →
    run d f = some (eval (fun y => g (c+y)) p)

theorem terminal (c : ℝ) {x : Option ℝ} {y : ℝ} (h : x = some y) (e : y = c) :
    Point (diracValue (diracValue x)) c [(1,0)] := by
  subst x y
  intro f g hf
  change f (.dirac c) = _
  simp [eval,hf]

theorem after {a : α → ℝ} {d : Option (D α)} {k : α → Option (D (D ℝ))}
    {p q : Table} (c : ℝ) (ha : Atoms a d p) (hk : ∀ x, Point (k x) (c+a x) q) :
    Point (bindValue d (some k)) c (combine p q) := by
  intro f g hf
  apply step
  rw [combine_eval]
  refine ha _ _ ?_
  intro x
  simpa only [add_assoc] using hk x f g hf

def Probe (v : ℝ) (g h : ℝ → ℝ) :=
  ∀ c, Affine.expect c v (some ∘ g) = some (h c)

def Cloud (d : Option (D (D ℝ))) (v c : ℝ) (p : Table) :=
  ∀ (f : D ℝ → Option ℝ) (g h : ℝ → ℝ), (∀ x, f (.dirac x) = some (g x)) →
    Probe v g h → run d f = some (eval (fun y => h (c+y)) p)

theorem before {a : α → ℝ} {d : Option (D α)} {k : α → Option (D (D ℝ))}
    {p q : Table} (v c : ℝ) (ha : Atoms a d p) (hk : ∀ x, Cloud (k x) v (c+a x) q) :
    Cloud (bindValue d (some k)) v c (combine p q) := by
  intro f g h hf hg
  apply step
  rw [combine_eval]
  refine ha _ _ ?_
  intro x
  simpa only [add_assoc] using hk x f g h hf hg

private theorem move (m c : ℝ) {v a : ℝ} (hv : 0 < v) (ha : a ≠ 0)
    {g h : ℝ → ℝ} (hg : Probe (a^2*v) g h) (q : Table) :
    Affine.expect m v (fun x => some (eval (fun y => g (c+a*x+y)) q)) =
      some (eval (fun y => h (c+a*m+y)) q) := by
  induction q with
  | nil => exact Affine.constant m hv (some 0)
  | cons b q ih =>
    rcases b with ⟨w,z⟩
    have hx := (Affine.change_axis m (c+z) hv ha (some ∘ g)).trans (hg _)
    rw [show a*m+(c+z) = c+a*m+z by ring] at hx
    simp_rw [show ∀ x, a*x+(c+z) = c+a*x+z from fun x => by ring] at hx
    unfold Affine.expect at ih hx ⊢
    have hw := partialIntegral_scale_defined volume (w:ℝ) _ ⟨_,hx⟩
    rw [hx] at hw
    have hs := partialIntegral_add_defined volume _ _ ⟨_,hw⟩ ⟨_,ih⟩
    rw [hw, ih] at hs
    change partialIntegral volume (fun x => some (w * (pdf m v x * g (c+a*x+z)) +
      pdf m v x * eval (fun y => g (c+a*x+y)) q)) = some (w * h (c+a*m+z) + _) at hs
    change partialIntegral volume (fun x => some (pdf m v x * eval (fun y => g (c+a*x+y)) ((w,z)::q))) = _
    simpa only [eval, mul_add, mul_left_comm (w:ℝ)] using hs

theorem blur (m v a c : ℝ) {p : ℝ → Option ℝ} {k : ℝ → Option (D (D ℝ))}
    {q : Table} (hv : 0 < v) (ha : a ≠ 0) (hp : ∀ x, p x = some (pdf m v x))
    (hk : ∀ x, Point (k x) (c-a*m+a*x) q) :
    Cloud (bindValue (weightValue (some p) lebesgueValue) (some k)) (a*a*v) c q := by
  intro f g h hf hg
  rw [Convolution.weight_law hp]
  apply step
  simp_rw [fun x => hk x f g hf]
  rw [← pow_two] at hg
  simpa only [sub_add_cancel] using move m (c-a*m) hv ha hg q

def law (v c : ℝ) : Table → Option (D ℝ)
  | [] => some .zero
  | (w,z)::q => addValue (scaleValue (some w) (Convolution.law (pdf (c+z) v))) (law v c q)

private theorem test_law {v : ℝ} {g h : ℝ → ℝ} (hg : Probe v g h) (c : ℝ) (q : Table) :
    run (law v c q) (some ∘ g) = some (eval (fun y => h (c+y)) q) := by
  induction q with
  | nil => rfl
  | cons b q ih =>
    rcases b with ⟨w,z⟩
    unfold run at ih ⊢
    rw [law, integrate_addValue, integrate_scaleValue, ih, eval]
    change Value.add (Value.mul _ (Affine.expect (c+z) v (some ∘ g))) _ = _
    rw [hg]
    rfl

theorem evaluate {d : Option (D (D ℝ))} {v c : ℝ} {q : Table} (p : Table)
    (h : Cloud d v c q) (e : decide (q = p) = true) : Cloud d v c p :=
  of_decide_eq_true e ▸ h

theorem reported {d : Option (D (D ℝ))} {v c : ℝ} {q : Table}
    (h : Cloud d v c q) (hv : 0 < v) :
    MarkedBoundedEq d (withFailure (law v c q) 0) := by
  intro f hf hb
  let g := fun x => f (.dirac x)
  have hg : Probe v g (fun m => ∫ x, pdf m v x * g x) :=
    fun m => Convolution.partial_of_integrable (Radius.test (integrable m hv) measurable_id hf hb)
  rw [Marks.with_failure_zero]
  exact (h (some ∘ f) g _ (fun _ => rfl) hg).trans (test_law hg c q).symm

theorem unit {d : Option (D (D ℝ))} {v c : ℝ} {q : Table}
    (h : Cloud d v c q) (hv : 0 < v) (hu : mass q = 1) :
    massValue d = some 1 := by
  have he := h (fun _ => some 1) (fun _ => 1) (fun _ => 1)
    (fun _ => rfl) (fun m => mass_one m hv)
  rw [eval_const,hu,Rat.cast_one] at he
  exact he

theorem lawUnit {v c : ℝ} {q : Table} (hv : 0 < v) (hu : mass q = 1) :
    massValue (withFailure (law v c q) 0) = some 1 := by
  have he := test_law (g := fun _ => 1) (h := fun _ => 1) (v := v) (fun m => mass_one m hv) c q
  rw [eval_const,hu,Rat.cast_one] at he
  exact Marks.mass.trans he

theorem mean {d : Option (D (D ℝ))} {v c x : ℝ} {q : Table}
    (h : Cloud d v c q) (hv : 0 < v) (hu : mass q = 1) {r : ℝ} (hr : r = (moment q:ℝ)) (he : c+r = x) :
    ConditionalMean (bindValue d (some some)) id x := by
  rw [hr] at he
  have hm := h (fun z => integrate z (fun _ => some 1)) (fun _ => 1) (fun _ => 1)
    (fun _ => rfl) (fun m => mass_one m hv)
  have hx := h (fun z => integrate z (fun y => some y)) id id
    (fun _ => rfl) (fun m => first_moment m hv)
  rw [eval_const,hu,Rat.cast_one] at hm
  simp only [id_eq,eval_id,hu,Rat.cast_one,one_mul,he] at hx
  exact ⟨1,one_pos,step hm,by rw [one_mul]; exact step hx⟩

#qsym_check_axioms reported
#qsym_check_axioms mean
end QSym.Distribution.Shift
