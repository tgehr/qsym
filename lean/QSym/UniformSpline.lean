import QSym.MixedConvolution

/-! Sums of independent uniforms on arbitrary nondegenerate intervals. Taking
one more interval average integrates the density and differences the resulting
primitive at the two endpoints. The positive-part power basis stays closed. -/
namespace QSym.Distribution.Uniform.Spline
noncomputable section
open MeasureTheory Set

def power (k : ℕ) (t : ℝ) : ℝ := max t 0 ^ (k+1) / (k+1).factorial

theorem power_deriv (k : ℕ) (x : ℝ) : HasDerivAt (power (k+1)) (power k x) x := by
  have pos (u : ℝ) : HasDerivAt (fun t : ℝ => t ^ (k+2) / (k+2).factorial)
      (u ^ (k+1) / (k+1).factorial) u := by
    convert (((hasDerivAt_id' u).pow (k+2)).div_const ((k+2).factorial : ℝ)) using 1
    rw [Nat.factorial_succ (k+1), Nat.cast_mul]
    simp only [Nat.add_sub_cancel, mul_one]
    field_simp
    ring
  rcases lt_trichotomy x 0 with h | rfl | h
  · simp only [power, max_eq_right h.le, pow_succ, mul_zero, zero_div]
    apply (hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds h] with t ht
    simp [power, max_eq_right (le_of_lt ht)]
  · have left : HasDerivWithinAt (power (k+1)) (power k 0) (Iic 0) 0 := by
      simp only [power, max_self, zero_pow (Nat.succ_ne_zero _), zero_div]
      apply (hasDerivAt_const 0 (0:ℝ)).hasDerivWithinAt.congr
      · intro t ht; simp [power, max_eq_right (mem_Iic.mp ht)]
      · simp [power]
    have right : HasDerivWithinAt (power (k+1)) (power k 0) (Ici 0) 0 := by
      simp only [power, max_self]
      apply (pos 0).hasDerivWithinAt.congr
      · intro t ht; simp [power, max_eq_left (mem_Ici.mp ht)]
      · simp [power]
    simpa using left.union right
  · simp only [power, max_eq_left h.le]
    apply (pos x).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds h] with t ht
    simp [power, max_eq_left (le_of_lt ht)]

abbrev Box := ℝ × ℝ

def diff (w : Box) (f : ℝ → ℝ) (z : ℝ) := (w.2-w.1)⁻¹ * (f (z-w.1) - f (z-w.2))

def differences (ws : List Box) (k : ℕ) : ℝ → ℝ :=
  ws.foldr diff (power k)

theorem differences_deriv (ws : List Box) (k : ℕ) (x : ℝ) :
    HasDerivAt (differences ws (k+1)) (differences ws k x) x := by
  induction ws generalizing x with
  | nil => exact power_deriv k x
  | cons w ws ih =>
    have row (u : ℝ) : HasDerivAt (fun t => differences ws (k+1) (t-u))
        (differences ws k (x-u)) x := by
      simpa using (ih (x-u)).comp x ((hasDerivAt_id' x).sub_const u)
    exact ((row w.1).sub (row w.2)).const_mul _

def pdf (ws : List Box) (p q : Box) := differences (ws ++ [p,q]) ws.length

/-- Inclusion-exclusion for the length of [a,b] ∩ [c,d]. -/
private theorem overlap (a b c d : ℝ) (hab : a ≤ b) (hcd : c ≤ d) :
    max (d-a) 0 - max (c-a) 0 - (max (d-b) 0 - max (c-b) 0) =
    max (min b d - max a c) 0 := by
  have row (u : ℝ) : max (u-a) 0 - max (u-b) 0 = max (min b u - a) 0 := by
    rcases le_total u b with h | h
    · rw [min_eq_right h, max_eq_right (sub_nonpos.mpr h), sub_zero]
    rw [min_eq_left h, max_eq_left (sub_nonneg.mpr h),
      max_eq_left (sub_nonneg.mpr (hab.trans h)), max_eq_left (sub_nonneg.mpr hab)]
    ring
  rw [sub_sub_sub_comm, row d, row c]
  by_cases h : c ≤ a
  · rw [max_eq_left h, min_eq_right (h.trans hab), max_eq_right (sub_nonpos.mpr h), sub_zero]
  have hc := (lt_of_not_ge h).le
  rw [max_eq_right hc]
  rcases le_total b c with h | h
  · rw [min_eq_left h, min_eq_left (h.trans hcd), sub_self, max_eq_right (sub_nonpos.mpr h)]
  have e := le_min h hcd
  rw [min_eq_right h, max_eq_left (sub_nonneg.mpr (hc.trans e)),
      max_eq_left (sub_nonneg.mpr hc), max_eq_left (sub_nonneg.mpr e)]
  ring

theorem pair {p q : Box} (hp : p.1 < p.2) (hq : q.1 < q.2) :
    pdf [] p q = Uniform.sumPdf p.1 p.2 q.1 q.2 := by
  funext z
  have h := overlap p.1 p.2 (z-q.2) (z-q.1) hp.le (sub_le_sub_left hq.le z)
  simp [pdf, differences, diff, power, sumPdf, Nat.factorial]
  rw [← h, sub_right_comm z p.1 q.1, sub_right_comm z p.1 q.2,
    sub_right_comm z p.2 q.1, sub_right_comm z p.2 q.2, div_eq_mul_inv, mul_inv]
  ring

theorem continuous (ws : List Box) (p q : Box) : Continuous (pdf ws p q) := by
  have aux (ls : List Box) (n : ℕ) : Continuous (differences ls n) := by
    induction ls with
    | nil => change Continuous (power n); unfold power; fun_prop
    | cons w ls ih =>
      change Continuous (diff w (differences ls n))
      unfold diff; fun_prop
  exact aux _ _

def valid (ws : List Box) := ∀ w ∈ ws, w.1 < w.2

theorem step {ws : List Box} {w : Box} (hw : w.1 < w.2) (p q : Box)
    (hi : Integrable (pdf ws p q)) :
    BoundedEq (Convolution.sumLaw (Uniform.pdf w.1 w.2) (pdf ws p q))
      (Convolution.law (pdf (w::ws) p q)) :=
  (Uniform.sum_of_primitive hw.le hi (continuous ws p q).measurable
     (differences_deriv (ws ++ [p,q]) ws.length)).2

theorem integrable_of_mass {r : ℝ → ℝ} (h : massValue (Convolution.law r) = some 1) :
    Integrable r := by
  change partialIntegral volume (fun z => some (r z * 1)) = some 1 at h
  simp only [mul_one, partialIntegral] at h
  split at h
  · rename_i ha
    simpa using ha.2
  · contradiction

theorem mass_one {ws : List Box} {p q : Box}
    (hp : p.1 < p.2) (hq : q.1 < q.2) (hw : valid ws) :
    massValue (Convolution.law (pdf ws p q)) = some 1 := by
  induction ws with
  | nil => rw [pair hp hq]; exact Uniform.sum_mass_one hp hq
  | cons w ws ih =>
    obtain ⟨hw,hs⟩ := List.forall_mem_cons.mp hw
    rw [← (step hw p q (integrable_of_mass (ih hs))).mass]
    exact Convolution.sum_mass_one (Uniform.mass_one hw) (ih hs)

/-- Beyond the sum of the upper endpoints all the terms cancel. Clipping
there lets the printer omit the last knot and avoids subtracting large
nearly equal powers when evaluating far outside the support. -/
def upper : List Box → ℝ
  | [] => 0
  | w :: ws => w.2 + upper ws

theorem support {ws : List Box} {p q : Box} (hp : p.1 < p.2) (hq : q.1 < q.2)
    (hw : valid ws) {z : ℝ} (hz : upper (ws ++ [p,q]) ≤ z) : pdf ws p q z = 0 := by
  induction ws generalizing z with
  | nil =>
    simp [upper] at hz
    rw [pair hp hq, Uniform.sumPdf, max_eq_right, zero_div]
    exact sub_nonpos.mpr ((min_le_left _ _).trans (le_max_of_le_right (by linarith)))
  | cons w ws ih =>
    obtain ⟨hw,hs⟩ := List.forall_mem_cons.mp hw
    have eq := Uniform.convolution_of_primitive hw.le (integrable_of_mass (mass_one hp hq hs))
      (differences_deriv (ws ++ [p,q]) ws.length) z
    change (∫ x, Uniform.pdf w.1 w.2 x * pdf ws p q (z-x)) = pdf (w::ws) p q z at eq
    rw [← eq, Uniform.pairing hw.le (fun x => pdf ws p q (z-x))]
    have zero : (∫ x in w.1..w.2, pdf ws p q (z-x)) = ∫ _ in w.1..w.2, (0:ℝ) := by
      refine intervalIntegral.integral_congr (fun x hx => ih hs ?_)
      rw [uIcc_of_le hw.le] at hx
      simp only [List.cons_append, upper] at hz
      linarith [hx.2]
    rw [zero]
    simp

def density (ws : List Box) (p q : Box) (z : ℝ) :=
  if z ≤ upper (ws ++ [p,q]) then pdf ws p q z else 0

theorem density_eq {ws : List Box} {p q : Box} (hp : p.1 < p.2) (hq : q.1 < q.2)
    (hw : valid ws) : density ws p q = pdf ws p q := by
  funext z
  unfold density
  split
  · rfl
  · rename_i hz
    exact (support hp hq hw (le_of_not_ge hz)).symm

theorem conserved {ws : List Box} {p q : Box} (hp : p.1 < p.2) (hq : q.1 < q.2)
    (hw : valid ws) : massValue (Convolution.law (density ws p q)) = some 1 := by
  rw [density_eq hp hq hw]
  exact mass_one hp hq hw

def program : List Box → ℝ → Option (D ℝ)
  | [], t => some (.dirac t)
  | w :: ws, t => GraphFibre.realBindValue (Convolution.law (Uniform.pdf w.1 w.2))
      (some fun x => program ws (t+x))

theorem observe {ws : List Box} {p q : Box} (hp : p.1 < p.2) (hq : q.1 < q.2)
    (hw : valid ws) (t : ℝ) (f : ℝ → ℝ) (hf : Measurable f) (hb : ∃ C, ∀ x, ‖f x‖ ≤ C) :
    ((program (ws ++ [p,q]) t).bind fun a => integrate a (fun x => some (f x))) =
      ((Convolution.law (pdf ws p q)).bind fun a => integrate a (fun x => some (f (t+x)))) := by
  induction ws generalizing t with
  | nil =>
    rw [pair hp hq, ← Uniform.sum p.1 p.2 q.1 q.2 (fun x => f (t+x))
      (hf.comp (measurable_const.add measurable_id))
      (by obtain ⟨C,hC⟩ := hb; exact ⟨C, fun x => hC (t+x)⟩)]
    simp only [List.nil_append, program, Convolution.sumLaw, Convolution.applyLaw, add_assoc]
    rfl
  | cons w ws ih =>
    obtain ⟨hw,hs⟩ := List.forall_mem_cons.mp hw
    rw [← step hw p q (integrable_of_mass (mass_one hp hq hs)) (fun z => f (t+z))
      (hf.comp (measurable_const.add measurable_id))
      (by obtain ⟨C,hC⟩ := hb; exact ⟨C, fun x => hC (t+x)⟩)]
    simp only [List.cons_append, program, Convolution.sumLaw, Convolution.applyLaw, ih hs, add_assoc]
    rfl

theorem report {ws : List Box} {p q : Box} (hp : p.1 < p.2) (hq : q.1 < q.2)
    (hw : valid ws) {d : Option (D ℝ)} (hd : d = program (ws ++ [p,q]) 0) :
    BoundedEq d (Convolution.law (density ws p q)) := by
  rw [density_eq hp hq hw]
  intro f hf hb
  rw [hd]
  simpa only [zero_add] using observe hp hq hw 0 f hf hb

def mean : List Box → ℝ
  | [] => 0
  | w :: ws => (w.1 + w.2)/2 + mean ws

theorem moment {ws : List Box} (hw : valid ws) (t : ℝ) :
    ((program ws t).bind fun a => integrate a (fun x => some x)) = some (t + mean ws) := by
  induction ws generalizing t with
  | nil => rw [mean, add_zero]; rfl
  | cons w ws ih =>
    obtain ⟨hw,hs⟩ := List.forall_mem_cons.mp hw
    rw [program, Convolution.applyLaw (Uniform.pdf w.1 w.2) (fun x => x)]
    simp_rw [ih hs]
    rw [mean, add_left_comm, ← Uniform.shift_mean hw (t + mean ws)]
    simp only [add_assoc, add_comm, add_left_comm]
    rfl

theorem report_mean {ws : List Box} {p q : Box} (hp : p.1 < p.2) (hq : q.1 < q.2)
    (hw : valid ws) {d : Option (D ℝ)} {v : ℝ}
    (hv : mean (ws ++ [p,q]) = v) (hd : d = program (ws ++ [p,q]) 0) :
    ConditionalMean d (fun x => x) v := by
  refine ⟨1, one_pos, (report hp hq hw hd).mass.trans (conserved hp hq hw), ?_⟩
  have hs : valid (ws ++ [p,q]) := by
    intro w h
    rcases List.mem_append.mp h with h | h
    · exact hw w h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact hp
    · exact hq
  rw [hd, moment hs, zero_add, hv, one_mul]

theorem identify {a b : ℝ} {ws : List Box} {t : ℝ}
    {f : ℝ → Option ℝ} {k : ℝ → Option (D ℝ)}
    (hp : ∀ x, f x = some (Uniform.pdf a b x))
    (hk : ∀ x, k x = program ws (t+x)) :
    GraphFibre.realBindValue (weightValue (some f) lebesgueValue) (some k) =
      program ((a,b)::ws) t := by
  rw [Convolution.weight_law hp, funext hk]
  rfl

macro "qsym_spline_ranges" : tactic => `(tactic| (
  simp only [valid, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true] <;>
    norm_num
))

macro "qsym_spline_mass" : tactic => `(tactic| (
  apply conserved
  · norm_num
  · norm_num
  · qsym_spline_ranges
))

macro "qsym_spline " ws:term:max p:term:max q:term:max : tactic => `(tactic| (
  qsym_uniform_eval
  first
  | apply report (ws := $ws) (p := $p) (q := $q) (by norm_num) (by norm_num)
      (by qsym_spline_ranges)
  | apply report_mean (ws := $ws) (p := $p) (q := $q) (by norm_num) (by norm_num)
      (by qsym_spline_ranges) (by norm_num [mean])
  simp only [List.cons_append, List.nil_append]
))

macro "qsym_spline_draw " a:term:max b:term:max : tactic => `(tactic| (
  apply identify
  · qsym_uniform_weight $a $b
  intro x
))

macro "qsym_spline_done" : tactic => `(tactic| (
  simp [program, Value.and, Binding.guardValue, GraphFibre.realBindValue, GraphFibre.realBind,
    add_comm, add_assoc, add_left_comm]
))

end
end QSym.Distribution.Uniform.Spline
