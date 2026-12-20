import QSym.SplineImage
import QSym.RowProduct

/-! A finite affine walk with independent uniform innovations.
The induction counts remaining draws; it neither unfolds the loop at each
numeral in the certificate nor exchanges integrals of partial tests. -/
noncomputable section
namespace QSym.Distribution.Uniform.Spline
open MeasureTheory

/-- The endpoints of a scaled interval, in increasing order. -/
def scaled (t : ℝ) (w : Box) : Box := (min (t*w.1) (t*w.2), max (t*w.1) (t*w.2))

theorem scaled_valid {t : ℝ} {w : Box} (ht : t ≠ 0) (hw : w.1 < w.2) :
    (scaled t w).1 < (scaled t w).2 := by
  rcases lt_or_gt_of_ne ht with h | h
  · exact lt_of_le_of_lt (min_le_right _ _) ((mul_lt_mul_of_neg_left hw h).trans_le (le_max_left _ _))
  · exact lt_of_le_of_lt (min_le_left _ _) ((mul_lt_mul_of_pos_left hw h).trans_le (le_max_right _ _))

theorem scale_row {w : Box} {t : ℝ} (ht : t ≠ 0) (hw : w.1 < w.2)
    (k : ℝ → Option (D ℝ)) :
    TotalEq (GraphFibre.realBindValue (Convolution.law (Uniform.pdf w.1 w.2))
      (some fun x => k (t*x)))
      (GraphFibre.realBindValue (Convolution.law
        (Uniform.pdf (scaled t w).1 (scaled t w).2)) (some k)) := by
  conv_lhs => arg 2; arg 1; ext x; rw [← add_zero (t*x)]
  apply affine_rows ht
  · unfold scaled
    rcases lt_or_gt_of_ne ht with h | h
    · have e := (mul_lt_mul_of_neg_left hw h).le
      simp only [min_eq_right e, max_eq_left e, abs_of_neg h, ← mul_inv]
      congr 1
      ring
    · have e := (mul_lt_mul_of_pos_left hw h).le
      simp only [min_eq_left e, max_eq_right e, abs_of_pos h, ← mul_inv, mul_sub]
  · intro x
    rcases lt_or_gt_of_ne ht with h | h
    · have e := (mul_lt_mul_of_neg_left hw h).le
      have neg (a b : ℝ) : t*a ≤ t*b ↔ b ≤ a := by
        simpa only [neg_mul, neg_le_neg_iff] using
          (mul_le_mul_iff_of_pos_left (neg_pos.mpr h) : -t*b ≤ -t*a ↔ b ≤ a)
      simp only [scaled, Set.mem_Icc, min_eq_right e, max_eq_left e, add_zero, neg, and_comm]
    · have e := (mul_lt_mul_of_pos_left hw h).le
      simp [scaled, min_eq_left e, max_eq_right e, mul_le_mul_iff_of_pos_left h]

/-- An innovation with i updates left is multiplied by m^i. -/
def weights (m : ℝ) (w : Box) : ℕ → List Box
  | 0 => []
  | i+1 => scaled (m^i) w :: weights m w i

theorem weights_valid {m : ℝ} {w : Box} (hm : m ≠ 0) (hw : w.1 < w.2) (n : ℕ) :
    valid (weights m w n) := by
  induction n with
  | zero => simp [weights, valid]
  | succ n ih => exact List.forall_mem_cons.mpr ⟨scaled_valid (pow_ne_zero _ hm) hw, ih⟩

/-- The two last intervals anchor the initial, degree-one spline. -/
def repeated (n : ℕ) (s m : ℝ) (w : Box) (z : ℝ) :=
  density ((weights m w n).take (n-2)) (scaled m w) w (z - m^n*s)

theorem weights_split (m : ℝ) {w : Box} (hw : w.1 < w.2) {n : ℕ} (hn : 2 ≤ n) :
    weights m w n = (weights m w n).take (n-2) ++ [scaled m w,w] := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [add_comm 2]
  clear hn
  induction i with
  | zero => simp [weights, scaled, min_eq_left hw.le, max_eq_right hw.le]
  | succ i ih =>
    rw [show i + 1 + 2 = (i+2)+1 by omega, weights, show i+2+1-2 = i+1 by omega]
    simp only [List.take_succ_cons, List.cons_append, List.cons.injEq, true_and]
    simpa using ih

variable {ι : Type}
abbrev Walk (ι : Type) := (ι → Option (D ℝ)) → Option (ι → Option (D ℝ))

/-- Only the continuation at the preceding rank matters, and the update
agrees with the affine kernel on every total test of the terminal value. -/
structure Evolution (n : ℕ) (m : ℝ) (w : Box) (F : Walk ι) (σ : ℕ → ℝ → ι)
    (terminal : ℝ → Option (D ℝ)) : Prop where
  stop : ∀ g x, (F g).bind (· (σ 0 x)) = terminal x
  reads : ∀ i, i < n → ∀ x g h, (∀ y, g (σ i y) = h (σ i y)) →
    (F g).bind (· (σ (i+1) x)) = (F h).bind (· (σ (i+1) x))
  row : ∀ i, i < n → ∀ x g, TotalEq ((F g).bind (· (σ (i+1) x)))
    (GraphFibre.realBindValue (Convolution.law (Uniform.pdf w.1 w.2))
      (some fun y => g (σ i (m*x + y))))

abbrev Walks (n : ℕ) (m : ℝ) (w : Box) (F : Walk ι) (σ : ℕ → ℝ → ι) :=
  Evolution n m w F σ (fun x => some (.dirac x))

variable {terminal : ℝ → Option (D ℝ)}
variable {n : ℕ} {m : ℝ} {w : Box} {F : Walk ι} {σ : ℕ → ℝ → ι}

theorem Evolution.stable (h : Evolution n m w F σ terminal) (i : ℕ) (hi : i ≤ n) (x : ℝ)
    (j : ℕ) (hj : i < j) :
    Recursion.iterate F j (σ i x) = Recursion.iterate F (i+1) (σ i x) := by
  induction i generalizing j x with
  | zero =>
    cases j with
    | zero => omega
    | succ j => simp only [Recursion.iterate, h.stop]
  | succ i ih =>
    cases j with
    | zero => omega
    | succ j => exact h.reads i hi x _ _ (fun y => ih (by omega) y j (by omega))

theorem Walks.unroll (h : Walks n m w F σ) (hm : m ≠ 0) (hw : w.1 < w.2)
    (i : ℕ) (hi : i ≤ n) (x : ℝ) :
    TotalEq (Recursion.iterate F (i+1) (σ i x)) (program (weights m w i) (m^i*x)) := by
  induction i generalizing x with
  | zero =>
    simp only [weights, program, pow_zero, one_mul, Recursion.iterate, h.stop]
    intro; rfl
  | succ i ih =>
    intro f
    rw [weights, program]
    refine (h.row i hi x (Recursion.iterate F (i+1)) f).trans ?_
    refine Eq.trans ?_ (scale_row (pow_ne_zero i hm) hw
      (fun y => program (weights m w i) (m^(i+1)*x+y)) f)
    rw [Convolution.applyLaw, Convolution.applyLaw]
    apply congrArg (partialIntegral volume)
    funext z
    rw [ih (by omega) (m*x+z) f, pow_succ, mul_add, ← mul_assoc]

theorem translated (p : ℝ → ℝ) (s : ℝ) (f : ℝ → ℝ) :
    ((Convolution.law p).bind fun d => integrate d (fun x => some (f (s+x)))) =
      ((Convolution.law (fun x => p (x-s))).bind fun d => integrate d (fun x => some (f x))) := by
  change partialIntegral volume (fun x => some (p x * f (s+x))) =
    partialIntegral volume (fun x => some (p (x-s) * f x))
  apply GraphFibre.affine_integral 1 s one_ne_zero
  intro x
  simp [Value.mul, add_comm]

theorem repeated_mass (hm : m ≠ 0) (hw : w.1 < w.2) (s : ℝ) (n : ℕ) :
    massValue (Convolution.law (repeated n s m w)) = some 1 := by
  exact (translated _ (m^n*s) (fun _ => 1)).symm.trans
    (conserved (scaled_valid hm hw) hw (fun v hv =>
      weights_valid hm hw n v (List.mem_of_mem_take hv)))

theorem observe_walk (hm : m ≠ 0) (hw : w.1 < w.2) (hn : 2 ≤ n) (s : ℝ) :
    BoundedEq (program (weights m w n) (m^n*s)) (Convolution.law (repeated n s m w)) := by
  have h := scaled_valid hm hw
  have hv : valid ((weights m w n).take (n-2)) :=
    fun v hv => weights_valid hm hw n v (List.mem_of_mem_take hv)
  intro f hf hb
  unfold repeated
  rw [← translated, density_eq h hw hv]
  conv_lhs => arg 1; arg 1; rw [weights_split m hw hn]
  exact observe h hw hv _ _ hf hb

/-- For a free loop count the empty walk is a point mass. A single
innovation translates its interval. Two or more yield a continuous spline. -/
def walkLaw (n : ℕ) (s m : ℝ) (w : Box) : Option (D ℝ) :=
  match n with
  | 0 => some (.dirac s)
  | 1 => Convolution.law (fun z => Uniform.pdf w.1 w.2 (z-m*s))
  | k+2 => Convolution.law (repeated (k+2) s m w)

open Finset

/-- Alternating endpoint sum after grouping equal-width intervals. -/
def alternating (n : ℕ) (f : ℕ → ℝ) : ℝ :=
  ∑ k ∈ range (n+1), (-1:ℝ)^k * n.choose k * f k

theorem alternating_succ (n : ℕ) (f : ℕ → ℝ) :
    alternating (n+1) f = alternating n f - alternating n (fun k => f (k+1)) := by
  have shift : alternating n f =
      (∑ k ∈ range (n+1), (-1:ℝ)^(k+1) * n.choose (k+1) * f (k+1)) + f 0 := by
    rw [alternating, sum_range_succ' _ n, sum_range_succ _ n]
    simp [Nat.choose_eq_zero_of_lt (Nat.lt_succ_self n)]
  rw [shift, alternating, alternating, sum_range_succ' _ (n+1)]
  simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, one_mul]
  rw [add_sub_right_comm, ← sum_sub_distrib]
  congr 1
  apply sum_congr rfl
  intro k _
  rw [Nat.choose_succ_succ, Nat.cast_add, pow_succ]
  ring

def lower : List Box → ℝ
  | [] => 0
  | w::ws => w.1 + lower ws

/-- Group the intervals sharing a width into a binomial sum. Any
remaining widths still act on the same truncated power. -/
theorem differences_group (ws rest : List Box) (d : ℝ)
    (hw : ∀ w ∈ ws, w.2-w.1 = d) (degree : ℕ) (z : ℝ) :
    differences (ws ++ rest) degree z =
      alternating ws.length (fun k => differences rest degree (z-lower ws-d*k)) / d^ws.length := by
  induction ws generalizing z with
  | nil => simp [lower, alternating]
  | cons w ws ih =>
    obtain ⟨hw, hs⟩ := List.forall_mem_cons.mp hw
    change diff w (differences (ws ++ rest) degree) z = _
    rw [diff, ih hs, ih hs, List.length_cons, alternating_succ, lower, hw, pow_succ]
    have h1 : z-w.1-lower ws = z-(w.1+lower ws) := by ring
    have h2 (k : ℕ) : z-w.2-lower ws-d*k = z-(w.1+lower ws)-d*(↑(k+1:ℕ)) := by
      push_cast
      rw [← hw]
      ring
    simp_rw [h1,h2]
    ring

theorem differences_equal_width (ws : List Box) (d : ℝ)
    (hw : ∀ w ∈ ws, w.2-w.1 = d) (degree : ℕ) (z : ℝ) :
    differences ws degree z =
      alternating ws.length (fun k => power degree (z-lower ws-d*k)) / d^ws.length := by
  simpa only [List.append_nil] using differences_group ws [] d hw degree z

/-- Compact clipped density. At the upper endpoint the omitted term
(k=n) vanishes since the degree is positive. -/
def chooseDensity (n : ℕ) (s : ℝ) (w : Box) (z : ℝ) :=
  let width := w.2 - w.1
  let lo := s + n*w.1
  if lo ≤ z ∧ z ≤ s+n*w.2 then
    (∑ k ∈ range n, (-1:ℝ)^k * n.choose k * max (z-lo-width*k) 0 ^ (n-1)) /
      (((n-1).factorial : ℝ) * width^n)
  else 0

private theorem identical (hw : w.1 < w.2) (n : ℕ) :
    weights 1 w n = List.replicate n w := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [weights, scaled, min_eq_left hw.le, max_eq_right hw.le, ih, List.replicate_succ]

private theorem repeated_bounds (w : Box) (n : ℕ) :
    lower (List.replicate n w) = n*w.1 ∧ upper (List.replicate n w) = n*w.2 := by
  induction n with
  | zero => simp [lower, upper]
  | succ n ih =>
    simp only [List.replicate_succ, lower, upper, ih.1, ih.2, Nat.cast_succ]
    constructor <;> ring

theorem chooseDensity_eq (hw : w.1 < w.2) (hn : 2 ≤ n) (s : ℝ) :
    chooseDensity n s w = repeated n s 1 w := by
  funext z
  have hlen : ((weights 1 w n).take (n-2)).length = n-2 := by
    simp [identical hw, min_eq_left (Nat.sub_le _ _)]
  have pos : n-1 ≠ 0 := by omega
  have same : ∀ v ∈ List.replicate n w, v.2 - v.1 = w.2-w.1 := by
    intro v hv
    obtain ⟨_, rfl⟩ := List.mem_replicate.mp hv
    rfl
  unfold repeated density pdf
  rw [hlen, ← weights_split 1 hw hn, identical hw, (repeated_bounds w n).2,
    differences_equal_width _ _ same, (repeated_bounds w n).1, List.length_replicate,
    one_pow, one_mul]
  simp only [sub_le_iff_le_add', sub_sub z s (n*w.1)]
  simp only [chooseDensity, alternating, power, show n-2+1 = n-1 by omega]
  by_cases hu : z ≤ s+n*w.2
  · rw [if_pos hu, sum_range_succ]
    have last : z-(s+n*w.1)-(w.2-w.1)*n ≤ 0 := by linarith
    rw [max_eq_right last, zero_pow pos, zero_div, mul_zero, add_zero]
    by_cases hl : s+n*w.1 ≤ z
    · rw [if_pos ⟨hl, hu⟩, ← div_div]
      simp_rw [sum_div, mul_div_assoc]
    rw [if_neg (fun h => hl h.1), sum_eq_zero, zero_div]
    intro k hk
    have h : z-(s+n*w.1)-(w.2-w.1)*k ≤ 0 :=
      sub_nonpos.mpr ((sub_nonpos.mpr (le_of_not_ge hl)).trans (by have := sub_pos.mpr hw; positivity))
    rw [max_eq_right h, zero_pow pos, zero_div, mul_zero]
  · rw [if_neg hu, if_neg (fun h => hu h.2)]

def chooseLaw (n : ℕ) (s : ℝ) (w : Box) : Option (D ℝ) :=
  match n with
  | 0 => some (.dirac s)
  | 1 => Convolution.law (fun z => Uniform.pdf w.1 w.2 (z-s))
  | k+2 => Convolution.law (chooseDensity (k+2) s w)

theorem chooseLaw_eq (hw : w.1 < w.2) (n : ℕ) (s : ℝ) :
    chooseLaw n s w = walkLaw n s 1 w := by
  match n with
  | 0 => rfl
  | 1 => simp [chooseLaw, walkLaw]
  | k+2 => rw [chooseLaw, walkLaw, chooseDensity_eq hw (by omega)]

#qsym_check_axioms chooseLaw_eq

theorem walk_mass (hm : m ≠ 0) (hw : w.1 < w.2) (s : ℝ) (n : ℕ) :
    massValue (walkLaw n s m w) = some 1 := by
  match n with
  | 0 => rfl
  | 1 => exact (translated _ (m*s) (fun _ => 1)).symm.trans (Uniform.mass_one hw)
  | k+2 => exact repeated_mass hm hw _ _

theorem inspect (hm : m ≠ 0) (hw : w.1 < w.2) (n : ℕ) (s : ℝ) :
    BoundedEq (program (weights m w n) (m^n*s)) (walkLaw n s m w) := by
  match n with
  | 0 => simp only [weights, program, pow_zero, one_mul, walkLaw]; intro; intros; rfl
  | 1 =>
    intro f _ _
    simp [weights, scaled, min_eq_left hw.le, max_eq_right hw.le, program, walkLaw]
    rw [Convolution.applyLaw]
    exact translated (Uniform.pdf w.1 w.2) (m*s) f
  | k+2 => exact observe_walk hm hw (by omega) _

/-- A defined mass witnesses that the stabilized approximant is present.
It need not already be normalized. -/
theorem Evolution.value (h : Evolution n m w F σ terminal) (s : ℝ) {k : ℝ}
    (mass : massValue (Recursion.iterate F (n+1) (σ n s)) = some k) :
    ((Atomic.functionValue (some F)).bind (fun f => (some (σ n s)).bind f)) =
      Recursion.iterate F (n+1) (σ n s) := by
  cases e : Recursion.iterate F (n+1) (σ n s) with
  | none => rw [e] at mass; contradiction
  | some d =>
    have stable : ∀ j, n+1 ≤ j → Recursion.iterate F j (σ n s) = some d :=
      fun j hj => (h.stable n le_rfl s j hj).trans e
    change (Recursion.settle (fun j => Recursion.iterate F j (σ n s))).orElse
      (fun _ => Atomic.kernelValueAt (fun k y => (F k).bind (· y)) (σ n s)) = some d
    rw [Recursion.settle_eq_some (n+1) stable]
    rfl

theorem Walks.value (h : Walks n m w F σ) (s : ℝ) {d : Option (D ℝ)}
    (unroll : TotalEq (Recursion.iterate F (n+1) (σ n s)) d) (hd : massValue d = some 1) :
    TotalEq ((Atomic.functionValue (some F)).bind (fun f => (some (σ n s)).bind f)) d := by
  rw [Evolution.value h s (unroll.mass.trans hd)]
  exact unroll

theorem Walks.solve (h : Walks n m w F σ) (hm : m ≠ 0) (hw : w.1 < w.2)
    (s : ℝ) :
    TotalEq ((Atomic.functionValue (some F)).bind (fun f => (some (σ n s)).bind f))
      (program (weights m w n) (m^n*s)) := by
  exact h.value s (h.unroll hm hw n le_rfl s) ((inspect hm hw n s).mass.trans (walk_mass hm hw s n))

/-- A zero coefficient forgets the accumulator. Each prior innovation has
unit mass and integrates out even if a later score is undefined. -/
def resetLaw (n : ℕ) (s : ℝ) (w : Box) : Option (D ℝ) :=
  if n = 0 then some (.dirac s) else Convolution.law (Uniform.pdf w.1 w.2)

theorem integrate_constant (hw : w.1 < w.2) (r : Option ℝ) :
    partialIntegral volume (fun z => Value.mul (some (Uniform.pdf w.1 w.2 z)) r) = r := by
  cases r with
  | none => simp [partialIntegral, Value.mul, Value.Defined]
  | some c =>
    change partialIntegral volume (fun z => some (Uniform.pdf w.1 w.2 z * c)) = _
    rw [Convolution.partial_of_integrable ((Uniform.integrable _ _).mul_const c),
      Uniform.pairing hw.le, intervalIntegral.integral_const, smul_eq_mul,
      ← mul_assoc, inv_mul_cancel₀ (sub_ne_zero.mpr hw.ne'), one_mul]

theorem Walks.reset (h : Walks n 0 w F σ) (hw : w.1 < w.2)
    (i : ℕ) (hi : i ≤ n) (x : ℝ) :
    TotalEq (Recursion.iterate F (i+1) (σ i x)) (resetLaw i x w) := by
  induction i generalizing x with
  | zero =>
    simp only [resetLaw, if_true, Recursion.iterate, h.stop]
    intro; rfl
  | succ i ih =>
    intro f
    refine (h.row i hi x (Recursion.iterate F (i+1)) f).trans ?_
    rw [Convolution.applyLaw]
    simp_rw [ih (by omega) _ f, zero_mul, zero_add]
    cases i with
    | zero => rfl
    | succ j =>
      simp only [resetLaw, Nat.succ_ne_zero, if_false]
      exact integrate_constant hw _

theorem reset_mass (hw : w.1 < w.2) (n : ℕ) (s : ℝ) :
    massValue (resetLaw n s w) = some 1 := by
  unfold resetLaw
  split
  · rfl
  · exact Uniform.mass_one hw

theorem reset_mean (hw : w.1 < w.2) (n : ℕ) (s : ℝ) :
    ((resetLaw n s w).bind fun d => integrate d (fun y => some y)) =
      some (if n = 0 then s else (w.1+w.2)/2) := by
  unfold resetLaw
  split
  · rfl
  · simpa only [add_zero] using Uniform.shift_mean hw 0

theorem counted_reset (n : ℕ) (s : ℝ) (w : Box) (σ : ℕ → ℝ → ι)
    {input : Option ι} (hw : w.1 < w.2)
    (hi : input = some (σ n s)) (h : Walks n 0 w F σ) :
    BoundedEq ((Atomic.functionValue (some F)).bind (fun f => input.bind f)) (resetLaw n s w) := by
  rw [hi]
  exact fun f _ _ => h.value s (h.reset hw n le_rfl s) (reset_mass hw n s) f

theorem counted_reset_mean (n : ℕ) (s : ℝ) (w : Box) (σ : ℕ → ℝ → ι)
    {input : Option ι} {v : ℝ} (hw : w.1 < w.2)
    (hv : (if n = 0 then s else (w.1+w.2)/2) = v)
    (hi : input = some (σ n s)) (h : Walks n 0 w F σ) :
    ConditionalMean ((Atomic.functionValue (some F)).bind (fun f => input.bind f)) (fun x => x) v := by
  rw [hi]
  have eq := h.value s (h.reset hw n le_rfl s) (reset_mass hw n s)
  refine ⟨1, one_pos, eq.mass.trans (reset_mass hw n s), ?_⟩
  rw [eq (fun x => x), reset_mean hw, hv, one_mul]

#qsym_check_axioms counted_reset
#qsym_check_axioms counted_reset_mean

theorem counted (n : ℕ) (s m : ℝ) (w : Box) (σ : ℕ → ℝ → ι)
    {input : Option ι} (hm : m ≠ 0) (hw : w.1 < w.2) (hn : 2 ≤ n)
    (hi : input = some (σ n s)) (h : Walks n m w F σ) :
    BoundedEq ((Atomic.functionValue (some F)).bind (fun f => input.bind f))
      (Convolution.law (repeated n s m w)) :=
  hi.symm ▸ fun f hf hb => (h.solve hm hw s f).trans (observe_walk hm hw hn s f hf hb)

theorem counted_walk (n : ℕ) (s m : ℝ) (w : Box) (σ : ℕ → ℝ → ι)
    {input : Option ι} (hm : m ≠ 0) (hw : w.1 < w.2)
    (hi : input = some (σ n s)) (h : Walks n m w F σ) :
    BoundedEq ((Atomic.functionValue (some F)).bind (fun f => input.bind f)) (walkLaw n s m w) :=
  hi.symm ▸ fun f hf hb => (h.solve hm hw s f).trans (inspect hm hw n s f hf hb)

open scoped Classical in
def drift (n : ℕ) (m : ℝ) : ℝ := if m = 1 then n else (m^n-1)/(m-1)

theorem drift_succ (n : ℕ) (m : ℝ) : drift (n+1) m = m^n + drift n m := by
  by_cases hm : m = 1
  · simp [drift, hm, add_comm]
  simp only [drift, if_neg hm, pow_succ]
  field_simp [sub_ne_zero.mpr hm]
  ring

theorem weights_mean (n : ℕ) (m : ℝ) (w : Box) :
    mean (weights m w n) = drift n m * ((w.1+w.2)/2) := by
  induction n with
  | zero => simp [weights, mean, drift]
  | succ n ih =>
    rw [weights, mean, ih, drift_succ]
    simp only [scaled, min_add_max]
    ring

theorem counted_mean (n : ℕ) (s m : ℝ) (w : Box) (σ : ℕ → ℝ → ι)
    {input : Option ι} {v : ℝ} (hm : m ≠ 0) (hw : w.1 < w.2)
    (hv : m^n*s + drift n m * ((w.1+w.2)/2) = v)
    (hi : input = some (σ n s)) (h : Walks n m w F σ) :
    ConditionalMean ((Atomic.functionValue (some F)).bind (fun f => input.bind f)) (fun x => x) v := by
  refine ⟨1, one_pos, (counted_walk n s m w σ hm hw hi h).mass.trans (walk_mass hm hw s n), ?_⟩
  rw [hi, h.solve hm hw s (fun x => x), moment (weights_valid hm hw _), weights_mean, hv, one_mul]

#qsym_check_axioms counted
#qsym_check_axioms counted_walk
#qsym_check_axioms counted_mean

theorem affine_update {a b c d : ℝ} {w : Box} (hc : c ≠ 0)
    (hw : (w.2-w.1)⁻¹ = |c|⁻¹ * (b-a)⁻¹)
    (hs : ∀ x, c*x+d ∈ Set.Icc w.1 w.2 ↔ x ∈ Set.Icc a b)
    {p : ℝ → Option ℝ} {k h : ℝ → Option (D ℝ)}
    (hp : ∀ z, p z = some (Uniform.pdf a b z)) (hk : ∀ z, k z = h (c*z+d)) :
    TotalEq (GraphFibre.realBindValue (weightValue (some p) lebesgueValue) (some k))
      (GraphFibre.realBindValue (Convolution.law (Uniform.pdf w.1 w.2)) (some h)) := by
  rw [Convolution.weight_law hp, funext hk]
  exact affine_rows hc hw hs h

def down (i : ℕ) (x : ℝ) : ℕ × (Fin 1 → ℝ) := (i, Fin.cases x Fin.elim0)
def up (b : ℤ) (i : ℕ) (x : ℝ) : ℤ × (Fin 1 → ℝ) := (b-i, Fin.cases x Fin.elim0)

macro "qsym_counted_density" : tactic => `(tactic| (
  first
  | rw [chooseDensity_eq] <;> [skip; norm_num; decide]
  | rw [chooseLaw_eq] <;> [skip; norm_num]
  | skip
))

macro "qsym_counted_mass" : tactic => `(tactic| (
  qsym_counted_density
  (first | apply repeated_mass | apply walk_mass | apply reset_mass) <;> norm_num
))

macro "qsym_counted_begin " n:term:max s:term:max m:term:max u:term:max v:term:max
    state:term:max : tactic => `(tactic| (
  qsym_counted_density
  qsym_loop_evaluate
  first
  | have hz : ($m : ℝ) = 0 := by norm_num
    first
    | apply counted_reset $n $s ($u,$v) $state (by norm_num)
    | apply counted_reset_mean $n $s ($u,$v) $state (by norm_num) (by first | rfl | norm_num)
  | apply counted $n $s $m ($u,$v) $state (by norm_num) (by norm_num) (by decide)
  | apply counted_walk $n $s $m ($u,$v) $state (by norm_num) (by norm_num)
  | apply counted_mean $n $s $m ($u,$v) $state (by norm_num) (by norm_num)
      (by first | rfl | norm_num [drift])
  · norm_num [Functions.castQR, Functions.castZQ, Functions.castNZ, Function1.apply, Tensor.pairValue,
      Tensor.consValue, Tensor.nilValue, down, up] <;> rfl
  constructor
))

open GraphFibre in
theorem image_step {p : Option (D ℝ)} {h k : ℝ → Option (D ℝ)} {d : Option (D ℝ)}
    (hc : pointOf (h 1) - pointOf (h 0) ≠ 0)
    (hh : HasSlope (pointOf (h 1) - pointOf (h 0)) h) (hp : Regular p)
    (tail : TotalEq (realBindValue p (some fun x => k (pointOf (h x)))) d) :
    TotalEq (realBindValue (realBindValue p (some h)) (some k)) d :=
  compose_image _ hc hh hp tail

open GraphFibre in
theorem image_regular {p : Option (D ℝ)} {h : ℝ → Option (D ℝ)}
    (hc : pointOf (h 1) - pointOf (h 0) ≠ 0)
    (hh : HasSlope (pointOf (h 1) - pointOf (h 0)) h) (hp : Regular p) :
    Regular (realBindValue p (some h)) :=
  regular_image _ hc hh hp

macro "qsym_counted_images " a:term:max b:term:max : tactic => `(tactic| (
  repeat' first
  | (first | with_reducible apply image_step | with_reducible apply image_regular)
    · norm_num [GraphFibre.pointOf, Functions.castQR, Functions.castZQ, Functions.castNZ,
        Function1.apply] <;> ring_nf <;> norm_num
    · intro y
      norm_num [GraphFibre.pointOf, Functions.castQR, Functions.castZQ, Functions.castNZ,
        Function1.apply] <;> ring
  | qsym_regular_uniform $a $b
))

macro "qsym_counted_simpa" : tactic => `(tactic| (
  simp [show ∀ (b : ℤ) (i : ℕ), b-i-1 < b by intros; omega, down, up,
    Functions.castNZ, Functions.nonzeroZ, Functions.ltZ, Functions.addZ, Value.not,
    Function1.apply, Function2.apply, Functions.subN, Binding.conditionalValue, Tensor.getValue,
    Tensor.pairValue, Tensor.consValue, Tensor.nilValue, ← sub_sub]
))

macro "qsym_counted_steps " a:term:max b:term:max c:term:max d:term:max u:term:max v:term:max : tactic => `(tactic| (
  · intro i hi x g h he
    qsym_counted_simpa
    apply congrArg (GraphFibre.realBindValue _)
    apply congrArg some
    funext y
    exact he y
  · intro i hi x g
    qsym_counted_simpa
    qsym_counted_images $a $b
    apply affine_update (w := ($u,$v)) (a := $a) (b := $b) (c := $c) (d := $d)
    · norm_num
    · norm_num [abs_div]
    · intro z
      simp only [Set.mem_Icc]
      constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
    · qsym_uniform_weight $a $b
    intro z
    norm_num [GraphFibre.pointOf, Functions.castQR, Functions.castZQ, Functions.castNZ,
      Function1.apply] <;> ring_nf <;> rfl
))

macro "qsym_counted_rows " a:term:max b:term:max c:term:max d:term:max u:term:max v:term:max : tactic => `(tactic| (
  · intro g x
    qsym_counted_simpa
  qsym_counted_steps $a $b $c $d $u $v
))

macro "qsym_counted_spline " n:term:max s:term:max m:term:max
    a:term:max b:term:max c:term:max d:term:max u:term:max v:term:max : tactic => `(tactic| (
  qsym_counted_begin $n $s $m $u $v down
  qsym_counted_rows $a $b $c $d $u $v
))

macro "qsym_range_spline " upper:term:max n:term:max s:term:max m:term:max
    a:term:max b:term:max c:term:max d:term:max u:term:max v:term:max : tactic => `(tactic| (
  qsym_counted_begin $n $s $m $u $v (up $upper)
  qsym_counted_rows $a $b $c $d $u $v
))

end QSym.Distribution.Uniform.Spline
