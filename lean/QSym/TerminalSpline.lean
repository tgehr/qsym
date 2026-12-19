import QSym.CountedSpline
import QSym.SplineTree

/-! A uniform walk may return a continuation of its final state, including
another sum of independent uniforms. The induction carries the test function
through each update. Only the terminal continuation needs to be compared on
bounded measurable scores and translations of the identity. -/
noncomputable section
namespace QSym.Distribution.Uniform.Spline
open MeasureTheory

/-- Place the last two intervals at the base of the spline recurrence.
Short lists have a direct law, including the atom at the empty sum. -/
def shiftedLaw (ws : List Box) (t : ℝ) : Option (D ℝ) :=
  match ws.reverse with
  | [] => some (.dirac t)
  | [w] => Convolution.law (fun z => Uniform.pdf w.1 w.2 (z-t))
  | q::p::rs => Convolution.law (fun z => density rs.reverse p q (z-t))

theorem shiftedLaw_spec {ws : List Box} (hw : valid ws) (t : ℝ) :
    BoundedEq (program ws t) (shiftedLaw ws t) ∧ massValue (shiftedLaw ws t) = some 1 := by
  unfold shiftedLaw
  cases h : ws.reverse with
  | nil =>
    have he := congrArg List.reverse h
    simp only [List.reverse_reverse, List.reverse_nil] at he
    subst ws
    exact ⟨fun _ _ _ => rfl,rfl⟩
  | cons q qs =>
    cases qs with
    | nil =>
      have he := congrArg List.reverse h
      simp only [List.reverse_reverse, List.reverse_cons, List.reverse_nil, List.nil_append] at he
      subst ws
      refine ⟨?_, (translated _ t (fun _ => 1)).symm.trans (Uniform.mass_one (hw q (by simp)))⟩
      intro f _ _
      rw [program,Convolution.applyLaw]
      exact translated _ t f
    | cons p rs =>
      have he := congrArg List.reverse h
      simp only [List.reverse_reverse, List.reverse_cons, List.append_assoc, List.cons_append,
        List.nil_append] at he
      subst ws
      have hr : valid rs.reverse := fun x hx => hw x (List.mem_append_left _ hx)
      have hp := hw p (by simp)
      have hq := hw q (by simp)
      refine ⟨?_, (translated _ t (fun _ => 1)).symm.trans (conserved hp hq hr)⟩
      intro f hf hb
      rw [← translated,density_eq hp hq hr]
      exact observe hp hq hr t f hf hb

/-- With i further steps the new draw contributes c*m^i. A zero
coefficient contributes no interval and the draw integrates to one. -/
def terminalBoxes (m : ℝ) (w : Box) (c : ℝ) (ws : List Box) : ℕ → List Box
  | 0 => ws
  | i+1 => if c*m^i = 0 then terminalBoxes m w c ws i
           else scaled (c*m^i) w :: terminalBoxes m w c ws i

def terminalMean (n : ℕ) (s m : ℝ) (w : Box) (c d : ℝ) (ws : List Box) : ℝ :=
  c*(m^n*s + drift n m * ((w.1+w.2)/2)) + d + mean ws

variable {ι : Type} {n : ℕ} {m : ℝ} {w : Box} {F : Walk ι} {σ : ℕ → ℝ → ι}
variable {c d : ℝ} {ws : List Box}

theorem terminalBoxes_valid (hw : w.1 < w.2) (hs : valid ws) (n : ℕ) :
    valid (terminalBoxes m w c ws n) := by
  induction n with
  | zero => exact hs
  | succ n ih =>
    rw [terminalBoxes]
    split
    · exact ih
    · rename_i hn
      exact List.forall_mem_cons.mpr ⟨scaled_valid hn hw,ih⟩

/-- With n identical widths there are n+1 outer choices of endpoint.
A remaining suffix keeps its own differences, so the k=n term need not
vanish at points inside the support. -/
def groupedDensity (n : ℕ) (width start : ℝ) (rest : List Box) (z : ℝ) :=
  if start + lower rest ≤ z ∧ z ≤ start + n*width + upper rest then
    alternating n (fun k => differences rest (n+rest.length-2) (z-start-width*k)) / width^n
  else 0

private theorem below {xs : List Box} (hx : valid xs) {z : ℝ} (hz : z ≤ lower xs)
    (k : ℕ) : differences xs k z = 0 := by
  induction xs generalizing z with
  | nil =>
    change z ≤ 0 at hz
    simp [differences, power, max_eq_right hz]
  | cons w ws ih =>
    obtain ⟨hw,hs⟩ := List.forall_mem_cons.mp hx
    change diff w (differences ws k) z = 0
    rw [lower] at hz
    rw [diff, ih hs (by linarith), ih hs (by linarith), sub_self, mul_zero]

private theorem shifted_many (xs : List Box) (t : ℝ) (h : 2 ≤ xs.length) :
    shiftedLaw xs t = Convolution.law (fun z =>
      if z-t ≤ upper xs then differences xs (xs.length-2) (z-t) else 0) := by
  unfold shiftedLaw
  have hr : 2 ≤ xs.reverse.length := by simpa
  cases e : xs.reverse with
  | nil => simp [e] at hr
  | cons q qs =>
    cases qs with
    | nil => simp [e] at hr
    | cons p rs =>
      have he := congrArg List.reverse e
      simp only [List.reverse_reverse,List.reverse_cons,List.append_assoc,List.cons_append,
        List.nil_append] at he
      rw [he]
      simp [density,pdf]

theorem shifted_group (xs ys : List Box) (r t : ℝ)
    (hw : ∀ w ∈ xs, w.2-w.1 = r)
    (hv : valid (xs ++ ys)) (hn : 2 ≤ xs.length + ys.length) :
    shiftedLaw (xs ++ ys) t =
      Convolution.law (groupedDensity xs.length r (t+lower xs) ys) := by
  have hu : upper (xs ++ ys) = lower xs + xs.length * r + upper ys := by
    clear hv hn
    induction xs with
    | nil => simp [lower,upper]
    | cons w ws ih =>
      obtain ⟨hw,ht⟩ := List.forall_mem_cons.mp hw
      simp only [List.cons_append,upper,ih ht,lower,List.length_cons,Nat.cast_succ]
      rw [← hw]
      ring
  rw [shifted_many _ t (by simpa only [List.length_append] using hn)]
  apply congrArg Convolution.law
  funext z
  unfold groupedDensity
  have hupper : z-t ≤ upper (xs ++ ys) ↔ z ≤ t+lower xs+xs.length*r+upper ys := by
    rw [hu]; constructor <;> intro <;> linarith
  simp only [hupper]
  by_cases hlo : t+lower xs+lower ys ≤ z
  · simp only [hlo,true_and,differences_group xs ys r hw,List.length_append,
      sub_sub z t (lower xs)]
  · have hl : lower (xs ++ ys) = lower xs + lower ys := by
      clear hw hv hn hu hupper hlo
      induction xs with
      | nil => simp [lower]
      | cons w ws ih => simp [lower,ih,add_assoc]
    have hzero := below hv (z := z-t) (by rw [hl]; linarith)
    simp [hlo,hzero]

private theorem terminal_shape (hm : |m| = 1) (hc : c ≠ 0) (w : Box) (hw : w.1 < w.2) (n : ℕ) :
    let xs := terminalBoxes m w c [] n
    let r := |c| * (w.2-w.1)
    xs.length = n ∧ (∀ u ∈ xs, u.2-u.1 = r) ∧
      lower xs = c*drift n m*((w.1+w.2)/2) - n*r/2 := by
  dsimp only
  have hn : m ≠ 0 := by intro h; simp [h] at hm
  have scale (k : ℕ) : |c*m^k| = |c| := by rw [abs_mul,abs_pow,hm,one_pow,mul_one]
  induction n with
  | zero => simp [terminalBoxes, lower, drift]
  | succ n ih =>
    have hne := mul_ne_zero hc (pow_ne_zero n hn)
    rw [terminalBoxes,if_neg hne,List.length_cons,ih.1,List.forall_mem_cons,lower,ih.2.2,
      drift_succ,Nat.cast_succ]
    have eq := scale n
    refine ⟨rfl,⟨?_,ih.2.1⟩,?_⟩ <;>
      rcases lt_or_gt_of_ne hne with he | he
    all_goals
      first
      | rw [abs_of_neg he] at eq
        simp only [scaled, min_eq_right (mul_le_mul_of_nonpos_left hw.le he.le),
          max_eq_left (mul_le_mul_of_nonpos_left hw.le he.le)]
        rw [←eq]; ring
      | rw [abs_of_pos he] at eq
        simp only [scaled,min_eq_left (mul_le_mul_of_nonneg_left hw.le he.le),
          max_eq_right (mul_le_mul_of_nonneg_left hw.le he.le)]
        rw [←eq]; ring

private theorem terminal_append (n : ℕ) (m : ℝ) (w : Box) (c : ℝ) (ws : List Box) :
    terminalBoxes m w c ws n = terminalBoxes m w c [] n ++ ws := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [terminalBoxes,terminalBoxes,ih]
    split <;> rfl

def terminalLaw (n : ℕ) (s m : ℝ) (w : Box) (c d : ℝ) (ws : List Box) : Option (D ℝ) :=
  if |m| = 1 ∧ c ≠ 0 ∧ 2 ≤ n + ws.length then
    let width := |c| * (w.2-w.1)
    let start := c*(m^n*s + drift n m * ((w.1+w.2)/2)) + d - n*width/2
    Convolution.law (groupedDensity n width start ws)
  else shiftedLaw (terminalBoxes m w c ws n) (c*(m^n*s)+d)

theorem terminal_eq (n : ℕ) (s m : ℝ) (w : Box) (c d : ℝ) (ws : List Box)
    (hw : w.1 < w.2) (hs : valid ws) :
    terminalLaw n s m w c d ws = shiftedLaw (terminalBoxes m w c ws n) (c*(m^n*s)+d) := by
  unfold terminalLaw
  split
  · rename_i h
    obtain ⟨hm,hc,hlen⟩ := h
    obtain ⟨hl,hwid,hlow⟩ := terminal_shape hm hc w hw n
    have hv := terminalBoxes_valid (c := c) (m := m) hw hs n
    rw [terminal_append] at hv ⊢
    rw [shifted_group _ _ _ _ hwid hv (by rwa [hl]),hl,hlow]
    dsimp only
    congr 3
    ring
  · rfl

#qsym_check_axioms terminal_eq

theorem terminal_mass (hw : w.1 < w.2) (hs : valid ws) (s : ℝ) :
    massValue (terminalLaw n s m w c d ws) = some 1 := by
  rw [terminal_eq n s m w c d ws hw hs]
  exact (shiftedLaw_spec (terminalBoxes_valid hw hs n) _).2

theorem terminalBoxes_mean (n : ℕ) :
    mean (terminalBoxes m w c ws n) = c*drift n m*((w.1+w.2)/2) + mean ws := by
  induction n with
  | zero => simp [terminalBoxes, drift]
  | succ n ih =>
    rw [terminalBoxes, drift_succ, mul_add c]
    split
    · rename_i h
      rw [h, zero_add, ih]
    · rw [mean,ih]
      simp only [scaled,min_add_max]
      ring

def atStop (F : Walk ι) (σ : ℕ → ℝ → ι) (x : ℝ) :=
  (F (fun _ => none)).bind (· (σ 0 x))

theorem Evolution.terminalModel (h : Evolution n m w F σ (atStop F σ))
    (hw : w.1 < w.2) (stop : ∀ x, Tree.Model (atStop F σ x) ws id (c*x+d))
    (i : ℕ) (hi : i ≤ n) (x : ℝ) :
    Tree.Model (Recursion.iterate F (i+1) (σ i x))
      (terminalBoxes m w c ws i) id (c*(m^i*x)+d) := by
  induction i generalizing x with
  | zero =>
    simp only [terminalBoxes, pow_zero, one_mul, Recursion.iterate, h.stop]
    exact stop x
  | succ i ih =>
    intro f hf
    unfold Tree.observe
    simp only [id_eq]
    refine (h.row i hi x (Recursion.iterate F (i+1)) f).trans ?_
    have step (z : ℝ) := ih (by omega) (m*x+z) f hf
    unfold Tree.observe at step
    simp only [id_eq] at step
    have shift (z : ℝ) : c*(m^i*(m*x+z))+d = (c*(m^(i+1)*x)+d)+(c*m^i)*z := by
      rw [pow_succ]; ring
    rw [terminalBoxes]
    split
    · rename_i hz
      rw [Convolution.applyLaw]
      simp_rw [step,shift,hz,zero_mul,add_zero]
      exact integrate_constant hw _
    · rename_i hn
      rw [program]
      refine Eq.trans ?_ (scale_row hn hw
        (fun y => program (terminalBoxes m w c ws i) (c*(m^(i+1)*x)+d+y)) f)
      rw [Convolution.applyLaw, Convolution.applyLaw]
      apply congrArg (partialIntegral volume)
      funext z
      rw [step, shift]

theorem terminal_report (n : ℕ) (s m : ℝ) (w : Box) (c d : ℝ) (ws : List Box)
    (σ : ℕ → ℝ → ι) {input : Option ι}
    (hw : w.1 < w.2) (hs : valid ws) (hi : input = some (σ n s))
    (h : Evolution n m w F σ (atStop F σ))
    (stop : ∀ x, Tree.Model (atStop F σ x) ws id (c*x+d)) :
    BoundedEq ((Atomic.functionValue (some F)).bind (fun f => input.bind f))
      (terminalLaw n s m w c d ws) := by
  have model := h.terminalModel hw stop n le_rfl s
  have spec := shiftedLaw_spec (terminalBoxes_valid (c := c) (m := m) hw hs n) (c*(m^n*s)+d)
  have bound : BoundedEq (Recursion.iterate F (n+1) (σ n s))
      (shiftedLaw (terminalBoxes m w c ws n) (c*(m^n*s)+d)) :=
    fun f hf hb => (model f (Or.inl ⟨hf,hb⟩)).trans (spec.1 f hf hb)
  rw [terminal_eq n s m w c d ws hw hs, hi, h.value s (bound.mass.trans spec.2)]
  exact bound

theorem terminal_mean (n : ℕ) (s m : ℝ) (w : Box) (c d : ℝ) (ws : List Box)
    (σ : ℕ → ℝ → ι) {input : Option ι} {v : ℝ}
    (hw : w.1 < w.2) (hs : valid ws) (hv : terminalMean n s m w c d ws = v)
    (hi : input = some (σ n s))
    (h : Evolution n m w F σ (atStop F σ))
    (stop : ∀ x, Tree.Model (atStop F σ x) ws id (c*x+d)) :
    ConditionalMean ((Atomic.functionValue (some F)).bind (fun f => input.bind f))
      (fun x => x) v := by
  have hm := (terminal_report n s m w c d ws σ hw hs hi h stop).mass.trans (terminal_mass hw hs s)
  refine ⟨1,one_pos,hm,?_⟩
  rw [hi,one_mul,← hv]
  have model := h.terminalModel hw stop n le_rfl s
  have he := model (fun x => x) (Or.inr ⟨0,by simp⟩)
  unfold Tree.observe at he
  simp only [id_eq] at he
  rw [h.value s (by
    have h0 := model (fun _ => 1) (Or.inl ⟨measurable_const,1,by simp⟩)
    exact h0.trans ((shiftedLaw_spec (terminalBoxes_valid hw hs _) _).1.mass.trans
      (shiftedLaw_spec (terminalBoxes_valid hw hs _) _).2)),
    he, moment (terminalBoxes_valid hw hs n), terminalBoxes_mean]
  unfold terminalMean
  congr 1
  ring

theorem Tree.uniform (a b : ℝ) {p : ℝ → Option ℝ}
    (hp : ∀ x, p x = some (Uniform.pdf a b x)) :
    Tree.Model (weightValue (some p) lebesgueValue) [(a,b)] id 0 := by
  simpa using Tree.draw a b 1 0 (u := a) (v := b) (t := 0) hp one_ne_zero
    (by simp) (by intro x; simp)

#qsym_check_axioms terminal_mass
#qsym_check_axioms terminal_report
#qsym_check_axioms terminal_mean

macro "qsym_terminal_mass" : tactic => `(tactic| (
  apply terminal_mass
  · norm_num
  · qsym_spline_ranges
))

macro "qsym_tree_uniform " a:term:max b:term:max : tactic => `(tactic| (
  simp only [zero_mul,zero_add]
  apply Tree.uniform $a $b
  qsym_uniform_weight $a $b
))

macro "qsym_terminal_begin " n:term:max s:term:max m:term:max u:term:max v:term:max
    c:term:max d:term:max ws:term:max state:term:max : tactic => `(tactic| (
  qsym_loop_evaluate
  first
  | apply terminal_report $n $s $m ($u,$v) $c $d $ws $state (by norm_num) (by qsym_spline_ranges)
  | apply terminal_mean $n $s $m ($u,$v) $c $d $ws $state (by norm_num) (by qsym_spline_ranges)
      (by first | rfl | norm_num [terminalMean,mean,drift])
  · norm_num [Functions.castQR, Functions.castZQ, Functions.castNZ, Function1.apply, Tensor.pairValue,
      Tensor.consValue, Tensor.nilValue, down, up] <;> rfl
  constructor
  · intro g x
    unfold atStop
    qsym_counted_simpa
))

-- Keep the list of target boxes syntactically intact. Its prefixes
-- are consumed by the tree proof, before normalizing any fractions.
macro "qsym_terminal_stop" : tactic => `(tactic| (
  conv =>
    arg 1
    unfold atStop
    simp [down, up, Functions.castNZ, Functions.nonzeroZ, Functions.ltZ, Value.not,
      Function1.apply, Function2.apply, Binding.conditionalValue, Tensor.getValue,
      Tensor.pairValue, Tensor.consValue, Tensor.nilValue]
))

macro "qsym_terminal_spline " n:term:max s:term:max m:term:max
    a:term:max b:term:max c:term:max d:term:max u:term:max v:term:max
    r:term:max t:term:max ws:term:max : tactic => `(tactic| (
  qsym_terminal_begin $n $s $m $u $v $r $t $ws down
  qsym_counted_steps $a $b $c $d $u $v
))

macro "qsym_terminal_range " upper:term:max n:term:max s:term:max m:term:max
    a:term:max b:term:max c:term:max d:term:max u:term:max v:term:max
    r:term:max t:term:max ws:term:max : tactic => `(tactic| (
  qsym_terminal_begin $n $s $m $u $v $r $t $ws (up $upper)
  qsym_counted_steps $a $b $c $d $u $v
))

end QSym.Distribution.Uniform.Spline
