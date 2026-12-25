import QSym.MixtureBind
import QSym.SplineData

/-! Programs of uniform draws as data. One computation finds what a program
adds up to: with which weights it returns a place that is affine in its
variables, moved by draws from certain ranges. The proof of a report is this
computation, whatever the size of the program. -/
noncomputable section
namespace QSym.Distribution.Uniform.Spline
open MeasureTheory
open RealTerm (Term atomAt)

/-! Affine expressions. -/

/-- A constant, and the coefficients of the variables, the innermost first. -/
abbrev Line := ℚ × List ℚ

namespace Line
def dot : List ℚ → List ℝ → ℝ
  | c :: cs, v :: vs => c * v + dot cs vs
  | _, _ => 0
def value (l : Line) (vs : List ℝ) : ℝ := l.1 + dot l.2 vs

def plus : List ℚ → List ℚ → List ℚ
  | [], ds => ds
  | cs, [] => cs
  | c :: cs, d :: ds => (c + d) :: plus cs ds
def add (k l : Line) : Line := (k.1 + l.1, plus k.2 l.2)
def times (q : ℚ) (l : Line) : Line := (q * l.1, l.2.map (q * ·))
def unit : ℕ → List ℚ
  | 0 => [1]
  | n+1 => 0 :: unit n
def zeros (cs : List ℚ) : Bool := cs.all fun c => decide (c = 0)
def number (l : Line) : Option ℚ := if zeros l.2 then some l.1 else none

/-- An expression over the variables, if it is affine. -/
def of : Term → Option Line
  | .zero => some (0, [])
  | .one => some (1, [])
  | .nat n => some (n, [])
  | .int z => some (z, [])
  | .rat q => some (q, [])
  | .atom i => some (0, unit i)
  | .neg a => (of a).map (times (-1))
  | .inv a => (of a).bind fun k => k.number.map fun q => (q⁻¹, [])
  | .add a b => (of a).bind fun k => (of b).map (add k)
  | .sub a b => (of a).bind fun k => (of b).map fun l => add k (times (-1) l)
  | .mul a b => (of a).bind fun k => (of b).bind fun l =>
    match k.number with
    | some q => some (times q l)
    | none => l.number.map fun q => times q k
  | .div a b => (of a).bind fun k => (of b).bind fun l => l.number.map fun q => times q⁻¹ k
  | .pow a n => (of a).bind fun k => k.number.map fun q => (q ^ n, [])
  | .fn _ _ => none

theorem dot_plus : ∀ (cs ds : List ℚ) (vs : List ℝ), dot (plus cs ds) vs = dot cs vs + dot ds vs
  | [], _, _ => by simp [plus, dot]
  | _ :: _, [], _ => by simp [plus, dot]
  | _ :: _, _ :: _, [] => by simp [plus, dot]
  | c :: cs, d :: ds, v :: vs => by
    simp only [plus, dot, dot_plus cs ds vs]; push_cast; ring

theorem dot_times (q : ℚ) : ∀ (cs : List ℚ) (vs : List ℝ), dot (cs.map (q * ·)) vs = q * dot cs vs
  | [], _ => by simp [dot]
  | _ :: _, [] => by simp [dot]
  | c :: cs, v :: vs => by
    simp only [List.map_cons, dot, dot_times q cs vs]; push_cast; ring

theorem dot_unit : ∀ (i : ℕ) (vs : List ℝ), dot (unit i) vs = atomAt vs i
  | _, [] => by cases ‹ℕ› <;> simp [unit, dot, atomAt]
  | 0, v :: vs => by simp [unit, dot, atomAt]
  | i+1, v :: vs => by simp [unit, dot, atomAt, dot_unit i vs]

theorem dot_zeros : ∀ (cs : List ℚ) (vs : List ℝ), zeros cs = true → dot cs vs = 0
  | [], _, _ => by simp [dot]
  | _ :: _, [], _ => by simp [dot]
  | c :: cs, v :: vs, h => by
    simp only [zeros, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    simp [dot, h.1, dot_zeros cs vs h.2]

theorem value_add (k l : Line) (vs : List ℝ) : (add k l).value vs = k.value vs + l.value vs := by
  simp only [value, add, dot_plus]; push_cast; ring
theorem value_times (q : ℚ) (l : Line) (vs : List ℝ) : (times q l).value vs = q * l.value vs := by
  simp only [value, times, dot_times]; push_cast; ring
theorem number_value {l : Line} {q : ℚ} (h : l.number = some q) (vs : List ℝ) : l.value vs = q := by
  unfold number at h
  split at h
  · rename_i hz
    cases h
    simp [value, dot_zeros _ vs hz]
  · cases h

theorem of_value (vs : List ℝ) : ∀ (t : Term) {l : Line}, of t = some l → t.denote vs = l.value vs := by
  intro t
  induction t with
  | zero => intro l h; cases h; simp [Term.denote, value, dot]
  | one => intro l h; cases h; simp [Term.denote, value, dot]
  | nat n => intro l h; cases h; simp [Term.denote, value, dot]
  | int z => intro l h; cases h; simp [Term.denote, value, dot]
  | rat q => intro l h; cases h; simp [Term.denote, value, dot]
  | atom i => intro l h; cases h; simp [Term.denote, value, dot_unit]
  | neg a iha =>
    intro l h
    obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.1 h
    rw [Term.denote, iha hk, value_times]; push_cast; ring
  | inv a iha =>
    intro l h
    obtain ⟨k, hk, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.1 h
    rw [Term.denote, iha hk, number_value hq]; simp [value, dot]
  | add a b iha ihb =>
    intro l h
    obtain ⟨k, hk, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.1 h
    rw [Term.denote, iha hk, ihb hm, value_add]
  | sub a b iha ihb =>
    intro l h
    obtain ⟨k, hk, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.1 h
    rw [Term.denote, iha hk, ihb hm, value_add, value_times]; push_cast; ring
  | mul a b iha ihb =>
    intro l h
    obtain ⟨k, hk, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨m, hm, h⟩ := Option.bind_eq_some_iff.1 h
    rw [Term.denote, iha hk, ihb hm]
    cases hn : k.number with
    | some q =>
      rw [hn] at h; cases h
      rw [value_times, number_value hn]
    | none =>
      rw [hn] at h
      obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.1 h
      rw [value_times, number_value hq, mul_comm]
  | div a b iha ihb =>
    intro l h
    obtain ⟨k, hk, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨m, hm, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.1 h
    rw [Term.denote, iha hk, ihb hm, value_times, number_value hq]; push_cast; rw [div_eq_inv_mul]
  | pow a n iha =>
    intro l h
    obtain ⟨k, hk, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.1 h
    rw [Term.denote, iha hk, number_value hq]; simp [value, dot]
  | fn => intro l h; cases h
end Line

/-- The value of an expression without variables. -/
def rational (t : Term) : Option ℚ := (Line.of t).bind Line.number
theorem rational_value {t : Term} {q : ℚ} (h : rational t = some q) (vs : List ℝ) : t.denote vs = q := by
  obtain ⟨l, hl, hq⟩ := Option.bind_eq_some_iff.1 h
  rw [Line.of_value vs t hl, Line.number_value hq]

/-! Tests, and their averages over draws. -/

/-- Bounded tests, or affine ones. -/
def Test : Bool → (ℝ → ℝ) → Prop
  | true, f => Measurable f ∧ ∃ C, ∀ x, ‖f x‖ ≤ C
  | false, f => ∃ a c, f = fun x => a * x + c

namespace Test
variable {b : Bool} {f g : ℝ → ℝ}

theorem ofScore (h : Tree.Score f) : ∃ b, Test b f := by
  rcases h with h | ⟨c, rfl⟩
  · exact ⟨true, h⟩
  · exact ⟨false, 1, c, by funext x; ring⟩

theorem line (h : Test b f) (c r : ℝ) : Test b fun x => f (c * x + r) := by
  cases b with
  | true =>
    obtain ⟨m, C, hC⟩ := h
    exact ⟨m.comp ((measurable_const.mul measurable_id).add measurable_const), C, fun x => hC _⟩
  | false =>
    obtain ⟨a, d, rfl⟩ := h
    exact ⟨a * c, a * r + d, by funext x; ring⟩

theorem scale (h : Test b f) (c : ℝ) : Test b fun x => c * f x := by
  cases b with
  | true =>
    obtain ⟨m, C, hC⟩ := h
    exact ⟨measurable_const.mul m, ‖c‖ * C, fun x => by rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hC x) (norm_nonneg _)⟩
  | false =>
    obtain ⟨a, d, rfl⟩ := h
    exact ⟨c * a, c * d, by funext x; ring⟩

theorem add (h : Test b f) (h' : Test b g) : Test b fun x => f x + g x := by
  cases b with
  | true =>
    obtain ⟨m, C, hC⟩ := h
    obtain ⟨n, D, hD⟩ := h'
    exact ⟨m.add n, C + D, fun x => (norm_add_le _ _).trans (add_le_add (hC x) (hD x))⟩
  | false =>
    obtain ⟨a, d, rfl⟩ := h
    obtain ⟨c, e, rfl⟩ := h'
    exact ⟨a + c, d + e, by funext x; ring⟩

theorem zero (b : Bool) : Test b fun _ => 0 := by
  cases b with
  | true => exact ⟨measurable_const, 0, fun _ => by simp⟩
  | false => exact ⟨0, 0, by funext x; ring⟩

/-- The average over one draw. -/
theorem average {w : Box} (hw : w.1 < w.2) (hf : Test b f) :
    ∃ g, Test b g ∧ ∀ t, partialIntegral volume (fun x => Value.mul (some (Uniform.pdf w.1 w.2 x)) (some (f (t+x)))) = some (g t) := by
  cases b with
  | true =>
    obtain ⟨hm, C, hC⟩ := hf
    let h (t x : ℝ) := Uniform.pdf w.1 w.2 x * f (t+x)
    have hi (t : ℝ) : Integrable (h t) :=
      ((Uniform.integrable w.1 w.2).bdd_mul (hm.comp (measurable_const.add measurable_id)).aestronglyMeasurable
        ⟨C, fun x => hC (t+x)⟩).congr (Filter.Eventually.of_forall fun x => mul_comm _ _)
    have hh : Measurable (Function.uncurry h) :=
      ((Uniform.measurable w.1 w.2).comp measurable_snd).mul (hm.comp (measurable_fst.add measurable_snd))
    refine ⟨fun t => ∫ x, h t x, ⟨hh.stronglyMeasurable.integral_prod_right.measurable,
      ∫ x, ‖Uniform.pdf w.1 w.2 x‖ * C, fun t => ?_⟩, fun t => Convolution.partial_of_integrable (hi t)⟩
    refine (norm_integral_le_integral_norm (h t)).trans (integral_mono (hi t).norm
      ((Uniform.integrable w.1 w.2).norm.mul_const C) (fun x => ?_))
    simp only [h, norm_mul]
    exact mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _)
  | false =>
    obtain ⟨a, c, rfl⟩ := hf
    refine ⟨fun t => a * t + (a * ((w.1+w.2)/2) + c), ⟨a, _, rfl⟩, fun t => ?_⟩
    have h1 := Uniform.shift_mean hw t
    have h2 := integrate_constant hw (some c)
    have h3 := partialIntegral_scale_defined volume a _ ⟨_, h1⟩
    rw [h1] at h3
    have h4 := partialIntegral_add_defined volume _ _ ⟨_, h3⟩ ⟨_, h2⟩
    rw [h3, h2] at h4
    refine Eq.trans (congrArg _ (funext fun x => ?_)) (h4.trans (congrArg some ?_))
    · show some _ = some _
      exact congrArg some (by ring)
    · ring
end Test

/-- The average of a test over draws from ranges, at a place. -/
def after (ws : List Box) (f : ℝ → ℝ) (t : ℝ) : ℝ := (Tree.observe (program ws t) f).getD 0

section
variable {b : Bool} {f g : ℝ → ℝ} {ws : List Box}

theorem after_exists (hw : valid ws) (hf : Test b f) : ∃ g, Test b g ∧ ∀ t, Tree.observe (program ws t) f = some (g t) := by
  induction ws with
  | nil => exact ⟨f, hf, fun t => rfl⟩
  | cons w ws ih =>
    obtain ⟨hw, hs⟩ := List.forall_mem_cons.mp hw
    obtain ⟨g, hg, eg⟩ := ih hs
    obtain ⟨q, hq, eq⟩ := Test.average hw hg
    refine ⟨q, hq, fun t => ?_⟩
    unfold Tree.observe at *
    rw [program, Convolution.applyLaw]
    simp_rw [eg]
    exact eq t

theorem after_spec (hw : valid ws) (hf : Test b f) : Test b (after ws f) ∧ ∀ t, Tree.observe (program ws t) f = some (after ws f t) := by
  obtain ⟨g, hg, eg⟩ := after_exists hw hf
  have e : after ws f = g := funext fun t => by rw [after, eg]; rfl
  rw [e]; exact ⟨hg, eg⟩

theorem after_append (hw : valid ws) (hf : Test b f) (us : List Box) (t : ℝ) : after (us ++ ws) f t = after us (after ws f) t :=
  congrArg (Option.getD · 0) (Tree.append (after_spec hw hf).2 us t)

private theorem observe_add {p : Option (D ℝ)} {u v : ℝ} (hf : Tree.observe p f = some u) (hg : Tree.observe p g = some v) :
    Tree.observe p (fun x => f x + g x) = some (u + v) := by
  cases p with
  | none => cases hf
  | some p =>
    have h := integrate_test_add p (fun x => some (f x)) (fun x => some (g x)) ⟨u, hf⟩ ⟨v, hg⟩
    rw [show integrate p (fun x => some (f x)) = some u from hf, show integrate p (fun x => some (g x)) = some v from hg] at h
    exact h

private theorem observe_scale {p : Option (D ℝ)} {u : ℝ} (hf : Tree.observe p f = some u) (c : ℝ) :
    Tree.observe p (fun x => c * f x) = some (c * u) := by
  cases p with
  | none => cases hf
  | some p =>
    have h := integrate_scale_test_defined p c (fun x => some (f x)) ⟨u, hf⟩
    rw [show integrate p (fun x => some (f x)) = some u from hf] at h
    exact h

theorem after_add (hw : valid ws) (hf : Test b f) (hg : Test b g) (t : ℝ) :
    after ws (fun x => f x + g x) t = after ws f t + after ws g t := by
  rw [after, observe_add ((after_spec hw hf).2 t) ((after_spec hw hg).2 t)]; rfl

theorem after_scale (hw : valid ws) (hf : Test b f) (c t : ℝ) : after ws (fun x => c * f x) t = c * after ws f t := by
  rw [after, observe_scale ((after_spec hw hf).2 t) c]; rfl

theorem after_constant (hw : valid ws) (r t : ℝ) : after ws (fun _ => r) t = r := by
  induction ws generalizing t with
  | nil => rfl
  | cons w ws ih =>
    obtain ⟨hw, hs⟩ := List.forall_mem_cons.mp hw
    have test : Test true fun _ : ℝ => r := ⟨measurable_const, ‖r‖, fun _ => le_rfl⟩
    have e : Tree.observe (program (w :: ws) t) (fun _ => r) = some r := by
      have h := (after_spec hs test).2
      unfold Tree.observe at h ⊢
      rw [program, Convolution.applyLaw]
      simp_rw [h, ih hs]
      exact integrate_constant hw (some r)
    rw [after, e]; rfl

/-- A test of an affine image, where the draws are stretched. -/
theorem after_line (hw : valid ws) {c : ℝ} (hc : c ≠ 0) (hf : Test b f) (r t : ℝ) :
    after ws (fun x => f (c * x + r)) t = after (ws.map (scaled c)) f (c * t + r) := by
  induction ws generalizing t with
  | nil => rfl
  | cons w ws ih =>
    obtain ⟨hw, hs⟩ := List.forall_mem_cons.mp hw
    have hs' : valid (ws.map (scaled c)) := by
      intro u hu
      obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hu
      exact scaled_valid hc (hs v hv)
    refine congrArg (Option.getD · 0) ?_
    have h1 := (after_spec hs (hf.line c r)).2
    have h2 := (after_spec hs' hf).2
    have h3 := scale_row hc hw (fun x => program (ws.map (scaled c)) (c * t + r + x)) f
    show Tree.observe (program (w :: ws) t) _ = Tree.observe (program (scaled c w :: ws.map (scaled c)) _) f
    unfold Tree.observe at h1 h2 ⊢
    rw [program, program, Convolution.applyLaw]
    refine Eq.trans ?_ h3
    rw [Convolution.applyLaw]
    refine congrArg _ (funext fun x => ?_)
    rw [h1, ih hs, h2]
    congr 3; ring

/-- A constant is moved into the first range. -/
theorem after_shift (w : Box) (ws : List Box) (f : ℝ → ℝ) (r t : ℝ) :
    after ((w.1+r, w.2+r) :: ws) f t = after (w :: ws) f (t + r) := by
  refine congrArg (Option.getD · 0) ?_
  have h : TotalEq (GraphFibre.realBindValue (Convolution.law (Uniform.pdf w.1 w.2)) (some fun x => program ws (t + (1 * x + r))))
      (GraphFibre.realBindValue (Convolution.law (Uniform.pdf (w.1+r) (w.2+r))) (some fun x => program ws (t + x))) := by
    refine affine_rows (k := fun x => program ws (t + x)) one_ne_zero ?_ fun x => ?_
    · rw [abs_one, inv_one, one_mul, add_sub_add_right_eq_sub]
    · rw [one_mul, Set.mem_Icc, Set.mem_Icc, add_le_add_iff_right, add_le_add_iff_right]
  refine (h f).symm.trans (congrArg (Tree.observe · f) ?_)
  rw [program]
  exact congrArg (fun k => GraphFibre.realBindValue _ (some k)) (funext fun x => by rw [one_mul, add_assoc, add_comm r x])
end

/-! What a program adds up to. -/

/-- A weight, a place, and the ranges of draws that are added to it. -/
structure Leaf where
  weight : ℚ
  place : Line
  boxes : List (ℚ × ℚ)

namespace Leaf
def box (b : ℚ × ℚ) : Box := ((b.1 : ℝ), (b.2 : ℝ))
def proper (l : Leaf) : Prop := ∀ b ∈ l.boxes, b.1 < b.2
theorem proper.valid {l : Leaf} (h : l.proper) : valid (l.boxes.map box) := by
  intro w hw
  obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hw
  exact Rat.cast_lt.2 (h b hb)

/-- What the leaf contributes to the integral of a test. -/
def share (l : Leaf) (vs : List ℝ) (f : ℝ → ℝ) : ℝ := l.weight * after (l.boxes.map box) f (l.place.value vs)

def stretch (c : ℚ) (b : ℚ × ℚ) : ℚ × ℚ := if 0 < c then (c * b.1, c * b.2) else (c * b.2, c * b.1)

/-- The first leaf gives the value of a variable, on which the second depends. -/
def step (x y : Leaf) : Leaf :=
  match y.place with
  | (r, []) => ⟨x.weight * y.weight, (r, []), y.boxes⟩
  | (r, c :: cs) => ⟨x.weight * y.weight, Line.add (r, cs) (Line.times c x.place), (if c = 0 then [] else x.boxes.map (stretch c)) ++ y.boxes⟩

theorem stretch_box {c : ℚ} (hc : c ≠ 0) {b : ℚ × ℚ} (hb : b.1 < b.2) : box (stretch c b) = scaled c (box b) := by
  have hb' : (b.1 : ℝ) < b.2 := Rat.cast_lt.2 hb
  unfold stretch box scaled
  split_ifs with h
  · have h' : (0 : ℝ) < c := Rat.cast_pos.2 h
    have e := (mul_lt_mul_of_pos_left hb' h').le
    rw [min_eq_left e, max_eq_right e]; push_cast; rfl
  · have h' : (c : ℝ) < 0 := Rat.cast_lt_zero.2 (lt_of_le_of_ne (not_lt.1 h) hc)
    have e := (mul_lt_mul_of_neg_left hb' h').le
    rw [min_eq_right e, max_eq_left e]; push_cast; rfl

theorem stretch_proper {c : ℚ} (hc : c ≠ 0) {b : ℚ × ℚ} (hb : b.1 < b.2) : (stretch c b).1 < (stretch c b).2 := by
  unfold stretch
  split_ifs with h
  · exact mul_lt_mul_of_pos_left hb h
  · exact mul_lt_mul_of_neg_left hb (lt_of_le_of_ne (not_lt.1 h) hc)

theorem step_proper {x y : Leaf} (hx : x.proper) (hy : y.proper) : (x.step y).proper := by
  obtain ⟨wy, ⟨r, cs⟩, bs⟩ := y
  cases cs with
  | nil => exact hy
  | cons c cs =>
    intro b hb
    simp only [step] at hb
    rcases List.mem_append.1 hb with hb | hb
    · split_ifs at hb with hc
      · cases hb
      · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hb
        exact stretch_proper hc (hx a ha)
    · exact hy b hb

theorem step_share {x y : Leaf} (hx : x.proper) (hy : y.proper) {b : Bool} {f : ℝ → ℝ} (hf : Test b f) (vs : List ℝ) :
    (x.step y).share vs f = x.weight * after (x.boxes.map box) (fun z => y.share (z :: vs) f) (x.place.value vs) := by
  have wx := hx.valid
  have wy := hy.valid
  obtain ⟨p, ⟨r, cs⟩, bs⟩ := y
  have tests := after_spec wy hf
  cases cs with
  | nil =>
    have e : (fun z => share ⟨p, (r, []), bs⟩ (z :: vs) f) = fun _ => p * after (bs.map box) f r := by
      funext z; simp [share, Line.value, Line.dot]
    rw [e, after_constant wx]
    simp only [share, step, Line.value, Line.dot]
    push_cast; ring_nf
  | cons c cs =>
    have e : (fun z => share ⟨p, (r, c :: cs), bs⟩ (z :: vs) f) =
        fun z => p * after (bs.map box) f (c * z + Line.value (r, cs) vs) := by
      funext z
      simp only [share, Line.value, Line.dot]
      congr 2; ring_nf
    rw [e, after_scale wx (tests.1.line _ _)]
    simp only [share, step, List.map_append, Line.value_add, Line.value_times]
    rw [after_append wy hf]
    by_cases hc : c = 0
    · subst hc
      rw [show (fun x : ℝ => after (bs.map box) f (((0 : ℚ) : ℝ) * x + Line.value (r, cs) vs)) = fun _ => after (bs.map box) f (Line.value (r, cs) vs) by
        funext x; rw [Rat.cast_zero, zero_mul, zero_add], after_constant wx]
      simp only [if_true, List.map_nil, Rat.cast_zero, zero_mul, add_zero]
      push_cast
      show _ * after [] _ _ = _
      rw [show after [] (after (bs.map box) f) (Line.value (r, cs) vs) = after (bs.map box) f (Line.value (r, cs) vs) from rfl]
      ring
    · have hc' : (c : ℝ) ≠ 0 := Rat.cast_ne_zero.2 hc
      rw [after_line wx hc' tests.1, if_neg hc, List.map_map]
      have e : x.boxes.map (box ∘ stretch c) = (x.boxes.map box).map (scaled c) := by
        rw [List.map_map]
        exact List.map_congr_left fun a ha => stretch_box hc (hx a ha)
      rw [e, add_comm ((c : ℝ) * _)]
      push_cast; ring
end Leaf

namespace Leaf
/-- The constant is moved into the first range, if there is one. -/
def gather : Leaf → Leaf
  | ⟨w, p, b :: bs⟩ => ⟨w, (0, p.2), (b.1 + p.1, b.2 + p.1) :: bs⟩
  | l => l

theorem gather_share (l : Leaf) (vs : List ℝ) (f : ℝ → ℝ) : l.gather.share vs f = l.share vs f := by
  obtain ⟨w, p, bs⟩ := l
  cases bs with
  | nil => rfl
  | cons b bs =>
    have e : box (b.1 + p.1, b.2 + p.1) = ((box b).1 + p.1, (box b).2 + p.1) := by
      unfold box; push_cast; rfl
    simp only [gather, share, List.map_cons, e, after_shift, Line.value, Rat.cast_zero, zero_add]
    rw [add_comm (Line.dot p.2 vs)]

/-- The first variable has a certain value. -/
def fix (q : ℚ) (l : Leaf) : Leaf := step ⟨1, (q, []), []⟩ l

theorem fix_share (q : ℚ) {l : Leaf} (h : l.proper) {b : Bool} {f : ℝ → ℝ} (hf : Test b f) (vs : List ℝ) :
    (l.fix q).share vs f = l.share (q :: vs) f := by
  rw [fix, step_share (fun _ hb => by cases hb) h hf]
  simp only [Rat.cast_one, one_mul, List.map_nil, Line.value, Line.dot, add_zero]
  rfl
end Leaf

/-- The integral of a test over all leaves. -/
def total : List Leaf → List ℝ → (ℝ → ℝ) → ℝ
  | [], _, _ => 0
  | l :: ls, vs, f => l.share vs f + total ls vs f

theorem total_append (ks ls : List Leaf) (vs : List ℝ) (f : ℝ → ℝ) : total (ks ++ ls) vs f = total ks vs f + total ls vs f := by
  induction ks with
  | nil => simp [total]
  | cons k ks ih => simp only [List.cons_append, total, ih]; ring

def Proper (ls : List Leaf) : Prop := ∀ l ∈ ls, l.proper

theorem total_test {ls : List Leaf} (h : Proper ls) {b : Bool} {f : ℝ → ℝ} (hf : Test b f) (vs : List ℝ) :
    Test b fun z => total ls (z :: vs) f := by
  induction ls with
  | nil => exact Test.zero b
  | cons l ls ih =>
    refine Test.add ?_ (ih fun k hk => h k (List.mem_cons_of_mem _ hk))
    have wl := (h l List.mem_cons_self).valid
    refine Test.scale ?_ _
    have t := (after_spec wl hf).1
    obtain ⟨p, ⟨r, cs⟩, bs⟩ := l
    cases cs with
    | nil =>
      have := t.line 0 r
      simpa only [Line.value, Line.dot, zero_mul, zero_add, add_zero] using this
    | cons c cs =>
      have := t.line c (Line.value (r, cs) vs)
      refine Eq.mpr (congrArg (Test b) (funext fun z => ?_)) this
      simp only [Line.value, Line.dot]
      congr 1; ring

theorem steps {x : Leaf} (hx : x.proper) {ls : List Leaf} (h : Proper ls) {b : Bool} {f : ℝ → ℝ} (hf : Test b f) (vs : List ℝ) :
    total (ls.map x.step) vs f = x.weight * after (x.boxes.map Leaf.box) (fun z => total ls (z :: vs) f) (x.place.value vs) := by
  induction ls with
  | nil => simp only [List.map_nil, total, after_constant hx.valid]; ring
  | cons l ls ih =>
    have hl := h l List.mem_cons_self
    have hs : Proper ls := fun k hk => h k (List.mem_cons_of_mem _ hk)
    have t1 : Test b fun z => l.share (z :: vs) f := by
      have := total_test (ls := [l]) (fun k hk => by rw [List.mem_singleton.1 hk]; exact hl) hf vs
      simpa only [total, add_zero] using this
    simp only [List.map_cons, total]
    rw [Leaf.step_share hx hl hf, ih hs, after_add hx.valid t1 (total_test hs hf vs)]; ring

theorem total_steps {xs ys : List Leaf} (hx : Proper xs) (hy : Proper ys) {b : Bool} {f : ℝ → ℝ} (hf : Test b f) (vs : List ℝ) :
    total (xs.flatMap fun x => ys.map x.step) vs f = total xs vs fun z => total ys (z :: vs) f := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons, total_append, steps (hx x List.mem_cons_self) hy hf vs, ih fun l hl => hx l (List.mem_cons_of_mem _ hl)]
    rfl

/-- All weights times a number. -/
def weigh (q : ℚ) (ls : List Leaf) : List Leaf := ls.map fun x => ⟨q * x.weight, x.place, x.boxes⟩

theorem weigh_proper (q : ℚ) {ls : List Leaf} (h : Proper ls) : Proper (weigh q ls) := fun l hl => by
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hl
  exact h x hx
theorem total_weigh (q : ℚ) (ls : List Leaf) (vs : List ℝ) (f : ℝ → ℝ) : total (weigh q ls) vs f = q * total ls vs f := by
  induction ls with
  | nil => simp [weigh, total]
  | cons x ls ih =>
    unfold weigh at ih ⊢
    simp only [List.map_cons, total, ih, Leaf.share]; push_cast; ring

/-! Programs. -/

/-- A program of draws. In a bind the second program has one more variable,
which is the atom `0` of its expressions. -/
inductive Draws where
  | point (t : Term)
  | draw (w : Range)
  | bind (d k : Draws)
  | add (d e : Draws)
  | scale (r : Term) (d : Draws)

/-- A range whose ends are numbers in this order. -/
def interval (w : Range) : Option (ℚ × ℚ) :=
  (rational w.1).bind fun a => (rational w.2).bind fun b => if a < b then some (a, b) else none

theorem interval_box {w : Range} {b : ℚ × ℚ} (h : interval w = some b) : b.1 < b.2 ∧ Leaf.box b = boxOf w := by
  obtain ⟨p, hp, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨q, hq, h⟩ := Option.bind_eq_some_iff.1 h
  split_ifs at h with c
  cases h
  exact ⟨c, Prod.ext (rational_value hp []).symm (rational_value hq []).symm⟩

namespace Draws
/-- The program itself. -/
def run : Draws → List ℝ → Option (D ℝ)
  | point t, vs => some (.dirac (t.denote vs))
  | draw w, _ => Convolution.law (Uniform.pdf (w.1.denote []) (w.2.denote []))
  | bind d k, vs => GraphFibre.realBindValue (d.run vs) (some fun y => k.run (y :: vs))
  | add d e, vs => addValue (d.run vs) (e.run vs)
  | scale r d, vs => scaleValue (some (r.denote [])) (d.run vs)

def leaves : Draws → Option (List Leaf)
  | point t => (Line.of t).map fun p => [⟨1, p, []⟩]
  | draw w => (interval w).map fun b => [⟨1, (0, []), [b]⟩]
  | bind d k => d.leaves.bind fun xs => k.leaves.map fun ys => xs.flatMap fun x => ys.map x.step
  | add d e => d.leaves.bind fun xs => e.leaves.map fun ys => xs ++ ys
  | scale r d => (rational r).bind fun q => d.leaves.map (weigh q)

private theorem pairing (d : Option (D ℝ)) (k : ℝ → Option (D ℝ)) (f : ℝ → ℝ) :
    Tree.observe (GraphFibre.realBindValue d (some k)) f = d.bind (fun m => integrate m (fun x => Tree.observe (k x) f)) := by
  unfold Tree.observe
  rw [GraphFibre.realBind_total]
  cases d with
  | none => rfl
  | some d => exact integrate_bind d k _

theorem leaves_spec : ∀ (e : Draws) {ls : List Leaf}, e.leaves = some ls →
    Proper ls ∧ ∀ (vs : List ℝ) {b : Bool} {f : ℝ → ℝ}, Test b f → Tree.observe (e.run vs) f = some (total ls vs f) := by
  intro e
  induction e with
  | point t =>
    intro ls h
    obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.1 h
    refine ⟨fun l hl => ?_, fun vs b f _ => ?_⟩
    · rw [List.mem_singleton.1 hl]; intro b hb; cases hb
    · show some (f (t.denote vs)) = _
      rw [Line.of_value vs t hp]
      simp only [total, Leaf.share, Rat.cast_one, one_mul, add_zero]; rfl
  | draw w =>
    intro ls h
    obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨order, ends⟩ := interval_box ha
    have hp : Leaf.proper ⟨1, (0, []), [a]⟩ := fun b hb => by rw [List.mem_singleton.1 hb]; exact order
    refine ⟨fun l hl => by rw [List.mem_singleton.1 hl]; exact hp, fun vs b f hf => ?_⟩
    have := (after_spec hp.valid hf).2 (Line.value (0, []) vs)
    simp only [total, Leaf.share, Rat.cast_one, one_mul, add_zero, ← this]
    simp only [List.map_cons, List.map_nil, ends, Line.value, Line.dot, Rat.cast_zero, add_zero]
    unfold Tree.observe
    rw [program, Convolution.applyLaw]
    simp only [zero_add]
    rfl
  | bind d k ihd ihk =>
    intro ls h
    obtain ⟨xs, hx, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨ys, hy, rfl⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨px, sx⟩ := ihd hx
    obtain ⟨py, sy⟩ := ihk hy
    refine ⟨fun l hl => ?_, fun vs b f hf => ?_⟩
    · obtain ⟨x, hx, hl⟩ := List.mem_flatMap.1 hl
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hl
      exact Leaf.step_proper (px x hx) (py y hy)
    · show Tree.observe (GraphFibre.realBindValue (d.run vs) (some fun y => k.run (y :: vs))) f = _
      rw [pairing]
      simp_rw [fun y => sy (y :: vs) hf]
      exact (sx vs (total_test py hf vs)).trans (congrArg some (total_steps px py hf vs).symm)
  | add d e ihd ihe =>
    intro ls h
    obtain ⟨xs, hx, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨ys, hy, rfl⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨px, sx⟩ := ihd hx
    obtain ⟨py, sy⟩ := ihe hy
    refine ⟨fun l hl => (List.mem_append.1 hl).elim (px l) (py l), fun vs b f hf => ?_⟩
    have h1 := sx vs hf
    have h2 := sy vs hf
    unfold Tree.observe at h1 h2 ⊢
    rw [run, integrate_addValue, h1, h2, total_append]; rfl
  | scale r d ih =>
    intro ls h
    obtain ⟨q, hq, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨xs, hx, rfl⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨px, sx⟩ := ih hx
    refine ⟨weigh_proper q px, fun vs b f hf => ?_⟩
    have h1 := sx vs hf
    unfold Tree.observe at h1 ⊢
    rw [run, integrate_scaleValue, h1, rational_value hq, total_weigh]; rfl

end Draws

/-! What is shown: exits at places that are affine in the state. A place can
also have constants, which are the variables behind the state. -/

inductive Exits where
  | leaf (c d : Term) (ws : List Range)
  | add (a b : Exits)
  | scale (r : Term) (a : Exits)

def intervals : List Range → Option (List (ℚ × ℚ))
  | [] => some []
  | w :: ws => (interval w).bind fun b => (intervals ws).map (b :: ·)

theorem intervals_boxes : ∀ (ws : List Range) {bs : List (ℚ × ℚ)}, intervals ws = some bs →
    (∀ b ∈ bs, b.1 < b.2) ∧ bs.map Leaf.box = boxes ws
  | [], _, h => by cases h; exact ⟨fun _ hb => (by cases hb), rfl⟩
  | w :: ws, _, h => by
    obtain ⟨b, hb, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨bs, hs, rfl⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨p, e⟩ := interval_box hb
    obtain ⟨ps, es⟩ := intervals_boxes ws hs
    refine ⟨fun a ha => ?_, ?_⟩
    · rcases List.mem_cons.1 ha with rfl | ha
      · exact p
      · exact ps a ha
    · rw [List.map_cons, e, es]; rfl

namespace Exits
def exit (vs : List ℝ) : Exits → Exit
  | leaf c d ws => .leaf (c.denote []) (d.denote vs) (boxes ws)
  | add a b => .add (a.exit vs) (b.exit vs)
  | scale r a => .scale (r.denote []) (a.exit vs)

def leaves : Exits → Option (List Leaf)
  | leaf c d ws => (rational c).bind fun p => (Line.of d).bind fun q => (intervals ws).map fun bs => [⟨1, (q.1, p :: q.2), bs⟩]
  | add a b => a.leaves.bind fun xs => b.leaves.map fun ys => xs ++ ys
  | scale r a => (rational r).bind fun q => a.leaves.map (weigh q)

theorem leaves_spec (vs : List ℝ) : ∀ (a : Exits) {ls : List Leaf}, a.leaves = some ls → Proper ls ∧ (a.exit vs).good ∧
    ∀ (x : ℝ) {b : Bool} {f : ℝ → ℝ}, Test b f → Tree.observe ((a.exit vs).run 0 x 1 (0,1)) f = some (total ls (x :: vs) f) := by
  intro a
  induction a with
  | leaf c d ws =>
    intro ls h
    obtain ⟨p, hp, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨q, hq, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨bs, hb, rfl⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨order, ends⟩ := intervals_boxes ws hb
    have pl : Leaf.proper ⟨1, (q.1, p :: q.2), bs⟩ := order
    have good : valid (boxes ws) := ends ▸ pl.valid
    refine ⟨fun l hl => by rw [List.mem_singleton.1 hl]; exact pl, good, fun x b f hf => ?_⟩
    simp only [exit, Exit.run, Exit.fold, terminalBoxes, pow_zero, one_mul, total, Leaf.share, Rat.cast_one, add_zero, ends,
      Line.value, Line.dot, rational_value hp [], Line.of_value vs d hq]
    rw [(after_spec good hf).2]
    congr 2; ring
  | add a b iha ihb =>
    intro ls h
    obtain ⟨xs, hx, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨ys, hy, rfl⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨px, gx, sx⟩ := iha hx
    obtain ⟨py, gy, sy⟩ := ihb hy
    refine ⟨fun l hl => (List.mem_append.1 hl).elim (px l) (py l), ⟨gx, gy⟩, fun x b f hf => ?_⟩
    have h1 := sx x hf
    have h2 := sy x hf
    unfold Tree.observe Exit.run at h1 h2 ⊢
    rw [exit, Exit.fold, integrate_addValue, h1, h2, total_append]; rfl
  | scale r a ih =>
    intro ls h
    obtain ⟨q, hq, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨xs, hx, rfl⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨px, gx, sx⟩ := ih hx
    refine ⟨weigh_proper q px, gx, fun x b f hf => ?_⟩
    have h1 := sx x hf
    unfold Tree.observe Exit.run at h1 ⊢
    rw [exit, Exit.fold, integrate_scaleValue, h1, rational_value hq, total_weigh]; rfl
end Exits

def sameLine : List ℚ → List ℚ → Bool
  | [], ds => Line.zeros ds
  | c :: cs, [] => Line.zeros (c :: cs)
  | c :: cs, d :: ds => decide (c = d) && sameLine cs ds

theorem sameLine_dot : ∀ (cs ds : List ℚ), sameLine cs ds = true → ∀ vs, Line.dot cs vs = Line.dot ds vs
  | [], ds, h, vs => by rw [Line.dot_zeros ds vs h]; simp [Line.dot]
  | c :: cs, [], h, vs => by rw [Line.dot_zeros _ vs h]; simp [Line.dot]
  | _ :: _, _ :: _, _, [] => by simp [Line.dot]
  | c :: cs, d :: ds, h, v :: vs => by
    simp only [sameLine, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [Line.dot, h.1, sameLine_dot cs ds h.2 vs]

def Leaf.same (x y : Leaf) : Bool :=
  decide (x.weight = y.weight) && decide (x.place.1 = y.place.1) && sameLine x.place.2 y.place.2 && decide (x.boxes = y.boxes)

def sameLeaves : List Leaf → List Leaf → Bool
  | [], [] => true
  | x :: xs, y :: ys => x.same y && sameLeaves xs ys
  | _, _ => false

theorem sameLeaves_total : ∀ (xs ys : List Leaf), sameLeaves xs ys = true → ∀ vs f, total xs vs f = total ys vs f
  | [], [], _, _, _ => rfl
  | [], _ :: _, h, _, _ => by cases h
  | _ :: _, [], h, _, _ => by cases h
  | x :: xs, y :: ys, h, vs, f => by
    simp only [sameLeaves, Leaf.same, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
    simp only [total, Leaf.share, Line.value, h1, h2, h4, sameLine_dot _ _ h3, sameLeaves_total xs ys h5]

theorem total_gather (ls : List Leaf) (vs : List ℝ) (f : ℝ → ℝ) : total (ls.map Leaf.gather) vs f = total ls vs f := by
  induction ls with
  | nil => rfl
  | cons l ls ih => simp only [List.map_cons, total, Leaf.gather_share, ih]

theorem total_fix (q : ℚ) {ls : List Leaf} (h : Proper ls) {b : Bool} {f : ℝ → ℝ} (hf : Test b f) (vs : List ℝ) :
    total (ls.map (Leaf.fix q)) vs f = total ls (q :: vs) f := by
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    simp only [List.map_cons, total, Leaf.fix_share q (h l List.mem_cons_self) hf, ih fun k hk => h k (List.mem_cons_of_mem _ hk)]

namespace Draws
/-- Two lists of leaves that are known and the same. -/
def matched : Option (List Leaf) → Option (List Leaf) → Bool
  | some xs, some ys => sameLeaves xs ys
  | _, _ => false

theorem matched_spec {u v : Option (List Leaf)} (h : matched u v = true) : ∃ xs ys, u = some xs ∧ v = some ys ∧ sameLeaves xs ys = true := by
  cases u <;> cases v
  · cases h
  · cases h
  · cases h
  · exact ⟨_, _, rfl, rfl, h⟩

/-- A program and what is shown have the same leaves, in the same order. -/
def agree (e : Draws) (a : Exits) : Bool := matched e.leaves a.leaves

/-- The same for a program without a state, where the ranges have taken up the constants. -/
def collects (e : Draws) (a : Exits) : Bool := matched (e.leaves.map (·.map Leaf.gather)) a.leaves

variable (e : Draws) (a : Exits)

theorem stop (vs : List ℝ) (x : ℝ) (h : e.agree a = true) : Stop (e.run (x :: vs)) x (a.exit vs) := by
  obtain ⟨xs, ys, hx, hy, h⟩ := matched_spec h
  intro f hf
  obtain ⟨b, hb⟩ := Test.ofScore hf
  rw [(leaves_spec e hx).2 (x :: vs) hb, (a.leaves_spec vs hy).2.2 x hb, sameLeaves_total xs ys h]

theorem gathered (vs : List ℝ) (x : ℝ) (h : e.collects a = true) : Stop (e.run (x :: vs)) x (a.exit vs) := by
  obtain ⟨_, ys, hg, hy, h⟩ := matched_spec h
  obtain ⟨xs, hx, rfl⟩ := Option.map_eq_some_iff.1 hg
  intro f hf
  obtain ⟨b, hb⟩ := Test.ofScore hf
  rw [(leaves_spec e hx).2 (x :: vs) hb, (a.leaves_spec vs hy).2.2 x hb, ← sameLeaves_total _ ys h, total_gather]

theorem _root_.QSym.Distribution.Uniform.Spline.Exits.good (vs : List ℝ) {u : Option (List Leaf)} (h : matched u a.leaves = true) : (a.exit vs).good := by
  obtain ⟨_, _, _, hy, _⟩ := matched_spec h
  exact (a.leaves_spec vs hy).2.1

/-- What is shown is a law. -/
theorem _root_.QSym.Distribution.Uniform.Spline.Exits.sound (vs : List ℝ) (h : a.leaves.isSome = true) : (a.exit vs).good := by
  obtain ⟨_, hy⟩ := Option.isSome_iff_exists.1 h
  exact (a.leaves_spec vs hy).2.1

/-- A program with one leaf is the sum of its draws. -/
theorem model (c d : Term) (ws : List Range) (vs : List ℝ) (x : ℝ) (h : e.agree (.leaf c d ws) = true) :
    Tree.Model (e.run (x :: vs)) (boxes ws) (fun y => y) (c.denote [] * x + d.denote vs) := fun f hf => by
  have := e.stop (.leaf c d ws) vs x h f hf
  simpa only [Exits.exit, Exit.run, Exit.fold, terminalBoxes, pow_zero, one_mul] using this

theorem sum (ws : List Range) (h : e.collects (.leaf .zero .zero ws) = true) : Tree.Model (e.run [0]) (boxes ws) (fun y => y) 0 := fun f hf => by
  have := e.gathered (.leaf .zero .zero ws) [] 0 h f hf
  simpa only [Exits.exit, Exit.run, Exit.fold, terminalBoxes, pow_zero, one_mul, Term.denote, mul_zero, add_zero] using this

/-- A program without a loop as a part of a mixture. It has no state, for which `0` stands. -/
theorem component (vs : List ℝ) {p : Option (D ℝ)} (hp : p = e.run (0 :: vs)) (h : e.collects a = true) :
    Mixture.Model p (.point 0 (a.exit vs)) := hp ▸ .point (a.good vs h) (e.gathered a vs 0 h)

/-! A program whose results are marked as successes. -/

def markedRun : Draws → List ℝ → Option (D (D ℝ))
  | point t, vs => some (.dirac (.dirac (t.denote vs)))
  | draw _, _ => none
  | bind d k, vs => bindValue (d.run vs) (some fun y => k.markedRun (y :: vs))
  | add d e, vs => addValue (d.markedRun vs) (e.markedRun vs)
  | scale r d, vs => scaleValue (some (r.denote [])) (d.markedRun vs)

/-- Every result is a point that the program returns. -/
def returns : Draws → Bool
  | point _ => true
  | draw _ => false
  | bind _ k => k.returns
  | add d e => d.returns && e.returns
  | scale _ d => d.returns

theorem marks : ∀ (e : Draws) (vs : List ℝ), e.returns = true → Marks (e.markedRun vs) (e.run vs)
  | point _, _, _ => Marks.point _
  | draw _, _, h => by cases h
  | bind _ k, vs, h => Marks.step _ fun y => marks k (y :: vs) h
  | add d e, vs, h => fun f g hg => by
    simp only [returns, Bool.and_eq_true] at h
    rw [markedRun, run, integrate_addValue, integrate_addValue, marks d vs h.1 f g hg, marks e vs h.2 f g hg]
  | scale _ d, vs, h => fun f g hg => by
    rw [markedRun, run, integrate_scaleValue, integrate_scaleValue, marks d vs h f g hg]

#qsym_check_axioms stop
#qsym_check_axioms sum
#qsym_check_axioms component
#qsym_check_axioms marks
end Draws
end QSym.Distribution.Uniform.Spline
