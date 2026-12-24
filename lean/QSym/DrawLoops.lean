import QSym.DrawData
import QSym.SplineImage
import QSym.OrbitInput
import QSym.LazyWalk

/-! Counted loops of uniform draws. The body of a loop is two programs of draws:
that of the last rank, and that of a round, which calls the loop at its results.
What a round adds up to decides which law the loop has. -/
noncomputable section
namespace QSym.Distribution.Uniform.Spline
open RealTerm (Term)
open GraphFibre

namespace Draws
variable {ι : Type}

/-- The program with a call of `g` at each of its results. -/
def calls (g : ℝ → Option (D ℝ)) : Draws → List ℝ → Option (D ℝ)
  | point t, vs => g (t.denote vs)
  | draw _, _ => none
  | bind d k, vs => realBindValue (d.run vs) (some fun y => k.calls g (y :: vs))
  | add d e, vs => addValue (d.calls g vs) (e.calls g vs)
  | scale r d, vs => scaleValue (some (r.denote [])) (d.calls g vs)

theorem advance (σ : ℝ → ι) : ∀ (e : Draws) (vs : List ℝ), e.returns = true →
    Tree.Advance (fun g => e.calls (fun y => g (σ y)) vs) σ (e.run vs)
  | point _, _, _ => .call rfl
  | draw _, _, h => by cases h
  | bind _ k, vs, h => .bind fun y => advance σ k (y :: vs) h
  | add d e, vs, h => by
    simp only [returns, Bool.and_eq_true] at h
    have hd := advance σ d vs h.1
    have he := advance σ e vs h.2
    refine ⟨fun g k hg => congrArg₂ addValue (hd.reads g k hg) (he.reads g k hg), fun g f t ht => ?_⟩
    have h1 := hd.test g f t ht
    have h2 := he.test g f t ht
    unfold Tree.observe at h1 h2 ⊢
    simp only [calls, run, integrate_addValue, h1, h2]
  | scale r d, vs, h => by
    have hd := advance σ d vs h
    refine ⟨fun g k hg => congrArg (scaleValue _) (hd.reads g k hg), fun g f t ht => ?_⟩
    have h1 := hd.test g f t ht
    unfold Tree.observe at h1 ⊢
    simp only [calls, run, integrate_scaleValue, h1]

/-! A law of one draw is that of a draw from a range that the variables move. -/

theorem image_law (w : Box) {c : ℝ} (hc : c ≠ 0) (hw : w.1 < w.2) (d : ℝ) {f : ℝ → ℝ} (hf : ∀ x, f x = c * x + d) :
    realBindValue (Convolution.law (Uniform.pdf w.1 w.2)) (some fun x => some (.dirac (f x))) =
      Convolution.law (Uniform.pdf ((scaled c w).1 + d) ((scaled c w).2 + d)) := by
  have slope : HasSlope c (fun x => some (.dirac (f x))) := fun x => by
    show some (Presentation.dirac (f x)) = some (.dirac (c * x + f 0))
    rw [hf x, hf 0]; congr 2; ring
  rw [image_eq_law _ hc slope]
  congr 1
  funext y
  show Uniform.pdf _ _ ((y - f 0) / c) * _ = _
  rw [hf 0, mul_zero, zero_add, Uniform.pdf, Uniform.pdf, add_sub_add_right_eq_sub]
  have e : (y - d) / c ∈ Set.Icc w.1 w.2 ↔ y ∈ Set.Icc ((scaled c w).1 + d) ((scaled c w).2 + d) := by
    rcases lt_or_gt_of_ne hc with h | h
    · have o := (mul_lt_mul_of_neg_left hw h).le
      simp only [scaled, min_eq_right o, max_eq_left o, Set.mem_Icc]
      rw [le_div_iff_of_neg h, div_le_iff_of_neg h, and_comm]
      constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
    · have o := (mul_lt_mul_of_pos_left hw h).le
      simp only [scaled, min_eq_left o, max_eq_right o, Set.mem_Icc]
      rw [le_div_iff₀ h, div_le_iff₀ h]
      constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
  have width : ((scaled c w).2 - (scaled c w).1)⁻¹ = (w.2 - w.1)⁻¹ * |c|⁻¹ := by
    rcases lt_or_gt_of_ne hc with h | h
    · have o := (mul_lt_mul_of_neg_left hw h).le
      simp only [scaled, min_eq_right o, max_eq_left o, abs_of_neg h, ← mul_inv]
      congr 1; ring
    · have o := (mul_lt_mul_of_pos_left hw h).le
      simp only [scaled, min_eq_left o, max_eq_right o, abs_of_pos h, ← mul_inv]
      congr 1; ring
  by_cases m : (y - d) / c ∈ Set.Icc w.1 w.2
  · rw [Set.indicator_of_mem m, Set.indicator_of_mem (e.1 m), width]
  · rw [Set.indicator_of_not_mem m, Set.indicator_of_not_mem (fun h => m (e.2 h)), zero_mul]

/-- The range, and the coefficients of the variables in what moves it. -/
def moving : Draws → Option ((ℚ × ℚ) × List ℚ)
  | draw w => (interval w).map fun b => (b, [])
  | bind d (point t) => d.moving.bind fun m => (Line.of t).bind fun
    | (r, c :: cs) => if c = 0 then none else
      some (((Leaf.stretch c m.1).1 + r, (Leaf.stretch c m.1).2 + r), Line.plus cs (m.2.map (c * ·)))
    | _ => none
  | _ => none

theorem moving_spec : ∀ (e : Draws) {m : (ℚ × ℚ) × List ℚ}, e.moving = some m → m.1.1 < m.1.2 ∧
    ∀ vs, e.run vs = Convolution.law (Uniform.pdf ((Leaf.box m.1).1 + Line.dot m.2 vs) ((Leaf.box m.1).2 + Line.dot m.2 vs))
  | draw w, m, h => by
    obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨order, ends⟩ := interval_box hb
    refine ⟨order, fun vs => ?_⟩
    simp only [ends, Line.dot, add_zero]; rfl
  | bind d (point t), m, h => by
    obtain ⟨⟨b, p⟩, hd, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨⟨r, cs⟩, ht, h⟩ := Option.bind_eq_some_iff.1 h
    cases cs with
    | nil => cases h
    | cons c cs =>
      dsimp only at h
      split_ifs at h with hc
      cases h
      obtain ⟨order, law⟩ := moving_spec d hd
      have hc' : (c : ℝ) ≠ 0 := Rat.cast_ne_zero.2 hc
      have o := Leaf.stretch_proper hc order
      refine ⟨add_lt_add_right o r, fun vs => ?_⟩
      have moved : (Leaf.box b).1 + Line.dot p vs < (Leaf.box b).2 + Line.dot p vs := add_lt_add_right (Rat.cast_lt.2 order) _
      show realBindValue (d.run vs) (some fun y => some (.dirac (t.denote (y :: vs)))) = _
      rw [law vs, image_law (_, _) hc' moved (r + Line.dot cs vs) fun y => by
        rw [Line.of_value _ t ht]; simp only [Line.value, Line.dot]; ring]
      have e := Leaf.stretch_box hc order
      have ends : (scaled c ((Leaf.box b).1 + Line.dot p vs, (Leaf.box b).2 + Line.dot p vs)) =
          ((scaled c (Leaf.box b)).1 + c * Line.dot p vs, (scaled c (Leaf.box b)).2 + c * Line.dot p vs) := by
        simp only [scaled, mul_add, min_add_add_right, max_add_add_right]
      rw [ends, ← e]
      simp only [Leaf.box, Line.dot_plus, Line.dot_times]
      push_cast
      congr 2; ring_nf
  | bind _ (draw _), _, h => by simp [moving] at h
  | bind _ (bind _ _), _, h => by simp [moving] at h
  | bind _ (add _ _), _, h => by simp [moving] at h
  | bind _ (scale _ _), _, h => by simp [moving] at h
  | point _, _, h => by cases h
  | add _ _, _, h => by cases h
  | scale _ _, _, h => by cases h

/-- A round with one draw. Its result is `m` times the state plus a draw from `r`. -/
def innovates (e : Draws) (m : Term) (r : Range) : Bool := match e, e.moving, rational m, interval r with
  | bind _ (point _), some (b, cs), some q, some a => decide (b = a) && sameLine cs [q]
  | _, _, _, _ => false

theorem innovates_spec {e : Draws} {m : Term} {r : Range} (h : e.innovates m r = true) : (boxOf r).1 < (boxOf r).2 ∧
    ∀ (g : ℝ → Option (D ℝ)) (x : ℝ), TotalEq (e.calls g [x])
      (realBindValue (Convolution.law (Uniform.pdf (boxOf r).1 (boxOf r).2)) (some fun y => g (m.denote [] * x + y))) := by
  cases e with
  | point _ | draw _ | add _ _ | scale _ _ => simp [innovates] at h
  | bind d k =>
    cases k with
    | draw _ | bind _ _ | add _ _ | scale _ _ => simp [innovates] at h
    | point t =>
      unfold innovates at h
      cases hm : (bind d (point t)).moving with
      | none => rw [hm] at h; simp at h
      | some b =>
      obtain ⟨b, cs⟩ := b
      rw [hm] at h
      cases hq : rational m with
      | none => rw [hq] at h; simp at h
      | some q =>
      rw [hq] at h
      cases ha : interval r with
      | none => rw [ha] at h; simp at h
      | some a =>
      rw [ha] at h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨rfl, same⟩ := h
      obtain ⟨order, ends⟩ := interval_box ha
      have range : (boxOf r).1 < (boxOf r).2 := ends ▸ (Rat.cast_lt.2 order : (Leaf.box b).1 < (Leaf.box b).2)
      refine ⟨range, fun g x => ?_⟩
      -- The draw before the last map.
      obtain ⟨⟨b', p⟩, hd, hm⟩ := Option.bind_eq_some_iff.1 hm
      obtain ⟨⟨s, ds⟩, ht, hm⟩ := Option.bind_eq_some_iff.1 hm
      cases ds with
      | nil => cases hm
      | cons c ds =>
        dsimp only at hm
        split_ifs at hm with hc
        cases hm
        obtain ⟨order', law⟩ := moving_spec d hd
        have hc' : (c : ℝ) ≠ 0 := Rat.cast_ne_zero.2 hc
        have e := Leaf.stretch_box hc order'
        have hw' : (Leaf.box b').1 < (Leaf.box b').2 := Rat.cast_lt.2 order'
        have place := sameLine_dot _ _ same [x]
        simp only [Line.dot_plus, Line.dot_times] at place
        simp only [Line.dot, add_zero] at place
        show TotalEq (realBindValue (d.run [x]) (some fun y => g (t.denote [y, x]))) _
        rw [law [x], rational_value hq [], ← ends]
        have shape : ∀ y, t.denote [y, x] = q * x + (c * y + (s + Line.dot ds [x] - q * x)) := fun y => by
          rw [Line.of_value _ t ht]; simp only [Line.value, Line.dot]; ring
        simp_rw [shape]
        have ends' : Leaf.box ((Leaf.stretch c b').1 + s, (Leaf.stretch c b').2 + s) = ((scaled c (Leaf.box b')).1 + s, (scaled c (Leaf.box b')).2 + s) := by
          rw [← e]; simp only [Leaf.box]; push_cast; rfl
        rw [ends']
        refine affine_rows (k := fun z => g (q * x + z)) hc' ?_ fun y => ?_
        · rcases lt_or_gt_of_ne hc' with h | h
          · have o := (mul_lt_mul_of_neg_left hw' h).le
            simp only [scaled, min_eq_right o, max_eq_left o, abs_of_neg h, ← mul_inv]
            congr 1; ring
          · have o := (mul_lt_mul_of_pos_left hw' h).le
            simp only [scaled, min_eq_left o, max_eq_right o, abs_of_pos h, ← mul_inv]
            congr 1; ring
        · rcases lt_or_gt_of_ne hc' with h | h
          · have o := (mul_lt_mul_of_neg_left hw' h).le
            simp only [scaled, min_eq_right o, max_eq_left o, Set.mem_Icc]
            constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> nlinarith
          · have o := (mul_lt_mul_of_pos_left hw' h).le
            simp only [scaled, min_eq_left o, max_eq_right o, Set.mem_Icc]
            constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> nlinarith

/-! A round that moves the state by `d`, and with probability `p` by a draw from `w` as well. -/

/-- What such a round returns, the variables of which are those of the program. -/
def lazyRound (d p : ℚ) (w : ℚ × ℚ) (place : ℚ × List ℚ) : List Leaf :=
  [⟨1 - p, (d + place.1, place.2), []⟩, ⟨p, (0, place.2), [(w.1 + (d + place.1), w.2 + (d + place.1))]⟩]

/-- One of two orders, where a constant can be in the place or in the range. -/
def rests (e : Draws) (d p : ℚ) (w : ℚ × ℚ) (place : ℚ × List ℚ) : Bool := match e.leaves, lazyRound d p w place with
  | some ls, [r, m] => sameLeaves (ls.map Leaf.gather) [r, m] || sameLeaves (ls.map Leaf.gather) [m, r]
  | _, _ => false

theorem rests_total {e : Draws} {d p : ℚ} {w : ℚ × ℚ} {place : ℚ × List ℚ} (h : e.rests d p w place = true) (vs : List ℝ) {b : Bool} {f : ℝ → ℝ}
    (hf : Test b f) : Tree.observe (e.run vs) f = some (total (lazyRound d p w place) vs f) := by
  unfold rests at h
  cases hl : e.leaves with
  | none => rw [hl] at h; cases h
  | some ls =>
    rw [hl] at h
    simp only [lazyRound, Bool.or_eq_true] at h
    rw [(leaves_spec e hl).2 vs hf, ← total_gather]
    rcases h with h | h
    · rw [sameLeaves_total _ _ h]; rfl
    · rw [sameLeaves_total _ _ h]; simp only [lazyRound, total]; congr 1; ring

/-- The exit that stands for the round. -/
def lazyExit (d p : ℚ) (w : ℚ × ℚ) : Exit := .add (.scale (1 - p) (.leaf 1 d [])) (.scale p (.leaf 1 d [Leaf.box w]))

theorem lazyExit_choice (d p : ℚ) (w : ℚ × ℚ) : Lazy.Choice d p (Leaf.box w) (lazyExit d p w) := .idleFirst rfl rfl rfl

theorem lazyExit_total {d p : ℚ} {w : ℚ × ℚ} (hw : w.1 < w.2) (place : ℚ × List ℚ) (vs : List ℝ) (x : ℝ) (hx : Line.value place vs = x)
    {b : Bool} {f : ℝ → ℝ} (hf : Test b f) :
    Tree.observe ((lazyExit d p w).run 0 x 1 (0,1)) f = some (total (lazyRound d p w place) vs f) := by
  have hv : valid [Leaf.box w] := fun u hu => by rw [List.mem_singleton.1 hu]; exact Rat.cast_lt.2 hw
  have h1 := (after_spec (ws := []) (fun _ h => by cases h) hf).2 (x + d)
  have h2 := (after_spec hv hf).2 (x + d)
  have e1 : Tree.observe (program (terminalBoxes 1 (0,1) 1 [] 0) (1 * (1 ^ 0 * x) + d)) f = some (after [] f (x + d)) := by
    rw [← h1]; simp only [terminalBoxes, pow_zero, one_mul]
  have e2 : Tree.observe (program (terminalBoxes 1 (0,1) 1 [Leaf.box w] 0) (1 * (1 ^ 0 * x) + d)) f = some (after [Leaf.box w] f (x + d)) := by
    rw [← h2]; simp only [terminalBoxes, pow_zero, one_mul]
  have s1 : Leaf.share ⟨1 - p, (d + place.1, place.2), []⟩ vs f = (1 - p) * after [] f (x + d) := by
    rw [← hx]; simp only [Leaf.share, Line.value, List.map_nil]; push_cast; congr 2; ring
  have s2 : Leaf.share ⟨p, (0, place.2), [(w.1 + (d + place.1), w.2 + (d + place.1))]⟩ vs f = p * after [Leaf.box w] f (x + d) := by
    have := Leaf.gather_share ⟨p, (d + place.1, place.2), [w]⟩ vs f
    simp only [Leaf.gather] at this
    rw [this, ← hx]; simp only [Leaf.share, Line.value, List.map_cons, List.map_nil]; push_cast; congr 2; ring
  simp only [lazyRound, total, s1, s2]
  unfold Tree.observe at e1 e2 ⊢
  unfold lazyExit Exit.run
  simp only [Exit.fold, integrate_addValue, integrate_scaleValue, e1, e2]
  show some _ = some _
  congr 1; ring

theorem rests_stop {e : Draws} {d p : ℚ} {w : ℚ × ℚ} {place : ℚ × List ℚ} (h : e.rests d p w place = true) (hw : w.1 < w.2) (vs : List ℝ) {x : ℝ}
    (hx : Line.value place vs = x) : Stop (e.run vs) x (lazyExit d p w) := by
  intro f hf
  obtain ⟨b, hb⟩ := Test.ofScore hf
  rw [rests_total h vs hb, lazyExit_total hw place vs x hx hb]

/-- A program that spells out such rounds. The state is a number in the first of
them, and later the last variable. -/
def walks (d p : ℚ) (w : ℚ × ℚ) : Draws → ℕ → ℚ × List ℚ → Bool
  | point t, 0, place => (match Line.of t with | some l => decide (l.1 = place.1) && sameLine l.2 place.2 | none => false)
  | bind e k, n+1, place => (e.rests d p w place && k.walks d p w n (0, [1])) || (n == 0 && (bind e k).rests d p w place)
  | e, 1, place => e.rests d p w place
  | _, _, _ => false

theorem walks_flat {d p : ℚ} {w : ℚ × ℚ} (hw : w.1 < w.2) : ∀ (e : Draws) (n : ℕ) (place : ℚ × List ℚ), e.walks d p w n place = true →
    ∀ (vs : List ℝ) {x : ℝ}, Line.value place vs = x → Lazy.Flat n x d p (Leaf.box w) (e.run vs) := by
  have hw' : (Leaf.box w).1 < (Leaf.box w).2 := Rat.cast_lt.2 hw
  have single : ∀ (e : Draws) (place : ℚ × List ℚ), e.rests d p w place = true → ∀ (vs : List ℝ) {x : ℝ}, Line.value place vs = x →
      Lazy.Flat 1 x d p (Leaf.box w) (e.run vs) := fun e place h vs x hx =>
    Lazy.Flat.single _ hw' (lazyExit_choice d p w) (rests_stop h hw vs hx)
  intro e
  induction e with
  | point t =>
    intro n place h vs x hx
    match n with
    | 0 =>
      unfold walks at h
      cases ht : Line.of t with
      | none => rw [ht] at h; cases h
      | some l =>
        rw [ht] at h
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        have e : t.denote vs = x := by
          rw [Line.of_value vs t ht, ← hx]; simp only [Line.value, h.1, sameLine_dot _ _ h.2]
        rw [run, e]
        exact fun {_} hf {_} ha => Lazy.Flat.point hf ha
    | 1 => exact fun {_} hf {_} ha => single _ place h vs hx hf ha
    | n+2 => simp [walks] at h
  | draw r =>
    intro n place h vs x hx
    match n with
    | 0 => simp [walks] at h
    | 1 => exact fun {_} hf {_} ha => single _ place h vs hx hf ha
    | n+2 => simp [walks] at h
  | add a b _ _ =>
    intro n place h vs x hx
    match n with
    | 0 => simp [walks] at h
    | 1 => exact fun {_} hf {_} ha => single _ place h vs hx hf ha
    | n+2 => simp [walks] at h
  | scale r a _ =>
    intro n place h vs x hx
    match n with
    | 0 => simp [walks] at h
    | 1 => exact fun {_} hf {_} ha => single _ place h vs hx hf ha
    | n+2 => simp [walks] at h
  | bind a k _ ihk =>
    intro n place h vs x hx
    match n with
    | 0 => simp [walks] at h
    | n+1 =>
      simp only [walks, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
      rcases h with ⟨h1, h2⟩ | ⟨rfl, h⟩
      · exact fun {_} hf {_} ha => Lazy.Flat.step _ hw' (lazyExit_choice d p w) (rests_stop h1 hw vs hx) (fun y =>
          ihk n (0, [1]) h2 (y :: vs) (by simp [Line.value, Line.dot])) hf ha
      · exact fun {_} hf {_} ha => single _ place h vs hx hf ha
end Draws

/-! Loops. -/
variable {ι : Type} {n : ℕ} {F : Walk ι} {σ : ℕ → ℝ → ι} {input : Option ι} {s : ℝ} {p : Option (D ℝ)} {stop step : Draws}

/-- The body of a loop with a real number as its state: `stop` at the last rank,
and before it `step`, with a call at each of its results. -/
structure Loop (F : Walk ι) (σ : ℕ → ℝ → ι) (stop step : Draws) : Prop where
  last : ∀ g x, (F g).bind (· (σ 0 x)) = stop.run [x]
  next : ∀ i g x, (F g).bind (· (σ (i+1) x)) = step.calls (fun y => g (σ i y)) [x]

/-- A program that runs such a loop from the state `s`, with `n` rounds to go. -/
def Counts (p : Option (D ℝ)) (n : ℕ) (s : ℝ) (stop step : Draws) : Prop :=
  ∃ (ι : Type) (F : Walk ι) (σ : ℕ → ℝ → ι), p = (Atomic.functionValue (some F)).bind (fun f => (some (σ n s)).bind f) ∧ Loop F σ stop step

theorem Counts.of (σ : ℕ → ℝ → ι) (hp : p = (Atomic.functionValue (some F)).bind fun f => input.bind f) (hi : input = some (σ n s))
    (last : ∀ g x, (F g).bind (· (σ 0 x)) = stop.run [x]) (next : ∀ i g x, (F g).bind (· (σ (i+1) x)) = step.calls (fun y => g (σ i y)) [x]) :
    Counts p n s stop step := ⟨ι, F, σ, hi ▸ hp, last, next⟩

namespace Loop
theorem advance (h : Loop F σ stop step) (hs : step.returns = true) (i : ℕ) (x : ℝ) :
    Tree.Advance (fun g => (F g).bind (· (σ (i+1) x))) (σ i) (step.run [x]) := by
  rw [show (fun g => (F g).bind (· (σ (i+1) x))) = fun g => step.calls (fun y => g (σ i y)) [x] from funext fun g => h.next i g x]
  exact Draws.advance (σ i) step [x] hs

theorem evolution (h : Loop F σ stop step) {m : Term} {r : Range} (hs : step.innovates m r = true) :
    Evolution n (m.denote []) (boxOf r) F σ (fun x => stop.run [x]) := by
  refine ⟨h.last, fun i _ x g k e => ?_, fun i _ x g => ?_⟩
  · rw [h.next, h.next, funext e]
  · rw [h.next]; exact (Draws.innovates_spec hs).2 (fun y => g (σ i y)) x

theorem ends (h : Loop F σ stop step) (x : ℝ) : atStop F σ x = stop.run [x] := h.last _ x
end Loop

/-- The state itself is the result. -/
def Draws.state : Draws := .point (.atom 0)

namespace Counts
variable {m c d e : Term} {r : Range} {xs ys : List Range} {a : Exits}

/-! Rounds with one draw. -/

theorem reset (h : Counts p n s .state step) (r : Range) (hs : step.innovates .zero r = true) : BoundedEq p (resetLaw n s (boxOf r)) := by
  obtain ⟨ι, F, σ, rfl, h⟩ := h
  exact counted_reset n s _ σ (Draws.innovates_spec hs).1 rfl (h.evolution hs)
theorem reset_mean (h : Counts p n s .state step) (r : Range) (hs : step.innovates .zero r = true) :
    ConditionalMean p (fun x => x) (if n = 0 then s else ((boxOf r).1 + (boxOf r).2) / 2) := by
  obtain ⟨ι, F, σ, rfl, h⟩ := h
  exact counted_reset_mean n s _ σ (Draws.innovates_spec hs).1 rfl rfl (h.evolution hs)

theorem walk (h : Counts p n s .state step) (m : Term) (r : Range) (hm : away m = true) (hs : step.innovates m r = true) :
    BoundedEq p (walkLaw n s (m.denote []) (boxOf r)) := by
  obtain ⟨ι, F, σ, rfl, h⟩ := h
  exact counted_walk n s _ _ σ (not_zero hm) (Draws.innovates_spec hs).1 rfl (h.evolution hs)
theorem average (h : Counts p n s .state step) (m : Term) (r : Range) (hm : away m = true) (hs : step.innovates m r = true) :
    ConditionalMean p (fun x => x) (m.denote [] ^ n * s + drift n (m.denote []) * (((boxOf r).1 + (boxOf r).2) / 2)) := by
  obtain ⟨ι, F, σ, rfl, h⟩ := h
  exact counted_mean n s _ _ σ (not_zero hm) (Draws.innovates_spec hs).1 rfl rfl (h.evolution hs)

/-- The loop ends in a program of its own. -/
theorem terminal (h : Counts p n s stop step) (m : Term) (r : Range) (c e : Term) (ws : List Range) (hs : step.innovates m r = true)
    (he : stop.agree (.leaf c e ws) = true) : BoundedEq p (terminalLaw n s (m.denote []) (boxOf r) (c.denote []) (e.denote []) (boxes ws)) := by
  obtain ⟨ι, F, σ, rfl, h⟩ := h
  have ev := h.evolution (n := n) hs
  rw [show (fun x => stop.run [x]) = atStop F σ from funext fun x => (h.ends x).symm] at ev
  exact terminal_report n s _ _ _ _ _ σ (Draws.innovates_spec hs).1 (Exits.good (.leaf c e ws) [] he) rfl ev
    fun x => h.ends x ▸ stop.model c e ws [] x he
theorem terminal_average (h : Counts p n s stop step) (m : Term) (r : Range) (c e : Term) (ws : List Range) (hs : step.innovates m r = true)
    (he : stop.agree (.leaf c e ws) = true) :
    ConditionalMean p (fun x => x) (terminalMean n s (m.denote []) (boxOf r) (c.denote []) (e.denote []) (boxes ws)) := by
  obtain ⟨ι, F, σ, rfl, h⟩ := h
  have ev := h.evolution (n := n) hs
  rw [show (fun x => stop.run [x]) = atStop F σ from funext fun x => (h.ends x).symm] at ev
  exact terminal_mean n s _ _ _ _ _ σ (Draws.innovates_spec hs).1 (Exits.good (.leaf c e ws) [] he) rfl rfl ev
    fun x => h.ends x ▸ stop.model c e ws [] x he

/-! Rounds that add several draws to the state. -/

private theorem kernels (h : Loop F σ stop step) (hs : (step.returns && step.agree (.leaf .one d xs)) = true)
    (he : stop.agree (.leaf c e ys) = true) : Block.Kernels n (d.denote []) (boxes xs) (c.denote []) (e.denote []) (boxes ys) F σ := by
  rw [Bool.and_eq_true] at hs
  refine ⟨fun x => step.run [x], fun g x => (h.last g x).trans (h.last _ x).symm, fun i _ x => h.advance hs.1 i x, fun x => ?_, fun x => ?_⟩
  · have := step.model .one d xs [] x hs.2
    rwa [Term.denote, one_mul] at this
  · rw [h.ends x]; exact stop.model c e ys [] x he

theorem block (h : Counts p n s stop step) (d : Term) (xs : List Range) (c e : Term) (ys : List Range)
    (hs : (step.returns && step.agree (.leaf .one d xs)) = true) (he : stop.agree (.leaf c e ys) = true) :
    BoundedEq p (Block.law n s (d.denote []) (boxes xs) (c.denote []) (e.denote []) (boxes ys)) := by
  obtain ⟨ι, F, σ, rfl, h⟩ := h
  exact Block.report n s _ _ _ _ _ σ (Exits.good (.leaf .one d xs) [] (Bool.and_eq_true _ _ ▸ hs).2) (Exits.good (.leaf c e ys) [] he) rfl (kernels h hs he)
theorem block_average (h : Counts p n s stop step) (d : Term) (xs : List Range) (c e : Term) (ys : List Range)
    (hs : (step.returns && step.agree (.leaf .one d xs)) = true) (he : stop.agree (.leaf c e ys) = true) :
    ConditionalMean p (fun x => x) (Block.mean n s (d.denote []) (boxes xs) (c.denote []) (e.denote []) (boxes ys)) := by
  obtain ⟨ι, F, σ, rfl, h⟩ := h
  exact Block.expected n s _ _ _ _ _ σ (Exits.good (.leaf .one d xs) [] (Bool.and_eq_true _ _ ▸ hs).2) (Exits.good (.leaf c e ys) [] he) rfl rfl (kernels h hs he)

/-! Loops as parts of a mixture, which can end in several ways. -/

theorem looped (h : Counts p n s stop step) (m : Term) (r : Range) (a : Exits) (hs : step.innovates m r = true) (he : stop.agree a = true) :
    Mixture.Model p (.walk n s (m.denote []) (boxOf r) (a.exit [])) := by
  obtain ⟨ι, F, σ, rfl, h⟩ := h
  have ev := h.evolution (n := n) hs
  rw [show (fun x => stop.run [x]) = atStop F σ from funext fun x => (h.ends x).symm] at ev
  exact Mixture.Model.walk σ (Draws.innovates_spec hs).1 (a.good [] he) rfl ev fun x => h.ends x ▸ stop.stop a [] x he

/-- The draws of a round cancel. -/
theorem circled (h : Counts p n s stop step) (m e : Term) (a : Exits) (hs : (step.returns && step.agree (.leaf m e [])) = true)
    (he : stop.agree a = true) : Mixture.Model p (.point (Spline.orbit n s (m.denote []) (e.denote [])) (a.exit [])) := by
  obtain ⟨ι, F, σ, rfl, h⟩ := h
  rw [Bool.and_eq_true] at hs
  exact Mixture.Model.orbit n s _ _ σ (a.good [] he) rfl (fun g x => (h.last g x).trans (h.last _ x).symm) (fun i _ x => h.advance hs.1 i x)
    (fun x => step.model m e [] [] x hs.2) fun x => h.ends x ▸ stop.stop a [] x he

/-! Rounds that rest or draw. -/

theorem flat {d p' : Term} {w : Range} {q₁ q₂ : ℚ} {b : ℚ × ℚ} (h : Counts p n s .state step) (h1 : rational d = some q₁) (h2 : rational p' = some q₂)
    (hw : interval w = some b) (hs : (step.returns && step.rests q₁ q₂ b (0, [1])) = true) :
    Lazy.Flat n s (d.denote []) (p'.denote []) (boxOf w) p := by
  obtain ⟨ι, F, σ, rfl, h⟩ := h
  obtain ⟨order, ends⟩ := interval_box hw
  rw [Bool.and_eq_true] at hs
  rw [rational_value h1 [], rational_value h2 [], ← ends]
  have hb : (Leaf.box b).1 < (Leaf.box b).2 := Rat.cast_lt.2 order
  refine fun {_} hf {_} ha => Ranked.realBind_induction (terminal := fun x => some (.dirac x)) (step := fun x => step.run [x])
    (fun i x p => Lazy.Flat i x q₁ q₂ (Leaf.box b) p) s h.last (fun i _ x => h.advance hs.1 i x) (fun x => Lazy.Flat.point) ?_ ?_ hf ha
  · intro i _ x k p ih he f hf a ha
    have existsScore (y : ℝ) : Value.Defined (Tree.observe (k y) f) := ⟨_, ih y hf ha⟩
    rw [he f existsScore]
    exact Lazy.Flat.step _ hb (Draws.lazyExit_choice q₁ q₂ b) (Draws.rests_stop hs.2 order [x] (by simp [Line.value, Line.dot])) ih hf ha
  · exact fun p hp => ⟨_, Lazy.Flat.unit hp hb⟩
end Counts

namespace Lazy

/-- Rounds of a loop, or of a program that spells them out. -/
inductive Rounds (p : Option (D ℝ)) (n : ℕ) (s : ℝ) : Term → Term → Range → Prop
  | loop {step : Draws} {d q : Term} {w : Range} (h : Counts p n s .state step)
      (hs : (match rational d, rational q, interval w with | some d, some q, some w => step.returns && step.rests d q w (0, [1]) | _, _, _ => false) = true) :
      Rounds p n s d q w
  | flat {e : Draws} {t d q : Term} {w : Range} (h : p = e.run [0]) (ht : t.denote [] = s)
      (hs : (match rational t, rational d, rational q, interval w with | some t, some d, some q, some w => e.walks d q w n (t, []) | _, _, _, _ => false) = true) :
      Rounds p n s d q w

theorem Rounds.spec {d q : Term} {w : Range} (h : Rounds p n s d q w) : (boxOf w).1 < (boxOf w).2 ∧ Flat n s (d.denote []) (q.denote []) (boxOf w) p := by
  cases h with
  | loop h hs =>
    split at hs
    · rename_i h1 h2 h3
      exact ⟨by have := interval_box h3; rw [← this.2]; exact Rat.cast_lt.2 this.1, h.flat h1 h2 h3 hs⟩
    · cases hs
  | flat h ht hs =>
    split at hs
    · rename_i h0 h1 h2 h3
      obtain ⟨order, ends⟩ := interval_box h3
      refine ⟨by rw [← ends]; exact Rat.cast_lt.2 order, ?_⟩
      rw [h, rational_value h1 [], rational_value h2 [], ← ends]
      exact Draws.walks_flat order _ _ _ hs [0] (by rw [← ht, rational_value h0 []]; simp [Line.value, Line.dot])
    · cases hs

theorem Rounds.reported {d q : Term} {w : Range} (h : Rounds p n s d q w) : BoundedEq p (law n s (d.denote []) (q.denote []) (boxOf w)) :=
  Flat.report n s _ _ _ h.spec.1 h.spec.2
theorem Rounds.average {d q : Term} {w : Range} (h : Rounds p n s d q w) : ConditionalMean p (fun x => x) (mean n s (d.denote []) (q.denote []) (boxOf w)) :=
  Flat.expected n s _ _ _ h.spec.1 h.spec.2
theorem Rounds.unit (n : ℕ) (s : ℝ) (d q : Term) (w : Range) (h : ascends w = true) : massValue (law n s (d.denote []) (q.denote []) (boxOf w)) = some 1 :=
  mass (ascending h)
end Lazy

#qsym_check_axioms Counts.reset
#qsym_check_axioms Counts.reset_mean
#qsym_check_axioms Counts.walk
#qsym_check_axioms Counts.average
#qsym_check_axioms Counts.terminal
#qsym_check_axioms Counts.terminal_average
#qsym_check_axioms Counts.block
#qsym_check_axioms Counts.block_average
#qsym_check_axioms Counts.looped
#qsym_check_axioms Counts.circled
#qsym_check_axioms Lazy.Rounds.reported
#qsym_check_axioms Lazy.Rounds.average
end QSym.Distribution.Uniform.Spline
