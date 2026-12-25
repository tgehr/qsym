import QSym.CutData

/-! Sums of uniform draws, and of programs that test such a draw, as data.
Every part of such a program is a range with a uniform weight, a point or a
failure. Its law is a step function beside points, which are compared with
what is shown on finitely many intervals. -/
noncomputable section
namespace QSym.Distribution.Uniform.Sweep
open MeasureTheory Set
open RealTerm (Term Cond Piece Cell Poly cells)
open Spline (Range Box Leaf Draws Test Line interval interval_box rational rational_value after program valid)
open Cuts (Image rate place rate_value place_value)

/-! The parts of a law. -/

/-- A range or a point with its mass, or the mass of a failure. -/
inductive Part where
  | strip (p lo hi : ℚ)
  | atom (p y : ℚ)
  | failure (p : ℚ)

/-- What a test adds up to on a part. A failure has the value `e`. -/
def Part.amount (g : ℝ → ℝ) (e : ℝ) : Part → ℝ
  | strip p lo hi => p * (((hi : ℝ) - lo)⁻¹ * ∫ y in (lo : ℝ)..hi, g y)
  | atom p y => p * g y
  | failure p => p * e
def Part.good : Part → Prop
  | strip _ lo hi => lo < hi
  | _ => True
def Part.times (q : ℚ) : Part → Part
  | strip p lo hi => strip (q * p) lo hi
  | atom p y => atom (q * p) y
  | failure p => failure (q * p)

def amount (g : ℝ → ℝ) (e : ℝ) : List Part → ℝ
  | [] => 0
  | s :: ss => s.amount g e + amount g e ss

variable {g : ℝ → ℝ} {e : ℝ} {b : Bool}

theorem amount_append : ∀ (ss ts : List Part), amount g e (ss ++ ts) = amount g e ss + amount g e ts
  | [], ts => (zero_add _).symm
  | s :: ss, ts => by simp only [List.cons_append, amount, amount_append ss ts, add_assoc]

theorem amount_times (q : ℚ) : ∀ ss : List Part, amount g e (ss.map (Part.times q)) = q * amount g e ss
  | [] => (mul_zero _).symm
  | s :: ss => by
    simp only [List.map_cons, amount, amount_times q ss, mul_add]
    congr 1
    cases s <;> simp only [Part.times, Part.amount, Rat.cast_mul, mul_assoc]

theorem times_good {q : ℚ} {ss : List Part} (h : ∀ s ∈ ss, s.good) : ∀ s ∈ ss.map (Part.times q), s.good := fun s hs => by
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hs
  have := h t ht
  cases t <;> exact this

theorem probe (h : Test b g) : Partition.Probe g := by
  cases b with
  | true => exact Partition.bounded h.1 h.2
  | false =>
    obtain ⟨a, c, rfl⟩ := h
    exact fun u v => (Continuous.intervalIntegrable (by fun_prop) u v)

/-! Programs of draws. -/

/-- The average over one draw. -/
theorem after_one {w : Box} (hw : w.1 < w.2) (h : Test b g) (t : ℝ) :
    after [w] g t = (w.2 - w.1)⁻¹ * ∫ y in (w.1 + t)..(w.2 + t), g y := by
  have e : Spline.Tree.observe (program [w] t) g = some ((w.2 - w.1)⁻¹ * ∫ y in (w.1 + t)..(w.2 + t), g y) := by
    unfold Spline.Tree.observe
    rw [program, Convolution.applyLaw]
    have moved : Test b fun x => g (t + x) := by
      have := h.line 1 t
      simpa only [one_mul, add_comm _ t] using this
    refine (Convolution.partial_of_integrable (Partition.pdf_int hw.le (probe moved w.1 w.2))).trans (congrArg some ?_)
    rw [pairing hw.le, ← intervalIntegral.integral_comp_add_right g t]
    simp only [add_comm t]
  rw [after, e]; rfl

/-- A leaf with at most one range. -/
def leafPart : Leaf → Option Part
  | ⟨w, p, []⟩ => some (.atom w p.1)
  | ⟨w, p, [c]⟩ => some (.strip w (c.1 + p.1) (c.2 + p.1))
  | _ => none

theorem leafPart_spec {l : Leaf} {s : Part} (h : leafPart l = some s) (hl : l.proper) (hg : Test b g) : s.good ∧ l.share [] g = s.amount g e := by
  obtain ⟨w, p, bs⟩ := l
  have place : Line.value p [] = p.1 := by simp [Line.value, Line.dot]
  match bs with
  | [] => cases h; exact ⟨trivial, by rw [Leaf.share, place]; rfl⟩
  | [c] =>
    cases h
    have hc : c.1 < c.2 := hl c (List.mem_singleton_self c)
    refine ⟨add_lt_add_right hc _, ?_⟩
    rw [Leaf.share, place, List.map_cons, List.map_nil, after_one (Rat.cast_lt.2 hc) hg]
    simp only [Part.amount, Leaf.box]
    push_cast
    rw [add_sub_add_right_eq_sub]
  | _ :: _ :: _ => cases h

def leafParts : List Leaf → Option (List Part)
  | [] => some []
  | l :: ls => (leafPart l).bind fun s => (leafParts ls).map (s :: ·)

theorem leafParts_spec (hg : Test b g) : ∀ {ls : List Leaf} {ss}, leafParts ls = some ss → Spline.Proper ls →
    (∀ s ∈ ss, s.good) ∧ Spline.total ls [] g = amount g e ss
  | [], _, h, _ => by cases h; exact ⟨fun _ hs => (by cases hs), rfl⟩
  | l :: ls, _, h, hl => by
    obtain ⟨s, hs, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨ss, ht, rfl⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨g1, e1⟩ := leafPart_spec (e := e) hs (hl l List.mem_cons_self) hg
    obtain ⟨g2, e2⟩ := leafParts_spec hg ht fun k hk => hl k (List.mem_cons_of_mem _ hk)
    refine ⟨fun t ht => ?_, congrArg₂ (· + ·) e1 e2⟩
    rcases List.mem_cons.1 ht with rfl | ht
    · exact g1
    · exact g2 t ht

/-! Programs that test a draw. A point can be a failure. -/

section
variable {α : Type} {value : Option Piece → ℝ → α} {f : α → ℝ} {l u w : ℚ}

/-- The part of an interval, on which the draw has the density `w`. -/
def cellParts (w l u : ℚ) : Option (Option Piece × Option Piece) → Option (List Part)
  | none => some []
  | some (r, q) => (rate (.between l u) r).bind fun ρ => match q with
    | none => some [.failure (w * ρ * (u - l))]
    | some q => (place (.between l u) q).map fun (c, d) =>
      if c = 0 then [.atom (w * ρ * (u - l)) d] else
      if 0 < c then [.strip (w * ρ * (u - l)) (c * l + d) (c * u + d)] else [.strip (w * ρ * (u - l)) (c * u + d) (c * l + d)]

theorem cellParts_spec {k : ℝ → Option (D α)} {o : Option (Option Piece × Option Piece)} {ss : List Part} (hl : l < u) (h : cellParts w l u o = some ss)
    (hk : ∀ x : ℝ, (Cell.between l u).has x → k x = Image.outcome value o x) (hg : Test b g)
    (points : ∀ q x, f (value (some q) x) = g (q.denote [x])) (failed : ∀ x, f (value none x) = e) :
    (∀ s ∈ ss, s.good) ∧ IntervalIntegrable (Partition.test k f) volume l u ∧ amount g e ss = w * ∫ x in (l : ℝ)..u, Partition.test k f x := by
  have hl' : (l : ℝ) < u := Rat.cast_lt.2 hl
  -- The test is this function on the interval.
  have moved : ∀ {t : ℝ → ℝ}, (∀ x : ℝ, (l : ℝ) < x → x < u → Partition.test k f x = t x) → Partition.Probe t →
      IntervalIntegrable (Partition.test k f) volume l u ∧ ∫ x in (l : ℝ)..u, Partition.test k f x = ∫ x in (l : ℝ)..u, t x := fun {t} ht hp => by
    have piece := Partition.on_interval (k := k) (f := f) (w := 1) (d := .scale (∫ x in (l : ℝ)..u, t x) (.density (fun x => some (pdf 0 1 x)) fun _ => none)) hl'.le
      (fun x hx => ht x hx.1 hx.2) (hp l u)
    have same : EqOn (Partition.test k f) t (Ioo l u) := fun x hx => ht x hx.1 hx.2
    have integrable := hp l u
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hl'.le] at integrable
    refine ⟨(intervalIntegrable_iff_integrableOn_Ioo_of_le hl'.le).mpr (integrable.congr_fun same.symm measurableSet_Ioo), ?_⟩
    rw [intervalIntegral.integral_of_le hl'.le, intervalIntegral.integral_of_le hl'.le, integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo,
      setIntegral_congr_fun measurableSet_Ioo same]
  cases o with
  | none =>
    cases h
    obtain ⟨i, v⟩ := moved (t := fun _ => 0) (fun x h1 h2 => by unfold Partition.test; rw [hk x ⟨h1, h2⟩]; rfl) (fun _ _ => intervalIntegrable_const)
    exact ⟨fun _ hs => (by cases hs), i, by rw [v]; simp [amount]⟩
  | some o =>
    obtain ⟨r, q⟩ := o
    obtain ⟨ρ, hr, h⟩ := Option.bind_eq_some_iff.1 h
    have tested : ∀ x : ℝ, (l : ℝ) < x → x < u → Partition.test k f x = ρ * f (value q x) := fun x h1 h2 => by
      unfold Partition.test
      rw [hk x ⟨h1, h2⟩]
      cases r with
      | none => cases hr; exact (by rw [Rat.cast_one, one_mul]; rfl)
      | some r =>
        show r.denote [x] * f (value q x) = _
        rw [rate_value hr ⟨h1, h2⟩]
    cases q with
    | none =>
      cases h
      obtain ⟨i, v⟩ := moved (t := fun _ => ρ * e) (fun x h1 h2 => by rw [tested x h1 h2, failed]) (fun _ _ => intervalIntegrable_const)
      refine ⟨fun s hs => by rw [List.mem_singleton.1 hs]; trivial, i, ?_⟩
      rw [v, intervalIntegral.integral_const, smul_eq_mul]
      simp only [amount, Part.amount]; push_cast; ring
    | some q =>
      obtain ⟨⟨c, d⟩, hq, rfl⟩ := Option.map_eq_some_iff.1 h
      have line : Test b fun x => ρ * g (c * x + d) := (hg.line (c : ℝ) d).scale ρ
      obtain ⟨i, v⟩ := moved (fun x h1 h2 => by rw [tested x h1 h2, points, place_value hq ⟨h1, h2⟩]) (probe line)
      dsimp only
      split_ifs with h0 hp
      · subst h0
        refine ⟨fun s hs => by rw [List.mem_singleton.1 hs]; trivial, i, ?_⟩
        rw [v]
        simp only [amount, Part.amount, Rat.cast_zero, zero_mul, zero_add, intervalIntegral.integral_const, smul_eq_mul]
        push_cast; ring
      all_goals
        have hc : (c : ℝ) ≠ 0 := Rat.cast_ne_zero.2 h0
        have hd : ((u : ℝ) - l) ≠ 0 := sub_ne_zero.2 hl'.ne'
        have value : (w : ℝ) * ∫ x in (l : ℝ)..u, ρ * g (c * x + d) = w * ρ * ((c : ℝ)⁻¹ * ∫ y in (c * l + d : ℝ)..(c * u + d), g y) := by
          rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_mul_add (fun y => g y) hc, smul_eq_mul, mul_assoc]
      · refine ⟨fun s hs => ?_, i, ?_⟩
        · rw [List.mem_singleton.1 hs]
          exact add_lt_add_right (mul_lt_mul_of_pos_left hl hp) d
        · rw [v, value]
          simp only [amount, Part.amount, add_zero]
          push_cast
          rw [show (c : ℝ) * u + d - (c * l + d) = c * (u - l) by ring, mul_inv]
          field_simp; ring
      · have hn : c < 0 := lt_of_le_of_ne (not_lt.1 hp) h0
        refine ⟨fun s hs => ?_, i, ?_⟩
        · rw [List.mem_singleton.1 hs]
          exact add_lt_add_right (mul_lt_mul_of_neg_left hl hn) d
        · rw [v, value]
          simp only [amount, Part.amount, add_zero]
          push_cast
          rw [show (c : ℝ) * l + d - (c * u + d) = -(c * (u - l)) by ring, intervalIntegral.integral_symm, inv_neg, mul_inv]
          field_simp; ring

/-- The parts on the intervals from `l` that end at the numbers `us`. -/
def imageParts (o : Image (Option Piece)) (w l : ℚ) : List ℚ → Option (List Part)
  | [] => some []
  | u :: us => if l < u then (o.on (.between l u)).bind fun c => (cellParts w l u c).bind fun ss => (imageParts o w u us).map (ss ++ ·) else none

theorem imageParts_spec (o : Image (Option Piece)) (hg : Test b g) (points : ∀ q x, f (value (some q) x) = g (q.denote [x])) (failed : ∀ x, f (value none x) = e) :
    ∀ (us : List ℚ) (l : ℚ) {ss : List Part}, imageParts o w l us = some ss → l ≤ us.getLast?.getD l ∧ (∀ s ∈ ss, s.good) ∧
      IntervalIntegrable (Partition.test (o.run value) f) volume l (us.getLast?.getD l : ℚ) ∧
      amount g e ss = w * ∫ x in (l : ℝ)..(us.getLast?.getD l : ℚ), Partition.test (o.run value) f x
  | [], l, ss, h => by
    cases h
    exact ⟨le_rfl, fun _ hs => (by cases hs), IntervalIntegrable.refl, by simp [amount]⟩
  | u :: us, l, ss, h => by
    unfold imageParts at h
    split_ifs at h with hl
    obtain ⟨c, hc, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨s1, h1, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨s2, h2, rfl⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨good1, i1, v1⟩ := cellParts_spec (k := o.run value) hl h1 (fun x hx => Image.on_run value hx hc) hg points failed
    obtain ⟨hu, good2, i2, v2⟩ := imageParts_spec o hg points failed us u h2
    have last : (u :: us).getLast?.getD l = us.getLast?.getD u := by
      cases us with
      | nil => rfl
      | cons v us =>
        rw [List.getLast?_cons_cons]
        cases h : (v :: us).getLast? with
        | none => simp at h
        | some _ => rfl
    rw [last]
    refine ⟨hl.le.trans hu, fun s hs => (List.mem_append.1 hs).elim (good1 s) (good2 s), i1.trans i2, ?_⟩
    rw [amount_append, v1, v2, ← mul_add, intervalIntegral.integral_add_adjacent_intervals i1 i2]

/-- The parts of a program that tests one draw and changes at the numbers `cs`. -/
def drawnParts (o : Image (Option Piece)) (r : Range) (cs : List ℚ) : Option (List Part) :=
  match interval r, cs with
  | some (a, b), c :: cs => if c = a ∧ cs.getLast? = some b then imageParts o (b - a)⁻¹ a cs else none
  | _, _ => none

theorem drawnParts_spec {o : Image (Option Piece)} {r : Range} {cs : List ℚ} {ss : List Part} (h : drawnParts o r cs = some ss) (hg : Test b g)
    (points : ∀ q x, f (value (some q) x) = g (q.denote [x])) (failed : ∀ x, f (value none x) = e) :
    (∀ s ∈ ss, s.good) ∧ (bindValue (Convolution.law (pdf (r.1.denote []) (r.2.denote []))) (some (o.run value))).bind (fun d => integrate d fun x => some (f x)) =
      some (amount g e ss) := by
  unfold drawnParts at h
  split at h
  · rename_i a b' c cs hr
    split_ifs at h with hc
    obtain ⟨rfl, last⟩ := hc
    obtain ⟨order, ends⟩ := interval_box hr
    have e1 : (c : ℝ) = r.1.denote [] := congrArg Prod.fst ends
    have e2 : (b' : ℝ) = r.2.denote [] := congrArg Prod.snd ends
    obtain ⟨-, good, i, v⟩ := imageParts_spec o hg points failed cs c h
    rw [last] at i v
    rw [← e1, ← e2]
    refine ⟨good, (Cuts.draw_tests (Rat.cast_lt.2 order) (o.total value) i).trans (congrArg some ?_)⟩
    rw [v]; push_cast; rfl
  · cases h
end

/-! Sums. -/

/-- A program of draws, a program that tests a draw, or a sum of such with constant weights. -/
inductive Blend where
  | draws (d : Draws)
  | image (o : Image (Option Piece)) (r : Range) (cs : List ℚ)
  | scale (q : Term) (d : Blend)
  | add (d e : Blend)

/-- The value of a point. A failure has none, and `0` stands for it. -/
def number (p : Option Piece) (x : ℝ) : ℝ := match p with
  | some p => p.denote [x]
  | none => 0
def mark (p : Option Piece) (x : ℝ) : D ℝ := match p with
  | some p => .dirac (p.denote [x])
  | none => .zero

namespace Blend
def run : Blend → Option (D ℝ)
  | draws d => d.run []
  | image o r _ => GraphFibre.realBindValue (Convolution.law (pdf (r.1.denote []) (r.2.denote []))) (some (o.run number))
  | scale q d => scaleValue (some (q.denote [])) d.run
  | add d e => addValue d.run e.run

/-- The same with marked results. -/
def markedRun : Blend → Option (D (D ℝ))
  | draws d => d.markedRun []
  | image o r _ => bindValue (Convolution.law (pdf (r.1.denote []) (r.2.denote []))) (some (o.run mark))
  | scale q d => scaleValue (some (q.denote [])) d.markedRun
  | add d e => addValue d.markedRun e.markedRun

/-- The draws of a program with marks return points. -/
def returns : Blend → Bool
  | draws d => d.returns
  | image _ _ _ => true
  | scale _ d => d.returns
  | add d e => d.returns && e.returns

def parts : Blend → Option (List Part)
  | draws d => d.leaves.bind leafParts
  | image o r cs => drawnParts o r cs
  | scale q d => (rational q).bind fun q => d.parts.map (List.map (Part.times q))
  | add d e => d.parts.bind fun ss => e.parts.map (ss ++ ·)

theorem parts_spec : ∀ (d : Blend) {ss}, d.parts = some ss → (∀ s ∈ ss, s.good) ∧ ∀ {b : Bool} {g : ℝ → ℝ}, Test b g →
    d.run.bind (fun d => integrate d fun x => some (g x)) = some (amount g (g 0) ss)
  | draws d, ss, h => by
    obtain ⟨ls, hl, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨proper, tests⟩ := d.leaves_spec hl
    refine ⟨(leafParts_spec (e := 0) (Test.zero true) h proper).1, fun hg => ?_⟩
    exact (tests [] hg).trans (congrArg some (leafParts_spec hg h proper).2)
  | image o r cs, ss, h =>
    ⟨(drawnParts_spec (value := number) (f := fun _ => 0) (e := 0) h (Test.zero true) (fun _ _ => rfl) fun _ => rfl).1, fun {_ g} hg =>
      (GraphFibre.realBind_total _ _ g).trans (drawnParts_spec (value := number) (f := g) h hg (fun _ _ => rfl) fun _ => rfl).2⟩
  | scale q d, _, h => by
    obtain ⟨p, hp, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨ss, hs, rfl⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨good, tests⟩ := parts_spec d hs
    exact ⟨times_good good, fun hg => by rw [run, integrate_scaleValue, tests hg, amount_times, rational_value hp]; rfl⟩
  | add d e, _, h => by
    obtain ⟨ss, hs, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨ts, ht, rfl⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨good1, tests1⟩ := parts_spec d hs
    obtain ⟨good2, tests2⟩ := parts_spec e ht
    exact ⟨fun s hs => (List.mem_append.1 hs).elim (good1 s) (good2 s), fun hg => by rw [run, integrate_addValue, tests1 hg, tests2 hg, amount_append]; rfl⟩

/-- Tests that agree on the values of points agree on a program that tests a draw. -/
theorem _root_.QSym.Distribution.Uniform.Cuts.Image.run_tests {π α : Type} {value : π → ℝ → α} {f f' : α → Option ℝ} (x : ℝ) (h : ∀ p, f (value p x) = f' (value p x)) :
    ∀ o : Image π, (o.run value x).bind (fun d => integrate d f) = (o.run value x).bind (fun d => integrate d f')
  | .reject => rfl
  | .point p => h p
  | .weighted r p => congrArg (Value.mul (some (r.denote [x]))) (h p)
  | .choose c a b => by
    show (if c.holds [x] = true then a.run value x else b.run value x).bind _ = (if c.holds [x] = true then a.run value x else b.run value x).bind _
    split_ifs
    · exact a.run_tests x h
    · exact b.run_tests x h

/-- A test of the marks is one of the values, with a value for the failure. -/
theorem marked_spec : ∀ (d : Blend) {ss}, d.parts = some ss → d.returns = true → ∀ {b : Bool} {g : ℝ → ℝ} {e : ℝ} (f : D ℝ → Option ℝ),
    (∀ y, f (.dirac y) = some (g y)) → f .zero = some e → Test b g → d.markedRun.bind (fun d => integrate d f) = some (amount g e ss)
  | draws d, ss, h, hr, _, g, e, f, hf, _, hg => by
    obtain ⟨ls, hl, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨proper, tests⟩ := d.leaves_spec hl
    rw [markedRun, d.marks [] hr f g hf]
    exact (tests [] hg).trans (congrArg some (leafParts_spec hg h proper).2)
  | image o r cs, ss, h, _, _, g, e, f, hf, he, hg => by
    have total : ∀ p x, f (mark p x) = some ((f (mark p x)).getD 0) := fun p x => by
      cases p with
      | none => exact (show f .zero = _ from he).trans (by rw [show f (mark none x) = some e from he]; rfl)
      | some p => rw [show f (mark (some p) x) = some (g (p.denote [x])) from hf _]; rfl
    have h := (drawnParts_spec (value := mark) (f := fun d => (f d).getD 0) (e := e) h hg
      (fun q x => by show (f (.dirac _)).getD 0 = _; rw [hf]; rfl) fun x => by show (f .zero).getD 0 = _; rw [he]; rfl).2
    rw [markedRun, ← h]
    show (bind (.density (fun x => some (pdf (r.1.denote []) (r.2.denote []) x)) some) (o.run mark)).bind _ =
      (bind (.density (fun x => some (pdf (r.1.denote []) (r.2.denote []) x)) some) (o.run mark)).bind _
    rw [integrate_bind, integrate_bind]
    exact congrArg (integrate _) (funext fun x => o.run_tests x fun p => total p x)
  | scale q d, _, h, hr, _, g, e, f, hf, he, hg => by
    obtain ⟨p, hp, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨ss, hs, rfl⟩ := Option.map_eq_some_iff.1 h
    rw [markedRun, integrate_scaleValue, marked_spec d hs hr f hf he hg, amount_times, rational_value hp]; rfl
  | add d d', _, h, hr, _, g, e, f, hf, he, hg => by
    obtain ⟨ss, hs, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨ts, ht, rfl⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨hr1, hr2⟩ := Bool.and_eq_true_iff.1 hr
    rw [markedRun, integrate_addValue, marked_spec d hs hr1 f hf he hg, marked_spec d' ht hr2 f hf he hg, amount_append]; rfl
end Blend
#qsym_check_axioms Blend.parts_spec
#qsym_check_axioms Blend.marked_spec

/-! What is shown. -/

/-- The density of the ranges, where every weight is multiplied by `w`. -/
def density (w : ℚ) : List Part → Piece
  | [] => .term .zero
  | .strip p lo hi :: ss => .add (.mask (.and (.le (.rat lo) (.atom 0)) (.le (.atom 0) (.rat hi))) (.term (.rat (w * p / (hi - lo))))) (density w ss)
  | _ :: ss => density w ss

/-- A point with a mass, among points in ascending order. -/
def put (y p : ℚ) : List (ℚ × ℚ) → List (ℚ × ℚ)
  | [] => [(y, p)]
  | (z, q) :: as => if y < z then (y, p) :: (z, q) :: as else if y = z then (z, p + q) :: as else (z, q) :: put y p as
def points (w : ℚ) : List Part → List (ℚ × ℚ)
  | [] => []
  | .atom p y :: ss => if p = 0 then points w ss else put y (w * p) (points w ss)
  | _ :: ss => points w ss

/-- The mass of the failures, of all parts, and the first moment of the values. -/
def failures : List Part → ℚ
  | [] => 0
  | .failure p :: ss => p + failures ss
  | _ :: ss => failures ss
def Part.mass : Part → ℚ
  | strip p _ _ | atom p _ | failure p => p
def Part.moment : Part → ℚ
  | strip p lo hi => p * ((lo + hi) / 2)
  | atom p y => p * y
  | failure _ => 0
def sum (f : Part → ℚ) : List Part → ℚ
  | [] => 0
  | s :: ss => f s + sum f ss

def atomsAmount (g : ℝ → ℝ) : List (ℚ × ℚ) → ℝ
  | [] => 0
  | (y, p) :: as => p * g y + atomsAmount g as

theorem put_amount (y p : ℚ) : ∀ as : List (ℚ × ℚ), atomsAmount g (put y p as) = p * g y + atomsAmount g as
  | [] => rfl
  | (z, q) :: as => by
    unfold put
    split_ifs with h1 h2
    · rfl
    · subst h2; simp only [atomsAmount]; push_cast; ring
    · simp only [atomsAmount, put_amount y p as]; ring

theorem amount_failures (e : ℝ) : ∀ ss : List Part, amount g e ss = amount g 0 ss + failures ss * e
  | [] => by simp [amount, failures]
  | .strip p lo hi :: ss => by simp only [amount, failures, Part.amount, amount_failures e ss]; ring
  | .atom p y :: ss => by simp only [amount, failures, Part.amount, amount_failures e ss]; ring
  | .failure p :: ss => by simp only [amount, failures, Part.amount, amount_failures e ss]; push_cast; ring

theorem amount_mass : ∀ {ss : List Part}, (∀ s ∈ ss, s.good) → amount (fun _ => 1) 1 ss = sum Part.mass ss
  | [], _ => by simp [amount, sum]
  | s :: ss, h => by
    have := h s List.mem_cons_self
    simp only [amount, sum, amount_mass fun t ht => h t (List.mem_cons_of_mem _ ht)]
    push_cast; congr 1
    cases s with
    | strip p lo hi =>
      have hd : ((hi : ℝ) - lo) ≠ 0 := sub_ne_zero.2 (Rat.cast_lt.2 this).ne'
      simp only [Part.amount, Part.mass, intervalIntegral.integral_const, smul_eq_mul, mul_one, inv_mul_cancel₀ hd]
    | atom p y => simp [Part.amount, Part.mass]
    | failure p => simp [Part.amount, Part.mass]

theorem amount_moment : ∀ {ss : List Part}, (∀ s ∈ ss, s.good) → amount (fun x => x) 0 ss = sum Part.moment ss
  | [], _ => by simp [amount, sum]
  | s :: ss, h => by
    have := h s List.mem_cons_self
    simp only [amount, sum, amount_moment fun t ht => h t (List.mem_cons_of_mem _ ht)]
    push_cast; congr 1
    cases s with
    | strip p lo hi =>
      have hd : ((hi : ℝ) - lo) ≠ 0 := sub_ne_zero.2 (Rat.cast_lt.2 this).ne'
      simp only [Part.amount, Part.moment, integral_id]
      push_cast; field_simp; ring
    | atom p y => simp [Part.amount, Part.moment]
    | failure p => simp [Part.amount, Part.moment]

/-- A test of the law adds up to the integral over the density, and the points. -/
theorem density_amount (w : ℚ) (hg : Test b g) : ∀ {ss : List Part}, (∀ s ∈ ss, s.good) →
    Integrable (fun x => (density w ss).denote [x] * g x) ∧ w * amount g 0 ss = (∫ x, (density w ss).denote [x] * g x) + atomsAmount g (points w ss)
  | [], _ => by
    have e : (fun x : ℝ => (density w []).denote [x] * g x) = fun _ => 0 := by funext x; simp [density, Piece.denote, Term.denote]
    exact ⟨by rw [e]; exact integrable_zero _ _ _, by rw [e]; simp [amount, points, atomsAmount]⟩
  | s :: ss, h => by
    obtain ⟨i, v⟩ := density_amount w hg fun t ht => h t (List.mem_cons_of_mem _ ht)
    have good := h s List.mem_cons_self
    simp only [amount, mul_add, v]
    cases s with
    | strip p lo hi =>
      have hl : (lo : ℝ) < hi := Rat.cast_lt.2 good
      have e : (fun x : ℝ => (density w (.strip p lo hi :: ss)).denote [x] * g x) =
          fun x => (w * p : ℝ) * (pdf lo hi x * g x) + (density w ss).denote [x] * g x := by
        funext x
        have m : (if (Cond.and (.le (.rat lo) (.atom 0)) (.le (.atom 0) (.rat hi))).holds [x] = true then (Term.rat (w * p / (hi - lo))).denote [x] else 0) =
            (w * p : ℝ) * pdf lo hi x := by
          unfold pdf
          by_cases hx : x ∈ Icc (lo : ℝ) hi
          · rw [indicator_of_mem hx, if_pos (by simpa [Cond.holds, Term.denote, RealTerm.atomAt] using hx)]
            simp only [Term.denote]; push_cast; rw [div_eq_mul_inv]
          · rw [indicator_of_not_mem hx, mul_zero, if_neg (by simpa [Cond.holds, Term.denote, RealTerm.atomAt] using hx)]
        exact (congrArg (fun t => (t + (density w ss).denote [x]) * g x) m).trans (by ring)
      have j := (Partition.pdf_int hl.le (probe hg lo hi)).const_mul (w * p : ℝ)
      refine ⟨by rw [e]; exact j.add i, ?_⟩
      rw [e, integral_add j i, integral_const_mul, pairing hl.le]
      simp only [Part.amount, points]; ring
    | atom p y =>
      refine ⟨i, ?_⟩
      show w * (p * g y) + _ = (∫ x, (density w ss).denote [x] * g x) + _
      simp only [points]
      split_ifs with hp
      · subst hp; simp
      · rw [put_amount]; push_cast; ring
    | failure p =>
      refine ⟨i, ?_⟩
      show w * (p * 0) + _ = (∫ x, (density w ss).denote [x] * g x) + _
      simp only [points]; ring

/-- Points with their masses as they are shown. -/
def atoms [RealTerm.Values] : List (Term × Term) → D ℝ
  | [] => .zero
  | [(p, y)] => Partition.atom (p.denote []) (y.denote [])
  | (p, y) :: a :: as => .add (Partition.atom (p.denote []) (y.denote [])) (atoms (a :: as))
/-- The law that is shown: a density, or points, or both. -/
def law [RealTerm.Values] : Option Piece → List (Term × Term) → D ℝ
  | none, as => atoms as
  | some y, [] => .density (fun x => some (y.shown [x])) some
  | some y, a :: as => .add (.density (fun x => some (y.shown [x])) some) (atoms (a :: as))
def rationals : List (Term × Term) → Option (List (ℚ × ℚ))
  | [] => some []
  | (p, y) :: as => (rational p).bind fun p => (rational y).bind fun y => (rationals as).map ((y, p) :: ·)

theorem rationals_atoms : ∀ {as : List (Term × Term)} {qs}, rationals as = some qs → integrate (atoms as) (fun x => some (g x)) = some (atomsAmount g qs)
  | [], _, h => by cases h; rfl
  | (p, y) :: as, _, h => by
    obtain ⟨p', hp, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨y', hy, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨qs, hq, rfl⟩ := Option.map_eq_some_iff.1 h
    have one : integrate (Partition.atom (p.denote []) (y.denote [])) (fun x => some (g x)) = some (p' * g y') := by
      rw [rational_value hp, rational_value hy]; rfl
    cases as with
    | nil => cases hq; rw [atoms, one]; simp [atomsAmount]
    | cons a as => rw [atoms, integrate, one, rationals_atoms hq]; rfl

/-- The parts with weights that are multiplied by `w` have the density `y`, which changes at the numbers `cs`, and the points `as`. -/
def shows (w : ℚ) (cs : List ℚ) (y : Option Piece) (as : List (Term × Term)) (ss : List Part) : Bool :=
  (density w ss).close 0 cs (y.getD (.term .zero)) && decide (rationals as = some (points w ss))

theorem shows_spec {w : ℚ} {cs : List ℚ} {y : Option Piece} {as : List (Term × Term)} {ss : List Part} (h : shows w cs y as ss = true)
    (good : ∀ s ∈ ss, s.good) (hg : Test b g) : integrate (law y as) (fun x => some (g x)) = some (w * amount g 0 ss) := by
  obtain ⟨hc, ha⟩ := Bool.and_eq_true_iff.1 h
  have ha := of_decide_eq_true ha
  obtain ⟨i, v⟩ := density_amount w hg good
  have away : ∀ᵐ x : ℝ ∂volume, ∀ c ∈ cs, x ≠ (c : ℝ) := by
    have : {x : ℝ | ∃ c ∈ cs, x = (c : ℝ)}.Finite := by
      refine (List.finite_toSet (cs.map fun c : ℚ => (c : ℝ))).subset ?_
      rintro x ⟨c, hc, rfl⟩
      exact List.mem_map.2 ⟨c, hc, rfl⟩
    refine (ae_iff.2 ?_ : ∀ᵐ x : ℝ ∂volume, ∀ c ∈ cs, x ≠ (c : ℝ))
    have e : {x : ℝ | ¬∀ c ∈ cs, x ≠ (c : ℝ)} = {x : ℝ | ∃ c ∈ cs, x = (c : ℝ)} := by
      ext x; simp only [mem_setOf_eq, not_forall, ne_eq, not_not, exists_prop]
    rw [e]; exact this.measure_zero _
  have ae : (fun x : ℝ => (density w ss).denote [x] * g x) =ᵐ[volume] fun x => (y.getD (.term .zero)).denote [x] * g x := by
    filter_upwards [away] with x hx
    rw [Piece.close_equal [x] 0 cs _ _ hc fun c h => hx c h]
  rw [v]
  cases y with
  | none =>
    have e : ∫ x, (density w ss).denote [x] * g x = 0 := by
      rw [integral_congr_ae ae]; simp [Piece.denote, Term.denote]
    rw [law, rationals_atoms ha, e, zero_add]
  | some y =>
    simp only [Option.getD_some] at ae
    have dens : integrate (.density (fun x => some (y.shown [x])) some) (fun x => some (g x)) = some (∫ x, (density w ss).denote [x] * g x) := by
      show partialIntegral volume (fun x => some (y.shown [x] * g x)) = _
      simp only [Piece.shown_eq]
      rw [Convolution.partial_of_integrable (i.congr ae), integral_congr_ae ae]
    cases as with
    | nil =>
      rw [rationals, Option.some.injEq] at ha
      rw [law, dens, ← ha]; simp [atomsAmount]
    | cons a as => rw [law, integrate, dens, rationals_atoms ha]; rfl

/-! Reports. -/

/-- The parts of a program and what is shown, where all weights are multiplied by
a factor. A program without marks has no failures. -/
def Blend.fits (marks : Bool) (d : Blend) (w : List Part → ℚ) (cs : List ℚ) (y : Option Piece) (as : List (Term × Term)) (more : List Part → Bool) : Bool :=
  match d.parts with
  | some ss => (if marks then d.returns else decide (failures ss = 0)) && shows (w ss) cs y as ss && more ss
  | none => false

theorem Blend.fits_spec {marks : Bool} {d : Blend} {w : List Part → ℚ} {cs : List ℚ} {y : Option Piece} {as : List (Term × Term)} {more : List Part → Bool}
    (h : d.fits marks w cs y as more = true) : ∃ ss, d.parts = some ss ∧ (if marks then d.returns else decide (failures ss = 0)) = true ∧
      shows (w ss) cs y as ss = true ∧ more ss = true := by
  unfold fits at h
  split at h
  · rename_i ss hs
    simp only [Bool.and_eq_true] at h
    exact ⟨ss, hs, h.1.1, h.1.2, h.2⟩
  · cases h

/-- The factor of a normalized law, and the check that there is one. -/
def evidence (ss : List Part) : ℚ := sum Part.mass ss
def share (ss : List Part) : ℚ := (evidence ss)⁻¹
def likely (ss : List Part) : Bool := decide (0 < evidence ss)
def one (_ : List Part) : ℚ := 1

private theorem bounded {f : ℝ → ℝ} (hf : Measurable f) (hb : ∃ C, ∀ x, ‖f x‖ ≤ C) : Test true f := ⟨hf, hb⟩
private theorem constant (r : ℝ) : Test true fun _ : ℝ => r := ⟨measurable_const, ‖r‖, fun _ => le_rfl⟩
private theorem identity : Test false fun x : ℝ => x := ⟨1, 0, by funext x; ring⟩

section
variable (d : Blend) (cs : List ℚ) (y : Option Piece) (as : List (Term × Term))

theorem raw (h : d.fits false one cs y as (fun _ => true) = true) : BoundedEq d.run (some (law y as)) := by
  obtain ⟨ss, hs, h0, h1, -⟩ := Blend.fits_spec h
  obtain ⟨good, tests⟩ := d.parts_spec hs
  intro f hf hb
  rw [tests (bounded hf hb)]
  refine Eq.trans ?_ (shows_spec h1 good (bounded hf hb)).symm
  rw [amount_failures, of_decide_eq_true h0]; simp [one]

theorem run_mass {ss : List Part} (hs : d.parts = some ss) : massValue d.run = some (evidence ss : ℝ) :=
  ((d.parts_spec hs).2 (constant 1)).trans (congrArg some (amount_mass (d.parts_spec hs).1))

theorem report (h : d.fits false share cs y as likely = true) : BoundedNormalized d.run (some (law y as)) := by
  obtain ⟨ss, hs, h0, h1, h2⟩ := Blend.fits_spec h
  obtain ⟨good, tests⟩ := d.parts_spec hs
  refine ⟨(evidence ss : ℚ), Rat.cast_pos.2 (of_decide_eq_true h2), run_mass d hs, fun f hf hb => ?_⟩
  rw [integrate_scaleValue, tests (bounded hf hb)]
  refine Eq.trans ?_ (shows_spec h1 good (bounded hf hb)).symm
  rw [amount_failures, of_decide_eq_true h0]; simp [Value.mul, share]

/-- The first moment, and the mean. -/
def Blend.averages (marks : Bool) (d : Blend) (w : List Part → ℚ) (v : Term) (more : List Part → Bool) : Bool :=
  match d.parts with
  | some ss => (if marks then d.returns else decide (failures ss = 0)) && decide (rational v = some (w ss * sum Part.moment ss)) && more ss
  | none => false

theorem Blend.averages_spec {marks : Bool} {d : Blend} {w : List Part → ℚ} {v : Term} {more : List Part → Bool} (h : d.averages marks w v more = true) :
    ∃ ss, d.parts = some ss ∧ (if marks then d.returns else decide (failures ss = 0)) = true ∧ v.denote [] = w ss * sum Part.moment ss ∧ more ss = true := by
  unfold averages at h
  split at h
  · rename_i ss hs
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    refine ⟨ss, hs, h.1.1, ?_, h.2⟩
    rw [rational_value h.1.2 []]; push_cast; rfl
  · cases h

theorem moment (v : Term) (h : d.averages false one v (fun _ => true) = true) : RawIntegral d.run (fun x => x) (v.denote []) := by
  obtain ⟨ss, hs, h0, h1, -⟩ := Blend.averages_spec h
  obtain ⟨good, tests⟩ := d.parts_spec hs
  refine (tests identity).trans (congrArg some ?_)
  rw [amount_moment good, h1]; simp [one]

theorem mean (v : Term) (h : d.averages false share v likely = true) : ConditionalMean d.run (fun x => x) (v.denote []) := by
  obtain ⟨ss, hs, h0, h1, h2⟩ := Blend.averages_spec h
  obtain ⟨good, tests⟩ := d.parts_spec hs
  have positive : (0 : ℝ) < evidence ss := Rat.cast_pos.2 (of_decide_eq_true h2)
  refine ⟨(evidence ss : ℚ), positive, run_mass d hs, (tests identity).trans (congrArg some ?_)⟩
  rw [amount_moment good, h1, share]; push_cast; rw [mul_inv_cancel_left₀ positive.ne']

/-! The same for marks. The probability of an error is the share of the failures. -/

/-- A law of the values with an atom for the failures. -/
theorem withFailure_tests {a : D ℝ} {q r e : ℝ} (f : D ℝ → ℝ) (ha : integrate a (fun x => some (f (.dirac x))) = some r) (he : f .zero = e) :
    (withFailure (some a) q).bind (fun d => integrate d fun x => some (f x)) = some (r + q * e) := by
  rw [withFailure, integrate_addValue]
  have h : (bindValue (some a) (some fun x => some (.dirac (.dirac x)))).bind (fun d => integrate d fun x => some (f x)) = some r :=
    (integrate_bind a (fun x : ℝ => (some (.dirac (.dirac x)) : Option (D (D ℝ)))) fun x => some (f x)).trans ha
  rw [h]; subst he; rfl

theorem marked_mass {ss : List Part} (hs : d.parts = some ss) (hr : d.returns = true) : massValue d.markedRun = some (evidence ss : ℝ) :=
  (d.marked_spec hs hr (fun _ => some 1) (fun _ => rfl) rfl (constant 1)).trans (congrArg some (amount_mass (d.parts_spec hs).1))

theorem marked_raw (q : Term) (h : d.fits true one cs y as (fun ss => decide (rational q = some (failures ss))) = true) :
    MarkedBoundedEq d.markedRun (withFailure (some (law y as)) (q.denote [])) := by
  obtain ⟨ss, hs, h0, h1, h2⟩ := Blend.fits_spec h
  obtain ⟨good, -⟩ := d.parts_spec hs
  intro f hf hb
  have hg := bounded hf hb
  rw [d.marked_spec hs h0 (fun d => some (f d)) (fun _ => rfl) rfl hg, withFailure_tests f (shows_spec h1 good hg) rfl, amount_failures,
    rational_value (of_decide_eq_true h2)]
  simp [one]

theorem marked_report (q : Term) (h : d.fits true share cs y as (fun ss => likely ss && decide (rational q = some (share ss * failures ss))) = true) :
    MarkedBoundedNormalized d.markedRun (withFailure (some (law y as)) (q.denote [])) := by
  obtain ⟨ss, hs, h0, h1, h2⟩ := Blend.fits_spec h
  obtain ⟨h2, h3⟩ := Bool.and_eq_true_iff.1 h2
  obtain ⟨good, -⟩ := d.parts_spec hs
  refine ⟨(evidence ss : ℚ), Rat.cast_pos.2 (of_decide_eq_true h2), marked_mass d hs h0, fun f hf hb => ?_⟩
  have hg := bounded hf hb
  rw [integrate_scaleValue, d.marked_spec hs h0 (fun d => some (f d)) (fun _ => rfl) rfl hg, withFailure_tests f (shows_spec h1 good hg) rfl,
    amount_failures, rational_value (of_decide_eq_true h3)]
  simp only [Value.mul, Option.some_bind, Option.map_some', share]
  push_cast
  exact congrArg some (by ring)

/-- The mass of the successes. -/
def success (ss : List Part) : ℚ := evidence ss - failures ss

theorem success_mass {ss : List Part} (hs : d.parts = some ss) (hr : d.returns = true) : massValue (bindValue d.markedRun (some some)) = some (success ss : ℝ) := by
  refine (MixtureObservation.bind_test d.markedRun some _).trans
    ((d.marked_spec hs hr (g := fun _ => 1) (e := 0) (fun d => integrate d fun _ => some 1) (fun _ => rfl) rfl (constant 1)).trans (congrArg some ?_))
  have h := amount_failures (g := fun _ => 1) 1 ss
  rw [amount_mass (d.parts_spec hs).1] at h
  rw [success, evidence]; push_cast; linarith

theorem marked_moment (v : Term) (h : d.averages true one v (fun _ => true) = true) :
    RawIntegral (bindValue d.markedRun (some some)) (fun x => x) (v.denote []) := by
  obtain ⟨ss, hs, h0, h1, -⟩ := Blend.averages_spec h
  refine (MixtureObservation.bind_test d.markedRun some _).trans
    ((d.marked_spec hs h0 (e := 0) (fun d => integrate d fun x => some x) (fun _ => rfl) rfl identity).trans (congrArg some ?_))
  rw [amount_moment (d.parts_spec hs).1, h1]; simp [one]

def succeeds (ss : List Part) : Bool := decide (0 < success ss)
def successShare (ss : List Part) : ℚ := (success ss)⁻¹

theorem marked_mean (v : Term) (h : d.averages true successShare v succeeds = true) :
    ConditionalMean (bindValue d.markedRun (some some)) (fun x => x) (v.denote []) := by
  obtain ⟨ss, hs, h0, h1, h2⟩ := Blend.averages_spec h
  have positive : (0 : ℝ) < success ss := Rat.cast_pos.2 (of_decide_eq_true h2)
  refine ⟨(success ss : ℚ), positive, success_mass d hs h0, (MixtureObservation.bind_test d.markedRun some _).trans
    ((d.marked_spec hs h0 (e := 0) (fun d => integrate d fun x => some x) (fun _ => rfl) rfl identity).trans (congrArg some ?_))⟩
  rw [amount_moment (d.parts_spec hs).1, h1, successShare]; push_cast; rw [mul_inv_cancel_left₀ positive.ne']
end
#qsym_check_axioms raw
#qsym_check_axioms report
#qsym_check_axioms moment
#qsym_check_axioms mean
#qsym_check_axioms marked_raw
#qsym_check_axioms marked_report
#qsym_check_axioms marked_moment
#qsym_check_axioms marked_mean
end QSym.Distribution.Uniform.Sweep
