import QSym.DensityLeaf

/-!
An expression as a line in its first variable, with coefficients that read the
others.
-/
set_option linter.unusedSectionVars false
noncomputable section
namespace QSym.RealTerm
variable [Values]

/-! Lines in the first variable. -/

def Term.plus : Term → Term → Term
  | .zero, b => b
  | a, .zero => a
  | a, b => .add a b
def Term.negate : Term → Term
  | .zero => .zero
  | .neg a => a
  | a => .neg a
def Term.minus : Term → Term → Term
  | a, .zero => a
  | .zero, b => b.negate
  | a, b => .sub a b
def Term.over : Term → Term → Term
  | .zero, _ => .zero
  | a, .one => a
  | a, b => .div a b
def Term.times : Term → Term → Term
  | .zero, _ => .zero
  | _, .zero => .zero
  | .one, b => b
  | a, .one => a
  | a, b => .mul a b

theorem Term.plus_value (xs : List ℝ) (a b : Term) : (a.plus b).denote xs = a.denote xs + b.denote xs := by
  unfold Term.plus; split
  · exact (zero_add _).symm
  · exact (add_zero _).symm
  · rfl
theorem Term.negate_value (xs : List ℝ) (a : Term) : a.negate.denote xs = -a.denote xs := by
  unfold Term.negate; split
  · exact neg_zero.symm
  · exact (neg_neg _).symm
  · rfl
theorem Term.minus_value (xs : List ℝ) (a b : Term) : (a.minus b).denote xs = a.denote xs - b.denote xs := by
  unfold Term.minus; split
  · exact (sub_zero _).symm
  · exact (Term.negate_value xs _).trans (zero_sub _).symm
  · rfl
theorem Term.over_value (xs : List ℝ) (a b : Term) : (a.over b).denote xs = a.denote xs / b.denote xs := by
  unfold Term.over; split
  · exact (zero_div _).symm
  · exact (div_one _).symm
  · rfl
theorem Term.times_value (xs : List ℝ) (a b : Term) : (a.times b).denote xs = a.denote xs * b.denote xs := by
  unfold Term.times; split
  · exact (zero_mul _).symm
  · exact (mul_zero _).symm
  · exact (one_mul _).symm
  · exact (mul_one _).symm
  · rfl

/-- The slope, unless the first variable does not occur, and the rest. Both read the variables behind it. -/
def Term.line : Term → Option (Option Term × Term)
  | .atom 0 => some (some .one, .zero)
  | .atom (i + 1) => some (none, .atom i)
  | .neg a => a.line.map fun c => (c.1.map .negate, c.2.negate)
  | .inv a => a.line.bind fun c => if c.1.isNone then some (none, .inv c.2) else none
  | .add a b => a.line.bind fun c => b.line.map fun d => (match c.1, d.1 with
      | none, x => x
      | x, none => x
      | some x, some y => some (x.plus y), c.2.plus d.2)
  | .sub a b => a.line.bind fun c => b.line.map fun d => (match c.1, d.1 with
      | x, none => x
      | none, some y => some y.negate
      | some x, some y => some (x.minus y), c.2.minus d.2)
  | .mul a b => a.line.bind fun c => b.line.bind fun d => match c.1, d.1 with
      | none, y => some (y.map (Term.times c.2), c.2.times d.2)
      | some x, none => some (some (x.times d.2), c.2.times d.2)
      | some _, some _ => none
  | .div a b => a.line.bind fun c => b.line.bind fun d => if d.1.isNone then some (c.1.map (·.over d.2), c.2.over d.2) else none
  | .pow a n => a.line.bind fun c => if c.1.isNone then some (none, .pow c.2 n) else if n = 1 then some c else none
  | .fn f a => a.line.bind fun c => if c.1.isNone then some (none, .fn f c.2) else none
  | a => some (none, a)

/-- The slope as a number. -/
def slope (a : Option Term) (xs : List ℝ) : ℝ := a.elim 0 (Term.denote xs)

theorem Term.line_value (y : ℝ) (xs : List ℝ) : ∀ {t : Term} {c : Option Term × Term}, t.line = some c → t.denote (y :: xs) = slope c.1 xs * y + c.2.denote xs
  | .zero, _, h | .one, _, h | .nat _, _, h | .int _, _, h | .rat _, _, h => by cases h; simp [slope, Term.denote]
  | .atom 0, _, h => by cases h; simp [slope, Term.denote, atomAt]
  | .atom (i + 1), _, h => by cases h; simp [slope, Term.denote, atomAt]
  | .neg a, _, h => by
    obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.1 h
    show -a.denote _ = _
    rw [line_value y xs hc]
    obtain ⟨x, b⟩ := c
    cases x <;> simp [slope, Term.negate_value]; ring
  | .inv a, _, h => by
    obtain ⟨c, hc, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨x, b⟩ := c
    cases x with
    | some _ => cases h
    | none => cases h; show (a.denote _)⁻¹ = _; rw [line_value y xs hc]; simp [slope, Term.denote]
  | .add a b, _, h => by
    obtain ⟨c, hc, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨d, hd, rfl⟩ := Option.map_eq_some_iff.1 h
    show a.denote _ + b.denote _ = _
    rw [line_value y xs hc, line_value y xs hd]
    obtain ⟨x, b⟩ := c; obtain ⟨x', b'⟩ := d
    cases x <;> cases x' <;> simp only [slope, Option.elim, Term.plus_value] <;> ring
  | .sub a b, _, h => by
    obtain ⟨c, hc, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨d, hd, rfl⟩ := Option.map_eq_some_iff.1 h
    show a.denote _ - b.denote _ = _
    rw [line_value y xs hc, line_value y xs hd]
    obtain ⟨x, b⟩ := c; obtain ⟨x', b'⟩ := d
    cases x <;> cases x' <;> simp only [slope, Option.elim, Term.minus_value, Term.negate_value] <;> ring
  | .mul a b, _, h => by
    obtain ⟨c, hc, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨d, hd, h⟩ := Option.bind_eq_some_iff.1 h
    show a.denote _ * b.denote _ = _
    rw [line_value y xs hc, line_value y xs hd]
    obtain ⟨x, b⟩ := c; obtain ⟨x', b'⟩ := d
    cases x <;> cases x' <;> cases h <;> simp only [slope, Option.elim, Option.map, Term.times_value] <;> ring
  | .div a b, _, h => by
    obtain ⟨c, hc, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨d, hd, h⟩ := Option.bind_eq_some_iff.1 h
    show a.denote _ / b.denote _ = _
    rw [line_value y xs hc, line_value y xs hd]
    obtain ⟨x, b⟩ := c; obtain ⟨x', b'⟩ := d
    cases x' with
    | some _ => cases h
    | none => cases h; cases x <;> simp only [slope, Option.elim, Option.map, Term.over_value] <;> ring
  | .pow a n, _, h => by
    obtain ⟨c, hc, h⟩ := Option.bind_eq_some_iff.1 h
    show a.denote _ ^ n = _
    rw [line_value y xs hc]
    obtain ⟨x, b⟩ := c
    cases x with
    | none => cases h; simp [slope, Term.denote]
    | some x =>
      by_cases hn : n = 1
      · simp only [Option.isNone_some, Bool.false_eq_true, if_false, hn, if_true] at h
        cases h; rw [hn, pow_one]
      · simp [hn] at h
  | .fn f a, _, h => by
    obtain ⟨c, hc, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨x, b⟩ := c
    cases x with
    | some _ => cases h
    | none => cases h; show f.at (a.denote _) = _; rw [line_value y xs hc]; simp [slope, Term.denote]

end QSym.RealTerm
