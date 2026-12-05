import QSym.Recursion
import QSym.Binding

/-! A recursion whose least fixed point is total keeps it where its program is
made more defined: the least fixed point of the program that extends it is
above it, and a total function has nothing above it. So a call that a
sequence reads only for its definedness can be dropped from a recursion that
is defined everywhere. -/

namespace QSym.Recursion

variable {α β γ δ ε : Type}

/-- A program extends another where every value of the other is its own. -/
def Program.Extends (p q : Program α β γ) : Prop :=
  ∀ g x v, p.eval g x = some v → q.eval g x = some v

theorem Program.Extends.refl (p : Program α β γ) : p.Extends p := fun _ _ _ h => h

theorem Program.Extends.unary {f : Option γ → Option δ} {hn : f none = none} {p p' : Program α β γ}
    (hp : p.Extends p') : (Program.unary f hn p).Extends (.unary f hn p') := by
  intro g x v h
  have h' : f (p.eval g x) = some v := h
  show f (p'.eval g x) = some v
  cases hx : p.eval g x with
  | none => rw [hx, hn] at h'; exact Option.noConfusion h'
  | some u => rw [hp g x u hx]; rw [hx] at h'; exact h'

theorem Program.Extends.binary {f : Option γ → Option δ → Option ε} {hl : ∀ y, f none y = none}
    {hr : ∀ x, f x none = none} {p p' : Program α β γ} {q q' : Program α β δ}
    (hp : p.Extends p') (hq : q.Extends q') : (Program.binary f hl hr p q).Extends (.binary f hl hr p' q') := by
  intro g x v h
  have h' : f (p.eval g x) (q.eval g x) = some v := h
  show f (p'.eval g x) (q'.eval g x) = some v
  cases hx : p.eval g x with
  | none => rw [hx, hl] at h'; exact Option.noConfusion h'
  | some u =>
    cases hy : q.eval g x with
    | none => rw [hy, hr] at h'; exact Option.noConfusion h'
    | some w => rw [hp g x u hx, hq g x w hy]; rw [hx, hy] at h'; exact h'

theorem Program.Extends.branch {c c' : Program α β Bool} {p p' q q' : Program α β γ}
    (hc : c.Extends c') (hp : p.Extends p') (hq : q.Extends q') :
    (Program.branch c p q).Extends (.branch c' p' q') := by
  intro g x v h
  have h' : (c.eval g x).bind (fun b => if b then p.eval g x else q.eval g x) = some v := h
  show (c'.eval g x).bind (fun b => if b then p'.eval g x else q'.eval g x) = some v
  cases hx : c.eval g x with
  | none => rw [hx] at h'; exact Option.noConfusion h'
  | some b =>
    rw [hc g x b hx]
    rw [hx] at h'
    cases b with
    | false => exact hq g x v h'
    | true => exact hp g x v h'

theorem Program.Extends.call {p p' : Program α β α} (hp : p.Extends p') :
    (Program.call p).Extends (.call p') := by
  intro g x v h
  have h' : (p.eval g x).bind g = some v := h
  show (p'.eval g x).bind g = some v
  cases hx : p.eval g x with
  | none => rw [hx] at h'; exact Option.noConfusion h'
  | some u => rw [hp g x u hx]; rw [hx] at h'; exact h'

/-- A sequence is extended by its second operand. -/
theorem Program.Extends.seq {p : Program α β γ} {q q' : Program α β δ}
    {hl : ∀ y, (fun (x : Option γ) (y : Option δ) => x.bind (fun _ => y)) none y = none}
    {hr : ∀ x, (fun (x : Option γ) (y : Option δ) => x.bind (fun _ => y)) x none = none}
    (hq : q.Extends q') : (Program.binary (fun (x : Option γ) (y : Option δ) => x.bind (fun _ => y)) hl hr p q).Extends q' := by
  intro g x v h
  have h' : (p.eval g x).bind (fun _ => q.eval g x) = some v := h
  cases hx : p.eval g x with
  | none => rw [hx] at h'; exact Option.noConfusion h'
  | some u => rw [hx] at h'; exact hq g x v h'

/-- The least fixed point of a program is below that of a program that
extends it, and so is that one where it is total. -/
theorem Program.value_extend (p q : Program α β β) (hpq : p.Extends q)
    (htot : ∀ x, ∃ v, FixedPoint.value p.functional x = some v) :
    FixedPoint.value p.functional = FixedPoint.value q.functional := by
  classical
  have hle : p.functional (FixedPoint.least q.functional) ≤ FixedPoint.least q.functional := by
    intro x v hv
    have h1 : (p.continuous x (FixedPoint.least q.functional)).toOption = some v :=
      Part.toOption_eq_some_iff.mpr hv
    rw [p.toOption_continuous] at h1
    have h2 := hpq _ x v h1
    rw [← q.toOption_continuous] at h2
    have h3 : v ∈ q.functional (FixedPoint.least q.functional) x := Part.toOption_eq_some_iff.mp h2
    rw [FixedPoint.unfold] at h3
    exact h3
  have hFG := FixedPoint.least_le p.functional hle
  funext x
  obtain ⟨v, hv⟩ := htot x
  rw [hv]
  have hm : v ∈ FixedPoint.least p.functional x :=
    (FixedPoint.mem_least_iff _ x v).mpr ((FixedPoint.value_eq_some_iff _ x v).mp hv)
  exact ((FixedPoint.value_eq_some_iff _ x v).mpr ((FixedPoint.mem_least_iff _ x v).mp (hFG x v hm))).symm

/-- A recursion whose definedness reads true everywhere is total. -/
theorem total_of_everywhere {p : Program α β β} {f : Option (α → Option β)}
    (hf : f = some (FixedPoint.value p.functional))
    (hd : (f.bind fun H => some fun x => Binding.definedValue (H x)) = some fun _ => some true) :
    ∀ x, ∃ v, FixedPoint.value p.functional x = some v := by
  subst hf
  intro x
  have hx := congrFun (Option.some.inj hd) x
  cases hv : FixedPoint.value p.functional x with
  | none => rw [hv] at hx; exact (Bool.false_ne_true (Option.some.inj hx)).elim
  | some v => exact ⟨v, rfl⟩

/-- The value of a recursion that is total is that of a program that extends
its own. -/
theorem fixed_extend {f f' : Option (α → Option β)} {p q : Program α β β}
    (hf : f = some (FixedPoint.value p.functional)) (hf' : f' = some (FixedPoint.value q.functional))
    (hpq : p.Extends q)
    (hd : (f.bind fun H => some fun x => Binding.definedValue (H x)) = some fun _ => some true) :
    f = f' := by
  rw [hf, hf', Program.value_extend p q hpq (total_of_everywhere hf hd)]

end QSym.Recursion
