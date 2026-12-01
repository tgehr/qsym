import QSym.DistributionProjection
import QSym.Binding
import QSym.AxiomCheck

/-! Boolean recursions through their indicators. A recursion with Boolean
values is read through the indicator of its values, a recursion with values
in ℝ: negation becomes `1 - x`, a conjunction or a disjunction with a test
that does not read the recursion becomes a mask, and a choice by such a test
becomes a sum of two masks. The Boolean value is where the indicator is 1. -/
namespace QSym.Indicator
open QSym

/-- The indicator of a Boolean in ℝ. -/
noncomputable def ind (b : Bool) : ℝ := if b then 1 else 0

variable {ι β γ : Type}

/-- Programs whose rows commute with a map of their values have completed
values that commute with it too. -/
theorem value_map (p : Recursion.Program ι β β) (q : Recursion.Program ι γ γ) (φ : β → γ)
    (rows : ∀ k x, (p.eval k x).map φ = q.eval (fun y => (k y).map φ) x) (x : ι) :
    (FixedPoint.value p.functional x).map φ = FixedPoint.value q.functional x := by
  classical
  have finite (n : ℕ) : ∀ i, ((FixedPoint.approx p.functional n i).toOption).map φ =
      (FixedPoint.approx q.functional n i).toOption := by
    induction n with
    | zero =>
      intro i
      simp only [FixedPoint.approx, Function.iterate_zero, id, Pi.bot_apply]
      exact (congrArg (Option.map φ) (Part.toOption_eq_none_iff.mpr id)).trans (Part.toOption_eq_none_iff.mpr id).symm
    | succ n ih =>
      intro i
      simp only [FixedPoint.approx, Function.iterate_succ_apply']
      change ((p.continuous i _).toOption).map φ = (q.continuous i _).toOption
      rw [p.toOption_continuous, q.toOption_continuous, rows]
      congr 1
      funext y
      exact ih y
  cases hv : FixedPoint.value p.functional x with
  | some b =>
    obtain ⟨n, hn⟩ := (FixedPoint.value_eq_some_iff _ x b).mp hv
    have hb : (FixedPoint.approx p.functional n x).toOption = some b := Part.toOption_eq_some_iff.mpr hn
    have hq : (FixedPoint.approx q.functional n x).toOption = some (φ b) := by
      rw [← finite n x, hb]; rfl
    exact ((FixedPoint.value_eq_some_iff _ x (φ b)).mpr ⟨n, Part.toOption_eq_some_iff.mp hq⟩).symm
  | none =>
    cases hw : FixedPoint.value q.functional x with
    | none => rfl
    | some c =>
      obtain ⟨n, hn⟩ := (FixedPoint.value_eq_some_iff _ x c).mp hw
      have hc : (FixedPoint.approx q.functional n x).toOption = some c := Part.toOption_eq_some_iff.mpr hn
      rw [← finite n x] at hc
      cases ha : (FixedPoint.approx p.functional n x).toOption with
      | none => rw [ha] at hc; exact absurd hc (by simp)
      | some b =>
        have hb : FixedPoint.value p.functional x = some b :=
          (FixedPoint.value_eq_some_iff _ x b).mpr ⟨n, Part.toOption_eq_some_iff.mp ha⟩
        rw [hv] at hb; exact absurd hb (by simp)

/-- The Boolean value of a recursion is where its indicator is 1. -/
theorem solve (p : Recursion.Program ι Bool Bool) (q : Recursion.Program ι ℝ ℝ)
    (rows : ∀ k x, (p.eval k x).map ind = q.eval (fun y => (k y).map ind) x)
    (minus : Option ℝ) (hm : minus = some (-1)) (k : ι → Option Bool)
    (hk : ∀ x, k x = Value.not (Value.nonzero (Value.add (FixedPoint.value q.functional x) minus))) :
    FixedPoint.value p.functional = k := by
  subst hm
  funext x
  rw [hk, ← value_map p q ind rows x]
  cases FixedPoint.value p.functional x with
  | none => rfl
  | some b => cases b <;> simp [ind, Value.add, Value.nonzero, Value.not]

/-- The leaves of the Boolean program, which do not read the recursion, in
the context of its indicator, where the recursive function has other values. -/
def moveCall {Γ : List Binding.Ty} {s b g : Binding.Ty} : Binding.Substitution (s :: .arrow s b :: Γ) (s :: g :: Γ)
  | _, .here => .var .here
  | _, .there .here => .lam (.constant none)
  | _, .there (.there v) => .var (.there (.there v))

theorem moved {Γ : List Binding.Ty} {s b g τ : Binding.Ty} (e : Binding.Expr (s :: .arrow s b :: Γ) τ) (ξ : QSym.Env)
    (x : Option s.denote) (gv : Option g.denote) (ρ : Binding.Env Γ) :
    (e.subst moveCall).eval ξ (Binding.Env.cons x (Binding.Env.cons gv ρ)) =
      e.eval ξ (Binding.Env.cons x (Binding.Env.cons (some (fun _ => none)) ρ)) := by
  rw [Binding.Expr.eval_subst]
  congr 1
  funext τ v
  cases v with
  | here => rfl
  | there v => cases v with
    | here => rfl
    | there v => simp [moveCall, Binding.Expr.eval, Binding.Env.cons]

/-! Rows of a Boolean program and of its indicator, node by node. The
indicator program reads the indicators of the values of the Boolean one. -/

section
variable {k : ι → Option Bool} {k' : ι → Option ℝ} {x : ι}

theorem call {u u' : ι → Option ι} (hk : k' = fun y => (k y).map ind) (hu : u x = u' x) :
    ((Recursion.Program.call (β := Bool) (.constant u)).eval k x).map ind =
      (Recursion.Program.call (β := ℝ) (.constant u')).eval k' x := by
  subst hk
  simp only [Recursion.Program.eval, hu]
  cases u' x <;> rfl

theorem not {A : Recursion.Program ι Bool Bool} {A' : Recursion.Program ι ℝ ℝ} {hn}
    {c1 cm : ι → Option ℝ} {hl hr hl' hr'}
    (h : (A.eval k x).map ind = A'.eval k' x) (h1 : c1 x = some 1) (hm : cm x = some (-1)) :
    ((Recursion.Program.unary Value.not hn A).eval k x).map ind =
      (Recursion.Program.binary Value.add hl hr (.constant c1) (.binary Value.mul hl' hr' (.constant cm) A')).eval k' x := by
  simp only [Recursion.Program.eval, h1, hm, ← h]
  cases A.eval k x with
  | none => rfl
  | some b => cases b <;> norm_num [ind, Value.add, Value.mul, Value.not]

theorem and {pa pa' : ι → Option Bool} {A : Recursion.Program ι Bool Bool} {A' : Recursion.Program ι ℝ ℝ}
    (hp : pa x = pa' x) (h : (A.eval k x).map ind = A'.eval k' x) :
    ((Recursion.Program.branch (.constant pa) A (.constant (fun _ => some false))).eval k x).map ind =
      (Recursion.Program.branch (.constant pa') A' (.constant (fun _ => some 0))).eval k' x := by
  simp only [Recursion.Program.eval, ← hp]
  cases pa x with
  | none => rfl
  | some b => cases b <;> simp [h, ind]

theorem or {pa npa : ι → Option Bool} {m1 : ι → Option ℝ} {A : Recursion.Program ι Bool Bool}
    {A' : Recursion.Program ι ℝ ℝ} {hl hr}
    (hm : m1 x = Value.mask (pa x) (some 1)) (hnp : npa x = Value.not (pa x)) (h : (A.eval k x).map ind = A'.eval k' x) :
    ((Recursion.Program.branch (.constant pa) (.constant (fun _ => some true)) A).eval k x).map ind =
      (Recursion.Program.binary Value.add hl hr (.constant m1)
        (.branch (.constant npa) A' (.constant (fun _ => some 0)))).eval k' x := by
  simp only [Recursion.Program.eval, hm, hnp, ← h]
  cases pa x with
  | none => rfl
  | some b =>
    rcases A.eval k x with _ | _ | _ <;> cases b <;> simp [ind, Value.add, Value.mask, Value.not]

/-- A choice whose first row does not read the recursion. -/
theorem choice_left {ap npa npa' : ι → Option Bool} {pa pa' a a' : ι → Option Bool} {ma : ι → Option ℝ} {o1 : Option ℝ}
    {B : Recursion.Program ι Bool Bool} {B' : Recursion.Program ι ℝ ℝ} {hl hr}
    (hp : pa x = pa' x) (hv : a x = a' x) (hnp : npa x = Value.not (pa x)) (hnp' : npa' x = Value.not (pa' x))
    (hap : ap x = Value.and (pa x) (a x)) (hma : ma x = Value.mask (pa' x) (Value.mask (a' x) o1)) (h1 : o1 = some 1)
    (hb : (B.eval k x).map ind = B'.eval k' x) :
    ((Recursion.Program.branch (.constant ap) (.constant (fun _ => some true))
      (.branch (.constant npa) B (.constant (fun _ => some false)))).eval k x).map ind =
      (Recursion.Program.binary Value.add hl hr (.constant ma)
        (.branch (.constant npa') B' (.constant (fun _ => some 0)))).eval k' x := by
  subst h1
  simp only [Recursion.Program.eval, hap, hma, hnp, hnp', ← hp, ← hv, ← hb]
  cases pa x with
  | none => rfl
  | some c =>
    rcases a x with _ | _ | _ <;> rcases B.eval k x with _ | _ | _ <;> cases c <;> simp [ind, Value.add, Value.not, Value.and, Value.mask]

/-- A choice whose second row does not read the recursion. -/
theorem choice_right {pa pa' npa npa' b b' bn : ι → Option Bool} {mb : ι → Option ℝ} {o1 : Option ℝ}
    {A : Recursion.Program ι Bool Bool} {A' : Recursion.Program ι ℝ ℝ} {hl hr}
    (hp : pa x = pa' x) (hv : b x = b' x) (hnp : npa x = Value.not (pa x)) (hnp' : npa' x = Value.not (pa' x))
    (hbn : bn x = Value.and (npa x) (b x)) (hmb : mb x = Value.mask (npa' x) (Value.mask (b' x) o1)) (h1 : o1 = some 1)
    (ha : (A.eval k x).map ind = A'.eval k' x) :
    ((Recursion.Program.branch (.branch (.constant pa) A (.constant (fun _ => some false)))
      (.constant (fun _ => some true)) (.constant bn)).eval k x).map ind =
      (Recursion.Program.binary Value.add hl hr (.branch (.constant pa') A' (.constant (fun _ => some 0)))
        (.constant mb)).eval k' x := by
  subst h1
  simp only [Recursion.Program.eval, hbn, hmb, hnp, hnp', ← hp, ← hv, ← ha]
  cases pa x with
  | none => rfl
  | some c =>
    rcases b x with _ | _ | _ <;> rcases A.eval k x with _ | _ | _ <;> cases c <;> simp [ind, Value.add, Value.not, Value.and, Value.mask]

end

#qsym_check_axioms value_map
#qsym_check_axioms solve
#qsym_check_axioms call
#qsym_check_axioms not
#qsym_check_axioms and
#qsym_check_axioms or
#qsym_check_axioms choice_left
#qsym_check_axioms choice_right
#qsym_check_axioms moved

end QSym.Indicator
