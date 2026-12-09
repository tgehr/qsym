import QSym.Recursion
import QSym.Distribution
import QSym.Binding
import QSym.DistributionAtomicKernel

/-! A recursion whose result at each argument is a point mass at the result of a
recursion on values: its values are the point masses at the values of the
latter, also where its unfolding is not continuous, as when a recursive call is
consulted inside the kernel of a composition. -/
namespace QSym.Recursion
open QSym.Distribution

variable {α β : Type}

theorem fixed_dirac (F : (α → Option (D β)) → Option (α → Option (D β)))
    (E : (α → Option β) → α → Option β)
    (h : (some fun k => F (fun m => diracValue (k m)) : Option ((α → Option β) → Option (α → Option (D β)))) =
      some fun k => some fun x => diracValue (E k x)) :
    fixedValue (some F) =
      (fixedValue (some fun k => some (E k))).bind (fun H => some fun x => diracValue (H x)) := by
  have hk : ∀ k : α → Option β, F (fun x => (k x).map Presentation.dirac) =
      (some (E k)).map (fun H x => (H x).map Presentation.dirac) :=
    fun k => congrFun (Option.some.inj h) k
  rw [fixed_map Presentation.dirac (fun _ _ e => Presentation.dirac.inj e) F _ hk]
  cases fixedValue (some fun k => some (E k)) <;> rfl

/-- A recursive kernel whose results are point masses wherever its calls are,
whose recursion on values is defined everywhere: its least fixed point is
reached everywhere, and no limit of the kernel is consulted. -/
theorem function_dirac (F : (α → Option (D β)) → Option (α → Option (D β)))
    (E : (α → Option β) → α → Option β)
    (h : (some fun k => F (fun m => diracValue (k m)) : Option ((α → Option β) → Option (α → Option (D β)))) =
      some fun k => some fun x => diracValue (E k x))
    (hd : ((fixedValue (some fun k => some (E k))).bind fun H => some fun x => Binding.definedValue (H x)) =
      some fun _ => some true) :
    Distribution.Atomic.functionValue (some F) =
      (fixedValue (some fun k => some (E k))).bind (fun H => some fun x => diracValue (H x)) := by
  have hk : ∀ k : α → Option β, F (fun x => (k x).map Presentation.dirac) =
      (some (E k)).map (fun H x => (H x).map Presentation.dirac) :=
    fun k => congrFun (Option.some.inj h) k
  have hF := fixed_map Presentation.dirac (fun _ _ e => Presentation.dirac.inj e) F _ hk
  obtain ⟨Hg, hG⟩ : ∃ Hg, fixedValue (some fun k => some (E k)) = some Hg := ⟨_, rfl⟩
  rw [hG] at hd hF ⊢
  have total (x : α) : ∃ v, Hg x = some v := by
    have hx := congrFun (Option.some.inj hd) x
    cases hv : Hg x with
    | none => rw [hv] at hx; exact (Bool.false_ne_true (Option.some.inj hx)).elim
    | some v => exact ⟨v, rfl⟩
  simp only [Distribution.Atomic.functionValue, Option.some_bind, hF, Option.map_some']
  refine congrArg some (funext fun x => ?_)
  obtain ⟨v, hv⟩ := total x
  simp only [hv]
  rfl

/-- A recursive kernel whose results are point masses wherever its calls are:
at an argument where the recursion on values is defined, its least fixed point
is reached, and no limit of the kernel is consulted. -/
theorem function_dirac_at (F : (α → Option (D β)) → Option (α → Option (D β)))
    (E : (α → Option β) → α → Option β)
    (h : (some fun k => F (fun m => diracValue (k m)) : Option ((α → Option β) → Option (α → Option (D β)))) =
      some fun k => some fun x => diracValue (E k x))
    (x : Option α)
    (hd : Binding.definedValue ((fixedValue (some fun k => some (E k))).bind fun H => x.bind H) = some true) :
    (Distribution.Atomic.functionValue (some F)).bind (fun K => x.bind K) =
      diracValue ((fixedValue (some fun k => some (E k))).bind fun H => x.bind H) := by
  have hk : ∀ k : α → Option β, F (fun x => (k x).map Presentation.dirac) =
      (some (E k)).map (fun H x => (H x).map Presentation.dirac) :=
    fun k => congrFun (Option.some.inj h) k
  have hF := fixed_map Presentation.dirac (fun _ _ e => Presentation.dirac.inj e) F _ hk
  obtain ⟨Hg, hG⟩ : ∃ Hg, fixedValue (some fun k => some (E k)) = some Hg := ⟨_, rfl⟩
  rw [hG] at hd hF ⊢
  cases x with
  | none => exact (Bool.false_ne_true (Option.some.inj (show some false = some true from hd))).elim
  | some y =>
    cases hy : Hg y with
    | none =>
      simp only [Binding.definedValue, Option.some_bind, hy, Option.isSome_none] at hd
      exact absurd (Option.some.inj hd) Bool.false_ne_true
    | some v =>
      show (Distribution.Atomic.functionValue (some F)).bind (fun K => K y) = diracValue (Hg y)
      rw [hy]
      simp only [Distribution.Atomic.functionValue, Option.some_bind, hF, Option.map_some', hy]
      rfl

/-- A call of the point masses at the values of a function. -/
theorem app_dirac {γ : Type} (x : Option γ) (g : Option (γ → Option β)) :
    x.bind (fun m => diracValue (g.bind fun h => (some m).bind h)) = diracValue (g.bind fun h => x.bind h) := by
  cases x <;> cases g <;> rfl

/-- A point mass passes through a sequence, a guard and a branch. -/
theorem seq_dirac {γ : Type} (x : Option γ) (y : Option β) :
    x.bind (fun _ => diracValue y) = diracValue (x.bind fun _ => y) := by
  cases x <;> rfl

/-- A sequence before a value that is undefined where the sequenced one is. -/
theorem seq_dirac_strict {γ : Type} (x : Option γ) (y : Option β) (h : x = none → y = none) :
    x.bind (fun _ => diracValue y) = diracValue y := by
  cases x with
  | none => rw [h rfl]; rfl
  | some _ => rfl

/-- A sum of complementary masks, as a branch is elaborated, is undefined where
both of its values are. -/
theorem masks_none {γ : Type} [AddZeroClass γ] (add : Option γ → Option γ → Option γ) (ha : add = Value.add)
    (p : Option Bool) (x y : Option γ) (hx : x = none) (hy : y = none) :
    add (Value.mask p x) (Value.mask (Value.not p) y) = none := by
  subst ha hx hy
  cases p with
  | none => rfl
  | some b => cases b <;> rfl

theorem masks_none_swap {γ : Type} [AddZeroClass γ] (add : Option γ → Option γ → Option γ) (ha : add = Value.add)
    (p : Option Bool) (x y : Option γ) (hx : x = none) (hy : y = none) :
    add (Value.mask (Value.not p) y) (Value.mask p x) = none := by
  subst ha hx hy
  cases p with
  | none => rfl
  | some b => cases b <;> rfl

/-- A mask whose test holds is undefined where its value is. -/
theorem mask_none_of {γ : Type} [Zero γ] (p : Option Bool) (x : Option γ) (hp : p = some true) (hx : x = none) :
    Value.mask p x = none := by
  subst hp hx; rfl

/-- A mask whose test fails, negated, is undefined where its value is. -/
theorem mask_not_none_of {γ : Type} [Zero γ] (p : Option Bool) (x : Option γ) (hp : p = some false) (hx : x = none) :
    Value.mask (Value.not p) x = none := by
  subst hp hx; rfl

/-- A mask whose test is undefined is undefined. -/
theorem mask_cond_none {γ : Type} [Zero γ] (p : Option Bool) (x : Option γ) (hp : p = none) :
    Value.mask p x = none := by
  subst hp; rfl

/-- A value undefined whichever value a test has is undefined. -/
theorem split_none {γ : Type} (p : Option Bool) (v : Option γ) (ht : p = some true → v = none)
    (hf : p = some false → v = none) (hn : p = none → v = none) : v = none := by
  cases p with
  | none => exact hn rfl
  | some b =>
    cases b with
    | false => exact hf rfl
    | true => exact ht rfl

theorem guard_dirac (p : Option Bool) (y : Option β) :
    Binding.guardValue p (diracValue y) = diracValue (Binding.guardValue p y) := by
  cases p with
  | none => rfl
  | some b => cases b <;> rfl

theorem conditional_dirac (p : Option Bool) (y z : Option β) :
    Binding.conditionalValue p (diracValue y) (diracValue z) = diracValue (Binding.conditionalValue p y z) := by
  cases p with
  | none => rfl
  | some b => cases b <;> rfl

/-- A branch can drop a guard on the value of its first arm where its test
entails the guard at each input. -/
theorem conditional_guard_implication {α β : Type} (p q : α → Option Bool) (v w : α → Option β)
    (h : some (fun x => Value.or (Value.not (p x)) (q x)) = some (fun _ : α => some true)) :
    some (fun x => Binding.conditionalValue (p x) (Binding.guardValue (q x) (v x)) (w x)) =
      some (fun x => Binding.conditionalValue (p x) (v x) (w x)) := by
  apply congrArg some
  funext x
  have hx := congrFun (Option.some.inj h) x
  cases hp : p x with
  | none => rfl
  | some b =>
    cases b with
    | false => rfl
    | true =>
      rw [hp] at hx
      exact congrArg (fun u => Binding.conditionalValue (some true) u (w x)) (Binding.guard_of_true (v x) hx)

/-- The same for the second arm, where the failure of the test entails the
guard. -/
theorem conditional_guard_implication_else {α β : Type} (p q : α → Option Bool) (v w : α → Option β)
    (h : some (fun x => Value.or (p x) (q x)) = some (fun _ : α => some true)) :
    some (fun x => Binding.conditionalValue (p x) (v x) (Binding.guardValue (q x) (w x))) =
      some (fun x => Binding.conditionalValue (p x) (v x) (w x)) := by
  apply congrArg some
  funext x
  have hx := congrFun (Option.some.inj h) x
  cases hp : p x with
  | none => rfl
  | some b =>
    cases b with
    | true => rfl
    | false =>
      rw [hp] at hx
      exact congrArg (fun u => Binding.conditionalValue (some false) (v x) u) (Binding.guard_of_true (w x) hx)

/-- The test of a branch decides the test of a branch in one of its arms, at
each input: the inner branch is the arm that the test selects. -/
theorem conditional_inner_then_true {α β : Type} (p q : α → Option Bool) (u v w : α → Option β)
    (h : some (fun x => Value.or (Value.not (p x)) (q x)) = some (fun _ : α => some true)) :
    some (fun x => Binding.conditionalValue (p x) (Binding.conditionalValue (q x) (u x) (v x)) (w x)) =
      some (fun x => Binding.conditionalValue (p x) (u x) (w x)) := by
  apply congrArg some
  funext x
  have hx := congrFun (Option.some.inj h) x
  cases hp : p x with
  | none => rfl
  | some b =>
    cases b with
    | false => rfl
    | true =>
      rw [hp] at hx
      have hq : q x = some true := by
        cases hq : q x with
        | none => rw [hq] at hx; simp [Value.or, Value.not] at hx
        | some c => cases c with
          | true => rfl
          | false => rw [hq] at hx; simp [Value.or, Value.not] at hx
      simp [Binding.conditionalValue, hq]

theorem conditional_inner_then_false {α β : Type} (p q : α → Option Bool) (u v w : α → Option β)
    (h : some (fun x => Value.or (Value.not (p x)) (Value.not (q x))) = some (fun _ : α => some true)) :
    some (fun x => Binding.conditionalValue (p x) (Binding.conditionalValue (q x) (u x) (v x)) (w x)) =
      some (fun x => Binding.conditionalValue (p x) (v x) (w x)) := by
  apply congrArg some
  funext x
  have hx := congrFun (Option.some.inj h) x
  cases hp : p x with
  | none => rfl
  | some b =>
    cases b with
    | false => rfl
    | true =>
      rw [hp] at hx
      have hq : q x = some false := by
        cases hq : q x with
        | none => rw [hq] at hx; simp [Value.or, Value.not] at hx
        | some c => cases c with
          | false => rfl
          | true => rw [hq] at hx; simp [Value.or, Value.not] at hx
      simp [Binding.conditionalValue, hq]

theorem conditional_inner_else_true {α β : Type} (p q : α → Option Bool) (u v w : α → Option β)
    (h : some (fun x => Value.or (p x) (q x)) = some (fun _ : α => some true)) :
    some (fun x => Binding.conditionalValue (p x) (w x) (Binding.conditionalValue (q x) (u x) (v x))) =
      some (fun x => Binding.conditionalValue (p x) (w x) (u x)) := by
  apply congrArg some
  funext x
  have hx := congrFun (Option.some.inj h) x
  cases hp : p x with
  | none => rfl
  | some b =>
    cases b with
    | true => rfl
    | false =>
      rw [hp] at hx
      have hq : q x = some true := by
        cases hq : q x with
        | none => rw [hq] at hx; simp [Value.or, Value.not] at hx
        | some c => cases c with
          | true => rfl
          | false => rw [hq] at hx; simp [Value.or, Value.not] at hx
      simp [Binding.conditionalValue, hq]

theorem conditional_inner_else_false {α β : Type} (p q : α → Option Bool) (u v w : α → Option β)
    (h : some (fun x => Value.or (p x) (Value.not (q x))) = some (fun _ : α => some true)) :
    some (fun x => Binding.conditionalValue (p x) (w x) (Binding.conditionalValue (q x) (u x) (v x))) =
      some (fun x => Binding.conditionalValue (p x) (w x) (v x)) := by
  apply congrArg some
  funext x
  have hx := congrFun (Option.some.inj h) x
  cases hp : p x with
  | none => rfl
  | some b =>
    cases b with
    | true => rfl
    | false =>
      rw [hp] at hx
      have hq : q x = some false := by
        cases hq : q x with
        | none => rw [hq] at hx; simp [Value.or, Value.not] at hx
        | some c => cases c with
          | false => rfl
          | true => rw [hq] at hx; simp [Value.or, Value.not] at hx
      simp [Binding.conditionalValue, hq]

/-- The point masses at the values of a function, at an argument, are the
point mass at its value there. -/
theorem masses_call (R : Option (α → Option β)) (a : Option α) :
    (R.bind (fun H => some fun x => diracValue (H x))).bind (fun g => a.bind g) =
      diracValue (R.bind (fun g => a.bind g)) := by
  cases R <;> cases a <;> rfl

end QSym.Recursion
