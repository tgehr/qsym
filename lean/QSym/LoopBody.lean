import QSym.CylinderLaw
import QSym.DistributionAtomRows

/-! What a loop returns for a state is the value that it keeps from some number of
rounds on. A law of which a test has a value is such a value: the body of a loop
puts the laws of its calls together, and never asks whether one has a value. So
a law that has one stays the same if more of the calls have one. -/
noncomputable section
namespace QSym.Distribution.LoopBody
open Cylinder
variable {α β : Type}

/-- All points from which a program can go on have this property. -/
def Points (P : β → Prop) : D β → Prop
  | .invalid | .zero => True
  | .dirac a => P a
  | .density _ v => ∀ r a, v r = some a → P a
  | .add d e => Points P d ∧ Points P e
  | .scale _ d => Points P d
  | .integral f => ∀ r, Points P (f r)
  | .sum f => ∀ i, Points P (f i)

theorem bind_same {k l : β → Option (D α)} : ∀ {d : D β}, Points (fun a => k a = l a) d → bind d k = bind d l
  | .invalid, _ | .zero, _ => rfl
  | .dirac _, h => h
  | .density w v, h => congrArg some (congrArg Presentation.integral (funext fun r => by
      cases hv : v r with
      | none => rfl
      | some a => exact congrArg (fun x => (scaleValue (w r) x).getD .invalid) (h r a hv)))
  | .add _ _, h => congrArg₂ addValue (bind_same h.1) (bind_same h.2)
  | .scale r _, h => congrArg (scaleValue (some r)) (bind_same h)
  | .integral _, h => congrArg some (congrArg Presentation.integral (funext fun r => congrArg (fun x => x.getD .invalid) (bind_same (h r))))
  | .sum _, h => congrArg some (congrArg Presentation.sum (funext fun i => congrArg (fun x => x.getD .invalid) (bind_same (h i))))

theorem realBind_same {k l : β → Option (D ℝ)} : ∀ {d : D β}, Points (fun a => k a = l a) d → GraphFibre.realBind d k = GraphFibre.realBind d l
  | .invalid, _ | .zero, _ => rfl
  | .dirac _, h => h
  | .density w v, h => congrArg some (congrArg GraphFibre.realIntegralRows (funext fun r => by
      cases hv : v r with
      | none => rfl
      | some a => exact congrArg (fun x => (scaleValue (w r) x).getD .invalid) (h r a hv)))
  | .add _ _, h => congrArg₂ addValue (realBind_same h.1) (realBind_same h.2)
  | .scale r _, h => congrArg (scaleValue (some r)) (realBind_same h)
  | .integral _, h => congrArg some (congrArg GraphFibre.realIntegralRows (funext fun r => congrArg (fun x => x.getD .invalid) (bind_same (h r))))
  | .sum _, h => congrArg some (congrArg Presentation.sum (funext fun i => congrArg (fun x => x.getD .invalid) (realBind_same (h i))))

/-! Tests with a value. -/

private theorem mul_some {x y : Option ℝ} {r : ℝ} (h : Value.mul x y = some r) : (∃ a, x = some a) ∧ ∃ b, y = some b := by
  cases x with
  | none => cases h
  | some a => cases y with
    | none => cases h
    | some b => exact ⟨⟨a, rfl⟩, b, rfl⟩
private theorem add_some {x y : Option ℝ} {r : ℝ} (h : Value.add x y = some r) : (∃ a, x = some a) ∧ ∃ b, y = some b := by
  cases x with
  | none => cases h
  | some a => cases y with
    | none => cases h
    | some b => exact ⟨⟨a, rfl⟩, b, rfl⟩
private theorem integral_some {f : ℝ → Option ℝ} {r : ℝ} (h : partialIntegral MeasureTheory.volume f = some r) (x : ℝ) : ∃ y, f x = some y := by
  unfold partialIntegral at h
  split at h
  · rename_i c; exact c.1 x
  · cases h
private theorem sum_some {f : ℤ → Option ℝ} {r : ℝ} (h : partialSum f = some r) (i : ℤ) : ∃ y, f i = some y := by
  unfold partialSum at h
  split at h
  · rename_i c; exact Option.isSome_iff_exists.1 (c.1 i)
  · cases h

/-- Such a test has a value at all points. -/
theorem points {t : β → Option ℝ} {P : β → Prop} (hP : ∀ a r, t a = some r → P a) : ∀ {d : D β} {r : ℝ}, integrate d t = some r → Points P d
  | .invalid, _, _ | .zero, _, _ => trivial
  | .dirac a, r, h => hP a r h
  | .density w v, _, h => fun x a hv => by
    obtain ⟨y, hy⟩ := integral_some h x
    obtain ⟨_, z, hz⟩ := mul_some hy
    rw [hv] at hz
    exact hP a z hz
  | .add d e, _, h => by
    obtain ⟨⟨a, ha⟩, b, hb⟩ := add_some h
    exact ⟨points hP ha, points hP hb⟩
  | .scale _ d, _, h => by
    obtain ⟨_, a, ha⟩ := mul_some h
    exact points (d := d) hP ha
  | .integral f, _, h => fun x => by
    obtain ⟨y, hy⟩ := integral_some h x
    exact points hP hy
  | .sum f, _, h => fun i => by
    obtain ⟨y, hy⟩ := sum_some h i
    exact points hP hy

/-- A bind that returns real numbers has no other values of tests. -/
theorem real_refines {k : β → Option (D ℝ)} {t : ℝ → Option ℝ} : ∀ {d : D β} {r : ℝ}, (GraphFibre.realBind d k).bind (fun e => integrate e t) = some r → (bind d k).bind (fun e => integrate e t) = some r
  | .invalid, _, h | .zero, _, h | .dirac _, _, h => h
  | .density w v, r, h => GraphFibre.realIntegralRows_partial _ t r h
  | .integral f, r, h => GraphFibre.realIntegralRows_partial _ t r h
  | .add d e, r, h => by
    have h : (addValue (GraphFibre.realBind d k) (GraphFibre.realBind e k)).bind (fun e => integrate e t) = some r := h
    show (addValue (bind d k) (bind e k)).bind (fun e => integrate e t) = some r
    rw [integrate_addValue] at h ⊢
    obtain ⟨⟨a, ha⟩, b, hb⟩ := add_some h
    rw [real_refines ha, real_refines hb, ← ha, ← hb]; exact h
  | .scale c d, r, h => by
    have h : (scaleValue (some c) (GraphFibre.realBind d k)).bind (fun e => integrate e t) = some r := h
    show (scaleValue (some c) (bind d k)).bind (fun e => integrate e t) = some r
    rw [integrate_scaleValue] at h ⊢
    obtain ⟨_, a, ha⟩ := mul_some h
    rw [real_refines ha, ← ha]; exact h
  | .sum f, r, h => by
    have h : partialSum (fun i => integrate ((GraphFibre.realBind (f i) k).getD .invalid) t) = some r := h
    show partialSum (fun i => integrate ((bind (f i) k).getD .invalid) t) = some r
    rw [← h]
    refine congrArg partialSum (funext fun i => ?_)
    obtain ⟨y, hy⟩ := sum_some h i
    rw [hy]
    cases hd : GraphFibre.realBind (f i) k with
    | none => rw [hd] at hy; cases hy
    | some e =>
      have hy : (GraphFibre.realBind (f i) k).bind (fun e => integrate e t) = some y := by rw [hd] at hy ⊢; exact hy
      have hz := real_refines hy
      cases hb : bind (f i) k with
      | none => rw [hb] at hz; cases hz
      | some e' => rw [hb] at hz; exact hz

/-! The order of laws. -/

/-- If a test of the first law has a value, then the second one is the same law. -/
def Stays (x y : Option (D α)) : Prop := ∀ (t : α → Option ℝ) (r : ℝ), Obs x t (some r) → y = x

namespace Stays
variable {x y z : Option (D α)}

theorem refl : Stays x x := fun _ _ _ => rfl
theorem trans (h : Stays x y) (h' : Stays y z) : Stays x z := fun t r hx => by
  obtain rfl := h t r hx
  exact h' t r hx
theorem bind {d d' : Option (D β)} {k k' : β → Option (D α)} (hd : Stays d d') (hk : ∀ a, Stays (k a) (k' a)) : Stays (bindValue d (some k)) (bindValue d' (some k')) := fun t r h => by
  have here : Obs d (fun a => (k a).bind fun e => integrate e t) (some r) := (MixtureObservation.bind_test d k t).symm.trans h
  rw [hd _ _ here]
  cases d with
  | none => rfl
  | some d => exact bind_same (points (fun a r ha => hk a t r ha) here)
theorem real {d d' : Option (D β)} {k k' : β → Option (D ℝ)} (hd : Stays d d') (hk : ∀ a, Stays (k a) (k' a)) : Stays (GraphFibre.realBindValue d (some k)) (GraphFibre.realBindValue d' (some k')) := fun t r h => by
  cases d with
  | none => cases h
  | some d =>
    have here : Obs (some d) (fun a => (k a).bind fun e => integrate e t) (some r) := (MixtureObservation.bind_test (some d) k t).symm.trans (real_refines h)
    rw [hd _ _ here]
    exact realBind_same (points (fun a r ha => hk a t r ha) here)
theorem add {x' y' : Option (D α)} (h : Stays x x') (h' : Stays y y') : Stays (addValue x y) (addValue x' y') := fun t r he => by
  obtain ⟨⟨a, ha⟩, b, hb⟩ := add_some ((integrate_addValue _ _ _).symm.trans he)
  rw [h t a ha, h' t b hb]
theorem scale {w : Option ℝ} (h : Stays x y) : Stays (scaleValue w x) (scaleValue w y) := fun t r he => by
  obtain ⟨_, a, ha⟩ := mul_some ((integrate_scaleValue _ _ _).symm.trans he)
  rw [h t a ha]
theorem weight {w : Option (α → Option ℝ)} (h : Stays x y) : Stays (weightValue w x) (weightValue w y) := fun t r he => by
  cases w with
  | none => cases he
  | some w => cases x with
    | none => cases he
    | some d => rw [h _ r ((integrate_weight d w t).symm.trans he)]
theorem guard {p : Option Bool} (h : Stays x y) : Stays (Binding.guardValue p x) (Binding.guardValue p y) := fun t r he => by
  cases p with
  | none => cases he
  | some b => cases b with
    | false => cases he
    | true => exact h t r he
theorem choose {p : Option Bool} {x' y' : Option (D α)} (h : Stays x x') (h' : Stays y y') : Stays (Binding.conditionalValue p x y) (Binding.conditionalValue p x' y') := fun t r he => by
  cases p with
  | none => cases he
  | some b => cases b with
    | false => exact h' t r he
    | true => exact h t r he
theorem seq {v : Option β} (h : Stays x y) : Stays (v.bind fun _ => x) (v.bind fun _ => y) := fun t r he => by
  cases v with
  | none => cases he
  | some _ => exact h t r he
/-- What follows a draw can need a value first. -/
theorem after {v : Option γ} {d d' : Option (D β)} {k k' : Option (β → Option (D α))} (h : Stays (bindValue d k) (bindValue d' k')) : Stays (bindValue d (v.bind fun _ => k)) (bindValue d' (v.bind fun _ => k')) := fun t r he => by
  cases v with
  | none => cases d <;> cases he
  | some _ => exact h t r he
theorem after_real {v : Option γ} {d d' : Option (D β)} {k k' : Option (β → Option (D ℝ))} (h : Stays (GraphFibre.realBindValue d k) (GraphFibre.realBindValue d' k')) :
    Stays (GraphFibre.realBindValue d (v.bind fun _ => k)) (GraphFibre.realBindValue d' (v.bind fun _ => k')) := fun t r he => by
  cases v with
  | none => cases d <;> cases he
  | some _ => exact h t r he
end Stays

/-! Programs that call a function. -/

/-- The place of a variable. The innermost one has the place 0. -/
def place : Binding.Var Γ a → ℕ
  | .here => 0
  | .there v => place v + 1

/-- Whether a term reads the variable at a place. -/
def reads (e : Binding.Expr Γ a) : ℕ → Bool :=
  Binding.Expr.rec (motive := fun _ _ _ => ℕ → Bool) (var := fun v i => place v == i) (scalar := fun _ _ => false) (constant := fun _ _ => false)
    (unary := fun _ _ x i => x i) (binary := fun _ _ _ x y i => x i || y i) (conditional := fun _ _ _ p x y i => p i || (x i || y i))
    (lam := fun _ b i => b (i+1)) (set := fun _ b i => b (i+1)) (app := fun _ _ f x i => f i || x i) (seq := fun _ _ x y i => x i || y i) e

/-- The same variables, but the function at this place has more values, or the same. -/
structure Near (i : ℕ) (A C : Binding.Ty) (ρ ρ' : Binding.Env Γ) : Prop where
  same (a : Binding.Ty) (v : Binding.Var Γ a) (h : place v ≠ i) : ρ v = ρ' v
  calls (v : Binding.Var Γ (.arrow A (.distribution C))) (h : place v = i) : ∃ g g', ρ v = some g ∧ ρ' v = some g' ∧ ∀ a, Stays (g a) (g' a)

theorem Near.start {Γ : List Binding.Ty} {ρ : Binding.Env Γ} {A C : Binding.Ty} {g g' : A.denote → Option (D C.denote)} (h : ∀ a, Stays (g a) (g' a)) :
    Near 0 A C (Binding.Env.cons (a := .arrow A (.distribution C)) (some g) ρ) (Binding.Env.cons (some g') ρ) where
  same a v hv := by
    cases v with
    | here => exact absurd rfl hv
    | there v => rfl
  calls v hv := by
    cases v with
    | here => exact ⟨g, g', rfl, rfl, h⟩
    | there v => cases hv
theorem Near.cons {Γ : List Binding.Ty} {ρ ρ' : Binding.Env Γ} {i : ℕ} {A C b : Binding.Ty} (h : Near i A C ρ ρ') (x : Option b.denote) :
    Near (i+1) A C (Binding.Env.cons x ρ) (Binding.Env.cons x ρ') where
  same a v hv := by
    cases v with
    | here => rfl
    | there v => exact h.same a v fun e => hv (congrArg (· + 1) e)
  calls v hv := by
    cases v with
    | here => cases hv
    | there v => exact h.calls v (Nat.succ.inj hv)

variable {Γ : List Binding.Ty} {i : ℕ} {A B C E : Binding.Ty}

private theorem no {p q : Bool} (h : (p || q) = false) : p = false ∧ q = false := Bool.or_eq_false_iff.1 h

/-- A term that does not read the function has the same value. -/
theorem unread (ξ : QSym.Env) (e : Binding.Expr Γ a) : ∀ {i : ℕ} {ρ ρ' : Binding.Env Γ}, reads e i = false → Near i A C ρ ρ' → e.evalDirect ξ ρ = e.evalDirect ξ ρ' := by
  induction e with
  | var v => exact fun h n => n.same _ v fun e => by rw [show reads (.var v) _ = (place v == _) from rfl, e, beq_self_eq_true] at h; cases h
  | scalar | constant => exact fun _ _ => rfl
  | unary f x hx => exact fun h n => congrArg f (hx h n)
  | binary f x y hx hy => exact fun h n => congrArg₂ f (hx (no h).1 n) (hy (no h).2 n)
  | conditional p x y hp hx hy => exact fun h n => Binding.conditional_congr (hp (no h).1 n) (hx (no (no h).2).1 n) (hy (no (no h).2).2 n)
  | lam b hb => exact fun h n => congrArg some (funext fun x => hb h (n.cons (some x)))
  | set b hb => exact fun h n => congrArg some (Set.ext fun x => (hb h (n.cons (some x))).congr_left)
  | app f x hf hx => exact fun h n => congrArg₂ (fun f x => Option.bind f fun f => Option.bind x f) (hf (no h).1 n) (hx (no h).2 n)
  | seq x y hx hy => exact fun h n => congrArg₂ (fun x y => Option.bind x fun _ => y) (hx (no h).1 n) (hy (no h).2 n)

/-- A program keeps a value of which a test has one, if the function at this place has more of them. -/
def Keeps (i : ℕ) (A C : Binding.Ty) (e : Binding.Expr Γ (.distribution E)) : Prop :=
  ∀ (ξ : QSym.Env) (ρ ρ' : Binding.Env Γ), Near i A C ρ ρ' → Stays (e.evalDirect ξ ρ) (e.evalDirect ξ ρ')

namespace Keeps
variable {d e : Binding.Expr Γ (.distribution E)}

theorem free (h : reads d i = false) : Keeps i A C d := fun ξ ρ ρ' n => by rw [unread ξ d h n]; exact .refl
theorem call {v : Binding.Var Γ (.arrow A (.distribution C))} {x : Binding.Expr Γ A} (hv : place v = i) (hx : reads x i = false) : Keeps i A C (.app (.var v) x) := fun ξ ρ ρ' n => by
  obtain ⟨g, g', hg, hg', h⟩ := n.calls v hv
  show Stays ((ρ v).bind fun g => (x.evalDirect ξ ρ).bind g) ((ρ' v).bind fun g => (x.evalDirect ξ ρ').bind g)
  rw [hg, hg', ← unread ξ x hx n]
  cases x.evalDirect ξ ρ with
  | none => exact .refl
  | some a => exact h a
theorem bind {k : Binding.Expr (E :: Γ) (.distribution B)} (hd : Keeps i A C d) (hk : Keeps (i+1) A C k) : Keeps i A C (.binary bindValue d (.lam k)) :=
  fun ξ ρ ρ' n => .bind (hd ξ ρ ρ' n) fun a => hk ξ _ _ (n.cons (some a))
theorem real {k : Binding.Expr (E :: Γ) (.distribution (.scalar .real))} (hd : Keeps i A C d) (hk : Keeps (i+1) A C k) : Keeps i A C (.binary (c := .distribution (.scalar .real)) GraphFibre.realBindValue d (.lam k)) :=
  fun ξ ρ ρ' n => .real (hd ξ ρ ρ' n) fun a => hk ξ _ _ (n.cons (some a))
theorem add (hd : Keeps i A C d) (he : Keeps i A C e) : Keeps i A C (.binary addValue d e) := fun ξ ρ ρ' n => .add (hd ξ ρ ρ' n) (he ξ ρ ρ' n)
theorem scale {w : Binding.Expr Γ (.scalar .real)} (hw : reads w i = false) (hd : Keeps i A C d) : Keeps i A C (.binary scaleValue w d) := fun ξ ρ ρ' n => by
  show Stays (scaleValue (w.evalDirect ξ ρ) _) (scaleValue (w.evalDirect ξ ρ') _)
  rw [← unread ξ w hw n]; exact .scale (hd ξ ρ ρ' n)
theorem weight {w : Binding.Expr Γ (.arrow E (.scalar .real))} (hw : reads w i = false) (hd : Keeps i A C d) : Keeps i A C (.binary weightValue w d) := fun ξ ρ ρ' n => by
  show Stays (weightValue (w.evalDirect ξ ρ) _) (weightValue (w.evalDirect ξ ρ') _)
  rw [← unread ξ w hw n]; exact .weight (hd ξ ρ ρ' n)
theorem guard {p : Binding.Expr Γ (.scalar .bool)} (hp : reads p i = false) (hd : Keeps i A C d) : Keeps i A C (.binary Binding.guardValue p d) := fun ξ ρ ρ' n => by
  show Stays (Binding.guardValue (p.evalDirect ξ ρ) _) (Binding.guardValue (p.evalDirect ξ ρ') _)
  rw [← unread ξ p hp n]; exact .guard (hd ξ ρ ρ' n)
theorem choose {p : Binding.Expr Γ (.scalar .bool)} (hp : reads p i = false) (hd : Keeps i A C d) (he : Keeps i A C e) : Keeps i A C (.conditional p d e) := fun ξ ρ ρ' n => by
  show Stays (Binding.conditionalValue (p.evalDirect ξ ρ) _ _) (Binding.conditionalValue (p.evalDirect ξ ρ') _ _)
  rw [← unread ξ p hp n]; exact .choose (hd ξ ρ ρ' n) (he ξ ρ ρ' n)
theorem seq {x : Binding.Expr Γ B} (hx : reads x i = false) (hd : Keeps i A C d) : Keeps i A C (.seq x d) := fun ξ ρ ρ' n => by
  show Stays ((x.evalDirect ξ ρ).bind _) ((x.evalDirect ξ ρ').bind _)
  rw [← unread ξ x hx n]; exact .seq (hd ξ ρ ρ' n)
/-- The value of a variable is given in front of the program. -/
theorem given {x : Binding.Expr Γ B} {k : Binding.Expr (B :: Γ) (.distribution E)} (hx : reads x i = false) (hk : Keeps (i+1) A C k) : Keeps i A C (.app (.lam k) x) := fun ξ ρ ρ' n => by
  show Stays ((x.evalDirect ξ ρ).bind _) ((x.evalDirect ξ ρ').bind _)
  rw [← unread ξ x hx n]
  cases x.evalDirect ξ ρ with
  | none => exact .refl
  | some a => exact hk ξ _ _ (n.cons (some a))
end Keeps

/-! Loops. -/

section
variable {b : Binding.Expr (A :: .arrow A (.distribution C) :: Γ) (.distribution C)} {ξ : QSym.Env} {ρ : Binding.Env Γ}

/-- The body of a loop for a state, where `g` stands for its calls. -/
abbrev body (b : Binding.Expr (A :: .arrow A (.distribution C) :: Γ) (.distribution C)) (ξ : QSym.Env) (ρ : Binding.Env Γ) (g : A.denote → Option (D C.denote)) (s : A.denote) : Option (D C.denote) :=
  b.evalDirect ξ (Binding.Env.cons (some s) (Binding.Env.cons (some g) ρ))

/-- The recursion that a loop is, in either form. -/
def Recursive {ι : Type} (G : Option ((ι → Option (D α)) → Option (ι → Option (D α))) → Option (ι → Option (D α))) : Prop := G = Atomic.functionValue ∨ G = Recursion.fixedValue

/-- A value of which a test has one stays the same in further rounds. -/
theorem settled (h : Keeps 1 A C b) {M : ℕ} {s : A.denote} {t : C.denote → Option ℝ} {r : ℝ} (hr : Obs (Recursion.iterate (fun g => some fun s => body b ξ ρ g s) M s) t (some r)) (m : ℕ) (hm : M ≤ m) :
    Recursion.iterate (fun g => some fun s => body b ξ ρ g s) m s = Recursion.iterate (fun g => some fun s => body b ξ ρ g s) M s := by
  have step (m : ℕ) : ∀ s, Stays (Recursion.iterate (fun g => some fun s => body b ξ ρ g s) m s) (Recursion.iterate (fun g => some fun s => body b ξ ρ g s) (m+1) s) := by
    induction m with
    | zero => exact fun s t r he => by cases he
    | succ m ih => exact fun s => h ξ _ _ ((Near.start ih).cons (some s))
  have all : Stays (Recursion.iterate (fun g => some fun s => body b ξ ρ g s) M s) (Recursion.iterate (fun g => some fun s => body b ξ ρ g s) m s) := by
    induction m, hm using Nat.le_induction with
    | base => exact .refl
    | succ m _ ih => exact ih.trans (step m s)
  exact all t r hr

/-- So a loop has the tests that it has after enough rounds. -/
theorem tested (h : Keeps 1 A C b) {G : Option ((A.denote → Option (D C.denote)) → Option (A.denote → Option (D C.denote))) → Option (A.denote → Option (D C.denote))} (hG : Recursive G)
    {p : Binding.Expr Γ (.distribution C)} {i : Binding.Expr Γ A} (hp : p = .app (.unary G (.lam (.lam b))) i) {s : A.denote} (hs : i.evalDirect ξ ρ = some s) {M : ℕ} {t : C.denote → Option ℝ} {r : ℝ}
    (hr : Obs (Recursion.iterate (fun g => some fun s => body b ξ ρ g s) M s) t (some r)) : Obs (p.evalDirect ξ ρ) t (some r) := by
  subst hp
  show Obs ((G (some fun g => some fun s => body b ξ ρ g s)).bind fun f => (i.evalDirect ξ ρ).bind f) t _
  rw [hs]
  have all := settled h hr
  cases hv : Recursion.iterate (fun g => some fun s => body b ξ ρ g s) M s with
  | none => rw [hv] at hr; cases hr
  | some v =>
    rw [hv] at hr all
    have e : Recursion.settle (fun j => Recursion.iterate (fun g => some fun s => body b ξ ρ g s) j s) = some v := Recursion.settle_eq_some M all
    have e : ((G (some fun g => some fun s => body b ξ ρ g s)).bind fun f => (some s).bind f) = some v := by
      rcases hG with rfl | rfl
      · show (Recursion.settle fun j => Recursion.iterate _ j s).orElse (fun _ => Atomic.kernelValueAt (fun k y => (some fun s => body b ξ ρ k s).bind (· y)) s) = some v
        rw [e]; rfl
      · exact e
    rw [e]; exact hr
end

#qsym_check_axioms tested
end QSym.Distribution.LoopBody
