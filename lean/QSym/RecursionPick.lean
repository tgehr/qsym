import QSym.RecursionMoment
import QSym.RecursionPrefix
import QSym.DistributionBindObservation
import QSym.DistributionTestScale

/-! Randomized recursions on the naturals whose calls read the recursion only
below the argument, as one that draws a natural below its argument and calls
itself there does. A draw of a natural below a bound is a sum over the naturals
of point masses at them under a test, and the unfolding of such a recursion,
a composition with it, is a sum whose terms are only requests: its
approximations do not keep their values. But the unfolding at an argument reads
the recursion only below it, so that its approximations settle there on the
solution of its equation, which strong recursion builds. Its results then test
as finitely many weighted points do, or are missing at every test, and their
masses and moments are those of the unfolding at point masses with the same
masses and moments, as for the recursions whose results are finite
combinations of point masses. -/

namespace QSym.Recursion
open Distribution

variable {β γ δ : Type}

/-! ## Finitely many weighted points -/

/-- The integral of a test against finitely many weighted points: missing as
soon as the test is missing at one of them. -/
noncomputable def listIntegral (l : List (γ × ℝ)) (f : γ → Option ℝ) : Option ℝ :=
  l.foldr (fun p acc => Value.add (Value.mul (some p.2) (f p.1)) acc) (some 0)

theorem listIntegral_nil (f : γ → Option ℝ) : listIntegral [] f = some 0 := rfl

theorem listIntegral_cons (p : γ × ℝ) (l : List (γ × ℝ)) (f : γ → Option ℝ) :
    listIntegral (p :: l) f = Value.add (Value.mul (some p.2) (f p.1)) (listIntegral l f) := rfl

theorem listIntegral_append (l l' : List (γ × ℝ)) (f : γ → Option ℝ) :
    listIntegral (l ++ l') f = Value.add (listIntegral l f) (listIntegral l' f) := by
  induction l with
  | nil => exact (Value.add_zero_left _).symm
  | cons p l ih =>
    rw [List.cons_append, listIntegral_cons, listIntegral_cons, ih]
    cases Value.mul (some p.2) (f p.1) <;> cases listIntegral l f <;> cases listIntegral l' f <;>
      simp [Value.add, add_assoc]

/-- The points scaled by a weight. -/
def scaleList (r : ℝ) (l : List (γ × ℝ)) : List (γ × ℝ) := l.map (fun p => (p.1, r * p.2))

theorem listIntegral_scale (r : ℝ) (l : List (γ × ℝ)) (f : γ → Option ℝ) :
    listIntegral (scaleList r l) f = Value.mul (some r) (listIntegral l f) := by
  induction l with
  | nil => simp [scaleList, listIntegral_nil, Value.mul]
  | cons p l ih =>
    have ih' : listIntegral (l.map (fun p => (p.1, r * p.2))) f = Value.mul (some r) (listIntegral l f) := ih
    show listIntegral ((p.1, r * p.2) :: l.map (fun p => (p.1, r * p.2))) f = _
    rw [listIntegral_cons, listIntegral_cons, ih']
    cases f p.1 <;> cases listIntegral l f <;> simp [Value.add, Value.mul, mul_add, mul_assoc]

/-- A test missing at a point of the list is missing on it. -/
theorem listIntegral_missing (l : List (γ × ℝ)) (f : γ → Option ℝ) (a : γ × ℝ) (ha : a ∈ l)
    (hf : f a.1 = none) : listIntegral l f = none := by
  induction l with
  | nil => cases ha
  | cons p l ih =>
    rw [listIntegral_cons]
    rcases List.mem_cons.mp ha with h | h
    · subst h; rw [hf]; rfl
    · rw [ih h]; cases Value.mul (some p.2) (f p.1) <;> rfl

/-- A constant test integrates to the constant times the mass. -/
theorem listIntegral_const (l : List (γ × ℝ)) (c : ℝ) :
    listIntegral l (fun _ => some c) = Value.mul (some c) (listIntegral l (fun _ => some 1)) := by
  induction l with
  | nil => simp [listIntegral_nil, Value.mul]
  | cons p l ih =>
    rw [listIntegral_cons, listIntegral_cons, ih]
    cases listIntegral l (fun _ => some 1) <;> simp [Value.add, Value.mul] <;> ring

/-- A test affine in a defined weight integrates to the same affine combination
of the moment and the mass. -/
theorem listIntegral_affine (l : List (γ × ℝ)) (w : γ → Option ℝ) (hw : ∀ x, ∃ r, w x = some r) (s o : ℝ) :
    listIntegral l (fun a => Value.add (Value.mul (some s) (w a)) (some o)) =
      Value.add (Value.mul (some s) (listIntegral l w)) (Value.mul (some o) (listIntegral l (fun _ => some 1))) := by
  induction l with
  | nil => simp [listIntegral_nil, Value.mul, Value.add]
  | cons p l ih =>
    rw [listIntegral_cons, listIntegral_cons, listIntegral_cons, ih]
    obtain ⟨r, hr⟩ := hw p.1
    rw [hr]
    cases listIntegral l w <;> cases listIntegral l (fun _ => some 1) <;> simp [Value.add, Value.mul] <;> ring

/-- Tests that agree wherever the second is defined integrate alike, or the
second is missing. -/
theorem listIntegral_either (l : List (γ × ℝ)) (f f' : γ → Option ℝ)
    (h : ∀ a, f a = f' a ∨ f' a = none) :
    listIntegral l f = listIntegral l f' ∨ listIntegral l f' = none := by
  induction l with
  | nil => exact .inl rfl
  | cons p l ih =>
    rw [listIntegral_cons, listIntegral_cons]
    rcases h p.1 with hp | hp
    · rcases ih with hl | hl
      · exact .inl (by rw [hp, hl])
      · exact .inr (by rw [hl]; cases Value.mul (some p.2) (f' p.1) <;> rfl)
    · exact .inr (by rw [hp]; rfl)

theorem add_none_right (x : Option ℝ) : Value.add x none = none := by cases x <;> rfl

/-! ## Presentations that test as finitely many weighted points -/

/-- A presentation whose tests integrate as finitely many weighted points do, or
whose tests are all missing. -/
def Finitary (e : D γ) : Prop :=
  (∃ l : List (γ × ℝ), ∀ f, integrate e f = listIntegral l f) ∨ ∀ f, integrate e f = none

/-- A presentation that is missing or tests as finitely many weighted points. -/
def FinitaryValue (d : Option (D γ)) : Prop := ∀ e, d = some e → Finitary e

theorem finitary_invalid : Finitary (Presentation.invalid : D γ) := .inr fun _ => rfl

theorem finitary_zero : Finitary (Presentation.zero : D γ) := .inl ⟨[], fun _ => rfl⟩

theorem finitary_dirac (x : γ) : Finitary (Presentation.dirac x) :=
  .inl ⟨[(x, 1)], fun f => by
    show f x = Value.add (Value.mul (some 1) (f x)) (some 0)
    rw [Value.mul_one_left, Value.add_zero_right]⟩

theorem finitary_add {a b : D γ} (ha : Finitary a) (hb : Finitary b) : Finitary (.add a b) := by
  rcases ha with ⟨l, hl⟩ | ha
  · rcases hb with ⟨l', hl'⟩ | hb
    · exact .inl ⟨l ++ l', fun f => by
        show Value.add (integrate a f) (integrate b f) = _
        rw [hl, hl', listIntegral_append]⟩
    · exact .inr fun f => by
        show Value.add (integrate a f) (integrate b f) = none
        rw [hb]; cases integrate a f <;> rfl
  · exact .inr fun f => by
      show Value.add (integrate a f) (integrate b f) = none
      rw [ha]; rfl

theorem finitary_scale (r : ℝ) {a : D γ} (ha : Finitary a) : Finitary (.scale r a) := by
  rcases ha with ⟨l, hl⟩ | ha
  · exact .inl ⟨scaleList r l, fun f => by
      show Value.mul (some r) (integrate a f) = _
      rw [hl, listIntegral_scale]⟩
  · exact .inr fun f => by
      show Value.mul (some r) (integrate a f) = none
      rw [ha]; rfl

theorem finitaryValue_none : FinitaryValue (none : Option (D γ)) := fun _ h => Option.noConfusion h

theorem finitaryValue_zero : FinitaryValue (zeroValue : Option (D γ)) := fun e h => by
  cases h; exact finitary_zero

theorem finitaryValue_dirac (x : Option γ) : FinitaryValue (diracValue x) := fun e h => by
  cases x with
  | none => exact Option.noConfusion h
  | some x => cases h; exact finitary_dirac x

theorem finitaryValue_add {a b : Option (D γ)} (ha : FinitaryValue a) (hb : FinitaryValue b) :
    FinitaryValue (addValue a b) := fun e h => by
  cases a with
  | none => exact Option.noConfusion h
  | some a =>
    cases b with
    | none => exact Option.noConfusion h
    | some b => cases h; exact finitary_add (ha a rfl) (hb b rfl)

theorem finitaryValue_scale (r : Option ℝ) {a : Option (D γ)} (ha : FinitaryValue a) :
    FinitaryValue (scaleValue r a) := fun e h => by
  cases r with
  | none => exact Option.noConfusion h
  | some r =>
    cases a with
    | none => exact Option.noConfusion h
    | some a => cases h; exact finitary_scale r (ha a rfl)

/-- Kernels that test as finitely many weighted points at the points of a list
compose with it into finitely many weighted points, or into a presentation whose
tests are all missing. -/
theorem listIntegral_kernels (l : List (γ × ℝ)) (K : γ → Option (D δ))
    (hK : ∀ p ∈ l, FinitaryValue (K p.1)) :
    (∃ l' : List (δ × ℝ), ∀ f, listIntegral l (fun a => (K a).bind (fun b => integrate b f)) = listIntegral l' f) ∨
      ∀ f, listIntegral l (fun a => (K a).bind (fun b => integrate b f)) = none := by
  induction l with
  | nil => exact .inl ⟨[], fun _ => rfl⟩
  | cons p l ih =>
    have ihl := ih (fun q hq => hK q (List.mem_cons_of_mem _ hq))
    have hp := hK p List.mem_cons_self
    cases hk : K p.1 with
    | none =>
      exact .inr fun f => by
        rw [listIntegral_cons, hk]; rfl
    | some e =>
      rcases hp e hk with ⟨le, hle⟩ | he
      · rcases ihl with ⟨l', hl'⟩ | hl'
        · refine .inl ⟨scaleList p.2 le ++ l', fun f => ?_⟩
          rw [listIntegral_cons, hk, listIntegral_append, listIntegral_scale, ← hl', ← hle]; rfl
        · exact .inr fun f => by
            rw [listIntegral_cons, hl' f]; cases Value.mul (some p.2) _ <;> rfl
      · exact .inr fun f => by
          rw [listIntegral_cons, hk]
          show Value.add (Value.mul (some p.2) (integrate e f)) _ = none
          rw [he]; rfl

/-- A composition of a presentation that tests as finitely many weighted points
with kernels that do so at all points. -/
theorem finitaryValue_bind {d : Option (D γ)} (hd : FinitaryValue d) (K : γ → Option (D δ))
    (hK : ∀ a, FinitaryValue (K a)) : FinitaryValue (bindValue d (some K)) := fun e h => by
  cases d with
  | none => exact Option.noConfusion h
  | some d =>
    have hb : Distribution.bind d K = some e := h
    have hi : ∀ f, integrate e f = integrate d (fun x => (K x).bind (fun b => integrate b f)) := fun f => by
      have := integrate_bind d K f
      rw [hb] at this; exact this
    rcases hd d rfl with ⟨l, hl⟩ | hdn
    · rcases listIntegral_kernels l K (fun p _ => hK p.1) with ⟨l', hl'⟩ | hn
      · exact .inl ⟨l', fun f => by rw [hi, hl, hl']⟩
      · exact .inr fun f => by rw [hi, hl, hn]
    · exact .inr fun f => by rw [hi, hdn]

/-- The tests of a sum indexed by ℕ are the scalar sums of the tests of its terms. -/
theorem integrate_sumNat (d : ℕ → Option (D γ)) (f : γ → Option ℝ) :
    (sumNatValue (some d)).bind (fun e => integrate e f) =
      Summation.value norm (some (fun n => (d n).bind (fun e => integrate e f))) := by
  rw [← Distribution.partialSum_nat]
  change partialSum (fun i => integrate (if 0 ≤ i then (d i.toNat).getD .invalid else .zero) f) = _
  congr 1
  funext i
  by_cases h : 0 ≤ i
  · rw [if_pos h, if_pos h]
    cases d i.toNat <;> rfl
  · rw [if_neg h, if_neg h]
    rfl

/-- A finite sum of terms that test as finitely many weighted points. -/
theorem finite_range_lists (d : ℕ → Option (D γ)) :
    ∀ m, (∀ n, n < m → FinitaryValue (d n)) →
      (∃ l : List (γ × ℝ), ∀ f, Summation.finite (Finset.range m) (fun n => (d n).bind (fun e => integrate e f)) = listIntegral l f) ∨
        ∀ f, Summation.finite (Finset.range m) (fun n => (d n).bind (fun e => integrate e f)) = none
  | 0, _ => .inl ⟨[], fun f => Summation.finite_empty _⟩
  | m+1, hd => by
    have step : ∀ f, Summation.finite (Finset.range (m+1)) (fun n => (d n).bind (fun e => integrate e f)) =
        Value.add (Summation.finite (Finset.range m) (fun n => (d n).bind (fun e => integrate e f)))
          ((d m).bind (fun e => integrate e f)) := fun f => by
      rw [Summation.range_succ]
      cases Summation.finite (Finset.range m) (fun n => (d n).bind (fun e => integrate e f)) <;>
        cases (d m).bind (fun e => integrate e f) <;> rfl
    rcases finite_range_lists d m (fun n hn => hd n (by omega)) with ⟨l, hl⟩ | hl
    · cases hm : d m with
      | none => exact .inr fun f => by rw [step, hm]; exact add_none_right _
      | some e =>
        rcases hd m (by omega) e hm with ⟨le, hle⟩ | he
        · exact .inl ⟨l ++ le, fun f => by rw [step, hl, hm, listIntegral_append]; exact congrArg _ (hle f)⟩
        · exact .inr fun f => by
            rw [step, hm]
            show Value.add _ (integrate e f) = none
            rw [he]; exact add_none_right _
    · exact .inr fun f => by rw [step, hl]; rfl

/-- A sum indexed by ℕ of terms that test as finitely many weighted points, zero
from some index on. -/
theorem finitaryValue_sumNat (d : ℕ → Option (D γ)) (M : ℕ) (hz : ∀ n, M ≤ n → d n = zeroValue)
    (hd : ∀ n, n < M → FinitaryValue (d n)) : FinitaryValue (sumNatValue (some d)) := fun e h => by
  have hi : ∀ f, integrate e f = Summation.finite (Finset.range M) (fun n => (d n).bind (fun e => integrate e f)) := by
    intro f
    have h1 := integrate_sumNat d f
    rw [h] at h1
    refine h1.trans (Summation.finite_support (norm : ℝ → ℝ) norm_zero (Finset.range M) _ (fun n hn => ?_))
    rw [hz n (by simpa using hn)]; rfl
  rcases finite_range_lists d M hd with ⟨l, hl⟩ | hl
  · exact .inl ⟨l, fun f => by rw [hi, hl]⟩
  · exact .inr fun f => by rw [hi, hl]

/-! ## Programs that draw naturals below a bound -/

/-- Programs whose results are distributions, at a natural argument, reading a
recursion whose results are such: point masses at values, calls at arguments,
missing and zero distributions, sums, scalings, branches, compositions whose
kernels may call the recursion, draws of a natural with weights, as a sum
over the naturals of point masses under a test, whose kernels may call the
recursion at the natural drawn, and sums over the naturals of programs under a
test, which may call the recursion at the natural summed. -/
inductive Pick (β : Type) : Type → Type 1 where
  | dirac {γ : Type} : (ℕ → Option γ) → Pick β γ
  | call : (ℕ → Option ℕ) → Pick β β
  | fail {γ : Type} : Pick β γ
  | zero {γ : Type} : Pick β γ
  | add {γ : Type} : Pick β γ → Pick β γ → Pick β γ
  | scale {γ : Type} : (ℕ → Option ℝ) → Pick β γ → Pick β γ
  | branch {γ : Type} : (ℕ → Option Bool) → Pick β γ → Pick β γ → Pick β γ
  | bind {γ δ : Type} : Pick β γ → (γ → Pick β δ) → Pick β δ
  | draw {γ : Type} : (ℕ → ℕ → Option Bool) → (ℕ → ℕ → Option ℝ) → (ℕ → Pick β γ) → Pick β γ
  | sum {γ : Type} : (ℕ → ℕ → Option Bool) → (ℕ → Pick β γ) → Pick β γ

/-- The source of a draw at an argument: the point masses at the naturals that
pass its test there, with their weights. -/
def drawSource (t : ℕ → ℕ → Option Bool) (r : ℕ → ℕ → Option ℝ) (x : ℕ) : Option (D ℕ) :=
  sumNatValue (some fun i => (t i x).bind (fun b => if b then scaleValue (r i x) (diracValue (some i)) else zeroValue))

def Pick.eval (g : ℕ → Option (D β)) (x : ℕ) : {γ : Type} → Pick β γ → Option (D γ)
  | _, .dirac v => diracValue (v x)
  | _, .call a => (a x).bind g
  | _, .fail => none
  | _, .zero => zeroValue
  | _, .add p q => addValue (p.eval g x) (q.eval g x)
  | _, .scale r p => scaleValue (r x) (p.eval g x)
  | _, .branch c p q => (c x).bind (fun b => if b then p.eval g x else q.eval g x)
  | _, .bind p k => bindValue (p.eval g x) (some fun a => (k a).eval g x)
  | _, .draw t r k => bindValue (drawSource t r x) (some fun a => (k a).eval g x)
  | _, .sum t k => sumNatValue (some fun i => (t i x).bind (fun b => if b then (k i).eval g x else zeroValue))

/-- A draw composes term by term: its terms at the naturals that pass the test
are the kernels there with their weights, the others are zero or missing. -/
theorem draw_terms (t : ℕ → ℕ → Option Bool) (r : ℕ → ℕ → Option ℝ) (x : ℕ) (K : ℕ → Option (D γ)) :
    bindValue (drawSource t r x) (some K) =
      sumNatValue (some fun i => (t i x).bind (fun b => if b then scaleValue (r i x) (K i) else zeroValue)) := by
  unfold drawSource
  rw [bind_sumNatValue _ (some K) (fun _ => some K) (fun _ => rfl)]
  show sumNatValue _ = sumNatValue _
  congr 2
  funext i
  cases t i x with
  | none => rfl
  | some b =>
    cases b with
    | false => rfl
    | true =>
      show bindValue (scaleValue (r i x) (diracValue (some i))) (some K) = scaleValue (r i x) (K i)
      cases r i x <;> rfl

/-- Where a program reads the recursion at an argument `x`: its calls read it
below `x`, and its draws pass their tests only at finitely many naturals. -/
def Pick.Below (x : ℕ) : {γ : Type} → Pick β γ → Prop
  | _, .dirac _ => True
  | _, .call a => ∀ y, a x = some y → y < x
  | _, .fail => True
  | _, .zero => True
  | _, .add p q => p.Below x ∧ q.Below x
  | _, .scale _ p => p.Below x
  | _, .branch c p q => (c x = some true → p.Below x) ∧ (c x = some false → q.Below x)
  | _, .bind p k => p.Below x ∧ ∀ a, (k a).Below x
  | _, .draw t _ k => (∃ M, ∀ i, M ≤ i → t i x = some false) ∧ ∀ i, t i x = some true → (k i).Below x
  | _, .sum t k => (∃ M, ∀ i, M ≤ i → t i x = some false) ∧ ∀ i, t i x = some true → (k i).Below x

/-- A program that reads the recursion below `x` reads it there alike. -/
theorem Pick.eval_below {g g' : ℕ → Option (D β)} {x : ℕ} (h : ∀ y, y < x → g y = g' y) :
    ∀ {γ : Type} (p : Pick β γ), p.Below x → p.eval g x = p.eval g' x
  | _, .dirac _, _ => rfl
  | _, .call a, hp => by
    show (a x).bind g = (a x).bind g'
    cases ha : a x with
    | none => rfl
    | some y => exact h y (hp y ha)
  | _, .fail, _ => rfl
  | _, .zero, _ => rfl
  | _, .add p q, hpq => by
    obtain ⟨hp, hq⟩ := hpq
    show addValue _ _ = addValue _ _
    rw [Pick.eval_below h p hp, Pick.eval_below h q hq]
  | _, .scale r p, hp => by
    show scaleValue _ _ = scaleValue _ _
    rw [Pick.eval_below h p hp]
  | _, .branch c p q, hpq => by
    obtain ⟨hp, hq⟩ := hpq
    show (c x).bind _ = (c x).bind _
    cases hc : c x with
    | none => rfl
    | some b =>
      cases b with
      | false => exact Pick.eval_below h q (hq hc)
      | true => exact Pick.eval_below h p (hp hc)
  | _, .bind p k, hpk => by
    obtain ⟨hp, hk⟩ := hpk
    show bindValue (p.eval g x) _ = bindValue (p.eval g' x) _
    rw [Pick.eval_below h p hp]
    congr 2
    funext a
    exact Pick.eval_below h (k a) (hk a)
  | _, .draw t r k, htk => by
    obtain ⟨_, hk⟩ := htk
    show bindValue (drawSource t r x) _ = bindValue (drawSource t r x) _
    rw [draw_terms, draw_terms]
    congr 2
    funext i
    cases ht : t i x with
    | none => rfl
    | some b =>
      cases b with
      | false => rfl
      | true =>
        show scaleValue (r i x) ((k i).eval g x) = scaleValue (r i x) ((k i).eval g' x)
        rw [Pick.eval_below h (k i) (hk i ht)]
  | _, .sum t k, htk => by
    obtain ⟨_, hk⟩ := htk
    show sumNatValue _ = sumNatValue _
    congr 2
    funext i
    cases ht : t i x with
    | none => rfl
    | some b =>
      cases b with
      | false => rfl
      | true => exact Pick.eval_below h (k i) (hk i ht)

/-- The results of a program that reads the recursion below `x` test as
finitely many weighted points there, where those of the recursion below `x`
do. -/
theorem Pick.eval_finitary {g : ℕ → Option (D β)} {x : ℕ} (hg : ∀ y, y < x → FinitaryValue (g y)) :
    ∀ {γ : Type} (p : Pick β γ), p.Below x → FinitaryValue (p.eval g x)
  | _, .dirac v, _ => finitaryValue_dirac (v x)
  | _, .call a, hp => by
    show FinitaryValue ((a x).bind g)
    cases ha : a x with
    | none => exact finitaryValue_none
    | some y => exact hg y (hp y ha)
  | _, .fail, _ => finitaryValue_none
  | _, .zero, _ => finitaryValue_zero
  | _, .add p q, hpq => finitaryValue_add (Pick.eval_finitary hg p hpq.1) (Pick.eval_finitary hg q hpq.2)
  | _, .scale r p, hp => finitaryValue_scale (r x) (Pick.eval_finitary hg p hp)
  | _, .branch c p q, hpq => by
    obtain ⟨hp, hq⟩ := hpq
    show FinitaryValue ((c x).bind _)
    cases hc : c x with
    | none => exact finitaryValue_none
    | some b =>
      cases b with
      | false => exact Pick.eval_finitary hg q (hq hc)
      | true => exact Pick.eval_finitary hg p (hp hc)
  | _, .bind p k, hpk =>
    finitaryValue_bind (Pick.eval_finitary hg p hpk.1) _ (fun a => Pick.eval_finitary hg (k a) (hpk.2 a))
  | _, .draw t r k, htk => by
    obtain ⟨⟨M, hM⟩, hk⟩ := htk
    show FinitaryValue (bindValue (drawSource t r x) _)
    rw [draw_terms]
    refine finitaryValue_sumNat _ M (fun n hn => ?_) (fun n _ => ?_)
    · show (t n x).bind _ = zeroValue
      rw [hM n hn]; rfl
    · show FinitaryValue ((t n x).bind _)
      cases ht : t n x with
      | none => exact finitaryValue_none
      | some b =>
        cases b with
        | false => exact finitaryValue_zero
        | true => exact finitaryValue_scale (r n x) (Pick.eval_finitary hg (k n) (hk n ht))
  | _, .sum t k, htk => by
    obtain ⟨⟨M, hM⟩, hk⟩ := htk
    show FinitaryValue (sumNatValue _)
    refine finitaryValue_sumNat _ M (fun n hn => ?_) (fun n _ => ?_)
    · show (t n x).bind _ = zeroValue
      rw [hM n hn]; rfl
    · show FinitaryValue ((t n x).bind _)
      cases ht : t n x with
      | none => exact finitaryValue_none
      | some b =>
        cases b with
        | false => exact finitaryValue_zero
        | true => exact Pick.eval_finitary hg (k n) (hk n ht)

/-- A function of functions on the naturals that reads them below the argument
has a solution of its equation, by strong recursion. -/
theorem below_solution {ε : Type} (G : (ℕ → Option ε) → ℕ → Option ε)
    (hG : ∀ n (g g' : ℕ → Option ε), (∀ k, k < n → g k = g' k) → G g n = G g' n) :
    ∃ h : ℕ → Option ε, ∀ n, h n = G h n := by
  let h : ℕ → Option ε := fun n =>
    Nat.strongRecOn' (P := fun _ => Option ε) n (fun n ih => G (fun m => if hm : m < n then ih m hm else none) n)
  refine ⟨h, fun n => ?_⟩
  have e : h n = G (fun m => if hm : m < n then h m else none) n := Nat.strongRecOn'_beta
  rw [e]
  exact hG n _ _ (fun k hk => dif_pos hk)

/-- A recursion whose unfolding is a program that reads it below its argument
has, at every argument, the value of the solution of its equation. -/
theorem fixed_pick (p : Pick β β) (F : (ℕ → Option (D β)) → Option (ℕ → Option (D β)))
    (hF : ∀ g, F g = some (fun x => p.eval g x)) (hB : ∀ x, p.Below x) :
    ∃ H : ℕ → Option (D β), fixedValue (some F) = some H ∧ ∀ x, H x = p.eval H x := by
  have hG : ∀ n (g g' : ℕ → Option (D β)), (∀ k, k < n → g k = g' k) → p.eval g n = p.eval g' n :=
    fun n _ _ h => Pick.eval_below (fun y hy => h y hy) p (hB n)
  obtain ⟨H, hH⟩ := below_solution (fun g x => p.eval g x) hG
  exact ⟨H, fixed_below F (fun g x => p.eval g x) hF hG H hH, hH⟩

/-- Its value is the unfolding of its value. -/
theorem pick_unfold (p : Pick β β) (F : (ℕ → Option (D β)) → Option (ℕ → Option (D β)))
    (hF : ∀ g, F g = some (fun x => p.eval g x)) (hB : ∀ x, p.Below x) :
    fixedValue (some F) = (fixedValue (some F)).bind F := by
  obtain ⟨H, hfix, hH⟩ := fixed_pick p F hF hB
  rw [hfix, Option.some_bind, hF]
  exact congrArg some (funext hH)

/-- Its values test as finitely many weighted points. -/
theorem pick_finitary (p : Pick β β) (hB : ∀ x, p.Below x) (H : ℕ → Option (D β))
    (hH : ∀ x, H x = p.eval H x) : ∀ x, FinitaryValue (H x) := by
  intro x
  induction x using Nat.strong_induction_on with
  | _ x ih => rw [hH x]; exact Pick.eval_finitary (fun y hy => ih y hy) p (hB x)

/-! ## Masses -/

theorem either_add {a a' b b' : Option ℝ} (ha : a = a' ∨ a' = none) (hb : b = b' ∨ b' = none) :
    Value.add a b = Value.add a' b' ∨ Value.add a' b' = none := by
  rcases ha with rfl | ha
  · rcases hb with rfl | hb
    · exact .inl rfl
    · exact .inr (by rw [hb]; exact add_none_right _)
  · exact .inr (by rw [ha]; rfl)

theorem either_mul (r : Option ℝ) {a a' : Option ℝ} (ha : a = a' ∨ a' = none) :
    Value.mul r a = Value.mul r a' ∨ Value.mul r a' = none := by
  rcases ha with rfl | ha
  · exact .inl rfl
  · exact .inr (by rw [ha]; cases r <;> rfl)

/-- Finite sums of terms that agree wherever the second ones are defined agree,
or the second sum is missing. -/
theorem either_finite {ι : Type} (s : Finset ι) (F F' : ι → Option ℝ) (h : ∀ i ∈ s, F i = F' i ∨ F' i = none) :
    Summation.finite s F = Summation.finite s F' ∨ Summation.finite s F' = none := by
  classical
  by_cases hd : ∀ i ∈ s, (F' i).isSome
  · left
    have he : ∀ i ∈ s, F i = F' i := fun i hi => by
      rcases h i hi with e | e
      · exact e
      · have := hd i hi; rw [e] at this; exact absurd this (by simp)
    unfold Summation.finite
    have hd' : ∀ i ∈ s, (F i).isSome := fun i hi => by rw [he i hi]; exact hd i hi
    rw [if_pos hd, if_pos hd', Finset.sum_congr rfl (fun i hi => by rw [he i hi])]
  · right
    unfold Summation.finite
    rw [if_neg hd]

/-- The integral of a test that agrees with another wherever the other is
defined, against a presentation that tests as finitely many weighted points. -/
theorem finitary_either {e : D γ} (he : Finitary e) (f f' : γ → Option ℝ)
    (h : ∀ a, f a = f' a ∨ f' a = none) : integrate e f = integrate e f' ∨ integrate e f' = none := by
  rcases he with ⟨l, hl⟩ | hn
  · rw [hl, hl]; exact listIntegral_either l f f' h
  · exact .inr (hn f')

theorem finitary_const {e : D γ} (he : Finitary e) (c : ℝ) :
    integrate e (fun _ => some c) = Value.mul (some c) (integrate e (fun _ => some 1)) := by
  rcases he with ⟨l, hl⟩ | hn
  · rw [hl, hl]; exact listIntegral_const l c
  · rw [hn, hn]; rfl

/-- The mass of a composition, as its source integrates the masses of its kernel. -/
theorem mass_bindValue (d : Option (D γ)) (K : γ → Option (D δ)) :
    massValue (bindValue d (some K)) = d.bind (fun e => integrate e (fun a => massValue (K a))) := by
  cases d with
  | none => rfl
  | some e => exact integrate_bind e K (fun _ => some 1)

/-- A presentation that integrates a missing test to a missing value: it has a
point. -/
def Pointed (e : D γ) : Prop := integrate e (fun _ => none) = none

theorem sections_pointed (c : β) (m : ℕ → Option ℝ) (y : ℕ) :
    ∀ e, sections c m y = some e → Pointed e := fun e h => by
  unfold sections at h
  cases hm : m y with
  | none => rw [hm] at h; exact Option.noConfusion h
  | some r =>
    rw [hm] at h
    cases h
    rfl

theorem sections_finitary (c : β) (m : ℕ → Option ℝ) (y : ℕ) : FinitaryValue (sections c m y) := fun e he => by
  unfold sections at he
  cases hm : m y with
  | none => rw [hm] at he; exact Option.noConfusion he
  | some r => rw [hm] at he; cases he; exact finitary_scale r (finitary_dirac c)

theorem finitaryValue_const {d : Option (D γ)} (hd : FinitaryValue d) (c : ℝ) :
    d.bind (fun e => integrate e (fun _ => some c)) = Value.mul (some c) (massValue d) := by
  cases d with
  | none => rfl
  | some e => exact finitary_const (hd e rfl) c

/-- The compositions of a program read the recursion through masses: their
sources read no calls, or have a point at the point masses at one value with
any masses, and their kernels have one mass at all points there. -/
def Pick.Uniform (c : β) : {γ : Type} → Pick β γ → Prop
  | _, .dirac _ => True
  | _, .call _ => True
  | _, .fail => True
  | _, .zero => True
  | _, .add p q => p.Uniform c ∧ q.Uniform c
  | _, .scale _ p => p.Uniform c
  | _, .branch _ p q => p.Uniform c ∧ q.Uniform c
  | _, .bind p k => p.Uniform c ∧ (∀ a, (k a).Uniform c) ∧
      ((∀ g g' x, p.eval g x = p.eval g' x) ∨
        ((∀ m x e, p.eval (sections c m) x = some e → Pointed e) ∧
          ∀ m x a b, massValue ((k a).eval (sections c m) x) = massValue ((k b).eval (sections c m) x)))
  | _, .draw _ _ k => ∀ i, (k i).Uniform c
  | _, .sum _ k => ∀ i, (k i).Uniform c

/-- A call has a point at the point masses at one value. -/
theorem Pick.call_pointed (c : β) (arg : ℕ → Option ℕ) :
    ∀ m x e, (Pick.call arg).eval (sections c m) x = some e → Pointed e := fun m x e h => by
  change (arg x).bind (sections c m) = some e at h
  cases ha : arg x with
  | none => rw [ha] at h; exact Option.noConfusion h
  | some y => rw [ha] at h; exact sections_pointed c m y e h

/-- The mass of a program at a recursion whose values below the argument test
as finitely many weighted points is its mass at the point masses at one value
with the masses of the recursion, where that is defined. -/
theorem Pick.mass_either (c : β) {g : ℕ → Option (D β)} {x : ℕ} (hg : ∀ y, y < x → FinitaryValue (g y)) :
    ∀ {γ : Type} (p : Pick β γ), p.Below x → p.Uniform c →
      massValue (p.eval g x) = massValue (p.eval (sections c (fun y => massValue (g y))) x) ∨
        massValue (p.eval (sections c (fun y => massValue (g y))) x) = none
  | _, .dirac _, _, _ => .inl rfl
  | _, .call a, _, _ => by
    left
    show massValue ((a x).bind g) = massValue ((a x).bind (sections c (fun y => massValue (g y))))
    cases a x with
    | none => rfl
    | some y => exact (sections_mass c (fun y => massValue (g y)) y).symm
  | _, .fail, _, _ => .inl rfl
  | _, .zero, _, _ => .inl rfl
  | _, .add p q, hb, hu => by
    show massValue (addValue _ _) = massValue (addValue _ _) ∨ massValue (addValue _ _) = none
    rw [mass_addValue, mass_addValue]
    exact either_add (Pick.mass_either c hg p hb.1 hu.1) (Pick.mass_either c hg q hb.2 hu.2)
  | _, .scale r p, hb, hu => by
    show massValue (scaleValue _ _) = massValue (scaleValue _ _) ∨ massValue (scaleValue _ _) = none
    rw [mass_scaleValue, mass_scaleValue]
    exact either_mul (r x) (Pick.mass_either c hg p hb hu)
  | _, .branch b p q, hb, hu => by
    obtain ⟨hp, hq⟩ := hb
    show massValue ((b x).bind _) = massValue ((b x).bind _) ∨ massValue ((b x).bind _) = none
    cases ht : b x with
    | none => exact .inl rfl
    | some t =>
      cases t with
      | false => exact Pick.mass_either c hg q (hq ht) hu.2
      | true => exact Pick.mass_either c hg p (hp ht) hu.1
  | _, .bind (γ := σ) p k, hb, hu => by
    obtain ⟨hpb, hkb⟩ := hb
    obtain ⟨hpu, hku, hsrc⟩ := hu
    have hK : ∀ a, massValue ((k a).eval g x) = massValue ((k a).eval (sections c (fun y => massValue (g y))) x) ∨
        massValue ((k a).eval (sections c (fun y => massValue (g y))) x) = none :=
      fun a => Pick.mass_either c hg (k a) (hkb a) (hku a)
    show massValue (bindValue _ _) = massValue (bindValue _ _) ∨ massValue (bindValue _ _) = none
    rw [mass_bindValue, mass_bindValue]
    have hfin : FinitaryValue (p.eval g x) := Pick.eval_finitary hg p hpb
    rcases hsrc with hfix | ⟨hpt, hconst⟩
    · rw [← hfix g (sections c (fun y => massValue (g y))) x]
      cases hd : p.eval g x with
      | none => exact .inl rfl
      | some e => exact finitary_either (hfin e hd) _ _ hK
    · -- A source that reads calls: the kernels have one mass at all points.
      have hfin' := Pick.eval_finitary (fun y _ => sections_finitary c (fun y => massValue (g y)) y) p hpb
      have hpm := Pick.mass_either c hg p hpb hpu
      rcases isEmpty_or_nonempty σ with hγ | hne
      · -- No points: the kernels are not read, and the integrals are masses.
        have hone : ∀ (F : σ → Option ℝ), F = fun _ => some 1 := fun F => funext fun a => (hγ.false a).elim
        rw [hone (fun a => massValue ((k a).eval g x)), hone (fun a => massValue ((k a).eval _ x))]
        exact hpm
      · -- One mass C of the kernels at all points.
        obtain ⟨a₀⟩ := hne
        have hC : ∀ a, massValue ((k a).eval (sections c (fun y => massValue (g y))) x) =
            massValue ((k a₀).eval (sections c (fun y => massValue (g y))) x) :=
          fun a => hconst (fun y => massValue (g y)) x a a₀
        cases hc : massValue ((k a₀).eval (sections c (fun y => massValue (g y))) x) with
        | none =>
          right
          cases hd' : p.eval (sections c (fun y => massValue (g y))) x with
          | none => rfl
          | some e' =>
            show integrate e' _ = none
            have : (fun a => massValue ((k a).eval (sections c (fun y => massValue (g y))) x)) = fun _ => none :=
              funext fun a => (hC a).trans hc
            rw [this]
            exact hpt _ x e' hd'
        | some c' =>
          have h1 : (fun a => massValue ((k a).eval (sections c (fun y => massValue (g y))) x)) = fun _ => some c' :=
            funext fun a => (hC a).trans hc
          have h2 : (fun a => massValue ((k a).eval g x)) = fun _ => some c' := funext fun a => by
            rcases hK a with e | e
            · rw [e, hC a, hc]
            · rw [hC a, hc] at e; exact Option.noConfusion e
          rw [h1, h2, finitaryValue_const hfin c', finitaryValue_const hfin' c']
          exact either_mul (some c') hpm
  | τ, .draw t r k, hb, hu => by
    obtain ⟨⟨M, hM⟩, hkb⟩ := hb
    show massValue (bindValue (drawSource t r x) _) = massValue (bindValue (drawSource t r x) _) ∨
      massValue (bindValue (drawSource t r x) _) = none
    rw [draw_terms, draw_terms, mass_sumNatValue, mass_sumNatValue]
    have hz : ∀ (K : ℕ → Option (D τ)), Summation.value norm (some fun n => massValue ((t n x).bind
        (fun b => if b then scaleValue (r n x) (K n) else zeroValue))) =
        Summation.finite (Finset.range M) (fun n => massValue ((t n x).bind
          (fun b => if b then scaleValue (r n x) (K n) else zeroValue))) := fun K =>
      Summation.finite_support (norm : ℝ → ℝ) norm_zero (Finset.range M) _ (fun n hn => by
        rw [hM n (by simpa using hn)]; rfl)
    rw [hz, hz]
    refine either_finite _ _ _ (fun n _ => ?_)
    cases ht : t n x with
    | none => exact .inl rfl
    | some b =>
      cases b with
      | false => exact .inl rfl
      | true =>
        show massValue (scaleValue _ _) = massValue (scaleValue _ _) ∨ massValue (scaleValue _ _) = none
        rw [mass_scaleValue, mass_scaleValue]
        exact either_mul (r n x) (Pick.mass_either c hg (k n) (hkb n ht) (hu n))
  | τ, .sum t k, hb, hu => by
    obtain ⟨⟨M, hM⟩, hkb⟩ := hb
    show massValue (sumNatValue _) = massValue (sumNatValue _) ∨ massValue (sumNatValue _) = none
    rw [mass_sumNatValue, mass_sumNatValue]
    have hz : ∀ (K : ℕ → Option (D τ)), Summation.value norm (some fun n => massValue ((t n x).bind
        (fun b => if b then K n else zeroValue))) =
        Summation.finite (Finset.range M) (fun n => massValue ((t n x).bind
          (fun b => if b then K n else zeroValue))) := fun K =>
      Summation.finite_support (norm : ℝ → ℝ) norm_zero (Finset.range M) _ (fun n hn => by
        rw [hM n (by simpa using hn)]; rfl)
    rw [hz, hz]
    refine either_finite _ _ _ (fun n _ => ?_)
    cases ht : t n x with
    | none => exact .inl rfl
    | some b =>
      cases b with
      | false => exact .inl rfl
      | true => exact Pick.mass_either c hg (k n) (hkb n ht) (hu n)

/-- The masses of a recursion whose unfolding is a program that reads it below
its argument, and through masses, are the recursion on masses that the
unfolding at the point masses at one value with given masses is, where the
solution of that recursion is defined everywhere. -/
theorem fixed_pick_mass (p : Pick β β) (F : (ℕ → Option (D β)) → Option (ℕ → Option (D β)))
    (hF : ∀ g, F g = some (fun x => p.eval g x)) (hB : ∀ x, p.Below x) (c : β) (hp : p.Uniform c)
    (E : (ℕ → Option ℝ) → ℕ → Option ℝ)
    (hE : (some fun m => some fun x => massValue ((F (sections c m)).bind (fun k => k x)) :
        Option ((ℕ → Option ℝ) → Option (ℕ → Option ℝ))) = some fun m => some fun x => E m x)
    (htot' : ∀ n, ((fixedValue (some fun m => some (E m))).bind (fun M => (some n).bind M)).isSome) (a : Option ℕ) :
    massValue ((fixedValue (some F)).bind (fun H => a.bind H)) =
      (fixedValue (some fun m => some (E m))).bind (fun H => a.bind H) := by
  obtain ⟨M, hM⟩ : ∃ M, fixedValue (some fun m => some (E m)) = some M := ⟨_, rfl⟩
  have htot : ∀ n, (M n).isSome := fun n => by have h := htot' n; rw [hM] at h; exact h
  obtain ⟨H, hfix, hH⟩ := fixed_pick p F hF hB
  have hrow : ∀ m x, E m x = massValue (p.eval (sections c m) x) := by
    intro m x
    have h := congrFun (Option.some.inj (congrFun (Option.some.inj hE) m)) x
    rw [← h, hF]; rfl
  have hEb : ∀ n (m m' : ℕ → Option ℝ), (∀ k, k < n → m k = m' k) → E m n = E m' n := by
    intro n m m' h
    rw [hrow, hrow]
    exact congrArg massValue (Pick.eval_below (fun y hy => by unfold sections; rw [h y hy]) p (hB n))
  obtain ⟨h, hh⟩ := below_solution (fun m x => E m x) hEb
  have hMh : fixedValue (some fun m => some (E m)) = some h :=
    fixed_below _ (fun m x => E m x) (fun _ => rfl) hEb h hh
  rw [hM] at hMh
  obtain rfl : M = h := Option.some.inj hMh
  have hfinH := pick_finitary p hB H hH
  have hmass : ∀ x, massValue (H x) = M x := by
    intro x
    induction x using Nat.strong_induction_on with
    | _ x ih =>
      have hrw : massValue (p.eval (sections c (fun y => massValue (H y))) x) = M x := by
        rw [← hrow, hEb x _ M (fun k hk => ih k hk)]
        exact (hh x).symm
      rcases Pick.mass_either c (fun y _ => hfinH y) p (hB x) hp with e | e
      · rw [hH x, e, hrw]
      · rw [hrw] at e
        have := htot x
        rw [e] at this
        exact absurd this (by simp)
  rw [hfix, hM]
  cases a with
  | none => rfl
  | some n => exact hmass n

/-- A function that is defined everywhere has values everywhere. -/
theorem total_of_defined {C : ℕ → Option ℝ}
    (h : (some fun n => Binding.definedValue (C n) : Option (ℕ → Option Bool)) = some fun _ => some true) :
    ∀ n, (C n).isSome := fun n => by
  have h' := congrFun (Option.some.inj h) n
  simpa [Binding.definedValue] using h'

/-- The masses of a recursion that draws below its argument are any total
solution of its recursion on masses, as that recursion reads below the
argument: one at which the rows of the masses give the solution back. -/
theorem fixed_pick_mass_solution (p : Pick β β) (F : (ℕ → Option (D β)) → Option (ℕ → Option (D β)))
    (hF : ∀ g, F g = some (fun x => p.eval g x)) (hB : ∀ x, p.Below x) (c : β) (hp : p.Uniform c)
    (E : (ℕ → Option ℝ) → ℕ → Option ℝ)
    (hE : (some fun m => some fun x => massValue ((F (sections c m)).bind (fun k => k x)) :
        Option ((ℕ → Option ℝ) → Option (ℕ → Option ℝ))) = some fun m => some fun x => E m x)
    (C : ℕ → Option ℝ) (hc : (some fun x => E C x : Option (ℕ → Option ℝ)) = some C)
    (hC : ∀ n, (C n).isSome) (a : Option ℕ) :
    massValue ((fixedValue (some F)).bind (fun H => a.bind H)) = (some C).bind (fun H => a.bind H) := by
  have hrow : ∀ m x, E m x = massValue (p.eval (sections c m) x) := by
    intro m x
    have h := congrFun (Option.some.inj (congrFun (Option.some.inj hE) m)) x
    rw [← h, hF]; rfl
  have hEb : ∀ n (m m' : ℕ → Option ℝ), (∀ k, k < n → m k = m' k) → E m n = E m' n := by
    intro n m m' h
    rw [hrow, hrow]
    exact congrArg massValue (Pick.eval_below (fun y hy => by unfold sections; rw [h y hy]) p (hB n))
  have hfixC : fixedValue (some fun m => some (E m)) = some C :=
    fixed_below _ (fun m x => E m x) (fun _ => rfl) hEb C (fun x => (congrFun (Option.some.inj hc) x).symm)
  have h := fixed_pick_mass p F hF hB c hp E hE (fun n => by rw [hfixC]; exact hC n) a
  rw [h, hfixC]

/-! ## Moments -/

theorem listIntegral_total (l : List (γ × ℝ)) (f : γ → Option ℝ) (hf : ∀ x, ∃ r, f x = some r) :
    ∃ r, listIntegral l f = some r := by
  induction l with
  | nil => exact ⟨0, rfl⟩
  | cons p l ih =>
    obtain ⟨r, hr⟩ := ih
    obtain ⟨q, hq⟩ := hf p.1
    exact ⟨p.2 * q + r, by rw [listIntegral_cons, hr, hq]; rfl⟩

theorem moment_eq (u : γ → Option ℝ) (d : Option (D γ)) : momentValue u d = d.bind (fun e => integrate e u) :=
  mass_weight_test u d

theorem moment_bindValue (u : δ → Option ℝ) (d : Option (D γ)) (K : γ → Option (D δ)) :
    momentValue u (bindValue d (some K)) = d.bind (fun e => integrate e (fun a => momentValue u (K a))) := by
  rw [moment_eq]
  cases d with
  | none => rfl
  | some e =>
    show (Distribution.bind e K).bind (fun b => integrate b u) = integrate e (fun a => momentValue u (K a))
    rw [integrate_bind]
    congr 1
    funext a
    exact (moment_eq u (K a)).symm

theorem moment_sumNatValue (u : γ → Option ℝ) (d : ℕ → Option (D γ)) :
    momentValue u (sumNatValue (some d)) = Summation.value norm (some fun n => momentValue u (d n)) := by
  rw [moment_eq, integrate_sumNat]
  congr 2
  funext n
  exact (moment_eq u (d n)).symm

/-- The mass and the moment of a presentation that tests as finitely many
weighted points are its observations. -/
theorem finitary_observe (w : β → Option ℝ) (hw : ∀ x, ∃ r, w x = some r) {d : Option (D β)}
    (hd : FinitaryValue d) :
    Tensor.getValue (observe w d) (some 0) = massValue d ∧ Tensor.getValue (observe w d) (some 1) = momentValue w d := by
  cases d with
  | none => exact ⟨rfl, rfl⟩
  | some e =>
    rcases hd e rfl with ⟨l, hl⟩ | hn
    · obtain ⟨m, hm⟩ := listIntegral_total l (fun _ => some 1) (fun _ => ⟨1, rfl⟩)
      obtain ⟨r, hr⟩ := listIntegral_total l w hw
      have hm' : massValue (some e) = some m := by show integrate e _ = _; rw [hl, hm]
      have hr' : momentValue w (some e) = some r := by rw [moment_eq]; show integrate e w = _; rw [hl, hr]
      simp [observe, hm', hr', Tensor.consValue, Tensor.nilValue, Tensor.getValue]
      rfl
    · have hm' : massValue (some e) = none := hn _
      have hr' : momentValue w (some e) = none := by rw [moment_eq]; exact hn w
      simp [observe, hm', hr', Tensor.consValue, Tensor.getValue]

theorem pairs_finitary (p0 p1 : β) (P : ℕ → Option (Fin 2 → ℝ)) (y : ℕ) : FinitaryValue (pairs p0 p1 P y) := by
  unfold pairs
  exact finitaryValue_add (finitaryValue_scale _ (finitaryValue_dirac _)) (finitaryValue_scale _ (finitaryValue_dirac _))

theorem pairs_pointed (p0 p1 : β) (P : ℕ → Option (Fin 2 → ℝ)) (y : ℕ) :
    ∀ e, pairs p0 p1 P y = some e → Pointed e := fun e h => by
  unfold pairs at h
  cases h1 : Value.add (Tensor.getValue (P y) (some 0)) (Value.mul (some ((-1 : ℤ) : ℝ)) (Tensor.getValue (P y) (some 1))) with
  | none => rw [h1] at h; exact Option.noConfusion h
  | some a =>
    cases h2 : Tensor.getValue (P y) (some 1) with
    | none => rw [h1, h2] at h; exact Option.noConfusion h
    | some b =>
      rw [h1, h2] at h
      cases h
      rfl

/-- An affine test against a presentation that tests as finitely many weighted
points: the same combination of the moment and the mass. -/
theorem finitaryValue_affine {d : Option (D γ)} (hd : FinitaryValue d) (v : γ → Option ℝ)
    (hv : ∀ a, ∃ r, v a = some r) (s o : ℝ) :
    d.bind (fun e => integrate e (fun a => Value.add (Value.mul (some s) (v a)) (some o))) =
      Value.add (Value.mul (some s) (momentValue v d)) (Value.mul (some o) (massValue d)) := by
  rw [moment_eq]
  cases d with
  | none => rfl
  | some e =>
    show integrate e _ = Value.add (Value.mul (some s) (integrate e v)) (Value.mul (some o) (integrate e (fun _ => some 1)))
    rcases hd e rfl with ⟨l, hl⟩ | hn
    · rw [hl, hl, hl]; exact listIntegral_affine l v hv s o
    · rw [hn, hn, hn]; rfl

/-- The compositions of a program read the recursion through masses and
moments for the weight `u` of its results: their sources read no calls, or
read the recursion so themselves for a defined weight `v` of their points and
have a point at two point masses with any masses and moments, and their
kernels have one mass at all points there and moments affine in the weight of
the point. Its calls are read with the weight `w` of the recursion. -/
def Pick.Affine (w : β → Option ℝ) (p0 p1 : β) : {γ : Type} → (γ → Option ℝ) → Pick β γ → Prop
  | _, _, .dirac _ => True
  | _, u, .call _ => u = w
  | _, _, .fail => True
  | _, _, .zero => True
  | _, u, .add p q => p.Affine w p0 p1 u ∧ q.Affine w p0 p1 u
  | _, u, .scale _ p => p.Affine w p0 p1 u
  | _, u, .branch _ p q => p.Affine w p0 p1 u ∧ q.Affine w p0 p1 u
  | _, u, .bind (γ := σ) p k => (∀ a, (k a).Affine w p0 p1 u) ∧
      ((∀ g g' x, p.eval g x = p.eval g' x) ∨
        ∃ v : σ → Option ℝ, (∀ a, ∃ r, v a = some r) ∧ p.Affine w p0 p1 v ∧
          (∀ P x e, p.eval (pairs p0 p1 P) x = some e → Pointed e) ∧
          (∀ P x a b, massValue ((k a).eval (pairs p0 p1 P) x) = massValue ((k b).eval (pairs p0 p1 P) x)) ∧
          (∀ P x, ∃ s o, ∀ a, momentValue u ((k a).eval (pairs p0 p1 P) x) = Value.add (Value.mul s (v a)) o))
  | _, u, .draw _ _ k => ∀ i, (k i).Affine w p0 p1 u
  | _, u, .sum _ k => ∀ i, (k i).Affine w p0 p1 u

/-- The mass and the moment of a program at a recursion whose values below the
argument test as finitely many weighted points are those at two point masses
with the masses and moments of the recursion, where those are defined. -/
theorem Pick.observe_either (w : β → Option ℝ) (hw : ∀ x, ∃ r, w x = some r) (p0 p1 : β)
    (hp0 : w p0 = some 0) (hp1 : w p1 = some 1)
    {g : ℕ → Option (D β)} {x : ℕ} (hg : ∀ y, y < x → FinitaryValue (g y)) :
    ∀ {γ : Type} (u : γ → Option ℝ) (p : Pick β γ), p.Below x → p.Affine w p0 p1 u →
      (massValue (p.eval g x) = massValue (p.eval (pairs p0 p1 (fun y => observe w (g y))) x) ∨
        massValue (p.eval (pairs p0 p1 (fun y => observe w (g y))) x) = none) ∧
      (momentValue u (p.eval g x) = momentValue u (p.eval (pairs p0 p1 (fun y => observe w (g y))) x) ∨
        momentValue u (p.eval (pairs p0 p1 (fun y => observe w (g y))) x) = none)
  | _, _, .dirac _, _, _ => ⟨.inl rfl, .inl rfl⟩
  | _, u, .call a, hb, hu => by
    have hu : u = w := hu
    subst hu
    show (massValue ((a x).bind g) = massValue ((a x).bind _) ∨ _) ∧ (momentValue u ((a x).bind g) = momentValue u ((a x).bind _) ∨ _)
    cases ha : a x with
    | none => exact ⟨.inl rfl, .inl rfl⟩
    | some y =>
      have ho := finitary_observe u hw (hg y (hb y ha))
      refine ⟨.inl ?_, .inl ?_⟩
      · show massValue (g y) = massValue (pairs p0 p1 (fun y => observe u (g y)) y)
        rw [pairs_mass, ho.1]
      · show momentValue u (g y) = momentValue u (pairs p0 p1 (fun y => observe u (g y)) y)
        rw [pairs_moment u p0 p1 hp0 hp1, ho.2]
  | _, _, .fail, _, _ => ⟨.inl rfl, .inl rfl⟩
  | _, _, .zero, _, _ => ⟨.inl rfl, .inl rfl⟩
  | _, u, .add p q, hb, hu => by
    obtain ⟨hpm, hpe⟩ := Pick.observe_either w hw p0 p1 hp0 hp1 hg u p hb.1 hu.1
    obtain ⟨hqm, hqe⟩ := Pick.observe_either w hw p0 p1 hp0 hp1 hg u q hb.2 hu.2
    show (massValue (addValue _ _) = massValue (addValue _ _) ∨ massValue (addValue _ _) = none) ∧
      (momentValue u (addValue _ _) = momentValue u (addValue _ _) ∨ momentValue u (addValue _ _) = none)
    rw [mass_addValue, mass_addValue, moment_add, moment_add]
    exact ⟨either_add hpm hqm, either_add hpe hqe⟩
  | _, u, .scale r p, hb, hu => by
    obtain ⟨hpm, hpe⟩ := Pick.observe_either w hw p0 p1 hp0 hp1 hg u p hb hu
    show (massValue (scaleValue _ _) = massValue (scaleValue _ _) ∨ massValue (scaleValue _ _) = none) ∧
      (momentValue u (scaleValue _ _) = momentValue u (scaleValue _ _) ∨ momentValue u (scaleValue _ _) = none)
    rw [mass_scaleValue, mass_scaleValue, moment_scale, moment_scale]
    exact ⟨either_mul (r x) hpm, either_mul (r x) hpe⟩
  | _, u, .branch b p q, hb, hu => by
    obtain ⟨hp, hq⟩ := hb
    have e : ∀ (h : ℕ → Option (D β)), (Pick.branch b p q).eval h x =
        (b x).bind (fun t => if t then p.eval h x else q.eval h x) := fun _ => rfl
    rw [e, e]
    cases ht : b x with
    | none => exact ⟨.inl rfl, .inl rfl⟩
    | some t =>
      cases t with
      | false => exact Pick.observe_either w hw p0 p1 hp0 hp1 hg u q (hq ht) hu.2
      | true => exact Pick.observe_either w hw p0 p1 hp0 hp1 hg u p (hp ht) hu.1
  | _, u, .bind (γ := σ) p k, hb, hu => by
    obtain ⟨hpb, hkb⟩ := hb
    obtain ⟨hku, hsrc⟩ := hu
    have hK := fun a => Pick.observe_either w hw p0 p1 hp0 hp1 hg u (k a) (hkb a) (hku a)
    have hfin : FinitaryValue (p.eval g x) := Pick.eval_finitary hg p hpb
    have hfin' := Pick.eval_finitary (fun y _ => pairs_finitary p0 p1 (fun y => observe w (g y)) y) p hpb
    show (massValue (bindValue _ _) = massValue (bindValue _ _) ∨ massValue (bindValue _ _) = none) ∧
      (momentValue u (bindValue _ _) = momentValue u (bindValue _ _) ∨ momentValue u (bindValue _ _) = none)
    rw [mass_bindValue, mass_bindValue, moment_bindValue, moment_bindValue]
    rcases hsrc with hfix | ⟨v, hv, hpA, hpt, hconst, haff⟩
    · rw [← hfix g (pairs p0 p1 (fun y => observe w (g y))) x]
      cases hd : p.eval g x with
      | none => exact ⟨.inl rfl, .inl rfl⟩
      | some e =>
        exact ⟨finitary_either (hfin e hd) _ _ (fun a => (hK a).1), finitary_either (hfin e hd) _ _ (fun a => (hK a).2)⟩
    · obtain ⟨hpm, hpe⟩ := Pick.observe_either w hw p0 p1 hp0 hp1 hg v p hpb hpA
      constructor
      · -- The masses, as for the masses alone.
        rcases isEmpty_or_nonempty σ with hγ | hne
        · have hone : ∀ (F : σ → Option ℝ), F = fun _ => some 1 := fun F => funext fun a => (hγ.false a).elim
          rw [hone (fun a => massValue ((k a).eval g x)), hone (fun a => massValue ((k a).eval _ x))]
          exact hpm
        · obtain ⟨a₀⟩ := hne
          have hC : ∀ a, massValue ((k a).eval (pairs p0 p1 (fun y => observe w (g y))) x) =
              massValue ((k a₀).eval (pairs p0 p1 (fun y => observe w (g y))) x) :=
            fun a => hconst (fun y => observe w (g y)) x a a₀
          cases hc : massValue ((k a₀).eval (pairs p0 p1 (fun y => observe w (g y))) x) with
          | none =>
            right
            cases hd' : p.eval (pairs p0 p1 (fun y => observe w (g y))) x with
            | none => rfl
            | some e' =>
              show integrate e' _ = none
              have : (fun a => massValue ((k a).eval (pairs p0 p1 (fun y => observe w (g y))) x)) = fun _ => none :=
                funext fun a => (hC a).trans hc
              rw [this]
              exact hpt _ x e' hd'
          | some c' =>
            have h1 : (fun a => massValue ((k a).eval (pairs p0 p1 (fun y => observe w (g y))) x)) = fun _ => some c' :=
              funext fun a => (hC a).trans hc
            have h2 : (fun a => massValue ((k a).eval g x)) = fun _ => some c' := funext fun a => by
              rcases (hK a).1 with e | e
              · rw [e, hC a, hc]
              · rw [hC a, hc] at e; exact Option.noConfusion e
            rw [h1, h2, finitaryValue_const hfin c', finitaryValue_const hfin' c']
            exact either_mul (some c') hpm
      · -- The moments: the kernels have moments affine in the weight of the point.
        obtain ⟨s, o, hso⟩ := haff (fun y => observe w (g y)) x
        cases s with
        | none =>
          right
          cases hd' : p.eval (pairs p0 p1 (fun y => observe w (g y))) x with
          | none => rfl
          | some e' =>
            show integrate e' _ = none
            have : (fun a => momentValue u ((k a).eval (pairs p0 p1 (fun y => observe w (g y))) x)) = fun _ => none :=
              funext fun a => by rw [hso a]; rfl
            rw [this]
            exact hpt _ x e' hd'
        | some s =>
          cases o with
          | none =>
            right
            cases hd' : p.eval (pairs p0 p1 (fun y => observe w (g y))) x with
            | none => rfl
            | some e' =>
              show integrate e' _ = none
              have : (fun a => momentValue u ((k a).eval (pairs p0 p1 (fun y => observe w (g y))) x)) = fun _ => none :=
                funext fun a => by rw [hso a]; exact add_none_right _
              rw [this]
              exact hpt _ x e' hd'
          | some o =>
            have h1 : (fun a => momentValue u ((k a).eval (pairs p0 p1 (fun y => observe w (g y))) x)) =
                fun a => Value.add (Value.mul (some s) (v a)) (some o) := funext hso
            have h2 : (fun a => momentValue u ((k a).eval g x)) = fun a => Value.add (Value.mul (some s) (v a)) (some o) :=
              funext fun a => by
                rcases (hK a).2 with e | e
                · rw [e, hso a]
                · rw [hso a] at e
                  obtain ⟨r, hr⟩ := hv a
                  rw [hr] at e
                  exact Option.noConfusion e
            rw [h1, h2, finitaryValue_affine hfin v hv s o, finitaryValue_affine hfin' v hv s o]
            exact either_add (either_mul (some s) hpe) (either_mul (some o) hpm)
  | τ, u, .draw t r k, hb, hu => by
    obtain ⟨⟨M, hM⟩, hkb⟩ := hb
    have e : ∀ (h : ℕ → Option (D β)), (Pick.draw t r k).eval h x =
        bindValue (drawSource t r x) (some fun a => (k a).eval h x) := fun _ => rfl
    rw [e, e, draw_terms, draw_terms, mass_sumNatValue, mass_sumNatValue, moment_sumNatValue, moment_sumNatValue]
    have hz : ∀ (K : ℕ → Option (D τ)) (obs : Option (D τ) → Option ℝ), obs zeroValue = some 0 →
        Summation.value norm (some fun n => obs ((t n x).bind
          (fun b => if b then scaleValue (r n x) (K n) else zeroValue))) =
        Summation.finite (Finset.range M) (fun n => obs ((t n x).bind
          (fun b => if b then scaleValue (r n x) (K n) else zeroValue))) := fun K obs h0 =>
      Summation.finite_support (norm : ℝ → ℝ) norm_zero (Finset.range M) _ (fun n hn => by
        rw [hM n (by simpa using hn)]; exact h0)
    rw [hz _ massValue rfl, hz _ massValue rfl, hz _ (momentValue u) rfl, hz _ (momentValue u) rfl]
    refine ⟨either_finite _ _ _ (fun n _ => ?_), either_finite _ _ _ (fun n _ => ?_)⟩
    · cases ht : t n x with
      | none => exact .inl rfl
      | some b =>
        cases b with
        | false => exact .inl rfl
        | true =>
          show massValue (scaleValue _ _) = massValue (scaleValue _ _) ∨ massValue (scaleValue _ _) = none
          rw [mass_scaleValue, mass_scaleValue]
          exact either_mul (r n x) (Pick.observe_either w hw p0 p1 hp0 hp1 hg u (k n) (hkb n ht) (hu n)).1
    · cases ht : t n x with
      | none => exact .inl rfl
      | some b =>
        cases b with
        | false => exact .inl rfl
        | true =>
          show momentValue u (scaleValue _ _) = momentValue u (scaleValue _ _) ∨ momentValue u (scaleValue _ _) = none
          rw [moment_scale, moment_scale]
          exact either_mul (r n x) (Pick.observe_either w hw p0 p1 hp0 hp1 hg u (k n) (hkb n ht) (hu n)).2
  | τ, u, .sum t k, hb, hu => by
    obtain ⟨⟨M, hM⟩, hkb⟩ := hb
    have e : ∀ (h : ℕ → Option (D β)), (Pick.sum t k).eval h x =
        sumNatValue (some fun i => (t i x).bind (fun b => if b then (k i).eval h x else zeroValue)) := fun _ => rfl
    rw [e, e, mass_sumNatValue, mass_sumNatValue, moment_sumNatValue, moment_sumNatValue]
    have hz : ∀ (K : ℕ → Option (D τ)) (obs : Option (D τ) → Option ℝ), obs zeroValue = some 0 →
        Summation.value norm (some fun n => obs ((t n x).bind
          (fun b => if b then K n else zeroValue))) =
        Summation.finite (Finset.range M) (fun n => obs ((t n x).bind
          (fun b => if b then K n else zeroValue))) := fun K obs h0 =>
      Summation.finite_support (norm : ℝ → ℝ) norm_zero (Finset.range M) _ (fun n hn => by
        rw [hM n (by simpa using hn)]; exact h0)
    rw [hz _ massValue rfl, hz _ massValue rfl, hz _ (momentValue u) rfl, hz _ (momentValue u) rfl]
    refine ⟨either_finite _ _ _ (fun n _ => ?_), either_finite _ _ _ (fun n _ => ?_)⟩
    · cases ht : t n x with
      | none => exact .inl rfl
      | some b =>
        cases b with
        | false => exact .inl rfl
        | true => exact (Pick.observe_either w hw p0 p1 hp0 hp1 hg u (k n) (hkb n ht) (hu n)).1
    · cases ht : t n x with
      | none => exact .inl rfl
      | some b =>
        cases b with
        | false => exact .inl rfl
        | true => exact (Pick.observe_either w hw p0 p1 hp0 hp1 hg u (k n) (hkb n ht) (hu n)).2

theorem pairs_congr (p0 p1 : β) (P P' : ℕ → Option (Fin 2 → ℝ)) (y : ℕ) (h : P y = P' y) :
    pairs p0 p1 P y = pairs p0 p1 P' y := by
  unfold pairs; rw [h]

/-- The moments of a recursion whose unfolding is a program that reads it below
its argument, and through masses and moments, are the recursion on moments
whose rows are the moments of its unfolding at two point masses with the
masses of the recursion and given moments, where the solution of that
recursion is defined everywhere. -/
theorem fixed_pick_moment (p : Pick β β) (F : (ℕ → Option (D β)) → Option (ℕ → Option (D β)))
    (hF : ∀ g, F g = some (fun x => p.eval g x)) (hB : ∀ x, p.Below x)
    (w : β → Option ℝ) (hw : ∀ x, ∃ r, w x = some r)
    (p0 p1 : β) (hp0 : w p0 = some 0) (hp1 : w p1 = some 1) (hA : p.Affine w p0 p1 w)
    (R : (ℕ → Option ℝ) → ℕ → Option ℝ)
    (hR : (some fun E => some fun x => momentValue w ((F (pairs p0 p1 (fun y =>
        Tensor.consValue (massValue ((fixedValue (some F)).bind (fun H => (some y).bind H)))
          (Tensor.consValue (E y) Tensor.nilValue)))).bind (fun k => k x)) :
        Option ((ℕ → Option ℝ) → Option (ℕ → Option ℝ))) = some fun E => some fun x => R E x)
    (htot' : ∀ n, ((fixedValue (some fun E => some (R E))).bind (fun M => (some n).bind M)).isSome) (a : Option ℕ) :
    momentValue w ((fixedValue (some F)).bind (fun H => a.bind H)) =
      (fixedValue (some fun E => some (R E))).bind (fun H => a.bind H) := by
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ, fixedValue (some fun E => some (R E)) = some Ψ := ⟨_, rfl⟩
  have htot : ∀ n, (Ψ n).isSome := fun n => by have h := htot' n; rw [hΨ] at h; exact h
  obtain ⟨H, hfix, hH⟩ := fixed_pick p F hF hB
  -- The masses of the recursion with given moments.
  let Q : (ℕ → Option ℝ) → ℕ → Option (Fin 2 → ℝ) := fun E y =>
    Tensor.consValue (massValue (H y)) (Tensor.consValue (E y) Tensor.nilValue)
  have hrow : ∀ E x, R E x = momentValue w (p.eval (pairs p0 p1 (Q E)) x) := by
    intro E x
    have h := congrFun (Option.some.inj (congrFun (Option.some.inj hR) E)) x
    rw [← h, hF, hfix]
    rfl
  have hRb : ∀ n (E E' : ℕ → Option ℝ), (∀ k, k < n → E k = E' k) → R E n = R E' n := by
    intro n E E' h
    rw [hrow, hrow]
    refine congrArg (momentValue w) (Pick.eval_below (fun y hy => pairs_congr p0 p1 _ _ y ?_) p (hB n))
    show Tensor.consValue (massValue (H y)) (Tensor.consValue (E y) Tensor.nilValue) =
      Tensor.consValue (massValue (H y)) (Tensor.consValue (E' y) Tensor.nilValue)
    rw [h y hy]
  obtain ⟨h, hh⟩ := below_solution (fun E x => R E x) hRb
  have hΨh : fixedValue (some fun E => some (R E)) = some h :=
    fixed_below _ (fun E x => R E x) (fun _ => rfl) hRb h hh
  rw [hΨ] at hΨh
  obtain rfl : Ψ = h := Option.some.inj hΨh
  have hfinH := pick_finitary p hB H hH
  have hmom : ∀ x, momentValue w (H x) = Ψ x := by
    intro x
    induction x using Nat.strong_induction_on with
    | _ x ih =>
      have hobs : ∀ y, y < x → observe w (H y) = Q Ψ y := fun y hy => by
        show Tensor.consValue (massValue (H y)) (Tensor.consValue (momentValue w (H y)) Tensor.nilValue) =
          Tensor.consValue (massValue (H y)) (Tensor.consValue (Ψ y) Tensor.nilValue)
        rw [ih y hy]
      have hrw : momentValue w (p.eval (pairs p0 p1 (fun y => observe w (H y))) x) = Ψ x := by
        rw [Pick.eval_below (g' := pairs p0 p1 (Q Ψ)) (fun y hy => pairs_congr p0 p1 _ _ y (hobs y hy)) p (hB x), ← hrow]
        exact (hh x).symm
      rcases (Pick.observe_either w hw p0 p1 hp0 hp1 (fun y _ => hfinH y) w p (hB x) hA).2 with e | e
      · rw [hH x, e, hrw]
      · rw [hrw] at e
        have := htot x
        rw [e] at this
        exact absurd this (by simp)
  rw [hfix, hΨ]
  cases a with
  | none => rfl
  | some n => exact hmom n

/-! ## Certificates of programs that draw naturals below the argument -/

theorem Pick.uniform_add {c : β} {p q : Pick β γ} (hp : p.Uniform c) (hq : q.Uniform c) :
    (Pick.add p q).Uniform c := ⟨hp, hq⟩

theorem Pick.uniform_scale {c : β} {r : ℕ → Option ℝ} {p : Pick β γ} (hp : p.Uniform c) :
    (Pick.scale r p).Uniform c := hp

theorem Pick.uniform_branch {c : β} {t : ℕ → Option Bool} {p q : Pick β γ} (hp : p.Uniform c)
    (hq : q.Uniform c) : (Pick.branch t p q).Uniform c := ⟨hp, hq⟩

theorem Pick.uniform_bind_fixed {c : β} {p : Pick β γ} {k : γ → Pick β δ} (hp : p.Uniform c)
    (hk : ∀ a, (k a).Uniform c) (hs : ∀ g g' x, p.eval g x = p.eval g' x) : (Pick.bind p k).Uniform c :=
  ⟨hp, hk, .inl hs⟩

theorem Pick.uniform_bind_call {c : β} (arg : ℕ → Option ℕ) {k : β → Pick β δ} (hk : ∀ a, (k a).Uniform c)
    (hm : ∀ m x a b, massValue ((k a).eval (sections c m) x) = massValue ((k b).eval (sections c m) x)) :
    (Pick.bind (Pick.call arg) k).Uniform c :=
  ⟨trivial, hk, .inr ⟨Pick.call_pointed c arg, hm⟩⟩

theorem Pick.uniform_draw {c : β} {t : ℕ → ℕ → Option Bool} {r : ℕ → ℕ → Option ℝ} {k : ℕ → Pick β γ}
    (hk : ∀ i, (k i).Uniform c) : (Pick.draw t r k).Uniform c := hk

theorem Pick.uniform_sum {c : β} {t : ℕ → ℕ → Option Bool} {k : ℕ → Pick β γ}
    (hk : ∀ i, (k i).Uniform c) : (Pick.sum t k).Uniform c := hk

theorem Pick.below_add {x : ℕ} {p q : Pick β γ} (hp : p.Below x) (hq : q.Below x) : (Pick.add p q).Below x := ⟨hp, hq⟩

theorem Pick.below_scale {x : ℕ} {r : ℕ → Option ℝ} {p : Pick β γ} (hp : p.Below x) : (Pick.scale r p).Below x := hp

theorem Pick.below_branch {x : ℕ} {t : ℕ → Option Bool} {p q : Pick β γ} (hp : p.Below x) (hq : q.Below x) :
    (Pick.branch t p q).Below x := ⟨fun _ => hp, fun _ => hq⟩

theorem Pick.below_bind {x : ℕ} {p : Pick β γ} {k : γ → Pick β δ} (hp : p.Below x) (hk : ∀ a, (k a).Below x) :
    (Pick.bind p k).Below x := ⟨hp, hk⟩

theorem Pick.below_call {x : ℕ} {a : ℕ → Option ℕ} (h : ∀ y, a x = some y → y < x) : (Pick.call (β := β) a).Below x := h

/-- A draw of a natural below the argument, whose kernels read the recursion
below the argument at the naturals drawn. -/
theorem Pick.below_draw_lt {x : ℕ} {r : ℕ → ℕ → Option ℝ} {k : ℕ → Pick β γ} (t : ℕ → ℕ → Option Bool)
    (ht : ∀ i x, t i x = Functions.ltN.apply (some i) (some x)) (hk : ∀ i, i < x → (k i).Below x) :
    (Pick.draw t r k).Below x := by
  refine ⟨⟨x, fun i hi => ?_⟩, fun i hi => hk i ?_⟩
  · rw [ht]; simp [Function2.apply, Functions.ltN]; omega
  · rw [ht] at hi; simpa [Function2.apply, Functions.ltN] using hi

/-- A sum of the kernels at the naturals below the argument, which read the
recursion below the argument. -/
theorem Pick.below_sum_lt {x : ℕ} {k : ℕ → Pick β γ} (t : ℕ → ℕ → Option Bool)
    (ht : ∀ i x, t i x = Functions.ltN.apply (some i) (some x)) (hk : ∀ i, i < x → (k i).Below x) :
    (Pick.sum t k).Below x := by
  refine ⟨⟨x, fun i hi => ?_⟩, fun i hi => hk i ?_⟩
  · rw [ht]; simp [Function2.apply, Functions.ltN]; omega
  · rw [ht] at hi; simpa [Function2.apply, Functions.ltN] using hi

/-- A draw of a natural below a literal, whose kernels read the recursion
below the argument. -/
theorem Pick.below_draw_bound {x : ℕ} {r : ℕ → ℕ → Option ℝ} {k : ℕ → Pick β γ} (t : ℕ → ℕ → Option Bool) (c : ℕ)
    (ht : ∀ i x, t i x = Functions.ltN.apply (some i) (some c)) (hk : ∀ i, i < c → (k i).Below x) :
    (Pick.draw t r k).Below x := by
  refine ⟨⟨c, fun i hi => ?_⟩, fun i hi => hk i ?_⟩
  · rw [ht]; simp [Function2.apply, Functions.ltN]; omega
  · rw [ht] at hi; simpa [Function2.apply, Functions.ltN] using hi

/-- A sum of the kernels at the naturals below a literal, which read the
recursion below the argument. -/
theorem Pick.below_sum_bound {x : ℕ} {k : ℕ → Pick β γ} (t : ℕ → ℕ → Option Bool) (c : ℕ)
    (ht : ∀ i x, t i x = Functions.ltN.apply (some i) (some c)) (hk : ∀ i, i < c → (k i).Below x) :
    (Pick.sum t k).Below x := by
  refine ⟨⟨c, fun i hi => ?_⟩, fun i hi => hk i ?_⟩
  · rw [ht]; simp [Function2.apply, Functions.ltN]; omega
  · rw [ht] at hi; simpa [Function2.apply, Functions.ltN] using hi

/-- A draw of a natural up to a bound, whose kernels read the recursion
below the argument. -/
theorem Pick.below_draw_bound_le {x : ℕ} {r : ℕ → ℕ → Option ℝ} {k : ℕ → Pick β γ} (t : ℕ → ℕ → Option Bool) (c : ℕ)
    (ht : ∀ i x, t i x = Functions.leN.apply (some i) (some c)) (hk : ∀ i, i ≤ c → (k i).Below x) :
    (Pick.draw t r k).Below x := by
  refine ⟨⟨c + 1, fun i hi => ?_⟩, fun i hi => hk i ?_⟩
  · rw [ht]; simp [Function2.apply, Functions.leN]; omega
  · rw [ht] at hi; simpa [Function2.apply, Functions.leN] using hi

/-- A sum of the kernels at the naturals up to a bound, which read the
recursion below the argument. -/
theorem Pick.below_sum_bound_le {x : ℕ} {k : ℕ → Pick β γ} (t : ℕ → ℕ → Option Bool) (c : ℕ)
    (ht : ∀ i x, t i x = Functions.leN.apply (some i) (some c)) (hk : ∀ i, i ≤ c → (k i).Below x) :
    (Pick.sum t k).Below x := by
  refine ⟨⟨c + 1, fun i hi => ?_⟩, fun i hi => hk i ?_⟩
  · rw [ht]; simp [Function2.apply, Functions.leN]; omega
  · rw [ht] at hi; simpa [Function2.apply, Functions.leN] using hi

theorem sub_below {x c y : ℕ} (hc : 0 < c) (h : Functions.subN.apply (some x) (some c) = some y) : y < x := by
  simp only [Function2.apply, Functions.subN, Option.some_bind] at h
  split_ifs at h with hle
  · cases h; omega

theorem sub_sub_below {x c i y : ℕ} (hc : 0 < c)
    (h : Functions.subN.apply (Functions.subN.apply (some x) (some c)) (some i) = some y) : y < x := by
  simp only [Function2.apply, Functions.subN, Option.some_bind] at h
  by_cases hle : c ≤ x
  · simp only [hle, if_true, Option.some_bind] at h
    split_ifs at h with hle'
    · cases h; omega
  · simp [hle] at h

theorem sub_sub_below' {x c i y : ℕ} (hc : 0 < c)
    (h : Functions.subN.apply (Functions.subN.apply (some x) (some i)) (some c) = some y) : y < x := by
  simp only [Function2.apply, Functions.subN, Option.some_bind] at h
  by_cases hle : i ≤ x
  · simp only [hle, if_true, Option.some_bind] at h
    split_ifs at h with hle'
    · cases h; omega
  · simp [hle] at h

theorem index_below {x i y : ℕ} (hi : i < x) (h : (some i : Option ℕ) = some y) : y < x := by
  cases h; exact hi

/-- A total solution, from its closed form and the test that it is defined. -/
theorem total_of_closed {V : Option (ℕ → Option ℝ)} {C : ℕ → Option ℝ} (h1 : V = some C)
    (h2 : (some fun n => Binding.definedValue (C n) : Option (ℕ → Option Bool)) = some fun _ => some true) :
    ∀ n, (V.bind (fun M => (some n).bind M)).isSome := by
  intro n
  subst h1
  have h := congrFun (Option.some.inj h2) n
  simp only [Binding.definedValue, Option.some.injEq] at h
  exact h

/-- A choice whose other branch is zero: the mask of the live branch. -/
theorem mask_choice_zero {α : Type} [AddZeroClass α] (add : Option α → Option α → Option α)
    (ha : add = Value.add) (p : Option Bool) (v z : Option α) (hz : z = some 0) (swap neg : Bool) :
    (if swap then add (Value.mask (if neg then p else Value.not p) z) (Value.mask (if neg then Value.not p else p) v)
      else add (Value.mask (if neg then Value.not p else p) v) (Value.mask (if neg then p else Value.not p) z)) =
      Value.mask (if neg then Value.not p else p) v := by
  subst add hz
  cases p with
  | none => cases swap <;> cases neg <;> rfl
  | some b => cases b <;> cases swap <;> cases neg <;> cases v <;> simp [Value.add, Value.not, Value.mask]

/-- A mask whose test is defined is defined where its test fails or where its
value is. -/
theorem defined_mask_split {α : Type} [Zero α] (p : Option Bool) (x : Option α) (hp : p.isSome = true) :
    Binding.definedValue (Value.mask p x) = Value.or (Value.not p) (Binding.definedValue x) := by
  cases p with
  | none => exact absurd hp (by simp)
  | some b => cases b <;> rfl

theorem Pick.call_pointed_pairs (p0 p1 : β) (arg : ℕ → Option ℕ) :
    ∀ P x e, (Pick.call arg).eval (pairs p0 p1 P) x = some e → Pointed e := fun P x e h => by
  change (arg x).bind (pairs p0 p1 P) = some e at h
  cases ha : arg x with
  | none => rw [ha] at h; exact Option.noConfusion h
  | some y => rw [ha] at h; exact pairs_pointed p0 p1 P y e h

theorem Pick.affine_add {w : β → Option ℝ} {p0 p1 : β} {u : γ → Option ℝ} {p q : Pick β γ}
    (hp : p.Affine w p0 p1 u) (hq : q.Affine w p0 p1 u) : (Pick.add p q).Affine w p0 p1 u := ⟨hp, hq⟩

theorem Pick.affine_scale {w : β → Option ℝ} {p0 p1 : β} {u : γ → Option ℝ} {r : ℕ → Option ℝ} {p : Pick β γ}
    (hp : p.Affine w p0 p1 u) : (Pick.scale r p).Affine w p0 p1 u := hp

theorem Pick.affine_branch {w : β → Option ℝ} {p0 p1 : β} {u : γ → Option ℝ} {t : ℕ → Option Bool}
    {p q : Pick β γ} (hp : p.Affine w p0 p1 u) (hq : q.Affine w p0 p1 u) : (Pick.branch t p q).Affine w p0 p1 u := ⟨hp, hq⟩

theorem Pick.affine_bind_fixed {w : β → Option ℝ} {p0 p1 : β} {u : δ → Option ℝ} {p : Pick β γ}
    {k : γ → Pick β δ} (hk : ∀ a, (k a).Affine w p0 p1 u) (hs : ∀ g g' x, p.eval g x = p.eval g' x) :
    (Pick.bind p k).Affine w p0 p1 u := ⟨hk, .inl hs⟩

theorem Pick.affine_draw {w : β → Option ℝ} {p0 p1 : β} {u : γ → Option ℝ} {t : ℕ → ℕ → Option Bool}
    {r : ℕ → ℕ → Option ℝ} {k : ℕ → Pick β γ} (hk : ∀ i, (k i).Affine w p0 p1 u) :
    (Pick.draw t r k).Affine w p0 p1 u := hk

theorem Pick.affine_sum {w : β → Option ℝ} {p0 p1 : β} {u : γ → Option ℝ} {t : ℕ → ℕ → Option Bool}
    {k : ℕ → Pick β γ} (hk : ∀ i, (k i).Affine w p0 p1 u) :
    (Pick.sum t k).Affine w p0 p1 u := hk

/-- A composition of a call through a kernel whose masses do not depend on its
point and whose moments, compared at the points `p0` and `p1`, are affine in
the weight of its point. -/
theorem Pick.affine_bind_call {w : β → Option ℝ} {p0 p1 : β} {u : δ → Option ℝ}
    (hw : ∀ a, ∃ r, w a = some r) (hp0 : w p0 = some 0) (hp1 : w p1 = some 1)
    (arg : ℕ → Option ℕ) {k : β → Pick β δ} (hk : ∀ a, (k a).Affine w p0 p1 u)
    (hm : ∀ P x a b, massValue ((k a).eval (pairs p0 p1 P) x) = massValue ((k b).eval (pairs p0 p1 P) x))
    (ha : ∀ P x a, momentValue u ((k a).eval (pairs p0 p1 P) x) =
      Value.add (momentValue u ((k p0).eval (pairs p0 p1 P) x))
        (Value.mul (w a) (Value.add (momentValue u ((k p1).eval (pairs p0 p1 P) x))
          (Value.mul (some ((-1 : ℤ) : ℝ)) (momentValue u ((k p0).eval (pairs p0 p1 P) x)))))) :
    (Pick.bind (Pick.call arg) k).Affine w p0 p1 u := by
  refine ⟨hk, .inr ⟨w, hw, rfl, Pick.call_pointed_pairs p0 p1 arg, hm, fun P x => ?_⟩⟩
  refine ⟨Value.add (momentValue u ((k p1).eval (pairs p0 p1 P) x))
      (Value.mul (some ((-1 : ℤ) : ℝ)) (momentValue u ((k p0).eval (pairs p0 p1 P) x))),
    momentValue u ((k p0).eval (pairs p0 p1 P) x), fun a => ?_⟩
  rw [ha P x a]
  cases momentValue u ((k p0).eval (pairs p0 p1 P) x) <;>
    cases momentValue u ((k p1).eval (pairs p0 p1 P) x) <;> cases w a <;>
    simp [Value.add, Value.mul] <;> ring

/-- Presentations without densities or integrals: point masses, sums and
scalings of them, zero, missing parts and sums over the integers of such. -/
def Discrete : D γ → Prop
  | .invalid => True
  | .zero => True
  | .dirac _ => True
  | .density _ _ => False
  | .add a b => Discrete a ∧ Discrete b
  | .scale _ a => Discrete a
  | .integral _ => False
  | .sum k => ∀ i, Discrete (k i)

def DiscreteValue (d : Option (D γ)) : Prop := ∀ e, d = some e → Discrete e

/-- A weighting of a discrete presentation is its composition with the point
masses scaled by the weight. -/
theorem weight_bind_discrete (f : γ → Option ℝ) : ∀ (e : D γ), Discrete e →
    weight f e = Distribution.bind e (fun a => scaleValue (f a) (diracValue (some a)))
  | .invalid, _ => rfl
  | .zero, _ => rfl
  | .dirac x, _ => by
      show (f x).map _ = scaleValue (f x) (diracValue (some x))
      cases f x <;> rfl
  | .density _ _, h => h.elim
  | .add a b, h => by
      show addValue (weight f a) (weight f b) = addValue (Distribution.bind a _) (Distribution.bind b _)
      rw [weight_bind_discrete f a h.1, weight_bind_discrete f b h.2]
  | .scale r a, h => by
      show scaleValue (some r) (weight f a) = scaleValue (some r) (Distribution.bind a _)
      rw [weight_bind_discrete f a h]
  | .integral _, h => h.elim
  | .sum k, h => by
      show some (Presentation.sum (fun i => (weight f (k i)).getD Presentation.invalid)) =
        some (Presentation.sum (fun i => (Distribution.bind (k i) _).getD Presentation.invalid))
      congr 2
      funext i
      rw [weight_bind_discrete f (k i) (h i)]

theorem weightValue_bind_discrete (f : γ → Option ℝ) {d : Option (D γ)} (hd : DiscreteValue d) :
    weightValue (some f) d = bindValue d (some fun a => scaleValue (f a) (diracValue (some a))) := by
  cases d with
  | none => rfl
  | some e => exact weight_bind_discrete f e (hd e rfl)

theorem discrete_getD {o : Option (D γ)} (h : DiscreteValue o) : Discrete (o.getD Presentation.invalid) := by
  cases o with
  | none => trivial
  | some e => exact h e rfl

theorem discrete_bind (K : γ → Option (D δ)) (hK : ∀ a, DiscreteValue (K a)) : ∀ (e : D γ), Discrete e →
    DiscreteValue (Distribution.bind e K)
  | .invalid, _ => fun _ h => Option.noConfusion h
  | .zero, _ => fun e h => by cases h; trivial
  | .dirac x, _ => hK x
  | .density _ _, h => h.elim
  | .add a b, h => fun e he => by
      have ha := discrete_bind K hK a h.1
      have hb := discrete_bind K hK b h.2
      change addValue (Distribution.bind a K) (Distribution.bind b K) = some e at he
      cases h1 : Distribution.bind a K with
      | none => rw [h1] at he; exact Option.noConfusion he
      | some u =>
        cases h2 : Distribution.bind b K with
        | none => rw [h1, h2] at he; exact Option.noConfusion he
        | some v =>
          rw [h1, h2] at he; cases he
          exact ⟨ha u h1, hb v h2⟩
  | .scale r a, h => fun e he => by
      have ha := discrete_bind K hK a h
      change scaleValue (some r) (Distribution.bind a K) = some e at he
      cases h1 : Distribution.bind a K with
      | none => rw [h1] at he; exact Option.noConfusion he
      | some u => rw [h1] at he; cases he; exact ha u h1
  | .integral _, h => h.elim
  | .sum k, h => fun e he => by
      change some (Presentation.sum (fun i => (Distribution.bind (k i) K).getD Presentation.invalid)) = some e at he
      cases he
      exact fun i => discrete_getD (discrete_bind K hK (k i) (h i))

theorem discreteValue_bind {d : Option (D γ)} (hd : DiscreteValue d) (K : γ → Option (D δ))
    (hK : ∀ a, DiscreteValue (K a)) : DiscreteValue (bindValue d (some K)) := by
  cases d with
  | none => exact fun _ h => Option.noConfusion h
  | some e => exact discrete_bind K hK e (hd e rfl)

theorem discreteValue_sumNat (k : ℕ → Option (D γ)) (hk : ∀ i, DiscreteValue (k i)) :
    DiscreteValue (sumNatValue (some k)) := by
  intro e he
  change some (Presentation.sum (fun i => if 0 ≤ i then (k i.toNat).getD Presentation.invalid else Presentation.zero)) = some e at he
  cases he
  intro i
  show Discrete (if 0 ≤ i then (k i.toNat).getD Presentation.invalid else Presentation.zero)
  split
  · exact discrete_getD (hk _)
  · trivial

theorem Pick.eval_discrete {g : ℕ → Option (D β)} (hg : ∀ y, DiscreteValue (g y)) (x : ℕ) :
    ∀ {γ : Type} (p : Pick β γ), DiscreteValue (p.eval g x)
  | _, .dirac v => fun e he => by
      cases h : v x with
      | none => simp [Pick.eval, diracValue, h] at he
      | some u => simp [Pick.eval, diracValue, h] at he; subst he; trivial
  | _, .call a => fun e he => by
      cases h : a x with
      | none => simp [Pick.eval, h] at he
      | some y => simp only [Pick.eval, h, Option.some_bind] at he; exact hg y e he
  | _, .fail => fun _ he => Option.noConfusion he
  | _, .zero => fun e he => by cases he; trivial
  | _, .add p q => fun e he => by
      have hp := Pick.eval_discrete hg x p
      have hq := Pick.eval_discrete hg x q
      change addValue (p.eval g x) (q.eval g x) = some e at he
      cases h1 : p.eval g x with
      | none => rw [h1] at he; exact Option.noConfusion he
      | some u =>
        cases h2 : q.eval g x with
        | none => rw [h1, h2] at he; exact Option.noConfusion he
        | some v => rw [h1, h2] at he; cases he; exact ⟨hp u h1, hq v h2⟩
  | _, .scale r p => fun e he => by
      have hp := Pick.eval_discrete hg x p
      change scaleValue (r x) (p.eval g x) = some e at he
      cases h0 : r x with
      | none => rw [h0] at he; exact Option.noConfusion he
      | some s =>
        cases h1 : p.eval g x with
        | none => rw [h0, h1] at he; exact Option.noConfusion he
        | some u => rw [h0, h1] at he; cases he; exact hp u h1
  | _, .branch c p q => fun e he => by
      cases h : c x with
      | none => simp [Pick.eval, h] at he
      | some b =>
        cases b
        · simp only [Pick.eval, h, Option.some_bind] at he; exact Pick.eval_discrete hg x q e he
        · simp only [Pick.eval, h, Option.some_bind] at he; exact Pick.eval_discrete hg x p e he
  | _, .bind p k => discreteValue_bind (Pick.eval_discrete hg x p) _ (fun a => Pick.eval_discrete hg x (k a))
  | _, .draw t r k => by
      show DiscreteValue (bindValue (drawSource t r x) (some fun a => (k a).eval g x))
      refine discreteValue_bind ?_ _ (fun a => Pick.eval_discrete hg x (k a))
      unfold drawSource
      refine discreteValue_sumNat _ (fun i => ?_)
      intro e he
      cases h : t i x with
      | none => rw [h] at he; exact Option.noConfusion he
      | some b =>
        cases b
        · rw [h] at he; cases he; trivial
        · rw [h] at he
          change scaleValue (r i x) (diracValue (some i)) = some e at he
          cases h0 : r i x with
          | none => rw [h0] at he; exact Option.noConfusion he
          | some s => rw [h0] at he; cases he; trivial
  | _, .sum t k => by
      show DiscreteValue (sumNatValue (some fun i => (t i x).bind (fun b => if b then (k i).eval g x else zeroValue)))
      refine discreteValue_sumNat _ (fun i => ?_)
      intro e he
      cases h : t i x with
      | none => rw [h] at he; exact Option.noConfusion he
      | some b =>
        cases b
        · rw [h] at he; cases he; trivial
        · rw [h] at he; exact Pick.eval_discrete hg x (k i) e he

/-- Two unfoldings that agree with one program that draws below its argument
wherever the recursion has discrete values have the same approximations, and
so the same value. -/
theorem fixed_pick_congr (p : Pick β β) (F G : (ℕ → Option (D β)) → Option (ℕ → Option (D β)))
    (hF : ∀ g, (∀ y, DiscreteValue (g y)) → F g = some (fun x => p.eval g x))
    (hG : ∀ g, G g = some (fun x => p.eval g x)) :
    fixedValue (some F) = fixedValue (some G) := by
  have h : ∀ n, iterate F n = iterate G n ∧ ∀ y, DiscreteValue (iterate G n y) := by
    intro n
    induction n with
    | zero => exact ⟨rfl, fun _ _ h => Option.noConfusion h⟩
    | succ n ih =>
      obtain ⟨e, d⟩ := ih
      have eG : iterate G (n+1) = fun x => p.eval (iterate G n) x := by
        funext x; show (G (iterate G n)).bind (fun k => k x) = _; rw [hG]; rfl
      have eF : iterate F (n+1) = fun x => p.eval (iterate G n) x := by
        funext x; show (F (iterate F n)).bind (fun k => k x) = _; rw [e, hF _ d]; rfl
      refine ⟨eF.trans eG.symm, fun y => ?_⟩
      rw [eG]; exact Pick.eval_discrete d y p
  show some (fun x => settle (fun n => iterate F n x)) = some (fun x => settle (fun n => iterate G n x))
  congr 1; funext x; congr 1; funext n; exact congrFun (h n).1 x

end QSym.Recursion

namespace QSym.Distribution

/-- A sum over the naturals of scaled values under a test, `∑_k [t(k)]·w(k)·X(k)`,
is the draw of the naturals so weighed composed with the values. -/
theorem sum_pick_bind {β : Type} (t : ℕ → Option Bool) (w : ℕ → Option ℝ) (X : ℕ → Option (D β)) :
    sumNatValue (some fun k => Binding.conditionalValue (t k) (scaleValue (w k) (X k)) zeroValue) =
      bindValue (sumNatValue (some fun k => Binding.conditionalValue (t k) (scaleValue (w k) (diracValue (some k))) zeroValue))
        (some X) := by
  change some (Presentation.sum _) = some (Presentation.sum _)
  congr 2
  funext i
  beta_reduce
  by_cases hi : 0 ≤ i
  · rw [if_pos hi, if_pos hi]
    cases ht : t i.toNat with
    | none => rfl
    | some b =>
      cases b with
      | false => rfl
      | true =>
        cases hw : w i.toNat with
        | none => rfl
        | some r => rfl
  · rw [if_neg hi, if_neg hi]
    rfl

/-- Composition is associative on presentations, missing kernels included. -/
theorem bind_assoc {α β γ : Type} (d : D α) (k1 : α → Option (D β)) (k2 : β → Option (D γ)) :
    (bind d k1).bind (fun e => bind e k2) = bind d (fun a => (k1 a).bind (fun e => bind e k2)) := by
  induction d with
  | invalid => rfl
  | zero => rfl
  | dirac a => rfl
  | density w v =>
    show (some _).bind _ = some _
    simp only [Option.some_bind, bind]
    congr 2
    funext r
    cases hw : w r with
    | none => rfl
    | some c =>
      cases hv : v r with
      | none => rfl
      | some a =>
        cases hk : k1 a with
        | none => simp [scaleValue, hk]; rfl
        | some e => simp [scaleValue, hk, bind]
  | add a b iha ihb =>
    show (addValue (bind a k1) (bind b k1)).bind _ = addValue (bind a _) (bind b _)
    rw [← iha, ← ihb]
    cases bind a k1 with
    | none => rfl
    | some x =>
      cases bind b k1 with
      | none =>
        show none = addValue (bind x k2) none
        cases bind x k2 <;> rfl
      | some y => rfl
  | scale r a ih =>
    show (scaleValue (some r) (bind a k1)).bind _ = scaleValue (some r) (bind a _)
    rw [← ih]
    cases bind a k1 <;> rfl
  | integral f ih =>
    show (some _).bind _ = some _
    simp only [Option.some_bind, bind]
    congr 2
    funext r
    rw [← ih r]
    cases bind (f r) k1 <;> rfl
  | sum f ih =>
    show (some _).bind _ = some _
    simp only [Option.some_bind, bind]
    congr 2
    funext i
    rw [← ih i]
    cases bind (f i) k1 <;> rfl

theorem bindValue_assoc {α β γ : Type} (d : Option (D α)) (k1 : α → Option (D β)) (k2 : β → Option (D γ)) :
    bindValue (bindValue d (some k1)) (some k2) = bindValue d (some fun a => bindValue (k1 a) (some k2)) := by
  cases d with
  | none => rfl
  | some d =>
    show (bind d k1).bind (fun e => bind e k2) = bind d _
    exact bind_assoc d k1 k2

end QSym.Distribution
