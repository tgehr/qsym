import QSym.ZeroDensity
import QSym.KnownValue
import QSym.RawObservation
import QSym.MixtureObservation

/-! Support certificates for terminal tests. A row may disappear on integration
only after checking every point, including the exceptional set. The tests are
the total scores of the outcomes. Where the outcomes are markers, those of the
values behind them are tests as well, on which a failure is zero. -/
noncomputable section
namespace QSym.Distribution.NullRows

abbrev Tests (α : Type) := (α → Option ℝ) → Prop
def scores {α : Type} : Tests α := fun t => ∃ f : α → ℝ, t = fun x => some (f x)
def markers {α : Type} : Tests (D α) := fun t => scores t ∨ ∃ f : α → ℝ, t = fun d => integrate d fun x => some (f x)

variable {α β : Type} {T : Tests α} {p q : Bool}

abbrev test (d : Option (D α)) (t : α → Option ℝ) := d.bind fun a => integrate a t

/-- A witness to the domain of an argument, with the original computation. -/
structure Arg (α : Type) where
  eval : Option α
  total : Value.Defined eval

def known {e : Option α} {a : α} (h : e = some a) : Arg α := ⟨e, a, h⟩

/-- A true flag supplies a finite cover, possibly different for each test. -/
structure Rows (T : Tests α) (sparse : Bool) where
  value : ℝ → Option (D α)
  total : ∀ x f, T f → Value.Defined (test (value x) f)
  away : sparse = true → ∀ f, T f → ∃ points : List ℝ, ∀ x, (∀ u ∈ points, x ≠ u) →
    test (value x) f = some 0

structure Null (T : Tests α) where
  value : Option (D α)
  silent : ∀ f, T f → test value f = some 0

def nested (k : ℝ → Null T) : Rows T true where
  value x := (k x).value
  total x f hf := ⟨0, (k x).silent f hf⟩
  away _ f hf := ⟨[],fun x _ => (k x).silent f hf⟩

def nothing : Null T := ⟨zeroValue, fun _ _ => rfl⟩
def empty : Rows T true := nested (fun _ => nothing)

def point (a : ℝ → Arg α) : Rows (scores (α := α)) false where
  value x := diracValue (a x).eval
  total x _ := by
    rintro ⟨f,rfl⟩
    obtain ⟨u,h⟩ := (a x).total
    rw [h]
    exact ⟨f u, rfl⟩
  away := nofun

/-- A marker keeps its value, so that a test of that value is defined. -/
def success (a : ℝ → Arg β) : Rows (markers (α := β)) false where
  value x := diracValue (diracValue (a x).eval)
  total x _ := by
    obtain ⟨u,h⟩ := (a x).total
    rw [h]
    rintro (⟨f,rfl⟩|⟨f,rfl⟩) <;> exact ⟨_, rfl⟩
  away := nofun

def failure : Rows (markers (α := β)) false where
  value _ := diracValue zeroValue
  total _ _ := by rintro (⟨f,rfl⟩|⟨f,rfl⟩) <;> exact ⟨_, rfl⟩
  away := nofun

def plus (a : Rows T p) (b : Rows T q) : Rows T (p && q) where
  value x := addValue (a.value x) (b.value x)
  total x f hf := by
    obtain ⟨u,hu⟩ := a.total x f hf
    obtain ⟨v,hv⟩ := b.total x f hf
    exact ⟨u+v, (integrate_addValue _ _ _).trans (Known.add hu hv)⟩
  away h f hf := by
    obtain ⟨hp,hq⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨s,hs⟩ := a.away hp f hf
    obtain ⟨t,ht⟩ := b.away hq f hf
    refine ⟨s ++ t, fun x hx => (integrate_addValue _ _ _).trans ?_⟩
    exact (Known.add (hs x (fun u hu => hx u (List.mem_append_left _ hu)))
      (ht x (fun u hu => hx u (List.mem_append_right _ hu)))).trans (congrArg some (add_zero _))

/-- A defined choice between two total rows is total. A common finite
exceptional set can be taken to be the union of the two exceptional sets. -/
def branch (guard : ℝ → Arg Bool) (a : Rows T p) (b : Rows T q) : Rows T (p && q) where
  value x := Binding.conditionalValue (guard x).eval (a.value x) (b.value x)
  total x f hf := by
    obtain ⟨v,hv⟩ := (guard x).total
    rw [hv]
    cases v
    · exact b.total x f hf
    · exact a.total x f hf
  away h f hf := by
    obtain ⟨hp,hq⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨s,hs⟩ := a.away hp f hf
    obtain ⟨t,ht⟩ := b.away hq f hf
    refine ⟨s ++ t, fun x hx => ?_⟩
    obtain ⟨v,hv⟩ := (guard x).total
    rw [hv]
    cases v
    · exact ht x (fun u hu => hx u (List.mem_append_right _ hu))
    · exact hs x (fun u hu => hx u (List.mem_append_left _ hu))

theorem both {a b : Option Bool} {x y : Bool} (ha : a = some x) (hb : b = some y) :
    Value.and a b = some (x && y) := by
  rw [ha,hb]
  cases x <;> rfl

#qsym_check_axioms branch
#qsym_check_axioms both

theorem less {a b : Option ℝ} {x y : ℝ} (ha : a = some x) (hb : b = some y) :
    Value.lt a b = some (decide (x < y)) := by
  rw [ha,hb]
  rfl

theorem atMost {a b : Option ℝ} {x y : ℝ} (ha : a = some x) (hb : b = some y) :
    Value.le a b = some (decide (x ≤ y)) := by
  rw [ha,hb]
  rfl

#qsym_check_axioms less
#qsym_check_axioms atMost

def scaled (w : ℝ → Arg ℝ) (a : Rows T p)
    (vanish : q = true → ∀ x, (w x).eval = some 0) : Rows T (p || q) where
  value x := scaleValue (w x).eval (a.value x)
  total x f hf := by
    obtain ⟨u,hu⟩ := (w x).total
    obtain ⟨v,hv⟩ := a.total x f hf
    exact ⟨u*v, (integrate_scaleValue _ _ _).trans (Known.mul hu hv)⟩
  away h f hf := by
    rcases Bool.or_eq_true_iff.mp h with hp|hq
    · obtain ⟨s,hs⟩ := a.away hp f hf
      refine ⟨s, fun x hx => (integrate_scaleValue _ _ _).trans ?_⟩
      obtain ⟨u,hu⟩ := (w x).total
      exact (Known.mul hu (hs x hx)).trans (congrArg some (mul_zero _))
    · refine ⟨[], fun x _ => (integrate_scaleValue _ _ _).trans ?_⟩
      obtain ⟨v,hv⟩ := a.total x f hf
      exact (Known.mul (vanish hq x) hv).trans (congrArg some (zero_mul _))

def scale (w : ℝ → Arg ℝ) (a : Rows T p) := scaled (q := false) w a nofun

/-- A vanishing factor may depend on the draw. Multiplication still
requires the other operand to be defined at that very point. -/
structure Vanishing where
  eval : Option ℝ
  proof : eval = some 0

def identically {w : Option ℝ} (h : w = some 0) : Vanishing := ⟨w,h⟩

def mulLeft (a : Vanishing) (b : Arg ℝ) : Vanishing where
  eval := Value.mul a.eval b.eval
  proof := by
    obtain ⟨_,hb⟩ := b.total
    exact (Known.mul a.proof hb).trans (congrArg some (zero_mul _))

def mulRight (a : Arg ℝ) (b : Vanishing) : Vanishing where
  eval := Value.mul a.eval b.eval
  proof := by
    obtain ⟨_,ha⟩ := a.total
    exact (Known.mul ha b.proof).trans (congrArg some (mul_zero _))

def addZero (a b : Vanishing) : Vanishing :=
  ⟨_, (Known.add a.proof b.proof).trans (congrArg some (add_zero _))⟩

def zeroScale (f : ℝ → Vanishing) (a : Rows T p) :=
  scaled (q := true) (fun x => known (f x).proof) a (fun _ x => (f x).proof)

def select (e : ℝ → Option ℝ) (c : ℝ) (h : ∀ x, e x = some (x + c))
    (a : Rows T p) : Rows T true where
  value x := Binding.conditionalValue (Value.not (Value.nonzero (e x))) (a.value x) zeroValue
  total x f hf := by
    rw [h, not_nonzero_eq_zero]
    by_cases hz : x+c = 0
    · simpa [Binding.conditionalValue,hz] using a.total x f hf
    · simp only [Binding.conditionalValue, hz, decide_false, Option.some_bind, Bool.false_eq_true, if_false]
      exact ⟨0,rfl⟩
  away _ f _ := by
    refine ⟨[-c], fun x hx => ?_⟩
    have hn : x + c ≠ 0 := fun he => hx (-c) (List.mem_singleton_self _) (add_eq_zero_iff_eq_neg.mp he)
    simp only [h,not_nonzero_eq_zero,Binding.conditionalValue,hn,decide_false,Option.some_bind,Bool.false_eq_true,if_false]
    rfl

def shifted {e : Option ℝ} {c : ℝ} (h : e = some c) (a : Rows T p) :=
  select (fun x => Value.add (some x) e) c (fun x => Known.add (rfl : some x = some x) h) a

def origin (a : Rows T p) :=
  select some 0 (fun x => congrArg some (add_zero x).symm) a

private def finite (k : ℕ → Rows T true) (n : ℕ) : Rows T true where
  value x := rangeRows (fun i => (k i).value x) n
  total x f hf := by
    induction n with
    | zero => exact ⟨0,rfl⟩
    | succ n ih =>
      cases n with
      | zero => exact (k 0).total x f hf
      | succ n =>
        obtain ⟨a,ha⟩ := ih
        obtain ⟨b,hb⟩ := (k (n+1)).total x f hf
        exact ⟨_, (integrate_addValue _ _ _).trans (Known.add
          ((integrate_scaleValue _ _ _).trans (Known.mul rfl ha)) hb)⟩
  away _ f hf := by
    induction n with
    | zero => exact ⟨[],fun _ _ => rfl⟩
    | succ n ih =>
      cases n with
      | zero => exact (k 0).away rfl f hf
      | succ n =>
        obtain ⟨s,hs⟩ := ih
        obtain ⟨t,ht⟩ := (k (n+1)).away rfl f hf
        refine ⟨s ++ t, fun x hx => ?_⟩
        have ha := hs x (fun u hu => hx u (List.mem_append_left _ hu))
        have hb := ht x (fun u hu => hx u (List.mem_append_right _ hu))
        unfold test at *
        rw [rangeRows,integrate_addValue,integrate_scaleValue,ha,hb]
        simp [Value.add,Value.mul]

/-- The tests of a sum over the integers between two bounds. -/
private theorem gridTest {l u : ℤ → Option ℤ} {a b : ℤ} (hl : ∀ i, l i = some a) (hu : ∀ i, u i = some b)
    (d : ℤ → Option (D α)) (f : α → Option ℝ) (total : ∀ i, Value.Defined (test (d i) f)) :
    ∃ v, test (sumValue (some fun i => Binding.conditionalValue
      (Value.and (Functions.leZ.apply (l i) (some i)) (Functions.leZ.apply (some i) (u i))) (d i) zeroValue)) f = some v ∧
      ((∀ i ∈ Finset.Icc a b, test (d i) f = some 0) → v = 0) := by
  classical
  let r (i : ℤ) : Option (D α) := Binding.conditionalValue
    (Value.and (Functions.leZ.apply (l i) (some i)) (Functions.leZ.apply (some i) (u i))) (d i) zeroValue
  have guard (i : ℤ) : Value.and (Functions.leZ.apply (l i) (some i)) (Functions.leZ.apply (some i) (u i)) =
      some (decide (a ≤ i ∧ i ≤ b)) := by
    rw [hl, hu, ← and_decisions]; simp [Functions.leZ, Function2.apply]
  have inside (i : ℤ) (hi : a ≤ i ∧ i ≤ b) : r i = d i := by
    simp only [r, guard, Binding.conditionalValue, decide_eq_true hi, Option.some_bind, if_true]
  have beyond (i : ℤ) (hi : ¬(a ≤ i ∧ i ≤ b)) : r i = zeroValue := by simp [r, guard, Binding.conditionalValue, hi]
  have defined (i : ℤ) : Value.Defined (test (r i) f) := by
    by_cases hi : a ≤ i ∧ i ≤ b
    · rw [inside i hi]; exact total i
    · rw [beyond i hi]; exact ⟨0,rfl⟩
  have pair : test (sumValue (some r)) f = Summation.finite (Finset.Icc a b) fun i => test (r i) f := by
    have e : test (sumValue (some r)) f = partialSum fun i => test (r i) f := by
      refine congrArg partialSum (funext fun i => ?_)
      show integrate ((r i).getD .invalid) f = test (r i) f
      cases r i <;> rfl
    rw [e, partialSum_eq_value]
    refine Summation.finite_support norm norm_zero _ _ fun i hi => ?_
    rw [beyond i (fun h => hi (Finset.mem_Icc.mpr h))]; rfl
  refine ⟨_, pair.trans (if_pos fun i _ => Option.isSome_iff_exists.mpr (defined i)), fun h => ?_⟩
  refine Finset.sum_eq_zero fun i hi => ?_
  show (test (r i) f).getD 0 = 0
  rw [inside i (Finset.mem_Icc.mp hi), h i hi]; rfl

def range {e : Option ℕ} {n : ℕ} (h : e = some n) (k : ℕ → Rows T true) : Rows T true where
  value x := rangeValue e (some fun i => (k i).value x)
  total x f := h.symm ▸ (finite k n).total x f
  away := by subst e; exact (finite k n).away

/-- Rows at the integers between two bounds. -/
def grid {l u : ℤ → Option ℤ} {a b : ℤ} (hl : ∀ i, l i = some a) (hu : ∀ i, u i = some b)
    (k : ℤ → Rows T true) : Rows T true where
  value x := sumValue (some fun i => Binding.conditionalValue
    (Value.and (Functions.leZ.apply (l i) (some i)) (Functions.leZ.apply (some i) (u i))) ((k i).value x) zeroValue)
  total x f hf := (gridTest hl hu (fun i => (k i).value x) f fun i => (k i).total x f hf).elim fun _ h => ⟨_, h.1⟩
  away _ f hf := by
    classical
    choose s hs using fun i => (k i).away rfl f hf
    refine ⟨((Finset.Icc a b).toList.map s).flatten, fun x hx => ?_⟩
    obtain ⟨v, h, hv⟩ := gridTest hl hu (fun i => (k i).value x) f fun i => (k i).total x f hf
    rw [h, hv fun i hi => hs i x fun u m => hx u (List.mem_flatten.mpr ⟨s i, List.mem_map.mpr ⟨i, Finset.mem_toList.mpr hi, rfl⟩, m⟩)]

def integral (k : Rows T true) : Null T where
  value := integralValue (some k.value)
  silent f hf := by
    obtain ⟨s,hs⟩ := k.away rfl f hf
    change partialIntegral MeasureTheory.volume (fun x => integrate ((k.value x).getD .invalid) f) = some 0
    simp only [integrate_getD]
    exact NullSupportCertificate.integrate (probes := []) (points := s) ⟨fun _ x => k.total x f hf,fun _ => hs⟩

def realIntegral (k : Rows (scores (α := ℝ)) true) : Null (scores (α := ℝ)) where
  value := GraphFibre.realIntegralValue (some k.value)
  silent _ := by
    rintro ⟨f,rfl⟩
    exact (GraphFibre.realIntegralRows_total _ f).trans ((integral k).silent _ ⟨f,rfl⟩)

structure Density (z : Bool) where
  w : ℝ → Arg ℝ
  vanish : z = true → ∀ x, (w x).eval = some 0

def Density.value (a : Density p) : Option (D ℝ) := some (.density (fun x => (a.w x).eval) some)

def volume : Density false := ⟨fun _ => known (rfl : some (1:ℝ) = some 1),nofun⟩

def product (a b : Arg ℝ) : Arg ℝ where
  eval := Value.mul a.eval b.eval
  total := by
    obtain ⟨u,h⟩ := a.total
    obtain ⟨v,g⟩ := b.total
    exact ⟨u*v, Known.mul h g⟩

def weight (f : ℝ → Arg ℝ) (a : Density p) : Density p where
  w x := product (a.w x) (f x)
  vanish h x := by
    obtain ⟨u,g⟩ := (f x).total
    exact (Known.mul (a.vanish h x) g).trans (congrArg some (zero_mul _))

def zeroWeight (f : ℝ → Vanishing) (a : Density p) : Density true where
  w x := product (a.w x) (known (f x).proof)
  vanish _ x := (mulRight (a.w x) (f x)).proof

def draw (a : Density p) (k : Rows T q) (h : (q || p) = true) : Null T where
  value := bindValue a.value (some k.value)
  silent f hf := by
    let s := scaled a.w k a.vanish
    let t : Rows T true := ⟨s.value, s.total, fun _ => s.away h⟩
    have hh : t.value = (scaled a.w k a.vanish).value := rfl
    have proof := (integral t).silent f hf
    change test (integralValue (some t.value)) f = _ at proof
    rw [hh] at proof
    exact proof

def realDraw (a : Density p) (k : Rows (scores (α := ℝ)) q) (h : (q || p) = true) : Null (scores (α := ℝ)) where
  value := GraphFibre.realBindValue a.value (some k.value)
  silent _ := by
    rintro ⟨f,rfl⟩
    exact (GraphFibre.realBind_total _ _ f).trans ((draw a k h).silent _ ⟨f,rfl⟩)

def vanish (a : Density true) : Null (scores (α := ℝ)) where
  value := a.value
  silent _ := by
    rintro ⟨f,rfl⟩
    change partialIntegral MeasureTheory.volume (fun x => Value.mul (a.w x).eval (some (f x))) = some 0
    simp only [a.vanish rfl, Value.mul, Option.some_bind, zero_mul, partialIntegral_zero]


/-- Two laws with the same observations. -/
def Agree (T : Tests α) (a b : Option (D α)) : Prop := ∀ f, T f → test a f = test b f

/-- Prune under sums and scales only. This is a relation on observations,
not equality of presentations usable in arbitrary continuations. -/
structure Pruning (T : Tests α) where
  input : Option (D α)
  output : Option (D α)
  tests : Agree T input output

def keep (a : Arg (D α)) : Pruning T := ⟨a.eval, a.eval, fun _ _ => rfl⟩

def drop (a : Null T) : Pruning T := ⟨a.value, zeroValue, a.silent⟩

def sum (a b : Pruning T) : Pruning T where
  input := addValue a.input b.input
  output := addValue a.output b.output
  tests f hf := by
    rw [test,test,integrate_addValue,integrate_addValue]
    exact congrArg₂ Value.add (a.tests f hf) (b.tests f hf)

theorem scale_tests {a b : Option (D α)} (w : Option ℝ) (h : TotalEq a b) :
    TotalEq (scaleValue w a) (scaleValue w b) := by
  intro f
  rw [integrate_scaleValue,integrate_scaleValue,h f]

def times (w : Arg ℝ) (a : Pruning T) : Pruning T where
  input := scaleValue w.eval a.input
  output := scaleValue w.eval a.output
  tests f hf := by
    rw [test,test,integrate_scaleValue,integrate_scaleValue]
    exact congrArg (Value.mul w.eval) (a.tests f hf)

variable {a b c : Option (D α)} {f : α → ℝ} {x : ℝ}

theorem evaluate (r : Pruning (scores (α := α))) (h : r.output = b) (e : a = r.input) : TotalEq a b :=
  fun f => e.symm ▸ h ▸ r.tests _ ⟨f,rfl⟩

/-- With markers the remainder has the same successes, too. -/
theorem evaluateMarkers {a b : Option (D (D α))} (r : Pruning (markers (α := α))) (h : r.output = b) (e : a = r.input) :
    Agree markers a b := e.symm ▸ h ▸ r.tests

theorem Agree.total {a b : Option (D (D α))} (h : Agree markers a b) : TotalEq a b := fun f => h _ (.inl ⟨f,rfl⟩)
theorem Agree.successes {a b : Option (D (D α))} (h : Agree markers a b) : TotalEq (bindValue a (some some)) (bindValue b (some some)) :=
  fun f => (MixtureObservation.bind_test a some _).trans
    ((h _ (.inr ⟨f,rfl⟩)).trans (MixtureObservation.bind_test b some _).symm)

theorem raw (e : TotalEq a b) (h : TotalEq b c) : TotalEq a c :=
  fun g => (e g).trans (h g)

theorem normalized (e : TotalEq a b) (h : Normalized b c) : Normalized a c := by
  obtain ⟨z,hz,hm,ht⟩ := h
  exact ⟨z,hz,e.mass.trans hm, raw (scale_tests _ e) ht⟩

theorem mean (e : TotalEq a b) (h : ConditionalMean b f x) : ConditionalMean a f x := by
  obtain ⟨z,hz,hm,ht⟩ := h
  exact ⟨z,hz,e.mass.trans hm,(e f).trans ht⟩

theorem moment (e : TotalEq a b) (h : RawIntegral b f x) : RawIntegral a f x := (e f).trans h

theorem failureMass (e : TotalEq a b) (h : FailureMass b b x) : FailureMass a a x := by
  unfold FailureMass
  rw [e.mass]
  exact h

theorem failureShare (e : TotalEq a b) (h : FailureShare b b x) : FailureShare a a x := by
  unfold FailureShare
  rw [e.mass]
  exact h

#qsym_check_axioms evaluate
#qsym_check_axioms evaluateMarkers
#qsym_check_axioms Agree.successes
#qsym_check_axioms normalized
#qsym_check_axioms mean
#qsym_check_axioms moment
#qsym_check_axioms failureMass
#qsym_check_axioms failureShare

end QSym.Distribution.NullRows
