import QSym.ZeroDensity
import QSym.KnownValue
import QSym.RawObservation

/-! Support certificates for terminal tests. A row may disappear on integration
only after checking every point, including the exceptional set. -/
noncomputable section
namespace QSym.Distribution.NullRows

variable {α : Type} {p q : Bool}

abbrev test (d : Option (D α)) (f : α → ℝ) := d.bind fun t => integrate t (fun x => some (f x))

/-- A witness to the domain of an argument, with the original computation. -/
structure Arg (α : Type) where
  eval : Option α
  total : Value.Defined eval

def known {e : Option α} {a : α} (h : e = some a) : Arg α := ⟨e, a, h⟩

/-- A true flag supplies a finite cover, possibly different for each test. -/
structure Rows (α : Type) (sparse : Bool) where
  value : ℝ → Option (D α)
  total : ∀ x f, Value.Defined (test (value x) f)
  away : sparse = true → ∀ f, ∃ points : List ℝ, ∀ x, (∀ u ∈ points, x ≠ u) →
    test (value x) f = some 0

structure Null (α : Type) where
  value : Option (D α)
  silent : TotalEq value zeroValue

def nested (k : ℝ → Null α) : Rows α true where
  value x := (k x).value
  total x f := ⟨0, (k x).silent f⟩
  away _ f := ⟨[],fun x _ => (k x).silent f⟩

def empty : Rows α true := nested (fun _ => ⟨zeroValue, fun _ => rfl⟩)

def point (a : ℝ → Arg α) : Rows α false where
  value x := diracValue (a x).eval
  total x f := by
    obtain ⟨u,h⟩ := (a x).total
    rw [h]
    exact ⟨f u, rfl⟩
  away := nofun

def plus (a : Rows α p) (b : Rows α q) : Rows α (p && q) where
  value x := addValue (a.value x) (b.value x)
  total x f := by
    obtain ⟨u,hu⟩ := a.total x f
    obtain ⟨v,hv⟩ := b.total x f
    exact ⟨u+v, (integrate_addValue _ _ _).trans (Known.add hu hv)⟩
  away h f := by
    obtain ⟨hp,hq⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨s,hs⟩ := a.away hp f
    obtain ⟨t,ht⟩ := b.away hq f
    refine ⟨s ++ t, fun x hx => (integrate_addValue _ _ _).trans ?_⟩
    exact (Known.add (hs x (fun u hu => hx u (List.mem_append_left _ hu)))
      (ht x (fun u hu => hx u (List.mem_append_right _ hu)))).trans (congrArg some (add_zero _))

def scaled (w : ℝ → Arg ℝ) (a : Rows α p)
    (vanish : q = true → ∀ x, (w x).eval = some 0) : Rows α (p || q) where
  value x := scaleValue (w x).eval (a.value x)
  total x f := by
    obtain ⟨u,hu⟩ := (w x).total
    obtain ⟨v,hv⟩ := a.total x f
    exact ⟨u*v, (integrate_scaleValue _ _ _).trans (Known.mul hu hv)⟩
  away h f := by
    rcases Bool.or_eq_true_iff.mp h with hp|hq
    · obtain ⟨s,hs⟩ := a.away hp f
      refine ⟨s, fun x hx => (integrate_scaleValue _ _ _).trans ?_⟩
      obtain ⟨u,hu⟩ := (w x).total
      exact (Known.mul hu (hs x hx)).trans (congrArg some (mul_zero _))
    · refine ⟨[], fun x _ => (integrate_scaleValue _ _ _).trans ?_⟩
      obtain ⟨v,hv⟩ := a.total x f
      exact (Known.mul (vanish hq x) hv).trans (congrArg some (zero_mul _))

def scale (w : ℝ → Arg ℝ) (a : Rows α p) := scaled (q := false) w a nofun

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

def zeroScale (f : ℝ → Vanishing) (a : Rows α p) :=
  scaled (q := true) (fun x => known (f x).proof) a (fun _ x => (f x).proof)

def select (e : ℝ → Option ℝ) (c : ℝ) (h : ∀ x, e x = some (x + c))
    (a : Rows α p) : Rows α true where
  value x := Binding.conditionalValue (Value.not (Value.nonzero (e x))) (a.value x) zeroValue
  total x f := by
    rw [h, not_nonzero_eq_zero]
    by_cases hz : x+c = 0
    · simpa [Binding.conditionalValue,hz] using a.total x f
    · simp only [Binding.conditionalValue, hz, decide_false, Option.some_bind, Bool.false_eq_true, if_false]
      exact ⟨0,rfl⟩
  away _ f := by
    refine ⟨[-c], fun x hx => ?_⟩
    have hn : x + c ≠ 0 := fun he => hx (-c) (List.mem_singleton_self _) (add_eq_zero_iff_eq_neg.mp he)
    simp only [h,not_nonzero_eq_zero,Binding.conditionalValue,hn,decide_false,Option.some_bind,Bool.false_eq_true,if_false]
    rfl

def shifted {e : Option ℝ} {c : ℝ} (h : e = some c) (a : Rows α p) :=
  select (fun x => Value.add (some x) e) c (fun x => Known.add (rfl : some x = some x) h) a

def origin (a : Rows α p) :=
  select some 0 (fun x => congrArg some (add_zero x).symm) a

private def finite (k : ℕ → Rows α true) (n : ℕ) : Rows α true where
  value x := rangeRows (fun i => (k i).value x) n
  total x f := by
    induction n with
    | zero => exact ⟨0,rfl⟩
    | succ n ih =>
      cases n with
      | zero => exact (k 0).total x f
      | succ n =>
        obtain ⟨a,ha⟩ := ih
        obtain ⟨b,hb⟩ := (k (n+1)).total x f
        exact ⟨_, (integrate_addValue _ _ _).trans (Known.add
          ((integrate_scaleValue _ _ _).trans (Known.mul rfl ha)) hb)⟩
  away _ f := by
    induction n with
    | zero => exact ⟨[],fun _ _ => rfl⟩
    | succ n ih =>
      cases n with
      | zero => exact (k 0).away rfl f
      | succ n =>
        obtain ⟨s,hs⟩ := ih
        obtain ⟨t,ht⟩ := (k (n+1)).away rfl f
        refine ⟨s ++ t, fun x hx => ?_⟩
        have ha := hs x (fun u hu => hx u (List.mem_append_left _ hu))
        have hb := ht x (fun u hu => hx u (List.mem_append_right _ hu))
        unfold test at *
        rw [rangeRows,integrate_addValue,integrate_scaleValue,ha,hb]
        simp [Value.add,Value.mul]

def range {e : Option ℕ} {n : ℕ} (h : e = some n) (k : ℕ → Rows α true) : Rows α true where
  value x := rangeValue e (some fun i => (k i).value x)
  total x f := h.symm ▸ (finite k n).total x f
  away := by subst e; exact (finite k n).away

def integral (k : Rows α true) : Null α where
  value := integralValue (some k.value)
  silent f := by
    obtain ⟨s,hs⟩ := k.away rfl f
    change partialIntegral MeasureTheory.volume (fun x => integrate ((k.value x).getD .invalid)
      (fun y => some (f y))) = some 0
    simp only [integrate_getD]
    exact NullSupportCertificate.integrate (probes := []) (points := s) ⟨fun _ x => k.total x f,fun _ => hs⟩

def realIntegral (k : Rows ℝ true) : Null ℝ :=
  ⟨GraphFibre.realIntegralValue (some k.value),fun f =>
    (GraphFibre.realIntegralRows_total _ f).trans ((integral k).silent f)⟩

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

def draw (a : Density p) (k : Rows α q) (h : (q || p) = true) : Null α where
  value := bindValue a.value (some k.value)
  silent f := by
    let s := scaled a.w k a.vanish
    let t : Rows α true := ⟨s.value, s.total, fun _ => s.away h⟩
    have hh : t.value = (scaled a.w k a.vanish).value := rfl
    have proof := (integral t).silent f
    change test (integralValue (some t.value)) f = _ at proof
    rw [hh] at proof
    exact proof

def realDraw (a : Density p) (k : Rows ℝ q) (h : (q || p) = true) : Null ℝ :=
  ⟨GraphFibre.realBindValue a.value (some k.value),fun f =>
    (GraphFibre.realBind_total _ _ f).trans ((draw a k h).silent f)⟩

def vanish (a : Density true) : Null ℝ where
  value := a.value
  silent f := by
    change partialIntegral MeasureTheory.volume (fun x => Value.mul (a.w x).eval (some (f x))) = some 0
    simp only [a.vanish rfl, Value.mul, Option.some_bind, zero_mul, partialIntegral_zero]


/-- Prune under sums and scales only. This is a relation on observations,
not equality of presentations usable in arbitrary continuations. -/
structure Pruning (α : Type) where
  input : Option (D α)
  output : Option (D α)
  tests : TotalEq input output

def keep (a : Arg (D α)) : Pruning α := ⟨a.eval, a.eval, fun _ => rfl⟩

def drop (a : Null α) : Pruning α := ⟨a.value, zeroValue, a.silent⟩

def sum (a b : Pruning α) : Pruning α where
  input := addValue a.input b.input
  output := addValue a.output b.output
  tests f := by
    rw [integrate_addValue,integrate_addValue,a.tests f,b.tests f]

theorem scale_tests {a b : Option (D α)} (w : Option ℝ) (h : TotalEq a b) :
    TotalEq (scaleValue w a) (scaleValue w b) := by
  intro f
  rw [integrate_scaleValue,integrate_scaleValue,h f]

def times (w : Arg ℝ) (a : Pruning α) : Pruning α :=
  ⟨scaleValue w.eval a.input, scaleValue w.eval a.output,scale_tests w.eval a.tests⟩

variable {a b c : Option (D α)} {f : α → ℝ} {x : ℝ}

theorem evaluate (r : Pruning α) (h : r.output = b) (e : a = r.input) : TotalEq a b :=
  e.symm ▸ h ▸ r.tests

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
#qsym_check_axioms normalized
#qsym_check_axioms mean
#qsym_check_axioms moment
#qsym_check_axioms failureMass
#qsym_check_axioms failureShare

end QSym.Distribution.NullRows
