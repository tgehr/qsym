import QSym.Nested
import QSym.DistributionBindObservation
import QSym.DistributionTestScale
import QSym.SummationFactor
import QSym.RawObservation

/-!
A constant continuation still evaluates its source. Recover the source's
mass with a reduction, and eliminate the bind only against total tests of
the result. In particular the argument is valid when the test vanishes.
-/
noncomputable section
namespace QSym.Distribution

theorem integrate_constant_defined (d : D α) (c : ℝ)
    (hd : Value.Defined (integrate d (fun _ => some 1))) :
    integrate d (fun _ => some c) = Value.mul (some c) (integrate d (fun _ => some 1)) := by
  induction d with
  | invalid | zero | dirac => simp [integrate, Value.mul]
  | density w v =>
    refine Eq.trans ?_ (partialIntegral_scale_defined MeasureTheory.volume c _ hd)
    apply congrArg (partialIntegral MeasureTheory.volume)
    funext x
    cases v x <;> cases w x <;> simp [Value.mul, mul_comm]
  | add a b ha hb =>
    change Value.Defined (Value.add (integrate a _) (integrate b _)) at hd
    have hx : Value.Defined (integrate a (fun _ => some 1)) ∧
        Value.Defined (integrate b (fun _ => some 1)) := by
      cases h : integrate a (fun _ => some 1) <;> cases g : integrate b (fun _ => some 1) <;>
        simp_all [Value.add, Value.Defined]
    simp only [integrate, ha hx.1, hb hx.2]
    cases integrate a (fun _ => some 1) <;> cases integrate b (fun _ => some 1) <;>
      simp [Value.add, Value.mul, mul_add]
  | scale r a ih =>
    have hx : Value.Defined (integrate a (fun _ => some 1)) := by
      cases h : integrate a (fun _ => some 1) <;> simp_all [integrate, Value.mul, Value.Defined]
    simp only [integrate, ih hx, Value.mul_left_comm (some r) (some c)]
  | integral k ih =>
    have h := (partialIntegral_defined_iff _ _).mp hd
    exact (congrArg (partialIntegral MeasureTheory.volume)
      (funext fun r => ih r (h.1 r))).trans (partialIntegral_scale_defined _ c _ hd)
  | sum k ih =>
    let g := fun i => integrate (k i) (fun _ => some 1)
    change Value.Defined (partialSum g) at hd
    have row (i : ℤ) : Value.Defined (g i) := by
      unfold partialSum at hd
      split at hd
      · rename_i h
        have hi := h.1 i
        cases e : g i <;> simp_all [Value.Defined]
      · simp [Value.Defined] at hd
    refine (congrArg partialSum (funext fun i => ih i (row i))).trans ?_
    have h : (Summation.value norm (some g)).isSome := by
      rw [← partialSum_eq_value]
      obtain ⟨m,hm⟩ := hd
      simp [hm]
    exact SummationLinearity.factor_known Value.mul rfl true (some c) g h

theorem constant_pairing (d : Option (D α)) (k : Option (D β)) (m : ℝ)
    (hm : massValue d = some m) (t : β → Option ℝ)
    (hk : Value.Defined (k.bind fun e => integrate e t)) :
    (bindValue d (some fun _ => k)).bind (fun e => integrate e t) =
      (scaleValue (some m) k).bind (fun e => integrate e t) := by
  obtain ⟨v,hv⟩ := hk
  cases d with
  | none => contradiction
  | some d =>
    change integrate d (fun _ => some 1) = some m at hm
    change (bind d (fun _ => k)).bind _ = _
    rw [integrate_bind]
    simp only [hv]
    rw [integrate_constant_defined d v ⟨m,hm⟩, hm]
    cases k with
    | none => contradiction
    | some k =>
      change integrate k _ = some v at hv
      change _ = Value.mul (some m) (integrate k _)
      rw [hv]
      simp [Value.mul, mul_comm]

theorem const_bind_eq (d : Option (D α)) (k : Option (D β)) (m : ℝ)
    (hm : massValue d = some m)
    (hk : ∀ t : β → ℝ, Value.Defined (k.bind fun e => integrate e (fun y => some (t y)))) :
    TotalEq (bindValue d (some fun _ => k)) (scaleValue (some m) k) :=
  fun t => constant_pairing d k m hm (fun y => some (t y)) (hk t)

theorem const_real_bind_eq (d : Option (D α)) (k : Option (D ℝ)) (m : ℝ)
    (hm : massValue d = some m)
    (hk : ∀ t : ℝ → ℝ, Value.Defined (k.bind fun e => integrate e (fun y => some (t y)))) :
    TotalEq (GraphFibre.realBindValue d (some fun _ => k)) (scaleValue (some m) k) :=
  fun t => (GraphFibre.realBind_total _ _ t).trans (constant_pairing d k m hm (fun y => some (t y)) (hk t))

theorem transfer_raw {a b c : Option (D α)} (h : TotalEq a b) (g : TotalEq b c) :
    TotalEq a c := fun t => (h t).trans (g t)

theorem transfer_normalized {a b c : Option (D α)} (h : TotalEq a b) (g : Normalized b c) :
    Normalized a c := by
  obtain ⟨m, hm, hm', e⟩ := g
  refine ⟨m, hm, h.mass.trans hm', fun t => Eq.trans ?_ (e t)⟩
  have ht := congrArg (Value.mul (some m⁻¹)) (h t)
  cases a <;> cases b <;> exact ht

/-- Success means test the contents of the returned marker. This test may
    be partial for arbitrary distributions. Establish its domain on the
    finite row before moving the constant kernel through the bind. -/
private theorem success_test (a : Option (D (D β))) (t : β → Option ℝ) :
    (bindValue a (some some)).bind (fun e => integrate e t) =
      a.bind (fun d => integrate d (fun e => integrate e t)) := by
  cases a with
  | none => rfl
  | some d => exact integrate_bind d some t

theorem const_success_eq (d : Option (D α)) (k : Option (D (D β))) (m : ℝ)
    (hm : massValue d = some m)
    (hk : ∀ t : β → ℝ, Value.Defined
      ((bindValue k (some some)).bind fun e => integrate e (fun y => some (t y)))) :
    TotalEq (bindValue (bindValue d (some fun _ => k)) (some some))
      (bindValue (scaleValue (some m) k) (some some)) := by
  intro t
  have domain := hk t
  rw [success_test] at domain
  rw [success_test, success_test]
  exact constant_pairing d k m hm _ domain

theorem transfer_mean {a b : Option (D α)} {score : α → ℝ} {v : ℝ}
    (h : TotalEq a b) (g : ConditionalMean b score v) : ConditionalMean a score v := by
  obtain ⟨m, pos, mass, moment⟩ := g
  exact ⟨m, pos, h.mass.trans mass, (h score).trans moment⟩

theorem transfer_integral {a b : Option (D α)} {score : α → ℝ} {v : ℝ}
    (h : TotalEq a b) (g : RawIntegral b score v) : RawIntegral a score v :=
  (h score).trans g

macro "qsym_constant " m:term:arg red:term:arg : tactic => `(tactic| (
  simp only [Binding.Expr.evalDirect_eq, Readable.bindRealD, Readable.bindD, Readable.lam,
    Readable.δ, Readable.fracR, Readable.nat, Readable.scalar, Readable.real, Readable.int,
    Readable.bool, Readable.rat, Readable.natR, Readable.intR, Readable.ratR,
    Readable.scaleD, Readable.scaleRatD, Readable.addD, Readable.zeroD, Readable.pair,
    Readable.vector, Readable.consV, Readable.nilV, Readable.unit, Binding.Expr.eval]
  first
    | refine transfer_mean (const_success_eq _ _ $m ?_ ?_) ?_
    | refine transfer_integral (const_success_eq _ _ $m ?_ ?_) ?_
    | refine transfer_normalized (const_real_bind_eq _ _ $m ?_ ?_) ?_
    | refine transfer_normalized (const_bind_eq _ _ $m ?_ ?_) ?_
    | refine transfer_raw (const_real_bind_eq _ _ $m ?_ ?_) ?_
    | refine transfer_raw (const_bind_eq _ _ $m ?_ ?_) ?_
  · refine Eq.trans $red ?_
    qsym_collect_pairing
  · intro t
    qsym_collect_casts
    first
    | exact ⟨_, rfl⟩
    | -- A closed atom can contain partial functions. Discharge their
      -- domains before extracting a witness for the total test.
      norm_num [Expr.eval, Region.fold, Positive.repeat, Expr.sumR, Expr.productR,
        Functions.logR, Functions.sqrtR, Functions.expR, Function1.apply] <;> exact ⟨_, rfl⟩
))


private theorem pointOfScale {β γ : Type} {d : Option (D β)} {x y : Option β} {m : ℝ}
    (key : β → γ) (pos : 0 < m)
    (hx : massValue (diracValue x) = some 1) (h : x.map key = y.map key)
    (eq : TotalEq d (scaleValue (some m) (diracValue x))) :
    ViewNormalized key d (diracValue y) ∧
    ViewEq key d (scaleValue (some m) (diracValue y)) := by
  cases x with
  | none => contradiction
  | some x =>
    cases y with
    | none => contradiction
    | some y =>
      have hxy : key x = key y := Option.some.inj h
      have same : ViewEq key d
          (scaleValue (some m) (diracValue (some y))) := by
        intro f
        refine (eq (fun t => f (key t))).trans ?_
        change some (m * f (key x)) = some (m * f (key y))
        rw [hxy]
      refine ⟨⟨m, pos, ?_, ?_⟩, same⟩
      · rw [eq.mass, mass_scaleValue, hx, Value.mul_one_right]
      · intro f
        have scale (a : Option (D β)) :
            ((scaleValue (some m⁻¹) a).bind fun e => lawView key e f) =
            Value.mul (some m⁻¹) (a.bind fun e => lawView key e f) := by cases a <;> rfl
        rw [scale, same f]
        change some (m⁻¹ * (m * f (key y))) = some (f (key y))
        rw [← mul_assoc, inv_mul_cancel₀ pos.ne', one_mul]

/-- Constant first-class results can be reported whenever the source has
known positive mass and the point is defined. The observer may replace its
value by any other one with the same view. No independence of the source's
own weights, or totality of a higher-order continuation, is assumed. -/
theorem constantPoint {α β γ : Type} {d : Option (D α)} {x y : Option β} {m : ℝ}
    (key : β → γ) (hm : massValue d = some m) (pos : 0 < m)
    (hx : massValue (diracValue x) = some 1) (h : x.map key = y.map key) :
    ViewNormalized key (bindValue d (some fun _ => diracValue x)) (diracValue y) ∧
    ViewEq key (bindValue d (some fun _ => diracValue x)) (scaleValue (some m) (diracValue y)) := by
  apply pointOfScale key pos hx h
  cases x with
  | none => contradiction
  | some x => exact const_bind_eq d (diracValue (some x)) m hm (fun f => ⟨f x, rfl⟩)

/-- Replacing a graph by its Lebesgue chart preserves all total tests. -/
theorem GraphFibre.realPushforward_total (p : Option (ℝ → Option Bool)) (v : Option (ℝ → Option ℝ)) :
    TotalEq (GraphFibre.realPushforwardOnValue p v) (pushforwardOnValue p v) := by
  intro t
  unfold GraphFibre.realPushforwardOnValue
  cases pushforwardOnValue p v with
  | none => rfl
  | some d => exact GraphFibre.coordinates_test d t

/-- A constant image of a parameter domain gives a point with the entire
mass of that domain. Pairing with a zero test is valid because the mass
has already been proved finite. -/
theorem constantPushforward {β γ : Type} {p : Option (ℝ → Option Bool)} {d : Option (D β)}
    {x y : Option β} {m : ℝ} (key : β → γ) (hm : massValue d = some m) (pos : 0 < m)
    (hx : massValue (diracValue x) = some 1) (h : x.map key = y.map key)
    (graph : TotalEq d (pushforwardOnValue p (some fun _ => x))) :
    ViewNormalized key d (diracValue y) ∧ ViewEq key d (scaleValue (some m) (diracValue y)) := by
  apply pointOfScale key pos hx h
  rw [graph.mass] at hm
  refine transfer_raw graph ?_
  intro f
  cases p with
  | none => contradiction
  | some p =>
    cases x with
    | none => contradiction
    | some x =>
      let d : D β := .density (fun t => Value.mask (p t) (some 1)) (fun _ => some x)
      change integrate d (fun _ => some 1) = some m at hm
      change integrate d (fun _ => some (f x)) = some (m * f x)
      rw [integrate_constant_defined d _ ⟨m, hm⟩, hm]
      simp [Value.mul, mul_comm]

end QSym.Distribution
