import QSym.SampleTrace

/-! A finite prefix of independent discrete draws.
The continuation may reweight every outcome by the same (nonzero)
likelihood. Do not expand the Cartesian product when proving the law. -/
noncomputable section
namespace QSym.Distribution.ChoiceProduct
open SampleTrace
variable {α β γ : Type}

private theorem pairing {d : Option (D α)} {k : α → Option (D β)} (f : β → Option ℝ) :
    run (bindValue d (some k)) f = run d (fun x => run (k x) f) :=
  step rfl

private theorem run_add {d e : Option (D α)} (f : α → Option ℝ) :
    run (addValue d e) f = Value.add (run d f) (run e f) := integrate_addValue _ _ _

private theorem run_scale {d : Option (D α)} {r : Option ℝ} (f : α → Option ℝ) :
    run (scaleValue r d) f = Value.mul r (run d f) := integrate_scaleValue _ _ _

/-- A finite source evaluated on constants and on two probes related by
a scalar. The probes may be partial, including at a zero-weight point. -/
structure Factor (d e : Option (D α)) (p : ℝ) : Prop where
  constant : ∀ x : ℝ, run e (fun _ => some x) = some (p*x)
  compare : ∀ (f g : α → Option ℝ) (w : ℝ),
    (∀ x, f x = Value.mul (some w) (g x)) →
      run d f = Value.mul (some w) (run e g)

variable {d d' e e' : Option (D α)} {p p' : ℝ}

theorem point (x : α) {u : Option α} (h : u = some x) :
    Factor (diracValue u) (diracValue (some x)) 1 := by
  subst u
  exact ⟨fun _ => congrArg some (one_mul _).symm, fun f g w k => k x⟩

theorem scale {u : Option ℝ} (a : ℝ) (ha : u = some a)
    (h : Factor d e p) : Factor (scaleValue u d) (scaleValue (some a) e) (a*p) := by
  subst u
  constructor
  · intro x
    rw [run_scale, h.constant]
    simp [Value.mul, mul_assoc]
  · intro f g w k
    rw [run_scale, run_scale, h.compare f g w k]
    cases run e g <;> simp [Value.mul,mul_left_comm]

theorem add (h : Factor d e p) (k : Factor d' e' p') :
    Factor (addValue d d') (addValue e e') (p+p') := by
  constructor
  · intro x
    rw [run_add, h.constant, k.constant]
    simp [Value.add, add_mul]
  · intro f g w hf
    rw [run_add, run_add, h.compare f g w hf, k.compare f g w hf]
    cases run e g <;> cases run e' g <;> simp [Value.add,Value.mul,mul_add]

/-- Agreement of the source and the displayed product up to its evidence. -/
structure Read (m q : Option (D β)) (w : ℝ) : Prop where
  unit : massValue q = some 1
  read : ∀ f, run m f = Value.mul (some w) (run q f)

variable {m q : Option (D β)} {w : ℝ}

theorem Factor.unit (h : Factor d e p) (hp : p = 1) : Factor d e 1 := hp ▸ h

theorem sample {k u : α → Option (D β)}
    (h : Factor d e 1) (hk : ∀ x, Read (k x) (u x) w) :
    Read (bindValue d (some k)) (bindValue e (some u)) w := by
  constructor
  · change run _ (fun _ => some 1) = some 1
    rw [pairing]
    simp_rw [show ∀ x, run (u x) (fun _ => some 1) = some 1 from fun x => (hk x).unit]
    simpa using h.constant 1
  · intro f
    rw [pairing, pairing]
    exact h.compare _ _ w (fun x => (hk x).read f)

theorem terminal (x : β) {v : Option β} (h : v = some x) :
    Read (diracValue v) (diracValue (some x)) 1 := by
  subst v
  refine ⟨rfl, fun f => ?_⟩
  change f x = Value.mul (some 1) (f x)
  cases f x <;> simp [Value.mul]

theorem likelihood (a : ℝ) {x : Option ℝ} (hx : x = some a) (h : Read m q w) :
    Read (scaleValue x m) q (a*w) := by
  subst x
  refine ⟨h.unit, fun f => ?_⟩
  rw [run_scale, h.read]
  cases run q f <;> simp [Value.mul,mul_assoc]

theorem Read.change {v : ℝ} (h : Read m q w) (e : w = v) : Read m q v := e ▸ h

theorem Read.mass (h : Read m q w) : massValue m = some w := by
  have t := h.read (fun _ => some 1)
  rw [show run q (fun _ => some 1) = some 1 from h.unit] at t
  simpa [Value.mul] using t

theorem Read.raw (h : Read m q w) : TotalEq m (scaleValue (some w) q) :=
  fun f => (h.read (fun x => some (f x))).trans (run_scale _).symm

theorem Read.normalized (h : Read m q w) (hw : 0 < w) : Normalized m q := by
  refine ⟨w, hw, h.mass, fun f => ?_⟩
  change run _ (fun x => some (f x)) = run _ (fun x => some (f x))
  rw [run_scale, h.read]
  cases run q (fun x => some (f x)) <;> simp [Value.mul, ← mul_assoc, hw.ne']

def Moment (d : Option (D α)) (f : α → ℝ) (v : ℝ) : Prop :=
  run d (fun x => some (f x)) = some v

theorem Read.rawMoment (h : Read m q w) {f : β → ℝ} {v a : ℝ} (z : Moment q f v) (e : w*v = a) :
    RawIntegral m f a := by
  subst a
  exact (h.read (fun x => some (f x))).trans (congrArg (Value.mul (some w)) z)

theorem Read.mean (h : Read m q w) (hw : 0 < w) {f : β → ℝ} {v : ℝ} (z : Moment q f v) :
    ConditionalMean m f v :=
  ⟨w, hw, h.mass, h.rawMoment z rfl⟩

theorem Factor.constantValue (h : Factor d e 1) : ∀ x : ℝ, run e (fun _ => some x) = some x :=
  fun x => (h.constant x).trans (congrArg some (one_mul x))

theorem ignore {k : α → Option (D γ)} {f : γ → ℝ} {v : ℝ}
    (h : ∀ x : ℝ, run e (fun _ => some x) = some x) (hk : ∀ x, Moment (k x) f v) : Moment (bindValue e (some k)) f v := by
  unfold Moment at *
  rw [pairing]
  simp_rw [hk]
  exact h v

theorem select {k : α → Option (D γ)} {f : γ → ℝ} {v : ℝ} (g : α → ℝ)
    (h : Moment d g v) (hk : ∀ x, Moment (k x) f (g x)) : Moment (bindValue d (some k)) f v := by
  unfold Moment at *
  rw [pairing]
  simp_rw [hk]
  exact h

theorem Moment.add {f : α → ℝ} (h : Moment d f p) (k : Moment e f p') :
    Moment (addValue d e) f (p+p') := by
  unfold Moment at *
  rw [run_add,h,k]
  rfl

theorem Moment.scale (a : ℝ) {f : α → ℝ} (h : Moment d f p) :
    Moment (scaleValue (some a) d) f (a*p) := by
  unfold Moment at *
  rw [run_scale,h]
  rfl

theorem Moment.atom {x : α} {f : α → ℝ} (p : ℝ) (h : f x = p) :
    Moment (diracValue (some x)) f p :=
  congrArg some h

theorem Moment.change {f : α → ℝ} (h : Moment d f p) (e : p = p') :
    Moment d f p' := e ▸ h

end QSym.Distribution.ChoiceProduct
