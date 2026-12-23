import QSym.Parametric
import QSym.DistributionInterval
import Mathlib.MeasureTheory.Integral.Gamma

/-! A normalized positive-ray power with exponential decay and the
degenerate zero-shape atom. Pointwise definedness is required, even at
the endpoint, before passing to an almost everywhere equality. -/
noncomputable section
namespace QSym.Distribution.Parametric.Moment
open MeasureTheory Set

def ray (a b x : ℝ) := x^(a-1) * Real.exp (-b*x)
def covered (a x : ℝ) : Prop := 0 ≤ x ∧ 1 ≤ a ∨ 0 < x
instance (a x : ℝ) : Decidable (covered a x) := by unfold covered; infer_instance
def cut (a b x : ℝ) := if covered a x then ray a b x else 0

private theorem gamma {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ x in Ioi (0:ℝ), ray a b x = b ^ (-a) * Real.Gamma a := by
  simpa [ray] using integral_rpow_mul_exp_neg_mul_rpow (p:=1) (q:=a-1) one_pos (by linarith) hb

private theorem value {a b m : ℝ} (ha : 0 < a) (hb : 0 < b) (hm : 0 ≤ m) :
    partialIntegral volume (fun x => some (cut a b x * x ^ m)) =
      some (b ^ (-(a+m)) * Real.Gamma (a+m)) := by
  have ha' := add_pos_of_pos_of_nonneg ha hm
  have eq := gamma ha' hb
  have hi : IntegrableOn (ray (a+m) b) (Ioi 0) := by
    by_contra hn
    exact (mul_pos (Real.rpow_pos_of_pos hb _) (Real.Gamma_pos_of_pos ha')).ne'
      (eq.symm.trans (integral_undef hn))
  let strict := decide (a < 1)
  let t := fun x : ℝ => some (cut a b x * x ^ m)
  have edge (x : ℝ) : (if strict = true then 0 < x else 0 ≤ x) ↔ covered a x := by
    by_cases h : a < 1
    · simp [strict,h,covered,not_le.mpr h]
    · simp [strict,h,covered,le_of_not_gt h]; exact fun hx => hx.le
  have valid (x : ℝ) (hx : if strict = true then 0 < x else 0 ≤ x) : t x = some (ray (a+m) b x) := by
    have h := (edge x).mp hx
    simp only [t,cut,if_pos h,ray,Option.some.injEq]
    rw [show a + m - 1 = a - 1 + m by ring]
    rcases h with ⟨hx,h⟩|hx
    · rw [Real.rpow_add_of_nonneg hx (sub_nonneg.mpr h) hm]; ring
    · rw [Real.rpow_add hx]; ring
  have ht : (fun x => Value.mask (StepSource.compare strict (some 0) (some x)) (t x)) = t := by
    funext x
    have hd : StepSource.compare strict (some 0) (some x) =
        some (decide (if strict then (0:ℝ) < x else 0 ≤ x)) := by
      cases strict <;> simp [StepSource.compare, Value.lt, Value.le]
    rw [hd]
    by_cases h : if strict = true then 0 < x else 0 ≤ x
    · simp [h, Value.mask]
    · simp [h, Value.mask, t,cut,mt (edge x).mpr h]
  have hv := (StepSource.above_observation_value strict 0 valid).1 hi
  rw [ht,eq] at hv
  exact hv

theorem mass {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    massValue (weightValue (some (fun x => some (cut a b x))) lebesgueValue) =
      some (b ^ (-a) * Real.Gamma a) := by
  simpa [massValue,weightValue,weight,lebesgueValue,densityValue,integrate,Value.mul] using
    value ha hb (m:=0) le_rfl

def pdf (a b x : ℝ) := cut a b x * (b ^ (-a) * Real.Gamma a)⁻¹

private theorem moments {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (partialIntegral volume (fun x => some (pdf a b x)) = some 1) ∧
    partialIntegral volume (fun x => some (pdf a b x * x)) = some (a/b) := by
  have hp := mul_pos (Real.rpow_pos_of_pos hb (-a)) (Real.Gamma_pos_of_pos ha)
  have scale (m : ℝ) (hm : 0 ≤ m) :
      partialIntegral volume (fun x => some (pdf a b x * x ^ m)) =
        some ((b ^ (-(a+m)) * Real.Gamma (a+m)) * (b ^ (-a) * Real.Gamma a)⁻¹) := by
    let f := fun x => cut a b x * x ^ m
    have hv : partialIntegral volume (fun x => some (f x)) = _ := value ha hb hm
    have hi : Integrable f := by
      have t := (partialIntegral_defined_iff volume (fun x => some (f x))).mp ⟨_, hv⟩
      simpa using t.2
    rw [partialIntegral_valid volume _ (fun x => ⟨_, rfl⟩) (by simpa using hi)] at hv
    simp only [Option.getD_some,Option.some.injEq] at hv
    simp only [pdf,mul_right_comm (cut a b _)]
    rw [partialIntegral_valid volume _ (fun x => ⟨_,rfl⟩) (by simpa [f] using hi.mul_const ((b ^ (-a) * Real.Gamma a)⁻¹))]
    simp only [Option.getD_some,integral_mul_const,show (∫ x, cut a b x * x ^ m) = _ from hv]
  constructor
  · simpa only [add_zero, Real.rpow_zero, mul_one, mul_inv_cancel₀ hp.ne'] using scale 0 le_rfl
  · have hs := scale 1 zero_le_one
    rw [show -(a+1) = -a + (-1) by ring, Real.rpow_add hb,Real.rpow_neg_one,
      Real.Gamma_add_one ha.ne', show b ^ (-a)*b⁻¹*(a*Real.Gamma a) = (a/b)*(b ^ (-a)*Real.Gamma a) by ring,
      mul_assoc, mul_inv_cancel₀ hp.ne'] at hs
    simpa using hs

def law (f : ℝ → Option ℝ) := weightValue (some f) lebesgueValue

def infer (f : ℝ → Option ℝ) (z : Option ℝ) : Option (D (D (D (D ℝ)))) :=
  let m := massValue (law f)
  let total := Value.add m z
  let atom := scaleValue z (some (.dirac (.dirac (0:ℝ))))
  let continuous := bindValue (law f) (some fun x => some (.dirac (.dirac x)))
  Binding.guardValue (Binding.definedValue m)
    (Binding.conditionalValue (Value.nonzero total)
      (diracValue (diracValue (scaleValue (Value.inv total) (addValue continuous atom))))
      (some (.dirac .zero)))

def error (p : D (D ℝ)) : Option ℝ :=
  massValue (weightValue (some fun v => Value.mask (Value.not (Value.nonzero (massValue (some v)))) (some (1:ℝ))) (some p))

def first (p : D (D ℝ)) : Option ℝ :=
  massValue (weightValue (some fun v => massValue (weightValue (some some) (some v))) (some p))

def expect (p : D (D (D ℝ))) : Option (D (D ℝ)) :=
  Binding.conditionalValue (Value.not (Value.nonzero (massValue (some p)))) (some (.dirac .zero))
  (bindValue (some p) (some fun d =>
    Binding.guardValue (Binding.definedValue (error d))
    (Binding.conditionalValue (Value.nonzero (Value.add (error d) (Functions.castQR.apply
      (Functions.castZQ.apply (some (-1))))))
      (diracValue (diracValue (Value.mul (first d)
        (Value.inv (Value.add (some 1) (Value.mul (some (-1)) (error d)))))))
      (some (.dirac .zero)))))

theorem expectPoint {d : D (D ℝ)} {m : ℝ} (he : error d = some 0) (hm : first d = some m) :
    expect (.dirac d) = some (.dirac (.dirac m)) := by
  unfold expect
  rw [Parametric.marker]
  norm_num [he,hm,massValue,integrate,Binding.conditionalValue,Value.nonzero,Value.not,
    Binding.guardValue,Binding.definedValue,Value.mul,Value.inv,Value.add,diracValue,
    Functions.castQR,Functions.castZQ,Function1.apply]

private theorem atom (f : ℝ → ℝ) (z m : ℝ)
    (unit : partialIntegral volume (fun x => some (f x)) = some (1-z))
    (raw : partialIntegral volume (fun x => some (f x * x)) = some m) :
    bindValue (infer (fun x => some (f x)) (some z)) (some expect) =
      some (.dirac (.dirac m)) := by
  let d : D (D ℝ) := .scale 1 (.add
    (.integral (fun x => .scale (f x) (.dirac (.dirac x))))
    (.scale z (.dirac (.dirac 0))))
  have norm : infer (fun x => some (f x)) (some z) = some (.dirac (.dirac d)) := by
    have hu : massValue (law (fun x => some (f x))) = some (1-z) := by
      simpa [law,massValue,weightValue,weight,lebesgueValue,densityValue,integrate,Value.mul] using unit
    unfold infer
    simp only [hu]
    simp [Value.add, Binding.guardValue,Binding.definedValue,Binding.conditionalValue,Value.nonzero,Value.inv,
      law,d,scaleValue,diracValue,addValue,bindValue,bind,weightValue,weight,lebesgueValue,densityValue,Value.mul]
  rw [norm,Parametric.marker]
  apply expectPoint
  · simp [d,error,weightValue,weight,massValue,integrate,Value.nonzero,Value.not,Value.mask,Value.mul,Value.add,
      scaleValue,addValue,partialIntegral,Value.Defined]
  · simp [d,first,weightValue,weight,massValue,integrate,Value.mul,Value.add,scaleValue,addValue,raw]

def target (a b : ℝ) (x : ℝ) := if a = 0 then 0 else pdf a b x

theorem guarded (a b m : ℝ) (good : Prop) [Decidable good] {f : ℝ → Option ℝ}
    {z : Option ℝ} {g : Option Bool}
    (guard : g = some (decide good)) (ha : good → 0 ≤ a) (hb : good → 0 < b)
    (hm : m = a / b) (hz : good → z = some (if a = 0 then 1 else 0))
    (hf : good → ∀ x, f x = some (target a b x)) :
    Observed (if good then 0 else 1) (if good then m else 0)
      (if good then (fun t => if m ≤ t then 1 else 0) else (fun _ => 0))
      (bindValue (Binding.conditionalValue g (infer f z) (some (.dirac .zero))) (some expect))
      (if good then some (.dirac m) else zeroValue) := by
  subst g m
  by_cases h : good
  · rw [if_pos h, if_pos h, if_pos h, if_pos h, decide_eq_true h,
        show Binding.conditionalValue (some true) (infer f z) (some (.dirac .zero)) = infer f z from rfl,
        hz h, funext (hf h)]
    apply Parametric.atom
    apply atom
    · rcases (ha h).eq_or_lt with hk|hk
      · simp [← hk,target,partialIntegral, Value.Defined]
      · simpa [target,hk.ne'] using (moments hk (hb h)).1
    · rcases (ha h).eq_or_lt with hk|hk
      · simp [← hk,target,partialIntegral, Value.Defined]
      · simpa [target,hk.ne'] using (moments hk (hb h)).2
  · rw [if_neg h, if_neg h, if_neg h, if_neg h, decide_eq_false h]
    apply reject
    change expect .zero = _
    simp [expect,massValue,integrate,Value.not,Value.nonzero,Binding.conditionalValue]

theorem rawMass {f : ℝ → Option ℝ} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (he : ∀ x, f x = some (cut a b x)) :
    massValue (weightValue (some f) lebesgueValue) = some (b ^ (-a) * Real.Gamma a) := by
  rw [funext he, mass ha hb]

theorem onSupport {a x : ℝ} {g : Option Bool} {v : Option ℝ} {t : ℝ}
    (cover : g = some (decide (covered a x))) (zero : ¬ covered a x → t = 0)
    (live : (0 < x ∨ x = 0 ∧ 0 ≤ a-1) → v = some t) :
    Value.mask g v = some t := by
  subst g
  by_cases h : covered a x
  · rw [decide_eq_true h]
    apply live
    unfold covered at h
    rcases h with ⟨hx,ha⟩|hx
    · exact hx.eq_or_lt.elim (fun e => Or.inr ⟨e.symm,by linarith⟩) Or.inl
    · exact Or.inl hx
  · rw [decide_eq_false h, zero h]
    rfl

theorem coverEq {a x : ℝ} {g : Option Bool} (h : g = some (decide (1 ≤ a))) :
    Value.or (Value.and (Value.le (some 0) (some x)) g) (Value.lt (some 0) (some x)) =
      some (decide (covered a x)) := by
  subst g
  by_cases hx : 0 ≤ x <;> by_cases ha : 1 ≤ a <;>
    simp [covered,Value.or,Value.and,Value.le,Value.lt,hx,ha]

theorem inCover {x a : ℝ} (hx : 0 < x ∨ x = 0 ∧ 0 ≤ a-1) : covered a x :=
  hx.elim Or.inr (fun h => Or.inl ⟨h.1.ge,by linarith [h.2]⟩)

theorem exponent {a x : ℝ} (hx : 0 < x ∨ x = 0 ∧ 0 ≤ a-1) {q : Option ℝ} (h : q = some (a-1)) :
    Functions.powerR.apply (some x) q = some (x ^ (a-1)) := by
  subst q
  simp only [Function2.apply,Functions.powerR,Option.some_bind]
  exact if_pos (hx.imp_right Or.inl)

/-- Solve the evidence and the two integrals once. The source supplies
its domain and its actual normalization rate, which can differ from
the rate in the continuous part. -/
macro "qsym_power_moment " k:term:max a:term:max b:term:max base:term:max m:term:max good:term:max :
    tactic => `(tactic| (
  simp only [Binding.Expr.evalDirect_eq, Convolution.eval_mul, Convolution.eval_add, Binding.Expr.eval,
    Binding.Env.cons, Expr.eval_productR, Expr.eval_sumR, Region.fold, Positive.repeat, Expr.eval,
    Int.cast_neg, Int.cast_one, Int.cast_zero]
  refine guarded $a $b $m $good ?_ ?_ ?_ ?_ ?_ ?_
  · by_cases p : 0 ≤ $k <;>
      norm_num [Value.le, Value.and, Value.not,Value.nonzero,Value.add,Functions.floorR,
        Functions.castQR, Functions.castZQ,Functions.mulZ,Function1.apply,Function2.apply,p,← sub_eq_add_neg] <;>
      simp only [Int.fract,sub_eq_zero]
  · intro h;linarith
  · intro h;norm_num
  · ring
  · intro hg
    by_cases h : $k = 0 <;>
      norm_num [Functions.castNZ,Functions.castZQ,Functions.castQR,Function1.apply,Value.mask,Value.nonzero,Value.not,h]
  intro hg x
  refine onSupport (a := $a) (x := x) ?_ (by intro h; simp only [target,pdf,cut,if_neg h,zero_mul,ite_self]) ?_
  · apply coverEq;norm_num [Value.le] <;> try constructor <;> intro <;> linarith
  intro hx
  have cx := inCover hx
  by_cases hz : $k = 0
  · simp [hz,target,Value.mask,Value.nonzero]
  have pos : 0 < $a := by
    have h' : 0 < $k := lt_of_le_of_ne (by linarith) (Ne.symm hz)
    linarith
  rw [rawMass pos (show (0:ℝ) < $base by norm_num)]
  · have hp := Real.Gamma_pos_of_pos pos
    have cp := Real.rpow_pos_of_pos (show (0:ℝ) < $base by norm_num) (- $a)
    rw [exponent hx (by norm_num [Value.add,Value.mul] <;> ring)]
    norm_num [target,pos.ne',pdf,cut,cx,ray,Value.nonzero,hz,Value.mul,Value.inv,Value.add,Value.mask,
      Function2.apply,Function1.apply,Functions.powerR,Functions.expR,cp.ne',hp.ne'] <;>
      simp (disch := positivity) only [one_div, Real.inv_rpow, Real.rpow_neg, inv_inv, mul_comm] <;> ring_nf <;> simp
  intro y
  refine onSupport (a := $a) (x := y) ?_ (by intro h; simp only [cut,if_neg h]) ?_
  · apply coverEq;norm_num [Value.le] <;> try constructor <;> intro <;> linarith
  intro hy
  have cy := inCover hy
  rw [exponent hy (by norm_num [Value.add,Value.mul] <;> ring)]
  norm_num [cut,cy,ray,Value.mul,Value.add,Function2.apply,Function1.apply,Functions.expR] <;> ring_nf <;> simp

))

#qsym_check_axioms mass
#qsym_check_axioms rawMass
#qsym_check_axioms guarded
end QSym.Distribution.Parametric.Moment
