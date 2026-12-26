import QSym.ParametricMoment
import QSym.Numeric

/-! Exact casts of a failure indicator and either subtraction order
give the same observation. Keep that fact separate from the integrals. -/
noncomputable section
namespace QSym.Distribution.Parametric.Moment
open Functions

def indicator (nat : Bool) (g : Option Bool) : Option ℝ :=
  if nat then castQR.apply (castZQ.apply (castNZ.apply (Value.mask g (some 1))))
  else Value.mask g (some ((1 : ℤ) : ℝ))

private theorem indicator_eq (nat : Bool) (g : Option Bool) :
    indicator nat g = Value.mask g (some (1:ℝ)) := by
  cases g with
  | none => cases nat <;> rfl
  | some h => cases nat <;> cases h <;>
      norm_num [indicator,castNZ,castZQ,castQR,Function1.apply,Value.mask]

def readError (nat : Bool) (d : D (D ℝ)) : Option ℝ :=
  massValue (weightValue (some fun v =>
    indicator nat (Value.not (Value.nonzero (massValue (some v))))) (some d))

def readMean (nat swap castTest : Bool) (p : D (D (D ℝ))) : Option (D (D ℝ)) :=
  Binding.conditionalValue (Value.not (Value.nonzero (massValue (some p)))) (some (.dirac .zero))
  (bindValue (some p) (some fun d =>
    let err := readError nat d
    let neg := some ((-1 : ℤ) : ℝ)
    let offset := if castTest then castQR.apply (castZQ.apply (some (-1))) else neg
    let test := if swap then Value.add offset err else Value.add err offset
    Binding.guardValue (Binding.definedValue err)
    (Binding.conditionalValue (Value.nonzero test)
      (diracValue (diracValue (Value.mul (first d)
        (Value.inv (Value.add (some ((1:ℤ):ℝ)) (Value.mul neg err))))))
      (some (.dirac .zero)))))

theorem readMean_eq (nat swap castTest : Bool) : readMean nat swap castTest = expect := by
  have he : readError nat = error := by
    funext d
    simp only [readError, error, indicator_eq]
  have hn : (if castTest then castQR.apply (castZQ.apply (some (-1))) else some ((-1:ℤ):ℝ)) =
      some ((-1:ℤ):ℝ) := by
    cases castTest <;> norm_num [castQR,castZQ,Function1.apply]
  have ht (v : Option ℝ) :
      (if swap then Value.add (some ((-1:ℤ):ℝ)) v else Value.add v (some ((-1:ℤ):ℝ))) =
        Value.add v (castQR.apply (castZQ.apply (some (-1)))) := by
    cases swap <;> cases v <;>
      norm_num [Value.add,castQR,castZQ,Function1.apply,add_comm]
  funext p
  simp only [readMean, he, hn, ht, expect]
  simp only [Int.cast_neg, Int.cast_one]

private def cover (k x : ℝ) :=
  Value.or (Value.and (Value.le (some ((0:ℤ):ℝ)) (some x))
    (Value.le (some ((1:ℤ):ℝ)) (some k))) (Value.lt (some ((0:ℤ):ℝ)) (some x))

private def power (k x : ℝ) :=
  powerR.apply (some x) (Value.add (some ((-1:ℤ):ℝ)) (some k))

private def kernel (k : ℝ) (c : Option ℝ) (x : ℝ) :=
  Value.mul (power k x) (expR.apply (Value.mul (some x) c))

private def normalized (k : ℝ) (c : Option ℝ) (x : ℝ) :=
  Value.mask (cover k x) (Value.mask (Value.nonzero (some k))
    (Value.mul (kernel k c x) (Value.inv (massValue (law fun y =>
      Value.mask (cover k y) (kernel k c y))))))

-- Literal constants in a checked leaf are integer embeddings.
def readLaw (f : ℝ → Option ℝ) (z : Option ℝ) : Option (D (D (D (D ℝ)))) :=
  let m := massValue (law f)
  let total := Value.add m z
  let atom := scaleValue z (some (.dirac (.dirac ((0:ℤ):ℝ))))
  let continuous := bindValue (law f) (some fun x => some (.dirac (.dirac x)))
  Binding.guardValue (Binding.definedValue m)
    (Binding.conditionalValue (Value.nonzero total)
      (diracValue (diracValue (scaleValue (Value.inv total) (addValue continuous atom))))
      (some (.dirac .zero)))

theorem readLaw_eq (f : ℝ → Option ℝ) (z : Option ℝ) : readLaw f z = infer f z := by
  simp only [readLaw, Int.cast_zero, infer]

def observeRay (k : ℝ) (c : Option ℝ) (nat swap castTest : Bool) :=
  bindValue (Binding.conditionalValue (Value.le (some ((0:ℤ):ℝ)) (some k))
    (readLaw (normalized k c) (indicator true (Value.not (Value.nonzero (some k)))))
    (some (.dirac .zero))) (some (readMean nat swap castTest))

private theorem axisCover (k x : ℝ) : cover k x = some (decide (covered k x)) := by
  simp only [cover, Int.cast_zero, Int.cast_one]
  exact coverEq rfl

private theorem kernel_eq {k x : ℝ} (b : ℝ)
    (h : 0 < x ∨ x = 0 ∧ 0 ≤ k-1) :
    kernel k (some (-b)) x = some (ray k b x) := by
  unfold kernel power
  rw [exponent h (by norm_num [Value.add]; ring)]
  simp [ray, Value.mul, expR, Function1.apply, mul_comm]

private theorem normalized_eq (k b : ℝ) (hk : 0 ≤ k) (hb : 0 < b) (x : ℝ) :
    normalized k (some (-b)) x = some (target k b x) := by
  unfold normalized
  refine onSupport (axisCover k x) (by intro h; simp only [target,pdf,cut,if_neg h,zero_mul,ite_self]) ?_
  intro hx
  rcases hk.eq_or_lt with h|h
  · simp [← h,Value.mask,Value.nonzero,target]
  have hm : ∀ y, Value.mask (cover k y) (kernel k (some (-b)) y) = some (cut k b y) := by
    intro y
    refine onSupport (axisCover k y) (by intro hn; simp [cut,hn]) ?_
    intro hy
    simpa only [cut,if_pos (inCover hy)] using kernel_eq b hy
  unfold law
  rw [rawMass h hb hm, kernel_eq b hx]
  have pos := mul_pos (Real.rpow_pos_of_pos hb (-k)) (Real.Gamma_pos_of_pos h)
  simp [target,h.ne',pdf,cut,inCover hx, Value.mask,Value.nonzero,Value.mul,Value.inv,pos.ne']

theorem observed (k : ℝ) (b m : ℚ) (nat swap castTest : Bool) (hb : decide (0 < b) = true)
    (hm : m = b⁻¹) (c : Option ℝ) (hc : c = some ((-b : ℚ) : ℝ)) :
    Observed (if 0 ≤ k then 0 else 1) (if 0 ≤ k then k * m else 0)
      (if 0 ≤ k then (fun t => if k * m ≤ t then 1 else 0) else (fun _ => 0))
      (observeRay k c nat swap castTest)
      (if 0 ≤ k then some (.dirac (k * m)) else zeroValue) := by
  unfold observeRay
  rw [readMean_eq, readLaw_eq, hc, Rat.cast_neg]
  refine guarded k b (k * m) (0 ≤ k) ?_ id ?_ ?_ ?_ ?_
  · simp [Value.le]
  · intro _; exact_mod_cast of_decide_eq_true hb
  · simp [hm, div_eq_mul_inv]
  · intro _; rw [indicator_eq]; by_cases h : k = 0 <;> simp [Value.nonzero,Value.not,Value.mask,h]
  · intro hk; exact normalized_eq k _ hk (by exact_mod_cast of_decide_eq_true hb)

-- Rebase the unit-rate power kernel by an arbitrary positive scale.
-- The normalization changes by a power of the scale. No cancellation is
-- made until the guard and the strictly positive shape are available.
private def rescaled (k s : ℝ) (rate : ℚ) (x : ℝ) :=
  let a := some ((rate:ℝ)*k)
  let eligible (y : ℝ) := Value.or (Value.and (Value.le (some ((0:ℤ):ℝ)) (some y))
    (Value.le (some s) (some k))) (Value.lt (some ((0:ℤ):ℝ)) (some y))
  let powAt (y : ℝ) := powerR.apply (some y) (Value.add (some ((-1:ℤ):ℝ)) a)
  let unit := law fun y => Value.mask (eligible y) (Value.mul (powAt y)
    (expR.apply (Value.mul (some y) (some ((-1:ℤ):ℝ)))))
  Value.mask (eligible x) (Value.mask (Value.nonzero (some k))
    (Value.mul (Value.mul (Value.mul (powAt x) (Value.inv (massValue unit)))
      (Value.inv (powerR.apply (some s) a)))
      (expR.apply (Value.mul (some x) (some ((-rate : ℚ) : ℝ))))))

private theorem rescaled_eq (k s : ℝ) (q : ℚ) (hs : 0 < s)
    (hq : (q : ℝ) = s⁻¹) (hk : 0 ≤ k) (x : ℝ) :
    rescaled k s q x = some (target (q*k) q x) := by
  let a : ℝ := (q:ℝ)*k
  have hq' : (0:ℝ) < q := hq.symm ▸ inv_pos.mpr hs
  have scale : s ≤ k ↔ 1 ≤ a := by
    dsimp [a]; rw [hq,inv_mul_eq_div,le_div_iff₀ hs,one_mul]
  have he (y : ℝ) :
      Value.or (Value.and (Value.le (some ((0:ℤ):ℝ)) (some y))
        (Value.le (some s) (some k))) (Value.lt (some ((0:ℤ):ℝ)) (some y)) =
      some (decide (covered a y)) := by
    simp only [Int.cast_zero]
    apply coverEq
    simp [Value.le,scale]
  unfold rescaled
  dsimp only
  change _ = some (target a q x)
  refine onSupport (he x) (by intro h; simp only [target,pdf,cut,if_neg h,zero_mul,ite_self]) ?_
  intro hx
  rcases hk.eq_or_lt with h|h
  · simp [a,← h,Value.mask,Value.nonzero,target]
  have ha : 0 < a := mul_pos hq' h
  unfold law
  rw [rawMass ha (show (0:ℝ) < 1 from one_pos)]
  · rw [exponent hx (by norm_num [Value.add,a]; ring)]
    have hp := Real.Gamma_pos_of_pos ha
    have hpow := Real.rpow_pos_of_pos hs a
    have factor : (q:ℝ) ^ (-a) = s ^ a := by
      rw [hq, Real.inv_rpow hs.le, Real.rpow_neg hs.le, inv_inv]
    change _ = some (target a _ _)
    simp [Value.mul, Value.nonzero,h.ne', Value.inv, Value.mask, expR, powerR,
      Function1.apply, Function2.apply, Rat.cast_neg, hs, hpow.ne', hp.ne', target,
      ha.ne', pdf, cut, inCover hx, ray, factor, show (q:ℝ)*k = a from rfl]
    ring_nf
  intro y
  refine onSupport (he y) (by intro hn; simp [cut,hn]) ?_
  intro hy
  simpa only [kernel, power, cut, if_pos (inCover hy), Int.cast_neg, Int.cast_one]
    using kernel_eq 1 hy

private def integralInput (k : ℝ) :=
  Value.and (Value.le (some ((0:ℤ):ℝ)) (some k))
    (Value.not (Value.nonzero (Value.add (some k)
      (castQR.apply (castZQ.apply (mulZ.apply (some (-1)) (floorR.apply (some k))))))))

theorem integral_eq (k : ℝ) : integralInput k = some (decide (0 ≤ k ∧ k = ⌊k⌋)) := by
  by_cases h : 0 ≤ k <;>
    norm_num [integralInput,Value.le, Value.and, Value.not,Value.nonzero,Value.add,floorR,
       castQR,castZQ,mulZ,Function1.apply,Function2.apply,h,← sub_eq_add_neg]
  simp only [Int.fract,sub_eq_zero]

def observeScale (k : ℝ) (s : ℤ) (q : ℚ) (nat swap castTest : Bool) :=
  bindValue (Binding.conditionalValue (integralInput k)
    (readLaw (rescaled k s q) (indicator true (Value.not (Value.nonzero (some k)))))
    (some (.dirac .zero))) (some (readMean nat swap castTest))

theorem scaled (k : ℝ) (s : ℤ) (q : ℚ) (nat swap castTest : Bool)
    (hs : decide (0 < s) = true) (hq : q = (s:ℚ)⁻¹) :
    Observed (if 0 ≤ k ∧ k = ⌊k⌋ then 0 else 1) (if 0 ≤ k ∧ k = ⌊k⌋ then k else 0)
      (if 0 ≤ k ∧ k = ⌊k⌋ then (fun t => if k ≤ t then 1 else 0) else (fun _ => 0))
      (observeScale k s q nat swap castTest)
      (if 0 ≤ k ∧ k = ⌊k⌋ then some (.dirac k) else zeroValue) := by
  have h : (0:ℝ) < s := by exact_mod_cast of_decide_eq_true hs
  have r : (q:ℝ) = (s:ℝ)⁻¹ := by simp [hq]
  have hr : (0:ℝ) < q := by rw [r]; exact inv_pos.mpr h
  unfold observeScale
  rw [readMean_eq, readLaw_eq]
  refine guarded (q*k) q k (0 ≤ k ∧ k = ⌊k⌋) (integral_eq k)
    (fun hg => mul_nonneg hr.le hg.1) (fun _ => hr) ?_ ?_ ?_
  · exact (mul_div_cancel_left₀ k hr.ne').symm
  · intro hg; rw [indicator_eq]; by_cases hz : k = 0 <;>
      simp [Value.nonzero,Value.not,Value.mask,hz,hr.ne']
  · intro hg; exact rescaled_eq k _ q h r hg.1

#qsym_check_axioms readMean_eq
#qsym_check_axioms observed
#qsym_check_axioms scaled
end QSym.Distribution.Parametric.Moment
