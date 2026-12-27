import QSym.ReciprocalInterval

/-! The likelihood of a projected conditional draw and the subsequent
intersection with a bounded prior are independent steps. Outside the prior
even a zero weight must multiply a defined score. -/
noncomputable section
namespace QSym.Distribution.IntervalPosterior
open Set ReciprocalInterval

theorem weight (t u v w : ℝ) {l h d : Option ℝ}
    (hl : l = some u) (hh : h = some v) (hd : d = some w)
    (he : v - u = w) (hw : w ≠ 0) :
    Value.mask (Value.and (Value.le l (some t)) (Value.le (some t) h)) (Value.inv d) =
      some (Uniform.pdf u v t) := by
  subst l h d w
  by_cases h₁ : u ≤ t <;> by_cases h₂ : t ≤ v <;>
    simp [Value.mask, Value.le, Value.and, Value.inv, Uniform.pdf, Set.indicator, h₁, h₂, hw]

theorem weightRev (t u v w : ℝ) {l h d : Option ℝ}
    (hl : l = some u) (hh : h = some v) (hd : d = some w)
    (he : v - u = w) (hw : w ≠ 0) :
    Value.mask (Value.and (Value.le (some t) h) (Value.le l (some t))) (Value.inv d) =
      some (Uniform.pdf u v t) := by
  rw [← weight t u v w hl hh hd he hw, hl, hh]
  by_cases h₁ : u ≤ t <;> by_cases h₂ : t ≤ v <;> simp [Value.le, Value.and, h₁, h₂]

abbrev Marked := Option (D (D ℝ))

def tag (x : Option (D ℝ)) : Marked :=
  bindValue x (some fun t => some (.dirac (.dirac t)))

def density (x : Marked) (y : Option ℝ) :=
  densityAtValue (GraphFibre.realBindValue x (some some)) y

def mark (z p : Option ℝ) (w : ℝ → Option ℝ) :=
  tag (Binding.conditionalValue (Value.not (Value.nonzero z))
    (diracValue p) (weightValue (some w) lebesgueValue))

theorem projected (x a b y : ℝ) {z p : Option ℝ} {w : ℝ → Option ℝ}
    (hy : y ≠ 0) (hz : z = some x) (hp : p = some (a*x))
    (hw : x ≠ 0 → ∀ t, w t = some (Uniform.pdf (a*x) (b*x) t)) :
    (mark z p w).isSome = true ∧
    density (mark z p w) (some y) = some (if x = 0 then 0 else Uniform.pdf (a*x) (b*x) y) := by
  subst z p
  by_cases h : x = 0
  · subst x
    have e : mark (some 0) (some (a*0)) w = some (.dirac (.dirac 0)) := by
      simp [mark, Value.not, Value.nonzero, Binding.conditionalValue]
      rfl
    rw [e, if_pos rfl]
    refine ⟨rfl, ?_⟩
    change densityAt (.dirac 0) y = some 0
    rw [densityAt_dirac, if_neg hy]
  · have e : mark (some x) (some (a*x)) w = tag (weightValue (some w) lebesgueValue) := by
      simp [mark, Value.not, Value.nonzero, Binding.conditionalValue,h]
    rw [e, if_neg h]
    exact ⟨rfl,(retained w y (fun t => ⟨_,hw h t⟩)).trans (hw h y)⟩

def castGate (v : Option Bool) :=
  Functions.castQR.apply (Functions.castZQ.apply (Functions.castNZ.apply (Value.mask v (some 1))))

theorem castMask {v : Option Bool} {b : Bool} (h : v = some b) :
    castGate v = some (if b then 1 else 0) := by
  subst v
  cases b <;> norm_num [castGate, Value.mask, Functions.castQR, Functions.castZQ, Functions.castNZ,
    Function1.apply]

def observed (x : ℝ) (ok miss : Option Bool) (d : Marked) (y : Option ℝ) : Marked :=
  Binding.guardValue (Value.or (Value.and ok (Binding.definedValue d)) miss)
    (addValue (scaleValue (castGate miss) (some (.dirac .zero)))
      (scaleValue (density (Binding.conditionalValue ok d (some (.dirac .zero))) y)
        (some (.dirac (.dirac x)))))

def run (c : ℝ) (d : Marked) (f : D ℝ → ℝ) :=
  integrate ((scaleValue (Value.mul (some 1) (some c)) d).getD .invalid) (fun t => some (f t))

theorem evaluate (x y c u : ℝ) {d : Marked} {ok miss : Option Bool} {v : Option ℝ}
    (hy : v = some y) (h₁ : ok = some (decide (0 ≤ x))) (h₂ : miss = some (decide (x < 0)))
    (hd : d.isSome = true ∧ density d (some y) = some u)
    (hc : x < 0 → c = 0) (f : D ℝ → ℝ) :
    run c (observed x ok miss d v) f = some ((c*u)*f (.dirac x)) := by
  subst v ok miss
  unfold observed
  rw [castMask rfl]
  by_cases hx : 0 ≤ x
  · simp only [Binding.definedValue, hd.1, decide_eq_true hx, decide_eq_false (not_lt.mpr hx),
      Value.or, Value.and, if_false, Binding.guardValue, Binding.conditionalValue, Option.some_bind,
      Bool.false_eq_true, if_true, beq_self_eq_true, hd.2]
    change some (1 * c * (0 * f .zero + u * f (.dirac x))) = _
    rw [one_mul,zero_mul,zero_add, mul_assoc]
  · have hneg := lt_of_not_ge hx
    rw [hc hneg]
    simp only [Binding.definedValue, hd.1, decide_eq_false hx, decide_eq_true hneg, Value.or,
      Value.and, Binding.guardValue, Binding.conditionalValue, Option.some_bind, Bool.false_eq_true,
      if_false, if_true, beq_self_eq_true]
    have hz : density (some (.dirac .zero)) (some y) = some 0 := emptyDensity y
    rw [hz]
    change some (1 * 0 * (1 * f .zero + 0 * f (.dirac x))) = _
    simp

/-- The support intersection can be certified by either active endpoint
on each side. Zero lower scale is allowed. -/
def Clipped (l h a b y s t : ℝ) : Prop :=
  (l ≤ s ∧ y ≤ b*s ∧ (s = l ∨ b*s = y)) ∧
  (t ≤ h ∧ a*t ≤ y ∧ (t = h ∨ a*t = y))

theorem interval {l h a b y s t : ℝ} (ha : 0 ≤ a) (hab : a < b) (hy : 0 < y)
    (hc : Clipped l h a b y s t) (x : ℝ) :
    x ∈ Icc s t ↔ x ∈ Icc l h ∧ y ∈ Icc (a*x) (b*x) := by
  rcases hc with ⟨⟨hs,hs',hs''⟩,⟨ht,ht',ht''⟩⟩
  constructor
  · rintro ⟨p,q⟩
    exact ⟨⟨hs.trans p,q.trans ht⟩, (mul_le_mul_of_nonneg_left q ha).trans ht',
      hs'.trans (mul_le_mul_of_nonneg_left p (ha.trans hab.le))⟩
  · rintro ⟨⟨p,q⟩,r,u⟩
    constructor
    · rcases hs'' with e|e
      · exact e.symm ▸ p
      · exact le_of_mul_le_mul_left (e.le.trans u) (ha.trans_lt hab)
    · rcases ht'' with e|e
      · exact e.symm ▸ q
      · have hp : 0 < a := lt_of_le_of_ne ha (by rintro e'; rw [←e',zero_mul] at e; exact hy.ne e)
        exact le_of_mul_le_mul_left (r.trans e.ge) hp

theorem clipped {l h a b y s t c : ℝ} (ha : 0 ≤ a) (hab : a < b) (hy : 0 < y)
    (hs : 0 < s) (hc : Clipped l h a b y s t) (he : (h-l)*(b-a)*c = 1) (x : ℝ) :
    Uniform.pdf l h x * (if x=0 then 0 else Uniform.pdf (a*x) (b*x) y) =
      pdf c s t x := by
  have e := interval ha hab hy hc x
  unfold Uniform.pdf pdf kernel
  by_cases hi : x ∈ Icc s t
  · obtain ⟨h₁,h₂⟩ := e.mp hi
    have hn : x ≠ 0 := (hs.trans_le hi.1).ne'
    rw [indicator_of_mem h₁, if_neg hn, indicator_of_mem h₂, indicator_of_mem hi, ←sub_mul]
    have hc' : c = ((h-l)*(b-a))⁻¹ := by
      exact (eq_inv_of_mul_eq_one_right he)
    rw [hc', mul_inv, mul_inv]
    ring
  · rw [indicator_of_not_mem hi,zero_mul]
    by_cases h₁ : x ∈ Icc l h
    · have h₂ : y ∉ Icc (a*x) (b*x) := fun h => hi (e.mpr ⟨h₁,h⟩)
      rw [indicator_of_not_mem h₂]
      simp
    · rw [indicator_of_not_mem h₁,zero_mul]

theorem scaled (x y l h a b d : ℝ) (f : D ℝ → ℝ)
    {lo z p arg : Option ℝ} {w : ℝ → Option ℝ}
    (hl : 0 ≤ l) (hy : 0 < y) (hd : b - a = d) (hab : a < b)
    (ht : arg = some y) (he : lo = some 0) (hz : z = some x) (hp : p = some (a*x))
    (hw : d*x ≠ 0 → ∀ t, w t = some (Uniform.pdf (a*x) (b*x) t)) :
    run (Uniform.pdf l h x)
      (observed x (Value.le lo (some x)) (Value.lt (some x) lo) (mark z p w) arg) f =
    some ((Uniform.pdf l h x * (if x=0 then 0 else Uniform.pdf (a*x) (b*x) y)) * f (.dirac x)) := by
  subst lo d
  refine evaluate x y _ _ ht (by simp [Value.le]) (by simp [Value.lt])
    (projected x a b y hy.ne' hz hp (fun h => hw (mul_ne_zero (sub_pos.mpr hab).ne' h))) ?_ _
  intro neg
  exact indicator_of_not_mem (fun e : x ∈ Icc l h => ((not_le.mpr neg) (hl.trans e.1))) _

theorem difference {a b d : ℝ} (x : ℝ) (hd : b-a = d) : b*x - a*x = d*x := by
  rw [← sub_mul,hd]

theorem law (l h a b y s t c : ℝ) {q : ℝ → Option ℝ} {k : ℝ → Marked}
    (ha : 0 ≤ a) (hab : a < b) (hy : 0 < y)
    (hs : 0 < s) (hc : Clipped l h a b y s t) (he : (h-l)*(b-a)*c = 1)
    (hw : ∀ x, q x = some (Uniform.pdf l h x))
    (hk : ∀ x f, run (Uniform.pdf l h x) (k x) f =
      some ((Uniform.pdf l h x * (if x=0 then 0 else Uniform.pdf (a*x) (b*x) y)) * f (.dirac x))) :
    TotalEq (bindValue (weightValue (some q) lebesgueValue) (some k))
      (withFailure (Convolution.law (pdf c s t)) 0) := by
  apply collect
  intro x f
  unfold action
  rw [hw,← clipped ha hab hy hs hc he]
  exact hk x f

#qsym_check_axioms law
#qsym_check_axioms weight
#qsym_check_axioms weightRev
#qsym_check_axioms scaled
#qsym_check_axioms difference

end QSym.Distribution.IntervalPosterior
