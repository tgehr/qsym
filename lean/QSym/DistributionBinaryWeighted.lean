import QSym.DistributionBinaryBranch

/-! A finite mixture of returns, rejected paths and independent binary calls.
The weights need not sum to one. The recursive distribution has a canonical
singleton presentation whenever the quadratic mass equation has a finite root. -/
noncomputable section
namespace QSym.Distribution.Atomic
open scoped ENNReal

inductive BinaryShape where
  | reject | point | children
  | add (l r : BinaryShape)
  | scale (q : ℚ) (s : BinaryShape)

namespace BinaryShape

def eval : BinaryShape → Option (D α) → Option (D α) → Option (D α)
  | .reject, _, _ => some .zero
  | .point, p, _ => p
  | .children, _, r => r
  | .add l r, p, c => addValue (l.eval p c) (r.eval p c)
  | .scale q s, p, c => scaleValue (some (q : ℝ)) (s.eval p c)

def weight : BinaryShape → Bool → ℚ
  | .reject, _ => 0
  | .point, c => if c then 0 else 1
  | .children, c => if c then 1 else 0
  | .add l r, c => l.weight c + r.weight c
  | .scale q s, c => q*s.weight c

def uses : BinaryShape → Bool → Bool
  | .reject, _ => false
  | .point, c => !c
  | .children, c => c
  | .add l r, c => l.uses c || r.uses c
  | .scale _ s, c => s.uses c

def positive : BinaryShape → Bool
  | .add l r => l.positive && r.positive
  | .scale q s => decide (0 ≤ q) && s.positive
  | _ => true

private theorem missing (s : BinaryShape) (v : Option (D α)) (b : Bool) (h : s.uses b = true) :
    s.eval (if b then v else none) (if b then none else v) = none := by
  induction s with
  | reject => contradiction
  | point | children => cases b <;> first | rfl | contradiction
  | scale q s ih => simp [eval, ih h, scaleValue]
  | add l r il ir =>
    rcases Bool.or_eq_true_iff.mp h with hl|hr
    · simp [eval, il hl, addValue]
    · rw [eval, ir hr]
      cases l.eval _ _ <;> rfl

private theorem atPoint (s : BinaryShape) (positive : s.positive = true) (a : α)
    {d : D α} {w : ℝ} (draw : AtPoint a d w) :
    ∃ v, s.eval (some (.dirac a)) (some d) = some v ∧
      AtPoint a v ((s.weight false : ℝ) + (s.weight true : ℝ)*w) ∧
      (s.uses false = true → a ∈ visited v) := by
  induction s with
  | reject => exact ⟨_, rfl, by simpa [weight] using (AtPoint.zero (a := a)), fun h => by contradiction⟩
  | point => exact ⟨_, rfl, by simpa [weight] using AtPoint.point (a := a), fun _ => by simp⟩
  | children => exact ⟨_, rfl, by simpa [weight] using draw, fun h => by contradiction⟩
  | scale q s ih =>
    obtain ⟨hq,hs⟩ : decide (0 ≤ q) = true ∧ s.positive = true := by simpa [BinaryShape.positive] using positive
    have q0 : 0 ≤ q := of_decide_eq_true hq
    obtain ⟨d, hd, ad, visit⟩ := ih hs
    have scaled := ad.scale (by exact_mod_cast q0 : 0 ≤ (q:ℝ))
    refine ⟨.scale (q:ℝ) d, by simp [eval, hd, scaleValue], ?_, fun h => by simpa using visit h⟩
    simpa [weight, mul_add, mul_assoc] using scaled
  | add l r il ir =>
    obtain ⟨hl,hr⟩ : l.positive = true ∧ r.positive = true := by simpa only [BinaryShape.positive, Bool.and_eq_true] using positive
    obtain ⟨d,hd,ad,vd⟩ := il hl
    obtain ⟨e,he,ae,ve⟩ := ir hr
    refine ⟨.add d e, by simp [eval, hd, he, addValue], ?_, ?_⟩
    · convert ad.add ae using 1
      simp only [weight,Rat.cast_add]; ring
    · intro h
      rcases Bool.or_eq_true_iff.mp h with h|h
      · rw [visited_add]; exact Or.inl (vd h)
      · rw [visited_add]; exact Or.inr (ve h)

def row (s : BinaryShape) (b : Option (D α) → Option (α → Option (D α)) → Option (D α))
    (a : Option α) (finish : α → α → Option (D α)) (call : Option (D α)) :=
  s.eval (diracValue a) (b call (some (fun x => b call (some (finish x)))))

end BinaryShape

private def weightedModel (a : α) (p r : ℝ) (n : ℕ) : Model α :=
  (fun x => ENNReal.ofReal (binarySeries p r n) * atom a x, if n=0 then ∅ else {a})

private theorem weighted_fixed {b} (B : BinaryBind b) (s : BinaryShape)
    (positive : s.positive = true) (emits : s.uses false = true) (a : α)
    (hp : 0 ≤ (s.weight false : ℝ)) (hr : 0 ≤ (s.weight true : ℝ))
    (disc : 0 ≤ 1-4*(s.weight false : ℝ)*(s.weight true : ℝ))
    {finish} (same : finish a a = some (.dirac a)) :
    let m := binaryWeight (s.weight false) (s.weight true)
    fixedValue (some fun d => s.row b (some a) finish (some d)) =
      some (if m=1 then .dirac a else .scale m (.dirac a)) := by
  let p : ℝ := s.weight false
  let r : ℝ := s.weight true
  let model := weightedModel a p r
  let step := fun d => s.row b (some a) finish (some d)
  have approx (n) : ∃ e, iterateBody step n = some e ∧
      AtPoint a e (binarySeries p r n) ∧ visited e = (model n).2 := by
    induction n with
    | zero => exact ⟨_,rfl,.zero,visited_zero⟩
    | succ n ih =>
      obtain ⟨d,hd,ad,_⟩ := ih
      obtain ⟨i, hi, ai⟩ := AtPoint.bindAt B ad (k := finish a) same (.point (a := a))
      obtain ⟨j, hj, aj⟩ := AtPoint.bindAt B ad (k := fun l => b (some d) (some (finish l))) hi ai
      obtain ⟨e, he, ae, ve⟩ := s.atPoint positive a aj
      exact ⟨e, by rw [iterateBody,hd]; change s.eval _ _ = _; rw [hj]; exact he,
        by simpa [binarySeries, pow_two,p,r] using ae,
        Set.Subset.antisymm ae.visits (Set.singleton_subset_iff.mpr (ve emits))⟩
  have track : Tracks step model := by
    refine ⟨?_, fun n => ?_⟩
    · intro m n h
      refine ⟨fun x => mul_le_mul_right' (ENNReal.ofReal_le_ofReal (binarySeries_mono hp hr h)) _, ?_⟩
      by_cases hm : m=0
      · simp [model, weightedModel,hm]
      · have hn : n≠0 := fun hn => hm (Nat.eq_zero_of_le_zero (hn ▸ h))
        simp [model, weightedModel,hm,hn]
    · obtain ⟨e,he,ae,ve⟩ := approx n
      exact ⟨e,he,ae.weights,ve⟩
  have lim : (⨆ n, model n) = ((fun x => ENNReal.ofReal (binaryWeight p r) * atom a x), {a}) := by
    classical
    apply Prod.ext
    · funext x; rw [Prod.fst_iSup, iSup_apply]
      have sup : (⨆ n, ENNReal.ofReal (binarySeries p r n)) = ENNReal.ofReal (binaryWeight p r) := binarySeries_iSup hp hr disc
      by_cases h : x=a <;> simp [model,weightedModel,atom,h,sup]
    · rw [Prod.snd_iSup, Set.iSup_eq_iUnion]
      apply Set.Subset.antisymm
      · apply Set.iUnion_subset; intro n; by_cases h : n=0 <;> simp [model,weightedModel,h]
      · exact Set.subset_iUnion_of_subset 1 (by simp [model,weightedModel])
  exact (fixed_chain track).trans (lim ▸ realizeChain_singleton a (binaryWeight_nonneg hp) model)

theorem functionValue_weighted_binary {ι α : Type} {b} (B : BinaryBind b) (s : BinaryShape) (p r : ℚ)
    (valid : (s.positive && s.uses false && s.uses true &&
      decide (s.weight false=p ∧ s.weight true=r ∧ 0≤p ∧ 0≤r ∧ 0≤1-4*p*r)) = true)
    (a : ι → Option α) (finish : ι → α → α → Option (D α))
    (stable : ∀ x v, a x=some v → finish x v v = some (.dirac v))
    {f : (ι → Option (D α)) → Option (ι → Option (D α))}
    (source : ∀ k, f k=some (fun x => s.row b (a x) (finish x) (k x))) :
    functionValue (some f) = some (fun x => if (p+r=1 ∧ 2*r≤1) then diracValue (a x)
      else scaleValue (some (binaryWeight p r)) (diracValue (a x))) := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at valid
  obtain ⟨⟨⟨pos,emits⟩,forks⟩,rfl,rfl,hp,hr,disc⟩ := valid
  have miss (k) : Recursion.iterate f k = fun _ => none := by
    induction k with
    | zero => rfl
    | succ n ih =>
      funext x; rw [Recursion.iterate,ih,source]
      simpa only [Option.some_bind, BinaryShape.row, B.missing] using s.missing (diracValue (a x)) true forks
  apply congrArg some; funext x
  change (Recursion.settle (fun n => Recursion.iterate f n x)).orElse _ = _
  rw [Recursion.settle_eq_none (fun ⟨v,N,h⟩ => by have hn := h N le_rfl; rw [miss] at hn; contradiction)]
  change kernelValueAt (fun k y => (f k).bind (· y)) x = _
  rw [kernelValueAt_pointwise _ x (fun d => s.row b (a x) (finish x) (some d))
    (fun k d h => by simp only [source, Option.some_bind, h])]
  cases hv : a x with
  | none =>
    have first : iterateBody (fun d : D α => s.row b none (finish x) (some d)) 1 = none :=
      s.missing _ false emits
    rw [fixed_missing first]
    split <;> rfl
  | some v =>
    have p0 : 0 ≤ ((s.weight false : ℚ) : ℝ) := by exact_mod_cast hp
    have r0 : 0 ≤ ((s.weight true : ℚ) : ℝ) := by exact_mod_cast hr
    have d0 : 0 ≤ 1-4*((s.weight false : ℚ) : ℝ)*((s.weight true : ℚ) : ℝ) := by exact_mod_cast disc
    have one := binaryWeight_one_iff p0 r0 d0
    rw [weighted_fixed B s pos emits v p0 r0 d0 (stable x v hv)]
    split
    next h =>
      rw [if_pos (by exact_mod_cast one.mp h)]
      rfl
    next h =>
      rw [if_neg (fun H => h (one.mpr (by exact_mod_cast H)))]
      rfl

theorem reduce_weighted_binary {i o : Binding.Ty}
    (src : Binding.Expr (.arrow i (.distribution o) :: Γ) (.arrow i (.distribution o)))
    (out : Binding.Expr (i :: Γ) (.distribution o)) (point : Binding.Expr (i :: Γ) o)
    {b} (B : @BinaryBind o.denote b) (s : BinaryShape) (p r : ℚ)
    (valid : (s.positive && s.uses false && s.uses true &&
      decide (s.weight false=p ∧ s.weight true=r ∧ 0≤p ∧ 0≤r ∧ 0≤1-4*p*r)) = true)
    (source : ∀ ξ (ρ : Binding.Env Γ) k, src.eval ξ (ρ.cons (some k)) =
      some (fun x => s.row b (point.eval ξ (ρ.cons (some x)))
        (fun _ _ => diracValue (point.eval ξ (ρ.cons (some x)))) (k x)))
    (target : ∀ ξ (ρ : Binding.Env Γ) x, out.eval ξ (ρ.cons (some x)) =
      (if p+r=1 ∧ 2*r≤1 then diracValue (point.eval ξ (ρ.cons (some x)))
       else scaleValue (some (binaryWeight p r)) (diracValue (point.eval ξ (ρ.cons (some x)))))) :
    Binding.Reduction (.unary (a := .arrow (.arrow i (.distribution o)) (.arrow i (.distribution o))) (b := .arrow i (.distribution o))
      functionValue (.lam src)) (.lam out) :=
  reduceFunction src out functionValue (fun ξ ρ x =>
    if p+r=1 ∧ 2*r≤1 then diracValue (point.eval ξ (ρ.cons (some x)))
    else scaleValue (some (binaryWeight p r)) (diracValue (point.eval ξ (ρ.cons (some x)))))
    (fun ξ ρ => functionValue_weighted_binary B s p r valid
      (fun x => point.eval ξ (ρ.cons (some x))) (fun x _ _ => diracValue (point.eval ξ (ρ.cons (some x))))
      (fun _ _ h => congrArg diracValue h) (source ξ ρ)) target

theorem reduce_weighted_binary_with {i o : Binding.Ty}
    (src : Binding.Expr (.arrow i (.distribution o) :: Γ) (.arrow i (.distribution o)))
    (out : Binding.Expr (i :: Γ) (.distribution o)) (point : Binding.Expr (i :: Γ) o)
    (leaf : Binding.Expr (i :: .arrow i (.distribution o) :: Γ) o)
    (join : Binding.Expr (o :: o :: i :: .arrow i (.distribution o) :: Γ) (.distribution o))
    (checked : Binding.Reduction (.lam (join.subst (repeatLeaf leaf))) (.lam (.unary diracValue leaf)))
    {b} (B : @BinaryBind o.denote b) (s : BinaryShape) (p r : ℚ)
    (valid : (s.positive && s.uses false && s.uses true &&
      decide (s.weight false=p ∧ s.weight true=r ∧ 0≤p ∧ 0≤r ∧ 0≤1-4*p*r)) = true)
    (leafValue : ∀ ξ (ρ : Binding.Env Γ) x,
      leaf.eval ξ (Binding.Env.cons (some x) (ρ.cons none)) = point.eval ξ (ρ.cons (some x)))
    (source : ∀ ξ (ρ : Binding.Env Γ) k, src.eval ξ (ρ.cons (some k)) =
      some (fun x => s.row b (point.eval ξ (ρ.cons (some x)))
        (fun l r => join.eval ξ (Binding.Env.cons (some r) (Binding.Env.cons (some l) (Binding.Env.cons (some x) (ρ.cons none))))) (k x)))
    (target : ∀ ξ (ρ : Binding.Env Γ) x, out.eval ξ (ρ.cons (some x)) =
      (if p+r=1 ∧ 2*r≤1 then diracValue (point.eval ξ (ρ.cons (some x)))
       else scaleValue (some (binaryWeight p r)) (diracValue (point.eval ξ (ρ.cons (some x)))))) :
    Binding.Reduction (.unary (a := .arrow (.arrow i (.distribution o)) (.arrow i (.distribution o))) (b := .arrow i (.distribution o))
      functionValue (.lam src)) (.lam out) := by
  apply reduceFunction src out functionValue (fun ξ ρ x =>
    if p+r=1 ∧ 2*r≤1 then diracValue (point.eval ξ (ρ.cons (some x)))
    else scaleValue (some (binaryWeight p r)) (diracValue (point.eval ξ (ρ.cons (some x))))) _ target
  intro ξ ρ
  apply functionValue_weighted_binary B s p r valid
    (fun x => point.eval ξ (ρ.cons (some x)))
    (fun x l r => join.eval ξ (Binding.Env.cons (some r) (Binding.Env.cons (some l) (Binding.Env.cons (some x) (ρ.cons none)))))
    _ (source ξ ρ)
  intro x v hv
  have eqLeaf := (leafValue ξ ρ x).trans hv
  have eqJoin := congrFun (Option.some.inj (checked.sound ξ (ρ.cons none))) x
  change (join.subst (repeatLeaf leaf)).eval ξ (Binding.Env.cons (some x) (ρ.cons none)) =
    diracValue (leaf.eval ξ (Binding.Env.cons (some x) (ρ.cons none))) at eqJoin
  simpa only [eval_repeatLeaf, eqLeaf] using eqJoin

theorem binary_scaled_answer (p r num d : ℚ) (data : decide
    (num=2*p ∧ d=1-4*p*r ∧ 0≤d ∧ ¬ (p+r=1 ∧ 2*r≤1)) = true)
    {u v one : Option ℝ} {a : Option α} (numAt : u = some (num : ℝ)) (discAt : v = some (d : ℝ))
    (oneAt : one = some 1) :
    scaleValue (Value.mul u (Value.inv (Value.add one (Functions.sqrtR.apply v)))) (diracValue a) =
    (if p+r=1 ∧ 2*r≤1 then diracValue a else scaleValue (some (binaryWeight p r)) (diracValue a)) := by
  obtain ⟨rfl,rfl,hd,hne⟩ := of_decide_eq_true data
  subst u v one
  have hr : 0 ≤ ((1-4*p*r : ℚ) : ℝ) := by exact_mod_cast hd
  have den : 1 + Real.sqrt ((1-4*p*r : ℚ) : ℝ) ≠ 0 := by positivity
  rw [if_neg hne]
  have root : Functions.sqrtR.apply (some ((1-4*p*r : ℚ) : ℝ)) =
      some (Real.sqrt ((1-4*p*r : ℚ) : ℝ)) := by simp only [Functions.sqrtR, Function1.apply, Option.some_bind, if_pos hr]
  rw [root]
  simp only [Value.add, Value.inv, Option.some_bind, if_neg den, Value.mul]
  simp [binaryWeight, div_eq_mul_inv]

theorem binary_rational_answer (p r q z : ℚ) (data : decide
    (0≤z ∧ z*z=1-4*p*r ∧ q*(1+z)=2*p ∧ ¬(p+r=1 ∧ 2*r≤1)) = true)
    {v : Option ℝ} {a : Option α} (atQ : v=some (q:ℝ)) :
    scaleValue v (diracValue a) = (if p+r=1 ∧ 2*r≤1 then diracValue a
      else scaleValue (some (binaryWeight p r)) (diracValue a)) := by
  obtain ⟨hz, hdisc, hq, hu⟩ := of_decide_eq_true data
  have z0 : 0 ≤ (z:ℝ) := by exact_mod_cast hz
  have eq : (z:ℝ)*(z:ℝ)=1-4*(p:ℝ)*(r:ℝ) := by exact_mod_cast hdisc
  have root : Real.sqrt (1-4*(p:ℝ)*(r:ℝ)) = (z:ℝ) := by rw [← eq, Real.sqrt_mul_self z0]
  have weight : (q:ℝ) = binaryWeight p r := by
    unfold binaryWeight
    rw [root]
    apply (eq_div_iff (by positivity : 1+(z:ℝ)≠0)).mpr
    exact_mod_cast hq
  rw [if_neg hu, atQ, weight]

end QSym.Distribution.Atomic
