import QSym.BinaryExtinction
import QSym.DistributionAtomicKernel
import QSym.DistributionAtomRows

/-! A recursive binary choice that either returns a fixed value or draws two
independent recursive results before returning that value. The entire
presentation is a weighted atom, including its visited set. -/
noncomputable section
namespace QSym.Distribution.Atomic
open scoped ENNReal

private inductive AtPoint (a : α) : D α → ℝ → Prop
  | zero : AtPoint a .zero 0
  | point : AtPoint a (.dirac a) 1
  | add : AtPoint a d u → AtPoint a e v → AtPoint a (.add d e) (u+v)
  | scale (h : 0 ≤ r) : AtPoint a d u → AtPoint a (.scale r d) (r*u)

private theorem AtPoint.nonneg {a : α} {d : D α} {u : ℝ} (h : AtPoint a d u) : 0 ≤ u := by
  induction h with
  | zero => exact le_rfl
  | point => exact zero_le_one
  | add _ _ i j => exact add_nonneg i j
  | scale hr _ i => exact mul_nonneg hr i

private theorem AtPoint.weights {a : α} {d : D α} {u : ℝ} (h : AtPoint a d u) :
    Represents d (fun x => ENNReal.ofReal u * atom a x) := by
  induction h with
  | zero => simpa using (Represents.zero (α := α))
  | point => simpa using Represents.dirac a
  | add l r i j => simpa only [ENNReal.ofReal_add l.nonneg r.nonneg, add_mul] using i.add j
  | scale hr _ i => simpa only [ENNReal.ofReal_mul hr, mul_assoc] using i.scale hr

private theorem AtPoint.visits {a : α} {d : D α} {u : ℝ} (h : AtPoint a d u) : visited d ⊆ {a} := by
  induction h with
  | zero => simp
  | point => simp
  | add _ _ i j => simpa using Set.union_subset i j
  | scale _ _ i => simpa using i

/-- The bind laws used by the binary row, on finite atomic inputs. Both qsym
bind interpreters satisfy them definitionally. -/
structure BinaryBind {α : Type} (b : Option (D α) → Option (α → Option (D α)) → Option (D α)) : Prop where
  missing : ∀ k, b none (some k) = none
  zero : ∀ k, b (some .zero) (some k) = some .zero
  dirac : ∀ a k, b (some (.dirac a)) (some k) = k a
  add : ∀ d e k, b (some (.add d e)) (some k) = addValue (b (some d) (some k)) (b (some e) (some k))
  scale : ∀ r d k, b (some (.scale r d)) (some k) = scaleValue (some r) (b (some d) (some k))

theorem BinaryBind.ordinary : BinaryBind (bindValue (α := α) (β := α)) :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩

theorem BinaryBind.real : BinaryBind (GraphFibre.realBindValue (α := ℝ)) :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩

private theorem AtPoint.bindAt {b} (B : BinaryBind b) {a : α} {d e : D α} {u v : ℝ}
    (h : AtPoint a d u) {k : α → Option (D α)} (hk : k a = some e) (he : AtPoint a e v) :
    ∃ t, b (some d) (some k) = some t ∧ AtPoint a t (u*v) := by
  induction h with
  | zero => exact ⟨_, B.zero _, by simpa using (AtPoint.zero (a := a))⟩
  | point => exact ⟨_, (B.dirac _ _).trans hk, by simpa using he⟩
  | add _ _ ih jh =>
    obtain ⟨i, hi, ai⟩ := ih
    obtain ⟨j, hj, aj⟩ := jh
    exact ⟨_, by rw [B.add, hi, hj]; rfl, by simpa [add_mul] using ai.add aj⟩
  | scale hr _ ih =>
    obtain ⟨i, hi, ai⟩ := ih
    exact ⟨_, by rw [B.scale, hi]; rfl, by simpa [mul_assoc] using ai.scale hr⟩

def binaryRow {α : Type} (b : Option (D α) → Option (α → Option (D α)) → Option (D α))
    (swap : Bool) (p r : ℝ) (a : Option α) (finish : α → α → Option (D α)) (call : Option (D α)) : Option (D α) :=
  let stop := scaleValue (some p) (diracValue a)
  let fork := scaleValue (some r) (b call (some fun l => b call (some (finish l))))
  if swap then addValue fork stop else addValue stop fork

private theorem binaryRow_missing {b} (B : BinaryBind b) (swap : Bool) (p r : ℝ) (a : Option α) (finish) :
    binaryRow b swap p r a finish none = none := by
  cases swap <;> cases a <;> simp [binaryRow, B.missing, scaleValue, addValue, diracValue]

private theorem binaryRow_values {b} (B : BinaryBind b) (swap : Bool) {p : ℝ} (hp : 0 ≤ p)
    (h1 : p ≤ 1) {a : α} {d : D α} {w : ℝ} (h : AtPoint a d w)
    {finish} (stable : finish a a = some (.dirac a)) :
    ∃ e, binaryRow b swap p (1-p) (some a) finish (some d) = some e ∧
      AtPoint a e (p+(1-p)*w^2) ∧ visited e = {a} := by
  obtain ⟨i, hi, ai⟩ := AtPoint.bindAt B h (k := finish a) stable (.point (a := a))
  obtain ⟨j, hj, aj⟩ := AtPoint.bindAt B h (k := fun l => b (some d) (some (finish l))) hi ai
  have fork := aj.scale (sub_nonneg.mpr h1)
  have seed := (AtPoint.point (a := a)).scale hp
  cases swap
  · exact ⟨_, by simp only [binaryRow, Bool.false_eq_true, ↓reduceIte, hj]; rfl,
      by simpa only [mul_one, pow_two] using seed.add fork,
      by simpa only [visited_add, visited_scale, visited_dirac] using Set.union_eq_left.mpr aj.visits⟩
  · exact ⟨_, by simp only [binaryRow, ↓reduceIte, hj]; rfl,
      by simpa only [mul_one, pow_two, add_comm] using fork.add seed,
      by simpa only [visited_add, visited_scale, visited_dirac] using Set.union_eq_right.mpr aj.visits⟩

private def binaryModel (a : α) (p : ℝ) (n : ℕ) : Model α :=
  (fun x => ENNReal.ofReal (binaryApprox p n) * atom a x, if n = 0 then ∅ else {a})

private theorem binaryModel_mono (a : α) {p : ℝ} (hp : 0 ≤ p) (h1 : p ≤ 1) :
    Monotone (binaryModel a p) := by
  intro m n h
  refine ⟨fun x => mul_le_mul_right' (ENNReal.ofReal_le_ofReal (binaryApprox_mono hp h1 h)) _, ?_⟩
  by_cases hm : m = 0
  · simp [binaryModel, hm]
  · have hn : n ≠ 0 := fun e => hm (Nat.eq_zero_of_le_zero (e ▸ h))
    simp [binaryModel, hm, hn]

private theorem binaryModel_sup (a : α) {p : ℝ} (hp : 0 < p) (h1 : p < 1) :
    (⨆ n, binaryModel a p n) = ((fun x => ENNReal.ofReal (min 1 (p/(1-p))) * atom a x), {a}) := by
  classical
  apply Prod.ext
  · funext x
    rw [Prod.fst_iSup, iSup_apply]
    by_cases h : x=a <;> simp [binaryModel, atom, h, binaryApprox_iSup hp h1]
  · rw [Prod.snd_iSup, Set.iSup_eq_iUnion]
    apply Set.Subset.antisymm
    · apply Set.iUnion_subset
      intro n
      by_cases h : n=0 <;> simp [binaryModel, h]
    · exact Set.subset_iUnion_of_subset 1 (by simp [binaryModel])

private theorem binary_fixed {b} (B : BinaryBind b) (swap : Bool) {p : ℝ} (hp : 0 < p)
    (h1 : p < 1) (a : α) {finish} (stable : finish a a = some (.dirac a)) :
    fixedValue (some fun d => binaryRow b swap p (1-p) (some a) finish (some d)) =
      some (if min 1 (p/(1-p)) = 1 then .dirac a else .scale (min 1 (p/(1-p))) (.dirac a)) := by
  let step := fun d => binaryRow b swap p (1-p) (some a) finish (some d)
  have stages (n : ℕ) : ∃ e, iterateBody step n = some e ∧ AtPoint a e (binaryApprox p n) ∧
      visited e = (binaryModel a p n).2 := by
    induction n with
    | zero => exact ⟨_, rfl, .zero, visited_zero⟩
    | succ n ih =>
      obtain ⟨d, hd, ad, _⟩ := ih
      obtain ⟨e, he, ae, ve⟩ := binaryRow_values B swap hp.le h1.le ad stable
      exact ⟨e, by rw [iterateBody, hd]; exact he, ae, by simpa [binaryModel] using ve⟩
  have track : Tracks step (binaryModel a p) := by
    refine ⟨binaryModel_mono a hp.le h1.le, ?_⟩
    intro n
    obtain ⟨e, he, ae, ve⟩ := stages n
    exact ⟨e, he, ae.weights, ve⟩
  rw [fixed_chain track, binaryModel_sup a hp h1, realizeChain_singleton]
  exact le_min zero_le_one (div_nonneg hp.le (sub_nonneg.mpr h1.le))

/-- The sequence of zero-seeded approximants is the probability of extinction
within each finite generation. Reify its supremum with the singleton's visits. -/
theorem functionValue_binary {ι α : Type} {b} (B : BinaryBind b) (swap : Bool) (p r q : ℚ)
    (hp : 0 < p) (h1 : p < 1) (hr : r = 1-p) (hq : q = min 1 (p/(1-p)))
    (a : ι → Option α) (finish : ι → α → α → Option (D α))
    (stable : ∀ x v, a x = some v → finish x v v = some (.dirac v))
    {f : (ι → Option (D α)) → Option (ι → Option (D α))}
    (source : ∀ k, f k = some (fun x => binaryRow b swap p r (a x) (finish x) (k x))) :
    functionValue (some f) = some (fun x => if q=1 then diracValue (a x)
      else scaleValue (some (q : ℝ)) (diracValue (a x))) := by
  have missing (n : ℕ) : Recursion.iterate f n = fun _ => none := by
    induction n with
    | zero => rfl
    | succ n ih => funext x; rw [Recursion.iterate, ih, source]; exact binaryRow_missing B swap _ _ _ _
  have incomplete (x : ι) : Recursion.settle (fun n => Recursion.iterate f n x) = none := by
    apply Recursion.settle_eq_none
    rintro ⟨_, n, h⟩
    have hn := h n le_rfl
    rw [missing] at hn
    contradiction
  apply congrArg some
  funext x
  change (Recursion.settle (fun n => Recursion.iterate f n x)).orElse _ = _
  rw [incomplete]
  change kernelValueAt (fun k y => (f k).bind (· y)) x = _
  rw [kernelValueAt_pointwise _ x (fun d => binaryRow b swap p r (a x) (finish x) (some d))
    (fun k d h => by simp only [source, Option.some_bind, h])]
  cases h : a x with
  | none =>
    have first : iterateBody (fun d : D α => binaryRow b swap p r none (finish x) (some d)) 1 = none := by
      cases swap <;> simp [iterateBody, binaryRow, diracValue, addValue, scaleValue, B.zero]
    rw [fixed_missing first]
    split <;> rfl
  | some v =>
    subst r
    have H : (q : ℝ) = min 1 ((p:ℝ)/(1-p)) := by exact_mod_cast hq
    have p0 : 0 < (p:ℝ) := by exact_mod_cast hp
    have p1 : (p:ℝ) < 1 := by exact_mod_cast h1
    rw [Rat.cast_sub, Rat.cast_one, binary_fixed B swap p0 p1 v (stable x v h), ← H]
    by_cases one : q=1
    · simp [one, diracValue]
    · have ne : (q:ℝ) ≠ 1 := by exact_mod_cast one
      simp [one, ne, diracValue, scaleValue]

/-- Match the two pieces of source syntax before the kernel value is unfolded
by conversion in an exported proof. -/
theorem reduce_binary {i o : Binding.Ty}
    (src : Binding.Expr (.arrow i (.distribution o) :: Γ) (.arrow i (.distribution o)))
    (out : Binding.Expr (i :: Γ) (.distribution o)) (point : Binding.Expr (i :: Γ) o)
    {b} (B : @BinaryBind o.denote b) (swap : Bool) (p r q : ℚ)
    (hp : 0 < p) (h1 : p < 1) (hr : r = 1-p) (hq : q = min 1 (p/(1-p)))
    (source : ∀ ξ (ρ : Binding.Env Γ) k, src.eval ξ (ρ.cons (some k)) =
      some (fun x => binaryRow b swap p r (point.eval ξ (ρ.cons (some x)))
        (fun _ _ => diracValue (point.eval ξ (ρ.cons (some x)))) (k x)))
    (target : ∀ ξ (ρ : Binding.Env Γ) x, out.eval ξ (ρ.cons (some x)) =
      (if q=1 then diracValue (point.eval ξ (ρ.cons (some x)))
       else scaleValue (some (q:ℝ)) (diracValue (point.eval ξ (ρ.cons (some x)))))) :
    Binding.Reduction (.unary (a := .arrow (.arrow i (.distribution o)) (.arrow i (.distribution o))) (b := .arrow i (.distribution o))
      functionValue (.lam src)) (.lam out) :=
  reduceFunction src out functionValue (fun ξ ρ x =>
    if q=1 then diracValue (point.eval ξ (ρ.cons (some x)))
    else scaleValue (some (q:ℝ)) (diracValue (point.eval ξ (ρ.cons (some x)))))
    (fun ξ ρ => functionValue_binary B swap p r q hp h1 hr hq
      (fun x => point.eval ξ (ρ.cons (some x))) (fun x _ _ => diracValue (point.eval ξ (ρ.cons (some x))))
      (fun _ _ h => congrArg diracValue h) (source ξ ρ)) target

def repeatLeaf (leaf : Binding.Expr Γ o) : Binding.Substitution (o :: o :: Γ) Γ
  | _, .here => leaf
  | _, .there .here => leaf
  | _, .there (.there v) => .var v

private theorem eval_repeatLeaf (leaf : Binding.Expr Γ o) (join : Binding.Expr (o :: o :: Γ) z)
    (ξ) (ρ : Binding.Env Γ) :
    (join.subst (repeatLeaf leaf)).eval ξ ρ =
      join.eval ξ (Binding.Env.cons (leaf.eval ξ ρ) (Binding.Env.cons (leaf.eval ξ ρ) ρ)) := by
  rw [Binding.Expr.eval_subst]
  apply congrArg (fun (e : Binding.Env (o :: o :: Γ)) => join.eval ξ e)
  funext a v
  cases v with
  | here => rfl
  | there w => cases w <;> rfl

/-- A combiner can inspect both child results. Its restriction to the terminal
atom is checked by an ordinary qsym reduction. Away from that atom its value
and even its definedness are immaterial. -/
theorem reduce_binary_with {i o : Binding.Ty}
    (src : Binding.Expr (.arrow i (.distribution o) :: Γ) (.arrow i (.distribution o)))
    (out : Binding.Expr (i :: Γ) (.distribution o)) (point : Binding.Expr (i :: Γ) o)
    (leaf : Binding.Expr (i :: .arrow i (.distribution o) :: Γ) o)
    (join : Binding.Expr (o :: o :: i :: .arrow i (.distribution o) :: Γ) (.distribution o))
    (checked : Binding.Reduction (.lam (join.subst (repeatLeaf leaf))) (.lam (.unary diracValue leaf)))
    {b} (B : @BinaryBind o.denote b) (swap : Bool) (p r q : ℚ)
    (hp : 0 < p) (h1 : p < 1) (hr : r = 1-p) (hq : q = min 1 (p/(1-p)))
    (leafValue : ∀ ξ (ρ : Binding.Env Γ) x,
      leaf.eval ξ (Binding.Env.cons (some x) (ρ.cons none)) = point.eval ξ (ρ.cons (some x)))
    (source : ∀ ξ (ρ : Binding.Env Γ) k, src.eval ξ (ρ.cons (some k)) =
      some (fun x => binaryRow b swap p r (point.eval ξ (ρ.cons (some x)))
        (fun l r => join.eval ξ (Binding.Env.cons (some r) (Binding.Env.cons (some l) (Binding.Env.cons (some x) (ρ.cons none))))) (k x)))
    (target : ∀ ξ (ρ : Binding.Env Γ) x, out.eval ξ (ρ.cons (some x)) =
      (if q=1 then diracValue (point.eval ξ (ρ.cons (some x)))
       else scaleValue (some (q:ℝ)) (diracValue (point.eval ξ (ρ.cons (some x)))))) :
    Binding.Reduction (.unary (a := .arrow (.arrow i (.distribution o)) (.arrow i (.distribution o))) (b := .arrow i (.distribution o))
      functionValue (.lam src)) (.lam out) := by
  apply reduceFunction src out functionValue (fun ξ ρ x =>
    if q=1 then diracValue (point.eval ξ (ρ.cons (some x)))
    else scaleValue (some (q:ℝ)) (diracValue (point.eval ξ (ρ.cons (some x))))) _ target
  intro ξ ρ
  apply functionValue_binary B swap p r q hp h1 hr hq
    (fun x => point.eval ξ (ρ.cons (some x)))
    (fun x l r => join.eval ξ (Binding.Env.cons (some r) (Binding.Env.cons (some l) (Binding.Env.cons (some x) (ρ.cons none)))))
    _ (source ξ ρ)
  intro x v hv
  have eqLeaf := (leafValue ξ ρ x).trans hv
  have eqJoin := congrFun (Option.some.inj (checked.sound ξ (ρ.cons none))) x
  change (join.subst (repeatLeaf leaf)).eval ξ (Binding.Env.cons (some x) (ρ.cons none)) =
    diracValue (leaf.eval ξ (Binding.Env.cons (some x) (ρ.cons none))) at eqJoin
  simpa only [eval_repeatLeaf, eqLeaf] using eqJoin

end QSym.Distribution.Atomic
