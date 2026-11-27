import QSym.DistributionForwardStride

/-! A strided counter can pass a single return site without visiting it. -/
noncomputable section
namespace QSym.Distribution.Atomic
open scoped Classical

def ReachesPoint (cut stride x : ℕ) : Prop := ∃ i : ℕ, x + i*stride = cut

theorem reachesPoint_iff (cut stride x : ℕ) (pos : 0 < stride) :
    ReachesPoint cut stride x ↔ x ≤ cut ∧ cut-x ≤ ((cut-x)/stride)*stride := by
  constructor
  · rintro ⟨i, rfl⟩
    simp [Nat.mul_div_cancel _ pos]
  · rintro ⟨le, divides⟩
    refine ⟨(cut-x)/stride, ?_⟩
    have eq := divides.antisymm (Nat.div_mul_le_self _ _)
    omega

def pointInput (cut : Option ℕ) (stride x : ℕ) : Option Bool :=
  let gap := Functions.subN.apply cut (some x)
  let rounded := Functions.mulN.apply (Functions.divN.apply gap (some stride)) (some stride)
  Value.and (Functions.leN.apply (some x) cut) (Functions.leN.apply gap rounded)

theorem pointInput_eq (cut stride x : ℕ) (pos : 0 < stride) :
    pointInput (some cut) stride x = some (decide (ReachesPoint cut stride x)) := by
  classical
  by_cases h : x ≤ cut
  · simp [pointInput, Functions.subN, Functions.mulN, Functions.divN, Functions.leN, Function2.apply,
      h, Nat.ne_of_gt pos, Value.and, reachesPoint_iff cut stride x pos]
    rfl
  · simp [pointInput, Functions.leN, Function2.apply, h, Value.and, reachesPoint_iff cut stride x pos]

/-- Missing returns at a reachable point propagate. A point skipped by the
counter leaves the entire path silent. -/
theorem functionValue_forward_singleton (cut stride : ℕ) (pos : 0 < stride) (done : ℕ → Option (D α))
    {f : (ℕ → Option (D α)) → Option (ℕ → Option (D α))}
    (source : ∀ k, f k = some (fun x => if x = cut then done x else k (x+stride))) :
    functionValue (some f) = some (fun x => Binding.conditionalValue (pointInput (some cut) stride x) (done cut) zeroValue) := by
  classical
  let p : Recursion.Program ℕ (D α) (D α) := .branch (.constant (fun x => some (decide (x = cut)))) (.constant done)
    (.call (.constant (fun x => some (x+stride))))
  have row (k : ℕ → Option (D α)) (x : ℕ) : p.eval k x = if x = cut then done x else k (x+stride) := by
    by_cases h : x = cut <;> simp [p, Recursion.Program.eval, h]
  rw [functionValue_program p _ (fun k => (source k).trans (congrArg some (funext fun x => (row k x).symm)))]
  apply congrArg some
  funext x
  rw [pointInput_eq _ _ _ pos]
  by_cases hit : ReachesPoint cut stride x
  · simp only [hit, decide_true, Binding.conditionalValue, Option.some_bind, if_true]
    apply ForwardTrace.value
    obtain ⟨n, landed⟩ := hit
    have trace (i : ℕ) (hi : i ≤ n) : ForwardTrace p (x+i*stride) (done cut) := by
      apply Nat.decreasingInduction (motive := fun j _ => ForwardTrace p (x+j*stride) (done cut)) _ _ hi
      · intro j hj rest
        have before : x+j*stride < cut := landed ▸ Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right hj pos) x
        exact .step (fun k => (row k _).trans (by simp [ne_of_lt before, Nat.succ_mul, Nat.add_assoc])) rest
      · exact .stop (fun k => (row k _).trans (by simp [landed]))
    simpa using trace 0 (Nat.zero_le _)
  · simp only [hit, decide_false, Binding.conditionalValue, Option.some_bind, Bool.false_eq_true, if_false]
    apply programValueAt_silent p {y | ¬ ReachesPoint cut stride y} _ hit
    intro y hy
    have away : y ≠ cut := fun e => hy ⟨0, by simpa using e⟩
    refine ⟨y+stride, ?_, fun k => (row k y).trans (if_neg away)⟩
    rintro ⟨i, landed⟩
    exact hy ⟨i+1, by simpa [Nat.succ_mul, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using landed⟩

theorem reduce_forward_point {b : Binding.Ty} (onTrue left : Bool) (cut stride : ℕ) (pos : 0 < stride)
    (src : Binding.Expr (.arrow (.scalar .natural) (.distribution b) :: Γ) (.arrow (.scalar .natural) (.distribution b)))
    (test reach : Binding.Expr (.scalar .natural :: Γ) (.scalar .bool)) (done sample : Binding.Expr (.scalar .natural :: Γ) (.distribution b))
    (before : ∀ ξ (ρ : Binding.Env Γ) x, x < cut → test.eval ξ (ρ.cons (some x)) = some (!onTrue))
    (hit : ∀ ξ (ρ : Binding.Env Γ), test.eval ξ (ρ.cons (some cut)) = some onTrue)
    (after : ∀ ξ (ρ : Binding.Env Γ) x, cut < x → test.eval ξ (ρ.cons (some x)) = some (!onTrue))
    (reached : ∀ ξ (ρ : Binding.Env Γ) (x : ℕ), reach.eval ξ (ρ.cons (some x)) = pointInput (some cut) stride x)
    (sampled : ∀ ξ (ρ : Binding.Env Γ) (x : ℕ), sample.eval ξ (ρ.cons (some x)) = done.eval ξ (ρ.cons (some cut)))
    (source : ∀ ξ (ρ : Binding.Env Γ) k, src.eval ξ (ρ.cons (some k)) = some (fun x =>
      returnChoice onTrue (test.eval ξ (ρ.cons (some x))) (done.eval ξ (ρ.cons (some x))) ((shiftInput left stride x).bind k))) :
    Binding.Reduction (.unary (a := .arrow (.arrow (.scalar .natural) (.distribution b)) (.arrow (.scalar .natural) (.distribution b)))
      (b := .arrow (.scalar .natural) (.distribution b)) functionValue (.lam src))
      (.lam (.conditional reach sample (.constant zeroValue))) := by
  apply reduceFunction src _ functionValue (fun ξ ρ x => Binding.conditionalValue (pointInput (some cut) stride x)
    (done.eval ξ (ρ.cons (some cut))) zeroValue)
  · intro ξ ρ
    apply functionValue_forward_singleton cut stride pos
    intro k
    rw [source]
    apply congrArg some
    funext x
    by_cases eq : x = cut
    · subst x
      cases onTrue <;> simp [hit, returnChoice, Binding.conditionalValue]
    · have h := (lt_or_gt_of_ne eq).elim (before ξ ρ x) (after ξ ρ x)
      cases onTrue <;> simp [h, returnChoice, Binding.conditionalValue, eq, shiftInput_add]
  · intro ξ ρ x
    change Binding.conditionalValue _ _ zeroValue = _
    rw [reached, sampled]

/-- A missing or false guard at the single forbidden point has the same
effect on a strict recursive call. -/
theorem point_blocked (test : Binding.Expr (.scalar .natural :: Γ) (.scalar .bool)) (cut : ℕ)
    (checked : Binding.Reduction (.unary Binding.holdsValue (.app (.lam test) (.scalar (.nat cut)))) (.scalar (.bool false)))
    (ξ : Env) (ρ : Binding.Env Γ) : test.eval ξ (ρ.cons (some cut)) ≠ some true := by
  have h := Binding.Reduction.sound checked ξ ρ
  change Binding.holdsValue (test.eval ξ (ρ.cons (some cut))) = some false at h
  intro yes
  rw [yes] at h
  contradiction

theorem reduce_forward_point_hole {b : Binding.Ty} (left : Bool) (cut stride : ℕ) (pos : 0 < stride)
    (src : Binding.Expr (.arrow (.scalar .natural) (.distribution b) :: Γ) (.arrow (.scalar .natural) (.distribution b)))
    (test reach : Binding.Expr (.scalar .natural :: Γ) (.scalar .bool))
    (before : ∀ ξ (ρ : Binding.Env Γ) x, x < cut → test.eval ξ (ρ.cons (some x)) = some true)
    (blocked : ∀ ξ (ρ : Binding.Env Γ), test.eval ξ (ρ.cons (some cut)) ≠ some true)
    (after : ∀ ξ (ρ : Binding.Env Γ) x, cut < x → test.eval ξ (ρ.cons (some x)) = some true)
    (reached : ∀ ξ (ρ : Binding.Env Γ) (x : ℕ), reach.eval ξ (ρ.cons (some x)) = pointInput (some cut) stride x)
    (source : ∀ ξ (ρ : Binding.Env Γ) k, src.eval ξ (ρ.cons (some k)) = some (fun x =>
      (Binding.guardValue (test.eval ξ (ρ.cons (some x))) (shiftInput left stride x)).bind k)) :
    Binding.Reduction (.unary (a := .arrow (.arrow (.scalar .natural) (.distribution b)) (.arrow (.scalar .natural) (.distribution b)))
      (b := .arrow (.scalar .natural) (.distribution b)) functionValue (.lam src))
      (.lam (.conditional reach (.constant (a := .distribution b) none) (.constant zeroValue))) := by
  apply reduceFunction src _ functionValue (fun _ _ x => Binding.conditionalValue (pointInput (some cut) stride x) none zeroValue)
  · intro ξ ρ
    apply functionValue_forward_singleton cut stride pos (fun _ => none)
    intro k
    rw [source]
    apply congrArg some
    funext x
    by_cases eq : x = cut
    · subst x
      simp [Binding.guardValue, blocked ξ ρ]
    · have h := (lt_or_gt_of_ne eq).elim (before ξ ρ x) (after ξ ρ x)
      simp [Binding.guardValue, h, eq, shiftInput_add]
  · intro ξ ρ x
    change Binding.conditionalValue _ none zeroValue = _
    rw [reached]

end QSym.Distribution.Atomic
