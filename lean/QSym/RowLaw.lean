import QSym.IndexedProduct
import QSym.NormalData
import QSym.RowLoop

/-! Laws of programs that draw rows of independent entries and other numbers one
after the other. What is known of a part is the mean of every test of what it
draws, for a program and for its law. So both are put together in the same way. -/
set_option linter.unusedSectionVars false
noncomputable section
namespace QSym.Distribution.Rows
open RealTerm Cylinder MeasureTheory Function
variable {α β γ : Type}

/-! The entry as a distribution. -/

section
variable [Values]

/-- The results of a program, where `make` puts them together. -/
def made (make : Label → (ℕ → ℝ) → β) : Program → List ℝ → Option (D β)
  | .point v rs, xs => some (.dirac (make v (numbers rs xs)))
  | .void, _ => zeroValue
  | .scale w e, xs => scaleValue (some (w.denote xs)) (made make e xs)
  | .choose c a b, xs => if c.holds xs = true then made make a xs else made make b xs
  | .add a b, xs => addValue (made make a xs) (made make b xs)
  | .draw w e, xs => bindValue (weightValue (some fun x => some (w.denote (x :: xs))) lebesgueValue) (some fun x => made make e (x :: xs))
  | .undefined, _ => none

theorem made_test {make : Label → (ℕ → ℝ) → β} {t : β → Option ℝ} {F : Label → (ℕ → ℝ) → ℝ} (h : ∀ v x, t (make v x) = some (F v x)) :
    ∀ (e : Program) (xs : List ℝ), Obs (made make e xs) t (e.test F xs)
  | .point v rs, xs => h v _
  | .void, _ => rfl
  | .scale _ e, xs => .scale rfl (made_test h e xs)
  | .choose c a b, xs => by
    show ((if c.holds xs = true then made make a xs else made make b xs).bind _) = if c.holds xs = true then a.test F xs else b.test F xs
    split
    · exact made_test h a xs
    · exact made_test h b xs
  | .add a b, xs => .add (made_test h a xs) (made_test h b xs)
  | .draw _ e, xs => .bind (.draw (fun _ => rfl) fun x => made_test h e (x :: xs))
  | .undefined, _ => rfl

theorem made_reads (make : Label → (ℕ → ℝ) → β) (e : Program) : Reads make (made make e []) e [] := fun _ _ _ h => made_test h e []
theorem made_meets (make : Label → (ℕ → ℝ) → β) (e : Program) : Cells.Meets make (made make e []) e [] := fun _ _ _ _ h => made_test h e []

/-- A test only depends on the labels that there are. -/
theorem test_same {F G : Label → (ℕ → ℝ) → ℝ} : ∀ {e : Program} {xs : List ℝ}, (∀ l ∈ e.leaves, F l.v = G l.v) → e.test F xs = e.test G xs
  | .point v rs, _, h => congrArg some (congrFun (h _ (List.mem_singleton.2 rfl)) _)
  | .void, _, _ => rfl
  | .scale w e, xs, h => congrArg (Value.mul _) (test_same (e := e) fun l hl => h (l.times w) (List.mem_map_of_mem hl))
  | .choose c a b, xs, h => by
    show (if c.holds xs = true then a.test _ xs else b.test _ xs) = if c.holds xs = true then a.test _ xs else b.test _ xs
    rw [test_same (e := a) fun l hl => h (l.times (Cylinder.when c)) (List.mem_append_left _ (List.mem_map_of_mem hl)), test_same (e := b) fun l hl => h (l.times (Cylinder.when (.not c))) (List.mem_append_right _ (List.mem_map_of_mem hl))]
  | .add a b, xs, h => congrArg₂ Value.add (test_same (e := a) fun l hl => h _ (List.mem_append_left _ hl)) (test_same (e := b) fun l hl => h _ (List.mem_append_right _ hl))
  | .draw w e, xs, h => by
    show partialIntegral volume _ = partialIntegral volume _
    congr 1
    exact funext fun x => congrArg (Value.mul _) (test_same (e := e) fun l hl => h (l.drawn w) (List.mem_map_of_mem hl))
  | .undefined, _, _ => rfl

/-- There are no failures. -/
def sure (e : Program) : Bool := e.leaves.all fun l => match l.v with
  | _ :: _ :: _ => false
  | _ => true
end

/-- The distribution of an entry. -/
def Entry.source (E : Entry β) : Option (D β) := letI : Values := .of E.values; made E.make E.program []

theorem Entry.source_test {E : Entry β} (s : sure E.program = true) (f : β → ℝ) (u : ℝ) : Obs E.source (fun v => some (f v)) (E.test f u) := by
  letI : Values := .of E.values
  have h : Obs (made E.make E.program []) (fun v => some (f v)) (E.program.test (fun v x => f (E.make v x)) []) :=
    made_test (t := fun v => some (f v)) (F := fun v x => f (E.make v x)) (fun _ _ => rfl) E.program []
  refine h.trans (test_same fun l hl => funext fun x => ?_)
  have h := List.all_eq_true.1 s l hl
  match e : l.v with
  | [] | [_] => rfl
  | _ :: _ :: _ => rw [e] at h; cases h

/-! Tests. -/

/-- A function that is a test: any one, or one that is measurable and bounded. -/
def Fine (all : Bool) {X : Type} [MeasurableSpace X] (f : X → ℝ) : Prop := all = false → Measurable f ∧ ∃ C, ∀ x, |f x| ≤ C

section
variable {all : Bool} {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {f : X → ℝ}
theorem Fine.comp (h : Fine all f) {g : Y → X} (hg : Measurable g) : Fine all fun y => f (g y) := fun e => ⟨(h e).1.comp hg, (h e).2.imp fun _ hC _ => hC _⟩
theorem Fine.scaled (h : Fine all f) (c : ℝ) : Fine all fun x => c * f x := fun e =>
  ⟨(h e).1.const_mul c, (h e).2.elim fun C hC => ⟨|c| * C, fun x => by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hC x) (abs_nonneg c)⟩⟩
theorem Fine.constant (c : ℝ) : Fine all fun _ : X => c := fun _ => ⟨measurable_const, |c|, fun _ => le_rfl⟩
end

/-- The factor between a program and its law, which is one if this is exact. -/
def Fits (exact : Bool) (z : ℝ) : Prop := 0 < z ∧ (exact = true → z = 1)
theorem Fits.one {exact : Bool} : Fits exact 1 := ⟨one_pos, fun _ => rfl⟩
theorem Fits.mul {exact : Bool} {x y : ℝ} (h : Fits exact x) (k : Fits exact y) : Fits exact (x * y) := ⟨mul_pos h.1 k.1, fun e => by rw [h.2 e, k.2 e, one_mul]⟩

/-- An entry has the law `p`, up to the factor `z`. -/
structure Entry.Has [MeasurableSpace β] (all : Bool) (E : Entry β) (z : ℝ) (p : D β) : Prop where
  tame (f : β → ℝ) (h : Fine all f) (u : ℝ) : Tame (E.asked f u)
  test (f : β → ℝ) (h : Fine all f) (u : ℝ) : ∃ x, integrate p (fun v => some (f v)) = some x ∧ E.test f u = some (z * x)
  closes (P : Type) [MeasurableSpace P] (f : P × β → ℝ) (h : Fine all f) : Fine all fun x => (integrate p fun v => some (f (x, v))).getD 0

/-- What is said of an entry. The mass of the law is one, if the program does not have exactly this law. -/
def Entry.Law [MeasurableSpace β] (all exact : Bool) (E : Entry β) (p : D β) : Prop := (exact = false → integrate p (fun _ => some 1) = some 1) ∧ ∃ z, Fits exact z ∧ E.Has all z p

/-- The mean of a function of a row if the entries behind `j`, of which there are `r`, are still to be drawn. -/
def mean (p : ℕ → D β) : ℕ → ℕ → ((ℕ → β) → ℝ) → (ℕ → β) → ℝ
  | 0, _, f, ω => f ω
  | r + 1, j, f, ω => (integrate (p j) fun v => some (mean p r (j+1) f (update ω j v))).getD 0
def whole (z : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 1
  | r + 1, j => z j * whole z r (j+1)

section
variable [MeasurableSpace β] {all exact : Bool} {E : ℕ → Entry β} {z : ℕ → ℝ} {p : ℕ → D β} {n : ℕ} {P : Type} [MeasurableSpace P]

theorem whole_fits (h : ∀ j, j < n → Fits exact (z j)) : ∀ r j, j + r = n → Fits exact (whole z r j)
  | 0, _, _ => .one
  | r + 1, j, e => (h j (by omega)).mul (whole_fits h r (j+1) (by omega))

theorem Entry.Has.scaled {E : Entry β} {z : ℝ} {p : D β} (H : E.Has all z p) {f : β → ℝ} (h : Fine all f) (c u : ℝ) : E.test (fun v => c * f v) u = some (z * (c * (integrate p fun v => some (f v)).getD 0)) := by
  obtain ⟨x, hx, -⟩ := H.test f h u
  obtain ⟨y, hy, t⟩ := H.test _ (h.scaled c) u
  have s := integrate_scale_test_defined p c (fun v => some (f v)) ⟨x, hx⟩
  rw [hx] at s ⊢
  rw [t, Option.some.inj (hy.symm.trans s)]; rfl

private theorem written (j : ℕ) : Measurable fun x : (P × (ℕ → β)) × β => (x.1.1, update x.1.2 j x.2) :=
  (measurable_fst.comp measurable_fst).prodMk (measurable_update'.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
private theorem at_place (x : P) (ω : ℕ → β) (j : ℕ) : Measurable fun v : β => (x, update ω j v) := measurable_const.prodMk (measurable_update ω)

theorem mean_fine (h : ∀ j, j < n → (E j).Has all (z j) (p j)) {f : P × (ℕ → β) → ℝ} (hf : Fine all f) : ∀ r j, j + r = n → Fine all fun x : P × (ℕ → β) => mean p r j (fun ω => f (x.1, ω)) x.2
  | 0, _, _ => hf
  | r + 1, j, e => (h j (by omega)).closes _ (fun x : (P × (ℕ → β)) × β => mean p r (j+1) (fun ω => f (x.1.1, ω)) (update x.1.2 j x.2)) ((mean_fine h hf r (j+1) (by omega)).comp (written j))

theorem spec (h : ∀ j, j < n → (E j).Has all (z j) (p j)) {f : P × (ℕ → β) → ℝ} (hf : Fine all f) (c : ℝ) (x : P) : ∀ r j, j + r = n →
    (∀ u ω, value E u r j (fun ω => c * f (x, ω)) ω = c * (whole z r j * mean p r j (fun ω => f (x, ω)) ω)) ∧ ∀ u, Valued E u r j fun ω => c * f (x, ω)
  | 0, _, _ => ⟨fun _ _ => congrArg (c * ·) (one_mul _).symm, fun _ => trivial⟩
  | r + 1, j, e => by
    obtain ⟨v, w⟩ := spec h hf c x r (j+1) (by omega)
    have H := h j (by omega)
    have g (ω : ℕ → β) : Fine all fun v => mean p r (j+1) (fun ω => f (x, ω)) (update ω j v) := (mean_fine h hf r (j+1) (by omega)).comp (at_place x ω j)
    have here (u : ℝ) (ω : ℕ → β) : (E j).test (fun v => value E u r (j+1) (fun ω => c * f (x, ω)) (update ω j v)) u = some (c * whole z (r+1) j * mean p (r+1) j (fun ω => f (x, ω)) ω) := by
      simp_rw [v u, ← mul_assoc]
      rw [H.scaled (g ω)]
      refine congrArg some ?_
      show z j * (c * whole z r (j+1) * mean p (r+1) j (fun ω => f (x, ω)) ω) = c * (z j * whole z r (j+1)) * mean p (r+1) j (fun ω => f (x, ω)) ω
      ring
    refine ⟨fun u ω => ?_, fun u => ⟨w u, fun ω => ⟨?_, _, here u ω⟩⟩⟩
    · show Option.getD _ 0 = _
      rw [here]; exact mul_assoc _ _ _
    · simp_rw [v u, ← mul_assoc]; exact H.tame _ ((g ω).scaled _) u

theorem mean_one (h : ∀ j, j < n → integrate (p j) (fun _ => some 1) = some 1) : ∀ r j, j + r = n → ∀ ω, mean p r j (fun _ => 1) ω = 1
  | 0, _, _, _ => rfl
  | r + 1, j, e, ω => by
    show Option.getD (integrate (p j) fun v => some (mean p r (j+1) (fun _ => 1) (update ω j v))) 0 = 1
    simp_rw [mean_one h r (j+1) (by omega)]
    rw [h j (by omega)]; rfl

/-- The product of the laws has these means. -/
theorem product_test (h : ∀ j, j < n → (E j).Has all (z j) (p j)) {out : List β → α} {T : α → Option ℝ} {f : P × (ℕ → β) → ℝ} (hf : Fine all f) {c : ℝ} {x : P} (hT : ∀ ω, T (out (first n ω)) = some (c * f (x, ω))) :
    ∀ r j, j + r = n → ∀ ω, (IndependentProduct.extend p out r (first j ω)).bind (fun e => integrate e T) = some (c * mean p r j (fun ω => f (x, ω)) ω)
  | 0, j, e, ω => by obtain rfl : j = n := e; exact hT ω
  | r + 1, j, e, ω => by
    show (bind (p (first j ω).length) _).bind _ = _
    rw [integrate_bind, first_length]
    have next (v : β) : (IndependentProduct.extend p out r (first j ω ++ [v])).bind (fun e => integrate e T) = some (c * mean p r (j+1) (fun ω => f (x, ω)) (update ω j v)) := by
      rw [← first_next]; exact product_test h hf hT r (j+1) (by omega) _
    simp_rw [next]
    obtain ⟨y, hy, -⟩ := (h j (by omega)).test _ ((mean_fine h hf r (j+1) (by omega)).comp (at_place x ω j)) 0
    refine (integrate_scale_test_defined _ c _ ⟨y, hy⟩).trans ?_
    show _ = some (c * Option.getD (integrate _ _) 0)
    rw [hy]; rfl
end

/-! Parts of a program. -/

/-- A part of a program, which can depend on what was drawn before, draws `ω` and returns `out`, or it fails with `fail`. The mean of a test `f` of all that is drawn is `μ f`, up to a factor. -/
structure Shares (all exact : Bool) {P Ω : Type} [MeasurableSpace P] [MeasurableSpace Ω] (d : P → Option (D α)) (out : P × Ω → α) (fail : Option α) (μ : P → (Ω → ℝ) → ℝ) : Prop where
  unit : exact = false → ∀ x, μ x (fun _ => 1) = 1
  closed (f : P × Ω → ℝ) : Fine all f → Fine all fun x => μ x fun ω => f (x, ω)
  tests : ∃ z, Fits exact z ∧ ∀ (x : P) (T : α → Option ℝ) (f : P × Ω → ℝ) (c u : ℝ), Fine all f → (∀ ω, T (out (x, ω)) = some (c * f (x, ω))) → (∀ a ∈ fail, T a = some u) →
    Obs (d x) T (some (c * (z * μ x fun ω => f (x, ω))))

/-- The program and its law, of which the results of the first one are made with `mark`. -/
def Agrees (all exact : Bool) {P Ω : Type} [MeasurableSpace P] [MeasurableSpace Ω] (d : P → Option (D α)) (law : P → Option (D γ)) (out : P × Ω → γ) (mark : γ → α) (fail : Option α) : Prop :=
  ∃ μ, Shares all exact d (fun x => mark (out x)) fail μ ∧ Shares all true law out none μ

section
variable {all exact : Bool} {P Ω Ω' : Type} [MeasurableSpace P] [MeasurableSpace Ω] [MeasurableSpace Ω'] {α' γ' : Type}

theorem Shares.point {d : P → Option (D α)} {out : P × Unit → α} {fail : Option α} (h : ∀ x, d x = some (.dirac (out (x, ())))) : Shares all exact d out fail fun _ f => f () where
  unit _ _ := rfl
  closed _ hf := hf.comp (measurable_id.prodMk measurable_const)
  tests := ⟨1, .one, fun x T f c u _ hT _ => by
    rw [one_mul]
    show (d x).bind _ = _
    rw [h x]; exact hT ()⟩

/-- One part after the other. If the first one fails, the second one does, too. -/
theorem Shares.bind {d : P → Option (D α)} {out : P × Ω → α} {fail : Option α} {μ : P → (Ω → ℝ) → ℝ} (A : Shares all exact d out fail μ) {k : P → α → Option (D α')} {out' : (P × Ω) × Ω' → α'} {fail' : Option α'}
    {μ' : P × Ω → (Ω' → ℝ) → ℝ} (B : Shares all exact (fun x : P × Ω => k x.1 (out x)) out' fail' μ') (hf : ∀ a ∈ fail, ∀ x, ∃ b ∈ fail', k x a = some (.dirac b)) :
    Shares all exact (fun x => bindValue (d x) (some (k x))) (fun x : P × (Ω × Ω') => out' ((x.1, x.2.1), x.2.2)) fail' fun x f => μ x fun ω => μ' (x, ω) fun ω' => f (ω, ω') := by
  have turn : Measurable fun x : (P × Ω) × Ω' => (x.1.1, (x.1.2, x.2)) := (measurable_fst.comp measurable_fst).prodMk ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  have inner {f : P × (Ω × Ω') → ℝ} (h : Fine all f) : Fine all fun x : P × Ω => μ' x fun ω' => f (x.1, (x.2, ω')) := B.closed (fun x => f (x.1.1, (x.1.2, x.2))) (h.comp turn)
  refine ⟨fun e x => ?_, fun f h => A.closed _ (inner h), ?_⟩
  · simp_rw [B.unit e]; exact A.unit e x
  · obtain ⟨z, hz, a⟩ := A.tests
    obtain ⟨z', hz', b⟩ := B.tests
    refine ⟨z * z', hz.mul hz', fun x T f c u h hT hu => ?_⟩
    refine (MixtureObservation.bind_test _ _ _).trans ?_
    refine (a x _ (fun x => μ' x fun ω' => f (x.1, (x.2, ω'))) (c * z') u (inner h) (fun ω => ?_) fun a ha => ?_).trans (congrArg some (by ring))
    · exact (b (x, ω) T (fun x => f (x.1.1, (x.1.2, x.2))) c u (h.comp turn) (fun ω' => hT (ω, ω')) hu).trans (congrArg some (by ring))
    · obtain ⟨b, hb, e⟩ := hf a ha x
      show (k x a).bind _ = _
      rw [e]; exact hu b hb

/-- The second part can be a point. -/
theorem Shares.pass {d : P → Option (D α)} {out : P × Ω → α} {fail : Option α} {μ : P → (Ω → ℝ) → ℝ} (A : Shares all exact d out fail μ) {k : P → α → Option (D α')} {out' : P × Ω → α'} {fail' : Option α'}
    (h : ∀ x, k x.1 (out x) = some (.dirac (out' x))) (hf : ∀ a ∈ fail, ∀ x, ∃ b ∈ fail', k x a = some (.dirac b)) : Shares all exact (fun x => bindValue (d x) (some (k x))) out' fail' μ := by
  refine ⟨A.unit, A.closed, ?_⟩
  obtain ⟨z, hz, a⟩ := A.tests
  refine ⟨z, hz, fun x T f c u h' hT hu => ?_⟩
  refine (MixtureObservation.bind_test _ _ _).trans (a x _ f c u h' (fun ω => ?_) fun a ha => ?_)
  · rw [h (x, ω)]; exact hT ω
  · obtain ⟨b, hb, e⟩ := hf a ha x
    rw [e]; exact hu b hb

theorem Shares.same {d d' : P → Option (D α)} {out : P × Ω → α} {fail : Option α} {μ : P → (Ω → ℝ) → ℝ} (A : Shares all exact d out fail μ) (h : ∀ x, d' x = d x) : Shares all exact d' out fail μ := by
  obtain rfl : d' = d := funext h
  exact A

/-- Where a part cannot fail, or a failure goes on. -/
theorem unfailing {fail : Option α'} {k : P → α → Option (D α')} : ∀ a ∈ (none : Option α), ∀ x, ∃ b ∈ fail, k x a = some (.dirac b) := fun _ h => by cases h
theorem failing {a : α} {b : α'} {k : P → α → Option (D α')} (h : ∀ x, k x a = some (.dirac b)) : ∀ c ∈ some a, ∀ x, ∃ d ∈ some b, k x c = some (.dirac d) := fun c hc x => by cases hc; exact ⟨b, rfl, h x⟩

private theorem no_failure {a : α} {Q : Prop} : a ∈ (none : Option α) → Q := fun h => by cases h

/-- The rest returns something without another draw. -/
theorem Agrees.point {d : P → Option (D α)} {out : P × Unit → γ} {mark : γ → α} {fail : Option α} (h : ∀ x, d x = some (.dirac (mark (out (x, ()))))) :
    Agrees all exact d (fun x => some (.dirac (out (x, ())))) out mark fail := ⟨_, .point h, .point fun _ => rfl⟩
theorem Agrees.same {d d' : P → Option (D α)} {law : P → Option (D γ)} {out : P × Ω → γ} {mark : γ → α} {fail : Option α} (A : Agrees all exact d law out mark fail) (h : ∀ x, d' x = d x) : Agrees all exact d' law out mark fail := by
  obtain ⟨μ, a, a'⟩ := A
  exact ⟨μ, a.same h, a'⟩

/-! Parts of a program as it is written. -/

variable {Γ : List Binding.Ty} {B C : Binding.Ty} {ξ : Env} {ρ : P → Binding.Env Γ} {t d d' : Binding.Expr Γ (.distribution C)} {e : Binding.Expr Γ (.distribution B)} {k : Binding.Expr (B :: Γ) (.distribution C)}
  {p : Binding.Expr Γ (.scalar .bool)} {law : P → Option (D γ)} {out : P × Ω → γ}

theorem Agrees.guard {mark : γ → C.denote} {fail : Option C.denote} (ht : t = .binary Binding.guardValue p d) (hp : ∀ x, p.evalDirect ξ (ρ x) = some true) (A : Agrees all exact (fun x => d.evalDirect ξ (ρ x)) law out mark fail) :
    Agrees all exact (fun x => t.evalDirect ξ (ρ x)) law out mark fail := by
  subst ht; exact A.same fun x => by show Binding.guardValue (p.evalDirect ξ (ρ x)) _ = _; rw [hp x]; rfl
theorem Agrees.yes {mark : γ → C.denote} {fail : Option C.denote} (ht : t = .conditional p d d') (hp : ∀ x, p.evalDirect ξ (ρ x) = some true) (A : Agrees all exact (fun x => d.evalDirect ξ (ρ x)) law out mark fail) :
    Agrees all exact (fun x => t.evalDirect ξ (ρ x)) law out mark fail := by
  subst ht; exact A.same fun x => by show Binding.conditionalValue (p.evalDirect ξ (ρ x)) _ _ = _; rw [hp x]; rfl
theorem Agrees.no {mark : γ → C.denote} {fail : Option C.denote} (ht : t = .conditional p d' d) (hp : ∀ x, p.evalDirect ξ (ρ x) = some false) (A : Agrees all exact (fun x => d.evalDirect ξ (ρ x)) law out mark fail) :
    Agrees all exact (fun x => t.evalDirect ξ (ρ x)) law out mark fail := by
  subst ht; exact A.same fun x => by show Binding.conditionalValue (p.evalDirect ξ (ρ x)) _ _ = _; rw [hp x]; rfl
theorem Agrees.bind {mark : γ → B.denote} {fail : Option B.denote} {l : P → γ → Option (D γ')} {out' : (P × Ω) × Ω' → γ'} {mark' : γ' → C.denote} {fail' : Option C.denote}
    (ht : t = .binary bindValue e (.lam k)) (A : Agrees all exact (fun x => e.evalDirect ξ (ρ x)) law out mark fail)
    (K : Agrees all exact (fun x : P × Ω => k.evalDirect ξ (Binding.Env.cons (some (mark (out x))) (ρ x.1))) (fun x : P × Ω => l x.1 (out x)) out' mark' fail')
    (hf : ∀ a ∈ fail, ∀ x, ∃ b ∈ fail', k.evalDirect ξ (Binding.Env.cons (some a) (ρ x)) = some (.dirac b)) :
    Agrees all exact (fun x => t.evalDirect ξ (ρ x)) (fun x => bindValue (law x) (some (l x))) (fun x : P × (Ω × Ω') => out' ((x.1, x.2.1), x.2.2)) mark' fail' := by
  subst ht
  obtain ⟨μ, a, a'⟩ := A
  obtain ⟨μ', b, b'⟩ := K
  exact ⟨_, a.bind (k := fun x v => k.evalDirect ξ (Binding.Env.cons (some v) (ρ x))) b hf, a'.bind b' fun _ h => no_failure h⟩
theorem Agrees.pass {mark : γ → B.denote} {fail : Option B.denote} {mark' : γ → C.denote} {fail' : Option C.denote} (ht : t = .binary bindValue e (.lam k)) (A : Agrees all exact (fun x => e.evalDirect ξ (ρ x)) law out mark fail)
    (h : ∀ x, k.evalDirect ξ (Binding.Env.cons (some (mark (out x))) (ρ x.1)) = some (.dirac (mark' (out x)))) (hf : ∀ a ∈ fail, ∀ x, ∃ b ∈ fail', k.evalDirect ξ (Binding.Env.cons (some a) (ρ x)) = some (.dirac b)) :
    Agrees all exact (fun x => t.evalDirect ξ (ρ x)) law out mark' fail' := by
  subst ht
  obtain ⟨μ, a, a'⟩ := A
  exact ⟨μ, a.pass (k := fun x v => k.evalDirect ξ (Binding.Env.cons (some v) (ρ x))) h hf, a'⟩
end

section
variable [MeasurableSpace β] {all exact : Bool} {P : Type} [MeasurableSpace P]

/-- A program that draws the entry `E` as the only one. -/
def Drawn (d : Option (D α)) (out : β → α) (fail : Option α) (E : Entry β) : Prop :=
  ∀ (T : α → Option ℝ) (f : β → ℝ) (u : ℝ), Tame (E.asked f u) → (∀ v, T (out v) = some (f v)) → (∀ a ∈ fail, T a = some u) → Obs d T (E.test f u)

theorem Agrees.draw {d : P → Option (D α)} {mark : β → α} {fail : Option α} {E : Entry β} {p : D β} (h : E.Law all exact p) (F : ∀ x, Drawn (d x) mark fail E) :
    Agrees all exact d (fun _ => some p) (fun x => x.2) mark fail := by
  obtain ⟨one, z, hz, H⟩ := h
  have part {f : P × β → ℝ} (h : Fine all f) (x : P) : Fine all fun v => f (x, v) := h.comp (measurable_const.prodMk measurable_id)
  refine ⟨fun _ f => (integrate p fun v => some (f v)).getD 0, ⟨fun e _ => by rw [one e]; rfl, fun f h => H.closes _ f h, z, hz, fun x T f c u h hT hu => ?_⟩, ⟨fun e => Bool.noConfusion e, fun f h => H.closes _ f h, 1, .one, fun x T f c u h hT _ => ?_⟩⟩
  · refine (F x T _ u (H.tame _ ((part h x).scaled c) u) hT hu).trans ((H.scaled (part h x) c u).trans (congrArg some (by ring)))
  · obtain ⟨y, hy, -⟩ := H.test _ (part h x) 0
    show integrate p T = _
    rw [show T = fun v => some (c * f (x, v)) from funext hT, one_mul]
    refine (integrate_scale_test_defined _ c _ ⟨y, hy⟩).trans ?_
    rw [hy]; rfl

/-- A loop that fills a row. -/
theorem Agrees.fill [Nonempty β] {d : P → Option (D α)} {out : List β → γ} {mark : γ → α} {fail : Option α} {n : ℕ} {E : ℕ → Entry β} {p : ℕ → D β} (h : ∀ j, j < n → (E j).Law all exact (p j))
    (F : ∀ x, Filled (d x) (fun ω => mark (out (first n ω))) fail n E) : Agrees all exact d (fun _ => IndependentProduct.independent n p out) (fun x : P × (ℕ → β) => out (first n x.2)) mark fail := by
  obtain ⟨b⟩ := ‹Nonempty β›
  let ω : ℕ → β := fun _ => b
  have h' := fun j hj => (h j hj).2
  choose! z hz using h'
  have H := fun j hj => (hz j hj).2
  have fine {f : P × (ℕ → β) → ℝ} (h : Fine all f) : Fine all fun x => mean p n 0 (fun ω => f (x, ω)) ω := (mean_fine H h n 0 (Nat.zero_add n)).comp (measurable_id.prodMk measurable_const)
  refine ⟨fun _ f => mean p n 0 f ω, ⟨fun e _ => mean_one (fun j hj => (h j hj).1 e) n 0 (Nat.zero_add n) ω, fun _ => fine, whole z n 0, whole_fits (fun j hj => (hz j hj).1) n 0 (Nat.zero_add n), fun x T f c u hf hT hu => ?_⟩,
    ⟨fun e => Bool.noConfusion e, fun _ => fine, 1, .one, fun x T f c u hf hT _ => ?_⟩⟩
  · obtain ⟨v, w⟩ := spec H hf c x n 0 (Nat.zero_add n)
    rw [← v u]
    exact F x T _ u hT hu (w u) ω
  · rw [one_mul]
    exact product_test H hf hT n 0 (Nat.zero_add n) ω
end

/-! The law. -/

section
variable {Ω : Type} [MeasurableSpace Ω] [Nonempty Ω] {law : Option (D γ)} {out : Unit × Ω → γ}

private theorem one_failure {t : α → ℝ} {b : α} : ∀ a ∈ some b, (fun x => some (t x)) a = some (t b) := fun _ h => by cases h; rfl

private theorem mass {all : Bool} {d : Option (D α)} {out : Unit × Ω → α} {fail : Option α} {μ : Unit → (Ω → ℝ) → ℝ} (one : μ () (fun _ => 1) = 1) {z : ℝ}
    (a : ∀ (x : Unit) (T : α → Option ℝ) (f : Unit × Ω → ℝ) (c u : ℝ), Fine all f → (∀ ω, T (out (x, ω)) = some (c * f (x, ω))) → (∀ a ∈ fail, T a = some u) → Obs d T (some (c * (z * μ x fun ω => f (x, ω))))) :
    massValue d = some z :=
  (a () (fun _ => some 1) (fun _ => 1) 1 1 (.constant 1) (fun _ => congrArg some (one_mul 1).symm) fun _ _ => rfl).trans (congrArg some (by rw [one, one_mul, mul_one]))

private theorem compared {all : Bool} {d : Option (D α)} {mark : γ → α} {fail : Option α} {μ : Unit → (Ω → ℝ) → ℝ} {z : ℝ}
    (a : ∀ (x : Unit) (T : α → Option ℝ) (f : Unit × Ω → ℝ) (c u : ℝ), Fine all f → (∀ ω, T (mark (out (x, ω))) = some (c * f (x, ω))) → (∀ a ∈ fail, T a = some u) → Obs d T (some (c * (z * μ x fun ω => f (x, ω)))))
    (B : Shares all true (fun _ => law) out none μ) {t : α → ℝ} {u : ℝ} (hu : ∀ a ∈ fail, (fun x => some (t x)) a = some u) (ht : Fine all fun x => t (mark (out x))) :
    ∃ v, law.bind (fun e => integrate e fun x => some (t (mark x))) = some v ∧ d.bind (fun e => integrate e fun x => some (t x)) = some (z * v) := by
  obtain ⟨y, hy, b⟩ := B.tests
  have one := hy.2 rfl
  subst one
  refine ⟨_, (b () _ (fun x => t (mark (out x))) 1 0 ht (fun _ => congrArg some (one_mul _).symm) fun _ h => no_failure h).trans (congrArg some ((one_mul _).trans (one_mul _))), ?_⟩
  exact (a () _ (fun x => t (mark (out x))) 1 u ht (fun _ => congrArg some (one_mul _).symm) hu).trans (congrArg some (one_mul _))

private theorem marked {t : D γ → ℝ} {v : ℝ} (h : law.bind (fun e => integrate e fun x => some (t (.dirac x))) = some v) : (withFailure law 0).bind (fun e => integrate e fun x => some (t x)) = some v := by
  unfold withFailure
  rw [integrate_addValue, MixtureObservation.bind_test]
  show Value.add (law.bind fun e => integrate e fun x => some (t (.dirac x))) (some (0 * t .zero)) = some v
  rw [h, zero_mul]
  exact congrArg some (add_zero v)

private theorem scaled {d : Option (D α)} {t : α → ℝ} {z v : ℝ} (hz : z ≠ 0) (h : d.bind (fun e => integrate e fun x => some (t x)) = some (z * v)) : (scaleValue (some z⁻¹) d).bind (fun e => integrate e fun x => some (t x)) = some v := by
  rw [integrate_scaleValue, h]
  exact congrArg some (inv_mul_cancel_left₀ hz v)

theorem Agrees.normalized {d : Option (D γ)} (A : Agrees true false (fun _ => d) (fun _ => law) out (fun x => x) none) : Normalized d law := by
  obtain ⟨μ, a, b⟩ := A
  obtain ⟨z, hz, t⟩ := a.tests
  refine ⟨z, hz.1, mass (out := out) (fail := none) (a.unit rfl ()) t, fun f => ?_⟩
  obtain ⟨v, h, k⟩ := compared (mark := fun x => x) (out := out) (t := f) (u := 0) t b (fun _ h => no_failure h) fun e => Bool.noConfusion e
  exact (scaled hz.1.ne' k).trans h.symm
theorem Agrees.marked_normalized {d : Option (D (D γ))} (A : Agrees true false (fun _ => d) (fun _ => law) out .dirac (some .zero)) : Normalized d (withFailure law 0) := by
  obtain ⟨μ, a, b⟩ := A
  obtain ⟨z, hz, t⟩ := a.tests
  refine ⟨z, hz.1, mass (out := fun x => .dirac (out x)) (fail := some .zero) (a.unit rfl ()) t, fun f => ?_⟩
  obtain ⟨v, h, k⟩ := compared (mark := .dirac) (out := out) (t := f) t b one_failure fun e => Bool.noConfusion e
  exact (scaled hz.1.ne' k).trans (marked h).symm
theorem Agrees.total {d : Option (D γ)} (A : Agrees true true (fun _ => d) (fun _ => law) out (fun x => x) none) : TotalEq d law := fun f => by
  obtain ⟨μ, a, b⟩ := A
  obtain ⟨z, hz, t⟩ := a.tests
  have one := hz.2 rfl
  subst one
  obtain ⟨v, h, k⟩ := compared (mark := fun x => x) (out := out) (t := f) (u := 0) t b (fun _ h => no_failure h) fun e => Bool.noConfusion e
  exact (k.trans (congrArg some (one_mul v))).trans h.symm
theorem Agrees.marked_total {d : Option (D (D γ))} (A : Agrees true true (fun _ => d) (fun _ => law) out .dirac (some .zero)) : TotalEq d (withFailure law 0) := fun f => by
  obtain ⟨μ, a, b⟩ := A
  obtain ⟨z, hz, t⟩ := a.tests
  have one := hz.2 rfl
  subst one
  obtain ⟨v, h, k⟩ := compared (mark := .dirac) (out := out) (t := f) t b one_failure fun e => Bool.noConfusion e
  exact (k.trans (congrArg some (one_mul v))).trans (marked h).symm

section
variable [MeasurableSpace γ] (m : Measurable out)
include m

private theorem fine {t : γ → ℝ} (h : Measurable t) (b : ∃ C, ∀ x, ‖t x‖ ≤ C) : Fine false fun x => t (out x) := fun _ => ⟨h.comp m, b.imp fun _ hC _ => hC _⟩

theorem Agrees.image_normalized {d : Option (D γ)} (A : Agrees false false (fun _ => d) (fun _ => law) out (fun x => x) none) : ImageNormalized d law := by
  obtain ⟨μ, a, b⟩ := A
  obtain ⟨z, hz, t⟩ := a.tests
  refine ⟨z, hz.1, mass (out := out) (fail := none) (a.unit rfl ()) t, fun f hf hb => ?_⟩
  obtain ⟨v, h, k⟩ := compared (mark := fun x => x) (out := out) (t := f) (u := 0) t b (fun _ h => no_failure h) (fine m hf hb)
  exact (scaled hz.1.ne' k).trans h.symm
theorem Agrees.marked_image_normalized {d : Option (D (D γ))} (A : Agrees false false (fun _ => d) (fun _ => law) out .dirac (some .zero)) : MarkedImageNormalized d (withFailure law 0) := by
  obtain ⟨μ, a, b⟩ := A
  obtain ⟨z, hz, t⟩ := a.tests
  refine ⟨z, hz.1, mass (out := fun x => .dirac (out x)) (fail := some .zero) (a.unit rfl ()) t, fun f hf hb => ?_⟩
  obtain ⟨v, h, k⟩ := compared (mark := .dirac) (out := out) (t := f) t b one_failure (fine (t := fun x => f (.dirac x)) m hf hb)
  exact (scaled hz.1.ne' k).trans (marked h).symm
theorem Agrees.image {d : Option (D γ)} (A : Agrees false true (fun _ => d) (fun _ => law) out (fun x => x) none) : ImageEq d law := fun f hf hb => by
  obtain ⟨μ, a, b⟩ := A
  obtain ⟨z, hz, t⟩ := a.tests
  have one := hz.2 rfl
  subst one
  obtain ⟨v, h, k⟩ := compared (mark := fun x => x) (out := out) (t := f) (u := 0) t b (fun _ h => no_failure h) (fine m hf hb)
  exact (k.trans (congrArg some (one_mul v))).trans h.symm
theorem Agrees.marked_image {d : Option (D (D γ))} (A : Agrees false true (fun _ => d) (fun _ => law) out .dirac (some .zero)) : MarkedImageEq d (withFailure law 0) := fun f hf hb => by
  obtain ⟨μ, a, b⟩ := A
  obtain ⟨z, hz, t⟩ := a.tests
  have one := hz.2 rfl
  subst one
  obtain ⟨v, h, k⟩ := compared (mark := .dirac) (out := out) (t := f) t b one_failure (fine (t := fun x => f (.dirac x)) m hf hb)
  exact (k.trans (congrArg some (one_mul v))).trans (marked h).symm
end
end
/-! Rows as values. -/

/-- A row as a value: its length, and what stands at every place. -/
abbrev Row (β : Type) := ℕ × (Fin 1 → ℕ → Option β)
def row (xs : List β) : Row β := (xs.length, ![fun i => xs[i]?])

theorem row_first (n : ℕ) (ω : ℕ → β) : row (first n ω) = (n, ![cells (fun _ => none) n ω]) := by
  unfold row
  rw [first_length]
  exact congrArg (fun g => (n, ![g])) (funext fun i => first_get n ω i)
/-- Behind the row there is nothing. -/
theorem row_done {r : ℕ → Option β} {n : ℕ} (h : ∀ i, n ≤ i → r i = none) (ω : ℕ → β) : (n, ![cells r n ω]) = row (first n ω) := by
  rw [row_first]
  refine congrArg (fun g => (n, ![g])) (funext fun i => ?_)
  unfold cells
  split_ifs with k
  · rfl
  · exact h i (Nat.not_lt.1 k)

/-- A row that a loop has filled. -/
theorem Filled.done {r : ℕ → Option β} {n : ℕ} (h : ∀ i, n ≤ i → r i = none) {d : Option (D α)} {mark : Row β → α} {fail : Option α} {E : ℕ → Entry β}
    (F : Filled d (fun ω => mark (n, ![cells r n ω])) fail n E) : Filled d (fun ω => mark (row (first n ω))) fail n E := by
  rw [show (fun ω => mark (row (first n ω))) = fun ω => mark (n, ![cells r n ω]) from funext fun ω => congrArg mark (row_done h ω).symm]
  exact F

/-- A row without draws. Its entries are programs that return one value. -/
theorem Filled.certain {d : Option (D α)} {mark : Row β → α} {fail : Option α} {n : ℕ} {E : ℕ → Entry β} {g : ℕ → Option β} (v : ℕ → β) (hd : d = some (.dirac (mark (n, ![g]))))
    (hg : ∀ i, g i = if i < n then some (v i) else none) (hE : ∀ j, j < n → ∀ f u, (E j).test f u = some (f (v j))) : Filled d (fun ω => mark (row (first n ω))) fail n E := by
  intro T f u hT _ _ ω
  have values : ∀ r j, j + r = n → ∀ ω : ℕ → β, value E u r j f ω = f fun i => if j ≤ i ∧ i < n then v i else ω i := by
    intro r
    induction r with
    | zero =>
      intro j e ω
      refine congrArg f (funext fun i => (if_neg fun h => ?_).symm)
      omega
    | succ r ih =>
      intro j e ω
      show ((E j).test _ u).getD 0 = _
      rw [hE j (by omega)]
      refine (ih (j+1) (by omega) _).trans (congrArg f (funext fun i => ?_))
      by_cases h : i = j
      · subst h; rw [if_neg (by omega), if_pos (by omega), update_self]
      · rw [update_of_ne h]
        by_cases h' : j + 1 ≤ i ∧ i < n
        · rw [if_pos h', if_pos (by omega)]
        · rw [if_neg h', if_neg (by omega)]
  subst hd
  show T (mark (n, ![g])) = _
  rw [values n 0 (Nat.zero_add n), ← hT]
  show _ = T (mark (row (first n _)))
  rw [row_first]
  refine congrArg (fun g => T (mark (n, ![g]))) (funext fun i => ?_)
  rw [hg]
  show (if i < n then some (v i) else none) = if i < n then some (if 0 ≤ i ∧ i < n then v i else ω i) else none
  by_cases h : i < n
  · rw [if_pos h, if_pos h, if_pos ⟨Nat.zero_le i, h⟩]
  · rw [if_neg h, if_neg h]

/-- What can be missing: a set is measurable if it is so without that. -/
instance optional [MeasurableSpace β] : MeasurableSpace (Option β) := MeasurableSpace.map some inferInstance
theorem measurable_some [MeasurableSpace β] : Measurable (some : β → Option β) := fun _ h => h

theorem measurable_row [MeasurableSpace β] (n : ℕ) : Measurable fun ω : ℕ → β => row (first n ω) := by
  simp_rw [row_first]
  refine measurable_const.prodMk (measurable_pi_iff.2 fun k => ?_)
  obtain rfl : k = 0 := Subsingleton.elim k 0
  refine measurable_pi_iff.2 fun i => ?_
  show Measurable fun ω : ℕ → β => if i < n then some (ω i) else none
  split_ifs
  · exact measurable_some.comp (measurable_pi_apply i)
  · exact measurable_const

/-! What is known of an entry, by the law of its program. -/

section
variable {E : Entry β} {p : D β}

/-- A program without negative weights has all tests of the labels. -/
theorem label_value [Values] {e : Program} (pos : e.Positive) {M : ℝ} (mass : e.test one [] = some M) (g : Label → ℝ) : ∃ r, e.test (fun v _ => g v) [] = some r := by
  let G : Label → ℝ := fun v => if ∃ l ∈ e.leaves, l.v = v then g v else 0
  have mild : Mild fun v _ => G v := ⟨fun _ => measurable_const, (e.leaves.map fun l => |g l.v|).sum, fun v _ => by
    show |if ∃ l ∈ e.leaves, l.v = v then g v else 0| ≤ _
    have pos : ∀ x ∈ e.leaves.map fun l => |g l.v|, 0 ≤ x := fun x hx => by obtain ⟨l, _, rfl⟩ := List.mem_map.1 hx; exact abs_nonneg _
    split_ifs with h
    · obtain ⟨l, hl, rfl⟩ := h
      exact List.single_le_sum pos _ (List.mem_map_of_mem (f := fun l : Leaf => |g l.v|) hl)
    · rw [abs_zero]; exact List.sum_nonneg pos⟩
  refine ⟨_, (test_same fun l hl => funext fun _ => ?_).trans (Program.settled pos mass mild).1⟩
  exact (if_pos ⟨l, hl, rfl⟩).symm

private theorem source_mass {z : ℝ} (h : massValue E.source = some z) : (letI : Values := .of E.values; E.program.test one []) = some z := by
  letI : Values := .of E.values
  exact (made_test (make := E.make) (t := fun _ => some 1) (F := one) (fun _ _ => rfl) E.program []).symm.trans h

/-- The value of a test, by that of the law. -/
private theorem scaled_test (s : sure E.program = true) {z : ℝ} (hz : 0 < z) {f : β → ℝ} {u r : ℝ} (e : E.test f u = some r)
    (h : ((scaleValue (some z⁻¹) E.source).bind fun a => integrate a fun x => some (f x)) = integrate p fun x => some (f x)) : ∃ x, integrate p (fun v => some (f v)) = some x ∧ E.test f u = some (z * x) := by
  rw [integrate_scaleValue, Entry.source_test s f u, e] at h
  exact ⟨z⁻¹ * r, h.symm, e.trans (congrArg some (mul_inv_cancel_left₀ hz.ne' r).symm)⟩


private theorem scaled_one (d : Option (D α)) (t : α → ℝ) : ((scaleValue (some (1 : ℝ)⁻¹) d).bind fun a => integrate a fun x => some (t x)) = d.bind fun a => integrate a fun x => some (t x) := by
  rw [integrate_scaleValue, inv_one]
  cases d.bind fun a => integrate a fun x => some (t x) with
  | none => rfl
  | some x => exact congrArg some (one_mul x)

private theorem present {q : Option (D β)} (h : massValue q = some r) : q = some (q.getD .zero) := by
  cases q with
  | none => cases h
  | some _ => rfl

variable [MeasurableSpace β]

private theorem Entry.finite_scaled (s : sure E.program = true) (still : ∀ v x y, E.make v x = E.make v y) (pos : @Program.Positive (.of E.values) E.program) {z M : ℝ} (hz : 0 < z) (m : massValue E.source = some M)
    (t : TotalEq (scaleValue (some z⁻¹) E.source) (some p)) : E.Has true z p := by
  letI : Values := .of E.values
  have fixed (f : β → ℝ) (u : ℝ) : E.asked f u = fun v _ => E.asked f u v fun _ => 0 := by
    funext v x
    match v with
    | [] | [_] => exact congrArg f (still _ _ _)
    | _ :: _ :: _ => rfl
  refine ⟨fun f _ u => ?_, fun f _ u => ?_, fun _ _ _ _ e => Bool.noConfusion e⟩
  · rw [fixed]; exact ⟨fun _ => measurable_const, fun v _ => ⟨|E.asked f u v fun _ => 0|, fun _ _ => le_rfl⟩⟩
  · obtain ⟨r, hr⟩ := label_value pos (source_mass m) fun v => E.asked f u v fun _ => 0
    rw [← fixed] at hr
    exact scaled_test s hz hr (t f)

/-- An entry with finitely many values. -/
theorem Entry.finite (s : sure E.program = true) (still : ∀ v x y, E.make v x = E.make v y) (pos : @Program.Positive (.of E.values) E.program) {q : Option (D β)} (h : Normalized E.source q) :
    E.Law true false (q.getD .zero) := by
  have e := present h.mass_one
  rw [e] at h
  refine ⟨fun _ => h.mass_one, ?_⟩
  obtain ⟨z, hz, m, t⟩ := h
  exact ⟨z, ⟨hz, fun e => Bool.noConfusion e⟩, finite_scaled s still pos hz m t⟩
theorem Entry.finite_raw (s : sure E.program = true) (still : ∀ v x y, E.make v x = E.make v y) (pos : @Program.Positive (.of E.values) E.program) {M : ℝ} (m : massValue E.source = some M) {q : Option (D β)} (h : TotalEq E.source q) :
    E.Law true true (q.getD .zero) := by
  have e := present (h.mass.symm.trans m)
  rw [e] at h
  exact ⟨fun e => Bool.noConfusion e, 1, .one, finite_scaled s still pos one_pos m fun f => (scaled_one _ f).trans (h f)⟩

theorem measurable_number : ∀ v, Measurable (number v) := fun _ => measurable_pi_apply 0

section
variable [Values]
private theorem total_measurable {Ω : Type} [MeasurableSpace Ω] {F : Ω → Label → (ℕ → ℝ) → ℝ} (h : ∀ v, Measurable fun p : Ω × (ℕ → ℝ) => F p.1 v p.2) (xs : List ℝ) :
    ∀ ls : List Leaf, Measurable fun ω => total (F ω) ls xs
  | [] => measurable_const
  | l :: ls => by
    refine Measurable.add ?_ (total_measurable h xs ls)
    have m : Measurable fun p : Ω × (Fin l.k → ℝ) => weigh l.ws (List.ofFn p.2 ++ xs) * F p.1 l.v (numbers l.rs (List.ofFn p.2 ++ xs)) :=
      ((weigh_measurable (front_measurable l.k xs) l.ws).comp measurable_snd).mul
        ((h l.v).comp (measurable_fst.prodMk ((measurable_pi_iff.2 fun i => term_measurable (front_measurable l.k xs) (l.rs.getD i .zero)).comp measurable_snd)))
    exact m.stronglyMeasurable.integral_prod_right'.measurable

private theorem total_bounded {F : Label → (ℕ → ℝ) → ℝ} {C : ℝ} (hF : ∀ v x, |F v x| ≤ C) (xs : List ℝ) : ∀ ls : List Leaf, (∀ l ∈ ls, ∀ vs, 0 ≤ weigh l.ws vs) → (∀ l ∈ ls, Good l.k (l.value one) xs) →
    |total F ls xs| ≤ C * total one ls xs
  | [], _, _ => by simp [total]
  | l :: ls, pos, good => by
    show |over l.k (l.value F) xs + total F ls xs| ≤ C * (over l.k (l.value one) xs + total one ls xs)
    rw [mul_add]
    refine (abs_add _ _).trans (add_le_add ?_ (total_bounded hF xs ls (fun m hm => pos m (List.mem_cons_of_mem _ hm)) fun m hm => good m (List.mem_cons_of_mem _ hm)))
    have g : Integrable fun v : Fin l.k → ℝ => C * l.value one (List.ofFn v ++ xs) := (good l List.mem_cons_self).const_mul C
    have e : C * over l.k (l.value one) xs = ∫ v : Fin l.k → ℝ, C * l.value one (List.ofFn v ++ xs) := (integral_const_mul (μ := volume) C fun v : Fin l.k → ℝ => l.value one (List.ofFn v ++ xs)).symm
    rw [e]
    show ‖∫ v : Fin l.k → ℝ, l.value F (List.ofFn v ++ xs)‖ ≤ _
    refine norm_integral_le_of_norm_le g (.of_forall fun v => ?_)
    show |weigh l.ws _ * F l.v _| ≤ C * (weigh l.ws _ * 1)
    have w := pos l List.mem_cons_self (List.ofFn v ++ xs)
    rw [abs_mul, abs_of_nonneg w, mul_one, mul_comm C]
    exact mul_le_mul_of_nonneg_left (hF _ _) w
end

private theorem Entry.bounded_scaled (s : sure E.program = true) (measurable : ∀ v, Measurable (E.make v)) (pos : @Program.Positive (.of E.values) E.program) {z M : ℝ} (hz : 0 < z) (m : massValue E.source = some M)
    (t : ImageEq (scaleValue (some z⁻¹) E.source) (some p)) : E.Has false z p := by
  letI : Values := .of E.values
  have mass := source_mass m
  have asked {f : β → ℝ} (h : Fine false f) (u : ℝ) : Mild (E.asked f u) := by
    obtain ⟨hf, C, hC⟩ := h rfl
    refine ⟨fun v => ?_, max C |u|, fun v x => ?_⟩
    · match v with
      | [] | [_] => exact hf.comp (measurable _)
      | _ :: _ :: _ => exact measurable_const
    · match v with
      | [] | [_] => exact (hC _).trans (le_max_left _ _)
      | _ :: _ :: _ => exact le_max_right _ _
  have value (f : β → ℝ) (h : Fine false f) (u : ℝ) : E.test f u = some (total (E.asked f u) E.program.leaves []) := (Program.settled pos mass (asked h u)).1
  have test (f : β → ℝ) (h : Fine false f) (u : ℝ) : ∃ x, integrate p (fun v => some (f v)) = some x ∧ E.test f u = some (z * x) := scaled_test s hz (value f h u) (t f (h rfl).1 (h rfl).2)
  refine ⟨fun f h u => (asked h u).tame, test, fun P _ f h _ => ?_⟩
  have part (x : P) : Fine false fun v => f (x, v) := h.comp (measurable_const.prodMk measurable_id)
  have same (x : P) : (integrate p fun v => some (f (x, v))).getD 0 = z⁻¹ * total (E.asked (fun v => f (x, v)) 0) E.program.leaves [] := by
    obtain ⟨y, hy, e⟩ := test _ (part x) 0
    rw [value _ (part x)] at e
    rw [hy, Option.some.inj e]
    exact (inv_mul_cancel_left₀ hz.ne' y).symm
  obtain ⟨hf, C, hC⟩ := h rfl
  simp_rw [same]
  refine ⟨(total_measurable (F := fun x => E.asked (fun v => f (x, v)) 0) (fun v => ?_) [] E.program.leaves).const_mul _, |z⁻¹| * (max C |0| * total one E.program.leaves []), fun x => ?_⟩
  · match v with
    | [] | [_] => exact hf.comp (measurable_fst.prodMk ((measurable _).comp measurable_snd))
    | _ :: _ :: _ => exact measurable_const
  · rw [abs_mul]
    refine mul_le_mul_of_nonneg_left (total_bounded (fun v y => ?_) [] _ (weigh_nonneg pos) (Program.settled pos mass mild_one).2) (abs_nonneg _)
    match v with
    | [] | [_] => exact (hC _).trans (le_max_left _ _)
    | _ :: _ :: _ => exact le_max_right _ _

/-- An entry with values of any kind, for bounded functions. -/
theorem Entry.bounded (s : sure E.program = true) (measurable : ∀ v, Measurable (E.make v)) (pos : @Program.Positive (.of E.values) E.program) {q : Option (D β)} (h : ImageNormalized E.source q) :
    E.Law false false (q.getD .zero) := by
  obtain ⟨z, hz, m, t⟩ := h
  have one : massValue q = some 1 := by
    have e := t (fun _ => 1) measurable_const ⟨‖(1 : ℝ)‖, fun _ => le_rfl⟩
    rw [integrate_scaleValue] at e
    have m : (E.source.bind fun a => integrate a fun _ => some 1) = some z := m
    rw [m] at e
    exact e.symm.trans (congrArg some (inv_mul_cancel₀ hz.ne'))
  have e := present one
  rw [e] at t one
  exact ⟨fun _ => one, z, ⟨hz, fun e => Bool.noConfusion e⟩, bounded_scaled s measurable pos hz m t⟩
theorem Entry.bounded_raw (s : sure E.program = true) (measurable : ∀ v, Measurable (E.make v)) (pos : @Program.Positive (.of E.values) E.program) {M : ℝ} (m : massValue E.source = some M) {q : Option (D β)} (h : ImageEq E.source q) :
    E.Law false true (q.getD .zero) := by
  have e := present ((h (fun _ => 1) measurable_const ⟨‖(1 : ℝ)‖, fun _ => le_rfl⟩).symm.trans m)
  rw [e] at h
  exact ⟨fun e => Bool.noConfusion e, 1, .one, bounded_scaled s measurable pos one_pos m fun f hf hb => (scaled_one _ f).trans (h f hf hb)⟩

/-- For an entry in a case of the parameters, where parts of the program are not reached. -/
theorem Entry.Law.within {values : List ℝ} {make : Label → (ℕ → ℝ) → β} {e e' : Program} [K : Knowledge] [S : @Sound (.of values) K] (reached : e.pruned = e') {all exact : Bool} (h : Entry.Law all exact ⟨values, e', make⟩ p) :
    Entry.Law all exact ⟨values, e, make⟩ p := by
  have same (f : β → ℝ) (u : ℝ) : Entry.test ⟨values, e', make⟩ f u = Entry.test ⟨values, e, make⟩ f u := by
    letI : Values := .of values
    subst reached
    exact Program.pruned_test e []
  obtain ⟨one, z, hz, H⟩ := h
  exact ⟨one, z, hz, H.tame, fun f hf u => (H.test f hf u).imp fun x hx => ⟨hx.1, (same f u).symm.trans hx.2⟩, H.closes⟩
end

/-! The means of the numbers that are drawn. -/

/-- The mean of the function `g` of all that is drawn is `m`, and for the same factor all of it has a mass. -/
def Averages (exact : Bool) {P Ω : Type} (d : P → Option (D α)) (out : P × Ω → α) (fail : Option α) (g : P × Ω → ℝ) (m : P → ℝ) : Prop :=
  ∃ z, Fits exact z ∧ ∀ (x : P) (T : α → Option ℝ) (c u : ℝ), (∀ a ∈ fail, T a = some u) →
    ((∀ ω, T (out (x, ω)) = some c) → Obs (d x) T (some (c * z))) ∧ ((∀ ω, T (out (x, ω)) = some (c * g (x, ω))) → Obs (d x) T (some (c * (z * m x))))

section
variable {exact : Bool} {P Ω Ω' α' : Type} {d : P → Option (D α)} {out : P × Ω → α} {fail : Option α}

theorem Averages.point {out : P × Unit → α} {g : P × Unit → ℝ} (h : ∀ x, d x = some (.dirac (out (x, ())))) : Averages exact d out fail g fun x => g (x, ()) :=
  ⟨1, .one, fun x T c u _ => ⟨fun hT => by rw [mul_one]; show (d x).bind _ = _; rw [h x]; exact hT (), fun hT => by rw [one_mul]; show (d x).bind _ = _; rw [h x]; exact hT ()⟩⟩
private theorem averages_bind {m' : P × Ω → ℝ} {m : P → ℝ} (A : Averages exact d out fail m' m) {k : P → α → Option (D α')} {out' : (P × Ω) × Ω' → α'} {fail' : Option α'} {g : P × (Ω × Ω') → ℝ}
    (B : Averages exact (fun x : P × Ω => k x.1 (out x)) out' fail' (fun x => g (x.1.1, (x.1.2, x.2))) m') (hf : ∀ a ∈ fail, ∀ x, ∃ b ∈ fail', k x a = some (.dirac b)) :
    Averages exact (fun x => bindValue (d x) (some (k x))) (fun x : P × (Ω × Ω') => out' ((x.1, x.2.1), x.2.2)) fail' g m := by
  obtain ⟨z, hz, a⟩ := A
  obtain ⟨z', hz', b⟩ := B
  refine ⟨z * z', hz.mul hz', fun x T c u hu => ?_⟩
  have failed : ∀ a ∈ fail, ((k x a).bind fun e => integrate e T) = some u := fun a ha => by
    obtain ⟨b, hb, e⟩ := hf a ha x
    rw [e]; exact hu b hb
  constructor <;> intro hT <;> refine (MixtureObservation.bind_test _ _ _).trans ?_
  · exact ((a x _ (c * z') u failed).1 fun ω => (b (x, ω) T c u hu).1 fun ω' => hT (ω, ω')).trans (congrArg some (by ring))
  · exact ((a x _ (c * z') u failed).2 fun ω => ((b (x, ω) T c u hu).2 fun ω' => hT (ω, ω')).trans (congrArg some (by ring))).trans (congrArg some (by ring))
private theorem averages_pass {g : P × Ω → ℝ} {m : P → ℝ} (A : Averages exact d out fail g m) {k : P → α → Option (D α')} {out' : P × Ω → α'} {fail' : Option α'} (h : ∀ x, k x.1 (out x) = some (.dirac (out' x)))
    (hf : ∀ a ∈ fail, ∀ x, ∃ b ∈ fail', k x a = some (.dirac b)) : Averages exact (fun x => bindValue (d x) (some (k x))) out' fail' g m := by
  obtain ⟨z, hz, a⟩ := A
  refine ⟨z, hz, fun x T c u hu => ?_⟩
  have failed : ∀ a ∈ fail, ((k x a).bind fun e => integrate e T) = some u := fun a ha => by
    obtain ⟨b, hb, e⟩ := hf a ha x
    rw [e]; exact hu b hb
  constructor <;> intro hT <;> refine (MixtureObservation.bind_test _ _ _).trans ?_
  · exact (a x _ c u failed).1 fun ω => by rw [h (x, ω)]; exact hT ω
  · exact (a x _ c u failed).2 fun ω => by rw [h (x, ω)]; exact hT ω
section
variable {Γ : List Binding.Ty} {B C : Binding.Ty} {ξ : Env} {ρ : P → Binding.Env Γ} {t d d' : Binding.Expr Γ (.distribution C)} {e : Binding.Expr Γ (.distribution B)} {k : Binding.Expr (B :: Γ) (.distribution C)} {p : Binding.Expr Γ (.scalar .bool)}

theorem Averages.guard {out : P × Ω → C.denote} {fail : Option C.denote} {g : P × Ω → ℝ} {m : P → ℝ} (ht : t = .binary Binding.guardValue p d) (hp : ∀ x, p.evalDirect ξ (ρ x) = some true)
    (A : Averages exact (fun x => d.evalDirect ξ (ρ x)) out fail g m) : Averages exact (fun x => t.evalDirect ξ (ρ x)) out fail g m := by
  subst ht; rwa [show (fun x => (Binding.Expr.binary Binding.guardValue p d).evalDirect ξ (ρ x)) = fun x => d.evalDirect ξ (ρ x) from funext fun x => by show Binding.guardValue (p.evalDirect ξ (ρ x)) _ = _; rw [hp x]; rfl]
theorem Averages.yes {out : P × Ω → C.denote} {fail : Option C.denote} {g : P × Ω → ℝ} {m : P → ℝ} (ht : t = .conditional p d d') (hp : ∀ x, p.evalDirect ξ (ρ x) = some true)
    (A : Averages exact (fun x => d.evalDirect ξ (ρ x)) out fail g m) : Averages exact (fun x => t.evalDirect ξ (ρ x)) out fail g m := by
  subst ht; rwa [show (fun x => (Binding.Expr.conditional p d d').evalDirect ξ (ρ x)) = fun x => d.evalDirect ξ (ρ x) from funext fun x => by show Binding.conditionalValue (p.evalDirect ξ (ρ x)) _ _ = _; rw [hp x]; rfl]
theorem Averages.no {out : P × Ω → C.denote} {fail : Option C.denote} {g : P × Ω → ℝ} {m : P → ℝ} (ht : t = .conditional p d' d) (hp : ∀ x, p.evalDirect ξ (ρ x) = some false)
    (A : Averages exact (fun x => d.evalDirect ξ (ρ x)) out fail g m) : Averages exact (fun x => t.evalDirect ξ (ρ x)) out fail g m := by
  subst ht; rwa [show (fun x => (Binding.Expr.conditional p d' d).evalDirect ξ (ρ x)) = fun x => d.evalDirect ξ (ρ x) from funext fun x => by show Binding.conditionalValue (p.evalDirect ξ (ρ x)) _ _ = _; rw [hp x]; rfl]
theorem Averages.bind {out : P × Ω → B.denote} {fail : Option B.denote} {m' : P × Ω → ℝ} {m : P → ℝ} {out' : (P × Ω) × Ω' → C.denote} {fail' : Option C.denote} {g : P × (Ω × Ω') → ℝ}
    (ht : t = .binary bindValue e (.lam k)) (A : Averages exact (fun x => e.evalDirect ξ (ρ x)) out fail m' m)
    (K : Averages exact (fun x : P × Ω => k.evalDirect ξ (Binding.Env.cons (some (out x)) (ρ x.1))) out' fail' (fun x => g (x.1.1, (x.1.2, x.2))) m')
    (hf : ∀ a ∈ fail, ∀ x, ∃ b ∈ fail', k.evalDirect ξ (Binding.Env.cons (some a) (ρ x)) = some (.dirac b)) :
    Averages exact (fun x => t.evalDirect ξ (ρ x)) (fun x : P × (Ω × Ω') => out' ((x.1, x.2.1), x.2.2)) fail' g m := by
  subst ht; exact averages_bind A (k := fun x v => k.evalDirect ξ (Binding.Env.cons (some v) (ρ x))) K hf
theorem Averages.pass {out : P × Ω → B.denote} {fail : Option B.denote} {g : P × Ω → ℝ} {m : P → ℝ} {out' : P × Ω → C.denote} {fail' : Option C.denote}
    (ht : t = .binary bindValue e (.lam k)) (A : Averages exact (fun x => e.evalDirect ξ (ρ x)) out fail g m) (h : ∀ x, k.evalDirect ξ (Binding.Env.cons (some (out x)) (ρ x.1)) = some (.dirac (out' x)))
    (hf : ∀ a ∈ fail, ∀ x, ∃ b ∈ fail', k.evalDirect ξ (Binding.Env.cons (some a) (ρ x)) = some (.dirac b)) : Averages exact (fun x => t.evalDirect ξ (ρ x)) out' fail' g m := by
  subst ht; exact averages_pass A (k := fun x v => k.evalDirect ξ (Binding.Env.cons (some v) (ρ x))) h hf
end

theorem Averages.mean {d : Option (D α)} {out : Unit × Ω → α} {m : ℝ} (g : α → ℝ) (A : Averages false (fun _ => d) out none (fun x => g (out x)) fun _ => m) : ConditionalMean d g m := by
  obtain ⟨z, hz, a⟩ := A
  have a := fun T c => a () T c 0 fun _ h => by cases h
  exact ⟨z, hz.1, ((a (fun _ => some 1) 1).1 fun _ => rfl).trans (congrArg some (one_mul z)), ((a (fun x => some (g x)) 1).2 fun _ => congrArg some (one_mul _).symm).trans (congrArg some (one_mul _))⟩
theorem Averages.marked_mean {d : Option (D (D α))} {out : Unit × Ω → α} {m : ℝ} (g : α → ℝ) (A : Averages false (fun _ => d) (fun x => .dirac (out x)) (some .zero) (fun x => g (out x)) fun _ => m) :
    ConditionalMean (bindValue d (some some)) g m := by
  obtain ⟨z, hz, a⟩ := A
  have a := fun (t : α → ℝ) c => a () (fun e => integrate e fun x => some (t x)) c 0 fun _ h => by cases h; rfl
  exact ⟨z, hz.1, (MixtureObservation.bind_test d some _).trans (((a (fun _ => 1) 1).1 fun _ => rfl).trans (congrArg some (one_mul z))),
    (MixtureObservation.bind_test d some _).trans (((a g 1).2 fun _ => congrArg some (one_mul _).symm).trans (congrArg some (one_mul _)))⟩
theorem Averages.raw {d : Option (D α)} {out : Unit × Ω → α} {m : ℝ} (g : α → ℝ) (A : Averages true (fun _ => d) out none (fun x => g (out x)) fun _ => m) : RawIntegral d g m := by
  obtain ⟨z, hz, a⟩ := A
  have one := hz.2 rfl
  subst one
  exact ((a () (fun x => some (g x)) 1 0 fun _ h => by cases h).2 fun _ => congrArg some (one_mul _).symm).trans (congrArg some ((one_mul _).trans (one_mul _)))
theorem Averages.marked_raw {d : Option (D (D α))} {out : Unit × Ω → α} {m : ℝ} (g : α → ℝ) (A : Averages true (fun _ => d) (fun x => .dirac (out x)) (some .zero) (fun x => g (out x)) fun _ => m) :
    RawIntegral (bindValue d (some some)) g m := by
  obtain ⟨z, hz, a⟩ := A
  have one := hz.2 rfl
  subst one
  exact (MixtureObservation.bind_test d some _).trans (((a () (fun e => integrate e fun x => some (g x)) 1 0 fun _ h => by cases h; rfl).2 fun _ => congrArg some (one_mul _).symm).trans (congrArg some ((one_mul _).trans (one_mul _))))
end

/-- What is said of the mean of a function of an entry. The mass is one, if this is the integral. -/
def Entry.Mean (exact : Bool) (E : Entry β) (g : β → ℝ) (m : ℝ) : Prop :=
  (∀ c u, Tame (E.asked (fun v => c * g v) u)) ∧ ∃ z, Fits exact z ∧ ∀ c u, E.test (fun _ => c) u = some (c * z) ∧ E.test (fun v => c * g v) u = some (c * (z * m))

theorem Entry.tame_const (E : Entry β) (c u : ℝ) : Tame (E.asked (fun _ => c) u) :=
  ⟨fun v => by match v with | [] | [_] | _ :: _ :: _ => exact measurable_const, fun v _ => ⟨max |c| |u|, fun _ _ => by match v with | [] | [_] => exact le_max_left _ _ | _ :: _ :: _ => exact le_max_right _ _⟩⟩
theorem Entry.tame_still {E : Entry β} (still : ∀ v x y, E.make v x = E.make v y) (f : β → ℝ) (u : ℝ) : Tame (E.asked f u) := by
  have fixed : E.asked f u = fun v _ => E.asked f u v fun _ => 0 := by
    funext v x
    match v with
    | [] | [_] => exact congrArg f (still _ _ _)
    | _ :: _ :: _ => rfl
  rw [fixed]
  exact ⟨fun _ => measurable_const, fun v _ => ⟨|E.asked f u v fun _ => 0|, fun _ _ => le_rfl⟩⟩
theorem Entry.tame_number (values : List ℝ) (e : Program) (c u : ℝ) : Tame (Entry.asked ⟨values, e, number⟩ (fun v => c * v) u) := by
  refine ⟨fun v => ?_, fun v r => ⟨max (|c| * r) |u|, fun x hx => ?_⟩⟩
  · match v with
    | [] | [_] => exact Measurable.const_mul (f := fun x : ℕ → ℝ => x 0) (measurable_pi_apply 0) c
    | _ :: _ :: _ => exact measurable_const
  · match v with
    | _ :: _ :: _ => exact le_max_right _ _
    | [] | [_] =>
      refine le_trans ?_ (le_max_left _ _)
      show |c * x 0| ≤ _
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hx 0) (abs_nonneg c)

private theorem scaled_mean {E : Entry β} (s : sure E.program = true) {g : β → ℝ} {x : ℝ} (h : Obs E.source (fun v => some (g v)) (some x)) (c u : ℝ) : E.test (fun v => c * g v) u = some (c * x) := by
  rw [← Entry.source_test s (fun v => c * g v) u]
  cases hs : E.source with
  | none => rw [hs] at h; cases h
  | some a =>
    rw [hs] at h
    have h : integrate a (fun v => some (g v)) = some x := h
    have e := integrate_scale_test_defined a c (fun v => some (g v)) ⟨x, h⟩
    rw [h] at e
    exact e

theorem Entry.mean {E : Entry β} (s : sure E.program = true) {g : β → ℝ} {m : ℝ} (tame : ∀ c u, Tame (E.asked (fun v => c * g v) u)) (h : ConditionalMean E.source g m) : E.Mean false g m := by
  obtain ⟨z, hz, one, h⟩ := h
  refine ⟨tame, z, ⟨hz, fun e => Bool.noConfusion e⟩, fun c u => ⟨?_, scaled_mean s h c u⟩⟩
  refine (congrArg (fun f => E.test f u) (funext fun _ => (mul_one c).symm)).trans (scaled_mean s (g := fun _ => 1) one c u)
theorem Entry.raw_mean {E : Entry β} (s : sure E.program = true) {g : β → ℝ} {m : ℝ} (tame : ∀ c u, Tame (E.asked (fun v => c * g v) u)) (one : massValue E.source = some 1) (h : RawIntegral E.source g m) : E.Mean true g m := by
  refine ⟨tame, 1, .one, fun c u => ⟨?_, by rw [one_mul]; exact scaled_mean s h c u⟩⟩
  refine (congrArg (fun f => E.test f u) (funext fun _ => (mul_one c).symm)).trans (scaled_mean s (g := fun _ => 1) one c u)
theorem Entry.Mean.within {values : List ℝ} {make : Label → (ℕ → ℝ) → β} {e e' : Program} [K : Knowledge] [S : @Sound (.of values) K] (reached : e.pruned = e') {exact : Bool} {g : β → ℝ} {m : ℝ} (h : Entry.Mean exact ⟨values, e', make⟩ g m) :
    Entry.Mean exact ⟨values, e, make⟩ g m := by
  have same (f : β → ℝ) (u : ℝ) : Entry.test ⟨values, e', make⟩ f u = Entry.test ⟨values, e, make⟩ f u := by
    letI : Values := .of values
    subst reached
    exact Program.pruned_test e []
  obtain ⟨tame, z, hz, H⟩ := h
  exact ⟨tame, z, hz, fun c u => ⟨(same _ u).symm.trans (H c u).1, (same _ u).symm.trans (H c u).2⟩⟩

section
variable {exact : Bool} {P : Type} {d : P → Option (D α)} {mark : β → α} {fail : Option α}

theorem Averages.draw {E : Entry β} {g : β → ℝ} {m : ℝ} (h : E.Mean exact g m) (F : ∀ x, Drawn (d x) mark fail E) : Averages exact d (fun x : P × β => mark x.2) fail (fun x => g x.2) fun _ => m := by
  obtain ⟨tame, z, hz, H⟩ := h
  exact ⟨z, hz, fun x T c u hu => ⟨fun hT => (F x T _ u (E.tame_const c u) hT hu).trans (H c u).1, fun hT => (F x T _ u (tame c u) hT hu).trans (H c u).2⟩⟩
/-- The mean of something that was drawn before. -/
theorem Averages.draw_before {E : Entry β} {g : β → ℝ} {m : ℝ} (h : E.Mean exact g m) (F : ∀ x, Drawn (d x) mark fail E) (g' : P → ℝ) : Averages exact d (fun x : P × β => mark x.2) fail (fun x => g' x.1) g' := by
  obtain ⟨tame, z, hz, H⟩ := h
  exact ⟨z, hz, fun x T c u hu => ⟨fun hT => (F x T _ u (E.tame_const c u) hT hu).trans (H c u).1, fun hT => ((F x T (fun _ => c * g' x) u (E.tame_const _ u) hT hu).trans (H _ u).1).trans (congrArg some (by ring))⟩⟩

private theorem const_value {E : ℕ → Entry β} {z : ℕ → ℝ} {n : ℕ} (h : ∀ j, j < n → ∀ c u, (E j).test (fun _ => c) u = some (c * z j)) (c : ℝ) :
    ∀ r j, j + r = n → (∀ u ω, value E u r j (fun _ => c) ω = c * whole z r j) ∧ ∀ u, Valued E u r j fun _ => c
  | 0, _, _ => ⟨fun _ _ => (mul_one c).symm, fun _ => trivial⟩
  | r + 1, j, e => by
    obtain ⟨v, w⟩ := const_value h c r (j+1) (by omega)
    have here (u : ℝ) (ω : ℕ → β) : (E j).test (fun v => value E u r (j+1) (fun _ => c) (update ω j v)) u = some (c * whole z (r+1) j) := by
      simp_rw [v u]
      exact (h j (by omega) _ u).trans (congrArg some (by show c * whole z r (j+1) * z j = c * (z j * whole z r (j+1)); ring))
    refine ⟨fun u ω => ?_, fun u => ⟨w u, fun ω => ⟨?_, _, here u ω⟩⟩⟩
    · show Option.getD _ 0 = _
      rw [here]; rfl
    · simp_rw [v u]; exact (E j).tame_const _ u

private theorem place_value {E : ℕ → Entry β} {z : ℕ → ℝ} {n i : ℕ} (hi : i < n) (h : ∀ j, j < n → ∀ c u, (E j).test (fun _ => c) u = some (c * z j)) {g : β → ℝ} {m : ℝ} (tame : ∀ c u, Tame ((E i).asked (fun v => c * g v) u))
    (H : ∀ c u, (E i).test (fun v => c * g v) u = some (c * (z i * m))) (c : ℝ) :
    ∀ r j, j + r = n → (∀ u ω, value E u r j (fun ω => c * g (ω i)) ω = c * whole z r j * if j ≤ i then m else g (ω i)) ∧ ∀ u, Valued E u r j fun ω => c * g (ω i)
  | 0, j, e => ⟨fun u ω => by rw [if_neg (by omega)]; exact congrArg (· * g (ω i)) (mul_one c).symm, fun _ => trivial⟩
  | r + 1, j, e => by
    obtain ⟨v, w⟩ := place_value hi h tame H c r (j+1) (by omega)
    have here (u : ℝ) (ω : ℕ → β) : Tame ((E j).asked (fun x => value E u r (j+1) (fun ω => c * g (ω i)) (update ω j x)) u) ∧
        (E j).test (fun x => value E u r (j+1) (fun ω => c * g (ω i)) (update ω j x)) u = some (c * whole z (r+1) j * if j ≤ i then m else g (ω i)) := by
      simp_rw [v u]
      rcases lt_trichotomy j i with a | rfl | a
      · simp_rw [if_pos (Nat.succ_le_of_lt a), if_pos a.le]
        exact ⟨(E j).tame_const _ u, (h j (by omega) _ u).trans (congrArg some (by show c * whole z r (j+1) * m * z j = c * (z j * whole z r (j+1)) * m; ring))⟩
      · simp_rw [if_neg (Nat.not_succ_le_self j), if_pos le_rfl, update_self]
        exact ⟨tame _ u, (H _ u).trans (congrArg some (by show c * whole z r (j+1) * (z j * m) = c * (z j * whole z r (j+1)) * m; ring))⟩
      · simp_rw [if_neg (show ¬ j + 1 ≤ i by omega), if_neg (Nat.not_le.2 a), update_of_ne a.ne]
        exact ⟨(E j).tame_const _ u, (h j (by omega) _ u).trans (congrArg some (by show c * whole z r (j+1) * g (ω i) * z j = c * (z j * whole z r (j+1)) * g (ω i); ring))⟩
    refine ⟨fun u ω => ?_, fun u => ⟨w u, fun ω => ⟨(here u ω).1, _, (here u ω).2⟩⟩⟩
    show Option.getD _ 0 = _
    rw [(here u ω).2]; rfl

variable [Nonempty β] {out : (ℕ → β) → α} {n : ℕ} {E : ℕ → Entry β} {g : β → ℝ} {m : ℕ → ℝ}

/-- The mean at a place is that of the entry. -/
theorem Averages.fill {i : ℕ} (hi : i < n) (h : ∀ j, j < n → (E j).Mean exact g (m j)) (F : ∀ x, Filled (d x) out fail n E) : Averages exact d (fun x : P × (ℕ → β) => out x.2) fail (fun x => g (x.2 i)) fun _ => m i := by
  obtain ⟨b⟩ := ‹Nonempty β›
  choose! tame z hz H using h
  refine ⟨whole z n 0, whole_fits hz n 0 (Nat.zero_add n), fun x T c u hu => ⟨fun hT => ?_, fun hT => ?_⟩⟩
  · obtain ⟨v, w⟩ := const_value (E := E) (fun j hj c u => (H j hj c u).1) c n 0 (Nat.zero_add n)
    rw [← v u fun _ => b]
    exact F x T _ u hT hu (w u) _
  · obtain ⟨v, w⟩ := place_value hi (fun j hj c u => (H j hj c u).1) (tame i hi) (fun c u => (H i hi c u).2) c n 0 (Nat.zero_add n)
    have e := v u fun _ => b
    rw [if_pos (Nat.zero_le i), mul_assoc] at e
    rw [← e]
    exact F x T _ u hT hu (w u) _
theorem Averages.fill_before (h : ∀ j, j < n → (E j).Mean exact g (m j)) (F : ∀ x, Filled (d x) out fail n E) (g' : P → ℝ) : Averages exact d (fun x : P × (ℕ → β) => out x.2) fail (fun x => g' x.1) g' := by
  obtain ⟨b⟩ := ‹Nonempty β›
  choose! tame z hz H using h
  have all (x : P) (T : α → Option ℝ) (c u : ℝ) (hu : ∀ a ∈ fail, T a = some u) (hT : ∀ ω, T (out ω) = some c) : Obs (d x) T (some (c * whole z n 0)) := by
    obtain ⟨v, w⟩ := const_value (E := E) (fun j hj c u => (H j hj c u).1) c n 0 (Nat.zero_add n)
    rw [← v u fun _ => b]
    exact F x T _ u hT hu (w u) _
  exact ⟨whole z n 0, whole_fits hz n 0 (Nat.zero_add n), fun x T c u hu => ⟨all x T c u hu, fun hT => (all x T (c * g' x) u hu hT).trans (congrArg some (by ring))⟩⟩
end

/-- What stands at a place, as a number. -/
def place (g : β → ℝ) (i : ℕ) (x : Row β) : ℝ := ((x.2 0 i).map g).getD 0
theorem place_first (g : β → ℝ) {i n : ℕ} (hi : i < n) (ω : ℕ → β) : place g i (row (first n ω)) = g (ω i) := by
  show ((first n ω)[i]?.map g).getD 0 = _
  rw [first_get, if_pos hi]; rfl
theorem Averages.at_place {exact : Bool} {P : Type} {d : P → Option (D α)} {out : P × (ℕ → β) → α} {fail : Option α} {m : P → ℝ} {g : β → ℝ} {i n : ℕ} (hi : i < n) (A : Averages exact d out fail (fun x => g (x.2 i)) m) :
    Averages exact d out fail (fun x => place g i (row (first n x.2))) m := by
  simp_rw [place_first g hi]; exact A
#qsym_check_axioms Agrees.normalized
#qsym_check_axioms Agrees.marked_normalized
#qsym_check_axioms Agrees.total
#qsym_check_axioms Agrees.marked_total
#qsym_check_axioms Agrees.image_normalized
#qsym_check_axioms Agrees.marked_image_normalized
#qsym_check_axioms Agrees.image
#qsym_check_axioms Agrees.marked_image
#qsym_check_axioms Agrees.point
#qsym_check_axioms Agrees.bind
#qsym_check_axioms Agrees.pass
#qsym_check_axioms Agrees.guard
#qsym_check_axioms Agrees.yes
#qsym_check_axioms Agrees.no
#qsym_check_axioms Agrees.draw
#qsym_check_axioms Agrees.fill
#qsym_check_axioms Entry.finite
#qsym_check_axioms Entry.finite_raw
#qsym_check_axioms Entry.bounded
#qsym_check_axioms Entry.bounded_raw
#qsym_check_axioms Entry.Law.within
#qsym_check_axioms Entry.mean
#qsym_check_axioms Entry.raw_mean
#qsym_check_axioms Entry.Mean.within
#qsym_check_axioms Averages.mean
#qsym_check_axioms Averages.marked_mean
#qsym_check_axioms Averages.raw
#qsym_check_axioms Averages.marked_raw
#qsym_check_axioms Averages.bind
#qsym_check_axioms Averages.pass
#qsym_check_axioms Averages.guard
#qsym_check_axioms Averages.yes
#qsym_check_axioms Averages.no
#qsym_check_axioms Averages.point
#qsym_check_axioms Averages.draw
#qsym_check_axioms Averages.draw_before
#qsym_check_axioms Averages.fill
#qsym_check_axioms Averages.fill_before
#qsym_check_axioms Averages.at_place
#qsym_check_axioms Filled.done
#qsym_check_axioms Filled.certain
end QSym.Distribution.Rows
