import QSym.NormalData
import QSym.Sources

/-! Laws of what a program draws (`Source`). The program and the law have the same
means of tests, up to a factor if the law is normalized. This is found for the
parts, and then for all of them together. -/
set_option linter.unusedSectionVars false
noncomputable section
namespace QSym.Distribution.Rows
open RealTerm Cylinder MeasureTheory
variable {α β γ Ω : Type}

/-! The results of a program as a distribution. -/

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

/-- The distribution of the results. -/
def results (values : List ℝ) (e : Program) (make : Label → (ℕ → ℝ) → β) : Option (D β) := letI : Values := .of values; made make e []

section
variable {values : List ℝ} {e : Program} {make : Label → (ℕ → ℝ) → β}
theorem results_test (s : sure e = true) (f : β → ℝ) (u : ℝ) : Obs (results values e make) (fun v => some (f v)) ((Source.of values e make).test f u) := by
  letI : Values := .of values
  have h : Obs (made make e []) (fun v => some (f v)) (e.test (fun v x => f (make v x)) []) :=
    made_test (t := fun v => some (f v)) (F := fun v x => f (make v x)) (fun _ _ => rfl) e []
  refine h.trans (test_same fun l hl => funext fun x => ?_)
  have h := List.all_eq_true.1 s l hl
  match e : l.v with
  | [] | [_] => rfl
  | _ :: _ :: _ => rw [e] at h; cases h
/-- Results without real numbers. -/
theorem asked_still (still : ∀ v x y, make v x = make v y) (f : β → ℝ) (u : ℝ) : Source.asked make f u = fun v _ => Source.asked make f u v fun _ => 0 := by
  funext v x
  match v with
  | [] | [_] => exact congrArg f (still _ _ _)
  | _ :: _ :: _ => rfl
end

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

/-- What is drawn has the law `p`, up to the factor `z`. -/
structure Source.Has [MeasurableSpace β] (all : Bool) (S : Source β) (z : ℝ) (p : Option (D β)) : Prop where
  tame (f : β → ℝ) (h : Fine all f) (u : ℝ) : S.tame f u
  test (f : β → ℝ) (h : Fine all f) (u : ℝ) : ∃ x, Obs p (fun v => some (f v)) (some x) ∧ S.test f u = some (z * x)
  closes (P : Type) [MeasurableSpace P] (f : P × β → ℝ) (h : Fine all f) : Fine all fun x => (p.bind fun a => integrate a fun v => some (f (x, v))).getD 0

/-- What is said of a law. Its mass is one, if the program does not have exactly this law. -/
def Source.Law [MeasurableSpace β] (all exact : Bool) (S : Source β) (p : Option (D β)) : Prop := (exact = false → massValue p = some 1) ∧ ∃ z, Fits exact z ∧ S.Has all z p

/-- Two things that are drawn one after the other. -/
def pairs (p : Option (D β)) (q : Option (D γ)) : Option (D (β × γ)) := bindValue p (some fun v => bindValue q (some fun w => some (.dirac (v, w))))
theorem pairs_test (p : Option (D β)) (q : Option (D γ)) (T : β × γ → Option ℝ) :
    ((pairs p q).bind fun a => integrate a T) = p.bind fun a => integrate a fun v => q.bind fun b => integrate b fun w => T (v, w) :=
  (MixtureObservation.bind_test _ _ _).trans (congrArg (fun f => p.bind fun a => integrate a f) (funext fun _ => MixtureObservation.bind_test _ _ _))

section
variable [MeasurableSpace β] [MeasurableSpace γ] {all exact : Bool}

theorem Source.Has.scaled {S : Source β} {z : ℝ} {p : Option (D β)} (H : S.Has all z p) {f : β → ℝ} (h : Fine all f) (c u : ℝ) :
    ∃ x, Obs p (fun v => some (f v)) (some x) ∧ Obs p (fun v => some (c * f v)) (some (c * x)) ∧ S.test (fun v => c * f v) u = some (z * (c * x)) := by
  obtain ⟨x, hx, -⟩ := H.test f h u
  obtain ⟨y, hy, t⟩ := H.test _ (h.scaled c) u
  have e : Obs p (fun v => some (c * f v)) (some (c * x)) := by
    cases p with
    | none => cases hx
    | some a =>
      have hx : integrate a (fun v => some (f v)) = some x := hx
      have s := integrate_scale_test_defined a c (fun v => some (f v)) ⟨x, hx⟩
      rw [hx] at s; exact s
  exact ⟨x, hx, e, t.trans (congrArg (fun y => some (z * y)) (Option.some.inj (hy.symm.trans e)))⟩

private theorem Source.Has.and {A : Source β} {B : Source γ} {z z' : ℝ} {p : Option (D β)} {q : Option (D γ)} (a : A.Has all z p) (b : B.Has all z' q) : (A.and B).Has all (z * z') (pairs p q) := by
  have part {f : β × γ → ℝ} (h : Fine all f) (v : β) : Fine all fun w => f (v, w) := h.comp (measurable_const.prodMk measurable_id)
  let g (f : β × γ → ℝ) : β → ℝ := fun v => (q.bind fun b => integrate b fun w => some (f (v, w))).getD 0
  have here {f : β × γ → ℝ} (h : Fine all f) (v : β) : Obs q (fun w => some (f (v, w))) (some (g f v)) := by
    obtain ⟨x, hx, -⟩ := b.test _ (part h v) 0
    show (q.bind _) = some (Option.getD _ 0)
    rw [show (q.bind fun b => integrate b fun w => some (f (v, w))) = some x from hx]; rfl
  have there {f : β × γ → ℝ} (h : Fine all f) (u : ℝ) (v : β) : B.test (fun w => f (v, w)) u = some (z' * g f v) := by
    obtain ⟨x, hx, t⟩ := b.test _ (part h v) u
    rw [t, Option.some.inj (hx.symm.trans (here h v))]
  have both {f : β × γ → ℝ} (h : Fine all f) (u : ℝ) : (fun v => (B.test (fun w => f (v, w)) u).getD 0) = fun v => z' * g f v := funext fun v => by rw [there h]; rfl
  refine ⟨fun f h u => ⟨fun v => ⟨b.tame _ (part h v) u, _, there h u v⟩, ?_⟩, fun f h u => ?_, fun P _ f h => ?_⟩
  · rw [both h]; exact a.tame _ ((b.closes β f h).scaled z') u
  · obtain ⟨x, hx, -, t⟩ := a.scaled (b.closes β f h) z' u
    refine ⟨x, (pairs_test p q _).trans (Eq.trans ?_ hx), ?_⟩
    · exact congrArg (fun f => p.bind fun a => integrate a f) (funext fun v => here h v)
    · show A.test (fun v => (B.test (fun w => f (v, w)) u).getD 0) u = _
      rw [both h, t]; exact congrArg some (by ring)
  · have turn : Measurable fun x : (P × β) × γ => (x.1.1, (x.1.2, x.2)) := (measurable_fst.comp measurable_fst).prodMk ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
    have e := a.closes P _ (b.closes (P × β) _ (h.comp turn))
    refine (congrArg (Fine all) (funext fun x => ?_)).mpr e
    refine congrArg (Option.getD · 0) ((pairs_test p q _).trans (congrArg (fun f => p.bind fun a => integrate a f) (funext fun v => ?_)))
    exact here (h.comp (measurable_const.prodMk measurable_id)) v

theorem Source.Law.and {A : Source β} {B : Source γ} {p : Option (D β)} {q : Option (D γ)} (a : A.Law all exact p) (b : B.Law all exact q) : (A.and B).Law all exact (pairs p q) := by
  obtain ⟨one, z, hz, a⟩ := a
  obtain ⟨one', z', hz', b⟩ := b
  refine ⟨fun e => (pairs_test p q _).trans ?_, z * z', hz.mul hz', a.and b⟩
  exact (congrArg (fun f => p.bind fun a => integrate a f) (funext fun _ => one' e)).trans (one e)
/-- As a distribution of pairs. -/
def pair (p : D β) (q : D γ) : D (β × γ) := (pairs (some p) (some q)).getD .zero
private theorem Source.Law.present {S : Source β} {p : Option (D β)} (l : S.Law all exact p) : S.Law all exact (some (p.getD .zero)) := by
  cases p with
  | none =>
    obtain ⟨-, z, -, H⟩ := l
    obtain ⟨x, hx, -⟩ := H.test _ (.constant 0) 0
    cases hx
  | some _ => exact l
theorem Source.Law.pair {A : Source β} {B : Source γ} {p : D β} {q : D γ} (a : A.Law all exact (some p)) (b : B.Law all exact (some q)) : (A.and B).Law all exact (some (Rows.pair p q)) := (a.and b).present
/-- The first part, and the second one, if the other one is not a part of the results. -/
theorem Source.Law.first {A : Source β} {B : Source γ} {p : Option (D β)} {q : Option (D γ)} (a : A.Law all exact p) (b : B.Law all exact q) (one : massValue q = some 1) : ((A.and B).through Prod.fst).Law all exact p := by
  obtain ⟨m, z, hz, a⟩ := a
  obtain ⟨-, z', hz', b⟩ := b
  have e (c u : ℝ) : B.tame (fun _ => c) u ∧ B.test (fun _ => c) u = some (z' * c) := by
    obtain ⟨x, hx, -, t⟩ := b.scaled (.constant (all := all) 1) c u
    obtain rfl : x = 1 := Option.some.inj (hx.symm.trans one)
    simp_rw [mul_one] at t
    exact ⟨b.tame _ (.constant c) u, t⟩
  have both (f : β → ℝ) (u : ℝ) : (fun v => (B.test (fun _ => f v) u).getD 0) = fun v => z' * f v := funext fun v => by rw [(e _ u).2]; rfl
  refine ⟨m, z * z', hz.mul hz', fun f h u => ⟨fun v => ⟨(e (f v) u).1, _, (e (f v) u).2⟩, ?_⟩, fun f h u => ?_, a.closes⟩
  · show A.tame (fun v => (B.test (fun _ => f v) u).getD 0) u
    rw [both]; exact a.tame _ (h.scaled z') u
  · obtain ⟨x, hx, -, t⟩ := a.scaled h z' u
    refine ⟨x, hx, ?_⟩
    show A.test (fun v => (B.test (fun _ => f v) u).getD 0) u = _
    rw [both, t]; exact congrArg some (by ring)
theorem Source.Law.second {A : Source β} {B : Source γ} {p : Option (D β)} {q : Option (D γ)} (a : A.Law all exact p) (one : massValue p = some 1) (b : B.Law all exact q) : ((A.and B).through Prod.snd).Law all exact q := by
  obtain ⟨-, z, hz, a⟩ := a
  obtain ⟨m, z', hz', b⟩ := b
  have e (c u : ℝ) : A.test (fun _ => c) u = some (z * c) := by
    obtain ⟨x, hx, -, t⟩ := a.scaled (.constant (all := all) 1) c u
    obtain rfl : x = 1 := Option.some.inj (hx.symm.trans one)
    simp_rw [mul_one] at t
    exact t
  have both {f : γ → ℝ} {u x : ℝ} (t : B.test f u = some x) : (fun _ : β => (B.test f u).getD 0) = fun _ => x := funext fun _ => by rw [t]; rfl
  refine ⟨m, z * z', hz.mul hz', fun f h u => ?_, fun f h u => ?_, b.closes⟩
  · obtain ⟨x, -, t⟩ := b.test f h u
    refine ⟨fun _ => ⟨b.tame f h u, _, t⟩, ?_⟩
    show A.tame (fun _ => (B.test f u).getD 0) u
    rw [both t]; exact a.tame _ (.constant _) u
  · obtain ⟨x, hx, t⟩ := b.test f h u
    refine ⟨x, hx, ?_⟩
    show A.test (fun _ => (B.test f u).getD 0) u = _
    rw [both t, e]; exact congrArg some (by ring)
/-- The same if only a part `f` of the first is kept. -/
theorem Source.Law.and_of (f : β → β') [MeasurableSpace β'] {A : Source β} {B : Source γ} {p : Option (D β')} {q : Option (D γ)} (a : (A.through f).Law all exact p) (b : B.Law all exact q) :
    ((A.and B).through fun x => (f x.1, x.2)).Law all exact (pairs p q) := by
  obtain ⟨m, z, hz, h⟩ := a.and b
  exact ⟨m, z, hz, fun g hg u => ⟨fun v => (h.tame g hg u).1 (f v), (h.tame g hg u).2⟩, h.test, h.closes⟩
theorem Source.Law.first_of (f : β → β') [MeasurableSpace β'] {A : Source β} {B : Source γ} {p : Option (D β')} {q : Option (D γ)} (a : (A.through f).Law all exact p) (b : B.Law all exact q) (one : massValue q = some 1) :
    ((A.and B).through fun x => f x.1).Law all exact p := by
  obtain ⟨m, z, hz, h⟩ := a.first b one
  exact ⟨m, z, hz, fun g hg u => ⟨fun v => (h.tame g hg u).1 (f v), (h.tame g hg u).2⟩, h.test, h.closes⟩
theorem Source.Law.nothing : Source.nothing.Law all exact (some (.dirac ())) :=
  ⟨fun _ => rfl, 1, .one, fun _ _ _ => trivial, fun f _ _ => ⟨f (), rfl, congrArg some (one_mul _).symm⟩, fun _ _ _ h => h.comp (measurable_id.prodMk measurable_const)⟩
end

/-! What the results are made of, as it is written. -/

/-- The law of the results `out` of what has the law `p`. -/
def Spelled (p : Option (D Ω)) (out : Ω → γ) (law : Option (D γ)) : Prop :=
  ∀ T : γ → Option ℝ, (law.bind fun a => integrate a T) = p.bind fun a => integrate a fun x => T (out x)

section
variable {p : Option (D β)} {q : Option (D Ω)}
theorem Spelled.next {out : β × Ω → γ} {law : β → Option (D γ)} (h : ∀ v, Spelled q (fun w => out (v, w)) (law v)) : Spelled (pairs p q) out (bindValue p (some law)) := fun T =>
  (MixtureObservation.bind_test _ _ _).trans ((congrArg (fun f => p.bind fun a => integrate a f) (funext fun v => h v T)).trans (pairs_test p q fun x => T (out x)).symm)
theorem Spelled.last {out : β → γ} : Spelled p out (bindValue p (some fun v => some (.dirac (out v)))) := fun _ => MixtureObservation.bind_test _ _ _
theorem Spelled.same : Spelled p (fun x => x) p := fun _ => rfl
end

/-! The law of a program. -/

section
variable [MeasurableSpace Ω] {S : Source Ω} {p : Option (D Ω)}

private theorem marked {law : Option (D γ)} {t : D γ → ℝ} {v : ℝ} (h : Obs law (fun x => some (t (.dirac x))) (some v)) : Obs (withFailure law 0) (fun x => some (t x)) (some v) := by
  unfold withFailure
  show (Option.bind _ _) = _
  rw [integrate_addValue, MixtureObservation.bind_test]
  show Value.add (law.bind fun e => integrate e fun x => some (t (.dirac x))) (some (0 * t .zero)) = some v
  rw [show (law.bind fun e => integrate e fun x => some (t (.dirac x))) = some v from h, zero_mul]
  exact congrArg some (add_zero v)

private theorem shrunk {d : Option (D α)} {t : α → ℝ} {z v : ℝ} (hz : z ≠ 0) (h : Obs d (fun x => some (t x)) (some (z * v))) : ((scaleValue (some z⁻¹) d).bind fun e => integrate e fun x => some (t x)) = some v := by
  rw [integrate_scaleValue, show (d.bind fun e => integrate e fun x => some (t x)) = some (z * v) from h]
  exact congrArg some (inv_mul_cancel_left₀ hz v)

/-- The program and the law for a test of the results. -/
private theorem compared {all : Bool} {d : Option (D α)} {out : Ω → γ} {mark : γ → α} {fail : Option α} {law : Option (D γ)} (F : Returns d (fun x => mark (out x)) fail S) {z : ℝ} (H : S.Has all z p)
    (s : Spelled p out law) {t : α → ℝ} {u : ℝ} (hu : ∀ a ∈ fail, t a = u) (ht : Fine all fun x => t (mark (out x))) :
    ∃ v, Obs law (fun x => some (t (mark x))) (some v) ∧ Obs d (fun x => some (t x)) (some (z * v)) := by
  obtain ⟨v, hv, e⟩ := H.test _ ht u
  refine ⟨v, (s fun x => some (t (mark x))).trans hv, ?_⟩
  rw [← e]
  exact F _ _ u (H.tame _ ht u) (fun _ _ => ⟨_, rfl⟩) (fun _ => rfl) fun a ha => congrArg some (hu a ha)
private theorem mass {all : Bool} {d : Option (D α)} {out : Ω → α} {fail : Option α} (F : Returns d out fail S) {z : ℝ} (H : S.Has all z p) (one : massValue p = some 1) : massValue d = some z := by
  obtain ⟨v, hv, e⟩ := H.test (fun _ => 1) (.constant 1) 1
  obtain rfl : v = 1 := Option.some.inj (hv.symm.trans one)
  rw [mul_one] at e
  exact (F (fun _ => some 1) _ 1 (H.tame _ (.constant 1) 1) (fun _ _ => ⟨_, rfl⟩) (fun _ => rfl) fun _ _ => rfl).trans e
private theorem alone {t : α → ℝ} {b : α} : ∀ a ∈ some b, t a = t b := fun _ h => by cases h; rfl
private theorem no_failure {a : α} {Q : Prop} : a ∈ (none : Option α) → Q := fun h => by cases h

variable {out : Ω → γ} {law : Option (D γ)}
theorem Returns.normalized {d : Option (D γ)} (F : Returns d out none S) (H : S.Law true false p) (s : Spelled p out law) : Normalized d law := by
  obtain ⟨one, z, hz, H⟩ := H
  refine ⟨z, hz.1, mass F H (one rfl), fun f => ?_⟩
  obtain ⟨v, h, k⟩ := compared (mark := fun x => x) (t := f) (u := 0) F H s (fun _ h => no_failure h) fun e => Bool.noConfusion e
  exact (shrunk hz.1.ne' k).trans h.symm
theorem Returns.marked_normalized {d : Option (D (D γ))} (F : Returns d (fun x => .dirac (out x)) (some .zero) S) (H : S.Law true false p) (s : Spelled p out law) : Normalized d (withFailure law 0) := by
  obtain ⟨one, z, hz, H⟩ := H
  refine ⟨z, hz.1, mass F H (one rfl), fun f => ?_⟩
  obtain ⟨v, h, k⟩ := compared (mark := .dirac) (t := f) F H s alone fun e => Bool.noConfusion e
  exact (shrunk hz.1.ne' k).trans (marked h).symm
theorem Returns.total {d : Option (D γ)} (F : Returns d out none S) (H : S.Law true true p) (s : Spelled p out law) : TotalEq d law := fun f => by
  obtain ⟨-, z, hz, H⟩ := H
  obtain rfl := hz.2 rfl
  obtain ⟨v, h, k⟩ := compared (mark := fun x => x) (t := f) (u := 0) F H s (fun _ h => no_failure h) fun e => Bool.noConfusion e
  exact (k.trans (congrArg some (one_mul v))).trans h.symm
theorem Returns.marked_total {d : Option (D (D γ))} (F : Returns d (fun x => .dirac (out x)) (some .zero) S) (H : S.Law true true p) (s : Spelled p out law) : TotalEq d (withFailure law 0) := fun f => by
  obtain ⟨-, z, hz, H⟩ := H
  obtain rfl := hz.2 rfl
  obtain ⟨v, h, k⟩ := compared (mark := .dirac) (t := f) F H s alone fun e => Bool.noConfusion e
  exact (k.trans (congrArg some (one_mul v))).trans (marked h).symm

section
variable [MeasurableSpace γ] (m : Measurable out)
include m

private theorem fine {t : γ → ℝ} (h : Measurable t) (b : ∃ C, ∀ x, ‖t x‖ ≤ C) : Fine false fun x => t (out x) := fun _ => ⟨h.comp m, b.imp fun _ hC _ => hC _⟩

theorem Returns.image_normalized {d : Option (D γ)} (F : Returns d out none S) (H : S.Law false false p) (s : Spelled p out law) : ImageNormalized d law := by
  obtain ⟨one, z, hz, H⟩ := H
  refine ⟨z, hz.1, mass F H (one rfl), fun f hf hb => ?_⟩
  obtain ⟨v, h, k⟩ := compared (mark := fun x => x) (t := f) (u := 0) F H s (fun _ h => no_failure h) (fine m hf hb)
  exact (shrunk hz.1.ne' k).trans h.symm
theorem Returns.marked_image_normalized {d : Option (D (D γ))} (F : Returns d (fun x => .dirac (out x)) (some .zero) S) (H : S.Law false false p) (s : Spelled p out law) :
    MarkedImageNormalized d (withFailure law 0) := by
  obtain ⟨one, z, hz, H⟩ := H
  refine ⟨z, hz.1, mass F H (one rfl), fun f hf hb => ?_⟩
  obtain ⟨v, h, k⟩ := compared (mark := .dirac) (t := f) F H s alone (fine (t := fun x => f (.dirac x)) m hf hb)
  exact (shrunk hz.1.ne' k).trans (marked h).symm
theorem Returns.image {d : Option (D γ)} (F : Returns d out none S) (H : S.Law false true p) (s : Spelled p out law) : ImageEq d law := fun f hf hb => by
  obtain ⟨-, z, hz, H⟩ := H
  obtain rfl := hz.2 rfl
  obtain ⟨v, h, k⟩ := compared (mark := fun x => x) (t := f) (u := 0) F H s (fun _ h => no_failure h) (fine m hf hb)
  exact (k.trans (congrArg some (one_mul v))).trans h.symm
theorem Returns.marked_image {d : Option (D (D γ))} (F : Returns d (fun x => .dirac (out x)) (some .zero) S) (H : S.Law false true p) (s : Spelled p out law) : MarkedImageEq d (withFailure law 0) := fun f hf hb => by
  obtain ⟨-, z, hz, H⟩ := H
  obtain rfl := hz.2 rfl
  obtain ⟨v, h, k⟩ := compared (mark := .dirac) (t := f) F H s alone (fine (t := fun x => f (.dirac x)) m hf hb)
  exact (k.trans (congrArg some (one_mul v))).trans (marked h).symm
end
end

/-! Programs whose laws are known. -/

section
variable {values : List ℝ} {e : Program} {make : Label → (ℕ → ℝ) → β} {p : D β}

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

private theorem results_mass {z : ℝ} (h : massValue (results values e make) = some z) : (letI : Values := .of values; e.test one []) = some z := by
  letI : Values := .of values
  exact (made_test (make := make) (t := fun _ => some 1) (F := one) (fun _ _ => rfl) e []).symm.trans h

/-- The value of a test, by that of the law. -/
private theorem scaled_test (s : sure e = true) {z : ℝ} (hz : 0 < z) {f : β → ℝ} {u r : ℝ} (t : (Source.of values e make).test f u = some r)
    (h : ((scaleValue (some z⁻¹) (results values e make)).bind fun a => integrate a fun x => some (f x)) = integrate p fun x => some (f x)) :
    ∃ x, Obs (some p) (fun v => some (f v)) (some x) ∧ (Source.of values e make).test f u = some (z * x) := by
  rw [integrate_scaleValue, results_test s f u, t] at h
  exact ⟨z⁻¹ * r, h.symm, t.trans (congrArg some (mul_inv_cancel_left₀ hz.ne' r).symm)⟩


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

private theorem finite_scaled (s : sure e = true) (still : ∀ v x y, make v x = make v y) (pos : @Program.Positive (.of values) e) {z M : ℝ} (hz : 0 < z) (m : massValue (results values e make) = some M)
    (t : TotalEq (scaleValue (some z⁻¹) (results values e make)) (some p)) : (Source.of values e make).Has true z (some p) := by
  letI : Values := .of values
  refine ⟨fun f _ u => ?_, fun f _ u => ?_, fun _ _ _ _ e => Bool.noConfusion e⟩
  · show Tame _
    rw [asked_still still]; exact ⟨fun _ => measurable_const, fun v _ => ⟨|Source.asked make f u v fun _ => 0|, fun _ _ => le_rfl⟩⟩
  · obtain ⟨r, hr⟩ := label_value pos (results_mass m) fun v => Source.asked make f u v fun _ => 0
    rw [← asked_still still] at hr
    exact scaled_test s hz hr (t f)

/-- A program with finitely many results. -/
theorem Source.finite (s : sure e = true) (still : ∀ v x y, make v x = make v y) (pos : @Program.Positive (.of values) e) {q : Option (D β)} (h : Normalized (results values e make) q) :
    (Source.of values e make).Law true false (some (q.getD .zero)) := by
  have w := present h.mass_one
  rw [w] at h
  refine ⟨fun _ => h.mass_one, ?_⟩
  obtain ⟨z, hz, m, t⟩ := h
  exact ⟨z, ⟨hz, fun e => Bool.noConfusion e⟩, finite_scaled s still pos hz m t⟩
theorem Source.finite_raw (s : sure e = true) (still : ∀ v x y, make v x = make v y) (pos : @Program.Positive (.of values) e) {M : ℝ} (m : massValue (results values e make) = some M) {q : Option (D β)} (h : TotalEq (results values e make) q) :
    (Source.of values e make).Law true true (some (q.getD .zero)) := by
  have w := present (h.mass.symm.trans m)
  rw [w] at h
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

private theorem bounded_scaled (s : sure e = true) (measurable : ∀ v, Measurable (make v)) (pos : @Program.Positive (.of values) e) {z M : ℝ} (hz : 0 < z) (m : massValue (results values e make) = some M)
    (t : ImageEq (scaleValue (some z⁻¹) (results values e make)) (some p)) : (Source.of values e make).Has false z (some p) := by
  letI : Values := .of values
  have mass := results_mass m
  have asked {f : β → ℝ} (h : Fine false f) (u : ℝ) : Mild (Source.asked make f u) := by
    obtain ⟨hf, C, hC⟩ := h rfl
    refine ⟨fun v => ?_, max C |u|, fun v x => ?_⟩
    · match v with
      | [] | [_] => exact hf.comp (measurable _)
      | _ :: _ :: _ => exact measurable_const
    · match v with
      | [] | [_] => exact (hC _).trans (le_max_left _ _)
      | _ :: _ :: _ => exact le_max_right _ _
  have value (f : β → ℝ) (h : Fine false f) (u : ℝ) : (Source.of values e make).test f u = some (total (Source.asked make f u) e.leaves []) := (Program.settled pos mass (asked h u)).1
  have test (f : β → ℝ) (h : Fine false f) (u : ℝ) : ∃ x, Obs (some p) (fun v => some (f v)) (some x) ∧ (Source.of values e make).test f u = some (z * x) := scaled_test s hz (value f h u) (t f (h rfl).1 (h rfl).2)
  refine ⟨fun f h u => (asked h u).tame, test, fun P _ f h _ => ?_⟩
  have part (x : P) : Fine false fun v => f (x, v) := h.comp (measurable_const.prodMk measurable_id)
  have same (x : P) : ((some p).bind fun a => integrate a fun v => some (f (x, v))).getD 0 = z⁻¹ * total (Source.asked make (fun v => f (x, v)) 0) e.leaves [] := by
    obtain ⟨y, hy, w⟩ := test _ (part x) 0
    rw [value _ (part x)] at w
    rw [show ((some p).bind fun a => integrate a fun v => some (f (x, v))) = some y from hy, Option.some.inj w]
    exact (inv_mul_cancel_left₀ hz.ne' y).symm
  obtain ⟨hf, C, hC⟩ := h rfl
  simp_rw [same]
  refine ⟨(total_measurable (F := fun x => Source.asked make (fun v => f (x, v)) 0) (fun v => ?_) [] e.leaves).const_mul _, |z⁻¹| * (max C |0| * total one e.leaves []), fun x => ?_⟩
  · match v with
    | [] | [_] => exact hf.comp (measurable_fst.prodMk ((measurable _).comp measurable_snd))
    | _ :: _ :: _ => exact measurable_const
  · rw [abs_mul]
    refine mul_le_mul_of_nonneg_left (total_bounded (fun v y => ?_) [] _ (weigh_nonneg pos) (Program.settled pos mass mild_one).2) (abs_nonneg _)
    match v with
    | [] | [_] => exact (hC _).trans (le_max_left _ _)
    | _ :: _ :: _ => exact le_max_right _ _

/-- A program with results of any kind, for bounded functions. -/
theorem Source.bounded (s : sure e = true) (measurable : ∀ v, Measurable (make v)) (pos : @Program.Positive (.of values) e) {q : Option (D β)} (h : ImageNormalized (results values e make) q) :
    (Source.of values e make).Law false false (some (q.getD .zero)) := by
  obtain ⟨z, hz, m, t⟩ := h
  have one : massValue q = some 1 := by
    have e := t (fun _ => 1) measurable_const ⟨‖(1 : ℝ)‖, fun _ => le_rfl⟩
    rw [integrate_scaleValue] at e
    have m : ((results values _ make).bind fun a => integrate a fun _ => some 1) = some z := m
    rw [m] at e
    exact e.symm.trans (congrArg some (inv_mul_cancel₀ hz.ne'))
  have e := present one
  rw [e] at t one
  exact ⟨fun _ => one, z, ⟨hz, fun e => Bool.noConfusion e⟩, bounded_scaled s measurable pos hz m t⟩
theorem Source.bounded_raw (s : sure e = true) (measurable : ∀ v, Measurable (make v)) (pos : @Program.Positive (.of values) e) {M : ℝ} (m : massValue (results values e make) = some M) {q : Option (D β)} (h : ImageEq (results values e make) q) :
    (Source.of values e make).Law false true (some (q.getD .zero)) := by
  have e := present ((h (fun _ => 1) measurable_const ⟨‖(1 : ℝ)‖, fun _ => le_rfl⟩).symm.trans m)
  rw [e] at h
  exact ⟨fun e => Bool.noConfusion e, 1, .one, bounded_scaled s measurable pos one_pos m fun f hf hb => (scaled_one _ f).trans (h f hf hb)⟩

end

/-- A law for all functions is one for bounded functions, too. -/
theorem Normalized.bounded [MeasurableSpace β] {d q : Option (D β)} (h : Normalized d q) : ImageNormalized d q := by
  obtain ⟨z, hz, m, t⟩ := h
  exact ⟨z, hz, m, fun f _ _ => t f⟩
theorem TotalEq.bounded [MeasurableSpace β] {d q : Option (D β)} (h : TotalEq d q) : ImageEq d q := fun f _ _ => h f

section
variable {values : List ℝ} {e : Program} {make : Label → (ℕ → ℝ) → β}
/-- In a case of the parameters, parts of the program are not reached. -/
theorem Source.of_pruned {e' : Program} [K : Knowledge] [S : @Sound (.of values) K] (reached : e.pruned = e') : Source.of values e' make = Source.of values e make := by
  refine congrArg (Source.mk _) (funext fun f => funext fun u => ?_)
  letI : Values := .of values
  subst reached
  exact Program.pruned_test e []
theorem Source.Law.within [MeasurableSpace β] {e' : Program} [K : Knowledge] [S : @Sound (.of values) K] (reached : e.pruned = e') {all exact : Bool} {q : Option (D β)} (h : (Source.of values e' make).Law all exact q) : (Source.of values e make).Law all exact q := by
  rw [← Source.of_pruned reached]; exact h
end

/-! Means. -/

/-- All of it has a mass. -/
def Source.Mass (exact : Bool) (S : Source β) (z : ℝ) : Prop := Fits exact z ∧ ∀ c u, S.tame (fun _ => c) u ∧ S.test (fun _ => c) u = some (c * z)
/-- The mean of the function `g` is `m`. The mass is one, if this is the integral. -/
def Source.Mean (exact : Bool) (S : Source β) (g : β → ℝ) (m : ℝ) : Prop := ∃ z, S.Mass exact z ∧ ∀ c u, S.tame (fun v => c * g v) u ∧ S.test (fun v => c * g v) u = some (c * (z * m))

section
variable {exact : Bool} {A : Source β} {B : Source γ} {z z' : ℝ}
theorem Source.Mass.and (a : A.Mass exact z) (b : B.Mass exact z') : (A.and B).Mass exact (z * z') := by
  have e (c u : ℝ) : (fun _ : β => (B.test (fun _ => c) u).getD 0) = fun _ => c * z' := funext fun _ => by rw [(b.2 c u).2]; rfl
  refine ⟨a.1.mul b.1, fun c u => ⟨⟨fun _ => ⟨(b.2 c u).1, _, (b.2 c u).2⟩, ?_⟩, ?_⟩⟩
  · rw [e]; exact (a.2 _ u).1
  · show A.test (fun _ => (B.test (fun _ => c) u).getD 0) u = _
    rw [e, (a.2 _ u).2]; exact congrArg some (by ring)
theorem Source.Mass.nothing : Source.nothing.Mass exact 1 := ⟨.one, fun c _ => ⟨trivial, congrArg some (mul_one c).symm⟩⟩
theorem Source.Mean.mass {g : β → ℝ} {m : ℝ} (a : A.Mean exact g m) : ∃ z, A.Mass exact z := a.imp fun _ h => h.1
theorem Source.Mean.first (g : β → ℝ) {m : ℝ} (a : A.Mean exact g m) (b : ∃ z, B.Mass exact z) : (A.and B).Mean exact (fun x => g x.1) m := by
  obtain ⟨z, h, a⟩ := a
  obtain ⟨z', b⟩ := b
  have e (c u : ℝ) : (fun v : β => (B.test (fun _ => c * g v) u).getD 0) = fun v => c * z' * g v := funext fun v => by rw [(b.2 _ u).2]; exact by show c * g v * z' = _; ring
  refine ⟨z * z', h.and b, fun c u => ⟨⟨fun v => ⟨(b.2 (c * g v) u).1, _, (b.2 (c * g v) u).2⟩, ?_⟩, ?_⟩⟩
  · show A.tame (fun v => (B.test (fun _ => c * g v) u).getD 0) u
    rw [e]; exact (a _ u).1
  · show A.test (fun v => (B.test (fun _ => c * g v) u).getD 0) u = _
    rw [e, (a _ u).2]; exact congrArg some (by ring)
theorem Source.Mean.behind (g : γ → ℝ) {m : ℝ} (a : ∃ z, A.Mass exact z) (b : B.Mean exact g m) : (A.and B).Mean exact (fun x => g x.2) m := by
  obtain ⟨z, a⟩ := a
  obtain ⟨z', h, b⟩ := b
  have e (c u : ℝ) : (fun _ : β => (B.test (fun w => c * g w) u).getD 0) = fun _ => c * (z' * m) := funext fun _ => by rw [(b _ u).2]; rfl
  refine ⟨z * z', a.and h, fun c u => ⟨⟨fun _ => ⟨(b _ u).1, _, (b _ u).2⟩, ?_⟩, ?_⟩⟩
  · show A.tame (fun _ => (B.test (fun w => c * g w) u).getD 0) u
    rw [e]; exact (a.2 _ u).1
  · show A.test (fun _ => (B.test (fun w => c * g w) u).getD 0) u = _
    rw [e, (a.2 _ u).2]; exact congrArg some (by ring)
/-- If a part has a mass, that of its law is one. -/
theorem Source.Law.one [MeasurableSpace β] {all : Bool} {p : Option (D β)} (l : A.Law all exact p) (m : ∃ z, A.Mass exact z) : massValue p = some 1 := by
  cases exact with
  | false => exact l.1 rfl
  | true =>
    obtain ⟨-, z, hz, H⟩ := l
    obtain ⟨w, hw, m⟩ := m
    obtain rfl := hz.2 rfl
    obtain rfl := hw.2 rfl
    obtain ⟨x, hx, t⟩ := H.test _ (.constant 1) 0
    have e := t.symm.trans (m 1 0).2
    simp only [one_mul] at e
    rw [Option.some.inj e] at hx; exact hx
theorem both (a : ∃ z, A.Mass exact z) (b : ∃ z, B.Mass exact z) : ∃ z, (A.and B).Mass exact z := a.elim fun _ a => b.elim fun _ b => ⟨_, a.and b⟩
end

section
variable {S : Source Ω} {out : Ω → α} {m : ℝ}
private theorem observed {exact : Bool} {d : Option (D γ)} {mark : α → γ} {fail : Option γ} (F : Returns d (fun x => mark (out x)) fail S) {g : α → ℝ} (M : S.Mean exact (fun x => g (out x)) m) {T : γ → Option ℝ} (hT : ∀ x, T (mark x) = some (g x)) {u : ℝ}
    (hu : ∀ a ∈ fail, T a = some u) {T' : γ → Option ℝ} (h1 : ∀ x, T' (mark x) = some 1) {u' : ℝ} (hu' : ∀ a ∈ fail, T' a = some u') (total : fail = none → ∀ a, (∃ v, T a = some v) ∧ ∃ v, T' a = some v) : ∃ z, Fits exact z ∧ Obs d T' (some z) ∧ Obs d T (some (z * m)) := by
  obtain ⟨z, h, M⟩ := M
  refine ⟨z, h.1, ?_, ?_⟩
  · have e := F T' (fun _ => 1) u' (h.2 1 u').1 (fun e a => (total e a).2) (fun x => h1 (out x)) hu'
    rw [(h.2 1 u').2, one_mul] at e; exact e
  · have e := F T (fun x => 1 * g (out x)) u (M 1 u).1 (fun e a => (total e a).1) (fun x => (hT (out x)).trans (congrArg some (one_mul _).symm)) hu
    rw [(M 1 u).2, one_mul] at e; exact e
theorem Returns.mean {d : Option (D α)} (F : Returns d out none S) (g : α → ℝ) (M : S.Mean false (fun x => g (out x)) m) : ConditionalMean d g m := by
  obtain ⟨z, hz, a, b⟩ := observed (mark := fun x => x) (T := fun x => some (g x)) (T' := fun _ => some 1) (u := 0) (u' := 0) F M (fun _ => rfl) (fun _ h => no_failure h) (fun _ => rfl) (fun _ h => no_failure h) fun _ _ => ⟨⟨_, rfl⟩, _, rfl⟩
  exact ⟨z, hz.1, a, b⟩
theorem Returns.raw {d : Option (D α)} (F : Returns d out none S) (g : α → ℝ) (M : S.Mean true (fun x => g (out x)) m) : RawIntegral d g m := by
  obtain ⟨z, hz, a, b⟩ := observed (mark := fun x => x) (T := fun x => some (g x)) (T' := fun _ => some 1) (u := 0) (u' := 0) F M (fun _ => rfl) (fun _ h => no_failure h) (fun _ => rfl) (fun _ h => no_failure h) fun _ _ => ⟨⟨_, rfl⟩, _, rfl⟩
  obtain rfl := hz.2 rfl
  exact b.trans (congrArg some (one_mul _))
theorem Returns.marked_mean {d : Option (D (D α))} (F : Returns d (fun x => .dirac (out x)) (some .zero) S) (g : α → ℝ) (M : S.Mean false (fun x => g (out x)) m) : ConditionalMean (bindValue d (some some)) g m := by
  obtain ⟨z, hz, a, b⟩ := observed (mark := .dirac) (T := fun e => integrate e fun x => some (g x)) (T' := fun e => integrate e fun _ => some 1) (u := 0) (u' := 0) F M (fun _ => rfl) (fun _ h => by cases h; rfl) (fun _ => rfl) (fun _ h => by cases h; rfl) fun e => by cases e
  exact ⟨z, hz.1, (MixtureObservation.bind_test d some _).trans a, (MixtureObservation.bind_test d some _).trans b⟩
theorem Returns.marked_raw {d : Option (D (D α))} (F : Returns d (fun x => .dirac (out x)) (some .zero) S) (g : α → ℝ) (M : S.Mean true (fun x => g (out x)) m) : RawIntegral (bindValue d (some some)) g m := by
  obtain ⟨z, hz, a, b⟩ := observed (mark := .dirac) (T := fun e => integrate e fun x => some (g x)) (T' := fun e => integrate e fun _ => some 1) (u := 0) (u' := 0) F M (fun _ => rfl) (fun _ h => by cases h; rfl) (fun _ => rfl) (fun _ h => by cases h; rfl) fun e => by cases e
  obtain rfl := hz.2 rfl
  exact ((MixtureObservation.bind_test d some _).trans b).trans (congrArg some (one_mul _))
end

section
variable {values : List ℝ} {e : Program} {make : Label → (ℕ → ℝ) → β}

theorem tame_const (c u : ℝ) : Tame (Source.asked make (fun _ => c) u) :=
  ⟨fun v => by match v with | [] | [_] | _ :: _ :: _ => exact measurable_const, fun v _ => ⟨max |c| |u|, fun _ _ => by match v with | [] | [_] => exact le_max_left _ _ | _ :: _ :: _ => exact le_max_right _ _⟩⟩
theorem tame_still (still : ∀ v x y, make v x = make v y) (f : β → ℝ) (u : ℝ) : Tame (Source.asked make f u) := by
  rw [asked_still still]
  exact ⟨fun _ => measurable_const, fun v _ => ⟨|Source.asked make f u v fun _ => 0|, fun _ _ => le_rfl⟩⟩
theorem tame_number (c u : ℝ) : Tame (Source.asked number (fun v => c * v) u) := by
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

private theorem scaled_mean (s : sure e = true) {g : β → ℝ} {x : ℝ} (h : Obs (results values e make) (fun v => some (g v)) (some x)) (c u : ℝ) : (Source.of values e make).test (fun v => c * g v) u = some (c * x) := by
  rw [← results_test s (fun v => c * g v) u]
  cases hs : results values e make with
  | none => rw [hs] at h; cases h
  | some a =>
    rw [hs] at h
    have h : integrate a (fun v => some (g v)) = some x := h
    have e := integrate_scale_test_defined a c (fun v => some (g v)) ⟨x, h⟩
    rw [h] at e
    exact e

theorem Source.mean (s : sure e = true) {g : β → ℝ} {m : ℝ} (tame : ∀ c u, Tame (Source.asked make (fun v => c * g v) u)) (h : ConditionalMean (results values e make) g m) : (Source.of values e make).Mean false g m := by
  obtain ⟨z, hz, one, h⟩ := h
  refine ⟨z, ⟨⟨hz, fun e => Bool.noConfusion e⟩, fun c u => ⟨tame_const c u, ?_⟩⟩, fun c u => ⟨tame c u, scaled_mean s h c u⟩⟩
  exact (congrArg (fun f => (Source.of values e make).test f u) (funext fun _ => (mul_one c).symm)).trans (scaled_mean s (g := fun _ => 1) one c u)
theorem Source.raw_mean (s : sure e = true) {g : β → ℝ} {m : ℝ} (tame : ∀ c u, Tame (Source.asked make (fun v => c * g v) u)) (one : massValue (results values e make) = some 1) (h : RawIntegral (results values e make) g m) :
    (Source.of values e make).Mean true g m := by
  refine ⟨1, ⟨.one, fun c u => ⟨tame_const c u, ?_⟩⟩, fun c u => ⟨tame c u, by rw [one_mul]; exact scaled_mean s h c u⟩⟩
  exact (congrArg (fun f => (Source.of values e make).test f u) (funext fun _ => (mul_one c).symm)).trans (scaled_mean s (g := fun _ => 1) one c u)
theorem Source.Mean.within {e' : Program} [K : Knowledge] [S : @Sound (.of values) K] (reached : e.pruned = e') {exact : Bool} {g : β → ℝ} {m : ℝ} (h : (Source.of values e' make).Mean exact g m) : (Source.of values e make).Mean exact g m := by
  rw [← Source.of_pruned reached]; exact h
end
#qsym_check_axioms Returns.normalized
#qsym_check_axioms Returns.marked_normalized
#qsym_check_axioms Returns.total
#qsym_check_axioms Returns.marked_total
#qsym_check_axioms Returns.image_normalized
#qsym_check_axioms Returns.marked_image_normalized
#qsym_check_axioms Returns.image
#qsym_check_axioms Returns.marked_image
#qsym_check_axioms Returns.mean
#qsym_check_axioms Returns.marked_mean
#qsym_check_axioms Returns.raw
#qsym_check_axioms Returns.marked_raw
#qsym_check_axioms Source.Law.and
#qsym_check_axioms Source.Law.nothing
#qsym_check_axioms Source.Law.pair
#qsym_check_axioms Source.Law.first
#qsym_check_axioms Source.Law.and_of
#qsym_check_axioms Source.Law.first_of
#qsym_check_axioms Source.Law.second
#qsym_check_axioms Source.Law.one
#qsym_check_axioms Source.Law.within
#qsym_check_axioms Source.finite
#qsym_check_axioms Source.finite_raw
#qsym_check_axioms Source.bounded
#qsym_check_axioms Source.bounded_raw
#qsym_check_axioms Source.mean
#qsym_check_axioms Source.raw_mean
#qsym_check_axioms Source.Mean.first
#qsym_check_axioms Source.Mean.behind
#qsym_check_axioms Source.Mean.within
#qsym_check_axioms Spelled.next
#qsym_check_axioms Spelled.last
end QSym.Distribution.Rows
