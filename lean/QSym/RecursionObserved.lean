import QSym.RecursionBelow
import QSym.DistributionTestScale
import QSym.DistributionRange

/-! A recursion on the naturals that gives distributions, observed through a
family of weights: the masses under these, as a function of the argument and of
the parameter of the weight, satisfy a recursion of their own where each row
takes a weight to multiples of others of the family at its calls. -/

namespace QSym.Recursion
open Distribution

/-- A pair of a natural and the parameter of a weight. -/
theorem parameter_eta (p : ℕ × (Fin 1 → ℝ)) : p = (p.1, Fin.cases (p.2 0) Fin.elim0) :=
  Prod.ext rfl (funext fun i => by
    have e : i = 0 := Subsingleton.elim i 0
    subst e; rfl)

/-- The masses of the solution under the weights are the solution of the
recursion with the rows `R`, where these are, below an argument at which the
masses are there, those of the rows `P`. -/
theorem fixed_observed {α : Type} (φ : Option ℝ → α → Option ℝ) {F : (ℕ → Option (D α)) → Option (ℕ → Option (D α))}
    {H : (ℕ × (Fin 1 → ℝ) → Option ℝ) → Option (ℕ × (Fin 1 → ℝ) → Option ℝ)}
    (P : (ℕ → Option (D α)) → ℕ → Option (D α)) (R : (ℕ × (Fin 1 → ℝ) → Option ℝ) → ℕ × (Fin 1 → ℝ) → Option ℝ)
    (hF : ∀ g, F g = some (P g)) (unfold : fixedValue (some F) = (fixedValue (some F)).bind F)
    (hH : ∀ o, H o = some (R o)) (again : fixedValue (some H) = (fixedValue (some H)).bind H)
    (cut : ∀ (o : ℕ × (Fin 1 → ℝ) → Option ℝ) p, R (fun t => Binding.guardValue (Functions.ltN.apply (some t.1) (some p.1)) (o t)) p = R o p)
    (total : ∀ p, Binding.definedValue ((fixedValue (some H)).bind (fun h => h p)) = some true)
    (h : ∀ g n, (∀ m, m < n → ∀ b, (massValue (weightValue (some (φ (some b))) (g m))).isSome) →
      ∀ b, massValue (weightValue (some (φ (some b))) (P g n)) = R (fun p => massValue (weightValue (some (φ (some (p.2 0)))) (g p.1))) (n, Fin.cases b Fin.elim0))
    (a : Option ℕ) (b : Option ℝ) (hb : Binding.definedValue b = some true) :
    massValue (weightValue (some (φ b)) ((fixedValue (some F)).bind (fun f => a.bind f))) =
      (fixedValue (some H)).bind (fun h => (Tensor.pairValue a (Tensor.consValue b Tensor.nilValue)).bind h) := by
  obtain ⟨f, hf⟩ : ∃ f, fixedValue (some F) = some f := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, fixedValue (some H) = some s := ⟨_, rfl⟩
  have ef : f = P f := by
    have e := unfold; rw [hf] at e; exact Option.some.inj (e.trans (hF f))
  have es : s = R s := by
    have e := again; rw [hs] at e; exact Option.some.inj (e.trans (hH s))
  let O : ℕ → ℝ → Option ℝ := fun n b => massValue (weightValue (some (φ (some b))) (f n))
  have same : ∀ n, ∀ p : ℕ × (Fin 1 → ℝ), p.1 = n → s p = O p.1 (p.2 0) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro p hp
      subst hp
      have there : ∀ m, m < p.1 → ∀ b, (O m b).isSome := by
        intro m hm b
        have t := total (m, Fin.cases b Fin.elim0)
        rw [hs] at t
        have t : Binding.definedValue (s (m, Fin.cases b Fin.elim0)) = some true := t
        rw [ih m hm (m, Fin.cases b Fin.elim0) rfl] at t
        have t : Binding.definedValue (O m b) = some true := t
        cases e : O m b with
        | none => rw [e] at t; simp [Binding.definedValue] at t
        | some v => rfl
      have e := h f p.1 there (p.2 0)
      rw [← ef, ← parameter_eta p] at e
      rw [congrFun es p, ← cut s p]
      refine Eq.trans ?_ e.symm
      rw [← cut (fun p => massValue (weightValue (some (φ (some (p.2 0)))) (f p.1))) p]
      refine congrArg (fun o => R o p) (funext fun t => ?_)
      by_cases ht : t.1 < p.1
      · rw [ih t.1 ht t rfl]
      · have e : Functions.ltN.apply (some t.1) (some p.1) = some false := by simp [Function2.apply, Functions.ltN, ht]
        rw [e]; rfl
  rw [hf, hs]
  cases b with
  | none => simp [Binding.definedValue] at hb
  | some b =>
    cases a with
    | none => rfl
    | some n => exact (same n (n, Fin.cases b Fin.elim0) rfl).symm

namespace Below

/-- A choice among finitely many reads the ones in its range. -/
theorem picks {α : Type} {f f' : ℕ → Option (D α)} {n : Option ℕ}
    (h : ∀ i, Functions.ltN.apply (some i) n = some true → f i = f' i) :
    Distribution.rangeValue n (some f) = Distribution.rangeValue n (some f') := by
  cases n with
  | none => rfl
  | some n =>
    have e : ∀ i, i < n → f i = f' i := fun i hi => h i (by simpa [Function2.apply, Functions.ltN] using hi)
    show rangeRows f n = rangeRows f' n
    clear h
    induction n with
    | zero => rfl
    | succ n ih =>
      cases n with
      | zero => exact e 0 (by omega)
      | succ n =>
        show addValue (scaleValue _ (rangeRows f (n+1))) (f (n+1)) = addValue (scaleValue _ (rangeRows f' (n+1))) (f' (n+1))
        rw [ih (fun i hi => e i (by omega)), e (n+1) (by omega)]

end Below

namespace Observed
open MeasureTheory

private theorem there {o : Option ℝ} (h : Value.Defined o) : ∃ v, o = some v := h

theorem vanishing {α : Type} (d : D α) (f : α → Option ℝ) :
    ∀ u, integrate d f = some u → integrate d (fun x => Value.mul (some 0) (f x)) = some 0 := by
  induction d with
  | invalid => intro u h; exact absurd h (by simp [integrate])
  | zero => intro u _; rfl
  | dirac x =>
    intro u h
    have h : f x = some u := h
    show Value.mul (some 0) (f x) = some 0
    rw [h]; simp [Value.mul]
  | density w v =>
    intro u h
    have h : partialIntegral volume (fun r => Value.mul (w r) ((v r).bind f)) = some u := h
    obtain ⟨hd, _⟩ := (partialIntegral_defined_iff volume _).mp ⟨u, h⟩
    refine (congrArg (partialIntegral volume) (funext fun r => ?_)).trans (partialIntegral_zero volume)
    obtain ⟨c, hc⟩ := hd r
    show Value.mul (w r) ((v r).bind fun x => Value.mul (some 0) (f x)) = some 0
    cases hw : w r with
    | none => rw [hw] at hc; simp [Value.mul] at hc
    | some a =>
      cases hv : v r with
      | none => rw [hw, hv] at hc; simp [Value.mul] at hc
      | some x =>
        rw [hw, hv] at hc
        show Value.mul (some a) (Value.mul (some 0) (f x)) = some 0
        have hc : Value.mul (some a) (f x) = some c := hc
        cases hf : f x with
        | none => rw [hf] at hc; simp [Value.mul] at hc
        | some y => simp [Value.mul]
  | add a b ha hb =>
    intro u h
    have h : Value.add (integrate a f) (integrate b f) = some u := h
    show Value.add (integrate a _) (integrate b _) = some 0
    cases ea : integrate a f with
    | none => rw [ea] at h; simp [Value.add] at h
    | some x =>
      cases eb : integrate b f with
      | none => rw [ea, eb] at h; simp [Value.add] at h
      | some y => rw [ha x ea, hb y eb]; simp [Value.add]
  | scale r a ih =>
    intro u h
    have h : Value.mul (some r) (integrate a f) = some u := h
    show Value.mul (some r) (integrate a _) = some 0
    cases ea : integrate a f with
    | none => rw [ea] at h; simp [Value.mul] at h
    | some x => rw [ih x ea]; simp [Value.mul]
  | integral k ih =>
    intro u h
    have h : partialIntegral volume (fun r => integrate (k r) f) = some u := h
    obtain ⟨hd, _⟩ := (partialIntegral_defined_iff volume _).mp ⟨u, h⟩
    refine (congrArg (partialIntegral volume) (funext fun r => ?_)).trans (partialIntegral_zero volume)
    obtain ⟨c, hc⟩ := hd r
    exact ih r c hc
  | sum k ih =>
    intro u h
    have h : partialSum (fun i => integrate (k i) f) = some u := h
    have hd : ∀ i, (integrate (k i) f).isSome := by
      classical
      unfold partialSum at h
      split at h
      · rename_i p; exact p.1
      · exact Option.noConfusion h
    have e : (fun i => integrate (k i) (fun x => Value.mul (some 0) (f x))) = fun _ => some 0 := by
      funext i
      obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp (hd i)
      exact ih i c hc
    show partialSum _ = some 0
    rw [e, partialSum_eq_value]
    exact Summation.zero norm norm_zero

/-- A multiple of a weight whose mass is there. -/
theorem scaled {α : Type} (d : D α) (c : ℝ) (f : α → Option ℝ) {u : ℝ} (h : integrate d f = some u) :
    integrate d (fun x => Value.mul (some c) (f x)) = some (c * u) := by
  by_cases hc : c = 0
  · subst hc; rw [vanishing d f u h]; simp
  · rw [integrate_scale_test d c hc f, h]; rfl

/-- A sum of weights whose masses are there. -/
theorem added {α : Type} (d : D α) (f g : α → Option ℝ) :
    ∀ u v, integrate d f = some u → integrate d g = some v → integrate d (fun x => Value.add (f x) (g x)) = some (u + v) := by
  induction d with
  | invalid => intro u v h; exact absurd h (by simp [integrate])
  | zero =>
    intro u v hu hv
    have hu : some (0 : ℝ) = some u := hu
    have hv : some (0 : ℝ) = some v := hv
    show some (0 : ℝ) = some (u+v)
    rw [← Option.some.inj hu, ← Option.some.inj hv, add_zero]
  | dirac x =>
    intro u v hu hv
    have hu : f x = some u := hu
    have hv : g x = some v := hv
    show Value.add (f x) (g x) = _
    rw [hu, hv]; rfl
  | density w p =>
    intro u v hu hv
    have hu : partialIntegral volume (fun r => Value.mul (w r) ((p r).bind f)) = some u := hu
    have hv : partialIntegral volume (fun r => Value.mul (w r) ((p r).bind g)) = some v := hv
    have e : (fun r => Value.mul (w r) ((p r).bind fun x => Value.add (f x) (g x))) =
        fun r => Value.add (Value.mul (w r) ((p r).bind f)) (Value.mul (w r) ((p r).bind g)) := by
      funext r
      cases w r with
      | none => rfl
      | some a =>
        cases p r with
        | none => rfl
        | some x =>
          show Value.mul (some a) (Value.add (f x) (g x)) = Value.add (Value.mul (some a) (f x)) (Value.mul (some a) (g x))
          cases f x <;> cases g x <;> simp [Value.add, Value.mul, mul_add]
    show partialIntegral volume _ = _
    rw [e, partialIntegral_add_defined volume _ _ ⟨u, hu⟩ ⟨v, hv⟩, hu, hv]; rfl
  | add a b ha hb =>
    intro u v hu hv
    have hu : Value.add (integrate a f) (integrate b f) = some u := hu
    have hv : Value.add (integrate a g) (integrate b g) = some v := hv
    show Value.add (integrate a _) (integrate b _) = _
    cases ea : integrate a f with
    | none => rw [ea] at hu; simp [Value.add] at hu
    | some x =>
      cases eb : integrate b f with
      | none => rw [ea, eb] at hu; simp [Value.add] at hu
      | some y =>
        cases ga : integrate a g with
        | none => rw [ga] at hv; simp [Value.add] at hv
        | some x' =>
          cases gb : integrate b g with
          | none => rw [ga, gb] at hv; simp [Value.add] at hv
          | some y' =>
            rw [ha x x' ea ga, hb y y' eb gb]
            rw [ea, eb] at hu; rw [ga, gb] at hv
            simp [Value.add] at hu hv ⊢
            rw [← hu, ← hv]; ring
  | scale r a ih =>
    intro u v hu hv
    have hu : Value.mul (some r) (integrate a f) = some u := hu
    have hv : Value.mul (some r) (integrate a g) = some v := hv
    show Value.mul (some r) (integrate a _) = _
    cases ea : integrate a f with
    | none => rw [ea] at hu; simp [Value.mul] at hu
    | some x =>
      cases ga : integrate a g with
      | none => rw [ga] at hv; simp [Value.mul] at hv
      | some x' =>
        rw [ih x x' ea ga]
        rw [ea] at hu; rw [ga] at hv
        simp [Value.mul] at hu hv ⊢
        rw [← hu, ← hv]; ring
  | integral k ih =>
    intro u v hu hv
    have hu : partialIntegral volume (fun r => integrate (k r) f) = some u := hu
    have hv : partialIntegral volume (fun r => integrate (k r) g) = some v := hv
    obtain ⟨hud, _⟩ := (partialIntegral_defined_iff volume _).mp ⟨u, hu⟩
    obtain ⟨hvd, _⟩ := (partialIntegral_defined_iff volume _).mp ⟨v, hv⟩
    have e : (fun r => integrate (k r) fun x => Value.add (f x) (g x)) = fun r => Value.add (integrate (k r) f) (integrate (k r) g) := by
      funext r
      obtain ⟨a, ha⟩ := hud r
      obtain ⟨b, hb⟩ := hvd r
      rw [ih r a b ha hb, ha, hb]; rfl
    show partialIntegral volume _ = _
    rw [e, partialIntegral_add_defined volume _ _ ⟨u, hu⟩ ⟨v, hv⟩, hu, hv]; rfl
  | sum k ih =>
    intro u v hu hv
    have hu : partialSum (fun i => integrate (k i) f) = some u := hu
    have hv : partialSum (fun i => integrate (k i) g) = some v := hv
    classical
    unfold partialSum at hu hv
    split at hu
    · rename_i pu
      split at hv
      · rename_i pv
        have e : ∀ i, integrate (k i) (fun x => Value.add (f x) (g x)) = some ((integrate (k i) f).getD 0 + (integrate (k i) g).getD 0) := by
          intro i
          obtain ⟨a, ha⟩ : ∃ a, integrate (k i) f = some a := Option.isSome_iff_exists.mp (pu.1 i)
          obtain ⟨b, hb⟩ : ∃ b, integrate (k i) g = some b := Option.isSome_iff_exists.mp (pv.1 i)
          rw [ih i a b ha hb, ha, hb]; rfl
        show partialSum _ = _
        rw [partialSum_eq_value]
        have hs := pu.2.2.hasSum.add pv.2.2.hasSum
        rw [← Option.some.inj hu, ← Option.some.inj hv]
        exact Summation.of_hasSum norm _ _ _ e hs.summable.norm hs
      · exact Option.noConfusion hv
    · exact Option.noConfusion hu

/-- What a weight `e` observes at a call that is missing, or there with the
mass `r`. -/
def Reads {α : Type} (d : Option (D α)) (e : α → Option ℝ) (r : Option ℝ) : Prop :=
  (d = none ∧ r = none) ∨ ∃ a u, d = some a ∧ integrate a e = some u ∧ r = some u

theorem Reads.value {α : Type} {d : Option (D α)} {e : α → Option ℝ} {r : Option ℝ} (h : Reads d e r) : massValue (weightValue (some e) d) = r := by
  rw [mass_weight_test]
  rcases h with ⟨hd, hr⟩ | ⟨a, u, hd, hu, hr⟩
  · rw [hd, hr]; rfl
  · rw [hd, hr]; exact hu

theorem Reads.mass {α : Type} {d : Option (D α)} {r : Option ℝ} (h : Reads d (fun _ => some 1) r) : massValue d = r := by
  rcases h with ⟨hd, hr⟩ | ⟨a, u, hd, hu, hr⟩
  · rw [hd, hr]; rfl
  · rw [hd, hr]; exact hu

theorem Reads.same {α : Type} {d : Option (D α)} {e e' : α → Option ℝ} {r : Option ℝ} (he : ∀ x, e x = e' x) (h : Reads d e' r) : Reads d e r := by
  rwa [show e = e' from funext he]

theorem Reads.scale {α : Type} {d : Option (D α)} {e : α → Option ℝ} {r c : Option ℝ} (hc : Binding.definedValue c = some true) (h : Reads d e r) :
    Reads d (fun x => Value.mul c (e x)) (Value.mul c r) := by
  cases c with
  | none => simp [Binding.definedValue] at hc
  | some c =>
    rcases h with ⟨hd, hr⟩ | ⟨a, u, hd, hu, hr⟩
    · exact Or.inl ⟨hd, by rw [hr]; rfl⟩
    · exact Or.inr ⟨a, c*u, hd, scaled a c e hu, by rw [hr]; rfl⟩

theorem Reads.add {α : Type} {d : Option (D α)} {e e' : α → Option ℝ} {r r' : Option ℝ} (h : Reads d e r) (h' : Reads d e' r') :
    Reads d (fun x => Value.add (e x) (e' x)) (Value.add r r') := by
  rcases h with ⟨hd, hr⟩ | ⟨a, u, hd, hu, hr⟩
  · exact Or.inl ⟨hd, by rw [hr]; rfl⟩
  · rcases h' with ⟨hd', _⟩ | ⟨a', u', hd', hu', hr'⟩
    · rw [hd] at hd'; exact Option.noConfusion hd'
    · rw [hd] at hd'; obtain rfl := Option.some.inj hd'
      exact Or.inr ⟨a, u+u', hd, added a e e' u u' hu hu', by rw [hr, hr']; rfl⟩

/-- A weight of the family at a call below the argument, where the masses are
there, by the function of them. -/
theorem Reads.call {α : Type} (φ : Option ℝ → α → Option ℝ) (g : ℕ → Option (D α)) {n : ℕ} {a : Option ℕ} {b : Option ℝ}
    (below : Binding.definedValue a = some true → Functions.ltN.apply a (some n) = some true) (hb : Binding.definedValue b = some true)
    (there : ∀ m, m < n → ∀ b, (massValue (weightValue (some (φ (some b))) (g m))).isSome) :
    Reads ((some g).bind (fun g => a.bind g)) (φ b)
      ((some (fun p : ℕ × (Fin 1 → ℝ) => massValue (weightValue (some (φ (some (p.2 0)))) (g p.1)))).bind (fun o => (Tensor.pairValue a (Tensor.consValue b Tensor.nilValue)).bind o)) := by
  cases b with
  | none => simp [Binding.definedValue] at hb
  | some b =>
    cases a with
    | none => exact Or.inl ⟨rfl, rfl⟩
    | some m =>
      have hm : m < n := by simpa [Function2.apply, Functions.ltN] using below rfl
      have h := there m hm b
      show Reads (g m) (φ (some b)) (massValue (weightValue (some (φ (some b))) (g m)))
      cases e : g m with
      | none => rw [e] at h; simp [weightValue, massValue] at h
      | some d =>
        rw [e] at h
        obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp h
        refine Or.inr ⟨d, u, rfl, ?_, hu⟩
        rw [mass_weight_test] at hu; exact hu

end Observed

end QSym.Recursion
