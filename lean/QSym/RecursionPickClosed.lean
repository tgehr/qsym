import QSym.RecursionPick

/-! Randomized recursions on the naturals whose rows draw from distributions
that read no call, of any support, as a geometric waiting time does, before or
beside their calls below the argument. The unfolding at an argument still reads
the recursion only below it, so that its approximations settle there on the
solution of its equation, which strong recursion builds, as for the programs
that draw naturals below their argument: the recursion is the unfolding of its
value. Its masses and moments are not read here. -/

namespace QSym.Recursion
open Distribution

variable {β γ δ : Type}

/-- The programs of `Pick` with one more kind of part: a distribution that
reads no call, of any support. -/
inductive PickC (β : Type) : Type → Type 1 where
  | dirac {γ : Type} : (ℕ → Option γ) → PickC β γ
  | call : (ℕ → Option ℕ) → PickC β β
  | fail {γ : Type} : PickC β γ
  | zero {γ : Type} : PickC β γ
  | add {γ : Type} : PickC β γ → PickC β γ → PickC β γ
  | scale {γ : Type} : (ℕ → Option ℝ) → PickC β γ → PickC β γ
  | branch {γ : Type} : (ℕ → Option Bool) → PickC β γ → PickC β γ → PickC β γ
  | bind {γ δ : Type} : PickC β γ → (γ → PickC β δ) → PickC β δ
  /-- A composition whose results are on the real line, read through the charts
  of the real line, as the terms that the program unfolds read it. -/
  | rbind {γ : Type} : PickC β γ → (γ → PickC β ℝ) → PickC β ℝ
  | draw {γ : Type} : (ℕ → ℕ → Option Bool) → (ℕ → ℕ → Option ℝ) → (ℕ → PickC β γ) → PickC β γ
  /-- A draw of a natural whose kernels have results on the real line, read
  through the charts of the real line. -/
  | rdraw : (ℕ → ℕ → Option Bool) → (ℕ → ℕ → Option ℝ) → (ℕ → PickC β ℝ) → PickC β ℝ
  | sum {γ : Type} : (ℕ → ℕ → Option Bool) → (ℕ → PickC β γ) → PickC β γ
  | closed {γ : Type} : (ℕ → Option (D γ)) → PickC β γ

noncomputable def PickC.eval (g : ℕ → Option (D β)) (x : ℕ) : {γ : Type} → PickC β γ → Option (D γ)
  | _, .dirac v => diracValue (v x)
  | _, .call a => (a x).bind g
  | _, .fail => none
  | _, .zero => zeroValue
  | _, .add p q => addValue (p.eval g x) (q.eval g x)
  | _, .scale r p => scaleValue (r x) (p.eval g x)
  | _, .branch c p q => (c x).bind (fun b => if b then p.eval g x else q.eval g x)
  | _, .bind p k => bindValue (p.eval g x) (some fun a => (k a).eval g x)
  | _, .rbind p k => GraphFibre.realBindValue (p.eval g x) (some fun a => (k a).eval g x)
  | _, .draw t r k => bindValue (drawSource t r x) (some fun a => (k a).eval g x)
  | _, .rdraw t r k => GraphFibre.realBindValue (drawSource t r x) (some fun a => (k a).eval g x)
  | _, .sum t k => sumNatValue (some fun i => (t i x).bind (fun b => if b then (k i).eval g x else zeroValue))
  | _, .closed d => d x

/-- Where a program reads the recursion at an argument `x`: its calls read it
below `x`, whatever its draws are. -/
def PickC.Reads (x : ℕ) : {γ : Type} → PickC β γ → Prop
  | _, .dirac _ => True
  | _, .call a => ∀ y, a x = some y → y < x
  | _, .fail => True
  | _, .zero => True
  | _, .add p q => p.Reads x ∧ q.Reads x
  | _, .scale _ p => p.Reads x
  | _, .branch c p q => (c x = some true → p.Reads x) ∧ (c x = some false → q.Reads x)
  | _, .bind p k => p.Reads x ∧ ∀ a, (k a).Reads x
  | _, .rbind p k => p.Reads x ∧ ∀ a, (k a).Reads x
  | _, .draw t _ k => ∀ i, t i x = some true → (k i).Reads x
  | _, .rdraw t _ k => ∀ i, t i x = some true → (k i).Reads x
  | _, .sum t k => ∀ i, t i x = some true → (k i).Reads x
  | _, .closed _ => True

/-- The terms of a draw of a natural whose kernels have results on the real
line, as those of the plain draw. -/
theorem PickC.realDraw_terms (t : ℕ → ℕ → Option Bool) (r : ℕ → ℕ → Option ℝ) (x : ℕ) (K : ℕ → Option (D ℝ)) :
    GraphFibre.realBindValue (drawSource t r x) (some K) =
      sumNatValue (some fun i => (t i x).bind (fun b => if b then scaleValue (r i x) (K i) else zeroValue)) := by
  unfold drawSource
  rw [GraphFibre.realBind_sumNatValue _ (some K) (fun _ => some K) (fun _ => rfl)]
  show sumNatValue _ = sumNatValue _
  congr 2
  funext i
  cases t i x with
  | none => rfl
  | some b =>
    cases b with
    | false => rfl
    | true =>
      show GraphFibre.realBindValue (scaleValue (r i x) (diracValue (some i))) (some K) = scaleValue (r i x) (K i)
      cases r i x <;> rfl

/-- A program that reads the recursion below `x` reads it there alike. -/
theorem PickC.eval_reads {g g' : ℕ → Option (D β)} {x : ℕ} (h : ∀ y, y < x → g y = g' y) :
    ∀ {γ : Type} (p : PickC β γ), p.Reads x → p.eval g x = p.eval g' x
  | _, .dirac _, _ => rfl
  | _, .call a, hp => by
    show (a x).bind g = (a x).bind g'
    cases ha : a x with
    | none => rfl
    | some y => exact h y (hp y ha)
  | _, .fail, _ => rfl
  | _, .zero, _ => rfl
  | _, .add p q, hpq => by
    obtain ⟨hp, hq⟩ := hpq
    show addValue _ _ = addValue _ _
    rw [PickC.eval_reads h p hp, PickC.eval_reads h q hq]
  | _, .scale r p, hp => by
    show scaleValue _ _ = scaleValue _ _
    rw [PickC.eval_reads h p hp]
  | _, .branch c p q, hpq => by
    obtain ⟨hp, hq⟩ := hpq
    show (c x).bind _ = (c x).bind _
    cases hc : c x with
    | none => rfl
    | some b =>
      cases b with
      | false => exact PickC.eval_reads h q (hq hc)
      | true => exact PickC.eval_reads h p (hp hc)
  | _, .bind p k, hpk => by
    obtain ⟨hp, hk⟩ := hpk
    show bindValue (p.eval g x) _ = bindValue (p.eval g' x) _
    rw [PickC.eval_reads h p hp]
    congr 2
    funext a
    exact PickC.eval_reads h (k a) (hk a)
  | _, .rbind p k, hpk => by
    obtain ⟨hp, hk⟩ := hpk
    show GraphFibre.realBindValue (p.eval g x) _ = GraphFibre.realBindValue (p.eval g' x) _
    rw [PickC.eval_reads h p hp]
    congr 2
    funext a
    exact PickC.eval_reads h (k a) (hk a)
  | _, .draw t r k, hk => by
    show bindValue (drawSource t r x) _ = bindValue (drawSource t r x) _
    rw [draw_terms, draw_terms]
    congr 2
    funext i
    cases ht : t i x with
    | none => rfl
    | some b =>
      cases b with
      | false => rfl
      | true =>
        show scaleValue (r i x) ((k i).eval g x) = scaleValue (r i x) ((k i).eval g' x)
        rw [PickC.eval_reads h (k i) (hk i ht)]
  | _, .rdraw t r k, hk => by
    show GraphFibre.realBindValue (drawSource t r x) _ = GraphFibre.realBindValue (drawSource t r x) _
    rw [PickC.realDraw_terms, PickC.realDraw_terms]
    congr 2
    funext i
    cases ht : t i x with
    | none => rfl
    | some b =>
      cases b with
      | false => rfl
      | true =>
        show scaleValue (r i x) ((k i).eval g x) = scaleValue (r i x) ((k i).eval g' x)
        rw [PickC.eval_reads h (k i) (hk i ht)]
  | _, .sum t k, hk => by
    show sumNatValue _ = sumNatValue _
    congr 2
    funext i
    cases ht : t i x with
    | none => rfl
    | some b =>
      cases b with
      | false => rfl
      | true => exact PickC.eval_reads h (k i) (hk i ht)
  | _, .closed _, _ => rfl

/-- A recursion whose unfolding is a program that reads it below its argument
has, at every argument, the value of the solution of its equation. -/
theorem fixed_pickC (p : PickC β β) (F : (ℕ → Option (D β)) → Option (ℕ → Option (D β)))
    (hF : ∀ g, F g = some (fun x => p.eval g x)) (hR : ∀ x, p.Reads x) :
    ∃ H : ℕ → Option (D β), fixedValue (some F) = some H ∧ ∀ x, H x = p.eval H x := by
  have hG : ∀ n (g g' : ℕ → Option (D β)), (∀ k, k < n → g k = g' k) → p.eval g n = p.eval g' n :=
    fun n _ _ h => PickC.eval_reads (fun y hy => h y hy) p (hR n)
  obtain ⟨H, hH⟩ := below_solution (fun g x => p.eval g x) hG
  exact ⟨H, fixed_below F (fun g x => p.eval g x) hF hG H hH, hH⟩

/-- Its value is the unfolding of its value. -/
theorem pickC_unfold (p : PickC β β) (F : (ℕ → Option (D β)) → Option (ℕ → Option (D β)))
    (hF : ∀ g, F g = some (fun x => p.eval g x)) (hR : ∀ x, p.Reads x) :
    fixedValue (some F) = (fixedValue (some F)).bind F := by
  obtain ⟨H, hfix, hH⟩ := fixed_pickC p F hF hR
  rw [hfix, Option.some_bind, hF]
  exact congrArg some (funext hH)

/-! ## Masses -/

/-- The masses of a recursion whose unfolding is a program that reads it below
its argument are the recursion on masses that its unfolding at point masses
with given masses is, where the masses of its unfolding at any values are those
at the point masses with their masses: that recursion reads below the argument
too, and both settle on the solutions of their equations. -/
theorem fixed_pickC_mass_at (p : PickC β β) (F : (ℕ → Option (D β)) → Option (ℕ → Option (D β)))
    (hF : ∀ g, F g = some (fun x => p.eval g x)) (hR : ∀ x, p.Reads x) (c : Option β)
    (E : (ℕ → Option ℝ) → ℕ → Option ℝ)
    (hE : (some fun m => some fun x => massValue ((F (fun y => scaleValue (m y) (diracValue c))).bind (fun k => k x)) :
        Option ((ℕ → Option ℝ) → Option (ℕ → Option ℝ))) = some fun m => some fun x => E m x)
    (hL : (some fun g => some fun x => massValue ((F g).bind (fun k => k x)) :
        Option ((ℕ → Option (D β)) → Option (ℕ → Option ℝ))) =
      some fun g => some fun x => massValue ((F (fun y => scaleValue (massValue (g y)) (diracValue c))).bind (fun k => k x)))
    (a : Option ℕ) :
    massValue ((fixedValue (some F)).bind (fun H => a.bind H)) =
      (fixedValue (some fun m => some (E m))).bind (fun H => a.bind H) := by
  obtain ⟨H, hfix, hH⟩ := fixed_pickC p F hF hR
  have hrow : ∀ m x, E m x = massValue (p.eval (fun y => scaleValue (m y) (diracValue c)) x) := by
    intro m x
    have h := congrFun (Option.some.inj (congrFun (Option.some.inj hE) m)) x
    rw [← h, hF]; rfl
  have hEb : ∀ n (m m' : ℕ → Option ℝ), (∀ k, k < n → m k = m' k) → E m n = E m' n := by
    intro n m m' h
    rw [hrow, hrow]
    exact congrArg massValue (PickC.eval_reads (fun y hy => by rw [h y hy]) p (hR n))
  obtain ⟨M, hM⟩ := below_solution (fun m x => E m x) hEb
  have hMfix : fixedValue (some fun m => some (E m)) = some M :=
    fixed_below _ (fun m x => E m x) (fun _ => rfl) hEb M hM
  have hL' : ∀ g x, massValue (p.eval g x) =
      massValue (p.eval (fun y => scaleValue (massValue (g y)) (diracValue c)) x) := by
    intro g x
    have h2 := congrFun (Option.some.inj (congrFun (Option.some.inj hL) g)) x
    simp only [hF, Option.some_bind] at h2
    exact h2
  have hmass : ∀ x, massValue (H x) = M x := by
    intro x
    induction x using Nat.strong_induction_on with
    | _ x ih =>
      have e1 : massValue (H x) = E (fun y => massValue (H y)) x := by
        rw [hH x, hL' H x, hrow]
      rw [e1, hM x]
      exact hEb x _ _ (fun k hk => ih k hk)
  rw [hfix, hMfix]
  cases a with
  | none => rfl
  | some n => exact hmass n

/-! ## Where the parts read the recursion -/

theorem PickC.reads_add {x : ℕ} {p q : PickC β γ} (hp : p.Reads x) (hq : q.Reads x) :
    (PickC.add p q).Reads x := ⟨hp, hq⟩

theorem PickC.reads_scale {x : ℕ} {r : ℕ → Option ℝ} {p : PickC β γ} (hp : p.Reads x) :
    (PickC.scale r p).Reads x := hp

theorem PickC.reads_branch {x : ℕ} {t : ℕ → Option Bool} {p q : PickC β γ} (hp : p.Reads x) (hq : q.Reads x) :
    (PickC.branch t p q).Reads x := ⟨fun _ => hp, fun _ => hq⟩

theorem PickC.reads_bind {x : ℕ} {p : PickC β γ} {k : γ → PickC β δ} (hp : p.Reads x)
    (hk : ∀ a, (k a).Reads x) : (PickC.bind p k).Reads x := ⟨hp, hk⟩

theorem PickC.reads_rbind {x : ℕ} {p : PickC β γ} {k : γ → PickC β ℝ} (hp : p.Reads x)
    (hk : ∀ a, (k a).Reads x) : (PickC.rbind p k).Reads x := ⟨hp, hk⟩

/-! ## Compositions on the real line

Their masses and their moments against weights defined everywhere are those of
the plain compositions. -/

theorem PickC.realBind_mass (d : Option (D γ)) (k : Option (γ → Option (D ℝ))) :
    massValue (GraphFibre.realBindValue d k) = massValue (bindValue d k) :=
  GraphFibre.realBind_mass d k

theorem PickC.realBind_moment {u : ℝ → Option ℝ} (hu : ∀ y, ∃ r, u y = some r)
    (d : Option (D γ)) (k : Option (γ → Option (D ℝ))) :
    momentValue u (GraphFibre.realBindValue d k) = momentValue u (bindValue d k) := by
  choose t ht using hu
  have e : u = fun y => some (t y) := funext ht
  subst e
  rw [moment_eq, moment_eq]
  exact GraphFibre.realBind_total d k t

theorem PickC.reads_call {x : ℕ} {a : ℕ → Option ℕ} (h : ∀ y, a x = some y → y < x) :
    (PickC.call (β := β) a).Reads x := h

/-- A draw of a natural below the argument, whose kernels read the recursion
below the argument at the naturals drawn. -/
theorem PickC.reads_draw_lt {x : ℕ} {r : ℕ → ℕ → Option ℝ} {k : ℕ → PickC β γ} (t : ℕ → ℕ → Option Bool)
    (ht : ∀ i x, t i x = Functions.ltN.apply (some i) (some x)) (hk : ∀ i, i < x → (k i).Reads x) :
    (PickC.draw t r k).Reads x := fun i hi => hk i (by
  rw [ht] at hi; simpa [Function2.apply, Functions.ltN] using hi)

/-- A draw of a natural below the argument, whose kernels read the recursion
below the argument at the naturals drawn. -/
theorem PickC.reads_rdraw_lt {x : ℕ} {r : ℕ → ℕ → Option ℝ} {k : ℕ → PickC β ℝ} (t : ℕ → ℕ → Option Bool)
    (ht : ∀ i x, t i x = Functions.ltN.apply (some i) (some x)) (hk : ∀ i, i < x → (k i).Reads x) :
    (PickC.rdraw t r k).Reads x := fun i hi => hk i (by
  rw [ht] at hi; simpa [Function2.apply, Functions.ltN] using hi)

/-- A sum of the kernels at the naturals below the argument. -/
theorem PickC.reads_sum_lt {x : ℕ} {k : ℕ → PickC β γ} (t : ℕ → ℕ → Option Bool)
    (ht : ∀ i x, t i x = Functions.ltN.apply (some i) (some x)) (hk : ∀ i, i < x → (k i).Reads x) :
    (PickC.sum t k).Reads x := fun i hi => hk i (by
  rw [ht] at hi; simpa [Function2.apply, Functions.ltN] using hi)

/-- A draw of a natural below a literal. -/
theorem PickC.reads_draw_bound {x : ℕ} {r : ℕ → ℕ → Option ℝ} {k : ℕ → PickC β γ} (t : ℕ → ℕ → Option Bool) (c : ℕ)
    (ht : ∀ i x, t i x = Functions.ltN.apply (some i) (some c)) (hk : ∀ i, i < c → (k i).Reads x) :
    (PickC.draw t r k).Reads x := fun i hi => hk i (by
  rw [ht] at hi; simpa [Function2.apply, Functions.ltN] using hi)

/-- A draw of a natural below a literal. -/
theorem PickC.reads_rdraw_bound {x : ℕ} {r : ℕ → ℕ → Option ℝ} {k : ℕ → PickC β ℝ} (t : ℕ → ℕ → Option Bool) (c : ℕ)
    (ht : ∀ i x, t i x = Functions.ltN.apply (some i) (some c)) (hk : ∀ i, i < c → (k i).Reads x) :
    (PickC.rdraw t r k).Reads x := fun i hi => hk i (by
  rw [ht] at hi; simpa [Function2.apply, Functions.ltN] using hi)

/-- A sum of the kernels at the naturals below a literal. -/
theorem PickC.reads_sum_bound {x : ℕ} {k : ℕ → PickC β γ} (t : ℕ → ℕ → Option Bool) (c : ℕ)
    (ht : ∀ i x, t i x = Functions.ltN.apply (some i) (some c)) (hk : ∀ i, i < c → (k i).Reads x) :
    (PickC.sum t k).Reads x := fun i hi => hk i (by
  rw [ht] at hi; simpa [Function2.apply, Functions.ltN] using hi)

/-- A draw of a natural up to a bound. -/
theorem PickC.reads_draw_bound_le {x : ℕ} {r : ℕ → ℕ → Option ℝ} {k : ℕ → PickC β γ} (t : ℕ → ℕ → Option Bool) (c : ℕ)
    (ht : ∀ i x, t i x = Functions.leN.apply (some i) (some c)) (hk : ∀ i, i ≤ c → (k i).Reads x) :
    (PickC.draw t r k).Reads x := fun i hi => hk i (by
  rw [ht] at hi; simpa [Function2.apply, Functions.leN] using hi)

/-- A draw of a natural up to a bound. -/
theorem PickC.reads_rdraw_bound_le {x : ℕ} {r : ℕ → ℕ → Option ℝ} {k : ℕ → PickC β ℝ} (t : ℕ → ℕ → Option Bool) (c : ℕ)
    (ht : ∀ i x, t i x = Functions.leN.apply (some i) (some c)) (hk : ∀ i, i ≤ c → (k i).Reads x) :
    (PickC.rdraw t r k).Reads x := fun i hi => hk i (by
  rw [ht] at hi; simpa [Function2.apply, Functions.leN] using hi)

/-- A sum of the kernels at the naturals up to a bound. -/
theorem PickC.reads_sum_bound_le {x : ℕ} {k : ℕ → PickC β γ} (t : ℕ → ℕ → Option Bool) (c : ℕ)
    (ht : ∀ i x, t i x = Functions.leN.apply (some i) (some c)) (hk : ∀ i, i ≤ c → (k i).Reads x) :
    (PickC.sum t k).Reads x := fun i hi => hk i (by
  rw [ht] at hi; simpa [Function2.apply, Functions.leN] using hi)

end QSym.Recursion
