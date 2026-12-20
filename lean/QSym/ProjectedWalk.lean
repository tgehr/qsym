import QSym.MixtureBind

/-! When all random coordinates of a transition cancel, the update
has a deterministic affine orbit. Its implementation can still use
draws. Justify their removal on the tests induced by the entire exit. -/
noncomputable section
namespace QSym.Distribution

namespace Uniform.Spline.Tree
open GraphFibre

/-- A row hands its final state to a continuation at the preceding rank.
Replacing the call by a Dirac recovers the step distribution. To compose
under real binds, only compare tests whose continuation is defined on
every state. -/
structure Advance {ι : Type} (R : (ι → Option (D ℝ)) → Option (D ℝ))
    (σ : ℝ → ι) (step : Option (D ℝ)) : Prop where
  reads : ∀ g h, (∀ y, g (σ y) = h (σ y)) → R g = R h
  test : ∀ g f t, (∀ y, observe (g (σ y)) f = some (t y)) →
    observe (R g) f = observe step t

variable {ι : Type} {σ : ℝ → ι} {p : Option (D ℝ)}

private theorem pair (p : Option (D ℝ)) (k : ℝ → Option (D ℝ)) (f : ℝ → ℝ) :
    observe (realBindValue p (some k)) f =
      p.bind (fun r => integrate r (fun y => observe (k y) f)) := by
  unfold observe
  rw [realBind_total]
  cases p with
  | none => rfl
  | some r => exact integrate_bind r k _

theorem Advance.direct {R : (ι → Option (D ℝ)) → Option (D ℝ)}
    (row : ∀ g, R g = realBindValue p (some fun y => g (σ y))) :
    Advance R σ p := by
  constructor
  · intro g h e
    rw [row,row,funext e]
  · intro g f t ht
    rw [row,pair]
    simp_rw [ht]
    rfl

theorem Advance.call {v : ι} {x : ℝ} (e : v = σ x) :
    Advance (fun g => g v) σ (some (.dirac x)) := by
  subst v
  exact ⟨fun _ _ h => h _,fun _ _ _ h => h _⟩

theorem Advance.bind {R : (ι → Option (D ℝ)) → ℝ → Option (D ℝ)}
    {k : ℝ → Option (D ℝ)} (hk : ∀ x, Advance (fun g => R g x) σ (k x)) :
    Advance (fun g => realBindValue p (some (R g))) σ (realBindValue p (some k)) := by
  constructor
  · intro g h e
    rw [show R g = R h from funext fun x => (hk x).reads g h e]
  · intro g f t ht
    rw [pair,pair]
    simp_rw [fun x => (hk x).test g f t ht]

theorem Advance.compose {R : (ι → Option (D ℝ)) → Option (D ℝ)} (h : Advance R σ p)
    (g : ι → Option (D ℝ)) (f : ℝ → ℝ)
    (hd : ∀ y, Value.Defined (observe (g (σ y)) f)) :
    observe (R g) f = observe (realBindValue p (some fun y => g (σ y))) f := by
  choose t ht using hd
  rw [h.test g f t ht, pair]
  simp_rw [ht]
  rfl

end Uniform.Spline.Tree
open Uniform.Spline

/-- A real-valued walk using a kernel at each rank admits induction on
its observed value. The invariant must provide a defined mass at the
last rank, so the stabilized approximant witnesses the fixed point. -/
theorem Ranked.realBind_induction {ι : Type} {n : ℕ}
    {F : (ι → Option (D ℝ)) → Option (ι → Option (D ℝ))}
    {σ : ℕ → ℝ → ι} {terminal step : ℝ → Option (D ℝ)}
    (P : ℕ → ℝ → Option (D ℝ) → Prop) (s : ℝ)
    (stop : ∀ g x, (F g).bind (· (σ 0 x)) = terminal x)
    (row : ∀ i, i < n → ∀ x, Tree.Advance
      (fun g => (F g).bind (· (σ (i+1) x))) (σ i) (step x))
    (base : ∀ x, P 0 x (terminal x))
    (next : ∀ i, i < n → ∀ x k p, (∀ y, P i y (k y)) →
      (∀ f, (∀ y, Value.Defined (Tree.observe (k y) f)) →
        Tree.observe p f = Tree.observe (GraphFibre.realBindValue (step x) (some k)) f) →
      P (i+1) x p)
    (existsMass : ∀ p, P n s p → Value.Defined (massValue p)) :
    P n s ((Atomic.functionValue (some F)).bind (fun f => (some (σ n s)).bind f)) := by
  have ranked : Ranked n F σ terminal := by
    exact ⟨stop, fun i h x => (row i h x).reads⟩
  have unroll (i : ℕ) (h : i ≤ n) (x : ℝ) :
      P i x (Recursion.iterate F (i+1) (σ i x)) := by
    induction i generalizing x with
    | zero => simpa only [Recursion.iterate,stop] using base x
    | succ i ih =>
      exact next i h x (fun y => Recursion.iterate F (i+1) (σ i y)) _
        (fun y => ih (by omega) y) ((row i h x).compose _)
  have hp := unroll n le_rfl s
  obtain ⟨k,hm⟩ := existsMass _ hp
  rw [ranked.value s hm]
  exact hp

namespace Uniform.Spline

def orbit (n : ℕ) (s m d : ℝ) : ℝ := m^n*s + drift n m*d

private theorem orbit_succ (n : ℕ) (s m d : ℝ) :
    orbit (n+1) s m d = orbit n (m*s+d) m d := by
  unfold orbit
  rw [drift_succ,pow_succ]
  ring

private theorem affine_test {μ : Option (D ℝ)} {x : ℝ}
    (hx : Tree.observe μ id = some x) (hm : massValue μ = some 1) (c d : ℝ) :
    Tree.observe μ (fun y => c*y+d) = some (c*x+d) := by
  cases μ with
  | none => contradiction
  | some μ =>
    change integrate μ (fun x => some x) = some x at hx
    change integrate μ (fun _ => some 1) = some 1 at hm
    have ha : integrate μ (fun y => some (c*y)) = some (c*x) :=
      (integrate_scale_test_defined μ c _ ⟨_,hx⟩).trans (congrArg (Value.mul (some c)) hx)
    have hb := integrate_scale_test_defined μ d _ ⟨_,hm⟩
    rw [hm] at hb
    simp only [Value.mul,mul_one] at hb
    exact (integrate_test_add μ _ _ ⟨_,ha⟩ ⟨_,hb⟩).trans (congrArg₂ Value.add ha hb)

/-- Pull back the observation along an arbitrary affine map, even when
the test is unbounded. In that case the test is a translation, and both
the constant and linear parts of its pullback have defined integrals. -/
theorem Tree.Model.precompose {xs : List Box} {p : Option (D ℝ)} {s : ℝ}
    (hp : Tree.Model p xs id s) (h : valid xs) {f : ℝ → ℝ} (hf : Tree.Score f) (c d : ℝ) :
    Tree.observe p (fun y => f (c*y+d)) =
      Tree.observe (program xs s) (fun y => f (c*y+d)) := by
  rcases hf with ⟨hm,C,hC⟩ | ⟨k,rfl⟩
  · exact hp (fun x => f (c*x+d))
      (Or.inl ⟨hm.comp ((measurable_const.mul measurable_id).add measurable_const),C,fun x => hC _⟩)
  have hx : Tree.observe (program xs s) id = some (s+Spline.mean xs) := moment h s
  have hm : massValue (program xs s) = some 1 :=
    (shiftedLaw_spec h s).1.mass.trans (shiftedLaw_spec h s).2
  have h₁ := hp id (Or.inr ⟨0,by funext x; simp⟩)
  have h₂ := hp (fun _ => 1) (Or.inl ⟨measurable_const,1,by simp⟩)
  simp only [add_assoc]
  exact (affine_test (μ := p) (h₁.trans hx) (h₂.trans hm) _ _).trans (affine_test hx hm _ _).symm

/-- A tree implementing a point can be replaced by this point before
a valid exit. No equality on arbitrary partial continuations is needed. -/
private theorem through_exit {p : Option (D ℝ)} {t : ℝ} (hp : Tree.Model p [] id t)
    {a : Exit} (ha : a.good) {f : ℝ → ℝ} (hf : Tree.Score f) (c d : ℝ) :
    (p.bind fun r => integrate r (fun x => Tree.observe (a.run 0 (c*x+d) 1 (0,1)) f)) =
      Tree.observe (a.run 0 (c*t+d) 1 (0,1)) f := by
  cases p with
  | none => exact absurd (hp f hf) (by simp [Tree.observe,program,integrate])
  | some p =>
    simp only [Option.some_bind]
    have ex {a : Exit} (h : a.good) := Exit.defined (w := (0,1)) zero_lt_one h hf 0 (c*t+d) 1
    induction a with
    | leaf u v ws =>
      obtain ⟨g,hg,e⟩ := Tree.continuation (ws := ws) ha hf
      simp only [Exit.run,Exit.fold,terminalBoxes,pow_zero,one_mul,e]
      simp_rw [show ∀ x, u*(c*x+d)+v = u*c*x+(u*d+v) by intro x; ring]
      exact hp.precompose (by simp [valid]) hg (u*c) (u*d+v)
    | add a b ih jh =>
      have h₁ := ih ha.1
      have h₂ := jh ha.2
      have hd := h₁.symm ▸ ex ha.1
      have he := h₂.symm ▸ ex ha.2
      simp only [Exit.run,Exit.fold,Tree.observe,integrate_addValue]
      exact (integrate_test_add p _ _ hd he).trans (congrArg₂ Value.add h₁ h₂)
    | scale r a ih =>
      have h := ih ha
      have hd := h.symm ▸ ex (a := a) ha
      simp only [Exit.run,Exit.fold,Tree.observe,integrate_scaleValue]
      exact (integrate_scale_test_defined p _ _ hd).trans (congrArg (Value.mul (some r)) h)

variable {ι : Type} {F : Walk ι} {a : Exit}

theorem Mixture.Model.orbit (n : ℕ) (s m d : ℝ) (σ : ℕ → ℝ → ι)
    {input : Option ι} {step : ℝ → Option (D ℝ)}
    (ha : a.good) (hi : input = some (σ n s))
    (stop : ∀ g x, (F g).bind (· (σ 0 x)) = atStop F σ x)
    (row : ∀ i, i < n → ∀ x, Tree.Advance
      (fun g => (F g).bind (· (σ (i+1) x))) (σ i) (step x))
    (hs : ∀ x, Tree.Model (step x) [] id (m*x+d))
    (ht : ∀ x, Stop (atStop F σ x) x a) :
    Model ((Atomic.functionValue (some F)).bind (fun f => input.bind f))
      (.point (Spline.orbit n s m d) a) := by
  rw [hi]
  apply Mixture.Model.point ha
  refine Ranked.realBind_induction
    (fun i x p => Stop p (Spline.orbit i x m d) a) s stop row ?_ ?_ ?_
  · intro x
    simpa [Spline.orbit,drift] using ht x
  · intro i _ x k p ih he f hf
    have existsScore (y : ℝ) : Value.Defined (Tree.observe (k y) f) := by
      rw [ih y f hf]
      exact Exit.defined (w := (0,1)) zero_lt_one ha hf 0 _ 1
    rw [orbit_succ,he f existsScore, Tree.pair]
    simp_rw [fun y => ih y f hf]
    exact through_exit (hs x) ha hf (m^i) (drift i m*d)
  · intro p hp
    exact ⟨_,(Mixture.Model.point ha hp).1.mass.trans
      (Exit.mass (w := (0,1)) zero_lt_one ha 0 _ 1)⟩

#qsym_check_axioms Ranked.realBind_induction
#qsym_check_axioms Tree.Model.precompose
#qsym_check_axioms Mixture.Model.orbit

macro "qsym_walk_rows " name:ident : tactic => `(tactic| (
  · intro g x
    unfold atStop
    qsym_counted_simpa
  · intro i h y
    apply Tree.Advance.direct
    intro g
    qsym_counted_simpa <;> rfl
  intro $name:ident
))

macro "qsym_walk_rows_cps " name:ident : tactic => `(tactic| (
  · intro g x
    unfold atStop
    qsym_counted_simpa
  · intro i h y
    qsym_counted_simpa
    repeat (with_reducible apply Tree.Advance.bind; intro z)
    try norm_num [Functions.castQR,Functions.castZQ,Functions.castNZ,Function1.apply,
      Value.and,Binding.guardValue]
    apply Tree.Advance.call
    rfl
  intro $name:ident
))

macro "qsym_mix_orbit_begin " n:term:max s:term:max m:term:max d:term:max st:term:max : tactic =>
  `(tactic| (
    apply Mixture.Model.orbit $n $s $m $d $st
    · qsym_mix_valid
    · norm_num [Functions.castQR, Functions.castZQ, Functions.castNZ, Function1.apply, Tensor.pairValue,
        Tensor.consValue, Tensor.nilValue, down, up] <;> rfl
  ))

macro "qsym_mix_orbit " n:term:max s:term:max m:term:max d:term:max st:term:max name:ident : tactic =>
  `(tactic| (
    qsym_mix_orbit_begin $n $s $m $d $st
    qsym_walk_rows $name
  ))

macro "qsym_mix_orbit_cps " n:term:max s:term:max m:term:max d:term:max st:term:max name:ident : tactic =>
  `(tactic| (
    qsym_mix_orbit_begin $n $s $m $d $st
    qsym_walk_rows_cps $name
  ))

end Uniform.Spline
end QSym.Distribution
