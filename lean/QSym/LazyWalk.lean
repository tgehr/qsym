import QSym.MixtureBind
import QSym.BinaryWalk

/-! A fresh choice of whether to take a step at each rank.  The walk
acts on test functions by a mixture of a translation and a uniform
average.  Conditioning on the number of active steps yields a finite
binomial sum of translated spline laws. -/
noncomputable section
namespace QSym.Distribution.Uniform.Spline
open MeasureTheory

namespace Lazy

def law (n : ℕ) (s d p : ℝ) (w : Box) :=
  rangeRows (fun k => scaleValue (some ((n.choose k : ℝ)*p^k*(1-p)^(n-k)))
    (chooseLaw k (s+n*d) w)) (n+1)

def mean (n : ℕ) (s d p : ℝ) (w : Box) : ℝ := s+n*(d+p*((w.1+w.2)/2))

variable {w : Box} {f g : ℝ → ℝ}

def Average (w : Box) (f g : ℝ → ℝ) :=
  ∀ x, partialIntegral volume (fun z => some (Uniform.pdf w.1 w.2 z * f (x+z))) = some (g x)

theorem Average.translate (h : Average w f g) (d : ℝ) :
    Average w (fun x => f (x+d)) (fun x => g (x+d)) :=
  fun x => by simpa only [add_right_comm x _ d] using h (x+d)

theorem Average.scale (h : Average w f g) (a : ℝ) :
    Average w (fun x => a * f x) (fun x => a * g x) := by
  intro x
  have e := partialIntegral_scale_defined volume a _ ⟨_,h x⟩
  rw [h x] at e
  simpa only [Value.mul,mul_left_comm] using e

theorem Average.add {u v : ℝ → ℝ} (h : Average w f g) (e : Average w u v) :
    Average w (fun x => f x+u x) (fun x => g x+v x) := by
  intro x
  have a := partialIntegral_add_defined volume _ _ ⟨_,h x⟩ ⟨_,e x⟩
  rw [h x,e x] at a
  simpa only [Value.add,mul_add] using a

theorem shiftScore (hf : Tree.Score f) (d : ℝ) : Tree.Score (fun x => f (x+d)) := by
  rcases hf with ⟨hm,C,hC⟩ | ⟨c,rfl⟩
  · exact Or.inl ⟨hm.comp (measurable_id.add measurable_const), C, fun x => hC _⟩
  · exact Or.inr ⟨d+c,funext fun x => add_assoc x d c⟩

theorem Average.mixture (h : Average w f g) (hw : w.1 < w.2) (hf : Tree.Score f) (p : ℝ) :
    Tree.Score (fun x => (1-p)*f x+p*g x) := by
  rcases hf with ⟨hm,C,hC⟩ | ⟨c,rfl⟩
  · let a (t x : ℝ) := Uniform.pdf w.1 w.2 x * f (t+x)
    have hi (t : ℝ) : Integrable (a t) :=
      ((Uniform.integrable w.1 w.2).bdd_mul (hm.comp (measurable_const.add measurable_id)).aestronglyMeasurable
        ⟨C, fun x => hC (t+x)⟩).congr (Filter.Eventually.of_forall fun x => mul_comm _ _)
    have hh : Measurable (Function.uncurry a) :=
      ((Uniform.measurable w.1 w.2).comp measurable_snd).mul (hm.comp (measurable_fst.add measurable_snd))
    have e (t : ℝ) : g t = ∫ x, a t x :=
      Option.some.inj ((h t).symm.trans (Convolution.partial_of_integrable (hi t)))
    have mg : Measurable g := by
      rw [funext e]; exact hh.stronglyMeasurable.integral_prod_right.measurable
    refine Or.inl ⟨(measurable_const.mul hm).add (measurable_const.mul mg),
      ‖1-p‖*C+‖p‖*(∫ x, ‖Uniform.pdf w.1 w.2 x‖ * C), fun t => ?_⟩
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_mul,e t]
    refine add_le_add (mul_le_mul_of_nonneg_left (hC t) (norm_nonneg _))
      (mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm (a t)).trans
        (integral_mono (hi t).norm ((Uniform.integrable w.1 w.2).norm.mul_const C)
          (fun x => ?_))) (norm_nonneg _))
    simp only [a, norm_mul]
    exact mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _)
  · refine Or.inr ⟨c+p*((w.1+w.2)/2),?_⟩
    funext x
    have e : g x = (w.1+w.2)/2+(x+c) := by
      apply Option.some.inj
      rw [← h x,← Uniform.shift_mean hw]
      simp only [add_assoc, add_comm, add_left_comm]
    rw [e]; ring

def sample (p : ℝ) (n k : ℕ) (a : ℕ → ℝ → ℝ) (x : ℝ) :=
  BinaryWalk.moments k 1 1 p n (fun j => a j x)

theorem sample_succ (p : ℝ) (n k : ℕ) (a : ℕ → ℝ → ℝ) :
    sample p (n+1) k a = fun x => (1-p)*sample p n k a x+p*sample p n (k+1) a x := by
  funext x
  simp only [sample,BinaryWalk.moments_head,one_mul]

theorem all_scores (hw : w.1 < w.2) (hf : Tree.Score f)
    {a : ℕ → ℝ → ℝ} (ha : ∀ k x, Tree.observe (program (weights 1 w k) x) f = some (a k x))
    (p : ℝ) (n k : ℕ) :
    Tree.Score (sample p n k a) ∧ Average w (sample p n k a) (sample p n (k+1) a) := by
  induction n generalizing k with
  | zero =>
    obtain ⟨g,hg,eg⟩ := Tree.continuation (weights_valid one_ne_zero hw k) hf
    have eq : a k = g := funext fun x => Option.some.inj ((ha k x).symm.trans (eg x))
    refine ⟨show Tree.Score (a k) from eq.symm ▸ hg, ?_⟩
    intro x
    change partialIntegral volume (fun z => some (Uniform.pdf w.1 w.2 z*a k (x+z))) =
      some (a (k+1) x)
    rw [← ha (k+1) x, weights, show scaled ((1:ℝ)^k) w = w by
      simp [scaled,min_eq_left hw.le,max_eq_right hw.le], Tree.observe,program,Convolution.applyLaw]
    unfold Tree.observe at ha
    simp_rw [ha]
    rfl
  | succ n ih =>
    rw [sample_succ,sample_succ]
    exact ⟨(ih k).2.mixture hw (ih k).1 p, ((ih k).2.scale (1-p)).add ((ih (k+1)).2.scale p)⟩

theorem observe_law (hw : w.1 < w.2) (hf : Measurable f) (hb : ∃ C, ∀ x, ‖f x‖ ≤ C)
    {a : ℕ → ℝ → ℝ} (ha : ∀ k x, Tree.observe (program (weights 1 w k) x) f = some (a k x))
    (n : ℕ) (s d p : ℝ) : Tree.observe (law n s d p w) f = some (sample p n 0 a (s+n*d)) := by
  have h (k : ℕ) (x : ℝ) : Tree.observe (chooseLaw k x w) f = some (a k x) := by
    rw [chooseLaw_eq hw, Tree.observe,← inspect one_ne_zero hw k x f hf hb, one_pow, one_mul]
    exact ha k x
  unfold Tree.observe at *
  rw [law, pair_range,sample,BinaryWalk.count]
  simp [Summation.finite, integrate_scaleValue, h, Value.mul]

theorem mass {n : ℕ} {s d p : ℝ} (hw : w.1 < w.2) :
    massValue (law n s d p w) = some 1 := by
  have h (k : ℕ) (x : ℝ) : Tree.observe (program (weights 1 w k) x) (fun _ => 1) = some 1 :=
    by simpa only [one_pow,one_mul] using (inspect one_ne_zero hw k x).mass.trans (walk_mass one_ne_zero hw x k)
  exact (observe_law hw measurable_const ⟨1,by simp⟩ (a := fun _ _ => 1) h n s d p).trans
    (congrArg some (BinaryWalk.const_test 0 1 1 p n 1))

/-- The affine offset may be carried in the state, in the weighted
interval, or split between the two. Only the translated endpoints matter. -/
inductive Choice (d p : ℝ) (w : Box) : Exit → Prop
  | idleFirst {r q : ℝ} {v : Box} (hr : r = 1-p)
      (hl : q+v.1 = d+w.1) (hu : q+v.2 = d+w.2) :
      Choice d p w (.add (.scale r (.leaf 1 d [])) (.scale p (.leaf 1 q [v])))
  | moveFirst {r q : ℝ} {v : Box} (hr : r = 1-p)
      (hl : q+v.1 = d+w.1) (hu : q+v.2 = d+w.2) :
      Choice d p w (.add (.scale p (.leaf 1 q [v])) (.scale r (.leaf 1 d [])))

theorem Average.offset (hg : Average w f g) {q d : ℝ} {v : Box}
    (hl : q+v.1 = d+w.1) (hu : q+v.2 = d+w.2) (x : ℝ) :
    Tree.observe (program [v] (x+q)) f = some (g (x+d)) := by
  have e : (fun z => Uniform.pdf v.1 v.2 (z-(x+q))) =
      (fun z => Uniform.pdf w.1 w.2 (z-(x+d))) := by
    funext z
    have l : v.1 ≤ z-(x+q) ↔ w.1 ≤ z-(x+d) := by constructor <;> intro <;> linarith
    have u : z-(x+q) ≤ v.2 ↔ z-(x+d) ≤ w.2 := by constructor <;> intro <;> linarith
    have width : v.2-v.1 = w.2-w.1 := by linarith
    simp [Uniform.pdf, Set.indicator, Set.mem_Icc, l, u, width]
  rw [Tree.observe, program, Convolution.applyLaw]
  change ((Convolution.law (Uniform.pdf v.1 v.2)).bind fun m =>
    integrate m (fun z => some (f (x+q+z)))) = _
  rw [translated,e,← translated]
  exact hg _

theorem Choice.observe {d p x : ℝ} {e : Exit} (he : Choice d p w e)
    {r : Option (D ℝ)} (hr : Stop r x e)
    (hf : Tree.Score f) (hg : Average w f g) :
    Tree.observe r f = some ((1-p)*f (x+d)+p*g (x+d)) := by
  rw [hr f hf]
  cases he with
  | idleFirst h l u | moveFirst h l u =>
    have ht := hg.offset l u x
    unfold Tree.observe at ht
    simp only [Exit.run, Exit.fold, terminalBoxes,pow_zero,one_mul,Tree.observe,
      integrate_addValue,integrate_scaleValue,ht,h]
    simp [program,integrate,Value.add,Value.mul, add_comm]

open GraphFibre

theorem pairing (r : Option (D ℝ)) (k : ℝ → Option (D ℝ)) (f : ℝ → ℝ) :
    Tree.observe (realBindValue r (some k)) f =
      r.bind (fun m => integrate m (fun x => Tree.observe (k x) f)) := by
  unfold Tree.observe
  rw [realBind_total]
  cases r with
  | none => rfl
  | some r => exact integrate_bind r k _

variable {ι : Type} {n : ℕ} {F : Walk ι} {σ : ℕ → ℝ → ι} {d p s : ℝ} {e : Exit}

def Row (k : ℝ → ι) (r : (ι → Option (D ℝ)) → Option (D ℝ)) (x : ℝ) (e : Exit) :=
  ∃ t, (∀ y, r y = realBindValue t (some fun z => y (k z))) ∧ Stop t x e

theorem Row.bind {k : ℝ → ι} {t : Option (D ℝ)} {x : ℝ} (ht : Stop t x e) :
    Row k (fun y => realBindValue t (some fun z => y (k z))) x e := ⟨_,fun _ => rfl,ht⟩

theorem Row.add {k : ℝ → ι} {u v : (ι → Option (D ℝ)) → Option (D ℝ)}
    {x : ℝ} {a b : Exit} (ha : Row k u x a) (hb : Row k v x b) :
    Row k (fun y => addValue (u y) (v y)) x (.add a b) := by
  obtain ⟨s,hs,es⟩ := ha
  obtain ⟨t,ht,et⟩ := hb
  exact ⟨_,fun y => by simp only [realBind_addValue,hs,ht],es.add et⟩

theorem Row.scale {k : ℝ → ι} {u : (ι → Option (D ℝ)) → Option (D ℝ)}
    {x c : ℝ} {a : Exit} {q : Option ℝ} (hq : q = some c) (ha : Row k u x a) :
    Row k (fun y => scaleValue q (u y)) x (.scale c a) := by
  obtain ⟨s,hs,es⟩ := ha
  exact ⟨_,fun y => by simp only [realBind_scaleValue,hs],Stop.scale hq es⟩

theorem Row.point {k : ℝ → ι} {z x : ℝ} (h : Stop (some (.dirac z)) x e) :
    Row k (fun y => y (k z)) x e := ⟨_,fun _ => rfl,h⟩

structure Kernels (n : ℕ) (d p : ℝ) (w : Box) (e : Exit) (F : Walk ι) (σ : ℕ → ℝ → ι) : Prop where
  order : Choice d p w e
  stop : ∀ g x, (F g).bind (· (σ 0 x)) = some (.dirac x)
  step : ∀ i, i < n → ∀ x, Row (σ i) (fun g => (F g).bind (· (σ (i+1) x))) x e

theorem Kernels.ranked (h : Kernels n d p w e F σ) :
    Ranked n F σ (fun x => some (.dirac x)) := by
  refine ⟨h.stop, ?_⟩
  intro i hi x g k hg
  obtain ⟨r,hr,_⟩ := h.step i hi x
  dsimp only at hr
  rw [hr,hr k,funext hg]

/-- The same induction step applies to a materialized sequence of
binds and to the approximants of a ranked recursive body. -/
def Flat (n : ℕ) (s d p : ℝ) (w : Box) (r : Option (D ℝ)) :=
  ∀ {f : ℝ → ℝ}, Tree.Score f → ∀ {a : ℕ → ℝ → ℝ},
    (∀ k x, Tree.observe (program (weights 1 w k) x) f = some (a k x)) →
    Tree.observe r f = some (sample p n 0 a (s+n*d))

theorem Flat.point : Flat 0 s d p w (some (.dirac s)) := by
  intro f hf a ha
  rw [Nat.cast_zero,zero_mul,add_zero]
  exact ha 0 s

theorem Flat.step (e : Exit) {r : Option (D ℝ)} {k : ℝ → Option (D ℝ)}
    (hw : w.1 < w.2) (he : Choice d p w e) (hs : Stop r s e)
    (hk : ∀ x, Flat n x d p w (k x)) :
    Flat (n+1) s d p w (realBindValue r (some k)) := by
  intro f hf a ha
  obtain ⟨ht,hu⟩ := all_scores hw hf ha p n 0
  rw [pairing]
  simp_rw [fun x => hk x hf ha]
  have z := he.observe hs (shiftScore ht (n*d)) (hu.translate (n*d))
  rw [sample_succ,Nat.cast_succ,add_mul, one_mul, add_comm (↑n*d) d,← add_assoc]
  exact z

theorem Flat.single (e : Exit) {r : Option (D ℝ)}
    (hw : w.1 < w.2) (he : Choice d p w e) (hs : Stop r s e) :
    Flat 1 s d p w r := by
  intro f hf a ha
  have h := Flat.step e (n := 0) (k := fun z => some (.dirac z)) hw he hs
    (fun _ => Flat.point) hf ha
  rw [pairing] at h
  exact h

theorem Flat.report (n : ℕ) (s d p : ℝ) (w : Box) {r : Option (D ℝ)}
    (hw : w.1 < w.2) (h : Flat n s d p w r) : BoundedEq r (law n s d p w) := by
  intro f hf hb
  have hs : Tree.Score f := Or.inl ⟨hf,hb⟩
  choose a _ ha using fun k => Tree.continuation (weights_valid one_ne_zero hw k) hs
  exact (h hs ha).trans (observe_law hw hf hb ha n s d p).symm

theorem Flat.unit {r : Option (D ℝ)} (h : Flat n s d p w r) (hw : w.1 < w.2) :
    massValue r = some 1 :=
  (Flat.report n s d p w hw h).mass.trans (mass hw)

theorem Flat.expected (n : ℕ) (s d p : ℝ) (w : Box) {r : Option (D ℝ)}
    (hw : w.1 < w.2) (h : Flat n s d p w r) : ConditionalMean r id (mean n s d p w) := by
  refine ⟨1,one_pos,h.unit hw,?_⟩
  have a (k : ℕ) (x : ℝ) : Tree.observe (program (weights 1 w k) x) id =
      some (((w.1+w.2)/2)*k + x) := by
    rw [Tree.observe]
    simp only [id_eq,moment (weights_valid one_ne_zero hw k),weights_mean,drift,if_true,
      mul_comm ((w.1+w.2)/2) _,add_comm x _]
  refine (h (f := id) (Or.inr ⟨0,by funext x; simp⟩)
    (a := fun k x => ((w.1+w.2)/2)*k+x) a).trans ?_
  rw [sample,BinaryWalk.affine]
  simp [mean]
  ring

theorem Kernels.unroll (h : Kernels n d p w e F σ) (hw : w.1 < w.2)
    (i : ℕ) (hi : i ≤ n) (x : ℝ) :
    Flat i x d p w (Recursion.iterate F (i+1) (σ i x)) := by
  induction i generalizing x with
  | zero => simp only [Recursion.iterate,h.stop]; exact Flat.point
  | succ i ih =>
    obtain ⟨r,hr,hs⟩ := h.step i hi x
    dsimp only at hr
    change Flat _ _ _ _ _ ((F (Recursion.iterate F (i+1))).bind (· (σ (i+1) x)))
    rw [hr]
    exact Flat.step e hw h.order hs (ih (by omega))

theorem solve (σ : ℕ → ℝ → ι) (e : Exit)
    {input : Option ι} (hw : w.1 < w.2) (hi : input = some (σ n s)) (h : Kernels n d p w e F σ) :
    Flat n s d p w ((Atomic.functionValue (some F)).bind (fun f => input.bind f)) := by
  have u : Flat n s d p w (Recursion.iterate F (n+1) (σ n s)) := h.unroll hw n le_rfl s
  rw [hi,h.ranked.value s (u.unit hw)]
  exact @u

#qsym_check_axioms solve
#qsym_check_axioms Flat.single
#qsym_check_axioms Flat.report
#qsym_check_axioms Flat.expected
#qsym_check_axioms mass
end Lazy

open GraphFibre
variable {d p q : Option (D ℝ)} {k : ℝ → Option (D ℝ)} {r : ℝ}

/-- A total change of output coordinates lets a linearity proof pass
through the source of a real bind. No inverse is needed. -/
theorem Lazy.preimage (d : Option (D ℝ)) (k : ℝ → Option (D ℝ))
    (hk : ∀ x, k x = some (.dirac (pointOf (k x)))) (f : ℝ → ℝ) :
    Tree.observe (realBindValue d (some k)) f =
      Tree.observe d (fun x => f (pointOf (k x))) := by
  rw [Lazy.pairing]
  have hx (x : ℝ) : Tree.observe (k x) f = some (f (pointOf (k x))) := by
    conv => lhs; arg 1; rw [hk x]
    rfl
  simp_rw [hx]
  rfl

theorem Joined.preimage (hk : ∀ x, k x = some (.dirac (pointOf (k x)))) (h : Joined d p q) :
    Joined (realBindValue d (some k)) (realBindValue p (some k)) (realBindValue q (some k)) := by
  intro f
  simp only [Lazy.preimage _ _ hk]
  exact h _

theorem Factored.preimage (hk : ∀ x, k x = some (.dirac (pointOf (k x)))) (h : Factored d r p) :
    Factored (realBindValue d (some k)) r (realBindValue p (some k)) := by
  intro f
  simp only [Lazy.preimage _ _ hk]
  exact h _

#qsym_check_axioms Joined.preimage
#qsym_check_axioms Factored.preimage

macro "qsym_lazy_map" : tactic => `(tactic| (
  intro x
  norm_num [GraphFibre.pointOf,Functions.castQR,Functions.castZQ,Functions.castNZ,Function1.apply,
    Value.and,Binding.guardValue]
))

macro "qsym_lazy_bind_add" : tactic => `(tactic| (
  apply Stop.join
  · repeat' first
      | solve | qsym_joined
      | (with_reducible apply Joined.preimage; · qsym_lazy_map)
  · qsym_mix_valid
  · qsym_mix_valid
))

macro "qsym_lazy_bind_scale" : tactic => `(tactic| (
  apply Stop.factor
  · repeat' first
      | solve | qsym_factored
      | (with_reducible apply Factored.preimage; · qsym_lazy_map)
  · qsym_mix_valid
))

macro "qsym_lazy_mass" : tactic => `(tactic| (apply Lazy.mass; norm_num))

macro "qsym_lazy_choice" : tactic => `(tactic| (
  first | apply Lazy.Choice.idleFirst | apply Lazy.Choice.moveFirst
  all_goals norm_num
))

macro "qsym_lazy_flat " n:term:max s:term:max d:term:max p:term:max a:term:max b:term:max : tactic =>
  `(tactic| (
    qsym_loop_evaluate
    first
    | apply Lazy.Flat.report $n $s $d $p ($a,$b)
    | apply Lazy.Flat.expected $n $s $d $p ($a,$b)
    · norm_num
  ))

macro "qsym_lazy_push " e:term:max x:ident : tactic => `(tactic| (
  apply Lazy.Flat.step $e
  · norm_num
  · qsym_lazy_choice
  rotate_left
  intro $x:ident
  rotate_right
))

macro "qsym_lazy_single " e:term:max : tactic => `(tactic| (
  apply Lazy.Flat.single $e
  · norm_num
  · qsym_lazy_choice
))

macro "qsym_lazy_done" : tactic => `(tactic| apply Lazy.Flat.point)

macro "qsym_lazy_core " n:term:max s:term:max d:term:max p:term:max a:term:max b:term:max
    st:term:max e:term:max x:ident : tactic => `(tactic| (
  qsym_lazy_flat $n $s $d $p $a $b
  apply Lazy.solve $st $e
  · norm_num
  · norm_num [Functions.castQR,Functions.castZQ,Functions.castNZ,Function1.apply,Tensor.pairValue,
      Tensor.consValue,Tensor.nilValue,down,up] <;> rfl
  constructor
  · qsym_lazy_choice
  · intro g y
    qsym_counted_simpa <;> rfl
  intro i hi $x:ident
  qsym_counted_simpa
))

macro "qsym_lazy_row_add" : tactic => `(tactic| apply Lazy.Row.add)
macro "qsym_lazy_row_scale" : tactic => `(tactic| (
  apply Lazy.Row.scale
  · norm_num [Functions.castNZ, Functions.castZQ, Functions.castQR, Function1.apply]
))
macro "qsym_lazy_row_bind" : tactic => `(tactic| apply Lazy.Row.bind)
macro "qsym_lazy_row_point" : tactic => `(tactic| (
  conv =>
    arg 2
    norm_num [Functions.castQR,Functions.castZQ,Functions.castNZ,Function1.apply,Value.and,
      Binding.guardValue]
  apply Lazy.Row.point
))
end QSym.Distribution.Uniform.Spline
