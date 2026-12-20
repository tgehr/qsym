import QSym.MixtureSpline

/-! Uniform draws before an affine walk can join the other spline intervals.
Moving a draw across a walk uses commutation of finite differences on the
reported densities. No interchange of partial integrals is needed. -/
noncomputable section
namespace QSym.Distribution.Uniform.Spline
open MeasureTheory

/-- Knot differences commute, including when the intervals have different
widths. Their order does not affect the support or the first moment. -/
theorem perm_boxes {xs ys : List Box} (h : xs.Perm ys) :
    lower xs = lower ys ∧ upper xs = upper ys ∧ mean xs = mean ys ∧
    ∀ i, differences xs i = differences ys i := by
  induction h with
  | nil => exact ⟨rfl,rfl,rfl,fun _ => rfl⟩
  | cons w h ih =>
    rcases ih with ⟨l,u,m,d⟩
    refine ⟨by rw [lower,lower,l],by rw [upper,upper,u],by rw [mean,mean,m],fun i => ?_⟩
    exact congrArg (diff w) (d i)
  | swap p q xs =>
    refine ⟨by simp only [lower,add_left_comm],by simp only [upper,add_left_comm],
      by simp only [mean,add_left_comm],fun i => ?_⟩
    funext x
    change diff q (diff p (differences xs i)) x = diff p (diff q (differences xs i)) x
    simp only [diff, sub_sub, add_comm]
    ring
  | trans h k ih jh =>
    exact ⟨ih.1.trans jh.1,ih.2.1.trans jh.2.1,ih.2.2.1.trans jh.2.2.1,
      fun i => (ih.2.2.2 i).trans (jh.2.2.2 i)⟩

theorem shiftedLaw_perm {xs ys : List Box} (h : xs.Perm ys) (hx : valid xs) (t : ℝ) :
    shiftedLaw xs t = shiftedLaw ys t := by
  by_cases hl : 2 ≤ xs.length
  · have hy : valid ys := fun w hw => hx w (h.mem_iff.mpr hw)
    have e (ws : List Box) (hw : valid ws) (hi : 2 ≤ ws.length) :
        shiftedLaw ws t = Convolution.law (groupedDensity 0 1 t ws) := by
      simpa only [List.nil_append,List.length_nil,lower,add_zero] using
        shifted_group [] ws 1 t (by simp) hw (by simpa)
    obtain ⟨l,u,_,d⟩ := perm_boxes h
    rw [e xs hx hl,e ys hy (by rwa [← h.length_eq])]
    apply congrArg Convolution.law
    funext x
    simp only [groupedDensity,l,u,h.length_eq,d]
  have eq : xs = ys := by
    match xs with
    | [] => exact (List.Perm.nil_eq h)
    | [w] => exact (List.perm_singleton.mp h.symm).symm
    | _::_::_ => simp at hl
  rw [eq]

namespace Exit

/-- Freeze the innovations already accounted for in the walk. This permits
the same transition theorem to act on an independent earlier coordinate. -/
def freeze (n : ℕ) (m : ℝ) (w : Box) : Exit → Exit
  | .leaf c d ws => .leaf (c*m^n) d (terminalBoxes m w c ws n)
  | .add a b => .add (freeze n m w a) (freeze n m w b)
  | .scale r a => .scale r (freeze n m w a)

/-- Move an independent interval to the ungrouped part of each spline.
Drop the interval if the output is independent of this draw. -/
def prepend (p : Box) (t : ℝ) : Exit → Exit
  | .leaf c d ws => .leaf c d (if c*t = 0 then ws else scaled (c*t) p :: ws)
  | .add a b => .add (prepend p t a) (prepend p t b)
  | .scale r a => .scale r (prepend p t a)

variable {n : ℕ} {m : ℝ} {w p : Box} {a : Exit}

theorem good_freeze (hw : w.1 < w.2) (ha : a.good) : (freeze n m w a).good := by
  induction a with
  | leaf c d ws => exact terminalBoxes_valid hw ha n
  | add a b ih jh => exact ⟨ih ha.1,jh ha.2⟩
  | scale r a ih => exact ih ha

theorem good_prepend (hp : p.1 < p.2) (ha : a.good) (t : ℝ) : (prepend p t a).good := by
  induction a with
  | leaf c d ws =>
    rw [prepend,good]
    split
    · exact ha
    · exact List.forall_mem_cons.mpr ⟨scaled_valid (by assumption) hp,ha⟩
  | add a b ih jh => exact ⟨ih ha.1,jh ha.2⟩
  | scale r a ih => exact ih ha

theorem run_freeze (n : ℕ) (m x : ℝ) (p w : Box) (a : Exit) :
    run 0 x 1 p (freeze n m w a) = run n x m w a := by
  unfold run
  induction a with
  | leaf c d ws => simp only [freeze,fold,terminalBoxes,pow_zero,one_mul,mul_assoc]
  | add a b ih jh => rw [freeze,fold,fold,ih,jh]
  | scale r a ih => rw [freeze,fold,fold,ih]

theorem reorder (n : ℕ) (m c : ℝ) (p w : Box) (ws : List Box) :
    (terminalBoxes 1 p (c*m^n) (terminalBoxes m w c ws n) 1).Perm
      (terminalBoxes m w c (if c*m^n = 0 then ws else scaled (c*m^n) p :: ws) n) := by
  rw [terminalBoxes, pow_zero, mul_one, terminalBoxes]
  split
  · exact List.Perm.refl _
  suffices ∀ (k : ℕ) (u : Box), (u :: terminalBoxes m w c ws k).Perm
      (terminalBoxes m w c (u :: ws) k) from this n _
  intro k u
  induction k with
  | zero => exact List.Perm.refl _
  | succ i ih =>
    rw [terminalBoxes,terminalBoxes]
    split
    · exact ih
    · exact (List.Perm.swap _ _ _).trans (List.Perm.cons _ ih)

theorem frozen_model (hw : w.1 < w.2) (hp : p.1 < p.2) (ha : a.good) (n : ℕ) (m : ℝ) :
    model 1 0 1 p (freeze n m w a) = model n 0 m w (prepend p (m^n) a) := by
  unfold model
  induction a with
  | leaf c d ws =>
    have hv := terminalBoxes_valid (c := c) (m := m) hw (ws := ws) ha n
    have hr := good_prepend (a := .leaf c d ws) hp ha (m^n)
    rw [freeze,fold,prepend,fold,terminal_eq _ _ _ _ _ _ _ hp hv,
      terminal_eq _ _ _ _ _ _ _ hw hr]
    simp only [mul_zero,zero_add]
    exact shiftedLaw_perm (reorder n m c p w ws) (terminalBoxes_valid hp hv 1) d
  | add a b ih jh => rw [freeze,fold,prepend,fold,ih ha.1,jh ha.2]
  | scale r a ih => rw [freeze,fold,prepend,fold,ih ha]

theorem frozen_mean (p w : Box) (n : ℕ) (m : ℝ) (a : Exit) :
    score (terminalMean 1 0 1 p) (freeze n m w a) =
      score (terminalMean n 0 m w) (prepend p (m^n) a) := by
  induction a with
  | leaf c d ws =>
    have e := (perm_boxes (reorder n m c p w ws)).2.2.1
    simp only [terminalBoxes_mean] at e
    simp only [freeze,prepend,score,terminalMean,mul_zero,zero_add,terminalBoxes_mean]
    linarith
  | add a b ih jh => rw [freeze,score,prepend,score,ih,jh]
  | scale r a ih => rw [freeze,score,prepend,score,ih]

end Exit

namespace Mixture

@[simp] def drawScaled (l r : ℝ) (n : ℕ) (m : ℝ) (w : Box) (a : Exit) :=
  walk n 0 m w (a.prepend (l,r) (m^n))

@[simp] def drawBox (l r : ℝ) (n : ℕ) (w : Box) (a : Exit) :=
  drawScaled l r n 1 w a

@[simp] theorem weight_prepend (p : Box) (t : ℝ) (a : Exit) :
    Exit.score (fun _ _ _ => 1) (a.prepend p t) = Exit.score (fun _ _ _ => 1) a := by
  induction a with
  | leaf => rfl
  | add a b ih jh => rw [Exit.prepend,Exit.score,Exit.score,ih,jh]
  | scale r a ih => rw [Exit.prepend,Exit.score,Exit.score,ih]

@[simp] theorem mean_prepend (p : Box) (t : ℝ) (a : Exit) (n : ℕ) (m : ℝ) (w : Box) :
    Exit.score (terminalMean n 0 m w) (a.prepend p t) =
      Exit.score (fun c d ws => terminalMean n 0 m w c d ws + c*t*((p.1+p.2)/2)) a := by
  induction a with
  | leaf c d ws =>
    rw [Exit.prepend,Exit.score,Exit.score,terminalMean,terminalMean]
    split
    · rename_i h
      rw [h,zero_mul,add_zero]
    · rw [Spline.mean]
      simp only [scaled,min_add_max]
      ring
  | add a b ih jh => rw [Exit.prepend,Exit.score,Exit.score,ih,jh]
  | scale r a ih => rw [Exit.prepend,Exit.score,Exit.score,ih]

@[simp] theorem valid_prepend (l r t : ℝ) (a : Exit) (h : l < r) :
    (a.prepend (l,r) t).good ↔ a.good := by
  refine ⟨?_, fun ha => Exit.good_prepend h ha t⟩
  induction a with
  | leaf c d ws =>
    simp only [Exit.prepend, Exit.good]
    split
    · exact id
    · exact fun hw => (List.forall_mem_cons.mp hw).2
  | add a b ih jh => exact fun h => ⟨ih h.1,jh h.2⟩
  | scale r a ih => exact ih

theorem Model.drawScaled {l r : ℝ} {n : ℕ} {m : ℝ} {w : Box} {a : Exit}
    {p : ℝ → Option ℝ} {k : ℝ → Option (D ℝ)}
    (hl : l < r) (hw : w.1 < w.2) (ha : a.good)
    (hp : ∀ x, p x = some (Uniform.pdf l r x))
    (hk : ∀ x, Model (k x) (.walk n x m w a)) :
    Model (GraphFibre.realBindValue (weightValue (some p) lebesgueValue) (some k))
      (.drawScaled l r n m w a) := by
  rw [Convolution.weight_law hp]
  let q : Box := (l,r)
  have hq : q.1 < q.2 := hl
  have hg := Exit.good_freeze (n := n) (m := m) hw ha
  have step (f : ℝ → ℝ) (hf : Tree.Score f)
      (e : ∀ x, Tree.observe (k x) f = Tree.observe (a.run n x m w) f) :
      Tree.observe (GraphFibre.realBindValue (Convolution.law (Uniform.pdf l r)) (some k)) f =
        Tree.observe ((a.freeze n m w).run 1 0 1 q) f := by
    refine Eq.trans ?_ (Exit.next hq hg hf 0 0 1)
    unfold Tree.observe
    rw [Convolution.applyLaw]
    apply congrArg (partialIntegral volume)
    funext z
    rw [mul_zero,zero_add,Exit.run_freeze]
    exact congrArg (Value.mul _) (e z)
  constructor
  · intro f hf hb
    refine (step f (Or.inl ⟨hf,hb⟩) ?_).trans ?_
    · intro x
      exact ((hk x).1 f hf hb).trans (Exit.report hw ha n x m f hf hb).symm
    · rw [Mixture.drawScaled,law,← Exit.frozen_model hw hq ha n m]
      exact Exit.report hq hg 1 0 1 f hf hb
  · refine (step id (Or.inr ⟨0,by funext x; simp⟩) ?_).trans ?_
    · intro x
      exact (hk x).2.trans (Exit.average hw ha n x m).symm
    · exact (Exit.average hq hg 1 0 1).trans (congrArg some (Exit.frozen_mean q w n m a))

end Mixture

#qsym_check_axioms shiftedLaw_perm
#qsym_check_axioms Mixture.Model.drawScaled

macro "qsym_mix_box " name:ident a:term:max b:term:max : tactic => `(tactic| (
  try unfold Mixture.drawBox
  apply Mixture.Model.drawScaled
  · norm_num
  · norm_num
  · qsym_mix_valid
  · qsym_uniform_weight $a $b
  intro $name:ident
))
end QSym.Distribution.Uniform.Spline
