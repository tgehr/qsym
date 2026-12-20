import QSym.ProjectedWalk

/-! A random initial state can survive a deterministic transition.
Pull its affine orbit back through every exit before integrating the
initial interval. This keeps subsequent observations on the same draw. -/
noncomputable section
namespace QSym.Distribution.Uniform.Spline

def Exit.pull (q t : ℝ) : Exit → Exit
  | .leaf c d ws => .leaf (c*q) (c*t+d) ws
  | .add a b => .add (a.pull q t) (b.pull q t)
  | .scale r a => .scale r (a.pull q t)

@[simp] theorem Exit.good_pull (a : Exit) (q t : ℝ) :
    (a.pull q t).good ↔ a.good := by
  induction a <;> simp_all [Exit.pull, Exit.good]

@[simp] theorem Exit.weight_pull (a : Exit) (q t : ℝ) :
    Exit.score (fun _ _ _ => 1) (a.pull q t) = Exit.score (fun _ _ _ => 1) a := by
  induction a <;> simp_all [Exit.pull, Exit.score]

theorem Exit.run_pull (a : Exit) (n : ℕ) (q s m d y : ℝ) (p : Box) :
    (a.pull (m^n*q) (orbit n s m d)).run 0 y 1 p =
      a.run 0 (orbit n (q*y+s) m d) 1 (0,1) := by
  unfold Exit.run
  induction a with
  | leaf c b ws =>
    simp only [Exit.pull,Exit.fold,terminalBoxes,orbit,pow_zero,one_mul]
    congr 1
    ring
  | add a b ih jh => rw [Exit.pull,Exit.fold,Exit.fold,ih,jh]
  | scale r a ih => rw [Exit.pull,Exit.fold,Exit.fold,ih]

namespace Mixture

@[simp] def drawOrbit (l r : ℝ) (n : ℕ) (q s m d : ℝ) (a : Exit) :=
  walk 1 0 1 (l,r) (a.pull (m^n*q) (Spline.orbit n s m d))

theorem Model.drawOrbit {l r : ℝ} {n : ℕ} {q s m d : ℝ} {a : Exit}
    {p : ℝ → Option ℝ} {k : ℝ → Option (D ℝ)}
    (hl : l < r) (ha : a.good) (hp : ∀ x, p x = some (Uniform.pdf l r x))
    (hk : ∀ y, Model (k y) (.point (Spline.orbit n (q*y+s) m d) a)) :
    Model (GraphFibre.realBindValue (weightValue (some p) lebesgueValue) (some k))
      (.drawOrbit l r n q s m d a) := by
  let b := a.pull (m^n*q) (Spline.orbit n s m d)
  have hb : b.good := (Exit.good_pull _ _ _).mpr ha
  have hw : (l,r).1 < (l,r).2 := hl
  rw [Convolution.weight_law hp]
  have step (f : ℝ → ℝ) (hf : Tree.Score f)
      (h : ∀ y, Tree.observe (k y) f =
        Tree.observe (a.run 0 (Spline.orbit n (q*y+s) m d) 1 (0,1)) f) :
      Tree.observe (GraphFibre.realBindValue (Convolution.law (Uniform.pdf l r)) (some k)) f =
        Tree.observe (b.run 1 0 1 (l,r)) f := by
    refine Eq.trans ?_ (Exit.next hw hb hf 0 0 1)
    unfold Tree.observe
    rw [Convolution.applyLaw]
    apply congrArg (partialIntegral MeasureTheory.volume)
    funext y
    simp only [b, mul_zero,zero_add, Exit.run_pull]
    exact congrArg (Value.mul _) (h y)
  constructor
  · intro f hf hbound
    refine (step f (Or.inl ⟨hf,hbound⟩) ?_).trans (Exit.report hw hb 1 0 1 f hf hbound)
    intro y
    exact ((hk y).1 f hf hbound).trans
      (Exit.report (w := (0,1)) zero_lt_one ha 0 _ 1 f hf hbound).symm
  · refine (step id (Or.inr ⟨0,by funext x; simp⟩) ?_).trans (Exit.average hw hb 1 0 1)
    exact fun y => (hk y).2.trans (Exit.average (w := (0,1)) zero_lt_one ha 0 _ 1).symm

#qsym_check_axioms Model.drawOrbit

macro "qsym_mix_input " name:ident a:term:max b:term:max : tactic => `(tactic| (
  apply Model.drawOrbit
  · norm_num
  · qsym_mix_valid
  · qsym_uniform_weight $a $b
  intro $name:ident
))
end Mixture
end QSym.Distribution.Uniform.Spline
