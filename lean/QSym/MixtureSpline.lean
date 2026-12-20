import QSym.TerminalSpline
import QSym.DistributionSequentialModel
import QSym.IntegrationLaws

/-! A finite linear combination of continuations may occur inside a walk or
around it. We move a sum through an integral only after establishing existence
for each of its summands. The recurrence itself does not inspect the exit. -/
noncomputable section
namespace QSym.Distribution.Uniform.Spline
open MeasureTheory

/-- Finite choices at the exit of a walk. A leaf describes an affine function
of the state plus a sum of independent uniform coordinates. -/
inductive Exit
  | leaf (c d : ℝ) (boxes : List Box)
  | add (a b : Exit)
  | scale (r : ℝ) (a : Exit)

namespace Exit

def good : Exit → Prop
  | .leaf _ _ ws => valid ws
  | .add a b => a.good ∧ b.good
  | .scale _ a => a.good

def fold (g : ℝ → ℝ → List Box → Option (D ℝ)) : Exit → Option (D ℝ)
  | .leaf c d ws => g c d ws
  | .add a b => addValue (fold g a) (fold g b)
  | .scale r a => scaleValue (some r) (fold g a)

def score (g : ℝ → ℝ → List Box → ℝ) : Exit → ℝ
  | .leaf c d ws => g c d ws
  | .add a b => score g a + score g b
  | .scale r a => r * score g a

def run (i : ℕ) (s m : ℝ) (w : Box) (a : Exit) :=
  fold (fun c d ws => program (terminalBoxes m w c ws i) (c*(m^i*s)+d)) a

def model (i : ℕ) (s m : ℝ) (w : Box) (a : Exit) :=
  fold (terminalLaw i s m w) a

variable {m : ℝ} {w : Box} {a : Exit}

theorem defined (hw : w.1 < w.2) (ha : a.good) {f : ℝ → ℝ} (hf : Tree.Score f)
    (i : ℕ) (s m : ℝ) :
    Value.Defined (Tree.observe (run i s m w a) f) := by
  unfold run Tree.observe
  induction a with
  | leaf c d ws =>
    obtain ⟨g,_,e⟩ := Tree.continuation (terminalBoxes_valid (m := m) (c := c) hw ha i) hf
    exact ⟨_,e _⟩
  | add a b ih jh =>
    obtain ⟨x,hx⟩ := ih ha.1
    obtain ⟨y,hy⟩ := jh ha.2
    rw [fold,integrate_addValue,hx,hy]
    exact ⟨x+y,rfl⟩
  | scale r a ih =>
    obtain ⟨x,hx⟩ := ih ha
    rw [fold,integrate_scaleValue,hx]
    exact ⟨r*x,rfl⟩

theorem report (hw : w.1 < w.2) (ha : a.good) (i : ℕ) (s m : ℝ) :
    BoundedEq (run i s m w a) (model i s m w a) := by
  unfold run model
  intro f hf hb
  induction a with
  | leaf c d ws =>
    rw [fold,fold,terminal_eq i s m w c d ws hw ha]
    exact (shiftedLaw_spec (terminalBoxes_valid hw ha i) _).1 f hf hb
  | add a b ih jh =>
    rw [fold,fold,integrate_addValue,integrate_addValue,ih ha.1,jh ha.2]
  | scale r a ih =>
    rw [fold,fold,integrate_scaleValue,integrate_scaleValue,ih ha]

theorem mass (hw : w.1 < w.2) (ha : a.good) (i : ℕ) (s m : ℝ) :
    massValue (model i s m w a) = some (score (fun _ _ _ => 1) a) := by
  unfold model
  induction a with
  | leaf c d ws => exact terminal_mass hw ha _
  | add a b ih jh => rw [fold,mass_addValue,ih ha.1,jh ha.2]; rfl
  | scale r a ih => rw [fold,mass_scaleValue,ih ha]; rfl

theorem average (hw : w.1 < w.2) (ha : a.good) (i : ℕ) (s m : ℝ) :
    Tree.observe (run i s m w a) id = some (score (terminalMean i s m w) a) := by
  unfold run Tree.observe
  induction a with
  | leaf c d ws =>
    simp only [fold,id_eq,score,terminalMean]
    rw [moment (terminalBoxes_valid hw ha i),terminalBoxes_mean]
    congr 1
    ring
  | add a b ih jh => rw [fold,integrate_addValue,ih ha.1,jh ha.2]; rfl
  | scale r a ih => rw [fold,integrate_scaleValue,ih ha]; rfl

/-- One transition acts linearly on all valid exit trees. The factor c may
vanish, including when an assignment discards every preceding value. -/
theorem next (hw : w.1 < w.2) (ha : a.good) {f : ℝ → ℝ} (hf : Tree.Score f)
    (i : ℕ) (x m : ℝ) :
    partialIntegral volume (fun z => Value.mul (some (Uniform.pdf w.1 w.2 z))
        (Tree.observe (run i (m*x+z) m w a) f)) =
      Tree.observe (run (i+1) x m w a) f := by
  induction a with
  | leaf c d ws =>
    have shift (z : ℝ) : c*(m^i*(m*x+z))+d = (c*(m^(i+1)*x)+d)+(c*m^i)*z := by
      rw [pow_succ]; ring
    simp only [run,fold,Tree.observe,shift]
    rw [terminalBoxes]
    split
    · rename_i hz
      simp_rw [hz,zero_mul,add_zero]
      exact integrate_constant hw _
    · rename_i hn
      rw [program]
      refine Eq.trans ?_ (scale_row hn hw
        (fun y => program (terminalBoxes m w c ws i) (c*(m^(i+1)*x)+d+y)) f)
      rw [Convolution.applyLaw]
  | add a b ih jh =>
    have h1 := (ih ha.1).symm ▸ defined (a := a) hw ha.1 hf (i+1) x m
    have h2 := (jh ha.2).symm ▸ defined (a := b) hw ha.2 hf (i+1) x m
    have dist (p : ℝ) (u v : Option ℝ) :
        Value.mul (some p) (Value.add u v) =
          Value.add (Value.mul (some p) u) (Value.mul (some p) v) := by
      cases u <;> cases v <;> simp [Value.add,Value.mul,mul_add]
    simp only [run,fold,Tree.observe,integrate_addValue,dist]
    exact (partialIntegral_add_defined _ _ _ h1 h2).trans (congrArg₂ Value.add (ih ha.1) (jh ha.2))
  | scale r a ih =>
    have h1 := (ih ha).symm ▸ defined (a := a) hw ha hf (i+1) x m
    have commute (p : ℝ) (u : Option ℝ) :
        Value.mul (some p) (Value.mul (some r) u) =
          Value.mul (some r) (Value.mul (some p) u) := by
      cases u <;> simp [Value.mul,mul_left_comm]
    simp only [run,fold,Tree.observe,integrate_scaleValue,commute]
    exact (partialIntegral_scale_defined _ r _ h1).trans (congrArg (Value.mul (some r)) (ih ha))

end Exit

/-- The source exit is checked locally, with the final register as an
arbitrary variable. No computation of an iteration count occurs here. -/
def Stop (p : Option (D ℝ)) (x : ℝ) (a : Exit) :=
  ∀ f, Tree.Score f → Tree.observe p f = Tree.observe (a.run 0 x 1 (0,1)) f

theorem Stop.at {p : Option (D ℝ)} {x : ℝ} {a : Exit} (h : Stop p x a)
    {f : ℝ → ℝ} (hf : Tree.Score f) (m : ℝ) (w : Box) :
    Tree.observe p f = Tree.observe (a.run 0 x m w) f := by
  simpa only [Exit.run,terminalBoxes,pow_zero,one_mul] using h f hf

namespace Stop
variable {a b : Exit} {x r : ℝ} {p q : Option (D ℝ)}

theorem add (hp : Stop p x a) (hq : Stop q x b) : Stop (addValue p q) x (.add a b) := by
  intro f hf
  simp only [Exit.run,Exit.fold,Tree.observe,integrate_addValue]
  exact congrArg₂ Value.add (hp f hf) (hq f hf)

theorem scale {k : Option ℝ} (hk : k = some r) (hp : Stop p x a) :
    Stop (scaleValue k p) x (.scale r a) := by
  intro f hf
  simp only [hk,Exit.run,Exit.fold,Tree.observe,integrate_scaleValue]
  exact congrArg (Value.mul (some r)) (hp f hf)

theorem leaf {c d : ℝ} {ws : List Box} (h : Tree.Model p ws id (c*x+d)) :
    Stop p x (.leaf c d ws) := by
  intro f hf
  simpa only [Exit.run,Exit.fold,terminalBoxes,pow_zero,one_mul,id_eq] using h f hf
end Stop

variable {ι : Type} {n : ℕ} {s m : ℝ} {w : Box} {F : Walk ι} {σ : ℕ → ℝ → ι}
  {a : Exit}

theorem Evolution.run (h : Evolution n m w F σ (atStop F σ))
    (hw : w.1 < w.2) (ha : a.good) (stop : ∀ x, Stop (atStop F σ x) x a)
    {f : ℝ → ℝ} (hf : Tree.Score f) (i : ℕ) (hi : i ≤ n) (x : ℝ) :
    Tree.observe (Recursion.iterate F (i+1) (σ i x)) f =
      Tree.observe (a.run i x m w) f := by
  induction i generalizing x with
  | zero =>
    simp only [Recursion.iterate,h.stop]
    exact (stop x).at hf m w
  | succ i ih =>
    refine (h.row i hi x (Recursion.iterate F (i+1)) f).trans ?_
    rw [Convolution.applyLaw]
    refine Eq.trans ?_ (Exit.next hw ha hf i x m)
    apply congrArg (partialIntegral volume)
    funext z
    exact congrArg (Value.mul _) (ih (by omega) _)

/-- The only conditions on a draw before a walk are its normalization and
first moment. The bound variable is retained in the reported law. -/
structure Input where
  density : ℝ → ℝ
  mean : ℝ
  good : Prop
  mass : good → massValue (Convolution.law density) = some 1
  moment : good → Tree.observe (Convolution.law density) id = some mean

namespace Input

def uniform (a b : ℝ) : Input where
  density := Uniform.pdf a b
  mean := (a+b)/2
  good := a < b
  mass := Uniform.mass_one
  moment := fun h => by simpa only [add_zero] using Uniform.shift_mean h 0

def gauss (m v : ℝ) : Input where
  density := Gaussian.pdf m v
  mean := m
  good := 0 < v
  mass := Gaussian.mass_one m
  moment := Gaussian.first_moment m

/-- Expected value of an affine score, with a separate existence proof for
each term. This also covers a zero coefficient or a zero intercept. -/
theorem affine {d : Input} (hd : d.good) (f : ℝ → ℝ)
    (hf : ∀ x, f x = f 0 + (f 1 - f 0) * x) :
    partialIntegral volume (fun x => Value.mul (some (d.density x)) (some (f x))) =
      some (f d.mean) := by
  let term (g : ℝ → ℝ) := fun x => some (d.density x * g x)
  have scale (g : ℝ → ℝ) (m : ℝ) (h : partialIntegral volume (term g) = some m) (a : ℝ) :
      partialIntegral volume (term (fun x => a * g x)) = some (a * m) := by
    have e := partialIntegral_scale_defined volume a (term g) ⟨_,h⟩
    rw [h] at e
    simpa only [term,Value.mul,mul_left_comm] using e
  have h₁ := scale (fun _ => 1) 1 (d.mass hd) (f 0)
  have h₂ := scale id d.mean (d.moment hd) (f 1 - f 0)
  have e := partialIntegral_add_defined volume _ _ ⟨_,h₁⟩ ⟨_,h₂⟩
  rw [h₁,h₂] at e
  simp only [term, Value.add, id_eq, mul_one, ← mul_add, ← hf] at e
  exact e

end Input

/-- A walk can itself occur under a sum or scalar multiplication.
Construct the law and its first moment by the same linear map. -/
inductive Mixture
  | walk (n : ℕ) (s m : ℝ) (w : Box) (a : Exit)
  | point (s : ℝ) (a : Exit)
  | draw (d : Input) (k : ℝ → Mixture)
  | add (u v : Mixture)
  | scale (r : ℝ) (u : Mixture)

namespace Mixture
def law : Mixture → Option (D ℝ)
  | .walk n s m w a => Exit.model n s m w a
  | .point s a => Exit.model 0 s 1 (0,1) a
  | .draw d k => GraphFibre.realBindValue (Convolution.law d.density) (some fun x => (k x).law)
  | .add u v => addValue u.law v.law
  | .scale r u => scaleValue (some r) u.law

def mean : Mixture → ℝ
  | .walk n s m w a => Exit.score (terminalMean n s m w) a
  | .point s a => Exit.score (terminalMean 0 s 1 (0,1)) a
  | .draw d k => (k d.mean).mean
  | .add u v => u.mean + v.mean
  | .scale r u => r * u.mean

def weight : Mixture → ℝ
  | .walk _ _ _ _ a | .point _ a => Exit.score (fun _ _ _ => 1) a
  | .draw _ k => (k 0).weight
  | .add u v => u.weight + v.weight
  | .scale r u => r * u.weight

def good : Mixture → Prop
  | .walk _ _ _ w a => w.1 < w.2 ∧ a.good
  | .point _ a => a.good
  | .draw d k => d.good ∧ (∀ x, (k x).good) ∧ (∀ x, (k x).weight = (k 0).weight)
  | .add u v => u.good ∧ v.good
  | .scale _ u => u.good

variable {p q : Option (D ℝ)} {u v : Mixture}

theorem mass (h : u.good) : massValue u.law = some u.weight := by
  induction u with
  | walk n s m w a => exact Exit.mass h.1 h.2 _ _ _
  | point s a => exact Exit.mass (w := (0,1)) zero_lt_one h _ _ _
  | draw d k ih =>
    rw [law]
    change Tree.observe _ (fun _ => 1) = _
    unfold Tree.observe
    rw [Convolution.applyLaw]
    have e (x : ℝ) : Tree.observe (k x).law (fun _ => 1) = some (k 0).weight :=
      (ih x (h.2.1 x)).trans (congrArg some (h.2.2 x))
    unfold Tree.observe at e
    simp_rw [e]
    exact Input.affine h.1 (fun _ => (k 0).weight) (by intro x; ring)
  | add u v ih jh => rw [law,mass_addValue,ih h.1,jh h.2]; rfl
  | scale r u ih => rw [law,mass_scaleValue,ih h]; rfl

theorem unit (h : u.good) (hw : u.weight = 1) : massValue u.law = some 1 :=
  (mass h).trans (congrArg some hw)

def Model (p : Option (D ℝ)) (u : Mixture) :=
  BoundedEq p u.law ∧ Tree.observe p id = some u.mean

namespace Model
theorem add (hp : Model p u) (hq : Model q v) : Model (addValue p q) (.add u v) := by
  constructor
  · intro f hf hb
    rw [law,integrate_addValue,integrate_addValue,hp.1 f hf hb,hq.1 f hf hb]
  · unfold Tree.observe
    rw [integrate_addValue]
    exact congrArg₂ Value.add hp.2 hq.2

theorem scale {r : ℝ} {k : Option ℝ} (hk : k = some r) (hp : Model p u) :
    Model (scaleValue k p) (.scale r u) := by
  subst k
  constructor
  · intro f hf hb
    rw [law,integrate_scaleValue,integrate_scaleValue,hp.1 f hf hb]
  · unfold Tree.observe
    rw [integrate_scaleValue]
    exact congrArg (Value.mul (some r)) hp.2

theorem draw {d : Input} {p : ℝ → Option ℝ} {k : ℝ → Option (D ℝ)} {u : ℝ → Mixture}
    (hd : d.good) (hp : ∀ x, p x = some (d.density x))
    (he : ∀ x, (u x).mean = (u 0).mean + ((u 1).mean - (u 0).mean) * x)
    (hk : ∀ x, Model (k x) (u x)) :
    Model (GraphFibre.realBindValue (weightValue (some p) lebesgueValue) (some k)) (.draw d u) := by
  rw [Convolution.weight_law hp]
  constructor
  · intro f hf hb
    rw [law,Convolution.applyLaw,Convolution.applyLaw]
    apply congrArg (partialIntegral volume)
    funext x
    exact congrArg (Value.mul _) ((hk x).1 f hf hb)
  · unfold Tree.observe
    rw [Convolution.applyLaw]
    refine Eq.trans ?_ (Input.affine hd (fun x => (u x).mean) he)
    apply congrArg (partialIntegral volume)
    funext x
    exact congrArg (Value.mul _) (hk x).2

theorem point (ha : a.good) (hp : Stop p s a) : Model p (.point s a) := by
  constructor
  · intro f hf hb
    exact (hp f (Or.inl ⟨hf,hb⟩)).trans (Exit.report (w := (0,1)) zero_lt_one ha 0 s 1 f hf hb)
  · exact (hp id (Or.inr ⟨0,by funext x; simp⟩)).trans (Exit.average (w := (0,1)) zero_lt_one ha 0 s 1)

theorem walk (σ : ℕ → ℝ → ι) {input : Option ι}
    (hw : w.1 < w.2) (ha : a.good) (hi : input = some (σ n s))
    (h : Evolution n m w F σ (atStop F σ)) (stop : ∀ x, Stop (atStop F σ x) x a) :
    Model ((Atomic.functionValue (some F)).bind (fun f => input.bind f)) (.walk n s m w a) := by
  have h0 := h.run hw ha stop (f := fun _ => 1)
    (Or.inl ⟨measurable_const,1,by simp⟩) n le_rfl s
  have hmass : massValue (Recursion.iterate F (n+1) (σ n s)) =
      some (Exit.score (fun _ _ _ => 1) a) :=
    h0.trans ((Exit.report hw ha n s m).mass.trans (Exit.mass hw ha n s m))
  rw [hi,h.value s hmass]
  constructor
  · intro f hf hb
    exact (h.run hw ha stop (Or.inl ⟨hf,hb⟩) n le_rfl s).trans (Exit.report hw ha n s m f hf hb)
  · exact (h.run hw ha stop (f := id) (Or.inr ⟨0,by funext x; simp⟩) n le_rfl s).trans
      (Exit.average hw ha n s m)
end Model

theorem report (u : Mixture) (h : Model p u) : BoundedEq p u.law := h.1

theorem expected (u : Mixture) {r : ℝ} (h : Model p u) (hg : u.good)
    (hw : u.weight = 1) (he : u.mean = r) : ConditionalMean p id r := by
  refine ⟨1,one_pos,h.1.mass.trans (unit hg hw),?_⟩
  rw [one_mul,← he]
  exact h.2
end Mixture

#qsym_check_axioms Exit.next
#qsym_check_axioms Evolution.run
#qsym_check_axioms Mixture.Model.draw
#qsym_check_axioms Mixture.Model.walk
#qsym_check_axioms Mixture.expected
#qsym_check_axioms Mixture.unit

macro "qsym_mix_valid" : tactic => `(tactic| (
  norm_num [Mixture.good, Mixture.weight, Input.uniform, Input.gauss, Exit.good, valid, List.forall_mem_cons]
))

macro "qsym_mix_mass" : tactic => `(tactic| (
  apply Mixture.unit
  · qsym_mix_valid
  · norm_num [Mixture.weight, Exit.score]
))

macro "qsym_mix_begin " t:term:max : tactic => `(tactic| (
  first
  | apply Mixture.report $t
  | refine Mixture.expected $t ?_ (by qsym_mix_valid)
      (by norm_num [Mixture.weight, Exit.score])
      (by first | rfl | norm_num [Mixture.mean, Input.uniform, Input.gauss, Exit.score, terminalMean, mean, drift] <;> ring)
  qsym_loop_evaluate
))

macro "qsym_mix_uniform " name:ident a:term:max b:term:max : tactic => `(tactic| (
  apply Mixture.Model.draw
  · norm_num [Input.uniform]
  · simp only [Input.uniform]
    qsym_uniform_weight $a $b
  · intro x
    simp only [Mixture.mean, Exit.score, terminalMean] <;> ring
  intro $name:ident
))

macro "qsym_mix_gauss " name:ident : tactic => `(tactic| (
  apply Mixture.Model.draw
  · norm_num [Input.gauss]
  · simp only [Input.gauss]
    intro x
    qsym_gauss_weight
  · intro x
    simp only [Mixture.mean, Exit.score, terminalMean] <;> ring
  intro $name:ident
))

macro "qsym_mix_add" : tactic => `(tactic| (
  first | apply Mixture.Model.add | apply Stop.add
))

macro "qsym_mix_scale" : tactic => `(tactic| (
  first | apply Mixture.Model.scale | apply Stop.scale
  · norm_num [Functions.castNZ, Functions.castZQ, Functions.castQR, Function1.apply]
))

macro "qsym_mix_leaf" : tactic => `(tactic| apply Stop.leaf)
macro "qsym_mix_point" : tactic => `(tactic| (
  apply Mixture.Model.point
  · qsym_mix_valid
))

macro "qsym_mix_intro " st:term:max : tactic => `(tactic| (
  apply Mixture.Model.walk $st
  · norm_num
  · qsym_mix_valid
  · norm_num [Functions.castQR, Functions.castZQ, Functions.castNZ, Function1.apply, Tensor.pairValue,
      Tensor.consValue, Tensor.nilValue, down, up] <;> rfl
  constructor
  · intro g x
    unfold atStop
    qsym_counted_simpa
))

macro "qsym_mix_loop " a:term:max b:term:max c:term:max d:term:max : tactic => `(tactic| (
  qsym_mix_intro down
  qsym_counted_steps $a $b $c $d _ _
))

macro "qsym_mix_range " upper:term:max a:term:max b:term:max c:term:max d:term:max : tactic => `(tactic| (
  qsym_mix_intro (up $upper)
  qsym_counted_steps $a $b $c $d _ _
))

end QSym.Distribution.Uniform.Spline
