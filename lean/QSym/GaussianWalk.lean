import QSym.GaussianMoment
import QSym.CountedSpline

/-! Affine Gaussian recurrences. The transition and the terminal kernel
are proved separately, so both can include conditional draws. Affine
tests are propagated along with all bounded measurable observations. -/
noncomputable section
namespace QSym.Distribution.Gaussian.Walk
open Uniform.Spline

def center (n : ℕ) (s a b c d : ℝ) : ℝ := c*(a^n*s + drift n a*b) + d
def variance (n : ℕ) (a w c v : ℝ) : ℝ := c^2*drift n (a^2)*w + v

open scoped Classical in
def law (n : ℕ) (s a b w c d v : ℝ) : Option (D ℝ) :=
  let μ := center n s a b c d
  let u := variance n a w c v
  if u = 0 then some (.dirac μ) else Convolution.law (pdf μ u)

theorem nonneg (n : ℕ) (a c : ℝ) {w v : ℝ} (hw : 0 ≤ w) (hv : 0 ≤ v) :
    0 ≤ variance n a w c v := by
  have h : 0 ≤ drift n (a^2) := by
    induction n with
    | zero => simp [drift]
    | succ n ih => rw [drift_succ]; positivity
  unfold variance
  positivity

theorem mass {n : ℕ} {s a b w c d v : ℝ} (hw : 0 ≤ w) (hv : 0 ≤ v) :
    massValue (law n s a b w c d v) = some 1 := by
  unfold law
  dsimp only
  split
  · rfl
  · exact mass_one _ (lt_of_le_of_ne (nonneg n a c hw hv) (Ne.symm (by assumption)))

theorem Represents.unit {t m v} (h : Represents t id m v) : massValue t = some 1 := by
  simpa only [zero_mul,zero_add,massValue] using h.2 0 1

variable {n : ℕ} {F : Uniform.Spline.Walk ι} {σ : ℕ → ℝ → ι}
variable {a b w c d v : ℝ}

structure Kernels (n : ℕ) (a b w c d v : ℝ) (F : Uniform.Spline.Walk ι)
    (σ : ℕ → ℝ → ι) : Prop where
  rows : ∃ terminal step : ℝ → Option (D ℝ),
    (∀ g x, (F g).bind (· (σ 0 x)) = terminal x) ∧
    (∀ i, i < n → ∀ x g, (F g).bind (· (σ (i+1) x)) =
      GraphFibre.realBindValue (step x) (some fun y => g (σ i y))) ∧
    (∀ x, Represents (terminal x) id (c*x+d) v) ∧
    (∀ x, Represents (step x) id (a*x+b) w)

theorem kernels {terminal step : ℝ → Option (D ℝ)}
    (stop : ∀ g x, (F g).bind (· (σ 0 x)) = terminal x)
    (row : ∀ i, i < n → ∀ x g, (F g).bind (· (σ (i+1) x)) =
      GraphFibre.realBindValue (step x) (some fun y => g (σ i y)))
    (ht : ∀ x, Represents (terminal x) id (c*x+d) v)
    (hs : ∀ x, Represents (step x) id (a*x+b) w) :
    Kernels n a b w c d v F σ := ⟨terminal,step,stop,row,ht,hs⟩

theorem Kernels.solve (h : Kernels n a b w c d v F σ) (hw : 0 ≤ w) (hv : 0 ≤ v)
    (s : ℝ) : Represents ((Atomic.functionValue (some F)).bind (fun f => (some (σ n s)).bind f))
      id (center n s a b c d) (variance n a w c v) := by
  obtain ⟨terminal,step,stop,row,ht,hs⟩ := h.rows
  have ranked : Ranked n F σ terminal := by
    refine ⟨stop,?_⟩
    intro i hi x g k e
    rw [row i hi,row i hi, funext e]
  have unroll (i : ℕ) (hi : i ≤ n) (x : ℝ) :
      Represents (Recursion.iterate F (i+1) (σ i x)) id
        (center i x a b c d) (variance i a w c v) := by
    induction i generalizing x with
    | zero =>
      simp only [Recursion.iterate, stop]
      simpa [center,variance,drift] using ht x
    | succ i ih =>
      simp only [Recursion.iterate, row i hi]
      refine realCompose (a*x+b) w (c*a^i) (c*(drift i a*b)+d) (variance i a w c v)
        hw (nonneg i a c hw hv) ?_ ?_ (hs x) (fun y => ?_)
      · rw [center,drift_succ,pow_succ]
        ring
      · rw [variance,variance,drift_succ,←pow_mul, Nat.mul_comm 2 i,pow_mul]
        ring
      · rw [show c*a^i*y+(c*(drift i a*b)+d) = center i y a b c d by unfold center; ring]
        exact ih (by omega) y
  have h := unroll n le_rfl s
  rw [ranked.value s h.unit]
  exact h

theorem report (n : ℕ) (s a b w c d v : ℝ) (σ : ℕ → ℝ → ι) {input : Option ι}
    (hw : 0 ≤ w) (hv : 0 ≤ v) (hi : input = some (σ n s)) (h : Kernels n a b w c d v F σ) :
    BoundedEq ((Atomic.functionValue (some F)).bind (fun f => input.bind f)) (law n s a b w c d v) := by
  subst input
  have r := (h.solve hw hv s).1
  unfold law
  dsimp only
  split
  · rename_i he
    rw [he] at r
    intro f hf hb
    exact (r f hf hb).trans ((Affine.point (embed := id) (m := center n s a b c d)
      (d := some (.dirac (center n s a b c d))) rfl) f hf hb).symm
  · exact Affine.scalar (lt_of_le_of_ne (nonneg n a c hw hv) (Ne.symm (by assumption))) r

theorem mean (n : ℕ) (s a b w c d v : ℝ) (σ : ℕ → ℝ → ι) {input : Option ι}
    (hw : 0 ≤ w) (hv : 0 ≤ v) (hi : input = some (σ n s)) (h : Kernels n a b w c d v F σ) :
    ConditionalMean ((Atomic.functionValue (some F)).bind (fun f => input.bind f))
      (fun x => x) (center n s a b c d) := by
  subst input
  have r := h.solve hw hv s
  refine ⟨1,one_pos,r.unit,?_⟩
  simpa using r.2 1 0

#qsym_check_axioms mass
#qsym_check_axioms report
#qsym_check_axioms mean

macro "qsym_walk_mass" : tactic => `(tactic| (apply mass <;> norm_num))

macro "qsym_gaussian_walk " n:term:max s:term:max a:term:max b:term:max w:term:max
    c:term:max d:term:max v:term:max state:term:max x:ident : tactic => `(tactic| (
  qsym_loop_evaluate
  first
  | apply report $n $s $a $b $w $c $d $v $state (by norm_num) (by norm_num)
  | apply mean $n $s $a $b $w $c $d $v $state (by norm_num) (by norm_num)
  · norm_num [Functions.castQR, Functions.castZQ, Functions.castNZ, Function1.apply, Tensor.pairValue,
      Tensor.consValue, Tensor.nilValue, down, up] <;> rfl
  apply kernels
  · intro g y
    qsym_counted_simpa <;> rfl
  · intro i hi y g
    qsym_counted_simpa <;> rfl
  all_goals intro $x:ident
))

end QSym.Distribution.Gaussian.Walk
