import QSym.BatchMoment

/-! Mixed moments of the visit counts in a finite binary tree. A child
receives the number of trials routed to it by its parent. At a split the
two subtrees are independent conditional on those counts. Their degrees
therefore shift the success and failure exponents in one binomial moment.
A product sends the same count to both children, so their degrees add. -/
noncomputable section
namespace QSym.VisitMoment
open GeometricScope TrialMoments
open BatchMoment (Weight Context Valid weigh weigh_apply applySpec withSpec)

inductive Spec where
  | leaf
  | split (c d s u : ℕ) (yes no : Spec)
  | cross (left right : Spec)

def val : Spec → ℕ → ℝ
  | .leaf, _ => 1
  | .split c d s u l r, i =>
    bin (rate c d) i (fun j => ((j:ℝ)^s * (↑(i-j:ℕ):ℝ)^u) *
      (val l j * val r (i-j)))
  | .cross l r, i => val l i * val r i

/-- Eliminate both children before evaluating the binomial trial at
their parent. A leaf asks for the zeroth moment of its incoming count. -/
def fold : Spec → (ℕ → Weight) → Weight
  | .leaf, G => G 0
  | .split c d s u l r, G =>
    fold l (fun x => fold r (fun y => applySpec G c d (u+y) (s+x) 0))
  | .cross l r, G => fold l (fun x => fold r (fun y => G (x+y)))

def raw (a b : ℕ) (v : Spec) (n t : ℕ) : Weight :=
  fold v (fun k => BatchMoment.raw a b [] (n+k) t)

def moment (a b : ℕ) (v : Spec) (n t : ℕ) : ℝ := (raw a b v n t).read

theorem exact (a b : ℕ) (_hb : 0 < b) (v : Spec) (n t c d : ℕ)
    (hd : 0 < d) (h : (raw a b v n t).pos*d = (raw a b v n t).neg*d + c*(raw a b v n t).den) :
    Fraction (moment a b v n t) c d :=
  Weight.exact (raw a b v n t) c d hd h

/-- Conditional averaging at a split is bilinear in the two subtrees.
This lets each one be eliminated inside any surrounding linear context. -/
private def branch (c d s u : ℕ) : (ℕ → ℝ) →ₗ[ℝ] Context := by
  refine LinearMap.mk₂ ℝ (fun f g i => bin (rate c d) i (fun j =>
    ((j:ℝ)^s * (↑(i-j:ℕ):ℝ)^u) * (f j * g (i-j)))) ?_ ?_ ?_ ?_
  all_goals
    intro a f g
    funext i
    simp only [bin, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, mul_add,
      Finset.sum_add_distrib, Finset.mul_sum]
  all_goals
    refine Finset.sum_congr rfl fun j _ => ?_
    ring

/-- It suffices to evaluate any bilinear combination of subtrees on
pairs of monomials. This applies both to conditional routing and to
independent streams run for the same number of visits. -/
private theorem pair_sum (B : (ℕ → ℝ) →ₗ[ℝ] Context) {l r : Spec}
    (left : ∀ {w G}, Valid w G → HasSum (w (val l)) (fold l G).read)
    (right : ∀ {w G}, Valid w G → HasSum (w (val r)) (fold r G).read)
    {w : Context} {A : ℕ → ℕ → Weight}
    (basis : ∀ x y : ℕ, HasSum (w (B (fun j => (j:ℝ)^x) (fun k => (k:ℝ)^y))) (A x y).read) :
    HasSum (w (B (val l) (val r))) (fold l (fun x => fold r (A x))).read := by
  apply left (w := w.comp (B.flip (val r)))
  intro x
  apply right (w := w.comp (B (fun j => (j:ℝ)^x)))
  exact basis x

theorem fold_sum (v : Spec) {w : Context} {G : ℕ → Weight} (base : Valid w G) :
    HasSum (w (val v)) (fold v G).read := by
  induction v generalizing w G with
  | leaf => simpa only [val, fold, pow_zero] using base 0
  | split c d s u l r ihl ihr =>
    let B := branch c d s u
    rw [fold]
    have eq : val (.split c d s u l r) = B (val l) (val r) := by
      funext i
      rw [val]
      rfl
    rw [eq]
    apply pair_sum B ihl ihr
    intro x y
    convert withSpec base c d (u+y) (s+x) 0 using 1
    apply congrArg w
    funext i
    simp only [B, branch, LinearMap.mk₂_apply, pow_zero, one_mul, pow_add,
      mul_assoc, mul_left_comm, mul_comm]
  | cross l r ihl ihr =>
    have eq : val (.cross l r) = LinearMap.mul ℝ (ℕ → ℝ) (val l) (val r) := by
      funext i
      rw [val, LinearMap.mul_apply', Pi.mul_apply]
    rw [fold, eq]
    apply pair_sum _ ihl ihr
    intro x y
    convert base (x+y) using 1
    apply congrArg w
    funext i
    rw [LinearMap.mul_apply', Pi.mul_apply, pow_add]

theorem moments (a b : ℕ) (hb : 0 < b) (v : Spec) (n t : ℕ) :
    let q : ℝ := rate a b
    HasSum (fun i : ℕ => (1-q)*q^i*((i:ℝ)^n * (i.choose 2:ℝ)^t * val v i))
      (moment a b v n t) := by
  let q : ℝ := rate a b
  let w (i : ℕ) := (1-q)*q^i*((i:ℝ)^n * (i.choose 2:ℝ)^t)
  have base : Valid (weigh w) (fun k => BatchMoment.raw a b [] (n+k) t) := by
    intro k
    convert BatchMoment.moments a b hb [] (n+k) t using 1
    funext i
    simp only [weigh_apply, w, q, BatchMoment.prod, pow_add, mul_one]
    ring
  convert fold_sum v base using 1
  funext i
  simp only [weigh_apply, w, q, mul_assoc]

#qsym_check_axioms moments
#qsym_check_axioms exact

end QSym.VisitMoment
