import QSym.PassageLaw

/-! Expected polynomial costs of first passage. Multiplication by the
visit index acts on the Newton basis by a two-term recurrence. This gives
the coefficient of each exponential by rational arithmetic, independently
of how the program obtained its uniform first-passage law. -/
noncomputable section
namespace QSym.Distribution.UniformExit

inductive Cost
  | var
  | lit (n : ℕ)
  | add (p q : Cost)
  | mul (p q : Cost)

namespace Cost

def eval (p : Cost) (n : ℕ) : ℕ :=
  match p with
  | .var => n
  | .lit a => a
  | .add p q => p.eval n + q.eval n
  | .mul p q => p.eval n * q.eval n

/-- If `F k` is the coefficient of the sum weighted by `choose n k`,
compute the corresponding coefficient after inserting `p (c + d*n)`. -/
def act (p : Cost) (c d : ℕ) (F : ℕ → ℚ) (k : ℕ) : ℚ :=
  match p with
  | .var => c * F k + d * (k * F k + (k+1) * F (k+1))
  | .lit a => a * F k
  | .add p q => p.act c d F k + q.act c d F k
  | .mul p q => p.act c d (q.act c d F) k

/-- The shift belongs to the cell. Every order in its Newton expansion
uses the same argument `x-k` of the exponential. -/
def factor (p : Cost) (c d : ℕ) (x : ℚ) (k : ℕ) : ℚ :=
  let F := fun j : ℕ => (x-k)^j / j.factorial
  (-1 : ℚ)^k * (p.act (c+d) d F k - p.act c d F k)

def mean (p : Cost) (c d K : ℕ) (x : ℚ) : ℝ :=
  (p.eval c : ℝ) + ∑ k ∈ Finset.range (K+1),
    (p.factor c d x k : ℝ) * Real.exp ((x:ℝ)-k)

/-- The action works on any weight sequence with all Newton moments.
In particular, composition gives a product without expanding the cost. -/
theorem act_sum (p : Cost) (c d : ℕ) (a : ℝ) (g : ℕ → ℝ) (F : ℕ → ℚ)
    (h : ∀ k : ℕ, HasSum (fun n : ℕ => (n.choose k : ℝ) * g n) ((F k : ℝ) * a))
    (k : ℕ) :
    HasSum (fun n : ℕ => (n.choose k : ℝ) * (g n * p.eval (c+d*n)))
      ((p.act c d F k : ℝ) * a) := by
  induction p generalizing g F k with
  | var =>
    have step := ((h k).mul_left (k : ℝ)).add ((h (k+1)).mul_left ((k:ℝ)+1))
    convert ((h k).mul_left (c : ℝ)).add (step.mul_left (d : ℝ)) using 1
    · funext n
      simp only [eval, Nat.cast_add, Nat.cast_mul]
      linear_combination (d : ℝ) * g n * mul_choose n k
    · simp only [act]
      push_cast
      ring
  | lit b =>
    convert (h k).mul_left (b : ℝ) using 1
    · funext n
      simp only [eval]
      ring
    · simp only [act]
      push_cast
      ring
  | add p q ih jh =>
    convert (ih g F h k).add (jh g F h k) using 1
    · funext n
      simp [eval, mul_add]
    · simp [act, add_mul]
  | mul p q ih jh =>
    convert ih _ _ (jh g F h) k using 1
    funext n
    simp only [eval, Nat.cast_mul]
    ring

private def weighted (p : Cost) (c d : ℕ) (x : ℚ) (k : ℕ) : ℝ :=
  (-1 : ℝ)^k * ((p.act c d (fun j => (x-k)^j / j.factorial) k : ℝ) *
    Real.exp ((x:ℝ)-k))

private theorem cell_sum (p : Cost) (c d : ℕ) (x : ℚ) (k : ℕ) (hx : (k : ℚ) < x) :
    HasSum (fun n : ℕ => (-1 : ℝ)^k * (n.choose k : ℝ) * cell n k x * p.eval (c+d*n))
      (p.weighted c d x k) := by
  have lt : (k : ℝ) < x := by exact_mod_cast hx
  let g := fun n : ℕ => ((x:ℝ)-k)^n * (n.factorial : ℝ)⁻¹
  let F := fun j : ℕ => (x-k)^j / (j.factorial : ℚ)
  have h (j : ℕ) : HasSum (fun n : ℕ => (n.choose j : ℝ) * g n)
      ((F j : ℝ) * Real.exp ((x:ℝ)-k)) := by
    simpa [F, g] using GeometricMoments.Newton.choose_series ((x:ℝ)-k) j
  simpa only [weighted, cell_above lt, g, F, div_eq_mul_inv, mul_assoc] using
    (p.act_sum c d _ g F h k).mul_left ((-1 : ℝ)^k)

private theorem tail_sum (p : Cost) (c d K : ℕ) (x : ℚ) (hx : (K : ℚ) < x) :
    HasSum (fun n : ℕ => tail K n x * p.eval (c+d*n))
      (∑ k ∈ Finset.range (K+1), p.weighted c d x k) := by
  simp_rw [tail, Finset.sum_mul]
  exact hasSum_sum fun k hk => p.cell_sum c d x k
    (lt_of_le_of_lt (Nat.cast_le.mpr (Nat.le_of_lt_succ (Finset.mem_range.mp hk))) hx)

/-- Discrete summation by parts. The two weighted tails converge
absolutely, so their difference is valid also for unbounded costs. -/
theorem exit_sum (p : Cost) (c d K : ℕ) (x : ℚ) (hx : (K:ℚ) < x) :
    HasSum (fun i => exitAt K i x * (p.eval (c + d*i) : ℝ)) (p.mean c d K x) := by
  have h := (p.tail_sum (c+d) d K x hx).sub
    ((hasSum_nat_add_iff' 1).mpr (p.tail_sum c d K x hx))
  apply (hasSum_nat_add_iff' 1).mp
  convert h using 1
  · funext n
    rw [exitAt, show c + d*(n+1) = c + d + d*n by ring]
    ring
  · have eq : (∑ k ∈ Finset.range (K+1),
        (p.factor c d x k : ℝ) * Real.exp ((x:ℝ)-k)) =
        (∑ k ∈ Finset.range (K+1), p.weighted (c+d) d x k) -
        ∑ k ∈ Finset.range (K+1), p.weighted c d x k := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [factor, weighted]
      push_cast
      ring
    simp only [mean, eq, Finset.sum_range_one, exitAt, mul_zero, add_zero]
    ring

/-- The first coefficient multiplies exp x, the second exp (x-1), etc.
Keep the subtractions rational until the exponential is evaluated. -/
def expansion : ℚ → List ℚ → ℝ
  | _, [] => 0
  | x, a :: cs => (a : ℝ) * Real.exp x + expansion (x-1) cs

private theorem expansion_range (x : ℚ) (f : ℕ → ℚ) (n : ℕ) :
    expansion x ((List.range n).map f) =
      ∑ k ∈ Finset.range n, (f k : ℝ) * Real.exp ((x:ℝ)-k) := by
  induction n generalizing x f with
  | zero => simp [expansion]
  | succ n ih =>
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, expansion, ih,
      Finset.sum_range_succ']
    simp only [Nat.cast_zero, sub_zero, Function.comp_apply, Nat.cast_succ, Rat.cast_sub,
      Rat.cast_one, sub_sub, add_comm (1:ℝ) _, add_comm (_ * Real.exp (x:ℝ))]

/-- Check a finite vector of rational coefficients independently of the
strict infinite series. This also checks its length and the order of terms. -/
theorem expanded_sum (p : Cost) (c d K : ℕ) (x : ℚ) (hx : (K:ℚ) < x)
    (cs : List ℚ) (hc : (List.range (K+1)).map (p.factor c d x) = cs) :
    HasSum (fun i => exitAt K i x * (p.eval (c+d*i) : ℝ))
      ((p.eval c : ℝ) + expansion x cs) := by
  rw [← hc, expansion_range]
  exact p.exit_sum c d K x hx

#qsym_check_axioms act_sum
#qsym_check_axioms exit_sum
#qsym_check_axioms expanded_sum
end Cost
end QSym.Distribution.UniformExit
