import QSym.AutomatonRun

/-! Scanning independent bits with an affine accumulator is another
presentation of a binary random walk. Reuse the same weights for both
the coin count and positional encodings. -/

noncomputable section
namespace QSym.Distribution.BinaryWalk

/-- Contribution of a fixed offset in each step x ↦ m*x + a + b*bit. -/
def shift (m a : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => m * shift m a i + a

theorem shift_eq (m a i : ℕ) :
    shift m a i = a * (∑ j ∈ Finset.range i, m ^ j) := by
  induction i with
  | zero => simp [shift]
  | succ i ih =>
    rw [shift, ih, Finset.sum_range_succ']
    simp only [pow_succ', pow_zero, ← Finset.mul_sum]
    ring

theorem shift_zero (m i : ℕ) : shift m 0 i = 0 := by simp [shift_eq]

#qsym_check_axioms shift_eq

theorem shift_mean (s m a b : ℕ) (p : ℝ) (n : ℕ) :
    moments s m b p n (fun x => ((shift m a n + x : ℕ) : ℝ)) =
      (s:ℝ)*m^n + (a+b*p)*(∑ i ∈ Finset.range n, (m:ℝ)^i) := by
  have test : (fun x : ℕ => ((shift m a n + x : ℕ) : ℝ)) =
      fun x : ℕ => (1:ℝ) * x + shift m a n := by
    funext x
    simp [add_comm]
  rw [test, affine, shift_eq]
  push_cast
  ring

theorem shift_mean_one (s a b : ℕ) (p : ℝ) (n : ℕ) :
    moments s 1 b p n (fun x => ((shift 1 a n + x : ℕ) : ℝ)) =
      (s:ℝ) + (a+b*p)*n := by
  rw [shift_mean]
  simp

theorem shift_mean_geometric (s m a b : ℕ) (p : ℝ) (n : ℕ) (hm : 1 < m) :
    moments s m b p n (fun x => ((shift m a n + x : ℕ) : ℝ)) =
      (s:ℝ)*m^n + (a+b*p)*(((m:ℝ)^n-1)/((m:ℝ)-1)) := by
  rw [shift_mean, geom_sum_eq (ne_of_gt (Nat.one_lt_cast.mpr hm : (1:ℝ) < m))]

#qsym_check_axioms shift_mean_one
#qsym_check_axioms shift_mean_geometric

end QSym.Distribution.BinaryWalk

namespace QSym.Distribution.Automaton
open IndependentProduct

def walkStep (flip : Bool) (m b x : ℕ) (bit : Bool) :=
  if bit == flip then m*x else m*x + b

/-- The current register includes the deterministic drift. The abstract
walk can therefore use the zero-offset recurrence at every prefix. -/
def walkValue (m a n x : ℕ) : ℕ := if a = 0 then x else BinaryWalk.shift m a n + x

theorem walkValue_eq (m a n x : ℕ) : walkValue m a n x = BinaryWalk.shift m a n + x := by
  by_cases h : a=0 <;> simp [walkValue, h, BinaryWalk.shift_zero]

/-- Read a prefix into the register. The remaining product has the
walk law starting at the current value, for every terminal test. -/
theorem walk_integrate (q p : ℝ) (sum : q+p=1) (s m b : ℕ) (flip : Bool)
    (out : ℕ → ℕ) (t : ℕ → ℝ) (r : ℕ) (xs : List Bool) :
    integrate (tree q p false true (fun ys => out (ys.foldl (walkStep flip m b) s)) r xs)
      (fun x => some (t x)) =
        some (BinaryWalk.moments (xs.foldl (walkStep flip m b) s) m b (if flip then q else p)
          r (fun x => t (out x))) := by
  induction r generalizing xs with
  | zero => rfl
  | succ r ih =>
    rw [tree, BinaryWalk.moments_head]
    simp only [integrate, ih, List.foldl_append, List.foldl_cons, List.foldl_nil,
      Value.add, Value.mul]
    cases flip
    · simp [walkStep, show 1-p = q by linarith]
    · simp [walkStep, show 1-q = p by linarith, add_comm]

theorem walk_law (n : ℕ) (q p : ℝ) (s m a b : ℕ) (flip : Bool) (sum : q+p=1)
    {N : ℕ} {w : ℕ → ℝ} {v : ℕ → ℕ}
    (weights : ∀ t, BinaryWalk.moments s m b (if flip then q else p) n t =
      ∑ k ∈ Finset.range N, w k * t (v k)) :
    TotalEq (product n q p false true
      (fun xs => walkValue m a n (xs.foldl (walkStep flip m b) s)))
      (BinaryWalk.atoms N w (fun i => walkValue m a n (v i))) := by
  intro t
  rw [product_eq, Option.some_bind, walk_integrate q p sum, BinaryWalk.pair_atoms,
    List.foldl_nil, weights]

#qsym_check_axioms walk_law

def walkState (m a i x : ℕ) : ℤ × (Fin 1 → ℕ) := (i, Fin.cases (walkValue m a i x) Fin.elim0)

macro "qsym_verify_walk " n:term:max s:term:max m:term:max a:term:max b:term:max flip:term:max : tactic =>
  `(tactic| (
    intro xs h
    simp [row, castInt, Tensor.getValue, consSome, Tensor.pairValue, Tensor.nilValue, massValue,
      integrate, Binding.conditionalValue, Value.nonzero, Value.not, BinaryWalk.point_bind]
    refine scan_eq xs (walkStep $flip $m $b) (walkValue $m $a $n) (fun _ => false) $s
      (walkState $m $a) rfl (by simp) ?_ ?_
    · intro g x hx
      dsimp only [Option.some_bind, walkState]
      conv_lhs =>
        arg 1
        simp (disch := omega) only [mulLength, castInt, addLength, false_ltZ, false_leZ]
      first | rfl | (rw [h]; rfl)
    · intro g i bit x hx hi hb
      dsimp only [Option.some_bind, walkState]
      simp (disch := omega) only [true_ltZ, true_leZ, castInt, addLength, mulLength, ltNatScan,
        indexNumber, indexDomain xs i hi, addInt, consSome, hb, if_true, Option.some_bind]
      cases bit <;>
        norm_num [Option.map, integrate, BinaryWalk.point_bind, Functions.addN,
          Functions.leN, Functions.ltN, Functions.mulN, Functions.castNZ, Functions.addZ,
          Functions.leZ, Functions.ltZ, Functions.nonzeroN, Functions.nonzeroZ,
          Functions.mulZ, Functions.subN, Functions.eqB, Function1.apply, Function2.apply,
          walkStep, Binding.guardValue, Value.mask, walkValue_eq, BinaryWalk.shift_zero,
          BinaryWalk.shift] <;> first | rfl | (ring_nf <;> rfl)
  ))

macro "qsym_row_walk_using " n:term:max q:term:max p:term:max s:term:max m:term:max a:term:max b:term:max flip:term:max weights:term:max : tactic =>
  `(tactic| (
    have result := walk_law $n $q $p $s $m $a $b $flip (by norm_num) $weights
    first
    | apply report_marked result (by norm_num)
    | apply report result
    | apply report_raw result
    qsym_rows_steps $n $q $p (fun xs => walkValue $m $a $n (xs.foldl (walkStep $flip $m $b) $s))
    qsym_verify_walk $n $s $m $a $b $flip
  ))

macro "qsym_row_walk " n:term:max q:term:max p:term:max s:term:max m:term:max b:term:max weights:term:max : tactic =>
  `(tactic| qsym_row_walk_using $n $q $p $s $m 0 $b false $weights)

macro "qsym_row_walk_raw " n:term:max q:term:max p:term:max s:term:max m:term:max b:term:max weights:term:max : tactic =>
  `(tactic| qsym_row_walk $n $q $p $s $m $b $weights)

macro "qsym_row_walk_flip " n:term:max q:term:max p:term:max s:term:max m:term:max b:term:max weights:term:max : tactic =>
  `(tactic| qsym_row_walk_using $n $q $p $s $m 0 $b true $weights)

macro "qsym_row_walk_offset " n:term:max q:term:max p:term:max s:term:max m:term:max a:term:max b:term:max weights:term:max : tactic =>
  `(tactic| qsym_row_walk_using $n $q $p $s $m $a $b false $weights)

macro "qsym_row_walk_offset_flip " n:term:max q:term:max p:term:max s:term:max m:term:max a:term:max b:term:max weights:term:max : tactic =>
  `(tactic| qsym_row_walk_using $n $q $p $s $m $a $b true $weights)

end QSym.Distribution.Automaton
