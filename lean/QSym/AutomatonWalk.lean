import QSym.AutomatonRun

/-! Scanning independent bits with an affine accumulator is another
presentation of a binary random walk. Reuse the same weights for both
the coin count and positional encodings. -/

noncomputable section
namespace QSym.Distribution.BinaryWalk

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
open IndependentProduct BinaryWalk

def walkStep (flip : Bool) (m b x : ℕ) (bit : Bool) :=
  if bit == flip then m*x else m*x + b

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

macro "qsym_verify_walk " n:term:max s:term:max m:term:max a:term:max b:term:max flip:term:max : tactic =>
  `(tactic| (
    intro xs h
    qsym_loop_open
    qsym_verify_loop xs (walkStep $flip $m $b) (walkValue $m $a $n) (fun _ => false) $s
      (walkState $m $a) (walkValue $m $a) rfl (by simp)
    · intro g x hx
      qsym_loop_exit xs
      first | rfl | (rw [h] <;> rfl)
    · intro g i bit x hx hi hb
      qsym_loop_advance xs i bit hi hb
      -- A shared lookup can leave a domain check even after the value
      -- of the bit has been substituted into every arithmetic use.
      try simp only [indexDomain (xs.drop i) 0 (by simp; omega), paired,
        Binding.definedValue, Option.isSome_some, Bool.and_self, if_true]
      cases bit <;>
        norm_num [consSome, Option.map, integrate, BinaryWalk.point_bind, Functions.addN,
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
