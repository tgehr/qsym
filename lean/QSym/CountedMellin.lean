import QSym.UniformMellin
import QSym.CountedSpline
import QSym.OrderedPath

/-!
For each rank, the carried value is multiplied by fresh uniforms.
The exit kernel may multiply by another independent product. Both
rows are justified by the same rules used outside loops.
-/
noncomputable section
namespace QSym.Distribution.Uniform.Mellin
open MeasureTheory OrderedPath

def law (n : ℕ) (s : ℝ) : Option (D ℝ) :=
  match n with
  | 0 => some (.dirac s)
  | k+1 => Convolution.law (density k s)

theorem law_mass (n : ℕ) (s : ℝ) (hs : s ≠ 0) : massValue (law n s) = some 1 := by
  cases n with
  | zero => rfl
  | succ k => exact density_mass k s hs

theorem Model.law {n : ℕ} {s : ℝ} {d : Option (D ℝ)} (hs : s ≠ 0) (h : Model d n s) :
    BoundedEq d (Mellin.law n s) := by
  cases n with
  | zero => exact fun _ hf hb => h _ (Or.inl ⟨hf,hb⟩)
  | succ k => exact report k s hs h

variable {κ : Type}
abbrev Row (κ : Type) := Body κ (Fin 1 → ℝ) ℝ
def state (rank : ℕ → κ) (i : ℕ) (x : ℝ) : κ × (Fin 1 → ℝ) :=
  (rank i, Fin.cases x Fin.elim0)

structure Rows (F : Row κ) (rank : ℕ → κ) (n m u : ℕ) (c v : ℝ) : Prop where
  independent : ∀ g x, (F g).bind (· (state rank 0 x)) =
    (F (fun _ => none)).bind (· (state rank 0 x))
  exit : ∀ x, Model ((F (fun _ => none)).bind (· (state rank 0 x))) u (v*x)
  step : ∀ i, i < n → ∀ x, ∃ d, (∀ g, (F g).bind (· (state rank (i+1) x)) =
    GraphFibre.realBindValue d (some fun y => g (state rank i y))) ∧ Model d m (c*x)

variable {F : Row κ} {rank : ℕ → κ} {n m u : ℕ} {c v : ℝ}

theorem Rows.ranked (r : Rows F rank n m u c v) : OrderedPath.Ranked F rank n := by
  have seed (xs : Fin 1 → ℝ) : ∃ x, xs = Fin.cases x Fin.elim0 := by
    refine ⟨xs 0,?_⟩
    funext i
    fin_cases i
    rfl
  constructor
  · intro g xs
    obtain ⟨x,rfl⟩ := seed xs
    exact r.independent g x
  intro i hi xs g h hg
  obtain ⟨x,rfl⟩ := seed xs
  obtain ⟨d,hd,_⟩ := r.step i hi x
  refine (hd g).trans (Eq.trans ?_ (hd h).symm)
  apply congrArg (GraphFibre.realBindValue _)
  apply congrArg some
  funext y
  exact hg _

theorem Rows.model (r : Rows F rank n m u c v) (i : ℕ) (hi : i ≤ n) (x : ℝ) :
    Model (Recursion.iterate F (i+1) (state rank i x)) (u+i*m) (v*c^i*x) := by
  induction i generalizing x with
  | zero =>
    simp only [zero_mul, add_zero, pow_zero, mul_one]
    exact r.exit x
  | succ i ih =>
    obtain ⟨d,hd,hm⟩ := r.step i hi x
    change Model ((F (Recursion.iterate F (i+1))).bind (· (state rank (i+1) x))) _ _
    rw [hd, show u+(i+1)*m = m+(u+i*m) by ring]
    exact bind m (u+i*m) (c*x) (v*c^i) (by ring) hm (ih (by omega))

theorem solve (rank : ℕ → κ) (n m u : ℕ) (c v s : ℝ)
    {input : Option (κ × (Fin 1 → ℝ))} (hi : input = some (state rank n s))
    (r : Rows F rank n m u c v) :
    Model ((Atomic.functionValue (some F)).bind (fun f => input.bind f)) (u+n*m) (v*c^n*s) := by
  rw [hi]
  change Model ((Atomic.functionValue (some F)).bind (· (rank n, Fin.cases s Fin.elim0))) _ _
  rw [r.ranked.value]
  exact r.model n le_rfl s

theorem loop_mass (n m u : ℕ) (c v s : ℝ) (hc : c ≠ 0) (hv : v ≠ 0) (hs : s ≠ 0) :
    massValue (law (u+n*m) (v*c^n*s)) = some 1 :=
  law_mass _ _ (mul_ne_zero (mul_ne_zero hv (pow_ne_zero _ hc)) hs)

#qsym_check_axioms solve
#qsym_check_axioms Model.law
#qsym_check_axioms loop_mass

macro "qsym_mellin_loop " rank:term:max n:term:max m:term:max u:term:max c:term:max
    v:term:max s:term:max name:ident : tactic => `(tactic| (
  qsym_loop_evaluate
  first
  | apply Model.law (n := $u + $n * $m) (s := $v * $c ^ $n * $s)
      (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ (by norm_num))) (by norm_num))
  | refine Model.mean (n := $u + $n * $m) (s := $v * $c ^ $n * $s) ?_ (by first | rfl | norm_num)
  apply solve $rank $n $m $u $c $v $s
  · norm_num [state, Functions.castQR, Functions.castZQ, Functions.castNZ, Function1.apply,
      Tensor.pairValue, Tensor.consValue, Tensor.nilValue] <;> rfl
  constructor
  · intro g x
    unfold state
    qsym_counted_simpa
  rotate_left
  intro i hi $name:ident
  apply Exists.intro
  constructor
  · intro g
    unfold state
    qsym_counted_simpa
    rfl
  rotate_right
  intro $name:ident
  unfold state
  qsym_counted_simpa
))

macro "qsym_mellin_down " n:term:max m:term:max u:term:max c:term:max
    v:term:max s:term:max name:ident : tactic =>
  `(tactic| qsym_mellin_loop (fun i : ℕ => i) $n $m $u $c $v $s $name)

macro "qsym_mellin_up " n:term:max m:term:max u:term:max c:term:max
    v:term:max s:term:max name:ident : tactic =>
  `(tactic| qsym_mellin_loop (fun i : ℕ => ($n : ℤ)-i) $n $m $u $c $v $s $name)

end QSym.Distribution.Uniform.Mellin
