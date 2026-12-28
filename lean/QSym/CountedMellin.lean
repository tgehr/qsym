import QSym.IntervalProduct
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

/-- A step is a program with a continuation. Its terminal multiplication
may be inside any number of binds. Composing the models here does not
reassociate partial integrals or assume that a draw is independent of
its own uses. -/
abbrev Step := (ℝ → Option (D ℝ)) → Option (D ℝ)

def Advance (run : Step) (m : ℕ) (c : ℝ) :=
  ∀ (k : ℝ → Option (D ℝ)) (n : ℕ) (s : ℝ), (∀ x, Model (k x) n (s*x)) →
    Model (run k) (m+n) (s*c)

theorem Advance.call {x : ℝ} : Advance (fun k => k x) 0 x := by
  intro k n s hk
  rw [zero_add]
  exact hk x

theorem Advance.bind (n m : ℕ) (s c : ℝ) {d : Option (D ℝ)} {k : ℝ → Step}
    {z : ℝ} (hz : c*s = z) (hd : Model d n s) (hk : ∀ x, Advance (k x) m (c*x)) :
    Advance (fun f => GraphFibre.realBindValue d (some fun x => k x f)) (n+m) z := by
  intro f l t hf
  rw [add_assoc]
  refine Mellin.bind n (m+l) s (t*c) (by rw [mul_assoc,hz]) hd (fun x => ?_)
  rw [mul_assoc]
  exact hk x f l t hf

theorem Advance.bindShift (a b t s : ℝ) (m : ℕ) (c : ℝ)
    {k : ℝ → Step} {z : ℝ}
    (hab : a < b) (hs : (a+t = 0 ∧ b+t = s) ∨ (a+t = s ∧ b+t = 0))
    (hz : c*s = z) (hk : ∀ x, Advance (k x) m (c*(x+t))) :
    Advance (fun f => GraphFibre.realBindValue (Convolution.law (Uniform.pdf a b))
      (some fun x => k x f)) (1+m) z := by
  intro f l w hf
  rw [add_assoc]
  refine Mellin.bindShift a b t s (m+l) (w*c) hab hs (by rw [mul_assoc,hz]) (fun x => ?_)
  rw [mul_assoc]
  exact hk x f l w hf

structure Rows (F : Row κ) (rank : ℕ → κ) (n m u : ℕ) (c v : ℝ) : Prop where
  independent : ∀ g x, (F g).bind (· (state rank 0 x)) =
    (F (fun _ => none)).bind (· (state rank 0 x))
  exit : ∀ x, Model ((F (fun _ => none)).bind (· (state rank 0 x))) u (v*x)
  step : ∀ i, i < n → ∀ x, ∃ run : Step, (∀ g, (F g).bind (· (state rank (i+1) x)) =
    run (fun y => g (state rank i y))) ∧ Advance run m (c*x)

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
  apply congrArg d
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
    rw [show v*c^(i+1)*x = v*c^i*(c*x) by ring]
    exact hm _ _ (v*c^i) (ih (by omega))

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

/-- Check one exit and one recursive row independently of the recursion variable.
The same bind rule builds their models and handles the straight-line case. -/
theorem counted (rank : ℕ → κ) (n m u : ℕ) (c v s : ℝ)
    (stop : ℝ → Option (D ℝ)) (step : ℝ → Step)
    {p : Option (D ℝ)} {input : Option (κ × (Fin 1 → ℝ))}
    (hp : p = (Atomic.functionValue (some F)).bind fun f => input.bind f)
    (hi : input = some (state rank n s))
    (last : ∀ g x, (F g).bind (· (state rank 0 x)) = stop x)
    (next : ∀ i g x, (F g).bind (· (state rank (i+1) x)) =
      step x (fun y => g (state rank i y)))
    (hs : ∀ x, Model (stop x) u (v*x)) (ht : ∀ x, Advance (step x) m (c*x)) :
    Model p (u+n*m) (v*c^n*s) := by
  rw [hp]
  exact solve rank n m u c v s hi
    ⟨fun g x => (last g x).trans (last _ x).symm,
     fun x => (last _ x).symm ▸ hs x,
     fun i _ x => ⟨step x,fun g => next i g x,ht x⟩⟩

#qsym_check_axioms Advance.bind
#qsym_check_axioms Advance.bindShift
#qsym_check_axioms counted
#qsym_check_axioms solve
#qsym_check_axioms Model.law
#qsym_check_axioms loop_mass

end QSym.Distribution.Uniform.Mellin
