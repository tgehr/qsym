import QSym.DistributionAtomicKernel

/-! A retry may return a continuous distribution or any other presentation.
Choose the terminal distribution as an ordinary first-class value, then
sample it once. Finite unfoldings agree with sampling it at the successful
branch, even for partially defined kernels and tests. -/
noncomputable section
namespace QSym.Distribution.Atomic.RetrySampling

/-- Substitute a terminal kernel in a finite approximation. -/
def run (k : α → Option (D β)) (d : Option (D α)) := d.bind (fun t => bind t k)

private theorem run_add (k : α → Option (D β)) (a b : Option (D α)) :
    run k (addValue a b) = addValue (run k a) (run k b) := by
  cases a with
  | none => rfl
  | some a => cases b <;> simp [run, addValue, bind]

private theorem run_scale (k : α → Option (D β)) (r : Option ℝ) (a : Option (D α)) :
    run k (scaleValue r a) = scaleValue r (run k a) := by
  cases r <;> cases a <;> rfl

private theorem step (swap : Bool) (k : α → Option (D β))
    (r : Option ℝ) (s v : Option (D α)) :
    run k (v.bind (retryBody swap false r s)) =
      (run k v).bind (retryBody swap false r (run k s)) := by
  cases v with
  | none => rfl
  | some d =>
    change run k (retryBody swap false r s d) = _
    cases swap <;> simp only [retryBody, retryTail, scaleTerm,
      Bool.false_eq_true, if_false, if_true, run_add, run_scale]
    all_goals cases h : run k (some d) <;> cases r <;> cases run k s <;> rfl

/-- Stages commute exactly as presentations, including the order of addition and
the multiplicity of zero-weight visits. No restriction on the terminal kernel. -/
theorem stages (swap : Bool) (k : α → Option (D β)) (r : Option ℝ)
    (seed : Option (D α)) (n : ℕ) :
    run k (iterateBody (retryBody swap false r seed) n) =
      iterateBody (retryBody swap false r (run k seed)) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterateBody, step, ih, iterateBody]

/-- If a trial emits a single terminal with weight 1-q and retries with weight
q, sampling its exact fixed point returns the original terminal kernel,
including its pointwise densities. -/
theorem geometric (swap : Bool) (k : α → Option (D β)) (x : Option α)
    (q : ℚ) (h0 : 0 ≤ q) (h1 : q < 1) :
    let seed := scaleValue (some ((1-q : ℚ) : ℝ)) (diracValue x)
    run k (fixedValue (some (retryBody swap false (some (q : ℝ)) seed))) = x.bind k := by
  dsimp only
  have hp : 0 ≤ 1-q := sub_nonneg.mpr h1.le
  have pos := sub_pos.mpr h1
  have cert := point_scale (1-q) (1-q) hp (mul_one _).symm rfl (point_dirac x)
  have adm := admissible_scale (1-q) hp rfl (admissible_dirac x)
  rw [fixed_retry swap false q h0 rfl adm (fun _ => rfl),
    retry_point q (1-q) 1 h0 h1 hp (inv_mul_cancel₀ pos.ne').symm rfl rfl cert, if_pos rfl]
  cases x <;> rfl

/-- A retry that passes the same argument back to its callback can be solved at
that argument. Captures and the input may themselves be higher-order values. -/
theorem geometricAt (i : ι) (swap : Bool) (k : α → Option (D β)) (x : Option α)
    (q : ℚ) (h0 : 0 ≤ q) (h1 : q < 1)
    (body : (ι → Option (D α)) → ι → Option (D α))
    (localStep : ∀ f t, f i = some t → body f i =
      retryBody swap false (some (q : ℝ))
        (scaleValue (some ((1-q : ℚ) : ℝ)) (diracValue x)) t) :
    run k (kernelValueAt body i) = x.bind k := by
  rw [kernelValueAt_pointwise body i _ localStep]
  exact geometric swap k x q h0 h1

end QSym.Distribution.Atomic.RetrySampling
