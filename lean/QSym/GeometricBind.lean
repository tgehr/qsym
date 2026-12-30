import QSym.AxiomCheck
import QSym.DistributionAtomicTransport
import QSym.DistributionBindObservation

/-! Stop at a geometric time, then run an arbitrary continuation. The loop
returns its state, with the continuation outside the recursive kernel.
Equality on partial probes retains visits to outcomes of weight zero and
permits composition even when the next observation is undefined. -/
noncomputable section
namespace QSym.GeometricBind
open Distribution Distribution.Atomic
open scoped ENNReal

abbrev C (α : Type) := Option (D α)
variable {α β σ : Type}

def Same (d e : C α) : Prop := ∀ t : α → Option ℝ, probe d t = probe e t

theorem Same.refl (d : C α) : Same d d := fun _ => rfl

theorem Same.trans {d e f : C α} (a : Same d e) (b : Same e f) : Same d f :=
  fun t => (a t).trans (b t)

theorem Same.congr (d e : C α) (h : d = e) : Same d e :=
  h ▸ Same.refl d

theorem probe_bind (d : C α) (k : α → C β) (t : β → Option ℝ) :
    probe (bindValue d (some k)) t = probe d (fun x => probe (k x) t) := by
  cases d with
  | none => rfl
  | some d => exact integrate_bind d k t

theorem Same.bind {d e : C α} (h : Same d e) {k l : α → C β}
    (hk : ∀ x, Same (k x) (l x)) :
    Same (bindValue d (some k)) (bindValue e (some l)) := by
  intro t
  rw [probe_bind, probe_bind, h]
  exact congrArg (probe e) (funext fun x => hk x t)

/-- Rational literal representation used in a PSI flip. -/
def coin (q : ℚ) : C Bool :=
  let p : ℝ := if q.den = 1 then (q.num : ℝ) else (q : ℝ)
  some (.add (.scale (((1:ℤ):ℝ) + ((-1:ℤ):ℝ)*p) (.dirac false)) (.scale p (.dirac true)))

def loop (q : ℚ) (step : σ → σ) (x : σ) : C σ :=
  (functionValue (some fun recCall => some fun y =>
    bindValue (coin q) (some fun b =>
      Binding.conditionalValue (some b) (recCall (step y)) (diracValue (some y))))).bind (· x)

def draw (q : ℚ) (g : ℕ → C α) : C α :=
  sumNatValue (some fun i => scaleValue (some ((1-(q:ℝ)) * (q:ℝ)^i)) (g i))

theorem draw_probe (q : ℚ) (d : ℕ → C α) (t : α → Option ℝ) :
    probe (draw q d) t = Summation.value norm (some fun i : ℕ =>
      Value.mul (some ((1-(q:ℝ)) * (q:ℝ)^i)) (probe (d i) t)) := by
  simp only [draw, probe_nat_sum, probe_scale]

theorem draw_congr (q : ℚ) (d e : ℕ → C α) (h : ∀ i, Same (d i) (e i)) :
    Same (draw q d) (draw q e) := by
  intro t
  simp only [draw_probe, fun i => h i t]

/-- Marginalizing a draw leaves all probes of its continuation intact. -/
theorem draw_const (q : ℚ) (hq : 0 ≤ q ∧ q < 1) (d : C α) :
    Same (draw q (fun _ => d)) d := by
  intro t
  rw [draw_probe]
  cases probe d t with
  | none => exact Summation.undefined_term _ _ 0 rfl
  | some v =>
    have h : 0 ≤ (q:ℝ) ∧ (q:ℝ) < 1 := by exact_mod_cast hq
    have lt : ‖(q:ℝ)‖ < 1 := by rw [Real.norm_eq_abs, abs_of_nonneg h.1]; exact h.2
    have nz := (sub_pos.mpr h.2).ne'
    have hs : HasSum (fun i : ℕ => (1-(q:ℝ)) * (q:ℝ)^i * v) v := by
      simpa only [mul_inv_cancel₀ nz, one_mul] using
        (((hasSum_geometric_of_norm_lt_one lt).mul_left (1-(q:ℝ))).mul_right v)
    exact Summation.of_hasSum _ _ _ _ (fun _ => rfl) hs.summable.norm hs

/-- The zero-seeded approximations have a finite atomic emission at every
state. They can therefore be observed through the orbit series, regardless
of the cardinality of the state type or repetitions along the trajectory. -/
private theorem loop_series (q : ℚ) (hq : 0 ≤ q ∧ q < 1) (step : σ → σ) (x : σ)
    (t : σ → Option ℝ) :
    probe (loop q step x) t = Summation.value norm (some fun i : ℕ =>
      Value.mul (some ((1-(q:ℝ)) * (q:ℝ)^i)) (t (step^[i] x))) := by
  have h : 0 ≤ (q:ℝ) ∧ (q:ℝ) < 1 := by exact_mod_cast hq
  let b : σ → C σ := fun y => some (.scale (1-(q:ℝ)) (.dirac y))
  let m : Kernel σ σ := fun y => (fun z => ENNReal.ofReal (1-(q:ℝ)) * atom y z, {y})
  have seed (y : σ) (_ : y ∈ (Set.univ : Set σ)) : ∃ d, b y = some d ∧ Presents d (m y) :=
    ⟨_, rfl, (Represents.dirac y).scale (sub_nonneg.mpr h.2.le), by simp [m]⟩
  have body : loop q step x = kernelValueAt (orbitBody b (fun _ => (q:ℝ)) step) x := by
    have e : (if q.den = 1 then (q.num : ℝ) else (q : ℝ)) = (q : ℝ) := by
      split
      · next he => rw [Rat.cast_def q, he]; simp
      · rfl
    have coin_eq : coin q = some (.add (.scale (1-(q:ℝ)) (.dirac false))
        (.scale (q:ℝ) (.dirac true))) := by simp [coin, e, sub_eq_add_neg]
    let p : Recursion.Program σ (D σ) (D σ) :=
      .binary addValue (fun _ => rfl) add_none_right (.constant b)
        (.unary (scaleValue (some (q:ℝ))) (scale_none_right _)
          (.call (.constant (fun y => some (step y)))))
    unfold loop
    rw [coin_eq]
    change (functionValue (some fun k => some (fun y => p.eval k y))).bind (· x) = _
    rw [functionValue_strict p _ (fun _ => rfl) (fun _ => rfl)]
    rfl
  rw [body]
  let obs := CountableObservation.mass.weight (some t)
  have same := obs.kernel_orbit_on b (fun _ => (q:ℝ)) step m Set.univ
    (fun _ _ => Set.mem_univ _) seed (fun _ _ => h.1) (Set.mem_univ x)
  simp only [mass_weight_test] at same
  change probe _ t = probe _ t at same
  rw [same, orbitSeries, probe_nat_sum]
  congr 2
  funext i
  rw [reachWeight_const, probe_scale]
  change Value.mul (some _) (Value.mul (some (1-(q:ℝ))) (t _)) = _
  cases t (step^[i] x) <;> simp [Value.mul, mul_assoc, mul_left_comm, mul_comm]

/-- Solve the trajectory independently of the exit. The induction hypotheses
for the downstream program are needed only at reachable states. -/
theorem compose (q : ℚ) (hq : 0 ≤ q ∧ q < 1) (step : σ → σ) (x : σ)
    (act : ℕ → σ) (h0 : act 0 = x) (hs : ∀ i, step (act i) = act (i+1))
    (k : σ → C α) (g : ℕ → C α) (hk : ∀ i, Same (k (act i)) (g i)) :
    Same (bindValue (loop q step x) (some k)) (draw q g) := by
  have traj : ∀ i, step^[i] x = act i := by
    intro i
    induction i with
    | zero => exact h0.symm
    | succ i ih => rw [Function.iterate_succ_apply', ih, hs]
  intro t
  rw [probe_bind, loop_series q hq, draw_probe]
  simp only [traj, fun i => hk i t]

#qsym_check_axioms compose
#qsym_check_axioms draw_const
#qsym_check_axioms draw_congr
#qsym_check_axioms Same.bind

end QSym.GeometricBind
