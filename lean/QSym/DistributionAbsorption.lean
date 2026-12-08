import QSym.Absorption
import QSym.DistributionAtomicLimit
import QSym.DistributionWeightObservation

/-! Finite-state absorption from the rows of a recursive source program.
Only the observed integral is identified. The proof retains the source
kernel's visited set at every stage and permits cycles. -/
noncomputable section
namespace QSym.Distribution.Atomic
open scoped ENNReal

inductive AbsorptionRow (n : ℕ) (α : Type) where
  | stop (a : α)
  | reject
  | advance (rate : Option ℚ) (next : Fin n)
  | fork (p q : ℚ) (left right : Fin n)

namespace AbsorptionRow

def run (r : AbsorptionRow n α) (k : Fin n → Option (D α)) : Option (D α) :=
  match r with
  | .advance none j => k j
  | .advance (some q) j => scaleValue (some (q : ℝ)) (k j)
  | .reject => some .zero
  | .stop a => some (.dirac a)
  | .fork p q j k' => addValue (scaleValue (some (p : ℝ)) (k j)) (scaleValue (some (q : ℝ)) (k k'))

def model (r : AbsorptionRow n α) (k : Fin n → Model α) : Model α :=
  match r with
  | .advance q j => (fun x => ENNReal.ofReal (q.getD 1 : ℚ) * (k j).1 x, (k j).2)
  | .reject => ⊥
  | .stop a => (atom a, {a})
  | .fork p q j l => (fun x => ENNReal.ofReal p * (k j).1 x + ENNReal.ofReal q * (k l).1 x, (k j).2 ∪ (k l).2)

private theorem model_mono (r : AbsorptionRow n α) : Monotone r.model := by
  intro v w h
  cases r with
  | stop | reject => exact le_rfl
  | advance q j => exact ⟨fun x => mul_le_mul_left' ((h j).1 x) _, (h j).2⟩
  | fork p q j l =>
    exact ⟨fun a => add_le_add (mul_le_mul_left' ((h j).1 a) _) (mul_le_mul_left' ((h l).1 a) _),
      Set.union_subset_union (h j).2 (h l).2⟩

def positive : AbsorptionRow n α → Prop
  | .stop _ | .reject => True
  | .advance q _ => 0 ≤ q.getD 1
  | .fork p q _ _ => 0 ≤ p ∧ 0 ≤ q

instance (r : AbsorptionRow n α) : Decidable r.positive := by cases r <;> unfold positive <;> infer_instance

def immediate : AbsorptionRow n α → ℚ → ℚ
  | .stop _, t => t
  | .fork .., _ | .reject, _ | .advance .., _ => 0

def next : AbsorptionRow n α → (Fin n → ℚ) → ℚ
  | .stop _, _ | .reject, _ => 0
  | .advance q j, u => q.getD 1 * u j
  | .fork p q j l, u => p * u j + q * u l

def coefficient : AbsorptionRow n α → Fin n → ℝ
  | .stop _, _ | .reject, _ => 0
  | .advance q j, i => if i = j then (q.getD 1 : ℚ) else 0
  | .fork p q j l, i => (if i=j then (p:ℝ) else 0) + (if i=l then (q:ℝ) else 0)

theorem rowStep (r : Fin n → AbsorptionRow n α) (i : Fin n) (u : Fin n → ℝ) :
    Absorption.step (fun j => (r j).coefficient) u i = match r i with
    | .stop _ | .reject => 0
    | .advance q j => (q.getD 1 : ℚ)*u j
    | .fork p q j l => (p : ℝ)*u j + (q : ℝ)*u l := by
  unfold Absorption.step
  cases h : r i <;> simp [h, coefficient, add_mul, Finset.sum_add_distrib, ite_mul]

theorem rowStep_rat (r : Fin n → AbsorptionRow n α) (i : Fin n) (u : Fin n → ℚ) :
    Absorption.step (fun j => (r j).coefficient) (fun j => (u j : ℝ)) i = ((r i).next u : ℚ) := by
  rw [rowStep]
  cases r i <;> simp [next]

end AbsorptionRow

def absorptionCheckFor (rows : Fin n → AbsorptionRow n α) (reward v w : Fin n → ℚ) (c : ℚ) : Bool :=
  decide (0 ≤ c ∧ c < 1 ∧ ∀ i, (rows i).positive ∧ 0 ≤ (rows i).immediate (reward i) ∧
    0 ≤ v i ∧ v i ≤ w i ∧ (rows i).immediate (reward i) + (rows i).next v = v i ∧
    (rows i).next w ≤ c * w i)

def absorptionCheck (rows : Fin n → AbsorptionRow n α) (v w : Fin n → ℚ) (c : ℚ) : Bool :=
  absorptionCheckFor rows (fun _ => 1) v w c

def rowModel (rows : Fin n → AbsorptionRow n α) : ℕ → Fin n → Model α
  | 0, _ => ⊥
  | d+1, i => (rows i).model (rowModel rows d)

theorem rowModel_mono (rows : Fin n → AbsorptionRow n α) (i : Fin n) :
    Monotone (fun d => rowModel rows d i) := by
  suffices h : Monotone (rowModel rows) from fun _ _ a => h a i
  apply monotone_nat_of_le_succ
  intro d
  induction d with
  | zero => exact fun _ => bot_le
  | succ d ih => exact fun j => (rows j).model_mono ih

theorem absorption_row_model {rows : Fin n → AbsorptionRow n α} {d : Fin n → Option (D α)}
    {m : Fin n → Model α} (pos : ∀ i, (rows i).positive)
    (h : ∀ j, ∃ v, d j = some v ∧ Presents v (m j)) (i) :
    ∃ v, (rows i).run d = some v ∧ Presents v ((rows i).model m) := by
  cases R : rows i with
  | advance q j =>
    obtain ⟨z, ez, h, visits⟩ := h j
    have hq := pos i
    rw [R] at hq
    cases q with
    | none => exact ⟨z, ez, by simpa [AbsorptionRow.model] using h, visits⟩
    | some q =>
      have q0 : 0 ≤ q := hq
      exact ⟨_, by simp [AbsorptionRow.run, scaleValue, ez],
        h.scale (by exact_mod_cast q0 : 0 ≤ (q : ℝ)), by simp [AbsorptionRow.model, visits]⟩
  | reject => exact ⟨_, rfl, Represents.zero, visited_zero⟩
  | stop a => exact ⟨_, rfl, Represents.dirac a, visited_dirac a⟩
  | fork p q j l =>
    have pq := pos i
    rw [R] at pq
    obtain ⟨v, ev, hv, vv⟩ := h j
    obtain ⟨z, ez, hz, vz⟩ := h l
    obtain ⟨pp,qq⟩ := pq
    exact ⟨_, by simp [AbsorptionRow.run,ev,ez,scaleValue,addValue],
      (hv.scale (by exact_mod_cast pp : 0 ≤ (p:ℝ))).add (hz.scale (by exact_mod_cast qq : 0 ≤ (q:ℝ))),
      by simp [AbsorptionRow.model,vv,vz]⟩

theorem absorption_row_refines (r : AbsorptionRow n α) {v w : Fin n → Option (D α)}
    (h : ∀ i d, v i = some d → w i = some d) (d : D α) (hd : r.run v = some d) : r.run w = some d := by
  cases r with
  | stop | reject => exact hd
  | advance q j =>
    cases q with
    | none => exact h j d hd
    | some q =>
      cases hv : v j with
      | none => simp [AbsorptionRow.run, hv, scaleValue] at hd
      | some z => simpa [AbsorptionRow.run, h j z hv, scaleValue] using
          (show some (.scale (q:ℝ) z) = some d by simpa [AbsorptionRow.run, hv, scaleValue] using hd)
  | fork p q j l =>
    cases a : v j <;> cases b : v l <;> simp [AbsorptionRow.run, a, b, scaleValue, addValue] at hd
    next x y => simp [AbsorptionRow.run, h j x a, h l y b, scaleValue, addValue, hd]

theorem absorption_source_tracks {ι α : Type}
    (f : (ι → Option (D α)) → Option (ι → Option (D α)))
    (states : Fin n → ι) (rows : Fin n → AbsorptionRow n α)
    (source : ∀ k i, (f k).bind (· (states i)) = (rows i).run (fun j => k (states j)))
    (pos : ∀ i, (rows i).positive) (i : Fin n) :
    Approximates (fun d => iterateKernel (fun k x => (f k).bind (· x)) d (states i))
      (fun d => rowModel rows d i) := by
  refine ⟨rowModel_mono rows i, ?_⟩
  intro d
  induction d generalizing i with
  | zero => exact ⟨_, rfl, Represents.zero, visited_zero⟩
  | succ d ih =>
    simp only [iterateKernel, source]
    exact absorption_row_model pos ih i

theorem absorption_flat_agrees {ι α : Type}
    (f : (ι → Option (D α)) → Option (ι → Option (D α)))
    (states : Fin n → ι) (rows : Fin n → AbsorptionRow n α)
    (source : ∀ k i, (f k).bind (· (states i)) = (rows i).run (fun j => k (states j)))
    (d : ℕ) (i : Fin n) (a : D α) (ha : Recursion.iterate f d (states i) = some a) :
    iterateKernel (fun k x => (f k).bind (· x)) d (states i) = some a := by
  induction d generalizing i a with
  | zero => contradiction
  | succ d ih =>
    simp only [Recursion.iterate, source] at ha
    simp only [iterateKernel, source]
    exact absorption_row_refines _ ih a ha

private theorem run_probe (rows : Fin n → AbsorptionRow n α) (t : α → Option ℝ) (reward : Fin n → ℚ)
    (terminal : ∀ i a, rows i = .stop a → t a = some (reward i : ℝ))
    {d : Fin n → Option (D α)} {u : Fin n → ℝ} (h : ∀ j, probe (d j) t = some (u j)) (i) :
    probe ((rows i).run d) t = some (((rows i).immediate (reward i) : ℝ) +
      Absorption.step (fun j => (rows j).coefficient) u i) := by
  rw [AbsorptionRow.rowStep]
  cases R : rows i with
  | reject => simp [AbsorptionRow.run, AbsorptionRow.immediate, probe, integrate]
  | advance q j => cases q <;> simp [AbsorptionRow.run, AbsorptionRow.immediate, probe_scale, h, Value.mul]
  | stop a => simpa [AbsorptionRow.run, AbsorptionRow.immediate, probe, integrate] using terminal i a R
  | fork p q j l => simp [AbsorptionRow.run, AbsorptionRow.immediate, probe_add, probe_scale, h, Value.add, Value.mul]

theorem absorption_stages (rows : Fin n → AbsorptionRow n α) (reward v w : Fin n → ℚ) (c : ℚ)
    (valid : absorptionCheckFor rows reward v w c = true) (start : Fin n) :
    let u := Absorption.approx (fun i => (rows i).coefficient) (fun i => ((rows i).immediate (reward i) : ℝ))
    (∀ i, (rows i).positive) ∧ (∀ i, 0 ≤ (v i : ℝ)) ∧
    (∀ i, Monotone (fun d => u d i)) ∧
    (⨆ d, ENNReal.ofReal (u d start)) = ENNReal.ofReal (v start : ℝ) := by
  obtain ⟨c0,c1,h⟩ := of_decide_eq_true valid
  let Q := fun i => (rows i).coefficient
  let e := fun i => ((rows i).immediate (reward i) : ℝ)
  let u := Absorption.approx Q e
  have pos i := (h i).1
  have hQ i j : 0 ≤ Q i j := by
    have P := pos i
    cases R : rows i with
    | stop | reject => simp [Q, R, AbsorptionRow.coefficient]
    | advance q j =>
      have hq : 0 ≤ q.getD 1 := by simpa [R, AbsorptionRow.positive] using P
      simp [Q, R, AbsorptionRow.coefficient, apply_ite, Rat.cast_nonneg.mpr hq]
    | fork p q l r =>
      rw [R] at P
      obtain ⟨hp,hq⟩ := P
      simp only [Q, R, AbsorptionRow.coefficient]
      exact add_nonneg (by split <;> positivity) (by split <;> positivity)
  have he i : 0 ≤ e i := by dsimp [e]; exact_mod_cast (h i).2.1
  have mono i : Monotone (fun d => u d i) := fun _ _ h => Absorption.approx_mono hQ he h i
  have u0 d i : 0 ≤ u d i := (mono i (Nat.zero_le d) : u 0 i ≤ u d i)
  have v0 i : 0 ≤ (v i : ℝ) := by exact_mod_cast (h i).2.2.1
  have sup : (⨆ d, ENNReal.ofReal (u d start)) = ENNReal.ofReal (v start : ℝ) := by
    apply Absorption.approx_iSup Q e _ (fun j => (w j : ℝ)) (c : ℝ) hQ he v0
    · intro i; exact_mod_cast (h i).2.2.2.1
    · intro i; dsimp only [Q, e]; rw [AbsorptionRow.rowStep_rat]; exact_mod_cast (h i).2.2.2.2.1
    · exact_mod_cast c0
    · exact_mod_cast c1
    · intro i; dsimp only [Q]; rw [AbsorptionRow.rowStep_rat]; exact_mod_cast (h i).2.2.2.2.2
  exact ⟨pos, v0, mono, sup⟩

/-- Solve a partial scalar observation of the original function fixed point
from its finitely many reachable rows. Source behavior at other inputs is
unconstrained. The certificate verifies the scalar equations and a contraction
bound, and checks the probe only at terminal atoms. -/
theorem functionValue_absorption {ι α : Type}
    (f : (ι → Option (D α)) → Option (ι → Option (D α)))
    (states : Fin n → ι) (rows : Fin n → AbsorptionRow n α) (start : Fin n)
    (t : α → Option ℝ) (reward v w : Fin n → ℚ) (c : ℚ)
    (valid : absorptionCheckFor rows reward v w c = true)
    (source : ∀ k i, (f k).bind (· (states i)) = (rows i).run (fun j => k (states j)))
    (terminal : ∀ i a, rows i = .stop a → t a = some (reward i : ℝ)) :
    probe ((functionValue (some f)).bind (· (states start))) t = some (v start : ℝ) := by
  let Q := fun i => (rows i).coefficient
  let e := fun i => ((rows i).immediate (reward i) : ℝ)
  let u := Absorption.approx Q e
  obtain ⟨pos,v0,mono,sup⟩ := absorption_stages rows reward v w c valid start
  have u0 d i : 0 ≤ u d i := (mono i (Nat.zero_le d) : u 0 i ≤ u d i)
  let body := fun k x => (f k).bind (· x)
  let stages := fun d i => iterateKernel body d (states i)
  have outputs (d i) : probe (stages d i) t = some (u d i) := by
    induction d generalizing i with
    | zero => rfl
    | succ d ih =>
      change probe (body (iterateKernel body d) (states i)) t = _
      rw [show body (iterateKernel body d) (states i) = _ from source _ i]
      exact run_probe rows t reward terminal ih i
  let flat := fun d i => Recursion.iterate f d (states i)
  change probe ((Recursion.settle (fun d => flat d start)).orElse fun _ => kernelValueAt body (states start)) t = _
  by_cases completed : ∃ a, ∃ N, ∀ d ≥ N, flat d start = some a
  · obtain ⟨a,N,finished⟩ := completed
    rw [Recursion.settle_eq_some N finished]
    have obs (d) (hd : N ≤ d) : probe (some a) t = some (u d start) := by
      rw [← absorption_flat_agrees f states rows source d start a (finished d hd), outputs]
    have eq := Absorption.eq_of_eventually (mono start) (fun d => u0 d start)
      (fun d hd => Option.some.inj ((obs d hd).symm.trans (obs N le_rfl))) sup (v0 start)
    simpa [← eq] using obs N le_rfl
  · rw [Recursion.settle_eq_none completed]
    change probe (limitValue (fun d => stages d start)) t = _
    rw [probe_limitValue_stages (absorption_source_tracks f states rows source pos start) rfl t
      (fun d => u d start) (mono start) rfl (fun d => outputs d start), sup]
    simp [finiteReal, ENNReal.toReal_ofReal (v0 start)]

/-- Specialize a checked source row at the certified value of its argument. -/
theorem absorption_row_at {i o : Binding.Ty}
    {src : Binding.Expr (.arrow i (.distribution o) :: Γ) (.arrow i (.distribution o))}
    {arg : Binding.Expr (.arrow i (.distribution o) :: Γ) i}
    {rhs : Binding.Expr (.arrow i (.distribution o) :: Γ) (.distribution o)}
    (checked : Binding.Reduction (.lam (.app src arg)) (.lam rhs))
    (ξ) (ρ : Binding.Env Γ) (k : i.denote → Option (D o.denote)) (x : i.denote)
    {z : Option (D o.denote)}
    (hx : arg.eval ξ (ρ.cons (some k)) = some x)
    (hz : rhs.eval ξ (ρ.cons (some k)) = z) :
    (src.eval ξ (ρ.cons (some k))).bind (· x) = z := by
  have h := congrFun (Option.some.inj (checked.sound ξ ρ)) k
  change (src.eval ξ (ρ.cons (some k))).bind _ = rhs.eval ξ (ρ.cons (some k)) at h
  simpa only [hx, Option.some_bind, hz] using h

theorem reduce_absorption_mass {i o : Binding.Ty}
    (src : Binding.Expr (.arrow i (.distribution o) :: Γ) (.arrow i (.distribution o)))
    (arg : Binding.Expr Γ i) (ans : Binding.Expr Γ (.scalar .real))
    (states : Fin n → i.denote) (rows : Fin n → AbsorptionRow n o.denote) (start : Fin n)
    (v w : Fin n → ℚ) (c : ℚ) (valid : absorptionCheck rows v w c = true)
    (atArg : ∀ ξ (ρ : Binding.Env Γ), arg.eval ξ ρ = some (states start))
    (source : ∀ ξ (ρ : Binding.Env Γ) k j,
      (src.eval ξ (ρ.cons (some k))).bind (· (states j)) = (rows j).run (fun i => k (states i)))
    (atAns : ∀ ξ (ρ : Binding.Env Γ), ans.eval ξ ρ = some (v start : ℝ)) :
    Binding.Reduction (.unary (a := .distribution o) massValue (.app (.unary (a := .arrow (.arrow i (.distribution o)) (.arrow i (.distribution o))) (b := .arrow i (.distribution o)) functionValue (.lam src)) arg)) ans :=
  .ofEq (fun ξ ρ => by
    simp only [Binding.Expr.eval, atArg, Option.some_bind, atAns]
    exact functionValue_absorption (fun k => src.eval ξ (ρ.cons (some k))) states rows start
      (fun _ => some 1) (fun _ => 1) v w c valid (source ξ ρ) (fun _ _ _ => by simp))

def AbsorptionRow.checksReward (r : AbsorptionRow n α) (t : α → Option ℝ) (reward : ℚ) : Prop :=
  match r with
  | .stop a => t a = some (reward : ℝ)
  | .fork .. | .reject | .advance .. => True

theorem absorption_reward_at {o : Binding.Ty}
    {test : Binding.Expr (o :: Γ) (.scalar .real)} {arg : Binding.Expr Γ o}
    {ans : Binding.Expr Γ (.scalar .real)}
    (checked : Binding.Reduction (.app (.lam test) arg) ans)
    (ξ) (ρ : Binding.Env Γ) (a : o.denote) {z : Option ℝ}
    (hx : arg.eval ξ ρ = some a) (hz : ans.eval ξ ρ = z) :
    test.eval ξ (ρ.cons (some a)) = z := by
  have eq := checked.sound ξ ρ
  simpa only [Binding.Expr.eval, Option.some_bind, hx, hz] using eq

theorem reduce_absorption_weight {i o : Binding.Ty}
    (src : Binding.Expr (.arrow i (.distribution o) :: Γ) (.arrow i (.distribution o)))
    (test : Binding.Expr (o :: Γ) (.scalar .real))
    (arg : Binding.Expr Γ i) (ans : Binding.Expr Γ (.scalar .real))
    (states : Fin n → i.denote) (rows : Fin n → AbsorptionRow n o.denote) (start : Fin n)
    (reward v w : Fin n → ℚ) (c : ℚ) (valid : absorptionCheckFor rows reward v w c = true)
    (atArg : ∀ ξ (ρ : Binding.Env Γ), arg.eval ξ ρ = some (states start))
    (source : ∀ ξ (ρ : Binding.Env Γ) k j,
      (src.eval ξ (ρ.cons (some k))).bind (· (states j)) = (rows j).run (fun i => k (states i)))
    (terminal : ∀ ξ (ρ : Binding.Env Γ) i,
      (rows i).checksReward (fun a => test.eval ξ (ρ.cons (some a))) (reward i))
    (atAns : ∀ ξ (ρ : Binding.Env Γ), ans.eval ξ ρ = some (v start : ℝ)) :
    Binding.Reduction (.unary (a := .distribution o) massValue
      (.binary (a := .arrow o (.scalar .real)) (b := .distribution o) weightValue (.lam test)
        (.app (.unary (a := .arrow (.arrow i (.distribution o)) (.arrow i (.distribution o)))
          (b := .arrow i (.distribution o)) functionValue (.lam src)) arg))) ans :=
  .ofEq (fun ξ ρ => by
    simp only [Binding.Expr.eval, atArg, Option.some_bind, atAns, mass_weight_test]
    apply functionValue_absorption (fun k => src.eval ξ (ρ.cons (some k))) states rows start
      (fun a => test.eval ξ (ρ.cons (some a))) reward v w c valid (source ξ ρ)
    intro j a h
    simpa [h, AbsorptionRow.checksReward] using terminal ξ ρ j)

end QSym.Distribution.Atomic
