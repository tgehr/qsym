import QSym.DistributionAbsorptionProbe
import QSym.DistributionAbsorptionStalled

/-! A finite recursive kernel with a reachable cycle cannot return a finite
flat unfolding. When it reaches at most one output, the atomic completion
has a canonical presentation, including a zero-weight visited output. -/
noncomputable section
namespace QSym.Distribution.Atomic
open scoped ENNReal

def AbsorptionRow.agreesWith : AbsorptionRow n α → Option α → Prop
  | .stop a, common => some a = common
  | .fork .., _ | .reject, _ => True

def absorptionSingletonCheck (rows : Fin n → AbsorptionRow n α) (start : Fin n)
    (v w : Fin n → ℚ) (c : ℚ) (stalled : Fin n → Bool) : Bool :=
  absorptionCovers rows start && absorptionCheck rows v w c && stalled start &&
    decide (∀ i, stalled i = true → (rows i).stalledStep stalled = true)

def singletonAnswer (out : Option α) (q : ℚ) : Option (D α) :=
  match out with
  | none => some .zero
  | some a => some (if q = 1 then .dirac a else .scale (q : ℝ) (.dirac a))

private theorem single_weights (rows : Fin n → AbsorptionRow n α) (out : Option α)
    (agree : ∀ j, (rows j).agreesWith out) (pos : ∀ j, (rows j).positive)
    (d : ℕ) (i : Fin n) (x : α) :
    let u := Absorption.approx (fun j => (rows j).coefficient) (fun j => ((rows j).immediate 1 : ℝ))
    (∀ d j, 0 ≤ u d j) → (rowModel rows d i).1 x = ENNReal.ofReal (u d i) * outputAtom out x := by
  intro u h0
  induction d generalizing i with
  | zero => simp [rowModel, u, Absorption.approx]
  | succ d ih =>
    have step : u (d+1) i = ((rows i).immediate 1 : ℝ) + match rows i with
        | .stop _ | .reject => 0
        | .fork p q l r => (p:ℝ)*u d l + (q:ℝ)*u d r :=
      congrArg₂ HAdd.hAdd rfl (AbsorptionRow.rowStep rows i _)
    rw [step, rowModel]
    cases hr : rows i with
    | reject => simp [AbsorptionRow.model, AbsorptionRow.immediate]
    | stop a =>
      have h := agree i
      rw [hr] at h
      change some a = out at h
      simp [AbsorptionRow.model, AbsorptionRow.immediate, ← h, outputAtom]
    | fork p q l r =>
      have hpos := pos i
      rw [hr] at hpos
      obtain ⟨hp,hq⟩ := hpos
      have p0 : 0 ≤ (p : ℝ) := by exact_mod_cast hp
      have q0 : 0 ≤ (q : ℝ) := by exact_mod_cast hq
      simp only [AbsorptionRow.model, AbsorptionRow.immediate, Rat.cast_zero, zero_add,
        ENNReal.ofReal_add (mul_nonneg p0 (h0 _ _)) (mul_nonneg q0 (h0 _ _)),
        ENNReal.ofReal_mul p0, ENNReal.ofReal_mul q0, add_mul, mul_assoc, ih]

private theorem single_visits (rows : Fin n → AbsorptionRow n α) (anchor : Option (Fin n))
    (same : ∀ j, (rows j).agreesWith (anchor.bind (fun k => (rows k).output))) :
    {a | ∃ j, (rows j).output = some a} = {a | anchor.bind (fun k => (rows k).output) = some a} := by
  ext a
  constructor
  · rintro ⟨i, hi⟩
    have h := same i
    cases e : rows i <;> simp_all [AbsorptionRow.output, AbsorptionRow.agreesWith]
  · intro h
    cases anchor with
    | none => contradiction
    | some i => exact ⟨i, h⟩

theorem functionValue_absorption_singleton {ι α : Type}
    (f : (ι → Option (D α)) → Option (ι → Option (D α)))
    (states : Fin n → ι) (rows : Fin n → AbsorptionRow n α) (start : Fin n)
    (anchor : Option (Fin n)) (v w : Fin n → ℚ) (c : ℚ) (stalled : Fin n → Bool)
    (valid : absorptionSingletonCheck rows start v w c stalled = true)
    (same : ∀ j, (rows j).agreesWith (anchor.bind (fun k => (rows k).output)))
    (source : ∀ k i, (f k).bind (· (states i)) = (rows i).run (fun j => k (states j))) :
    (functionValue (some f)).bind (· (states start)) =
      singletonAnswer (anchor.bind (fun k => (rows k).output)) (v start) := by
  simp only [absorptionSingletonCheck, Bool.and_eq_true, decide_eq_true_eq] at valid
  obtain ⟨⟨⟨cover, mass⟩, startStalled⟩, closed⟩ := valid
  let u := Absorption.approx (fun j => (rows j).coefficient) (fun j => ((rows j).immediate 1 : ℝ))
  obtain ⟨pos,v0,mono,sup⟩ := absorption_stages rows _ v w c mass start
  have u0 d i : 0 ≤ u d i := (mono i (Nat.zero_le d) : u 0 i ≤ u d i)
  let out := anchor.bind (fun k => (rows k).output)
  have weights x : (⨆ d, rowModel rows d start).1 x = ENNReal.ofReal (v start : ℝ) * outputAtom out x := by
    rw [Prod.fst_iSup, iSup_apply]
    simp_rw [single_weights rows out same pos _ _ x u0]
    rw [← ENNReal.iSup_mul, sup]
  have lim : (⨆ d, rowModel rows d start) =
      ((fun x => ENNReal.ofReal (v start : ℝ) * outputAtom out x), {a | out = some a}) :=
    Prod.ext (funext weights) ((absorption_visits rows start cover).trans (single_visits rows anchor same))
  change (Recursion.settle (fun d => Recursion.iterate f d (states start))).orElse _ = _
  rw [Recursion.settle_eq_none (fun ⟨z,N,h⟩ => by
    have hz := h N le_rfl
    rw [absorption_stalled f states rows source stalled closed N start startStalled] at hz
    contradiction)]
  change limitValue _ = singletonAnswer out _
  rw [limitValue_eq (absorption_source_tracks f states rows source pos start), lim]
  cases out with
  | none => simpa [singletonAnswer, outputAtom] using (realizeChain_zero (fun d => rowModel rows d start))
  | some a =>
    have e : ((v start : ℝ) = 1) ↔ v start = 1 := by exact_mod_cast Iff.rfl
    simpa [singletonAnswer, outputAtom, e, eq_comm (a := a)] using
      (realizeChain_singleton a (v0 start) (fun d => rowModel rows d start))

theorem reduce_absorption_singleton {i o : Binding.Ty}
    (src : Binding.Expr (.arrow i (.distribution o) :: Γ) (.arrow i (.distribution o)))
    (arg : Binding.Expr Γ i) (ans : Binding.Expr Γ (.distribution o))
    (states : Fin n → i.denote) (rows : Fin n → AbsorptionRow n o.denote) (start : Fin n)
    (anchor : Option (Fin n)) (v w : Fin n → ℚ) (c : ℚ) (stalled : Fin n → Bool)
    (valid : absorptionSingletonCheck rows start v w c stalled = true)
    (same : ∀ j, (rows j).agreesWith (anchor.bind (fun k => (rows k).output)))
    (atArg : ∀ ξ (ρ : Binding.Env Γ), arg.eval ξ ρ = some (states start))
    (source : ∀ ξ (ρ : Binding.Env Γ) k j,
      (src.eval ξ (ρ.cons (some k))).bind (· (states j)) = (rows j).run (fun i => k (states i)))
    (atAns : ∀ ξ (ρ : Binding.Env Γ), ans.eval ξ ρ =
      singletonAnswer (anchor.bind (fun k => (rows k).output)) (v start)) :
    Binding.Reduction (.app (.unary (a := .arrow (.arrow i (.distribution o)) (.arrow i (.distribution o)))
      (b := .arrow i (.distribution o)) functionValue (.lam src)) arg) ans :=
  .ofEq (fun ξ ρ => by
    simp only [Binding.Expr.eval, atArg, Option.some_bind, atAns]
    exact functionValue_absorption_singleton (fun k => src.eval ξ (ρ.cons (some k))) states rows start
      anchor v w c stalled valid same (source ξ ρ))

end QSym.Distribution.Atomic
