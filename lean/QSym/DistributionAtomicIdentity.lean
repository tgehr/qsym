import QSym.DistributionAtomicKernel
import QSym.DistributionMixture

/-! Returning each sampled atom verbatim preserves the original presentation
of a signed or countable atomic distribution, including visits of weight zero.
Both the ordinary and the real-output bind preserve this structure. -/
noncomputable section
namespace QSym.Distribution.Atomic

inductive AtomicShape : D α → Prop where
  | zero : AtomicShape .zero
  | dirac (a : α) : AtomicShape (.dirac a)
  | add : AtomicShape a → AtomicShape b → AtomicShape (.add a b)
  | scale (r : ℝ) : AtomicShape a → AtomicShape (.scale r a)
  | series (f : ℤ → D α) : (∀ i, f i ≠ .invalid → AtomicShape (f i)) → AtomicShape (.sum f)

def ReturnsAtoms (v : Option (D α)) : Prop := ∀ d, v = some d → AtomicShape d

namespace ReturnsAtoms
protected theorem missing : ReturnsAtoms (none : Option (D α)) := by simp [ReturnsAtoms]
protected theorem zero : ReturnsAtoms (zeroValue (α := α)) := by rintro _ ⟨⟩; exact .zero
protected theorem dirac (x : Option α) : ReturnsAtoms (diracValue x) := by
  cases x with
  | none => exact ReturnsAtoms.missing
  | some a => rintro _ ⟨⟩; exact .dirac a
protected theorem add {x y : Option (D α)} (hx : ReturnsAtoms x) (hy : ReturnsAtoms y) :
    ReturnsAtoms (addValue x y) := by
  cases x with
  | none => exact ReturnsAtoms.missing
  | some a =>
    cases y with
    | none => exact ReturnsAtoms.missing
    | some b => rintro _ ⟨⟩; exact .add (hx _ rfl) (hy _ rfl)
protected theorem scale (r : Option ℝ) {v : Option (D α)} (h : ReturnsAtoms v) :
    ReturnsAtoms (scaleValue r v) := by
  cases r with
  | none => exact ReturnsAtoms.missing
  | some r =>
    cases v with
    | none => exact ReturnsAtoms.missing
    | some a => rintro _ ⟨⟩; exact .scale r (h _ rfl)

protected theorem select (p : Option Bool) {u v : Option (D α)} (hu : ReturnsAtoms u) (hv : ReturnsAtoms v) :
    ReturnsAtoms (Binding.conditionalValue p u v) := by
  rcases p with _ | p
  · exact ReturnsAtoms.missing
  · cases p <;> assumption
protected theorem guard (p : Option Bool) {v : Option (D α)} (h : ReturnsAtoms v) :
    ReturnsAtoms (Binding.guardValue p v) := by
  rcases p with _ | p
  · exact ReturnsAtoms.missing
  · cases p <;> first | exact h | exact ReturnsAtoms.missing

protected theorem apply (x : Option β) {k : β → Option (D α)} (h : ∀ a, ReturnsAtoms (k a)) :
    ReturnsAtoms (x.bind k) := by cases x with | none => exact ReturnsAtoms.missing | some a => exact h a

protected theorem series (s : ℤ → Option (D α)) (hs : ∀ n, ReturnsAtoms (s n)) :
    ReturnsAtoms (sumValue (some s)) := by
  rintro _ ⟨⟩
  refine .series _ (fun i hi => ?_)
  cases e : s i with
  | none => exact (hi (by simp [e])).elim
  | some a => simpa [e] using hs i a e

private theorem realized (m : Model α) : ReturnsAtoms (realize m) := by
  rcases realize_cases m with ⟨d,h,p⟩ | ⟨a,_,h⟩ | h
  · rw [h]; rintro _ ⟨⟩
    have represented {d : D α} {w} (hw : Represents d w) : AtomicShape d := by
      induction hw with
      | zero => exact .zero
      | dirac a => exact .dirac a
      | add _ _ hl hr => exact .add hl hr
      | scale _ _ h => exact .scale _ h
    exact represented p.1
  · rw [h]; rintro _ ⟨⟩; exact .series _ (fun _ _ => .dirac a)
  · rw [h]; exact ReturnsAtoms.missing

protected theorem chain (m : Model α) (s : ℕ → Model α) : ReturnsAtoms (realizeChain m s) := by
  cases h : realize m with
  | some d => simpa [realizeChain,h] using (show ReturnsAtoms (some d) from h ▸ realized m)
  | none =>
    rw [realizeChain,h]
    change ReturnsAtoms (sumNatValue (some fun i =>
      addValue (realize (s (i+1))) (scaleValue (some (-1)) (realize (s i)))))
    rintro _ ⟨⟩
    refine .series _ (fun i hi => ?_)
    split
    · rename_i nonneg
      have row := (realized (s (i.toNat+1))).add (ReturnsAtoms.scale (some (-1)) (realized (s i.toNat)))
      dsimp only at hi ⊢
      generalize eq : addValue _ _ = v at row ⊢
      cases v with
      | none => exact (hi (by simp [nonneg,eq])).elim
      | some d => exact row d rfl
    · exact .zero

protected theorem limit (v : ℕ → Option (D α)) : ReturnsAtoms (limitValue v) :=
  ReturnsAtoms.apply _ (fun _ => ReturnsAtoms.chain _ _)

protected theorem retry (r : Option ℝ) (d : Option (D α)) : ReturnsAtoms (retryValue r d) := by
  unfold retryValue
  apply ReturnsAtoms.apply; intro r
  apply ReturnsAtoms.apply; intro d
  apply ReturnsAtoms.apply; intro m
  split
  · exact ReturnsAtoms.chain _ _
  · exact ReturnsAtoms.missing

protected theorem fixed (f : Option (D α → Option (D α))) : ReturnsAtoms (fixedValue f) :=
  ReturnsAtoms.apply _ (fun _ => ReturnsAtoms.limit _)

protected theorem kernel (f : (ι → Option (D α)) → Option (ι → Option (D α)))
    (hf : ∀ k, (∀ x, ReturnsAtoms (k x)) → ∀ x, ReturnsAtoms ((f k).bind (· x)))
    (x : Option ι) : ReturnsAtoms ((functionValue (some f)).bind (fun k => x.bind k)) := by
  apply ReturnsAtoms.apply x
  intro x
  have stages (n : ℕ) (y : ι) : ReturnsAtoms (Recursion.iterate f n y) := by
    induction n generalizing y with
    | zero => exact ReturnsAtoms.missing
    | succ _ ih => exact hf _ ih y
  let s := fun n => Recursion.iterate f n x
  change ReturnsAtoms ((Recursion.settle s).orElse _)
  by_cases h : ∃ d, ∃ N, ∀ n ≥ N, s n = some d
  · obtain ⟨d,N,h⟩ := h
    rw [Recursion.settle_eq_some N h]
    change ReturnsAtoms (some d)
    have hn : ReturnsAtoms (s N) := stages N x
    rwa [h N le_rfl] at hn
  · rw [Recursion.settle_eq_none h]; exact ReturnsAtoms.limit _

theorem bind_id {v : Option (D α)} (h : ReturnsAtoms v) :
    bindValue v (some fun x => some (.dirac x)) = v := by
  cases v with
  | none => rfl
  | some d =>
    have hd := h d rfl; clear h
    change bind d (fun x => some (.dirac x)) = some d
    induction hd with
    | zero | dirac => rfl
    | add _ _ ih jh => change addValue _ _ = _; rw [ih,jh]; rfl
    | scale _ _ ih => change scaleValue _ _ = _; rw [ih]; rfl
    | series f _ ih =>
      apply congrArg (fun g : ℤ → D α => some (Presentation.sum g))
      funext i; by_cases e : f i = .invalid
      · rw [e]; rfl
      · rw [ih i e]; rfl

theorem realBind_eq {v : Option (D α)} (h : ReturnsAtoms v) (k : α → Option (D ℝ)) :
    GraphFibre.realBindValue v (some k) = bindValue v (some k) := by
  cases v with
  | none => rfl
  | some d =>
    have hd := h d rfl; clear h
    change GraphFibre.realBind d k = bind d k
    induction hd with
    | zero | dirac => rfl
    | add _ _ ih jh => exact congrArg₂ addValue ih jh
    | scale _ _ ih => exact congrArg (scaleValue _) ih
    | series f _ ih =>
      apply congrArg (fun g : ℤ → D ℝ => some (Presentation.sum g))
      funext i; by_cases e : f i = .invalid
      · rw [e]; rfl
      · rw [ih i e]

theorem realBind_id {v : Option (D ℝ)} (h : ReturnsAtoms v) :
    GraphFibre.realBindValue v (some fun x => some (.dirac x)) = v :=
  (h.realBind_eq _).trans h.bind_id

protected theorem weight (w : Option (α → Option ℝ)) {v : Option (D α)} (h : ReturnsAtoms v) :
    ReturnsAtoms (weightValue w v) := by
  cases w with
  | none => exact ReturnsAtoms.missing
  | some w =>
    cases v with
    | none => exact ReturnsAtoms.missing
    | some d =>
      have hd := h d rfl; clear h
      change ReturnsAtoms (Distribution.weight w d)
      induction hd with
      | zero => exact ReturnsAtoms.zero
      | dirac a =>
        change ReturnsAtoms ((w a).map _)
        cases w a with
        | none => exact ReturnsAtoms.missing
        | some z => rintro _ ⟨⟩; exact .scale z (.dirac a)
      | add _ _ ih jh => exact ih.add jh
      | scale _ _ ih => exact ReturnsAtoms.scale _ ih
      | series f _ ih =>
        apply ReturnsAtoms.series (fun i => Distribution.weight w (f i))
        intro i; by_cases e : f i = .invalid
        · rw [e]; exact ReturnsAtoms.missing
        · exact ih i e

protected theorem bind {v : Option (D α)} (h : ReturnsAtoms v) (k : α → Option (D β))
    (hk : ∀ a, ReturnsAtoms (k a)) : ReturnsAtoms (bindValue v (some k)) := by
  cases v with
  | none => exact ReturnsAtoms.missing
  | some d =>
    have hd := h d rfl; clear h
    change ReturnsAtoms (Distribution.bind d k)
    induction hd with
    | zero => exact ReturnsAtoms.zero
    | dirac a => exact hk a
    | add _ _ ih jh => exact ih.add jh
    | scale r _ ih => exact ReturnsAtoms.scale _ ih
    | series f _ ih =>
      apply ReturnsAtoms.series (fun i => Distribution.bind (f i) k)
      intro i
      by_cases e : f i = .invalid
      · rw [e]; exact ReturnsAtoms.missing
      · exact ih i e

protected theorem realBind {v : Option (D α)} (h : ReturnsAtoms v) (k : α → Option (D ℝ))
    (hk : ∀ a, ReturnsAtoms (k a)) : ReturnsAtoms (GraphFibre.realBindValue v (some k)) := by
  rw [h.realBind_eq]; exact h.bind k hk

end ReturnsAtoms
end QSym.Distribution.Atomic
