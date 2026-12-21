import QSym.OrderedPath
import QSym.IntegralEval
import QSym.RawObservation
import QSym.AxiomCheck

/-! Terminal observations of finite ordered products. No distribution
presentation is substituted in a context with partial tests. -/
noncomputable section
namespace QSym.Distribution.OrderedPath

variable {κ β α : Type}

def score (m : Option (D α)) (f : α → ℝ) :=
  m.bind fun d => integrate d (fun x => some (f x))

theorem score_add (m n : Option (D α)) (f : α → ℝ) :
    score (addValue m n) f = Value.add (score m f) (score n f) := by
  cases m <;> cases n <;> simp [score, addValue, integrate, Value.add]

theorem score_scale (p : Option ℝ) (m : Option (D α)) (f : α → ℝ) :
    score (scaleValue p m) f = Value.mul p (score m f) := by
  cases m <;> cases p <;> rfl

/-- If one final visit gives the same law from every state and all
earlier visits preserve constant scores, then one visit suffices. -/
theorem refresh (F : Body κ β α) (rank : ℕ → κ) (n : ℕ) (x : β) (d : Option (D α))
    (pos : 0 < n) (last : ∀ y, TotalEq (product F rank 1 y) d)
    (step : ∀ j < n, ∀ y (k : β → Option (D α)) (f : α → ℝ) (v : Option ℝ),
      (∀ z, score (k z) f = v) →
      score ((F (fun z => k z.2)).bind (· (rank (j+1), y))) f = v) :
    TotalEq (product F rank n x) d := by
  induction n generalizing x with
  | zero => omega
  | succ n ih =>
    by_cases hn : n = 0
    · subst n
      exact last x
    intro f
    exact step n (Nat.lt_succ_self n) x (product F rank n) f (score d f)
      (fun z => ih z (by omega) (fun i hi => step i (by omega)) f)

#qsym_check_axioms refresh

/-- Natural products have an unboxed representation in the source. -/
theorem vector_product {n : ℕ}
    (F : ((Fin (n+1) → ℕ) → Option (D α)) → Option ((Fin (n+1) → ℕ) → Option (D α)))
    (x : Fin (n+1) → ℕ) :
    vectorDownValue (some F) (some x) =
      product (β := Fin n → ℕ)
        (fun g => some fun t => (F (fun z => g (z 0, fun i => z i.succ))).bind
          (· (Fin.cases t.1 t.2))) id (x 0) (fun i => x i.succ) := rfl

macro "qsym_refresh" : tactic => `(tactic| (
  try refine TotalEq.normalized_of_mass_one ?_ (by qsym_collect_pairing)
  qsym_collect_casts
  simp only [eval_addZ, eval_mulZ, eval_addN, eval_mulN, Binding.Expr.eval, Expr.eval,
    downValue, upValue, vector_product, Fin.cases_zero, Fin.cases_succ,
    Tensor.pairValue, Tensor.nilValue, Tensor.consValue,
    Option.some_bind, Option.map_some', Binding.Env.cons]
  refine refresh _ _ _ _ _ ?_ ?_ ?_
  · norm_num
  · intro y f
    norm_num [product, Functions.nonzeroZ, Functions.castNZ, Functions.subN, Functions.ltZ,
      Functions.castZQ, Functions.castQR, Functions.floorN, Functions.addN, Functions.addZ, Functions.mulN, Functions.mulZ,
      Functions.addQ, Functions.mulQ, Function1.apply,
      Function2.apply, Tensor.pairValue, Tensor.nilValue, Tensor.consValue, Tensor.getValue,
      Binding.conditionalValue, Value.not, addValue, scaleValue, diracValue, integrate, Value.add, Value.mul]
    <;> ring!
  · intro j hj y k f v h
    have hz : (j : ℤ) + 1 ≠ 0 := by omega
    have lt : ∀ z : ℤ, z - ((j : ℤ) + 1) < z := by intro z; omega
    norm_num [lt, hz, Option.pure_def, Option.bind_eq_bind, id_eq, Functions.nonzeroZ, Functions.castNZ, Functions.subN, Functions.ltZ,
      Functions.castZQ, Functions.castQR, Functions.floorN, Functions.addN, Functions.addZ, Functions.mulN, Functions.mulZ,
      Functions.addQ, Functions.mulQ, Function1.apply,
      Function2.apply, Tensor.pairValue, Tensor.nilValue, Tensor.consValue, Tensor.getValue,
      Binding.conditionalValue, Value.not, Option.some_bind, Option.map_some', Nat.succ_sub_one, Nat.succ_ne_zero,
      Int.natCast_succ, score_add, score_scale, h]
    <;> cases v <;> norm_num [hz, score_add, score_scale, h, Value.add, Value.mul] <;> ring!
))

end QSym.Distribution.OrderedPath
