import QSym.FactorialLaw
import QSym.RawObservation

/-! Integrate piecewise constant tests against a product of geometric series.
A jump across j = a*i + b contributes a geometric series of ratio q*s^a.
Early rows can have different thresholds. The proposed decomposition is
checked at every pair of indices, including points of zero weight. -/
noncomputable section
namespace QSym.Distribution.GeometricGrid
open Atomic

inductive Plan where
  | base (x : ℝ)
  | jump (prev : Plan) (a b : ℕ) (delta : ℝ)
  | cons (first rest : Plan)

def Plan.eval : Plan → ℕ → ℕ → ℝ
  | .base x, _, _ => x
  | .jump prev a b delta, i, j =>
    prev.eval i j + if a*i + b ≤ j then delta else 0
  | .cons first _, 0, j => first.eval 0 j
  | .cons _ rest, i+1, j => rest.eval i j

def Plan.total : Plan → ℝ → ℝ → ℝ
  | .base x, q, s => x / (1-s) / (1-q)
  | .jump prev a b delta, q, s =>
    prev.total q s + s^b * delta / (1-s) / (1-q*s^a)
  | .cons first rest, q, s => first.total 0 s + q * rest.total q s

private theorem tail (s : ℝ) (hs : 0 ≤ s) (hs' : s < 1) (k : ℕ) (x : ℝ) :
    HasSum (fun j : ℕ => s^j * (if k ≤ j then x else 0)) (s^k * x / (1-s)) := by
  rw [← hasSum_nat_add_iff' k, Finset.sum_eq_zero (by
    intro j hj
    simp [not_le.mpr (Finset.mem_range.mp hj)]), sub_zero]
  have h := (hasSum_geometric_of_lt_one hs hs').mul_left (s^k * x)
  rw [div_eq_mul_inv]
  refine h.congr_fun ?_
  intro j
  rw [if_pos (Nat.le_add_left _ _), pow_add]
  ring

theorem Plan.hasSum (g : Plan) (q s : ℝ) (hq : 0 ≤ q) (hq' : q < 1)
    (hs : 0 ≤ s) (hs' : s < 1) :
    ∃ row : ℕ → ℝ, (∀ i, HasSum (fun j => s^j * g.eval i j) (row i)) ∧
      HasSum (fun i => q^i * row i) (g.total q s) := by
  induction g generalizing q with
  | base x =>
    refine ⟨fun _ => x / (1-s), fun i => ?_, ?_⟩
    · simpa [eval] using tail s hs hs' 0 x
    · simpa [total] using tail q hq hq' 0 (x / (1-s))
  | jump prev a b x ih =>
    obtain ⟨row, hrow, h⟩ := ih q hq hq'
    refine ⟨fun i => row i + s^(a*i+b) * x / (1-s), fun i => ?_, ?_⟩
    · simpa only [eval, mul_add] using (hrow i).add (tail s hs hs' (a*i+b) x)
    · have ht : q * s^a < 1 := lt_of_le_of_lt
        (mul_le_of_le_one_right hq (pow_le_one₀ hs hs'.le)) hq'
      have ht' := (hasSum_geometric_of_lt_one (mul_nonneg hq (pow_nonneg hs a)) ht).mul_left
        (s^b * x / (1-s))
      rw [total, div_eq_mul_inv _ (1-q*s^a)]
      refine (h.add ht').congr_fun ?_
      intro i
      dsimp only
      rw [pow_add, pow_mul, mul_pow]
      ring
  | cons first rest ih₁ ih₂ =>
    obtain ⟨r, hr, h₁⟩ := ih₁ 0 le_rfl zero_lt_one
    obtain ⟨t, ht, h₂⟩ := ih₂ q hq hq'
    have hx : r 0 = first.total 0 s := by
      rw [← h₁.tsum_eq, tsum_eq_single 0]
      · simp
      · intro i hi
        simp [zero_pow hi]
    refine ⟨fun i => Nat.casesOn i (r 0) t, ?_, ?_⟩
    · rintro (_|i)
      · exact hr 0
      · exact ht i
    · rw [← hasSum_nat_add_iff' 1, Finset.sum_range_one, total]
      change HasSum (fun n => q ^ (n + 1) * t n) (first.total 0 s + q * rest.total q s - q ^ 0 * r 0)
      rw [pow_zero, one_mul, hx, add_sub_cancel_left]
      refine (h₂.mul_left q).congr_fun ?_
      intro i
      rw [pow_succ]
      ring

theorem compute {k : ℕ → ℕ → Option (D α)} {test : α → Option ℝ}
    (p q r s : ℝ) (g : Plan) (hq : 0 ≤ q) (hq' : q < 1) (hs : 0 ≤ s) (hs' : s < 1)
    (cells : ∀ i j, probe (k i j) test = some (g.eval i j)) :
    probe (sumNatValue (some fun i => scaleValue (some (p*q^i))
      (sumNatValue (some fun j => scaleValue (some (r*s^j)) (k i j))))) test =
      some (p*r*g.total q s) := by
  obtain ⟨row, hrow, h⟩ := g.hasSum q s hq hq' hs hs'
  rw [probe_nat_sum]
  have h' := h.mul_left (p*r)
  refine Summation.of_hasSum _ _ _ _ ?_ h'.summable.norm h'
  intro i
  rw [probe_scale, probe_nat_sum]
  have hr := (hrow i).mul_left r
  have he : Summation.value norm (some fun j => probe (scaleValue (some (r*s^j)) (k i j)) test) =
      some (r*row i) := by
    refine Summation.of_hasSum _ _ _ _ ?_ hr.summable.norm hr
    intro j
    rw [probe_scale, cells]
    change some (r*s^j * g.eval i j) = _
    rw [mul_assoc]
  rw [he]
  change some (p*q^i * (r*row i)) = _
  congr 1
  ring

theorem and_some (p q : Bool) : Value.and (some p) (some q) = some (p && q) := by cases p <;> rfl
theorem or_some (p q : Bool) : Value.or (some p) (some q) = some (p || q) := by cases p <;> rfl
theorem cons_check {k : ℕ → ℕ → Option ℝ} {a b : Plan}
    (h : ∀ j, k 0 j = some (a.eval 0 j))
    (t : ∀ i j, k (i+1) j = some (b.eval i j)) :
    ∀ i j, k i j = some ((Plan.cons a b).eval i j) := by
  rintro (_|i) j
  · exact h j
  · exact t i j
open QSym.Readable in
theorem evalIntAdd {Γ} (ξ : Env) (ρ : Binding.Env Γ)
    (x y : Binding.Expr Γ (.scalar .integer)) :
    (x + y).eval ξ ρ = Functions.addZ.apply (x.eval ξ ρ) (y.eval ξ ρ) := rfl

open QSym.Readable in
theorem evalIntMul {Γ} (ξ : Env) (ρ : Binding.Env Γ)
    (x y : Binding.Expr Γ (.scalar .integer)) :
    (x * y).eval ξ ρ = Functions.mulZ.apply (x.eval ξ ρ) (y.eval ξ ρ) := rfl
theorem decision (p : Prop) [Decidable p] : decide p = if p then true else false := by
  by_cases h : p <;> simp [h]

theorem normalize {d b : Option (D α)} (z : ℝ) (hz : 0 < z) (hb : massValue b = some 1)
    (h : ∀ f : α → ℝ, probe d (fun x => some (f x)) =
      Value.mul (some z) (probe b (fun x => some (f x)))) : Normalized d b := by
  refine ⟨z, hz, ?_, ?_⟩
  · refine (h (fun _ => 1)).trans ?_
    change Value.mul _ (massValue b) = _
    rw [hb]
    simp [Value.mul]
  · intro f
    change probe _ _ = probe _ _
    rw [probe_scale, h f]
    cases probe b (fun x => some (f x)) <;> simp [Value.mul, ← mul_assoc, hz.ne']

theorem project {d : Option (D (D α))} {f : α → Option ℝ} :
    probe (bindValue d (some some)) f = probe d (fun x => integrate x f) := by
  cases d with
  | none => rfl
  | some d => exact integrate_bind d some f

macro "qsym_grid_syntax" : tactic =>
  `(tactic| (
    simp only [Binding.Expr.evalDirect_eq, Readable.sumNatD,
      Readable.lam, Readable.useVar, Readable.δ, Readable.scaleD, Readable.scaleRatD,
      Readable.unary, Readable.binary, Readable.scalar, Readable.natR, Readable.intR,
      Readable.fracR, Readable.ratR, Readable.real, Readable.nat, Readable.int, Readable.bool,
      Readable.castNZ, Readable.negated, Readable.both, Readable.either, Readable.choose,
      Readable.zeroD, evalProbeMul, evalIntAdd, evalIntMul, factorial_nat_add, factorial_nat_mul,
      Binding.Expr.eval, Binding.Env.cons, Expr.eval, Functions.castQR, Functions.castNZ,
      Functions.castZQ, Functions.addN, Functions.mulN, Functions.addZ, Functions.mulZ,
      Functions.powRN, Functions.nonzeroZ, Functions.nonzeroN, Functions.ltN, Functions.leN,
      Functions.ltZ, Functions.leZ, Function2.apply, Function1.apply, if_true,
      Option.some_bind, Option.bind_some, Rat.cast_div, Rat.cast_ofNat, Rat.cast_one,
      Value.mul, Option.map, Bind.bind, Pure.pure]
  ))

macro "qsym_grid_compute " p:term:arg q:term:arg r:term:arg s:term:arg g:term:arg : tactic =>
  `(tactic| (
    qsym_grid_syntax
    refine Eq.trans (compute $p $q $r $s $g
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_) ?_
    · repeat' apply cons_check
      all_goals
        intros
        norm_num [Plan.eval, Value.not, and_some, or_some, Value.nonzero, Binding.guardValue,
          Binding.definedValue, Binding.conditionalValue, zeroValue, diracValue, probe, integrate]
      all_goals try simp only [decision]
      all_goals split_ifs <;> first | omega | (simp [integrate] <;> ring1)
    · simp only [Plan.total]
      qsym_collect_pairing
  ))

macro "qsym_grid " z:term:arg p:term:arg q:term:arg r:term:arg s:term:arg g:term:arg : tactic =>
  `(tactic| (
    try refine normalize $z (by norm_num) (by qsym_collect_pairing) ?_
    intro f
    change probe _ (fun x => some (f x)) = _
    qsym_grid_compute $p $q $r $s ($g (f false) (f true) 0)
  ))

macro "qsym_grid_marked " z:term:arg p:term:arg q:term:arg r:term:arg s:term:arg g:term:arg : tactic =>
  `(tactic| (
    try refine normalize $z (by norm_num) (by qsym_collect_pairing) ?_
    intro f
    change probe _ (fun x => some (f x)) = _
    qsym_grid_compute $p $q $r $s ($g (f (.dirac false)) (f (.dirac true)) (f .zero))
  ))

macro "qsym_grid_mean " z:term:arg p:term:arg q:term:arg r:term:arg s:term:arg g:term:arg : tactic =>
  `(tactic| (
    first
    | refine ⟨$z, by norm_num, ?_, ?_⟩
      · change probe _ (fun _ => some 1) = _
        try rw [project]
        qsym_grid_compute $p $q $r $s ($g 1 1 0)
    | unfold RawIntegral
    change probe _ _ = _
    try rw [project]
    qsym_grid_compute $p $q $r $s ($g 0 1 0)
  ))

end QSym.Distribution.GeometricGrid
