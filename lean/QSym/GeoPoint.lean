import QSym.DistributionSum
import QSym.UniformLaw
import QSym.FactorialLaw
import QSym.SummationTails
import QSym.DistributionBindObservation
import QSym.RawObservation

/-! A geometric observation may retain a whole interval of indices, yet
return a constant computed from a conditional moment.  Verify both the
marked law and its projection, including the empty window at p = 1. -/
noncomputable section
namespace QSym.Distribution.GeoPoint
open Atomic

/-! A geometric series of points, restricted to an interval of indices. A lower
bound shifts the origin and the first weight. An upper bound takes a shifted
tail away from the mass and the first moment. -/

/-- As in LatticeLaw, n = 0 denotes an unbounded interval. -/
def selected (p q : ℝ) (lo n : ℕ) (x : ℕ → α) : Option (D α) :=
  sumNatValue (some fun i => scaleValue (some (p*q^i))
    (if lo ≤ i ∧ (n = 0 ∨ i < lo+n) then some (δᵐ (x i)) else some .zero))

def weight (n : ℕ) (p q : ℝ) (i : ℕ) :=
  if n = 0 ∨ i < n then p*q^i else 0

def affine (p q : ℝ) (n : ℕ) (a b : ℝ) :=
  p / (1-q) * (a + b * (q / (1-q))) -
    if n = 0 then 0 else p*q^n / (1-q) * (a + b*n + b * (q / (1-q)))

private theorem all_terms (p q a b : ℝ) (hq : 0 ≤ q) (hc : q < 1) :
    HasSum (fun i : ℕ => p*q^i * (a + b*i)) (p/(1-q) * (a+b*(q/(1-q)))) := by
  have lt : ‖q‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_nonneg hq]
  have h := ((hasSum_geometric_of_norm_lt_one lt).mul_left (p*a)).add
    ((hasSum_coe_mul_geometric_of_norm_lt_one lt).mul_left (p*b))
  have gap := sub_pos.mpr hc
  rw [show p/(1-q) * (a+b*(q/(1-q))) =
    p*a*(1-q)⁻¹ + p*b*(q/(1-q)^2) by field_simp; ring]
  refine h.congr_fun ?_
  intro i
  ring

theorem moments (p q : ℝ) (n : ℕ) (a b : ℝ) (hq : 0 ≤ q) (hc : q < 1) :
    HasSum (fun i => weight n p q i * (a+b*i)) (affine p q n a b) := by
  have h := all_terms p q a b hq hc
  by_cases hz : n = 0
  · simpa [weight, affine, hz] using h
  have tail : HasSum (fun i : ℕ => if i < n then 0 else p*q^i * (a+b*i))
      (p*q^n / (1-q) * (a + b*n + b * (q / (1-q)))) := by
    rw [← hasSum_nat_add_iff' n, Finset.sum_eq_zero (by
      intro i hi
      simp [Finset.mem_range.mp hi]), sub_zero]
    refine (all_terms (p*q^n) q (a+b*n) b hq hc).congr_fun ?_
    intro i
    rw [if_neg (Nat.not_lt.mpr (Nat.le_add_left n i)), pow_add, Nat.cast_add]
    ring
  unfold affine
  rw [if_neg hz]
  refine (h.sub tail).congr_fun ?_
  intro i
  by_cases hi : i < n <;> simp [weight,hz,hi]

/-- Reindex without any summability assumption on the arbitrary test.
All discarded terms are explicit zeros in the original presentation. -/
theorem pairing (p q : ℝ) (lo n : ℕ) (x : ℕ → α)
    (f : α → Option ℝ) (g : ℕ → ℝ) (hg : ∀ i, f (x (lo+i)) = some (g i)) :
    probe (selected p q lo n x) f = Summation.value norm
      (some fun i => some (weight n (p*q^lo) q i * g i)) := by
  rw [selected, probe_nat_sum]
  let e : ℕ ↪ ℕ := ⟨fun i => lo+i, fun _ _ h => Nat.add_left_cancel h⟩
  rw [SummationTails.reindex norm (norm_zero) e _ (by
    intro i hi
    have hl : ¬lo ≤ i := fun h => hi ⟨i-lo, Nat.add_sub_of_le h⟩
    simp [hl, scaleValue, probe, integrate, Value.mul])]
  congr 2
  funext i
  simp only [e, Function.Embedding.coeFn_mk, Nat.le_add_right, true_and,
    Nat.add_lt_add_iff_left, probe_scale]
  by_cases hi : n = 0 ∨ i < n
  · rw [if_pos hi]
    change Value.mul _ (f (x (lo+i))) = _
    rw [hg, weight, if_pos hi, pow_add, ← mul_assoc]
    rfl
  · rw [if_neg hi, weight, if_neg hi]
    simp [probe, integrate, Value.mul]

theorem integral (p q : ℝ) (lo n : ℕ) (x : ℕ → α)
    (f : α → Option ℝ) (a b : ℝ) (hq : 0 ≤ q) (hc : q < 1)
    (hf : ∀ i, f (x (lo+i)) = some (a+b*i)) :
    probe (selected p q lo n x) f = some (affine (p*q^lo) q n a b) := by
  rw [pairing p q lo n x f _ hf]
  have h := moments (p*q^lo) q n a b hq hc
  exact Summation.of_hasSum _ _ _ _ (fun i => rfl) h.summable.norm h

theorem compute {d : Option (D α)} {f : α → Option ℝ} {z : ℝ}
    (p q : ℝ) (lo n : ℕ) (x : ℕ → α) (a b : ℝ)
    (hq : 0 ≤ q) (hc : q < 1) (hv : affine (p*q^lo) q n a b = z)
    (hf : ∀ i, f (x (lo+i)) = some (a+b*i))
    (src : d = selected p q lo n x) : probe d f = some z := by
  subst d
  rw [← hv]
  exact integral p q lo n x f a b hq hc hf

theorem constant {d : Option (D α)} {f : α → Option ℝ} {z : ℝ}
    (p q : ℝ) (lo n : ℕ) (x : α) (hq : 0 ≤ q) (hc : q < 1)
    (hv : Value.mul (some (affine (p*q^lo) q n 1 0)) (f x) = some z)
    (src : d = selected p q lo n (fun _ => x)) : probe d f = some z := by
  cases he : f x with
  | none => simp [he, Value.mul] at hv
  | some y =>
    refine compute p q lo n (fun _ => x) y 0 hq hc ?_ (by simp [he]) src
    rw [he] at hv
    change some (affine (p*q^lo) q n 1 0 * y) = some z at hv
    rw [← Option.some.inj hv]
    unfold affine
    split_ifs <;> ring

/-- The part of the mass behind an upper bound. -/
def tail (q : ℝ) (n : ℕ) : ℝ := if n = 0 then 0 else q^n

def Observed {α : Type} (e : ℝ) (a : Option (D (D α))) (out : Option (D α)) :=
  (Normalized a (withFailure out e) ∨ TotalEq a zeroValue ∧ out = zeroValue ∧ e = 1) ∧
  (e = 0 → Normalized (bindValue a (some some)) out) ∧
  FailureShare a (bindValue a (some some)) e

private def AtPoint {α : Type} (a : Option (D (D α))) (v : D α) (z : ℝ) :=
  ∀ (t : D α → Option ℝ) (y : ℝ), t v = some y → probe a t = some (z * y)

variable {α : Type} {a : Option (D (D α))} {z : ℝ}

private theorem mass {v : D α} (h : AtPoint a v z) : massValue a = some z := by
  simpa only [mul_one] using h (fun _ => some 1) 1 rfl

private theorem project {v : D α} (h : AtPoint a v z) (t : α → Option ℝ) (y : ℝ)
    (hv : integrate v t = some y) : probe (bindValue a (some some)) t = some (z*y) := by
  cases a with
  | none => exact h (fun x => integrate x t) y hv
  | some d =>
    change (bind d some).bind _ = _
    rw [integrate_bind]
    exact h (fun x => integrate x t) y hv

private theorem good {x : α} (h : AtPoint a (.dirac x) z) (hz : 0 < z) :
    Observed 0 a (some (.dirac x)) := by
  have m : massValue (bindValue a (some some)) = some z := by
    simpa only [mul_one] using project h (fun _ => some 1) 1 rfl
  refine ⟨.inl ⟨z,hz,mass h,?_⟩, fun _ => ⟨z,hz,m,?_⟩,
    ⟨z,z,mass h,m,hz.le,le_rfl,by simp [hz.ne']⟩⟩
  · intro t
    change probe _ _ = _
    rw [probe_scale, h _ (t (.dirac x)) rfl]
    simp [Value.mul, withFailure, addValue, bindValue, Distribution.bind, integrate,
      Value.add, ← mul_assoc, hz.ne']
  · intro t
    change probe _ _ = _
    rw [probe_scale, project h _ (t x) rfl]
    simp [Value.mul, ← mul_assoc, hz.ne', integrate]

private theorem bad (h : AtPoint a .zero z) (hz : 0 ≤ z) : Observed 1 a zeroValue := by
  have m : massValue (bindValue a (some some)) = some 0 := by
    simpa only [mul_zero] using project h (fun _ => some 1) 0 rfl
  refine ⟨?_, by simp, ⟨z,0,mass h,m,le_rfl,hz,by simp⟩⟩
  rcases hz.eq_or_lt with hz|hz
  · refine .inr ⟨?_,rfl,rfl⟩
    intro t
    simpa [← hz, zeroValue, integrate] using h (fun v => some (t v)) (t .zero) rfl
  · refine .inl ⟨z,hz,mass h,?_⟩
    intro t
    change probe _ _ = _
    rw [probe_scale, h _ (t .zero) rfl]
    simp [Value.mul, withFailure, zeroValue, addValue, bindValue, Distribution.bind, integrate,
      Value.add, ← mul_assoc, hz.ne']

theorem excluded (src : a = zeroValue) : Observed 1 a zeroValue := by
  subst a
  exact bad (z := 0) (fun _ _ _ => by simp [probe, zeroValue, integrate]) le_rfl

theorem invalid (src : a = some (.dirac .zero)) : Observed 1 a zeroValue := by
  subst a
  exact bad (z := 1) (fun t y hy => by simpa [probe, integrate] using hy) zero_le_one

theorem window (p : ℝ) (lo n : ℕ) {x : α} (hp : 0 < p) (hu : p ≤ 1)
    (ok : lo = 0 ∨ p < 1)
    (src : a = selected p (1-p) lo n (fun _ => .dirac x)) :
    Observed 0 a (some (.dirac x)) := by
  have hq : 0 ≤ 1-p := by linarith
  have hc : 1-p < 1 := by linarith
  apply good (z := affine (p*(1-p)^lo) (1-p) n 1 0)
  · intro t y hy
    exact constant p (1-p) lo n _ hq hc (by rw [hy]; rfl) src
  have hl : 0 < (1-p)^lo := by
    rcases ok with h | h
    · simp [h]
    exact pow_pos (by linarith) _
  simp only [affine,sub_sub_cancel,zero_mul,add_zero,mul_one]
  split
  · simpa using div_pos (mul_pos hp hl) hp
  · rw [← sub_div]
    exact div_pos (sub_pos.mpr (mul_lt_of_lt_one_right (mul_pos hp hl)
      (pow_lt_one₀ hq hc (by assumption)))) hp

theorem empty (lo n : ℕ) (hl : lo ≠ 0)
    (src : a = selected 1 (1-1) lo n (fun _ => .zero)) : Observed 1 a zeroValue := by
  apply bad (z := 0) _ le_rfl
  intro t y hy
  exact constant 1 (1-1) lo n _ (by norm_num) (by norm_num)
    (by simp [affine, hl, zero_pow, Value.mul, hy]) src

/-- Before normalization we retain the marked law, its projection and
the mass of unsuccessful results. Rejection contributes to none of them. -/
def Raw {α : Type} (e : ℝ) (a : Option (D (D α))) (out : Option (D α)) :=
  TotalEq a (withFailure out e) ∧ TotalEq (bindValue a (some some)) out ∧
  FailureMass a (bindValue a (some some)) e

private theorem rawPoint {x : α} (h : AtPoint a (.dirac x) z) (hz : 0 ≤ z) :
    Raw 0 a (some (z •ᵐ δᵐ x)) := by
  have m : massValue (bindValue a (some some)) = some z := by
    simpa only [mul_one] using project h (fun _ => some 1) 1 rfl
  refine ⟨?_, ?_, z,z,mass h,m,hz,le_rfl,by simp⟩
  · intro t
    change probe _ _ = _
    rw [h _ (t (.dirac x)) rfl]
    simp [withFailure, addValue, bindValue, Distribution.bind, scaleValue, integrate, Value.mul, Value.add]
  · intro t
    exact project h _ (t x) rfl

private theorem rawFault (h : AtPoint a .zero z) (hz : 0 ≤ z) :
    Raw z a zeroValue := by
  have success : TotalEq (bindValue a (some some)) zeroValue := by
    intro t
    simpa [zeroValue, integrate] using project h (fun x => some (t x)) 0 rfl
  refine ⟨?_,success,z,0,mass h,success.mass,le_rfl,hz,by simp⟩
  intro t
  change probe _ _ = _
  rw [h _ (t .zero) rfl]
  simp [withFailure, addValue, bindValue, Distribution.bind, zeroValue, integrate, Value.mul, Value.add]

theorem rawExcluded (src : a = zeroValue) : Raw 0 a zeroValue := by
  subst a
  exact rawFault (z := 0) (fun _ _ _ => by simp [probe, zeroValue, integrate]) le_rfl

theorem rawInvalid (src : a = some (.dirac .zero)) : Raw 1 a zeroValue := by
  subst a
  exact rawFault (z := 1) (fun t y hy => by simpa [probe, integrate] using hy) zero_le_one

theorem rawWindow (p : ℝ) (lo n : ℕ) {x : α} (hp : 0 < p) (hu : p ≤ 1)
    (hz : z = (1-p)^lo * (1-tail (1-p) n))
    (src : a = selected p (1-p) lo n (fun _ => .dirac x)) :
    Raw 0 a (some (z •ᵐ δᵐ x)) := by
  subst z
  have hq : 0 ≤ 1-p := by linarith
  have hc : 1-p < 1 := by linarith
  have eq : affine (p*(1-p)^lo) (1-p) n 1 0 = (1-p)^lo * (1-tail (1-p) n) := by
    simp only [affine, tail, sub_sub_cancel]
    split_ifs <;> field_simp
    all_goals ring
  apply rawPoint
  · intro t y hy
    rw [← eq]
    exact constant p (1-p) lo n _ hq hc (by rw [hy];rfl) src
  · apply mul_nonneg (pow_nonneg hq _)
    exact sub_nonneg.mpr (by unfold tail; split; exact zero_le_one; exact pow_le_one₀ hq hc.le)

theorem rawEmpty (lo n : ℕ) (hl : lo ≠ 0)
    (src : a = selected 1 (1-1) lo n (fun _ => .zero)) : Raw 0 a zeroValue := by
  apply rawFault _ le_rfl
  intro t y hy
  exact constant 1 (1-1) lo n _ (by norm_num) (by norm_num)
    (by simp [affine, hl, zero_pow, Value.mul, hy]) src

theorem bindSum {β : Type} (k : ℕ → Option (D α)) (g : α → Option (D β)) :
    bindValue (sumNatValue (some k)) (some g) =
    sumNatValue (some (fun i => bindValue (k i) (some g))) :=
  bind_sumNatValue k (some g) (fun _ => some g) (fun _ => rfl)

theorem and_some (p q : Bool) : Value.and (some p) (some q) = some (p && q) := by cases p <;> rfl
theorem or_some (p q : Bool) : Value.or (some p) (some q) = some (p || q) := by cases p <;> rfl
open QSym.Readable in
theorem evalIntAdd {Γ} (ξ : Env) (ρ : Binding.Env Γ)
    (x y : Binding.Expr Γ (.scalar .integer)) :
    (x + y).eval ξ ρ = Functions.addZ.apply (x.eval ξ ρ) (y.eval ξ ρ) := rfl

open QSym.Readable in
theorem evalIntMul {Γ} (ξ : Env) (ρ : Binding.Env Γ)
    (x y : Binding.Expr Γ (.scalar .integer)) :
    (x * y).eval ξ ρ = Functions.mulZ.apply (x.eval ξ ρ) (y.eval ξ ρ) := rfl

macro "qsym_geo_syntax" : tactic =>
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

macro "qsym_geo_rows " p:term:arg lo:term:arg n:term:arg : tactic => `(tactic| (
  unfold selected
  try rw [bindSum]
  apply congrArg sumNatValue
  apply congrArg Option.some
  funext i
  norm_num [bindValue, Distribution.bind, massValue, integrate, Binding.conditionalValue,
    diracValue, Value.nonzero, Value.not, Value.and, Value.or, scaleValue, zeroValue, Tensor.consValue, Tensor.nilValue, div_eq_mul_inv]
  all_goals try rfl
  all_goals split_ifs <;> first
  | omega
  | rfl
  | solve | (simp <;> field_simp <;> ring)
  | -- Coordinates can contain polynomially identical denominators
    -- below vector constructors, even when the point is not a scalar.
    solve | (ring_nf <;> rfl)
  | -- A denominator zero test may survive under the index guard.
    -- Its polynomial, possibly multiplied by p, is the signed
    -- window mass. The lower endpoint contributes q^lo.
    exfalso
    have nonzero : (1 - $p)^($lo : ℕ) * (1 - (1 - $p)^($n : ℕ)) ≠ 0 := by
      first | positivity | norm_num <;> assumption
    apply nonzero
    rename_i _ zero _
    first
    | linear_combination zero
    | linear_combination -zero
    | linear_combination ($p) * zero
    | linear_combination -(($p) * zero)
))

macro "qsym_geo_point " p:term:arg lo:term:arg n:term:arg : tactic => `(tactic| (
  try simp only [Readable.bindD, Readable.massD]
  try simp only [Readable.vector, Readable.consV, Readable.nilV]
  qsym_geo_syntax
  try qsym_uniform_eval
  simp only [Value.lt, Value.le, and_some, or_some,
    Rat.cast_zero, Rat.cast_one, Rat.cast_neg, Rat.cast_ofNat, neg_mul, one_mul,
    Option.some_bind, Bind.bind, Pure.pure, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    Binding.conditionalValue, ← sub_eq_add_neg]
  -- Settle the arithmetic in an expanded evidence test before
  -- simplifying the Boolean combinations of validity conditions.
  try simp only [Option.map, Option.some_bind, Value.add, Value.mul, Rat.cast_ofNat, Rat.cast_one,
    Rat.cast_zero, Rat.cast_neg, neg_mul, one_mul, ← sub_eq_add_neg]
  by_cases hv : 0 < $p ∧ $p ≤ 1
  · have hp := hv.1
    have hlower := hp.le
    have hu := hv.2
    by_cases ok : ($lo : ℕ) = 0 ∨ $p < 1
    · have hq : 0 ≤ 1 - $p := by linarith
      have hc : 1 - $p < 1 := by linarith
      -- A finite upper cutoff contributes 1-q^n in the denominator.
      try
        have hgap := sub_pos.mpr (pow_lt_one₀ hq hc (show ($n : ℕ) ≠ 0 by decide))
        have hg := hgap.ne'
      -- A shifted window excludes the boundary q = 0.
      try
        have ht : $p < 1 := ok.resolve_left (by decide)
        have hq' := sub_pos.mpr ht
        have hl := not_le.mpr ht
      have hnp := not_le.mpr hp
      have hnu := not_lt.mpr hu
      have hn := hp.ne'
      have hnz : Value.nonzero (some $p) = some true := by simp [Value.nonzero, hn]
      simp (config := {maxSteps := 100000}) [*, Value.mask, Value.inv,
        Value.mul, Value.add, diracValue, Binding.guardValue, ← sub_eq_add_neg]
      first
      | refine window $p $lo $n hp hu ok ?_
      | refine rawWindow $p $lo $n hp hu (by norm_num [tail]) ?_
      qsym_geo_rows $p $lo $n
    · have hn : ($lo : ℕ) ≠ 0 := fun h => ok (.inl h)
      have hn' : ¬$p < 1 := fun h => ok (.inr h)
      have e : $p = 1 := le_antisymm hu (le_of_not_gt hn')
      first
      | exact (hn rfl).elim
      | norm_num [e, Value.mask, Value.inv, Value.mul, Value.add, diracValue, Binding.guardValue]
        first | refine empty $lo $n hn ?_ | refine rawEmpty $lo $n hn ?_
        qsym_geo_rows $p $lo $n
  · have hs : ¬ (0 < $p ∧ $p < 1) := fun h => hv ⟨h.1,h.2.le⟩
    simp [hv, hs, zeroValue]
    try split
    all_goals first
    | exact excluded rfl
    | exact rawExcluded rfl
    | first | apply invalid | apply rawInvalid
      norm_num [bindValue,Distribution.bind, massValue, integrate, Value.nonzero, Value.not,
        Binding.conditionalValue, zeroValue, diracValue]
))

end QSym.Distribution.GeoPoint
