import QSym.DistributionSum
import QSym.UniformLaw
import QSym.GeometricWindow
import QSym.DistributionBindObservation
import QSym.Statistics

/-! A geometric observation may retain a whole interval of indices, yet
return a constant computed from a conditional moment.  Verify both the
marked law and its projection, including the empty window at p = 1. -/
noncomputable section
namespace QSym.Distribution.GeoPoint
open Atomic GeometricWindow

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

theorem bindSum {β : Type} (k : ℕ → Option (D α)) (g : α → Option (D β)) :
    bindValue (sumNatValue (some k)) (some g) =
    sumNatValue (some (fun i => bindValue (k i) (some g))) :=
  bind_sumNatValue k (some g) (fun _ => some g) (fun _ => rfl)

macro "qsym_geo_rows" : tactic => `(tactic| (
  unfold selected
  try rw [bindSum]
  apply congrArg sumNatValue
  apply congrArg Option.some
  funext i
  norm_num [bindValue, Distribution.bind, massValue, integrate, Binding.conditionalValue,
    diracValue, Value.nonzero, Value.not, scaleValue, zeroValue, Tensor.consValue, Tensor.nilValue, div_eq_mul_inv]
  all_goals try rfl
  all_goals split_ifs <;> first | omega | rfl | (simp <;> field_simp <;> ring)
))

macro "qsym_geo_point " p:term:arg lo:term:arg n:term:arg : tactic => `(tactic| (
  try simp only [Readable.bindD, Readable.massD]
  try simp only [Readable.vector, Readable.consV, Readable.nilV]
  qsym_grid_syntax
  try qsym_uniform_eval
  simp only [Value.lt, Value.le, GeometricGrid.and_some, GeometricGrid.or_some,
    Rat.cast_zero, Rat.cast_one, Rat.cast_neg, Rat.cast_ofNat, neg_mul, one_mul,
    Option.some_bind, Bind.bind, Pure.pure, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    Binding.conditionalValue, ← sub_eq_add_neg]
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
      simp (disch := positivity) [*, if_neg, Value.mask, Value.inv,
        Value.mul, Value.add, diracValue, Binding.guardValue, ← sub_eq_add_neg]
      refine window $p $lo $n hp hu ok ?_
      qsym_geo_rows
    · have hn : ($lo : ℕ) ≠ 0 := fun h => ok (.inl h)
      have hn' : ¬$p < 1 := fun h => ok (.inr h)
      have e : $p = 1 := le_antisymm hu (le_of_not_gt hn')
      first
      | exact (hn rfl).elim
      | norm_num [e, Value.mask, Value.inv, Value.mul, Value.add, diracValue, Binding.guardValue]
        refine empty $lo $n hn ?_
        qsym_geo_rows
  · have hs : ¬ (0 < $p ∧ $p < 1) := fun h => hv ⟨h.1,h.2.le⟩
    simp [hv, hs]
    try split
    all_goals first
    | exact excluded rfl
    | apply invalid
      norm_num [bindValue,Distribution.bind, massValue, integrate, Value.nonzero, Value.not,
        Binding.conditionalValue, zeroValue, diracValue]
))

end QSym.Distribution.GeoPoint
