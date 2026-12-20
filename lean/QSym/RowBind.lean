import QSym.RowMean
import QSym.UniformLaw

/-! Compose sequential draws without expanding the Cartesian product.
Each continuation supplies a conditional score for the previous draw.
The inner law may depend on the previous result, and may itself be a
sequence of draws. All partial integrals are evaluated in source order. -/
noncomputable section
namespace QSym.Distribution.IndependentProduct

variable {α β : Type} {d : Option (D α)} {k : α → Option (D β)}

theorem moment_bind {score : β → ℝ} {value : ℝ} (g : α → ℝ)
    (outer : RawIntegral d g value) (inner : ∀ x, RawIntegral (k x) score (g x)) :
    RawIntegral (bindValue d (some k)) score value := by
  cases d with
  | none => contradiction
  | some d =>
    unfold RawIntegral at *
    change (bind d k).bind _ = _
    rw [integrate_bind]
    exact (congrArg (integrate d) (funext inner)).trans outer

theorem unit_bind (hd : massValue d = some 1) (hk : ∀ x, massValue (k x) = some 1) :
    massValue (bindValue d (some k)) = some 1 :=
  moment_bind (d := d) (k := k) (score := fun _ => 1) (fun _ => 1) hd hk

/-- A factor absent from the score still needs a mass certificate. -/
theorem moment_unit (hd : massValue d = some 1) (c : ℝ) :
    RawIntegral d (fun _ => c) c := by
  cases d with
  | none => contradiction
  | some d =>
    change integrate d (fun _ => some 1) = some 1 at hd
    change integrate d (fun _ => some c) = some c
    rw [integrate_constant_defined d c ⟨1,hd⟩, hd]
    simp [Value.mul]

theorem moment_mean {score : α → ℝ} {value : ℝ}
    (hd : massValue d = some 1) (h : RawIntegral d score value) :
    ConditionalMean d score value :=
  (normalized_self_of_unit hd).mean _ _ h

theorem coin_mass (n : ℕ) (p : ℕ → ℝ) :
    massValue (independent n (coins p) row) = some 1 := by
  refine independent_mass n (coins p) row ?_
  intro i _
  simp [massValue, coins, two, integrate, Value.add, Value.mul]

theorem bit_mass (q : ℝ) :
    massValue (some (two (1-q) q false true)) = some 1 := by
  simp [massValue, two, integrate, Value.add, Value.mul]

theorem bit_moment (q : ℝ) :
    RawIntegral (some (two (1-q) q false true)) (fun b => if b then 1 else 0) q := by
  simp [RawIntegral, two, integrate, Value.add, Value.mul]

theorem uniform_moment (lo hi : ℝ) (h : lo < hi) :
    RawIntegral (Convolution.law (Uniform.pdf lo hi)) (fun x => x) ((lo+hi)/2) := by
  simpa only [add_zero] using Uniform.shift_mean h 0

/-- A successful computation can be displayed with zero failure share.
This observation does not claim that the presentation itself has no
zero-weight summands. -/
theorem marked_raw : TotalEq (tagSuccess d) (withFailure d 0) := by
  intro t
  rw [withFailure, integrate_addValue]
  change _ = Value.add ((tagSuccess d).bind fun e => integrate e (fun x => some (t x)))
    (some (0 * t .zero))
  rw [zero_mul, Value.add_zero_right]

theorem marked_unit (h : massValue d = some 1) :
    Normalized (tagSuccess d) (withFailure d 0) := by
  refine TotalEq.normalized_of_mass_one marked_raw ?_
  rw [← (marked_raw (d := d)).mass]
  exact unit_bind h (fun _ => rfl)

theorem tagSuccess_bind (d : Option (D α)) (k : α → Option (D β)) :
    tagSuccess (bindValue d (some k)) = bindValue d (some fun x => tagSuccess (k x)) :=
  bindValue_assoc d k _

/-- Erase the marker at the leaves of the bind chain, where the
presentation is a point. Arbitrary density presentations need not be
definitionally equal to their bind with the Dirac kernel. -/
theorem success_bind (hk : ∀ x, bindValue (tagSuccess (k x)) (some some) = k x) :
    bindValue (tagSuccess (bindValue d (some k))) (some some) = bindValue d (some k) := by
  rw [tagSuccess_bind, bindValue_assoc]
  simp_rw [hk]

#qsym_check_axioms moment_bind
#qsym_check_axioms unit_bind
#qsym_check_axioms moment_unit
#qsym_check_axioms moment_mean
#qsym_check_axioms coin_mass
#qsym_check_axioms bit_mass
#qsym_check_axioms bit_moment
#qsym_check_axioms uniform_moment
#qsym_check_axioms marked_raw
#qsym_check_axioms marked_unit
#qsym_check_axioms tagSuccess_bind
#qsym_check_axioms success_bind

end QSym.Distribution.IndependentProduct
