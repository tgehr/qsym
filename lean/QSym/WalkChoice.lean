import QSym.WalkSeries
import QSym.WalkPolynomial
import QSym.GeometricPrimitive

/-! A finite choice among arbitrary continuations. The same Boolean
is passed to every occurrence in the continuation, including the seed,
transition and terminal projection of a subsequent walk. -/
noncomputable section
namespace QSym.WalkChoice
open Distribution Distribution.Atomic GeometricBind GeometricScope
variable {α : Type}

/-- Finite enumeration of the two natural indices zero and one. -/
def pair (w : Bool → ℝ) (d : Bool → C α) : C α :=
  addValue (scaleValue (some (w false)) (d false))
           (scaleValue (some (w true)) (d true))

def mix (a b : ℕ) (d : Bool → C α) : C α :=
  pair (fun i => if i then ratio a (a+b) else ratio b (a+b)) d

private theorem complement (a b : ℕ) (hb : 0 < b) :
    1 - ratio a (a+b) = ratio b (a+b) := by
  have pos : (0:ℝ) < (a:ℝ) + b := by positivity
  simp only [ratio, Nat.cast_add]
  field_simp

theorem mix_probe (a b : ℕ) (d : Bool → C α) (t : α → Option ℝ) :
    probe (mix a b d) t =
      Value.add (Value.mul (some (ratio b (a+b))) (probe (d false) t))
        (Value.mul (some (ratio a (a+b))) (probe (d true) t)) := by
  unfold mix pair
  rw [probe_add, probe_scale, probe_scale]
  rfl

theorem lift (a b : ℕ) (hb : 0 < b) (k g : Bool → C α)
    (h : ∀ i, Same (k i) (g i)) :
    Same (bindValue (coin (rate a b)) (some k)) (mix a b g) := by
  have cast : (rate a b : ℝ) = ratio a (a+b) := by simp [rate,ratio]
  have eq : (if (rate a b).den = 1 then ((rate a b).num : ℝ) else (rate a b : ℝ)) =
      ratio a (a+b) := by
    rw [← cast]
    split
    · next he => rw [Rat.cast_def (rate a b), he]; simp
    · rfl
  have c : coin (rate a b) =
      some (.add (.scale (ratio b (a+b)) (.dirac false)) (.scale (ratio a (a+b)) (.dirac true))) := by
    simp [coin, eq, ← complement a b hb, sub_eq_add_neg]
  intro t
  rw [probe_bind, mix_probe, c]
  change Value.add (Value.mul _ (probe (k false) t)) (Value.mul _ (probe (k true) t)) = _
  rw [h false t, h true t]

theorem discard (a b : ℕ) (hb : 0 < b) (k : Bool → C α) (d : C α)
    (h : ∀ i, Same (k i) d) :
    Same (bindValue (coin (rate a b)) (some k)) d := by
  refine (lift a b hb k (fun _ => d) h).trans ?_
  intro t
  rw [mix_probe]
  cases probe d t with
  | none => rfl
  | some z =>
    change some (_ * z + _ * z) = some z
    rw [← complement a b hb, ← add_mul, sub_add_cancel, one_mul]

theorem weights (a b : ℕ) (d e : Bool → C α) (tail : ∀ i, d i = e i) :
    mix a b d = pair (fun i => (ratio a (a+b))^i.toNat *
      (ratio b (a+b))^(1-i.toNat)) e := by
  rw [funext tail]
  unfold mix
  congr 1
  funext i
  cases i <;> simp

theorem fair (d e : Bool → C α) (tail : ∀ i, d i = e i) :
    mix 1 1 d = pair (fun _ => 1/2) e := by
  rw [funext tail]
  unfold mix
  congr 1
  funext i
  norm_num [ratio]

theorem reads (a b : ℕ) (d : Bool → C α) (t : α → Option ℝ) (f : Bool → ℝ)
    (h : ∀ i, Reads (d i) t (f i)) :
    Reads (mix a b d) t (ratio b (a+b) * f false + ratio a (a+b) * f true) := by
  unfold Reads at *
  rw [mix_probe, h false, h true]
  rfl

theorem fixed (a b : ℕ) (hb : 0 < b) (d : Bool → C α) (t : α → Option ℝ)
    (z : ℝ) (h : ∀ i, Reads (d i) t z) : Reads (mix a b d) t z := by
  have p := reads a b d t (fun _ => z) h
  rw [← complement a b hb, ← add_mul, sub_add_cancel, one_mul] at p
  exact p

theorem unit (a b : ℕ) (hb : 0 < b) (d : Bool → C α)
    (h : ∀ i, massValue (d i) = some 1) : massValue (mix a b d) = some 1 :=
  fixed a b hb d (fun _ => some 1) 1 h

theorem asBool {x : ℕ} (b : Bool) (h : x = b.toNat) : decide (x ≠ 0) = b := by
  cases b <;> simp [h]

#qsym_check_axioms lift
#qsym_check_axioms discard
#qsym_check_axioms fixed
#qsym_check_axioms unit
#qsym_check_axioms weights
#qsym_check_axioms fair
end QSym.WalkChoice
