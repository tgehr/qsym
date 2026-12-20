import QSym.MellinRestricted
import QSym.RawObservation

/-! A terminal comparison is a relabeling of the two sides of a
threshold. Sampling remains inside the bind until the test is known. -/
noncomputable section
namespace QSym.Distribution.Uniform.Mellin

theorem threshold_point {s t : ℝ} {strict : Bool} {label : Bool → Bool}
    {b : Bool} (h : b = label (test strict t s)) :
    Retained (some (.dirac b)) 0 s strict t label 1 := by
  subst b
  intro f
  rw [one_mul]
  rfl

theorem Retained.raw (n : ℕ) (s : ℝ) (strict : Bool) (t : ℝ) (label : Bool → Bool)
    (q : ℝ) {d : Option (D Bool)} (hs : 0 < s) (ht : 0 < t/s) (ht' : t/s ≤ 1)
    (h : Retained d (n+1) s strict t label q) :
    TotalEq d (scaleValue (some q) (some (cdf n (t/s) •ᵐ δᵐ (label false) +ᵐ
      (1-cdf n (t/s)) •ᵐ δᵐ (label true)))) := by
  intro f
  rw [h, threshold_average n s strict t (fun b => f (label b)) hs ht ht']
  rfl

theorem Retained.report (n : ℕ) (s : ℝ) (strict : Bool) (t : ℝ) (label : Bool → Bool)
    (q : ℝ) {d : Option (D Bool)} (hq : 0 < q) (hs : 0 < s) (ht : 0 < t/s) (ht' : t/s ≤ 1)
    (h : Retained d (n+1) s strict t label q) :
    Normalized d (some (cdf n (t/s) •ᵐ δᵐ (label false) +ᵐ
      (1-cdf n (t/s)) •ᵐ δᵐ (label true))) := by
  have raw := Retained.raw n s strict t label q hs ht ht' h
  refine ⟨q,hq,?_,?_⟩
  · rw [raw.mass]
    simp [massValue, integrate, Value.add, Value.mul, scaleValue]
  apply Threshold.report n s strict t label hs ht ht'
  intro f
  have eq := h f
  cases d with
  | none => contradiction
  | some d =>
    change integrate d _ = _ at eq
    change Value.mul (some q⁻¹) (integrate d (fun x => some (f x))) = _
    rw [eq]
    simp [Value.mul,hq.ne']

#qsym_check_axioms Retained.report
#qsym_check_axioms threshold_point

macro "qsym_mellin_threshold " n:term:max s:term:max b:term:max t:term:max k:term:max q:term:max :
    tactic => `(tactic| (
  qsym_uniform_eval
  first
  | apply Retained.report $n $s $b $t $k $q (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  | apply Retained.raw $n $s $b $t $k $q (by norm_num) (by norm_num) (by norm_num)
))

macro "qsym_mellin_threshold_bind " name:ident n:term:max m:term:max s:term:max c:term:max :
    tactic => `(tactic| (
  apply Retained.bind $n $m $s $c
  · ring
  rotate_left
  intro $name:ident
  rotate_right
))

macro "qsym_mellin_restrict " name:ident a:term:max c:term:max m:term:max u:term:max p:term:max :
    tactic => `(tactic| (
  try norm_num [Value.le,Binding.conditionalValue]
  apply Retained.restrict $a $c $m $u $p
  · ring
  · norm_num
  · norm_num
  · norm_num
  rotate_left
  intro $name:ident
  rotate_right
))

macro "qsym_mellin_threshold_point" : tactic => `(tactic| (
  try norm_num [Functions.castQR, Functions.castZQ, Functions.castNZ, Function1.apply,
    Value.and, Binding.guardValue, Value.lt, Value.le]
  apply threshold_point
  rw [Bool.eq_iff_iff]
  simp [test] <;> constructor <;> intro h <;> linarith
))

macro "qsym_mellin_probability " h:term:max law:ident avg:ident : tactic => `(tactic| (
  first
  | apply Normalized.mean $h
  | unfold RawIntegral
    rw [($h)]
  unfold $law $avg
  simp [scaleValue, integrate, Value.add, Value.mul]
))

end QSym.Distribution.Uniform.Mellin
