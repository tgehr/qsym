import QSym.GeoPoint

/-! A checked geometric sample may be retained only to supply the mass
of a conditional statistic. Check the indices, the parameter gate, and
the value of the common return separately. -/
noncomputable section
namespace QSym.Distribution.GeoPoint.Readout
open Atomic

/-- Polynomials in the rate, used to compare two rational presentations.
    The list representation is low degree first, with trailing zeros allowed. -/
abbrev Coeff := List ℤ

def add : Coeff → Coeff → Coeff
  | [], ys => ys
  | x::xs, [] => x::xs
  | x::xs, y::ys => (x+y)::add xs ys

def mul : Coeff → Coeff → Coeff
  | [], _ => []
  | x::xs, ys => add (ys.map (x*·)) (0 :: mul xs ys)

def pow (xs : Coeff) : ℕ → Coeff
  | 0 => [1]
  | n+1 => mul xs (pow xs n)

def eval (p : ℝ) : Coeff → ℝ
  | [] => 0
  | x::xs => x + p * eval p xs

theorem add_eq (p : ℝ) (xs ys : Coeff) :
    eval p (add xs ys) = eval p xs + eval p ys := by
  induction xs generalizing ys with
  | nil => simp [eval, add]
  | cons x xs ih => cases ys <;> simp [add,eval,ih]; ring

theorem scale_eq (p : ℝ) (k : ℤ) (xs : Coeff) :
    eval p (xs.map (k*·)) = k * eval p xs := by
  induction xs <;> simp_all [eval]; ring

theorem mul_eq (p : ℝ) (xs ys : Coeff) :
    eval p (mul xs ys) = eval p xs * eval p ys := by
  induction xs <;> simp_all [mul,add_eq,scale_eq,eval]; ring

theorem pow_eq (p : ℝ) (xs : Coeff) (n : ℕ) :
    eval p (pow xs n) = eval p xs ^ n := by
  induction n <;> simp_all [pow,mul_eq,eval,pow_succ']

inductive Formula
  | var
  | int (z : ℤ)
  | add (x y : Formula)
  | mul (x y : Formula)
  | pow (x : Formula) (n : ℕ)

def value (p : ℝ) : Formula → ℝ
  | .var => p
  | .int z => z
  | .add x y => value p x + value p y
  | .mul x y => value p x * value p y
  | .pow x n => value p x ^ n

def coeff : Formula → Coeff
  | .var => [0,1]
  | .int z => [z]
  | .add x y => add (coeff x) (coeff y)
  | .mul x y => mul (coeff x) (coeff y)
  | .pow x n => pow (coeff x) n

theorem coeff_eq (p : ℝ) (x : Formula) : eval p (coeff x) = value p x := by
  induction x <;> simp_all [coeff,value,eval,add_eq,mul_eq,pow_eq]

def same (x y : Formula) : Bool :=
  (coeff (.add x (.mul (.int (-1)) y))).all (· == 0)

theorem same_eq (p : ℝ) (x y : Formula) (h : same x y = true) :
    value p x = value p y := by
  have zero (xs : Coeff) (z : xs.all (· == 0) = true) : eval p xs = 0 := by
    induction xs <;> simp_all [eval]
  have e := zero _ h
  simp only [coeff_eq, value, Int.cast_neg, Int.cast_one, neg_one_mul, ← sub_eq_add_neg] at e
  exact sub_eq_zero.mp e

def ratio : Formula := .add (.int 1) (.mul (.int (-1)) .var)
def gap (n : ℕ) : Formula :=
  if n = 0 then .var else .add (.int 1) (.mul (.int (-1)) (.pow ratio n))

theorem ratio_eq (p : ℝ) : value p ratio = 1-p := by simp [ratio,value,sub_eq_add_neg]

theorem gap_ne (p : ℝ) (n : ℕ) (hp : 0 < p) (hu : p ≤ 1) : value p (gap n) ≠ 0 := by
  unfold gap
  split
  · exact hp.ne'
  · rename_i hn
    simpa [value,ratio_eq,← sub_eq_add_neg] using
      (sub_pos.mpr (pow_lt_one₀ (sub_nonneg.mpr hu) (sub_lt_self (1:ℝ) hp) hn)).ne'

def numerator (n s : ℕ) : Formula :=
  if n = 0 then ratio else
    .add (.mul ratio (.pow (gap n) s))
      (.mul (.int (-1)) (.mul (.mul (.pow (.int n) s) (.pow ratio n)) (.pow .var s)))

def denominator (n s : ℕ) : Formula :=
  if n = 0 then .pow .var s else .mul (.pow .var s) (.pow (gap n) s)

def statistic (p : ℝ) (n s : ℕ) : ℝ :=
  if n = 0 then (1-p)/p^s else (1-p)/p^s - (n:ℝ)^s * (1-p)^n / (1-(1-p)^n)^s

theorem quotient (p : ℝ) (n s : ℕ) (hp : 0 < p) (hu : p ≤ 1) :
    value p (numerator n s) / value p (denominator n s) = statistic p n s := by
  have hn := pow_ne_zero s (gap_ne p n hp hu)
  unfold statistic numerator denominator
  split_ifs with h
  · simp [value,ratio_eq]
  · rw [div_sub_div _ _ (pow_ne_zero s hp.ne') (by simpa [gap,h,value,ratio_eq,← sub_eq_add_neg] using hn)]
    simp [gap,h,value,ratio_eq,sub_eq_add_neg,mul_comm]

/-- A point certificate relates the partially defined returned value to
    its closed form only on the admissible interval of rates. -/
structure Point (p : ℝ) (α : Type) where
  read : Option α
  shown : α
  good : 0 < p → p ≤ 1 → read = some shown

def polynomial (p : ℝ) (f : Formula) : Point p ℝ :=
  ⟨some (value p f), value p f, fun _ _ => rfl⟩

def fraction (p : ℝ) (n s : ℕ) (top base : Formula) (power : ℕ) (flip : Bool)
    (hb : same base (gap n) = true)
    (hc : same (.mul top (denominator n s)) (.mul (numerator n s) (.pow base power)) = true) :
    Point p ℝ where
  read := let t := some (value p top)
          let d := Value.inv (some (if power = 1 then value p base else value p base ^ power))
          if flip then Value.mul d t else Value.mul t d
  shown := statistic p n s
  good := by
    intro hp hu
    have h := gap_ne p n hp hu
    have b : value p base ^ power ≠ 0 := pow_ne_zero power ((same_eq p _ _ hb).symm ▸ h)
    have d : value p (denominator n s) ≠ 0 := by
      unfold denominator; split
      · exact pow_ne_zero s hp.ne'
      · exact mul_ne_zero (pow_ne_zero s hp.ne') (pow_ne_zero s h)
    have eq := (div_eq_div_iff b d).mpr (same_eq p _ _ hc)
    rw [← quotient p n s hp hu, ← eq]
    have e : (if power = 1 then value p base else value p base ^ power) = value p base ^ power := by split <;> simp_all
    rw [e]
    cases flip <;> simp [Value.inv,Value.mul,b,div_eq_mul_inv,mul_comm]

def nil (p : ℝ) : Point p (Fin 0 → ℝ) := ⟨Tensor.nilValue,![], fun _ _ => rfl⟩

def cons {p : ℝ} {n : ℕ} (a : Point p ℝ) (b : Point p (Fin n → ℝ)) :
    Point p (Fin (n+1) → ℝ) where
  read := Tensor.consValue a.read b.read
  shown := Matrix.vecCons a.shown b.shown
  good := fun hp hu => (congrArg₂ Tensor.consValue (a.good hp hu) (b.good hp hu)).trans rfl


def row (p : ℝ) (n : ℕ) (v : Point p α) (i : ℕ) :=
  let result := Binding.conditionalValue
    (Value.or (Value.le (some p) (some ((0 : ℤ) : ℝ))) (Value.lt (some ((1 : ℤ) : ℝ)) (some p)))
    (diracValue zeroValue) (diracValue (diracValue v.read))
  let weight := Value.mul (some p) (Functions.powRN.apply (some (value p ratio)) (some i))
  scaleValue weight (if n = 0 then result else
    Binding.conditionalValue (Functions.leN.apply (some i) (some (n-1))) result zeroValue)

def program (p : ℝ) (n : ℕ) (v : Point p α) : Option (D (D α)) :=
  Binding.conditionalValue
    (Value.and (Value.le (some ((0 : ℤ) : ℝ)) (some p)) (Value.le (some p) (some ((1 : ℤ) : ℝ))))
    (Binding.conditionalValue (Value.nonzero (some p)) (sumNatValue (some (row p n v)))
      (diracValue zeroValue)) zeroValue

private theorem on_window (p : ℝ) (n : ℕ) (v : Point p α) (hp : 0 < p ∧ p ≤ 1) :
    program p n v = selected p (1-p) 0 n (fun _ => .dirac v.shown) := by
  simp only [program, Binding.conditionalValue, Value.le, Value.nonzero, and_some,
    Int.cast_zero, Int.cast_one, Option.map, Bind.bind, Pure.pure, Option.some_bind, Bool.and_eq_true, decide_eq_true_eq]
  simp only [hp.1.le, hp.1.ne', hp.2, true_and, if_true]
  unfold selected
  rw [if_pos hp.1.ne']
  apply congrArg sumNatValue
  apply congrArg Option.some
  funext i
  have bounds : n = 0 ∨ i < 0 + n ↔ n = 0 ∨ i ≤ n-1 := by omega
  simp [row,ratio_eq,Value.or,Value.le,Value.lt,Binding.conditionalValue,
    Function2.apply,Functions.leN,Functions.powRN,Value.mul,v.good hp.1 hp.2,
    not_le_of_gt hp.1,not_lt_of_ge hp.2,bounds,diracValue,zeroValue]
  split_ifs <;> try (first | rfl | omega)

private theorem off_window (p : ℝ) (n : ℕ) (v : Point p α) (hp : ¬(0 < p ∧ p ≤ 1)) :
    program p n v = if 0 ≤ p ∧ p ≤ 1 then some (.dirac .zero) else zeroValue := by
  simp only [program, Binding.conditionalValue, Value.le, Value.nonzero, and_some,
    Int.cast_zero, Int.cast_one, Option.map, Bind.bind, Pure.pure, Option.some_bind, Bool.and_eq_true, decide_eq_true_eq]
  by_cases h : 0 ≤ p ∧ p ≤ 1
  · have h0 : p = 0 := le_antisymm (le_of_not_gt (fun h' => hp ⟨h',h.2⟩)) h.1
    simp [h0,diracValue,zeroValue]
  · simp [h]

theorem report (p : ℝ) (n : ℕ) (v : Point p α) :
    Observed (if 0 < p ∧ p ≤ 1 then 0 else 1) (program p n v)
      (if 0 < p ∧ p ≤ 1 then some (.dirac v.shown) else zeroValue) := by
  split_ifs with hp
  · exact window p 0 n hp.1 hp.2 (Or.inl rfl) (on_window p n v hp)
  · rw [off_window p n v hp]
    split
    · exact invalid rfl
    · exact excluded rfl

def mass (p : ℝ) (n : ℕ) := if n = 0 then 1 else 1-(1-p)^n

theorem raw (p : ℝ) (n : ℕ) (v : Point p α) :
    Raw (if 0 ≤ p ∧ p ≤ 1 then (if 0 < p ∧ p ≤ 1 then 0 else 1) else 0)
      (program p n v)
      (if 0 < p ∧ p ≤ 1 then some (mass p n •ᵐ δᵐ v.shown) else zeroValue) := by
  by_cases hp : 0 < p ∧ p ≤ 1
  · rw [if_pos (And.intro hp.1.le hp.2), if_pos hp, if_pos hp]
    refine rawWindow p 0 n hp.1 hp.2 ?_ (on_window p n v hp)
    unfold mass tail
    split <;> simp
  · rw [if_neg hp, if_neg hp, off_window p n v hp]
    split
    · exact rawInvalid rfl
    · exact rawExcluded rfl

theorem rawMean {p : ℝ} {d : Option (D (D ℝ))} {e : ℝ} (z x : ℝ)
    (h : Raw e d (if 0 < p ∧ p ≤ 1 then some (z •ᵐ δᵐ x) else zeroValue)) :
    RawIntegral (bindValue d (some some)) (fun x => x) (if 0 < p ∧ p ≤ 1 then z*x else 0) := by
  refine (h.2.1 _).trans ?_
  split <;> rfl

theorem rawMeans {p : ℝ} {d : Option (D (D (Fin n → ℝ)))} {e : ℝ} (z : ℝ) (x : Fin n → ℝ)
    (h : Raw e d (if 0 < p ∧ p ≤ 1 then some (z •ᵐ δᵐ x) else zeroValue)) (i : Fin n) :
    RawIntegral (bindValue d (some some)) (fun x => x i)
      ((if 0 < p ∧ p ≤ 1 then (fun j => z*x j) else 0) i) := by
  refine (h.2.1 _).trans ?_
  split <;> rfl

theorem mean {p : ℝ} {d : Option (D (D ℝ))} (x : ℝ)
    (h : Observed (if 0 < p ∧ p ≤ 1 then 0 else 1) d
      (if 0 < p ∧ p ≤ 1 then some (.dirac x) else zeroValue))
    (ok : (if 0 < p ∧ p ≤ 1 then (0:ℝ) else 1) = 0) :
    ConditionalMean (bindValue d (some some)) (fun x => x) (if 0 < p ∧ p ≤ 1 then x else 0) := by
  apply (h.2.1 ok).mean
  split <;> simp_all [integrate]

theorem means {p : ℝ} {n : ℕ} {d : Option (D (D (Fin n → ℝ)))} (x : Fin n → ℝ)
    (h : Observed (if 0 < p ∧ p ≤ 1 then 0 else 1) d
      (if 0 < p ∧ p ≤ 1 then some (.dirac x) else zeroValue))
    (ok : (if 0 < p ∧ p ≤ 1 then (0:ℝ) else 1) = 0) (i : Fin n) :
    ConditionalMean (bindValue d (some some)) (fun x => x i)
      ((if 0 < p ∧ p ≤ 1 then x else 0) i) := by
  apply (h.2.1 ok).mean
  split <;> simp_all [integrate]

#qsym_check_axioms raw
#qsym_check_axioms rawMean
#qsym_check_axioms rawMeans
#qsym_check_axioms report
#qsym_check_axioms mean
#qsym_check_axioms means
end QSym.Distribution.GeoPoint.Readout
