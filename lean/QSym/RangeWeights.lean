import QSym.BinomialLaw

/-! A weight can simplify before the range is read. Compare weights only on
the enumerated rows, including zero, and observe any affine image of the
index. The equations are on terminal tests, never on partial values of a
zero-weight branch. -/
noncomputable section
namespace QSym.Distribution.BinaryWalk.RangeWeights
open Finset

/-- A checked description of the returned natural, independent of the weight. -/
structure Affine (s b : ℕ) where
  value : ℕ → Option ℕ
  eq : ∀ i, value i = some (s + b*i)

def index : Affine 0 1 := ⟨some, by simp⟩
def constant (x : ℕ) : Affine x 0 := ⟨fun _ => some x, by simp⟩

variable {s b r c n m : ℕ}

def add (x : Affine s b) (y : Affine r c) : Affine (s+r) (b+c) :=
  ⟨fun i => Functions.addN.apply (x.value i) (y.value i), by
    intro i; simp [x.eq, y.eq, Function2.apply, Functions.addN]; ring⟩

def left (a : ℕ) (x : Affine s b) : Affine (a*s) (a*b) :=
  ⟨fun i => Functions.mulN.apply (some a) (x.value i), by
    intro i; simp [x.eq, Function2.apply, Functions.mulN]; ring⟩

def right (x : Affine s b) (a : ℕ) : Affine (s*a) (b*a) :=
  ⟨fun i => Functions.mulN.apply (x.value i) (some a), by
    intro i; simp [x.eq, Function2.apply, Functions.mulN]; ring⟩

/-- Row count and range length may have distinct presentations. -/
structure Size (n : ℕ) where
  value : Option ℕ
  eq : value = some n

def nat (n : ℕ) : Size n := ⟨some n, rfl⟩

def plus (x : Size n) (y : Size m) : Size (n+m) :=
  ⟨Functions.addN.apply x.value y.value, by simp [x.eq, y.eq, Function2.apply, Functions.addN]⟩

def offset (x : Size n) (r : ℕ) : Size ((n+r)+1) :=
  plus (n := n) (m := r+1) x (nat (r+1))

def times (x : Size n) (y : Size m) : Size (n*m) :=
  ⟨Functions.mulN.apply x.value y.value, by simp [x.eq, y.eq, Function2.apply, Functions.mulN]⟩

def quotient (x : Size n) (r : ℕ) : Size (n / (r+1)) :=
  ⟨Functions.divN.apply x.value (some (r+1)), by simp [x.eq, Function2.apply, Functions.divN]; rfl⟩

def power (x : Size n) (y : Size m) : Size (n^m) :=
  ⟨Functions.powNN.apply x.value y.value, by simp [x.eq, y.eq, Function2.apply, Functions.powNN]⟩

def rows (a : Size n) (bound : Size (n+1)) (guarded : Bool) (x : Affine s b)
    (w : ℕ → Option ℝ) :=
  rangeValue bound.value (some fun i =>
    let d := scaleValue (w i) (diracValue (diracValue (x.value i)))
    if guarded then Binding.guardValue (Functions.leN.apply (some i) a.value) d else d)

theorem read (a : Size n) (bound : Size (n+1)) (guarded : Bool) (x : Affine s b) {p : ℝ}
    {u : ℕ → Option ℝ} {w : ℕ → ℝ}
    (weights : ∀ t, moments s 1 b p n t = ∑ i ∈ range (n+1), w i * t (s+b*i))
    (hw : ∀ i, i ≤ n → u i = some (w i)) :
    Marked 0 (rows a bound guarded x u) (atoms (n+1) w (fun i => s+b*i)) := by
  unfold rows
  rw [bound.eq]
  refine markRange True s 1 b p n weights _ ?_
  intro i hi
  have h := Nat.le_of_lt_succ hi
  cases guarded <;> simp [hw i h, x.eq, a.eq, Function2.apply, Functions.leN,
    Binding.guardValue, h, scaleValue, diracValue]

def castQ (k : Option ℕ) := Functions.castZQ.apply (Functions.castNZ.apply k)

/-- The rational product may be formed before its injection into the reals. -/
structure Half (n : ℕ) where
  value : Option ℚ
  eq : value = some ((1/2 : ℚ)^n)

def half (a : Size n) : Half n :=
  ⟨Functions.powQN.apply (some (1/2)) a.value, by simp [a.eq, Function2.apply, Functions.powQN]⟩

def fixedHalf (n : ℕ) : Half n := ⟨some ((1/2)^n), rfl⟩

def grouped (d : ℕ) (a : Size n) : Half (d*n) :=
  ⟨Functions.powQN.apply (some ((1/2)^d)) a.value, by
    simp only [a.eq, Function2.apply, Functions.powQN, pow_mul]
    simp⟩

def rational (a : Size n) (swapped : Bool) (v : Half n) (i : ℕ) : Option ℝ :=
  let c := castQ (Binding.chooseValue a.value (some i))
  Functions.castQR.apply (if swapped then Functions.mulQ.apply v.value c
    else Functions.mulQ.apply c v.value)

theorem equal (a : Size n) (bound : Size (n+1)) (guarded : Bool) (x : Affine s b)
    (swapped : Bool) (v : Half n) :
    Marked 0 (rows a bound guarded x (rational a swapped v))
      (chooseAtoms n (fun _ => (1/2)^n) (fun i => s+b*i)) := by
  apply markedChoose
  apply read a bound guarded x (count_half s b n)
  intro i _
  cases swapped <;> simp [rational, v.eq, a.eq, castQ, Function1.apply, Functions.castNZ, Functions.castZQ,
    Functions.castQR, Binding.chooseValue, Function2.apply, Functions.mulQ, mul_comm]

theorem equalMean (s b n : ℕ) {d : Option (D (D ℕ))}
    (h : Marked 0 d (chooseAtoms n (fun _ => (1/2)^n) (fun i => s+b*i))) :
    ConditionalMean (bindValue d (some some)) (fun x => (x:ℝ)) ((s:ℝ)+b*(1/2)*n) := by
  apply projectedMean h rfl
  rw [pair_chooseAtoms, ← count_half s b n, mean_one]

/-- The selector of the first index is the law at zero success probability. -/
def first (i : ℕ) : Option ℝ :=
  Functions.castQR.apply (castQ
    (Value.mask (Value.not (Functions.nonzeroN.apply (some i))) (some 1)))

theorem firstPoint (a : Size n) (bound : Size (n+1)) (guarded : Bool) (x : Affine s b) :
    Marked 0 (rows a bound guarded x first) (some (.dirac (s*1^n))) := by
  apply markedPoint (count s b 0 n) (moments_zero s 1 b n)
  apply read a bound guarded x (count s b 0 n)
  intro i _
  cases i <;> simp [first, castQ, Function1.apply, Functions.castQR, Functions.castZQ,
    Functions.castNZ, Value.mask, Value.not, Functions.nonzeroN]

/-- The complementary exponent is defined only for indices in the range. -/
def last (a : Size n) (i : ℕ) : Option ℝ :=
  Value.mul (Functions.castQR.apply (castQ (Binding.chooseValue a.value (some i))))
    (Functions.powRN.apply (Functions.castQR.apply (castQ (some 0)))
      (Functions.subN.apply a.value (some i)))

theorem lastPoint (a : Size n) (bound : Size (n+1)) (guarded : Bool) (x : Affine s b) :
    Marked 0 (rows a bound guarded x (last a)) (some (.dirac (s+b*n))) := by
  apply markedPoint (count s b 1 n) (moments_one_add s b n)
  apply read a bound guarded x (count s b 1 n)
  intro i h
  simp [last, a.eq, Function2.apply, Functions.powRN, Functions.subN, h, Value.mul,
    castQ, Function1.apply, Functions.castQR, Functions.castZQ, Functions.castNZ,
    Binding.chooseValue]


/-- When both powers remain, the second exponent still needs its local
subtraction proof. The coefficients here are exact rational numbers. -/
def pair (a : Size n) (p q : ℚ) (i : ℕ) : Option ℝ :=
  Value.mul
    (Value.mul (Functions.castQR.apply (castQ (Binding.chooseValue a.value (some i))))
      (Functions.powRN.apply (Functions.castQR.apply (some p)) (some i)))
    (Functions.powRN.apply (Functions.castQR.apply (some q))
      (Functions.subN.apply a.value (some i)))

theorem pairValue (a : Size n) (p q : ℚ) (hq : q = 1-p) (i : ℕ) (hi : i ≤ n) :
    pair a p q i = some ((n.choose i : ℝ)*(p:ℝ)^i*(1-(p:ℝ))^(n-i)) := by
  simp [pair, Function1.apply, Functions.castQR, Functions.castZQ, Functions.castNZ,
    Function2.apply, Functions.powRN, Functions.subN, Value.mul, Binding.chooseValue,
    a.eq, hi, hq, castQ]

theorem weighted (a : Size n) (bound : Size (n+1)) (guarded : Bool) (x : Affine s b)
    (p q : ℚ) (hq : q = 1-p) :
    Marked 0 (rows a bound guarded x (pair a p q))
      (atoms (n+1) (fun i => (n.choose i : ℝ)*(p:ℝ)^i*(1-(p:ℝ))^(n-i))
        (fun i => s+b*i)) :=
  read a bound guarded x (count s b p n) (pairValue a p q hq)

theorem weightedMean (s b n : ℕ) (p : ℚ) {d : Option (D (D ℕ))}
    (h : Marked 0 d (atoms (n+1) (fun i => (n.choose i : ℝ)*(p:ℝ)^i*(1-(p:ℝ))^(n-i))
        (fun i => s+b*i))) :
    ConditionalMean (bindValue d (some some)) (fun x => (x:ℝ)) ((s:ℝ)+b*(p:ℝ)*n) := by
  apply projectedMean h rfl
  rw [pair_atoms, ← count s b p n, mean_one]

theorem fairPair (a : Size n) (bound : Size (n+1)) (guarded : Bool) (x : Affine s b) :
    Marked 0 (rows a bound guarded x (pair a (1/2) (1/2)))
      (chooseAtoms n (fun _ => (1/2)^n) (fun i => s+b*i)) := by
  apply markedChoose
  apply read a bound guarded x (count_half s b n)
  intro i hi
  rw [pairValue a _ _ (by norm_num) i hi]
  norm_num
  rw [mul_assoc, ← pow_add, Nat.add_sub_of_le hi]

#qsym_check_axioms weighted
#qsym_check_axioms weightedMean
#qsym_check_axioms fairPair

#qsym_check_axioms read
#qsym_check_axioms equal
#qsym_check_axioms grouped
#qsym_check_axioms equalMean
#qsym_check_axioms firstPoint
#qsym_check_axioms lastPoint

end QSym.Distribution.BinaryWalk.RangeWeights
