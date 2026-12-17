import QSym.IndexedRecurrence
import QSym.AxiomCheck

set_option maxHeartbeats 800000

namespace QSym.CFinite
variable {R S : Type} [CommSemiring R] [CommSemiring S]

-- A concrete finite state realization. No root finding or division is required.
structure Sequence (R : Type) where
  size : ℕ
  matrix : Matrix (Fin size) (Fin size) R
  initial : Fin size → R
  output : Fin size → R

def dot : {d : ℕ} → (Fin d → R) → (Fin d → R) → R
  | 0, _, _ => 0
  | _+1, x, y => x 0 * y 0 + dot (fun i => x i.succ) (fun i => y i.succ)

theorem dot_eq {d : ℕ} (x y : Fin d → R) : dot x y = ∑ i, x i*y i := by
  induction d with
  | zero => simp [dot]
  | succ d ih => rw [dot, Fin.sum_univ_succ, ih]

def Sequence.state (s : Sequence R) (n : ℕ) := (s.matrix ^ n).mulVec s.initial
def Sequence.value (s : Sequence R) (n : ℕ) := dot s.output (s.state n)

theorem Sequence.state_zero (s : Sequence R) : s.state 0 = s.initial := by simp [state]
theorem Sequence.state_succ (s : Sequence R) (n : ℕ) : s.state (n+1) = s.matrix.mulVec (s.state n) := by
  rw [state, pow_succ', ← Matrix.mulVec_mulVec]; rfl

def Sequence.zero : Sequence R := ⟨0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
def Sequence.constant (c : R) : Sequence R := ⟨1, ![![1]], ![c], ![1]⟩
def Sequence.index : Sequence R := ⟨2, ![![1,1],![0,1]], ![0,1], ![1,0]⟩
def Sequence.geometric (a : R) : Sequence R := ⟨1, ![![a]], ![1], ![1]⟩

def Sequence.add (s t : Sequence R) : Sequence R :=
  ⟨s.size+t.size,
    Fin.addCases (fun i => Fin.addCases (s.matrix i) (fun _ => 0))
      (fun i => Fin.addCases (fun _ => 0) (t.matrix i)),
    Fin.addCases s.initial t.initial, Fin.addCases s.output t.output⟩

def Sequence.mul (s t : Sequence R) : Sequence R :=
  ⟨s.size*t.size, fun i j => s.matrix i.divNat j.divNat * t.matrix i.modNat j.modNat,
    fun i => s.initial i.divNat * t.initial i.modNat,
    fun i => s.output i.divNat * t.output i.modNat⟩

def Sequence.left (c : R) (s : Sequence R) : Sequence R :=
  {s with output := fun i => c*s.output i}
def Sequence.right (s : Sequence R) (c : R) : Sequence R :=
  {s with output := fun i => s.output i*c}
def Sequence.map (s : Sequence R) (f : R →+* S) : Sequence S :=
  ⟨s.size, fun i j => f (s.matrix i j), fun i => f (s.initial i), fun i => f (s.output i)⟩

@[simp] theorem Sequence.zero_value (n : ℕ) : (zero : Sequence R).value n = 0 := rfl
@[simp] theorem Sequence.constant_value (c : R) (n : ℕ) : (constant c).value n = c := by
  have h : (constant c).state n = ![c] := by
    induction n with
    | zero => simp [state_zero, constant]
    | succ n ih => rw [state_succ, ih]; funext i; fin_cases i; simp [constant, Matrix.mulVec, dotProduct]
  rw [value, h]; simp [constant, dot]

@[simp] theorem Sequence.index_value (n : ℕ) : (index : Sequence R).value n = (n : R) := by
  have h : (index : Sequence R).state n = ![(n:R),1] := by
    induction n with
    | zero => simp [state_zero, index]
    | succ n ih =>
      rw [state_succ, ih]; funext i; fin_cases i <;>
        simp [index, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  rw [value, h]; simp [index, dot]

@[simp] theorem Sequence.geometric_value (a : R) (n : ℕ) : (geometric a).value n = a^n := by
  have h : (geometric a).state n = ![a^n] := by
    induction n with
    | zero => simp [state_zero, geometric]
    | succ n ih => rw [state_succ, ih]; funext i; fin_cases i; simp [geometric, Matrix.mulVec, dotProduct, pow_succ']
  rw [value, h]; simp [geometric, dot]

theorem sum_product {m n : ℕ} (f : Fin (m*n) → R) :
    (∑ i, f i) = ∑ i : Fin m, ∑ j : Fin n, f (finProdFinEquiv (i,j)) := by
  exact (Equiv.sum_comp finProdFinEquiv f).symm.trans (Fintype.sum_prod_type _)

theorem Sequence.add_state (s t : Sequence R) (n : ℕ) :
    (s.add t).state n = Fin.addCases (s.state n) (t.state n) := by
  induction n with
  | zero => simp [state_zero, add]
  | succ n ih =>
    rw [state_succ, ih, state_succ, state_succ]
    funext i; refine Fin.addCases ?_ ?_ i <;> intro j <;>
      simp [add, Matrix.mulVec, dotProduct, Fin.sum_univ_add]

theorem Sequence.add_value (s t : Sequence R) (n : ℕ) :
    (s.add t).value n = s.value n + t.value n := by
  rw [value, add_state]
  simp [value, dot_eq, add, Fin.sum_univ_add]

@[simp] theorem product_div {m n : ℕ} (i : Fin m) (j : Fin n) :
    (finProdFinEquiv (i,j)).divNat = i := by
  exact congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (i,j))
@[simp] theorem product_mod {m n : ℕ} (i : Fin m) (j : Fin n) :
    (finProdFinEquiv (i,j)).modNat = j := by
  exact congrArg Prod.snd (finProdFinEquiv.symm_apply_apply (i,j))

-- The empty state represents zero. Eliminate it before composing a solver
-- matrix, avoiding dependent-index transports through zero-sized blocks.
def Sequence.plus (s t : Sequence R) : Sequence R :=
  if s.size=0 then t else if t.size=0 then s else s.add t

theorem Sequence.empty_value (s : Sequence R) (h : s.size=0) (n : ℕ) : s.value n=0 := by
  rcases s with ⟨d,m,v,o⟩
  change d=0 at h
  subst d
  rfl

theorem Sequence.plus_value (s t : Sequence R) (n : ℕ) :
    (s.plus t).value n=s.value n+t.value n := by
  unfold plus
  split_ifs with hs ht
  · rw [s.empty_value hs]; simp
  · rw [t.empty_value ht]; simp
  · exact s.add_value t n

theorem Sequence.mul_state (s t : Sequence R) (n : ℕ) :
    (s.mul t).state n = fun i => s.state n i.divNat * t.state n i.modNat := by
  induction n with
  | zero => simp [state_zero, mul]
  | succ n ih =>
    rw [state_succ, ih, state_succ, state_succ]
    funext i
    simp only [mul, Matrix.mulVec, dotProduct]
    rw [sum_product]
    simp only [product_div, product_mod]
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum, mul_mul_mul_comm]

theorem Sequence.mul_value (s t : Sequence R) (n : ℕ) :
    (s.mul t).value n = s.value n * t.value n := by
  rw [value, mul_state]
  simp only [value, dot_eq, mul]
  rw [sum_product]
  simp only [product_div, product_mod]
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum, mul_mul_mul_comm]

theorem Sequence.left_value (c : R) (s : Sequence R) (n : ℕ) :
    (s.left c).value n = c*s.value n := by simp [left, value, state, dot_eq, Finset.mul_sum, mul_assoc]
theorem Sequence.right_value (s : Sequence R) (c : R) (n : ℕ) :
    (s.right c).value n = s.value n*c := by
  simp only [right, value, state, dot_eq]
  rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro i _; ring

theorem Sequence.map_state (s : Sequence R) (f : R →+* S) (n : ℕ) :
    (s.map f).state n = fun i => f (s.state n i) := by
  induction n with
  | zero => simp [state_zero, map]
  | succ n ih => rw [state_succ, ih, state_succ]; funext i; simp [map, Matrix.mulVec, dotProduct, map_sum, map_mul]
theorem Sequence.map_value (s : Sequence R) (f : R →+* S) (n : ℕ) :
    (s.map f).value n = f (s.value n) := by
  rw [value, map_state]; simp [value, dot_eq, map, map_sum, map_mul]

def Sequence.power (s : Sequence R) : ℕ → Sequence R
  | 0 => .constant 1
  | n+1 => s.mul (s.power n)
theorem Sequence.power_value (s : Sequence R) (k n : ℕ) : (s.power k).value n = s.value n ^ k := by
  induction k with
  | zero => simp [power]
  | succ k ih => rw [power, mul_value, ih, pow_succ']

theorem constant_eq (c : R) (n : ℕ) {v : Option R} (h : v=some c) :
    v=some ((Sequence.constant c).value n) := by simpa using h

theorem index_eq (n : ℕ) {v : Option R} (h : v=some (n:R)) :
    v=some ((Sequence.index : Sequence R).value n) := by simpa using h

theorem geometric_eq (op : Option R → Option ℕ → Option R)
    (hop : ∀ a n, op (some a) (some n) = some (a^n))
    (a : R) (n : ℕ) {v : Option R} (h : v=some a) :
    op v (some n)=some ((Sequence.geometric a).value n) := by rw [h, hop, Sequence.geometric_value]

theorem add_eq (op : Option R → Option R → Option R)
    (hop : ∀ a b, op (some a) (some b) = some (a+b))
    (s t : Sequence R) (n : ℕ) {a b : Option R}
    (ha : a=some (s.value n)) (hb : b=some (t.value n)) :
    op a b=some ((s.add t).value n) := by rw [ha, hb, hop, Sequence.add_value]

theorem mul_eq (op : Option R → Option R → Option R)
    (hop : ∀ a b, op (some a) (some b) = some (a*b))
    (s t : Sequence R) (n : ℕ) {a b : Option R}
    (ha : a=some (s.value n)) (hb : b=some (t.value n)) :
    op a b=some ((s.mul t).value n) := by rw [ha, hb, hop, Sequence.mul_value]

theorem power_eq (op : Option R → Option R) (k : ℕ)
    (hop : ∀ a, op (some a) = some (a^k))
    (s : Sequence R) (n : ℕ) {a : Option R} (ha : a=some (s.value n)) :
    op a=some ((s.power k).value n) := by rw [ha, hop, Sequence.power_value]

theorem map_eq (f : R →+* S) (op : Option R → Option S)
    (hop : ∀ a, op (some a)=some (f a))
    (s : Sequence R) (n : ℕ) {a : Option R} (ha : a=some (s.value n)) :
    op a=some ((s.map f).value n) := by rw [ha, hop, Sequence.map_value]

def Sequence.coordinate {d : ℕ} (m : Matrix (Fin d) (Fin d) R) (v : Fin d → R) (i : Fin d) : Sequence R :=
  ⟨d, m, v, fun j => if j=i then 1 else 0⟩
theorem Sequence.coordinate_value {d : ℕ} (m : Matrix (Fin d) (Fin d) R) (v : Fin d → R) (i : Fin d) (n : ℕ) :
    (coordinate m v i).value n = (m^n).mulVec v i := by
  simp [coordinate, value, state, dot_eq]

theorem coordinate_eq (add mul : Option R → Option R → Option R)
    (ha : add=Value.add) (hm : mul=Value.mul) (z o : R) (hz : z=0) (ho : o=1)
    (d : ℕ) (m : Option (Matrix (Fin d) (Fin d) R)) (v : Option (Fin d → R))
    (M : Matrix (Fin d) (Fin d) R) (V : Fin d → R) (i : Fin d)
    (hmat : m=some M) (hv : v=some V) (n : ℕ) :
    Tensor.getValue (Tensor.matvecValue add mul z d d
      (Tensor.matrixPowerValue add mul z o d m (some n)) v) (some i.val) =
      some ((Sequence.coordinate M V i).value n) := by
  subst add; subst mul; subst z; subst o; rw [hmat, hv, AffineRecurrence.power_some,
    Tensor.matvecValue_some Value.add Value.mul (fun _ _ => rfl) (fun _ _ => rfl)]
  simp [Tensor.getValue, i.isLt, Sequence.coordinate_value, Matrix.mulVec, dotProduct]

#qsym_check_axioms Sequence.add_value
#qsym_check_axioms Sequence.mul_value
#qsym_check_axioms Sequence.map_value
#qsym_check_axioms Sequence.power_value
#qsym_check_axioms coordinate_eq


/-- A checked natural exponent is affine at this index. Keeping the evaluation
in Option prevents interpreting an undefined exponent as a natural. -/
def AffineIndex (n : ℕ) (e : Option ℕ) (stride offset : ℕ) : Prop :=
  e = some (stride*n + offset)

namespace AffineIndex

theorem index (n : ℕ) : AffineIndex n (some n) 1 0 := by simp [AffineIndex]

theorem constant (n c : ℕ) {e : Option ℕ} (h : e = some c) :
    AffineIndex n e 0 c := by simp [AffineIndex, h]

theorem add {n r k s l : ℕ} {e f : Option ℕ}
    (he : AffineIndex n e r k) (hf : AffineIndex n f s l) :
    AffineIndex n (Functions.addN.apply e f) (r+s) (k+l) := by
  unfold AffineIndex at *
  rw [he, hf, AffineRecurrence.apply2_some _ _ _ True.intro]
  change some (r*n+k+(s*n+l)) = _
  rw [add_mul, add_add_add_comm (r*n) k]

theorem left (c : ℕ) {n r k : ℕ} {e f : Option ℕ}
    (he : e = some c) (hf : AffineIndex n f r k) :
    AffineIndex n (Functions.mulN.apply e f) (c*r) (c*k) := by
  unfold AffineIndex at *
  rw [he, hf, AffineRecurrence.apply2_some _ _ _ True.intro]
  change some (c*(r*n+k)) = _
  rw [mul_add, mul_assoc]

theorem right (c : ℕ) {n r k : ℕ} {e f : Option ℕ}
    (he : AffineIndex n e r k) (hf : f = some c) :
    AffineIndex n (Functions.mulN.apply e f) (r*c) (k*c) := by
  unfold AffineIndex at *
  rw [he, hf, AffineRecurrence.apply2_some _ _ _ True.intro]
  change some ((r*n+k)*c) = _
  rw [add_mul, mul_right_comm]

end AffineIndex

/-- Restriction of a geometric sequence to an arithmetic progression.
There is no division, so the base and the stride may both be zero. -/
theorem geometric_affine_eq (op : Option R → Option ℕ → Option R)
    (hop : ∀ a n, op (some a) (some n) = some (a^n))
    (a : R) {n r k : ℕ} {v : Option R} (h : v = some a)
    {e : Option ℕ} (he : AffineIndex n e r k) :
    op v e = some ((Sequence.left (a^k) (Sequence.geometric (a^r))).value n) := by
  unfold AffineIndex at he
  rw [h, he, hop, Sequence.left_value, Sequence.geometric_value, pow_add, pow_mul, mul_comm]

#qsym_check_axioms geometric_affine_eq

/-- Powers of an arithmetic progression evolve by a scaled Pascal matrix.
They need only k+1 coordinates, whereas repeated tensor products of the
index use 2^k. -/
def Sequence.affinePower (r b k : ℕ) : Sequence ℕ :=
  ⟨k+1, fun i j => i.val.choose j.val * r^(i.val-j.val), fun i => b ^ i.val,
    fun i => if i = Fin.last k then 1 else 0⟩

theorem Sequence.affinePower_state (r b k n : ℕ) :
    (affinePower r b k).state n = fun i => (r*n+b) ^ i.val := by
  induction n with
  | zero => rw [state_zero]; simp only [mul_zero, zero_add]; rfl
  | succ n ih =>
    rw [state_succ, ih]
    funext i
    let term := fun j => i.val.choose j * r^(i.val-j) * (r*n+b)^j
    change ∑ j : Fin (k+1), term j.val = (r*(n+1)+b) ^ i.val
    rw [Fin.sum_univ_eq_sum_range term, mul_add, mul_one, add_right_comm, add_pow]
    symm
    calc
      _ = ∑ j ∈ Finset.range (i.val+1), term j := by
        apply Finset.sum_congr rfl
        intro j _
        simp only [term, Nat.cast_id]
        ac_rfl
      _ = _ := by
        apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_of_lt i.isLt))
        intro j _ hj
        have h : i.val < j := Nat.le_of_not_lt (by simpa using hj)
        simp [term, Nat.choose_eq_zero_of_lt h]

theorem Sequence.affinePower_value (r b k n : ℕ) :
    (affinePower r b k).value n = (r*n+b)^k := by
  rw [value, affinePower_state, dot_eq]
  simp [affinePower]

theorem affine_power_eq (op : Option ℕ → Option ℕ) (k : ℕ)
    (hop : ∀ a, op (some a) = some (a^k)) {n r b : ℕ} {e : Option ℕ}
    (he : AffineIndex n e r b) :
    op e = some ((Sequence.affinePower r b k).value n) := by
  unfold AffineIndex at he
  rw [he, hop, Sequence.affinePower_value]

#qsym_check_axioms affine_power_eq

/-- Keep powers in the source arithmetic during promotion. Casting each
entry of the Pascal matrix preserves its action, including for exponent 0. -/
theorem map_power_eq (f : R →+* S) (cast : Option R → Option S)
    (hc : ∀ a, cast (some a) = some (f a)) (k : ℕ) (s : Sequence R) (n : ℕ)
    {e : Option R} (he : e.map (· ^ k) = some (s.value n)) :
    (cast e).map (· ^ k) = some ((s.map f).value n) := by
  cases e with
  | none => contradiction
  | some x =>
    have hx : x^k = s.value n := Option.some.inj he
    rw [Sequence.map_value, hc, ← hx, map_pow]
    rfl

theorem apply_power_eq (op : Option R → Option R) (k : ℕ)
    (hop : ∀ a, op (some a) = some (a^k)) (s : Sequence R) (n : ℕ)
    {e : Option R} (he : e.map (· ^ k) = some (s.value n)) :
    op e = some (s.value n) := by
  cases e with
  | none => contradiction
  | some x => rw [hop]; exact he

theorem square_eq (op : Option R → Option R → Option R)
    (hop : ∀ a b, op (some a) (some b) = some (a*b))
    (s : Sequence R) (n : ℕ) {e : Option R}
    (he : e.map (· ^ 2) = some (s.value n)) : op e e = some (s.value n) := by
  refine apply_power_eq (fun a => op a a) 2 ?_ s n he
  intro x
  exact (hop x x).trans (congrArg some (sq x).symm)

#qsym_check_axioms square_eq
#qsym_check_axioms map_power_eq
#qsym_check_axioms apply_power_eq

/- Dense semiring coefficients, from constant to leading. The identities
below relate them to the actual partial operations in a recurrence body. -/
namespace Coefficients

def eval (n : R) : List R → R
  | [] => 0
  | x::xs => x + n * eval n xs

def plus : List R → List R → List R
  | [], ys => ys
  | xs, [] => xs
  | x::xs, y::ys => (x+y) :: plus xs ys

def times : List R → List R → List R
  | [], _ => []
  | x::xs, ys => plus (ys.map (x * ·)) (0 :: times xs ys)

def power (xs : List R) : ℕ → List R
  | 0 => [1]
  | k+1 => times xs (power xs k)

theorem eval_plus (n : R) (xs ys : List R) :
    eval n (plus xs ys) = eval n xs + eval n ys := by
  induction xs generalizing ys with
  | nil => simp [plus, eval]
  | cons x xs ih =>
    cases ys with
    | nil => simp [plus, eval]
    | cons y ys => rw [plus, eval, eval, eval, ih]; ring

theorem eval_times (n : R) (xs ys : List R) :
    eval n (times xs ys) = eval n xs * eval n ys := by
  induction xs with
  | nil => simp [times, eval]
  | cons x xs ih =>
    have scale : eval n (ys.map (x * ·)) = x * eval n ys := by
      clear ih
      induction ys with
      | nil => simp [eval]
      | cons y ys h => rw [List.map_cons, eval, eval, h]; ring
    rw [times, eval_plus, scale, eval, eval, ih]
    ring

theorem eval_power (n : R) (xs : List R) (k : ℕ) :
    eval n (power xs k) = eval n xs ^ k := by
  induction k with
  | zero => simp [power, eval]
  | succ k ih => rw [power, eval_times, ih, pow_succ']

def Represents (n : ℕ) (e : Option R) (cs : List R) := e = some (eval (n : R) cs)

theorem index (n : ℕ) : Represents n (some n) [0,1] := by simp [Represents, eval]

theorem constant (n : ℕ) (c : R) {e : Option R} (h : e=some c) : Represents n e [c] := by
  simp [Represents, h, eval]

theorem add_eq (op : Option R → Option R → Option R)
    (hop : ∀ a b, op (some a) (some b) = some (a+b))
    {n : ℕ} {e f : Option R} {xs ys : List R}
    (he : Represents n e xs) (hf : Represents n f ys) :
    Represents n (op e f) (plus xs ys) := by
  unfold Represents at *
  rw [he, hf, eval_plus, hop]

theorem mul_eq (op : Option R → Option R → Option R)
    (hop : ∀ a b, op (some a) (some b) = some (a*b))
    {n : ℕ} {e f : Option R} {xs ys : List R}
    (he : Represents n e xs) (hf : Represents n f ys) :
    Represents n (op e f) (times xs ys) := by
  unfold Represents at *
  rw [he, hf, eval_times, hop]

-- Specializations also used by earlier certificates.
theorem add {n : ℕ} {e f : Option ℕ} {xs ys : List ℕ}
    (he : Represents n e xs) (hf : Represents n f ys) :
    Represents n (Functions.addN.apply e f) (plus xs ys) :=
  add_eq _ (fun a b => AffineRecurrence.apply2_some Functions.addN a b True.intro) he hf

theorem mul {n : ℕ} {e f : Option ℕ} {xs ys : List ℕ}
    (he : Represents n e xs) (hf : Represents n f ys) :
    Represents n (Functions.mulN.apply e f) (times xs ys) :=
  mul_eq _ (fun a b => AffineRecurrence.apply2_some Functions.mulN a b True.intro) he hf

theorem pow (op : Option R → Option R) (k : ℕ) (hop : ∀ a, op (some a)=some (a^k))
    {n : ℕ} {e : Option R} {xs : List R} (he : Represents n e xs) :
    Represents n (op e) (power xs k) := by
  unfold Represents at *
  rw [he, hop, eval_power]

/-- A numeric embedding can occur anywhere in the polynomial, including
under a product or between two different coefficient semirings. -/
theorem map_eq (f : R →+* S) (cast : Option R → Option S)
    (hc : ∀ a, cast (some a) = some (f a))
    {n : ℕ} {e : Option R} {cs : List R} (h : Represents n e cs) :
    Represents n (cast e) (cs.map f) := by
  unfold Represents at *
  rw [h, hc]
  clear h
  induction cs with
  | nil => simp [eval]
  | cons a xs ih =>
    rw [eval, map_add, map_mul, map_natCast, List.map_cons, eval, Option.some.inj ih]

#qsym_check_axioms map_eq
#qsym_check_axioms mul_eq
#qsym_check_axioms add_eq

/-- Geometric forcing only needs the degree-one case of the same
coefficient computation. The empty and constant cases have zero stride. -/
theorem affine {n : ℕ} {e : Option ℕ} {cs : List ℕ}
    (h : Represents n e cs) (hle : cs.length ≤ 2) :
    AffineIndex n e (cs.getD 1 0) (cs.getD 0 0) := by
  unfold Represents at h
  unfold AffineIndex
  rw [h]
  match cs with
  | [] => simp [eval]
  | [_] => simp [eval]
  | [k,r] => simp [eval, Nat.mul_comm n r, Nat.add_comm k]
  | _::_::_::_ => simp at hle

#qsym_check_axioms affine

def entries : (cs : List R) → Fin cs.length → R
  | [] => fun i => i.elim0
  | x::xs => Fin.cons x (entries xs)

theorem evaluate (cs : List R) (n : R) :
    (∑ i, entries cs i * n ^ i.val) = eval n cs := by
  induction cs with
  | nil => simp [eval]
  | cons x xs ih =>
    rw [eval, ← ih]
    change (∑ i : Fin (xs.length+1), entries (x::xs) i * n ^ i.val) = _
    rw [Fin.sum_univ_succ]
    simp only [entries, Fin.cons_zero, Fin.cons_succ, Fin.val_zero, Fin.val_succ, pow_zero,
      mul_one, pow_succ', Finset.mul_sum]
    apply congrArg (x + ·)
    apply Finset.sum_congr rfl
    intro i _
    ac_rfl

end Coefficients

def Sequence.pascal (d : ℕ) : Sequence ℕ :=
  ⟨d, fun i j => i.val.choose j.val, fun i => 0^i.val, fun _ => 0⟩

theorem Sequence.pascal_state (d n : ℕ) :
    (pascal d).state n = fun i => n^i.val := by
  cases d with
  | zero => funext i; exact i.elim0
  | succ k =>
    simpa only [state, affinePower, pascal, one_pow, mul_one, one_mul, add_zero]
      using affinePower_state 1 0 k n

/-- Map the Pascal basis once. The actual cast chain matters for checking
the emitted matrix by definitional equality. -/
def Sequence.polynomial (cs : List R) (lift : ℕ →+* R := Nat.castRingHom R) : Sequence R :=
  { (pascal cs.length).map lift with output := Coefficients.entries cs }

theorem Sequence.polynomial_value (cs : List R) (n : ℕ) (lift : ℕ →+* R := Nat.castRingHom R) :
    (polynomial cs lift).value n = Coefficients.eval (n : R) cs := by
  have h : (polynomial cs lift).state n = fun i => (n : R)^i.val := by
    change ((pascal cs.length).map lift).state n = _
    rw [map_state, pascal_state]
    simp; rfl
  rw [value, h, dot_eq]
  exact Coefficients.evaluate cs (n : R)

/-- Exchange initial and output vectors. Using this realization for a
polynomial keeps all its parameters in the initial state, even when the
sequence is inserted as a forcing term in a larger matrix. -/
def Sequence.dual (s : Sequence R) : Sequence R :=
  ⟨s.size, s.matrix.transpose, s.output, s.initial⟩

theorem Sequence.dual_value (s : Sequence R) (n : ℕ) :
    s.dual.value n = s.value n := by
  rw [value, value, dot_eq, dot_eq]
  change dotProduct s.initial ((s.matrix.transpose ^ n).mulVec s.output) =
    dotProduct s.output ((s.matrix ^ n).mulVec s.initial)
  rw [← Matrix.transpose_pow, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]

#qsym_check_axioms Sequence.dual_value

theorem polynomial_eq {n : ℕ} {e : Option R} {cs : List R}
    (h : Coefficients.Represents n e cs) (lift : ℕ →+* R := Nat.castRingHom R) :
    e = some ((Sequence.polynomial cs lift).dual.value n) := by
  rw [Sequence.dual_value, Sequence.polynomial_value cs n lift]
  exact h

#qsym_check_axioms polynomial_eq

/-- A power at the index plus a literal k: the geometric sequence scaled by
its k-th power. -/
theorem geometric_shift_eq (op : Option R → Option ℕ → Option R)
    (hop : ∀ a n, op (some a) (some n) = some (a^n))
    (a b : R) (n k : ℕ) (hb : a^k = b) {v : Option R} (h : v = some a) {e : Option ℕ}
    (he : e = some (n + k)) :
    op v e = some ((Sequence.left b (Sequence.geometric a)).value n) := by
  rw [h, he, hop, Sequence.left_value, Sequence.geometric_value, ← hb, pow_add, mul_comm]

/-- A power at the index less a literal k, past k: the geometric sequence
scaled by an inverse of its k-th power. -/
theorem geometric_delay_eq (op : Option R → Option ℕ → Option R)
    (hop : ∀ a n, op (some a) (some n) = some (a^n))
    (a b : R) (x d k : ℕ) (hk : k ≤ d) (hb : b * a^k = 1) {v : Option R} (h : v = some a)
    {e : Option ℕ} (he : e = some (x + (d - k))) :
    op v e = some ((Sequence.left b (Sequence.geometric a)).value (x + d)) := by
  rw [h, he, hop, Sequence.left_value, Sequence.geometric_value]
  congr 1
  have hd : x + d = (x + (d - k)) + k := by omega
  rw [hd, pow_add a (x + (d - k)) k, mul_comm (a ^ (x + (d - k))) (a ^ k), ← mul_assoc, hb, one_mul]

#qsym_check_axioms geometric_shift_eq
#qsym_check_axioms geometric_delay_eq

/-- The powers of a after a delay of k steps, read from a shift register of
k+1 cells: zero before k, a^(n-k) from k on. -/
def Sequence.delayed (a : R) (k : ℕ) : Sequence R :=
  ⟨k+1, fun i j => if j.val = i.val + 1 then 1 else if i.val = k ∧ j.val = k then a else 0,
    fun i => if i.val = k then 1 else 0, fun i => if i.val = 0 then 1 else 0⟩

theorem Sequence.delayed_state (a : R) (k n : ℕ) (i : Fin (k+1)) :
    (delayed a k).state n i = if k ≤ n + i.val then a^(n + i.val - k) else 0 := by
  induction n generalizing i with
  | zero =>
    rw [state_zero]
    show (if i.val = k then (1 : R) else 0) = _
    have hi := i.isLt
    by_cases h : i.val = k
    · simp [h]
    · have : ¬ k ≤ 0 + i.val := by omega
      rw [if_neg h, if_neg this]
  | succ n ih =>
    rw [state_succ]
    show ∑ j : Fin (k+1), (delayed a k).matrix i j * (delayed a k).state n j = _
    by_cases hk : i.val < k
    · rw [Finset.sum_eq_single (⟨i.val + 1, show i.val + 1 < k + 1 by omega⟩ : Fin (k+1))]
      · show (if i.val + 1 = i.val + 1 then (1 : R) else _) * _ = _
        rw [if_pos rfl, one_mul, ih]
        have e1 : (n + (i.val + 1)) = n + 1 + i.val := by omega
        simp only [e1]
      · intro j _ hj
        show (if j.val = i.val + 1 then (1 : R) else if i.val = k ∧ j.val = k then a else 0) * _ = 0
        have h1 : j.val ≠ i.val + 1 := fun h => hj (Fin.ext h)
        have h2 : ¬ (i.val = k ∧ j.val = k) := fun h => by omega
        simp [h1, h2]
      · intro h; exact absurd (Finset.mem_univ _) h
    · have hik : i.val = k := by have := i.isLt; omega
      rw [Finset.sum_eq_single (⟨k, show k < k + 1 by omega⟩ : Fin (k+1))]
      · show (if k = i.val + 1 then (1 : R) else if i.val = k ∧ k = k then a else 0) * _ = _
        have h1 : k ≠ i.val + 1 := by omega
        rw [if_neg h1, if_pos ⟨hik, rfl⟩, ih]
        have c1 : k ≤ n + k := by omega
        have c2 : k ≤ n + 1 + i.val := by omega
        simp only [c1, c2, if_true]
        rw [hik, show n + 1 + k - k = (n + k - k) + 1 by omega, pow_succ, mul_comm]
      · intro j _ hj
        show (if j.val = i.val + 1 then (1 : R) else if i.val = k ∧ j.val = k then a else 0) * _ = 0
        have h1 : j.val ≠ i.val + 1 := by have : j.val < k + 1 := j.isLt; omega
        have h2 : ¬ (i.val = k ∧ j.val = k) := fun h => hj (Fin.ext h.2)
        simp [h1, h2]
      · intro h; exact absurd (Finset.mem_univ _) h

theorem Sequence.delayed_value (a : R) (k n : ℕ) (h : k ≤ n) : (delayed a k).value n = a^(n-k) := by
  rw [value, dot_eq]
  show ∑ i : Fin (k+1), (delayed a k).output i * (delayed a k).state n i = _
  rw [Finset.sum_eq_single (⟨0, show 0 < k + 1 by omega⟩ : Fin (k+1))]
  · show (if (0 : ℕ) = 0 then (1 : R) else 0) * _ = _
    rw [if_pos rfl, one_mul, delayed_state]
    simp [h]
  · intro j _ hj
    show (if j.val = 0 then (1 : R) else 0) * _ = 0
    have : j.val ≠ 0 := fun h0 => hj (Fin.ext h0)
    simp [this]
  · intro h0; exact absurd (Finset.mem_univ _) h0

/-- A power at the index less a literal k, past k, in any commutative semiring:
the delayed powers. -/
theorem delayed_eq (op : Option R → Option ℕ → Option R)
    (hop : ∀ a n, op (some a) (some n) = some (a^n))
    (a : R) (x d k : ℕ) (hk : k ≤ d) {v : Option R} (h : v = some a)
    {e : Option ℕ} (he : e = some (x + (d - k))) :
    op v e = some ((Sequence.delayed a k).value (x + d)) := by
  rw [h, he, hop, Sequence.delayed_value a k (x + d) (by omega)]
  congr 2; omega

#qsym_check_axioms Sequence.delayed_value
#qsym_check_axioms delayed_eq

end QSym.CFinite
