import QSym.DistributionRange
import QSym.Collected
import QSym.Statistics
import QSym.KnownValue

/-! A uniform finite choice with an explicitly checked size.
Zero size selects the failure marker. The continuation is tested only
at the points of the choice, and the range remains a presentation. -/
noncomputable section
namespace QSym.Distribution.IndexedUniform
open Finset

variable {α β : Type}

def rows (n : ℕ) (x : ℕ → α) : Option (D α) :=
  rangeValue (some n) (some fun i => some (.scale (n : ℝ)⁻¹ (.dirac (x i))))

def marked (n : ℕ) (x : ℕ → α) : Option (D (D α)) :=
  if n = 0 then some (.dirac .zero) else rows n (fun i => .dirac (x i))

def failure (n : ℕ) : ℝ := if n = 0 then 1 else 0

private theorem test (n : ℕ) (x : ℕ → α) (f : α → ℝ) :
    ((rows n x).bind fun d => integrate d (fun y => some (f y))) =
    some ((n : ℝ)⁻¹ * ∑ i ∈ range n, f (x i)) := by
  unfold rows
  change ((rangeRows _ n).bind fun d => integrate d (fun y => some (f y))) = _
  rw [pair_range]
  simp [Summation.finite, integrate, Value.mul, mul_sum]

private theorem total {n : ℕ} (h : n ≠ 0) (x : ℕ → α) : massValue (rows n x) = some 1 := by
  have nz : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h
  simpa [nz] using test n x (fun _ => 1)

private theorem sample (n : ℕ) (x : ℕ → α) (g : α → Option (D β)) :
    bindValue (rows n x) (some g) =
      rangeRows (fun i => scaleValue (some (n : ℝ)⁻¹) (g (x i))) n := by
  unfold rows
  rw [bind_rangeValue _ _ _ (fun _ => some g) (fun _ => rfl)]
  rfl

theorem report (n : ℕ) (x : ℕ → α) :
    Normalized (marked n x) (withFailure (rows n x) (failure n)) := by
  by_cases h : n = 0
  · subst n
    refine ⟨1, one_pos, rfl, fun f => ?_⟩
    simp [marked, rows, rangeValue, rangeRows, failure, withFailure, zeroValue,
      bindValue, bind, addValue, scaleValue, integrate, Value.add, Value.mul]
  simp only [marked, failure, if_neg h]
  refine ⟨1, one_pos, total h _, fun f => ?_⟩
  rw [withFailure, sample, integrate_addValue, integrate_scaleValue]
  change Value.mul (some (1 : ℝ)⁻¹) _ =
    Value.add (((rows n (fun i => Presentation.dirac (x i))).bind
      (fun d => integrate d (fun y => some (f y))))) (some (0 * f .zero))
  rw [inv_one, Value.mul_one_left, zero_mul, Value.add_zero_right]

private theorem project {n : ℕ} (h : n ≠ 0) (x : ℕ → α) :
    bindValue (marked n x) (some some) = rows n x := by
  rw [marked, if_neg h, sample]
  rfl

theorem share (n : ℕ) (x : ℕ → α) :
    FailureShare (marked n x) (bindValue (marked n x) (some some)) (failure n) := by
  by_cases h : n = 0
  · subst n
    exact ⟨1, 0, rfl, rfl, le_rfl, zero_le_one, by norm_num [failure]⟩
  rw [project h, marked, if_neg h]
  exact ⟨1, 1, total h _, total h _, zero_le_one, le_rfl, by simp [failure, h]⟩

/-- A successful marker is unwrapped and mapped. A failed marker is
    preserved without evaluating the map. -/
def draw (ok : Option Bool) (length : Option ℕ) (weight : Option ℝ)
    (point : ℕ → Option α) (image : α → Option β) : Option (D (D β)) :=
  bindValue (Binding.conditionalValue ok
    (rangeValue length (some fun i => scaleValue weight (diracValue (diracValue (point i)))))
    (diracValue zeroValue))
    (some fun d => Binding.conditionalValue (Value.not (Value.nonzero (massValue (some d))))
      (diracValue zeroValue)
      (bindValue (some d) (some fun y => diracValue (diracValue (image y)))))

private theorem draw_core {n : ℕ} {ok : Option Bool} {weight : Option ℝ}
    {p : ℕ → Option α} {g : α → Option β} {x : ℕ → α} {y : ℕ → β}
    (test : ok = some (decide (n ≠ 0))) (hw : n ≠ 0 → weight = some (n : ℝ)⁻¹)
    (hx : ∀ k, p k = some (x k)) (hy : ∀ k, g (x k) = some (y k)) :
    draw ok (some n) weight p g = marked n y := by
  unfold draw marked
  rw [test]
  by_cases h : n = 0
  · subst n
    simp [Binding.conditionalValue, Value.not, Value.nonzero, massValue, integrate,
      diracValue, zeroValue, bindValue, bind]
  rw [if_neg h, hw h]
  simp only [h, ne_eq, not_false_eq_true, decide_true, Binding.conditionalValue,
    Option.bind_some, Option.bind_eq_bind, if_true, hx]
  change bindValue (rows n (fun i => Presentation.dirac (x i))) (some _) = _
  rw [sample]
  unfold rows
  change rangeRows _ n = rangeRows _ n
  apply congrArg (fun k => rangeRows k n)
  funext i
  simp [massValue, integrate, Value.nonzero, Value.not, bindValue, bind, hy, diracValue, scaleValue]

/-- Endpoints can be signed. Clip the width at zero before the conversion
    to a natural count and justify the reciprocal only in the live branch. -/
def size (s : Option ℤ) :=
  Functions.maxR.apply (some ((0 : ℤ) : ℝ)) (Functions.castQR.apply (Functions.castZQ.apply s))

private theorem size_eq {s : Option ℤ} {w : ℤ} (h : s = some w) :
    size s = some (w.toNat : ℝ) := by
  simp [h, size, Functions.maxR, Functions.castQR, Functions.castZQ, Function1.apply, Function2.apply]
  exact_mod_cast (max_comm 0 w).trans (Int.toNat_eq_max w).symm

private theorem count_eq (n : ℕ) : Functions.floorN.apply (some (n : ℝ)) = some n := by
  simp [Functions.floorN, Function1.apply]

def reciprocal (s : Option ℕ) := Functions.castQR.apply
  (Functions.invQ.apply (Functions.castZQ.apply (Functions.castNZ.apply s)))

private theorem reciprocal_ok {n : ℕ} (h : n ≠ 0) :
    reciprocal (some n) = some (n : ℝ)⁻¹ := by
  simp [reciprocal, Functions.castQR, Functions.castZQ, Functions.castNZ, Function1.apply,
    Functions.invQ, h]

theorem clipped {s : Option ℤ} {w : ℤ} (h : s = some w)
    {p : ℕ → Option α} {g : α → Option β} {x : ℕ → α} {y : ℕ → β}
    (hx : ∀ k, p k = some (x k)) (hy : ∀ k, g (x k) = some (y k)) :
    draw (Value.nonzero (size s)) (Functions.floorN.apply (size s)) (Value.inv (size s)) p g =
      marked w.toNat y := by
  rw [size_eq h, count_eq]
  generalize w.toNat = n
  exact draw_core (by simp [Value.nonzero])
    (fun nz => by simp [Value.inv, nz]) hx hy

theorem natural {s : Option ℕ} {n : ℕ} (h : s = some n)
    {p : ℕ → Option α} {g : α → Option β} {x : ℕ → α} {y : ℕ → β}
    (hx : ∀ k, p k = some (x k)) (hy : ∀ k, g (x k) = some (y k)) :
    draw (Functions.nonzeroN.apply s) s (reciprocal s) p g = marked n y := by
  subst s
  exact draw_core (by simp [Functions.nonzeroN, Function1.apply]) reciprocal_ok hx hy

/-- A range can start at any integer, including a translated natural. -/
def Start (f : ℕ → Option ℤ) (a : ℤ) : Prop := ∀ i : ℕ, f i = some (a + i)
def Line (g : ℤ → Option ℤ) (b d : ℤ) : Prop := ∀ z, g z = some (b + d * z)

variable {f : ℕ → Option ℤ} {a b c d : ℤ} {g g' : ℤ → Option ℤ}

theorem Start.index : Start (fun i => Functions.castNZ.apply (some i)) 0 := by
  intro i
  simp [Functions.castNZ, Function1.apply]

theorem Start.natLeft {s : Option ℕ} {m : ℕ} (h : s = some m) :
    Start (fun i => Functions.castNZ.apply (Functions.addN.apply s (some i))) m := by
  intro i
  simp [h, Functions.castNZ, Functions.addN, Function1.apply, Function2.apply]

theorem Start.natRight {s : Option ℕ} {m : ℕ} (h : s = some m) :
    Start (fun i => Functions.castNZ.apply (Functions.addN.apply (some i) s)) m := by
  intro i
  simp [h, Functions.castNZ, Functions.addN, Function1.apply, Function2.apply, add_comm]

theorem Start.left {s : Option ℤ} (h : s = some a) (hf : Start f b) :
    Start (fun i => Functions.addZ.apply s (f i)) (a+b) := by
  intro i
  simp [h, hf i, Functions.addZ, Function2.apply, add_assoc]

theorem Start.right {s : Option ℤ} (hf : Start f b) (h : s = some a) :
    Start (fun i => Functions.addZ.apply (f i) s) (b+a) := by
  intro i
  simp [h, hf i, Functions.addZ, Function2.apply, add_assoc, add_comm, add_left_comm]

theorem Line.identity : Line some 0 1 := fun i => by simp

theorem Line.constant {s : Option ℤ} (h : s = some a) : Line (fun _ => s) a 0 :=
  fun _ => by simp [h]

theorem Line.add {e : ℤ} (h : Line g a b) (k : Line g' c e) :
    Line (fun z => Functions.addZ.apply (g z) (g' z)) (a+c) (b+e) := by
  intro z
  simp [h z, k z, Functions.addZ, Function2.apply]
  ring

theorem Line.left {s : Option ℤ} (h : s = some a) (k : Line g b d) :
    Line (fun z => Functions.mulZ.apply s (g z)) (a*b) (a*d) := by
  intro z
  simp [h, k z, Functions.mulZ, Function2.apply, mul_add, mul_assoc]

theorem Line.right {s : Option ℤ} (h : Line g b d) (k : s = some a) :
    Line (fun z => Functions.mulZ.apply (g z) s) (b*a) (d*a) := by
  intro z
  simp [h z, k, Functions.mulZ, Function2.apply, add_mul, mul_add, mul_assoc, mul_comm, mul_left_comm]

def point (a b d : ℤ) (i : ℕ) := b + d * (a + i)

theorem Line.image (h : Line g b d) (a : ℤ) : ∀ i : ℕ, g (a + i) = some (point a b d i) :=
  fun i => h (a + i)

def average (n : ℕ) (a b d : ℤ) : ℝ := b + d * ((a : ℝ) + (n - 1 : ℝ) / 2)

theorem mean (n : ℕ) (a b d : ℤ) (h : failure n = 0) :
    ConditionalMean (bindValue (marked n (point a b d)) (some some))
      (fun z => (z : ℝ)) (average n a b d) := by
  have hn : n ≠ 0 := by intro hz; simp [failure, hz] at h
  rw [project hn]
  refine ⟨1, one_pos, total hn _, ?_⟩
  rw [test, one_mul]
  let F := fun i : ℕ => (point a b d i : ℝ)
  have paired : (∑ i ∈ range n, F i) + ∑ i ∈ range n, F i = n * (2 * average n a b d) := by
    conv_lhs => rhs; rw [← sum_range_reflect F]
    rw [← sum_add_distrib, ← card_range n, ← nsmul_eq_mul, ← sum_const, card_range]
    apply sum_congr rfl
    intro i hi
    have h1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
    have h2 : i ≤ n - 1 := Nat.le_sub_one_of_lt (mem_range.mp hi)
    simp only [F, point, average, card_range]
    push_cast [Nat.cast_sub h2, Nat.cast_sub h1]
    ring
  have nz : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  apply congrArg some
  apply mul_left_cancel₀ nz
  rw [← mul_assoc, mul_inv_cancel₀ nz, one_mul]
  change (∑ i ∈ range n, F i) = _
  linarith

theorem clippedLine {s : Option ℤ} {w : ℤ} (h : s = some w)
    (hx : Start f a) (hy : Line g b d) :
    draw (Value.nonzero (size s)) (Functions.floorN.apply (size s)) (Value.inv (size s)) f g =
      marked w.toNat (point a b d) :=
  clipped h (x := fun i => a + i) (y := point a b d) hx (hy.image a)

theorem naturalLine {s : Option ℕ} {n : ℕ} (h : s = some n)
    (hx : Start f a) (hy : Line g b d) :
    draw (Functions.nonzeroN.apply s) s (reciprocal s) f g =
      marked n (point a b d) :=
  natural h (x := fun i => a + i) (y := point a b d) hx (hy.image a)

/- Keep the cast proof independent of the simplification of the mean.
    Only use the signed width in place of its clipped count on success. -/
variable {A B D' W m : ℝ}

theorem asReal (a : ℤ) : (a : ℝ) = a := rfl

theorem plus (ha : (a : ℝ) = A) (hb : (b : ℝ) = B) :
    ((a + b : ℤ) : ℝ) = A + B := by rw [Int.cast_add, ha, hb]

theorem times (ha : (a : ℝ) = A) (hb : (b : ℝ) = B) :
    ((a * b : ℤ) : ℝ) = A * B := by rw [Int.cast_mul, ha, hb]

def Active (n : ℕ) (w : ℝ) : Prop := n ≠ 0 → (n : ℝ) = w

theorem activeInt {s : ℤ} (h : (s : ℝ) = W) : Active s.toNat W := by
  intro hs
  rw [← h, ← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]

theorem activeNat (n : ℕ) : Active n n := fun _ => rfl

theorem compact {n : ℕ} (hn : Active n W) (ha : (a : ℝ) = A) (hb : (b : ℝ) = B)
    (hd : (d : ℝ) = D') (he : B + D' * (A + (W - 1) / 2) = m)
    (h : failure n = 0) :
    ConditionalMean (bindValue (marked n (point a b d)) (some some))
      (fun z => (z : ℝ)) m := by
  have nz : n ≠ 0 := by intro hz; simp [failure, hz] at h
  rw [← he, ← ha, ← hb, ← hd, ← hn nz]
  exact mean n a b d h

/- Compare the checked input and its continuation separately. Exposing the
    arguments avoids reducing the whole bind to check either equality. -/
open QSym.Readable
private abbrev Z := Binding.Ty.scalar .integer
private abbrev DZ := Binding.Ty.distribution Z
private abbrev Atom := Binding.Expr [Z,DZ] Z

noncomputable def finish (g : Atom) : Binding.Expr [] (.arrow DZ (.distribution DZ)) :=
  lam DZ fun x => choose (negated (unary (.scalar .bool) (massD (useVar x)) Value.nonzero))
    (δ (zeroD Z))
    (bindD (useVar x) (lam Z fun _ => δ (δ g)))

theorem evaluate (ξ : Env) (ρ : Binding.Env []) (u : Binding.Expr [] (.distribution DZ)) (t : Atom)
    {ok : Option Bool} {n : Option ℕ} {w : Option ℝ}
    {p : ℕ → Option ℤ} {g : ℤ → Option ℤ}
    {outp : Option (D (D ℤ))} (h : draw ok n w p g = outp)
    (hk : ∀ (v : D ℤ) (z : ℤ), t.evalDirect ξ (Binding.Env.cons (a := Z) (some z) (Binding.Env.cons (a := DZ) (some v) ρ)) = g z)
    (hu : u.evalDirect ξ ρ = Binding.conditionalValue ok
      (rangeValue n (some fun i => scaleValue w (diracValue (diracValue (p i)))))
      (diracValue zeroValue))
    : (bindD u (finish t)).evalDirect ξ ρ = outp := by
  change bindValue (u.evalDirect ξ ρ) ((finish t).evalDirect ξ ρ) = outp
  rw [hu]
  unfold draw at h
  refine Eq.trans ?_ h
  apply congrArg (bindValue _)
  apply congrArg some
  funext v
  apply congrArg (Binding.conditionalValue _ _)
  apply congrArg (bindValue _)
  apply congrArg some
  funext z
  exact congrArg diracValue (congrArg diracValue (hk v z))

/- A direct return can retain the guard or eliminate it after proving
   that the size is positive. These forms have no continuation. -/
def strip (n : Option ℕ) (w : Option ℝ) (p : ℕ → Option ℤ) :=
  rangeValue n (some fun i => scaleValue w (diracValue (diracValue (p i))))

def select (c : Option Bool) (n : Option ℕ) (w : Option ℝ) (p : ℕ → Option ℤ) :=
  Binding.conditionalValue c (strip n w p) (diracValue zeroValue)

private theorem strip_eq {n : ℕ} {w : Option ℝ} (hn : 0 < n) (hw : w = some (n : ℝ)⁻¹)
    (hx : Start f a) : strip (some n) w f = marked n (point a 0 1) := by
  rw [marked, if_neg hn.ne', hw]
  unfold strip rows
  apply congrArg (rangeValue _)
  apply congrArg some
  funext i
  simp only [hx i, point, one_mul, zero_add]
  rfl

private theorem select_eq {n : ℕ} {ok : Option Bool} {weight : Option ℝ}
    (test : ok = some (decide (n ≠ 0))) (hw : n ≠ 0 → weight = some (n : ℝ)⁻¹)
    (hx : Start f a) : select ok (some n) weight f = marked n (point a 0 1) := by
  by_cases h : n = 0
  · subst n
    simp [select, test, Binding.conditionalValue, marked, diracValue, zeroValue]
  simp only [select, test, ne_eq, h, not_false_eq_true, decide_true, Binding.conditionalValue,
    Option.bind_some]
  exact strip_eq (Nat.pos_of_ne_zero h) (hw h) hx

theorem selectInt {s : Option ℤ} {w : ℤ} (h : s = some w) (hx : Start f a) :
    select (Value.nonzero (size s)) (Functions.floorN.apply (size s)) (Value.inv (size s)) f =
      marked w.toNat (point a 0 1) := by
  rw [size_eq h, count_eq]
  generalize w.toNat = n
  exact select_eq (by simp [Value.nonzero]) (fun nz => by simp [Value.inv, nz]) hx

theorem selectNat {s : Option ℕ} {n : ℕ} (h : s = some n) (hx : Start f a) :
    select (Functions.nonzeroN.apply s) s (reciprocal s) f = marked n (point a 0 1) := by
  subst s
  exact select_eq (by simp [Functions.nonzeroN, Function1.apply]) reciprocal_ok hx

theorem plain {s : Option ℕ} {n : ℕ} (h : s = some n) (hx : Start f a) (hn : 0 < n) :
    strip s (reciprocal s) f = marked n (point a 0 1) := by
  subst s
  exact strip_eq hn (reciprocal_ok hn.ne') hx

theorem certain (n : ℕ) (x : ℕ → α) (hn : 0 < n) :
    Normalized (marked n x) (withFailure (rows n x) 0) := by
  simpa [failure, hn.ne'] using report n x

theorem live (n : ℕ) (hn : 0 < n) : failure n = 0 := by simp [failure, hn.ne']

theorem activeSum (n k : ℕ) : Active (n + k) (((n : ℤ) : ℝ) + ((k : ℤ) : ℝ)) :=
  fun _ => by simp

theorem posLeft {m n : ℕ} (h : 0 < m) : 0 < m + n := by omega
theorem posRight {m n : ℕ} (h : 0 < n) : 0 < m + n := by omega

/-- An affine image may already have been pushed into the range. The
    scalar evaluator proves the point formula for every index. -/
theorem expanded (b d : ℤ) {s : Option ℕ} {n : ℕ} (h : s = some n) (hn : 0 < n)
    {p : ℕ → Option ℤ} (hx : ∀ i : ℕ, p i = some (b + d * (i : ℤ))) :
    strip s (reciprocal s) p = marked n (point 0 b d) := by
  subst s
  rw [marked, if_neg hn.ne', reciprocal_ok hn.ne']
  unfold strip rows
  apply congrArg (rangeValue _)
  apply congrArg some
  funext i
  simp only [hx i, point, zero_add]
  rfl

end QSym.Distribution.IndexedUniform
