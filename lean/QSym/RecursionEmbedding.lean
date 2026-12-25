import QSym.Recursion
import QSym.Summation
import QSym.AffineRecurrence

/-! A recursion with values in ℕ or ℤ by the one on its values in ℝ: where the
unfolding of the latter is, at the embedded values of any function, the embedded
unfolding of the former, its solution is the embedded one. -/
namespace QSym.Recursion.Embedding
variable {α R : Type}

section
variable [CommSemiring R] (φ : R →+* ℝ)

theorem add {op : Option R → Option R → Option R} (ho : op = Value.add) {a b : Option R} {a' b' : Option ℝ}
    (ha : a' = a.map φ) (hb : b' = b.map φ) : Value.add a' b' = (op a b).map φ := by
  subst ho ha hb; cases a <;> cases b <;> simp [Value.add]

theorem mul {op : Option R → Option R → Option R} (ho : op = Value.mul) {a b : Option R} {a' b' : Option ℝ}
    (ha : a' = a.map φ) (hb : b' = b.map φ) : Value.mul a' b' = (op a b).map φ := by
  subst ho ha hb; cases a <;> cases b <;> simp [Value.mul]

theorem mask (p : Option Bool) {a : Option R} {a' : Option ℝ} (ha : a' = a.map φ) : Value.mask p a' = (Value.mask p a).map φ := by
  subst ha; rcases p with _ | _ | _ <;> simp [Value.mask]

theorem pow (n : ℕ) {a : Option R} {a' : Option ℝ} (ha : a' = a.map φ) : a'.map (fun v => v^n) = (a.map (fun v => v^n)).map φ := by
  subst ha; cases a <;> simp

theorem tests (p : Option Bool) {a b : Option R} {a' b' : Option ℝ} (ha : a' = a.map φ) (hb : b' = b.map φ) :
    Binding.conditionalValue p a' b' = (Binding.conditionalValue p a b).map φ := by
  subst ha hb; rcases p with _ | _ | _ <;> rfl

theorem call (g : α → Option R) (x : Option α) : (some fun y => (g y).map φ).bind (fun h => x.bind h) = ((some g).bind (fun h => x.bind h)).map φ := by
  cases x <;> rfl

theorem range {f : ℕ → Option R} {f' : ℕ → Option ℝ} (h : ∀ i, f' i = (f i).map φ) (n : Option ℕ) :
    Summation.rangeValue (some f') n = (Summation.rangeValue (some f) n).map φ := by
  rcases n with _ | n
  · rfl
  obtain rfl : f' = fun i => (f i).map φ := funext h
  show Summation.finite (Finset.range n) _ = (Summation.finite (Finset.range n) f).map φ
  by_cases all : ∀ i ∈ Finset.range n, (f i).isSome
  · rw [Summation.finite, Summation.finite, if_pos all, if_pos (fun i hi => by have := all i hi; cases e : f i <;> simp_all)]
    refine congrArg some ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have := all i hi
    cases e : f i with
    | none => rw [e] at this; exact absurd this (by simp)
    | some v => rfl
  · rw [Summation.finite, Summation.finite, if_neg all, if_neg (fun a => all fun i hi => by have := a i hi; cases e : f i <;> simp_all)]
    rfl

theorem below [TopologicalSpace R] [T2Space R] {w : R → ℝ} (hw : w 0 = 0) {f : ℕ → Option R} {f' : ℕ → Option ℝ} (h : ∀ i, f' i = (f i).map φ) (n : Option ℕ) :
    Summation.value norm (some fun i => Value.mask (Functions.ltN.apply (some i) n) (f' i)) =
      (Summation.value w (some fun i => Value.mask (Functions.ltN.apply (some i) n) (f i))).map φ := by
  rw [Summation.range_convert norm norm_zero, Summation.range_convert w hw]; exact range φ h n

theorem upto [TopologicalSpace R] [T2Space R] {w : R → ℝ} (hw : w 0 = 0) {f : ℕ → Option R} {f' : ℕ → Option ℝ} (h : ∀ i, f' i = (f i).map φ) (n : Option ℕ) :
    Summation.value norm (some fun i => Value.mask (Functions.leN.apply (some i) n) (f' i)) =
      (Summation.value w (some fun i => Value.mask (Functions.leN.apply (some i) n) (f i))).map φ := by
  rw [Summation.range_convert_le norm norm_zero, Summation.range_convert_le w hw]; exact range φ h _

end

theorem natural (x : Option ℕ) : Functions.castQR.apply (Functions.castZQ.apply (Functions.castNZ.apply x)) = x.map (Nat.castRingHom ℝ) := by
  cases x <;> simp [Function1.apply, Functions.castQR, Functions.castZQ, Functions.castNZ]

theorem integer (x : Option ℤ) : Functions.castQR.apply (Functions.castZQ.apply x) = x.map (Int.castRingHom ℝ) := by
  cases x <;> simp [Function1.apply, Functions.castQR, Functions.castZQ]

/-- A finite sum of naturals or integers by that of the embedded terms. -/
theorem range_natural (f : ℕ → Option ℕ) (n : Option ℕ) : Summation.rangeValue (some f) n =
    Functions.floorN.apply (Summation.rangeValue (some fun i => Functions.castQR.apply (Functions.castZQ.apply (Functions.castNZ.apply (f i)))) n) := by
  rw [range (Nat.castRingHom ℝ) (f := f) (fun i => natural (f i)) n]
  cases Summation.rangeValue (some f) n <;> simp [Function1.apply, Functions.floorN]
theorem range_integer (f : ℕ → Option ℤ) (n : Option ℕ) : Summation.rangeValue (some f) n =
    Functions.floorR.apply (Summation.rangeValue (some fun i => Functions.castQR.apply (Functions.castZQ.apply (f i))) n) := by
  rw [range (Int.castRingHom ℝ) (f := f) (fun i => integer (f i)) n]
  cases Summation.rangeValue (some f) n <;> simp [Function1.apply, Functions.floorR]

theorem solution {φ : R → ℝ} (hφ : Function.Injective φ) {back : Option ℝ → Option R} (hb : ∀ v : Option R, back (v.map φ) = v)
    {F : (α → Option ℝ) → Option (α → Option ℝ)} {G : (α → Option R) → Option (α → Option R)} {V : α → Option ℝ}
    (h : ∀ k, F (fun x => (k x).map φ) = (G k).map (fun H x => (H x).map φ)) (s : fixedValue (some F) = some V) :
    fixedValue (some G) = some (fun x => back (V x)) := by
  rw [fixed_map φ hφ F G h] at s
  cases e : fixedValue (some G) with
  | none => rw [e] at s; exact Option.noConfusion s
  | some v =>
    rw [e] at s
    obtain rfl := Option.some.inj s
    exact congrArg some (funext fun x => (hb (v x)).symm)

theorem natural_solution {F : (α → Option ℝ) → Option (α → Option ℝ)} {G : (α → Option ℕ) → Option (α → Option ℕ)} {V : α → Option ℝ}
    (h : ∀ k, F (fun x => (k x).map (Nat.castRingHom ℝ)) = (G k).map (fun H x => (H x).map (Nat.castRingHom ℝ))) (s : fixedValue (some F) = some V) :
    fixedValue (some G) = some (fun x => Functions.floorN.apply (V x)) :=
  solution (fun a b e => Nat.cast_injective (R := ℝ) e) (back := Functions.floorN.apply)
    (fun v => by cases v <;> simp [Function1.apply, Functions.floorN]) h s

theorem integer_solution {F : (α → Option ℝ) → Option (α → Option ℝ)} {G : (α → Option ℤ) → Option (α → Option ℤ)} {V : α → Option ℝ}
    (h : ∀ k, F (fun x => (k x).map (Int.castRingHom ℝ)) = (G k).map (fun H x => (H x).map (Int.castRingHom ℝ))) (s : fixedValue (some F) = some V) :
    fixedValue (some G) = some (fun x => Functions.floorR.apply (V x)) :=
  solution (fun a b e => Int.cast_injective (α := ℝ) e) (back := Functions.floorR.apply)
    (fun v => by cases v <;> simp [Function1.apply, Functions.floorR]) h s

end QSym.Recursion.Embedding
