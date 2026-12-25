import QSym.RecursionMoving

/-! A recursion on the naturals whose rows are a combination of the two values
before, f(n+2) = (r(n+1)+s(n))·f(n+1)-s(n)·r(n)·f(n): what f(n+1) exceeds
r(n)·f(n) by is a product of the factors s, and f a recursion of first order. -/
namespace QSym.Recursion.Reduced
open Value

/-- The rows of the products of the first factors `s`. -/
noncomputable def products (one : Option ℝ) (s : ℕ → Option ℝ) : (ℕ → Option ℝ) → Option (ℕ → Option ℝ) :=
  fun h => some fun m => add (mask (Value.not (Functions.nonzeroN.apply (some m))) one)
    (mask (Functions.nonzeroN.apply (some m)) (mul ((Functions.subN.apply (some m) (some 1)).bind h) ((Functions.subN.apply (some m) (some 1)).bind s)))

/-- The rows of the recursion of first order. -/
noncomputable def rows (A U : Option ℝ) (r : ℕ → Option ℝ) (t : Option (ℕ → Option ℝ)) : (ℕ → Option ℝ) → Option (ℕ → Option ℝ) :=
  fun h => some fun m => add (mask (Value.not (Functions.nonzeroN.apply (some m))) A)
    (mask (Functions.nonzeroN.apply (some m)) (add (mul ((Functions.subN.apply (some m) (some 1)).bind r) ((Functions.subN.apply (some m) (some 1)).bind h))
      (mul U (t.bind (fun t => (Functions.subN.apply (some m) (some 1)).bind t)))))

private theorem one_less (m : ℕ) : Functions.subN.apply (some (m+1)) (some 1) = some m := by simp [Function2.apply, Functions.subN]
private theorem more (m k : ℕ) : Functions.addN.apply (some m) (some k) = some (m+k) := by simp [Function2.apply, Functions.addN]
private theorem test_zero : Functions.nonzeroN.apply (some 0) = some false := by simp [Function1.apply, Functions.nonzeroN]
private theorem test_succ (m : ℕ) : Functions.nonzeroN.apply (some (m+1)) = some true := by simp [Function1.apply, Functions.nonzeroN]

/-- Rows that give a number at zero and take the value before to the next one. -/
private theorem forward (G : (ℕ → Option ℝ) → ℕ → Option ℝ) {F : (ℕ → Option ℝ) → Option (ℕ → Option ℝ)} (hF : ∀ g, F g = some (G g)) (a : ℝ) (step : ℕ → ℝ → ℝ)
    (zero : ∀ g, G g 0 = some a) (succ : ∀ g n, G g (n+1) = (g n).map (step n)) :
    fixedValue (some F) = some (fun n => some (Nat.rec a step n)) := by
  refine fixed_measured id F G hF ?_ _ ?_
  · intro n g g' h
    cases n with
    | zero => rw [zero, zero]
    | succ n => rw [succ, succ, h n (Nat.lt_succ_self n)]
  · intro n
    cases n with
    | zero => rw [zero]; rfl
    | succ n => rw [succ]; rfl

theorem solution {F : (ℕ → Option ℝ) → Option (ℕ → Option ℝ)} {G : (ℕ → Option ℝ) → ℕ → Option ℝ} (hF : ∀ g, F g = some (G g))
    {A B I M : Option ℝ} {i j : Option ℕ} {r s : ℕ → Option ℝ}
    (hA : Binding.definedValue A = some true) (hB : Binding.definedValue B = some true) (hI : I = some 1) (hM : M = some (-1)) (hi : i = some 1) (hj : j = some 2)
    (hr : ∀ n, Binding.definedValue (r n) = some true) (hs : ∀ n, Binding.definedValue (s n) = some true)
    (start : ∀ g, G g 0 = A) (first : ∀ g, G g 1 = B)
    (next : ∀ g n, (Functions.addN.apply (some n) j).bind (G g) =
      add (mul (add ((Functions.addN.apply (some n) i).bind r) (s n)) ((Functions.addN.apply (some n) i).bind g)) (mul (mul M (mul (s n) (r n))) (g n))) :
    fixedValue (some F) = fixedValue (some (rows A (add B (mul M (mul (r 0) A))) r (fixedValue (some (products I s))))) := by
  subst hI hM hi hj
  obtain ⟨a, rfl⟩ := Option.isSome_iff_exists.mp (Option.some.inj hA)
  obtain ⟨b, rfl⟩ := Option.isSome_iff_exists.mp (Option.some.inj hB)
  choose R hR using fun n => Option.isSome_iff_exists.mp (Option.some.inj (hr n))
  choose S hS using fun n => Option.isSome_iff_exists.mp (Option.some.inj (hs n))
  have p := forward (fun h m => add (mask (Value.not (Functions.nonzeroN.apply (some m))) (some 1))
    (mask (Functions.nonzeroN.apply (some m)) (mul ((Functions.subN.apply (some m) (some 1)).bind h) ((Functions.subN.apply (some m) (some 1)).bind s))))
    (F := products (some 1) s) (fun _ => rfl) 1 (fun n t => t * S n)
    (fun g => by simp only [test_zero, Value.not]; simp [Value.mask, Value.add])
    (fun g n => by
      simp only [test_succ, one_less, Value.not]
      show add (some 0) (mul (g n) (s n)) = _
      rw [Value.add_zero_left, hS]; cases g n <;> rfl)
  let T : ℕ → ℝ := fun n => Nat.rec 1 (fun n t => t * S n) n
  let u : ℝ := b + -1 * (R 0 * a)
  have hu : add (some b) (mul (some (-1)) (mul (r 0) (some a))) = some u := by rw [hR]; rfl
  rw [p, hu]
  have q := forward (fun h m => add (mask (Value.not (Functions.nonzeroN.apply (some m))) (some a))
    (mask (Functions.nonzeroN.apply (some m)) (add (mul ((Functions.subN.apply (some m) (some 1)).bind r) ((Functions.subN.apply (some m) (some 1)).bind h))
      (mul (some u) ((some fun n => some (T n)).bind (fun t => (Functions.subN.apply (some m) (some 1)).bind t))))))
    (F := rows (some a) (some u) r (some fun n => some (T n))) (fun _ => rfl) a (fun n h => R n * h + u * T n)
    (fun g => by simp only [test_zero, Value.not]; simp [Value.mask, Value.add])
    (fun g n => by
      simp only [test_succ, one_less, Value.not]
      show add (some 0) (add (mul (r n) (g n)) (some (u * T n))) = _
      rw [Value.add_zero_left, hR]; cases g n <;> rfl)
  refine Eq.trans ?_ q.symm
  let H : ℕ → ℝ := fun n => Nat.rec a (fun n h => R n * h + u * T n) n
  show fixedValue (some F) = some (fun n => some (H n))
  have next : ∀ g n, G g (n+2) = add (mul (some (R (n+1) + S n)) (g (n+1))) (mul (some (-1 * (S n * R n))) (g n)) := fun g n => by
    have h := next g n
    rw [more, more] at h
    refine h.trans ?_
    show add (mul (add (r (n+1)) (s n)) (g (n+1))) (mul (mul (some (-1)) (mul (s n) (r n))) (g n)) = _
    rw [hR, hR, hS]; rfl
  refine fixed_measured id F G hF ?_ _ ?_
  · intro n g g' h
    match n with
    | 0 => rw [start, start]
    | 1 => rw [first, first]
    | n+2 => rw [next, next, h (n+1) (by show n+1 < n+2; omega), h n (by show n < n+2; omega)]
  · intro n
    match n with
    | 0 => rw [start]; rfl
    | 1 =>
      rw [first]
      show some (R 0 * a + (b + -1 * (R 0 * a)) * 1) = some b
      exact congrArg some (by ring)
    | n+2 =>
      rw [next]
      show some (R (n+1) * (R n * H n + u * T n) + u * (T n * S n)) = some ((R (n+1) + S n) * (R n * H n + u * T n) + -1 * (S n * R n) * H n)
      exact congrArg some (by ring)

end QSym.Recursion.Reduced
