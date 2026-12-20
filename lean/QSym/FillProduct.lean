import QSym.IndexedStep
import QSym.KernelExit

/-!
A forward loop can write an independent row in place. Its state may also
contain deterministic registers, provided their values at every reachable
prefix can be reconstructed from that prefix. The proof checks the actual
step on both draws, including the domain of the old and new lookups.
-/
noncomputable section
namespace QSym.Distribution.IndependentProduct

/-- At each visited position the new value takes precedence over the seed.
The lookup stays partial outside the allocated length. -/
def fillLookup (n : ℕ) (seed : ℕ → Option Bool) (xs : List Bool) (i : ℕ) : Option Bool :=
  if i < n then xs[i]?.orElse (fun _ => seed i) else none

def fillRow (n : ℕ) (seed : ℕ → Option Bool) (xs : List Bool) : Row :=
  (n, Fin.cases (motive := fun _ : Fin 1 => ℕ → Option Bool) (fillLookup n seed xs) Fin.elim0)

theorem fill_start (n : ℕ) (b : Bool) :
    (fun i => Binding.guardValue (Functions.ltN.apply (some i) (some n)) (some b)) =
    fillLookup n (fun _ => some b) [] := by
  funext i
  by_cases h : i < n <;>
    simp [Binding.guardValue, Function2.apply, Functions.ltN, fillLookup, h]

theorem fill_start_le (m : ℕ) (b : Bool) :
    (fun i => Binding.guardValue (Functions.leN.apply (some i) (some m)) (some b)) =
    fillLookup (m+1) (fun _ => some b) [] := by
  funext i
  by_cases h : i ≤ m <;>
    simp [Binding.guardValue, Function2.apply, Functions.leN, fillLookup, Nat.lt_succ_iff, h]

theorem fill_lookup_done (n : ℕ) (seed : ℕ → Option Bool) (xs : List Bool)
    (h : xs.length = n) : fillLookup n seed xs = fun i => xs[i]? := by
  subst n
  funext i
  by_cases hi : i < xs.length
  · simp [fillLookup, hi, List.getElem?_eq_getElem hi]
  · simp [fillLookup, hi, List.getElem?_eq_none (Nat.le_of_not_gt hi)]

theorem fill_done (n : ℕ) (seed : ℕ → Option Bool) (xs : List Bool)
    (h : xs.length = n) : fillRow n seed xs = row xs := by
  rw [fillRow, fill_lookup_done _ _ _ h, ← h]
  rfl

theorem fill_put (n : ℕ) (seed : ℕ → Option Bool) (xs : List Bool) (h : xs.length < n)
    (v : Bool) (i : ℕ) :
    (if i < n then Value.or
      (some (decide (i = xs.length) && v))
      (Value.and (some !decide (i = xs.length)) (fillLookup n seed xs i))
    else none) = fillLookup n seed (xs ++ [v]) i := by
  rcases lt_trichotomy i xs.length with hi|hi|hi
  · simp [fillLookup, lt_trans hi h, ne_of_lt hi, List.getElem?_append_left hi, Value.and, Value.or]
  · subst i
    cases v <;> simp [fillLookup, h, List.getElem?_append, Value.and, Value.or]
  · by_cases hin : i < n <;> simp [fillLookup, hin, ne_of_gt hi, List.getElem?_eq_none (Nat.le_of_lt hi),
      List.getElem?_eq_none (show (xs ++ [v]).length ≤ i by simp; omega), Value.and, Value.or]

theorem fill_false (n : ℕ) (seed : ℕ → Option Bool) (xs : List Bool) (h : xs.length < n)
    (i : ℕ) :
    (if i < n then Value.and (some !decide (i = xs.length)) (fillLookup n seed xs i)
    else none) = fillLookup n seed (xs ++ [false]) i := by
  simpa only [Bool.and_false, Value.or] using fill_put n seed xs h false i

theorem fill_true (n : ℕ) (seed : ℕ → Option Bool) (xs : List Bool) (h : xs.length < n)
    (i : ℕ) :
    (if i < n then Value.or (some (decide (i = xs.length)))
      (Value.and (some !decide (i = xs.length)) (fillLookup n seed xs i))
    else none) = fillLookup n seed (xs ++ [true]) i := by
  simpa only [Bool.and_true] using fill_put n seed xs h true i

/-!
Separate the transition of a prefix-building loop from its exit. In
particular k can read the completed prefix, fail, or start another loop.
No hypotheses about mass or integrability are needed for the equality.
-/
theorem prefix_bind {α S β γ : Type} (n : ℕ) (d : ℕ → D α)
    (σ : List α → S) (v : List α → γ)
    {F : BinaryWalk.Body S β} {k : γ → Option (D β)}
    (finish : ∀ g (xs : List α), xs.length = n →
      (F g).bind (· (σ xs)) = k (v xs))
    (step : ∀ g (xs : List α), xs.length < n →
      (F g).bind (· (σ xs)) = bind (d xs.length) (fun x => g (σ (xs ++ [x])))) :
    ((Atomic.functionValue (some F)).bind (fun f => (some (σ [])).bind f)) =
      bindValue (independent n d v) (some k) := by
  let rank (xs : List α) := n - xs.length
  let value (xs : List α) := bindValue (extend d v (rank xs) xs) (some k)
  suffices ∀ xs, xs.length ≤ n →
      ((Atomic.functionValue (some F)).bind (fun f => (some (σ xs)).bind f)) = value xs by
    simpa only [value, rank, List.length_nil, Nat.sub_zero, independent] using this [] (by simp)
  refine ranked_kernel F σ rank (fun xs => xs.length ≤ n) value ?_
  intro g xs live recur
  rcases eq_or_lt_of_le live with h|h
  · rw [finish g xs h]
    simp only [value, rank, h, Nat.sub_self, extend]
    rfl
  · have recAt (b : α) : g (σ (xs ++ [b])) =
        bindValue (extend d v (n - xs.length - 1) (xs ++ [b])) (some k) := by
      rw [recur _ (by simp; omega) (by simp [rank]; omega)]
      simp [value, rank, Nat.sub_sub]
    rw [step g xs h]
    unfold value
    rw [show rank xs = n - xs.length - 1 + 1 by unfold rank; omega, extend]
    change _ = (bind _ _).bind (fun e => bind e k)
    rw [Distribution.bind_assoc]
    exact congrArg (bind (d xs.length)) (funext recAt)

theorem fill_bind {S β : Type} (n : ℕ) (p : ℕ → ℝ) (σ : List Bool → S)
    {F : BinaryWalk.Body S β} {k : Row → Option (D β)}
    (finish : ∀ g (xs : List Bool), xs.length = n →
      (F g).bind (· (σ xs)) = k (row xs))
    (step : ∀ g (xs : List Bool), xs.length < n →
      (F g).bind (· (σ xs)) = addValue
        (scaleValue (some (1-p xs.length)) (g (σ (xs ++ [false]))))
        (scaleValue (some (p xs.length)) (g (σ (xs ++ [true]))))) :
    ((Atomic.functionValue (some F)).bind (fun f => (some (σ [])).bind f)) =
      bindValue (independent n (coins p) row) (some k) := by
  exact prefix_bind n (coins p) σ row finish step

section
variable {S : Type} (n : ℕ) (p : ℕ → ℝ) (σ : List Bool → S)
    {F : BinaryWalk.Body S (D Row)}
    (finish : ∀ g (xs : List Bool), xs.length = n →
      (F g).bind (· (σ xs)) = some (.dirac (.dirac (row xs))))
    (step : ∀ g (xs : List Bool), xs.length < n →
      (F g).bind (· (σ xs)) = addValue
        (scaleValue (some (1-p xs.length)) (g (σ (xs ++ [false]))))
        (scaleValue (some (p xs.length)) (g (σ (xs ++ [true])))))

private theorem fill_mass :
    massValue (independent n (coins p) (fun xs => Presentation.dirac (row xs))) = some 1 := by
  refine independent_mass n (coins p) _ ?_
  intro i _
  simp [massValue, coins, two, integrate, Value.add, Value.mul]

include finish step

/-- After one unfolding per remaining coordinate and one final test, all
approximants agree. Thus the ordinary fixed point completes, irrespective
of the fallback kernel for a nonterminating recursion. -/
theorem fill_eq :
    ((Atomic.functionValue (some F)).bind (fun f => (some (σ [])).bind f)) =
      independent n (coins p) (fun xs => Presentation.dirac (row xs)) := by
  rw [← independent_bind n (coins p) row (fun xs => Presentation.dirac (row xs))
    (fun r => some (.dirac (.dirac r))) (by intros; rfl)]
  exact fill_bind n p σ finish step

theorem fill_atomic_raw :
    TotalEq ((Atomic.functionValue (some F)).bind (fun f => (some (σ [])).bind f))
      (withFailure (independent n (coins p) row) 0) := by
  rw [fill_eq n p σ finish step]
  exact independent_mark n (coins p) row

theorem fill_atomic :
    Normalized ((Atomic.functionValue (some F)).bind (fun f => (some (σ [])).bind f))
      (withFailure (independent n (coins p) row) 0) := by
  apply BinaryWalk.normalize (fill_atomic_raw n p σ finish step)
  rw [fill_eq n p σ finish step]
  exact fill_mass n p

end

#qsym_check_axioms prefix_bind
#qsym_check_axioms fill_bind
#qsym_check_axioms fill_start
#qsym_check_axioms fill_start_le
#qsym_check_axioms fill_done
#qsym_check_axioms fill_put
#qsym_check_axioms fill_false
#qsym_check_axioms fill_true
#qsym_check_axioms fill_atomic_raw
#qsym_check_axioms fill_atomic

end QSym.Distribution.IndependentProduct
