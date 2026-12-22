import QSym.RecursionKept
import QSym.RecursionPascal

/-! A recursion on two counters that both fall by one in its calls keeps their
difference: along the states where the second exceeds the first by b, and along
those where the first exceeds the second by b, it is a recursion on the lesser
of the two. -/

namespace QSym.Recursion
variable {β : Type}

/-- A family of functions at the difference of two naturals and the lesser. -/
noncomputable def along (H : ℕ → Option (ℕ → Option β)) (X Y : Option ℕ) : Option β :=
  ((some H).bind fun h => (Functions.subN.apply X Y).bind h).bind fun v => Y.bind v

theorem along_at (H : ℕ → Option (ℕ → Option β)) {m n : ℕ} (h : n ≤ m) :
    along H (some m) (some n) = (H (m - n)).bind fun v => v n := by
  show ((Functions.subN.apply (some m) (some n)).bind H).bind (fun v => v n) = _
  rw [show Functions.subN.apply (some m) (some n) = some (m - n) by simp [Function2.apply, Functions.subN, h]]
  rfl

/-- The functional of a recursion on two counters along the states of one
difference, at zero and at a successor. -/
structure Along (f : ((Fin 2 → ℕ) → Option β) → Option ((Fin 2 → ℕ) → Option β)) (put : ℕ → ℕ → Fin 2 → ℕ)
    (F : ℕ → (ℕ → Option β) → Option (ℕ → Option β)) : Prop where
  zero : ∀ b k g, (f k).bind (fun v => v (put b 0)) = (F b g).bind (fun v => v 0)
  successor : ∀ b k g, (∀ j, k (put b j) = g j) → ∀ j, (f k).bind (fun v => v (put b (j+1))) = (F b g).bind (fun v => v (j+1))

theorem Along.value {f : ((Fin 2 → ℕ) → Option β) → Option ((Fin 2 → ℕ) → Option β)} {put : ℕ → ℕ → Fin 2 → ℕ}
    {F : ℕ → (ℕ → Option β) → Option (ℕ → Option β)} (h : Along f put F) (b n : ℕ) :
    settle (fun m => iterate f m (put b n)) = (fixedValue (some (F b))).bind (fun v => v n) := by
  show _ = settle (fun m => iterate (F b) m n)
  refine congrArg settle (funext fun m => ?_)
  refine iterate_kept f (F b) (put b) (fun i k g hk => ?_) m n
  cases i with
  | zero => exact h.zero b k g
  | succ i => exact h.successor b k g hk i

/-- The second counter above the first, and the first above the second. -/
def above (b j : ℕ) : Fin 2 → ℕ := Accumulate.vectorState j (j + b)
def below (b j : ℕ) : Fin 2 → ℕ := Accumulate.vectorState (j + b) j

/-- A choice between two values by a test, as it is written. -/
structure Picks (pick : Option Bool → Option β → Option β → Option β) : Prop where
  yes : ∀ x y, pick (some true) x y = x
  no : ∀ x y, pick (some false) x y = y

theorem picks_sum {α : Type} [AddMonoid α] {add : Option α → Option α → Option α} (h : add = Value.add) :
    Picks fun t x y => add (Value.mask t x) (Value.mask (Value.not t) y) := by
  subst h
  constructor <;> intro x y
  · show Value.add x (some 0) = x
    cases x <;> simp [Value.add]
  · show Value.add (some 0) y = y
    cases y <;> simp [Value.add]

theorem picks_boolean : Picks fun t x y => Value.or (Value.and t x) (Value.and (Value.not t) y) := by
  constructor <;> intro x y
  · rcases x with _ | _ | _ <;> rfl
  · rcases y with _ | _ | _ <;> rfl

/-- The solutions `S` and `T` of the recursions along the states of any one
difference, read at the lesser counter. -/
theorem fixed_diagonal {pick : Option Bool → Option β → Option β → Option β} (hp : Picks pick)
    {f : ((Fin 2 → ℕ) → Option β) → Option ((Fin 2 → ℕ) → Option β)}
    {F G : ℕ → (ℕ → Option β) → Option (ℕ → Option β)} (hF : Along f above F) (hG : Along f below G)
    {S T : ℕ → Option (ℕ → Option β)} (hS : ∀ b, fixedValue (some (F b)) = S b) (hT : ∀ b, fixedValue (some (G b)) = T b) :
    fixedValue (some f) = some fun s => pick (Functions.leN.apply (some (s ⟨0, Nat.zero_lt_two⟩)) (some (s ⟨1, Nat.one_lt_two⟩)))
      (along S (some (s ⟨1, Nat.one_lt_two⟩)) (some (s ⟨0, Nat.zero_lt_two⟩)))
      (along T (some (s ⟨0, Nat.zero_lt_two⟩)) (some (s ⟨1, Nat.one_lt_two⟩))) := by
  obtain rfl : (fun b => fixedValue (some (F b))) = S := funext hS
  obtain rfl : (fun b => fixedValue (some (G b))) = T := funext hT
  refine congrArg some (funext fun s => ?_)
  show settle (fun m => iterate f m s) = _
  have e := Accumulate.vector_state s
  generalize s ⟨0, Nat.zero_lt_two⟩ = n at e ⊢
  generalize s ⟨1, Nat.one_lt_two⟩ = m at e ⊢
  subst e
  by_cases h : n ≤ m
  · rw [show Functions.leN.apply (some n) (some m) = some true by simp [Function2.apply, Functions.leN, h], hp.yes,
      along_at _ h, ← hF.value (m - n) n]
    show _ = settle (fun k => iterate f k (Accumulate.vectorState n (n + (m - n))))
    rw [Nat.add_sub_cancel' h]
  · have h' : m ≤ n := by omega
    rw [show Functions.leN.apply (some n) (some m) = some false by simp [Function2.apply, Functions.leN, h], hp.no,
      along_at _ h', ← hG.value (n - m) m]
    show _ = settle (fun k => iterate f k (Accumulate.vectorState (m + (n - m)) m))
    rw [Nat.add_sub_cancel' h']

/-- The test of zero at zero and at a successor. -/
theorem pick_zero {pick : Option Bool → Option β → Option β → Option β} (hp : Picks pick) (x y : Option β) :
    pick (Value.not (Functions.nonzeroZ.apply (Functions.castNZ.apply (some 0)))) x y = x := by
  rw [show Value.not (Functions.nonzeroZ.apply (Functions.castNZ.apply (some 0))) = some true by
    simp [Function1.apply, Functions.nonzeroZ, Functions.castNZ, Value.not]]
  exact hp.yes x y

theorem pick_successor {pick : Option Bool → Option β → Option β → Option β} (hp : Picks pick) (j : ℕ) (x y : Option β) :
    pick (Value.not (Functions.nonzeroZ.apply (Functions.castNZ.apply (some (j+1))))) x y = y := by
  rw [show Value.not (Functions.nonzeroZ.apply (Functions.castNZ.apply (some (j+1)))) = some false by
    have h : ((j : ℤ) + 1) ≠ 0 := by omega
    simp [Function1.apply, Functions.nonzeroZ, Functions.castNZ, Value.not, h]]
  exact hp.no x y

theorem nat_sum (m n : ℕ) : Functions.addN.apply (some m) (some n) = some (m + n) := by simp [Function2.apply, Functions.addN]
theorem nat_zero_sum (b : ℕ) : some b = some (0 + b) := congrArg some (Nat.zero_add b).symm
theorem before_at (g : ℕ → Option β) (j : ℕ) : (Functions.subN.apply (some (j+1)) (some 1)).bind g = g j := by
  rw [show Functions.subN.apply (some (j+1)) (some 1) = some j by simp [Function2.apply, Functions.subN]]; rfl
theorem nat_before (j : ℕ) : Functions.subN.apply (some (j+1)) (some 1) = some j := by simp [Function2.apply, Functions.subN]
theorem nat_sum_successor (j b : ℕ) : Functions.addN.apply (Functions.addN.apply (some j) (some b)) (some 1) = some (j + 1 + b) := by
  rw [nat_sum, nat_sum]; exact congrArg some (by omega)

/-- A value that reads a call and the counter, at the call and the counter as
they are written. -/
theorem read_at (T : Option β → Option ℕ → Option β) {C C' : Option β} {J J' : Option ℕ} (hC : C = C') (hJ : J = J') : T C J = T C' J' := by
  subst hC hJ; rfl

end QSym.Recursion
