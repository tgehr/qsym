import QSym.Tensor
import QSym.Binding

/-! A recursion on a counter and more, whose rows at n+1 are its value at n with
the rest that they make of n and of theirs, has the value of its rows at 0 at
what the rest is after all the steps: the values of a recursion on the number of
the steps. -/
namespace QSym.Recursion.Iterated
variable {σ τ β : Type}

/-- The rest after j+1 steps from n+1 is that after j steps from n, from the
first one. -/
theorem shifted {T : ℕ → τ → Option τ} {X : ℕ → τ → ℕ → Option τ} (start : ∀ c v, X c v 0 = some v)
    (next : ∀ c v j, X c v (j+1) = (X c v j).bind (T (c-(j+1)))) (n : ℕ) (v : τ) (j : ℕ) :
    X (n+1) v (j+1) = (T n v).bind (fun u => X n u j) := by
  induction j with
  | zero => rw [next, start, show (fun u => X n u 0) = some from funext (start n)]; show T n v = (T n v).bind some; cases T n v <;> rfl
  | succ j ih =>
    rw [next, ih, Option.bind_assoc, show n+1-(j+1+1) = n-(j+1) by omega]
    exact congrArg _ (funext fun u => (next n u j).symm)

theorem value {H : σ → Option β} {R : (σ → Option β) → σ → Option β} (same : H = R H)
    {S : ℕ → τ → Option σ} {B : τ → Option β} {T : ℕ → τ → Option τ} {X : ℕ → τ → ℕ → Option τ}
    (base : ∀ v, (S 0 v).bind (R H) = B v) (step : ∀ n v, (S (n+1) v).bind (R H) = (T n v).bind (fun u => (S n u).bind H))
    (start : ∀ c v, X c v 0 = some v) (next : ∀ c v j, X c v (j+1) = (X c v j).bind (T (c-(j+1)))) :
    ∀ n v, (S n v).bind H = (X n v n).bind B := by
  intro n
  induction n with
  | zero => intro v; rw [start]; exact (congrArg _ same).trans (base v)
  | succ n ih => intro v; rw [shifted start next, Option.bind_assoc]; exact ((congrArg _ same).trans (step n v)).trans (congrArg _ (funext ih))

/-- The values of the recursion on the steps, for the counter of a state. -/
def after (T : ℕ → τ → Option τ) (c : ℕ) (v : τ) : ℕ → Option τ
  | 0 => some v
  | j+1 => (after T c v j).bind (T (c-(j+1)))

/-- With the numbers and the states as the rows write them, and the recursion on
the steps at each state, up to its counter. -/
theorem solution {H : σ → Option β} {R : (σ → Option β) → σ → Option β} (unfold : some H = some (R H))
    {S : Option ℕ → τ → Option σ} {B : τ → Option β} {T : ℕ → τ → Option τ} {X : σ → τ → ℕ → Option τ} {W : σ → τ → (ℕ → Option τ) → ℕ → Option τ}
    (values : ∀ s v, some (X s v) = some (W s v (X s v))) {O I : Option ℕ} (hO : O = some 0) (hI : I = some 1)
    {C : σ → Option ℕ} {c : σ → ℕ} (hC : ∀ s, C s = some (c s)) {Q : σ → Option τ} {E : σ → τ → Option τ} (eta : ∀ s v, E s v = some v)
    (whole : ∀ s, (Q s).bind (S (some (c s))) = some s) (base : ∀ h v, (S O v).bind (R h) = B v)
    (step : ∀ h n v, (S (Functions.addN.apply (some n) I) v).bind (R h) = (T n v).bind (fun u => (S (some n) u).bind h))
    (start : ∀ s v g, O.bind (W s v g) = E s v)
    (next : ∀ s v g m, Binding.guardValue (Functions.ltN.apply (some m) (C s)) ((Functions.addN.apply (some m) I).bind (W s v g)) =
      Binding.guardValue (Functions.ltN.apply (some m) (C s))
        (((Functions.subN.apply (C s) (Functions.addN.apply (some m) I)).bind (fun n => some (T n))).bind (fun f => ((some m).bind g).bind f))) :
    some H = some (fun s => (Q s).bind (fun v => ((C s).bind (X s v)).bind B)) := by
  subst hO hI
  have more (a b : ℕ) : Functions.addN.apply (some a) (some b) = some (a+b) := by simp [Function2.apply, Functions.addN]
  have less {a b : ℕ} (h : b ≤ a) : Functions.subN.apply (some a) (some b) = some (a-b) := by simp [Function2.apply, Functions.subN, h]
  have below {a b : ℕ} (h : a < b) : Functions.ltN.apply (some a) (some b) = some true := by simp [Function2.apply, Functions.ltN, h]
  refine congrArg some (funext fun s => ?_)
  have along : ∀ v j, j ≤ c s → X s v j = after T (c s) v j := fun v j => by
    induction j with
    | zero => exact fun _ => (congrFun (Option.some.inj (values s v)) 0).trans ((start s v (X s v)).trans (eta s v))
    | succ j ih =>
      intro h; have e := next s v (X s v) j; rw [more, hC, less h, below h, Binding.guard_of_true _ rfl, Binding.guard_of_true _ rfl] at e
      exact (congrFun (Option.some.inj (values s v)) (j+1)).trans (e.trans (congrArg (Option.bind · (T (c s-(j+1)))) (ih (by omega))))
  have key := value (Option.some.inj unfold) (S := fun n => S (some n)) (X := after T) (base H) (fun n v => by have e := step H n v; rw [more] at e; exact e)
    (fun _ _ => rfl) (fun _ _ _ => rfl)
  have e : H s = ((Q s).bind (S (some (c s)))).bind H := by rw [whole s]; rfl
  rw [e, Option.bind_assoc, hC]; exact congrArg _ (funext fun v => (key (c s) v).trans (congrArg (Option.bind · B) (along v (c s) le_rfl).symm))

/-! A tuple is that of its components. -/
open Tensor
variable {α : Type}
theorem eta_pair {a : α} {b : β} {x : Option β} (h : x = some b) : pairValue (some a) x = some (a, b) := by subst h; rfl
theorem eta1 (v : Fin 1 → α) : consValue (getValue (some v) (some 0)) nilValue = some v := by
  simp [consValue, getValue, nilValue]; funext i; fin_cases i; rfl
theorem eta2 (v : Fin 2 → α) : consValue (getValue (some v) (some 0)) (consValue (getValue (some v) (some 1)) nilValue) = some v := by
  simp [consValue, getValue, nilValue]; funext i; fin_cases i <;> rfl
theorem eta3 (v : Fin 3 → α) : consValue (getValue (some v) (some 0)) (consValue (getValue (some v) (some 1)) (consValue (getValue (some v) (some 2)) nilValue)) = some v := by
  simp [consValue, getValue, nilValue]; funext i; fin_cases i <;> rfl
theorem eta4 (v : Fin 4 → α) : consValue (getValue (some v) (some 0)) (consValue (getValue (some v) (some 1)) (consValue (getValue (some v) (some 2))
    (consValue (getValue (some v) (some 3)) nilValue))) = some v := by
  simp [consValue, getValue, nilValue]; funext i; fin_cases i <;> rfl
theorem whole2 (s : Fin 3 → α) : (consValue (getValue (some s) (some 1)) (consValue (getValue (some s) (some 2)) nilValue)).bind (fun v => consValue (some (s 0)) (some v)) = some s := by
  simp [consValue, getValue, nilValue]; funext i; fin_cases i <;> rfl
theorem whole3 (s : Fin 4 → α) : (consValue (getValue (some s) (some 1)) (consValue (getValue (some s) (some 2)) (consValue (getValue (some s) (some 3)) nilValue))).bind
    (fun v => consValue (some (s 0)) (some v)) = some s := by
  simp [consValue, getValue, nilValue]; funext i; fin_cases i <;> rfl
theorem whole4 (s : Fin 5 → α) : (consValue (getValue (some s) (some 1)) (consValue (getValue (some s) (some 2)) (consValue (getValue (some s) (some 3))
    (consValue (getValue (some s) (some 4)) nilValue)))).bind (fun v => consValue (some (s 0)) (some v)) = some s := by
  simp [consValue, getValue, nilValue]; funext i; fin_cases i <;> rfl

end QSym.Recursion.Iterated
