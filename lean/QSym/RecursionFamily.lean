import QSym.RecursionIterated

/-! A recursion on a counter and more whose values at each counter are those of a
family of functions of the rest: where the rows make of a member of the family
another one, its parameters are the values of a recursion on the counter. -/
namespace QSym.Recursion.Family
variable {σ τ ω β : Type}

theorem value {H : σ → Option β} {R : (σ → Option β) → σ → Option β} (same : H = R H)
    {S : ℕ → τ → Option σ} {E : ω → τ → Option β} {W : ℕ → ω} {N : (τ → Option β) → ℕ → τ → Option β}
    (base : ∀ v, (S 0 v).bind (R H) = E (W 0) v) (rows : ∀ n v, (S (n+1) v).bind (R H) = N (fun u => (S n u).bind H) n v)
    (step : ∀ n v, N (E (W n)) n v = E (W (n+1)) v) : ∀ n v, (S n v).bind H = E (W n) v := by
  intro n
  induction n with
  | zero => intro v; exact (congrArg _ same).trans (base v)
  | succ n ih =>
    intro v
    rw [show (S (n+1) v).bind H = (S (n+1) v).bind (R H) from congrArg _ same, rows, show (fun u => (S n u).bind H) = E (W n) from funext ih]
    exact step n v

/-- With the numbers and the states as the rows write them, and the recursion of
the parameters, which has a value everywhere. -/
theorem solution {H : σ → Option β} {R : (σ → Option β) → σ → Option β} (unfold : some H = some (R H))
    {S : Option ℕ → τ → Option σ} {E : ω → τ → Option β} {N : (τ → Option β) → ℕ → τ → Option β} {X : ℕ → Option ω} {V : (ℕ → Option ω) → ℕ → Option ω}
    (values : some X = some (V X)) {O I : Option ℕ} (hO : O = some 0) (hI : I = some 1) {w : Option ω} {Z : ℕ → ω → Option ω}
    {C : σ → Option ℕ} {c : σ → ℕ} (hC : ∀ s, C s = some (c s)) {Q : σ → Option τ} (whole : ∀ s, (Q s).bind (S (some (c s))) = some s)
    (total : ∀ n, Binding.definedValue (X n) = some true)
    (base : ∀ h v, (S O v).bind (R h) = w.bind (fun a => E a v))
    (rows : ∀ h n v, (S (Functions.addN.apply (some n) I) v).bind (R h) = N (fun u => (S (some n) u).bind h) n v)
    (step : ∀ a n v, N (E a) n v = (Z n a).bind (fun b => E b v))
    (start : ∀ g, O.bind (V g) = w) (next : ∀ g n, (Functions.addN.apply (some n) I).bind (V g) = ((some n).bind g).bind (Z n)) :
    some H = some (fun s => (Q s).bind (fun v => ((C s).bind X).bind (fun a => E a v))) := by
  subst hO hI
  have more (a b : ℕ) : Functions.addN.apply (some a) (some b) = some (a+b) := by simp [Function2.apply, Functions.addN]
  have there : ∀ n, ∃ a, X n = some a := fun n => by
    have h := total n
    cases e : X n with
    | none => rw [e] at h; simp [Binding.definedValue] at h
    | some a => exact ⟨a, rfl⟩
  choose W hW using there
  have x := Option.some.inj values
  have h0 : w = some (W 0) := (start X).symm.trans ((congrFun x 0).symm.trans (hW 0))
  have h1 : ∀ n, Z n (W n) = some (W (n+1)) := fun n => by
    have e := next X n; rw [more] at e
    have f : (X n).bind (Z n) = Z n (W n) := by rw [hW]; rfl
    exact f.symm.trans (e.symm.trans ((congrFun x (n+1)).symm.trans (hW (n+1))))
  have key := value (Option.some.inj unfold) (S := fun n => S (some n)) (E := E) (W := W) (N := N)
    (fun v => (base H v).trans (by rw [h0]; rfl)) (fun n v => by have e := rows H n v; rw [more] at e; exact e) (fun n v => by rw [step, h1]; rfl)
  refine congrArg some (funext fun s => ?_)
  have e : H s = ((Q s).bind (S (some (c s)))).bind H := by rw [whole s]; rfl
  rw [e, Option.bind_assoc, hC, show (some (c s)).bind X = some (W (c s)) from hW (c s)]
  exact congrArg _ (funext fun v => key (c s) v)

end QSym.Recursion.Family
