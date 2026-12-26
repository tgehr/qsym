import QSym.RecursionPickClosedLinear
import QSym.RecursionPoints

/-! The probabilities of the points of a recursion whose rows draw from any
distributions of naturals that read no call, as a geometric or a Poisson number that is
added to the value of a call, where the weights that they are read under vanish from some
point on: a table of the probabilities on the argument and the point, whose rows sum over
finitely many results of a call. -/

namespace QSym.Recursion.ClosedPoints
open Distribution Finset

variable {β γ δ σ : Type}

private theorem moment_some (w : β → Option ℝ) (e : D β) : momentValue w (some e) = integrate e w := moment_eq w (some e)

/-- Tests of any presentation under a weight that vanishes from b on, by its points. -/
theorem moment_finite (d : Option (D ℕ)) (q : ℕ → ℝ) (hq : ∀ j, momentValue (pointWeight j) d = some (q j)) (v : ℕ → ℝ) (b : ℕ) :
    momentValue (fun a => some (if a < b then v a else 0)) d = some (∑ j ∈ range b, q j * v j) := by
  cases d with
  | none => exact Option.noConfusion (hq 0)
  | some e =>
    have hq : ∀ j, integrate e (pointWeight j) = some (q j) := fun j => (moment_some _ e).symm.trans (hq j)
    have scaled : ∀ (c : ℝ) j, integrate e (fun a => Value.mul (some c) (pointWeight j a)) = some (c * q j) := fun c j => by
      rw [integrate_scale_defined _ c e ⟨_, hq j⟩, hq j]; rfl
    rw [moment_some]
    induction b with
    | zero =>
      have h := scaled 0 0
      rw [show (fun a => Value.mul (some (0 : ℝ)) (pointWeight 0 a)) = fun a => some (if a < 0 then v a else 0) from
        funext fun a => by simp [Value.mul, pointWeight]] at h
      rw [h]; simp
    | succ b ih =>
      have e1 : (fun a => some (if a < b+1 then v a else 0)) = fun a => Value.add (some (if a < b then v a else 0)) (Value.mul (some (v b)) (pointWeight b a)) := by
        funext a
        show _ = some (_ + v b * _)
        refine congrArg some ?_
        by_cases h : a = b
        · subst h; simp
        · by_cases h' : a < b
          · rw [if_pos (by omega), if_pos h', if_neg h]; simp
          · rw [if_neg (by omega), if_neg h', if_neg h]; simp
      rw [e1, integrate_add_defined _ _ e ⟨_, ih⟩ ⟨_, scaled (v b) b⟩, ih, scaled, sum_range_succ, mul_comm (v b)]
      rfl

/-- What an observation reads of a presentation. -/
def Reads (u : γ → Option ℝ) (e : Option (D γ)) (r : Option ℝ) : Prop := momentValue u e = r

theorem reads_value {u : γ → Option ℝ} {e : Option (D γ)} {r s : Option ℝ} (h : Reads u e r) (hr : r = s) : Reads u e s := h.trans hr

theorem reads_weight {u v : γ → Option ℝ} {e : Option (D γ)} {r : Option ℝ} (h : Reads v e r) (hu : ∀ a, u a = v a) : Reads u e r := by
  rw [show u = v from funext hu]; exact h

theorem reads_missing {u : γ → Option ℝ} : Reads u none none := rfl

theorem reads_dirac {u : γ → Option ℝ} (v : Option γ) : Reads u (diracValue v) (v.bind u) := by
  cases v with
  | none => rfl
  | some x => exact moment_dirac u x

theorem reads_add {u : γ → Option ℝ} {e e' : Option (D γ)} {r r' : Option ℝ} (h : Reads u e r) (h' : Reads u e' r') :
    Reads u (addValue e e') (Value.add r r') := by rw [← h, ← h']; exact moment_add u e e'

theorem reads_scale {u : γ → Option ℝ} {e : Option (D γ)} {r : Option ℝ} (c : Option ℝ) (h : Reads u e r) :
    Reads u (scaleValue c e) (Value.mul c r) := by rw [← h]; exact moment_scale u c e

theorem reads_guard {u : γ → Option ℝ} {e : Option (D γ)} {r : Option ℝ} (t : Option Bool) (h : t = some true → Reads u e r) :
    Reads u (Binding.guardValue t e) (Binding.guardValue t r) := by
  rcases t with _ | _ | _
  · rfl
  · rfl
  · exact h rfl

theorem reads_branch {u : γ → Option ℝ} {e e' : Option (D γ)} {r r' : Option ℝ} (t : Option Bool) (h : t = some true → Reads u e r)
    (h' : t = some false → Reads u e' r') : Reads u (Binding.conditionalValue t e e') (Binding.conditionalValue t r r') := by
  rcases t with _ | _ | _
  · rfl
  · exact h' rfl
  · exact h rfl

theorem reads_same {u : γ → Option ℝ} {e e' : Option (D γ)} {r : Option ℝ} (h : Reads u e r) (he : e = e') : Reads u e' r := he ▸ h

/-- What holds where a test does, or does not. -/
theorem below_holds {t x : Option Bool} (h : Binding.conditionalValue t x (some true) = some true) (ht : t = some true) : x = some true := by
  subst ht; exact h

theorem below_fails {t x : Option Bool} (h : Binding.conditionalValue t (some true) x = some true) (ht : t = some false) : x = some true := by
  subst ht; exact h

/-- An argument that is below n, where it is there. -/
theorem below_argument {y : Option ℕ} {n : ℕ} (h : Functions.ltN.apply y (some n) = some true) (z : ℕ) (hz : y = some z) : z < n := by
  subst hz
  simpa [Function2.apply, Functions.ltN] using h

/-- A function of two naturals at an argument that is missing. -/
theorem state_none {S : Option ((Fin 2 → ℕ) → Option ℝ)} {y : Option ℕ} (hy : y = none) (X : Option ℕ) :
    (S.bind fun q => (Tensor.consValue y (Tensor.consValue X Tensor.nilValue)).bind q) = none := by
  subst hy; cases S <;> rfl

/-- A recursion on scalars is there as a function and solves its equation. -/
theorem solution {S : Option (σ → Option ℝ)} {R : (σ → Option ℝ) → σ → Option ℝ} {Q₀ : σ → Option ℝ} (h0 : S = some Q₀) (h : S = S.bind fun Q => some (R Q)) :
    ∃ Q, S = some Q ∧ ∀ s, Q s = R Q s := by
  subst h0
  exact ⟨Q₀, rfl, fun s => congrFun (Option.some.inj h) s⟩

theorem reads_bind {u : δ → Option ℝ} {e : Option (D γ)} {K : γ → Option (D δ)} {r : γ → Option ℝ} {s : Option ℝ}
    (hK : ∀ a, Reads u (K a) (r a)) (h : Reads r e s) : Reads u (bindValue e (some K)) s := by
  show momentValue u (bindValue e (some K)) = s
  rw [moment_bindValue, show (fun a => momentValue u (K a)) = r from funext hK, ← h, moment_eq]

/-- A distribution that reads no call, as its observation. -/
theorem reads_known {u : γ → Option ℝ} {e : Option (D γ)} : Reads u e (momentValue u e) := rfl

/-- A table of the probabilities of the points of the values of a function below n, at
the states of an argument and a point. -/
def Table (put : ℕ → ℕ → σ) (n : ℕ) (g : ℕ → Option (D ℕ)) (Q : σ → Option ℝ) : Prop :=
  ∀ y, y < n → ∀ k, ∃ q, momentValue (pointWeight k) (g y) = some q ∧ Q (put y k) = some q

/-- A call under a weight that is there and vanishes past b, with a table of the
probabilities of the points of its value: the sum over the results up to b of the
probability of each times the weight. -/
theorem reads_call {put : ℕ → ℕ → σ} {g : ℕ → Option (D ℕ)} {Q : σ → Option ℝ} {y : Option ℕ}
    (hg : ∀ z, y = some z → ∀ k, ∃ q, momentValue (pointWeight k) (g z) = some q ∧ Q (put z k) = some q)
    {read : ℕ → Option ℝ} (hread : ∀ z, y = some z → ∀ a, read a = Q (put z a)) (h0 : y = none → ∀ a, read a = none) {u : ℕ → Option ℝ} {b : Option ℕ}
    (hb : Binding.definedValue b = some true) (there : ∀ a : ℕ, Binding.definedValue (u a) = some true)
    (past : ∀ d : ℕ, (Functions.addN.apply (Functions.addN.apply b (some 1)) (some d)).bind u = some 0) :
    Reads u (y.bind g) (Summation.rangeValue (some fun a => Value.mul (read a) (u a)) (Functions.addN.apply b (some 1))) := by
  obtain ⟨m, rfl⟩ := Option.isSome_iff_exists.mp (Option.some.inj hb)
  choose v hv using fun a => Option.isSome_iff_exists.mp (Option.some.inj (there a))
  have plus : ∀ i j : ℕ, Functions.addN.apply (some i) (some j) = some (i+j) := fun i j => by simp [Function2.apply, Functions.addN]
  have past : ∀ a, m + 1 ≤ a → v a = 0 := fun a ha => by
    have h := past (a - (m+1))
    rw [plus, plus, show m + 1 + (a - (m+1)) = a by omega] at h
    exact Option.some.inj ((hv a).symm.trans h)
  have same : u = fun a => some (if a < m+1 then v a else 0) := funext fun a => by
    rw [hv]; refine congrArg some ?_
    by_cases h : a < m+1
    · rw [if_pos h]
    · rw [if_neg h, past a (by omega)]
  show momentValue _ _ = _
  rw [plus]
  cases y with
  | none =>
    show none = Summation.finite (range (m+1)) _
    rw [Summation.finite, if_neg]
    intro h
    have := h 0 (mem_range.mpr (Nat.succ_pos m))
    rw [h0 rfl 0] at this
    exact Bool.noConfusion this
  | some z =>
    choose q hq hQ using hg z rfl
    have left : momentValue u (g z) = some (∑ j ∈ range (m+1), q j * v j) := by
      rw [same]; exact moment_finite (g z) q hq v (m+1)
    have e : (fun a => Value.mul (read a) (u a)) = fun a => some (q a * v a) := funext fun a => by rw [hread z rfl a, hQ, hv]; rfl
    show momentValue u (g z) = Summation.finite (range (m+1)) _
    rw [left, e]
    simp [Summation.finite]

/-- The table of the probabilities of the points of a recursion that reads itself below
its argument, for a table Q that is there at every state and solves the equation whose
rows are what the weights of the points read of the rows. -/
theorem fixed_table (p : PickC ℕ ℕ) (F : (ℕ → Option (D ℕ)) → Option (ℕ → Option (D ℕ))) (hF : ∀ g, F g = some (fun x => p.eval g x)) (hR : ∀ x, p.Reads x)
    (put : ℕ → ℕ → σ) (R : (σ → Option ℝ) → σ → Option ℝ) {S : Option (σ → Option ℝ)} (hS : ∃ Q, S = some Q ∧ ∀ s, Q s = R Q s)
    (there : ∀ n k, Binding.definedValue (S.bind fun Q => Q (put n k)) = some true)
    (rows : ∀ g Q n, Table put n g Q → ∀ k, Reads (pointWeight k) ((F g).bind fun h => h n) (R Q (put n k))) (n : ℕ) :
    Table put n (fun y => (fixedValue (some F)).bind fun H => H y) (fun s => S.bind fun Q => Q s) := by
  obtain ⟨Q, rfl, hQ⟩ := hS
  obtain ⟨H, hfix, hH⟩ := fixed_pickC p F hF hR
  rw [hfix]
  show Table put n H Q
  induction n with
  | zero => exact fun y hy => absurd hy (Nat.not_lt_zero y)
  | succ n ih =>
    intro y hy k
    by_cases h : y < n
    · exact ih y h k
    · obtain rfl : y = n := by omega
      obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp (Option.some.inj (there y k))
      have hq : Q (put y k) = some q := hq
      have e := rows H Q y ih k
      rw [hF] at e
      have e : momentValue (pointWeight k) (p.eval H y) = R Q (put y k) := e
      exact ⟨q, by rw [hH y, e, ← hQ, hq], hq⟩

end QSym.Recursion.ClosedPoints
