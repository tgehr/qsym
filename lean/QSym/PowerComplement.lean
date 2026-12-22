import QSym.RefinementBase
import QSym.Functions

/-! A power at a difference n-k of naturals as the product of the powers of
the base at n and of its inverse at k, for a base other than zero. Where k
is greater than n the difference is missing. -/
namespace QSym.Value

private theorem complement_of {K : Type} [Field K] {pow : Option K → Option ℕ → Option K} {mul : Option K → Option K → Option K} {inv : Option K → Option K}
    (hp : ∀ x n, pow x n = x.bind fun x => n.map fun n => x^n) (hm : mul = Value.mul) (hi : inv = Value.inv)
    (x : Option K) (n k : Option ℕ) (h : ∀ v, x = some v → v ≠ 0) :
    Refines (pow x (Functions.subN.apply n k)) (mul (pow x n) (pow (inv x) k)) := by
  subst hm hi
  cases x with
  | none => intro w hw; simp [hp] at hw
  | some x =>
  have hx := h x rfl
  cases n with
  | none => intro w hw; simp [hp, Function2.apply] at hw
  | some n =>
  cases k with
  | none => intro w hw; simp [hp, Function2.apply] at hw
  | some k =>
  by_cases hk : k ≤ n
  · refine refines_of_eq ?_
    simp [hp, Function2.apply, Functions.subN, hk, Value.inv, hx, Value.mul, pow_sub₀ x hx hk]
  · intro w hw; simp [hp, Function2.apply, Functions.subN, hk] at hw

theorem refines_rational_power_complement (v_x : Option ℚ) (v_n v_k : Option ℕ) (hp0 : Refines (Functions.nonzeroQ.apply v_x) (some true)) :
    Refines (Functions.powQN.apply v_x (Functions.subN.apply v_n v_k)) (Functions.mulQ.apply (Functions.powQN.apply v_x v_n) (Functions.powQN.apply (Functions.invQ.apply v_x) v_k)) :=
  complement_of (fun x n => by cases x <;> cases n <;> simp [Function2.apply, Functions.powQN])
    (by funext x y; cases x <;> cases y <;> simp [Function2.apply, Functions.mulQ, Value.mul])
    (by funext x; cases x with
        | none => rfl
        | some x => by_cases h : x = 0 <;> simp [Function1.apply, Functions.invQ, Value.inv, h])
    v_x v_n v_k (fun v hv => by
      subst hv; intro h0; subst h0
      have := hp0 false (by simp [Function1.apply, Functions.nonzeroQ]); simp at this)

theorem refines_real_power_complement (v_x : Option ℝ) (v_n v_k : Option ℕ) (hp0 : Refines (nonzero v_x) (some true)) :
    Refines (Functions.powRN.apply v_x (Functions.subN.apply v_n v_k)) (mul (Functions.powRN.apply v_x v_n) (Functions.powRN.apply (inv v_x) v_k)) :=
  complement_of (fun x n => by cases x <;> cases n <;> simp [Function2.apply, Functions.powRN]) rfl rfl v_x v_n v_k (fun v hv => by
    subst hv; intro h0; subst h0
    have := hp0 false (by simp [nonzero]); simp at this)

theorem refines_complex_power_complement (v_x : Option ℂ) (v_n v_k : Option ℕ) (hp0 : Refines (nonzero v_x) (some true)) :
    Refines (Functions.powCN.apply v_x (Functions.subN.apply v_n v_k)) (mul (Functions.powCN.apply v_x v_n) (Functions.powCN.apply (inv v_x) v_k)) :=
  complement_of (fun x n => by cases x <;> cases n <;> simp [Function2.apply, Functions.powCN]) rfl rfl v_x v_n v_k (fun v hv => by
    subst hv; intro h0; subst h0
    have := hp0 false (by simp [nonzero]); simp at this)

end QSym.Value
