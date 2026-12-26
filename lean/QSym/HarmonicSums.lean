import QSym.SummationElementary

/-! Normal forms of finite sums without a closed form, as those of reciprocals:
a number in front of the terms is in front of the sum, and a finite sum up to n-1
is that up to n less its last term. -/
noncomputable section
namespace QSym.SummationElementary
open Summation

private theorem range_next {A : Type} [AddCommMonoid A] [TopologicalSpace A] [T2Space A] (f : ℕ → Option A) (n : ℕ) :
    rangeValue (some f) (some (n+1)) = (rangeValue (some f) (some n)).bind (fun a => (f n).map (fun b => a + b)) :=
  range_succ f n

theorem range_factor {K : Type} [CommSemiring K] [TopologicalSpace K] [T2Space K] {mul : Option K → Option K → Option K}
    (hm : mul = Value.mul) {c : Option K} (hc : ∃ r, c = some r) (f : ℕ → Option K) (n : Option ℕ) :
    rangeValue (some (fun i => mul c (f i))) n = mul c (rangeValue (some f) n) := by
  subst hm
  obtain ⟨r, rfl⟩ := hc
  cases n with
  | none => rfl
  | some n => exact finite_scale r f n

theorem range_before {K : Type} [CommRing K] [TopologicalSpace K] [T2Space K] {add mul : Option K → Option K → Option K}
    (ha : ∀ a b, add a b = a.bind (fun a => b.map (fun b => a + b))) (hm : mul = Value.mul)
    {f : ℕ → Option K} (hf : ∀ i, Binding.definedValue (f i) = some true) (n : Option ℕ) {one : Option ℕ} (h : one = some 1) {less : Option K} (hl : less = some (-1)) :
    rangeValue (some f) (Functions.subN.apply n one) = add (rangeValue (some f) n) (mul less ((Functions.subN.apply n one).bind f)) := by
  subst h hl hm
  cases n with
  | none => simp [rangeValue, Function2.apply, ha]
  | some n =>
    cases n with
    | zero => simp [rangeValue, Function2.apply, Functions.subN, ha, Value.mul]
    | succ n =>
      have e : Functions.subN.apply (some (n+1)) (some 1) = some n := by simp [Function2.apply, Functions.subN]
      have ⟨a, h⟩ : ∃ a, f n = some a := by
        have t := hf n
        cases x : f n with
        | none => rw [x] at t; simp [Binding.definedValue] at t
        | some a => exact ⟨a, rfl⟩
      rw [e, range_next, Option.some_bind, h]
      cases rangeValue (some f) (some n) <;> simp [ha, Value.mul]

end QSym.SummationElementary
