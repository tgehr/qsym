import QSym.RecursionLattice
import QSym.Summation
import QSym.AxiomCheck

/-! Recursions on two naturals whose rows at (m+1,n+1) are a times the value at
(m,n+1) and b times the one at (m+1,n), with any values d n at (0,n+1) and e m at
(m+1,0): each way from a state ends at an edge, and the value sums those there
times the weights of these ways. -/
namespace QSym.Recursion.Lattice
open Accumulate

section Ways
variable {α : Type} [CommSemiring α]

/-- The ways from (m,n) to the edge m=0, with its values. -/
def edge (a b : α) (d : ℕ → α) (m n : ℕ) : α := ∑ j ∈ Finset.range n, a^m * (b^j * (((m-1+j).choose j : α) * d (n-1-j)))

theorem edge_step (a b : α) (d : ℕ → α) (m n : ℕ) :
    edge a b d (m+1) (n+1) = a * (if m = 0 then d n else edge a b d m (n+1)) + b * edge a b d (m+1) n := by
  have split : ∀ k, edge a b d (k+1) (n+1) = a^(k+1) * d n + ∑ j ∈ Finset.range n, a^(k+1) * (b^(j+1) * (((k+j+1).choose (j+1) : α) * d (n-1-j))) := by
    intro k
    unfold edge
    rw [Finset.sum_range_succ', add_comm]
    congr 1
    · simp
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [show k+1-1+(j+1) = k+j+1 by omega, show n+1-1-(j+1) = n-1-j by omega]
  rw [split]
  cases m with
  | zero =>
    rw [if_pos rfl]
    unfold edge
    rw [Finset.mul_sum]
    congr 1
    · simp
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [show 0+1-1+j = j by omega, Nat.choose_self, Nat.choose_self, pow_succ b]; ring
  | succ m =>
    rw [if_neg (Nat.succ_ne_zero m), split]
    unfold edge
    rw [mul_add, Finset.mul_sum, Finset.mul_sum, add_assoc (a * _), ← Finset.sum_add_distrib]
    congr 1
    · rw [pow_succ]; ring
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [show m+1+j+1 = (m+j+1)+1 by omega, Nat.choose_succ_succ, Nat.cast_add, show m+1+1-1+j = m+j+1 by omega, pow_succ a (m+1), pow_succ b j]; ring

/-- The values of such a recursion. -/
def ways (a b : α) (c : α) (d e : ℕ → α) : ℕ → ℕ → α
  | 0, 0 => c
  | 0, n+1 => d n
  | m+1, 0 => e m
  | m+1, n+1 => edge a b d (m+1) (n+1) + edge b a e (n+1) (m+1)

theorem ways_step (a b c : α) (d e : ℕ → α) (m n : ℕ) :
    ways a b c d e (m+1) (n+1) = a * ways a b c d e m (n+1) + b * ways a b c d e (m+1) n := by
  have z : ∀ (x y : α) (f : ℕ → α) (k : ℕ), edge x y f k 0 = 0 := fun _ _ _ _ => by simp [edge]
  show edge a b d (m+1) (n+1) + edge b a e (n+1) (m+1) = _
  rw [edge_step, edge_step]
  cases m with
  | zero => cases n with
    | zero => simp only [if_pos, ways, z]; ring
    | succ n => simp only [if_pos, if_neg (Nat.succ_ne_zero n), ways, z]; ring
  | succ m => cases n with
    | zero => simp only [if_pos, if_neg (Nat.succ_ne_zero m), ways, z]; ring
    | succ n => simp only [if_neg (Nat.succ_ne_zero m), if_neg (Nat.succ_ne_zero n), ways]; ring

end Ways

variable {α : Type} [CommSemiring α]

private theorem less (a b : ℕ) (h : b ≤ a) : Functions.subN.apply (some a) (some b) = some (a-b) := by simp [Function2.apply, Functions.subN, h]
private theorem more' (a b : ℕ) : Functions.addN.apply (some a) (some b) = some (a+b) := by simp [Function2.apply, Functions.addN]
private theorem there' {β : Type} {x : Option β} (h : x ≠ none) : ∃ v, x = some v := Option.ne_none_iff_exists'.mp h

private theorem range_some {f : ℕ → Option α} {g : ℕ → α} {n : ℕ} (h : ∀ j, j < n → f j = some (g j)) :
    Summation.rangeValue (some f) (some n) = some (∑ j ∈ Finset.range n, g j) := by
  show Summation.finite (Finset.range n) f = _
  have k : ∀ i ∈ Finset.range n, (f i).isSome := fun i hi => by rw [h i (Finset.mem_range.mp hi)]; rfl
  unfold Summation.finite
  rw [if_pos k]
  exact congrArg some (Finset.sum_congr rfl fun i hi => by rw [h i (Finset.mem_range.mp hi)]; rfl)

/-- The sum over the ways to an edge as the solution writes it. -/
noncomputable def edgeValue (mul : Option α → Option α → Option α) (cast : Option ℕ → Option α) (pow : Option α → Option ℕ → Option α)
    (A B : Option α) (I : Option ℕ) (D : Option ℕ → Option α) (x y : Option ℕ) : Option α :=
  Summation.rangeValue (some fun j => mul (pow A x) (mul (pow B (some j)) (mul (cast (Binding.chooseValue (Functions.addN.apply (Functions.subN.apply x I) (some j)) (some j)))
    (D (Functions.subN.apply (Functions.subN.apply y I) (some j)))))) y

theorem edgeValue_some {cast : Option ℕ → Option α} {pow : Option α → Option ℕ → Option α} (hc : ∀ m, cast (some m) = some (m : α)) (hp : ∀ x m, pow (some x) (some m) = some (x^m))
    (a b : α) {D : Option ℕ → Option α} {d : ℕ → α} (hd : ∀ n, D (some n) = some (d n)) (m n : ℕ) :
    edgeValue Value.mul cast pow (some a) (some b) (some 1) D (some (m+1)) (some (n+1)) = some (edge a b d (m+1) (n+1)) := by
  refine range_some fun j hj => ?_
  rw [less (m+1) 1 (by omega), less (n+1) 1 (by omega), less (n+1-1) j (by omega), more', hp, hp, hd]
  show Value.mul _ (Value.mul _ (Value.mul (cast (some ((m+1-1+j).choose j))) _)) = _
  rw [hc]; rfl

theorem edges {H : (Fin 2 → ℕ) → Option α} {R : ((Fin 2 → ℕ) → Option α) → (Fin 2 → ℕ) → Option α} (unfold : some H = some (R H))
    {add mul : Option α → Option α → Option α} (ha : add = Value.add) (hm : mul = Value.mul) {cast : Option ℕ → Option α} {pow : Option α → Option ℕ → Option α}
    (hc : ∀ m, cast (some m) = some (m : α)) (hp : ∀ x m, pow (some x) (some m) = some (x^m)) {A B : Option α} (hA : A ≠ none) (hB : B ≠ none)
    {O I : Option ℕ} (hO : O = some 0) (hI : I = some 1) {F D E : Option ℕ → Option α} (hD : ∀ n, D (some n) ≠ none) (hE : ∀ n, E (some n) ≠ none)
    (first : ∀ h n, at_ (R h) O (some n) = F (some n)) (later : ∀ n, F (Functions.addN.apply (some n) I) = D (some n))
    (second : ∀ h m, at_ (R h) (Functions.addN.apply (some m) I) O = E (some m))
    (inside : ∀ h m n, at_ (R h) (Functions.addN.apply (some m) I) (Functions.addN.apply (some n) I) =
      add (mul A (at_ h (some m) (Functions.addN.apply (some n) I))) (mul B (at_ h (Functions.addN.apply (some m) I) (some n)))) :
    some H = some (fun p => Binding.conditionalValue (Value.not (Functions.nonzeroN.apply (some (p 0)))) (F (some (p 1)))
      (Binding.conditionalValue (Value.not (Functions.nonzeroN.apply (some (p 1)))) (E (Functions.subN.apply (some (p 0)) I))
        (add (edgeValue mul cast pow A B I D (some (p 0)) (some (p 1))) (edgeValue mul cast pow B A I E (some (p 1)) (some (p 0)))))) := by
  obtain ⟨a, rfl⟩ := there' hA; obtain ⟨b, rfl⟩ := there' hB
  subst ha hm hO hI
  choose d hd using fun n => there' (hD n)
  choose e he using fun n => there' (hE n)
  have un : ∀ x y, H (vectorState x y) = R H (vectorState x y) := fun x y => congrFun (Option.some.inj unfold) _
  have f0 : ∀ n, H (vectorState 0 n) = F (some n) := fun n => (un 0 n).trans (first H n)
  have fd : ∀ n, H (vectorState 0 (n+1)) = some (d n) := fun n => by rw [f0, ← hd, ← later, more']
  have se : ∀ m, H (vectorState (m+1) 0) = some (e m) := fun m => by
    have := second H m; rw [more'] at this; rw [un, ← he]; exact this
  have key : ∀ m n, H (vectorState (m+1) (n+1)) = some (ways a b 0 d e (m+1) (n+1)) := by
    have low : ∀ n, H (vectorState 0 (n+1)) = some (ways a b 0 d e 0 (n+1)) := fd
    have left : ∀ m, H (vectorState (m+1) 0) = some (ways a b 0 d e (m+1) 0) := se
    have step : ∀ m n, H (vectorState m (n+1)) = some (ways a b 0 d e m (n+1)) → H (vectorState (m+1) n) = some (ways a b 0 d e (m+1) n) →
        H (vectorState (m+1) (n+1)) = some (ways a b 0 d e (m+1) (n+1)) := by
      intro m n h k
      have := inside H m n; rw [more', more'] at this
      rw [un]; refine this.trans ?_
      show Value.add (Value.mul (some a) (H (vectorState m (n+1)))) (Value.mul (some b) (H (vectorState (m+1) n))) = _
      rw [h, k, ways_step]; rfl
    intro m
    induction m with
    | zero => intro n; induction n with
      | zero => exact step 0 0 (low 0) (left 0)
      | succ n ih => exact step 0 (n+1) (low (n+1)) ih
    | succ m im => intro n; induction n with
      | zero => exact step (m+1) 0 (im 0) (left (m+1))
      | succ n ih => exact step (m+1) (n+1) (im (n+1)) ih
  refine congrArg some (by_state fun m n => ?_)
  have zero : Value.not (Functions.nonzeroN.apply (some 0)) = some true := by simp [Function1.apply, Functions.nonzeroN, Value.not]
  have next : ∀ k, Value.not (Functions.nonzeroN.apply (some (k+1))) = some false := fun k => by simp [Function1.apply, Functions.nonzeroN, Value.not]
  cases m with
  | zero => show _ = Binding.conditionalValue (Value.not (Functions.nonzeroN.apply (some 0))) (F (some n)) _; rw [zero]; exact f0 n
  | succ m =>
    show _ = Binding.conditionalValue (Value.not (Functions.nonzeroN.apply (some (m+1)))) _ (Binding.conditionalValue (Value.not (Functions.nonzeroN.apply (some n)))
      (E (Functions.subN.apply (some (m+1)) (some 1))) (Value.add (edgeValue Value.mul cast pow (some a) (some b) (some 1) D (some (m+1)) (some n))
        (edgeValue Value.mul cast pow (some b) (some a) (some 1) E (some n) (some (m+1)))))
    rw [next]
    cases n with
    | zero => rw [zero, less (m+1) 1 (by omega)]; exact (se m).trans (he m).symm
    | succ n => rw [next, edgeValue_some hc hp a b hd, edgeValue_some hc hp b a he, key]; rfl

#qsym_check_axioms edges

end QSym.Recursion.Lattice
