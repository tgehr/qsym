import QSym.Folds

/-! Loops with finitely many states. What a round draws leads from one state to
another one, or out of the loop. A state of the chain can stand for many values
that the loop can have there: for all numbers on one side of a bound, if something
that was drawn before is compared with it. The weights of the results are found one
round after the other. They are fractions with one denominator. -/
noncomputable section
namespace QSym.Distribution.Rows
open RealTerm Cylinder LoopBody
variable {α β ι H : Type}

/-- So it is for all numbers below this one. -/
def Every (P : ℕ → Prop) (n : ℕ) : Prop := ∀ i, i < n → P i
theorem Every.none {P : ℕ → Prop} : Every P 0 := fun _ h => absurd h (Nat.not_lt_zero _)
theorem Every.next {P : ℕ → Prop} {n : ℕ} (h : Every P n) (p : P n) : Every P (n+1) := fun i hi => (Nat.lt_succ_iff_lt_or_eq.1 hi).elim (h i) fun e => e ▸ p

/-- What a function is worth for these weights. -/
def paid (f : ℕ → ℝ) : List (ℕ × ℕ) → ℝ
  | [] => 0
  | (a, s) :: ws => a * f s + paid f ws

/-- `S` draws one of these numbers, with these weights over `d`. -/
def Leads (S : Source ℕ) (ws : List (ℕ × ℕ)) (d : ℕ) : Prop := ∀ (f : ℕ → ℝ) (u : ℝ), S.tame f u ∧ S.test f u = some (paid f ws / d)

/-- A state of a chain. With `j` rounds left it stands for the states `place j y` of the loop for which `when j y` is so. The result is `out` if there are no more rounds. If it is `over`, the loop returned this before.
In a round `draws` says to which one of the states `next` it goes, with these weights. -/
structure Stand (ι α H : Type) where
  place : ℕ → H → ι
  when : ℕ → H → Prop
  out : α
  over : Bool
  draws : Source ℕ
  weights : List (ℕ × ℕ)
  next : List ℕ

namespace Stand
variable (c : Stand ι α H)
def goes (f : ℕ → ℝ) (b : ℕ) : ℝ := f (c.next.getD b 0)
def row : List (ℕ × ℕ) := c.weights.map fun w => (w.1, c.next.getD w.2 0)
theorem paid_row (f : ℕ → ℝ) : paid f c.row = paid (c.goes f) c.weights := by
  unfold row
  induction c.weights with
  | nil => rfl
  | cons w ws ih => exact congrArg (w.1 * f (c.next.getD w.2 0) + ·) ih
end Stand

section
variable {Q : (α → Option ℝ) → Prop} {B : (ι → Option (D α)) → ι → Option (D α)} {C : ℕ → Stand ι α H} {W : List (List (ℕ × ℕ))} {N d n : ℕ}

/-- These are the weights of the states to which each of the states leads, and where the loop is over it stays so. -/
def closed (C : ℕ → Stand ι α H) (W : List (List (ℕ × ℕ))) (N d : ℕ) : Bool :=
  d != 0 && Nat.beq W.length N && (List.range N).all fun s => (C s).row == W.getD s [] && (W.getD s []).all (fun w => Nat.blt w.2 N) && (!(C s).over || W.getD s [] == [(d, s)])

/-- A test that is defined for all results. The laws of real numbers need such tests. -/
def Whole (T : α → Option ℝ) : Prop := ∀ x, ∃ y, T x = some y
def Any (_ : α → Option ℝ) : Prop := True
theorem any {T : α → Option ℝ} : Any T := trivial

/-- The body of a loop goes through the states of a chain, whose weights are `W`. -/
structure Chained (Q : (α → Option ℝ) → Prop) (B : (ι → Option (D α)) → ι → Option (D α)) (C : ℕ → Stand ι α H) (W : List (List (ℕ × ℕ))) (N d n : ℕ) : Prop where
  stop : Every (fun s => ∀ g y, (C s).when 0 y → B g ((C s).place 0 y) = some (.dirac (C s).out)) N
  round : Every (fun s => ∀ j, j < n → ∀ g y, (C s).when (j+1) y → ∀ (T : α → Option ℝ) (f : ℕ → ℝ) (u : ℝ), Q T → (C s).draws.tame ((C s).goes f) u →
    (∀ t, Nat.blt t N = true → (C t).over = true → T (C t).out = some (f t)) → (∀ t, Nat.blt t N = true → ∀ y, (C t).when j y → Obs (g ((C t).place j y)) T (some (f t))) →
    Obs (B g ((C s).place (j+1) y)) T ((C s).draws.test ((C s).goes f) u)) N
  leads : Every (fun s => Leads (C s).draws (C s).weights d) N
  inside : closed C W N d = true

/-- What a round of the loop has to be, where `S` is drawn and leads to these states. -/
theorem leading {d : Option (D α)} {T : α → Option ℝ} {v : Option ℝ} (S : Source ℕ) (next : List ℕ) (f : ℕ → ℝ) (u : ℝ) (h : v = S.test (fun b => f (next.getD b 0)) u) (p : Obs d T (S.test (fun b => f (next.getD b 0)) u)) : Obs d T v := by
  rw [h]; exact p

/-- What a function of the last state is worth after so many rounds. -/
private def ahead (C : ℕ → Stand ι α H) (d : ℕ) (f : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, s => f s
  | r + 1, s => paid (ahead C d f r) (C s).row / d

private theorem closed_parts (h : closed C W N d = true) : (d : ℝ) ≠ 0 ∧ W.length = N ∧ ∀ s, s < N → (C s).row = W.getD s [] ∧ (∀ w ∈ W.getD s [], w.2 < N) ∧ ((C s).over = true → (C s).row = [(d, s)]) := by
  unfold closed at h
  rw [Bool.and_eq_true, Bool.and_eq_true, bne_iff_ne, List.all_eq_true] at h
  refine ⟨Nat.cast_ne_zero.2 h.1.1, Nat.eq_of_beq_eq_true h.1.2, fun s hs => ?_⟩
  have k := h.2 s (List.mem_range.2 hs)
  rw [Bool.and_eq_true, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq, beq_iff_eq] at k
  exact ⟨k.1.1, fun w hw => Nat.blt_eq.mp (k.1.2 w hw), fun o => k.1.1.trans (k.2.resolve_left (by rw [o]; exact Bool.noConfusion))⟩

private theorem ahead_over (h : closed C W N d = true) (f : ℕ → ℝ) {s : ℕ} (hs : s < N) (o : (C s).over = true) : ∀ r, ahead C d f r s = f s
  | 0 => rfl
  | r + 1 => by
    obtain ⟨hd, -, k⟩ := closed_parts h
    show paid _ _ / _ = _
    rw [(k s hs).2.2 o]
    show ((d : ℝ) * ahead C d f r s + 0) / d = _
    rw [ahead_over h f hs o r, add_zero, mul_div_cancel_left₀ _ hd]

private theorem Chained.stage (F : Chained Q B C W N d n) {T : α → Option ℝ} (total : Q T) {f : ℕ → ℝ} (hT : ∀ t, t < N → T (C t).out = some (f t)) :
    ∀ r, r ≤ n → ∀ m, r < m → ∀ s, s < N → ∀ y, (C s).when r y → Obs (Recursion.iterate (fun g => some fun s => B g s) m ((C s).place r y)) T (some (ahead C d f r s))
  | 0, _, m + 1, _, s, hs, y, w => by
    show Obs (B (Recursion.iterate (fun g => some fun s => B g s) m) _) T _
    rw [F.stop s hs _ y w]; exact hT s hs
  | r + 1, hr, m + 1, hm, s, hs, y, w => by
    obtain ⟨t, e⟩ := F.leads s hs ((C s).goes (ahead C d f r)) 0
    have h := F.round s hs r hr (Recursion.iterate (fun g => some fun s => B g s) m) y w T (ahead C d f r) 0 total t (fun t ht o => by rw [ahead_over F.inside f (Nat.blt_eq.mp ht) o]; exact hT t (Nat.blt_eq.mp ht))
      fun t ht y w => F.stage total hT r (by omega) m (by omega) t (Nat.blt_eq.mp ht) y w
    rw [e, ← Stand.paid_row] at h
    exact h

/-! The weights after some rounds, as lists of natural numbers. -/

def bump : List ℕ → ℕ → ℕ → List ℕ
  | [], _, _ => []
  | x :: xs, 0, a => (x + a) :: xs
  | x :: xs, t + 1, a => x :: bump xs t a
def pour (v : ℕ) : List (ℕ × ℕ) → List ℕ → List ℕ
  | [], xs => xs
  | (a, t) :: ws, xs => pour v ws (bump xs t (v * a))
def turn : List (List (ℕ × ℕ)) → List ℕ → List ℕ → List ℕ
  | r :: rs, v :: vs, xs => turn rs vs (pour v r xs)
  | _, _, xs => xs
/-- The number is computed before it is used. Otherwise it is computed for every time that it is used, and the time doubles in every round. -/
private def forced {β : Type} (x : ℕ) (k : ℕ → β) : β := Nat.rec (k 0) (fun m _ => k (m+1)) x
private def settled {β : Type} : List ℕ → (List ℕ → β) → β
  | [], k => k []
  | x :: xs, k => forced x fun x => settled xs fun xs => k (x :: xs)
private theorem forced_eq {β : Type} (x : ℕ) (k : ℕ → β) : forced x k = k x := by cases x <;> rfl
private theorem settled_eq {β : Type} : ∀ (xs : List ℕ) (k : List ℕ → β), settled xs k = k xs
  | [], _ => rfl
  | x :: xs, k => by rw [settled, forced_eq, settled_eq xs]
/-- A divisor of all these numbers. -/
private def common : ℕ → List ℕ → ℕ
  | g, [] => g
  | g, x :: xs => common (Nat.gcd g x) xs
/-- A round, from these weights of the states over the first number. A common divisor of them is taken out:
the last digits of the numbers are what terms are looked up by, and those of high powers of two are the same. -/
private def turned (W : List (List (ℕ × ℕ))) (N d : ℕ) : ℕ × List ℕ → ℕ × List ℕ
  | (D, v) => settled (turn W v (List.replicate N 0)) fun v => forced (common (D * d) v) fun g =>
    bif Nat.beq g 1 then forced (D * d) fun D => (D, v) else forced (D * d / g) fun D => settled (v.map (· / g)) fun v => (D, v)
private def ready : ℕ × List ℕ → (ℕ × List ℕ → ℕ × List ℕ) → ℕ × List ℕ
  | (D, v), k => forced D fun D => settled v fun v => k (D, v)
/-- So many rounds, where one half of them is done after the other one, so that the computation is not deep. There can be `2^k` of them. -/
def evolve (W : List (List (ℕ × ℕ))) (N d : ℕ) : ℕ → ℕ → ℕ × List ℕ → ℕ × List ℕ
  | 0, r, e => bif Nat.beq r 0 then e else turned W N d e
  | k + 1, r, e => bif Nat.ble r 1 then bif Nat.beq r 0 then e else turned W N d e else ready (evolve W N d k (r / 2) e) (evolve W N d k (r - r / 2))
private theorem evolve_eq {d : ℕ} {W : List (List (ℕ × ℕ))} : ∀ (k r : ℕ) (e : ℕ × List ℕ), r ≤ 2 ^ k → evolve W N d k r e = (turned W N d)^[r] e
  | 0, 0, _, _ => rfl
  | 0, 1, _, _ => rfl
  | 0, r + 2, _, h => by omega
  | k + 1, 0, _, _ => rfl
  | k + 1, 1, _, _ => rfl
  | k + 1, r + 2, e, h => by
    have a : ready (evolve W N d k ((r + 2) / 2) e) (evolve W N d k (r + 2 - (r + 2) / 2)) = evolve W N d k (r + 2 - (r + 2) / 2) (evolve W N d k ((r + 2) / 2) e) := by
      rw [ready, forced_eq, settled_eq]
    show ready _ _ = _
    rw [a, evolve_eq k _ e (by omega), evolve_eq k _ _ (by omega), ← Function.iterate_add_apply]
    congr 1; omega

private def spread (f : ℕ → ℝ) : ℕ → List ℕ → ℝ
  | _, [] => 0
  | i, v :: vs => v * f i + spread f (i+1) vs

private theorem bump_length : ∀ (xs : List ℕ) (t a : ℕ), (bump xs t a).length = xs.length
  | [], _, _ => rfl
  | _ :: _, 0, _ => rfl
  | _ :: xs, t + 1, a => congrArg (· + 1) (bump_length xs t a)
private theorem spread_bump (f : ℕ → ℝ) (a : ℕ) : ∀ (xs : List ℕ) (t i : ℕ), t < xs.length → spread f i (bump xs t a) = spread f i xs + a * f (i + t)
  | [], t, _, h => absurd h (Nat.not_lt_zero t)
  | x :: xs, 0, i, _ => by simp only [bump, spread, Nat.cast_add, Nat.add_zero]; ring
  | x :: xs, t + 1, i, h => by
    simp only [bump, spread]
    rw [spread_bump f a xs t (i+1) (Nat.lt_of_succ_lt_succ h), show i + 1 + t = i + (t + 1) by omega]; ring
private theorem spread_pour (f : ℕ → ℝ) (v : ℕ) : ∀ (ws : List (ℕ × ℕ)) (xs : List ℕ), (∀ w ∈ ws, w.2 < xs.length) → spread f 0 (pour v ws xs) = spread f 0 xs + v * paid f ws ∧ (pour v ws xs).length = xs.length
  | [], xs, _ => ⟨by simp [pour, paid], rfl⟩
  | (a, t) :: ws, xs, h => by
    obtain ⟨p, l⟩ := spread_pour f v ws (bump xs t (v * a)) fun w hw => by rw [bump_length]; exact h w (List.mem_cons_of_mem _ hw)
    refine ⟨?_, l.trans (bump_length _ _ _)⟩
    show spread f 0 (pour v ws (bump xs t (v * a))) = _
    rw [p, spread_bump f _ xs t 0 (h _ (List.mem_cons_self ..))]
    simp only [paid, Nat.cast_mul, Nat.zero_add]; ring
private theorem spread_turn (f h : ℕ → ℝ) : ∀ (rs : List (List (ℕ × ℕ))) (vs : List ℕ) (s : ℕ) (xs : List ℕ), rs.length = vs.length → (∀ i, i < rs.length → (∀ w ∈ rs.getD i [], w.2 < xs.length) ∧ paid f (rs.getD i []) = h (s + i)) →
    spread f 0 (turn rs vs xs) = spread f 0 xs + spread h s vs ∧ (turn rs vs xs).length = xs.length
  | [], [], _, xs, _, _ => ⟨by simp [turn, spread], rfl⟩
  | r :: rs, v :: vs, s, xs, l, k => by
    obtain ⟨a, e⟩ := k 0 (Nat.succ_pos _)
    obtain ⟨p, q⟩ := spread_pour f v r xs a
    obtain ⟨p', q'⟩ := spread_turn f h rs vs (s+1) (pour v r xs) (Nat.succ.inj l) fun i hi => by
      obtain ⟨a, e⟩ := k (i+1) (Nat.succ_lt_succ hi)
      exact ⟨fun w hw => by rw [q]; exact a w hw, e.trans (congrArg h (by omega))⟩
    refine ⟨?_, q'.trans q⟩
    show spread f 0 (turn rs vs _) = _
    have e : paid f r = h s := e
    rw [p', p, e]
    simp only [spread]; ring
private theorem spread_zero (f : ℕ → ℝ) : ∀ (k i : ℕ), spread f i (List.replicate k 0) = 0
  | 0, _ => rfl
  | k + 1, i => by
    show ((0 : ℕ) : ℝ) * f i + spread f (i+1) (List.replicate k 0) = 0
    rw [spread_zero f k]; simp
private theorem spread_over (f : ℕ → ℝ) (c : ℝ) : ∀ (vs : List ℕ) (i : ℕ), spread (fun s => f s / c) i vs = spread f i vs / c
  | [], _ => (zero_div c).symm
  | v :: vs, i => by simp only [spread, spread_over f c vs]; ring

private theorem common_dvd : ∀ (xs : List ℕ) (g : ℕ), common g xs ∣ g ∧ ∀ x ∈ xs, common g xs ∣ x
  | [], _ => ⟨dvd_rfl, fun _ h => absurd h List.not_mem_nil⟩
  | x :: xs, g => by
    obtain ⟨a, b⟩ := common_dvd xs (Nat.gcd g x)
    exact ⟨a.trans (Nat.gcd_dvd_left g x), fun y hy => (List.mem_cons.1 hy).elim (fun e => e ▸ a.trans (Nat.gcd_dvd_right g x)) (b y)⟩
private theorem spread_cut (f : ℕ → ℝ) {g : ℕ} (hg : (g : ℝ) ≠ 0) : ∀ (vs : List ℕ) (i : ℕ), (∀ v ∈ vs, g ∣ v) → spread f i (vs.map (· / g)) = spread f i vs / g
  | [], _, _ => (zero_div _).symm
  | v :: vs, i, h => by
    simp only [List.map_cons, spread]
    rw [spread_cut f hg vs (i+1) fun w hw => h w (List.mem_cons_of_mem _ hw), Nat.cast_div (h v (List.mem_cons_self ..)) hg]; ring

private theorem turned_total (h : closed C W N d = true) (f : ℕ → ℝ) (r : ℕ) : ∀ e : ℕ × List ℕ, (e.1 : ℝ) ≠ 0 → e.2.length = N →
    ((turned W N d e).1 : ℝ) ≠ 0 ∧ (turned W N d e).2.length = N ∧ spread (ahead C d f r) 0 (turned W N d e).2 / (turned W N d e).1 = spread (ahead C d f (r+1)) 0 e.2 / e.1
  | (D, v), hD, l => by
    obtain ⟨hd, k, a⟩ := closed_parts h
    obtain ⟨p, l'⟩ := spread_turn (ahead C d f r) (fun s => paid (ahead C d f r) (C s).row) W v 0 (List.replicate N 0) (k.trans l.symm) fun t ht => by
      obtain ⟨e, b, -⟩ := a t (by omega)
      exact ⟨fun w hw => by rw [List.length_replicate]; exact b w hw, by rw [Nat.zero_add]; exact congrArg _ e.symm⟩
    rw [spread_zero, zero_add] at p
    have l' := l'.trans (List.length_replicate ..)
    have hD' : ((D * d : ℕ) : ℝ) ≠ 0 := by rw [Nat.cast_mul]; exact mul_ne_zero hD hd
    have q : spread (ahead C d f (r+1)) 0 v / D = spread (ahead C d f r) 0 (turn W v (List.replicate N 0)) / (D * d : ℕ) := by
      show spread (fun s => paid (ahead C d f r) (C s).row / d) 0 v / _ = _
      rw [spread_over, ← p, div_div, Nat.cast_mul, mul_comm]
    show _ ∧ _ ∧ _ = spread (ahead C d f (r+1)) 0 v / D
    rw [q, turned, settled_eq, forced_eq]
    generalize turn W v (List.replicate N 0) = v' at l' ⊢
    obtain ⟨c, c'⟩ := common_dvd v' (D * d)
    generalize common (D * d) v' = g at c c' ⊢
    cases Nat.beq g 1 with
    | true => rw [cond_true, forced_eq]; exact ⟨hD', l', rfl⟩
    | false =>
      have hg : (g : ℝ) ≠ 0 := Nat.cast_ne_zero.2 fun z => hD' (Nat.cast_eq_zero.2 (by rw [z] at c; exact zero_dvd_iff.1 c))
      have e : ((D * d / g : ℕ) : ℝ) = (D * d : ℕ) / g := Nat.cast_div c hg
      rw [cond_false, forced_eq, settled_eq]
      exact ⟨by show ((D * d / g : ℕ) : ℝ) ≠ 0; rw [e]; exact div_ne_zero hD' hg, (List.length_map _).trans l', by
        show spread _ 0 (v'.map (· / g)) / ((D * d / g : ℕ) : ℝ) = _
        rw [spread_cut _ hg _ _ c', e, div_div_div_cancel_right₀ hg]⟩
private theorem evolve_total (h : closed C W N d = true) (f : ℕ → ℝ) : ∀ (r : ℕ) (e : ℕ × List ℕ), (e.1 : ℝ) ≠ 0 → e.2.length = N →
    (((turned W N d)^[r] e).1 : ℝ) ≠ 0 ∧ ((turned W N d)^[r] e).2.length = N ∧ spread f 0 ((turned W N d)^[r] e).2 / ((turned W N d)^[r] e).1 = spread (ahead C d f r) 0 e.2 / e.1
  | 0, _, hD, l => ⟨hD, l, rfl⟩
  | r + 1, e, hD, l => by
    obtain ⟨a, b, c⟩ := turned_total h f r e hD l
    rw [Function.iterate_succ_apply, ← c]
    exact evolve_total h f r _ a b

/-- The states with their weights, which are written as fractions, and no other one has a weight. -/
def agrees (D : ℕ) : ℕ → List ℕ → List (ℕ × ℕ × ℕ) → Bool
  | _, [], ws => ws.isEmpty
  | i, v :: vs, [] => Nat.beq v 0 && agrees D (i+1) vs []
  | i, v :: vs, (k, p, q) :: ws => bif Nat.beq i k then !(Nat.beq q 0) && Nat.beq (v * q) (p * D) && agrees D (i+1) vs ws else Nat.beq v 0 && agrees D (i+1) vs ((k, p, q) :: ws)
def agreed : ℕ × List ℕ → List (ℕ × ℕ × ℕ) → Bool
  | (D, vs), ws => agrees D 0 vs ws
private def blend (f : ℕ → ℝ) : List (ℕ × ℕ × ℕ) → ℝ
  | [] => 0
  | (k, p, q) :: ws => (p : ℝ) / q * f k + blend f ws
private theorem agrees_blend (f : ℕ → ℝ) {D : ℕ} (hD : (D : ℝ) ≠ 0) : ∀ (vs : List ℕ) (i : ℕ) (ws : List (ℕ × ℕ × ℕ)), agrees D i vs ws = true → spread f i vs / D = blend f ws
  | [], _, [], _ => zero_div _
  | v :: vs, i, [], h => by
    rw [agrees, Bool.and_eq_true, Nat.beq_eq] at h
    simp only [spread, h.1, Nat.cast_zero, zero_mul, zero_add]
    exact agrees_blend f hD vs (i+1) [] h.2
  | v :: vs, i, (k, p, q) :: ws, h => by
    rw [agrees] at h
    cases e : Nat.beq i k with
    | true =>
      rw [e, cond_true, Bool.and_eq_true, Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq] at h
      obtain rfl := Nat.eq_of_beq_eq_true e
      have hq : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.2 fun z => by rw [z] at h; exact Bool.noConfusion h.1.1
      have hv : (v : ℝ) * q = p * D := by exact_mod_cast h.1.2
      simp only [spread, blend]
      rw [add_div, agrees_blend f hD vs (i+1) ws h.2, mul_div_right_comm, (div_eq_div_iff hD hq).2 hv]
    | false =>
      rw [e, cond_false, Bool.and_eq_true, Nat.beq_eq] at h
      simp only [spread, h.1, Nat.cast_zero, zero_mul, zero_add]
      exact agrees_blend f hD vs (i+1) _ h.2

private theorem agrees_inside {D : ℕ} : ∀ (vs : List ℕ) (i : ℕ) (ws : List (ℕ × ℕ × ℕ)), agrees D i vs ws = true → ∀ w ∈ ws, w.1 < i + vs.length
  | _, _, [], _ => fun _ hw => absurd hw List.not_mem_nil
  | [], _, _ :: _, h => Bool.noConfusion h
  | v :: vs, i, (k, p, q) :: ws, h => by
    rw [agrees] at h
    cases e : Nat.beq i k with
    | true =>
      rw [e, cond_true, Bool.and_eq_true] at h
      obtain rfl := Nat.eq_of_beq_eq_true e
      intro w hw
      rcases List.mem_cons.1 hw with rfl | hw
      · exact Nat.lt_add_of_pos_right (Nat.succ_pos _)
      · have := agrees_inside vs (i+1) ws h.2 w hw
        rw [List.length_cons]; omega
    | false =>
      rw [e, cond_false, Bool.and_eq_true] at h
      intro w hw
      have := agrees_inside vs (i+1) _ h.2 w hw
      rw [List.length_cons]; omega

private theorem spread_unit (f : ℕ → ℝ) {s : ℕ} (hs : s < N) : spread f 0 (bump (List.replicate N 0) s 1) = f s := by
  rw [spread_bump f 1 _ s 0 (by rwa [List.length_replicate]), spread_zero]; simp

/-! The results. -/

/-- A test of the results with these weights, as a program writes it. -/
def Mix (T : α → Option ℝ) (C : ℕ → Stand ι α H) : List (ℕ × ℕ × ℕ) → Option ℝ → Prop
  | [], u => u = some 0
  | (k, p, q) :: ws, u => ∃ r, Mix T C ws r ∧ u = Value.add (Value.mul (some ((p : ℝ) / q)) (T (C k).out)) r
theorem Mix.none {T : α → Option ℝ} : Mix T C [] (some 0) := rfl
theorem Mix.next {T : α → Option ℝ} {k p q : ℕ} {ws : List (ℕ × ℕ × ℕ)} {w : ℝ} {v u : Option ℝ} (hw : w = (p : ℝ) / q) (h : T (C k).out = v) (m : Mix T C ws u) :
    Mix T C ((k, p, q) :: ws) (Value.add (Value.mul (some w) v) u) := by subst hw h; exact ⟨u, m, rfl⟩
/-- A result has a value if the program behind it has one. -/
theorem value_at {T : α → Option ℝ} {a : α} {V : Values} {F : Label → (ℕ → ℝ) → ℝ} {xs : List ℝ} (e : Program) (hF : Tame F) (c : e.compact = true) (h : T a = @Program.test V F e xs) : ∃ v, T a = some v :=
  ⟨_, h.trans (Program.observed hF c xs)⟩
private theorem Mix.value {T : α → Option ℝ} {f : ℕ → ℝ} (hf : ∀ k, k < N → T (C k).out = some (f k)) : ∀ {ws : List (ℕ × ℕ × ℕ)} {u : Option ℝ}, (∀ w ∈ ws, w.1 < N) → Mix T C ws u → u = some (blend f ws)
  | [], _, _, h => h
  | (k, p, q) :: ws, _, l, ⟨r, m, e⟩ => by
    rw [e, Mix.value hf (fun w hw => l w (List.mem_cons_of_mem _ hw)) m, hf k (l _ (List.mem_cons_self ..))]; rfl

private theorem Chained.found (F : Chained Q B C W N d n) {T : α → Option ℝ} (total : Q T) (values : Every (fun t => ∃ v, T (C t).out = some v) N) {s : ℕ} (hs : s < N) {y : H} (hw : (C s).when n y) {ws : List (ℕ × ℕ × ℕ)}
    (h : agreed (evolve W N d n n (1, bump (List.replicate N 0) s 1)) ws = true) {u : Option ℝ} (m : Mix T C ws u) : ∃ v, u = some v ∧ Obs (Recursion.iterate (fun g => some fun s => B g s) (n+1) ((C s).place n y)) T u := by
  let f (k : ℕ) := (T (C k).out).getD 0
  have hT : ∀ t, t < N → T (C t).out = some (f t) := fun t ht => by
    obtain ⟨v, e⟩ := values t ht
    show _ = some ((T (C t).out).getD 0)
    rw [e]; rfl
  obtain ⟨hD, l, e'⟩ := evolve_total F.inside f n (1, bump (List.replicate N 0) s 1) (by rw [Nat.cast_one]; exact one_ne_zero) (by rw [bump_length, List.length_replicate])
  rw [evolve_eq n n _ Nat.lt_two_pow_self.le] at h
  have e := agrees_blend f hD _ 0 ws h
  rw [e', Nat.cast_one, div_one, spread_unit _ hs] at e
  have v := m.value hT fun w hw => by have := agrees_inside _ 0 ws h w hw; rwa [l, Nat.zero_add] at this
  refine ⟨_, v, ?_⟩
  rw [v, ← e]
  exact F.stage total hT n le_rfl (n+1) (Nat.lt_succ_self n) s hs y hw
end

/-- A program that applies a function, with the parts of it. -/
theorem applied {Γ : List Binding.Ty} {a b : Binding.Ty} {ξ : Env} {ρ : Binding.Env Γ} {f : Binding.Expr Γ (.arrow a (.distribution b))} {x : Binding.Expr Γ a} {T : b.denote → Option ℝ} {u : Option ℝ}
    (h : Obs ((f.evalDirect ξ ρ).bind fun g => (x.evalDirect ξ ρ).bind g) T u) : Obs ((Binding.Expr.app f x).evalDirect ξ ρ) T u := h

/-- What is known of a loop with `n` rounds, if it begins in one of the states. -/
def Begins (e : Option (D α)) (x : Option ι) (C : ℕ → Stand ι α H) (W : List (List (ℕ × ℕ))) (N d n : ℕ) (T : α → Option ℝ) : Prop :=
  ∀ (s : ℕ) (_ : Nat.blt s N = true) (y : H) (_ : (C s).when n y) (_ : x = some ((C s).place n y)) (ws : List (ℕ × ℕ × ℕ)) (_ : agreed (evolve W N d n n (1, bump (List.replicate N 0) s 1)) ws = true) (u : Option ℝ) (_ : Mix T C ws u), Obs e T u

section
variable {C : ℕ → Stand ι α H} {W : List (List (ℕ × ℕ))} {N d n : ℕ} {T : α → Option ℝ} {u : Option ℝ} {x : Option ι}

/-- A function that is called has more values, if it is another one with more values. -/
theorem stays_called {f f' : β → Option (D α)} {x : Option β} (h : ∀ a, Stays (f a) (f' a)) : Stays ((some f).bind fun f => x.bind f) ((some f').bind fun f => x.bind f) := by
  cases x with
  | none => exact .refl
  | some a => exact h a

/-- A loop that calls itself. Its body keeps its value if more of its calls have one. -/
theorem Chained.loop {Q : (α → Option ℝ) → Prop} {B : (ι → Option (D α)) → ι → Option (D α)} {G : Option ((ι → Option (D α)) → Option (ι → Option (D α))) → Option (ι → Option (D α))}
    (hG : LoopBody.Recursive G) (keeps : ∀ g g' : ι → Option (D α), (∀ a, Stays (g a) (g' a)) → ∀ s, Stays (B g s) (B g' s)) (F : Chained Q (fun g s => B g s) C W N d n) (total : Q T) (values : Every (fun t => ∃ v, T (C t).out = some v) N)
    (k : Begins ((G (some fun g => some fun s => B g s)).bind fun f => x.bind f) x C W N d n T → Obs ((G (some fun g => some fun s => B g s)).bind fun f => x.bind f) T u) :
    Obs ((G (some fun g => some fun s => B g s)).bind fun f => x.bind f) T u := k fun s hs y hw hi ws h u m => by
  obtain ⟨v, rfl, here⟩ := F.found total values (Nat.blt_eq.mp hs) hw h m
  subst hi
  generalize (C s).place n y = s at here ⊢
  have step (m : ℕ) : ∀ s, Stays (Recursion.iterate (fun g => some fun s => B g s) m s) (Recursion.iterate (fun g => some fun s => B g s) (m+1) s) := by
    induction m with
    | zero => exact fun s t r he => by cases he
    | succ m ih => exact fun s => keeps _ _ ih s
  have all (m : ℕ) (hm : n + 1 ≤ m) : Recursion.iterate (fun g => some fun s => B g s) m s = Recursion.iterate (fun g => some fun s => B g s) (n+1) s := by
    have h : Stays (Recursion.iterate (fun g => some fun s => B g s) (n+1) s) (Recursion.iterate (fun g => some fun s => B g s) m s) := by
      induction m, hm using Nat.le_induction with
      | base => exact .refl
      | succ m _ ih => exact ih.trans (step m s)
    exact h T v here
  cases hv : Recursion.iterate (fun g => some fun s => B g s) (n+1) s with
  | none => rw [hv] at here; cases here
  | some w =>
    rw [hv] at here all
    have e : Recursion.settle (fun j => Recursion.iterate (fun g => some fun s => B g s) j s) = some w := Recursion.settle_eq_some (n+1) all
    have e : ((G (some fun g => some fun s => B g s)).bind fun f => (some s).bind f) = some w := by
      rcases hG with rfl | rfl
      · show (Recursion.settle fun j => Recursion.iterate _ j s).orElse (fun _ => Atomic.kernelValueAt (fun k y => (some fun s => B k s).bind (· y)) s) = some w
        rw [e]; rfl
      · exact e
    rw [e]; exact here

end

/-! The weights of what a round draws, from its law. -/

/-- The distribution `l` has these weights over `d`. -/
def Weights (l : D ℕ) (ws : List (ℕ × ℕ)) (d : ℕ) : Prop := ∀ f : ℕ → ℝ, integrate l (fun v => some (f v)) = some (paid f ws / d)
theorem Weights.point {s d : ℕ} (h : Nat.beq d 0 = false) : Weights (.dirac s) [(d, s)] d := fun f => by
  have hd : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 fun z => by rw [z] at h; exact Bool.noConfusion h
  show some (f s) = some (((d : ℝ) * f s + 0) / d)
  rw [add_zero, mul_div_cancel_left₀ _ hd]
theorem Weights.scaled {r : ℝ} {a s d : ℕ} (h : r = (a : ℝ) / d) : Weights (.scale r (.dirac s)) [(a, s)] d := fun f => by
  subst h
  show some ((a : ℝ) / d * f s) = some (((a : ℝ) * f s + 0) / d)
  rw [add_zero, div_mul_eq_mul_div]
private theorem paid_append (f : ℕ → ℝ) (ws' : List (ℕ × ℕ)) : ∀ ws : List (ℕ × ℕ), paid f (ws ++ ws') = paid f ws + paid f ws'
  | [] => (zero_add _).symm
  | (a, s) :: ws => by
    show a * f s + paid f (ws ++ ws') = a * f s + paid f ws + paid f ws'
    rw [paid_append f ws' ws, add_assoc]
theorem Weights.add {l l' : D ℕ} {ws ws' : List (ℕ × ℕ)} {d : ℕ} (h : Weights l ws d) (h' : Weights l' ws' d) : Weights (.add l l') (ws ++ ws') d := fun f => by
  show Value.add (integrate l _) (integrate l' _) = _
  rw [h, h', paid_append, add_div]; rfl
theorem Source.Law.leads {S : Source ℕ} {l : D ℕ} {ws : List (ℕ × ℕ)} {d : ℕ} (h : S.Law true true (some l)) (w : Weights l ws d) : Leads S ws d := fun f u => by
  obtain ⟨-, z, hz, H⟩ := h
  obtain ⟨x, hx, t⟩ := H.test f (fun e => Bool.noConfusion e) u
  refine ⟨H.tame f (fun e => Bool.noConfusion e) u, t.trans (congrArg some ?_)⟩
  have hx : integrate l (fun v => some (f v)) = some x := hx
  rw [hz.2 rfl, one_mul]
  exact Option.some.inj (hx.symm.trans (w f))
/-- Nothing is drawn. -/
theorem leads_point {s d : ℕ} (h : Nat.beq d 0 = false) : Leads (.point s) [(d, s)] d := fun f _ => ⟨trivial, by
  have hd : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 fun z => by rw [z] at h; exact Bool.noConfusion h
  show some (f s) = some (((d : ℝ) * f s + 0) / d)
  rw [add_zero, mul_div_cancel_left₀ _ hd]⟩

#qsym_check_axioms Chained.loop
#qsym_check_axioms Source.Law.leads
#qsym_check_axioms leads_point
end QSym.Distribution.Rows
