import QSym.DistributionDescendingWalk

/-! A walk on the naturals between two numbers 0 and N at which it is over, whose value at a
number in between is a sum of multiples of its values at the number below, at the number
itself and at the one above, with weights that add up to one: with the chance H(n) it ends
at N and with 1-H(n) at 0, where H is the solution of H(n+1) = w·H(n)+s·H(n+1)+v·H(n+2)
with H(0)=0 and H(N)=1. -/

noncomputable section
namespace QSym.Distribution.Atomic.Walk
open scoped ENNReal Topology
open Filter

namespace Row

/-- Offsets of two at most. -/
def short : Row → Bool
  | .call _ d | .plain d => decide (d ≤ 2)
  | .add a b => a.short && b.short

/-- The weight of the calls at an offset. -/
def part (e : ℕ) : Row → ℝ
  | .call w d => if d = e then w else 0
  | .plain d => if d = e then 1 else 0
  | .add a b => a.part e + b.part e

/-- The mean of the values of a function at the calls. -/
def mean (h : ℕ → ℝ) (n : ℕ) : Row → ℝ
  | .call w d => w * h (n+d)
  | .plain d => h (n+d)
  | .add a b => a.mean h n + b.mean h n

theorem mean_parts (h : ℕ → ℝ) (n : ℕ) : ∀ r : Row, r.short = true → r.mean h n = r.part 0 * h n + r.part 1 * h (n+1) + r.part 2 * h (n+2)
  | .call w d, s => by
    have : d ≤ 2 := by simpa [short] using s
    interval_cases d <;> simp [mean, part]
  | .plain d, s => by
    have : d ≤ 2 := by simpa [short] using s
    interval_cases d <;> simp [mean, part]
  | .add a b, s => by
    obtain ⟨sa, sb⟩ := Bool.and_eq_true _ _ |>.mp s
    show a.mean h n + b.mean h n = _
    rw [mean_parts h n a sa, mean_parts h n b sb]; simp only [part]; ring

theorem part_nonneg (e : ℕ) : ∀ r : Row, r.Positive → 0 ≤ r.part e
  | .call w d, h => by show 0 ≤ if d = e then w else 0; split <;> [exact h; exact le_rfl]
  | .plain d, _ => by show (0:ℝ) ≤ if d = e then 1 else 0; split <;> norm_num
  | .add a b, h => add_nonneg (part_nonneg e a h.1) (part_nonneg e b h.2)

/-- As `run_presents`, for values that are known only as far as the row reads, with any weights. -/
theorem run_within {k : ℕ → Option (D α)} {u : ℕ → α → ℝ≥0∞} {v : ℕ → Set α} {n : ℕ}
    (h : ∀ m ≤ n+2, ∃ e, k m = some e ∧ Presents e (u m, v m)) :
    ∀ r : Row, r.short = true → r.Positive → ∃ e, r.run k n = some e ∧ Presents e (fun y => r.weigh (fun m => u m y) n, r.visit v n)
  | .call w d, s, hw => by
    obtain ⟨e, he, hr, hv⟩ := h (n+d) (Nat.add_le_add_left (by simpa [short] using s) n)
    exact ⟨.scale w e, by simp [run, he, scaleValue], hr.scale hw, by rw [visited_scale]; exact hv⟩
  | .plain d, s, _ => h (n+d) (Nat.add_le_add_left (by simpa [short] using s) n)
  | .add a b, s, hr => by
    obtain ⟨sa, sb⟩ := Bool.and_eq_true _ _ |>.mp s
    obtain ⟨e, he, h1, v1⟩ := run_within h a sa hr.1
    obtain ⟨g, hg, h2, v2⟩ := run_within h b sb hr.2
    exact ⟨.add e g, by simp [run, he, hg, addValue], h1.add h2, by rw [visited_add, v1, v2]; rfl⟩

theorem run_agrees {k l : ℕ → Option (D α)} {n : ℕ} (h : ∀ m ≤ n+2, ∀ e, k m = some e → l m = some e) :
    ∀ r : Row, r.short = true → ∀ e, r.run k n = some e → r.run l n = some e
  | .call w d, s, e, he => by
    have hd := Nat.add_le_add_left (show d ≤ 2 by simpa [short] using s) n
    show scaleValue (some w) (l (n+d)) = some e
    have he : scaleValue (some w) (k (n+d)) = some e := he
    cases hk : k (n+d) with
    | none => rw [hk] at he; exact Option.noConfusion he
    | some x => rw [h _ hd x hk, ← hk]; exact he
  | .plain d, s, e, he => h _ (Nat.add_le_add_left (show d ≤ 2 by simpa [short] using s) n) e he
  | .add a b, s, e, he => by
    obtain ⟨sa, sb⟩ := Bool.and_eq_true _ _ |>.mp s
    show addValue (a.run l n) (b.run l n) = some e
    have he : addValue (a.run k n) (b.run k n) = some e := he
    cases hx : a.run k n with
    | none => rw [hx] at he; exact Option.noConfusion he
    | some x => cases hy : b.run k n with
      | none => rw [hx, hy] at he; exact Option.noConfusion he
      | some y => rw [run_agrees h a sa x hx, run_agrees h b sb y hy, ← hx, ← hy]; exact he

theorem weigh_real {u : ℕ → ℝ≥0∞} (hu : ∀ m, u m ≠ ∞) (n : ℕ) : ∀ r : Row, r.Positive →
    r.weigh u n ≠ ∞ ∧ (r.weigh u n).toReal = r.mean (fun m => (u m).toReal) n
  | .call w d, h => ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hu _), by simp [weigh, mean, ENNReal.toReal_mul, ENNReal.toReal_ofReal (show 0 ≤ w from h)]⟩
  | .plain d, _ => ⟨hu _, rfl⟩
  | .add a b, h => by
    obtain ⟨fa, ea⟩ := weigh_real hu n a h.1
    obtain ⟨fb, eb⟩ := weigh_real hu n b h.2
    exact ⟨ENNReal.add_ne_top.mpr ⟨fa, fb⟩, by show (a.weigh u n + b.weigh u n).toReal = _; rw [ENNReal.toReal_add fa fb, ea, eb]; rfl⟩

end Row

/-- Two solutions with the same values at the ends are one. -/
theorem ends_agree {w s v : ℝ} (hw : 0 ≤ w) (hv : 0 ≤ v) (one : w + s + v = 1) (moves : 0 < w + v) {N : ℕ} {h H : ℕ → ℝ}
    (h0 : h 0 = H 0) (hN : h N = H N) (eh : ∀ n, n+1 < N → h (n+1) = w * h n + s * h (n+1) + v * h (n+2))
    (eH : ∀ n, n+1 < N → H (n+1) = w * H n + s * H (n+1) + v * H (n+2)) : ∀ n ≤ N, h n = H n := by
  let u := fun n => h n - H n
  have u0 : u 0 = 0 := sub_eq_zero.mpr h0
  have uN : u N = 0 := sub_eq_zero.mpr hN
  have eu (n) (hn : n+1 < N) : v * (u (n+2) - u (n+1)) = w * (u (n+1) - u n) := by
    have a := eh n hn; have b := eH n hn
    have : u (n+1) = w * u n + s * u (n+1) + v * u (n+2) := by simp only [u]; linear_combination a - b
    have e : s = 1 - w - v := by linarith
    rw [e] at this; linarith
  suffices all : ∀ n ≤ N, u n = 0 from fun n hn => sub_eq_zero.mp (all n hn)
  rcases hv.eq_or_lt with rfl | hv
  · -- The walk only goes down: each value is the one below it.
    have hw : 0 < w := by simpa using moves
    have low : ∀ n, n < N → u n = 0 := by
      intro n
      induction n with
      | zero => exact fun _ => u0
      | succ n ih =>
        intro hn
        have := eu n hn
        rw [ih (Nat.lt_of_succ_lt hn), zero_mul] at this
        have := (mul_eq_zero.mp this.symm).resolve_left hw.ne'
        linarith
    intro n hn
    rcases hn.eq_or_lt with rfl | hn
    · exact uN
    · exact low n hn
  · have step (n) (hn : n+1 < N) : u (n+2) - u (n+1) = w/v * (u (n+1) - u n) := by
      have := eu n hn; field_simp; linarith
    have diff : ∀ n, n < N → u (n+1) - u n = (w/v)^n * u 1 := by
      intro n
      induction n with
      | zero => intro _; simp [u0]
      | succ n ih => intro hn; rw [step n hn, ih (Nat.lt_of_succ_lt hn), pow_succ]; ring
    have sum : ∀ n ≤ N, u n = (∑ i ∈ Finset.range n, (w/v)^i) * u 1 := by
      intro n
      induction n with
      | zero => intro _; simp [u0]
      | succ n ih => intro hn; rw [Finset.sum_range_succ, add_mul, ← ih (Nat.le_of_succ_le hn), ← diff n hn]; ring
    intro n hn
    have q : 0 ≤ w/v := div_nonneg hw hv.le
    rcases Nat.eq_zero_or_pos N with rfl | pos
    · rw [Nat.le_zero.mp hn]; exact u0
    · have total : 0 < ∑ i ∈ Finset.range N, (w/v)^i :=
        lt_of_lt_of_le one_pos (by
          have := Finset.single_le_sum (f := fun i => (w/v)^i) (fun i _ => pow_nonneg q i) (Finset.mem_range.mpr pos)
          simpa using this)
      have := (sum N le_rfl).symm.trans uN
      rw [sum n hn, (mul_eq_zero.mp this).resolve_left total.ne', mul_zero]

/-- The masses at one end, and the ends seen, after a number of rounds. -/
def reach (r : Row) (N : ℕ) (x y : ℝ≥0∞) : ℕ → ℕ → ℝ≥0∞
  | 0, _ => 0
  | _+1, 0 => x
  | d+1, n+1 => if n+1 = N then y else r.weigh (reach r N x y d) n

def seen (r : Row) (N : ℕ) (a b : α) : ℕ → ℕ → Set α
  | 0, _ => ∅
  | _+1, 0 => {a}
  | d+1, n+1 => if n+1 = N then {b} else r.visit (seen r N a b d) n

variable {r : Row} {N : ℕ}

theorem reach_mono (x y : ℝ≥0∞) (n : ℕ) : Monotone (fun d => reach r N x y d n) := by
  refine monotone_nat_of_le_succ fun d => ?_
  induction d generalizing n with
  | zero => exact zero_le _
  | succ d ih =>
    cases n with
    | zero => exact le_rfl
    | succ n =>
      show (if n+1 = N then y else r.weigh (reach r N x y d) n) ≤ if n+1 = N then y else r.weigh (reach r N x y (d+1)) n
      split
      · exact le_rfl
      · exact r.weigh_mono ih n

theorem seen_mono (a b : α) (n : ℕ) : Monotone (fun d => seen r N a b d n) := by
  refine monotone_nat_of_le_succ fun d => ?_
  induction d generalizing n with
  | zero => exact Set.empty_subset _
  | succ d ih =>
    cases n with
    | zero => exact le_rfl
    | succ n =>
      show (if n+1 = N then {b} else r.visit (seen r N a b d) n) ⊆ if n+1 = N then {b} else r.visit (seen r N a b (d+1)) n
      split
      · exact le_rfl
      · exact r.visit_mono ih n

/-- The chance to end at one end, in the limit. -/
def chance (r : Row) (N : ℕ) (x y : ℝ≥0∞) (n : ℕ) : ℝ≥0∞ := ⨆ d, reach r N x y d n

theorem chance_zero (x y : ℝ≥0∞) : chance r N x y 0 = x :=
  le_antisymm (iSup_le fun d => by cases d <;> simp [reach]) (le_iSup (fun d => reach r N x y d 0) 1)

theorem chance_top (hN : 0 < N) (x y : ℝ≥0∞) : chance r N x y N = y := by
  obtain ⟨N, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  exact le_antisymm (iSup_le fun d => by cases d <;> simp [reach]) ((le_of_eq (by simp [reach])).trans (le_iSup (fun d => reach r (N+1) x y d (N+1)) 1))

theorem chance_inside (x y : ℝ≥0∞) {n : ℕ} (h : n+1 ≠ N) : chance r N x y (n+1) = r.weigh (chance r N x y) n := by
  have step d : reach r N x y (d+1) (n+1) = r.weigh (reach r N x y d) n := by simp [reach, h]
  rw [show r.weigh (chance r N x y) n = ⨆ d, r.weigh (reach r N x y d) n from (Row.weigh_iSup (reach_mono x y) n r)]
  refine le_antisymm (iSup_le fun d => ?_) (iSup_le fun d => ?_)
  · cases d with
    | zero => exact zero_le _
    | succ d => rw [step]; exact le_iSup (fun d => r.weigh (reach r N x y d) n) d
  · rw [← step]; exact le_iSup (fun d => reach r N x y d (n+1)) (d+1)

namespace Row

/-- A call goes up. -/
def rises : Row → Bool
  | .call _ d | .plain d => d == 2
  | .add a b => a.rises || b.rises

theorem visit_rises {v : ℕ → Set α} (n : ℕ) : ∀ r : Row, r.rises = true → v (n+2) ⊆ r.visit v n
  | .call _ d, h => by obtain rfl : d = 2 := by simpa [rises] using h
                       exact le_rfl
  | .plain d, h => by obtain rfl : d = 2 := by simpa [rises] using h
                      exact le_rfl
  | .add a b, h => by
    rcases Bool.or_eq_true _ _ |>.mp h with h | h
    · exact (visit_rises n a h).trans Set.subset_union_left
    · exact (visit_rises n b h).trans Set.subset_union_right

theorem run_rises {k : ℕ → Option (D α)} {n : ℕ} (h : k (n+2) = none) : ∀ r : Row, r.rises = true → r.run k n = none
  | .call _ d, s => by
    obtain rfl : d = 2 := by simpa [rises] using s
    show scaleValue _ (k (n+2)) = none
    rw [h]; rfl
  | .plain d, s => by
    obtain rfl : d = 2 := by simpa [rises] using s
    exact h
  | .add a b, s => by
    show addValue (a.run k n) (b.run k n) = none
    rcases Bool.or_eq_true _ _ |>.mp s with s | s
    · rw [run_rises h a s]; rfl
    · rw [run_rises h b s]; cases a.run k n <;> rfl

theorem weigh_one (h : ℕ → ℝ≥0∞) (one : ∀ m, h m = 1) (n : ℕ) (r : Row) (pos : r.Positive) (s : r.short = true) (total : r.part 0 + r.part 1 + r.part 2 = 1) :
    r.weigh h n = 1 := by
  obtain ⟨f, e⟩ := r.weigh_real (u := h) (fun m => by rw [one]; exact ENNReal.one_ne_top) n pos
  rw [← ENNReal.ofReal_toReal f, e, r.mean_parts _ n s]
  simp only [one, ENNReal.toReal_one, mul_one, total, ENNReal.ofReal_one]

theorem weigh_apart (x y : ℕ → ℝ≥0∞) (c d : ℝ≥0∞) (n : ℕ) : ∀ r : Row, r.weigh (fun m => x m * c + y m * d) n = r.weigh x n * c + r.weigh y n * d
  | .call w e => by simp only [weigh]; ring
  | .plain e => rfl
  | .add a b => by show a.weigh _ n + b.weigh _ n = _
                   rw [weigh_apart x y c d n a, weigh_apart x y c d n b]; simp only [weigh]; ring

end Row

section Ruin
variable {f : (ℕ → Option (D α)) → Option (ℕ → Option (D α))} {a b : α}

private def body (f : (ℕ → Option (D α)) → Option (ℕ → Option (D α))) := fun k y => (f k).bind (· y)

theorem ruin_track (hN : 0 < N) (zero : ∀ k, (f k).bind (· 0) = some (.dirac a)) (top : ∀ k, (f k).bind (· N) = some (.dirac b))
    (inside : ∀ k n, n+1 < N → (f k).bind (· (n+1)) = r.run k n) (pos : r.Positive) (s : r.short = true) {n : ℕ} (hn : n ≤ N) :
    Approximates (fun d => iterateKernel (body f) d n) (fun d => (fun y => reach r N 1 0 d n * atom a y + reach r N 0 1 d n * atom b y, seen r N a b d n)) := by
  refine ⟨fun d g h => ⟨fun y => add_le_add (mul_le_mul_right' (reach_mono 1 0 n h) _) (mul_le_mul_right' (reach_mono 0 1 n h) _), seen_mono a b n h⟩, fun d => ?_⟩
  induction d generalizing n with
  | zero => exact ⟨.zero, rfl, by simpa [reach] using Represents.zero, visited_zero⟩
  | succ d ih =>
    cases n with
    | zero => exact ⟨.dirac a, zero _, by simpa [reach] using Represents.dirac a, visited_dirac a⟩
    | succ n =>
      by_cases h : n+1 = N
      · subst h
        exact ⟨.dirac b, top _, by simpa [reach] using Represents.dirac b, by simp [seen, visited_dirac]⟩
      · have h' : n+1 < N := lt_of_le_of_ne hn h
        obtain ⟨g, hg, h1, h2⟩ := Row.run_within (n := n) (fun m hm => ih (n := m) (by omega)) r s pos
        refine ⟨g, (inside _ n h').trans hg, ?_, by rw [h2]; simp [seen, h]⟩
        rw [show (fun y => r.weigh (fun m => reach r N 1 0 d m * atom a y + reach r N 0 1 d m * atom b y) n) =
          fun y => r.weigh (reach r N 1 0 d) n * atom a y + r.weigh (reach r N 0 1 d) n * atom b y from funext fun y => r.weigh_apart _ _ _ _ n] at h1
        simpa [reach, h] using h1

theorem ruin_chance (hN : 0 < N) (pos : r.Positive) (s : r.short = true) (total : r.part 0 + r.part 1 + r.part 2 = 1) (moves : 0 < r.part 0 + r.part 2)
    {H : ℕ → ℝ} (H0 : H 0 = 0) (HN : H N = 1) (eH : ∀ n, n+1 < N → H (n+1) = r.part 0 * H n + r.part 1 * H (n+1) + r.part 2 * H (n+2)) {n : ℕ} (hn : n ≤ N) :
    0 ≤ H n ∧ 0 ≤ 1 - H n ∧ chance r N 1 0 n = ENNReal.ofReal (1 - H n) ∧ chance r N 0 1 n = ENNReal.ofReal (H n) := by
  have bound (x y : ℝ≥0∞) (hx : x ≤ 1) (hy : y ≤ 1) d : ∀ n, reach r N x y d n ≤ 1 := by
    induction d with
    | zero => exact fun _ => zero_le _
    | succ d ih => rintro (_ | n)
                   · exact hx
                   · show (if n+1 = N then y else r.weigh (reach r N x y d) n) ≤ 1
                     split
                     · exact hy
                     · exact (r.weigh_mono ih n).trans_eq (Row.weigh_one _ (fun _ => rfl) n r pos s total)
  have fin (x y : ℝ≥0∞) (hx : x ≤ 1) (hy : y ≤ 1) n : chance r N x y n ≠ ∞ :=
    ((iSup_le fun d => bound x y hx hy d n).trans_lt ENNReal.one_lt_top).ne
  have real (x y : ℝ≥0∞) (hx : x ≤ 1) (hy : y ≤ 1) n (h : n+1 < N) : (chance r N x y (n+1)).toReal =
      r.part 0 * (chance r N x y n).toReal + r.part 1 * (chance r N x y (n+1)).toReal + r.part 2 * (chance r N x y (n+2)).toReal := by
    conv_lhs => rw [chance_inside x y h.ne, (r.weigh_real (fun m => fin x y hx hy m) n pos).2, r.mean_parts _ n s]
  have eq1 := ends_agree (r.part_nonneg 0 pos) (r.part_nonneg 2 pos) total moves (h := fun n => (chance r N 0 1 n).toReal) (H := H) (N := N)
    (by simp [chance_zero, H0]) (by simp [chance_top hN, HN]) (real 0 1 zero_le_one le_rfl) eH n hn
  have eq0 := ends_agree (r.part_nonneg 0 pos) (r.part_nonneg 2 pos) total moves (h := fun n => 1 - (chance r N 1 0 n).toReal) (H := H) (N := N)
    (by simp [chance_zero, H0]) (by simp [chance_top hN, HN]) (fun n h => by
      have := real 1 0 le_rfl zero_le_one n h
      show 1 - (chance r N 1 0 (n+1)).toReal = _
      linear_combination -this - total) eH n hn
  have eq1 : (chance r N 0 1 n).toReal = H n := eq1
  have eq0 : (chance r N 1 0 n).toReal = 1 - H n := by linarith [show 1 - (chance r N 1 0 n).toReal = H n from eq0]
  exact ⟨eq1 ▸ ENNReal.toReal_nonneg, eq0 ▸ ENNReal.toReal_nonneg, by rw [← eq0, ENNReal.ofReal_toReal (fin 1 0 le_rfl zero_le_one n)],
    by rw [← eq1, ENNReal.ofReal_toReal (fin 0 1 zero_le_one le_rfl n)]⟩

theorem ruin_seen (falls : r.falls = true) (rises : r.rises = true) {n : ℕ} (h0 : 0 < n) (hn : n < N) :
    (⨆ d, seen r N a b d n) = {a, b} := by
  have within d : ∀ n, seen r N a b d n ⊆ {a, b} := by
    induction d with
    | zero => exact fun _ => Set.empty_subset _
    | succ d ih => rintro (_ | n)
                   · exact Set.singleton_subset_iff.mpr (Or.inl rfl)
                   · show (if n+1 = N then {b} else r.visit (seen r N a b d) n) ⊆ {a, b}
                     split
                     · exact Set.singleton_subset_iff.mpr (Or.inr rfl)
                     · exact r.visit_within ih n
  have low : ∀ n, n < N → a ∈ seen r N a b (n+1) n := by
    intro n
    induction n with
    | zero => exact fun _ => rfl
    | succ n ih =>
      intro h
      show a ∈ if n+1 = N then {b} else r.visit (seen r N a b (n+1)) n
      rw [if_neg h.ne]; exact r.visit_falls n falls (ih (Nat.lt_of_succ_lt h))
  have high : ∀ j n, 0 < n → n + j = N → b ∈ seen r N a b (j+1) n := by
    intro j
    induction j with
    | zero => rintro (_ | n) h e
              · exact absurd h (Nat.lt_irrefl 0)
              · show b ∈ if n+1 = N then {b} else r.visit (seen r N a b 0) n
                rw [if_pos (by simpa using e)]; rfl
    | succ j ih => rintro (_ | n) h e
                   · exact absurd h (Nat.lt_irrefl 0)
                   · show b ∈ if n+1 = N then {b} else r.visit (seen r N a b (j+1)) n
                     rw [if_neg (by omega)]; exact r.visit_rises n rises (ih (n+2) (by omega) (by omega))
  refine le_antisymm (iSup_le fun d => within d n) ?_
  rw [Set.iSup_eq_iUnion]
  rintro y (rfl | rfl)
  · exact Set.mem_iUnion.mpr ⟨n+1, low n hn⟩
  · exact Set.mem_iUnion.mpr ⟨N-n+1, high (N-n) n h0 (by omega)⟩

/-- Between the ends the value is a mixture of those there. -/
theorem ruin_value (hN : 0 < N) (zero : ∀ k, (f k).bind (· 0) = some (.dirac a)) (top : ∀ k, (f k).bind (· N) = some (.dirac b))
    (inside : ∀ k n, n+1 < N → (f k).bind (· (n+1)) = r.run k n) (pos : r.Positive) (s : r.short = true) (falls : r.falls = true) (rises : r.rises = true)
    (total : r.part 0 + r.part 1 + r.part 2 = 1) (moves : 0 < r.part 0 + r.part 2) {H : ℕ → ℝ} (H0 : H 0 = 0) (HN : H N = 1)
    (eH : ∀ n, n+1 < N → H (n+1) = r.part 0 * H n + r.part 1 * H (n+1) + r.part 2 * H (n+2)) {n : ℕ} (h0 : 0 < n) (hn : n < N) (t : α → Option ℝ) :
    ((functionValue (some f)).bind (· n)).bind (fun d => integrate d t) = integrate (.add (.scale (1 - H n) (.dirac a)) (.scale (H n) (.dirac b))) t := by
  have track := ruin_track hN zero top inside pos s hn.le
  obtain ⟨p1, p0, e0, e1⟩ := ruin_chance hN pos s total moves H0 HN eH hn.le
  -- The limit of the stages.
  have limit : (⨆ d, ((fun y => reach r N 1 0 d n * atom a y + reach r N 0 1 d n * atom b y, seen r N a b d n) : Model α)) =
      (fun y => ENNReal.ofReal (1 - H n) * atom a y + ENNReal.ofReal (H n) * atom b y, {a, b}) := by
    apply Prod.ext
    · funext y
      rw [Prod.fst_iSup, iSup_apply]
      show ⨆ d, (reach r N 1 0 d n * atom a y + reach r N 0 1 d n * atom b y) = _
      rw [← ENNReal.iSup_add_iSup_of_monotone (fun _ _ h => mul_le_mul_right' (reach_mono 1 0 n h) _) (fun _ _ h => mul_le_mul_right' (reach_mono 0 1 n h) _),
        ← ENNReal.iSup_mul, ← ENNReal.iSup_mul, show (⨆ d, reach r N 1 0 d n) = chance r N 1 0 n from rfl, show (⨆ d, reach r N 0 1 d n) = chance r N 0 1 n from rfl, e0, e1]
    · rw [Prod.snd_iSup]; exact ruin_seen falls rises h0 hn
  have answer : Presents (.add (.scale (1 - H n) (.dirac a)) (.scale (H n) (.dirac b))) (⨆ d, ((fun y => reach r N 1 0 d n * atom a y + reach r N 0 1 d n * atom b y, seen r N a b d n) : Model α)) := by
    rw [limit]
    exact ⟨((Represents.dirac a).scale p0).add ((Represents.dirac b).scale p1), by rw [visited_add, visited_scale, visited_scale, visited_dirac, visited_dirac]; rfl⟩
  have agree : ∀ d n, n ≤ N → ∀ c, Recursion.iterate f d n = some c → iterateKernel (body f) d n = some c := by
    intro d
    induction d with
    | zero => exact fun n _ c h => Option.noConfusion h
    | succ d ih =>
      rintro (_ | n) hn c h
      · exact (zero _).trans ((zero _).symm.trans h)
      · by_cases e : n+1 = N
        · subst e; exact (top _).trans ((top _).symm.trans h)
        · have hn : n+1 < N := lt_of_le_of_ne hn e
          have h : r.run (fun m => Recursion.iterate f d m) n = some c := (inside _ n hn).symm.trans h
          exact (inside _ n hn).trans (r.run_agrees (fun m hm e he => ih m (by omega) e he) s c h)
  -- The value has the limit as its model.
  obtain ⟨z, hz, model⟩ : ∃ z, (functionValue (some f)).bind (· n) = some z ∧ Presents z (⨆ d, ((fun y => reach r N 1 0 d n * atom a y + reach r N 0 1 d n * atom b y, seen r N a b d n) : Model α)) := by
    show ∃ z, ((Recursion.settle (fun d => Recursion.iterate f d n)).orElse fun _ => kernelValueAt (body f) n) = some z ∧ _
    by_cases done : ∃ z, ∃ M, ∀ d ≥ M, Recursion.iterate f d n = some z
    · obtain ⟨z, M, final⟩ := done
      rw [Recursion.settle_eq_some M final]
      refine ⟨z, rfl, ?_⟩
      have same (d) (hd : M ≤ d) : Presents z (((fun y => reach r N 1 0 d n * atom a y + reach r N 0 1 d n * atom b y, seen r N a b d n) : Model α)) := by
        obtain ⟨u, eu, hu⟩ := track.2 d
        obtain rfl := Option.some.inj (eu.symm.trans (agree d n hn.le z (final d hd)))
        exact hu
      have eq (d) (hd : M ≤ d) := ((same d hd).eq_iff (same M le_rfl)).mpr (fun _ => rfl)
      rw [show (⨆ d, ((fun y => reach r N 1 0 d n * atom a y + reach r N 0 1 d n * atom b y, seen r N a b d n) : Model α)) = _ from
        le_antisymm (iSup_le fun d => (track.1 (le_max_left d M)).trans_eq (eq _ (le_max_right d M)))
          (le_iSup (fun d => ((fun y => reach r N 1 0 d n * atom a y + reach r N 0 1 d n * atom b y, seen r N a b d n) : Model α)) M)]
      exact same M le_rfl
    · rw [Recursion.settle_eq_none done]
      obtain ⟨z, ez, hz⟩ := realize_presents answer
      exact ⟨z, show limitValue _ = some z by rw [limitValue_eq track, realizeChain_of_some ez], hz⟩
  rw [hz]; exact (model.eq_iff answer).mp rfl t

/-- With no value at an end there is none in between. -/
theorem ruin_missing {a b : Option α} (zero : ∀ k, (f k).bind (· 0) = diracValue a) (top : ∀ k, (f k).bind (· N) = diracValue b)
    (inside : ∀ k n, n+1 < N → (f k).bind (· (n+1)) = r.run k n) (falls : r.falls = true) (rises : r.rises = true)
    (missing : a = none ∨ b = none) {n : ℕ} (h0 : 0 < n) (hn : n < N) : (functionValue (some f)).bind (· n) = none := by
  suffices both : (∀ d, Recursion.iterate f d n = none) ∧ ∃ d, iterateKernel (body f) d n = none by
    obtain ⟨flat, d, h⟩ := both
    show ((Recursion.settle (fun d => Recursion.iterate f d n)).orElse fun _ => kernelValueAt (body f) n) = _
    rw [Recursion.settle_eq_none (by rintro ⟨v, M, h⟩; exact Option.noConfusion ((flat M).symm.trans (h M le_rfl)))]
    exact limitValue_missing h
  rcases missing with rfl | rfl
  · have low : ∀ n, n < N → (∀ d, Recursion.iterate f d n = none) ∧ iterateKernel (body f) (n+1) n = none := by
      intro n
      induction n with
      | zero => exact fun _ => ⟨fun d => by cases d <;> [rfl; exact zero _], zero _⟩
      | succ n ih =>
        intro h
        obtain ⟨i1, i2⟩ := ih (Nat.lt_of_succ_lt h)
        exact ⟨fun d => by cases d <;> [rfl; exact (inside _ n h).trans (r.run_falls (i1 _) falls)], (inside _ n h).trans (r.run_falls i2 falls)⟩
    exact ⟨(low n hn).1, _, (low n hn).2⟩
  · have high : ∀ j n, 0 < n → n + j = N → (∀ d, Recursion.iterate f d n = none) ∧ iterateKernel (body f) (j+1) n = none := by
      intro j
      induction j with
      | zero => intro n h e
                obtain rfl : n = N := by simpa using e
                exact ⟨fun d => by cases d <;> [rfl; exact top _], top _⟩
      | succ j ih => rintro (_ | n) h e
                     · exact absurd h (Nat.lt_irrefl 0)
                     · have hn : n+1 < N := by omega
                       obtain ⟨i1, i2⟩ := ih (n+2) (by omega) (by omega)
                       exact ⟨fun d => by cases d <;> [rfl; exact (inside _ n hn).trans (r.run_rises (i1 _) rises)], (inside _ n hn).trans (r.run_rises i2 rises)⟩
    exact ⟨(high (N-n) n h0 (by omega)).1, _, (high (N-n) n h0 (by omega)).2⟩

/-- An observation of the walk, as that of the mixture. -/
theorem ruin_observed {a b : Option α} (hN : 0 < N) (zero : ∀ k, (f k).bind (· 0) = diracValue a) (top : ∀ k, (f k).bind (· N) = diracValue b)
    (inside : ∀ k n, n+1 < N → (f k).bind (· (n+1)) = r.run k n) (pos : r.Positive) (s : r.short = true) (falls : r.falls = true) (rises : r.rises = true)
    (total : r.part 0 + r.part 1 + r.part 2 = 1) (moves : 0 < r.part 0 + r.part 2) {H : ℕ → ℝ} (H0 : H 0 = 0) (HN : H N = 1)
    (eH : ∀ n, n+1 < N → H (n+1) = r.part 0 * H n + r.part 1 * H (n+1) + r.part 2 * H (n+2)) {G : ℕ → Option (D α)} (G0 : G 0 = diracValue a) (GN : G N = diracValue b)
    (Gi : ∀ n, 0 < n → n < N → G n = addValue (scaleValue (some (1 - H n)) (diracValue a)) (scaleValue (some (H n)) (diracValue b)))
    (beyond : ∀ n, N < n → (functionValue (some f)).bind (· n) = G n) (w : Option (α → Option ℝ)) (x : Option ℕ) :
    massValue (weightValue w ((functionValue (some f)).bind (fun g => x.bind g))) = massValue (weightValue w (x.bind G)) := by
  cases w with
  | none => rfl
  | some t =>
    rw [mass_weight_test, mass_weight_test]
    cases x with
    | none => rfl
    | some n =>
      show ((functionValue (some f)).bind (· n)).bind (fun d => integrate d t) = (G n).bind (fun d => integrate d t)
      rcases Nat.eq_zero_or_pos n with rfl | h0
      · rw [value_first f 0 zero, G0]
      rcases lt_trichotomy n N with hn | rfl | hn
      · rw [Gi n h0 hn]
        by_cases missing : a = none ∨ b = none
        · rw [ruin_missing zero top inside falls rises missing h0 hn]
          rcases missing with rfl | rfl
          · rfl
          · cases a <;> rfl
        · obtain ⟨m1, m2⟩ := not_or.mp missing
          obtain ⟨a, rfl⟩ := Option.ne_none_iff_exists'.mp m1
          obtain ⟨b, rfl⟩ := Option.ne_none_iff_exists'.mp m2
          exact ruin_value hN zero top inside pos s falls rises total moves H0 HN eH h0 hn t
      · rw [value_first f n top, GN]
      · rw [beyond n hn]

end Ruin

/-! The answers as the engine writes them, for a number N that is a term. -/

/-- The real number of a natural. -/
abbrev asReal (x : Option ℕ) : Option ℝ := Functions.castQR.apply (Functions.castZQ.apply (Functions.castNZ.apply x))

theorem asReal_some (n : ℕ) : asReal (some n) = some (n:ℝ) := by simp [asReal, Function1.apply, Functions.castQR, Functions.castZQ, Functions.castNZ]

/-- A chance H and the rest. -/
abbrev mixture (o m c : Option ℝ) (a b : Option α) : Option (D α) :=
  addValue (scaleValue (Value.add o (Value.mul m c)) (diracValue a)) (scaleValue c (diracValue b))

theorem mixture_some {o m c : Option ℝ} (ho : o = some ((1:ℚ):ℝ)) (hm : m = some ((-1:ℚ):ℝ)) {h : ℝ} (hc : c = some h) (a b : Option α) :
    mixture o m c a b = addValue (scaleValue (some (1 - h)) (diracValue a)) (scaleValue (some h) (diracValue b)) := by
  subst ho hm hc; simp [mixture, Value.add, Value.mul, sub_eq_add_neg]

/-- The answer by the place of its argument. -/
abbrev byPlace (N : Option ℕ) (A B : Option (D α)) (M C : ℕ → Option (D α)) (n : ℕ) : Option (D α) :=
  Binding.conditionalValue (Value.not (Functions.nonzeroN.apply (some n))) A
    (Binding.conditionalValue (Functions.ltN.apply (some n) N) (M n) (Binding.conditionalValue (Functions.leN.apply (some n) N) B (C n)))

section Written
variable {f : (ℕ → Option (D α)) → Option (ℕ → Option (D α))} {a b : Option α} {N i : Option ℕ} {M C : ℕ → Option (D α)}

theorem ruin_by_place (r : Row) (positive : Functions.nonzeroN.apply N = some true) (hi : i = some 1)
    (zero : ∀ k, (f k).bind (· 0) = diracValue a) (top : ∀ k, (f k).bind (fun h => N.bind h) = diracValue b)
    (inside : ∀ k n, Binding.guardValue (Functions.ltN.apply (Functions.addN.apply (some n) i) N) ((f k).bind (fun h => (Functions.addN.apply (some n) i).bind h)) =
      Binding.guardValue (Functions.ltN.apply (Functions.addN.apply (some n) i) N) (r.run k n))
    (pos : r.Positive) (s : r.short = true) (falls : r.falls = true) (rises : r.rises = true)
    (total : r.part 0 + r.part 1 + r.part 2 = 1) (moves : 0 < r.part 0 + r.part 2) (H : ℕ → ℕ → ℝ)
    (solves : ∀ K, 0 < K → H K 0 = 0 ∧ H K K = 1 ∧ ∀ n, n+1 < K → H K (n+1) = r.part 0 * H K n + r.part 1 * H K (n+1) + r.part 2 * H K (n+2))
    (between : ∀ K, 0 < K → N = some K → ∀ n, n < K → M n = addValue (scaleValue (some (1 - H K n)) (diracValue a)) (scaleValue (some (H K n)) (diracValue b)))
    (beyond : ∀ K, N = some K → ∀ n, K < n → (functionValue (some f)).bind (· n) = C n) (w : Option (α → Option ℝ)) (x : Option ℕ) :
    massValue (weightValue w ((functionValue (some f)).bind (fun g => x.bind g))) = massValue (weightValue w (x.bind (byPlace N (diracValue a) (diracValue b) M C))) := by
  subst hi
  cases N with
  | none => exact Option.noConfusion positive
  | some K =>
    have hK : 0 < K := by simpa [Function1.apply, Functions.nonzeroN, Nat.pos_iff_ne_zero] using positive
    obtain ⟨H0, HK, eH⟩ := solves K hK
    refine ruin_observed (r := r) (N := K) (H := H K) hK zero top (fun k n hn => ?_) pos s falls rises total moves H0 HK eH ?_ ?_ (fun n h0 hn => ?_) (fun n hn => ?_) w x
    · have := inside k n
      have c : Functions.ltN.apply (Functions.addN.apply (some n) (some 1)) (some K) = some true := by simp [Function2.apply, Functions.ltN, Functions.addN, hn]
      rw [c] at this
      have state : Functions.addN.apply (some n) (some 1) = some (n+1) := by simp [Function2.apply, Functions.addN]
      rw [state] at this
      exact this
    · simp [byPlace, Function1.apply, Functions.nonzeroN, Value.not, Binding.conditionalValue]
    · simp [byPlace, Function1.apply, Function2.apply, Functions.nonzeroN, Functions.ltN, Functions.leN, Value.not, Binding.conditionalValue, hK.ne']
    · rw [← between K hK rfl n hn]
      simp [byPlace, Function1.apply, Function2.apply, Functions.nonzeroN, Functions.ltN, Value.not, Binding.conditionalValue, h0.ne', hn]
    · rw [beyond K rfl n hn]
      simp [byPlace, Function1.apply, Function2.apply, Functions.nonzeroN, Functions.ltN, Functions.leN, Value.not, Binding.conditionalValue, (Nat.zero_lt_of_lt hn).ne', not_lt.mpr hn.le, not_le.mpr hn]

theorem beyond_call (N : Option ℕ) (k : ℕ → Option (D α)) (n d : ℕ) {j : ℕ} {e : Option ℕ} (h : e = some j) (hj : j = d) :
    (Functions.addN.apply N (Functions.addN.apply (some n) e)).bind k = (Functions.addN.apply N (some (n+d))).bind k := by
  subst h hj; simp [Function2.apply, Functions.addN]

/-- The states above N as the engine writes them, m+(N+d) for a number N and N+m+d else. -/
theorem at_beyond {ι β : Type} {F : Option (ι → Option β)} {s t : Option ι} {v : Option β} (h : s = t) (e : F.bind (fun g => s.bind g) = v) :
    F.bind (fun g => t.bind g) = v := by subst h; exact e
theorem sum_state (a b : ℕ) : Functions.addN.apply (some a) (some b) = some (a+b) := by simp [Function2.apply, Functions.addN]
theorem literal_state {N a i : Option ℕ} {x y : ℕ} (hN : N = some x) (ha : a = some y) (hi : i = some 1) (h : y = x+1) (n : ℕ) :
    Functions.addN.apply (some n) a = Functions.addN.apply N (Functions.addN.apply (some n) i) := by
  subst hN ha hi h; rw [sum_state, sum_state, sum_state]; congr 1; omega
theorem symbol_state (N i : Option ℕ) (n : ℕ) :
    Functions.addN.apply (Functions.addN.apply N (some n)) i = Functions.addN.apply N (Functions.addN.apply (some n) i) := by
  cases N <;> cases i <;> simp [Function2.apply, Functions.addN, Nat.add_assoc]
theorem literal_call {N a : Option ℕ} {x y d : ℕ} (hN : N = some x) (ha : a = some y) (h : y = x+d) (k : ℕ → Option (D α)) (n : ℕ) :
    (Functions.addN.apply (some n) a).bind k = (Functions.addN.apply N (some (n+d))).bind k := by
  subst hN ha h; rw [sum_state, sum_state, show n+(x+d) = x+(n+d) by omega]
theorem symbol_call (N : Option ℕ) (k : ℕ → Option (D α)) (n d : ℕ) {j : ℕ} {e : Option ℕ} (h : e = some j) (hj : j = d) :
    (Functions.addN.apply (Functions.addN.apply N (some n)) e).bind k = (Functions.addN.apply N (some (n+d))).bind k := by
  subst h hj; cases N <;> simp [Function2.apply, Functions.addN, Nat.add_assoc]

/-- What holds in a branch of a conditional. -/
theorem given {β : Type} {t : Option Bool} {x y z : Option β} (h : Binding.conditionalValue t x z = Binding.conditionalValue t y z) :
    Binding.guardValue t x = Binding.guardValue t y := by
  rcases t with _ | _ | _
  · rfl
  · rfl
  · exact h

/-- Above N where it is over there too. -/
theorem beyond_over {S : ℕ → Option (D α)} (hi : i = some 1) (h : ∀ k n, (f k).bind (fun g => (Functions.addN.apply N (Functions.addN.apply (some n) i)).bind g) = S n) :
    ∀ K, N = some K → ∀ n, K < n → (functionValue (some f)).bind (· n) = (Functions.subN.apply (some n) (Functions.addN.apply N i)).bind S := by
  rintro K rfl n hn
  subst hi
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hn
  have e : K + m + 1 - (K + 1) = m := by omega
  have l : K + 1 ≤ K + m + 1 := by omega
  rw [value_first f (K+m+1) (v := S m) (fun k => by simpa [Function2.apply, Functions.addN, Nat.add_assoc] using h k m)]
  simp [Function2.apply, Functions.addN, Functions.subN, l, e]

/-- Above N where it comes down to N. -/
theorem beyond_below (r : Data) (hi : i = some 1) (top : ∀ k, (f k).bind (fun h => N.bind h) = diracValue b)
    (above : ∀ k n, (f k).bind (fun g => (Functions.addN.apply N (Functions.addN.apply (some n) i)).bind g) = r.row.run (fun m => (Functions.addN.apply N (some m)).bind k) n)
    {D l h : ℚ} {p : ℚ × ℚ} (valid : r.check D l h p = true) {y : Option ℝ} (hy : y = some (real D p)) :
    ∀ K, N = some K → ∀ n, K < n → (functionValue (some f)).bind (· n) = scaleValue (Functions.powRN.apply y (Functions.subN.apply (some n) N)) (diracValue b) := by
  rintro K rfl n hn
  subst hi
  obtain ⟨pos, falls, stays, lo, hi, fix, least⟩ := Data.check_root valid
  have succ : ∀ k n, (f k).bind (· ((Edge.nat K).state (n+1))) = r.row.run (fun m => k ((Edge.nat K).state m)) n := fun k n => by
    simpa [Function2.apply, Functions.addN] using above k n
  have place : n = (Edge.nat K).state (n-K) := by show n = K + (n-K); omega
  have n0 : n - K ≠ 0 := by omega
  conv_lhs => rw [place]
  cases b with
  | none => rw [missing_at (Edge.nat K).state f top succ falls stays]; simp [diracValue, scaleValue, Function2.apply, Functions.powRN, Functions.subN, hn.le, hy]
  | some b =>
    rw [value_at (Edge.nat K).state f b top succ pos falls stays lo fix least, if_neg (pow_lt_one₀ lo hi n0).ne]
    simp [diracValue, scaleValue, Function2.apply, Functions.powRN, Functions.subN, hn.le, hy]

theorem beyond_surely (r : Data) (hi : i = some 1) (top : ∀ k, (f k).bind (fun h => N.bind h) = diracValue b)
    (above : ∀ k n, (f k).bind (fun g => (Functions.addN.apply N (Functions.addN.apply (some n) i)).bind g) = r.row.run (fun m => (Functions.addN.apply N (some m)).bind k) n)
    (valid : r.sure = true) : ∀ K, N = some K → ∀ n, K < n → (functionValue (some f)).bind (· n) = diracValue b := by
  rintro K rfl n hn
  subst hi
  obtain ⟨pos, falls, stays, fix, least⟩ := Data.sure_root valid
  have succ : ∀ k n, (f k).bind (· ((Edge.nat K).state (n+1))) = r.row.run (fun m => k ((Edge.nat K).state m)) n := fun k n => by
    simpa [Function2.apply, Functions.addN] using above k n
  have place : n = (Edge.nat K).state (n-K) := by show n = K + (n-K); omega
  conv_lhs => rw [place]
  cases b with
  | none => rw [missing_at (Edge.nat K).state f top succ falls stays]; rfl
  | some b => rw [value_at (Edge.nat K).state f b top succ pos falls stays zero_le_one fix least]; simp [diracValue]

end Written

namespace Data

def part (e : ℕ) : Data → ℚ
  | .call w d => if d = e then w else 0
  | .plain d => if d = e then 1 else 0
  | .add a b => a.part e + b.part e

theorem part_row (e : ℕ) : ∀ r : Data, r.row.part e = (r.part e : ℝ)
  | .call w d => by simp only [row, Row.part, part]; split <;> simp
  | .plain d => by simp only [row, Row.part, part]; split <;> simp
  | .add a b => by simp only [row, Row.part, part, part_row e a, part_row e b]; push_cast; ring

/-- Offsets of two at most, a call that goes down and one that goes up. -/
def spans : Data → Bool × Bool × Bool
  | .call _ d | .plain d => (decide (d ≤ 2), d == 0, d == 2)
  | .add a b => (a.spans.1 && b.spans.1, a.spans.2.1 || b.spans.2.1, a.spans.2.2 || b.spans.2.2)

theorem spans_row : ∀ r : Data, r.spans = (r.row.short, r.row.falls, r.row.rises)
  | .call _ _ => rfl
  | .plain _ => rfl
  | .add a b => by simp only [spans, spans_row a, spans_row b]; rfl

/-- The weights add up to one, and x is the quotient of those of the steps down and up. -/
def ends (r : Data) (x : ℚ) : Bool :=
  r.positive && (r.spans == (true, true, true)) && decide (0 < r.part 2 ∧ 0 ≤ x ∧ r.part 0 = x * r.part 2 ∧ r.part 0 + r.part 1 + r.part 2 = 1)

theorem ends_row {r : Data} {x : ℚ} (h : r.ends x = true) : r.row.Positive ∧ r.row.short = true ∧ r.row.falls = true ∧ r.row.rises = true ∧
    0 < r.row.part 2 ∧ (0:ℝ) ≤ x ∧ r.row.part 0 = x * r.row.part 2 ∧ r.row.part 0 + r.row.part 1 + r.row.part 2 = 1 := by
  simp only [ends, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, spans_row, Prod.mk.injEq] at h
  obtain ⟨⟨pos, s, f, u⟩, h2, hx, e, one⟩ := h
  simp only [part_row]
  exact ⟨r.positive_row pos, s, f, u, by exact_mod_cast h2, by exact_mod_cast hx, by exact_mod_cast e, by exact_mod_cast one⟩

end Data

/-- The chance n/K for equal weights of the steps, and by the powers of their quotient. -/
theorem fair_solves {w s v : ℝ} (one : w + s + v = 1) (same : w = v) {K : ℕ} (hK : 0 < K) :
    ((0:ℕ):ℝ) * (K:ℝ)⁻¹ = 0 ∧ (K:ℝ) * (K:ℝ)⁻¹ = 1 ∧ ∀ n, n+1 < K → ((n+1:ℕ):ℝ) * (K:ℝ)⁻¹ = w * ((n:ℝ) * (K:ℝ)⁻¹) + s * (((n+1:ℕ):ℝ) * (K:ℝ)⁻¹) + v * (((n+2:ℕ):ℝ) * (K:ℝ)⁻¹) := by
  have k : (K:ℝ) ≠ 0 := by exact_mod_cast hK.ne'
  refine ⟨by simp, mul_inv_cancel₀ k, fun n _ => ?_⟩
  subst same
  push_cast
  have e : s = 1 - w - w := by linarith
  rw [e]; ring

theorem ratio_solves {w s v x : ℝ} (one : w + s + v = 1) (hx : 0 ≤ x) (h1 : x ≠ 1) (quotient : w = x * v) {K : ℕ} (hK : 0 < K) :
    (1 - x^0) * (1 - x^K)⁻¹ = 0 ∧ (1 - x^K) * (1 - x^K)⁻¹ = 1 ∧ ∀ n, n+1 < K → (1 - x^(n+1)) * (1 - x^K)⁻¹ =
      w * ((1 - x^n) * (1 - x^K)⁻¹) + s * ((1 - x^(n+1)) * (1 - x^K)⁻¹) + v * ((1 - x^(n+2)) * (1 - x^K)⁻¹) := by
  have k : 1 - x^K ≠ 0 := sub_ne_zero.mpr (fun h => h1 ((pow_eq_one_iff_of_nonneg hx hK.ne').mp h.symm))
  refine ⟨by simp, mul_inv_cancel₀ k, fun n _ => ?_⟩
  have e : s = 1 - x*v - v := by linarith
  rw [quotient, e, pow_succ, pow_succ, pow_succ]; ring

section Written
variable {f : (ℕ → Option (D α)) → Option (ℕ → Option (D α))} {a b : Option α} {N i : Option ℕ} {C : ℕ → Option (D α)} {o m : Option ℝ}

/-- With the literal weights of the rows. -/
theorem ruin_fair (r : Data) (valid : r.ends 1 = true) (ho : o = some ((1:ℚ):ℝ)) (hm : m = some ((-1:ℚ):ℝ)) (positive : Functions.nonzeroN.apply N = some true) (hi : i = some 1)
    (zero : ∀ k, (f k).bind (· 0) = diracValue a) (top : ∀ k, (f k).bind (fun h => N.bind h) = diracValue b)
    (inside : ∀ k n, Binding.guardValue (Functions.ltN.apply (Functions.addN.apply (some n) i) N) ((f k).bind (fun h => (Functions.addN.apply (some n) i).bind h)) =
      Binding.guardValue (Functions.ltN.apply (Functions.addN.apply (some n) i) N) (r.row.run k n))
    (beyond : ∀ K, N = some K → ∀ n, K < n → (functionValue (some f)).bind (· n) = C n) (w : Option (α → Option ℝ)) (x : Option ℕ) :
    massValue (weightValue w ((functionValue (some f)).bind (fun g => x.bind g))) = massValue (weightValue w (x.bind (byPlace N (diracValue a) (diracValue b)
      (fun n => mixture o m (Value.mul (asReal (some n)) (Value.inv (asReal N))) a b) C))) := by
  obtain ⟨pos, s, falls, rises, h2, _, e, one⟩ := Data.ends_row valid
  have e : r.row.part 0 = r.row.part 2 := by simpa using e
  refine ruin_by_place r.row positive hi zero top inside pos s falls rises one (by rw [e]; linarith) (fun K n => (n:ℝ) * (K:ℝ)⁻¹) (fun K hK => fair_solves one e hK) ?_ beyond w x
  rintro K hK rfl n _
  have k : (K:ℝ) ≠ 0 := by exact_mod_cast hK.ne'
  exact mixture_some ho hm (by rw [asReal_some, asReal_some]; simp [Value.mul, Value.inv, k]) a b

theorem ruin_ratio (r : Data) {q : ℚ} (valid : r.ends q = true) (h1 : (decide (q ≠ 1)) = true) (ho : o = some ((1:ℚ):ℝ)) (hm : m = some ((-1:ℚ):ℝ)) {y : Option ℝ} (hy : y = some (q:ℝ))
    (positive : Functions.nonzeroN.apply N = some true) (hi : i = some 1)
    (zero : ∀ k, (f k).bind (· 0) = diracValue a) (top : ∀ k, (f k).bind (fun h => N.bind h) = diracValue b)
    (inside : ∀ k n, Binding.guardValue (Functions.ltN.apply (Functions.addN.apply (some n) i) N) ((f k).bind (fun h => (Functions.addN.apply (some n) i).bind h)) =
      Binding.guardValue (Functions.ltN.apply (Functions.addN.apply (some n) i) N) (r.row.run k n))
    (beyond : ∀ K, N = some K → ∀ n, K < n → (functionValue (some f)).bind (· n) = C n) (w : Option (α → Option ℝ)) (x : Option ℕ) :
    massValue (weightValue w ((functionValue (some f)).bind (fun g => x.bind g))) = massValue (weightValue w (x.bind (byPlace N (diracValue a) (diracValue b)
      (fun n => mixture o m (Value.mul (Value.add o (Value.mul m (Functions.powRN.apply y (some n)))) (Value.inv (Value.add o (Value.mul m (Functions.powRN.apply y N))))) a b) C))) := by
  obtain ⟨pos, s, falls, rises, h2, hq, e, one⟩ := Data.ends_row valid
  have h1 : (q:ℝ) ≠ 1 := by exact_mod_cast of_decide_eq_true h1
  refine ruin_by_place r.row positive hi zero top inside pos s falls rises one (by have := r.row.part_nonneg 0 pos; linarith)
    (fun K n => (1 - (q:ℝ)^n) * (1 - (q:ℝ)^K)⁻¹) (fun K hK => ratio_solves one hq h1 e hK) ?_ beyond w x
  rintro K hK rfl n _
  have k : 1 - (q:ℝ)^K ≠ 0 := sub_ne_zero.mpr (fun h => h1 ((pow_eq_one_iff_of_nonneg hq hK.ne').mp h.symm))
  have k' : 1 + -(q:ℝ)^K ≠ 0 := by rwa [← sub_eq_add_neg]
  exact mixture_some ho hm (by simp [ho, hm, hy, Function2.apply, Functions.powRN, Value.add, Value.mul, Value.inv, k', sub_eq_add_neg]) a b

end Written

section Coin
variable {f : (ℕ → Option (D α)) → Option (ℕ → Option (D α))} {a b : Option α} {N i : Option ℕ} {C : ℕ → Option (D α)} {o m z q p : Option ℝ}

private theorem coin_parts (first : Bool) (q p : ℝ) : (coin first q p).part 0 = q ∧ (coin first q p).part 1 = 0 ∧ (coin first q p).part 2 = p := by
  cases first <;> simp [coin, Row.part]

theorem coin_given (one : Value.add q p = o) (ho : o = some ((1:ℚ):ℝ)) (hz : z = some ((0:ℚ):ℝ)) (hq : Value.le z q = some true) (hp : Value.le z p = some true) :
    ∃ x y : ℝ, q = some x ∧ p = some y ∧ x + y = 1 ∧ 0 ≤ x ∧ 0 ≤ y := by
  subst ho hz
  cases q with
  | none => exact Option.noConfusion hq
  | some x => cases p with
    | none => exact Option.noConfusion hp
    | some y => exact ⟨x, y, rfl, rfl, by simpa [Value.add] using one, by simpa [Value.le] using hq, by simpa [Value.le] using hp⟩

/-- With parameters q and p for the steps down and up that add up to one, neither below zero. -/
theorem ruin_coin (first : Bool) (one : Value.add q p = o) (ho : o = some ((1:ℚ):ℝ)) (hm : m = some ((-1:ℚ):ℝ)) (hz : z = some ((0:ℚ):ℝ))
    (hq : Value.le z q = some true) (hp : Value.le z p = some true) (positive : Functions.nonzeroN.apply N = some true) (hi : i = some 1)
    (zero : ∀ k, (f k).bind (· 0) = diracValue a) (top : ∀ k, (f k).bind (fun h => N.bind h) = diracValue b)
    (inside : ∀ k n, Binding.guardValue (Functions.ltN.apply (Functions.addN.apply (some n) i) N) ((f k).bind (fun h => (Functions.addN.apply (some n) i).bind h)) =
      Binding.guardValue (Functions.ltN.apply (Functions.addN.apply (some n) i) N) (if first = true then addValue (scaleValue q (k (n+0))) (scaleValue p (k (n+2)))
        else addValue (scaleValue p (k (n+2))) (scaleValue q (k (n+0)))))
    (beyond : ∀ K, N = some K → ∀ n, K < n → (functionValue (some f)).bind (· n) = C n) (w : Option (α → Option ℝ)) (x : Option ℕ) :
    massValue (weightValue w ((functionValue (some f)).bind (fun g => x.bind g))) = massValue (weightValue w (x.bind (byPlace N (diracValue a) (diracValue b)
      (fun n => Binding.conditionalValue (Value.not (Value.nonzero p)) (mixture o m z a b)
        (Binding.conditionalValue (Value.not (Value.nonzero (Value.add q (Value.mul m p)))) (mixture o m (Value.mul (asReal (some n)) (Value.inv (asReal N))) a b)
          (mixture o m (Value.mul (Value.add o (Value.mul m (Functions.powRN.apply (Value.mul q (Value.inv p)) (some n))))
            (Value.inv (Value.add o (Value.mul m (Functions.powRN.apply (Value.mul q (Value.inv p)) N))))) a b))) C))) := by
  obtain ⟨x', y, rfl, rfl, one, hx, hy⟩ := coin_given one ho hz hq hp
  obtain ⟨p0, p1, p2⟩ := coin_parts first x' y
  have total : (coin first x' y).part 0 + (coin first x' y).part 1 + (coin first x' y).part 2 = 1 := by rw [p0, p1, p2]; linarith
  refine ruin_by_place (coin first x' y) positive hi zero top (fun k n => (inside k n).trans (by cases first <;> rfl)) (by cases first <;> simp [coin, Row.Positive, hx, hy])
    (by cases first <;> rfl) (by cases first <;> rfl) (by cases first <;> rfl) total (by rw [p0, p2]; linarith)
    (fun K n => if y = 0 then (if n < K then 0 else 1) else if x' = y then (n:ℝ) * (K:ℝ)⁻¹ else (1 - (x'*y⁻¹)^n) * (1 - (x'*y⁻¹)^K)⁻¹) (fun K hK => ?_) ?_ beyond w x
  · by_cases y0 : y = 0
    · subst y0
      simp only [if_true, hK, lt_irrefl, if_false, true_and]
      intro n hn
      rw [p0, p1, p2, if_pos hn, if_pos (Nat.lt_of_succ_lt hn)]; simp
    · by_cases same : x' = y
      · simp only [y0, same, if_true, if_false]
        have := fair_solves (w := (coin first y y).part 0) (s := (coin first y y).part 1) (v := (coin first y y).part 2) (same ▸ total) (by rw [(coin_parts first y y).1, (coin_parts first y y).2.2]) hK
        exact this
      · simp only [y0, same, if_false]
        have yp : 0 < y := lt_of_le_of_ne hy (Ne.symm y0)
        refine ratio_solves total (mul_nonneg hx (inv_nonneg.mpr hy)) (fun h => same ?_) (by rw [p0, p2]; field_simp) hK
        have := congrArg (· * y) h; field_simp at this; linarith
  · rintro K hK rfl n hn
    have k : (K:ℝ) ≠ 0 := by exact_mod_cast hK.ne'
    by_cases y0 : y = 0
    · simp only [y0, if_true, hn]
      rw [show Binding.conditionalValue (Value.not (Value.nonzero (some (0:ℝ)))) (mixture o m z a b) _ = mixture o m z a b by simp [Value.nonzero, Value.not, Binding.conditionalValue]]
      exact mixture_some ho hm (by simp [hz]) a b
    · rw [show ∀ u v : Option (D α), Binding.conditionalValue (Value.not (Value.nonzero (some y))) u v = v from fun u v => by simp [Value.nonzero, Value.not, Binding.conditionalValue, y0]]
      simp only [y0, if_false]
      by_cases same : x' = y
      · subst same
        rw [show ∀ u v : Option (D α), Binding.conditionalValue (Value.not (Value.nonzero (Value.add (some x') (Value.mul m (some x'))))) u v = u from fun u v => by
          simp [hm, Value.add, Value.mul, Value.nonzero, Value.not, Binding.conditionalValue]]
        simp only [if_true]
        exact mixture_some ho hm (by rw [asReal_some, asReal_some]; simp [Value.mul, Value.inv, k]) a b
      · have apart : x' + -y ≠ 0 := by rw [← sub_eq_add_neg]; exact sub_ne_zero.mpr same
        rw [show ∀ u v : Option (D α), Binding.conditionalValue (Value.not (Value.nonzero (Value.add (some x') (Value.mul m (some y))))) u v = v from fun u v => by
          simp [hm, Value.add, Value.mul, Value.nonzero, Value.not, Binding.conditionalValue, apart]]
        simp only [same, if_false]
        have hr : 0 ≤ x' * y⁻¹ := mul_nonneg hx (inv_nonneg.mpr hy)
        have h1 : x' * y⁻¹ ≠ 1 := fun h => same (by have := congrArg (· * y) h; field_simp at this; linarith)
        have k : 1 - (x' * y⁻¹)^K ≠ 0 := sub_ne_zero.mpr (fun h => h1 ((pow_eq_one_iff_of_nonneg hr hK.ne').mp h.symm))
        have k' : 1 + -(x' * y⁻¹)^K ≠ 0 := by rwa [← sub_eq_add_neg]
        exact mixture_some ho hm (by simp only [ho, hm, Function2.apply, Functions.powRN, Value.add, Value.mul, Value.inv, y0, Option.bind_eq_bind, Option.some_bind, Option.pure_def, if_false, if_true, Rat.cast_one, Rat.cast_neg, neg_mul, one_mul, k', sub_eq_add_neg]) a b

theorem beyond_coin (first : Bool) (one : Value.add q p = o) (ho : o = some ((1:ℚ):ℝ)) (hz : z = some ((0:ℚ):ℝ)) (hq : Value.le z q = some true) (hp : Value.le z p = some true) (hi : i = some 1)
    (top : ∀ k, (f k).bind (fun h => N.bind h) = diracValue b)
    (above : ∀ k n, (f k).bind (fun g => (Functions.addN.apply N (Functions.addN.apply (some n) i)).bind g) =
      if first = true then addValue (scaleValue q ((Functions.addN.apply N (some (n+0))).bind k)) (scaleValue p ((Functions.addN.apply N (some (n+2))).bind k))
        else addValue (scaleValue p ((Functions.addN.apply N (some (n+2))).bind k)) (scaleValue q ((Functions.addN.apply N (some (n+0))).bind k))) :
    ∀ K, N = some K → ∀ n, K < n → (functionValue (some f)).bind (· n) = Binding.conditionalValue (Value.le p q) (diracValue b)
      (scaleValue (Functions.powRN.apply (Value.mul q (Value.inv p)) (Functions.subN.apply (some n) N)) (diracValue b)) := by
  obtain ⟨x, y, rfl, rfl, one, hx, hy⟩ := coin_given one ho hz hq hp
  rintro K rfl n hn
  subst hi
  have succ : ∀ k n, (f k).bind (· ((Edge.nat K).state (n+1))) = (coin first x y).run (fun m => k ((Edge.nat K).state m)) n := fun k n => by
    have := above k n
    cases first <;> simpa [Function2.apply, Functions.addN, coin, Row.run] using this
  have place : n = (Edge.nat K).state (n-K) := by show n = K + (n-K); omega
  have n0 : n - K ≠ 0 := by omega
  conv_lhs => rw [place]
  cases b with
  | none =>
    rw [missing_at (r := coin first x y) (Edge.nat K).state f top succ (by cases first <;> rfl) (by cases first <;> rfl)]
    by_cases le : y ≤ x <;> simp [diracValue, scaleValue, Binding.conditionalValue, Value.le, le]
  | some b =>
    rw [coin_at (Edge.nat K).state first one top succ, if_neg n0, if_pos ⟨hx, hy⟩]
    by_cases le : y ≤ x
    · simp [diracValue, Binding.conditionalValue, Value.le, le]
    · have y0 : y ≠ 0 := by rintro rfl; exact le hx
      simp [diracValue, scaleValue, Binding.conditionalValue, Value.le, le, y0, Value.mul, Value.inv, Function2.apply, Functions.powRN, Functions.subN, hn.le]

private theorem coin_apart (one : Value.add q p = o) (ho : o = some ((1:ℚ):ℝ)) : ∃ x y : ℝ, q = some x ∧ p = some y ∧ x + y = 1 := by
  subst ho
  cases q with
  | none => exact Option.noConfusion one
  | some x => cases p with
    | none => exact Option.noConfusion one
    | some y => exact ⟨x, y, rfl, rfl, by simpa [Value.add] using one⟩

/-- With a weight below zero the walk has no value between ends that are more than two apart. -/
theorem coin_none {K : ℕ} (h3 : 3 ≤ K) (first : Bool) {x y : ℝ} (bad : ¬(0 ≤ x ∧ 0 ≤ y))
    (inside : ∀ k n, n+1 < K → (f k).bind (· (n+1)) = (coin first x y).run k n) {n : ℕ} (h0 : 0 < n) (hn : n < K) : (functionValue (some f)).bind (· n) = none := by
  have falls : (coin first x y).falls = true := by cases first <;> rfl
  have rises : (coin first x y).rises = true := by cases first <;> rfl
  have flat (d) : ∀ n, 0 < n → n < K → Recursion.iterate f d n = none := by
    induction d with
    | zero => exact fun _ _ _ => rfl
    | succ d ih =>
      rintro (_ | n) h0 hn
      · exact absurd h0 (Nat.lt_irrefl 0)
      · refine (inside _ n hn).trans ?_
        rcases Nat.eq_zero_or_pos n with rfl | pos
        · exact (coin first x y).run_rises (ih 2 (by omega) (by omega)) rises
        · exact (coin first x y).run_falls (ih n pos (by omega)) falls
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0.ne'
  show ((Recursion.settle (fun d => Recursion.iterate f d (n+1))).orElse fun _ => kernelValueAt (body f) (n+1)) = _
  rw [Recursion.settle_eq_none (by
    rintro ⟨v, N, h⟩
    exact Option.noConfusion ((flat N (n+1) h0 hn).symm.trans (h N le_rfl)))]
  obtain ⟨g, hg, no⟩ := coin_missing first bad .zero .zero n (fun _ => some .zero) rfl rfl
  exact limitValue_unrepresented (v := fun d => iterateKernel (body f) d (n+1)) (n := 1) ((inside _ n hn).trans hg) no

/-- The mixture between the ends, by the quotient of the weights. -/
abbrev among (o m z q p : Option ℝ) (N : Option ℕ) (a b : Option α) (n : ℕ) : Option (D α) :=
  Binding.conditionalValue (Value.not (Value.nonzero p)) (mixture o m z a b)
    (Binding.conditionalValue (Value.not (Value.nonzero (Value.add q (Value.mul m p)))) (mixture o m (Value.mul (asReal (some n)) (Value.inv (asReal N))) a b)
      (mixture o m (Value.mul (Value.add o (Value.mul m (Functions.powRN.apply (Value.mul q (Value.inv p)) (some n))))
        (Value.inv (Value.add o (Value.mul m (Functions.powRN.apply (Value.mul q (Value.inv p)) N))))) a b))

/-- With parameters q and p for the steps down and up that add up to one, any numbers. -/
theorem ruin_coin_guarded (first : Bool) {K : ℕ} (hN : N = some K) (h3 : (decide (3 ≤ K)) = true) (one : Value.add q p = o) (ho : o = some ((1:ℚ):ℝ)) (hm : m = some ((-1:ℚ):ℝ)) (hz : z = some ((0:ℚ):ℝ))
    (positive : Functions.nonzeroN.apply N = some true) (hi : i = some 1)
    (zero : ∀ k, (f k).bind (· 0) = diracValue a) (top : ∀ k, (f k).bind (fun h => N.bind h) = diracValue b)
    (inside : ∀ k n, Binding.guardValue (Functions.ltN.apply (Functions.addN.apply (some n) i) N) ((f k).bind (fun h => (Functions.addN.apply (some n) i).bind h)) =
      Binding.guardValue (Functions.ltN.apply (Functions.addN.apply (some n) i) N) (if first = true then addValue (scaleValue q (k (n+0))) (scaleValue p (k (n+2)))
        else addValue (scaleValue p (k (n+2))) (scaleValue q (k (n+0)))))
    (beyond : ∀ K, N = some K → ∀ n, K < n → (functionValue (some f)).bind (· n) = C n) (w : Option (α → Option ℝ)) (x : Option ℕ) :
    massValue (weightValue w ((functionValue (some f)).bind (fun g => x.bind g))) = massValue (weightValue w (x.bind (byPlace N (diracValue a) (diracValue b)
      (fun n => Binding.guardValue (Value.and (Value.le z q) (Value.le z p)) (among o m z q p N a b n)) C))) := by
  obtain ⟨u, v, hu, hv, e⟩ := coin_apart one ho
  by_cases good : 0 ≤ u ∧ 0 ≤ v
  · have hq : Value.le z q = some true := by rw [hz, hu]; simpa [Value.le] using good.1
    have hp : Value.le z p = some true := by rw [hz, hv]; simpa [Value.le] using good.2
    rw [ruin_coin first one ho hm hz hq hp positive hi zero top inside beyond w x, hq, hp]
    rfl
  · have guard (d : Option (D α)) : Binding.guardValue (Value.and (Value.le z q) (Value.le z p)) d = none := by
      have : (Value.and (Value.le z q) (Value.le z p)) = some false := by
        rw [hz, hu, hv]
        rcases not_and_or.mp good with h | h
        · simp [Value.le, Value.and, h]
        · by_cases g : 0 ≤ u <;> simp [Value.le, Value.and, h, g]
      rw [this]; rfl
    cases x with
    | none => rfl
    | some n =>
      suffices key : ∀ M : ℕ → Option (D α), (functionValue (some f)).bind (· n) =
          byPlace N (diracValue a) (diracValue b) (fun n => Binding.guardValue (Value.and (Value.le z q) (Value.le z p)) (M n)) C n from
        congrArg (fun d => massValue (weightValue w d)) (key (among o m z q p N a b))
      intro M
      subst hN
      have hK : 3 ≤ K := of_decide_eq_true h3
      rcases Nat.eq_zero_or_pos n with rfl | pos
      · rw [value_first f 0 zero]
        simp [byPlace, Function1.apply, Functions.nonzeroN, Value.not, Binding.conditionalValue]
      · rcases lt_trichotomy n K with lt | rfl | gt
        · rw [coin_none hK first good (fun k n hn => ?_) pos lt]
          · simp [byPlace, Function1.apply, Function2.apply, Functions.nonzeroN, Functions.ltN, Value.not, Binding.conditionalValue, pos.ne', lt, guard]
          · have := inside k n
            subst hi hu hv
            have c : Functions.ltN.apply (Functions.addN.apply (some n) (some 1)) (some K) = some true := by simp [Function2.apply, Functions.ltN, Functions.addN, hn]
            have state : Functions.addN.apply (some n) (some 1) = some (n+1) := by simp [Function2.apply, Functions.addN]
            rw [c, state] at this
            refine Eq.trans this ?_
            cases first <;> rfl
        · rw [value_first f n top]
          simp [byPlace, Function1.apply, Function2.apply, Functions.nonzeroN, Functions.ltN, Functions.leN, Value.not, Binding.conditionalValue, pos.ne']
        · rw [beyond K rfl n gt]
          simp [byPlace, Function1.apply, Function2.apply, Functions.nonzeroN, Functions.ltN, Functions.leN, Value.not, Binding.conditionalValue, pos.ne', not_lt.mpr gt.le, not_le.mpr gt]

theorem beyond_coin_guarded (first : Bool) (one : Value.add q p = o) (ho : o = some ((1:ℚ):ℝ)) (hz : z = some ((0:ℚ):ℝ)) (hi : i = some 1)
    (top : ∀ k, (f k).bind (fun h => N.bind h) = diracValue b)
    (above : ∀ k n, (f k).bind (fun g => (Functions.addN.apply N (Functions.addN.apply (some n) i)).bind g) =
      if first = true then addValue (scaleValue q ((Functions.addN.apply N (some (n+0))).bind k)) (scaleValue p ((Functions.addN.apply N (some (n+2))).bind k))
        else addValue (scaleValue p ((Functions.addN.apply N (some (n+2))).bind k)) (scaleValue q ((Functions.addN.apply N (some (n+0))).bind k))) :
    ∀ K, N = some K → ∀ n, K < n → (functionValue (some f)).bind (· n) = Binding.guardValue (Value.and (Value.le z q) (Value.le z p)) (Binding.conditionalValue (Value.le p q) (diracValue b)
      (scaleValue (Functions.powRN.apply (Value.mul q (Value.inv p)) (Functions.subN.apply (some n) N)) (diracValue b))) := by
  obtain ⟨x, y, hx, hy, e⟩ := coin_apart one ho
  by_cases good : 0 ≤ x ∧ 0 ≤ y
  · have hq : Value.le z q = some true := by rw [hz, hx]; simpa [Value.le] using good.1
    have hp : Value.le z p = some true := by rw [hz, hy]; simpa [Value.le] using good.2
    intro K hK n hn
    rw [beyond_coin first one ho hz hq hp hi top above K hK n hn, hq, hp]
    rfl
  · subst hx hy
    rintro K rfl n hn
    subst hi
    have succ : ∀ k n, (f k).bind (· ((Edge.nat K).state (n+1))) = (coin first x y).run (fun m => k ((Edge.nat K).state m)) n := fun k n => by
      have := above k n
      cases first <;> simpa [Function2.apply, Functions.addN, coin, Row.run] using this
    have place : n = (Edge.nat K).state (n-K) := by show n = K + (n-K); omega
    have n0 : n - K ≠ 0 := by omega
    have no : (Value.and (Value.le z (some x)) (Value.le z (some y))) = some false := by
      rw [hz]; rcases not_and_or.mp good with h | h
      · simp [Value.le, Value.and, h]
      · by_cases g : 0 ≤ x <;> simp [Value.le, Value.and, h, g]
    rw [no]
    conv_lhs => rw [place]
    cases b with
    | none => rw [missing_at (r := coin first x y) (Edge.nat K).state f top succ (by cases first <;> rfl) (by cases first <;> rfl)]; rfl
    | some b => rw [coin_at (Edge.nat K).state first e top succ, if_neg n0, if_neg good]; rfl

end Coin

/-- The answer where that above N gives the observation at N too. -/
abbrev byCorner (N : Option ℕ) (A : Option (D α)) (M C : ℕ → Option (D α)) (n : ℕ) : Option (D α) :=
  Binding.conditionalValue (Value.not (Functions.nonzeroN.apply (some n))) A (Binding.conditionalValue (Functions.ltN.apply (some n) N) (M n) (C n))

theorem corner {N : Option ℕ} {A B : Option (D α)} {M C : ℕ → Option (D α)} {w : Option (α → Option ℝ)} {L : Option ℝ} (x : Option ℕ)
    (agree : ∀ K, N = some K → massValue (weightValue w (C K)) = massValue (weightValue w B)) (h : L = massValue (weightValue w (x.bind (byPlace N A B M C)))) :
    L = massValue (weightValue w (x.bind (byCorner N A M C))) := by
  refine h.trans ?_
  cases x with
  | none => rfl
  | some n =>
    show massValue (weightValue w (byPlace N A B M C n)) = massValue (weightValue w (byCorner N A M C n))
    rcases Nat.eq_zero_or_pos n with rfl | pos
    · simp [byPlace, byCorner, Function1.apply, Functions.nonzeroN, Value.not, Binding.conditionalValue]
    · cases N with
      | none => simp [byPlace, byCorner, Function1.apply, Function2.apply, Functions.nonzeroN, Functions.ltN, Value.not, Binding.conditionalValue, pos.ne']
      | some K =>
        rcases lt_trichotomy n K with lt | rfl | gt
        · simp [byPlace, byCorner, Function1.apply, Function2.apply, Functions.nonzeroN, Functions.ltN, Value.not, Binding.conditionalValue, pos.ne', lt]
        · simpa [byPlace, byCorner, Function1.apply, Function2.apply, Functions.nonzeroN, Functions.ltN, Functions.leN, Value.not, Binding.conditionalValue, pos.ne'] using (agree n rfl).symm
        · simp [byPlace, byCorner, Function1.apply, Function2.apply, Functions.nonzeroN, Functions.ltN, Functions.leN, Value.not, Binding.conditionalValue, pos.ne', not_lt.mpr gt.le, not_le.mpr gt]

theorem weight_one_scale (w : Option (α → Option ℝ)) (B : Option (D α)) : massValue (weightValue w (scaleValue (some 1) B)) = massValue (weightValue w B) := by
  cases w with
  | none => cases B <;> rfl
  | some w => cases B with
    | none => rfl
    | some b =>
      show massValue (scaleValue (some 1) (Distribution.weight w b)) = massValue (Distribution.weight w b)
      rw [mass_scaleValue]; cases massValue (Distribution.weight w b) <;> simp [Value.mul]

theorem corner_power {N : Option ℕ} {B : Option (D α)} {w : Option (α → Option ℝ)} {u : Option ℝ} {r : ℝ} (hu : u = some r) :
    ∀ K, N = some K → massValue (weightValue w (scaleValue (Functions.powRN.apply u (Functions.subN.apply (some K) N)) B)) = massValue (weightValue w B) := by
  rintro K rfl
  rw [show Functions.powRN.apply u (Functions.subN.apply (some K) (some K)) = some 1 by subst hu; simp [Function2.apply, Functions.powRN, Functions.subN]]
  exact weight_one_scale w B

theorem corner_coin {N : Option ℕ} {B : Option (D α)} {w : Option (α → Option ℝ)} {o z q p : Option ℝ} (one : Value.add q p = o) (ho : o = some ((1:ℚ):ℝ)) (hz : z = some ((0:ℚ):ℝ))
    (hq : Value.le z q = some true) (hp : Value.le z p = some true) :
    ∀ K, N = some K → massValue (weightValue w (Binding.conditionalValue (Value.le p q) B
      (scaleValue (Functions.powRN.apply (Value.mul q (Value.inv p)) (Functions.subN.apply (some K) N)) B))) = massValue (weightValue w B) := by
  obtain ⟨x, y, rfl, rfl, _, hx, hy⟩ := coin_given one ho hz hq hp
  intro K hK
  by_cases le : y ≤ x
  · simp [Value.le, le, Binding.conditionalValue]
  · have y0 : y ≠ 0 := by rintro rfl; exact le hx
    rw [show ∀ u v : Option (D α), Binding.conditionalValue (Value.le (some y) (some x)) u v = v from fun u v => by simp [Value.le, le, Binding.conditionalValue]]
    exact corner_power (r := x * y⁻¹) (by simp [Value.mul, Value.inv, y0]) K hK

end QSym.Distribution.Atomic.Walk
