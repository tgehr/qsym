import QSym.CellCases
import QSym.GeometricImage
import QSym.Rounds
import QSym.WalkWeights

/-! The laws of counted loops with one or two outcomes in every round. With two
of them, a path is known by the number of rounds with the second one, or by the
binary digits of a number. The mean needs no law. -/
set_option linter.unusedSectionVars false
noncomputable section
namespace QSym.Distribution.Rounds
open RealTerm Cylinder Finset
open BinaryWalk (ones ones_le ones_even ones_odd ones_zero)
variable {α R : Type}

/-! Sums over all paths. -/

/-- What a test is worth `n` rounds before. Each goes from `x` to `m·x + a`, or
to `m·x + (a + b)`, with these weights. -/
def paths (m a b w₀ w₁ : ℝ) : ℕ → (ℝ → ℝ) → ℝ → ℝ
  | 0, T, x => T x
  | n+1, T, x => w₀ * paths m a b w₀ w₁ n T (m * x + a) + w₁ * paths m a b w₀ w₁ n T (m * x + (a + b))

section
variable {m a b w₀ w₁ : ℝ}

theorem paths_last : ∀ (n : ℕ) (T : ℝ → ℝ) (x : ℝ), paths m a b w₀ w₁ (n+1) T x = paths m a b w₀ w₁ n (fun u => w₀ * T (m * u + a) + w₁ * T (m * u + (a + b))) x
  | 0, _, _ => rfl
  | n+1, T, x => by rw [paths, paths_last n T, paths_last n T]; rfl

private theorem shifted (n : ℕ) (u v w : ℕ → ℝ) (first : u 0 = w 0) (last : u (n+1) = 0) (step : ∀ k, u (k+1) + v k = w (k+1)) :
    (∑ k ∈ range (n+1), (u k + v k)) = ∑ k ∈ range (n+1+1), w k := by
  have h := sum_range_succ' u (n+1)
  rw [sum_range_succ, last, add_zero] at h
  rw [sum_add_distrib, h, add_right_comm, ← sum_add_distrib, sum_range_succ' w (n+1), first]
  simp only [step]

/-- The paths with `k` rounds of the second outcome end at the same number. -/
theorem paths_count : ∀ (n : ℕ) (T : ℝ → ℝ) (x : ℝ), paths 1 a b w₀ w₁ n T x = ∑ k ∈ range (n+1), ((n.choose k : ℝ) * w₁^k * w₀^(n-k)) * T (x + n * a + b * k)
  | 0, T, x => by simp [paths]
  | n+1, T, x => by
    rw [paths, paths_count n, paths_count n, mul_sum, mul_sum, ← sum_add_distrib]
    refine (sum_congr rfl fun k hk => ?_).trans (shifted n (fun k => (n.choose k : ℝ) * w₁^k * w₀^(n+1-k) * T (x + (n+1 : ℕ) * a + b * k))
      (fun k => (n.choose k : ℝ) * w₁^(k+1) * w₀^(n-k) * T (x + (n+1 : ℕ) * a + b * (k+1 : ℕ))) _ (by simp) (by simp) fun k => ?_)
    · have hk : k ≤ n := Nat.le_of_lt_succ (mem_range.1 hk)
      beta_reduce
      rw [show n + 1 - k = (n - k) + 1 by omega, pow_succ w₀, pow_succ w₁]
      have e₀ : 1 * x + a + n * a + b * k = x + (n+1 : ℕ) * a + b * k := by push_cast; ring
      have e₁ : 1 * x + (a + b) + n * a + b * k = x + (n+1 : ℕ) * a + b * (k+1 : ℕ) := by push_cast; ring
      rw [e₀, e₁]; ring
    · show (n.choose (k+1) : ℝ) * w₁^(k+1) * w₀^(n+1-(k+1)) * _ + (n.choose k : ℝ) * w₁^(k+1) * w₀^(n-k) * _ = ((n+1).choose (k+1) : ℝ) * w₁^(k+1) * w₀^(n+1-(k+1)) * _
      rw [Nat.choose_succ_succ', Nat.succ_sub_succ]; push_cast; ring

/-- The number that the binary digits of `k` are with the base `m`, the last `n` of them. -/
def radix {S : Type} [Semiring S] (m : S) : ℕ → ℕ → S
  | 0, _ => 0
  | n+1, k => m * radix m n (k/2) + ((k%2 : ℕ) : S)

theorem radix_map {S S' : Type} [Semiring S] [Semiring S'] (φ : S →+* S') (m : S) : ∀ n k : ℕ, φ (radix m n k) = radix (φ m) n k
  | 0, _ => map_zero φ
  | n+1, k => by rw [radix, radix, map_add, map_mul, radix_map φ m n, map_natCast]
theorem radix_two : ∀ {n k : ℕ}, k < 2^n → radix (2 : ℝ) n k = k
  | 0, k, h => by rw [Nat.lt_one_iff.1 h]; simp [radix]
  | n+1, k, h => by
    rw [radix, radix_two (by rw [pow_succ] at h; omega : k/2 < 2^n)]
    exact_mod_cast Nat.div_add_mod k 2

private theorem radix_even (m : ℝ) (n k : ℕ) : radix m (n+1) (2*k) = m * radix m n k := by
  rw [radix, show 2*k/2 = k by omega, show 2*k%2 = 0 by omega, Nat.cast_zero, add_zero]
private theorem radix_odd (m : ℝ) (n k : ℕ) : radix m (n+1) (2*k+1) = m * radix m n k + 1 := by
  rw [radix, show (2*k+1)/2 = k by omega, show (2*k+1)%2 = 1 by omega, Nat.cast_one]

private theorem pairs (f : ℕ → ℝ) : ∀ m : ℕ, (∑ k ∈ range (2*m), f k) = ∑ k ∈ range m, (f (2*k) + f (2*k+1))
  | 0 => by simp
  | m+1 => by rw [show 2*(m+1) = 2*m+1+1 by omega, sum_range_succ, sum_range_succ, pairs f m, sum_range_succ, add_assoc]

/-- `1 + m + … + m^(n-1)` -/
def level (m : ℝ) (n : ℕ) : ℝ := ∑ i ∈ range n, m^i

theorem level_one (n : ℕ) : level 1 n = n := by simp [level]
theorem level_eq (hm : m ≠ 1) (n : ℕ) : level m n = (m^n - 1) / (m - 1) := geom_sum_eq hm n
theorem level_succ (m : ℝ) (n : ℕ) : level m (n+1) = m * level m n + 1 := geom_sum_succ

/-- Every path has its number. -/
theorem paths_digits : ∀ (n : ℕ) (T : ℝ → ℝ) (x : ℝ), paths m a b w₀ w₁ n T x = ∑ k ∈ range (2^n), (w₁^ones k * w₀^(n - ones k)) * T (x * m^n + a * level m n + b * radix m n k)
  | 0, T, x => by simp [paths, ones_zero, level, radix]
  | n+1, T, x => by
    rw [paths_last, paths_digits n, pow_succ' 2, pairs]
    refine sum_congr rfl fun k hk => ?_
    have h := ones_le (mem_range.1 hk)
    rw [ones_even, ones_odd, Nat.succ_sub_succ, show n + 1 - ones k = n - ones k + 1 by omega, pow_succ w₁, pow_succ w₀, radix_even, radix_odd, level_succ, pow_succ' m,
      show m * (x * m^n + a * level m n + b * radix m n k) + a = x * (m * m^n) + a * (m * level m n + 1) + b * (m * radix m n k) by ring,
      show m * (x * m^n + a * level m n + b * radix m n k) + (a + b) = x * (m * m^n) + a * (m * level m n + 1) + b * (m * radix m n k + 1) by ring]
    ring

theorem paths_single : ∀ (n : ℕ) (T : ℝ → ℝ) (x : ℝ), paths m a b w₀ 0 n T x = w₀^n * T (x * m^n + a * level m n)
  | 0, T, x => by simp [paths, level]
  | n+1, T, x => by
    rw [paths_last, paths_single n, level_succ, pow_succ, pow_succ' m, show m * (x * m^n + a * level m n) + a = x * (m * m^n) + a * (m * level m n + 1) by ring]
    ring
end

/-! What a round adds up to. -/

section
variable [Values]

/-- A round as a law of its labels. -/
def labels : Program → List ℝ → Option (D Label)
  | .point v _, _ => some (.dirac v)
  | .void, _ => zeroValue
  | .scale w e, xs => scaleValue (some (w.denote xs)) (labels e xs)
  | .choose c a b, xs => if c.holds xs = true then labels a xs else labels b xs
  | .add a b, xs => addValue (labels a xs) (labels b xs)
  | .draw w e, xs => bindValue (weightValue (some fun x => some (w.denote (x :: xs))) lebesgueValue) (some fun x => labels e (x :: xs))
  | .undefined, _ => none

theorem labels_test {t : Label → Option ℝ} {F : Label → (ℕ → ℝ) → ℝ} (h : ∀ v x, t v = some (F v x)) : ∀ (e : Program) (xs : List ℝ), Obs (labels e xs) t (e.test F xs)
  | .point v _, _ => h v _
  | .void, _ => rfl
  | .scale _ e, xs => .scale rfl (labels_test h e xs)
  | .choose c a b, xs => by
    show ((if c.holds xs = true then labels a xs else labels b xs).bind _) = if c.holds xs = true then a.test F xs else b.test F xs
    split
    · exact labels_test h a xs
    · exact labels_test h b xs
  | .add a b, xs => .add (labels_test h a xs) (labels_test h b xs)
  | .draw _ e, xs => .bind (.draw (fun _ => rfl) fun x => labels_test h e (x :: xs))
  | .undefined, _ => rfl

theorem labels_meet (e : Program) : Cells.Meets (fun v _ => v) (labels e []) e [] := fun _ _ _ _ h => labels_test h e []

/-- Every test of the labels is one of their shares, times the mass. -/
def Shared (e : Program) (M : ℝ) (ss : List Cells.Share) : Prop := ∀ g : Label → ℝ, e.test (fun v _ => g v) [] = some (M * Cells.spent g ss)

variable {e : Program} {M : ℝ} {ss : List Cells.Share}

theorem Shared.total (h : Shared e M ss) : Total e := fun g => ⟨_, h g⟩

theorem Shared.raw (h : TotalEq (labels e []) (some (Cells.chosen (fun v => v) ss))) : Shared e 1 ss := fun g => by
  rw [← labels_test (t := fun v => some (g v)) (fun _ _ => rfl) e [], h g, one_mul]; exact Cells.chosen_test (fun v => v) ss g

/-- The same with shares that add up to one, of a mass that is positive. -/
def Normal (e : Program) (M : ℝ) (ss : List Cells.Share) : Prop := 0 < M ∧ Shared e M ss ∧ Cells.spent (fun _ => 1) ss = 1

theorem Normal.of {M : Term} {hs : List Fact} (m : Cells.Massive (labels e []) M hs) (h : Normalized (labels e []) (some (Cells.chosen (fun v => v) ss))) : Normal e (M.denote []) ss := by
  obtain ⟨z, pos, hz, t⟩ := h
  cases Option.some.inj (hz.symm.trans m.1)
  have shares (g : Label → ℝ) : e.test (fun v _ => g v) [] = some (M.denote [] * Cells.spent g ss) := by
    have hg := t g
    rw [integrate_scaleValue, labels_test (t := fun v => some (g v)) (F := fun v _ => g v) (fun _ _ => rfl) e []] at hg
    have hg := hg.trans (Cells.chosen_test (fun v => v) ss g)
    cases hr : e.test (fun v _ => g v) [] with
    | none => rw [hr] at hg; cases hg
    | some r =>
      rw [hr] at hg
      rw [← Option.some.inj hg, mul_inv_cancel_left₀ pos.ne']
  refine ⟨pos, shares, ?_⟩
  have one := (labels_test (t := fun _ => some 1) (F := fun _ _ => 1) (fun _ _ => rfl) e []).symm.trans m.1
  exact mul_left_cancel₀ pos.ne' ((Option.some.inj ((shares fun _ => 1).symm.trans one)).trans (mul_one _).symm)

theorem ahead_shared (h : Shared e M ss) (next : Label → R → R) (u : ℝ) (f : R → ℝ) (y : R) : ahead next e u f y = M * Cells.spent (moved next u f y) ss := by
  rw [ahead, h]; rfl

/-- No share is negative. -/
theorem Shared.least [Knowledge] [Sound] (h : Shared e M ss) (pos : e.nonneg = true) (hM : 0 < M) {g : Label → ℝ} (hg : ∀ v, 0 ≤ g v) : 0 ≤ Cells.spent g ss := by
  have t := Cells.label_test pos (h fun _ => 1) g
  have e := Option.some.inj (t.symm.trans (h g))
  refine nonneg_of_mul_nonneg_right (a := M) (e ▸ ?_) hM
  refine List.sum_nonneg fun r hr => ?_
  obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hr
  exact MeasureTheory.integral_nonneg fun u => mul_nonneg (weigh_nonneg (Program.positive pos) l hl _) (hg _)

/-- A round with two outcomes, for a loop with numbers that `v` embeds. The
next one is `m·x + a` or `m·x + (a + b)`, with these weights. With the weight `q`
the loop fails. All of them are parts of `M`. -/
structure Two (e : Program) (next : Label → R → R) (v : OrbitView R) (z₀ z₁ : R → R) (M m a b w₀ w₁ q : ℝ) : Prop where
  test : ∀ u f y, ahead next e u f y = M * (w₀ * f (z₀ y) + w₁ * f (z₁ y) + q * u)
  low : ∀ y, v.embed (z₀ y) = m * v.embed y + a
  high : ∀ y, v.embed (z₁ y) = m * v.embed y + (a + b)

variable {next : Label → R → R} {v : OrbitView R} {z₀ z₁ : R → R} {m a b w₀ w₁ q : ℝ} {s₀ s₁ f : Cells.Share}

private theorem lost {l : Label} (hl : l = []) (u : ℝ) (g : R → ℝ) (y : R) : moved next u g y l = u := by rw [hl]; rfl

theorem Two.both (h : Shared e M [s₀, s₁]) (h₀ : ∀ u f y, moved next u f y s₀.v = f (z₀ y)) (h₁ : ∀ u f y, moved next u f y s₁.v = f (z₁ y))
    (low : ∀ y, v.embed (z₀ y) = m * v.embed y + a) (high : ∀ y, v.embed (z₁ y) = m * v.embed y + (a + b)) : Two e next v z₀ z₁ M m a b (s₀.w.denote []) (s₁.w.denote []) 0 :=
  ⟨fun u f y => by simp only [ahead_shared h, Cells.spent, h₀, h₁]; ring, low, high⟩
theorem Two.failing (h : Shared e M [s₀, s₁, f]) (h₀ : ∀ u f y, moved next u f y s₀.v = f (z₀ y)) (h₁ : ∀ u f y, moved next u f y s₁.v = f (z₁ y)) (hf : f.v = [])
    (low : ∀ y, v.embed (z₀ y) = m * v.embed y + a) (high : ∀ y, v.embed (z₁ y) = m * v.embed y + (a + b)) : Two e next v z₀ z₁ M m a b (s₀.w.denote []) (s₁.w.denote []) (f.w.denote []) :=
  ⟨fun u g y => by simp only [ahead_shared h, Cells.spent, h₀, h₁, lost hf]; ring, low, high⟩
/-- One outcome is the same as two of them, where the second one has no weight. -/
theorem Two.single (h : Shared e M [s₀]) (h₀ : ∀ u f y, moved next u f y s₀.v = f (z₀ y)) (low : ∀ y, v.embed (z₀ y) = m * v.embed y + a) : Two e next v z₀ z₀ M m a 0 (s₀.w.denote []) 0 0 :=
  ⟨fun u f y => by simp only [ahead_shared h, Cells.spent, h₀]; ring, low, by simpa using low⟩
theorem Two.single_failing (h : Shared e M [s₀, f]) (h₀ : ∀ u f y, moved next u f y s₀.v = f (z₀ y)) (hf : f.v = []) (low : ∀ y, v.embed (z₀ y) = m * v.embed y + a) :
    Two e next v z₀ z₀ M m a 0 (s₀.w.denote []) 0 (f.w.denote []) :=
  ⟨fun u g y => by simp only [ahead_shared h, Cells.spent, h₀, lost hf]; ring, low, by simpa using low⟩
theorem Two.none (h : Shared e M [f]) (hf : f.v = []) (v : OrbitView R) : Two e next v id id M 1 0 0 0 0 (f.w.denote []) :=
  ⟨fun u g y => by simp only [ahead_shared h, Cells.spent, lost hf]; ring, by simp, by simp⟩

private theorem Two.unit (t : Two e next v z₀ z₁ M m a b w₀ w₁ q) (h : Normal e M ss) (y : R) : w₀ + w₁ + q = 1 := by
  have := (ahead_shared h.2.1 next 1 (fun _ => 1) y).symm.trans (t.test 1 _ y)
  rw [show moved next 1 (fun _ : R => (1 : ℝ)) y = fun _ => 1 from funext fun l => by cases l <;> rfl, h.2.2] at this
  have := mul_left_cancel₀ h.1.ne' this
  linarith

private theorem paths_constant (m a b w₀ w₁ c : ℝ) : ∀ (n : ℕ) (x : ℝ), paths m a b w₀ w₁ n (fun _ => c) x = (w₀ + w₁)^n * c
  | 0, _ => by simp [paths]
  | n+1, x => by rw [paths, paths_constant m a b w₀ w₁ c n, paths_constant m a b w₀ w₁ c n, pow_succ]; ring

/-- Every round multiplies by the mass. This is no problem for the failures if it is one. -/
theorem Two.tests (t : Two e next v z₀ z₁ M m a b w₀ w₁ q) (z : q = 0 ∨ M = 1) (u : ℝ) (f : R → ℝ) : ∀ (n : ℕ) (y : R),
    (ahead next e u)^[n] f y = M^n * (paths m a b w₀ w₁ n (fun x => f (v.read x)) (v.embed y) + q * u * level (w₀ + w₁) n)
  | 0, y => by simp [paths, level, v.recover]
  | n+1, y => by
    rw [Function.iterate_succ_apply', t.test, t.tests z u f n, t.tests z u f n, t.low, t.high, paths, level_succ, pow_succ]
    rcases z with rfl | rfl <;> ring

/-! The numbers behind all rounds. -/

/-- They are `X k` with the weights `W k`, for `k` below `N`. -/
structure Form (v : OrbitView R) (m a b w₀ w₁ : ℝ) (s : R) (n N : ℕ) (W X : ℕ → ℝ) : Prop where
  sum : ∀ T, paths m a b w₀ w₁ n T (v.embed s) = ∑ k ∈ range N, W k * T (X k)
  reach : ∀ k, k < N → ∃ y, v.embed y = X k

theorem Two.count (t : Two e next v z₀ z₁ M 1 a b w₀ w₁ q) (s : R) (n : ℕ) :
    Form v 1 a b w₀ w₁ s n (n+1) (fun k => (n.choose k : ℝ) * w₁^k * w₀^(n-k)) fun k => v.embed s + n * a + b * k := by
  refine ⟨fun T => paths_count n T _, ?_⟩
  induction n with
  | zero => exact fun k hk => ⟨s, by rw [Nat.lt_one_iff.1 hk]; simp⟩
  | succ n ih =>
    intro k hk
    rcases Nat.lt_or_ge k (n+1) with h | h
    · obtain ⟨y, hy⟩ := ih k h
      exact ⟨z₀ y, by rw [t.low, hy]; push_cast; ring⟩
    · obtain ⟨y, hy⟩ := ih n (Nat.lt_succ_self n)
      exact ⟨z₁ y, by rw [t.high, hy, show k = n+1 by omega]; push_cast; ring⟩

theorem Two.digits (t : Two e next v z₀ z₁ M m a b w₀ w₁ q) (hm : m ≠ 1) (s : R) (n : ℕ) :
    Form v m a b w₀ w₁ s n (2^n) (fun k => w₁^ones k * w₀^(n - ones k)) fun k => v.embed s * m^n + a * ((m^n - 1) / (m - 1)) + b * radix m n k := by
  refine ⟨fun T => by rw [paths_digits, level_eq hm], ?_⟩
  rw [← level_eq hm]
  induction n with
  | zero => exact fun k _ => ⟨s, by simp [level, radix]⟩
  | succ n ih =>
    intro k hk
    obtain ⟨y, hy⟩ := ih (k/2) (by rw [pow_succ] at hk; omega)
    rcases Nat.mod_two_eq_zero_or_one k with h | h
    · exact ⟨z₀ y, by rw [t.low, hy, level_succ, radix, h, pow_succ']; push_cast; ring⟩
    · exact ⟨z₁ y, by rw [t.high, hy, level_succ, radix, h, pow_succ']; push_cast; ring⟩

theorem Two.alone (t : Two e next v z₀ z₁ M m a b w₀ 0 q) (s : R) (n : ℕ) : Form v m a b w₀ 0 s n 1 (fun _ => w₀^n) fun _ => v.embed s * m^n + a * level m n := by
  refine ⟨fun T => by rw [paths_single]; simp, fun _ _ => ?_⟩
  induction n with
  | zero => exact ⟨s, by simp [level]⟩
  | succ n ih =>
    obtain ⟨y, hy⟩ := ih
    exact ⟨z₀ y, by rw [t.low, hy, level_succ, pow_succ']; ring⟩

theorem Two.never (_ : Two e next v z₀ z₁ M m a b 0 0 q) (s : R) (n : ℕ) : Form v m a b 0 0 s n 1 (fun _ => if n = 0 then 1 else 0) fun _ => v.embed s := by
  refine ⟨fun T => ?_, fun _ _ => ⟨s, rfl⟩⟩
  cases n <;> simp [paths]

variable {n N : ℕ} {s : R} {W X W' X' : ℕ → ℝ}

/-- The same numbers or weights in another form. -/
theorem Form.weights (g : Form v m a b w₀ w₁ s n N W X) (h : ∀ k, k < N → W k = W' k) : Form v m a b w₀ w₁ s n N W' X :=
  ⟨fun T => (g.sum T).trans (sum_congr rfl fun k hk => by rw [h k (mem_range.1 hk)]), g.reach⟩
theorem Form.places (g : Form v m a b w₀ w₁ s n N W X) (h : ∀ k, k < N → X k = X' k) : Form v m a b w₀ w₁ s n N W X' :=
  ⟨fun T => (g.sum T).trans (sum_congr rfl fun k hk => by rw [h k (mem_range.1 hk)]), fun k hk => h k hk ▸ g.reach k hk⟩

theorem fair_count (w : ℝ) (n : ℕ) : ∀ k, k < n+1 → (n.choose k : ℝ) * w^k * w^(n-k) = (n.choose k : ℝ) * w^n := fun k hk => by
  rw [mul_assoc, ← pow_add, Nat.add_sub_of_le (Nat.le_of_lt_succ hk)]
theorem fair_digits (w : ℝ) (n : ℕ) : ∀ k, k < 2^n → w^ones k * w^(n - ones k) = w^n := fun k hk => by rw [← pow_add, Nat.add_sub_of_le (ones_le hk)]
theorem bits (c b : ℝ) (n : ℕ) : ∀ k, k < 2^n → c + b * radix 2 n k = c + b * k := fun k hk => by rw [radix_two hk]
theorem alone_even (c a : ℝ) (n : ℕ) : ∀ k, k < 1 → c * 1^n + a * level 1 n = c + n * a := fun _ _ => by rw [level_one, one_pow]; ring
theorem alone_uneven (c a : ℝ) (hm : m ≠ 1) (n : ℕ) : ∀ k, k < 1 → c * m^n + a * level m n = c * m^n + a * ((m^n - 1) / (m - 1)) := fun _ _ => by rw [level_eq hm]

/-- What the loop returns for them. -/
theorem Form.values {A : Type} {o : R → A} {x : ℕ → A} {c k₀ : ℝ} (w : OrbitView A) (ho : ∀ y, w.embed (o y) = c * v.embed y + k₀) (hx : ∀ k, w.embed (x k) = c * X k + k₀) : ∀ k, k < N → ∀ y, v.embed y = X k → o y = x k :=
  fun k _ y hy => by rw [← w.recover (o y), ho, hy, ← hx, w.recover]
/-- The same with a number that is found for its value. -/
theorem Form.found {A : Type} {o : R → A} {c k₀ : ℝ} (w : OrbitView A) (ho : ∀ y, w.embed (o y) = c * v.embed y + k₀) : ∀ k, k < N → ∀ y, v.embed y = X k → o y = w.read (c * X k + k₀) :=
  fun k _ y hy => by rw [← hy, ← ho, w.recover]

/-- The natural numbers in these forms. -/
theorem radix_nat (m n k : ℕ) : ((radix m n k : ℕ) : ℝ) = radix (m : ℝ) n k := radix_map (Nat.castRingHom ℝ) m n k
theorem level_nat (m n : ℕ) (hm : 2 ≤ m) : (((m^n - 1) / (m - 1) : ℕ) : ℝ) = ((m : ℝ)^n - 1) / ((m : ℝ) - 1) := by
  rw [← Nat.geomSum_eq hm n, Nat.cast_sum]; simp_rw [Nat.cast_pow]
  exact geom_sum_eq (by exact_mod_cast (by omega : m ≠ 1)) n
theorem level_two (n : ℕ) : ((2^n - 1 : ℕ) : ℝ) = ((2 : ℝ)^n - 1) / ((2 : ℝ) - 1) := by
  rw [Nat.cast_sub Nat.one_le_two_pow]; norm_num
/-- The same with integers and fractions. -/
theorem power_int (m : ℤ) {r : ℝ} (h : (m : ℝ) = r) (n : ℕ) : ((m^n : ℤ) : ℝ) = r^n := h ▸ Int.cast_pow m n
theorem power_rat (m : ℚ) {r : ℝ} (h : (m : ℝ) = r) (n : ℕ) : ((m^n : ℚ) : ℝ) = r^n := h ▸ Rat.cast_pow m n
theorem radix_int (m : ℤ) {r : ℝ} (h : (m : ℝ) = r) (n k : ℕ) : ((radix m n k : ℤ) : ℝ) = radix r n k := h ▸ radix_map (Int.castRingHom ℝ) m n k
theorem radix_rat (m : ℚ) {r : ℝ} (h : (m : ℝ) = r) (n k : ℕ) : ((radix m n k : ℚ) : ℝ) = radix r n k := h ▸ radix_map (Rat.castHom ℝ) m n k
theorem level_int (m : ℤ) {r : ℝ} (h : (m : ℝ) = r) (hm : m ≠ 1) (n : ℕ) : (((m^n - 1) / (m - 1) : ℤ) : ℝ) = (r^n - 1) / (r - 1) := by
  subst h
  have dvd : m - 1 ∣ m^n - 1 := by simpa using sub_dvd_pow_sub_pow m 1 n
  rw [Int.cast_div dvd (by exact_mod_cast sub_ne_zero.2 hm)]; push_cast; rfl
theorem level_rat (m : ℚ) {r : ℝ} (h : (m : ℝ) = r) (n : ℕ) : (((m^n - 1) / (m - 1) : ℚ) : ℝ) = (r^n - 1) / (r - 1) := by subst h; push_cast; rfl
theorem all_failed (n : ℕ) : 1 - ((0 : ℝ) + 0)^n = if n = 0 then 0 else 1 := by cases n <;> simp

/-! The laws. -/

/-- A law of the numbers `x k` with the weights `W k`, for `k` below `N`. -/
def Rows {A : Type} (l : Option (D A)) (W : ℕ → ℝ) (x : ℕ → A) (N : ℕ) : Prop :=
  ∀ T : A → ℝ, (l.bind fun d => integrate d fun y => some (T y)) = some (∑ k ∈ range N, W k * T (x k))

/-- Points with weights. -/
theorem Rows.range {A : Type} (W : ℕ → ℝ) (x : ℕ → A) (N : ℕ) : Rows (rangeRows (fun k => some (.scale (W k) (.dirac (x k)))) N) W x N := fun T => by
  rw [pair_range]
  simp [Summation.finite, integrate, Value.mul]
theorem Rows.one {A : Type} (W : ℕ → ℝ) (x : ℕ → A) : Rows (some (.scale (W 0) (.dirac (x 0)))) W x 1 := fun T => by
  show some (W 0 * T (x 0)) = _
  rw [sum_range_one]
theorem Rows.sure {A : Type} (n : ℕ) (x : ℕ → A) : Rows (some (.dirac (x 0))) (fun _ => (1 : ℝ) ^ n) x 1 := fun T => by
  show some (T (x 0)) = _
  rw [sum_range_one, one_pow, one_mul]

variable {A : Type} {o : R → A} {x : ℕ → A} {l : Option (D A)}

section
variable {d : Option (D A)}

private theorem tested {α : Type} {d : Option (D α)} {out : R → α} {fail : Option α} (r : Repeats d out fail n s next e) (h : Total e) (t : Two e next v z₀ z₁ M m a b w₀ w₁ q) (g : Form v m a b w₀ w₁ s n N W X) (z : q = 0 ∨ M = 1)
    (T : α → ℝ) (u : ℝ) (hu : ∀ c ∈ fail, T c = u) : (d.bind fun c => integrate c fun y => some (T y)) = some (M^n * (∑ k ∈ range N, W k * T (out (v.read (X k))) + q * u * level (w₀ + w₁) n)) := by
  have := r h (fun y => some (T y)) (fun y => T (out y)) u (fun _ _ => ⟨_, rfl⟩) (fun _ => rfl) fun c hc => congrArg some (hu c hc)
  rw [t.tests z, g.sum] at this
  exact this

private theorem Form.shown (g : Form v m a b w₀ w₁ s n N W X) (hx : ∀ k, k < N → ∀ y, v.embed y = X k → o y = x k) (T : A → ℝ) :
    ∑ k ∈ range N, W k * T (o (v.read (X k))) = ∑ k ∈ range N, W k * T (x k) := sum_congr rfl fun k hk => by
  obtain ⟨y, hy⟩ := g.reach k (mem_range.1 hk)
  rw [← hy, v.recover, hx k (mem_range.1 hk) y hy]

private theorem Form.whole (g : Form v m a b w₀ w₁ s n N W X) : ∑ k ∈ range N, W k = (w₀ + w₁)^n := by
  have := (g.sum fun _ => 1).symm.trans (paths_constant m a b w₀ w₁ 1 n _)
  simpa using this

/-- With the mass in the weights. -/
theorem Repeats.raw (r : Repeats d o none n s next e) (h : Shared e 1 ss) (t : Two e next v z₀ z₁ 1 m a b w₀ w₁ 0) (g : Form v m a b w₀ w₁ s n N W X) (hx : ∀ k, k < N → ∀ y, v.embed y = X k → o y = x k) (rows : Rows l W x N) :
    TotalEq d l := fun T => by
  rw [tested r h.total t g (.inl rfl) T 0 (fun _ hc => by cases hc), g.shown hx, rows]; simp

theorem Repeats.normalized (r : Repeats d o none n s next e) (h : Normal e M ss) (t : Two e next v z₀ z₁ M m a b w₀ w₁ 0) (g : Form v m a b w₀ w₁ s n N W X)
    (hx : ∀ k, k < N → ∀ y, v.embed y = X k → o y = x k) (rows : Rows l W x N) : Normalized d l := by
  have p := pow_pos h.1 n
  have one := (add_zero _).symm.trans (t.unit h s)
  have h := h.2.1.total
  refine ⟨M^n, p, ?_, fun T => ?_⟩
  · refine (tested r h t g (.inl rfl) (fun _ => 1) 0 fun _ hc => by cases hc).trans ?_
    simp only [mul_one]
    rw [g.whole, one]; simp
  · rw [integrate_scaleValue, tested r h t g (.inl rfl) T 0 (fun _ hc => by cases hc), g.shown hx, rows]
    simp [Value.mul, inv_mul_cancel_left₀ p.ne']
end

section
variable {d : Option (D (D A))}

private theorem failed (l : Option (D A)) (p : ℝ) (T : D A → ℝ) {r : ℝ} (h : (l.bind fun a => integrate a fun x => some (T (.dirac x))) = some r) :
    ((withFailure l p).bind fun b => integrate b fun x => some (T x)) = some (r + p * T .zero) := by
  unfold withFailure
  rw [integrate_addValue, MixtureObservation.bind_test l _ _]
  show Value.add (l.bind fun a => integrate a fun x => some (T (.dirac x))) _ = _
  rw [h]; rfl

/-- What is left behind all rounds, and what has failed by then. -/
private theorem kept (n : ℕ) (one : w₀ + w₁ + q = 1) : q * level (w₀ + w₁) n = 1 - (w₀ + w₁)^n := by
  rw [show q = 1 - (w₀ + w₁) by linarith]; exact mul_neg_geom_sum _ n

private theorem marked_test (r : Repeats d (fun y => .dirac (o y)) (some .zero) n s next e) (h : Total e) (t : Two e next v z₀ z₁ M m a b w₀ w₁ q) (g : Form v m a b w₀ w₁ s n N W X) (z : q = 0 ∨ M = 1)
    (hx : ∀ k, k < N → ∀ y, v.embed y = X k → o y = x k) (T : D A → ℝ) : (d.bind fun c => integrate c fun y => some (T y)) =
      some (M^n * (∑ k ∈ range N, W k * T (.dirac (x k)) + q * level (w₀ + w₁) n * T .zero)) := by
  rw [tested r h t g z T (T .zero) (fun c hc => by cases hc; rfl), g.shown hx fun a => T (.dirac a)]
  congr 3; ring

/-- All rounds have the mass one, with the failures. -/
theorem Repeats.marked_raw {p : ℝ} (r : Repeats d (fun y => .dirac (o y)) (some .zero) n s next e) (h : Normal e 1 ss) (hp : 1 - (w₀ + w₁)^n = p) (t : Two e next v z₀ z₁ 1 m a b w₀ w₁ q) (g : Form v m a b w₀ w₁ s n N W X)
    (hx : ∀ k, k < N → ∀ y, v.embed y = X k → o y = x k) (rows : Rows l W x N) : TotalEq d (withFailure l p) := fun T => by
  have one := t.unit h s
  rw [marked_test r h.2.1.total t g (.inr rfl) hx, failed _ _ T (rows fun a => T (.dirac a)), kept n one, hp]; simp

theorem Repeats.marked {p : ℝ} (r : Repeats d (fun y => .dirac (o y)) (some .zero) n s next e) (h : Normal e 1 ss) (hp : 1 - (w₀ + w₁)^n = p) (t : Two e next v z₀ z₁ 1 m a b w₀ w₁ q) (g : Form v m a b w₀ w₁ s n N W X)
    (hx : ∀ k, k < N → ∀ y, v.embed y = X k → o y = x k) (rows : Rows l W x N) : Normalized d (withFailure l p) := by
  have one := t.unit h s
  refine ⟨1, one_pos, ?_, fun T => ?_⟩
  · refine (marked_test r h.2.1.total t g (.inr rfl) hx fun _ => 1).trans ?_
    simp only [mul_one]
    rw [g.whole, kept n one]; simp
  · rw [integrate_scaleValue, Repeats.marked_raw r h hp t g hx rows T]
    cases (withFailure _ _ : Option (D (D A))).bind _ <;> simp [Value.mul]

/-- No round fails. -/
theorem Repeats.sure_raw (r : Repeats d (fun y => .dirac (o y)) (some .zero) n s next e) (h : Shared e 1 ss) (t : Two e next v z₀ z₁ 1 m a b w₀ w₁ 0) (g : Form v m a b w₀ w₁ s n N W X)
    (hx : ∀ k, k < N → ∀ y, v.embed y = X k → o y = x k) (rows : Rows l W x N) : TotalEq d (withFailure l 0) := fun T => by
  rw [marked_test r h.total t g (.inl rfl) hx, failed _ _ T (rows fun a => T (.dirac a))]; simp

theorem Repeats.sure (r : Repeats d (fun y => .dirac (o y)) (some .zero) n s next e) (h : Normal e M ss) (t : Two e next v z₀ z₁ M m a b w₀ w₁ 0) (g : Form v m a b w₀ w₁ s n N W X)
    (hx : ∀ k, k < N → ∀ y, v.embed y = X k → o y = x k) (rows : Rows l W x N) : Normalized d (withFailure l 0) := by
  have p := pow_pos h.1 n
  have one := (add_zero _).symm.trans (t.unit h s)
  have h := h.2.1.total
  refine ⟨M^n, p, ?_, fun T => ?_⟩
  · refine (marked_test r h t g (.inl rfl) hx fun _ => 1).trans ?_
    simp only [mul_one]
    rw [g.whole, one]; simp
  · rw [integrate_scaleValue, marked_test r h t g (.inl rfl) hx, failed _ _ T (rows fun a => T (.dirac a))]
    simp [Value.mul, inv_mul_cancel_left₀ p.ne']

/-- All numbers are the same one. -/
theorem Rows.constant {A : Type} (g : Form v m a b w₀ w₁ s n N W X) {w : ℝ} (hw : (w₀ + w₁)^n = w) (a : A) : Rows (some (.scale w (.dirac a))) W (fun _ => a) N := fun T => by
  show some (w * T a) = _
  rw [← sum_mul, g.whole, hw]
theorem Rows.constant_sure {A : Type} (g : Form v m a b w₀ w₁ s n N W X) (hw : (w₀ + w₁)^n = 1) (a : A) : Rows (some (.dirac a)) W (fun _ => a) N := fun T => by
  show some (T a) = _
  rw [← sum_mul, g.whole, hw, one_mul]

/-! The share of the failures. -/

/-- The weights are not negative. -/
theorem Two.least [Knowledge] [Sound] (h : Shared e M ss) (pos : e.nonneg = true) (hM : 0 < M) (t : Two e next v z₀ z₁ M m a b w₀ w₁ q) (y : R) : 0 ≤ w₀ + w₁ ∧ 0 ≤ q := by
  have least (u c : ℝ) (hu : 0 ≤ u) (hc : 0 ≤ c) : 0 ≤ w₀ * c + w₁ * c + q * u := by
    have := h.least pos hM (g := moved next u (fun _ => c) y) fun l => by cases l <;> assumption
    rwa [← mul_right_injective₀ hM.ne' ((ahead_shared h next u (fun _ => c) y).symm.trans (t.test u _ y))]
  exact ⟨by simpa using least 0 1 le_rfl zero_le_one, by simpa using least 1 0 zero_le_one le_rfl⟩

/-- Tests of the successes, which need no value for other markers. -/
private theorem success (r : Repeats d (fun y => .dirac (o y)) (some .zero) n s next e) (h : Total e) (f : A → ℝ) :
    ((bindValue d (some some)).bind fun c => integrate c fun y => some (f y)) = some ((ahead next e 0)^[n] (fun y => f (o y)) s) :=
  (MixtureObservation.bind_test d some _).trans (r h (fun c => integrate c fun y => some (f y)) (fun y => f (o y)) 0 (fun h => by cases h) (fun _ => rfl) fun c hc => by cases hc; rfl)

private theorem parts (r : Repeats d (fun y => .dirac (o y)) (some .zero) n s next e) (h : Total e) (t : Two e next v z₀ z₁ M m a b w₀ w₁ q) (z : q = 0 ∨ M = 1) :
    massValue d = some (M^n * ((w₀ + w₁)^n + q * level (w₀ + w₁) n)) ∧ massValue (bindValue d (some some)) = some (M^n * (w₀ + w₁)^n) := by
  refine ⟨?_, (success r h fun _ => 1).trans ?_⟩
  · have := r h (fun _ => some 1) (fun _ => 1) 1 (fun h => by cases h) (fun _ => rfl) fun _ _ => rfl
    rw [t.tests z, paths_constant] at this
    simpa using this
  · rw [t.tests z, paths_constant]; simp

theorem Repeats.failures [Knowledge] [Sound] {p : ℝ} (r : Repeats d (fun y => .dirac (o y)) (some .zero) n s next e) (h : Normal e 1 ss) (pos : e.nonneg = true) (hp : 1 - (w₀ + w₁)^n = p) (t : Two e next v z₀ z₁ 1 m a b w₀ w₁ q) :
    FailureShare d (bindValue d (some some)) p ∧ FailureMass d (bindValue d (some some)) p := by
  subst hp
  have one := t.unit h s
  obtain ⟨l, l'⟩ := t.least h.2.1 pos one_pos s
  obtain ⟨h1, h2⟩ := parts r h.2.1.total t (.inr rfl)
  rw [kept n one] at h1
  have g : (w₀ + w₁)^n ≤ 1 := pow_le_one₀ l (by linarith)
  exact ⟨⟨1, _, h1.trans (by simp), h2.trans (congrArg some (by rw [one_pow, one_mul])), pow_nonneg l n, g, by simp⟩, ⟨1, _, h1.trans (by simp), h2.trans (congrArg some (by rw [one_pow, one_mul])), pow_nonneg l n, g, by simp⟩⟩

theorem Repeats.no_failures (r : Repeats d (fun y => .dirac (o y)) (some .zero) n s next e) (h : Normal e M ss) (t : Two e next v z₀ z₁ M m a b w₀ w₁ 0) :
    FailureShare d (bindValue d (some some)) 0 := by
  obtain ⟨h1, h2⟩ := parts r h.2.1.total t (.inl rfl)
  have p := pow_pos h.1 n
  have one := (add_zero _).symm.trans (t.unit h s)
  rw [one, one_pow, zero_mul, add_zero, mul_one] at h1
  rw [one, one_pow, mul_one] at h2
  exact ⟨_, _, h1, h2, p.le, le_rfl, by rw [if_neg p.ne', div_self p.ne', sub_self]⟩

theorem Repeats.no_failures_raw [Knowledge] [Sound] (r : Repeats d (fun y => .dirac (o y)) (some .zero) n s next e) (h : Shared e 1 ss) (pos : e.nonneg = true) (t : Two e next v z₀ z₁ 1 m a b w₀ w₁ 0) :
    FailureMass d (bindValue d (some some)) 0 := by
  obtain ⟨h1, h2⟩ := parts r h.total t (.inl rfl)
  refine ⟨_, _, h1, h2, mul_nonneg (by simp) (pow_nonneg (t.least h pos one_pos s).1 n), by simp, by simp⟩
end

/-! Means. -/

/-- A round takes the number `x` to `p·x + q` in the mean of the outcomes that
do not fail, which have the weight `w`. -/
structure Drift (e : Program) (next : Label → R → R) (v : OrbitView R) (M w p q : ℝ) : Prop where
  test : ∀ c k y, ahead next e 0 (fun y => c * v.embed y + k) y = M * (w * (c * (p * v.embed y + q) + k))

variable {w p c k : ℝ}

theorem Drift.tests (t : Drift e next v M w p q) (c k : ℝ) : ∀ (n : ℕ) (y : R),
    (ahead next e 0)^[n] (fun y => c * v.embed y + k) y = M^n * (w^n * (c * (v.embed y * p^n + q * level p n) + k))
  | 0, y => by simp [level]
  | n+1, y => by
    have f : (ahead next e 0)^[n] (fun y => c * v.embed y + k) = fun y => (M^n * w^n * c * p^n) * v.embed y + M^n * w^n * (c * (q * level p n) + k) := funext fun y => by rw [t.tests c k n]; ring
    rw [Function.iterate_succ_apply', f, t.test, show level p (n+1) = level p n + p^n from sum_range_succ _ n]; ring

/-- With each of these results the number `x` goes on as `m·x + a`. -/
def Moves (next : Label → R → R) (v : OrbitView R) : List Cells.Share → List (Term × Term) → Prop
  | [], [] => True
  | s :: ss, t :: ts => ((∀ u f y, moved next u f y s.v = f (next s.v y)) ∧ ∀ y, v.embed (next s.v y) = t.1.denote [] * v.embed y + t.2.denote []) ∧ Moves next v ss ts
  | _, _ => False

private theorem moves_spent (x c k : ℝ) (y : R) (hx : v.embed y = x) : ∀ {ss : List Cells.Share} {ts : List (Term × Term)}, Moves next v ss ts →
    Cells.spent (moved next 0 (fun y => c * v.embed y + k) y) ss = c * ((Cells.dot ss (ts.map Prod.fst)).denote [] * x + (Cells.dot ss (ts.map Prod.snd)).denote []) + k * (Cells.amount ss).denote []
  | [], [], _ => by simp [Cells.spent, Cells.dot, Cells.amount, Term.denote]
  | s :: ss, t :: ts, ⟨⟨h, g⟩, hs⟩ => by
    show s.w.denote [] * _ + Cells.spent _ ss = _
    rw [moves_spent x c k y hx hs, h, g, hx]
    simp only [List.map_cons, Cells.dot, Cells.amount, Term.plus_value, Term.times_value]; ring
  | [], _ :: _, h | _ :: _, [], h => h.elim

private theorem spent_last (g : Label → ℝ) (f : Cells.Share) : ∀ ss : List Cells.Share, Cells.spent g (ss ++ [f]) = Cells.spent g ss + f.w.denote [] * g f.v
  | [] => add_comm _ _
  | _ :: ss => (congrArg (_ + ·) (spent_last g f ss)).trans (add_assoc _ _ _).symm

section
variable {ts : List (Term × Term)} {W P Q : Term} {hs : List Fact} {N₁ N₂ N₃ : Option Names}

theorem Drift.of [Knowledge] [Sound] (k : ∀ f ∈ hs, Fact.holds [] f) (h : Shared e M ss) (hm : Moves next v ss ts) (hw : (Cells.amount ss).agrees hs N₁ W = true) (hp : (Cells.dot ss (ts.map Prod.fst)).agrees hs N₂ (W.times P) = true)
    (hq : (Cells.dot ss (ts.map Prod.snd)).agrees hs N₃ (W.times Q) = true) : Drift e next v M (W.denote []) (P.denote []) (Q.denote []) :=
  ⟨fun c l y => by rw [ahead_shared h, moves_spent _ c l y rfl hm, Term.agrees_value k hw, Term.agrees_value k hp, Term.agrees_value k hq, Term.times_value, Term.times_value]; ring⟩
theorem Drift.failing [Knowledge] [Sound] (k : ∀ f ∈ hs, Fact.holds [] f) (h : Shared e M (ss ++ [f])) (hf : f.v = []) (hm : Moves next v ss ts) (hw : (Cells.amount ss).agrees hs N₁ W = true) (hp : (Cells.dot ss (ts.map Prod.fst)).agrees hs N₂ (W.times P) = true)
    (hq : (Cells.dot ss (ts.map Prod.snd)).agrees hs N₃ (W.times Q) = true) : Drift e next v M (W.denote []) (P.denote []) (Q.denote []) :=
  ⟨fun c l y => by rw [ahead_shared h, spent_last, lost hf, moves_spent _ c l y rfl hm, Term.agrees_value k hw, Term.agrees_value k hp, Term.agrees_value k hq, Term.times_value, Term.times_value]; ring⟩
end

theorem above [Knowledge] [Sound] {hs : List Fact} (k : ∀ f ∈ hs, Fact.holds [] f) {W : Term} (h : W.evident hs .above = true) : 0 < W.denote [] := Term.evident_spec k h

variable {score : A → ℝ} {G H μ : ℝ}

theorem Repeats.moment {d : Option (D A)} (r : Repeats d o none n s next e) (h : Total e) (t : Drift e next v 1 w p q) (hs : ∀ y, score (o y) = c * v.embed y + k) (hH : p^n = H) (hG : level p n = G)
    (hμ : w^n * (c * (v.embed s * H + q * G) + k) = μ) : RawIntegral d score μ := by
  have := r h (fun y => some (score y)) (fun y => c * v.embed y + k) 0 (fun _ _ => ⟨_, rfl⟩) (fun y => congrArg some (hs y)) fun _ hc => by cases hc
  rw [t.tests, hH, hG, hμ, one_pow, one_mul] at this
  exact this

theorem Repeats.mean {d : Option (D A)} (r : Repeats d o none n s next e) (h : Total e) (hM : 0 < M) (hw : 0 < w) (t : Drift e next v M w p q) (hs : ∀ y, score (o y) = c * v.embed y + k) (hH : p^n = H) (hG : level p n = G)
    (hμ : c * (v.embed s * H + q * G) + k = μ) : ConditionalMean d score μ := by
  refine ⟨M^n * w^n, by positivity, ?_, ?_⟩
  · have := r h (fun _ => some 1) (fun y => 0 * v.embed y + 1) 0 (fun _ _ => ⟨_, rfl⟩) (fun y => congrArg some (by ring)) fun _ hc => by cases hc
    rw [t.tests] at this
    exact this.trans (congrArg some (by ring))
  · have := r h (fun y => some (score y)) (fun y => c * v.embed y + k) 0 (fun _ _ => ⟨_, rfl⟩) (fun y => congrArg some (hs y)) fun _ hc => by cases hc
    rw [t.tests, hH, hG, hμ, ← mul_assoc] at this
    exact this

theorem Repeats.marked_moment {d : Option (D (D A))} (r : Repeats d (fun y => .dirac (o y)) (some .zero) n s next e) (h : Total e) (t : Drift e next v 1 w p q) (hs : ∀ y, score (o y) = c * v.embed y + k) (hH : p^n = H) (hG : level p n = G)
    (hμ : w^n * (c * (v.embed s * H + q * G) + k) = μ) : RawIntegral (bindValue d (some some)) score μ := by
  refine (success r h score).trans ?_
  rw [funext hs, t.tests, hH, hG, hμ, one_pow, one_mul]

theorem Repeats.marked_mean {d : Option (D (D A))} (r : Repeats d (fun y => .dirac (o y)) (some .zero) n s next e) (h : Total e) (hM : 0 < M) (hw : 0 < w) (t : Drift e next v M w p q) (hs : ∀ y, score (o y) = c * v.embed y + k) (hH : p^n = H) (hG : level p n = G)
    (hμ : c * (v.embed s * H + q * G) + k = μ) : ConditionalMean (bindValue d (some some)) score μ := by
  refine ⟨M^n * w^n, by positivity, (success r h fun _ => 1).trans ?_, (success r h score).trans ?_⟩
  · rw [show (fun _ : R => (1 : ℝ)) = fun y => 0 * v.embed y + 1 from funext fun _ => by ring, t.tests]
    exact congrArg some (by ring)
  · rw [funext hs, t.tests, hH, hG, hμ, ← mul_assoc]

/-- Where all rounds fail, there is a success without any rounds only. -/
theorem Repeats.never_moment {d : Option (D (D A))} (r : Repeats d (fun y => .dirac (o y)) (some .zero) n s next e) (h : Total e) (t : Two e next v z₀ z₁ M m a b 0 0 q) (z : q = 0 ∨ M = 1) (hμ : score (o s) = μ) :
    RawIntegral (bindValue d (some some)) score (if n = 0 then μ else 0) := by
  refine (success r h score).trans (congrArg some ?_)
  cases n with
  | zero => exact hμ
  | succ n => rw [t.tests z, paths]; simp
theorem Repeats.never_mean {d : Option (D (D A))} (r : Repeats d (fun y => .dirac (o y)) (some .zero) n s next e) (h : Total e) (t : Two e next v z₀ z₁ M m a b 0 0 q) (z : q = 0 ∨ M = 1) (hμ : score (o s) = μ) :
    ConditionedMean (bindValue d (some some)) score (if n = 0 then μ else 0) := by
  by_cases hn : n = 0
  · subst hn
    exact .inl ⟨1, one_pos, (success r h fun _ => 1).trans rfl, (Repeats.never_moment r h t z hμ).trans (by rw [one_mul])⟩
  · rw [if_neg hn]
    refine .inr ⟨(parts r h t z).2.trans ?_, rfl⟩
    rw [add_zero, zero_pow hn, mul_zero]
end

/-! The cases of the parameters. -/

theorem Repeats.within {α : Type} [Values] [Knowledge] [Sound] {d : Option (D α)} {out : R → α} {fail : Option α} {n : ℕ} {s : R} {next : Label → R → R} {e e' : Program} (r : Repeats d out fail n s next e) (h : e.pruned = e') :
    Repeats d out fail n s next e' := r.congr fun _ => h ▸ Program.pruned_test e []
theorem Repeats.fixed {α : Type} [Values] {d : Option (D α)} {out : R → α} {fail : Option α} {n : ℕ} {s : R} {next : Label → R → R} {e : Program} (r : Repeats d out fail n s next e) {i : ℕ} {u : Term} (h : ∀ xs, Values.value i = u.denote xs) :
    Repeats d out fail n s next (e.fixed i u) := r.congr fun _ => Program.fixed_test h e []

#qsym_check_axioms paths_count
#qsym_check_axioms paths_digits
#qsym_check_axioms Normal.of
#qsym_check_axioms Shared.least
#qsym_check_axioms Rows.range
#qsym_check_axioms Repeats.raw
#qsym_check_axioms Repeats.normalized
#qsym_check_axioms Repeats.marked_raw
#qsym_check_axioms Repeats.marked
#qsym_check_axioms Repeats.sure_raw
#qsym_check_axioms Repeats.sure
#qsym_check_axioms Repeats.failures
#qsym_check_axioms Repeats.no_failures
#qsym_check_axioms Repeats.no_failures_raw
#qsym_check_axioms Repeats.moment
#qsym_check_axioms Repeats.mean
#qsym_check_axioms Repeats.marked_moment
#qsym_check_axioms Repeats.marked_mean
#qsym_check_axioms Repeats.never_moment
#qsym_check_axioms Repeats.never_mean
end QSym.Distribution.Rounds
