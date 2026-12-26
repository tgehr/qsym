import QSym.DistributionAbsorption

/-! Walks on the naturals that go down by one at most, as a gambler's: a kernel whose
value at n+1 is a sum of multiples of its values at n+d for constants d≥0, some of them
above 0, and whose value at 0 is a point mass. Its value at n is the same point mass with
the weight x^n for the least solution x≥0 of x = ∑ w·x^d, the probability to come down
by one. -/

noncomputable section
namespace QSym.Distribution.Atomic.Walk
open scoped ENNReal Topology
open Filter

/-- The value at n+1, by those at n+d. -/
inductive Row where
  | call (w : ℝ) (d : ℕ)
  | plain (d : ℕ)
  | add (a b : Row)

namespace Row

def run (k : ℕ → Option (D α)) (n : ℕ) : Row → Option (D α)
  | .call w d => scaleValue (some w) (k (n+d))
  | .plain d => k (n+d)
  | .add a b => addValue (a.run k n) (b.run k n)

/-- ∑ w·x^d. -/
def sum (x : ℝ) : Row → ℝ
  | .call w d => w * x^d
  | .plain d => x^d
  | .add a b => a.sum x + b.sum x

/-- Its slope at x. -/
def slope (x : ℝ) : Row → ℝ
  | .call w d => w * (d * x^(d-1))
  | .plain d => d * x^(d-1)
  | .add a b => a.slope x + b.slope x

def Positive : Row → Prop
  | .call w _ => 0 ≤ w
  | .plain _ => True
  | .add a b => a.Positive ∧ b.Positive

/-- Whether a call goes down, and whether one does not. -/
def falls : Row → Bool
  | .call _ d | .plain d => d == 0
  | .add a b => a.falls || b.falls
def stays : Row → Bool
  | .call _ d | .plain d => d != 0
  | .add a b => a.stays || b.stays

/-- One with a weight goes up. -/
def Climbs : Row → Prop
  | .call w d => 0 < w ∧ 2 ≤ d
  | .plain d => 2 ≤ d
  | .add a b => a.Climbs ∨ b.Climbs

def weigh (u : ℕ → ℝ≥0∞) (n : ℕ) : Row → ℝ≥0∞
  | .call w d => ENNReal.ofReal w * u (n+d)
  | .plain d => u (n+d)
  | .add a b => a.weigh u n + b.weigh u n

def visit (v : ℕ → Set α) (n : ℕ) : Row → Set α
  | .call _ d | .plain d => v (n+d)
  | .add a b => a.visit v n ∪ b.visit v n

theorem run_presents {a : α} {k : ℕ → Option (D α)} {u : ℕ → ℝ≥0∞} {v : ℕ → Set α}
    (h : ∀ m, ∃ e, k m = some e ∧ Presents e (fun y => u m * atom a y, v m)) (n : ℕ) :
    ∀ r : Row, r.Positive → ∃ e, r.run k n = some e ∧ Presents e (fun y => r.weigh u n * atom a y, r.visit v n)
  | .call w d, hw => by
    obtain ⟨e, he, hr, hv⟩ := h (n+d)
    refine ⟨.scale w e, by simp [run, he, scaleValue], ?_, by rw [visited_scale]; exact hv⟩
    simpa only [weigh, mul_assoc] using hr.scale hw
  | .plain d, _ => h (n+d)
  | .add a b, hr => by
    obtain ⟨e, he, h1, v1⟩ := run_presents h n a hr.1
    obtain ⟨g, hg, h2, v2⟩ := run_presents h n b hr.2
    refine ⟨.add e g, by simp [run, he, hg, addValue], ?_, by rw [visited_add, v1, v2]; rfl⟩
    simpa only [weigh, add_mul] using h1.add h2

theorem weigh_mono {u v : ℕ → ℝ≥0∞} (h : ∀ m, u m ≤ v m) (n : ℕ) : ∀ r : Row, r.weigh u n ≤ r.weigh v n
  | .call _ d => mul_le_mul_left' (h (n+d)) _
  | .plain d => h (n+d)
  | .add a b => add_le_add (weigh_mono h n a) (weigh_mono h n b)

theorem visit_mono {u v : ℕ → Set α} (h : ∀ m, u m ⊆ v m) (n : ℕ) : ∀ r : Row, r.visit u n ⊆ r.visit v n
  | .call _ d | .plain d => h (n+d)
  | .add a b => Set.union_subset_union (visit_mono h n a) (visit_mono h n b)

theorem visit_within {v : ℕ → Set α} {s : Set α} (h : ∀ m, v m ⊆ s) (n : ℕ) : ∀ r : Row, r.visit v n ⊆ s
  | .call _ d | .plain d => h (n+d)
  | .add a b => Set.union_subset (visit_within h n a) (visit_within h n b)

theorem visit_falls {v : ℕ → Set α} (n : ℕ) : ∀ r : Row, r.falls = true → v n ⊆ r.visit v n
  | .call _ d, h | .plain d, h => by
    have e : d = 0 := by simpa [falls] using h
    subst e; exact Set.Subset.refl _
  | .add a b, h => by
    rcases Bool.or_eq_true _ _ |>.mp h with h | h
    · exact (visit_falls n a h).trans Set.subset_union_left
    · exact (visit_falls n b h).trans Set.subset_union_right

theorem weigh_iSup {u : ℕ → ℕ → ℝ≥0∞} (h : ∀ m, Monotone (fun d => u d m)) (n : ℕ) :
    ∀ r : Row, r.weigh (fun m => ⨆ d, u d m) n = ⨆ d, r.weigh (u d) n
  | .call _ d => ENNReal.mul_iSup ..
  | .plain _ => rfl
  | .add a b => by
    show a.weigh _ n + b.weigh _ n = _
    rw [weigh_iSup h n a, weigh_iSup h n b]
    exact ENNReal.iSup_add_iSup_of_monotone (fun _ _ e => weigh_mono (fun m => h m e) n a) (fun _ _ e => weigh_mono (fun m => h m e) n b)

theorem sum_nonneg {x : ℝ} (hx : 0 ≤ x) : ∀ r : Row, r.Positive → 0 ≤ r.sum x
  | .call _ d, h => mul_nonneg h (pow_nonneg hx d)
  | .plain d, _ => pow_nonneg hx d
  | .add a b, h => add_nonneg (sum_nonneg hx a h.1) (sum_nonneg hx b h.2)

theorem sum_mono {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) : ∀ r : Row, r.Positive → r.sum x ≤ r.sum y
  | .call _ d, p => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx h d) p
  | .plain d, _ => pow_le_pow_left₀ hx h d
  | .add a b, p => add_le_add (sum_mono hx h a p.1) (sum_mono hx h b p.2)

theorem sum_continuous : ∀ r : Row, Continuous (fun x => r.sum x)
  | .call _ d => continuous_const.mul (continuous_pow d)
  | .plain d => continuous_pow d
  | .add a b => (sum_continuous a).add (sum_continuous b)

theorem weigh_pow {x y : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    ∀ r : Row, r.Positive → r.weigh (fun m => ENNReal.ofReal x ^ m) n = ENNReal.ofReal x ^ n * ENNReal.ofReal (r.sum x)
  | .call w d, h => by
    show ENNReal.ofReal w * ENNReal.ofReal x ^ (n+d) = _ * ENNReal.ofReal (w * x^d)
    rw [ENNReal.ofReal_mul h, ENNReal.ofReal_pow hx, pow_add]; ring
  | .plain d, _ => by
    show ENNReal.ofReal x ^ (n+d) = _ * ENNReal.ofReal (x^d)
    rw [ENNReal.ofReal_pow hx, pow_add]
  | .add a b, h => by
    show a.weigh _ n + b.weigh _ n = _ * ENNReal.ofReal (a.sum x + b.sum x)
    rw [weigh_pow (y := y) hx n a h.1, weigh_pow (y := y) hx n b h.2, ENNReal.ofReal_add (sum_nonneg hx a h.1) (sum_nonneg hx b h.2), mul_add]

theorem weigh_scaled {x : ℝ} (hx : 0 ≤ x) (c : ℝ≥0∞) (n m : ℕ) (u : ℕ → ℝ≥0∞) :
    ∀ r : Row, r.Positive → (∀ d, c * ENNReal.ofReal x ^ (m+d) ≤ u (n+d)) →
      c * ENNReal.ofReal x ^ m * ENNReal.ofReal (r.sum x) ≤ r.weigh u n
  | .call w d, h, hu => by
    show _ * ENNReal.ofReal (w * x^d) ≤ ENNReal.ofReal w * u (n+d)
    rw [ENNReal.ofReal_mul h, ENNReal.ofReal_pow hx]
    calc _ = ENNReal.ofReal w * (c * ENNReal.ofReal x ^ (m+d)) := by rw [pow_add]; ring
      _ ≤ _ := mul_le_mul_left' (hu d) _
  | .plain d, _, hu => by
    show _ * ENNReal.ofReal (x^d) ≤ u (n+d)
    rw [ENNReal.ofReal_pow hx, mul_assoc, ← pow_add]; exact hu d
  | .add a b, h, hu => by
    show _ * ENNReal.ofReal (a.sum x + b.sum x) ≤ a.weigh u n + b.weigh u n
    rw [ENNReal.ofReal_add (sum_nonneg hx a h.1) (sum_nonneg hx b h.2), mul_add]
    exact add_le_add (weigh_scaled hx c n m u a h.1 hu) (weigh_scaled hx c n m u b h.2 hu)

theorem run_missing {k : ℕ → Option (D α)} (h : ∀ m, k (m+1) = none) (n : ℕ) : ∀ r : Row, r.stays = true → r.run k n = none
  | .call _ d, s => by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show d ≠ 0 by simpa [stays] using s)
    show scaleValue _ (k (n+(d+1))) = none
    rw [show n+(d+1) = (n+d)+1 from rfl, h]; rfl
  | .plain d, s => by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show d ≠ 0 by simpa [stays] using s)
    exact h (n+d)
  | .add a b, s => by
    show addValue (a.run k n) (b.run k n) = none
    rcases Bool.or_eq_true _ _ |>.mp s with s | s
    · rw [run_missing h n a s]; rfl
    · rw [run_missing h n b s]; cases a.run k n <;> rfl

theorem run_falls {k : ℕ → Option (D α)} {n : ℕ} (h : k n = none) : ∀ r : Row, r.falls = true → r.run k n = none
  | .call _ d, s => by
    obtain rfl : d = 0 := by simpa [falls] using s
    show scaleValue _ (k (n+0)) = none
    rw [Nat.add_zero, h]; rfl
  | .plain d, s => by
    obtain rfl : d = 0 := by simpa [falls] using s
    exact h
  | .add a b, s => by
    show addValue (a.run k n) (b.run k n) = none
    rcases Bool.or_eq_true _ _ |>.mp s with s | s
    · rw [run_falls h a s]; rfl
    · rw [run_falls h b s]; cases a.run k n <;> rfl

/-- A power lies above its tangents. -/
theorem tangent {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : ∀ d : ℕ, d * x^(d-1) * (y-x) ≤ y^d - x^d
  | 0 => by simp
  | 1 => by simp
  | d+2 => by
    have ih := tangent hx hy (d+1)
    simp only [Nat.add_sub_cancel, Nat.succ_sub_succ, tsub_zero] at ih ⊢
    have e : y^(d+2) - x^(d+2) - ((d+2:ℕ):ℝ) * x^(d+1) * (y-x) =
        y * (y^(d+1) - x^(d+1) - ((d+1:ℕ):ℝ) * x^d * (y-x)) + ((d+1:ℕ):ℝ) * x^d * (y-x)^2 := by push_cast; ring
    have h1 := mul_nonneg hy (sub_nonneg.mpr ih)
    have h2 : 0 ≤ ((d+1:ℕ):ℝ) * x^d * (y-x)^2 := by positivity
    linarith

theorem tangent_strict {x y : ℝ} (hx : 0 < x) (hy : 0 ≤ y) (h : y ≠ x) (d : ℕ) (hd : 2 ≤ d) : d * x^(d-1) * (y-x) < y^d - x^d := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hd
  have ih := tangent hx.le hy (d+1)
  rw [show 2+d-1 = d+1 by omega, show 2+d = d+2 by omega]
  simp only [Nat.add_sub_cancel] at ih
  have e : y^(d+2) - x^(d+2) - ((d+2:ℕ):ℝ) * x^(d+1) * (y-x) =
      y * (y^(d+1) - x^(d+1) - ((d+1:ℕ):ℝ) * x^d * (y-x)) + ((d+1:ℕ):ℝ) * x^d * (y-x)^2 := by push_cast; ring
  have h1 := mul_nonneg hy (sub_nonneg.mpr ih)
  have h2 : 0 < ((d+1:ℕ):ℝ) * x^d * (y-x)^2 := by
    have := pow_pos hx d; have := sq_pos_of_ne_zero (sub_ne_zero.mpr h); positivity
  linarith

theorem above {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : ∀ r : Row, r.Positive → r.sum x + r.slope x * (y-x) ≤ r.sum y
  | .call w d, h => by
    have := mul_le_mul_of_nonneg_left (tangent hx hy d) h
    simp only [sum, slope]; linarith [mul_assoc w ((d:ℝ) * x^(d-1)) (y-x)]
  | .plain d, _ => by have := tangent hx hy d; simp only [sum, slope]; linarith
  | .add a b, h => by have := above hx hy a h.1; have := above hx hy b h.2; simp only [sum, slope]; linarith [add_mul (a.slope x) (b.slope x) (y-x)]

theorem above_strict {x y : ℝ} (hx : 0 < x) (hy : 0 ≤ y) (n : y ≠ x) : ∀ r : Row, r.Positive → r.Climbs → r.sum x + r.slope x * (y-x) < r.sum y
  | .call w d, _, c => by
    have := mul_lt_mul_of_pos_left (tangent_strict hx hy n d c.2) c.1
    simp only [sum, slope]; linarith [mul_assoc w ((d:ℝ) * x^(d-1)) (y-x)]
  | .plain d, _, c => by have := tangent_strict hx hy n d c; simp only [sum, slope]; linarith
  | .add a b, h, c => by
    simp only [sum, slope]
    rcases c with c | c
    · have := above_strict hx hy n a h.1 c; have := above hx.le hy b h.2; linarith [add_mul (a.slope x) (b.slope x) (y-x)]
    · have := above hx.le hy a h.1; have := above_strict hx hy n b h.2 c; linarith [add_mul (a.slope x) (b.slope x) (y-x)]

/-- A solution where the slope is below 1, or 1 on a walk that goes up, is the least one. -/
theorem least {r : Row} (pos : r.Positive) {x : ℝ} (hx : 0 ≤ x) (root : r.sum x = x) (flat : r.slope x < 1 ∨ r.slope x ≤ 1 ∧ 0 < x ∧ r.Climbs)
    (y : ℝ) (hy : 0 ≤ y) (h : r.sum y = y) : x ≤ y := by
  by_contra lt
  have lt := not_le.mp lt
  rcases flat with s | ⟨s, p, c⟩
  · have := above hx hy r pos; nlinarith
  · have := above_strict p hy lt.ne r pos c; nlinarith

end Row

variable (r : Row) (a : α)

def weight : ℕ → ℕ → ℝ≥0∞
  | 0, _ => 0
  | _+1, 0 => 1
  | d+1, n+1 => r.weigh (weight d) n

def visits : ℕ → ℕ → Set α
  | 0, _ => ∅
  | _+1, 0 => {a}
  | d+1, n+1 => r.visit (visits d) n

theorem weight_mono (n : ℕ) : Monotone (fun d => weight r d n) := by
  apply monotone_nat_of_le_succ
  intro d
  induction d generalizing n with
  | zero => exact zero_le _
  | succ d ih => cases n with
    | zero => exact le_rfl
    | succ n => exact r.weigh_mono ih n

theorem visits_mono (n : ℕ) : Monotone (fun d => visits r a d n) := by
  apply monotone_nat_of_le_succ
  intro d
  induction d generalizing n with
  | zero => exact Set.empty_subset _
  | succ d ih => cases n with
    | zero => exact Set.Subset.refl _
    | succ n => exact r.visit_mono ih n

theorem visits_all (h : r.falls = true) (n : ℕ) : (⨆ d, visits r a d n) = {a} := by
  apply Set.Subset.antisymm
  · refine Set.iUnion_subset fun d => ?_
    induction d generalizing n with
    | zero => exact Set.empty_subset _
    | succ d ih => cases n with
      | zero => exact Set.Subset.refl _
      | succ n => exact r.visit_within ih n
  · have : a ∈ visits r a (n+1) n := by
      induction n with
      | zero => exact Set.mem_singleton a
      | succ n ih => exact r.visit_falls n h ih
    exact Set.singleton_subset_iff.mpr (Set.mem_iUnion.mpr ⟨n+1, this⟩)

def total (n : ℕ) : ℝ≥0∞ := ⨆ d, weight r d n

theorem total_zero : total r 0 = 1 := by
  apply le_antisymm (iSup_le fun d => ?_) (le_iSup_of_le 1 le_rfl)
  cases d with
  | zero => exact zero_le _
  | succ d => exact le_rfl

theorem total_succ (n : ℕ) : total r (n+1) = r.weigh (total r) n := by
  rw [show r.weigh (total r) n = ⨆ d, r.weigh (weight r d) n from r.weigh_iSup (weight_mono r) n]
  exact ((weight_mono r (n+1)).iSup_nat_add 1).symm

variable {r}

theorem total_eq (pos : r.Positive) {x : ℝ} (hx : 0 ≤ x) (root : r.sum x = x) (least : ∀ y, 0 ≤ y → r.sum y = y → x ≤ y) (n : ℕ) :
    total r n = ENNReal.ofReal x ^ n := by
  apply le_antisymm
  · refine iSup_le fun d => ?_
    induction d generalizing n with
    | zero => exact zero_le _
    | succ d ih => cases n with
      | zero => exact le_rfl
      | succ n =>
        refine (r.weigh_mono ih n).trans (le_of_eq ?_)
        rw [r.weigh_pow (y := x) hx n pos, root, pow_succ]
  · let q : ℕ → ℝ := fun k => (fun y => r.sum y)^[k] 0
    have q1 (k) : q (k+1) = r.sum (q k) := Function.iterate_succ_apply' _ _ _
    have q0 (k) : 0 ≤ q k := by
      induction k with
      | zero => exact le_rfl
      | succ k ih => rw [q1]; exact r.sum_nonneg ih pos
    have qx (k) : q k ≤ x := by
      induction k with
      | zero => exact hx
      | succ k ih => rw [q1, ← root]; exact r.sum_mono (q0 k) ih pos
    have qm : Monotone q := by
      apply monotone_nat_of_le_succ; intro k
      induction k with
      | zero => exact q0 1
      | succ k ih => rw [q1 k, q1 (k+1)]; exact r.sum_mono (q0 k) ih pos
    have low (k) : ∀ m, ENNReal.ofReal (q k) ^ m ≤ total r m := by
      induction k with
      | zero =>
        intro m
        cases m with
        | zero => rw [total_zero, pow_zero]
        | succ m => simp [q]
      | succ k ih =>
        have step (n) : ∀ m, ENNReal.ofReal (q (k+1)) ^ n * ENNReal.ofReal (q k) ^ m ≤ total r (n+m) := by
          induction n with
          | zero => intro m; simpa using ih m
          | succ n hn =>
            intro m
            rw [show n+1+m = (n+m)+1 by omega, total_succ]
            have := r.weigh_scaled (q0 k) (ENNReal.ofReal (q (k+1)) ^ n) (n+m) m (total r) pos (fun d => by rw [show n+m+d = n+(m+d) by omega]; exact hn (m+d))
            rw [← q1 k] at this
            calc _ = ENNReal.ofReal (q (k+1)) ^ n * ENNReal.ofReal (q k) ^ m * ENNReal.ofReal (q (k+1)) := by rw [pow_succ]; ring
              _ ≤ _ := this
        intro m; simpa using step m 0
    have bounded : BddAbove (Set.range q) := ⟨x, by rintro _ ⟨k, rfl⟩; exact qx k⟩
    have lim := tendsto_atTop_ciSup qm bounded
    have fixed : r.sum (⨆ k, q k) = ⨆ k, q k := by
      refine tendsto_nhds_unique (((r.sum_continuous.tendsto _).comp lim).congr fun k => ?_) (lim.comp (tendsto_add_atTop_nat 1))
      exact (q1 k).symm
    have same : (⨆ k, q k) = x := le_antisymm (ciSup_le qx) (least _ ((q0 0).trans (le_ciSup bounded 0)) fixed)
    rw [same] at lim
    exact le_of_tendsto' ((ENNReal.continuous_pow n).tendsto _ |>.comp ((ENNReal.continuous_ofReal.tendsto x).comp lim)) (fun k => low k n)

/-- The value of a kernel at states that a natural number each stands for. -/
theorem value_at {ι : Type} (e : ℕ → ι) (f : (ι → Option (D α)) → Option (ι → Option (D α))) (a : α)
    (zero : ∀ k, (f k).bind (· (e 0)) = some (.dirac a)) (succ : ∀ k n, (f k).bind (· (e (n+1))) = r.run (fun m => k (e m)) n)
    (pos : r.Positive) (falls : r.falls = true) (stays : r.stays = true)
    {x : ℝ} (hx : 0 ≤ x) (root : r.sum x = x) (least : ∀ y, 0 ≤ y → r.sum y = y → x ≤ y) (n : ℕ) :
    (functionValue (some f)).bind (· (e n)) = some (if x^n = 1 then .dirac a else .scale (x^n) (.dirac a)) := by
  let body := fun k y => (f k).bind (· y)
  have limits (n : ℕ) : kernelValueAt body (e n) = some (if x^n = 1 then .dirac a else .scale (x^n) (.dirac a)) := by
    have chain (n) : Approximates (fun d => iterateKernel body d (e n)) (fun d => (fun y => weight r d n * atom a y, visits r a d n)) := by
      refine ⟨fun d g h => ⟨fun y => mul_le_mul_right' (weight_mono r n h) _, visits_mono r a n h⟩, fun d => ?_⟩
      induction d generalizing n with
      | zero => exact ⟨.zero, rfl, by simpa [weight] using Represents.zero, visited_zero⟩
      | succ d ih => cases n with
        | zero => exact ⟨.dirac a, zero _, by simpa [weight] using Represents.dirac a, visited_dirac a⟩
        | succ n =>
          obtain ⟨g, hg, h⟩ := Row.run_presents ih n r pos
          exact ⟨g, (succ _ n).trans hg, h⟩
    show limitValue _ = _
    rw [limitValue_eq (chain n)]
    have whole : (⨆ d, ((fun y => weight r d n * atom a y, visits r a d n) : Model α)) = ((fun y => ENNReal.ofReal (x^n) * atom a y), {a}) := by
      apply Prod.ext
      · funext y
        rw [Prod.fst_iSup, iSup_apply]
        show ⨆ d, weight r d n * atom a y = _
        rw [← ENNReal.iSup_mul, show (⨆ d, weight r d n) = total r n from rfl, total_eq pos hx root least, ENNReal.ofReal_pow hx]
      · rw [Prod.snd_iSup]; exact visits_all r a falls n
    rw [whole]; exact realizeChain_singleton a (pow_nonneg hx n) _
  show ((Recursion.settle (fun d => Recursion.iterate f d (e n))).orElse fun _ => kernelValueAt body (e n)) = _
  cases n with
  | zero =>
    rw [Recursion.settle_eq_some (v := .dirac a) 1 (fun d hd => by
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hd
      exact zero _)]
    simp
  | succ n =>
    have missing (d) : ∀ n, Recursion.iterate f d (e (n+1)) = none := by
      induction d with
      | zero => exact fun _ => rfl
      | succ d ih => exact fun n => (succ _ n).trans (r.run_missing ih n stays)
    rw [Recursion.settle_eq_none (by
      rintro ⟨v, N, h⟩
      exact Option.noConfusion ((missing N n).symm.trans (h N le_rfl)))]
    exact limits (n+1)

/-- One that comes down to a missing value has none. -/
theorem missing_at {ι : Type} (e : ℕ → ι) (f : (ι → Option (D α)) → Option (ι → Option (D α)))
    (zero : ∀ k, (f k).bind (· (e 0)) = none) (succ : ∀ k n, (f k).bind (· (e (n+1))) = r.run (fun m => k (e m)) n)
    (falls : r.falls = true) (stays : r.stays = true) (n : ℕ) : (functionValue (some f)).bind (· (e n)) = none := by
  let body := fun k y => (f k).bind (· y)
  have low (n) : ∀ d, n < d → iterateKernel body d (e n) = none := by
    induction n with
    | zero => rintro (_ | d) h
              · exact absurd h (Nat.not_lt_zero _)
              · exact zero _
    | succ n ih => rintro (_ | d) h
                   · exact absurd h (Nat.not_lt_zero _)
                   · exact (succ _ n).trans (r.run_falls (ih d (Nat.lt_of_succ_lt_succ h)) falls)
  have missing (d) : ∀ n, Recursion.iterate f d (e n) = none := by
    induction d with
    | zero => exact fun _ => rfl
    | succ d ih => rintro (_ | n)
                   · exact zero _
                   · exact (succ _ n).trans (r.run_missing (fun m => ih (m+1)) n stays)
  show ((Recursion.settle (fun d => Recursion.iterate f d (e n))).orElse fun _ => kernelValueAt body (e n)) = _
  rw [Recursion.settle_eq_none (by
    rintro ⟨v, N, h⟩
    exact Option.noConfusion ((missing N n).symm.trans (h N le_rfl)))]
  exact limitValue_missing (v := fun d => iterateKernel body d (e n)) (n := n+1) (low n _ (Nat.lt_succ_self n))

/-- The value of the kernel. -/
theorem value (f : (ℕ → Option (D α)) → Option (ℕ → Option (D α))) (a : α)
    (zero : ∀ k, (f k).bind (· 0) = some (.dirac a)) (succ : ∀ k n, (f k).bind (· (n+1)) = r.run k n)
    (pos : r.Positive) (falls : r.falls = true) (stays : r.stays = true)
    {x : ℝ} (hx : 0 ≤ x) (root : r.sum x = x) (least : ∀ y, 0 ≤ y → r.sum y = y → x ≤ y) :
    functionValue (some f) = some (fun n => some (if x^n = 1 then .dirac a else .scale (x^n) (.dirac a))) :=
  congrArg some (funext fun n => value_at (fun n => n) f a zero succ pos falls stays hx root least n)

/-- A value that the first round has at a state is that of the kernel. -/
theorem value_first {ι : Type} (f : (ι → Option (D α)) → Option (ι → Option (D α))) (s : ι) {v : Option (D α)}
    (h : ∀ k, (f k).bind (· s) = v) : (functionValue (some f)).bind (· s) = v := by
  show ((Recursion.settle (fun d => Recursion.iterate f d s)).orElse fun _ => kernelValueAt (fun k y => (f k).bind (· y)) s) = v
  cases v with
  | none =>
    rw [Recursion.settle_eq_none (by
      rintro ⟨v, N, hN⟩
      cases N with
      | zero => exact Option.noConfusion ((h _).symm.trans (hN 1 (Nat.zero_le 1)))
      | succ N => exact Option.noConfusion ((h _).symm.trans (hN (N+1) le_rfl)))]
    exact limitValue_missing (n := 1) (h _)
  | some v =>
    rw [Recursion.settle_eq_some (v := v) 1 (fun d hd => by
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hd
      exact h _)]
    rfl

/-- The rows with numbers as weights. -/
inductive Data where
  | call (w : ℚ) (d : ℕ)
  | plain (d : ℕ)
  | add (a b : Data)

/-- u+v·√D. -/
def real (D : ℚ) (p : ℚ × ℚ) : ℝ := p.1 + p.2 * √(D:ℝ)

namespace Data

def row : Data → Row
  | .call w d => .call w d
  | .plain d => .plain d
  | .add a b => .add a.row b.row

def times (D : ℚ) (p q : ℚ × ℚ) : ℚ × ℚ := (p.1*q.1 + D*(p.2*q.2), p.1*q.2 + p.2*q.1)
def power (D : ℚ) (p : ℚ × ℚ) : ℕ → ℚ × ℚ
  | 0 => (1, 0)
  | n+1 => times D (power D p n) p

theorem real_times {D : ℚ} (hD : 0 ≤ D) (p q : ℚ × ℚ) : real D (times D p q) = real D p * real D q := by
  have h : √(D:ℝ) * √(D:ℝ) = D := Real.mul_self_sqrt (by exact_mod_cast hD)
  simp only [real, times]; push_cast
  linear_combination (-(p.2:ℝ) * q.2) * h
theorem real_power {D : ℚ} (hD : 0 ≤ D) (p : ℚ × ℚ) : ∀ n, real D (power D p n) = real D p ^ n
  | 0 => by simp [real, power]
  | n+1 => by rw [power, real_times hD, real_power hD p n, pow_succ]
theorem real_scale (D w : ℚ) (p : ℚ × ℚ) : real D (w*p.1, w*p.2) = w * real D p := by
  simp only [real]; push_cast; ring
theorem real_add (D : ℚ) (p q : ℚ × ℚ) : real D (p.1+q.1, p.2+q.2) = real D p + real D q := by
  simp only [real]; push_cast; ring

def sum (D : ℚ) (p : ℚ × ℚ) : Data → ℚ × ℚ
  | .call w d => let q := power D p d; (w*q.1, w*q.2)
  | .plain d => power D p d
  | .add a b => let q := a.sum D p; let r := b.sum D p; (q.1+r.1, q.2+r.2)
def slope (D : ℚ) (p : ℚ × ℚ) : Data → ℚ × ℚ
  | .call w d => let q := power D p (d-1); (w*d*q.1, w*d*q.2)
  | .plain d => let q := power D p (d-1); (d*q.1, d*q.2)
  | .add a b => let q := a.slope D p; let r := b.slope D p; (q.1+r.1, q.2+r.2)

theorem sum_real {D : ℚ} (hD : 0 ≤ D) (p : ℚ × ℚ) : ∀ r : Data, r.row.sum (real D p) = real D (r.sum D p)
  | .call w d => by simp only [row, Row.sum, sum]; rw [real_scale, real_power hD]
  | .plain d => (real_power hD p d).symm
  | .add a b => by simp only [row, Row.sum, sum]; rw [sum_real hD p a, sum_real hD p b, real_add]
theorem slope_real {D : ℚ} (hD : 0 ≤ D) (p : ℚ × ℚ) : ∀ r : Data, r.row.slope (real D p) = real D (r.slope D p)
  | .call w d => by simp only [row, Row.slope, slope]; rw [real_scale, real_power hD]; push_cast; ring
  | .plain d => by simp only [row, Row.slope, slope]; rw [show ((d:ℚ)*(power D p (d-1)).1, (d:ℚ)*(power D p (d-1)).2) = ((d:ℚ)*(power D p (d-1)).1, (d:ℚ)*(power D p (d-1)).2) from rfl, real_scale, real_power hD]; push_cast; ring
  | .add a b => by simp only [row, Row.slope, slope]; rw [slope_real hD p a, slope_real hD p b, real_add]

def positive : Data → Bool
  | .call w _ => decide (0 ≤ w)
  | .plain _ => true
  | .add a b => a.positive && b.positive
def climbs : Data → Bool
  | .call w d => decide (0 < w ∧ 2 ≤ d)
  | .plain d => decide (2 ≤ d)
  | .add a b => a.climbs || b.climbs

theorem positive_row : ∀ r : Data, r.positive = true → r.row.Positive
  | .call w _, h => by have := of_decide_eq_true h; show (0:ℝ) ≤ w; exact_mod_cast this
  | .plain _, _ => trivial
  | .add a b, h => by have h := (Bool.and_eq_true _ _).mp h; exact ⟨positive_row a h.1, positive_row b h.2⟩
theorem climbs_row : ∀ r : Data, r.climbs = true → r.row.Climbs
  | .call w _, h => by have := of_decide_eq_true h; exact ⟨by exact_mod_cast this.1, this.2⟩
  | .plain d, h => of_decide_eq_true (p := 2 ≤ d) h
  | .add a b, h => ((Bool.or_eq_true _ _).mp h).imp (climbs_row a) (climbs_row b)

/-- Whether u+v·√D, for l≤√D≤h, is a solution in [0,1) with a slope below 1. -/
def check (r : Data) (D l h : ℚ) (p : ℚ × ℚ) : Bool :=
  r.positive && (row' r).1 && (row' r).2 && decide (0 ≤ D ∧ 0 ≤ h ∧ l*l ≤ D ∧ D ≤ h*h ∧ r.sum D p = p ∧
    0 ≤ p.1 + min (p.2*l) (p.2*h) ∧ p.1 + max (p.2*l) (p.2*h) < 1 ∧ (r.slope D p).1 + max ((r.slope D p).2*l) ((r.slope D p).2*h) < 1)
where row' : Data → Bool × Bool
  | .call _ d | .plain d => (d == 0, d != 0)
  | .add a b => ((row' a).1 || (row' b).1, (row' a).2 || (row' b).2)

/-- Whether 1 is a solution with a slope below 1, or 1 on a walk that goes up. -/
def sure (r : Data) : Bool :=
  r.positive && (check.row' r).1 && (check.row' r).2 && decide ((r.sum 0 (1, 0)).1 = 1 ∧ (r.sum 0 (1, 0)).2 = 0 ∧ (r.slope 0 (1, 0)).2 = 0) &&
    (decide ((r.slope 0 (1, 0)).1 < 1) || decide ((r.slope 0 (1, 0)).1 ≤ 1) && r.climbs)

theorem row'_falls : ∀ r : Data, (check.row' r).1 = r.row.falls
  | .call _ _ | .plain _ => rfl
  | .add a b => by simp only [check.row', row, Row.falls, row'_falls a, row'_falls b]
theorem row'_stays : ∀ r : Data, (check.row' r).2 = r.row.stays
  | .call _ _ | .plain _ => rfl
  | .add a b => by simp only [check.row', row, Row.stays, row'_stays a, row'_stays b]

theorem between {D l h : ℚ} (hh : 0 ≤ h) (h1 : l*l ≤ D) (h2 : D ≤ h*h) (p : ℚ × ℚ) :
    ((p.1 + min (p.2*l) (p.2*h) : ℚ) : ℝ) ≤ real D p ∧ real D p ≤ ((p.1 + max (p.2*l) (p.2*h) : ℚ) : ℝ) := by
  have a1 : (l:ℝ) ≤ √(D:ℝ) := Real.le_sqrt_of_sq_le (by rw [sq]; exact_mod_cast h1)
  have a2 : √(D:ℝ) ≤ h := Real.sqrt_le_iff.mpr ⟨by exact_mod_cast hh, by rw [sq]; exact_mod_cast h2⟩
  simp only [real]; push_cast
  rcases le_total 0 p.2 with s | s
  · have s' : (0:ℝ) ≤ p.2 := by exact_mod_cast s
    have b1 := mul_le_mul_of_nonneg_left a1 s'; have b2 := mul_le_mul_of_nonneg_left a2 s'
    constructor
    · linarith [min_le_left ((p.2:ℝ)*l) (p.2*h)]
    · linarith [le_max_right ((p.2:ℝ)*l) (p.2*h)]
  · have s' : (p.2:ℝ) ≤ 0 := by exact_mod_cast s
    have b1 := mul_le_mul_of_nonpos_left a1 s'; have b2 := mul_le_mul_of_nonpos_left a2 s'
    constructor
    · linarith [min_le_right ((p.2:ℝ)*l) (p.2*h)]
    · linarith [le_max_left ((p.2:ℝ)*l) (p.2*h)]

end Data

variable {f : (ℕ → Option (D α)) → Option (ℕ → Option (D α))} {a : α}

/-- What a check shows: a solution in [0,1) that is the least one. -/
theorem Data.check_root {r : Data} {D l h : ℚ} {p : ℚ × ℚ} (valid : r.check D l h p = true) :
    r.row.Positive ∧ r.row.falls = true ∧ r.row.stays = true ∧ 0 ≤ real D p ∧ real D p < 1 ∧ r.row.sum (real D p) = real D p ∧
      ∀ y, 0 ≤ y → r.row.sum y = y → real D p ≤ y := by
  simp only [Data.check, Bool.and_eq_true, decide_eq_true_eq] at valid
  obtain ⟨⟨⟨pos, falls⟩, stays⟩, hD, hh, h1, h2, root, x0, x1, s1⟩ := valid
  rw [Data.row'_falls] at falls; rw [Data.row'_stays] at stays
  have pos := r.positive_row pos
  have lo : 0 ≤ real D p := le_trans (by exact_mod_cast x0) (Data.between hh h1 h2 p).1
  have hi : real D p < 1 := lt_of_le_of_lt (Data.between hh h1 h2 p).2 (by exact_mod_cast x1)
  have flat : r.row.slope (real D p) < 1 := by
    rw [Data.slope_real hD]; exact lt_of_le_of_lt (Data.between hh h1 h2 _).2 (by exact_mod_cast s1)
  have fix : r.row.sum (real D p) = real D p := by rw [Data.sum_real hD, root]
  exact ⟨pos, falls, stays, lo, hi, fix, Row.least pos lo fix (Or.inl flat)⟩

theorem Data.sure_root {r : Data} (valid : r.sure = true) :
    r.row.Positive ∧ r.row.falls = true ∧ r.row.stays = true ∧ r.row.sum 1 = 1 ∧ ∀ y, 0 ≤ y → r.row.sum y = y → 1 ≤ y := by
  simp only [Data.sure, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at valid
  obtain ⟨⟨⟨⟨pos, falls⟩, stays⟩, e1, e2, e3⟩, flat⟩ := valid
  rw [Data.row'_falls] at falls; rw [Data.row'_stays] at stays
  have pos := r.positive_row pos
  have one : real 0 (1, 0) = 1 := by simp [real]
  have fix : r.row.sum 1 = 1 := by
    have := r.sum_real le_rfl (1, 0); rw [one] at this; rw [this]; simp [real, e1, e2]
  have tilt : r.row.slope 1 = ((r.slope 0 (1, 0)).1 : ℝ) := by
    have := r.slope_real le_rfl (1, 0); rw [one] at this; rw [this]; simp [real, e3]
  have flat : r.row.slope 1 < 1 ∨ r.row.slope 1 ≤ 1 ∧ (0:ℝ) < 1 ∧ r.row.Climbs := by
    rw [tilt]
    rcases flat with h | ⟨h, c⟩
    · exact Or.inl (by exact_mod_cast h)
    · exact Or.inr ⟨by exact_mod_cast h, one_pos, r.climbs_row c⟩
  exact ⟨pos, falls, stays, fix, Row.least pos zero_le_one fix flat⟩

theorem int_above (c n : ℤ) (h : ¬ n ≤ c) : (n - c).toNat ≠ 0 ∧ n = c + ((n - c).toNat : ℤ) := by omega
theorem nat_above (c n : ℕ) (h : ¬ n ≤ c) : n - c ≠ 0 ∧ n = c + (n - c) := by omega

/-- Where a walk is over: the m-th state above, and the number of one above. -/
structure Edge (ι : Type) where
  state : ℕ → ι
  over : ι → Prop
  up : ι → ℕ
  above : ∀ n, ¬ over n → up n ≠ 0 ∧ n = state (up n)

abbrev Edge.zero : Edge ℕ := ⟨fun m => m, fun n => n = 0, fun n => n, fun _ h => ⟨h, rfl⟩⟩
abbrev Edge.nat (c : ℕ) : Edge ℕ := ⟨fun m => c + m, fun n => n ≤ c, fun n => n - c, nat_above c⟩
abbrev Edge.int (c : ℤ) : Edge ℤ := ⟨fun m => c + (m:ℤ), fun n => n ≤ c, fun n => (n - c).toNat, int_above c⟩

section
variable {ι : Type} (b : Edge ι) {f : (ι → Option (D α)) → Option (ι → Option (D α))} {g G : ι → Option (D α)} {a : Option α}

theorem Edge.by_state {v : ℕ → Option (D α)} (low : ∀ k n, b.over n → (f k).bind (· n) = g n)
    (value : ∀ n, (functionValue (some f)).bind (· (b.state n)) = v n) (h0 : ∀ n, b.over n → G n = g n)
    (h1 : ∀ n, ¬ b.over n → G n = v (b.up n)) : functionValue (some f) = some G := by
  refine congrArg some (funext fun n => ?_)
  show (functionValue (some f)).bind (· n) = _
  by_cases h : b.over n
  · rw [h0 n h]; exact value_first f n (fun k => low k n h)
  · rw [h1 n h]; conv_lhs => rw [(b.above n h).2]
    exact value _

/-- The powers of a number below 1, as the engine writes them. -/
theorem Edge.below (r : Data) (low : ∀ k n, b.over n → (f k).bind (· n) = g n) (zero : ∀ k, (f k).bind (· (b.state 0)) = diracValue a)
    (succ : ∀ k n, (f k).bind (· (b.state (n+1))) = r.row.run (fun m => k (b.state m)) n) {D l h : ℚ} {p : ℚ × ℚ} (valid : r.check D l h p = true)
    (h0 : ∀ n, b.over n → G n = g n) {y : Option ℝ} (hy : y = some (real D p)) {up : ι → Option ℕ} (hu : ∀ n, ¬ b.over n → up n = some (b.up n))
    (h1 : ∀ n, ¬ b.over n → G n = scaleValue (Functions.powRN.apply y (up n)) (diracValue a)) : functionValue (some f) = some G := by
  obtain ⟨pos, falls, stays, lo, hi, fix, least⟩ := Data.check_root valid
  cases a with
  | none =>
    refine b.by_state low (missing_at b.state f zero succ falls stays) h0 (fun n h => ?_)
    rw [h1 n h, hy, hu n h]; simp [Function2.apply, Functions.powRN, scaleValue, diracValue]
  | some a =>
    refine b.by_state low (value_at b.state f a zero succ pos falls stays lo fix least) h0 (fun n h => ?_)
    rw [h1 n h, hy, hu n h, if_neg (pow_lt_one₀ lo hi (b.above n h).1).ne]
    simp [Function2.apply, Functions.powRN, scaleValue, diracValue]

theorem Edge.surely (r : Data) (low : ∀ k n, b.over n → (f k).bind (· n) = g n) (zero : ∀ k, (f k).bind (· (b.state 0)) = diracValue a)
    (succ : ∀ k n, (f k).bind (· (b.state (n+1))) = r.row.run (fun m => k (b.state m)) n) (valid : r.sure = true)
    (h0 : ∀ n, b.over n → G n = g n) (h1 : ∀ n, ¬ b.over n → G n = diracValue a) : functionValue (some f) = some G := by
  obtain ⟨pos, falls, stays, fix, least⟩ := Data.sure_root valid
  cases a with
  | none => exact b.by_state low (missing_at b.state f zero succ falls stays) h0 h1
  | some a =>
    refine b.by_state low (value_at b.state f a zero succ pos falls stays zero_le_one fix least) h0 (fun n h => ?_)
    rw [h1 n h]; simp [diracValue]
end

/-- The number as the engine writes it. -/
theorem real_plain {x : Option ℝ} {u : ℚ} (h : x = some (u:ℝ)) : x = some (real 0 (u, 0)) := by simp [h, real]
theorem real_root {x y z : Option ℝ} {D u v : ℚ} (hD : (decide (0 ≤ D)) = true) (hx : x = some (u:ℝ)) (hy : y = some (v:ℝ)) (hz : z = some (D:ℝ)) :
    Value.add x (Value.mul y (Functions.sqrtR.apply z)) = some (real D (u, v)) := by
  have h : (0:ℝ) ≤ D := by exact_mod_cast of_decide_eq_true hD
  subst hx hy hz
  simp [Functions.sqrtR, Function1.apply, h, Value.add, Value.mul, real]

/-- The rows as the engine writes them. -/
theorem read_scale {x : Option ℝ} {w : ℚ} {v e : Option (D α)} (hx : x = some (w:ℝ)) (h : v = e) : scaleValue x v = scaleValue (some (w:ℝ)) e := by rw [hx, h]
theorem read_call (k : ℕ → Option (D α)) (n d : ℕ) {e : Option ℕ} {o : ℕ} (h : e = some o) (ho : o = d) : (Functions.addN.apply (some n) e).bind k = k (n+d) := by
  subst h ho; simp [Function2.apply, Functions.addN]

/-- A step down with the weight q and one up with the weight p, for q+p=1. -/
def coin (first : Bool) (q p : ℝ) : Row := if first then .add (.call q 0) (.call p 2) else .add (.call p 2) (.call q 0)

theorem coin_missing (first : Bool) {q p : ℝ} (h : ¬(0 ≤ q ∧ 0 ≤ p)) (d e : D α) (n : ℕ) (k : ℕ → Option (D α)) (h1 : k n = some d) (h2 : k (n+2) = some e) :
    ∃ g, (coin first q p).run k n = some g ∧ ∀ w, ¬ Represents g w := by
  have bad (a b : ℝ) (x y : D α) (ab : ¬(0 ≤ a ∧ 0 ≤ b)) : ∀ w, ¬ Represents (.add (.scale a x) (.scale b y)) w := by
    intro w h
    cases h with
    | add h1 h2 => cases h1 with
      | scale ha _ => cases h2 with
        | scale hb _ => exact ab ⟨ha, hb⟩
  cases first
  · exact ⟨.add (.scale p e) (.scale q d), by simp [coin, Row.run, h1, h2, scaleValue, addValue], bad _ _ _ _ (fun ⟨a, b⟩ => h ⟨b, a⟩)⟩
  · exact ⟨.add (.scale q d) (.scale p e), by simp [coin, Row.run, h1, h2, scaleValue, addValue], bad _ _ _ _ h⟩

theorem coin_at {ι : Type} (e : ℕ → ι) {f : (ι → Option (D α)) → Option (ι → Option (D α))} {a : α} (first : Bool) {q p : ℝ} (one : q + p = 1)
    (zero : ∀ k, (f k).bind (· (e 0)) = some (.dirac a)) (succ : ∀ k n, (f k).bind (· (e (n+1))) = (coin first q p).run (fun m => k (e m)) n) (n : ℕ) :
    (functionValue (some f)).bind (· (e n)) = if n = 0 then some (.dirac a) else if 0 ≤ q ∧ 0 ≤ p then
      if p ≤ q then some (.dirac a) else some (.scale ((q*p⁻¹)^n) (.dirac a)) else none := by
  have stays : (coin first q p).stays = true := by cases first <;> rfl
  have falls : (coin first q p).falls = true := by cases first <;> rfl
  have sums (x : ℝ) : (coin first q p).sum x = q + p*x^2 := by cases first <;> (simp [coin, Row.sum]; try ring)
  have slopes (x : ℝ) : (coin first q p).slope x = 2*p*x := by cases first <;> simp [coin, Row.slope] <;> ring
  by_cases h : 0 ≤ q ∧ 0 ≤ p
  · have pos : (coin first q p).Positive := by cases first <;> simp [coin, Row.Positive, h]
    simp only [h, and_self, if_true]
    by_cases le : p ≤ q
    · have least : ∀ y, 0 ≤ y → (coin first q p).sum y = y → (1:ℝ) ≤ y := by
        refine Row.least pos zero_le_one (by rw [sums]; linarith) ?_
        rw [slopes]
        rcases lt_or_eq_of_le le with lt | eq
        · exact Or.inl (by linarith)
        · have hp : 0 < p := by linarith
          exact Or.inr ⟨by linarith, one_pos, by cases first <;> simp [coin, Row.Climbs, hp]⟩
      rw [value_at e f a zero succ pos falls stays zero_le_one (by rw [sums]; linarith) least n]
      simp [le]
    · have lt := not_le.mp le
      have hp : 0 < p := by linarith
      have x0 : 0 ≤ q*p⁻¹ := mul_nonneg h.1 (inv_nonneg.mpr h.2)
      have x1 : q*p⁻¹ < 1 := by rw [← div_eq_mul_inv, div_lt_one hp]; exact lt
      have root : (coin first q p).sum (q*p⁻¹) = q*p⁻¹ := by
        rw [sums]
        have : p * (q*p⁻¹)^2 = q * (q*p⁻¹) := by field_simp; ring
        rw [this]
        have e : q = q*p⁻¹*p := by field_simp
        calc q + q*(q*p⁻¹) = q*p⁻¹*p + q*(q*p⁻¹) := by rw [← e]
          _ = q*p⁻¹*(q+p) := by ring
          _ = _ := by rw [one, mul_one]
      have least := Row.least pos x0 root (Or.inl (by
        rw [slopes]
        have : 2*p*(q*p⁻¹) = 2*q := by field_simp; ring
        rw [this]; linarith))
      rw [value_at e f a zero succ pos falls stays x0 root least n]
      rcases n with _ | n
      · simp
      · rw [if_neg (pow_lt_one₀ x0 x1 (Nat.succ_ne_zero n)).ne, if_neg (Nat.succ_ne_zero n), if_neg le]
  · let body := fun k y => (f k).bind (· y)
    show ((Recursion.settle (fun d => Recursion.iterate f d (e n))).orElse fun _ => kernelValueAt body (e n)) = _
    cases n with
    | zero =>
      rw [Recursion.settle_eq_some (v := .dirac a) 1 (fun d hd => by
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hd
        exact zero _)]
      simp
    | succ n =>
      have missing (d) : ∀ n, Recursion.iterate f d (e (n+1)) = none := by
        induction d with
        | zero => exact fun _ => rfl
        | succ d ih => exact fun n => (succ _ n).trans ((coin first q p).run_missing ih n stays)
      rw [Recursion.settle_eq_none (by
        rintro ⟨v, N, h⟩
        exact Option.noConfusion ((missing N n).symm.trans (h N le_rfl)))]
      obtain ⟨g, hg, bad⟩ := coin_missing first h .zero .zero n (fun _ => some .zero) rfl rfl
      rw [if_neg (Nat.succ_ne_zero n), if_neg h]
      exact limitValue_unrepresented (v := fun d => iterateKernel body d (e (n+1))) (n := 1) ((succ _ n).trans hg) bad

/-- It as the engine writes it. -/
theorem Edge.by_coin {ι : Type} (b : Edge ι) {f : (ι → Option (D α)) → Option (ι → Option (D α))} {g G : ι → Option (D α)} {a : Option α}
    (first : Bool) {x y o z : Option ℝ} (ho : o = some ((1:ℚ):ℝ)) (one : Value.add x y = o) (hz : z = some ((0:ℚ):ℝ))
    (low : ∀ k n, b.over n → (f k).bind (· n) = g n) (zero : ∀ k, (f k).bind (· (b.state 0)) = diracValue a)
    (succ : ∀ k n, (f k).bind (· (b.state (n+1))) = if first = true then addValue (scaleValue x (k (b.state (n+0)))) (scaleValue y (k (b.state (n+2))))
      else addValue (scaleValue y (k (b.state (n+2)))) (scaleValue x (k (b.state (n+0)))))
    (h0 : ∀ n, b.over n → G n = g n) {up : ι → Option ℕ} (hu : ∀ n, ¬ b.over n → up n = some (b.up n))
    (h1 : ∀ n, ¬ b.over n → G n = Binding.guardValue (Value.and (Value.le z x) (Value.le z y)) (Binding.conditionalValue (Value.le y x) (diracValue a)
      (scaleValue (Functions.powRN.apply (Value.mul x (Value.inv y)) (up n)) (diracValue a)))) : functionValue (some f) = some G := by
  subst ho hz
  cases x with
  | none => exact Option.noConfusion one
  | some q => cases y with
    | none => exact Option.noConfusion one
    | some p =>
      have one : q + p = 1 := by simpa [Value.add] using one
      have succ : ∀ k n, (f k).bind (· (b.state (n+1))) = (coin first q p).run (fun m => k (b.state m)) n :=
        fun k n => (succ k n).trans (by cases first <;> rfl)
      cases a with
      | none =>
        refine b.by_state low (missing_at (r := coin first q p) b.state f zero succ (by cases first <;> rfl) (by cases first <;> rfl)) h0 (fun n h => ?_)
        rw [h1 n h, hu n h]
        cases h1 : Value.and (Value.le (some ((0:ℚ):ℝ)) (some q)) (Value.le (some ((0:ℚ):ℝ)) (some p)) <;> cases h2 : Value.le (some p) (some q) <;>
          simp [Binding.guardValue, Binding.conditionalValue, diracValue, scaleValue]
      | some a =>
        refine b.by_state low (coin_at b.state first one zero succ) h0 (fun n hn => ?_)
        rw [h1 n hn, hu n hn, if_neg (b.above n hn).1]
        by_cases h : 0 ≤ q ∧ 0 ≤ p
        · by_cases le : p ≤ q
          · simp [Value.le, Value.and, Binding.guardValue, Binding.conditionalValue, diracValue, h, le]
          · have hp : p ≠ 0 := by rintro rfl; exact le h.1
            simp [Value.le, Value.and, Value.mul, Value.inv, Binding.guardValue, Binding.conditionalValue, diracValue, h, le, hp, Function2.apply, Functions.powRN, scaleValue]
        · rw [if_neg h]
          by_cases hq : 0 ≤ q
          · have hp : ¬0 ≤ p := fun hp => h ⟨hq, hp⟩
            simp [Value.le, Value.and, Binding.guardValue, hq, hp]
          · simp [Value.le, Value.and, Binding.guardValue, hq]

/-- States, calls and tests as the engine writes them. -/
theorem at_state {ι β : Type} {F : Option (ι → Option β)} {s : Option ι} {y : ι} {v : Option β} (hs : s = some y) (h : F.bind (fun g => s.bind g) = v) :
    F.bind (· y) = v := by subst hs; exact h
theorem zero_first {e : Option ℕ} (h : e = some 0) : e = some (Edge.zero.state 0) := h
theorem int_first {c : ℤ} {e : Option ℤ} (h : e = some c) : e = some ((Edge.int c).state 0) := by simp [h]
theorem nat_first {c : ℕ} {e : Option ℕ} (h : e = some c) : e = some ((Edge.nat c).state 0) := h
theorem zero_state (m : ℕ) {o : ℕ} {e : Option ℕ} (h : e = some o) (ho : o = 1) : Functions.addN.apply (some m) e = some (Edge.zero.state (m+1)) := by
  subst h ho; simp [Function2.apply, Functions.addN]
theorem int_state (m : ℕ) {c o : ℤ} {e : Option ℤ} (h : e = some o) (ho : o = c+1) :
    Functions.addZ.apply (Functions.castNZ.apply (some m)) e = some ((Edge.int c).state (m+1)) := by
  subst h ho; simp [Function1.apply, Function2.apply, Functions.addZ, Functions.castNZ]; ring
theorem nat_state (m : ℕ) {c o : ℕ} {e : Option ℕ} (h : e = some o) (ho : o = c+1) : Functions.addN.apply (some m) e = some ((Edge.nat c).state (m+1)) := by
  subst h ho; simp [Function2.apply, Functions.addN]; ring
theorem int_index (m : ℕ) : Functions.castNZ.apply (some m) = some ((m:ℤ) + 0) := by simp [Function1.apply, Functions.castNZ]
theorem int_inside (m : ℕ) {o : ℕ} {e : Option ℕ} (h : e = some o) : Functions.castNZ.apply (Functions.addN.apply (some m) e) = some ((m:ℤ) + (o:ℤ)) := by
  subst h; simp [Function1.apply, Function2.apply, Functions.addN, Functions.castNZ]
theorem int_plus {m : ℕ} {a o : ℤ} {x e : Option ℤ} (hx : x = some ((m:ℤ) + a)) (h : e = some o) : Functions.addZ.apply x e = some ((m:ℤ) + (a + o)) := by
  subst hx h; simp [Function2.apply, Functions.addZ]; ring
theorem int_call {β : Type} (k : ℤ → Option β) (m d : ℕ) {c o : ℤ} {x : Option ℤ} (hx : x = some ((m:ℤ) + o)) (ho : o = c + d) :
    x.bind k = k ((Edge.int c).state (m+d)) := by
  subst hx ho; exact congrArg k (by push_cast; ring)
theorem nat_call {β : Type} (k : ℕ → Option β) (m d : ℕ) {c o : ℕ} {e : Option ℕ} (h : e = some o) (ho : o = c + d) :
    (Functions.addN.apply (some m) e).bind k = k ((Edge.nat c).state (m+d)) := by
  subst h ho; simp only [Function2.apply, Functions.addN, Option.bind_some, if_true]
  exact congrArg k (by ring)
theorem nat_call_zero {β : Type} (k : ℕ → Option β) (m : ℕ) : k m = k ((Edge.nat 0).state (m+0)) := congrArg k (Nat.zero_add m).symm

theorem low_zero {f : (ℕ → Option (D α)) → Option (ℕ → Option (D α))} {v : Option (D α)} (zero : ∀ k, (f k).bind (· 0) = v) :
    ∀ k n, Edge.zero.over n → (f k).bind (· n) = (fun _ => v) n := fun k n h => by rw [show n = 0 from h]; exact zero k

variable {β : Type} (x y : Option β)

theorem zero_over {n : ℕ} (h : Edge.zero.over n) : Binding.conditionalValue (Value.not (Functions.nonzeroN.apply (some n))) x y = x := by
  rw [show n = 0 from h]; simp [Function1.apply, Functions.nonzeroN, Value.not, Binding.conditionalValue]
theorem zero_above {n : ℕ} (h : ¬ Edge.zero.over n) : Binding.conditionalValue (Value.not (Functions.nonzeroN.apply (some n))) x y = y := by
  have h : n ≠ 0 := h
  simp [Function1.apply, Functions.nonzeroN, Value.not, Binding.conditionalValue, h]
theorem int_over {n c : ℤ} {e : Option ℤ} (he : e = some c) (h : n ≤ c) : Binding.conditionalValue (Functions.leZ.apply (some n) e) x y = x := by
  subst he; simp [Function2.apply, Functions.leZ, Binding.conditionalValue, h]
theorem int_above_ {n c : ℤ} {e : Option ℤ} (he : e = some c) (h : ¬ n ≤ c) : Binding.conditionalValue (Functions.leZ.apply (some n) e) x y = y := by
  subst he; simp [Function2.apply, Functions.leZ, Binding.conditionalValue, h]
theorem int_over_turned {n c o : ℤ} {e : Option ℤ} (he : e = some o) (ho : o = c+1) (h : n ≤ c) : Binding.conditionalValue (Functions.leZ.apply e (some n)) x y = y := by
  subst he ho; have h : ¬ c+1 ≤ n := by omega
  simp [Function2.apply, Functions.leZ, Binding.conditionalValue, h]
theorem nat_over {n c : ℕ} {e : Option ℕ} (he : e = some c) (h : n ≤ c) : Binding.conditionalValue (Functions.leN.apply (some n) e) x y = x := by
  subst he; simp [Function2.apply, Functions.leN, Binding.conditionalValue, h]
theorem nat_above_ {n c : ℕ} {e : Option ℕ} (he : e = some c) (h : ¬ n ≤ c) : Binding.conditionalValue (Functions.leN.apply (some n) e) x y = y := by
  subst he; simp [Function2.apply, Functions.leN, Binding.conditionalValue, h]
theorem nat_over_turned {n c o : ℕ} {e : Option ℕ} (he : e = some o) (ho : o = c+1) (h : n ≤ c) : Binding.conditionalValue (Functions.leN.apply e (some n)) x y = y := by
  subst he ho; have h : ¬ c+1 ≤ n := by omega
  simp [Function2.apply, Functions.leN, Binding.conditionalValue, h]

theorem int_up {n c o : ℤ} {e : Option ℤ} (he : e = some o) (ho : o = -c) (h : ¬ n ≤ c) :
    Functions.floorN.apply (Functions.castQR.apply (Functions.castZQ.apply (Functions.addZ.apply (some n) e))) = some ((Edge.int c).up n) := by
  subst he ho
  have p : (0:ℤ) ≤ n + -c := by omega
  simp only [Function1.apply, Function2.apply, Functions.addZ, Functions.castZQ, Functions.castQR, Functions.floorN, Option.bind_some, if_true]
  have q : ((((n + -c : ℤ) : ℚ)) : ℝ) = (((n - c).toNat : ℕ) : ℝ) := by
    have : (((n - c).toNat : ℤ)) = n + -c := by omega
    have h2 : (((n - c).toNat : ℤ) : ℝ) = ((n + -c : ℤ) : ℝ) := by exact_mod_cast this
    push_cast at h2 ⊢; exact h2.symm
  show some ⌊(((n + -c : ℤ) : ℚ) : ℝ)⌋₊ = _
  rw [q, Nat.floor_natCast]
theorem nat_up {n c : ℕ} {e : Option ℕ} (he : e = some c) (h : ¬ n ≤ c) : Functions.subN.apply (some n) e = some ((Edge.nat c).up n) := by
  subst he
  have : c ≤ n := by omega
  simp [Function2.apply, Functions.subN, this]

end QSym.Distribution.Atomic.Walk
