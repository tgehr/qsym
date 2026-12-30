import QSym.Batch
import QSym.BatchMoment

/-! Polynomial observations of an arbitrary tuple of counts. Each
coordinate has two degrees, one for each outcome. Only the visit count
is integrated by an infinite sum. -/
noncomputable section
namespace QSym.BatchRead
open Distribution Distribution.Atomic GeometricBind GeometricScope Batch TrialMoments

abbrev Rates := List (ℕ × ℕ)
abbrev rates (rs : Rates) := rs.map (fun r => rate r.1 r.2)
abbrev Keys (rs : Rates) := Counts (rates rs)
abbrev Powers : Rates → Type
  | [] => Unit
  | _::rs => (ℕ × ℕ) × Powers rs

def origin : (rs : Rates) → Powers rs
  | [] => ()
  | _::rs => ((0,0),origin rs)

def specs : (rs : Rates) → Powers rs → List BatchMoment.Spec
  | [], _ => []
  | (c,d)::rs, w => ⟨c,d,w.1.1,w.1.2⟩ :: specs rs w.2

def weight : (rs : Rates) → Powers rs → ℕ → Keys rs → ℝ
  | [], _, _, _ => 1
  | _::rs, w, i, j =>
    (j.1:ℝ)^w.1.1 * (↑(i-j.1:ℕ):ℝ)^w.1.2 * weight rs w.2 i j.2

def avg : (rs : Rates) → ℕ → (Keys rs → ℝ) → ℝ
  | [], _, g => g ()
  | (c,d)::rs, i, g =>
    bin (rate c d) i (fun j => avg rs i (fun k => g (j,k)))

private theorem scale (rs : Rates) (i : ℕ) (x : ℝ) (f : Keys rs → ℝ) :
    avg rs i (fun j => x*f j) = x * avg rs i f := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    obtain ⟨c,d⟩ := r
    simp only [avg, bin, ih, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring

private theorem averageAdd (rs : Rates) (i : ℕ) (f g : Keys rs → ℝ) :
    avg rs i (fun j => f j + g j) = avg rs i f + avg rs i g := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    cases r
    simp only [avg, bin, ih, mul_add, Finset.sum_add_distrib]

private theorem origin_weight (rs : Rates) (i : ℕ) (j : Keys rs) :
    weight rs (origin rs) i j = 1 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp [weight,origin,ih]

private theorem product (rs : Rates) (w : Powers rs) (i : ℕ) :
    avg rs i (weight rs w i) = BatchMoment.prod (specs rs w) i := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    cases r
    simp only [avg, weight, scale, ih, specs, BatchMoment.prod, BatchMoment.val,
      bin, Finset.sum_mul, mul_assoc]

private theorem readRow {α : Type} (rs : Rates) (i : ℕ) (g : Keys rs → C α)
    (t : α → Option ℝ) (f : Keys rs → ℝ) (h : ∀ j, Reads (g j) t (f j)) :
    Reads (row (rates rs) i g) t (avg rs i f) := by
  induction rs with
  | nil => exact h ()
  | cons r rs ih =>
    obtain ⟨c,d⟩ := r
    unfold Reads at *
    change probe (row (rate c d :: rates rs) i g) t = _
    rw [row, WalkTrials.probe_trials]
    unfold Recursion.Walk.total
    rw [avg]
    unfold bin
    apply Recursion.Walk.finite_values
    intro j _
    dsimp only
    rw [ih (fun k => g (j,k)) (fun k => f (j,k)) (fun k => h (j,k))]
    rfl

abbrev Table (rs : Rates) := ℕ → ℕ → Powers rs → ℝ
abbrev Probe (rs : Rates) := ℕ → Keys rs → ℝ
variable {rs : Rates} {f g : Probe rs} {T U : Table rs → Table rs}

def Valid (rs : Rates) (q : ℝ) (f : Probe rs) (G : Table rs) : Prop :=
  ∀ n t w, HasSum (fun i : ℕ => (1-q)*q^i*((i:ℝ)^(n:ℕ) * (i.choose 2:ℝ)^(t:ℕ) *
    avg rs i (fun j => weight rs w i j * f i j))) (G n t w)

def initialTable (a b : ℕ) (rs : Rates) : Table rs :=
  fun n t w => BatchMoment.moment a b (specs rs w) n t

private theorem initial (a b : ℕ) (hb : 0 < b) (rs : Rates) :
    Valid rs (rate a b) (fun _ _ => 1) (initialTable a b rs) := by
  intro n t w
  simpa only [mul_one, product, initialTable] using BatchMoment.moments a b hb (specs rs w) n t

def Factor (f : Probe rs) (T : Table rs → Table rs) : Prop :=
  ∀ (q : ℝ) (v : Probe rs) (G : Table rs), Valid rs q v G →
    Valid rs q (fun i j => f i j * v i j) (T G)

theorem Factor.fixed (rs : Rates) (c : ℝ) :
    Factor (rs := rs) (fun _ _ => c) (fun G n t w => c * G n t w) := by
  intro q v G h n t w
  convert (h n t w).mul_left c using 1
  funext i
  simp only [mul_left_comm (weight rs w i _) c, scale]
  ring

theorem Factor.index (rs : Rates) :
    Factor (rs := rs) (fun i _ => (i:ℝ)) (fun G n t w => G (n+1) t w) := by
  intro q v G h n t w
  convert h (n+1) t w using 1
  funext i
  simp only [mul_left_comm (weight rs w i _) (i:ℝ), scale, pow_succ]
  ring

theorem Factor.choose (rs : Rates) :
    Factor (rs := rs) (fun i _ => (i.choose 2:ℝ)) (fun G n t w => G n (t+1) w) := by
  intro q v G h n t w
  convert h n (t+1) w using 1
  funext i
  simp only [mul_left_comm (weight rs w i _) (i.choose 2:ℝ), scale, pow_succ]
  ring

def Shift (f : Probe rs) (s : Powers rs → Powers rs) : Prop :=
  ∀ w i j, weight rs w i j * f i j = weight rs (s w) i j

theorem Shift.hits (r : ℕ × ℕ) (rs : Rates) :
    Shift (rs := r::rs) (fun _ j => (j.1:ℝ)) (fun w => ((w.1.1+1,w.1.2),w.2)) := by
  intro w i j
  simp only [weight,pow_succ]
  ring

theorem Shift.misses (r : ℕ × ℕ) (rs : Rates) :
    Shift (rs := r::rs) (fun i j => (↑(i-j.1:ℕ):ℝ)) (fun w => ((w.1.1,w.1.2+1),w.2)) := by
  intro w i j
  simp only [weight,pow_succ]
  ring

theorem Shift.tail (r : ℕ × ℕ) {s : Powers rs → Powers rs} (h : Shift f s) :
    Shift (rs := r::rs) (fun i j => f i j.2) (fun w => (w.1,s w.2)) := by
  intro w i j
  simp only [weight,mul_assoc,h _ i j.2]

theorem Factor.applyShift {s : Powers rs → Powers rs} (p : Shift f s) :
    Factor f (fun G n t w => G n t (s w)) := by
  intro q v G h n t w
  convert h n t (s w) using 1
  funext i
  simp only [← mul_assoc, p w i]

theorem Factor.add (a : Factor f T) (b : Factor g U) :
    Factor (fun i j => f i j + g i j) (fun G n t w => T G n t w + U G n t w) := by
  intro q v G h n t w
  convert (a q v G h n t w).add (b q v G h n t w) using 1
  funext i
  simp only [add_mul,mul_add,averageAdd]

theorem Factor.right (a : Factor f T) (c : ℝ) :
    Factor (fun i j => f i j * c) (fun G n t w => T G n t w * c) := by
  intro q v G h n t w
  convert (a q v G h n t w).mul_right c using 1
  funext i
  simp only [mul_comm (f i _) c, mul_assoc c, mul_left_comm (weight rs w i _) c,scale]
  ring

theorem Factor.mul (a : Factor f T) (b : Factor g U) :
    Factor (fun i j => f i j * g i j) (fun G => T (U G)) := by
  intro q v G h
  simpa only [mul_assoc] using a q _ _ (b q v G h)

theorem reads {α : Type} (a b : ℕ) (hb : 0 < b) (rs : Rates)
    (g : ℕ → Keys rs → C α) (t : α → Option ℝ) {f : Probe rs} {T : Table rs → Table rs}
    (h : Factor f T) (hg : ∀ i j, Reads (g i j) t (f i j)) :
    Reads (draw (rate a b) (fun i => row (rates rs) i (g i))) t
      (T (initialTable a b rs) 0 0 (origin rs)) := by
  have h0 := h _ _ _ (initial a b hb rs) 0 0 (origin rs)
  simp only [origin_weight,pow_zero,mul_one,one_mul] at h0
  unfold Reads at *
  rw [draw_probe]
  apply Summation.of_hasSum _ _ _ _ _ h0.summable.norm h0
  intro i
  have hh := readRow rs i (g i) t (f i) (hg i)
  unfold Reads at hh
  rw [hh]
  rfl

#qsym_check_axioms reads
#qsym_check_axioms Factor.applyShift
#qsym_check_axioms Factor.index
#qsym_check_axioms Factor.fixed
#qsym_check_axioms Factor.choose
#qsym_check_axioms Factor.add
#qsym_check_axioms Factor.right
#qsym_check_axioms Factor.mul
end QSym.BatchRead
