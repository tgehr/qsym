import QSym.DistributionRankedInspection
import QSym.DistributionAtomicProbes
import QSym.Binding

/-! Successive visits to a ranked process. A failed trial ends one visit,
not the process. Queries at visit j use its entire incoming distribution. -/
noncomputable section
namespace QSym.Restart
open Distribution Distribution.Atomic
open scoped ENNReal

abbrev C (α : Type) := Option (D α)

structure Scan (σ : Type) where
  enabled : σ → Bool
  advance : σ → σ
  trial : C Bool

variable {σ α : Type}

def body (s : Scan σ) (k : Bool → σ → C α) (next : Bool × σ → C α)
    (z : Bool × σ) : C α :=
  Binding.conditionalValue (some (z.1 && s.enabled z.2))
    (bindValue s.trial (some fun b => next (b, s.advance z.2))) (k z.1 z.2)

def run (s : Scan σ) (k : Bool → σ → C α) (z : Bool × σ) : C α :=
  (functionValue (some fun next => some (body s k next))).bind (· z)

abbrev Visit (σ α : Type) := (Bool → σ → C α) → σ → C α

def visit (s : Scan σ) : Visit σ α := fun k x => run s k (true, x)

structure Ranked (s : Scan σ) (rank : σ → ℕ) (p : ℝ) : Prop where
  go : ∀ x, s.enabled x = true ↔ rank x ≠ 0
  adv : ∀ x, s.enabled x = true → rank x = rank (s.advance x) + 1
  coin : s.trial = some (.add (.scale (1-p) (.dirac false)) (.scale p (.dirac true)))
  valid : 0 ≤ p ∧ p ≤ 1

variable {s : Scan σ} {rank : σ → ℕ} {p : ℝ}

theorem Ranked.unroll (h : Ranked s rank p) (k : Bool → σ → C α) (z : Bool × σ) :
    run s k z = body s k (run s k) z := by
  have lower : ReadsLower (fun z => rank z.2) (body s k) := by
    intro w f g eq
    by_cases e : s.enabled w.2 = true
    · have same : ∀ b, f (b, s.advance w.2) = g (b, s.advance w.2) := fun b =>
        eq _ (show rank (s.advance w.2) < rank w.2 from h.adv w.2 e ▸ Nat.lt_succ_self _)
      simp only [body, same]
    · simp [body, Binding.conditionalValue, e]
  unfold run
  rw [ranked_functionValue lower]
  exact (rankedValue_unfold lower z).symm

def mix (p : ℝ) (u v : C α) : C α :=
  addValue (scaleValue (some (1-p)) u) (scaleValue (some p) v)

theorem Ranked.done (h : Ranked s rank p) (k : Bool → σ → C α)
    {x : σ} (hx : rank x = 0) : visit s k x = k true x := by
  rw [visit, h.unroll]
  simp [body, Binding.conditionalValue, h.go, hx]

theorem Ranked.step (h : Ranked s rank p) (k : Bool → σ → C α)
    {x : σ} (hx : rank x ≠ 0) :
    visit s k x = mix p (k false (s.advance x)) (visit s k (s.advance x)) := by
  have stop : run s k (false, s.advance x) = k false (s.advance x) := by
    rw [h.unroll]
    rfl
  unfold visit
  rw [h.unroll k (true,x)]
  unfold body
  simp only [(h.go x).mpr hx, h.coin]
  rw [← stop]
  rfl

theorem Ranked.preserve (h : Ranked s rank p) (P : C α → Prop)
    (closed : ∀ u v, P u → P v → P (mix p u v))
    (k : Bool → σ → C α) (exit : ∀ b y, P (k b y)) (x : σ) : P (visit s k x) := by
  generalize hx : rank x = n
  induction n generalizing x with
  | zero => rw [h.done k hx]; apply exit
  | succ n ih =>
    have hn : rank x ≠ 0 := by omega
    rw [h.step k hn]
    exact closed _ _ (exit _ _) (ih _ (Nat.succ.inj ((h.adv _ ((h.go x).mpr hn)).symm.trans hx)))

/-- Distribution at a query site, counting earlier visits from zero. -/
def joint (v : Visit σ α) (reward : Bool → C α) : ℕ → σ → C α
  | 0, x => v (fun b _ => reward b) x
  | j+1, x => v (fun _ y => joint v reward j y) x

def mean (d : C ℝ) : Option ℝ :=
  d.bind fun m => Value.mul (massValue (weightValue (some some) (some m)))
    (Value.inv (massValue (some m)))

def Moment (d : C ℝ) (v : ℝ) : Prop :=
  ∃ m, d = some m ∧ massValue (some m) = some 1 ∧
    massValue (weightValue (some some) (some m)) = some v

theorem Moment.mean_eq {d : C ℝ} {v : ℝ} (h : Moment d v) : mean d = some v := by
  obtain ⟨m, rfl, hm, hv⟩ := h
  simp [mean, hm, hv, Value.mul, Value.inv]

private theorem mass_mix (u v : C ℝ) : massValue (mix p u v) =
    Value.add (Value.mul (some (1-p)) (massValue u)) (Value.mul (some p) (massValue v)) := by
  cases u <;> cases v <;> simp [mix, addValue, scaleValue, massValue, integrate, Value.add, Value.mul]

theorem Moment.combine {u v : C ℝ} {a b : ℝ} (ha : Moment u a) (hb : Moment v b) :
    Moment (mix p u v) ((1-p)*a + p*b) := by
  obtain ⟨m, rfl, hm, ha⟩ := ha
  obtain ⟨n, rfl, hn, hb⟩ := hb
  refine ⟨.add (.scale (1-p) m) (.scale p n), rfl, ?_, ?_⟩
  · change massValue (mix p (some m) (some n)) = _
    simp [mass_mix, hm, hn, Value.add, Value.mul]
  · change massValue (mix p (weightValue (some some) (some m))
        (weightValue (some some) (some n))) = _
    simp [mass_mix, ha, hb, Value.add, Value.mul]

def At (d : C α) (x : α) : Prop :=
  ∃ m, d = some m ∧ Represents m (atom x) ∧ visited m = {x}

theorem At.combine {x : α} (hp : 0 ≤ p ∧ p ≤ 1) {u v : C α} (ha : At u x) (hb : At v x) :
    At (mix p u v) x := by
  obtain ⟨m, rfl, hm, ha⟩ := ha
  obtain ⟨n, rfl, hn, hb⟩ := hb
  refine ⟨.add (.scale (1-p) m) (.scale p n), rfl, ?_, by simp [ha, hb]⟩
  have sum := (hm.scale (sub_nonneg.mpr hp.2)).add (hn.scale hp.1)
  simpa only [← add_mul, ← ENNReal.ofReal_add (sub_nonneg.mpr hp.2) hp.1,
    sub_add_cancel, ENNReal.ofReal_one, one_mul] using sum


/-- Probability of at most j stops in n trials. Use the two-term Pascal
recursion so that even p=0 and p=1 need no exceptional divisions. -/
def cdf (q : ℚ) : ℕ → ℕ → ℚ
  | 0, _ => 1
  | n+1, 0 => q * cdf q n 0
  | n+1, j+1 => (1-q) * cdf q n j + q * cdf q n (j+1)

def value (lo hi q : ℚ) (n j : ℕ) : ℚ :=
  lo + (hi-lo) * cdf q n j

/-- The earlier visits are marginalized, not reset to the initial state. -/
theorem joint_moment {q lo hi : ℚ} (h : Ranked s rank q)
    {f : Bool → C ℝ} (hf : Moment (f false) lo) (ht : Moment (f true) hi)
    (n j : ℕ) (x : σ) (hx : rank x = n) :
    Moment (joint (visit s) f j x) (value lo hi q n j) := by
  induction n generalizing j x with
  | zero =>
    have full : joint (visit s) f j x = f true := by
      induction j with
      | zero => rw [joint, h.done _ hx]
      | succ j ih => rw [joint, h.done _ hx]; exact ih
    simpa [full, value, cdf] using ht
  | succ n ih =>
    have hn : rank x ≠ 0 := by omega
    have ha := Nat.succ.inj ((h.adv _ ((h.go x).mpr hn)).symm.trans hx)
    cases j with
    | zero =>
      rw [joint, h.step _ hn]
      convert Moment.combine (p := (q : ℝ)) hf (ih 0 _ ha) using 1
      simp [value, cdf]
      ring
    | succ j =>
      rw [joint, h.step _ hn]
      convert Moment.combine (p := (q : ℝ)) (ih j _ ha) (ih (j+1) _ ha) using 1
      simp [value, cdf]
      ring

/-- Append a query result at each visit. The state after the final visit is
discarded, but every intermediate continuation must still be defined. -/
def collect (v : Visit σ α) (read : ℕ → Option ℝ) (pack : List ℝ → α) :
    ℕ → ℕ → σ → List ℝ → C α
  | 0, _, _, acc => some (.dirac (pack acc))
  | n+1, i, x, acc => v (fun _ y => (read i).bind fun r =>
      collect v read pack n (i+1) y (acc ++ [r])) x

theorem collect_at (h : Ranked s rank p) {read : ℕ → Option ℝ} {answer : ℕ → ℝ}
    (ok : ∀ i, read i = some (answer i)) (pack : List ℝ → α)
    (n i : ℕ) (x : σ) (acc : List ℝ) :
    At (collect (visit s) read pack n i x acc)
      (pack (acc ++ (List.range' i n).map answer)) := by
  induction n generalizing i x acc with
  | zero =>
    simp only [collect, List.range'_zero, List.map_nil, List.append_nil]
    exact ⟨_, rfl, .dirac _, visited_dirac _⟩
  | succ n ih =>
    rw [collect]
    apply h.preserve (fun d => At d _) (fun _ _ => At.combine h.valid)
    intro b y
    simp only [ok, Option.some_bind, List.range'_succ, List.map_cons]
    simpa using ih (i+1) y (acc ++ [answer i])

def answers (lo hi q : ℚ) (n times : ℕ) :=
  (List.range' 0 times).map (value lo hi q n)

theorem table {q lo hi : ℚ} (h : Ranked s rank q)
    {f : Bool → C ℝ} (hf : Moment (f false) lo) (ht : Moment (f true) hi)
    (pack : List ℝ → α) (times : ℕ) (x : σ) :
    At (collect (visit s) (fun i => mean (joint (visit s) f i x)) pack times 0 x [])
       (pack ((answers lo hi q (rank x) times).map Rat.cast)) := by
  simpa [answers, Function.comp_def] using collect_at h
    (read := fun i => mean (joint (visit s) f i x))
    (answer := fun i => (value lo hi q (rank x) i : ℝ))
    (fun i => (joint_moment h hf ht _ i x rfl).mean_eq) pack times 0 x []

theorem bit (b : Bool) : Moment (diracValue (Value.mask (some b) (some ((1:ℤ):ℝ))))
    ((if b then 1 else 0 : ℚ) : ℝ) := by
  cases b <;> simp [Moment, diracValue, Value.mask, massValue, weightValue, weight,
    integrate, Value.mul]

/-- Any positive stride, with the last step allowed to overshoot. -/
def left (cap stride x : ℕ) := (cap - x + (stride - 1)) / stride

def counter (cap stride : ℕ) (q : ℚ) : Scan ℕ :=
  let p : ℝ := if q.den = 1 then (q.num : ℝ) else (q : ℝ)
  ⟨fun x => decide (x < cap), fun x => x + stride,
    some (.add (.scale (((1 : ℤ) : ℝ) + ((-1 : ℤ) : ℝ)*p) (.dirac false))
      (.scale p (.dirac true)))⟩

theorem counter_ranked (cap stride : ℕ) (hs : 0 < stride) (q : ℚ) (hq : 0 ≤ q ∧ q ≤ 1) :
    Ranked (counter cap stride q) (left cap stride) q := by
  have e : (if q.den = 1 then (q.num : ℝ) else (q : ℝ)) = (q : ℝ) := by
    split
    · next he => rw [Rat.cast_def q, he]; simp
    · rfl
  constructor
  · intro x
    simp only [counter, left, decide_eq_true_eq, ← Nat.pos_iff_ne_zero,
      Nat.succ_le_iff.symm, Nat.le_div_iff_mul_le hs, one_mul]
    omega
  · intro x hx
    simp only [counter, decide_eq_true_eq] at hx
    simp only [left, counter]
    by_cases big : x + stride ≤ cap
    · rw [show cap - x + (stride-1) = cap - (x+stride) + (stride-1) + stride by omega,
        Nat.add_div_right _ hs]
    · rw [Nat.div_eq_of_lt (show cap - (x+stride) + (stride-1) < stride by omega)]
      rw [show cap - x + (stride-1) = (cap - x - 1) + stride by omega,
        Nat.add_div_right _ hs, Nat.div_eq_of_lt (by omega)]
  · simp [counter, e, sub_eq_add_neg]
  · exact_mod_cast hq


/-- The displayed finite sum is also valid past the last possible stop. -/
def term (q : ℚ) (n k : ℕ) : ℚ :=
  (n.choose k : ℚ) * (1 - q)^k * q^(n-k)

private theorem pascal (q : ℚ) (n k : ℕ) :
    term q (n+1) (k+1) = (1-q) * term q n k + q * term q n (k+1) := by
  unfold term
  rw [Nat.choose_succ_succ, Nat.cast_add, Nat.succ_sub_succ_eq_sub, pow_succ]
  by_cases hk : k < n
  · rw [show n-k = n-(k+1)+1 by omega, pow_succ q]
    ring
  · rw [Nat.choose_eq_zero_of_lt (show n < k+1 by omega)]
    ring

theorem cdf_sum (q : ℚ) (n j : ℕ) :
    cdf q n j = ∑ k ∈ Finset.range (j+1), term q n k := by
  induction n generalizing j with
  | zero =>
    rw [cdf, Finset.sum_range_succ']
    simp [term]
  | succ n ih =>
    induction j with
    | zero => simp [cdf, ih, term, pow_succ, mul_comm]
    | succ j prev =>
      rw [Finset.sum_range_succ, ← prev, cdf, ih j, ih (j+1), Finset.sum_range_succ _ (j+1),
        pascal]
      cases j with
      | zero => simp [cdf, ih, term, pow_succ]; ring
      | succ j =>
        rw [cdf, ih, ih, Finset.sum_range_succ _ (j+1)]
        ring

/-- Integer implementation of the same transform. Using integer weights
lets the kernel verify an entire row without reducing rational arithmetic. -/
def ways (a b : ℕ) : ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1) fun _ prev j =>
    a * prev j + match j with | 0 => 0 | i+1 => b * prev i

def prob (a b : ℕ) : ℚ := (a : ℚ) / (a+b : ℕ)

theorem valid (a b : ℕ) (h : 0 < a+b) : 0 ≤ prob a b ∧ prob a b ≤ 1 := by
  have hd : (0:ℚ) < ↑(a+b:ℕ) := by exact_mod_cast h
  unfold prob
  exact ⟨div_nonneg (Nat.cast_nonneg _) hd.le, (div_le_iff₀ hd).mpr (by simp)⟩

theorem cdf_ways (a b : ℕ) (h : 0 < a+b) (n j : ℕ) :
    cdf (prob a b) n j = (ways a b n j : ℚ) / ((a+b)^n:ℕ) := by
  have hd : (0:ℚ) < ↑(a+b:ℕ) := by exact_mod_cast h
  have hd' : (0:ℚ) < (a:ℚ)+b := by simpa using hd
  induction n generalizing j with
  | zero => simp [ways, cdf]
  | succ n ih =>
    cases j with
    | zero =>
      change _ = ((a * ways a b n 0 + 0 : ℕ) : ℚ) / _
      rw [cdf, ih]
      simp [prob, pow_succ, mul_comm, mul_div_mul_comm]
    | succ j =>
      change _ = ((a * ways a b n (j+1) + b * ways a b n j : ℕ) : ℚ) / _
      rw [cdf, ih, ih]
      simp only [prob, Nat.cast_pow, Nat.cast_add, Nat.cast_mul, pow_succ]
      field_simp
      ring

def reduce (k d : ℕ) := (k / Nat.gcd k d, d / Nat.gcd k d)
def fraction (x : ℕ × ℕ) := (x.1 : ℚ) / x.2

theorem fraction_reduce (k d : ℕ) (hd : 0 < d) : fraction (reduce k d) = (k : ℚ) / d := by
  have hg : (0:ℚ) < ↑(Nat.gcd k d) := by exact_mod_cast Nat.gcd_pos_of_pos_right k hd
  simp only [fraction, reduce, Nat.cast_div (Nat.gcd_dvd_left k d) hg.ne',
    Nat.cast_div (Nat.gcd_dvd_right k d) hg.ne']
  field_simp

def codes (lo hi a b n times : ℕ) : List (ℕ × ℕ) :=
  (List.range' 0 times).map fun i =>
    let d := (a+b)^n
    let k := ways a b n i
    reduce (lo * (d-k) + hi * k) d

theorem answers_codes (lo hi a b : ℕ) (h : 0 < a+b) (n times : ℕ) :
    answers lo hi (prob a b) n times = (codes lo hi a b n times).map fraction := by
  unfold answers codes
  rw [List.map_map]
  apply congrArg (fun f : ℕ → ℚ => (List.range' 0 times).map f)
  funext i
  have le : ways a b n i ≤ (a+b)^n := by
    induction n generalizing i with
    | zero => simp [ways]
    | succ n ih =>
      rw [pow_succ', add_mul]
      apply Nat.add_le_add (Nat.mul_le_mul_left a (ih i))
      cases i with
      | zero => exact Nat.zero_le _
      | succ i => exact Nat.mul_le_mul_left b (ih i)
  have hd : (0:ℚ) < ↑((a+b)^n : ℕ) := by exact_mod_cast pow_pos h n
  have hd' : (0:ℚ) < (a:ℚ)+b := by exact_mod_cast h
  rw [Function.comp_apply, fraction_reduce _ _ (pow_pos h n), value, cdf_ways _ _ h,
      Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub le]
  field_simp
  ring


def closed (lo hi q : ℚ) (n times : ℕ) :=
  (List.range' 0 times).map fun i =>
    lo + (hi-lo) * ∑ k ∈ Finset.range (i+1), term q n k

theorem answers_closed (lo hi q : ℚ) (n times : ℕ) :
    answers lo hi q n times = closed lo hi q n times := by
  unfold answers closed
  apply congrArg (fun f : ℕ → ℚ => (List.range' 0 times).map f)
  funext i
  simp only [value, cdf_sum]

/-- Interfaces to the two source-level repeat loops. The first replays the
prefix up to a lexical query site. No row lookup occurs in that prefix.
The second evaluates and appends every reading, including the earlier ones
whose values are dead in the prefix. Both run the same inner kernel. -/
theorem loops {q lo hi : ℚ} {f : Bool → C ℝ} (h : Ranked s rank q)
    (hf : Moment (f false) lo) (ht : Moment (f true) hi)
    (reach : ℕ → σ → C ℝ)
    (first : ∀ y, reach 0 y = visit s (fun b _ => f b) y)
    (more : ∀ j y, reach (j+1) y = visit s (fun _ z => reach j z) y)
    (pack : List ℝ → α) (x : σ) (rows : ℕ → ℕ × σ × List ℝ → C α)
    (done : ∀ i y acc, rows 0 (i,y,acc) = some (.dirac (pack acc)))
    (step : ∀ n i y acc, rows (n+1) (i,y,acc) = visit s (fun _ z =>
        (mean (reach i x)).bind fun r => rows n (i+1,z,acc ++ [r])) y)
    (times : ℕ) :
    At (rows times (0,x,[])) (pack ((answers lo hi q (rank x) times).map Rat.cast)) := by
  have query : ∀ j y, reach j y = joint (visit s) f j y := by
    intro j
    induction j with
    | zero => exact first
    | succ j ih => intro y; rw [more, joint]; simp only [ih]
  have loop : ∀ n i y acc, rows n (i,y,acc) = collect (visit s)
      (fun j => mean (joint (visit s) f j x)) pack n i y acc := by
    intro n
    induction n with
    | zero => exact done
    | succ n ih =>
      intro i y acc
      rw [step, collect, query]
      simp only [ih]
  rw [loop]
  exact table h hf ht pack times x

theorem At.result {d : C α} {x y : α} (h : At d x) (e : x = y) : At d y := e ▸ h

theorem At.probes {d : C α} {x : α} (h : At d x) (t : α → Option ℝ) :
    (d.bind (fun m => integrate m t)) = t x := by
  obtain ⟨m, rfl, hm, hv⟩ := h
  exact hm.probe_eq (.dirac x) (hv.trans (visited_dirac x).symm) t

theorem At.average {d : C α} {x : α} (h : At d x) (t : α → Option ℝ) :
    Value.mul (d.bind fun m => integrate m t) (Value.inv (massValue d)) = t x := by
  rw [h.probes, massValue, h.probes]
  cases t x <;> simp [Value.inv, Value.mul]

theorem natural (n : ℕ) : Moment (diracValue (some (n : ℝ))) ((n : ℚ) : ℝ) := by
  simp [Moment, diracValue, massValue, weightValue, weight, integrate, Value.mul]

/-- A checked embedding that returns a success marker for each atom is
lossless. In particular a zero-weight atom cannot create an error. -/
def markers (d : C α) : C (D α) :=
  bindValue d (some fun x => some (.dirac (.dirac x)))

def faultTest (m : D α) : Option ℝ :=
  Value.mask (Value.not (Value.nonzero (massValue (some m)))) (some ((1:ℤ):ℝ))

private theorem marked {d : D α} {w : Weights α} (h : Represents d w) :
    ∃ m e, markers (some d) = some m ∧ bindValue (some m) (some some) = some d ∧
      weightValue (some faultTest) (some m) = some e ∧ massValue (some e) = some 0 := by
  induction h with
  | zero => exact ⟨.zero, .zero, rfl, rfl, rfl, rfl⟩
  | dirac x =>
    refine ⟨.dirac (.dirac x), .scale 0 (.dirac (.dirac x)), rfl, rfl, ?_, ?_⟩
    · simp [weightValue, weight, faultTest, Value.mask, Value.not, Value.nonzero, massValue, integrate]
    · simp [massValue, integrate, Value.mul]
  | @add d _ e _ hd he ih jh =>
    obtain ⟨u, a, hu, hu', ha, ha'⟩ := ih
    obtain ⟨v, b, hv, hv', hb, hb'⟩ := jh
    refine ⟨.add u v, .add a b, ?_, ?_, ?_, ?_⟩
    · change addValue (markers (some d)) (markers (some e)) = _
      rw [hu, hv]; rfl
    · change addValue (bindValue (some u) (some some)) (bindValue (some v) (some some)) = _
      rw [hu', hv']; rfl
    · change addValue (weightValue (some faultTest) (some u)) (weightValue (some faultTest) (some v)) = _
      rw [ha, hb]; rfl
    · change Value.add (massValue (some a)) (massValue (some b)) = _
      simp [ha', hb', Value.add]
  | @scale r d _ hr hd ih =>
    obtain ⟨u, a, hu, hu', ha, ha'⟩ := ih
    refine ⟨.scale r u, .scale r a, ?_, ?_, ?_, ?_⟩
    · change scaleValue (some r) (markers (some d)) = _
      rw [hu]; rfl
    · change scaleValue (some r) (bindValue (some u) (some some)) = _
      rw [hu']; rfl
    · change scaleValue (some r) (weightValue (some faultTest) (some u)) = _
      rw [ha]; rfl
    · change Value.mul (some r) (massValue (some a)) = _
      simp [ha', Value.mul]

theorem At.success {d : C α} {x : α} (h : At d x) :
    bindValue (markers d) (some some) = d := by
  obtain ⟨m, rfl, hm, _⟩ := h
  obtain ⟨u, _, hu, he, _⟩ := marked hm
  exact hu ▸ he

theorem At.noError {d : C α} {x : α} (h : At d x) :
    massValue (weightValue (some faultTest) (markers d)) = some 0 := by
  obtain ⟨m, rfl, hm, _⟩ := h
  obtain ⟨u, e, hu, _, he, hv⟩ := marked hm
  rw [hu, he, hv]

end QSym.Restart
