import QSym.TrialMoments

/-! Mixed moments of several binomial counts with one common geometric
stopping time. Each trial stream acts on the entire moment sequence of
the others. The action integrates only the finite conditional law, so
no rearrangement of infinite sums or independence of stopping times
is needed. -/
noncomputable section
namespace QSym.BatchMoment
open GeometricScope TrialMoments

/-- The success probability is `rate c d`. The two powers apply to
the number of successes and failures, respectively. -/
structure Spec where
  c : ℕ
  d : ℕ
  s : ℕ
  u : ℕ

def val (v : Spec) (i : ℕ) :=
  bin (rate v.c v.d) i (fun j => (j:ℝ)^v.s * (↑(i-j:ℕ):ℝ)^v.u)

def prod : List Spec → ℕ → ℝ
  | [], _ => 1
  | v::vs, i => val v i * prod vs i

/-- Keep the arithmetic reducible on natural numerals. A signed numerator
avoids side conditions at the subtractions in the falling factorial and
miss recurrences. The final certificate checks one natural equality. -/
structure Weight where
  pos : ℕ
  neg : ℕ
  den : ℕ
  positive : 0 < den

namespace Weight

def read (x : Weight) : ℝ := ((x.pos:ℝ) - x.neg) / x.den

def add (x y : Weight) : Weight :=
  let k := x.den.lcm y.den
  ⟨x.pos*(k/x.den)+y.pos*(k/y.den), x.neg*(k/x.den)+y.neg*(k/y.den), k,
    Nat.lcm_pos x.positive y.positive⟩

def sub (x y : Weight) : Weight :=
  add x ⟨y.neg, y.pos, y.den, y.positive⟩

def scale (m : ℕ) (x : Weight) : Weight :=
  ⟨m*x.pos, m*x.neg, x.den, x.positive⟩

def mulRatio (x : Weight) (m k : ℕ) : Weight :=
  if hk : 0 < k then
    ⟨x.pos*m, x.neg*m, x.den*k, Nat.mul_pos x.positive hk⟩
  else ⟨0,0,1,one_pos⟩

private theorem inflate (x : Weight) (k : ℕ) (hk : 0 < k) (hd : x.den ∣ k) :
    ((x.pos:ℝ) - x.neg) * ↑(k/x.den:ℕ) / k = x.read := by
  have hx : (0:ℝ) < x.den := by exact_mod_cast x.positive
  have h : (0:ℝ) < k := by exact_mod_cast hk
  have e : (↑(k/x.den:ℕ):ℝ) * x.den = k := by exact_mod_cast Nat.div_mul_cancel hd
  apply (div_eq_div_iff h.ne' hx.ne').mpr
  rw [mul_assoc, e]

theorem read_add (x y : Weight) : (add x y).read = x.read + y.read := by
  have h := Nat.lcm_pos x.positive y.positive
  rw [← inflate x _ h (Nat.dvd_lcm_left _ _), ← inflate y _ h (Nat.dvd_lcm_right _ _),
    ← add_div]
  simp only [read, add, Nat.cast_add, Nat.cast_mul]
  ring

theorem read_sub (x y : Weight) : (sub x y).read = x.read - y.read := by
  rw [sub, read_add]
  simp only [read]
  ring

theorem read_scale (m : ℕ) (x : Weight) : (scale m x).read = m * x.read := by
  simp only [read, scale, Nat.cast_mul, ← mul_sub, mul_div_assoc]

theorem read_mulRatio (x : Weight) (m k : ℕ) :
    (mulRatio x m k).read = x.read * ((m:ℝ) / k) := by
  unfold mulRatio
  split
  · simp only [read, Nat.cast_mul, ← sub_mul, div_mul_div_comm]
  · next hk => simp [read, Nat.eq_zero_of_not_pos hk]

theorem exact (r : Weight) (c d : ℕ) (hd : 0 < d)
    (h : r.pos*d = r.neg*d + c*r.den) : Fraction r.read c d := by
  have h₁ : (0:ℝ) < r.den := by exact_mod_cast r.positive
  have h₂ : (0:ℝ) < d := by exact_mod_cast hd
  refine ⟨hd, (div_eq_div_iff h₁.ne' h₂.ne').mpr ?_⟩
  rw [sub_mul, sub_eq_iff_eq_add, add_comm]
  exact_mod_cast h

end Weight

open Weight

/-- Multiply a moment sequence by `choose(i,h)` using
`(h+1)*choose(i,h+1) = (i-h)*choose(i,h)`. -/
def choose (G : ℕ → Weight) : ℕ → ℕ → Weight
  | 0, n => G n
  | h+1, n => ((choose G h (n+1)).sub (scale h (choose G h n))).mulRatio 1 (h+1)

/-- Insert the success factors in the binomial basis before taking the
conditional mean, where `E[choose(j,h)|i] = choose(i,h) * p^h`. -/
def hits (G : ℕ → Weight) (c d n : ℕ) : ℕ → ℕ → Weight
  | 0, h => (choose G h n).mulRatio (c^h) ((c+d)^h)
  | s+1, h => (scale h (hits G c d n s h)).add (scale (h+1) (hits G c d n s (h+1)))

/-- A failure contributes the difference between one visit and one hit. -/
def applySpec (G : ℕ → Weight) (c d : ℕ) : ℕ → ℕ → ℕ → Weight
  | 0, s, n => hits G c d n s 0
  | u+1, s, n => (applySpec G c d u s (n+1)).sub (applySpec G c d u (s+1) n)

def raw (a b : ℕ) : List Spec → ℕ → ℕ → Weight
  | [], n, t => mulRatio ⟨1,0,1,one_pos⟩ (PowerTable.tri a b n t 0) (b^(n+2*t))
  | v::vs, n, t => applySpec (fun k => raw a b vs k t) v.c v.d v.u v.s n

def moment (a b : ℕ) (vs : List Spec) (n t : ℕ) : ℝ := (raw a b vs n t).read

theorem exact (a b : ℕ) (_hb : 0 < b) (vs : List Spec) (n t c d : ℕ)
    (hd : 0 < d) (h : (raw a b vs n t).pos*d = (raw a b vs n t).neg*d + c*(raw a b vs n t).den) :
    Fraction (moment a b vs n t) c d :=
  Weight.exact (raw a b vs n t) c d hd h

/-- A linear context acts on functions of the visit count. In addition to
pointwise weights it can include conditional laws of ancestor counts. -/
abbrev Context := (ℕ → ℝ) →ₗ[ℝ] (ℕ → ℝ)

def weigh (w : ℕ → ℝ) : Context where
  toFun f i := w i * f i
  map_add' f g := by funext i; exact mul_add _ _ _
  map_smul' x f := by funext i; exact mul_left_comm (w i) x (f i)

theorem weigh_apply (w f : ℕ → ℝ) (i : ℕ) : weigh w f i = w i * f i := rfl

/-- Each entry witnesses convergence as well as the exact rational value.
The context only needs to commute with finite linear combinations. -/
def Valid (w : Context) (G : ℕ → Weight) : Prop :=
  ∀ n : ℕ, HasSum (w (fun i => (i:ℝ)^n)) (G n).read

section
variable {w : Context} {f g : ℕ → ℝ} {x y : ℝ}

private theorem sum_sub (a : HasSum (w f) x) (b : HasSum (w g) y) :
    HasSum (w (f - g)) (x - y) := by
  rw [map_sub]
  exact a.sub b

private theorem sum_add (a : HasSum (w f) x) (b : HasSum (w g) y) :
    HasSum (w (f + g)) (x + y) := by
  rw [map_add]
  exact a.add b

private theorem sum_scale (r : ℝ) (a : HasSum (w f) x) :
    HasSum (w (r • f)) (r * x) := by
  rw [map_smul]
  exact a.mul_left r

end

private theorem withChoose {w G} (base : Valid w G) (h n : ℕ) :
    HasSum (w (fun i => (i:ℝ)^n * i.choose h)) (choose G h n).read := by
  induction h generalizing n with
  | zero => simpa only [Nat.choose_zero_right, Nat.cast_one, mul_one, choose] using base n
  | succ h ih =>
    have step := sum_scale (h+1:ℝ)⁻¹ (sum_sub (ih (n+1)) (sum_scale h (ih n)))
    simp only [choose, read_mulRatio, read_sub, read_scale, Nat.cast_add, Nat.cast_one, one_div]
    rw [mul_comm _ (h+1:ℝ)⁻¹]
    convert step using 1
    apply congrArg w
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, Pi.sub_apply, pow_succ]
    have nonzero : (h+1:ℝ) ≠ 0 := by positivity
    field_simp
    linear_combination -((i:ℝ)^n) * PowerTable.shift i h

private theorem withHits {w G} (base : Valid w G) (c d n s h : ℕ) :
    HasSum (w (fun i => (i:ℝ)^n *
      bin (rate c d) i (fun j => (j:ℝ)^s * j.choose h))) (hits G c d n s h).read := by
  induction s generalizing h with
  | zero =>
    simp only [pow_zero, one_mul, bin_choose, hits, read_mulRatio, Nat.cast_pow]
    convert sum_scale ((rate c d:ℝ)^h) (withChoose base h n) using 1
    · apply congrArg w
      funext i
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    · simp only [rate, Rat.cast_div, Rat.cast_natCast, div_pow, mul_comm]
  | succ s ih =>
    simp only [hits, read_add, read_scale, Nat.cast_add, Nat.cast_one]
    convert sum_add (sum_scale h (ih h)) (sum_scale (h+1:ℝ) (ih (h+1))) using 1
    apply congrArg w
    funext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, bin_shift]
    ring

theorem withSpec {w G} (base : Valid w G) (c d u s n : ℕ) :
    HasSum (w (fun i => (i:ℝ)^n *
      bin (rate c d) i (fun j => (j:ℝ)^s * (↑(i-j:ℕ):ℝ)^u))) (applySpec G c d u s n).read := by
  induction u generalizing n s with
  | zero =>
    simpa only [pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, applySpec]
      using withHits base c d n s 0
  | succ u ih =>
    rw [applySpec, read_sub]
    convert sum_sub (ih s (n+1)) (ih (s+1) n) using 1
    apply congrArg w
    funext i
    simp only [Pi.sub_apply, bin, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    have le : j ≤ i := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    rw [Nat.cast_sub le, pow_succ, pow_succ, pow_succ]
    ring

theorem moments (a b : ℕ) (hb : 0 < b) (vs : List Spec) (n t : ℕ) :
    let q : ℝ := rate a b
    HasSum (fun i : ℕ => (1-q)*q^i*((i:ℝ)^n * (i.choose 2:ℝ)^t * prod vs i))
      (moment a b vs n t) := by
  induction vs generalizing n with
  | nil =>
    simp only [moment, raw, read_mulRatio]
    simpa [prod, Weight.read, PowerTable.moment, ratio]
      using PowerTable.initial a b hb n t
  | cons v vs ih =>
    let q : ℝ := rate a b
    let w (i : ℕ) := (1-q)*q^i * (i.choose 2:ℝ)^t * prod vs i
    have base : Valid (weigh w) (fun k => raw a b vs k t) := by
      intro k
      convert ih k using 1
      funext i
      simp only [weigh_apply, w, q]
      ring
    convert withSpec base v.c v.d v.u v.s n using 1
    funext i
    simp only [weigh_apply, w, q, prod, val]
    ring

#qsym_check_axioms moments
#qsym_check_axioms exact

end QSym.BatchMoment
