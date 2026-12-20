import QSym.LatticeCDF

/-! A scalar evidence factor may occur outside any countable law. Rejecting
a branch with an empty measure is harmless even for partial tests. This
does not apply to a zero-weight atom or to a Dirac containing an empty law. -/
noncomputable section
namespace QSym.Distribution.Counting
open Atomic

/-- The observed and displayed masses are p and c respectively. Equality
after cross multiplication covers both raw (c=p) and normalized (c=1)
reports, without assuming that the original law had unit mass. -/
structure Observed (p c : ℝ) (d b : Option (D α)) : Prop where
  positive : 0 < p ∧ 0 < c
  source : massValue d = some p
  test : ∀ f : α → ℝ, (∃ C, ∀ x, ‖f x‖ ≤ C) →
    Value.mul (some c) (probe d (fun x => some (f x))) =
    Value.mul (some p) (probe b (fun x => some (f x)))

def Evidence (p : ℝ) (d : Option (D α)) (x : ℕ → α) (w : ℕ → ℝ) (m : ℝ) : Prop :=
  ∃ e, Law e x w m ∧ ∀ f z, probe e f = some z → probe d f = some (p*z)

variable {d e : Option (D α)} {p c : ℝ} {x : ℕ → α} {w : ℕ → ℝ} {m : ℝ}

theorem Evidence.here (hp : p = 1) (h : Law d x w m) : Evidence p d x w m :=
  ⟨_,h,fun _ _ he => by rwa [hp, one_mul]⟩

theorem Evidence.scale {k : ℝ} (hk : k ≠ 0) (h : Evidence (p/k) d x w m) :
    Evidence p (scaleValue (some k) d) x w m := by
  obtain ⟨e,he,hf⟩ := h
  refine ⟨_,he,fun f z hz => ?_⟩
  rw [probe_scale, hf f z hz]
  change some (k*(p/k*z)) = _
  congr 1
  field_simp

theorem Evidence.left (he : ∀ f, probe e f = some 0) (h : Evidence p d x w m) :
    Evidence p (addValue e d) x w m := by
  obtain ⟨_,h,hf⟩ := h
  exact ⟨_,h,fun f z hz => by rw [probe_add, he, Value.add_zero_left, hf f z hz]⟩

theorem Evidence.right (he : ∀ f, probe e f = some 0) (h : Evidence p d x w m) :
    Evidence p (addValue d e) x w m := by
  obtain ⟨_,h,hf⟩ := h
  exact ⟨_,h,fun f z hz => by rw [probe_add, he, Value.add_zero_right, hf f z hz]⟩

theorem Evidence.report {b : Option (D α)} {u : ℕ → ℝ} (hp : 0 < p) (hc : 0 < c)
    (hu : ∀ i, u i = c*w i)
    (out : TotalEq (seriesD fun i => u i •ᵐ δᵐ (x i)) b)
    (h : Evidence p d x w m) : Observed p c d b := by
  obtain ⟨e,he,hf⟩ := h
  refine ⟨⟨hp,hc⟩,(hf (fun _ => some 1) 1 he.unit).trans (by simp),?_⟩
  intro f h
  have out' : probe (seriesD fun i => u i •ᵐ δᵐ (x i)) (fun x => some (f x)) =
      probe b (fun x => some (f x)) := out f
  rw [hf _ _ (he.test f h), ← out']
  have hs : Summable (fun i => w i * f (x i)) := by
    obtain ⟨C,hC⟩ := h
    refine Summable.of_norm_bounded _ (he.summable.norm.mul_right C) ?_
    intro i
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _)
  have eq : probe (seriesD fun i => u i •ᵐ δᵐ (x i)) (fun x => some (f x)) =
      some (c * ∑' i, w i * f (x i)) := by
    rw [seriesD, probe_nat_sum]
    refine Summation.of_hasSum _ _ _ _ ?_ (hs.mul_left c).norm (hs.hasSum.mul_left c)
    intro i
    change some (u i * f (x i)) = _
    rw [hu, mul_assoc]
  rw [eq]
  change some (c*(p*_)) = some (p*(c*_))
  rw [mul_left_comm]

theorem observed_plain (x : ℕ → ℕ) (w : ℕ → ℝ) (m : ℝ) {u : ℕ → ℝ}
    {d : Option (D ℕ)} (hp : 0 < p) (hc : 0 < c) (hu : ∀ i, u i = c*w i)
    (h : Evidence p d x w m) :
    Observed p c d (seriesD fun i => u i •ᵐ δᵐ (x i)) :=
  h.report hp hc hu (fun _ => rfl)

theorem observed_marked (x : ℕ → ℕ) (w : ℕ → ℝ) (m : ℝ) {u : ℕ → ℝ}
    {d : Option (D (D ℕ))} (hp : 0 < p) (hc : 0 < c) (hu : ∀ i, u i = c*w i)
    (h : Evidence p d (fun i => δᵐ (x i)) w m) :
    Observed p c d (withFailure (seriesD fun i => u i •ᵐ δᵐ (x i)) 0) :=
  h.report hp hc hu (series_marks u x)

macro "qsym_count_strip" : tactic => `(tactic| (
  simp only [Readable.addD, Readable.zeroD, Readable.scaleD, Readable.scaleRatD, Readable.fracR,
    Readable.ratR, Readable.real, Binding.Expr.evalDirect_eq, Binding.Expr.eval, Expr.eval,
    Option.some_bind, Option.map, Bind.bind, Pure.pure]
  repeat
    first
    | refine Evidence.left (by intro f; first | rfl | rw [probe_scale]; change some (_ * (0:ℝ)) = _; simp) ?_
    | refine Evidence.right (by intro f; first | rfl | rw [probe_scale]; change some (_ * (0:ℝ)) = _; simp) ?_
    | refine Evidence.scale (by norm_num) ?_
  refine Evidence.here (by norm_num) ?_
  qsym_count_eval
))

macro "qsym_count_observed " w:term:arg m:term:arg : tactic => `(tactic| (
  first
  | refine observed_marked _ $w $m (by norm_num) (by norm_num) ?_ ?_
  | refine observed_plain _ $w $m (by norm_num) (by norm_num) ?_ ?_
  · intro i; ring1
  qsym_count_strip
))

#qsym_check_axioms observed_plain
#qsym_check_axioms observed_marked

/-- A score integral on the surviving outcomes and its evidence. This
also transports an unbounded first moment, separately from bounded tests. -/
structure Score (p : ℝ) (d : Option (D α)) (f : α → ℝ) (z : ℝ) : Prop where
  mass : massValue d = some p
  value : RawIntegral d f (p*z)

theorem Score.mean {f : α → ℝ} {z} (p : ℝ) (hp : 0 < p) (h : Score p d f z) :
    ConditionalMean d f z := ⟨p,hp,h.mass,h.value⟩

theorem Score.raw {f : α → ℝ} {v} (p z : ℝ) (hv : p*z = v) (h : Score p d f z) :
    RawIntegral d f v := hv ▸ h.value

theorem plain_score (a k : ℕ) (w : ℕ → ℝ) (m : ℝ) {f : ℕ → ℝ} {z}
    {d : Option (D ℕ)}
    (estimate : ∀ e, Law e (fun i => a+k*i) w m → RawIntegral e f z)
    (h : Evidence p d (fun i => a+k*i) w m) : Score p d f z := by
  obtain ⟨e,he,hf⟩ := h
  exact ⟨(hf (fun _ => some 1) 1 he.unit).trans (by simp),
    hf _ _ (estimate e he)⟩

theorem marked_score (a k : ℕ) (w : ℕ → ℝ) (m : ℝ) {f : ℕ → ℝ} {z}
    {d : Option (D (D ℕ))}
    (estimate : ∀ e, Law e (fun i => δᵐ (a+k*i)) w m →
        RawIntegral (bindValue e (some some)) f z)
    (h : Evidence p d (fun i => δᵐ (a+k*i)) w m) :
    Score p (bindValue d (some some)) f z := by
  obtain ⟨e,he,hf⟩ := h
  have project (d : Option (D (D ℕ))) (f : ℕ → Option ℝ) :
      probe (bindValue d (some some)) f = probe d (fun x => integrate x f) := by
    cases d with
    | none => rfl
    | some d => exact integrate_bind d some f
  constructor
  · refine (project d (fun _ => some 1)).trans ?_
    exact (hf _ _ (he.affine (fun x => integrate x (fun _ => some 1)) 1 0
      (by simp [integrate]))).trans (by simp)
  · refine (project d (fun i => some (f i))).trans ?_
    apply hf
    exact (project e _).symm.trans (estimate e he)

theorem Score.raw_exact {f : α → ℝ} {z} (p : ℝ) (h : Score p d f z) :
    RawIntegral d f (p*z) := h.value

macro "qsym_count_test " a:term:arg k:term:arg w:term:arg m:term:arg : tactic =>
  `(tactic| (
    first
    | refine marked_score $a $k $w $m ?_ ?_
    | refine plain_score $a $k $w $m ?_ ?_
))

macro "qsym_count_observed_lower " p:term:arg a:term:arg k:term:arg w:term:arg m:term:arg
    c:term:arg t:term:arg : tactic => `(tactic| (
  first
  | refine Score.mean $p (by norm_num) ?_
  | refine Score.raw_exact $p ?_
  qsym_count_test $a $k $w $m
  · intro e he
    qsym_count_ray $a $k $w $m $c $t
    exact he
  qsym_count_strip
))

macro "qsym_count_score " p:term:arg z:term:arg a:term:arg k:term:arg w:term:arg m:term:arg :
    tactic => `(tactic| (
  first
  | refine Score.mean $p (by norm_num) ?_
  | refine Score.raw $p $z (by norm_num) ?_
  qsym_count_test $a $k $w $m
  · intro e he
    first
    | exact (marked_moment $a $k $w $m (by norm_num) he).raw
    | exact (moment $a $k $w $m (by norm_num) he).raw
  qsym_count_strip
))

#qsym_check_axioms marked_score
#qsym_check_axioms plain_score
end QSym.Distribution.Counting
