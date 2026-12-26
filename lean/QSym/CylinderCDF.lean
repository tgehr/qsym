import QSym.CylinderRow
import QSym.RawObservation

/-! Integrate the positive part of an affine function over a clipped
interval. Oriented interval integration handles either sign of the slope. -/
noncomputable section
namespace QSym.Distribution.Cylinder.Orthant

/-- Length of the part of [l,r] to the left of x. -/
def clip (l r x : ℝ) := max 0 (x-l) - max 0 (x-r)

theorem clip_eq (l r x : ℝ) (h : l ≤ r) :
    l + clip l r x = min r (max l x) := by
  unfold clip
  rcases le_total x l with hx | hx
  · rw [max_eq_left (sub_nonpos.mpr hx), max_eq_left (sub_nonpos.mpr (hx.trans h)),
      max_eq_left hx, min_eq_right h, sub_zero, add_zero]
  rw [max_eq_right (sub_nonneg.mpr hx), max_eq_right hx]
  rcases le_total x r with hr | hr
  · rw [max_eq_left (sub_nonpos.mpr hr), min_eq_right hr]
    ring
  · rw [max_eq_right (sub_nonneg.mpr hr), min_eq_left hr]
    ring

def area (l r b k x y : ℝ) :=
  if k = 0 then clip l r x * max 0 (y - b)
  else (max 0 (y - (b + k*l)) ^ 2 - max 0 (y - (b + k * (l + clip l r x))) ^ 2) / (2*k)

private theorem primitive (v : ℝ) : (∫ t in (0:ℝ)..v, max 0 t) = max 0 v ^ 2 / 2 := by
  rcases le_total 0 v with h | h
  · rw [max_eq_right h, intervalIntegral.integral_congr (g := fun t => t), integral_id]
    · ring
    · rw [Set.uIcc_of_le h]
      exact fun _ ht => max_eq_right ht.1
  · rw [max_eq_left h, intervalIntegral.integral_congr (g := fun _ => 0)]
    · simp
    · rw [Set.uIcc_of_ge h]
      exact fun _ ht => max_eq_left ht.2

private theorem positive_part (u v : ℝ) :
    (∫ t in u..v, max 0 t) = (max 0 v ^ 2 - max 0 u ^ 2) / 2 := by
  have c : Continuous (fun t : ℝ => max 0 t) := continuous_const.max continuous_id
  have eq := intervalIntegral.integral_add_adjacent_intervals
    (c.intervalIntegrable (μ := MeasureTheory.volume) 0 u) (c.intervalIntegrable u v)
  rw [primitive, primitive] at eq
  linarith

theorem ramp (l r b k x y : ℝ) (h : l ≤ r) :
    (∫ t in l..min r (max l x), max 0 (y - (b + k * t))) = area l r b k x y := by
  rw [← clip_eq _ _ _ h, area]
  by_cases hk : k = 0
  · subst k
    simp [intervalIntegral.integral_const, smul_eq_mul]
  rw [if_neg hk]
  simp only [← sub_sub]
  rw [intervalIntegral.integral_comp_sub_mul (fun t : ℝ => max 0 t) hk,
    smul_eq_mul, positive_part]
  ring

open MeasureTheory Set RealTerm

-- A column is divided at affine functions of the first coordinate.
structure Edge where
  b : ℚ
  k : ℚ

def Edge.poly (e : Edge) : Poly := RealTerm.add (constant e.b) (scaled [] e.k (placed [] 0))
def Edge.atX (e : Edge) (t : ℝ) : ℝ := e.b + e.k * t

private theorem eval_edge (e : Edge) (t : ℝ) : eval [t] e.poly = e.atX t := by
  have a : eval [t] (placed [] 0) = t := (placed_value [] [t] 0).symm
  rw [Edge.poly, eval, RealTerm.add_value, RealTerm.constant_value, RealTerm.scaled_value]
  unfold eval at a
  simp [monomialValue, a, Edge.atX]

abbrev Factors := List (ℕ × Piece)

/-- On this open cell the density is the indicated constant. -/
def agrees (ws : Factors) (K : List Range) (q : ℚ) : Bool :=
  decide (weighOver (placed []) (sign K) ws = some (constant q))

private theorem agrees_at {ws : Factors} {K : List Range} {q : ℚ} (h : agrees ws K q = true)
    {xs : List ℝ} (hi : Inside K xs) : weigh ws xs = q := by
  have at_ (i : ℕ) : atomAt xs i = eval xs (placed [] i) := by
    have := placed_value [] xs i
    simpa [place] using this
  exact (weighOver_value at_ (sign_decides hi) (of_decide_eq_true h)).trans (constant_value _ _)

/-- The integrand of an inclusive lower orthant, with newest draw first. -/
def integrand (ws : Factors) (x y : ℝ) (xs : List ℝ) : ℝ :=
  weigh ws xs * if atomAt xs 1 ≤ x ∧ atomAt xs 0 ≤ y then 1 else 0

def column (l r : ℚ) : List Range := [(some (constant l), some (constant r))]

private theorem inside {l r : ℚ} {t : ℝ} (ht : t ∈ Ioo (l : ℝ) r) : Inside (column l r) [t] := by
  refine ⟨trivial, ?_, ?_⟩
  · intro p h
    cases h
    simpa [eval, RealTerm.constant_value] using ht.1
  · intro p h
    cases h
    simpa [eval, RealTerm.constant_value] using ht.2

abbrev Steps := List (Edge × ℚ)

/-- Certify the order of the edges and the value throughout each open strip. -/
def checked (ws : Factors) (K : List Range) (a : Edge) : Steps → Bool
  | [] => agrees ws ((some a.poly, none) :: K) 0
  | (b, q) :: bs =>
    positive K (RealTerm.add b.poly (scaled [] (-1) a.poly)) &&
    agrees ws ((some a.poly, some b.poly) :: K) q &&
    checked ws K b bs

def heights (y t : ℝ) (a : Edge) : Steps → ℝ
  | [] => 0
  | (b, q) :: bs => q * (max 0 (y - a.atX t) - max 0 (y - b.atX t)) + heights y t b bs

private theorem portion (a b y : ℝ) (ab : a ≤ b) :
    (∫ z in Ioc a b, if z ≤ y then (1 : ℝ) else 0) = max 0 (y-a) - max 0 (y-b) := by
  have he : (fun z : ℝ => if z ≤ y then (1 : ℝ) else 0) = (Iic y).indicator (fun _ => 1) := rfl
  rw [he, integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
    inter_comm, Ioc_inter_Iic, setIntegral_const, Real.volume_real_Ioc, smul_eq_mul, mul_one]
  rcases le_total b y with h|h
  · rw [min_eq_left h, max_eq_left (by linarith : 0 ≤ b-a),
      max_eq_right (by linarith : 0 ≤ y-a), max_eq_right (by linarith : 0 ≤ y-b)]
    ring
  · rw [min_eq_right h, max_eq_left (by linarith : y-b ≤ 0), sub_zero, max_comm]

variable {ws : Factors} {x y : ℝ} {l r : ℚ} {t : ℝ}

private theorem slice_tail (ht : t ∈ Ioo (l : ℝ) r)
    (hi : Integrable fun z => integrand ws x y [z,t]) : ∀ (a : Edge) (bs : Steps),
    checked ws (column l r) a bs = true →
    (∫ z in Ioi (a.atX t), integrand ws x y [z,t]) = if t ≤ x then heights y t a bs else 0
  | a, [], h => by
    simp only [heights, ite_self]
    refine (setIntegral_congr_fun measurableSet_Ioi fun z hz => ?_).trans (integral_zero _ _)
    have w := agrees_at h (xs := [z,t]) ⟨inside ht,
      (fun _ e => by cases e; rw [eval_edge]; exact hz), fun _ e => by cases e⟩
    simp [integrand, w]
  | a, (b,q)::bs, h => by
    simp only [checked, Bool.and_eq_true] at h
    obtain ⟨⟨hpos,hw⟩,rest⟩ := h
    have hlt : a.atX t < b.atX t := by
      have v := positive_value hpos (inside ht)
      rw [eval, RealTerm.add_value, RealTerm.scaled_value] at v
      have aa := eval_edge a t
      have bb := eval_edge b t
      unfold eval at aa bb
      simp [aa, bb, monomialValue] at v
      linarith
    have inner : (∫ z in Ioc (a.atX t) (b.atX t), integrand ws x y [z,t]) =
        (∫ z in Ioc (a.atX t) (b.atX t), (q : ℝ) * if t ≤ x ∧ z ≤ y then 1 else 0) := by
      rw [integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo fun z hz => ?_
      have w := agrees_at hw (xs := [z,t]) ⟨inside ht,
        (fun _ e => by cases e; rw [eval_edge]; exact hz.1),
        (fun _ e => by cases e; rw [eval_edge]; exact hz.2)⟩
      exact congrArg (· * _) w
    rw [← Ioc_union_Ioi_eq_Ioi hlt.le, setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      hi.integrableOn hi.integrableOn, inner, integral_const_mul, slice_tail ht hi b bs rest, heights]
    by_cases hx : t ≤ x
    · simp only [hx, true_and, if_true, portion _ _ y hlt.le]
    · simp [hx]

structure Profile where
  first : Edge
  rest : Steps

def Profile.valid (s : Profile) (ws : Factors) (l r : ℚ) : Bool :=
  agrees ws ((none, some s.first.poly) :: column l r) 0 && checked ws (column l r) s.first s.rest

private theorem slice (ht : t ∈ Ioo (l : ℝ) r) (hi : Good 1 (integrand ws x y) [t])
    {s : Profile} (h : s.valid ws l r = true) :
    over 1 (integrand ws x y) [t] = if t ≤ x then heights y t s.first s.rest else 0 := by
  obtain ⟨hw, hc⟩ := Bool.and_eq_true_iff.1 h
  obtain ⟨-, j, e⟩ := peel hi
  simp only [over_zero] at j e
  rw [e, ← integral_add_compl (measurableSet_Ioi (a := s.first.atX t)) j, slice_tail ht j _ _ hc, compl_Ioi,
    integral_Iic_eq_integral_Iio]
  rw [add_eq_left]
  refine (setIntegral_congr_fun measurableSet_Iio fun z hz => ?_).trans (integral_zero _ _)
  have w := agrees_at hw (xs := [z,t]) ⟨inside ht, (fun _ e => by cases e),
    fun _ e => by cases e; rw [eval_edge]; exact hz⟩
  simp [integrand, w]

def areas (l r x y : ℝ) (a : Edge) : Steps → ℝ
  | [] => 0
  | (b, q) :: bs => q * (area l r a.b a.k x y - area l r b.b b.k x y) + areas l r x y b bs

private theorem heights_continuous (y : ℝ) : ∀ (a : Edge) (bs : Steps), Continuous fun t => heights y t a bs
  | _, [] => continuous_const
  | a, (b, q) :: bs => by
    simp only [heights, Edge.atX]
    exact Continuous.add (by fun_prop) (heights_continuous y b bs)

private theorem sum_areas {l r : ℝ} (lr : l ≤ r) (x y : ℝ) : ∀ (a : Edge) (bs : Steps),
    (∫ t in l..min r (max l x), heights y t a bs) = areas l r x y a bs
  | a, [] => by simp [heights, areas]
  | a, (b, q) :: bs => by
    have ic (c : Edge) : Continuous (fun t => max 0 (y - c.atX t)) := by unfold Edge.atX; fun_prop
    simp only [heights, areas]
    rw [intervalIntegral.integral_add (continuous_const.mul ((ic a).sub (ic b)) |>.intervalIntegrable _ _)
      ((heights_continuous y b bs).intervalIntegrable _ _), sum_areas lr x y b bs,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_sub ((ic a).intervalIntegrable _ _)
      ((ic b).intervalIntegrable _ _)]
    simp only [Edge.atX, ramp _ _ _ _ x y lr]

private theorem volume_column (lr : (l : ℝ) ≤ r) (hi : Good 2 (integrand ws x y) [])
    {s : Profile} (h : s.valid ws l r = true) :
    (∫ t in Ioc (l : ℝ) r, over 1 (integrand ws x y) [t]) = areas l r x y s.first s.rest := by
  obtain ⟨near, -, -⟩ := peel hi
  let H := fun t => heights y t s.first s.rest
  have eq : (∫ t in Ioc (l : ℝ) r, over 1 (integrand ws x y) [t]) = ∫ t in Ioc (l : ℝ) r, (Iic x).indicator H t := by
    rw [integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_ae measurableSet_Ioo ?_
    filter_upwards [near] with t ht hmem
    exact slice hmem ht h
  rw [eq, integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
    inter_comm, Ioc_inter_Iic, ← sum_areas lr]
  by_cases hx : (l : ℝ) ≤ x
  · rw [max_eq_right hx, intervalIntegral.integral_of_le (le_min lr hx)]
  · rw [max_eq_left (le_of_not_ge hx), min_eq_right lr,
      Ioc_eq_empty (not_lt_of_ge (le_trans (min_le_right _ _) (le_of_not_ge hx))), setIntegral_empty]
    simp

abbrev Columns := List (ℚ × Profile)

/-- Adjacent columns in order, with zero density on either side. -/
def checkedColumns (ws : Factors) (l : ℚ) : Columns → Bool
  | [] => agrees ws [(none, none), (some (constant l), none)] 0
  | (r, s)::ss => decide (l < r) && s.valid ws l r && checkedColumns ws r ss

def volumes (x y : ℝ) (l : ℚ) : Columns → ℝ
  | [] => 0
  | (r, s)::ss => areas l r x y s.first s.rest + volumes x y r ss

private theorem outside {a b : Option Poly} (h : agrees ws [(none,none), (a,b)] 0 = true)
    (ht : Inside [(a,b)] [t]) : over 1 (integrand ws x y) [t] = 0 := by
  unfold over
  refine (integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)).trans (integral_zero _ _)
  rw [List.ofFn_succ, List.cons_append, List.ofFn_zero, List.nil_append]
  have w := agrees_at h (xs := [v 0,t]) ⟨ht, (fun _ e => by cases e), fun _ e => by cases e⟩
  simp [integrand,w]

private theorem suffix (hi : Good 2 (integrand ws x y) []) : ∀ (l : ℚ) (ss : Columns),
    checkedColumns ws l ss = true → (∫ t in Ioi (l : ℝ), over 1 (integrand ws x y) [t]) = volumes x y l ss
  | l, [], h => by
    refine (setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_).trans (integral_zero _ _)
    exact outside h ⟨trivial, (fun _ e => by cases e; rw [eval, RealTerm.constant_value]; exact ht), fun _ e => by cases e⟩
  | l, (r,s)::ss, h => by
    simp only [checkedColumns, Bool.and_eq_true] at h
    obtain ⟨⟨lt, prof⟩,rest⟩ := h
    have le := (Rat.cast_lt (K := ℝ)).mpr (of_decide_eq_true lt) |>.le
    obtain ⟨-, j, -⟩ := peel hi
    rw [← Ioc_union_Ioi_eq_Ioi le, setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi j.integrableOn
      j.integrableOn, volume_column le hi prof, suffix hi r ss rest, volumes]

structure Chart where
  start : ℚ
  columns : Columns

def Chart.valid (c : Chart) (ws : Factors) : Bool :=
  agrees ws [(none, none), (none, some (constant c.start))] 0 && checkedColumns ws c.start c.columns

private theorem sweep {c : Chart} (hc : c.valid ws = true) (hi : Good 2 (integrand ws x y) []) :
    over 2 (integrand ws x y) [] = volumes x y c.start c.columns := by
  obtain ⟨h0, h⟩ := Bool.and_eq_true_iff.1 hc
  obtain ⟨-, j, e⟩ := peel hi
  rw [e, ← integral_add_compl (measurableSet_Ioi (a := (c.start : ℝ))) j, suffix hi _ _ h,
    compl_Ioi, integral_Iic_eq_integral_Iio, add_eq_left]
  refine (setIntegral_congr_fun measurableSet_Iio fun t ht => ?_).trans (integral_zero _ _)
  exact outside h0 ⟨trivial, (fun _ e => by cases e), fun _ e => by cases e; rw [eval, RealTerm.constant_value]; exact ht⟩

/-- Check all the components of a planar density in the coordinates shown.
A projection with a deterministic coordinate requires a different integral. -/
def validates : List Leaf → List Chart → Bool
  | [], [] => true
  | ⟨2, w, _, [.atom 1, .atom 0]⟩ :: ls, c :: cs => c.valid w && validates ls cs
  | _, _ => false

def cumulative (cs : List Chart) (x y : ℝ) : ℝ := (cs.map fun c => volumes x y c.start c.columns).sum

def test (x y : ℝ) (u : Fin 2 → ℝ) : ℝ := if u 0 ≤ x ∧ u 1 ≤ y then 1 else 0

private theorem measurable_test (x y : ℝ) : Measurable (test x y) :=
  Measurable.ite ((measurableSet_le (measurable_pi_apply 0) measurable_const).inter
    (measurableSet_le (measurable_pi_apply 1) measurable_const)) measurable_const measurable_const

private theorem bounded_test (x y : ℝ) : ∃ C, ∀ u, ‖test x y u‖ ≤ C := by
  refine ⟨1, fun u => ?_⟩
  unfold test
  split <;> simp

def score (x y : ℝ) (v : Label) (us : ℕ → ℝ) := test x y (row 2 v us)

private theorem checked_total (x y : ℝ) : ∀ {ls : List Leaf} {cs : List Chart},
    validates ls cs = true → (∀ l ∈ ls, Good l.k (l.value (score x y)) []) →
    total (score x y) ls [] = cumulative cs x y
  := by
  intro ls
  induction ls with
  | nil =>
    intro cs h _
    cases cs with
    | nil => rfl
    | cons => cases h
  | cons l ls ih =>
    intro cs h hi
    unfold validates at h
    split at h
    · contradiction
    · rename_i heq
      cases heq
      obtain ⟨hc, rest⟩ := Bool.and_eq_true_iff.1 h
      exact congrArg₂ (· + ·) (sweep (x := x) (y := y) hc (hi _ List.mem_cons_self))
        (ih rest fun l hl => hi l (List.mem_cons_of_mem _ hl))
    · contradiction

variable {d s : Option (D (Fin 2 → ℝ))} {e : Program}

private theorem compute (hs : Reads (row 2) s e []) (cs : List Chart)
    (h : (e.compact && validates e.leaves cs) = true) (x y : ℝ) :
    RawIntegral s (test x y) (cumulative cs x y) := by
  obtain ⟨ok, chk⟩ := Bool.and_eq_true_iff.1 h
  have tame : Tame (score x y) := by
    obtain ⟨C,hC⟩ := bounded_test x y
    exact ⟨fun v => (measurable_test x y).comp (row_measurable 2 v), fun v _ =>
      ⟨C, fun us _ => by simpa only [score, Real.norm_eq_abs] using hC (row 2 v us)⟩⟩
  exact (hs _ _ tame fun _ _ => rfl).trans ((Program.observed tame ok []).trans
    (congrArg some (checked_total x y chk (Program.good tame ok []))))

theorem raw (he : ImageEq d s) (hs : Reads (row 2) s e []) (cs : List Chart)
    (h : (e.compact && validates e.leaves cs) = true) (x y : ℝ) :
    RawIntegral d (test x y) (cumulative cs x y) :=
  (he (test x y) (measurable_test x y) (bounded_test x y)).trans (compute hs cs h x y)

theorem normalized (he : ImageNormalized d s) (hs : Reads (row 2) s e []) (cs : List Chart)
    (h : (e.compact && validates e.leaves cs) = true) (x y : ℝ) :
    ConditionalMean d (test x y) (cumulative cs x y) := by
  obtain ⟨z, hz, mass, same⟩ := he
  have v := raw same hs cs h x y
  refine ⟨z, hz, mass, ?_⟩
  unfold RawIntegral at v
  rw [integrate_scaleValue] at v
  cases heq : d.bind (fun a => integrate a (fun u => some (test x y u))) with
  | none => rw [heq] at v; cases v
  | some w =>
    rw [heq] at v
    have hw : z⁻¹ * w = cumulative cs x y := Option.some.inj v
    rw [← hw, mul_inv_cancel_left₀ hz.ne']

#qsym_check_axioms raw
#qsym_check_axioms normalized

/-! A failed draw contributes zero to every successful lower orthant,
but still counts towards the mass used for normalization. -/

def passed (x y : ℝ) (v : Label) (us : ℕ → ℝ) := if succeeds v then score x y v us else 0

private theorem passed_tame (x y : ℝ) : Tame (passed x y) := by
  obtain ⟨C,hC⟩ := bounded_test x y
  constructor
  · intro v
    cases v
    · exact measurable_const
    · exact (measurable_test x y).comp (row_measurable 2 _)
  · intro v _
    cases v
    · exact ⟨0, fun _ _ => (abs_zero (α := ℝ)).le⟩
    · exact ⟨C, fun us _ => by simpa only [passed, succeeds, if_true, score, Real.norm_eq_abs] using hC (row 2 _ us)⟩

def successes (ls : List Leaf) : List Leaf := ls.filter fun l => succeeds l.v

private theorem successful {l : Leaf} (h : succeeds l.v = true) :
    l.value (passed x y) = l.value (score x y) := funext fun _ => by simp only [Leaf.value, passed, h, if_true]

private theorem passed_total (x y : ℝ) (ls : List Leaf) :
    total (passed x y) ls [] = total (score x y) (successes ls) [] := by
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    simp only [successes, List.filter_cons, total, List.map_cons, List.sum_cons] at ih ⊢
    by_cases h : succeeds l.v
    · simp only [h, if_true, List.map_cons, List.sum_cons, ih, successful h]
    · simp only [h, if_false, ih, Leaf.value, passed, mul_zero]
      unfold over Leaf.value
      simp [passed, h]

variable {d' s' : Option (D (D (Fin 2 → ℝ)))} {e' : Program} {p : Plan}

private theorem marked_value (hd : Reads (flagged (row 2)) d' e []) (h : p.same e e' = true)
    (cs : List Chart) (chk : validates (successes e'.leaves) cs = true) (x y : ℝ) :
    ∃ u : ℝ, RawIntegral (bindValue d' (some some)) (test x y) u ∧ p.q * u = cumulative cs x y := by
  have tame := passed_tame x y
  simp only [Plan.same, alike, Bool.and_eq_true] at h
  obtain ⟨⟨ok, ok'⟩, eq⟩ := h
  refine ⟨_, (MixtureObservation.bind_test d' some _).trans ((hd _ _ tame
    (fun v _ => by cases v <;> rfl)).trans (Program.observed tame ok [])), ?_⟩
  rw [agree_total eq ok ok' tame [], passed_total]
  refine checked_total x y chk ?_
  intro l hl
  obtain ⟨hl, hv⟩ := List.mem_filter.mp hl
  have i := Program.good tame ok' [] l hl
  rw [← successful hv]
  exact i

theorem marked_raw (hd : Reads (flagged (row 2)) d' e []) (h : p.same e e' = true)
    (cs : List Chart) (chk : validates (successes e'.leaves) cs = true) (hq : p.q = 1) (x y : ℝ) :
    RawIntegral (bindValue d' (some some)) (test x y) (cumulative cs x y) := by
  obtain ⟨u, hi, eq⟩ := marked_value hd h cs chk x y
  rw [hq, Rat.cast_one, one_mul] at eq
  exact eq ▸ hi

def Share (d : Option (D (D (Fin 2 → ℝ)))) (x y v : ℝ) : Prop :=
  ∃ z : ℝ, 0 < z ∧ massValue d = some z ∧ RawIntegral (bindValue d (some some)) (test x y) (z * v)

theorem marked_normalized (hd : Reads (flagged (row 2)) d' e []) (h : p.same e e' = true)
    (cs : List Chart) (chk : validates (successes e'.leaves) cs = true)
    (hs : Reads (flagged (row 2)) s' e' []) (ts : List (Tree Term)) (hw : whole e' p.q (trees ts) = true) (x y : ℝ) :
    Share d' x y (cumulative cs x y) := by
  obtain ⟨hq, hm⟩ := whole_mass hd hs h hw
  obtain ⟨u, hi, eq⟩ := marked_value hd h cs chk x y
  have hp : 0 < (p.q : ℝ) := Rat.cast_pos.2 hq
  refine ⟨_, inv_pos.2 hp, hm, ?_⟩
  rw [← eq, inv_mul_cancel_left₀ hp.ne']
  exact hi

#qsym_check_axioms marked_raw
#qsym_check_axioms marked_normalized
end QSym.Distribution.Cylinder.Orthant
