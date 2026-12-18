import QSym.GeometricLaw
import QSym.IntegralEval

/-! A deterministic transformation on a geometric tail can be composed
from many kernels. A closed form for its orbit only needs to be checked
at the seed and on consecutive points. -/
noncomputable section
namespace QSym.Distribution
open Atomic

theorem transport_return : Transport (fun d : Option (D α) => d.bind some) := by
  simpa only [Option.bind_some] using
    (show Transport (fun d : Option (D α) => d) from ⟨rfl,rfl,fun _ _ => rfl,fun _ _ => rfl⟩)

theorem transport_bind {f : D α → Option (D β)} (g : β → Option (D γ))
    (h : Transport (fun d : Option (D α) => d.bind f)) :
    Transport (fun d : Option (D α) => d.bind (fun v => bindValue (f v) (some g))) := by
  have eq : (fun d : Option (D α) => d.bind (fun v => bindValue (f v) (some g))) =
      (fun d => bindValue (d.bind f) (some g)) := by funext d; cases d <;> rfl
  rw [eq]
  exact (Transport.bind g).comp h

theorem transport_real_bind {f : D α → Option (D β)} (g : β → Option (D ℝ))
    (h : Transport (fun d : Option (D α) => d.bind f)) :
    Transport (fun d : Option (D α) => d.bind (fun v => GraphFibre.realBindValue (f v) (some g))) := by
  have eq : (fun d : Option (D α) => d.bind (fun v => GraphFibre.realBindValue (f v) (some g))) =
      (fun d => GraphFibre.realBindValue (d.bind f) (some g)) := by funext d; cases d <;> rfl
  rw [eq]
  exact (Transport.realBind g).comp h

/-- An exact embedding into the field where the orbit is solved. We never
assume the candidate solution is integral. The recurrence itself proves that
every point lies in the image before any decoding is used. -/
structure OrbitView (α : Type) where
  embed : α → ℝ
  read : ℝ → α
  recover : ∀ x, read (embed x) = x

def OrbitView.real : OrbitView ℝ := ⟨id, id, fun _ => rfl⟩
def OrbitView.nat : OrbitView ℕ := ⟨Nat.cast, fun x => ⌊x⌋₊, by simp⟩
def OrbitView.int : OrbitView ℤ := ⟨Int.cast, fun x => ⌊x⌋, by simp⟩

structure GeometricImage {α : Type} (d : Option (D α)) (v : OrbitView α)
    (x : ℕ → ℝ) (p q : ℝ) : Prop where
  law : TotalEq d (seriesD fun i => (p * q^i) •ᵐ δᵐ (v.read (x i)))
  exactOn : ∀ i, v.embed (v.read (x i)) = x i

theorem geometric_image {α : Type} (v : OrbitView α) (x : ℕ → ℝ) (p q : ℝ)
    (hp : 0 ≤ p) (hq : 0 ≤ q)
    {f push : D α → Option (D α)} {seed : α}
    (body : ∀ d, f d = addValue (some (p •ᵐ δᵐ seed)) (scaleValue (some q) (push d)))
    (tr : Transport (fun d : Option (D α) => d.bind push))
    (initial : v.embed seed = x 0)
    (move : ∀ i y, v.embed y = x i → ∃ z, push (.dirac y) = some (.dirac z) ∧
      v.embed z = x (i+1)) :
    GeometricImage (fixedValue (some f)) v x p q := by
  have exactOn : ∀ i, v.embed (v.read (x i)) = x i := by
    intro i
    induction i with
    | zero => rw [← initial, v.recover]
    | succ i ih =>
      obtain ⟨_,_,h⟩ := move i _ ih
      rw [← h, v.recover]
  refine ⟨geometric_return tr (fun i => v.read (x i)) hp hq ?_ ?_,exactOn⟩
  · intro i
    obtain ⟨z,hz,h⟩ := move i _ (exactOn i)
    dsimp only
    rw [← h, v.recover]
    exact hz
  · intro d
    dsimp only
    rw [← initial, v.recover]
    exact body d

/-- Dual of a transformation on the recursive return. A kernel advances
its input on each recursive call and can emit any deterministic observation
of that input. Only the emitted value has to follow the claimed orbit. -/
theorem geometric_kernel_image {α ι : Type} (v : OrbitView α) (x : ℕ → ℝ) (p q : ℝ)
    (hp : 0 ≤ p) (hq : 0 ≤ q)
    {f : (ι → Option (D α)) → Option (ι → Option (D α))}
    {start : ι} {step : ι → ι} {point : ι → α}
    (row : ∀ k, f k = some fun y => addValue (some (p •ᵐ δᵐ (point y)))
      (scaleValue (some q) (k (step y))))
    (initial : v.embed (point start) = x 0)
    (move : ∀ i y, v.embed (point y) = x i → v.embed (point (step y)) = x (i+1)) :
    GeometricImage ((functionValue (some f)).bind (· start)) v x p q := by
  have exactOn : ∀ i, v.embed (point (step^[i] start)) = x i := by
    intro i
    induction i with
    | zero => exact initial
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      exact move i _ ih
  have decode (i : ℕ) : v.read (x i) = point (step^[i] start) := by
    rw [← exactOn i, v.recover]
  constructor
  · simp_rw [decode]
    exact geometric_kernel step point start hp hq row
  · intro i
    rw [decode]
    exact exactOn i

variable {α : Type} {v : OrbitView α} {d : Option (D α)} {x : ℕ → ℝ} {p q : ℝ}

theorem GeometricImage.conditioned (h : GeometricImage d v x p q)
    (hp : 0 < p) (hq : 0 ≤ q) (contract : q < 1) {out : ℕ → D α}
    (row : ∀ i, ((1-q) * q^i) •ᵐ δᵐ (v.read (x i)) = out i) :
    Normalized d (seriesD out) :=
  geometric_conditioned h.law hp hq contract row

theorem GeometricImage.raw (h : GeometricImage d v x p q) {out : ℕ → D α}
    (row : ∀ i, (p * q^i) •ᵐ δᵐ (v.read (x i)) = out i) :
    TotalEq d (seriesD out) :=
  geometric_raw h.law row

theorem GeometricImage.line_mean (a k : ℝ)
    (h : GeometricImage d v (fun i => a + k*i) p q)
    (hp : 0 < p) (hq : 0 ≤ q) (contract : q < 1) {value : ℝ}
    (computed : a + k*q/(1-q) = value) : ConditionalMean d v.embed value :=
  geometric_mean h.law hp hq contract a k h.exactOn computed

/-- Convergence of the score requires a second contraction, independent
of convergence of the mass. Negative multipliers are allowed. -/
theorem geometric_power_mean {d : Option (D α)} {p q : ℝ} {x : ℕ → α}
    (law : TotalEq d (seriesD fun i => (p * q^i) •ᵐ δᵐ (x i)))
    (hp : 0 < p) (hq : 0 ≤ q) (contract : q < 1) (a k t : ℝ)
    (finite : |q*t| < 1)
    {score : α → ℝ} {value : ℝ} (row : ∀ i, score (x i) = a + k*t^i)
    (computed : a + (1-q)*k/(1-q*t) = value) : ConditionalMean d score value := by
  apply (geometric_normalize law hp hq contract).mean
  have normLt : ‖q‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_nonneg hq]
  have hm : ‖q*t‖ < 1 := by rwa [Real.norm_eq_abs]
  have series := ((hasSum_geometric_of_norm_lt_one normLt).mul_left ((1-q)*a)).add
    ((hasSum_geometric_of_norm_lt_one hm).mul_left ((1-q)*k))
  change probe _ _ = _
  rw [seriesD, probe_nat_sum]
  have gap := sub_pos.mpr contract
  have h : 0 < 1-q*t := sub_pos.mpr (lt_of_le_of_lt (le_abs_self _) finite)
  rw [← computed, show a + (1-q)*k/(1-q*t) =
    (1-q)*a*(1-q)⁻¹ + (1-q)*k*(1-q*t)⁻¹ by field_simp]
  refine Summation.of_hasSum _ _ _ _ ?_ series.summable.norm series
  intro i
  change some ((1-q)*q^i * score (x i)) = some ((1-q)*a*q^i + (1-q)*k*(q*t)^i)
  rw [row, mul_pow]
  congr 1
  ring

theorem GeometricImage.power_mean (a k t : ℝ)
    (h : GeometricImage d v (fun i => a + k*t^i) p q)
    (hp : 0 < p) (hq : 0 ≤ q) (contract : q < 1)
    (finite : |q*t| < 1) {value : ℝ}
    (computed : a + (1-q)*k/(1-q*t) = value) : ConditionalMean d v.embed value :=
  geometric_power_mean h.law hp hq contract a k t finite h.exactOn computed

#qsym_check_axioms geometric_image
#qsym_check_axioms geometric_kernel_image
#qsym_check_axioms geometric_power_mean

theorem bind_point (x : α) (g : α → Option (D β)) :
    bindValue (some (.dirac x)) (some g) = g x := rfl
theorem real_bind_point (x : α) (g : α → Option (D ℝ)) :
    GraphFibre.realBindValue (some (.dirac x)) (some g) = g x := by
  exact GraphFibre.realBind_diracValue (some x) (some g)

macro "qsym_transport_image" : tactic => `(tactic| (
  repeat' first | exact transport_return | apply transport_real_bind | apply transport_bind
))

macro "qsym_image_step" : tactic => `(tactic| (
  intro i y hy
  simp only [real_bind_point, bind_point, Function1.apply, Function2.apply, Functions.castQR,
    Functions.castZQ, Functions.castNZ, Value.mul, Value.add, Functions.addN, Functions.mulN,
    Functions.addZ, Functions.mulZ, Option.map_some, Option.some_bind, if_true, diracValue]
  refine ⟨_, rfl, ?_⟩
  norm_num [OrbitView.real, OrbitView.nat, OrbitView.int, pow_succ] at hy ⊢
  first | rw [hy] <;> ring | ring
))

macro "qsym_orbit_law " mode:ident v:term:arg x:term:arg p:term:arg q:term:arg t:term:arg : term =>
  if mode.getId == `qsym_forward_law then
    `(geometric_kernel_image $v $x $p $q (by norm_num) (by norm_num) (by
      intro k
      norm_num [Function1.apply, Function2.apply, Functions.castQR, Functions.castZQ,
        Functions.castNZ, Functions.addN, Functions.mulN, Functions.addZ, Functions.mulZ,
        Value.add, Value.mul, scaleValue]
      try rfl)
      (by norm_num [OrbitView.real, OrbitView.nat, OrbitView.int])
      (by
        intro i y hy
        norm_num [OrbitView.real, OrbitView.nat, OrbitView.int, pow_succ] at hy ⊢
        first
        | linear_combination ($t : ℝ) * hy
        | rw [hy] <;> norm_num <;> ring))
  else
    `(geometric_image $v $x $p $q (by norm_num) (by norm_num) (by
      intro d
      norm_num [Function1.apply, Functions.castQR, Functions.castZQ, Functions.castNZ, scaleValue]
      try rfl) (by qsym_transport_image)
      (by norm_num [OrbitView.real, OrbitView.nat, OrbitView.int]) (by qsym_image_step))

macro "qsym_image_checked " h:term:arg : tactic => `(tactic| (
  first
  | refine GeometricImage.conditioned $h (by norm_num) (by norm_num) (by norm_num) ?_
  | refine GeometricImage.raw $h ?_
  intro i
  norm_num [OrbitView.real, OrbitView.nat, OrbitView.int, pow_succ] <;>
    (try apply And.intro) <;> ring
))

macro "qsym_orbit_eval " mode:ident : tactic => do
  let input ← if mode.getId == `qsym_forward_law then
    `(tactic| norm_num [Function1.apply, Functions.castQR, Functions.castZQ, Functions.castNZ])
  else `(tactic| skip)
  `(tactic| (
    qsym_uniform_eval
    try simp only [eval_addN, eval_mulN, eval_addZ, eval_mulZ, Binding.Expr.eval, Binding.Env.cons]
    $input:tactic
  ))

macro "qsym_geometric_power " mode:ident v:term:arg p:term:arg q:term:arg a:term:arg k:term:arg t:term:arg : tactic => `(tactic| (
  qsym_orbit_eval $mode
  first
  | qsym_image_checked (qsym_orbit_law $mode $v (fun i : ℕ => ($a : ℝ)+$k*$t^i) $p $q $t)
  | exact GeometricImage.power_mean $a $k $t
      (qsym_orbit_law $mode $v (fun i : ℕ => ($a : ℝ)+$k*$t^i) $p $q $t)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num [abs_lt]) (by norm_num)
))

macro "qsym_geometric_line " mode:ident v:term:arg p:term:arg q:term:arg a:term:arg k:term:arg : tactic => `(tactic| (
  qsym_orbit_eval $mode
  first
  | qsym_image_checked (qsym_orbit_law $mode $v (fun i : ℕ => ($a : ℝ)+$k*i) $p $q (1))
  | exact GeometricImage.line_mean $a $k
      (qsym_orbit_law $mode $v (fun i : ℕ => ($a : ℝ)+$k*i) $p $q (1))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
))

end QSym.Distribution
