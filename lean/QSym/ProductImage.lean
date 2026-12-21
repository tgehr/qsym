import QSym.UniformMellin
import QSym.LogPowerCDF
import QSym.BoundedImage
import QSym.Projected

/-! Independent products. Each multiplicative draw acts on one coordinate.
The two actions commute on bounded measurable tests, even for interleaved
sources. The scalar model handles nested draws before their coordinate is
chosen. A restriction contributes both a new endpoint and its surviving mass. -/
noncomputable section
namespace QSym.Distribution.Uniform.Mellin.Joint
open MeasureTheory Set

abbrev Pair := ℝ × ℝ
abbrev Row := Fin 2 → ℝ

def Good (g : Pair → ℝ) := Measurable g ∧ ∃ C, ∀ x, ‖g x‖ ≤ C

def move (b : Bool) (p : Pair) (x : ℝ) : Pair :=
  if b then (p.1*x,p.2) else (p.1,p.2*x)

def step (b : Bool) (g : Pair → ℝ) (p : Pair) :=
  ∫ x, Uniform.pdf 0 1 x * g (move b p x)

theorem Good.line {g : Pair → ℝ} (h : Good g) (b : Bool) (p : Pair) :
    Bounded (fun x => g (move b p x)) := by
  obtain ⟨hm,C,hC⟩ := h
  exact ⟨hm.comp (show Measurable (move b p) by unfold move; cases b <;> simp <;> fun_prop),
    C,fun _ => hC _⟩

theorem Good.step {g : Pair → ℝ} (h : Good g) (b : Bool) : Good (Joint.step b g) := by
  let k (p : Pair) (x : ℝ) := Uniform.pdf 0 1 x * g (move b p x)
  have hi (p : Pair) : Integrable (k p) := (h.line b p).pair (Uniform.integrable _ _)
  have hk : Measurable (Function.uncurry k) := by
    apply ((Uniform.measurable 0 1).comp measurable_snd).mul
    apply h.1.comp
    cases b <;> simp [move] <;> fun_prop
  obtain ⟨C,hC⟩ := h.2
  refine ⟨hk.stronglyMeasurable.integral_prod_right.measurable,
    ∫ x, ‖Uniform.pdf 0 1 x‖ * C, fun p => ?_⟩
  refine (norm_integral_le_integral_norm (k p)).trans (integral_mono (hi p).norm
    ((Uniform.integrable 0 1).norm.mul_const C) (fun x => ?_))
  simp only [k,norm_mul]
  exact mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _)

theorem Good.iter {g : Pair → ℝ} (h : Good g) (b : Bool) (n : ℕ) : Good ((Joint.step b)^[n] g) := by
  induction n with
  | zero => exact h
  | succ n ih => rw [Function.iterate_succ_apply']; exact ih.step b

theorem commute {g : Pair → ℝ} (h : Good g) :
    step false (step true g) = step true (step false g) := by
  funext p
  let k (x y : ℝ) := Uniform.pdf 0 1 x * Uniform.pdf 0 1 y * g (p.1*y,p.2*x)
  have hi : Integrable (Function.uncurry k) (volume.prod volume) := by
    have hu := Uniform.integrable 0 1
    have hm : Measurable (fun v : Pair => g (p.1*v.2,p.2*v.1)) := h.1.comp (by fun_prop)
    obtain ⟨C,hC⟩ := h.2
    exact ((hu.mul_prod hu).bdd_mul hm.aestronglyMeasurable ⟨C, fun _ => hC _⟩).congr
      (Filter.Eventually.of_forall fun _ => mul_comm _ _)
  have e := integral_integral_swap (f := k) hi
  simp only [k,mul_assoc,integral_const_mul] at e
  simp only [step, move, Bool.false_eq_true, if_false, if_true]
  rw [e]
  simp_rw [← integral_const_mul, mul_left_comm]

theorem commute_iter {g : Pair → ℝ} (h : Good g) (n : ℕ) :
    step false ((step true)^[n] g) = (step true)^[n] (step false g) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply' (step true),
      commute (h.iter _ _), ih]

def run (n m : ℕ) (g : Pair → ℝ) := (step true)^[n] ((step false)^[m] g)

theorem axis (b : Bool) (n l m : ℕ) {g : Pair → ℝ} (h : Good g) :
    (step b)^[n] (run l m g) = run (if b then n+l else l) (if b then m else n+m) g := by
  cases b
  · induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih]
      simp only [run, Bool.false_eq_true, if_false, Nat.succ_add]
      rw [commute_iter (h.iter _ _) l, Function.iterate_succ_apply' (step false)]
  · simp [run,Function.iterate_add_apply]

theorem line_iter (b : Bool) (n : ℕ) (p : Pair) (s : ℝ) (g : Pair → ℝ) :
    average^[n] (fun x => g (move b p x)) s = (step b)^[n] g (move b p s) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',average,step]
    simp_rw [ih]
    cases b <;> simp only [move,Bool.false_eq_true,if_false,if_true,mul_assoc]

def Weighted (d : Option (D ℝ)) (n : ℕ) (s : ℝ) (w : ℝ → ℝ) (e : ℝ) :=
  ∀ f, Bounded f → (d.bind fun a => integrate a (fun x => some (w x*f x))) =
    some (e * average^[n] f s)

theorem full {d n s} (h : Model d n s) : Weighted d n s (fun _ => 1) 1 := by
  intro f hf
  simpa only [one_mul] using h f (.inl hf)

theorem clip (a s e : ℝ) (u : Set ℝ) {w : ℝ → Option ℝ}
    (ha : 0 < a) (hs : 0 < s) (he : e=s/a) (hu : MeasurableSet u)
    (hit : ∀ x : ℝ, x ≠ s → (x ∈ Icc 0 a ∧ x ∈ u ↔ x ∈ Icc 0 s))
    (hw : ∀ x, w x = some (Uniform.pdf 0 a x)) :
    Weighted (weightValue (some w) lebesgueValue) 1 s (u.indicator (fun _ => 1)) e := by
  intro f hf
  rw [Convolution.weight_law hw]
  let k := fun x => Uniform.pdf 0 a x * (u.indicator (fun _ => (1:ℝ)) x * f x)
  have hk : Integrable k := by
    simpa only [k,← indicator_mul_left,one_mul] using
      (show Integrable (fun x => Uniform.pdf 0 a x * (u.indicator f x)) from
        (show Bounded (u.indicator f) from by
          obtain ⟨hm,C,hC⟩ := hf
          refine ⟨hm.indicator hu,C,fun x => ?_⟩
          by_cases hx : x ∈ u
          · simpa [hx] using hC x
          · simpa [hx] using (norm_nonneg (f x)).trans (hC x)).pair (Uniform.integrable _ _))
  change partialIntegral volume (fun x => some (k x)) = some (e * average f s)
  rw [Convolution.partial_of_integrable hk,average, Uniform.pairing zero_le_one,
      intervalIntegral.integral_comp_mul_left f hs.ne', smul_eq_mul]
  have eq : k =ᵐ[volume] fun x => (Icc 0 s).indicator (fun z => a⁻¹ * f z) x := by
    filter_upwards [show ∀ᵐ x : ℝ, x ≠ s from by simp [ae_iff]] with x hx
    have := hit x hx
    by_cases h₁ : x ∈ Icc 0 a <;> by_cases h₂ : x ∈ u <;>
      simp only [k,Uniform.pdf,indicator,← this,h₁,h₂,sub_zero] <;> simp
  rw [integral_congr_ae eq,integral_indicator measurableSet_Icc,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hs.le,
    intervalIntegral.integral_const_mul,he]
  congr 1
  field_simp

  ring

def row (p : Pair) : Row := ![p.1,p.2]

def Acts {α : Type} (v : Pair → α) (d : Option (D α)) (l m : ℕ) (p : Pair) (c : ℝ) :=
  ∀ f : α → ℝ, Good (f ∘ v) →
    (d.bind fun a => integrate a (fun x => some (f x))) =
      some (c * run l m (f ∘ v) p)

theorem pull {f : Row → ℝ} (hf : Measurable f) (hb : ∃ C, ∀ x, ‖f x‖ ≤ C) :
    Good (f ∘ row) := by
  obtain ⟨C,hC⟩ := hb
  refine ⟨hf.comp ?_, C,fun _ => hC _⟩
  apply measurable_pi_lambda
  intro i
  fin_cases i
  · exact measurable_fst
  · exact measurable_snd

theorem const_mul (n : ℕ) (c : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    average^[n] (fun y => c*f y) x = c*average^[n] f x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',average,average,← integral_const_mul]
    simp_rw [ih,mul_left_comm c]

theorem act {α : Type} {v : Pair → α} (b : Bool) (n l m : ℕ) (s : ℝ) (p : Pair) (w : ℝ → ℝ) (e : ℝ)
    {d : Option (D ℝ)} {k : ℝ → Option (D α)} {t : Pair} {c : ℝ}
    (hs : move b p s = t) (he : e ≠ 0) (hd : Weighted d n s w e)
    (hk : ∀ x, Acts v (k x) l m (move b p x) (w x * (c/e))) :
    Acts v (bindValue d (some k)) (if b then n+l else l) (if b then m else n+m) t c := by
  subst t
  intro f hg
  let g := f ∘ v
  let u := fun x => run l m g (move b p x)
  have hu : Bounded u := ((hg.iter false m).iter true l).line b p
  have hw : Bounded (fun x => c/e*u x) := by
    obtain ⟨hm,C,hC⟩ := hu
    refine ⟨measurable_const.mul hm,‖c/e‖*C,fun x => ?_⟩
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hC x) (norm_nonneg _)
  have h := hd _ hw
  rw [const_mul, show e * (c/e * average^[n] u s) = c * average^[n] u s by field_simp] at h
  unfold u at h
  rw [line_iter,axis b n l m hg] at h
  refine Eq.trans ?_ h
  cases d with
  | none => rfl
  | some d =>
    rw [show bindValue (some d) (some k) = Distribution.bind d k from rfl,integrate_bind]
    simp_rw [fun x => hk x f hg,mul_assoc]
    rfl

theorem scalar {v : Pair → ℝ} {d : Option (D ℝ)} {k : ℝ → Option (D ℝ)} {l m p c}
    (h : Acts v (bindValue d (some k)) l m p c) :
    Acts v (GraphFibre.realBindValue d (some k)) l m p c := by
  intro f hf
  rw [GraphFibre.realBind_total]
  exact h f hf

def law (l m : ℕ) (p : Pair) : Option (D Row) :=
  bindValue (Convolution.law (density l p.1)) (some fun x =>
    bindValue (Convolution.law (density m p.2)) (some fun y => some (.dirac (row (x,y)))))

theorem pdf_weight (n : ℕ) (s : ℝ) (hs : s ≠ 0) :
    Weighted (Convolution.law (density n s)) (n+1) s (fun _ => 1) 1 := by
  intro f hf
  simpa only [one_mul] using transport (n:=n) hs hf

theorem law_acts (l m : ℕ) (p : Pair) (ha : p.1 ≠ 0) (hb : p.2 ≠ 0) :
    Acts row (law l m p) (l+1) (m+1) p 1 := by
  apply act true (l+1) 0 (m+1) p.1 (1,p.2) _ 1 (by simp [move]) one_ne_zero (pdf_weight l _ ha)
  intro x
  apply act false (m+1) 0 0 p.2 (x,1) _ 1 (by simp [move]) one_ne_zero (pdf_weight m _ hb)
  intro y f _
  simp [move,run,integrate]

theorem mass {α : Type} {v : Pair → α} {d l m p c} (h : Acts v d l m p c) : massValue d = some c := by
  have one (b : Bool) : step b (fun _ => 1) = fun _ => 1 := by
    funext z
    rw [step,Uniform.pairing zero_le_one,intervalIntegral.integral_const]
    simp
  rw [massValue,h _ ⟨measurable_const,‖(1:ℝ)‖,fun _ => le_rfl⟩]
  simp only [run,Function.comp_def,Function.iterate_fixed (one _),mul_one]

theorem raw (l m : ℕ) (p : Pair) (c : ℝ) (ha : p.1 ≠ 0) (hb : p.2 ≠ 0)
    {d} (h : Acts row d (l+1) (m+1) p c) :
    ImageEq d (scaleValue (some c) (law l m p)) := by
  intro f hf hb'
  rw [h f (pull hf hb'), integrate_scaleValue,law_acts l m p ha hb f (pull hf hb')]
  simp [Value.mul]

def Normal (d g : Option (D Row)) :=
  ∃ c : ℝ, 0 < c ∧ massValue d = some c ∧ ImageEq (scaleValue (some c⁻¹) d) g

theorem normal (l m : ℕ) (p : Pair) (c : ℝ) (ha : p.1 ≠ 0) (hb : p.2 ≠ 0)
    (hc : 0 < c) {d} (h : Acts row d (l+1) (m+1) p c) : Normal d (law l m p) := by
  refine ⟨c,hc,mass h,?_⟩
  intro f hf hb'
  rw [integrate_scaleValue,h f (pull hf hb'),law_acts l m p ha hb f (pull hf hb')]
  simp [Value.mul,hc.ne']


/-- A uniform summand turns a CDF into a finite difference. The product
may be scaled, reflected, or exponentiated before that sum. No density of
the transformed product is needed. -/
def cut (n : ℕ) (t : ℝ) :=
  if 0 < t then if t < 1 then cdf n t else 1 else 0

theorem pdf_one (n : ℕ) : (∫ x, pdf n x) = 1 := by
  have h := average_pdf n (f:=fun _ => 1) ⟨measurable_const,‖(1:ℝ)‖,fun _ => le_rfl⟩
  have eq : average (fun _ => 1) = fun _ => 1 := by
    funext t
    rw [average,Uniform.pairing zero_le_one,intervalIntegral.integral_const]
    simp
  simpa only [Function.iterate_fixed eq,mul_one] using h.symm

theorem head (n : ℕ) (t : ℝ) :
    (∫ x, if x ≤ t then pdf n x else 0) = cut n t := by
  by_cases ht : 0 < t
  · by_cases hu : t < 1
    · have h : Integrable (fun x => pdf n x * (if t < x then (1:ℝ) else 0)) := by
        simpa [Set.indicator] using (integrable n).indicator (measurableSet_Ioi (a:=t))
      have eq (x : ℝ) : (if x ≤ t then pdf n x else 0) =
          pdf n x - pdf n x * (if t < x then (1:ℝ) else 0) := by
        rcases le_or_gt x t with a|a
        · simp [a,not_lt.mpr a]
        · simp [a,not_le.mpr a]
      simp_rw [eq]
      rw [integral_sub (integrable n) h,pdf_one,tail n ht hu.le]
      simp [cut,ht,hu]
    · have eq (x : ℝ) : (if x ≤ t then pdf n x else 0) = pdf n x := by
        split
        · rfl
        · rename_i hx
          simp [pdf,not_le.mpr ((le_of_not_gt hu).trans_lt (not_le.mp hx))]
      simp_rw [eq]
      simp [pdf_one,cut,ht,hu]
  · have eq (x : ℝ) : (if x ≤ t then pdf n x else 0) = 0 := by
      split
      · rename_i hx
        simp [pdf,not_lt.mpr (hx.trans (le_of_not_gt ht))]
      · rfl
    simp [eq,cut,ht]

def transform (e : Bool) (x : ℝ) := if e then Real.exp x else x

def lower (n : ℕ) (e : Bool) (s z : ℝ) :=
  if e = true ∧ z ≤ 0 then 0 else
    let d := cut n ((if e then Real.log z else z)/s)
    if 0 < s then d else 1-d

theorem lower_eq (n : ℕ) (e : Bool) {s : ℝ} (hs : s ≠ 0) (z : ℝ) :
    (∫ x, if transform e (s*x) ≤ z then pdf n x else 0) = lower n e s z := by
  unfold lower
  split
  · rename_i h
    have h' (x : ℝ) : ¬ transform e (s*x) ≤ z := by
      simp [transform,h.1,h.2.trans_lt (Real.exp_pos _)]
    simp [h']
  rename_i h
  let t := if e then Real.log z else z
  have eq (x : ℝ) : transform e (s*x) ≤ z ↔ s*x ≤ t := by
    cases e
    · rfl
    · exact (Real.le_log_iff_exp_le (not_le.mp fun hz => h ⟨rfl,hz⟩)).symm
  simp_rw [eq]
  rcases lt_or_gt_of_ne hs with a|a
  · have hi : Integrable (fun x => if x ≤ t/s then pdf n x else 0) := by
      simpa [Set.indicator] using (integrable n).indicator (measurableSet_Iic (a:=t/s))
    simp only [not_lt.mpr a.le,if_false]
    change _ = 1 - cut n (t/s)
    rw [← head,← pdf_one n,← integral_sub (integrable n) hi]
    apply integral_congr_ae
    filter_upwards [show ∀ᵐ x : ℝ, x ≠ t/s from by simp [ae_iff]] with x hx
    simp only [mul_comm s,← div_le_iff_of_neg a]
    rcases lt_or_gt_of_ne hx with b|b <;> simp [b.le,not_le.mpr b]
  · simp only [a,if_true]
    change _ = cut n (t/s)
    rw [← head]
    simp_rw [le_div_iff₀ a,mul_comm s]

def shifted (n : ℕ) (e : Bool) (s a b z : ℝ) :=
  (lower n e s (z-a) - lower n e s (z-b)) * (b-a)⁻¹

theorem window (n : ℕ) (e : Bool) {s a b : ℝ} (hs : s ≠ 0) (hab : a < b) (z : ℝ) :
    (∫ x, pdf n x * Uniform.pdf a b (z-transform e (s*x))) = shifted n e s a b z := by
  let u := fun x => transform e (s*x)
  have hm : Measurable u := by cases e <;> simp [u,transform] <;> fun_prop
  have hi (r : ℝ) : Integrable (fun x => if u x ≤ r then pdf n x else 0) := by
    exact (integrable n).indicator (measurableSet_le hm measurable_const)
  unfold shifted
  rw [← lower_eq n e hs, ← lower_eq n e hs, ← integral_sub (hi _) (hi _), ← integral_mul_const]
  apply integral_congr_ae
  let v := if e then Real.log (z-b) else z-b
  filter_upwards [show ∀ᵐ x : ℝ, x ≠ v/s from by simp [ae_iff]] with x hx
  have hn : u x ≠ z-b := by
    intro bad
    apply hx
    rw [eq_div_iff hs,mul_comm]
    change s*x = v
    unfold v
    rw [← bad]
    cases e <;> simp [u,transform]
  change pdf n x * Uniform.pdf a b (z-u x) =
    ((if u x ≤ z-a then pdf n x else 0) - (if u x ≤ z-b then pdf n x else 0)) * _
  simp only [Uniform.pdf,indicator,mem_Icc]
  have inside : (a ≤ z-u x ∧ z-u x ≤ b) ↔ (u x ≤ z-a ∧ ¬ u x ≤ z-b) := by
    constructor <;> intro h <;> constructor <;> linarith (config := {splitNe := true})
  by_cases h₁ : u x ≤ z-a
  · by_cases h₂ : u x ≤ z-b <;> simp only [inside,h₁,h₂] <;> simp
  · have h₂ : ¬ u x ≤ z-b := by linarith
    simp only [inside,h₁,h₂]
    simp

def sum (e : Bool) (d : ℝ) (p : Pair) := transform e p.1 + (p.2 + d)

theorem inner (e : Bool) (d x : ℝ) {w a b : ℝ}
    (hw : (0 < w ∧ a=d ∧ b=w+d) ∨ (w < 0 ∧ a=w+d ∧ b=d))
    (f : ℝ → ℝ) :
    step false (f ∘ sum e d) (x,w) =
    ∫ z, Uniform.pdf a b (z-transform e x) * f z := by
  rw [← integral_add_left_eq_self (fun z => Uniform.pdf a b (z-transform e x) * f z) (transform e x)]
  simp only [add_sub_cancel_left]
  let g := fun y => f (transform e x+y)
  change (∫ y, Uniform.pdf 0 1 y * g (w*y+d)) = ∫ y, Uniform.pdf a b y * g y
  have hab : a ≤ b := by rcases hw with h|h <;> linarith
  have ne : w ≠ 0 := by rcases hw with h|h <;> linarith
  rw [Uniform.pairing zero_le_one,Uniform.pairing hab,
    intervalIntegral.integral_comp_mul_add g ne d,smul_eq_mul]
  rcases hw with ⟨h,rfl,rfl⟩|⟨h,rfl,rfl⟩
  · simp
  · simp [intervalIntegral.integral_symm (w+b) b]

theorem outer (n : ℕ) (s w : ℝ) {g : Pair → ℝ} (h : Good g) :
    run (n+1) 1 g (s,w) = ∫ x, pdf n x * step false g (s*x,w) := by
  let k := fun x => step false g (move true (1,w) (s*x))
  have hk : Bounded k := ((h.step false).line true (1,w)).scale s
  have eq := average_pdf n hk
  unfold k at eq
  rw [scale_iterate (fun y => step false g (move true (1,w) y)) (n+1) s 1, line_iter] at eq
  simpa [run,move] using eq

theorem evaluate (n : ℕ) (e : Bool) (d : ℝ) {s w a b : ℝ} (hs : s ≠ 0)
    (hw : (0 < w ∧ a=d ∧ b=w+d) ∨ (w < 0 ∧ a=w+d ∧ b=d))
    {f : ℝ → ℝ} (hf : Bounded f) :
    ((Convolution.law (shifted n e s a b)).bind fun r => integrate r (fun z => some (f z))) =
    some (run (n+1) 1 (f ∘ sum e d) (s,w)) := by
  let k (x z : ℝ) := pdf n x * Uniform.pdf a b (z-transform e (s*x))
  have hm : Measurable (Function.uncurry k) := by
    apply ((measurable n).comp measurable_fst).mul
    apply (Uniform.measurable a b).comp
    cases e <;> simp [transform] <;> fun_prop
  have hk : Integrable (Function.uncurry k) (volume.prod volume) := by
    refine (integrable_prod_iff hm.aestronglyMeasurable).mpr ⟨?_, ?_⟩
    · exact Filter.Eventually.of_forall fun x =>
        ((Uniform.integrable a b).comp_sub_right (transform e (s*x))).const_mul (pdf n x)
    · refine ((integrable n).norm.mul_const (∫ z, ‖Uniform.pdf a b z‖)).congr
        (Filter.Eventually.of_forall fun x => ?_)
      simp only [Function.uncurry,k,norm_mul,integral_const_mul]
      rw [integral_sub_right_eq_self (fun z => ‖Uniform.pdf a b z‖)]
  have hab : a < b := by rcases hw with h|h <;> linarith
  have hi : Integrable (shifted n e s a b) := hk.integral_prod_right.congr
    (Filter.Eventually.of_forall (window n e hs hab))
  let u (x z : ℝ) := k x z * f z
  have hu : Integrable (Function.uncurry u) (volume.prod volume) := by
    obtain ⟨C,hC⟩ := hf.2
    exact (hk.bdd_mul (hf.1.comp measurable_snd).aestronglyMeasurable
      ⟨C,fun x => hC x.2⟩).congr (Filter.Eventually.of_forall fun _ => mul_comm _ _)
  have hg : Good (f ∘ sum e d) := by
    obtain ⟨C,hC⟩ := hf.2
    refine ⟨hf.1.comp ?_,C,fun _ => hC _⟩
    unfold sum; cases e <;> simp [transform] <;> fun_prop
  change partialIntegral volume (fun z => some (shifted n e s a b z * f z)) = _
  rw [Convolution.partial_of_integrable (hf.pair hi),outer n s w hg]
  have eq := integral_integral_swap (f:=u) hu
  simp only [u,k,integral_mul_const,window n e hs hab] at eq
  rw [← eq]
  simp_rw [inner e d _ hw,mul_assoc,integral_const_mul]


theorem sum_good {e d} {f : ℝ → ℝ} (hf : Bounded f) : Good (f ∘ sum e d) := by
  obtain ⟨hm,C,hC⟩ := hf
  refine ⟨hm.comp ?_,C,fun _ => hC _⟩
  unfold sum; cases e <;> simp [transform] <;> fun_prop

theorem shift_raw (n : ℕ) (e : Bool) (s a b w d c : ℝ) (hs : s ≠ 0)
    (hw : (0 < w ∧ a=d ∧ b=w+d) ∨ (w < 0 ∧ a=w+d ∧ b=d)) {r}
    (h : Acts (sum e d) r (n+1) 1 (s,w) c) :
    BoundedEq r (scaleValue (some c) (Convolution.law (shifted n e s a b))) := by
  intro f hf hb
  rw [h f (sum_good ⟨hf,hb⟩),integrate_scaleValue,evaluate n e d hs hw ⟨hf,hb⟩]
  rfl

theorem shift_normal (n : ℕ) (e : Bool) (s a b w d c : ℝ) (hs : s ≠ 0)
    (hw : (0 < w ∧ a=d ∧ b=w+d) ∨ (w < 0 ∧ a=w+d ∧ b=d)) (hc : 0 < c) {r}
    (h : Acts (sum e d) r (n+1) 1 (s,w) c) :
    BoundedNormalized r (Convolution.law (shifted n e s a b)) := by
  refine ⟨c,hc,mass h,?_⟩
  intro f hf hb
  rw [integrate_scaleValue,h f (sum_good ⟨hf,hb⟩),evaluate n e d hs hw ⟨hf,hb⟩]
  simp [Value.mul,hc.ne']

#qsym_check_axioms shift_raw
#qsym_check_axioms shift_normal
#qsym_check_axioms scalar

macro "qsym_products_shift " n:term:max e:term:max s:term:max a:term:max b:term:max w:term:max
    d:term:max c:term:max : tactic => `(tactic| (
  qsym_uniform_eval
  first
  | apply shift_normal $n $e $s $a $b $w $d $c (by norm_num) (by norm_num) (by norm_num)
  | apply shift_raw $n $e $s $a $b $w $d $c (by norm_num) (by norm_num)
))

macro "qsym_products_scalar" : tactic => `(tactic| (
  intro f _
  norm_num [Binding.conditionalValue, Functions.castQR, Functions.castNZ, Functions.castZQ,
    Function1.apply, Functions.expR, Value.lt, Value.le, Value.and, Value.add, Value.mul,
    Set.indicator, zeroValue, integrate, diracValue,run,move,sum,transform]
  try split_ifs
  all_goals first
    | rfl
    | exfalso
      try simp only [not_and_or, not_le, not_lt] at *
      repeat' first | cases ‹_ ∨ _› | cases ‹_ ∧ _›
      all_goals linarith (config := {splitNe := true})
    | norm_num [zeroValue, integrate, Value.mul, diracValue]
      all_goals first | rfl | congr 1 <;> ring_nf
))

#qsym_check_axioms act
#qsym_check_axioms clip
#qsym_check_axioms full
#qsym_check_axioms raw
#qsym_check_axioms normal

macro "qsym_products_normal " l:term:max m:term:max p:term:max c:term:max : tactic => `(tactic| (
  qsym_project_eval
  apply normal $l $m $p $c (by norm_num) (by norm_num) (by norm_num)
))

macro "qsym_products_raw " l:term:max m:term:max p:term:max c:term:max : tactic => `(tactic| (
  qsym_project_eval
  apply raw $l $m $p $c (by norm_num) (by norm_num)
))

macro "qsym_products_act " x:ident b:term:max n:term:max l:term:max m:term:max s:term:max p:term:max :
    tactic => `(tactic| (
  try apply scalar
  apply act $b $n $l $m $s $p (fun _ => 1) 1
  · apply Prod.ext <;> norm_num [move] <;> ring
  · exact one_ne_zero
  apply full
  rotate_left
  intro $x:ident
  rotate_right
))

macro "qsym_products_clip " x:ident b:term:max l:term:max m:term:max a:term:max s:term:max p:term:max
    u:term:max e:term:max : tactic => `(tactic| (
  try apply scalar
  apply act $b 1 $l $m $s $p (Set.indicator $u (fun _ => 1)) $e
  · apply Prod.ext <;> norm_num [move] <;> ring
  · norm_num
  · apply clip $a $s $e $u (by norm_num) (by norm_num) (by norm_num) (by measurability)
    · intro y hy
      simp only [Set.mem_Icc,Set.mem_Iic,Set.mem_Iio]
      constructor <;> intro <;> repeat' apply And.intro
      all_goals linarith (config := {splitNe := true})
    · qsym_uniform_weight 0 $a
  intro $x:ident
))

macro "qsym_products_point" : tactic => `(tactic| (
  intro f _
  norm_num [Tensor.consValue, Tensor.nilValue, Binding.conditionalValue, Functions.castQR,
    Functions.castNZ, Functions.castZQ, Function1.apply, Value.lt, Value.le, Value.and, Value.add, Value.mul,
    Set.indicator, zeroValue, integrate, diracValue,run,row,move]
  try split_ifs
  all_goals first
    | rfl
    | exfalso
      try simp only [not_and_or, not_le, not_lt] at *
      repeat' first | cases ‹_ ∨ _› | cases ‹_ ∧ _›
      all_goals linarith (config := {splitNe := true})
    | norm_num [zeroValue, integrate, Value.mul, diracValue]
      all_goals first
        | rfl
        | congr 2 <;> funext i <;> fin_cases i <;> norm_num <;> first | rfl | (ring_nf <;> rfl)
))

end QSym.Distribution.Uniform.Mellin.Joint
