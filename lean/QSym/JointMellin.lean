import QSym.IntervalProduct
import QSym.NormalData

/-! A product in one coordinate can be assembled from interleaved draws.
The only exchange of integrations is on a bounded, measurable terminal
probe. The inputs of each bind retain their original evaluation order. -/
noncomputable section
namespace QSym.Distribution.Uniform.Mellin.Joint
open MeasureTheory

abbrev V := Fin 2 → ℝ

private def Good (f : ℝ → ℝ → ℝ) :=
  Measurable (Function.uncurry f) ∧ ∃ C, ∀ x y, ‖f x y‖ ≤ C

private theorem Good.flip {f} (h : Good f) : Good (fun y x => f x y) := by
  obtain ⟨m,C,b⟩ := h
  exact ⟨m.comp measurable_swap,C,fun _ _ => b _ _⟩

private theorem Good.row {f} (h : Good f) (x : ℝ) : Bounded (f x) := by
  obtain ⟨m,C,b⟩ := h
  exact ⟨m.comp measurable_prodMk_left,C,b x⟩

private theorem bounded_iterate {f} (h : Bounded f) (n : ℕ) : Bounded (average^[n] f) := by
  induction n with
  | zero => exact h
  | succ n ih => rw [Function.iterate_succ_apply']; exact ih.average

private theorem evaluate {f} (h : Bounded f) (n : ℕ) (s : ℝ) :
    average^[n+1] f s = ∫ x, pdf n x * f (s*x) := by
  rw [←average_pdf n (h.scale s), scale_iterate, mul_one]

private theorem Good.column {f} (h : Good f) (n : ℕ) (s : ℝ) :
    Bounded (fun x => average^[n] (f x) s) := by
  cases n with
  | zero => exact h.flip.row s
  | succ n =>
    simp_rw [fun x => evaluate (h.row x) n s]
    let g (x y : ℝ) := pdf n y * f x (s*y)
    have mg : Measurable (Function.uncurry g) :=
      ((measurable n).comp measurable_snd).mul
        (h.1.comp (measurable_fst.prodMk (measurable_const.mul measurable_snd)))
    have hi (x : ℝ) : Integrable (g x) := ((h.row x).scale s).pair (integrable n)
    obtain ⟨_,C,b⟩ := h
    refine ⟨mg.stronglyMeasurable.integral_prod_right.measurable,
      ∫ y, ‖pdf n y‖ * C, fun x => ?_⟩
    refine (norm_integral_le_integral_norm (g x)).trans (integral_mono (hi x).norm
      ((integrable n).norm.mul_const C) fun y => ?_)
    simp only [g,norm_mul]
    exact mul_le_mul_of_nonneg_left (b _ _) (norm_nonneg _)

private def pair (f : ℝ → ℝ → ℝ) (n m : ℕ) (a b : ℝ) :=
  average^[n] (fun x => average^[m] (f x) b) a

private theorem swap {f} (h : Good f) (n m : ℕ) (a b : ℝ) :
    pair f n m a b = pair (fun y x => f x y) m n b a := by
  cases n with
  | zero => rfl
  | succ n =>
    cases m with
    | zero => rfl
    | succ m =>
      rw [pair, pair, evaluate (h.column _ _), evaluate (h.flip.column _ _)]
      simp_rw [fun x => evaluate (h.row x) m b, fun y => evaluate (h.flip.row y) n a]
      let g (x y : ℝ) := pdf n x * pdf m y * f (a*x) (b*y)
      have mg : Measurable (fun p : ℝ × ℝ => f (a*p.1) (b*p.2)) :=
        h.1.comp ((measurable_const.mul measurable_fst).prodMk (measurable_const.mul measurable_snd))
      obtain ⟨C,bound⟩ := h.2
      have hi : Integrable (Function.uncurry g) (volume.prod volume) :=
        (((integrable n).mul_prod (integrable m)).bdd_mul mg.aestronglyMeasurable
          ⟨C,fun _ => bound _ _⟩).congr (Filter.Eventually.of_forall fun _ => mul_comm _ _)
      have eq := integral_integral_swap (f := g) hi
      simp only [g,mul_assoc,integral_const_mul] at eq
      rw [eq]
      simp_rw [← integral_const_mul, mul_left_comm]

def Row (d : Option (D V)) (n m : ℕ) (a b w : ℝ) :=
  ∀ f : V → ℝ, Measurable f → (∃ C, ∀ z, ‖f z‖ ≤ C) →
    (d.bind fun u => integrate u (fun z => some (f z))) =
      some (w * pair (fun x y => f ![x,y]) n m a b)

theorem point (a b : ℝ) : Row (some (.dirac ![a,b])) 0 0 a b 1 := by
  intro f _ _
  rw [one_mul]
  rfl

private theorem vector {f : V → ℝ} (hf : Measurable f) (hb : ∃ C, ∀ z, ‖f z‖ ≤ C) :
    Good (fun x y => f ![x,y]) := by
  obtain ⟨C,hC⟩ := hb
  exact ⟨hf.comp (MeasurableEquiv.finTwoArrow (α := ℝ)).symm.measurable,C,fun x y => hC _⟩

private theorem testBind {α β : Type} (d : Option (D α)) (k : α → Option (D β))
    (f : β → Option ℝ) :
    ((bindValue d (some k)).bind fun u => integrate u f) =
      (d.bind fun u => integrate u fun x => (k x).bind fun v => integrate v f) := by
  cases d with
  | none => rfl
  | some d => exact integrate_bind d k f

/-- An observation of an individual draw. The weight stays inside the
strict test, including rows on which it is zero. -/
def Slice (d : Option (D ℝ)) (n : ℕ) (s t z : ℝ) (p : ℝ → ℝ) :=
  ∀ f, Bounded f → (d.bind fun u => integrate u fun x => some (p x * f (x+t))) =
    some (z * average^[n] f s)

theorem plain {d n s} (h : Model d n s) : Slice d n s 0 1 (fun _ => 1) := by
  intro f hf
  simp only [one_mul, add_zero]
  exact h f (Or.inl hf)

theorem shifted (a b t s : ℝ) (hab : a < b)
    (hs : (a+t = 0 ∧ b+t = s) ∨ (a+t = s ∧ b+t = 0)) :
    Slice (Convolution.law (Uniform.pdf a b)) 1 s t 1 (fun _ => 1) := by
  intro f hf
  have h := affine_average (c := 1) (d := t) hab one_ne_zero (Or.inl hf)
  simp only [one_mul] at h ⊢
  refine h.trans ?_
  have hn : s ≠ 0 := by rcases hs with h | h <;> linarith
  rcases hs with ⟨ha,hb⟩ | ⟨ha,hb⟩ <;>
    rw [ha,hb] <;> simp [mul_div_cancel_left₀ _ hn]

private theorem integrateSlice {d i s t z p} (h : Slice d i s t z p)
    (n : ℕ) (c w : ℝ) {f} (hf : Bounded f) :
    (d.bind fun u => integrate u fun x => some (p x * w * average^[n] f (c*(x+t)))) =
    some (z*w * average^[i+n] f (c*s)) := by
  have hw : Bounded (fun x => w * average^[n] f (c*x)) := by
    obtain ⟨m,C,hC⟩ := (bounded_iterate hf n).scale c
    refine ⟨measurable_const.mul m, ‖w‖*C, fun x => ?_⟩
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hC x) (norm_nonneg _)
  have eq (j : ℕ) (r : ℝ) :
      average^[j] (fun x => w * average^[n] f (c*x)) r = w * average^[j+n] f (c*r) := by
    induction j generalizing r with
    | zero => simp
    | succ j ih =>
      rw [Function.iterate_succ_apply', Nat.succ_add, Function.iterate_succ_apply',average,average]
      simp_rw [ih, mul_assoc, ← integral_const_mul]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun _ => mul_left_comm _ _ _
  simp only [mul_assoc]
  rw [h _ hw,eq]

theorem left (i n m : ℕ) (s t c b z w : ℝ) (p : ℝ → ℝ) {a v : ℝ}
    {d : Option (D ℝ)} {k : ℝ → Option (D V)}
    (ha : c*s = a) (hv : z*w = v)
    (hd : Slice d i s t z p)
    (hk : ∀ x, Row (k x) n m (c*(x+t)) b (p x*w)) :
    Row (bindValue d (some k)) (i+n) m a b v := by
  intro f hf hb
  subst a v
  rw [testBind]
  simp_rw [fun x => hk x f hf hb]
  exact integrateSlice hd n c w ((vector hf hb).column m b)

theorem right (i n m : ℕ) (s t c a z w : ℝ) (p : ℝ → ℝ) {b v : ℝ}
    {d : Option (D ℝ)} {k : ℝ → Option (D V)}
    (hb : c*s = b) (hv : z*w = v)
    (hd : Slice d i s t z p)
    (hk : ∀ x, Row (k x) n m a (c*(x+t)) (p x*w)) :
    Row (bindValue d (some k)) n (i+m) a b v := by
  intro f hf bound
  subst b v
  rw [testBind]
  simp_rw [fun x => hk x f hf bound, swap (vector hf bound)]
  exact integrateSlice hd m c w ((vector hf bound).flip.column n a)

theorem congr {d n m a b w a' b' w'} (ha : a = a') (hb : b = b') (hw : w = w')
    (h : Row d n m a b w) : Row d n m a' b' w' := by subst a b w; exact h

def law (n m : ℕ) (a b : ℝ) : Option (D V) :=
  bindValue (Convolution.law (density n a)) (some fun x =>
    ImageEq.image (fun y => ![x,y]) (Convolution.law (density m b)))

theorem canonical (n m : ℕ) (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) :
    Row (law n m a b) (n+1) (m+1) a b 1 := by
  intro f hf h
  rw [law,testBind,one_mul,pair]
  have g := vector hf h
  have inner (x : ℝ) :
      ((ImageEq.image (fun y => ![x,y]) (Convolution.law (density m b))).bind
       fun u => integrate u fun z => some (f z)) =
      some (average^[m+1] (fun y => f ![x,y]) b) := by
    rw [ImageEq.image,testBind]
    exact transport hb (g.row x)
  simp_rw [inner]
  exact transport ha (g.column _ _)

theorem raw {d n m a b w} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : Row d (n+1) (m+1) a b w) :
    ImageEq d (scaleValue (some w) (law n m a b)) := by
  intro f hf hC
  rw [integrate_scaleValue, canonical n m a b ha hb f hf hC, h f hf hC, one_mul]
  rfl

theorem normalized {d n m a b w} (ha : a ≠ 0) (hb : b ≠ 0) (hw : 0 < w)
    (h : Row d (n+1) (m+1) a b w) :
    ImageNormalized d (law n m a b) := by
  refine ⟨w,hw,?_,?_⟩
  · rw [massValue,h _ measurable_const ⟨‖(1 : ℝ)‖,fun _ => le_rfl⟩]
    simp only [pair,average_one,mul_one]
  intro f hf hC
  rw [integrate_scaleValue, canonical n m a b ha hb f hf hC, h f hf hC, one_mul, Value.mul,
      inv_mul_cancel_left₀ hw.ne']

#qsym_check_axioms plain
#qsym_check_axioms shifted
#qsym_check_axioms point
#qsym_check_axioms left
#qsym_check_axioms right
#qsym_check_axioms raw
#qsym_check_axioms normalized

/-- A scalar observation can be pushed to the interval that introduced
its argument. Repeated open and closed bounds have the same clipped
density. The original strict query is evaluated at every point. -/
def test (upper strict : Bool) (c x : ℝ) : Bool :=
  if upper then if strict then decide (x < c) else decide (x ≤ c)
  else if strict then decide (c < x) else decide (c ≤ x)

def gate (upper strict : Bool) (c x : ℝ) : ℝ :=
  if test upper strict c x then 1 else 0

theorem choose (q : Bool) {d n m a b w} (h : Row d n m a b w) :
    Row (Binding.conditionalValue (some q) d zeroValue) n m a b ((if q then 1 else 0)*w) := by
  intro f hf hC
  cases q with
  | false => simp only [Bool.false_eq_true, ↓reduceIte, zero_mul]; rfl
  | true => simp only [↓reduceIte, one_mul]; exact h f hf hC

theorem conditional {α : Type} {x y : Option Bool} {d e : Option (D α)}
    (h : x = y) (hd : d = e) :
    Binding.conditionalValue x d zeroValue = Binding.conditionalValue y e zeroValue := by
  rw [h,hd]

def Clip (a b l h : ℝ) (p : ℝ → ℝ) :=
  ∀ᵐ x : ℝ, Uniform.pdf a b x * p x = if l ≤ x ∧ x ≤ h then (b-a)⁻¹ else 0

theorem base (a b : ℝ) : Clip a b a b (fun _ => 1) := by
  filter_upwards with x
  simp [Uniform.pdf, Set.indicator]

theorem upper (strict : Bool) (c : ℝ) {a b l h r p}
    (hr : min h c = r) (hclip : Clip a b l h p) :
    Clip a b l r (fun x => gate true strict c x * p x) := by
  subst r
  filter_upwards [hclip, show ∀ᵐ z : ℝ, z ≠ c from by simp [ae_iff]] with x hx hne
  rw [mul_left_comm,hx]
  simp only [le_min_iff]
  have eq : gate true strict c x = if x ≤ c then 1 else 0 := by
    cases strict <;> simp [gate,test,lt_iff_le_and_ne,hne]
  rw [eq]
  by_cases u : x ≤ c <;> by_cases z : x ≤ h <;> simp [u,z]

theorem lower (strict : Bool) (c : ℝ) {a b l h r p}
    (hr : max l c = r) (hclip : Clip a b l h p) :
    Clip a b r h (fun x => gate false strict c x * p x) := by
  subst r
  filter_upwards [hclip, show ∀ᵐ z : ℝ, z ≠ c from by simp [ae_iff]] with x hx hne
  rw [mul_left_comm,hx]
  simp only [max_le_iff]
  have eq : gate false strict c x = if c ≤ x then 1 else 0 := by
    cases strict <;> simp [gate,test,lt_iff_le_and_ne,hne.symm]
  rw [eq]
  by_cases u : c ≤ x <;> by_cases z : l ≤ x <;> simp [u,z]

theorem clipped (a b l h t s : ℝ) {p : ℝ → ℝ} {z : ℝ}
    (hl : l < h)
    (hs : (l+t = 0 ∧ h+t = s) ∨ (l+t = s ∧ h+t = 0))
    (hz : (h-l)/(b-a) = z) (hp : Clip a b l h p) :
    Slice (Convolution.law (Uniform.pdf a b)) 1 s t z p := by
  intro f hf
  let g := fun x => Uniform.pdf l h x * f (x+t)
  have hft : Bounded (fun x => f (x+t)) := by
    obtain ⟨m,C,bound⟩ := hf
    exact ⟨m.comp (measurable_id.add measurable_const),C,fun _ => bound _⟩
  have hgi : Integrable g := hft.pair (Uniform.integrable l h)
  have heq : ∫ x, g x = average^[1] f s := by
    have ht := shifted l h t s hl hs f hf
    simp only [one_mul] at ht
    exact Option.some.inj ((Convolution.partial_of_integrable hgi).symm.trans ht)
  have eq : (fun x => Uniform.pdf a b x * (p x * f (x+t))) =ᵐ[volume] fun x => z * g x := by
    filter_upwards [hp] with x hx
    rw [←mul_assoc,hx,←hz]
    by_cases v : l ≤ x ∧ x ≤ h
    · simp only [v,g,Uniform.pdf,Set.indicator,Set.mem_Icc,and_self,↓reduceIte]
      have hn := sub_ne_zero.mpr hl.ne'
      rw [div_eq_mul_inv, mul_comm (h-l), mul_assoc, mul_inv_cancel_left₀ hn]
    · simp [v,g,Uniform.pdf,Set.indicator]
  change partialIntegral volume (fun x => some (Uniform.pdf a b x * (p x * f (x+t)))) = _
  rw [Convolution.partial_of_integrable ((hgi.const_mul z).congr eq.symm),
    integral_congr_ae eq, integral_const_mul, heq]

#qsym_check_axioms clipped
#qsym_check_axioms upper
#qsym_check_axioms lower
#qsym_check_axioms choose

end QSym.Distribution.Uniform.Mellin.Joint
