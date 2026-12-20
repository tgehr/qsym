import QSym.PrefixSpline
import QSym.UniformPartition

/-! Conditioning a uniform innovation on a comparison. On either open
subinterval the next innovation is uniform on that subinterval, with
the original mass of the subinterval. If two paths carry permutations
of the same intervals, their terminal laws coincide. The test on each
side is still required to be defined for all real arguments for which
that branch is selected, including boundaries and off-support inputs. -/
noncomputable section
namespace QSym.Distribution.Uniform.Spline.Branch
open MeasureTheory Set Tree

def Model (d : Option (D ℝ)) (t w : ℝ) (xs : List Box) : Prop :=
  valid xs ∧ BoundedEq d (scaleValue (some w) (shiftedLaw xs t))

variable {d : Option (D ℝ)} {t w a b : ℝ} {xs ys : List Box}
  {f : ℝ → ℝ} {k : ℝ → Option (D ℝ)}

theorem point {x : ℝ} (e : x = t) : Model (some (.dirac x)) t 1 [] := by
  subst x
  refine ⟨by simp [valid], fun f _ _ => ?_⟩
  change some (f t) = some (1 * f t)
  rw [one_mul]

theorem reject (t : ℝ) : Model (some .zero) t 0 [] :=
  ⟨by simp [valid], fun f _ _ => show some 0 = some (0 * f t) by rw [zero_mul]⟩

private theorem score {d : Option (D ℝ)} (h : Model d t w xs)
    (hf : Measurable f) (hb : ∃ C, ∀ x, ‖f x‖ ≤ C) :
    Tree.observe d f = Value.mul (some w) (Tree.observe (program xs t) f) := by
  unfold Tree.observe
  rw [h.2 f hf hb, integrate_scaleValue, (shiftedLaw_spec h.1 t).1 f hf hb]

private theorem total (h : Model d t w xs)
    (hf : Measurable f) (hb : ∃ C, ∀ x, ‖f x‖ ≤ C) :
    ∃ y, Tree.observe d f = some y := by
  obtain ⟨g,_,hg⟩ := continuation h.1 (Or.inl ⟨hf,hb⟩)
  rw [score h hf hb, hg]
  exact ⟨_,rfl⟩

private theorem integral {g : ℝ → ℝ} (h : a ≤ b)
    (hr : IntervalIntegrable g volume a b) (e : EqOn (Partition.test k f) g (Ioo a b)) :
    IntervalIntegrable (Partition.test k f) volume a b ∧
    (∫ x in a..b, Partition.test k f x) = ∫ x in a..b, g x := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le h] at hr ⊢
  refine ⟨hr.congr_fun e.symm measurableSet_Ioo, ?_⟩
  rw [intervalIntegral.integral_of_le h, intervalIntegral.integral_of_le h,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo, setIntegral_congr_fun measurableSet_Ioo e]

/-- A subinterval with zero length or zero surviving mass contributes
nothing. In particular it imposes no permutation condition. -/
def Fits (a b w : ℝ) (xs ys : List Box) : Prop :=
  a = b ∨ w = 0 ∨ ((a,b)::xs).Perm ys

private theorem segment (h : a ≤ b) (fit : Fits a b w xs ys)
    (hk : ∀ x, a < x → x < b → Model (k x) (t+x) w xs)
    (hf : Measurable f) (hb : ∃ C, ∀ x, ‖f x‖ ≤ C)
    {v : ℝ} (ev : Tree.observe (shiftedLaw ys t) f = some v) :
    IntervalIntegrable (Partition.test k f) volume a b ∧
    (∫ x in a..b, Partition.test k f x) = (b-a)*w*v := by
  rcases h.eq_or_lt with e|h
  · subst b
    simp
  have hv := (hk ((a+b)/2) (by linarith) (by linarith)).1
  obtain ⟨g,hg,eg⟩ := continuation hv (Or.inl ⟨hf,hb⟩)
  have hi : IntervalIntegrable (fun x => g (t+x)) volume a b := by
    rcases hg with ⟨hm,C,hC⟩ | ⟨c,rfl⟩
    · exact Partition.bounded (hm.comp (measurable_const.add measurable_id))
        ⟨C, fun x => hC _⟩ a b
    · exact (by fun_prop : Continuous (fun x => t+x+c)).intervalIntegrable _ _
  have he : EqOn (Partition.test k f) (fun x => w * g (t+x)) (Ioo a b) := by
    intro x hx
    change (Tree.observe (k x) f).getD 0 = _
    rw [score (hk x hx.1 hx.2) hf hb, eg]
    rfl
  obtain ⟨hi',e⟩ := integral h.le (hi.const_mul w) he
  refine ⟨hi',?_⟩
  rw [e, intervalIntegral.integral_const_mul]
  rcases fit with h'|rfl|hp
  · exact False.elim (h.ne h')
  · simp
  have hv' : valid ((a,b)::xs) := List.forall_mem_cons.mpr ⟨h,hv⟩
  rw [← shiftedLaw_perm hp hv'] at ev
  have ep := ((shiftedLaw_spec hv' t).1 f hf hb).trans ev
  unfold Tree.observe at eg
  rw [program, Convolution.applyLaw] at ep
  simp_rw [eg] at ep
  change partialIntegral volume (fun x => some (Uniform.pdf a b x * g (t+x))) = some v at ep
  rw [Convolution.partial_of_integrable (Partition.pdf_int h.le hi), Uniform.pairing h.le] at ep
  rw [← Option.some.inj ep]
  field_simp [sub_ne_zero.mpr h.ne']
  ring

theorem draw (a c b : ℝ) (p q : ℝ) (ls rs : List Box) (P : ℝ → Prop)
    {h : ℝ → Option ℝ}
    (ha : a ≤ c) (hb : c ≤ b) (hpos : a < b)
    (hm : w = (b-a)⁻¹ * ((c-a)*p+(b-c)*q))
    (hv : valid ys) (hl : Fits a c p ls ys) (hr : Fits c b q rs ys)
    (left : ∀ x, x < c → P x) (right : ∀ x, c < x → ¬P x)
    (hp : ∀ x, h x = some (Uniform.pdf a b x))
    (kl : ∀ x, P x → Model (k x) (t+x) p ls)
    (kr : ∀ x, ¬P x → Model (k x) (t+x) q rs) :
    Model (GraphFibre.realBindValue (weightValue (some h) lebesgueValue) (some k)) t w ys := by
  refine ⟨hv,?_⟩
  intro f hf hbound
  obtain ⟨g,_,eg⟩ := continuation hv (Or.inl ⟨hf,hbound⟩)
  have ev := ((shiftedLaw_spec hv t).1 f hf hbound).symm.trans (eg t)
  obtain ⟨il,el⟩ := segment ha hl (k := k) (fun x _ hx => kl x (left x hx)) hf hbound ev
  obtain ⟨ir,er⟩ := segment hb hr (k := k) (fun x hx _ => kr x (right x hx)) hf hbound ev
  have e (x : ℝ) : Tree.observe (k x) f = some (Partition.test k f x) := by
    change Tree.observe (k x) f = some ((Tree.observe (k x) f).getD 0)
    have ex : ∃ y, Tree.observe (k x) f = some y := by
      by_cases h : P x
      · exact total (kl x h) hf hbound
      · exact total (kr x h) hf hbound
    obtain ⟨y,hy⟩ := ex
    rw [hy]
    rfl
  unfold Tree.observe at e
  rw [Convolution.weight_law hp, Convolution.applyLaw, integrate_scaleValue, ev]
  simp_rw [e]
  change partialIntegral volume (fun x => some (Uniform.pdf a b x * Partition.test k f x)) = some (w * g t)
  rw [Convolution.partial_of_integrable (Partition.pdf_int hpos.le (il.trans ir)),
    Uniform.pairing hpos.le, ← intervalIntegral.integral_add_adjacent_intervals il ir, el, er, hm]
  congr 1
  ring

theorem normalized (w : ℝ) (hw : 0 < w) (h : Model d t w xs) :
    BoundedNormalized d (shiftedLaw xs t) := by
  refine ⟨w,hw,?_,?_⟩
  · rw [h.2.mass, mass_scaleValue, (shiftedLaw_spec h.1 t).2, Value.mul_one_right]
  · intro f hf hb
    rw [integrate_scaleValue, h.2 f hf hb, integrate_scaleValue]
    exact Partition.normalize _ hw _ _ rfl

theorem raw (h : Model d t w xs) :
    BoundedEq d (scaleValue (some w) (shiftedLaw xs t)) := h.2

theorem empty (t : ℝ) (h : Model d t 0 []) : BoundedEq d zeroValue := by
  intro f hf hb
  rw [h.2 f hf hb, integrate_scaleValue]
  change some (0 * f t) = some 0
  rw [zero_mul]

theorem bind_point {α : Type} (x : α) (k : α → Option (D ℝ)) :
    GraphFibre.realBindValue (some (.dirac x)) (some k) = k x := rfl

macro "qsym_slab_split " a:term:max c:term:max b:term:max p:term:max q:term:max
    ls:term:max rs:term:max cond:term:max hl:term:max hr:term:max : tactic => `(tactic| (
  apply draw $a $c $b $p $q $ls $rs $cond (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [valid]) $hl $hr
    (by intro x hx; linarith) (by intro x hx; first | exact not_not.mpr hx.le | exact not_not.mpr hx | linarith)
  · qsym_uniform_weight $a $b
))

macro "qsym_slab_branch" : tactic => `(tactic| (
  intro x hx
  try simp only [not_not] at hx
  norm_num [Functions.castQR, Functions.castZQ, Functions.castNZ, Function1.apply, Function2.apply,
    Functions.addN, Functions.addZ, Functions.addQ, Functions.mulN, Functions.mulZ, Functions.mulQ,
    Functions.nonzeroN, Functions.nonzeroZ, Functions.nonzeroQ, Value.le, Value.lt, Value.not,
    Binding.conditionalValue, hx, zeroValue, bind_point]
))

macro "qsym_slab_point" : tactic => `(tactic| (apply point; ring))
macro "qsym_slab_reject" : tactic => `(tactic| exact reject _)

#qsym_check_axioms draw
#qsym_check_axioms normalized
#qsym_check_axioms raw
#qsym_check_axioms empty

end QSym.Distribution.Uniform.Spline.Branch
