import QSym.SplineImage

/-! Reassociate sums at a terminal observation. An inner real bind need
not admit arbitrary partial continuations. Instead, show that averaging
over an independent interval preserves each class of tests used here. -/
noncomputable section
namespace QSym.Distribution.Uniform.Spline.Tree
open MeasureTheory

def Score (f : ℝ → ℝ) : Prop :=
  (Measurable f ∧ ∃ C, ∀ x, ‖f x‖ ≤ C) ∨ ∃ c, f = fun x => x+c

def observe (d : Option (D ℝ)) (f : ℝ → ℝ) : Option ℝ :=
  d.bind fun m => integrate m (fun x => some (f x))

private theorem average {w : Box} (hw : w.1 < w.2) {f : ℝ → ℝ} (hf : Score f) :
    ∃ g, Score g ∧ ∀ t, partialIntegral volume
      (fun x => some (Uniform.pdf w.1 w.2 x * f (t+x))) = some (g t) := by
  rcases hf with ⟨hm,C,hC⟩ | ⟨c,rfl⟩
  · let h (t x : ℝ) := Uniform.pdf w.1 w.2 x * f (t+x)
    have hi (t : ℝ) : Integrable (h t) :=
      ((Uniform.integrable w.1 w.2).bdd_mul (hm.comp (measurable_const.add measurable_id)).aestronglyMeasurable
        ⟨C, fun x => hC (t+x)⟩).congr (Filter.Eventually.of_forall fun x => mul_comm _ _)
    have hh : Measurable (Function.uncurry h) :=
      ((Uniform.measurable w.1 w.2).comp measurable_snd).mul (hm.comp (measurable_fst.add measurable_snd))
    refine ⟨fun t => ∫ x, h t x, Or.inl ⟨hh.stronglyMeasurable.integral_prod_right.measurable, ?_⟩,
      fun t => Convolution.partial_of_integrable (hi t)⟩
    refine ⟨∫ x, ‖Uniform.pdf w.1 w.2 x‖ * C, fun t => ?_⟩
    refine (norm_integral_le_integral_norm (h t)).trans (integral_mono (hi t).norm
      ((Uniform.integrable w.1 w.2).norm.mul_const C) (fun x => ?_))
    simp only [h, norm_mul]
    exact mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _)
  · refine ⟨fun t => t+((w.1+w.2)/2+c), Or.inr ⟨_, rfl⟩, fun t => ?_⟩
    convert Uniform.shift_mean hw (t+c) using 1 <;>
      simp only [add_assoc, add_comm, add_left_comm]

theorem continuation {ws : List Box} (hw : valid ws) {f : ℝ → ℝ} (hf : Score f) :
    ∃ g, Score g ∧ ∀ t, observe (program ws t) f = some (g t) := by
  induction ws with
  | nil => exact ⟨f,hf, fun t => rfl⟩
  | cons w ws ih =>
    obtain ⟨hw,hs⟩ := List.forall_mem_cons.mp hw
    obtain ⟨g,hg,eg⟩ := ih hs
    obtain ⟨q,hq,eq⟩ := average hw hg
    refine ⟨q,hq, fun t => ?_⟩
    unfold observe at *
    rw [program, Convolution.applyLaw]
    simp_rw [eg]
    exact eq t

theorem append {ws : List Box} {f g : ℝ → ℝ}
    (hg : ∀ t, observe (program ws t) f = some (g t)) (xs : List Box) (t : ℝ) :
    observe (program (xs ++ ws) t) f = observe (program xs t) g := by
  induction xs generalizing t with
  | nil => exact hg t
  | cons x xs ih =>
    unfold observe at *
    rw [List.cons_append, program, program, Convolution.applyLaw, Convolution.applyLaw]
    simp_rw [ih]

def Model (d : Option (D ℝ)) (ws : List Box) (φ : ℝ → ℝ) (t : ℝ) :=
  ∀ f, Score f → observe d (fun x => f (φ x)) = observe (program ws t) f

private theorem pairing (d : Option (D ℝ)) (k : ℝ → Option (D ℝ)) (f : ℝ → ℝ) :
    observe (GraphFibre.realBindValue d (some k)) f =
      d.bind (fun m => integrate m (fun x => observe (k x) f)) := by
  unfold observe
  rw [GraphFibre.realBind_total]
  cases d with
  | none => rfl
  | some d => exact integrate_bind d k _

theorem bind (xs : List Box) (c b : ℝ) {ys : List Box} {d : Option (D ℝ)}
    {k : ℝ → Option (D ℝ)} {φ : ℝ → ℝ} {t : ℝ}
    (hy : valid ys)
    (hd : Model d xs (fun y => t+(c*y+b)) t)
    (hk : ∀ y, Model (k y) ys φ (t+(c*y+b))) :
    Model (GraphFibre.realBindValue d (some k)) (xs ++ ys) φ t := by
  intro f hf
  obtain ⟨g,hg,eg⟩ := continuation hy hf
  rw [pairing, append eg]
  simp_rw [fun y => hk y f hf, eg]
  exact hd g hg

theorem point {φ : ℝ → ℝ} {x t : ℝ} (hx : φ x = t) :
    Model (some (.dirac x)) [] φ t := by
  subst t
  intro f hf
  rfl

/-- A continuation can present the same affine map in different
    coordinates, for instance id after discarding a previous draw. -/
theorem recenter (c b : ℝ) {d : Option (D ℝ)} {ws : List Box} {φ : ℝ → ℝ} {t : ℝ}
    (e : ∀ x, φ x = t+(c*x+b))
    (h : Model d ws (fun x => t+(c*x+b)) t) : Model d ws φ t := by
  rw [funext e]
  exact h

#qsym_check_axioms recenter

theorem draw (a b c d : ℝ) {u v t : ℝ} {p : ℝ → Option ℝ}
    (hp : ∀ x, p x = some (Uniform.pdf a b x)) (hc : c ≠ 0)
    (hw : (v-u)⁻¹ = |c|⁻¹ * (b-a)⁻¹)
    (hs : ∀ x, c*x+d ∈ Set.Icc u v ↔ x ∈ Set.Icc a b) :
    Model (weightValue (some p) lebesgueValue) [(u,v)] (fun y => t+(c*y+d)) t := by
  intro f hf
  have e := plain_affine a b c d (ws := []) (t := t) (k := fun y => some (.dirac (t+(c*y+d))))
    hp hc hw hs (fun _ => plain_point rfl)
  refine Eq.trans ?_ (e f)
  exact (pairing _ (fun y => some (.dirac (t+(c*y+d)))) f).symm

theorem tree_report {ws : List Box} {p q : Box}
    (hp : p.1 < p.2) (hq : q.1 < q.2) (hw : valid ws) {d : Option (D ℝ)}
    (hd : Model d (ws ++ [p,q]) id 0) :
    BoundedEq d (Convolution.law (density ws p q)) :=
  fun f hf hb => (hd f (Or.inl ⟨hf,hb⟩)).trans (report hp hq hw rfl f hf hb)

theorem tree_mean {ws : List Box} {p q : Box}
    (hp : p.1 < p.2) (hq : q.1 < q.2) (hw : valid ws) {d : Option (D ℝ)} {v : ℝ}
    (hv : mean (ws ++ [p,q]) = v) (hd : Model d (ws ++ [p,q]) id 0) :
    ConditionalMean d (fun x => x) v := by
  obtain ⟨m,hm,hz,he⟩ := report_mean hp hq hw hv rfl
  have mass := (tree_report hp hq hw hd).mass.trans (report hp hq hw rfl).mass.symm
  exact ⟨m,hm,mass.trans hz,(hd (fun x => x) (Or.inr ⟨0,by simp⟩)).trans he⟩

theorem split (xs : List Box) (c b : ℝ) {zs : List Box} {d : Option (D ℝ)}
    {k : ℝ → Option (D ℝ)} {φ : ℝ → ℝ} {t : ℝ}
    (hz : xs ++ zs.drop xs.length = zs)
    (hy : valid (zs.drop xs.length))
    (hd : Model d xs (fun y => t+(c*y+b)) t)
    (hk : ∀ y, Model (k y) (zs.drop xs.length) φ (t+(c*y+b))) :
    Model (GraphFibre.realBindValue d (some k)) zs φ t :=
  hz ▸ bind xs c b hy hd hk

#qsym_check_axioms tree_report
#qsym_check_axioms tree_mean
#qsym_check_axioms split

macro "qsym_tree_spline " ws:term:max p:term:max q:term:max : tactic => `(tactic| (
  qsym_uniform_eval
  first
  | apply tree_report (ws := $ws) (p := $p) (q := $q) (by norm_num) (by norm_num)
      (by qsym_spline_ranges)
  | apply tree_mean (ws := $ws) (p := $p) (q := $q) (by norm_num) (by norm_num)
      (by qsym_spline_ranges) (by norm_num [mean])
  simp only [List.cons_append, List.nil_append]
))

macro "qsym_tree_bind_as " name:ident xs:term:max c:term:max d:term:max : tactic => `(tactic| (
  apply split $xs $c $d
  · rfl
  · simp only [List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero]
    qsym_spline_ranges
  rotate_left
  intro $name:ident
  simp only [List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero]
  rotate_right
))

macro "qsym_tree_bind " xs:term:max c:term:max d:term:max : tactic =>
  `(tactic| qsym_tree_bind_as y $xs $c $d)

macro "qsym_tree_draw " a:term:max b:term:max c:term:max d:term:max : tactic => `(tactic| (
  first
  | apply draw $a $b $c $d
  | apply recenter $c $d
    · intro y; simp [id_eq] <;> ring
    apply draw $a $b $c $d
  · qsym_uniform_weight $a $b
  · norm_num
  · norm_num [abs_div]
  · intro x
    simp only [Set.mem_Icc]
    constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
))

macro "qsym_tree_point" : tactic => `(tactic| (
  norm_num [Functions.castQR, Functions.castZQ, Functions.castNZ, Function1.apply,
    Value.and, Binding.guardValue]
  apply point <;> (try simp only [id_eq]) <;> ring
))

end QSym.Distribution.Uniform.Spline.Tree
