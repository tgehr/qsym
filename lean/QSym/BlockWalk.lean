import QSym.ProjectedWalk
import QSym.PrefixSpline

/-! An additive walk can consume any finite block of independent uniform
coordinates in a step. The terminal affine map acts on each block and
may erase the entire walk. Equal widths across the blocks share a
binomial difference. -/
noncomputable section
namespace QSym.Distribution.Uniform.Spline.Block

private def image (c : ℝ) (xs : List Box) :=
  if c = 0 then [] else xs.map (scaled c)

variable {xs ys : List Box} {p : Option (D ℝ)} {s : ℝ}

private theorem image_valid (h : valid xs) (c : ℝ) : valid (image c xs) := by
  unfold image
  split
  · simp [valid]
  · rename_i hc
    intro w hw
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hw
    exact scaled_valid hc (h u hu)

private theorem image_program (h : valid xs) (s c d : ℝ) (f : ℝ → ℝ) :
    Tree.observe (program xs s) (fun x => f (c*x+d)) =
      Tree.observe (program (image c xs) (c*s+d)) f := by
  induction xs generalizing s with
  | nil => simp [image,Tree.observe,program,integrate]
  | cons w ws ih =>
    obtain ⟨hw,hws⟩ := List.forall_mem_cons.mp h
    unfold Tree.observe at *
    rw [program,Convolution.applyLaw]
    simp_rw [ih hws]
    by_cases hc : c = 0
    · simp only [hc,zero_mul,zero_add,image,if_true]
      exact integrate_constant hw _
    rw [show image c (w::ws) = scaled c w :: image c ws by simp [image,hc],program]
    refine Eq.trans ?_ (scale_row hc hw
      (fun z => program (image c ws) (c*s+d+z)) f)
    rw [Convolution.applyLaw]
    apply congrArg (partialIntegral MeasureTheory.volume)
    funext z
    rw [show c*(s+z)+d = c*s+d+c*z by ring]

/-- Change coordinates on a complete draw tree. The zero map uses
normalization even when the unscaled tree contains dependent binds. -/
private theorem affine (h : valid xs) (hp : Tree.Model p xs id s) (c d : ℝ) :
    Tree.Model p (image c xs) (fun x => c*x+d) (c*s+d) := by
  intro f hf
  rw [← image_program h]
  exact hp.precompose h hf c d

private def blocks (xs : List Box) : ℕ → List Box
  | 0 => []
  | n+1 => xs ++ blocks xs n

private theorem all_blocks {P : Box → Prop} (h : ∀ w ∈ xs, P w) (n : ℕ) :
    ∀ w ∈ blocks xs n, P w := by
  induction n with
  | zero => simp [blocks]
  | succ n ih =>
    intro w hw
    exact (List.mem_append.mp hw).elim (h w) (ih w)

private theorem blocks_valid (hx : valid xs) (hy : valid ys) (c : ℝ) (n : ℕ) :
    valid (blocks (image c xs) n ++ ys) := by
  intro w hw
  exact (List.mem_append.mp hw).elim (all_blocks (image_valid hx c) n w) (hy w)

private theorem blocks_mean (xs ys : List Box) (c : ℝ) (n : ℕ) :
    Spline.mean (blocks (image c xs) n ++ ys) = n*c*Spline.mean xs + Spline.mean ys := by
  have append (us vs : List Box) :
      Spline.mean (image c us ++ vs) = c*Spline.mean us + Spline.mean vs := by
    unfold image
    split
    · rename_i hc; simp [hc]
    induction us with
    | nil => simp [Spline.mean]
    | cons u us ih =>
      simp only [List.map_cons,List.cons_append,Spline.mean,ih,scaled,min_add_max]
      ring
  induction n with
  | zero => simp [blocks]
  | succ n ih =>
    rw [blocks,List.append_assoc,append,ih,Nat.cast_succ]
    ring

private def width (w : Box) := w.2-w.1

private def sizes (xs : List Box) (r : ℝ) :=
  (xs.filter fun w => decide (width w = r)).length

/-- One alternating binomial sum for each distinct interval width. -/
def grouped (count : ℝ → ℕ) (degree : ℕ) : List ℝ → ℝ → ℝ
  | [], z => power degree z
  | r::rs, z => alternating (count r) (fun k => grouped count degree rs (z-r*k)) / r^(count r)

private theorem lower_append (xs ys : List Box) :
    lower (xs ++ ys) = lower xs + lower ys := by
  induction xs with
  | nil => simp [lower]
  | cons u us ih => simp [lower,ih,add_assoc]

/-- Reorder the differences by width. After separating one class, the
remaining counts stay the same since the classes are disjoint. -/
private theorem grouped_eq (count : ℝ → ℕ) (degree : ℕ) (rs : List ℝ)
    (hn : rs.Nodup) (hx : ∀ w ∈ xs, width w ∈ rs)
    (hc : ∀ r ∈ rs, count r = sizes xs r) (z : ℝ) :
    differences xs degree z = grouped count degree rs (z-lower xs) := by
  induction rs generalizing xs z with
  | nil =>
    cases xs with
    | nil => simp [lower,grouped,differences]
    | cons w ws => exact False.elim (by simpa using hx w (by simp))
  | cons r rs ih =>
    obtain ⟨hr,hn⟩ := List.nodup_cons.mp hn
    let p (w : Box) := decide (width w = r)
    let seen := xs.filter p
    let rest := xs.filter fun w => !p w
    have eq : ∀ w ∈ seen, w.2-w.1 = r := by
      intro w hw
      exact of_decide_eq_true (List.mem_filter.mp hw).2
    have other : ∀ w ∈ rest, width w ∈ rs := by
      intro w hw
      obtain ⟨hw,ne⟩ := List.mem_filter.mp hw
      exact (List.mem_cons.mp (hx w hw)).resolve_left (by simpa [p] using ne)
    have same : ∀ y ∈ rs, count y = sizes rest y := by
      intro y hy
      rw [hc y (by simp [hy])]
      unfold sizes rest
      rw [List.filter_filter]
      apply congrArg List.length
      apply List.filter_congr
      intro w _
      by_cases h : width w = y
      · have ne : y ≠ r := fun e => hr (e ▸ hy)
        simp [p,h,ne]
      · simp [h]
    have perm : (seen ++ rest).Perm xs := List.filter_append_perm p xs
    obtain ⟨hl,_,_,hd⟩ := perm_boxes perm
    rw [← hd degree,← hl,lower_append,differences_group seen rest r eq,grouped,
      show count r = seen.length from hc r (by simp)]
    simp_rw [ih hn other same]
    apply congrArg (fun y => y / r^seen.length)
    apply congrArg (alternating seen.length)
    funext k
    congr 1
    ring

private theorem blocks_shape (xs ys : List Box) (n : ℕ) :
    (blocks xs n ++ ys).length = n*xs.length + ys.length ∧
    lower (blocks xs n ++ ys) = n*lower xs + lower ys ∧
    upper (blocks xs n ++ ys) = n*upper xs + upper ys ∧
    ∀ r, sizes (blocks xs n ++ ys) r = n*sizes xs r + sizes ys r := by
  have upper_append (us vs : List Box) : upper (us ++ vs) = upper us + upper vs := by
    induction us with
    | nil => simp [upper]
    | cons u us ih => simp [upper,ih,add_assoc]
  have sizes_append (us vs : List Box) (r : ℝ) :
      sizes (us ++ vs) r = sizes us r + sizes vs r := by simp [sizes]
  induction n with
  | zero => simp [blocks]
  | succ n ih =>
    obtain ⟨hl,ho,hu,hc⟩ := ih
    rw [blocks,List.append_assoc,List.length_append,lower_append,upper_append,hl,ho,hu,Nat.cast_succ]
    refine ⟨by ring,by ring,by ring,?_⟩
    intro r
    rw [sizes_append,hc]
    ring

private def widths (xs : List Box) := (xs.map width).reverse.dedup.reverse

def law (n : ℕ) (s d : ℝ) (xs : List Box) (c e : ℝ) (ys : List Box) : Option (D ℝ) :=
  let us := image c xs
  let t := c*(s+n*d)+e
  let size := n*us.length + ys.length
  if 2 ≤ size then
    let lo := t + (n*lower us + lower ys)
    let hi := t + (n*upper us + upper ys)
    let count := fun r => n*sizes us r + sizes ys r
    Convolution.law (fun z =>
      if lo ≤ z ∧ z ≤ hi then grouped count (size-2) (widths (us ++ ys)) (z-lo) else 0)
  else shiftedLaw (blocks us n ++ ys) t

def mean (n : ℕ) (s d : ℝ) (xs : List Box) (c e : ℝ) (ys : List Box) :=
  c*(s+n*(d+Spline.mean xs))+e+Spline.mean ys

private theorem law_eq (n : ℕ) (s d c e : ℝ) (hx : valid xs) (hy : valid ys) :
    law n s d xs c e ys = shiftedLaw (blocks (image c xs) n ++ ys) (c*(s+n*d)+e) := by
  unfold law
  dsimp only
  split
  · rename_i h
    let us := image c xs
    let ts := blocks us n ++ ys
    let rs := widths (us ++ ys)
    let count := fun r => n*sizes us r + sizes ys r
    have hr : rs.Nodup := by simp [rs,widths,List.nodup_dedup]
    have covers : ∀ w ∈ ts, width w ∈ rs := by
      intro w hw
      simp only [rs,widths,List.mem_reverse,List.mem_dedup,List.mem_map]
      refine ⟨w,?_,rfl⟩
      rcases List.mem_append.mp hw with h | h
      · exact List.mem_append_left _ (all_blocks (P := fun v => v ∈ us) (fun _ e => e) n w h)
      · exact List.mem_append_right _ h
    obtain ⟨hl,ho,hu,hc⟩ := blocks_shape us ys n
    have hg (j : ℕ) := grouped_eq count j rs hr covers (fun r _ => (hc r).symm)
    have he (t : ℝ) : shiftedLaw ts t = Convolution.law (groupedDensity 0 1 t ts) := by
      simpa only [List.nil_append,List.length_nil,lower,add_zero] using
        shifted_group [] ts 1 t (by simp) (blocks_valid hx hy c n)
          (by simp only [ts, List.length_nil,zero_add,hl]; exact h)
    rw [he]
    apply congrArg Convolution.law
    funext z
    simp only [groupedDensity,ts,hg,hl,ho,hu,sub_add_eq_sub_sub]
    simp [alternating,us,rs,count]
  · rfl

theorem mass {n : ℕ} {s d c e : ℝ} (hx : valid xs) (hy : valid ys) :
    massValue (law n s d xs c e ys) = some 1 := by
  rw [law_eq n s d c e hx hy]
  exact (shiftedLaw_spec (blocks_valid hx hy c n) _).2

variable {ι : Type} {n : ℕ} {F : Walk ι} {σ : ℕ → ℝ → ι} {d c e : ℝ}

def Kernels (n : ℕ) (d : ℝ) (xs : List Box) (c e : ℝ) (ys : List Box)
    (F : Walk ι) (σ : ℕ → ℝ → ι) :=
  ∃ step : ℝ → Option (D ℝ),
    (∀ g x, (F g).bind (· (σ 0 x)) = atStop F σ x) ∧
    (∀ i, i < n → ∀ x, Tree.Advance
      (fun g => (F g).bind (· (σ (i+1) x))) (σ i) (step x)) ∧
    (∀ x, Tree.Model (step x) xs id (x+d)) ∧
    (∀ x, Tree.Model (atStop F σ x) ys id (c*x+e))

theorem solve (h : Kernels n d xs c e ys F σ) (hx : valid xs) (hy : valid ys) (s : ℝ) :
    Tree.Model ((Atomic.functionValue (some F)).bind (fun f => (some (σ n s)).bind f))
      (blocks (image c xs) n ++ ys) id (c*(s+n*d)+e) := by
  obtain ⟨step,stop,row,hs,ht⟩ := h
  refine Ranked.realBind_induction
    (fun i x p => Tree.Model p (blocks (image c xs) i ++ ys) id (c*(x+i*d)+e))
    s stop row ?_ ?_ ?_
  · intro x
    simpa [blocks] using ht x
  · intro i _ x k p ih he
    have agrees (f : ℝ → ℝ) (hf : Tree.Score f) :
        Tree.observe p f = Tree.observe (GraphFibre.realBindValue (step x) (some k)) f := by
      apply he f
      intro y
      obtain ⟨g,_,eg⟩ := Tree.continuation (blocks_valid hx hy c i) hf
      exact ⟨_,(ih y f hf).trans (eg _)⟩
    suffices model : Tree.Model (GraphFibre.realBindValue (step x) (some k))
        (blocks (image c xs) (i+1) ++ ys) id (c*(x+↑(i+1)*d)+e) from
      fun f hf => (agrees f hf).trans (model f hf)
    rw [blocks,List.append_assoc]
    refine Tree.bind _ c (-(c*(x+d))) (blocks_valid hx hy c i) ?_ ?_
    · convert affine hx (hs x) c (c*(i*d)+e) using 1
      · funext y; rw [Nat.cast_succ]; ring
      · rw [Nat.cast_succ]; ring
    · intro y
      convert ih y using 1
      rw [Nat.cast_succ]
      ring
  · intro p hp
    have spec := shiftedLaw_spec (blocks_valid hx hy c n) (c*(s+n*d)+e)
    exact ⟨1,(hp (fun _ => 1) (Or.inl ⟨measurable_const,1,by simp⟩)).trans
      (spec.1.mass.trans spec.2)⟩

theorem report (n : ℕ) (s d : ℝ) (xs : List Box) (c e : ℝ) (ys : List Box)
    (σ : ℕ → ℝ → ι) {input : Option ι} (hx : valid xs) (hy : valid ys)
    (hi : input = some (σ n s)) (h : Kernels n d xs c e ys F σ) :
    BoundedEq ((Atomic.functionValue (some F)).bind (fun f => input.bind f))
      (law n s d xs c e ys) := by
  rw [hi,law_eq n s d c e hx hy]
  intro f hf hb
  exact (solve h hx hy s f (Or.inl ⟨hf,hb⟩)).trans
    ((shiftedLaw_spec (blocks_valid hx hy c n) _).1 f hf hb)

theorem expected (n : ℕ) (s d : ℝ) (xs : List Box) (c e : ℝ) (ys : List Box)
    (σ : ℕ → ℝ → ι) {input : Option ι} {v : ℝ} (hx : valid xs) (hy : valid ys)
    (hv : mean n s d xs c e ys = v) (hi : input = some (σ n s))
    (h : Kernels n d xs c e ys F σ) :
    ConditionalMean ((Atomic.functionValue (some F)).bind (fun f => input.bind f))
      (fun x => x) v := by
  refine ⟨1,one_pos,(report n s d xs c e ys σ hx hy hi h).mass.trans (mass hx hy),?_⟩
  rw [hi,one_mul,← hv]
  refine (solve h hx hy s id (Or.inr ⟨0,by funext x; simp⟩)).trans ?_
  unfold Tree.observe mean
  simp only [id_eq]
  rw [moment (blocks_valid hx hy c n),blocks_mean]
  congr 1
  ring

#qsym_check_axioms report
#qsym_check_axioms expected
#qsym_check_axioms mass

macro "qsym_block_mass" : tactic => `(tactic| (apply mass <;> qsym_spline_ranges))

macro "qsym_block_begin " n:term:max s:term:max d:term:max xs:term:max c:term:max e:term:max
    ys:term:max st:term:max : tactic => `(tactic| (
  qsym_loop_evaluate
  first
  | apply report $n $s $d $xs $c $e $ys $st (by qsym_spline_ranges) (by qsym_spline_ranges)
  | apply expected $n $s $d $xs $c $e $ys $st (by qsym_spline_ranges) (by qsym_spline_ranges)
      (by first | rfl | norm_num [mean,Spline.mean] <;> ring)
  · norm_num [Functions.castQR, Functions.castZQ, Functions.castNZ, Function1.apply, Tensor.pairValue,
      Tensor.consValue, Tensor.nilValue, down, up] <;> rfl
  apply Exists.intro
  refine ⟨?_,?_,?_,?_⟩
))

macro "qsym_block_walk " n:term:max s:term:max d:term:max xs:term:max c:term:max e:term:max
    ys:term:max st:term:max name:ident : tactic => `(tactic| (
  qsym_block_begin $n $s $d $xs $c $e $ys $st
  qsym_walk_rows $name
))

macro "qsym_block_walk_cps " n:term:max s:term:max d:term:max xs:term:max c:term:max e:term:max
    ys:term:max st:term:max name:ident : tactic => `(tactic| (
  qsym_block_begin $n $s $d $xs $c $e $ys $st
  qsym_walk_rows_cps $name
))

end QSym.Distribution.Uniform.Spline.Block
