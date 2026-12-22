import QSym.TransitionTable
import QSym.OrderedPath

/-! A continuous component of the state may survive a step. Test the entire
remaining computation against a fresh draw only on the branch that refreshes
it. On the other branch a repeated guard on the held value is deterministic. -/
noncomputable section
namespace QSym.Distribution.RefreshTable
open OrderedPath TransitionTable

variable {α β : Type}

def Summary (F : Body ℕ β α) (n : ℕ) (s : ℝ → β) (a b : ℝ)
    (f : α → Option ℝ) (v : ℝ) : Prop :=
  read (Convolution.law (Uniform.pdf a b)) (fun x => read (product F id n (s x)) f) = some v

theorem start (a b : ℝ) {w : ℝ → Option ℝ} {F : Body ℕ β α} {n : ℕ} {s : ℝ → β}
    {f : α → Option ℝ} {v : ℝ} (hw : ∀ x, w x = some (Uniform.pdf a b x))
    (h : Summary F n s a b f v) :
    read (bindValue (weightValue (some w) lebesgueValue)
       (some fun x => product F id n (s x))) f = some v := by
  rw [read_bind, Convolution.weight_law hw]
  exact h

theorem startReal (a b : ℝ) {w : ℝ → Option ℝ} {F : Body ℕ β ℝ} {n : ℕ} {s : ℝ → β}
    {f : ℝ → ℝ} {v : ℝ} (hw : ∀ x, w x = some (Uniform.pdf a b x))
    (h : Summary F n s a b (fun x => some (f x)) v) :
    read (GraphFibre.realBindValue (weightValue (some w) lebesgueValue)
       (some fun x => product F id n (s x))) (fun x => some (f x)) = some v :=
  (GraphFibre.realBind_total _ _ f).trans (start a b hw h)

theorem readReal {d : Option (D α)} {k : α → Option (D ℝ)} {f : ℝ → ℝ} :
    read (GraphFibre.realBindValue d (some k)) (fun x => some (f x)) =
      read (bindValue d (some k)) (fun x => some (f x)) :=
  GraphFibre.realBind_total _ _ f

theorem finish {F : Body ℕ β α} {s : ℝ → β} {a b : ℝ} {f : α → Option ℝ} {v : ℝ}
    (hab : a < b) (h : ∀ x, read (product F id 0 (s x)) f = some v) :
    Summary F 0 s a b f v := by
  unfold Summary
  simp_rw [h]
  change partialIntegral MeasureTheory.volume (fun x => some (Uniform.pdf a b x * v)) = _
  have e := weighted a b a v v (fun x => x < a) le_rfl hab.le
    (fun _ h => h) (fun _ h => not_lt.mpr h.le)
  rw [show (b-a)⁻¹ * ((a-a)*v + (b-a)*v) = v by field_simp [sub_ne_zero.mpr hab.ne']] at e
  simpa using e

theorem step {F : Body ℕ β α} {s : ℝ → β} {a b : ℝ} {f : α → Option ℝ} {v : ℝ}
    (n : ℕ) (t : ℝ → β) (d e c u l r : ℝ) (strict advance : Bool)
    (hau : a ≤ u) (hub : u ≤ b) (hu : u = max a (min b c))
    (hv : (b-a)⁻¹ * ((u-a)*l + (b-u)*r) = v)
    (exit : ∀ x, read (product F id 0 (s x)) f = some (if advance then r else l))
    (row : ∀ x j (k : β → Option (D α)),
      read ((F (fun z => k z.2)).bind (· (j+1, s x))) f =
        if (if strict then x < c else x ≤ c) ↔ advance = true then
          read (Convolution.law (Uniform.pdf d e)) (fun y => read (k (t y)) f)
        else read (k (s x)) f)
    (tail : Summary F n t d e f (if advance then l else r)) :
    Summary F (n+1) s a b f v := by
  let p (x : ℝ) := if strict then x < c else x ≤ c
  have held (x : ℝ) (hx : ¬(p x ↔ advance = true)) (j : ℕ) :
      read (product F id j (s x)) f = some (if advance then r else l) := by
    induction j with
    | zero => exact exit x
    | succ j ih => exact (row x j (product F id j)).trans ((if_neg hx).trans ih)
  have split (x : ℝ) :
      read (product F id (n+1) (s x)) f = some (if p x then l else r) := by
    refine (row x n (product F id n)).trans ?_
    by_cases h : p x ↔ advance = true
    · rw [if_pos h]
      simp only [h]
      exact tail
    · rw [if_neg h, held x h]
      cases advance <;> simp_all only [Bool.false_eq_true, iff_false, iff_true, not_not, if_true, if_false,
        ite_true, ite_false]
  unfold Summary
  simp_rw [split]
  rw [← hv]
  apply weightedOn a b u l r p hau hub
  · intro x ha hx
    rw [hu] at hx
    have h := (lt_min_iff.mp ((lt_max_iff.mp hx).resolve_left (not_lt.mpr ha.le))).2
    cases strict <;> simp [p, h, h.le]
  · intro x hx hb
    rw [hu] at hx
    have h := (min_lt_iff.mp (max_lt_iff.mp hx).2).resolve_left (not_lt.mpr hb.le)
    cases strict <;> simp [p, h, h.le]

#qsym_check_axioms start
#qsym_check_axioms startReal
#qsym_check_axioms finish
#qsym_check_axioms step

macro "qsym_refresh_start " a:term:max b:term:max : tactic => `(tactic| (
  simp only [OrderedPath.downValue, Tensor.pairValue, Option.some_bind, Option.map_some',
    TransitionTable.nil, TransitionTable.cons]
  -- A real-valued seed may still contain the casts from an integer literal.
  first
    | apply RefreshTable.start $a $b
    | apply RefreshTable.startReal $a $b
    | (simp only [Functions.castQR, Functions.castZQ, Functions.castNZ, Function1.apply,
          if_true, Option.bind_some, Option.some_bind, Option.map_some', TransitionTable.cons]
       first | apply RefreshTable.start $a $b | apply RefreshTable.startReal $a $b)
  · qsym_uniform_weight $a $b
))

macro "qsym_refresh_exit" : tactic => `(tactic| (
  intro x
  norm_num [OrderedPath.product, Functions.nonzeroZ, Functions.castNZ, Function1.apply,
    Value.not, Binding.conditionalValue, TransitionTable.read_point, Tensor.getValue,
    Tensor.pairValue, TransitionTable.nil, TransitionTable.cons]
))

macro "qsym_refresh_step " n:term:max t:term:max d:term:max e:term:max c:term:max u:term:max
    l:term:max r:term:max s:term:max forward:term:max : tactic => `(tactic| (
  apply RefreshTable.step $n $t $d $e $c $u $l $r $s $forward
  · norm_num
  · norm_num
  · norm_num [max_def, min_def]
  · rfl
  · qsym_refresh_exit
  · intro x j k
    norm_num [Functions.nonzeroZ, Functions.castNZ, Function1.apply, Function2.apply,
      Functions.addN, Functions.mulN, Functions.subN, Functions.addZ, Functions.mulZ,
      Functions.addQ, Functions.mulQ, Functions.castQR, Functions.castZQ,
      TransitionTable.nil, TransitionTable.cons, Value.not, Value.add, Value.mul,
      Binding.conditionalValue, Tensor.getValue, Value.le, Value.lt,
      RefreshTable.readReal, TransitionTable.read_bind, TransitionTable.read_point]
    split_ifs
    all_goals first
    | rfl
    | (rw [TransitionTable.read_bind, Convolution.weight_law (p := Uniform.pdf $d $e)]
       · rfl
       · qsym_uniform_weight $d $e)
    | linarith
))

macro "qsym_refresh_finish" : tactic => `(tactic| (
  apply RefreshTable.finish
  · norm_num
  · qsym_refresh_exit
))

end QSym.Distribution.RefreshTable
