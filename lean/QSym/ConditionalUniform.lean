import QSym.UniformMellin
import QSym.MarkedSpline

/-! A checked interval draw with a nonnegative random upper endpoint.
The continuation is tested at every input. The formula for its score is
needed only on the nonnegative half-line. -/
noncomputable section
namespace QSym.Distribution.Uniform.Mellin.Conditional
open MeasureTheory

abbrev Marked := Option (D (D ℝ))

def test (d : Marked) (f : D ℝ → ℝ) :=
  d.bind fun t => integrate t (fun v => some (f v))

def run (n : ℕ) (c x : ℝ) (d : Marked) :=
  ∀ f : D ℝ → ℝ, Bounded (fun y => f (.dirac y)) →
    ∃ r, test d f = some r ∧ (0 ≤ x → r = average^[n] (fun y => f (.dirac y)) (c*x))

theorem done (c x y : ℝ) (h : y = c*x) : run 0 c x (some (.dirac (.dirac y))) := by
  subst y
  exact fun f _ => ⟨_,rfl,fun _ => rfl⟩

private theorem pairing {α β : Type} (d : Option (D α)) (k : α → Option (D β))
    (f : β → Option ℝ) :
    ((bindValue d (some k)).bind fun a => integrate a f) =
      (d.bind fun a => integrate a (fun x => (k x).bind fun b => integrate b f)) := by
  cases d with
  | none => rfl
  | some d => exact integrate_bind d k f

/-- Draw from [0,s] and apply a continuation whose score is known
on the support. Keep totality separate from the support calculation. -/
private theorem layer (n : ℕ) (c s : ℝ) (hs : 0 < s)
    (k : ℝ → Marked) (hk : ∀ y, run n c y (k y)) (f : D ℝ → ℝ)
    (hf : Bounded (fun y => f (.dirac y))) :
    test (bindValue (Convolution.law (Uniform.pdf 0 s)) (some k)) f =
      some (average^[n+1] (fun y => f (.dirac y)) (c*s)) := by
  let g := average^[n] (fun y => f (.dirac y))
  have hg : Score g := (Score.iterate (Or.inl hf) n)
  have h := draw 0 s (s := s) (p := fun y => some (Uniform.pdf 0 s y))
    (fun _ => rfl) (Or.inl ⟨rfl,rfl,hs⟩) _ (hg.scale c)
  rw [Convolution.weight_law (p := Uniform.pdf 0 s) (fun _ => rfl),
      scale_iterate, Function.iterate_one] at h
  rw [Function.iterate_succ_apply', show average^[n] (fun y => f (.dirac y)) = g from rfl]
  refine Eq.trans ?_ h
  rw [test, pairing]
  change partialIntegral volume (fun y => Value.mul (some (Uniform.pdf 0 s y)) (test (k y) f)) =
    partialIntegral volume (fun y => Value.mul (some (Uniform.pdf 0 s y)) (some (g (c*y))))
  apply congrArg (partialIntegral volume)
  funext y
  obtain ⟨r,he,hr⟩ := hk y f hf
  rw [he]
  by_cases hy : 0 ≤ y
  · rw [hr hy]
  · simp [Uniform.pdf,Set.indicator,hy,Value.mul]

def source (s : ℝ) : Marked :=
  if 0 ≤ s then
    bindValue (if s = 0 then some (.dirac 0) else Convolution.law (Uniform.pdf 0 s))
      (some fun y => some (.dirac (.dirac y)))
  else some (.dirac .zero)

def unpack (k : ℝ → Marked) (r : D ℝ) : Marked :=
  Binding.conditionalValue (Value.not (Value.nonzero (massValue (some r))))
    (some (.dirac .zero)) (bindValue (some r) (some k))

private theorem join (d : Option (D ℝ)) (k : ℝ → Marked) (f : D ℝ → ℝ) :
    test (bindValue (bindValue d (some fun y => some (.dirac (.dirac y)))) (some (unpack k))) f =
    test (bindValue d (some k)) f := by
  rw [test, test, pairing, pairing, pairing]
  have h (x : ℝ) : unpack k (.dirac x) = k x := by
    change Binding.conditionalValue (Value.not (Value.nonzero (some (1:ℝ))))
      (some (.dirac .zero)) (k x) = k x
    norm_num [Binding.conditionalValue, Value.nonzero, Value.not]
  change (d.bind fun a => integrate a fun x => test (unpack k (.dirac x)) f) =
    (d.bind fun a => integrate a fun x => test (k x) f)
  simp_rw [h]

theorem next (n : ℕ) (c a x : ℝ) {m : Marked} {k : ℝ → Marked}
    (ha : 0 < a) (hm : m = source (a*x)) (hk : ∀ y, run n c y (k y)) :
    run (n+1) (c*a) x (bindValue m (some (unpack k))) := by
  subst m
  intro f hf
  rw [source]
  split
  next hx =>
    rw [join]
    by_cases hz : a*x = 0
    · rw [if_pos hz, mul_assoc, hz]
      obtain ⟨v,he,hv⟩ := hk 0 f hf
      refine ⟨v,he,fun _ => ?_⟩
      rw [hv le_rfl, Function.iterate_succ_apply', mul_zero]
      have hav (p : ℝ → ℝ) : average p 0 = p 0 := by
        rw [average,Uniform.pairing zero_le_one]
        simp [intervalIntegral.integral_const]
      exact (hav _).symm
    · rw [if_neg hz]
      exact ⟨_,layer n c _ (lt_of_le_of_ne hx (Ne.symm hz)) k hk f hf, fun _ => by rw [mul_assoc]⟩
  next hx =>
    have h : unpack k .zero = some (.dirac .zero) := by
      change Binding.conditionalValue (Value.not (Value.nonzero (some (0:ℝ))))
        (some (Presentation.dirac (Presentation.zero : D ℝ))) (bindValue (some .zero) (some k)) = some (.dirac .zero)
      norm_num [Binding.conditionalValue, Value.nonzero, Value.not]
    change ∃ r, test (unpack k .zero) f = some r ∧ _
    rw [h]
    exact ⟨f Presentation.zero,rfl,fun h0 => (hx (mul_nonneg ha.le h0)).elim⟩

theorem law (n : ℕ) (c s : ℝ) {w : ℝ → Option ℝ} {k : ℝ → Marked} {v : ℝ}
    (hs : 0 < s) (hv : v ≠ 0) (he : c*s = v)
    (hw : ∀ y, w y = some (Uniform.pdf 0 s y)) (hk : ∀ y, run n c y (k y)) :
    MarkedBoundedEq (bindValue (weightValue (some w) lebesgueValue) (some k))
      (withFailure (Convolution.law (density n v)) 0) := by
  intro f hf hb
  rw [Convolution.weight_law hw, Marks.with_failure_zero, transport hv ⟨hf,hb⟩, ←he]
  exact layer n c s hs k hk f ⟨hf,hb⟩

#qsym_check_axioms law
#qsym_check_axioms next
#qsym_check_axioms done
end QSym.Distribution.Uniform.Mellin.Conditional

namespace QSym.Distribution.Uniform.Mellin.Conditional

macro "qsym_conditional_uniform " n:term:max c:term:max s:term:max y:ident : tactic => `(tactic| (
  qsym_uniform_eval
  refine law $n $c $s (by norm_num) (by norm_num) (by norm_num) ?_ ?_
  · qsym_uniform_weight (0) $s
  intro $y:ident
))

macro "qsym_conditional_step " n:term:max c:term:max a:term:max x:ident y:ident : tactic => `(tactic| (
  refine Conditional.next $n $c $a $x:ident (by norm_num) ?_ ?_
  · norm_num [source, Functions.castQR, Functions.castZQ, Functions.castNZ, Function1.apply,
      Value.le, Value.nonzero, Value.not, Binding.conditionalValue, zeroValue]
    split_ifs with h z
    · rfl
    · congr 1
      apply Convolution.weight_law
      intro t
      by_cases l : 0 ≤ t <;> by_cases u : t ≤ ($a : ℝ) * $x:ident <;>
        (try simp only [one_mul] at u) <;>
        simp [Value.mask, Value.inv, z, Uniform.pdf, Set.indicator, l, u]
    · rfl
  intro $y:ident
))

macro "qsym_conditional_done " c:term:max x:ident : tactic => `(tactic| (
  norm_num [Functions.castQR, Functions.castZQ, Functions.castNZ, Function1.apply]
  refine Conditional.done $c $x:ident _ ?_
  ring
))

end QSym.Distribution.Uniform.Mellin.Conditional
