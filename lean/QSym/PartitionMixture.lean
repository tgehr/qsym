import QSym.UniformPartition

/-! Terminal finite mixtures of partitions. Track both the mass and the
integrals of tests defined on all successful tags. Testing a marker by
integrating one of its coordinates can be partial away from these tags,
so equality on total tests alone would be insufficient for expectation. -/
namespace QSym.Distribution.Uniform.Partition
noncomputable section

variable {α β : Type}

def Mixture (tag : α → β) (d : Option (D β)) (e : D α) (z : ℝ) : Prop :=
  massValue d = some z ∧
  ∀ (f : β → Option ℝ) (g : α → ℝ), (∀ x, f (tag x) = some (g x)) →
    (d.bind fun t => integrate t f) = integrate e (fun x => some (g x))

namespace Mixture
variable {k : α → β} {u v : Option (D β)} {d e : D α} {p q : ℝ}

theorem add (l : Mixture k u d p) (r : Mixture k v e q) :
    Mixture k (addValue u v) (.add d e) (p+q) := by
  constructor
  · rw [mass_addValue, l.1, r.1]; rfl
  intro f g hf
  rw [integrate_addValue, l.2 f g hf, r.2 f g hf]; rfl

theorem scale (r : ℝ) (l : Mixture k u d p) :
    Mixture k (scaleValue (some r) u) (.scale r d) (r*p) := by
  constructor
  · rw [mass_scaleValue, l.1]; rfl
  intro f g hf
  rw [integrate_scaleValue, l.2 f g hf]; rfl

theorem piece (a b z : ℝ) {g : ℝ → Option ℝ} {h : ℝ → Option (D α)}
    (hz : 0 < z) (hab : a < b) (hg : ∀ x, g x = some (pdf a b x)) (hh : Total h)
    (pieces : ∀ f, Piece h f (z⁻¹ * (b-a)⁻¹) a b d)
    (hm : integrate d (fun _ => some 1) = some 1) :
    Mixture id (bindValue (weightValue (some g) lebesgueValue) (some h)) (.scale z d) z := by
  constructor
  · unfold massValue
    rw [evaluate hz hab hg hh (pieces (fun _ => 1)), hm]
    simp [Value.mul]
  intro f k hf
  rw [show f = (fun x => some (k x)) from funext hf]
  exact evaluate hz hab hg hh (pieces k)

theorem mark {m : ℝ → Option (D (D α))} {r : Option (D ℝ)}
    (hm : ∀ x, Success (m x))
    (l : Mixture id (bindValue r (some fun x => project (m x))) d p) :
    Mixture Presentation.dirac (bindValue r (some m)) d p := by
  constructor
  · exact (observe hm _ (fun _ => 1) (fun _ => rfl)).trans l.1
  intro f g hf
  exact (observe hm f g hf).trans (l.2 _ g (fun _ => rfl))

theorem raw {s : Option (D α)} (l : Mixture id s d p) : TotalEq s (some d) :=
  fun f => l.2 _ f (fun _ => rfl)

theorem taggedTotal {s : Option (D (D α))} (l : Mixture Presentation.dirac s d p) :
    TotalEq s (withFailure (some d) 0) := by
  intro f
  rw [l.2 _ (fun x => f (.dirac x)) (fun _ => rfl), withFailure, integrate_addValue]
  change _ = Value.add ((bind d (fun x => some (.dirac (.dirac x)))).bind
    fun t => integrate t (fun x => some (f x))) (some (0 * f .zero))
  rw [integrate_bind]
  change _ = Value.add (integrate d (fun x => some (f (.dirac x)))) (some (0 * f .zero))
  rw [zero_mul, Value.add_zero_right]

theorem normal {s t : Option (D α)} (z : ℝ) (hz : 0 < z) (hm : massValue s = some z)
    (h : TotalEq s t) : Normalized s (scaleValue (some z⁻¹) t) := by
  refine ⟨z,hz,hm,fun f => ?_⟩
  rw [integrate_scaleValue, integrate_scaleValue, h f]

theorem normalize_plain {s : Option (D α)} (z : ℝ) (hz : 0 < z) (l : Mixture id s d p)
    (hp : p = z) : Normalized s (scaleValue (some z⁻¹) (some d)) :=
  normal z hz (hp ▸ l.1) l.raw

def CheckedTotalEq (e : Option (D α)) (s t : Option (D (D α))) : Prop :=
  TotalEq s t ∧ TotalEq (bindValue s (some some)) e

def CheckedNormalized (e : Option (D α)) (s t : Option (D (D α))) : Prop :=
  Normalized s t ∧ Normalized (bindValue s (some some)) e

theorem projected {s : Option (D (D α))} (l : Mixture Presentation.dirac s d p) :
    TotalEq (bindValue s (some some)) (some d) := by
  intro f
  have step := l.2 (fun x => integrate x (fun y => some (f y))) f (fun _ => rfl)
  cases s with
  | none => exact step
  | some a => exact (integrate_bind a some (fun x => some (f x))).trans step

theorem tagged {s : Option (D (D α))} (l : Mixture Presentation.dirac s d p) :
    CheckedTotalEq (some d) s (withFailure (some d) 0) := ⟨l.taggedTotal, l.projected⟩

theorem normalize_tagged {s : Option (D (D α))} (z : ℝ) (hz : 0 < z)
    (l : Mixture Presentation.dirac s d p) (hp : p = z) :
    CheckedNormalized (scaleValue (some z⁻¹) (some d)) s
      (withFailure (scaleValue (some z⁻¹) (some d)) 0) := by
  subst p
  have mass := l.projected.mass.trans ((l.2 (fun _ => some 1) (fun _ => 1) (fun _ => rfl)).symm.trans l.1)
  exact ⟨⟨z,hz,l.1,(l.scale z⁻¹).taggedTotal⟩, normal z hz mass l.projected⟩

end Mixture

macro "qsym_mixture_moment" : tactic => `(tactic| (
  simp only [integrate_scaleValue, Option.some_bind, integrate, atom, Value.add, Value.mul]
  all_goals norm_num
))

macro "qsym_partition_tree" : tactic => `(tactic| (
  qsym_uniform_eval
  try simp only [Readable.vector, Readable.nilV, Readable.consV, Readable.pair, eval_mulZ, eval_addZ, Binding.Expr.eval, Binding.Env.cons, Expr.eval,
    Convolution.eval_mul, Convolution.eval_add, Value.add, Value.mul]
))

macro "qsym_partition_branch " a:term:max b:term:max z:term:max : tactic => `(tactic| (
  try
    refine Mixture.mark ?_ ?_
    · intro x
      norm_num [Functions.floorR, Functions.ceilR, Function1.apply, Functions.addZ, Functions.mulZ,
        Function2.apply, Functions.castQR, Functions.castZQ, Functions.castNZ]
      exact ⟨_, rfl⟩
  refine Mixture.piece $a $b $z (by norm_num) (by norm_num) ?_ ?_ ?_ (by qsym_partition_moment)
  · qsym_uniform_weight $a $b
  · qsym_partition_domain
  intro f
))
end
end QSym.Distribution.Uniform.Partition
