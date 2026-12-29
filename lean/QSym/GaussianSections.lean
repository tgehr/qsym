import QSym.GaussianJointMoment
import QSym.DistributionIntegralCertificate
import QSym.DrawImage

/-! Products of independently restricted Gaussian coordinates. Keep all
comparisons at the point of return for distribution equality. In particular
we do not permute partial integrals or discard endpoints for arbitrary
tests. The scalar, everywhere-defined affine scores are where endpoints
may be ignored and the integrals factor. -/
noncomputable section
namespace QSym.Distribution.Gaussian.Sections
open MeasureTheory SampleTrace JointTriple

structure Cut where
  m : ℝ
  v : ℝ
  keep : ℝ → Bool
  mass : ℝ
  avg : ℝ
  pos : 0 < mass
  line (p q : ℝ) : Affine.expect m v
    (fun x => some (if keep x then p*x+q else 0)) = some (mass * (p*avg+q))

def whole (m v : ℝ) (hv : 0 < v) : Cut :=
  ⟨m, v, fun _ => true, 1, m, one_pos, fun p q => by simpa using linear m v p q hv⟩

def test (strict : Bool) (d : ℝ) :=
  if strict then decide (0 < d) else decide (0 ≤ d)

def restrict (strict : Bool) (m v s t : ℝ) (hv : 0 < v) (hs : s ≠ 0) : Cut :=
  ⟨m, v, fun x => test strict (s*x+t), 1 - error m v s t,
    m + drift m v s t / (1 - error m v s t), (accepted m v s t hv hs).2.2, fun p q => by
      refine Eq.trans ?_ ((truncated m v s t p q hv hs).trans ?_)
      · change partialIntegral volume (fun x => some (pdf m v x *
          (if test strict (s*x+t) then p*x+q else 0))) =
          partialIntegral volume (fun x => some (pdf m v x * (if 0 ≤ s*x+t then p*x+q else 0)))
        refine partialIntegral_congr_away _ _ [-t/s] (fun _ => ⟨_,rfl⟩) (fun _ => ⟨_,rfl⟩) ?_
        intro x hx
        have ne : s*x+t ≠ 0 := fun h => hx _ (List.mem_singleton_self _) ((eq_div_iff hs).2
          (by rw [mul_comm]; linarith))
        cases strict <;> simp [test, le_iff_lt_or_eq, Ne.symm ne]
      · have hp := (accepted m v s t hv hs).2.2
        congr 1
        field_simp
        ring⟩

theorem lt {a b : Option ℝ} {u v d : ℝ} (ha : a = some u) (hb : b = some v) (h : v-u = d) :
    Value.lt a b = some (test true d) := by
  rw [ha,hb,← h]
  simp [Value.lt,test,sub_pos]

theorem le {a b : Option ℝ} {u v d : ℝ} (ha : a = some u) (hb : b = some v) (h : v-u = d) :
    Value.le a b = some (test false d) := by
  rw [ha,hb,← h]
  simp [Value.le,test,sub_nonneg]

variable {α β : Type}

def draw (c : Cut) (k : ℝ → Option (D α)) :=
  bindValue (Convolution.law (pdf c.m c.v)) (some k)

def finish (g : List Bool) (x : α) : Option (D α) :=
  if g.all id then some (.dirac x) else zeroValue

def Read (out : α → β) (d : Option (D β)) (e : Option (D α)) :=
  ∀ (f : β → Option ℝ) (g : α → ℝ), (∀ x, f (out x) = some (g x)) →
    run d f = run e (fun x => some (g x))

variable {out : α → β} {d : Option (D β)} {e : Option (D α)}

theorem readDraw (c : Cut) {k : ℝ → Option (D β)} {l : ℝ → Option (D α)}
    {p : ℝ → Option ℝ} (hp : ∀ x, p x = some (pdf c.m c.v x))
    (h : ∀ x, Read out (k x) (l x)) :
    Read out (bindValue (weightValue (some p) lebesgueValue) (some k)) (draw c l) :=
  fun f g hg => step (SampleTrace.draw hp (fun x => h x f g hg))

theorem point (flags : List Bool) {x : α} (hd : d = some (.dirac (out x)))
    (hf : flags.all id = true) : Read out d (finish flags x) := by
  rw [hd,finish,if_pos hf]
  exact fun _ _ hg => hg x

/-- A failed observation can precede draws in the source. At a fixed
prefix we can still finish the product with zero at every leaf. -/
def Empty (d : Option (D α)) := ∀ g : α → ℝ, run d (fun x => some (g x)) = some 0

theorem emptyDraw (c : Cut) {k : ℝ → Option (D α)} (h : ∀ x, Empty (k x)) :
    Empty (draw c k) := by
  intro g
  refine step ?_
  rw [show (fun x => run (k x) (fun y => some (g y))) = (fun _ => some 0)
    from funext fun x => h x g]
  change partialIntegral volume (fun x => some (pdf c.m c.v x * 0)) = _
  simp only [mul_zero, partialIntegral_zero]

theorem emptyPoint (pre post : List Bool) {x : α} {b : Bool} (hb : b = false) :
    Empty (finish (pre ++ b :: post) x) := by
  simp [finish,hb]
  exact fun _ => rfl

theorem cons {b : Bool} {l : List Bool} (hb : b = true) (hl : l.all id = true) :
    (b :: l).all id = true := by simp [hb,hl]

theorem filter {p : Option Bool} {b : Bool} (hp : p = some b)
    (hz : b = false → Empty e) (h : b = true → Read out d e) :
    Read out (Binding.conditionalValue p d zeroValue) e := by
  rw [hp]
  cases b
  · exact fun _ g _ => (hz rfl g).symm
  · exact h rfl

theorem plain {a : Option (D α)} (h : Read id a e) : TotalEq a e :=
  fun g => h (fun x => some (g x)) g (fun _ => rfl)

theorem marked {a : Option (D (D α))} (h : Read Presentation.dirac a e) :
    TotalEq a (withFailure e 0) := RowImage.marked h

theorem success {a : Option (D (D α))} (h : Read Presentation.dirac a e) :
    TotalEq (bindValue a (some some)) e := RowImage.Maps.success h

private theorem scale_run (s : ℝ) (f : β → Option ℝ) :
    run (scaleValue (some s) d) f = Value.mul (some s) (run d f) := by cases d <;> rfl

theorem Read.scale (h : Read out d e) (s : ℝ) :
    Read out (scaleValue (some s) d) (scaleValue (some s) e) := by
  intro f g hg
  rw [scale_run,scale_run,h f g hg]

def Score (pre : List Bool) (a : Option (D α)) (f : α → ℝ) (z v : ℝ) :=
  0 < z ∧ RawIntegral a f (if pre.all id then z*v else 0)

variable {z v : ℝ} {f : α → ℝ}

theorem leaf (pre : List Bool) {x : α} (h : f x = v) : Score pre (finish pre x) f 1 v := by
  refine ⟨one_pos,?_⟩
  rw [finish,one_mul,h.symm]
  split <;> rfl

theorem advance (c : Cut) (pre : List Bool) (p q : ℝ) {k : ℝ → Option (D α)}
    (h : ∀ x, Score (pre ++ [c.keep x]) (k x) f z (p*x+q)) :
    Score pre (draw c k) f (c.mass*z) (p*c.avg+q) := by
  refine ⟨mul_pos c.pos (h 0).1,step ?_⟩
  change Affine.expect c.m c.v (fun x => run (k x) (fun y => some (f y))) = _
  rw [show (fun x => run (k x) (fun y => some (f y))) =
    (fun x => some (if (pre ++ [c.keep x]).all id then z * (p*x+q) else 0))
    from funext fun x => (h x).2]
  cases he : pre.all id
  · simpa [he] using c.line 0 0
  · simpa [he,mul_add,mul_assoc] using c.line (z*p) (z*q)

theorem constant (c : Cut) (pre : List Bool) (a : ℝ) {k : ℝ → Option (D α)}
    (h : ∀ x, Score (pre ++ [c.keep x]) (k x) f z a) :
    Score pre (draw c k) f (c.mass*z) a := by
  simpa using advance (f := f) (z := z) (k := k) c pre 0 a (by simpa using h)

theorem coordinate (c : Cut) (pre : List Bool) {k : ℝ → Option (D α)}
    (h : ∀ x, Score (pre ++ [c.keep x]) (k x) f z x) :
    Score pre (draw c k) f (c.mass*z) c.avg := by
  simpa using advance (f := f) (z := z) (k := k) c pre 1 0 (by simpa using h)

theorem Score.raw (h : Score [] e f z v) : RawIntegral e f (z*v) := h.2

theorem Score.mass (h : Score [] e (fun _ => 1) z 1) : massValue e = some z := by
  have ht := h.raw
  rw [mul_one] at ht
  exact ht

theorem Read.mass (h : Read out d e) : massValue d = massValue e :=
  h (fun _ => some 1) (fun _ => 1) (fun _ => rfl)

theorem normalized {a : Option (D α)} (h : Read id a e)
    (hm : Score [] e (fun _ => 1) z 1) : Normalized a (scaleValue (some z⁻¹) e) :=
  ⟨z, hm.1, h.mass.trans hm.mass, plain (h.scale _)⟩

theorem normalizedMarked {a : Option (D (D α))} (h : Read Presentation.dirac a e)
    (hm : Score [] e (fun _ => 1) z 1) :
    Normalized a (withFailure (scaleValue (some z⁻¹) e) 0) :=
  ⟨z, hm.1, h.mass.trans hm.mass, marked (h.scale _)⟩

theorem mean {a : Option (D α)} (h : TotalEq a e) (hm : Score [] e (fun _ => 1) z 1)
    (hv : Score [] e f z v) : ConditionalMean a f v :=
  ⟨z, hm.1, h.mass.trans hm.mass, (h f).trans hv.raw⟩

theorem raw {a : Option (D α)} (h : TotalEq a e) (hv : Score [] e f z v) :
    RawIntegral a f (z*v) := (h f).trans hv.raw

#qsym_check_axioms normalized
#qsym_check_axioms normalizedMarked
#qsym_check_axioms mean
#qsym_check_axioms raw
#qsym_check_axioms restrict
#qsym_check_axioms advance
#qsym_check_axioms emptyDraw
#qsym_check_axioms filter
#qsym_check_axioms readDraw
end QSym.Distribution.Gaussian.Sections
