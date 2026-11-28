import QSym.DistributionGraphRange
import QSym.DistributionRootCover

/-! Complete finite fibres of rational polynomial graphs. The certificate accounts for
each real preimage before evaluating the source predicate and the inverse Jacobian. -/
noncomputable section
namespace QSym.Distribution.GraphFibre
open Set StepSource

namespace RationalLevel

theorem sameValues {p q : List ℚ} (check : polyZero (polyAdd p (polyScale (-1) q)) = true) (x : ℝ) :
    polyEval p x = polyEval q x := by
  have h := polyEval_zero check x
  simp [polyEval_add, polyEval_scale] at h
  linarith

theorem coefficients {f : ℝ → Option ℝ} {p : List ℚ} (q : List ℚ)
    (source : PolynomialOn (fun _ => True) f p) (check : polyZero (polyAdd p (polyScale (-1) q)) = true) :
    PolynomialOn (fun _ => True) f q :=
  ⟨fun x hx => (source.equation x hx).trans (congrArg some (sameValues check x))⟩

/-- Each real zero must occur in the rational list; multiplicities do not form new points. -/
def Zeros (p roots : List ℚ) : Prop :=
  ∀ x : ℝ, polyEval p x = 0 ↔ x ∈ roots.map (fun r : ℚ => (r : ℝ))

theorem empty (p : List ℚ) (neg : Bool) (c : ℚ)
    (check : Coordinates.Grid.Lower.evenLower true
      (polyTranslate c (if neg then polyScale (-1) p else p)) = true) : Zeros p [] := by
  let t := if neg then polyScale (-1) p else p
  have bound : Coordinates.Grid.Lower true (fun x => some (polyEval t x)) :=
    Coordinates.Grid.Lower.centered true c ⟨fun _ _ => rfl⟩ check
  intro x
  have hb : 0 < polyEval t x := bound x _ rfl
  cases neg <;> simp_all [t, polyEval_scale] <;> linarith

private theorem linear {p q : List ℚ} {r : ℚ}
    (check : polyZero (polyAdd p (polyScale (-1) (polyMul [-r,1] q))) = true) (x : ℝ) :
    polyEval p x = 0 ↔ x = (r:ℝ) ∨ polyEval q x = 0 := by
  rw [sameValues check, polyEval_mul, mul_eq_zero]
  simp only [polyEval, Rat.cast_neg, Rat.cast_one, mul_zero, add_zero, mul_one]
  rw [neg_add_eq_zero, eq_comm (a := (r : ℝ))]

theorem factor {p q roots : List ℚ} (r : ℚ) (tail : Zeros q roots)
    (check : polyZero (polyAdd p (polyScale (-1) (polyMul [-r,1] q))) = true) : Zeros p (r::roots) := by
  intro x
  simp only [linear check, tail x, List.map_cons, List.mem_cons]

theorem repeatRoot {p q roots : List ℚ} (r : ℚ) (tail : Zeros q (r::roots))
    (check : polyZero (polyAdd p (polyScale (-1) (polyMul [-r,1] q))) = true) : Zeros p (r::roots) := by
  intro x
  simp only [linear check, tail x, List.map_cons, List.mem_cons, ← or_assoc, or_self]

theorem cover {p level roots : List ℚ} (y : ℚ) (zeros : Zeros level roots)
    (eq : polyZero (polyAdd (polyAdd p [-y]) (polyScale (-1) level)) = true)
    (sorted : roots.Sorted (· < ·)) : RootCover univ (polyEval p) y (roots.map fun r : ℚ => (r : ℝ)) := by
  refine ⟨sorted.map (fun r : ℚ => (r : ℝ)) (fun a b h => (Rat.cast_lt).mpr h), ?_⟩
  intro x
  rw [← zeros x, ← sameValues eq]
  simp only [polyEval_add, polyEval, Rat.cast_neg, mul_zero, add_zero, mem_univ, true_and]
  constructor <;> intro h <;> linarith

/-- The finite sum keeps the source mask outside the reciprocal derivative. -/
def Sum (p : List ℚ) (sel : ℝ → Option Bool) (roots : List ℚ) (v : Option ℝ) : Prop :=
  (roots.map fun r : ℚ => (r : ℝ)).foldr (fun x acc =>
    Value.add (Value.mask (sel x) (Value.inv (some |deriv (polyEval p) x|))) acc) (some 0) = v

theorem sumNil (p : List ℚ) (sel : ℝ → Option Bool) : Sum p sel [] (some ((0 : ℤ) : ℝ)) := by
  simp [Sum]

def Jacobian (m : ℚ) (v : Option ℝ) : Prop := Value.inv (some |(m : ℝ)|) = v

theorem regular (m j : ℚ) (v : Option ℝ) (nz : m ≠ 0) (hj : |m|⁻¹ = j)
    (out : v = some (j : ℝ)) : Jacobian m v := by
  subst v j
  simp [Jacobian, Value.inv, nz, Rat.cast_abs]

theorem singular : Jacobian 0 none := by simp [Jacobian, Value.inv]

def Slopes (p d : List ℚ) : Prop := ∀ x, deriv (polyEval p) x = polyEval d x

theorem slopes (p d : List ℚ) (check : polyZero (polyAdd (polyDerivative p) (polyScale (-1) d)) = true) :
    Slopes p d := fun x => (polyEval_hasDerivAt p x).deriv.trans (sameValues check x)

/-- Each Horner step compares just one rational multiply-add. -/
theorem horner (c a t v : ℚ) {p : List ℚ} (step : c + a*t = v) (tail : polyEvalQ p a = t) :
    polyEvalQ (c::p) a = v := by rw [polyEvalQ, tail, step]

def SlopeAt (p : List ℚ) (a m : ℚ) : Prop := deriv (polyEval p) (a : ℝ) = (m : ℝ)

theorem slopeAt {p d : List ℚ} (a m : ℚ) (slope : Slopes p d) (value : polyEvalQ d a = m) :
    SlopeAt p a m := by rw [SlopeAt, slope, ← polyEvalQ_cast, value]

theorem sumCons {p roots : List ℚ} {a m : ℚ} {pred : ℝ → Option Bool}
    (slope : SlopeAt p a m) (u : Option ℝ) (sample : u = some (a : ℝ))
    {j v : Option ℝ} (weight : Jacobian m j) (tail : Sum p pred roots v) :
    Sum p pred (a::roots) (Value.add (Value.mask (u.bind pred) j) v) := by
  subst u
  unfold SlopeAt at slope
  unfold Jacobian at weight
  unfold Sum at tail ⊢
  simp only [List.map_cons, List.foldr_cons, slope, weight, Option.some_bind, tail]

private theorem strictPolynomial (p : List ℚ) (x : ℝ) : HasStrictDerivAt (polyEval p) (deriv (polyEval p) x) x := by
  rw [(polyEval_hasDerivAt p x).deriv]
  exact hasStrictDerivAt_of_hasDerivAt_of_continuousAt
    (Filter.Eventually.of_forall (polyEval_hasDerivAt p)) (polyEval_continuous _).continuousAt

theorem SlopeAt.strict {p : List ℚ} {a m : ℚ} (slope : SlopeAt p a m) :
    HasStrictDerivAt (polyEval p) (m : ℝ) a := slope ▸ strictPolynomial p a

theorem density {f : ℝ → Option ℝ} {p roots : List ℚ} {y : ℚ} (pred : ℝ → Option Bool)
    (query : Option ℝ) (source : PolynomialOn (fun _ => True) f p) (hq : query = some (y : ℝ))
    (fibre : RootCover univ (polyEval p) y (roots.map fun r : ℚ => (r : ℝ))) {v : Option ℝ}
    (result : Sum p pred roots v) :
    densityAtValue (realPushforwardOnValue (some pred) (some f)) query = v := by
  rw [funext (fun x => source.equation x trivial), hq]
  exact (fibre.density pred (polyEval_continuous p).measurable (deriv (polyEval p))
    (fun x _ _ => strictPolynomial p x)).trans result

/-- A disintegration visits each preimage, including the zero-weight atoms. -/
private def atomList (p : List ℚ) (pred : ℝ → Option Bool) (roots : List ℚ) : Option (List (ℝ × ℝ)) :=
  (roots.map fun r : ℚ => (r : ℝ)).mapM fun x =>
    (Value.mask (pred x) (Value.inv (some |deriv (polyEval p) x|))).map (x, ·)

def Atoms (p : List ℚ) (pred : ℝ → Option Bool) (roots : List ℚ) (v : Option (D ℝ)) : Prop :=
  (atomList p pred roots).map presentation = v

private theorem atomList_cons (p : List ℚ) (pred : ℝ → Option Bool) (a : ℚ) (rs : List ℚ) :
    atomList p pred (a::rs) =
      (Value.mask (pred a) (Value.inv (some |deriv (polyEval p) a|))).bind fun j =>
        (atomList p pred rs).map (((a:ℝ),j) :: ·) := by
  simp only [atomList, List.map_cons, List.mapM_cons, Option.bind_map]
  cases Value.mask (pred a) (Value.inv (some |deriv (polyEval p) a|)) <;> simp
  rw [Option.map_eq_bind]
  rfl

theorem oneAtom {p : List ℚ} (pred : ℝ → Option Bool) {a m : ℚ} (slope : SlopeAt p a m)
    (u : Option ℝ) (sample : u = some (a : ℝ)) {j : Option ℝ} (weight : Jacobian m j) :
    Atoms p pred [a] (scaleValue (Value.mask (u.bind pred) j) (diracValue u)) := by
  subst u
  unfold SlopeAt at slope
  unfold Jacobian at weight
  unfold Atoms
  rw [atomList_cons, slope, weight]
  change ((Value.mask (pred a) j).bind fun k => some [((a:ℝ),k)]).map presentation =
    scaleValue (Value.mask (pred a) j) (some (.dirac (a:ℝ)))
  cases Value.mask (pred a) j <;> rfl

theorem consAtom {p roots : List ℚ} {pred : ℝ → Option Bool} {a b m : ℚ} (slope : SlopeAt p a m)
    (u : Option ℝ) (sample : u = some (a : ℝ)) {j : Option ℝ} (weight : Jacobian m j)
    {v : Option (D ℝ)} (tail : Atoms p pred (b::roots) v) :
    Atoms p pred (a::b::roots) (addValue (scaleValue (Value.mask (u.bind pred) j) (diracValue u)) v) := by
  subst u
  unfold SlopeAt at slope
  unfold Jacobian at weight
  unfold Atoms at tail ⊢
  rw [← tail, atomList_cons p pred a, atomList_cons p pred b, slope, weight]
  change _ = addValue (scaleValue (Value.mask (pred a) j) (some (.dirac (a:ℝ)))) _
  cases Value.mask (pred a) j <;> cases Value.mask (pred b) (Value.inv (some |deriv (polyEval p) b|)) <;>
    cases atomList p pred roots <;> rfl

theorem masked {f : ℝ → Option ℝ} {p roots : List ℚ} {y : ℚ} (pred : ℝ → Option Bool)
    (query : Option ℝ) (source : PolynomialOn (fun _ => True) f p) (hq : query = some (y : ℝ))
    (cover : RootCover univ (polyEval p) y (roots.map fun r : ℚ => (r : ℝ))) {v : Option (D ℝ)}
    (result : Atoms p pred roots v) :
    ((maskedKernel (some pred) (some f)).bind fun k => query.bind k) = v := by
  rw [funext (fun x => source.equation x trivial), hq, maskedKernel_total _ _ (polyEval_continuous p).measurable]
  simp only [Option.some_bind]
  rw [cover.masked pred (deriv (polyEval p)) (fun x _ _ => strictPolynomial p x)]
  exact result

theorem fibre {f : ℝ → Option ℝ} {p roots : List ℚ} {y : ℚ} (query : Option ℝ)
    (source : PolynomialOn (fun _ => True) f p) (hq : query = some (y : ℝ))
    (cover : RootCover univ (polyEval p) y (roots.map fun r : ℚ => (r : ℝ))) {v : Option (D ℝ)}
    (result : Atoms p (fun _ => some true) roots v) :
    value (some f) query = v := by
  rw [funext (fun x => source.equation x trivial), hq, value_total _ (polyEval_continuous p).measurable]
  rw [cover.atoms (deriv (polyEval p)) (fun x _ => strictPolynomial p x)]
  exact result

end RationalLevel
end QSym.Distribution.GraphFibre
