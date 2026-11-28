import QSym.BindingEval
import QSym.DistributionModelBridge

/-! Binding reductions for the ordinary mass rules. Matching the input and
output syntax leaves distribution operands opaque during export checking. -/

namespace QSym.Binding.Reduction

theorem massAdd (u v : Expr Γ (.distribution a)) :
    Reduction (.unary (b := .scalar .real) Distribution.massValue
      (.binary (c := .distribution a) Distribution.addValue u v))
      (.binary Value.add (.unary Distribution.massValue u) (.unary Distribution.massValue v)) :=
  .ofDirect fun ξ ρ => Distribution.mass_addValue (u.evalDirect ξ ρ) (v.evalDirect ξ ρ)

theorem massScale (r : Expr Γ (.scalar .real)) (u : Expr Γ (.distribution a)) :
    Reduction (.unary (b := .scalar .real) Distribution.massValue
      (.binary (c := .distribution a) Distribution.scaleValue r u))
      (.binary Value.mul r (.unary Distribution.massValue u)) :=
  .ofDirect fun ξ ρ => Distribution.mass_scaleValue (r.evalDirect ξ ρ) (u.evalDirect ξ ρ)

theorem massDirac (x : Expr Γ a) :
    Reduction (.unary (b := .scalar .real) Distribution.massValue
      (.unary (b := .distribution a) Distribution.diracValue x))
      (.seq x (.scalar (.real 1))) :=
  .ofDirect fun ξ ρ => Distribution.model_mass_diracValue (x.evalDirect ξ ρ)

theorem massWeightDirac (w : Expr Γ (.arrow a (.scalar .real))) (x : Expr Γ a) :
    Reduction (.unary (b := .scalar .real) Distribution.massValue
      (.binary (c := .distribution a) Distribution.weightValue w (.unary (b := .distribution a) Distribution.diracValue x)))
      (.app w x) :=
  .ofDirect fun ξ ρ => Distribution.model_mass_weight_diracValue (w.evalDirect ξ ρ) (x.evalDirect ξ ρ)

end QSym.Binding.Reduction
