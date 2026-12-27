import QSym.Tensor
import QSym.Binomial
import QSym.Popcount
import QSym.DistributionAtomRows
import QSym.DistributionAtomicKernel

/-!
Short, typed constructors for human-readable endpoints of binding certificates.
All of these expand to syntax. In particular, adding two distributions here
neither merges their atoms nor assumes extensional equality of their measures.
-/
namespace QSym.Readable

noncomputable section
private abbrev E := Binding.Expr
variable {Γ : List Binding.Ty} {a b : Binding.Ty}

abbrev nat (n : ℕ) : E Γ (.scalar .natural) := .scalar (.nat n)
abbrev int (n : ℤ) : E Γ (.scalar .integer) := .scalar (.int n)
abbrev rat (q : ℚ) : E Γ (.scalar .rational) := .scalar (.rat q)
abbrev real (n : ℤ) : E Γ (.scalar .real) := .scalar (.real n)
abbrev ratR (q : ℚ) : E Γ (.scalar .real) := .scalar (.ratR q)
abbrev bool (p : Bool) : E Γ (.scalar .bool) := .scalar (.bool p)
abbrev unit : E Γ .unit := .constant (some ())
abbrev pair (x : E Γ a) (y : E Γ b) : E Γ (.pair a b) := .binary Tensor.pairValue x y
abbrev nilV (t : Binding.Ty) : E Γ (.vector t 0) := .constant Tensor.nilValue
abbrev consV {n : ℕ} (x : E Γ a) (xs : E Γ (.vector a n)) : E Γ (.vector a (n+1)) :=
  .binary Tensor.consValue x xs

abbrev first (x : E Γ (.pair a b)) : E Γ a := .unary (fun x => x.map Prod.fst) x
abbrev rest (x : E Γ (.pair a b)) : E Γ b := .unary (fun x => x.map Prod.snd) x
abbrev getV {n : ℕ} (x : E Γ (.vector a n)) (i : E Γ (.scalar .natural)) : E Γ a := .binary Tensor.getValue x i
abbrev guardV (p : E Γ (.scalar .bool)) (x : E Γ a) : E Γ a := .binary Binding.guardValue p x
abbrev definedV (x : E Γ a) : E Γ (.scalar .bool) := .unary Binding.definedValue x

def vector (t : Binding.Ty) : (xs : List (E Γ t)) → E Γ (.vector t xs.length)
  | [] => nilV t
  | x :: xs => consV x (vector t xs)

abbrev scalar {s : QSym.Ty} (x : QSym.Expr s) : E Γ (.scalar s) := .scalar x
abbrev natR (n : ℕ) : E Γ (.scalar .real) := .scalar (.castQR (.castZQ (.castNZ (.nat n))))
abbrev intR (z : ℤ) : E Γ (.scalar .real) := .scalar (.castQR (.castZQ (.int z)))
abbrev fracR (q : ℚ) : E Γ (.scalar .real) := .scalar (.castQR (.rat q))

private abbrev S (Γ : List Binding.Ty) (s : QSym.Ty) := E Γ (.scalar s)
abbrev castNZ (x : S Γ .natural) : S Γ .integer := .unary Functions.castNZ.apply x
abbrev castZQ (x : S Γ .integer) : S Γ .rational := .unary Functions.castZQ.apply x
abbrev castQR (x : S Γ .rational) : S Γ .real := .unary Functions.castQR.apply x
abbrev castNR (x : S Γ .natural) : S Γ .real := castQR (castZQ (castNZ x))
abbrev castZR (x : S Γ .integer) : S Γ .real := castQR (castZQ x)
abbrev powR (x : S Γ .real) (n : ℕ) : S Γ .real := .unary (Option.map (fun (x : ℝ) => x ^ n)) x
abbrev chooseN (n k : S Γ .natural) : S Γ .natural := .binary Binding.chooseValue n k
abbrev popcount (n : S Γ .natural) : S Γ .natural := .unary Binding.popcountValue n
abbrev invR (x : S Γ .real) : S Γ .real := .unary Value.inv x
abbrev leR (x y : S Γ .real) : S Γ .bool := .binary Value.le x y
abbrev ltR (x y : S Γ .real) : S Γ .bool := .binary Value.lt x y
abbrev both (p q : S Γ .bool) : S Γ .bool := .binary Value.and p q
abbrev either (p q : S Γ .bool) : S Γ .bool := .binary Value.or p q
abbrev negated (p : S Γ .bool) : S Γ .bool := .unary Value.not p
abbrev maskN (p : S Γ .bool) (x : S Γ .natural) : S Γ .natural := .binary Value.mask p x
abbrev maskR (p : S Γ .bool) (x : S Γ .real) : S Γ .real := .binary Value.mask p x
/-! The scalar functions. Their types do not have to be found from the terms around them. -/
abbrev expR (x : S Γ .real) : S Γ .real := .unary Functions.expR.apply x
abbrev castRC (x : S Γ .real) : S Γ .complex := .unary Functions.castRC.apply x
abbrev ltN (x y : S Γ .natural) : S Γ .bool := .binary Functions.ltN.apply x y
abbrev leN (x y : S Γ .natural) : S Γ .bool := .binary Functions.leN.apply x y
abbrev nonzeroN (x : S Γ .natural) : S Γ .bool := .unary Functions.nonzeroN.apply x
abbrev ltZ (x y : S Γ .integer) : S Γ .bool := .binary Functions.ltZ.apply x y
abbrev leZ (x y : S Γ .integer) : S Γ .bool := .binary Functions.leZ.apply x y
abbrev nonzeroZ (x : S Γ .integer) : S Γ .bool := .unary Functions.nonzeroZ.apply x
abbrev ltQ (x y : S Γ .rational) : S Γ .bool := .binary Functions.ltQ.apply x y
abbrev leQ (x y : S Γ .rational) : S Γ .bool := .binary Functions.leQ.apply x y
abbrev nonzeroQ (x : S Γ .rational) : S Γ .bool := .unary Functions.nonzeroQ.apply x
abbrev invQ (x : S Γ .rational) : S Γ .rational := .unary Functions.invQ.apply x
abbrev eqB (x y : S Γ .bool) : S Γ .bool := .binary Functions.eqB.apply x y
abbrev powNN (x y : S Γ .natural) : S Γ .natural := .binary Functions.powNN.apply x y
abbrev powZN (x : S Γ .integer) (y : S Γ .natural) : S Γ .integer := .binary Functions.powZN.apply x y
abbrev powQN (x : S Γ .rational) (y : S Γ .natural) : S Γ .rational := .binary Functions.powQN.apply x y
abbrev powRN (x : S Γ .real) (y : S Γ .natural) : S Γ .real := .binary Functions.powRN.apply x y
abbrev powCN (x : S Γ .complex) (y : S Γ .natural) : S Γ .complex := .binary Functions.powCN.apply x y
abbrev powQZ (x : S Γ .rational) (y : S Γ .integer) : S Γ .rational := .binary Functions.powQZ.apply x y
abbrev powRZ (x : S Γ .real) (y : S Γ .integer) : S Γ .real := .binary Functions.powRZ.apply x y
abbrev powCZ (x : S Γ .complex) (y : S Γ .integer) : S Γ .complex := .binary Functions.powCZ.apply x y
abbrev powerR (x y : S Γ .real) : S Γ .real := .binary Functions.powerR.apply x y
abbrev powerC (x y : S Γ .complex) : S Γ .complex := .binary Functions.powerC.apply x y
abbrev sqrtR (x : S Γ .real) : S Γ .real := .unary Functions.sqrtR.apply x
abbrev sqrtC (x : S Γ .complex) : S Γ .complex := .unary Functions.sqrtC.apply x
abbrev cbrtR (x : S Γ .real) : S Γ .real := .unary Functions.cbrtR.apply x
abbrev expC (x : S Γ .complex) : S Γ .complex := .unary Functions.expC.apply x
abbrev sinR (x : S Γ .real) : S Γ .real := .unary Functions.sinR.apply x
abbrev sinC (x : S Γ .complex) : S Γ .complex := .unary Functions.sinC.apply x
abbrev cosR (x : S Γ .real) : S Γ .real := .unary Functions.cosR.apply x
abbrev cosC (x : S Γ .complex) : S Γ .complex := .unary Functions.cosC.apply x
abbrev sinhR (x : S Γ .real) : S Γ .real := .unary Functions.sinhR.apply x
abbrev sinhC (x : S Γ .complex) : S Γ .complex := .unary Functions.sinhC.apply x
abbrev coshR (x : S Γ .real) : S Γ .real := .unary Functions.coshR.apply x
abbrev coshC (x : S Γ .complex) : S Γ .complex := .unary Functions.coshC.apply x
abbrev tanhR (x : S Γ .real) : S Γ .real := .unary Functions.tanhR.apply x
abbrev tanhC (x : S Γ .complex) : S Γ .complex := .unary Functions.tanhC.apply x
abbrev logR (x : S Γ .real) : S Γ .real := .unary Functions.logR.apply x
abbrev logC (x : S Γ .complex) : S Γ .complex := .unary Functions.logC.apply x
abbrev tanR (x : S Γ .real) : S Γ .real := .unary Functions.tanR.apply x
abbrev tanC (x : S Γ .complex) : S Γ .complex := .unary Functions.tanC.apply x
abbrev asinR (x : S Γ .real) : S Γ .real := .unary Functions.asinR.apply x
abbrev acosR (x : S Γ .real) : S Γ .real := .unary Functions.acosR.apply x
abbrev atanR (x : S Γ .real) : S Γ .real := .unary Functions.atanR.apply x
abbrev asinC (x : S Γ .complex) : S Γ .complex := .unary Functions.asinC.apply x
abbrev acosC (x : S Γ .complex) : S Γ .complex := .unary Functions.acosC.apply x
abbrev atanC (x : S Γ .complex) : S Γ .complex := .unary Functions.atanC.apply x
abbrev asinhR (x : S Γ .real) : S Γ .real := .unary Functions.asinhR.apply x
abbrev acoshR (x : S Γ .real) : S Γ .real := .unary Functions.acoshR.apply x
abbrev atanhR (x : S Γ .real) : S Γ .real := .unary Functions.atanhR.apply x
abbrev asinhC (x : S Γ .complex) : S Γ .complex := .unary Functions.asinhC.apply x
abbrev acoshC (x : S Γ .complex) : S Γ .complex := .unary Functions.acoshC.apply x
abbrev atanhC (x : S Γ .complex) : S Γ .complex := .unary Functions.atanhC.apply x
abbrev exp2R (x : S Γ .real) : S Γ .real := .unary Functions.exp2R.apply x
abbrev log2R (x : S Γ .real) : S Γ .real := .unary Functions.log2R.apply x
abbrev log10R (x : S Γ .real) : S Γ .real := .unary Functions.log10R.apply x
abbrev makeC (x y : S Γ .real) : S Γ .complex := .binary Functions.makeC.apply x y
abbrev reC (x : S Γ .complex) : S Γ .real := .unary Functions.reC.apply x
abbrev imC (x : S Γ .complex) : S Γ .real := .unary Functions.imC.apply x
abbrev absC (x : S Γ .complex) : S Γ .real := .unary Functions.absC.apply x
abbrev argC (x : S Γ .complex) : S Γ .real := .unary Functions.argC.apply x
abbrev cisR (x : S Γ .real) : S Γ .complex := .unary Functions.cisR.apply x
abbrev expiC (x : S Γ .complex) : S Γ .complex := .unary Functions.expiC.apply x
abbrev polarC (x y : S Γ .real) : S Γ .complex := .binary Functions.polarC.apply x y
abbrev atan2R (x y : S Γ .real) : S Γ .real := .binary Functions.atan2R.apply x y
abbrev floorR (x : S Γ .real) : S Γ .integer := .unary Functions.floorR.apply x
abbrev ceilR (x : S Γ .real) : S Γ .integer := .unary Functions.ceilR.apply x
abbrev roundR (x : S Γ .real) : S Γ .integer := .unary Functions.roundR.apply x
abbrev signR (x : S Γ .real) : S Γ .integer := .unary Functions.signR.apply x
abbrev isIntR (x : S Γ .real) : S Γ .bool := .unary Functions.isIntR.apply x
abbrev minR (x y : S Γ .real) : S Γ .real := .binary Functions.minR.apply x y
abbrev maxR (x y : S Γ .real) : S Γ .real := .binary Functions.maxR.apply x y
abbrev hypotR (x y : S Γ .real) : S Γ .real := .binary Functions.hypotR.apply x y
abbrev gcdZ (x y : S Γ .integer) : S Γ .natural := .binary Functions.gcdZ.apply x y
abbrev makeQ (x y : S Γ .integer) : S Γ .rational := .binary Functions.makeQ.apply x y
abbrev numQ (x : S Γ .rational) : S Γ .integer := .unary Functions.numQ.apply x
abbrev denQ (x : S Γ .rational) : S Γ .natural := .unary Functions.denQ.apply x
abbrev erfR (x : S Γ .real) : S Γ .real := .unary Functions.erfR.apply x
abbrev erfcR (x : S Γ .real) : S Γ .real := .unary Functions.erfcR.apply x
abbrev gammaR (x : S Γ .real) : S Γ .real := .unary Functions.gammaR.apply x
abbrev lgammaR (x : S Γ .real) : S Γ .real := .unary Functions.lgammaR.apply x
abbrev gammaC (x : S Γ .complex) : S Γ .complex := .unary Functions.gammaC.apply x
abbrev subN (x y : S Γ .natural) : S Γ .natural := .binary Functions.subN.apply x y
abbrev floorN (x : S Γ .real) : S Γ .natural := .unary Functions.floorN.apply x
abbrev divN (x y : S Γ .natural) : S Γ .natural := .binary Functions.divN.apply x y
abbrev logN (x y : S Γ .natural) : S Γ .natural := .binary Functions.logN.apply x y
abbrev erfiR (x : S Γ .real) : S Γ .real := .unary Functions.erfiR.apply x

scoped instance : Add (S Γ .natural) := ⟨.binary Functions.addN.apply⟩
scoped instance : Add (S Γ .integer) := ⟨.binary Functions.addZ.apply⟩
scoped instance : Add (S Γ .rational) := ⟨.binary Functions.addQ.apply⟩
scoped instance : Add (S Γ .real) := ⟨.binary Value.add⟩
scoped instance : Mul (S Γ .natural) := ⟨.binary Functions.mulN.apply⟩
scoped instance : Mul (S Γ .integer) := ⟨.binary Functions.mulZ.apply⟩
scoped instance : Mul (S Γ .rational) := ⟨.binary Functions.mulQ.apply⟩
scoped instance : Mul (S Γ .real) := ⟨.binary Value.mul⟩

/-- Name a bound variable while retaining the scope check of the typed AST. -/
abbrev lam (t : Binding.Ty) (body : Binding.Var (t :: Γ) t → E (t :: Γ) b) :
    E Γ (.arrow t b) := .lam (body .here)
abbrev useVar (x : Binding.Var Γ a) : E Γ a := .var x
abbrev setOfVars (t : Binding.Ty) (body : Binding.Var (t :: Γ) t → E (t :: Γ) (.scalar .bool)) :
    E Γ (.set t) := .set (body .here)
abbrev app (f : E Γ (.arrow a b)) (x : E Γ a) : E Γ b := .app f x
abbrev choose (p : E Γ (.scalar .bool)) (x y : E Γ a) : E Γ a := .conditional p x y

/-- Arguments precede the value operation so the elaborator knows its domain. -/
abbrev unary (t : Binding.Ty) (x : E Γ a) (f : Option a.denote → Option t.denote) :
    E Γ t := .unary f x
abbrev binary (t : Binding.Ty) (x : E Γ a) (y : E Γ b)
    (f : Option a.denote → Option b.denote → Option t.denote) : E Γ t := .binary f x y

abbrev δ (x : E Γ a) : E Γ (.distribution a) := .unary Distribution.diracValue x
abbrev zeroD (t : Binding.Ty) : E Γ (.distribution t) := .constant Distribution.zeroValue
abbrev lebesgueD : E Γ (.distribution (.scalar .real)) := .constant Distribution.lebesgueValue
abbrev addD (x y : E Γ (.distribution a)) : E Γ (.distribution a) :=
  .binary Distribution.addValue x y
abbrev scaleD (w : E Γ (.scalar .real)) (d : E Γ (.distribution a)) : E Γ (.distribution a) :=
  .binary Distribution.scaleValue w d
abbrev scaleRatD (q : ℚ) (d : E Γ (.distribution a)) : E Γ (.distribution a) := scaleD (ratR q) d
scoped infixl:65 " +ᴰ " => addD
scoped infixr:70 " •ᴰ " => scaleRatD

abbrev weightD (f : E Γ (.arrow a (.scalar .real))) (d : E Γ (.distribution a)) :
    E Γ (.distribution a) := .binary Distribution.weightValue f d
abbrev massD (d : E Γ (.distribution a)) : E Γ (.scalar .real) := .unary Distribution.massValue d
abbrev bindD (d : E Γ (.distribution a)) (f : E Γ (.arrow a (.distribution b))) :
    E Γ (.distribution b) := .binary Distribution.bindValue d f
abbrev bindRealD (d : E Γ (.distribution a)) (f : E Γ (.arrow a (.distribution (.scalar .real)))) :
    E Γ (.distribution (.scalar .real)) := .binary Distribution.GraphFibre.realBindValue d f
abbrev integralD (f : E Γ (.arrow (.scalar .real) (.distribution a))) :
    E Γ (.distribution a) := .unary Distribution.integralValue f
abbrev integralRealD (f : E Γ (.arrow (.scalar .real) (.distribution (.scalar .real)))) :
    E Γ (.distribution (.scalar .real)) := .unary Distribution.GraphFibre.realIntegralValue f
abbrev sumNatD (f : E Γ (.arrow (.scalar .natural) (.distribution a))) :
    E Γ (.distribution a) := .unary Distribution.sumNatValue f
abbrev sumIntD (f : E Γ (.arrow (.scalar .integer) (.distribution a))) :
    E Γ (.distribution a) := .unary Distribution.sumValue f
abbrev fixedD (f : E Γ (.arrow (.distribution a) (.distribution a))) :
    E Γ (.distribution a) := .unary Distribution.Atomic.fixedValue f
abbrev kernelD (f : E Γ (.arrow (.arrow a (.distribution b)) (.arrow a (.distribution b)))) :
    E Γ (.arrow a (.distribution b)) := .unary Distribution.Atomic.functionValue f

end
end QSym.Readable
