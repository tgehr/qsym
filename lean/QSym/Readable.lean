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
abbrev expR (x : S Γ .real) : S Γ .real := .unary Functions.expR.apply x
abbrev invR (x : S Γ .real) : S Γ .real := .unary Value.inv x
abbrev leR (x y : S Γ .real) : S Γ .bool := .binary Value.le x y
abbrev ltR (x y : S Γ .real) : S Γ .bool := .binary Value.lt x y
abbrev both (p q : S Γ .bool) : S Γ .bool := .binary Value.and p q
abbrev either (p q : S Γ .bool) : S Γ .bool := .binary Value.or p q
abbrev negated (p : S Γ .bool) : S Γ .bool := .unary Value.not p
abbrev maskN (p : S Γ .bool) (x : S Γ .natural) : S Γ .natural := .binary Value.mask p x
abbrev maskR (p : S Γ .bool) (x : S Γ .real) : S Γ .real := .binary Value.mask p x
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
