module cfinite_recurrence_tests;
import qsym;
import std.exception:enforce;
import std.file:write,mkdirRecurse;
import std.path:buildPath;
import std.stdio:writeln;
import std.string:indexOf;
import std.conv:to;
@safe:
private enum fib="((0,1),(1,1))^n@(0,1)";
private struct Case{ string name,forcing,sort="ℕ",vars; int oracle=-1; long coefficient=2,seed=0; bool solved=true; string condition="n=0",initial,multiplier; uint seedCount=1; long seedStep; }
private Case[] cases(){ return [
 Case("Quadratic","n*n","ℕ","",0),
 Case("Cube","n^3","ℕ","",1),
 Case("Geometric","3^n","ℕ","",2),
 Case("WeightedGeometric","n*2^n","ℕ","",3),
 Case("PolynomialProduct","(n+1)*(n+2)","ℕ","",4),
 Case("GeometricProduct","2^n*3^n","ℕ","",5),
 Case("Fibonacci","get("~fib~",0)","ℕ","",6),
 // Sampling a linear system gives a linear system of the same dimension.
 Case("MatrixStride","get(((0,1),(1,1))^(3*n+1)@(0,1),0)","ℕ","",25),
 Case("MatrixAdvance","get(((0,1),(1,1))^(n+2)@(0,1),0)","ℕ","",26),
 Case("MatrixLag","get(((0,1),(1,1))^(n sub 1)@(0,1),0)","ℕ","",27),
 Case("MatrixDelayedStride","get(((0,1),(1,1))^(2*(n sub 1)+1)@(0,1),0)","ℕ","",28),
 Case("MatrixJordan","get(((1,1),(0,1))^(2*n+1)@(0,1),0)","ℕ","",29),
 Case("MatrixZeroStride","get(((2,),)^(0*n+1)@(1,),0)","ℕ","",30),
 Case("MatrixOddIndex","get(((0,1),(1,1))^(2*n+1)@(0,1),0)","ℕ","",31),
 // The larger independent subtree needs an explicit evaluation proof at
 // both seed indices and at the shifted step.
 Case("SampledTribonacci","get(((0,1,0),(0,0,1),(1,1,1))^(2*n+1)@(0,1,2),0)","ℕ","",32,2,0,true,"n≤1","n","",2,1),
 // Reading every term several times also preserves finite dimensionality.
 Case("PeriodicIndex","n sub (divN(n,3)*3)","ℕ","",45),
 Case("PeriodicPower","3^(n sub (divN(n,3)*3))","ℕ","",46),
 Case("PeriodicMatrix","get(((0,1),(1,1))^(n sub (divN(n,3)*3))@(0,1),0)","ℕ","",47),
 Case("PeriodicOffset","(2*n+1) sub (divN(2*n+1,3)*3)","ℕ","",48),
 Case("DilationQuotient","divN(n,2)","ℕ","",37),
 Case("DilationFloor","floorN(n/3)","ℕ","",38),
 Case("DilationLeft","floorN(1/2*n)","ℕ","",37),
 Case("DilationPower","3^divN(n,2)","ℕ","",39),
 Case("DilationMatrix","get(((0,1),(1,1))^divN(n,2)@(0,1),0)","ℕ","",40),
 Case("DilationCast","(divN(n,3):ℝ)","ℝ","",38),
 Case("DilationCeiling","divN(n+1,2)","ℕ","",41),
 Case("DilationOffset","floorN((2*n+1)/3)","ℕ","",42),
 Case("DilationLag","3^divN(n sub 1,2)","ℕ","",43),
 Case("DilationMatrixOffset","get(((0,1),(1,1))^divN(n+1,2)@(0,1),0)","ℕ","",44),
 // Forcing terms that are no linear system of a few states are summed over
 // the reals.
 Case("SquareIndexMatrix","get(((0,1),(1,1))^(n*n)@(0,1),0)","ℕ","",53),
 Case("FibonacciProduct","get("~fib~",0)*get("~fib~",1)","ℕ","",7),
 Case("Integer","n*n","ℤ","",0,-2,-3),
 Case("RationalCast","3*n*n","ℚ","",8),
 Case("RealCast","n*n","ℝ","",0),
 Case("ComplexCast","n*n","ℂ","",0),
 Case("ZeroCoefficient","n*n","ℕ","",0,0),
 Case("UnitCoefficient","n*n","ℕ","",0,1),
 Case("Symbolic","a*n*n+b^n","ℕ","a:ℕ,b:ℕ"),
 Case("NegativeGeometric","(-2)^n","ℤ","",9),
 Case("ZeroGeometric","0^n","ℕ","",10),
 // The forcing is only defined on the certified tail.
 Case("PartialForcing","n sub 1","ℕ","",15,2,0,true),
 // Translating the origin changes both sides of checked subtraction.
 // The bound must hold throughout the tail, including inside exponents.
 Case("DifferenceProduct","n^2 sub n","ℕ","",33),
 Case("DifferenceAffine","3^((2*n) sub 1)","ℕ","",34),
 Case("DifferenceNested","(n^3 sub n^2) sub (n sub 1)","ℕ","",35),
 Case("DifferenceStride","get(((0,1),(1,1))^((2*n) sub 1)@(0,1),0)","ℕ","",36),
 Case("NonlinearFeedback","f(n sub 1)*f(n sub 1)+n*n","ℕ","",-1,2,1,false),
 Case("ZeroRootTransient","get(((0,1),(0,0))^n@(0,1),0)","ℕ","",11),
 Case("SquarePower","n^2","ℕ","",0),
 Case("SymbolicReal","a*n*n+b^n","ℝ","a:ℝ,b:ℝ"),
 // A forcing that no C-finite model reads: the linear solver leaves its sum.
 Case("Reciprocal","1/(n+1)","ℚ","",-1,2,0,true),
 Case("TwoSeeds","3*n*n","ℕ","",8,4,0,true,"n≤1","n","",2,1),
 Case("ThreeSeeds","n*n","ℤ","",0,-2,4,true,"n<3","n+4","",3,1),
 Case("GeometricPrefix","3^n","ℕ","",2,2,5,true,"n<3","5","",3),
 Case("ProductPrefix","get("~fib~",0)*get("~fib~",1)","ℕ","",7,2,0,true,"n≤1","n","",2,1),
 Case("SymbolicPrefix","a*n^2","ℕ","a:ℕ,b:ℕ",-1,2,0,true,"n≤1","n","2*b",2,1),
 Case("RealPrefix","n*n","ℝ","",0,2,0,true,"n≤1","n","",2,1),
 Case("NestedSeeds","n^2","ℕ","",0,2,4,true,"n<3","if n=1 then 5 else if n=0 then 4 else 6","",3,1),
 // The only seed sits at one: the recursion is solved shifted down to zero.
 Case("MissingZeroSeed","n*n","ℕ","",-1,2,0,true,"n=1","n"),
 Case("LaterSeed","n*n","ℕ","",-1,2,0,false,"n=0 ∨ n=20","n"),
 // The compact quadratic now fits the shifted tail even at this prefix.
 Case("PrefixBoundary","n*n","ℕ","",0,2,0,true,"n≤16","n","",17,1),
 Case("ProductBoundary","n*(n+1)","ℕ","",21,2,0,true,"n≤16","n","",17,1),
 // The recursion that counts from the end of a long prefix has the prefix
 // for its seed alone.
 Case("PrefixBudget","n^8","ℕ","",50,2,0,true,"n≤16","n","",17,1),
 // The powers of an affine index occupy one coordinate per degree.
 Case("SeededCubic","n^3","ℝ","a:ℝ",-1,2,0,true,"n=0","a"),
 Case("PascalCast","(n:ℚ)^5","ℚ","",19),
 // Products through casts are polynomials even when their factors differ.
 Case("PascalReal","((n:ℝ)+1)*((n:ℝ)-1)","ℝ","",23),
 Case("PascalInteger","((n:ℤ)+1)*((n:ℤ)-1)","ℤ","",23),
 Case("PascalRational","((n:ℚ)+1)*((n:ℚ)-1)","ℚ","",23),
 Case("PascalComplex","((n:ℂ)+1)*((n:ℂ)-1)","ℂ","",23),
 Case("PascalMixed","((n:ℝ)-2)*(n+1)","ℝ","",24),
 Case("PascalRealParameters","(a*(n:ℝ)+b)^2","ℝ","a:ℝ,b:ℝ"),
 Case("PascalFifth","n^5","ℕ","",19),
 Case("PascalAffine","(2*n+1)^3","ℕ","",20),
 Case("PascalParameters","(a*n+b)^2","ℕ","a:ℕ,b:ℕ"),
 Case("PolynomialPower","(n*n+1)^3","ℕ","",22),
 Case("RepeatedProduct","n*n*n*n*n","ℕ","",19),
 // The coefficients of a high power of a shifted index are large; the
 // certificate evaluates them.
 Case("OffsetSeventh","(n+16)^7","ℕ","",49),
 Case("OffsetSigned","(n:ℤ)*(n:ℤ)*(n:ℤ)*70000-90000*(n:ℤ)","ℤ","",51),
 Case("StateBudget","(n*n+1)^8","ℕ","",52),
 // Powers at an affine index are geometric. A delayed power at a nonzero
 // rational or real is scaled by its inverse past the delay.
 Case("ShiftedGeometric","2^(n+1)","ℕ","",12),
 Case("ShiftedNegative","(-1)^(n+2)","ℤ","",13,-2,0),
 Case("ShiftedReal","3^(n+1)","ℝ","",14),
 Case("Strided","3^(2*n+1)","ℕ","",16),
 Case("StridedRight","2^((n+1)*2)","ℕ","",17),
 Case("StridedRepeated","3^(n+n+1)","ℕ","",16),
 Case("StridedSigned","(-2)^(2*n+1)","ℤ","",18),
 Case("StridedParameters","a^(b*n+c)","ℕ","a:ℕ,b:ℕ,c:ℕ"),
 Case("NonlinearExponent","2^(n*n)","ℕ","",54),
 Case("DelayedRational","(1/3)^(n sub 1)","ℚ","",-1,2,1,true),
 Case("DelayedReal","(-1/2)^(n sub 2)","ℝ","",-1,2,0,true,"n≤1","n","",2,1)
]; }
// Recursions on several earlier values: a shift register of the last ones
// sits in front of the forcing state.
private struct LagCase{ string name,source,sort; int oracle=-1; bool solved=true,closed; }
private LagCase[] lagCases(){ return [
 LagCase("LagProduct","μ(f:ℕ→ℝ).λ(n:ℕ).if n<2 then n else f(n sub 1)+f(n sub 2)+(n:ℝ)*(n:ℝ)","ℝ",8,true,true),
 LagCase("LagRealProduct","μ(f:ℕ→ℝ).λ(n:ℕ).if n≤1 then n else f(n sub 1)+f(n sub 2)+((n:ℝ)+1)*((n:ℝ)+2)","ℝ",9,true,true),
 LagCase("LagRealPower","μ(f:ℕ→ℝ).λ(n:ℕ).if n≤1 then n else f(n sub 1)+f(n sub 2)+((n:ℝ)+1)^3","ℝ",10,true,true),
 LagCase("LagPascal","μ(f:ℕ→ℕ).λ(n:ℕ).if n<2 then n else f(n sub 1)+f(n sub 2)+n^2","ℕ",8,true,true),
 LagCase("LagIndex","μ(f:ℕ→ℕ).λ(n:ℕ).if n<2 then 1 else f(n sub 1)+f(n sub 2)+n","ℕ",0,true,true),
 LagCase("LagGeometric","μ(f:ℕ→ℝ).λ(n:ℕ).if n<2 then n else f(n sub 1)+f(n sub 2)+2^n","ℝ",1,true,true),
 LagCase("LagWeightedGeometric","μ(f:ℕ→ℕ).λ(n:ℕ).if n<2 then n else f(n sub 1)+2*f(n sub 2)+3^n","ℕ",2,true,true),
 LagCase("SkippedLag","μ(f:ℕ→ℝ).λ(n:ℕ).if n<2 then 1 else 2*f(n sub 2)+n","ℝ",3,true,true),
 LagCase("ThirdLag","μ(f:ℕ→ℤ).λ(n:ℕ).if n<3 then 1 else f(n sub 3)+(-1)^n","ℤ",4,true,true),
 // A third seed beyond the two lags.
 LagCase("LagPrefix","μ(f:ℕ→ℕ).λ(n:ℕ).if n<3 then n else f(n sub 1)+f(n sub 2)+n","ℕ",5,true,true),
 LagCase("LagVariableCoefficient","μ(f:ℕ→ℕ).λ(n:ℕ).if n<2 then 1 else n*f(n sub 2)+n","ℕ",-1,false),
 LagCase("LagShifted","μ(f:ℕ→ℕ).λ(n:ℕ).if n<2 then n else f(n sub 1)+f(n sub 2)+2^(n+1)","ℕ",6,true,true),
 LagCase("LagStrided","μ(f:ℕ→ℕ).λ(n:ℕ).if n<2 then n else f(n sub 1)+2*f(n sub 2)+2^(n*2+1)","ℕ",7,true,true),
 LagCase("LagDelayed","μ(f:ℕ→ℝ).λ(n:ℕ).if n<2 then 0 else (1/2)*f(n sub 1)+(1/2)*f(n sub 2)+(-1/2)^(n sub 1)","ℝ",-1,true,true),
 // Compile all delayed factors in one local coordinate. This also
 // covers geometric forcing whose exponent has a non-unit stride.
 LagCase("LagDifference","μ(f:ℕ→ℕ).λ(n:ℕ).if n≤1 then n else f(n sub 1)+f(n sub 2)+(n^3 sub (3*n))","ℕ",16,true,true),
 LagCase("LagRegisterIndex","μ(f:ℕ→ℕ).λ(n:ℕ).if n≤1 then n else f(n sub 1)+f(n sub 2)+(n sub 2)","ℕ",11,true,true),
 LagCase("LagRegisterProduct","μ(f:ℕ→ℝ).λ(n:ℕ).if n≤1 then n else f(n sub 1)+f(n sub 2)+(n sub 1)*(n sub 2)","ℝ",12,true,true),
 LagCase("LagRegisterMixed","μ(f:ℕ→ℕ).λ(n:ℕ).if n≤1 then n else f(n sub 1)+f(n sub 2)+n*(n sub 1)","ℕ",13,true,true),
 LagCase("LagRegisterAffine","μ(f:ℕ→ℝ).λ(n:ℕ).if n≤1 then n else f(n sub 1)+f(n sub 2)+2^(2*(n sub 1)+1)","ℝ",14,true,true),
 LagCase("LagRegisterGuarded","μ(f:ℕ→ℕ).λ(n:ℕ).if n≤1 then n else f(n sub 1)+f(n sub 2)+guard(defined(n sub 1)∧defined(n sub 2),(n sub 1)*(n sub 2))","ℕ",12,true,true),
 LagCase("LagRegisterZero","μ(f:ℕ→ℕ).λ(n:ℕ).if n≤1 then n else f(n sub 1)+f(n sub 2)+0^(n sub 2)","ℕ",15,true,true),
 // Calls at naturals offset by literals one after the other are calls at
 // their normal form: (n-1)-1 is n-2, and (n+0)-1 and (n+1)-3 are n-1 and n-2.
 LagCase("LagNested","μ(f:ℕ→ℕ).λ(n:ℕ).if n<2 then n else f(n sub 1)+f((n sub 1) sub 1)+2^(n+1)","ℕ",6,true,true),
 LagCase("LagOffsets","μ(f:ℕ→ℕ).λ(n:ℕ).if n<2 then 1 else f((n+0) sub 1)+f((n+1) sub 3)+n","ℕ",0,true,true),
 // A sum over the naturals whose terms are zero from a literal on reads the
 // recursion through its finitely many terms: ∑_{k<2} f(n-1-k) is
 // f(n-1)+f(n-2).
 LagCase("LagSum","μ(f:ℕ→ℕ).λ(n:ℕ).if n<2 then n else (∑(k:ℕ). [k<2]·f(n sub 1 sub k))+2^(n+1)","ℕ",6,true,true),
]; }
private long power(long a,uint n){long r=1;foreach(i;0..n)r*=a;return r;}
private long lagged(int which,uint n){
 long[] f;
 foreach(uint i;0..n+1){
  long v,k=i;
  switch(which){
   case 0:v=i<2?1:f[i-1]+f[i-2]+k; break;
   case 1:v=i<2?k:f[i-1]+f[i-2]+power(2,i); break;
   case 2:v=i<2?k:f[i-1]+2*f[i-2]+power(3,i); break;
   case 3:v=i<2?1:2*f[i-2]+k; break;
   case 4:v=i<3?1:f[i-3]+power(-1,i); break;
   case 5:v=i<3?k:f[i-1]+f[i-2]+k; break;
   case 6:v=i<2?k:f[i-1]+f[i-2]+power(2,i+1); break;
   case 7:v=i<2?k:f[i-1]+2*f[i-2]+power(2,i*2+1); break;
   case 8:v=i<2?k:f[i-1]+f[i-2]+k*k; break;
   case 9:v=i<2?k:f[i-1]+f[i-2]+(k+1)*(k+2); break;
   case 10:v=i<2?k:f[i-1]+f[i-2]+power(k+1,3); break;
   case 11:v=i<2?k:f[i-1]+f[i-2]+k-2; break;
   case 12:v=i<2?k:f[i-1]+f[i-2]+(k-1)*(k-2); break;
   case 13:v=i<2?k:f[i-1]+f[i-2]+k*(k-1); break;
   case 14:v=i<2?k:f[i-1]+f[i-2]+power(2,2*(i-1)+1); break;
   case 15:v=i<2?k:f[i-1]+f[i-2]+(i==2?1:0); break;
   case 16:v=i<2?k:f[i-1]+f[i-2]+power(i,3)-3*k; break;
   default:assert(0);
  }
  f~=v;
 }
 return f[n];
}
private long force(int which,uint n){
 long fibonacci(uint k){
  long a=0,b=1;foreach(i;0..k){auto c=a+b;a=b;b=c;}return a;
 }
 switch(which){
  case 0:return cast(long)n*n;
  case 1:return power(n,3);
  case 2:return power(3,n);
  case 3:return n*power(2,n);
  case 4:return (cast(long)n+1)*(n+2);
  case 5:return power(2,n)*power(3,n);
  case 6:return fibonacci(n);
  case 7:return fibonacci(n)*fibonacci(n+1);
  case 8:return 3*cast(long)n*n;
  case 9:return power(-2,n);
  case 10:return n==0?1:0;
  case 11:return n==1?1:0;
  case 12:return power(2,n+1);
  case 13:return power(-1,n+2);
  case 14:return power(3,n+1);
  case 15:return cast(long)n-1;
  case 16:return power(3,2*n+1);
  case 17:return power(2,(n+1)*2);
  case 18:return power(-2,2*n+1);
  case 19:return power(n,5);
  case 20:return power(2*n+1,3);
  case 21:return n*(n+1);
  case 22:return power(n*n+1,3);
  case 23:return (cast(long)n+1)*(cast(long)n-1);
  case 24:return (cast(long)n-2)*(cast(long)n+1);
  case 25:return fibonacci(3*n+1);
  case 26:return fibonacci(n+2);
  case 27:return fibonacci(n-1);
  case 28:return fibonacci(2*(n-1)+1);
  case 29:return 2*n+1;
  case 30:return 2;
  case 31:return fibonacci(2*n+1);
  case 33:return power(n,2)-n;
  case 34:return power(3,2*n-1);
  case 35:return power(n,3)-power(n,2)-n+1;
  case 36:return fibonacci(2*n-1);
  case 37:return n/2;
  case 38:return n/3;
  case 39:return power(3,n/2);
  case 40:return fibonacci(n/2);
  case 41:return (n+1)/2;
  case 42:return (2*n+1)/3;
  case 43:return power(3,(n-1)/2);
  case 44:return fibonacci((n+1)/2);
  case 45:return n%3;
  case 46:return power(3,n%3);
  case 47:return fibonacci(n%3);
  case 48:return (2*n+1)%3;
  case 49:return power(n+16,7);
  case 50:return power(n,8);
  case 51:return cast(long)n*n*n*70000-90000*cast(long)n;
  case 52:return power(n*n+1,8);
  case 53:return fibonacci(n*n);
  case 54:return power(2,n*n);
  case 32:
   long a=0,b=1,c=2;foreach(i;0..2*n+1){auto d=a+b+c;a=b;b=c;c=d;}return a;
  default:assert(0);
 }
}
int main(string[] args){
 auto dir=args.length>1?args[1]:"build/cfinite-recurrences";mkdirRecurse(dir);
 uint certificates,evaluations;
 foreach(c;cases()){
  auto owner=Session.open();FunctionSyntax s;if(c.vars.length)s.declare(c.vars);
  auto source="μ(f:ℕ→"~c.sort~").λ(n:ℕ).if "~c.condition~" then "~(c.initial.length?"("~c.initial~")":to!string(c.seed))~" else "~(c.multiplier.length?c.multiplier:to!string(c.coefficient))~"*f(n sub 1)+("~c.forcing~")";
  auto r=s.run(owner.arena,source,[],Options(DensityMode.preserve,true)),text=s.format(owner.arena,r);
  writeln(c.name,": ",text);
  enforce(!r.exhausted,c.name~" exhausted");enforce((text.indexOf("μ(")<0)==c.solved,c.name~" eligibility");
  // Read back in a fresh session: in one arena the order of the terms of a
  // sum, as read, follows the order in which the arena first met them.
  auto fresh=Session.open();FunctionSyntax t;if(c.vars.length)t.declare(c.vars);
  auto again=t.run(fresh.arena,text);enforce(!again.exhausted&&t.format(fresh.arena,again)==text,c.name~" round trip");
  auto proof=s.exportCertificate(owner.arena,r);
  // The sums of powers with a parameter as base, by the cases of the base.
  if(c.name=="Symbolic"||c.name=="SymbolicReal")enforce(text.indexOf("get(")<0,c.name~" left a matrix");
  if(c.name=="OffsetSeventh")enforce(proof.indexOf("CFinite.polynomial_computedN ")>=0,c.name~" computed coefficients");
  if(c.name=="PrefixBudget")enforce(proof.indexOf("Recursion.fixed_orbit_down ")>=0,c.name~" missing count from the prefix");
  if(c.name=="Reciprocal")enforce(proof.indexOf("Summation.solve_linearQ")>=0,c.name~" solver proof");
  else if(c.name=="PartialForcing")enforce(proof.indexOf("CFiniteRecurrence.Prefix.delayedForce ")>=0,c.name~" tail proof");
  else if(c.solved&&c.coefficient!=0&&c.name!="ZeroGeometric"&&c.name!="PrefixBudget"&&c.name!="Symbolic"&&c.name!="SymbolicReal"&&(c.oracle<52||c.oracle>54))enforce(proof.indexOf("CFiniteRecurrence.Prefix.solve_matrix")>=0,c.name~" solver proof");
  if(c.name.indexOf("Periodic")==0)
   enforce(proof.indexOf("CFinite.at_residue ")>=0,c.name~" cyclic terms");
  if(c.name.indexOf("Dilation")==0)
   enforce(proof.indexOf("CFinite.at_index ")>=0,c.name~" repeated terms");
  if(c.name.indexOf("Difference")==0)
   enforce(proof.indexOf("CFinite.Coefficients.sub_eq ")>=0,c.name~" certified difference");
  if(c.name.indexOf("Matrix")==0&&c.solved){
   enforce(proof.indexOf("CFinite.coordinate_affine_eq ")>=0,c.name~" affine coordinate");
   // A matrix power is sufficient for the sampled Fibonacci sequence.
   if(c.name!="MatrixOddIndex") enforce(text.indexOf("get(")<0,c.name~" scalar closed form");
  }
  if(c.name=="SeededCubic") enforce(text.indexOf("get(")<0&&proof.indexOf("ChainSpectra.value_polynomial ")>=0,c.name~" symbolic polynomial");
  if(c.name.indexOf("Pascal")==0||c.name=="PolynomialProduct"||c.name=="PolynomialPower"||c.name=="RepeatedProduct"){
   enforce(proof.indexOf("CFinite.polynomial_")>=0,c.name~" compact forcing");
   enforce(text.indexOf("get(")<0,c.name~" closed form");
  }
  if(c.name.indexOf("Shifted")==0||c.name.indexOf("Strided")==0){
   enforce(proof.indexOf("CFinite.geometric_affine_eq ")>=0,c.name~" affine exponent");
   if(c.oracle>=0) enforce(text.indexOf("get(")<0,c.name~" closed form");
  }
  if(c.name.indexOf("Delayed")==0)enforce(proof.indexOf("CFinite.geometric_delay_eq ")>=0,c.name~" delayed power");
  write(buildPath(dir,c.name~".lean"),proof);++certificates;
  if(c.oracle>=0){
   long expected=c.seed;
   foreach(n;0..(c.seedCount>7?c.seedCount+3:7)){
    foreach(trace;[false,true]){
     auto value=s.run(owner.arena,"("~text~")("~to!string(n)~")",[],Options(DensityMode.preserve,trace));
     auto want=s.run(owner.arena,"("~to!string(expected)~":"~c.sort~")");
     enforce(!value.exhausted&&s.format(owner.arena,value)==s.format(owner.arena,want),c.name~" value "~to!string(n)~": "~s.format(owner.arena,value));++evaluations;
    }
    expected=n+1<c.seedCount?c.seed+(n+1)*c.seedStep:c.coefficient*expected+force(c.oracle,n+1);
   }
  }
 }
 foreach(c;lagCases()){
  auto owner=Session.open();FunctionSyntax s;
  auto r=s.run(owner.arena,c.source,[],Options(DensityMode.preserve,true)),text=s.format(owner.arena,r);
  writeln(c.name,": ",text);
  enforce(!r.exhausted,c.name~" exhausted");enforce((text.indexOf("μ(")<0)==c.solved,c.name~" eligibility");
  if(c.solved) enforce((text.indexOf("get(")<0)==c.closed,c.name~" closed form");
  auto again=s.run(owner.arena,text);enforce(!again.exhausted&&s.format(owner.arena,again)==text,c.name~" round trip");
  auto proof=s.exportCertificate(owner.arena,r);
  // One that reads a single value, some steps below, is a sum over these steps.
  bool strided=c.name=="SkippedLag"||c.name=="ThirdLag";
  if(c.solved) enforce(proof.indexOf(strided?"DivideConquer.solve_sumStride":"CFiniteRecurrence.Lagged.solve_matrix")>=0,c.name~" solver proof");
  if(c.name=="LagProduct"||c.name=="LagRealProduct"||c.name=="LagRealPower")
   enforce(proof.indexOf("CFinite.polynomial_")>=0&&proof.indexOf("CFinite.Coefficients.map_eq ")>=0,c.name~" promoted polynomial");
  if(c.name=="LagShifted"||c.name=="LagStrided") enforce(proof.indexOf("CFinite.geometric_affine_eq ")>=0,c.name~" affine exponent");
  if(c.name=="LagDelayed") enforce(proof.indexOf("CFinite.geometric_delay_eq ")>=0,c.name~" delayed power");
  if(c.name.indexOf("LagRegister")==0)
   enforce(proof.indexOf("CFiniteRecurrence.Prefix.delayedForce ")>=0,c.name~" certified delay");
  if(c.name=="LagRegisterGuarded") enforce(proof.indexOf("set_option maxHeartbeats 2000000 in\ntheorem spectral0 ")>=0,c.name~" budget");
  if(c.name=="LagRegisterGuarded")
   enforce(proof.indexOf("Ascent.guard_and_defined_")>=0&&proof.indexOf("Ascent.guard_defined ")>=0,c.name~" both checks");
  if(c.name=="LagNested") enforce(proof.indexOf("NaturalArguments.sub_sub ")>=0,c.name~" nested subtraction");
  if(c.name=="LagOffsets") enforce(proof.indexOf("NaturalArguments.add_sub_gt ")>=0,c.name~" offset subtraction");
  write(buildPath(dir,c.name~".lean"),proof);++certificates;
  if(c.oracle>=0) foreach(uint n;0..8){
   auto value=s.run(owner.arena,"("~text~")("~to!string(n)~")",[],Options(DensityMode.preserve,true));
   auto want=s.run(owner.arena,"("~to!string(lagged(c.oracle,n))~":"~c.sort~")");
   enforce(!value.exhausted&&s.format(owner.arena,value)==s.format(owner.arena,want),c.name~" value "~to!string(n)~": "~s.format(owner.arena,value));++evaluations;
  }
 }
 auto owner=Session.open();FunctionSyntax s;
 // The first recursive evaluation is at 2. Its subtraction must fail
 // even when the result is multiplied by zero. A subtraction under
 // an inactive branch does not justify dropping its outer guard.
 foreach(cost;["get(((0,1),(1,1))^(n sub 3)@(0,1),0)","n sub 3","0*(n sub 3)","n^2 sub 5","0*(n^2 sub 5)","divN(n sub 3,2)","guard(defined(n sub 3),if n=2 then 2 else n sub 3)"]){
  auto src="μ(f:ℕ→ℕ).λ(n:ℕ).if n≤1 then n else f(n sub 1)+f(n sub 2)+("~cost~")";
  auto law=s.run(owner.arena,src,[],Options(DensityMode.preserve,true));
  enforce(s.exportCertificate(owner.arena,law).indexOf("CFiniteRecurrence.Prefix.delayedForce ")<0,"invalid delay");
  auto value=s.run(owner.arena,"defined(("~s.format(owner.arena,law)~")(2))");
  enforce(!value.exhausted&&s.format(owner.arena,value)=="false","undefined forcing");
 }
 foreach(cost;["divN(n,0)","divN(n,n)","divN(n,17)","floorN(n/0)","floorN(n*n/3)"]){
  auto src="μ(f:ℕ→ℕ).λ(n:ℕ).if n=0 then 0 else 2*f(n sub 1)+("~cost~")";
  auto law=s.run(owner.arena,src,[],Options(DensityMode.preserve,true));
  enforce(s.exportCertificate(owner.arena,law).indexOf("CFinite.at_index ")<0,"invalid dilation");
 }
 foreach(cost;["n sub (divN(n,3)*2)","(n+1) sub (divN(n,3)*3)","n sub (divN(n,0)*0)"]){
  auto src="μ(f:ℕ→ℕ).λ(n:ℕ).if n=0 then 0 else 2*f(n sub 1)+("~cost~")";
  auto law=s.run(owner.arena,src,[],Options(DensityMode.preserve,true));
  enforce(s.exportCertificate(owner.arena,law).indexOf("CFinite.at_residue ")<0,"invalid residue");
 }
 auto partial=s.run(owner.arena,"defined((μ(f:ℕ→ℕ).λ(n:ℕ).if n=0 then 0 else 2*f(n sub 1)+n*n)(0 sub 1))",[],Options(DensityMode.preserve,true));
 enforce(!partial.exhausted&&s.format(owner.arena,partial)=="false","partial argument");
 write(buildPath(dir,"PartialArgument.lean"),s.exportCertificate(owner.arena,partial));++certificates;
 writeln(certificates," C-finite recurrence certificates; ",evaluations," exact evaluations");return 0;
}
