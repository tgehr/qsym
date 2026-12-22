module chain_spectra_tests;
import qsym;
import std.exception:enforce;
import std.conv:to;
import std.file:write,mkdirRecurse;
import std.path:buildPath;
import std.stdio:writeln;
import std.string:indexOf;
@safe:
// Matrix powers beyond three by three: the seed splits along the rational
// roots of the matrix with their generalized eigenspaces, and at most
// one pair of real quadratic roots.
private struct Case{ string name,source,sort; int oracle=-1; bool closed=true; }
private Case[] cases(){ return [
 // The roots of the recursion beside a chain of length two of the root 1.
 Case("IndexForcedFibonacci","μ(f:ℕ→ℝ).λ(n:ℕ).if n<2 then 1 else f(n sub 1)+f(n sub 2)+n","ℝ",0),
 Case("NaturalIndexForced","μ(f:ℕ→ℕ).λ(n:ℕ).if n<2 then 1 else f(n sub 1)+f(n sub 2)+n","ℕ",0),
 Case("IntegerIndexForced","μ(f:ℕ→ℤ).λ(n:ℕ).if n<2 then 1 else f(n sub 1)+f(n sub 2)-n","ℤ",1),
 Case("SkippedLag","μ(f:ℕ→ℝ).λ(n:ℕ).if n<2 then 1 else 2*f(n sub 2)+n","ℝ",2),
 // The root 1 of the recursion and of the forcing: a chain of length three.
 Case("TripleChain","μ(f:ℕ→ℝ).λ(n:ℕ).if n<2 then 1 else 3*f(n sub 1)-2*f(n sub 2)+n","ℝ",3),
 Case("RationalTripleChain","μ(f:ℕ→ℚ).λ(n:ℕ).if n<2 then 1 else 3*f(n sub 1)-2*f(n sub 2)+n","ℚ",3),
 // Five by five: three rational roots of the recursion, one of them 1.
 Case("ThirdOrderForced","μ(f:ℕ→ℝ).λ(n:ℕ).if n<3 then 1 else 2*f(n sub 1)+f(n sub 2)-2*f(n sub 3)+n","ℝ",4),
 // A third seed beyond the two lags: the root 0 of the delay.
 Case("DelayedSeed","μ(f:ℕ→ℕ).λ(n:ℕ).if n<3 then n else f(n sub 1)+f(n sub 2)+n","ℕ",5),
 Case("Triangular","λ(n:ℕ).(((1:ℚ),1,0,0),(0,1,1,0),(0,0,2,1),(0,0,0,3))^n@(1,1,1,1)","ℚ"),
 // Equal rows: the root 0 keeps its part at n=0 only.
 Case("SingularDense","λ(n:ℕ).(((1:ℝ),1,0,1),(1,1,0,1),(0,1,2,0),(1,0,0,3))^n@(1,2,3,4)","ℝ"),
 // One that reads a single value, some steps below, is a sum over these steps,
 // as here, where a pair of complex roots cannot be split over the reals.
 Case("ComplexPair","μ(f:ℕ→ℤ).λ(n:ℕ).if n<3 then 1 else f(n sub 3)+(-1)^n","ℤ",6),
 // Repeated roots of the scalar recurrence and the polynomial forcing
 // combine into a longer chain. A nonunit root gives a scaled polynomial.
 Case("NegativeChain","λ(n:ℕ).(((-2:ℚ),1,0,0),(0,-2,1,0),(0,0,-2,1),(0,0,0,-2))^n@(1,0,2,1)","ℚ"),
 Case("LongChain","μ(f:ℕ→ℝ).λ(n:ℕ).if n<2 then 1 else 2*f(n sub 1)-f(n sub 2)+n","ℝ",7),
 Case("CubicFibonacci","μ(f:ℕ→ℕ).λ(n:ℕ).if n<2 then n else f(n sub 1)+f(n sub 2)+n^3","ℕ",10),
 Case("FifthPower","μ(f:ℕ→ℕ).λ(n:ℕ).if n=0 then 0 else 2*f(n sub 1)+n^5","ℕ",8),
 Case("RepeatedQuadratic","μ(f:ℕ→ℝ).λ(n:ℕ).if n<2 then n else 2*f(n sub 1)-f(n sub 2)+n^2","ℝ",9),
]; }
private long power(long a,uint n){long r=1;foreach(i;0..n)r*=a;return r;}
private long oracle(int which,uint n){
 long[] f;
 foreach(uint i;0..n+1){
  long v,k=i;
  switch(which){
   case 0:v=i<2?1:f[i-1]+f[i-2]+k; break;
   case 1:v=i<2?1:f[i-1]+f[i-2]-k; break;
   case 2:v=i<2?1:2*f[i-2]+k; break;
   case 3:v=i<2?1:3*f[i-1]-2*f[i-2]+k; break;
   case 4:v=i<3?1:2*f[i-1]+f[i-2]-2*f[i-3]+k; break;
   case 5:v=i<3?k:f[i-1]+f[i-2]+k; break;
   case 6:v=i<3?1:f[i-3]+power(-1,i); break;
   case 7:v=i<2?1:2*f[i-1]-f[i-2]+k; break;
   case 8:v=i==0?0:2*f[i-1]+power(k,5); break;
   case 9:v=i<2?k:2*f[i-1]-f[i-2]+k*k; break;
   case 10:v=i<2?k:f[i-1]+f[i-2]+k*k*k; break;
   default:assert(0);
  }
  f~=v;
 }
 return f[n];
}
int main(string[] args){
 auto directory=args.length>1?args[1]:"build/chain-spectra"; mkdirRecurse(directory);
 uint certificates,evaluations;
 foreach(c;cases()){
  auto owner=Session.open(); FunctionSyntax s;
  auto r=s.run(owner.arena,c.source,[],Options(DensityMode.preserve,true)),text=s.format(owner.arena,r);
  writeln(c.name,": ",text);
  enforce(!r.exhausted,c.name~" exhausted");
  enforce((text.indexOf("@")<0&&text.indexOf("μ(")<0&&text.indexOf("get(")<0)==c.closed,c.name~" closed form");
  auto proof=s.exportCertificate(owner.arena,r);
  bool strided=c.name=="SkippedLag"||c.name=="ComplexPair";
  enforce((proof.indexOf("ChainSpectra.value")>=0)==(c.closed&&!strided),c.name~" chain proof");
  if(strided) enforce(proof.indexOf("DivideConquer.solve_sumStride")>=0,c.name~" sum over the steps");
  if(c.oracle>=7||c.name=="NegativeChain")
   enforce(proof.indexOf("ChainSpectra.value_polynomial")>=0,c.name~" polynomial intertwining");
  auto again=s.run(owner.arena,text);
  enforce(!again.exhausted&&s.format(owner.arena,again)==text,c.name~" round trip");
  auto plainOwner=Session.open(); FunctionSyntax plain;
  auto untraced=plain.run(plainOwner.arena,c.source,[],Options(DensityMode.preserve,false));
  enforce(!untraced.exhausted&&plain.format(plainOwner.arena,untraced)==text,c.name~" trace disagreement");
  write(buildPath(directory,c.name~".lean"),proof); ++certificates;
  if(c.oracle>=0) foreach(uint n;0..9){
   auto value=s.run(owner.arena,"("~text~")("~to!string(n)~")",[],Options(DensityMode.preserve,true));
   auto want=s.run(owner.arena,"("~to!string(oracle(c.oracle,n))~":"~c.sort~")");
   enforce(!value.exhausted&&s.format(owner.arena,value)==s.format(owner.arena,want),c.name~" value "~to!string(n)~": "~s.format(owner.arena,value));
   ++evaluations;
  }
 }
 // Closed matrix powers at small exponents, against repeated products.
 foreach(c;cases()) if(c.source.indexOf("λ(n:ℕ).")==0) foreach(n;0..6){
  auto owner=Session.open(); FunctionSyntax s;
  auto closed=s.format(owner.arena,s.run(owner.arena,c.source));
  auto value=s.format(owner.arena,s.run(owner.arena,"("~closed~")("~to!string(n)~")"));
  auto product=c.source["λ(n:ℕ).".length..$],at=product.indexOf("^n@");
  auto direct=s.format(owner.arena,s.run(owner.arena,product[0..at]~"^"~to!string(n)~"@"~product[at+3..$]));
  enforce(value==direct,c.name~" power "~to!string(n)~": "~value~" expected "~direct); ++evaluations;
 }
 writeln(certificates," chain spectra certificates; ",evaluations," exact evaluations"); return 0;
}
