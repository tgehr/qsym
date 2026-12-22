module telescoping_products_tests;
import qsym;
import std.exception:enforce;
import std.conv:to;
import std.file:write,mkdirRecurse;
import std.path:buildPath;
import std.stdio:writeln;
import std.string:indexOf;
import std.numeric:gcd;
import std.algorithm:canFind;
@safe:
// First-order products f(n)=R(n)·f(n-1) from f(0), for a rational function R
// whose roots above and below pair off at integer distances: each pair
// telescopes, leaving a power times a rational function of n.
private struct Case{ string name,source,sort; long[] above,below; long seed; long[2] ratio=[1,1]; bool closed=true; string parameter; long[] forcingAbove,forcingBelow; }
private Case[] cases(){ return [
 // R(n)=n/(n+1): the product 1/(n+1).
 Case("Reciprocal","μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then 1 else (n/(n+1))*f(n sub 1)","ℝ",[0,1],[1,1],1),
 // R(n)=(n+1)/n: the product n+1.
 Case("Successor","μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then 1 else ((n+1)/n)*f(n sub 1)","ℝ",[1,1],[0,1],1),
 // R(n)=(n+2)/n: the triangular numbers (n+1)(n+2)/2.
 Case("Triangular","μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then 1 else ((n+2)/n)*f(n sub 1)","ℝ",[2,1],[0,1],1),
 // A rational seed and a gap of two below: 6/((n+1)(n+2)).
 Case("RationalSeed","μ(f:ℕ→ℚ).λ(n:ℕ).if n=0 then 3 else (n/(n+2))*f(n sub 1)","ℚ",[0,1],[2,1],3),
 // A constant ratio besides the rational function: (n+1)/2^n.
 Case("Halving","μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then 1 else (1/2)*((n+1)/n)*f(n sub 1)","ℝ",[1,1],[0,1],1,[1,2]),
 Case("ComplexReciprocal","μ(f:ℕ→ℂ).λ(n:ℕ).if n=0 then 1 else (n/(n+3))*f(n sub 1)","ℂ",[0,1],[3,1],1),
 // Roots at half integers: (2n+1)/(2n-1) telescopes to 2n+1.
 Case("OddNumbers","μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then 1 else ((2*n+1)/(2*n-1))*f(n sub 1)","ℝ",[1,2],[-1,2],1),
 // The call on the left of a quadratic ratio of two pairs.
 Case("TwoPairs","μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then 2 else f(n sub 1)*((n*n)/((n+1)*(n+2)))","ℝ",[0,0,1],[2,3,1],2),
 // Roots off the integers, and a denominator that factors: each factor
 // of a denominator is tested separately.
 Case("HalfIntegerRoots","μ(f:ℕ→ℚ).λ(n:ℕ).if n=0 then 1 else ((2*n+1)/(2*n+3))*f(n sub 1)","ℚ",[1,2],[3,2],1),
 Case("FactoredDenominator","μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then 1 else f(n sub 1)*(n+1)^2/(n*(n+2))","ℝ",[1,2,1],[0,2,1],1),
 // Factors without rational roots pair off when one is a shift of the
 // other: ((n+1)²+1)/(n²+1) telescopes to ((n+1)²+1)/2.
 Case("ShiftedQuadratic","μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then 1 else ((n+1)^2+1)/(n^2+1)*f(n sub 1)","ℝ",[2,2,1],[1,0,1],1),
 Case("ShiftedQuadraticBelow","μ(f:ℕ→ℚ).λ(n:ℕ).if n=0 then 3 else n*((n-1)^2+n)/((n+1)*(n^2+n+1))*f(n sub 1)","ℚ",[0,1,-1,1],[1,2,2,1],3),
 // Other tests of the start, and the recursive branch first.
 Case("StrictStart","μ(f:ℕ→ℝ).λ(n:ℕ).if n<1 then 5 else ((n+1)/(n+3))*f(n sub 1)","ℝ",[1,1],[3,1],5),
 Case("PositiveFirst","μ(f:ℕ→ℝ).λ(n:ℕ).if n>0 then ((n+1)/n)*f(n sub 1) else 3","ℝ",[1,1],[0,1],3),
 // A captured factor joins the power, here evaluated at p=1/2.
 Case("CapturedRatio","λ(p:ℝ).μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then 1 else p*(n/(n+1))*f(n sub 1)","ℝ",[0,1],[1,1],1,[1,2],true,"1/2"),
 // A forcing S(n) adds the sum of S(k)/P(k) to the start, for the product
 // P of the ratios: here a polynomial times powers.
 Case("RunningAverage","μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then 0 else (n/(n+1))*f(n sub 1)+1","ℝ",[0,1],[1,1],0,[1,1],true,"",[1],[1]),
 Case("AverageQuotient","μ(f:ℕ→ℚ).λ(n:ℕ).if n=0 then 2 else (n*f(n sub 1)+1)/(n+1)","ℚ",[0,1],[1,1],2,[1,1],true,"",[1],[1,1]),
 Case("HalvedRunning","μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then 1 else (1/2)*(n/(n+1))*f(n sub 1)+n","ℝ",[0,1],[1,1],1,[1,2],true,"",[0,1],[1]),
 // Sums of rational functions whose partial fractions telescope, which
 // the prefix solver leaves open.
 Case("TelescopingSum","μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then 0 else f(n sub 1)+1/(n*(n+1))","ℝ",[1],[1],0,[1,1],true,"",[1],[0,1,1]),
 Case("SquareTelescoping","μ(f:ℕ→ℚ).λ(n:ℕ).if n=0 then 1 else f(n sub 1)+(2*n+1)/(n^2*(n+1)^2)","ℚ",[1],[1],1,[1,1],true,"",[1,2],[0,0,1,2,1]),
 Case("OddTelescoping","μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then 0 else f(n sub 1)+1/((2*n-1)*(2*n+1))","ℝ",[1],[1],0,[1,1],true,"",[1],[-1,0,4]),
 Case("PolynomialAndFractions","μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then 0 else f(n sub 1)+n+1/(n*(n+2))","ℝ",[1],[1],0,[1,1],true,"",[1,0,2,1],[0,2,1]),
 // The call more than once, inside a sum that it scales.
 Case("RepeatedCall","μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then 1 else f(n sub 1)-f(n sub 1)/(n+1)","ℝ",[0,1],[1,1],1),
 Case("ScaledSum","μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then 2 else (f(n sub 1)+1)*n/(n+1)","ℝ",[0,1],[1,1],2,[1,1],true,"",[0,1],[1,1]),
 // A product with a polynomial part, whose forcing over it telescopes.
 Case("TelescopingOverProduct","μ(f:ℕ→ℚ).λ(n:ℕ).if n=0 then 0 else f(n sub 1)+(f(n sub 1)+1)/n","ℚ",[1,1],[0,1],0,[1,1],true,"",[1],[0,1]),
 // Unsupported: a forcing whose quotient by the product is harmonic.
 // Roots that do not pair are ratios of Gamma functions in ℝ: the
 // product of k-r for k=1…n is Γ(n+1-r)/Γ(1-r) for each root r below one.
 // A factorial, Wallis' product as it is written either way, a shifted
 // factorial, the Catalan numbers, a quotient of two such products, and
 // the weights of a Poisson law, here at a rate of two.
 Case("Factorial","μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then 1 else n*f(n sub 1)","ℝ",[0,1],[1],1),
 Case("Wallis","μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then 1 else ((2*n-1)/(2*n))*f(n sub 1)","ℝ",[-1,2],[0,2],1),
 Case("WallisDifference","μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then 1 else (1-1/(2*n))*f(n sub 1)","ℝ",[-1,2],[0,2],1),
 Case("ShiftedFactorial","μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then 2 else (n+2)*f(n sub 1)","ℝ",[2,1],[1],2),
 Case("Catalan","μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then 1 else f(n sub 1)*(4*n-2)/(n+1)","ℝ",[-2,4],[1,1],1),
 Case("GammaQuotient","μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then 1 else (n+1/2)*f(n sub 1)/(n+3)","ℝ",[1,2],[6,2],1),
 // Longer shifts, whose linear factors are printed apart and read back so.
 Case("ShiftedFactorialThree","μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then 2 else f(n sub 1)*(n+3)","ℝ",[3,1],[1],2),
 Case("ShiftedFactorialFive","μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then 1 else (n+5)*f(n sub 1)","ℝ",[5,1],[1],1),
 Case("PoissonWeights","λ(l:ℝ).μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then 1 else f(n sub 1)*l/n","ℝ",[1],[0,1],1,[2,1],true,"2"),
 // Unsupported: Gamma functions in other sorts, and a product that
 // vanishes beyond its start, whose candidate has poles.
 Case("FactorialRational","μ(f:ℕ→ℚ).λ(n:ℕ).if n=0 then 1 else n*f(n sub 1)","ℚ",[0,1],[1],1,[1,1],false),
 Case("Vanishing","μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then 1 else ((n-2)/(n+1))*f(n sub 1)","ℝ",[-2,1],[1,1],1,[1,1],false),
]; }
private long at(long[] p,long n){ long r=0; foreach_reverse(c;p) r=r*n+c; return r; }
// The product as an exact fraction.
private long[2] oracle(Case c,uint n){
 long num=c.seed,den=1;
 void reduce(){ auto g=gcd(num<0?-num:num,den<0?-den:den); if(g){ num/=g; den/=g; } if(den<0){ num=-num; den=-den; } }
 foreach(uint k;1..n+1){
  num*=at(c.above,k)*c.ratio[0]; den*=at(c.below,k)*c.ratio[1]; reduce();
  if(c.forcingAbove.length){
   auto a=at(c.forcingAbove,k),b=at(c.forcingBelow,k);
   num=num*b+a*den; den*=b; reduce();
  }
 }
 return [num,den];
}
int main(string[] args){
 auto directory=args.length>1?args[1]:"build/telescoping-products"; mkdirRecurse(directory);
 uint certificates,evaluations;
 foreach(c;cases()){
  auto owner=Session.open(); FunctionSyntax s;
  auto r=s.run(owner.arena,c.source,[],Options(DensityMode.preserve,true)),text=s.format(owner.arena,r);
  writeln(c.name,": ",text);
  enforce(!r.exhausted,c.name~" exhausted");
  // The others are written as the products that they are.
  enforce(text.indexOf("μ(")<0&&(text.indexOf("∏")<0)==c.closed,c.name~" closed form");
  auto proof=s.exportCertificate(owner.arena,r);
  enforce((proof.indexOf("ProductRecurrence.solve_tail")>=0)==c.closed,c.name~" product proof");
  // A ratio of Gamma functions reaches the successor one step along each.
  bool gamma=["Factorial","Wallis","WallisDifference","ShiftedFactorial","ShiftedFactorialThree","ShiftedFactorialFive","Catalan","GammaQuotient","PoissonWeights"].canFind(c.name);
  enforce((proof.indexOf("Generated.r_real_gamma_shift")>=0)==gamma,c.name~" Gamma step");
  // Certificates take no tactics: the signs of literals are decided. That of a
  // product decides by one that no factor is missing.
  enforce((proof.indexOf("(by ")<0&&proof.indexOf(":= by")<0||!c.closed)&&proof.indexOf("sorry")<0,c.name~" tactic-free proof");
  auto again=s.run(owner.arena,text);
  enforce(!again.exhausted&&s.format(owner.arena,again)==text,c.name~" round trip");
  auto plainOwner=Session.open(); FunctionSyntax plain;
  auto untraced=plain.run(plainOwner.arena,c.source,[],Options(DensityMode.preserve,false));
  enforce(!untraced.exhausted&&plain.format(plainOwner.arena,untraced)==text,c.name~" trace disagreement");
  write(buildPath(directory,c.name~".lean"),proof); ++certificates;
  if(c.closed) foreach(uint n;0..9){
   auto applied=c.parameter.length?"("~text~")("~c.parameter~")":text;
   auto value=s.run(owner.arena,"("~applied~")("~to!string(n)~")",[],Options(DensityMode.preserve,true));
   auto q=oracle(c,n);
   auto want=s.run(owner.arena,"("~to!string(q[0])~"/"~to!string(q[1])~":"~c.sort~")");
   enforce(!value.exhausted&&s.format(owner.arena,value)==s.format(owner.arena,want),c.name~" value "~to!string(n)~": "~s.format(owner.arena,value));
   ++evaluations;
  }
 }
 writeln("telescoping products: ",certificates," certificates, ",evaluations," evaluations");
 return 0;
}
