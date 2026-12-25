module divide_recurrence_tests;
import qsym;
import std.exception:enforce;
import std.file:write,mkdirRecurse;
import std.path:buildPath;
import std.stdio:writeln;
import std.string:indexOf;
import std.conv:to;
@safe:
private struct Case{string name,source,vars;uint radix=2,coefficient=2;int toll=1;uint seed=0;bool seedIndex=true,solved=true,numeric=true,closed=false;uint cutoff,shift;}
private string recurrence(string step,string base="n",uint radix=2,bool inclusive=false){return "μ(f:ℕ→ℕ).λ(n:ℕ).if n"~(inclusive?"≤"~to!string(radix-1):"<"~to!string(radix))~" then "~base~" else "~step;}
private Case[] cases(){return [
 Case("LinearToll",recurrence("2*f(divN(n,2))+n")),
 Case("Inclusive",recurrence("2*f(divN(n,2))+n","n",2,true)),
 Case("BinarySearch",recurrence("f(divN(n,2))+1","1"),"",2,1,0,1,false),
 Case("Ternary",recurrence("3*f(divN(n,3))+n","n",3),"",3,3),
 Case("QuadraticToll",recurrence("2*f(divN(n,2))+n*n"),"",2,2,2),
 Case("TwoCalls",recurrence("f(divN(n,2))+f(divN(n,2))+n")),
 Case("RightCoefficient",recurrence("f(divN(n,2))*3+n"),"",2,3),
 Case("ZeroCoefficient",recurrence("0*f(divN(n,2))+n"),"",2,0),
 Case("Homogeneous",recurrence("2*f(divN(n,2))"),"",2,2,3),
 Case("QuotientToll",recurrence("2*f(divN(n,2))+divN(n,3)"),"",2,2,4),
 Case("LogarithmicToll",recurrence("2*f(divN(n,2))+logN(2,n)"),"",2,2,5),
 Case("Symbolic",recurrence("a*f(divN(n,2))+c*n","d"),"a:ℕ,c:ℕ,d:ℕ",2,2,1,0,false,true,false),
 // Mismatched stopping thresholds, with both guard orientations. The
 // denominator is common across calls, independent of the base row.
 Case("SmallerCutoff",recurrence("2*f(divN(n,3))+n"),"",3,2,1,0,true,true,true,false,2),
 Case("LargerCutoff",recurrence("2*f(divN(n,2))+n","n",5),"",2,2,1,0,true,true,true,false,5),
 Case("StopsAtZero","μ(f:ℕ→ℕ).λ(n:ℕ).if n=0 then 0 else f(divN(n,2))+1","",2,1,0,0,false,true,true,false,1),
 Case("HighStrict","μ(f:ℕ→ℕ).λ(n:ℕ).if 2<n then f(divN(n,5))+1 else 7","",5,1,0,7,false,true,true,false,3),
 Case("HighInclusive","μ(f:ℕ→ℕ).λ(n:ℕ).if 3≤n then f(divN(n,3))+1 else n","",3,1,0),
 // Shifted integer quotients, including ceil(n/b). Strict descent
 // is tested at the first recursive input, not at a power of the base.
 Case("CeilingDigits",recurrence("f(divN(n+1,2))+1","0",2,true),"",2,1,0,0,false,true,true,false,2,1),
 Case("CeilingToll",recurrence("f(divN(n+1,2))+n"),"",2,1,1,0,true,true,true,false,2,1),
 Case("CeilingRight",recurrence("2*f(divN(1+n,2))+n"),"",2,2,1,0,true,true,true,false,2,1),
 Case("CeilingTernary",recurrence("3*f(divN(n+2,3))+n","n",3),"",3,3,1,0,true,true,true,false,3,2),
 Case("RepeatedShift",recurrence("f(divN(n+1,3))+f(divN(1+n,3))+n"),"",3,2,1,0,true,true,true,false,2,1),
 Case("ShiftedHigh","μ(f:ℕ→ℕ).λ(n:ℕ).if 2≤n then f(divN(n+3,4))+1 else 1","",4,1,0,1,false,true,true,false,2,3),
 Case("ShiftedZero","μ(f:ℕ→ℕ).λ(n:ℕ).if n=0 then 0 else f(divN(n+1,3))+1","",3,1,0,0,false,true,true,false,1,1),
 Case("LargeOffset",recurrence("2*f(divN(n+5,2))+n*n","n",6),"",2,2,2,0,true,true,true,false,6,5),
 Case("ShiftedConstant",recurrence("a*f(divN(n+1,2))+c","d"),"a:ℕ,c:ℕ,d:ℕ",2,2,1,0,false,true,false,false,2,1),
 Case("ShiftStalls",recurrence("f(divN(n+2,2))+1"),"",2,1,0,0,true,false,false,true),
 Case("ShiftGrows",recurrence("f(divN(n+8,3))+n"),"",3,1,1,0,true,false,false,true),
 Case("UnequalShifts",recurrence("f(divN(n+1,3))+f(divN(n+2,3))+1"),"",3,2,0,0,true,false,false),
 Case("SymbolicShift",recurrence("f(divN(n+a,3))+1"),"a:ℕ",3,1,0,0,true,false,false),
 Case("DisagreeingDivisors",recurrence("f(divN(n,2))+f(divN(n,3))+n"),"",2,2,1,0,true,false,false),
 Case("UnsafeRounding",recurrence("f(divN(n,2))+f(divN(n+1,2))+n","n",1),"",2,2,1,0,true,false,false,true),
 Case("Nonshrinking",recurrence("f(divN(n,1))+n"),"",2,2,1,0,true,false,false,true),
 Case("Nonlinear",recurrence("f(divN(n,2))*f(divN(n,2))+n"),"",2,2,1,0,true,false,false),
 Case("ChangingCoefficient",recurrence("n*f(divN(n,2))+n"),"",2,2,1,0,true,false,false),
 Case("PartialSeed",recurrence("2*f(divN(n,2))+n","0 sub 1"),"",2,2,1,0,true,false,false,true),
 Case("PartialToll",recurrence("2*f(divN(n,2))+divN(n,0)"),"",2,2,1,0,true,false,false,true)
];}
private ulong cost(int kind,uint n){switch(kind){case 0:return 1;case 1:return n;case 2:return cast(ulong)n*n;case 3:return 0;case 4:return n/3;case 5:uint r;while(n>=2){n/=2;++r;}return r;default:assert(0);}}
int main(string[] args){
 auto dir=args.length>1?args[1]:"build/divide-recurrences";mkdirRecurse(dir);uint certificates,evaluations;
 foreach(c;cases()){
  auto owner=Session.open();FunctionSyntax s;if(c.vars.length)s.declare(c.vars);
  auto r=s.run(owner.arena,c.source,[],Options(DensityMode.preserve,true)),text=s.format(owner.arena,r);
  writeln(c.name,": ",text);enforce(!r.exhausted,c.name~" exhausted");enforce((text.indexOf("μ(")<0)==(c.solved||c.closed),c.name~" eligibility");
  auto again=s.run(owner.arena,text);enforce(!again.exhausted&&s.format(owner.arena,again)==text,c.name~" round trip: "~s.format(owner.arena,again));
  auto proof=s.exportCertificate(owner.arena,r);if(c.solved)enforce(proof.indexOf("DivideConquer.solve_sum")>=0,c.name~" solver proof");
  if(c.closed)enforce(proof.indexOf("SetFixed.fixed_first_closed")>=0,c.name~" base-only proof");
  write(buildPath(dir,c.name~".lean"),proof);++certificates;
  if(!c.numeric)continue;
  ulong[1026] expected;
  auto cutoff=c.cutoff?c.cutoff:c.radix;
  foreach(n;0..expected.length)expected[n]=n<cutoff?(c.seedIndex?n:c.seed):c.coefficient*expected[(n+c.shift)/c.radix]+cost(c.toll,cast(uint)n);
  uint[] samples;
  // At and around each boundary where another subdivision is needed.
  for(uint edge=cutoff;edge+1<expected.length;edge=edge*c.radix-c.shift)
   samples~=[edge-1,edge,edge+1];
  foreach(n;0..17)samples~=n;foreach(n;[31u,32u,33u,63u,64u,65u,80u,81u,82u,255u,256u,257u,1023u,1024u,1025u])samples~=n;
  foreach(n;samples)foreach(trace;[false,true]){
   auto value=s.run(owner.arena,"("~text~")("~to!string(n)~")",[],Options(DensityMode.preserve,trace));
   enforce(!value.exhausted&&s.format(owner.arena,value)==to!string(expected[n]),c.name~" at "~to!string(n)~": "~s.format(owner.arena,value));++evaluations;
  }
 }
 // Values in the integers, the rationals and the reals: the same closed form
 // in their ring, read back at an argument as the recursion is.
 struct Ring{string name,source,want;}
 foreach(c;[
  Ring("IntegerCeiling","μ(f:ℕ→ℤ).λ(n:ℕ).if n≤1 then (1:ℤ) else f(divN(1+n,2))-1","λ(n:ℕ). [2≤n]·(-(logN(2,n sub 1)+1))+1"),
  Ring("RationalCeiling","μ(f:ℕ→ℚ).λ(n:ℕ).if n≤1 then (1:ℚ) else f(divN(n+1,2))+1","λ(n:ℕ). ([2≤n]·(logN(2,n sub 1)+1)+1:ℚ)"),
  Ring("RealCeiling","μ(f:ℕ→ℝ).λ(n:ℕ).if n≤1 then 0 else f(divN(n+1,2))+1/2","λ(n:ℕ). ([2≤n]·(1/2·(logN(2,n sub 1)+1)):ℝ)"),
  Ring("IntegerCutoff","μ(f:ℕ→ℤ).λ(n:ℕ).if n≤2 then (1:ℤ) else f(divN(n,5))-1","λ(n:ℕ). [3≤n]·(-(logN(5,divN(n,3))+1))+1"),
  Ring("RationalCutoff","μ(f:ℕ→ℚ).λ(n:ℕ).if n<8 then (0:ℚ) else f(divN(n,5))+1","λ(n:ℕ). (logN(5,divN(n,8))+[8≤n]:ℚ)"),
  Ring("RealDigits","μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then 0 else f(divN(n,3))+1/2","λ(n:ℕ). (1/2·(logN(3,n)+[n≠0]):ℝ)"),
  Ring("RealLogarithm","μ(f:ℕ→ℝ).λ(n:ℕ).if n≤1 then 1 else f(divN(n,2))+1","λ(n:ℕ). (logN(2,n)+1:ℝ)"),
  Ring("RealHalfToll","μ(f:ℕ→ℝ).λ(n:ℕ).if n≤1 then (n:ℝ) else f(divN(n,2))+1/2","λ(n:ℕ). (divN(n,2^logN(2,n))+1/2·logN(2,n):ℝ)"),
  Ring("RealLinearToll","μ(f:ℕ→ℝ).λ(n:ℕ).if n≤1 then 0 else 2*f(divN(n,2))+n","λ(n:ℕ). ∑(x:ℕ). [x<logN(2,n)]·((2^x·divN(n,2^x):ℝ))"),
  Ring("IntegerAffine","μ(f:ℕ→ℤ).λ(n:ℕ).if n≤1 then (1:ℤ) else 3*f(divN(n,2))-1","λ(n:ℕ). 3^logN(2,n)+floor(-1/2·3^logN(2,n)+1/2)"),
  Ring("RationalTernary","μ(f:ℕ→ℚ).λ(n:ℕ).if n<3 then (1:ℚ) else f(divN(n,3))/2+1","λ(n:ℕ). -(1/2)^logN(3,n)+2")]){
  auto owner=Session.open();FunctionSyntax s;
  auto r=s.run(owner.arena,c.source,[],Options(DensityMode.preserve,true)),text=s.format(owner.arena,r);
  writeln(c.name,": ",text);enforce(!r.exhausted&&text==c.want,c.name~": "~text);
  auto proof=s.exportCertificate(owner.arena,r);enforce(proof.indexOf("DivideConquer.solve_sumRing")>=0,c.name~" solver proof");
  write(buildPath(dir,c.name~".lean"),proof);++certificates;
  foreach(n;[0u,1u,2u,3u,5u,8u,9u,17u,64u,100u]){
   auto value=s.run(owner.arena,"("~text~")("~to!string(n)~")",[],Options(DensityMode.preserve,true));
   auto unfolded=s.run(owner.arena,"("~c.source~")("~to!string(n)~")",[],Options(DensityMode.preserve,true));
   enforce(!value.exhausted&&!unfolded.exhausted&&s.format(owner.arena,value)==s.format(owner.arena,unfolded),c.name~" at "~to!string(n)~": "~s.format(owner.arena,value));++evaluations;
  }
 }
 struct Scalar{string name,source,want;}
 foreach(c;[Scalar("IntegerDivision","divN(1000000000000000000000000000001,3)","333333333333333333333333333333"),Scalar("IntegerLog","logN(2,1023)","9"),Scalar("PowerLog","logN(2,1024)","10"),Scalar("AfterPower","logN(2,1025)","10"),Scalar("ZeroLog","logN(3,0)","0"),Scalar("ZeroDivisor","defined(divN(7,0))","false"),Scalar("InvalidBase","defined(logN(1,8))","false"),Scalar("PartialArgument","defined(logN(2,0 sub 1))","false")]){
  auto owner=Session.open();FunctionSyntax s;auto r=s.run(owner.arena,c.source,[],Options(DensityMode.preserve,true));enforce(!r.exhausted&&s.format(owner.arena,r)==c.want,c.name);write(buildPath(dir,c.name~".lean"),s.exportCertificate(owner.arena,r));++certificates;
 }
 writeln(certificates," divide-and-conquer certificates; ",evaluations," exact evaluations");return 0;
}
