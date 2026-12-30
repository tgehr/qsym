module summation_parity_tests;
import qsym;
import std.exception:enforce;
import std.file:write,mkdirRecurse;
import std.path:buildPath;
import std.stdio:writeln;
import std.string:indexOf;
import std.conv:to;
@safe:
private struct Case{string name,input,expected,proof;}
private Case[] cases(){return [
 Case("AffineTail","∑(i:ℤ). [-3≤i]*(1/2)^(3*i+2)","1024/7"),
 Case("AffineLinearTail","∑(i:ℤ). [-3≤i]*(i+2)*(1/2)^(2*i+1)","-256/9"),
 Case("AffineFinite","∑(i:ℤ). [-3≤i]*[i≤5]*(1/2)^(3*i+2)","19173961/131072"),
 Case("RationalAffineTail","∑(i:ℤ). [-3≤i]*(1/2:ℚ)^(3*i+2)","(1024/7:ℚ)"),
 Case("ComplexAffineTail","∑(i:ℤ). [-3≤i]*(1/2:ℂ)^(3*i+2)","(1024/7:ℂ)"),
 Case("RealLowerBound","∑(i:ℤ). [a≤i]*(1/2)^i","2*(1/2)^ceil(a)"),
 Case("RepeatedExclusions","∑(i:ℤ). [-3≤i]*[i≠2]*[i≠4]*i/2^i","-131/4"),
 Case("ProductMasks","∑(i:ℤ). ([0≤i]*[i≤2]+[4≤i]*[i≤5])*i","12"),
 Case("ProductMasksRight","∑(i:ℤ). i*([0≤i]*[i≤2]+[4≤i]*[i≤5])","12"),
 Case("PiecewiseTail","∑(i:ℕ). ([i<4]*i+[4≤i]*i^2)*(1/2)^i","19/4"),
 Case("ExcludedNoninteger","∑(i:ℤ). [0≤i]*[i≠3/2]*(1/2)^i","2"),
 Case("ExcludedInteger","∑(i:ℤ). [0≤i]*[i≠2]*(1/2)^i","7/4"),
 Case("EmptyRealInterval","∑(i:ℤ). [3/2≤i]*[i≤7/4]*i","(0:ℤ)"),
 Case("UndefinedBound","defined(∑(i:ℤ). [1/0≤i]*[i≤5]*i)","false"),
 Case("UndefinedSelector","defined(∑(i:ℤ). [i=1/0]*i)","false"),
 Case("ZeroBaseFinite","∑(i:ℕ). [i<n]*(i:ℝ)^0*(0:ℝ)^i","[n≠0]"),
 Case("DivergentCancellation","∑(i:ℕ). (2:ℝ)^i-(2:ℝ)^i","0"),
 // A geometric rate can be symbolic, negative, divergent or missing.
 // The denominator is checked as a polynomial after scalar promotion.
 // The series is indexed from zero. At q=0 the first summand is still strict in the exponent.
 Case("PolylogSymbolic","∑(i:ℕ). q^i*((i:ℝ)+1)^a","[q≠0]·(polylog(-a,q)·q⁻¹)+[q=0]","Polylogarithm.series"),
 Case("PolylogInverse","∑(i:ℕ). q^i/(((i:ℝ)+1)^a)","[q≠0]·(polylog(a,q)·q⁻¹)+[q=0]","Polylogarithm.series"),
 Case("PolylogScale","∑(i:ℕ). b*q^i*((i:ℝ)+1)^a","[b≠0]·(b·([q≠0]·(polylog(-a,q)·q⁻¹)+[q=0]))","Polylogarithm.present"),
 Case("PolylogLog","∑(i:ℕ). (1/2)*(1/2:ℝ)^i*2^(-log(i+1))","polylog(log(2),(1/2:ℝ))","Polylogarithm.present"),
 Case("PolylogFraction","∑(i:ℕ). (1/2:ℝ)^i*(((i:ℝ)+1)^(3/2))","2·polylog((-3/2:ℝ),(1/2:ℝ))","Polylogarithm.series"),
 Case("PolylogExp","∑(i:ℕ). (1/3:ℝ)^i*exp(a*log((i:ℝ)+1))","3·polylog(-a,(1/3:ℝ))","Polylogarithm.series"),
 Case("PolylogPositiveBase","∑(i:ℕ). (1/2:ℝ)^i*3^(a*log((i:ℝ)+1))","2·polylog(-a·log(3),(1/2:ℝ))","Polylogarithm.series"),
 Case("PolylogZero","∑(i:ℕ). (0:ℝ)^i*((i:ℝ)+1)^(1/a)","guard(a≠0,(1:ℝ))","Polylogarithm.series"),
 Case("PolylogEndpoint","defined(∑(i:ℕ). (-1:ℝ)^i*((i:ℝ)+1)^a)","a<-1","Polylogarithm.series"),
 Case("PolylogDivergent","defined(∑(i:ℕ). (-2:ℝ)^i*((i:ℝ)+1)^a)","false","Polylogarithm.series"),
 Case("PolylogPartial","defined(∑(i:ℕ). b*q^i*((i:ℝ)+1)^(1/a))","a≠0∧b=0∨(a≠0∧q=0∨(a≠0∧(-1<q∧q<1)∨-1≤q∧(q≤1∧(a<0∧-1<a))))","Polylogarithm.present"),
 Case("PolylogDomain","defined(polylog(a,q))","-1<q∧q<1∨-1≤q∧(q≤1∧1<a)","Polylogarithm.defined"),
 Case("PolylogBoundary","defined(polylog(1,-1))","false","Polylogarithm.defined"),
 Case("PolylogAbsolute","defined(polylog(2,-1))","true","Polylogarithm.defined"),
 Case("PolylogMissing","defined(polylog(undefined(ℝ),0))","false","Polylogarithm.defined"),
 Case("PolylogAbsentRate","defined(polylog(2,undefined(ℝ)))","false","Polylogarithm.defined"),
 Case("PolylogZeroScaleRate","defined(∑(i:ℕ). 0*(1/b)^i*((i:ℝ)+1)^a)","b≠0","Polylogarithm.present"),
 Case("PolylogZeroScaleOrder","defined(∑(i:ℕ). 0*q^i*((i:ℝ)+1)^(1/a))","a≠0","Polylogarithm.present"),
 Case("ReciprocalSymbolic","∑(i:ℕ). q^i/((i:ℝ)+1)","guard(-1<q∧q<1,[q≠0]·(-q⁻¹·log(-q+1))+[q=0])","GeometricReciprocal.series"),
 Case("ReciprocalNegative","∑(i:ℕ). ((-1/2):ℝ)^i/(1+(i:ℝ))","-2·log(2)+2·log(3)","GeometricReciprocal.series"),
 Case("ReciprocalCancellation","∑(i:ℕ). (1+2*(i:ℝ)-(i:ℝ))⁻¹*(1/2)^i*b","[b≠0]·(2·b·log(2))","GeometricReciprocal.present"),
 Case("ReciprocalZero","∑(i:ℕ). (0:ℝ)^i/((i:ℝ)+4)","1/4","GeometricReciprocal.series"),
 Case("ReciprocalAlternating","defined(∑(i:ℕ). ((i:ℝ)+1)⁻¹*(-1:ℝ)^i)","false","GeometricReciprocal.series"),
 Case("ReciprocalHarmonic","defined(∑(i:ℕ). ((i:ℝ)+1)⁻¹*(1:ℝ)^i)","false","GeometricReciprocal.series"),
 Case("ReciprocalDivergent","∑(i:ℕ). ((i:ℝ)+1)⁻¹*b*(-2:ℝ)^i","guard(b=0,(0:ℝ))","GeometricReciprocal.present"),
 Case("ReciprocalPartial","∑(i:ℕ). a*((i:ℝ)+1)⁻¹*((1/b)^i)","guard(b≠0,[a≠0]·(guard(b< -1∨1<b,-a·b·log(1-b⁻¹))))","GeometricReciprocal.present"),
 Case("ReciprocalShift","∑(i:ℕ). (1/3)^i/(2*(i:ℝ)+6)","-27/2·log(2)+27/2·log(3)-21/4","GeometricReciprocal.At.step"),
 Case("ReciprocalNegativeScale","∑(i:ℕ). (1/2)^i/(-2*(i:ℝ)-4)","-2·log(2)+1","GeometricReciprocal.At.step"),
 Case("ReciprocalPole","defined(∑(i:ℕ). (1/2)^i/((i:ℝ)-1))","false"),
 // A symbolic displacement is independent of the geometric index.
 Case("ShiftedSquare","∑(i:ℕ). ((i:ℝ)+a)^2*q^i","guard(-1<q∧q<1,((a+q·(-q+1)⁻¹)^2+q·((-q+1)^2)⁻¹)·(-q+1)⁻¹)","ShiftedMoment.series"),
 Case("ShiftedSquareLifted","∑(i:ℕ). ((1/2:ℚ)^i:ℝ)*(a+(i:ℝ))^2","2·(a+1)^2+4","ShiftedMoment.series"),
 Case("ShiftedSquareWeighted","∑(i:ℕ). ((i:ℝ)+a)^2*b*(1/2)^i","[b≠0]·(b·(2·(a+1)^2+4))","ShiftedMoment.present"),
 Case("ShiftedSquareDivergent","∑(i:ℕ). b*(a⁻¹+(i:ℝ))^2*(2:ℝ)^i","guard(a≠0,[b≠0]·(undefined(ℝ)))","ShiftedMoment.present"),
 Case("ShiftedSquareGuard","∑(i:ℕ). guard(0<a,((i:ℝ)+a)^2*(1/2)^i)","guard(0<a,2·(a+1)^2+4)","ShiftedMoment.invariant_guard"),
 Case("IntegerGuard","∑(i:ℤ). guard(0<a,[i=1]*i)","guard(0<a,(1:ℤ))","ShiftedMoment.invariant_guard"),
 // The first moment of a symbolic ratio, where it converges.
 Case("SymbolicFirstMoment","∑(i:ℕ). (i:ℝ)*q^i","guard(-1<q∧q<1,q·((-q+1)^2)⁻¹)","SummationLinearity.first_geometricR")
];}
int main(string[] args){
	enforce(args.length==2);mkdirRecurse(args[1]);uint failed;
	foreach(c;cases())try{
		auto owner=Session.open(),a=owner.arena;FunctionSyntax s;s.declare("n:ℕ,a:ℝ,b:ℝ,x:ℝ,q:ℝ,f:ℤ→ℝ");
		auto r=s.run(a,c.input,[],Options(DensityMode.preserve,true)),e=s.run(a,c.expected),out_=s.format(a,r),want=s.format(a,e);
		bool equal(FunctionResult x,FunctionResult y){
			if(s.format(a,x)==s.format(a,y))return true;
			if(!(x.scalarOnly||x.lowered)||!(y.scalarOnly||y.lowered))return false;
			auto u=x.scalar.output,v=y.scalar.output;if(a.sort(u)==Sort.boolean||a.sort(v)==Sort.boolean)return false;
			auto sort=a.sort(u)==Sort.complex||a.sort(v)==Sort.complex?Sort.complex:Sort.real_;
			auto opts=Options(DensityMode.preserve,true);opts.expandPowers=true;opts.expandScalarEmbeddings=true;
			auto check=simplify(a,a.equal(a.castTo(u,sort),a.castTo(v,sort)),[],opts);return !check.exhausted&&check.output==a.boolean(true);
		}
		enforce(!r.exhausted&&!e.exhausted&&equal(r,e),c.name~": "~out_~"; expected "~want);
		auto fast=s.run(a,c.input),again=s.run(a,out_);enforce(!fast.exhausted&&!again.exhausted&&s.format(a,fast)==out_&&equal(r,again),c.name~" repeat");
		auto code=s.exportCertificate(a,r);if(c.proof.length)enforce(code.indexOf(c.proof)>=0,c.name~" missing proof");
		write(buildPath(args[1],c.name~".lean"),code);writeln(c.name,": ",out_);
	}catch(Exception e){++failed;writeln("FAILED ",c.name,": ",e.msg);}
	enforce(failed==0,to!string(failed)~" parity cases failed");

 uint symbolic;
 string[2][] shapes=[
  ["RealInterval","∑(i:ℤ). [a≤i]*[i≤b]*i"],
  ["AffineInterval","∑(i:ℤ). [a≤3*i+2]*[3*i+2≤b]*i"],
  ["RealSelector","∑(i:ℤ). [i=x]*(i+1)"],
  ["AffineSelector","∑(i:ℤ). [2*i=x]*(i+1)"],
  ["RealExclusion","∑(i:ℤ). [0≤i]*[i≠x]*(1/2)^i"]];
 foreach(c;shapes){
  auto o=Session.open();FunctionSyntax s;s.declare("a:ℝ,b:ℝ,x:ℝ");
  auto r=s.run(o.arena,c[1],[],Options(DensityMode.preserve,true));
  enforce(!r.exhausted&&s.format(o.arena,r).indexOf("∑(")<0,c[0]~": "~s.format(o.arena,r));
  write(buildPath(args[1],c[0]~".lean"),s.exportCertificate(o.arena,r));++symbolic;
 }
 foreach(c;[["PartialLinearityRight","∑(i:ℤ). [0≤i]*f(i)+[0≤i]*(1/2)^i"],
            ["PartialLinearity","∑(i:ℤ). [0≤i]*(1/2)^i+[0≤i]*f(i)"],
            ["PartialFiniteLinearity","∑(i:ℤ). [0≤i]*[i<n]*i+[0≤i]*[i<n]*f(i)"]]){
  auto o=Session.open();FunctionSyntax s;s.declare("n:ℕ,f:ℤ→ℝ");
  auto r=s.run(o.arena,c[1],[],Options(DensityMode.preserve,true));
  auto code=s.exportCertificate(o.arena,r);
  enforce(!r.exhausted&&code.indexOf("SummationLinearity.add_known")>=0,c[0]);
  write(buildPath(args[1],c[0]~".lean"),code);
 }
 uint checks;
 void numeric(string source,Rational expected){
  auto o=Session.open();FunctionSyntax s;auto r=s.run(o.arena,source);
  enforce(!r.exhausted&&(r.scalarOnly||r.lowered)&&o.arena.isNumber(r.scalar.output)&&o.arena.number(r.scalar.output)==Number(expected),source~": "~s.format(o.arena,r));++checks;
 }
 foreach(lo;-5..6)foreach(hi;-5..6){
  long total;
  foreach(i;-8..9)if(lo<=2*i&&2*i<=hi)total+=i;
  numeric("∑(i:ℤ). ["~to!string(lo)~"/2≤i]*[i≤"~to!string(hi)~"/2]*i",Rational(total));
 }
 foreach(x;-8..9){
  auto value=x%2==0?Rational(x/2+1):Rational(0);
  numeric("∑(i:ℤ). [i="~to!string(x)~"/2]*(i+1)",value);
  value=x%4==0?Rational(x/4+1):Rational(0);
  numeric("∑(i:ℤ). [2*i="~to!string(x)~"/2]*(i+1)",value);
 }
 // A bound that is not linear in the index stays open. Finite weighted
 // symbolic ratios are covered by weighted_summation.d, and the first
 // moment of a symbolic ratio by its guard of convergence above.
 foreach(source;["∑(i:ℤ). [-3≤i]*[i^2+1<n]*i"]){
  auto o=Session.open();FunctionSyntax s;s.declare("n:ℕ,q:ℝ");auto r=s.run(o.arena,source);
  enforce(!r.exhausted&&s.format(o.arena,r).indexOf("∑(")>=0,"unchecked nonlinear bound");
 }
 writeln(cases().length," exact cases; ",symbolic," symbolic families; 3 partial linearity certificates; ",checks," independent numeric checks; 1 nonlinear-bound check");return 0;
}
