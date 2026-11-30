module distribution_tests;
import qsym;
import std.exception:enforce,assertThrown;
import std.file:write,mkdirRecurse;
import std.path:buildPath;
import std.stdio:writeln;
@safe:

private struct Case{ string name,source,type,expected; }
private Case[] cases(){
	enum retryHalf="addD(δ((1:ℝ)),scaleD(1/2,d))",retryQuarter="addD(δ((2:ℝ)),scaleD(1/4,d))";
	string scaledSteps(string rate,string k="k",string seed="δ((3:ℝ))"){
		return "(μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n=0 then "~seed~" else scaleD("~rate~",f(n sub 1)))("~k~")";
	}
	string emittedSteps(string seed,string emission,string rate,string k,bool tailFirst=false){
		auto tail=rate.length?"scaleD("~rate~",f(n sub 1))":"f(n sub 1)";
		auto step=tailFirst?tail~","~emission:emission~","~tail;
		return "(μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n=0 then "~seed~" else addD("~step~"))("~k~")";
	}
	enum growing="(n+1:ℝ)/(n:ℝ)",shrinking="(n:ℝ)/(n+1:ℝ)";
	string discountedAtoms(string k,string rate="1/2",string seed="zeroD(ℝ)",bool tailFirst=false){
		auto tail="scaleD("~rate~",f(n sub 1))",atom="δ((n:ℝ))";
		return "(μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n=0 then "~seed~" else addD("~
			(tailFirst?tail~","~atom:atom~","~tail)~"))("~k~")";
	}
	enum uniformCountdown="(μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n=0 then δ((0:ℝ)) else addD(scaleD(1/(n+1),δ((n:ℝ))),scaleD(n/(n+1),f(n sub 1))))";
	enum indexedAtoms="(μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n=0 then zeroD(ℝ) else addD(δ((n:ℝ)),f(n sub 1)))";
	enum mixedLoop="(μ(d:Distribution(ℝ)).addD(addD(δ(0),δ(2)),d))";
	enum retry="(μ(d:Distribution(ℝ)).addD(addD(scaleD(1/4,δ(0)),scaleD(1/4,δ(2))),scaleD(1/2,d)))";
	string shift(string start,string step="n+1",string mass="1/2",string ratio="1/2"){
		auto seed="δ(("~start~":ℕ))";
		if(mass.length) seed="scaleD("~mass~","~seed~")";
		return "(μ(d:Distribution(ℕ)).addD("~seed~",scaleD("~ratio~",bindD(d,λ(n:ℕ).δ("~step~")))))";
	}
	string walk(string start="0",string step="n+1",string weight="1/2",string rate="1/2"){
		auto seed=weight.length?"scaleD("~weight~",δ(n))":"δ(n)";
		return "(μ(f:ℕ→Distribution(ℕ)).λ(n:ℕ).addD("~seed~",scaleD("~rate~",f("~step~"))))("~start~")";
	}
	string flip(string seed="δ(false)",string rate="1/2"){
		return "(μ(d:Distribution(𝔹)).addD("~seed~",scaleD("~rate~",bindD(d,λ(b:𝔹).δ(¬b)))))";
	}
	string reflectAcross(string expression="5-x",string seed="δ((1:ℝ))",string ratio="1/2"){
		return "(μ(d:Distribution(ℝ)).addD("~seed~",scaleD("~ratio~",bindD(d,λ(x:ℝ).δ("~expression~")))))";
	}
	string reflect(string seed="δ((2:ℝ))",string rate="1/2"){
		return "(μ(d:Distribution(ℝ)).addD("~seed~",scaleD("~rate~",bindD(d,λ(x:ℝ).δ(-x)))))";
	}
	string signRetry(string seed="abs(get(n,0))",string step="-get(n,0)",bool reversed=false){
		auto retry="scaleD(1/2,f(("~step~",false)))",exit="scaleD(1/4,f((get(n,0),true)))";
		return "(μ(f:ℝ×𝔹→Distribution(ℝ)).λ(n:ℝ×𝔹).if get(n,1) then δ("~seed~
			") else addD("~(reversed?exit~","~retry:retry~","~exit)~"))";
	}
	string naturalRetry(string payload="get(n,1)"){
		return "(μ(f:ℕ×ℝ→Distribution(ℝ)).λ(n:ℕ×ℝ).if get(n,0)=0 then δ(get(n,1)) else addD("~
			"scaleD(1/2,f((get(n,0)+1,"~payload~"))),scaleD(1/4,f((0,get(n,1))))))";
	}
	auto counter=shift("0");
	enum endless="(μ(d:Distribution(ℝ)).addD(δ(0),d))";
	enum twoArms="(μ(d:Distribution(ℝ)).addD(scaleD(1/4,addD(δ(0),d)),scaleD(1/4,addD(d,δ(2)))))";
	return [
	Case("Dirac","δ(2)","Distribution(ℕ)"),
	Case("NaturalDirac","(δ(2):Distribution(ℕ))","Distribution(ℕ)"),
	Case("FunctionDirac","δ(λ(n:ℕ).n)","Distribution(ℕ→ℕ)"),
	Case("TypeDirac","δ(Distribution(ℝ))","Distribution(Type)"),
	Case("NestedDirac","δ(δ(2))","Distribution(Distribution(ℕ))"),
	Case("SetDirac","δ({x:ℝ|x≠0})","Distribution(Set(ℝ))"),
	Case("DistributionIdentity","λ(d:Distribution(ℝ)).Λ(x:ℝ).d[x]","Distribution(ℝ)→Distribution(ℝ)"),
	Case("DistributionFunction","λ(p:Distribution(ℝ)).δ(p)","Distribution(ℝ)→Distribution(Distribution(ℝ))"),
	Case("Lebesgue","Λ(x:ℝ).λ[x]","Distribution(ℝ)"),
	Case("UntypedLebesgue","Λx.λ[x]","Distribution(ℝ)"),
	Case("UntypedIntegral","∫dx x*δ(2)[x]","ℝ"),
	Case("Marginal","Λ(x:ℝ).∫(y:ℝ).δ(y)[x]*λ[y]","Distribution(ℝ)"),
	Case("BarePuncture","[x≠0]·λ[x]","Distribution(ℝ)"),
	Case("BareLebesgue","λ[x]","Distribution(ℝ)"),
	Case("Interval","∫dx [-1≤x≤1]·λ[x]","ℝ"),
	Case("PuncturedInterval","∫dx [x≠0]·λ[x]·[-1≤x≤1]","ℝ"),
	Case("UnboundedPuncture","∫dx [x≠0]·λ[x]","ℝ","undefined(ℝ)"),
	Case("ZeroIntegral","∫dx 0","ℝ","0"),
	Case("StrictInterval","∫dx [-1<x<1]·λ[x]","ℝ","2"),
	Case("EmptyInterval","∫dx [2≤x≤1]·λ[x]","ℝ","0"),
	Case("SingletonIntegral","∫dx [x=0]·λ[x]","ℝ","0"),
	Case("ShiftedPuncture","∫dx [2*x≠1]·[-1≤x≤1]·λ[x]","ℝ","2"),
	Case("IntersectedIntervals","∫dx [0≤x≤3]·λ[x]·[-1≤x≤1]","ℝ","1"),
	Case("SignedInterval","∫dx (-3)*[-1≤x≤1]·λ[x]","ℝ","-6"),
	Case("LinearInterval","∫dx [0≤2*x+1]·[3*x≤6]·λ[x]","ℝ","5/2"),
	Case("AtomDensityAway","densityAtD(δ((2:ℝ)),0)","ℝ","0"),
	Case("AtomDensityAt","densityAtD(δ((2:ℝ)),2)","ℝ","undefined(ℝ)"),
	Case("MixedDensityFunction","λ(x:ℝ).(δ(0)[x]+[0≤x≤1]*λ[x])//λ[x]","ℝ→ℝ","λ(x:{x:ℝ | x≠0}). [0≤x∧x≤1]"),
	Case("MixedDensityAtAtom","densityAtD(Λ(x:ℝ).δ(0)[x]+[0≤x≤1]*λ[x],0)","ℝ","undefined(ℝ)"),
	Case("MixedDensityInside","densityAtD(Λ(x:ℝ).δ(0)[x]+[0≤x≤1]*λ[x],1/2)","ℝ","1"),
	Case("MixedDensityEndpoint","densityAtD(Λ(x:ℝ).[0≤x≤1]*λ[x]+δ(0)[x],1)","ℝ","1"),
	Case("MixedDensityOutside","densityAtD(Λ(x:ℝ).δ(0)[x]+[0≤x≤1]*λ[x],2)","ℝ","0"),
	Case("MixedDensityHole","densityAtD(Λ(x:ℝ).δ(0)[x]+(1/(x-1))*λ[x],1)","ℝ","0⁻¹"),
	Case("MixedDensityNestedWeights","densityAtD(addD(δ((0:ℝ)),weightD(λ(x:ℝ).x,weightD(λ(x:ℝ).(-2),lebesgueD()))),3)","ℝ","-6"),
	Case("MixedDensityPartialAtom","densityAtD(addD(δ(undefined(ℝ)),lebesgueD()),1)","ℝ"),
	Case("MixedDensityPartialQuery","densityAtD(addD(lebesgueD(),δ((2:ℝ))),undefined(ℝ))","ℝ"),
	Case("SignedFibreCancel","densityAtD(Λ(x:ℝ).δ(0)[x]+(-δ(0)[x])+[0≤x≤1]*λ[x],0)","ℝ","1"),
	Case("SignedFibreResidual","densityAtD(Λ(x:ℝ).2*δ(0)[x]+(-δ(0)[x])+λ[x],0)","ℝ","undefined(ℝ)"),
	Case("SignedFibreDistinct","densityAtD(Λ(x:ℝ).δ(0)[x]+(-δ(2)[x])+λ[x],2)","ℝ","undefined(ℝ)"),
	Case("SignedFibreAway","densityAtD(Λ(x:ℝ).δ(0)[x]+(-δ(2)[x])+λ[x],1)","ℝ","1"),
	Case("SignedFibreZeroScale","densityAtD(scaleD(0,δ((3:ℝ))),3)","ℝ","0"),
	Case("SignedFibrePartialWeight","densityAtD(Λ(x:ℝ).(1/x)*δ(0)[x]+λ[x],1)","ℝ","undefined(ℝ)"),
	Case("SignedFibreRegularHole","densityAtD(Λ(x:ℝ).δ(0)[x]+((1/x)*λ[x]+(-δ(0)[x])),0)","ℝ","0⁻¹"),
	Case("SignedFibreSymbolic","λ(a:ℝ).densityAtD(Λ(x:ℝ).δ(a)[x]+(λ[x]+(-δ(a)[x])),a)","ℝ→ℝ","λ(a:ℝ). (1:ℝ)"),
	Case("CubicGraph","(λ[x]·δ(x^3)[y])//λ[y]","Distribution(ℝ)","(3·cbrt(y)^2)⁻¹·δ(cbrt(y))[x]"),
	Case("CubicNegativeFibre","(λ(y:ℝ). (λ[x]·δ(x^3)[y])//λ[y])(-8)","Distribution(ℝ)","Λ(x:ℝ). 1/12·δ(-2)[x]"),
	Case("FifthNegativeFibre","(λ(y:ℝ). (λ[x]·δ(x^5)[y])//λ[y])(-32)","Distribution(ℝ)","Λ(x:ℝ). 1/80·δ(-2)[x]"),
	Case("SeventhPositiveMass","(λ(y:ℝ). ∫dx λ[x]·δ(x^7)[y]//λ[y])(128)","ℝ","1/448"),
	Case("FifthSymbolicFibre","λ[x]·δ(x^5)[y]//λ[y]","Distribution(ℝ)"),
	Case("CubicExcludedFibre","(λ(y:ℝ). [0<x]·λ[x]·δ(x^3)[y]//λ[y])(0)","Distribution(ℝ)","Λ(x:ℝ). 0·δ(0)[x]"),
	Case("CubicCriticalDefined","defined(graphFibreD(λ(x:ℝ).x^3,0))","𝔹","false"),
	Case("FifthMissingQuery","(λ(y:ℝ). [0<x]·λ[x]·δ(x^5)[y]//λ[y])(undefined(ℝ))","Distribution(ℝ)","undefined(Distribution(ℝ))"),
	Case("CubicCriticalDensity","densityAtD(Λy. ∫dx λ[x]·δ(x³)[y],0)","ℝ","0⁻¹"),
	Case("CubicExcludedDensity","densityAtD(Λy. ∫dx λ[x]·δ(x³)[y]·[x≠0],0)","ℝ","0"),
	Case("CubicPartialDensity","densityAtD(pushforwardOnD(λ(x:ℝ).0<x⁻¹,λ(x:ℝ).x^3),0)","ℝ","undefined(ℝ)"),
	Case("CubicSymbolicPartialDensity","densityAtD(pushforwardOnD(λ(x:ℝ).0<(x-2)⁻¹,λ(x:ℝ).x^3),y)","ℝ"),
	Case("CubicRegularHole","densityAtD(pushforwardOnD(λ(x:ℝ).0<(x-2)⁻¹,λ(x:ℝ).x^3),8)","ℝ","undefined(ℝ)"),
	Case("CubicPartialComparison","0<densityAtD(pushforwardOnD(λ(x:ℝ).0<(x-2)⁻¹,λ(x:ℝ).x^3),8)","𝔹","undefined(𝔹)"),
	Case("CubicRegularDensity","densityAtD(pushforwardOnD(λ(x:ℝ).0<x⁻¹,λ(x:ℝ).x^3),8)","ℝ","1/12"),
	Case("CubicMissingDensity","densityAtD(pushforwardOnD(λ(x:ℝ).false,λ(x:ℝ).x^3),undefined(ℝ))","ℝ","undefined(ℝ)"),
	Case("CubicPredicateParameter","λ(p:ℝ→𝔹).densityAtD(pushforwardOnD(p,λ(x:ℝ).x^3),-8)","(ℝ→𝔹)→ℝ"),
	Case("CubicMissingPredicate","densityAtD(pushforwardOnD(undefined(ℝ→𝔹),λ(x:ℝ).x^3),8)","ℝ","undefined(ℝ)"),
	Case("FifthChart","Λy. ∫dx λ[x]·δ(x^5)[y]·[x≠0]","Distribution(ℝ)"),
	Case("CubicCriticalSource","Λy. ∫dx λ[x]·δ(x³)[y]·[0≤x]","Distribution(ℝ)"),
	Case("CubicPartialSource","pushforwardOnD(λ(x:ℝ).0<x⁻¹,λ(x:ℝ).x^3)","Distribution(ℝ)"),
	Case("WeightedFibreCancel","densityAtD(Λy. ∫dx λ[x]·δ(x²)[y]·x,4)","ℝ","0"),
	Case("WeightedFibreZero","densityAtD(Λy. ∫dx λ[x]·δ(x²)[y]·x,0)","ℝ","0"),
	Case("WeightedFibreCritical","densityAtD(integralD(λ(x:ℝ).scaleD(1+x²,δ(x*x))),0)","ℝ","undefined(ℝ)"),
	Case("WeightedFibreGap","densityAtD(integralD(λ(x:ℝ).scaleD(1+x²,δ(x*x))),-1)","ℝ","0"),
	Case("WeightedFibreMissing","densityAtD(bindD(weightD(λ(x:ℝ).x,lebesgueD()),λ(x:ℝ).δ(x²)),undefined(ℝ))","ℝ","undefined(ℝ)"),
	Case("WeightedSquareAbs","Λy. ∫dx λ[x]·δ(x²)[y]·abs(x)","Distribution(ℝ)","Λ(y:ℝ). [0<y]·λ[y]"),
	Case("BareCriticalGraph","Λy. ∫dx λ[x]·δ((1-2*x)^2)[y]","Distribution(ℝ)","Λ(y:ℝ). λ[1/2-1/2·sqrt(y), 1/2+1/2·sqrt(y)]"),
	Case("RadiusRational","Λy. ∫dx λ[x]·δ((x/3-1)*(x/3-1))[y]","Distribution(ℝ)","Λ(y:ℝ). λ[3-3·sqrt(y), 3+3·sqrt(y)]"),
	Case("RadiusUnit","Λy. ∫dx λ[x]·δ(x²)[y]","Distribution(ℝ)","Λ(y:ℝ). λ[-sqrt(y), sqrt(y)]"),
	Case("ScaledSquare","Λy. ∫dx λ[x]·δ((2*x)^2)[y]","Distribution(ℝ)","Λ(y:ℝ). λ[-(1/2·sqrt(y)), 1/2·sqrt(y)]"),
	Case("ScaledFour","Λy. ∫dx λ[x]·δ(4*x²)[y]","Distribution(ℝ)","Λ(y:ℝ). λ[-(1/2·sqrt(y)), 1/2·sqrt(y)]"),
	Case("ExpandedSquare","Λy. ∫dx λ[x]·δ(4*x²-4*x+1)[y]","Distribution(ℝ)","Λ(y:ℝ). λ[1/2-1/2·sqrt(y), 1/2+1/2·sqrt(y)]"),
	Case("SymmetricBand","Λy. ∫dx [0≤x≤1]·λ[x]·δ((1-2*x)^2)[y]","Distribution(ℝ)","Λ(y:ℝ). [y≤1]·λ[1/2-1/2·sqrt(y), 1/2+1/2·sqrt(y)]"),
	Case("OpenSquareWindow","Λy. ∫dx [0<x<1]·λ[x]·δ((1-2*x)^2)[y]","Distribution(ℝ)","Λ(y:ℝ). [y<1]·λ[1/2-1/2·sqrt(y), 1/2+1/2·sqrt(y)]"),
	Case("OpenSquareExpanded","Λy. ∫dx [-1<x<1]·λ[x]·δ(4*x²)[y]","Distribution(ℝ)","Λ(y:ℝ). [y<4]·λ[-(1/2·sqrt(y)), 1/2·sqrt(y)]"),
	Case("OpenSquareArgument","λ(k:Distribution(ℝ)→𝔹). k(Λy. ∫dx [0<x<1]·λ[x]·δ((1-2*x)^2)[y])","(Distribution(ℝ)→𝔹)→𝔹"),
	Case("OpenSquareAtCritical","densityAtD(Λy. [y<1]·λ[1/2-1/2·sqrt(y),1/2+1/2·sqrt(y)],0)","ℝ","undefined(ℝ)"),
	Case("OpenSquareAtEdge","densityAtD(Λy. [y<1]·λ[1/2-1/2·sqrt(y),1/2+1/2·sqrt(y)],1)","ℝ","0"),
	Case("OpenSquareInside","densityAtD(Λy. [y<1]·λ[1/2-1/2·sqrt(y),1/2+1/2·sqrt(y)],1/4)","ℝ","1"),
	Case("OpenSquareExcludedCritical","densityAtD(Λy. [y<0]·λ[-sqrt(y),sqrt(y)],0)","ℝ","0"),
	Case("OpenSquareMass","∫dy [y<1]·λ[1/2-1/2·sqrt(y),1/2+1/2·sqrt(y)]","ℝ","1"),
	Case("OpenSquareEmptyMass","∫dy [y<0]·λ[-sqrt(y),sqrt(y)]","ℝ","0"),
	Case("OpenSquareMissingBound","∫dy [y<undefined(ℝ)]·λ[-sqrt(y),sqrt(y)]","ℝ","undefined(ℝ)"),
	Case("HalfOpenSquareEdge","densityAtD(Λy. ∫dx [0≤x<1]·λ[x]·δ((1-2*x)^2)[y],1)","ℝ","1/4"),
	Case("ExpandedBand","Λy. ∫dx [-1≤x≤1]·λ[x]·δ(4*x²)[y]","Distribution(ℝ)","Λ(y:ℝ). [y≤4]·λ[-(1/2·sqrt(y)), 1/2·sqrt(y)]"),
	Case("ScaledSquareAtFour","densityAtD(Λy. ∫dx λ[x]·δ(4*x²)[y],4)","ℝ","1/4"),
	Case("PointBand","Λy. ∫dx [1≤x≤1]·λ[x]·δ((x-1)^2)[y]","Distribution(ℝ)","Λ(y:ℝ). [y≤0]·λ[1-sqrt(y), 1+sqrt(y)]"),
	Case("BandCutBelow","densityAtD(Λy. [y≤-1]·λ[-sqrt(y), sqrt(y)],0)","ℝ","0"),
	Case("ChartSumRadius","Λy. λ[±(y+1)]","Distribution(ℝ)","radiusImageD(0,λ(y:ℝ). y+1)"),
	Case("ChartWeightedSource","bindD(Λs. [s≤1]·λ[±(1/2·sqrt(s))],λ(t:ℝ).δ(t))","Distribution(ℝ)"),
	Case("CoverDensityZero","densityAtD(Λy. λ[-sqrt(y),sqrt(y)],0)","ℝ","undefined(ℝ)"),
	Case("CoverDensityPositive","densityAtD(Λy. λ[-sqrt(y),sqrt(y)],4)","ℝ","1/2"),
	Case("CoverDensityGap","densityAtD(Λy. λ[-sqrt(y),sqrt(y)],-2)","ℝ","0"),
	Case("CoverAsymmetric","Λy. λ[y+1,y²]","Distribution(ℝ)"),
	Case("CoverScaled","Λy. λ[-1/2·sqrt(y),1/2·sqrt(y)]","Distribution(ℝ)","Λ(y:ℝ). λ[-(1/2·sqrt(y)), 1/2·sqrt(y)]"),
	Case("CoverShifted","Λy. λ[3-3·sqrt(y),3+3·sqrt(y)]","Distribution(ℝ)","Λ(y:ℝ). λ[3-3·sqrt(y), 3+3·sqrt(y)]"),
	Case("CoverDuplicate","Λy. λ[y,y]","Distribution(ℝ)"),
	Case("CoverNested","bindD(Λs. λ[s+1,s²],λ(t:ℝ).δ(t))","Distribution(ℝ)"),
	Case("CoverThree","Λy. λ[y-1,y,y+1]","Distribution(ℝ)"),
	Case("CoordinateRayOpenLeft","Λx. λ[[x<0]·x²]","Distribution(ℝ)","Λ(x:ℝ). ([x<0]·(-2·x))·λ[x]"),
	Case("CoordinateRayClosedLeft","Λt. λ[[t≤0]·t⁴]","Distribution(ℝ)","Λ(t:ℝ). ([t≤0]·(-4·t^3))·λ[t]"),
	Case("CoordinateRayOpenRight","Λv. λ[[0<v]·v²]","Distribution(ℝ)","Λ(v:ℝ). ([0<v]·(2·v))·λ[v]"),
	Case("CoordinateRayClosedRight","Λu. λ[[0≤u]·u³]","Distribution(ℝ)","Λ(u:ℝ). ([0≤u]·(3·u^2))·λ[u]"),
	Case("CoordinateRayDensity","densityAtD(Λx. λ[[x<0]·x²],-2)","ℝ","4"),
	Case("CoordinateRayCut","densityAtD(Λx. λ[[x≤0]·x²],0)","ℝ","0"),
	Case("CoordinateRayMass","∫dx [-1≤x≤1]·λ[[x<0]·x²]","ℝ","1"),
	Case("CoordinateRayArgument","λ(k:Distribution(ℝ)→𝔹). k(Λx. λ[[x<0]·x²])","(Distribution(ℝ)→𝔹)→𝔹"),
	Case("CoordinateCorner","Λx. λ[[0<x]·x]","Distribution(ℝ)","Λ(y:ℝ). (∫dx λ[x]·δ(x^2)[y]·[x=0])+[0<y]·λ[y]"),
	Case("CoordinateCornerAt","densityAtD(Λx. λ[[0<x]·x],0)","ℝ","undefined(ℝ)"),
	Case("CoordinateCornerClosedAt","densityAtD(Λx. λ[[0≤x]·x],0)","ℝ","undefined(ℝ)"),
	Case("CoordinateCornerOff","densityAtD(Λx. λ[[0<x]·x],-2)","ℝ","0"),
	Case("CoordinateCornerOn","densityAtD(Λx. λ[[0<x]·x],2)","ℝ","1"),
	Case("CoordinateCornerLeft","densityAtD(Λx. λ[[x≤0]·x],-2)","ℝ","1"),
	Case("CoordinateCornerMass","∫dx [-1≤x≤1]·λ[[x>0]·x]","ℝ","1"),
	Case("CoordinateCornerPartial","∫dx [-1≤x≤1]·λ[[x>0]·x]·(1/x)","ℝ"),
	Case("CoordinateCornerArgument","λ(k:Distribution(ℝ)→𝔹). k(Λx. λ[[0<x]·x])","(Distribution(ℝ)→𝔹)→𝔹"),
	Case("CoordinateJumps","Λx. λ[[x<-1]·x²+[x>1]·x]","Distribution(ℝ)","Λ(x:ℝ). δ(-1)[x]+(δ(1)[x]+([x<-1]·(-2·x)+[1<x])·λ[x])"),
	Case("CoordinateJumpsSwapped","Λx. λ[[2<x]·x+[x<-1/2]·x²]","Distribution(ℝ)","Λ(x:ℝ). 1/4·δ(-1/2)[x]+(2·δ(2)[x]+([x<-1/2]·(-2·x)+[2<x])·λ[x])"),
	Case("CoordinateJumpsAt","densityAtD(Λx. λ[[x<-1]·x²+[1<x]·x],1)","ℝ","undefined(ℝ)"),
	Case("CoordinateJumpsOff","densityAtD(Λx. λ[[x<-1]·x²+[1<x]·x],-2)","ℝ","4"),
	Case("CoordinateJumpsClosed","∫dx [-1≤x≤1]·λ[[x<-1]·x²+[x>1]·x]","ℝ","2"),
	Case("CoordinateJumpsOpen","∫dx [-1<x<1]·λ[[x<-1]·x²+[x>1]·x]","ℝ","0"),
	Case("CoordinateJumpsBoth","∫dx [-2≤x≤2]·λ[[x<-1]·x²+[x>1]·x]","ℝ","6"),
	Case("GridPolynomial","Λx. λ[x³-x]","Distribution(ℝ)","Λ(x:ℝ). (abs(3·x^2-1))·λ[x]"),
	Case("GridSmoothJoin","densityAtD(Λx. λ[x+[0<x]·x²],0)","ℝ","1"),
	Case("GridArgument","λ(k:Distribution(ℝ)→𝔹). k(Λx. λ[x³-x])","(Distribution(ℝ)→𝔹)→𝔹"),
	Case("GridMixed","Λx. λ[[0<x]·x-[1<x]·(x-1)+2·[2≤x]]","Distribution(ℝ)"),
	Case("GridMixedClosed","∫dx [0≤x≤2]·λ[[0<x]·x-[1<x]·(x-1)+2·[2≤x]]","ℝ","3"),
	Case("GridMixedOpen","∫dx [0<x<2]·λ[[0<x]·x-[1<x]·(x-1)+2·[2≤x]]","ℝ","1"),
	Case("GridCornerDensity","densityAtD(Λx. λ[[0<x]·x-[1<x]·(x-1)+2·[2≤x]],1)","ℝ","undefined(ℝ)"),
	Case("GridJumpDensity","densityAtD(Λx. λ[[0<x]·x-[1<x]·(x-1)+2·[2≤x]],2)","ℝ","undefined(ℝ)"),
	Case("GridRegularDensity","densityAtD(Λx. λ[[0<x]·x-[1<x]·(x-1)+2·[2≤x]],1/2)","ℝ","1"),
	Case("GridRationalCorner","densityAtD(Λx. λ[abs(2*x-3)],3/2)","ℝ","undefined(ℝ)"),
	Case("GridDownwardJump","∫dx [0≤x≤1]·λ[[x<1/2]·3]","ℝ","3"),
	Case("GridPartialTest","∫dx [0≤x≤2]·λ[abs(2*x-3)]·(2*x-3)⁻¹","ℝ"),
	Case("GridSpike","Λx. λ[[x=0]]","Distribution(ℝ)","Λ(x:ℝ). λ[([x=0])]"),
	Case("CoordinateSquare","Λx. λ[x²]","Distribution(ℝ)","Λ(x:ℝ). (2·abs(x))·λ[x]"),
	Case("CoordinateSquareProduct","Λx. λ[x*x]","Distribution(ℝ)","Λ(x:ℝ). (2·abs(x))·λ[x]"),
	Case("CoordinateSquareNegative","densityAtD(Λx. λ[x²],-2)","ℝ","4"),
	Case("CoordinateSquarePositive","densityAtD(Λx. λ[x²],2)","ℝ","4"),
	Case("CoordinateSquareZero","densityAtD(Λx. λ[x²],0)","ℝ","0"),
	Case("CoordinateSquareLeftMass","∫dx [-1≤x≤0]·λ[x²]","ℝ","1"),
	Case("CoordinateSquareRightMass","∫dx [0≤x≤1]·λ[x²]","ℝ","1"),
	Case("CoordinateSquareZeroTest","∫dx 0·λ[x²]","ℝ","0"),
	Case("CoordinateSquareArgument","λ(k:Distribution(ℝ)→𝔹). k(Λx. λ[x²])","(Distribution(ℝ)→𝔹)→𝔹"),
	Case("CoverSingle","Λy. λ[1+y]","Distribution(ℝ)","Λ(x:ℝ). λ[x]"),
	Case("CoverAffineDensity","densityAtD(Λy. λ[3-2*y],1)","ℝ","2"),
	Case("CoverRegularSum","Λy. λ[sinh(y)]+λ[asinh(y)]","Distribution(ℝ)","Λ(y:ℝ). (cosh(y))·λ[y]+(sqrt(y^2+1)⁻¹)·λ[y]"),
	Case("CoverPairing","λ(t:ℝ→ℝ). ∫dy t(y)·λ[-sqrt(y),sqrt(y)]","(ℝ→ℝ)→ℝ"),
	Case("CoverPairingMissingEndpoint","∫dy y⁻¹·λ[-sqrt(y),sqrt(y)]","ℝ","undefined(ℝ)"),
	Case("CoverPairingGap","∫dy [0<y]·[y<0]·λ[-sqrt(y),sqrt(y)]","ℝ","0"),
	Case("CoverPairingShifted","λ(t:ℝ→ℝ). ∫dy t(y)·λ[3-3·sqrt(y),3+3·sqrt(y)]","(ℝ→ℝ)→ℝ"),
	Case("CoordinateSin","Λy. λ[sin(y)]","Distribution(ℝ)","Λ(y:ℝ). (abs(cos(y)))·λ[y]"),
	Case("CoordinateGaussian","Λy. λ[exp(-y²)]","Distribution(ℝ)","Λ(y:ℝ). (2·abs(y)·exp(-y^2))·λ[y]"),
	Case("CoordinateCosAffine","Λy. λ[cos(2*y+1)]","Distribution(ℝ)","Λ(y:ℝ). (2·abs(sin(2·y+1)))·λ[y]"),
	Case("CoordinateSmoothProduct","Λy. λ[sin(y)*exp(y)]","Distribution(ℝ)","Λ(y:ℝ). (abs(exp(y)·sin(y)+exp(y)·cos(y)))·λ[y]"),
	Case("CoordinateSmoothPower","densityAtD(Λy. λ[(1+sin(y))^3],0)","ℝ","3"),
	Case("CoordinateHyperbolic","densityAtD(Λy. λ[cosh(sinh(y))+sinh(2*y)],0)","ℝ","2"),
	Case("CoordinateRestrictedSin","Λy. λ[sin(y) | x. 0<x]","Distribution(ℝ)","Λ(y:ℝ). ([0<sin(y)]·abs(cos(y)))·λ[y]"),
	Case("CoordinateRestrictedSinAtZero","densityAtD(Λy. λ[sin(y) | x. 0<x],0)","ℝ","0"),
	Case("PositiveCoordinateLog","densityAtD(Λx. λ[log(1+x²)],1)","ℝ","1"),
	Case("PositiveCoordinateStationary","densityAtD(Λx. λ[log(1+x²)],0)","ℝ","0"),
	Case("PositiveCoordinateRoot","densityAtD(Λx. λ[sqrt(9+16*x²)],1)","ℝ","16/5"),
	Case("PositiveCoordinateInverse","densityAtD(Λx. λ[(1+x²)⁻¹],1)","ℝ","1/2"),
	Case("PositiveCoordinateMixed","densityAtD(Λx. λ[log(exp(sin(x))+cosh(x))],0)","ℝ","1/2"),
	Case("PositiveCoordinateNestedRoot","densityAtD(Λx. λ[log(sqrt(9+16*x²))],1)","ℝ","16/25"),
	Case("PositiveCoordinateNestedInverse","densityAtD(Λx. λ[log((1+x²)⁻¹)],1)","ℝ","1"),
	Case("PositiveCoordinatePower","densityAtD(Λx. λ[log((exp(x)+1)^3)],0)","ℝ","3/2"),
	Case("PositiveCoordinateRestricted","densityAtD(Λx. λ[sqrt(9+16*x²) | u. 0<u<5],1)","ℝ","0"),
	Case("PositiveCoordinateClosed","densityAtD(Λx. λ[sqrt(9+16*x²) | u. 0<u≤5],1)","ℝ","16/5"),
	Case("CenteredCoordinateLog","densityAtD(Λx. λ[log(x^2+x+1)],0)","ℝ","1"),
	Case("CenteredCoordinateStationary","densityAtD(Λx. λ[log(x^2+x+1)],-1/2)","ℝ","0"),
	Case("CenteredCoordinateRoot","densityAtD(Λx. λ[sqrt(x^2-6*x+25)],0)","ℝ","3/5"),
	Case("CenteredCoordinateSquares","densityAtD(Λx. λ[log(x^2+(x-1)^2)],0)","ℝ","2"),
	Case("CenteredCoordinateQuartic","densityAtD(Λx. λ[log(x^4-4*x^3+7*x^2-6*x+4)],0)","ℝ","3/2"),
	Case("CenteredCoordinateNested","densityAtD(Λx. λ[log((x^2-2*x+1)*exp(x)+1)],0)","ℝ","1/2"),
	Case("CoordinateTouchingLog","Λx. λ[log(x^2-2*x+1)]","Distribution(ℝ)"),
	Case("CoordinateSignChangeLog","Λx. λ[log(x^2-3*x+1)]","Distribution(ℝ)"),
	Case("FlatCoordinateUnitJump","∫dx λ[exp([0≤x]·1)]","ℝ","e-1"),
	Case("FlatCoordinateReversed","∫dx λ[exp([x<0]·1)]","ℝ","e-1"),
	Case("FlatCoordinateClosed","massD(Λx. λ[exp([x≤0]·1)])","ℝ","e-1"),
	Case("FlatCoordinateTwoJumps","∫dx λ[exp([x<0]·2+[1<x]·3)]","ℝ","exp(2)+exp(3)-2"),
	Case("FlatCoordinateLog","∫dx λ[log(1+[0≤x]·2)]","ℝ","log(3)"),
	Case("FlatCoordinateRoot","∫dx λ[sqrt(1+[0≤x]·3)]","ℝ","1"),
	Case("FlatCoordinateReciprocal","∫dx λ[(1+[0≤x]·1)⁻¹]","ℝ","1/2"),
	Case("FlatCoordinateSinh","∫dx λ[sinh([0≤x]·1)]","ℝ","sinh(1)"),
	Case("FlatCoordinateArsinh","∫dx λ[asinh([0≤x]·1)]","ℝ","asinh(1)"),
	Case("FlatCoordinateGrowing","∫dx λ[exp(x+[0≤x]·2)]","ℝ"),
	Case("FlatCoordinateBoundary","∫dx λ[log([0≤x]·2)]","ℝ"),
	Case("TraceCoordinateExpJump","densityAtD(Λx. λ[exp([0≤x]·2)],0)","ℝ","undefined(ℝ)"),
	Case("TraceCoordinateExpRight","densityAtD(Λx. λ[exp(x+[0≤x]·2)],1)","ℝ","exp(3)"),
	Case("TraceCoordinateExpLeft","densityAtD(Λx. λ[exp(x+[0≤x]·2)],-1)","ℝ","exp(-1)"),
	Case("TraceCoordinateTwo","densityAtD(Λx. λ[exp([x<0]·2+[1<x]·3)],1)","ℝ","undefined(ℝ)"),
	Case("TraceCoordinateLog","densityAtD(Λx. λ[log(1+abs(x)+[0≤x]·2)],1)","ℝ","1/4"),
	Case("TraceCoordinateLogJump","densityAtD(Λx. λ[log(1+abs(x)+[0≤x]·2)],0)","ℝ","undefined(ℝ)"),
	Case("TraceCoordinateRoot","densityAtD(Λx. λ[sqrt(1+[0≤x]·3)],1)","ℝ","0"),
	Case("TraceCoordinateReciprocal","densityAtD(Λx. λ[(1+abs(x)+[0≤x]·2)⁻¹],1)","ℝ","1/16"),
	Case("TraceCoordinateMixed","densityAtD(Λx. λ[log(1+abs(x)+[1≤x]·2)],0)","ℝ","undefined(ℝ)"),
	Case("TraceCoordinateDomain","densityAtD(Λx. λ[([0≤x]·2)⁻¹],1)","ℝ"),
	Case("ProbeGridJump","densityAtD(Λx. λ[x+[1≤x]·3],1)","ℝ","undefined(ℝ)"),
	Case("ProbeGridJumpAway","densityAtD(Λx. λ[x+[1≤x]·3],2)","ℝ","1"),
	Case("ProbeGridCorners","densityAtD(Λx. λ[abs(x-1)+abs(x+1)],-1)","ℝ","undefined(ℝ)"),
	Case("ProbeGridMiddle","densityAtD(Λx. λ[abs(x-1)+abs(x+1)],0)","ℝ","0"),
	Case("ProbeGridAffine","densityAtD(Λx. λ[2*abs(x-1)],2/3)","ℝ","2"),
	Case("DecreasingSmoothJoin","Λx. λ[[x<0]·(-2*x)+[0≤x]·(-2*x+x^2)]","Distribution(ℝ)","Λ(x:ℝ). ([0≤x]·abs(2·x-2)+[x<0]·2)·λ[x]"),
	Case("DecreasingSmoothFraction","Λx. λ[[x<1]·(-x/2)+[1≤x]·((x-1)^2-x/2)]","Distribution(ℝ)"),
	Case("BoundNeutralMass","λ(f:ℝ→ℝ).λ(x:ℝ). massD(zeroD(ℝ))+f(x)","(ℝ→ℝ)→ℝ→ℝ","λ(f:ℝ→ℝ). λ(x:ℝ). f(x)"),
	Case("BoundNeutralOne","λ(f:ℝ→ℝ).λ(x:ℝ). f(x)*massD(δ((3:ℝ)))","(ℝ→ℝ)→ℝ→ℝ","λ(f:ℝ→ℝ). λ(x:ℝ). f(x)"),
	Case("BoundNeutralPowers","λ(r:ℝ).λ(k:ℕ). ∑(i:ℕ). [i<k]·r^i","ℝ→ℕ→ℝ","λ(r:ℝ). λ(k:ℕ). [k≠0]·([r≠1]·((r^k-1)·(r-1)⁻¹)+[r=1]·k)"),
	Case("BoundNeutralBoth","λ(f:ℝ→ℝ).λ(x:ℝ). massD(δ((3:ℝ)))*f(x)+massD(zeroD(ℝ))","(ℝ→ℝ)→ℝ→ℝ","λ(f:ℝ→ℝ). λ(x:ℝ). f(x)"),
	Case("BoundStrictZero","λ(f:ℝ→ℝ).λ(x:ℝ). massD(zeroD(ℝ))*f(x)","(ℝ→ℝ)→ℝ→ℝ","λ(f:ℝ→ℝ). λ(x:ℝ). 0·f(x)"),
	Case("ImageWindowInterior","Λx. λ[(1+[0≤x]·1)⁻¹ | u. 1/2<u<3/4]","Distribution(ℝ)","Λ(x:ℝ). 1/4·δ(0)[x]+0·λ[x]"),
	Case("ImageWindowMass","∫dx λ[(1+[0≤x]·1)⁻¹ | u. 1/2<u<3/4]","ℝ","1/4"),
	Case("ImageWindowUnit","Λx. λ[sqrt(1+[0≤x]·3) | u. 1≤u≤2]","Distribution(ℝ)","Λ(x:ℝ). δ(0)[x]+0·λ[x]"),
	Case("ImageWindowReverse","Λx. λ[sqrt(4+[x<0]·5) | u. 9/4<u<11/4]","Distribution(ℝ)","Λ(x:ℝ). 1/2·δ(0)[x]+0·λ[x]"),
	Case("ImageWindowTwo","Λx. λ[(1+[x<0]·1+[1<x]·3)⁻¹ | u. 1/4<u<3/4]","Distribution(ℝ)","Λ(x:ℝ). 1/4·δ(0)[x]+(1/2·δ(1)[x]+0·λ[x])"),
	Case("ImageWindowDisjoint","Λx. λ[(1+[0≤x]·1)⁻¹ | u. 2<u]","Distribution(ℝ)","Λ(x:ℝ). 0·δ(0)[x]+0·λ[x]"),
	Case("ImageWindowMixed","Λx. λ[(1+abs(x)+[1≤x]·2)⁻¹ | u. 0<u]","Distribution(ℝ)"),
	Case("ImageWindowCornerExcluded","densityAtD(Λx. λ[(1+abs(x)+[1≤x]·2)⁻¹ | u. u<1],0)","ℝ","0"),
	Case("ImageWindowCornerIncluded","densityAtD(Λx. λ[(1+abs(x)+[1≤x]·2)⁻¹ | u. u≤1],0)","ℝ","undefined(ℝ)"),
	Case("WindowProbeRegular","densityAtD(Λx. λ[(1+abs(x)+[1≤x]·2)⁻¹ | u. 0<u],2)","ℝ","1/25"),
	Case("WindowProbeEmpty","densityAtD(Λx. λ[(1+abs(x)+[1≤x]·2)⁻¹ | u. 2<u],1)","ℝ","0"),
	Case("WindowProbeJump","densityAtD(Λx. λ[(1+[0≤x]·1)⁻¹ | u. u<1],0)","ℝ","undefined(ℝ)"),
	Case("WindowProbeTwo","densityAtD(Λx. λ[(1+[x<0]·1+[1<x]·3)⁻¹ | u. 1/4<u<3/4],1)","ℝ","undefined(ℝ)"),
	Case("WindowProbeRoot","densityAtD(Λx. λ[sqrt(4+[x<0]·5) | u. 3<u],0)","ℝ","0"),
	Case("ImageWindowPartial","λ(k:ℝ→𝔹). Λx. λ[(1+[0≤x]·1)⁻¹ | u. k(u)]","(ℝ→𝔹)→Distribution(ℝ)"),
	Case("ImageWindowEndpoint","Λx. λ[(1+[0≤x]·1)⁻¹ | u. (u-1/2)⁻¹<2]","Distribution(ℝ)","undefined(Distribution(ℝ))"),
	Case("SymbolicJumpLong","λ(k:ℝ→𝔹). Λx. λ[2·[0≤x] | u. k(u)]","(ℝ→𝔹)→Distribution(ℝ)"),
	Case("SymbolicJumpReversed","λ(k:ℝ→𝔹). Λx. λ[sqrt(4+5·[x<0]) | u. k(u)]","(ℝ→𝔹)→Distribution(ℝ)"),
	Case("SymbolicJumpDistant","densityAtD(Λx. λ[(1+[0≤x]·1)⁻¹ | u. (u-1/2)⁻¹<2],2)","ℝ","undefined(ℝ)"),
	Case("TraversalHoleInterior","Λx. λ[2·[0≤x] | u. (u-1)⁻¹<2]","Distribution(ℝ)","undefined(Distribution(ℝ))"),
	Case("TraversalHoleReversed","Λx. λ[sqrt(4+[x<0]·5) | u. (u-3)⁻¹<0]","Distribution(ℝ)","undefined(Distribution(ℝ))"),
	Case("TraversalHoleCell","Λx. λ[2·[0≤x] | u. sqrt((u-1/4)*(u-3/4))<2]","Distribution(ℝ)","undefined(Distribution(ℝ))"),
	Case("TraversalHoleMasked","Λx. λ[3·[0≤x] | u. if u=1 then true else (u-1)⁻¹<0]","Distribution(ℝ)","Λ(x:ℝ). δ(0)[x]+0·λ[x]"),
	Case("TraversalHoleShortCircuit","Λx. λ[2·[0≤x] | u. u<1 ∨ (u-1/2)⁻¹<0]","Distribution(ℝ)","Λ(x:ℝ). δ(0)[x]+0·λ[x]"),
	Case("SymbolicJumpOutside","Λx. λ[(1+[0≤x]·1)⁻¹ | u. (u-2)⁻¹<0]","Distribution(ℝ)","Λ(x:ℝ). 1/2·δ(0)[x]+0·λ[x]"),
	Case("ImageCoordinateReciprocal","Λx. λ[(1+[0≤x]·1)⁻¹]","Distribution(ℝ)","Λ(x:ℝ). 1/2·δ(0)[x]+0·λ[x]"),
	Case("ImageCoordinateUnit","Λx. λ[sqrt(1+[0≤x]·3)]","Distribution(ℝ)","Λ(x:ℝ). δ(0)[x]+0·λ[x]"),
	Case("ImageCoordinateReverse","Λx. λ[sqrt(4+[x<0]·5)]","Distribution(ℝ)","Λ(x:ℝ). δ(0)[x]+0·λ[x]"),
	Case("ImageCoordinateTwo","Λx. λ[(1+[x<0]·1+[1<x]·3)⁻¹]","Distribution(ℝ)","Λ(x:ℝ). 1/2·δ(0)[x]+(3/4·δ(1)[x]+0·λ[x])"),
	Case("ImageCoordinateRegular","Λx. λ[(1+abs(x)+[0≤x]·2)⁻¹]","Distribution(ℝ)","Λ(x:ℝ). 2/3·δ(0)[x]+(((abs(x)+[0≤x]·2+1)^2)⁻¹·([x<0]+[0<x]))·λ[x]"),
	Case("ImageCoordinateMixed","Λx. λ[(1+abs(x)+[1≤x]·2)⁻¹]","Distribution(ℝ)"),
	Case("ImageCoordinateHigher","λ(k:Distribution(ℝ)→ℝ). k(Λx. λ[(1+[0≤x]·1)⁻¹])","(Distribution(ℝ)→ℝ)→ℝ"),
	Case("RootImageDescending","Λx. λ[sqrt(2+[x<0]·1)]","Distribution(ℝ)","Λ(x:ℝ). (-sqrt(2)+sqrt(3))·δ(0)[x]+0·λ[x]"),
	Case("RootImageFraction","Λx. λ[sqrt(1/4+[0≤x]·1/4)]","Distribution(ℝ)","Λ(x:ℝ). (1/2·sqrt(2)-1/2)·δ(0)[x]+0·λ[x]"),
	Case("RootImageTwo","Λx. λ[sqrt(2+[x<0]·2+[1<x]·3)]","Distribution(ℝ)","Λ(x:ℝ). (-sqrt(2)+2)·δ(0)[x]+((-sqrt(2)+sqrt(5))·δ(1)[x]+0·λ[x])"),
	Case("RootImagePartial","Λx. λ[sqrt(1+[0≤x]·1) | u. 1<u<2]","Distribution(ℝ)","Λ(x:ℝ). (sqrt(2)-1)·δ(0)[x]+0·λ[x]"),
	Case("ImageCoordinateIrrational","Λx. λ[sqrt(1+[0≤x]·1)]","Distribution(ℝ)","Λ(x:ℝ). (sqrt(2)-1)·δ(0)[x]+0·λ[x]"),
	Case("ChangedCoordinateExp","Λx. λ[exp(abs(x))]","Distribution(ℝ)","Λ(y:ℝ). (∫dx λ[x]·δ(x^2)[y]·[x=0])+(([y<0]+[0<y])·exp(abs(y)))·λ[y]"),
	Case("ChangedCoordinateExpLeft","densityAtD(Λx. λ[exp(abs(x))],-1)","ℝ","e"),
	Case("ChangedCoordinateLogLeft","densityAtD(Λx. λ[log(1+abs(x))],-3)","ℝ","1/4"),
	Case("ChangedCoordinateLogCorner","densityAtD(Λx. λ[log(1+abs(x))],0)","ℝ","undefined(ℝ)"),
	Case("ChangedCoordinateRoot","densityAtD(Λx. λ[sqrt(1+abs(x))],3)","ℝ","1/4"),
	Case("ChangedCoordinateReciprocal","densityAtD(Λx. λ[(1+abs(x))⁻¹],-1)","ℝ","1/4"),
	Case("ChangedCoordinateSinh","densityAtD(Λx. λ[sinh(abs(x-2))],2)","ℝ","undefined(ℝ)"),
	Case("DensityHoleBefore","λ(h:ℝ→ℝ).massD(weightD(h,weightD(λ(x:ℝ).(x²-2)⁻¹,lebesgueD())))","(ℝ→ℝ)→ℝ","λ(h:ℝ→ℝ). undefined(ℝ)"),
	Case("DensityHoleAfter","λ(h:ℝ→ℝ).massD(weightD(λ(x:ℝ).(x²-2)⁻¹,weightD(h,lebesgueD())))","(ℝ→ℝ)→ℝ","λ(h:ℝ→ℝ). undefined(ℝ)"),
	Case("DensityHoleBoth","λ(h:ℝ→ℝ).λ(g:ℝ→ℝ).massD(weightD(h,weightD(λ(x:ℝ).(x²-2)⁻¹,weightD(g,lebesgueD()))))","(ℝ→ℝ)→(ℝ→ℝ)→ℝ","λ(h:ℝ→ℝ). λ(g:ℝ→ℝ). undefined(ℝ)"),
	Case("DensityHoleCaptures","λ(h:ℝ→ℝ→ℝ).λ(t:ℝ).massD(weightD(h(t),weightD(λ(x:ℝ).(x²-2)⁻¹,lebesgueD())))","(ℝ→ℝ→ℝ)→ℝ→ℝ","λ(h:ℝ→ℝ→ℝ). λ(t:ℝ). undefined(ℝ)"),
	Case("DensityHoleMissing","defined(massD(weightD(undefined(ℝ→ℝ),weightD(λ(x:ℝ).(x²-2)⁻¹,lebesgueD()))))","𝔹","false"),
	Case("DensityHoleDirac","massD(weightD(λ(x:ℝ).(x²-2)⁻¹,δ((0:ℝ))))","ℝ","-1/2"),
	Case("DensityHoleAbstract","λ(d:Distribution(ℝ)).massD(weightD(λ(x:ℝ).(x²-2)⁻¹,d))","Distribution(ℝ)→ℝ"),
	Case("DensityHoleUnknown","λ(h:ℝ→ℝ).massD(weightD(h,lebesgueD()))","(ℝ→ℝ)→ℝ"),
	Case("DensityHoleMasked","λ(h:ℝ→ℝ).massD(weightD(h,weightD(λ(x:ℝ).[false]·(x²-2)⁻¹,lebesgueD())))","(ℝ→ℝ)→ℝ"),
	Case("MissingQuadraticPositive","∫dx (x²-2)⁻¹·λ[x]","ℝ","undefined(ℝ)"),
	Case("MissingQuadraticTranslated","∫dx ((2*x-3)^2-2)⁻¹·λ[x]","ℝ","undefined(ℝ)"),
	Case("MissingQuadraticNegative","∫dx (2-x²)⁻¹·λ[x]","ℝ","undefined(ℝ)"),
	Case("MissingQuadraticTouch","∫dx (1-2*x+x²)⁻¹·λ[x]","ℝ","undefined(ℝ)"),
	Case("MissingQuadraticAffine","∫dx (2*x+3)⁻¹·λ[x]","ℝ","undefined(ℝ)"),
	Case("MissingQuadraticStrictZero","∫dx 0*(x²-2)⁻¹·λ[x]","ℝ","undefined(ℝ)"),
	Case("MissingQuadraticStrictSum","∫dx (1+(x²-2)⁻¹)·λ[x]","ℝ","undefined(ℝ)"),
	Case("MissingQuadraticHigher","λ(h:ℝ→ℝ).∫dx h(x)*(x²-2)⁻¹·λ[x]","(ℝ→ℝ)→ℝ","λ(h:ℝ→ℝ). undefined(ℝ)"),
	Case("MissingQuadraticFactor","λ(a:ℝ).∫dx a*(x²-1)⁻¹·λ[x]","ℝ→ℝ","λ(a:ℝ). undefined(ℝ)"),
	Case("MissingQuadraticMask","λ(p:𝔹).∫dx [p]·(x²-2)⁻¹·λ[x]","𝔹→ℝ","λ(p:𝔹). [p]·(undefined(ℝ))"),
	Case("MissingQuadraticInactive","∫dx [false]·(x²-2)⁻¹·λ[x]","ℝ","0"),
	Case("MissingQuadraticOutside","∫dx [2<x<3]·(x²-2)⁻¹·λ[x]","ℝ"),
	Case("MissingQuadraticHoleHidden","∫dx [x²≠2]·(x²-2)⁻¹·λ[x]","ℝ"),
	Case("MissingQuadraticSafe","∫dx (2+x²)⁻¹·λ[x]","ℝ","1/2·sqrt(2)·π"),
	Case("MissingQuadraticBottom","defined(∫dx undefined(ℝ)·λ[x])","𝔹","false"),
	Case("MissingQuadraticZeroArg","defined((λ(a:ℝ).∫dx a⁻¹*(1+x²)⁻¹·λ[x])(0))","𝔹","false"),
	Case("StrictBoundPartial","λ(h:ℝ→ℝ).λ(t:ℝ).defined(h(t)<undefined(ℝ))","(ℝ→ℝ)→ℝ→𝔹","λ(h:ℝ→ℝ). λ(t:ℝ). false"),
	Case("StrictBoundMask","[false]·undefined(ℝ)","ℝ","0"),
	Case("StrictBoundAnd","false∧undefined(𝔹)","𝔹","false"),
	Case("StrictBoundOr","true∨undefined(𝔹)","𝔹","true"),
	Case("DirectedTotalLogistic","∫dx λ[(1+exp(-x))⁻¹]","ℝ","1"),
	Case("DirectedTotalReflected","∫dx λ[(1+exp(x))⁻¹]","ℝ","1"),
	Case("DirectedTotalSteep","∫dx λ[(1+exp(-7*x+3))⁻¹]","ℝ","1"),
	Case("DirectedTotalScaled","∫dx λ[-3*(1+exp(-x))⁻¹]","ℝ","3"),
	Case("DirectedTotalAtanExp","∫dx λ[atan(exp(x))]","ℝ","1/2·π"),
	Case("DirectedTotalAtanReflected","∫dx λ[atan(exp(-x))]","ℝ","1/2·π"),
	Case("DirectedTotalHalfRange","∫dx λ[atan((1+exp(-x))⁻¹)]","ℝ","1/4·π"),
	Case("DirectedTotalAdd","∫dx λ[(1+exp(-x))⁻¹+atan(x)]","ℝ","π+1"),
	Case("DirectedTotalShift","∫dx λ[atan(exp(x))+7]","ℝ","1/2·π"),
	Case("DirectedTotalLog","∫dx λ[log(1+(1+exp(-x))⁻¹)]","ℝ","log(2)"),
	Case("DirectedTotalRoot","∫dx λ[sqrt(1+(1+exp(-x))⁻¹)]","ℝ","sqrt(2)-1"),
	Case("DirectedTotalNested","∫dx λ[(2+(1+exp(x))⁻¹)⁻¹]","ℝ","1/6"),
	Case("DirectedTotalConstant","∫dx λ[3]","ℝ","0"),
	Case("DirectedTotalPole","∫dx λ[x⁻¹]","ℝ","∫dx λ[(x⁻¹)]"),
	Case("DirectedTotalOneEnd","∫dx λ[exp(-x)]","ℝ","∫dx (exp(-x))·λ[x]"),
	Case("DirectedTotalOscillation","∫dx λ[sin(x)]","ℝ","∫dx (abs(cos(x)))·λ[x]"),
	Case("DirectedTotalTurning","∫dx λ[exp(-(x²))]","ℝ","2"),
	Case("DirectedRayCDF","λ(u:ℝ).∫dx [x≤u]·λ[(1+exp(-x))⁻¹]","ℝ→ℝ","λ(u:ℝ). (exp(-u)+1)⁻¹"),
	Case("DirectedRaySurvival","λ(l:ℝ).∫dx [l<x]·λ[(1+exp(-x))⁻¹]","ℝ→ℝ","λ(l:ℝ). 1-(exp(-l)+1)⁻¹"),
	Case("DirectedRayDecreasingCDF","λ(u:ℝ).∫dx [x<u]·λ[(exp(x)+1)⁻¹]","ℝ→ℝ","λ(u:ℝ). 1-(exp(u)+1)⁻¹"),
	Case("DirectedRayDecreasingSurvival","λ(l:ℝ).∫dx [l≤x]·λ[(exp(x)+1)⁻¹]","ℝ→ℝ","λ(l:ℝ). (exp(l)+1)⁻¹"),
	Case("DirectedRayAtZero","∫dx [x≤0]·λ[(1+exp(-x))⁻¹]","ℝ","1/2"),
	Case("DirectedRayReverseAtZero","∫dx [0<x]·λ[(exp(x)+1)⁻¹]","ℝ","1/2"),
	Case("DirectedRayNested","∫dx [0<x]·λ[atan(exp(x))]","ℝ","1/4·π"),
	Case("DirectedRayArctanLeft","∫dx [x<0]·λ[atan(exp(x))]","ℝ","1/4·π"),
	Case("DirectedRayReflected","∫dx [x<0]·λ[atan(exp(-x))]","ℝ","1/4·π"),
	Case("DirectedRayDecaying","λ(l:ℝ).∫dx [l<x]·λ[exp(-2*x)]","ℝ→ℝ","λ(l:ℝ). exp(-2·l)"),
	Case("DirectedRayOppositeEnd","λ(u:ℝ).∫dx [x≤u]·λ[exp(3*x-1)]","ℝ→ℝ","λ(u:ℝ). exp(3·u-1)"),
	Case("DirectedRayScaled","∫dx [0≤x]·λ[2*atan(exp(x))]","ℝ","1/2·π"),
	Case("DirectedRayLogPath","∫dx [x≤0]·λ[log(1+exp(x))]","ℝ","log(2)"),
	Case("DirectedRayComposite","∫dx [x≤0]·λ[atan((1+exp(-x))⁻¹)]","ℝ","atan(1/2)"),
	Case("DirectedRayPartial","λ(h:ℝ→ℝ).λ(t:ℝ).∫dx [x<h(t)]·λ[(1+exp(-x))⁻¹]","(ℝ→ℝ)→ℝ→ℝ","λ(h:ℝ→ℝ). λ(t:{t:ℝ | (t∈domain(h))}). (exp(-h(t))+1)⁻¹"),
	Case("DirectedRayMissingUpper","defined(∫dx [x≤undefined(ℝ)]·λ[(1+exp(-x))⁻¹])","𝔹","false"),
	Case("DirectedRayMissingLower","defined(∫dx [undefined(ℝ)<x]·λ[(exp(x)+1)⁻¹])","𝔹","false"),
	Case("DirectedRayPole","∫dx [x<1]·λ[x⁻¹]","ℝ","∫dx [x<1]·λ[(x⁻¹)]"),
	Case("DirectedRayUnbounded","∫dx [0<x]·λ[exp(x)]","ℝ","∫dx ([0<x]·exp(x))·λ[x]"),
	Case("DirectedRangeRoot","∫dx [0≤x≤1]·λ[sqrt(exp(x)+1)]","ℝ","-sqrt(2)+sqrt(e+1)"),
	Case("DirectedRangeLog","λ(l:ℝ).λ(u:ℝ).∫dx [l<x≤u]·λ[log(1+exp(x))]","ℝ→ℝ→ℝ","λ(l:ℝ). λ(u:ℝ). [l<u]·(-log(exp(l)+1)+log(exp(u)+1))"),
	Case("DirectedRangeInverse","λ(u:ℝ).∫dx [0<x≤u]·λ[(1+exp(x))⁻¹]","ℝ→ℝ","λ(u:ℝ). [0<u]·(1/2-(exp(u)+1)⁻¹)"),
	Case("DirectedRangeInverseDown","∫dx [0≤x≤1]·λ[(1+exp(-x))⁻¹]","ℝ","-1/2+(exp(-1)+1)⁻¹"),
	Case("DirectedRangeInverseNegative","∫dx [0≤x≤1]·λ[(-2*exp(x))⁻¹]","ℝ","-1/2·exp(-1)+1/2"),
	Case("DirectedRangeTwice","∫dx [0≤x≤1]·λ[(sqrt(exp(-x)+1))⁻¹]","ℝ","-1/2·sqrt(2)+sqrt(exp(-1)+1)⁻¹"),
	Case("DirectedRangeNested","λ(u:ℝ).∫dx [0≤x<u]·λ[atan(log(1+exp(-x)))]","ℝ→ℝ","λ(u:ℝ). [0<u]·(atan(log(2))-atan(log(exp(-u)+1)))"),
	Case("DirectedRangeScaled","∫dx [-1≤x≤1]·λ[(-3/2)*atan(x)]","ℝ","3/4·π"),
	Case("DirectedRangeScaleRight","∫dx [0≤x≤1]·λ[exp(-x)*(-2)]","ℝ","-2·exp(-1)+2"),
	Case("DirectedRangeSquare","∫dx [0≤x≤1]·λ[(sqrt(1+exp(x))-2)^2]","ℝ","(sqrt(e+1)-2)·abs(sqrt(e+1)-2)-4·sqrt(2)+6"),
	Case("DirectedRangeCosh","∫dx [-1≤x≤1]·λ[cosh(log(1+exp(x)))]","ℝ","-1/2·exp(-1)+1/2·e+(e+1)⁻¹·(1/2)-(exp(-1)+1)⁻¹·(1/2)"),
	Case("DirectedRangePartial","λ(h:ℝ→ℝ).λ(t:ℝ).∫dx [0≤x<h(t)]·λ[(1+exp(-x))⁻¹]","(ℝ→ℝ)→ℝ→ℝ","λ(h:ℝ→ℝ). λ(t:ℝ). [0<h(t)]·(-1/2+(exp(-h(t))+1)⁻¹)"),
	Case("DirectedRangeMissing","defined(∫dx [0<x<undefined(ℝ)]·λ[log(1+exp(x))])","𝔹","false"),
	Case("DirectedRangePole","∫dx [-1≤x≤1]·λ[x⁻¹]","ℝ"),
	Case("DirectedRangeTouch","∫dx [-1≤x≤1]·λ[sqrt(x²)]","ℝ","2"),
	Case("DirectedRangeGap","∫dx [1≤x≤2]·λ[log(x)]","ℝ"),
	Case("VariationSquareCross","∫dx [-1≤x≤1]·λ[x²]","ℝ","2"),
	Case("VariationSquareShift","∫dx [0≤x≤1]·λ[(1-2*x)^2]","ℝ","2"),
	Case("VariationSquareDown","∫dx [1<x≤3]·λ[(2-x)^2]","ℝ","2"),
	Case("VariationSixth","∫dx [-1≤x≤2]·λ[x^6]","ℝ","65"),
	Case("PeriodicSpanSine","∫dx [0≤x≤2*π]·λ[sin(x)]","ℝ","4"),
	Case("PeriodicSpanCosine","∫dx [-π≤x≤π]·λ[cos(x)]","ℝ","4"),
	Case("PeriodicSpanQuarter","∫dx [0<x<π/2]·λ[sin(x)]","ℝ","1"),
	Case("PeriodicSpanCrest","∫dx [π/2≤x<3*π/2]·λ[sin(x)]","ℝ","2"),
	Case("PeriodicSpanNegative","∫dx [-3*π/2<x≤-π/2]·λ[sin(x)]","ℝ","2"),
	Case("PeriodicSpanMillion","∫dx [0≤x≤1000000*π]·λ[cos(x)]","ℝ","2000000"),
	Case("PeriodicSpanAffine","∫dx [0≤x≤π]·λ[sin(-3*x)]","ℝ","6"),
	Case("PeriodicSpanInside","∫dx [π/3≤x≤2*π/3]·λ[sin(x)]","ℝ","-sqrt(3)+2"),
	Case("PeriodicSpanReverse","∫dx [π≤x<0]·λ[cos(x)]","ℝ","0"),
	Case("PeriodicSpanPoint","∫dx [π/2≤x≤π/2]·λ[sin(x)]","ℝ","0"),
	Case("PeriodicSpanMissing","defined(∫dx [0<x≤undefined(ℝ)]·λ[cos(x)])","𝔹","false"),
	Case("PeriodicSpanSymbolic","λ(u:ℝ).∫dx [0<x≤u]·λ[cos(x)]","ℝ→ℝ"),
	Case("PeriodicSpanSineSymbolic","λ(l:ℝ).λ(u:ℝ).∫dx [l≤x≤u]·λ[sin(x)]","ℝ→ℝ→ℝ"),
	Case("PeriodicSpanWhole","∫dx λ[sin(atan(x))]","ℝ","2"),
	Case("PeriodicSpanWholeCos","∫dx λ[cos(atan(x))]","ℝ","2"),
	Case("PeriodicSpanRay","∫dx [x≤0]·λ[cos(atan(x))]","ℝ","1"),
	Case("PeriodicSpanRayDown","∫dx [0≤x]·λ[sin(atan(-x))]","ℝ","1"),
	Case("PeriodicSpanUnbounded","∫dx λ[cos(x)]","ℝ"),
	Case("PeriodicSpanNonmonotone","∫dx [-π≤x≤π]·λ[sin(sin(x))]","ℝ","4·sin(1)"),
	Case("AffineTurnScale","∫dx [0≤x≤2*π]·λ[3*sin(x)+4]","ℝ","12"),
	Case("AffineTurnNegative","∫dx [0≤x≤2*π]·λ[7-2*cos(x)]","ℝ","8"),
	Case("AffineTurnMillion","∫dx [0≤x≤1000000*π]·λ[3*cos(x)+7]","ℝ","6000000"),
	Case("AffineTurnRight","∫dx [0≤x≤π]·λ[(cos(x)+4)*(-3)]","ℝ","6"),
	Case("AffineTurnSquare","∫dx [-2≤x≤1]·λ[3*x²+7]","ℝ","15"),
	Case("AffineTurnSymbolic","∫dx [0≤x≤2*π]·λ[a*sin(x)+b]","ℝ","4·abs(a)"),
	Case("AffineTurnPi","∫dx [0≤x≤2*π]·λ[π*cos(x)+e]","ℝ","4·π"),
	Case("AffineTurnFraction","∫dx [0≤x≤2*π]·λ[1/3*cos(x)-2/3]","ℝ","4/3"),
	Case("AffineTurnWhole","∫dx λ[7-3*sin(atan(x))]","ℝ","6"),
	Case("AffineTurnRay","∫dx [0≤x]·λ[5-3*cos(atan(x))]","ℝ","3"),
	Case("AffineTurnDescending","∫dx λ[6-2*cos(atan(-x))]","ℝ","4"),
	Case("AffineTurnCosh","∫dx [-1≤x≤1]·λ[3*cosh(x)+2]","ℝ","6·cosh(1)-6"),
	Case("AffineTurnOffset","∫dx [-1≤x≤1]·λ[atan(x)^2+b]","ℝ","1/8·π^2"),
	Case("AffineTurnEmpty","∫dx [1<x≤0]·λ[7-2*cos(x)]","ℝ","0"),
	Case("AffineTurnMissingEndpoint","defined(∫dx [0≤x<undefined(ℝ)]·λ[a*cos(x)+b])","𝔹","false"),
	Case("AffineTurnNonlinear","∫dx [0≤x≤2*π]·λ[x*sin(x)]","ℝ"),
	Case("AffineTurnMissingCoefficient","∫dx [0≤x≤2*π]·λ[undefined(ℝ)*cos(x)+1]","ℝ","undefined(ℝ)"),
	Case("AffineTurnOpaque","λ(h:ℕ→ℝ).∫dx [0≤x≤2*π]·λ[h(0)+sin(x)]","(ℕ→ℝ)→ℝ","λ(h:{h:ℕ→ℝ | (0∈domain(h))}). (4:ℝ)"),
	Case("AffineTurnHolder","λ(u:ℝ).∫dx [0≤x≤u]·λ[7-2*cos(x)]","ℝ→ℝ"),
	Case("AffineTurnClosedZero","∫dx [0≤x≤2*π]·λ[0*cos(x)+4]","ℝ","0"),
	Case("PowerWaveRationalEndpoints","∫dx [-4≤x≤4]·λ[sin(x)^2]","ℝ","sin(-4)^2+sin(4)^2+4"),
	Case("PowerWaveBeyondCrest","∫dx [0≤x≤2]·λ[sin(x)^2]","ℝ","cos(2)^2+1"),
	Case("PeriodicSpanSeveralTurns","∫dx [0≤x≤7]·λ[cos(x)]","ℝ","-cos(7)+5"),
	Case("PowerWaveSquare","∫dx [-π≤x≤π]·λ[sin(x)^2]","ℝ","4"),
	Case("PowerWaveOdd","∫dx [0<x≤π]·λ[sin(x)^3]","ℝ","2"),
	Case("PowerWaveCrest","∫dx [π/3≤x≤2*π/3]·λ[sin(x)^2]","ℝ","1/2"),
	Case("PowerWaveQuarter","∫dx [0≤x≤π/3]·λ[cos(x)^3]","ℝ","7/8"),
	Case("PowerWaveNegative","∫dx [-π/2≤x≤0]·λ[cos(x)^4]","ℝ","1"),
	Case("PowerWaveHalfTurn","∫dx [π/2≤x≤3*π/2]·λ[sin(x)^4]","ℝ","2"),
	Case("PowerWaveMillion","∫dx [-1000000*π≤x≤0]·λ[cos(x)^7]","ℝ","2000000"),
	Case("PowerWavePower","∫dx [0≤x≤2*π]·λ[sin(x)^32]","ℝ","4"),
	Case("PowerWaveScaled","∫dx [0≤x≤π]·λ[a*cos(x)^5+b]","ℝ","2·abs(a)"),
	Case("PowerWaveReverseInner","∫dx [0≤x≤π]·λ[cos(-3*x)^5]","ℝ","6"),
	Case("PowerWaveWhole","∫dx λ[sin(atan(x))^2]","ℝ","2"),
	Case("PowerWaveWholeOdd","∫dx λ[cos(atan(x))^3]","ℝ","2"),
	Case("PowerWaveRay","∫dx [0≤x]·λ[cos(atan(-x))^4]","ℝ","1"),
	Case("PowerWaveSymbolic","λ(l:ℝ).λ(u:ℝ).∫dx [l<x≤u]·λ[sin(x)^4]","ℝ→ℝ→ℝ"),
	Case("PowerWavePartial","defined(∫dx [0≤x<undefined(ℝ)]·λ[cos(x)^5])","𝔹","false"),
	Case("PowerWaveReverse","∫dx [π<x≤0]·λ[sin(x)^2]","ℝ","0"),
	Case("PowerWavePoint","∫dx [π/2≤x≤π/2]·λ[cos(x)^6]","ℝ","0"),
	Case("PowerWaveUnknownVelocity","λ(h:ℝ→ℝ).∫dx [0≤x<1]·λ[sin(h(x))^2]","(ℝ→ℝ)→ℝ"),
	Case("PowerWaveInfinite","∫dx λ[cos(x)^3]","ℝ"),
	Case("SmoothWaveSineCosine","∫dx [0≤x≤π]·λ[sin(cos(x))]","ℝ","2·sin(1)"),
	Case("SmoothWaveTangent","∫dx [0≤x≤π/2]·λ[tan(sin(x))]","ℝ","tan(1)"),
	Case("SmoothWaveTangentMillion","∫dx [0≤x≤1000000*π]·λ[tan(cos(x))]","ℝ","2000000·tan(1)"),
	Case("SmoothWaveCosh","∫dx [-π≤x≤π]·λ[cosh(sin(x))]","ℝ","4·cosh(1)-4"),
	Case("SmoothWaveTanh","∫dx [0≤x≤2*π]·λ[tanh(cos(x))]","ℝ","4·tanh(1)"),
	Case("SmoothWaveSinh","∫dx [-π/2≤x≤π/2]·λ[sinh(sin(x))]","ℝ","2·sinh(1)"),
	Case("SmoothWaveArctan","∫dx [-π≤x≤π]·λ[atan(cos(x))]","ℝ","π"),
	Case("SmoothWaveArsinh","∫dx [0≤x≤π]·λ[asinh(sin(x))]","ℝ","2·asinh(1)"),
	Case("SmoothWaveCrest","∫dx [π/3≤x≤2*π/3]·λ[atan(sin(x))]","ℝ","-2·atan(1/2·sqrt(3))+1/2·π"),
	Case("SmoothWaveRay","∫dx [x≤0]·λ[tan(cos(atan(x)))]","ℝ","tan(1)"),
	Case("SmoothWaveWhole","∫dx λ[cosh(sin(atan(x)))]","ℝ","2·cosh(1)-2"),
	Case("SmoothWaveAffine","∫dx [-π≤x≤π]·λ[3*sin(cos(2*x))-7]","ℝ","24·sin(1)"),
	Case("TangentSineDomain","defined(tan(sin(x)))","𝔹","true"),
	Case("TangentCosineDomain","defined(tan(cos(x)))","𝔹","true"),
	Case("TangentPartialInput","defined(tan(sin(x⁻¹)))","𝔹","x≠0"),
	Case("TangentAtPole","defined(tan(π/2))","𝔹","false"),
	Case("SmoothWaveMissing","defined(∫dx [undefined(ℝ)≤x≤1]·λ[tan(sin(x))])","𝔹","false"),
	Case("SmoothWaveSymbolic","λ(u:ℝ).∫dx [0≤x≤u]·λ[tan(sin(x))]","ℝ→ℝ"),
	Case("SmoothWaveReciprocal","∫dx [0≤x≤π]·λ[(sin(x))⁻¹]","ℝ"),
	Case("SmoothWavePole","∫dx [0≤x≤π]·λ[tan(2*sin(x))]","ℝ"),
	Case("SmoothWaveUnknown","λ(h:ℝ→ℝ).∫dx [0≤x≤π]·λ[h(sin(x))]","(ℝ→ℝ)→ℝ"),
	Case("VariationSquareSinh","∫dx [-1≤x≤1]·λ[sinh(x)^2]","ℝ","2·sinh(1)^2"),
	Case("VariationSquareAtan","∫dx [-1≤x≤1]·λ[atan(x)^2]","ℝ","1/8·π^2"),
	Case("VariationSquareExp","λ(u:ℝ).∫dx [0≤x<u]·λ[(exp(x)-2)^2]","ℝ→ℝ","λ(u:ℝ). [0<u]·((exp(u)-2)·abs(exp(u)-2)+1)"),
	Case("VariationSquareGeneral","λ(l:ℝ).λ(u:ℝ).∫dx [l<x≤u]·λ[x²]","ℝ→ℝ→ℝ","λ(l:ℝ). λ(u:ℝ). [l<u]·(-l·abs(l)+u·abs(u))"),
	Case("VariationSquarePartial","λ(h:ℝ→ℝ).λ(t:ℝ).∫dx [-1≤x<h(t)]·λ[x²]","(ℝ→ℝ)→ℝ→ℝ","λ(h:ℝ→ℝ). λ(t:ℝ). [-1<h(t)]·(h(t)·abs(h(t))+1)"),
	Case("VariationCoshCross","∫dx [-1≤x≤1]·λ[cosh(x)]","ℝ","2·cosh(1)-2"),
	Case("VariationCoshDown","∫dx [0≤x<2]·λ[cosh(2-2*x)]","ℝ","cosh(-2)+cosh(2)-2"),
	Case("VariationCoshExp","∫dx [0≤x≤1]·λ[cosh(exp(x))]","ℝ","-cosh(1)+cosh(e)"),
	Case("VariationCoshSymbolic","λ(u:ℝ).∫dx [0<x≤u]·λ[cosh(x)]","ℝ→ℝ","λ(u:ℝ). [0<u]·(cosh(u)-1)"),
	Case("VariationEmpty","∫dx [2≤x<1]·λ[cosh(x)]","ℝ","0"),
	Case("VariationMissing","defined(∫dx [undefined(ℝ)<x<1]·λ[x²])","𝔹","false"),
	Case("VariationOscillating","∫dx [-4≤x≤4]·λ[sin(x)^2]","ℝ"),
	Case("VariationJump","∫dx [-1≤x≤1]·λ[([0≤x]·2)^2]","ℝ"),
	Case("ScalarParameterDomainSine","λ(h:ℕ→ℝ).defined(sin(h(0)))","(ℕ→ℝ)→𝔹","λ(h:ℕ→ℝ). holds((0∈domain(h)))"),
	Case("ScalarParameterDomainComposite","λ(h:ℕ→ℝ).defined(exp(atan(h(1))))","(ℕ→ℝ)→𝔹","λ(h:ℕ→ℝ). holds((1∈domain(h)))"),
	Case("ScalarParameterDomainSum","λ(h:ℕ→ℝ).defined(h(0)+cos(h(1)))","(ℕ→ℝ)→𝔹","λ(h:ℕ→ℝ). (holds((0∈domain(h))))∧(holds((1∈domain(h))))"),
	Case("ScalarParameterDomainProd","λ(h:ℕ→ℝ).defined(h(1)*h(0))","(ℕ→ℝ)→𝔹","λ(h:ℕ→ℝ). (holds((1∈domain(h))))∧(holds((0∈domain(h))))"),
	Case("ScalarParameterDomainCompare","λ(h:ℕ→ℝ).defined(h(0)<h(1))","(ℕ→ℝ)→𝔹","λ(h:ℕ→ℝ). (holds((0∈domain(h))))∧(holds((1∈domain(h))))"),
	Case("ScalarParameterDomainNonzero","λ(h:ℕ→ℝ).defined(h(0)≠0)","(ℕ→ℝ)→𝔹","λ(h:ℕ→ℝ). holds((0∈domain(h)))"),
	Case("ScalarParameterDomainPower","λ(h:ℕ→ℝ).defined(h(0)^2)","(ℕ→ℝ)→𝔹","λ(h:ℕ→ℝ). holds((0∈domain(h)))"),
	Case("ScalarParameterDomainAbs","λ(h:ℕ→ℝ).defined(abs(h(0)))","(ℕ→ℝ)→𝔹","λ(h:ℕ→ℝ). holds((0∈domain(h)))"),
	Case("ScalarParameterDomainInteger","λ(h:ℕ→ℤ).defined(h(0)+h(1))","(ℕ→ℤ)→𝔹","λ(h:ℕ→ℤ). (holds((0∈domain(h))))∧(holds((1∈domain(h))))"),
	Case("ScalarParameterDomainComplex","λ(h:ℕ→ℂ).defined(conj(h(0)))","(ℕ→ℂ)→𝔹","λ(h:ℕ→ℂ). holds((0∈domain(h)))"),
	Case("ScalarParameterDomainCast","λ(h:ℕ→ℕ).defined(toℝ(h(0)))","(ℕ→ℕ)→𝔹","λ(h:ℕ→ℕ). holds((0∈domain(h)))"),
	Case("ScalarParameterDomainScalar","defined(sin(a))","𝔹","true"),
	Case("ScalarParameterDomainInverse","λ(h:ℕ→ℝ).defined(h(0)⁻¹)","(ℕ→ℝ)→𝔹","λ(h:ℕ→ℝ). holds(h(0)≠0)"),
	Case("ScalarParameterDomainSquareRoot","λ(h:ℕ→ℝ).defined(sqrt(h(0)))","(ℕ→ℝ)→𝔹","λ(h:ℕ→ℝ). defined(sqrt(h(0)))"),
	Case("ScalarParameterDomainMask","λ(h:ℕ→ℝ).defined([a<0]·h(0))","(ℕ→ℝ)→𝔹","λ(h:ℕ→ℝ). defined([a<0]·h(0))"),
	Case("ScalarParameterDomainAbsent","defined(sin(undefined(ℝ)))","𝔹","false"),
	Case("ConditionalChartDensity","densityAtD(Λx.λ[sin(x+a⁻¹)],0)","ℝ","guard(a≠0,abs(cos(a⁻¹)))"),
	Case("ConditionalChartInterval","∫dx [0≤x≤1]·λ[sin(x+a⁻¹)]","ℝ","guard(a≠0,(-1)^floor((1/2·π+1+a⁻¹)·π⁻¹)·sin(1+a⁻¹)-(-1)^floor((1/2·π+a⁻¹)·π⁻¹)·sin(a⁻¹)+2·floor((1/2·π+1+a⁻¹)·π⁻¹)-2·floor((1/2·π+a⁻¹)·π⁻¹))"),
	Case("ConditionalChartAffine","∫dx [0≤x≤1]·λ[x*a⁻¹]","ℝ","guard(a≠0,abs(a)⁻¹)"),
	Case("ConditionalChartMassChoice","λ(p:𝔹).massD(if p then δ((1:ℝ)) else scaleD(2,δ((3:ℝ))))","𝔹→ℝ","λ(p:𝔹). [p]+[¬p]·2"),
	Case("ConditionalChartMassAtoms","massD(if a>0 then δ((0:ℝ)) else scaleD(3,δ((2:ℝ))))","ℝ","[0<a]+[a≤0]·3"),
	Case("ConditionalChartMassMissing","massD(if a>0 then δ((0:ℝ)) else undefined(Distribution(ℝ)))","ℝ","guard(0<a,(1:ℝ))"),
	Case("ConditionalChartQueryTrue","densityAtD(if a>0 then δ((0:ℝ)) else lebesgueD(),2)","ℝ","[a≤0]"),
	Case("ConditionalChartQueryPoint","densityAtD(δ((0:ℝ)),if a>0 then 1 else 0)","ℝ","guard(0<a,(0:ℝ))"),
	Case("ConditionalChartWeight","weightD(λ(x:ℝ).x,if a>0 then δ((2:ℝ)) else δ((3:ℝ)))","Distribution(ℝ)","Λ(x:ℝ). if 0<a then 2·δ(2)[x] else 3·δ(3)[x]"),
	Case("ConditionalChartWeightMass","massD(weightD(λ(x:ℝ).x,if a>0 then δ((2:ℝ)) else δ((3:ℝ))))","ℝ","[0<a]·2+[a≤0]·3"),
	Case("ConditionalChartWeightFn","massD(weightD(if a>0 then (λ(x:ℝ).x) else (λ(x:ℝ).x^2),δ((2:ℝ))))","ℝ","[0<a]·2+[a≤0]·4"),
	Case("ConditionalChartOpaque","λ(h:ℕ→𝔹).massD(if h(0) then scaleD(2,δ((0:ℝ))) else δ((1:ℝ)))","(ℕ→𝔹)→ℝ","λ(h:ℕ→𝔹). [h(0)]·2+[¬h(0)]"),
	Case("ConditionalChartMissing","massD(if undefined(𝔹) then δ((1:ℝ)) else δ((2:ℝ)))","ℝ","undefined(ℝ)"),
	Case("ConditionalChartHigher","λ(p:𝔹).massD(if p then δ(λ(n:ℕ).n) else scaleD(2,δ(λ(n:ℕ).0)))","𝔹→ℝ","λ(p:𝔹). [p]+[¬p]·2"),
	Case("ConditionalChartNested","λ(p:𝔹).massD(if p then δ(δ((2:ℝ))) else scaleD(2,δ(δ((1:ℝ)))))","𝔹→ℝ","λ(p:𝔹). [p]+[¬p]·2"),
	Case("ConditionalChartMissingYes","massD(if a>0 then undefined(Distribution(ℝ)) else δ((0:ℝ)))","ℝ","guard(a≤0,(1:ℝ))"),
	Case("ConditionalChartGuardWeight","massD(weightD(λ(x:ℝ).x,guard(a>0,δ((3:ℝ)))))","ℝ","guard(0<a,(3:ℝ))"),
	Case("ConditionalChartGuardPoint","densityAtD(guard(a>0,lebesgueD()),z)","ℝ","guard(0<a,(1:ℝ))"),
	Case("ConditionalChartGuardFunction","weightD(guard(a>0,(λ(x:ℝ).x)),δ((1:ℝ)))","Distribution(ℝ)","Λ(x:ℝ). ((guard(0<a,λ(x:ℝ). x))(1))·δ(1)[x]"),
	Case("ConditionalChartTotal","densityAtD(lebesgueD(),0)","ℝ","1"),
	Case("PromotedSumSeparated","a+2*floor(b)-2*floor(c)","ℝ","a+2·floor(b)-2·floor(c)"),
	Case("PromotedSumPromoted","a+toℝ(2*floor(b)-2*floor(c))","ℝ","a+2·floor(b)-2·floor(c)"),
	Case("PromotedSumRegrouped","sin(a)+sin(b)-2*floor(a)+2*floor(b)","ℝ","sin(a)+sin(b)+2·floor(b)-2·floor(a)"),
	Case("PromotedSumPartial","guard(a≠0,sin(a⁻¹)+2*floor(1+a⁻¹)-2*floor(b))","ℝ","guard(a≠0,sin(a⁻¹)+2+2·floor(a⁻¹)-2·floor(b))"),
	Case("PromotedSumState","λ(n:ℕ).λ(m:ℕ).a+(n:ℝ)+(m:ℝ)","ℕ→ℕ→ℝ","λ(n:ℕ). λ(m:ℕ). a+m+n"),
	Case("PromotedSumPartialNatural","λ(n:ℕ).λ(m:ℕ).a+((n sub m):ℝ)+(m:ℝ)","ℕ→ℕ→ℝ","λ(n:ℕ). λ(m:ℕ). a+m+(n sub m)"),
	Case("PromotedSumWeight","Λx.(sin(x)+2*floor(a)-2*floor(b))·λ[x]","Distribution(ℝ)","Λ(x:ℝ). (sin(x)+2·floor(a)-2·floor(b))·λ[x]"),
	Case("PromotedSumUpperOnly","a^2+b^3","ℝ","b^3+a^2"),
	Case("UniformSlopeFrequency","Λx.λ[sin(x*a⁻¹)]","Distribution(ℝ)","Λ(x:ℝ). if a≠0 then (guard(a≠0,abs(a)⁻¹·abs(cos(x·a⁻¹))))·λ[x] else λ[(undefined(ℝ))]"),
	Case("UniformSlopeProduct","Λx.λ[exp(x*a⁻¹+b⁻¹)]","Distribution(ℝ)","Λ(x:ℝ). if a≠0∧b≠0 then (guard(a≠0∧b≠0,abs(a)⁻¹·exp(x·a⁻¹+b⁻¹)))·λ[x] else λ[(undefined(ℝ))]"),
	Case("UniformSlopePower","Λx.λ[(x+a⁻¹)^3]","Distribution(ℝ)","Λ(x:ℝ). if a≠0 then (guard(a≠0,3·(x+a⁻¹)^2))·λ[x] else λ[(undefined(ℝ))]"),
	Case("UniformSlopeConst","Λx.λ[(a⁻¹)]","Distribution(ℝ)","Λ(x:ℝ). if a≠0 then 0·λ[x] else λ[(undefined(ℝ))]"),
	Case("UniformSlopeCosh","Λx.λ[cosh(x+a⁻¹)]","Distribution(ℝ)","Λ(x:ℝ). if a≠0 then (guard(a≠0,sinh(abs(x+a⁻¹))))·λ[x] else λ[(undefined(ℝ))]"),
	Case("UniformSlopeArctan","Λx.λ[atan(x+a⁻¹)]","Distribution(ℝ)","Λ(x:ℝ). if a≠0 then (guard(a≠0,((x+a⁻¹)^2+1)⁻¹))·λ[x] else λ[(undefined(ℝ))]"),
	Case("UniformSlopeLog","Λx.λ[log((x+a⁻¹)^2+1)]","Distribution(ℝ)","Λ(x:ℝ). if a≠0 then (guard(a≠0,2·((x+a⁻¹)^2+1)⁻¹·abs(x+a⁻¹)))·λ[x] else λ[(undefined(ℝ))]"),
	Case("UniformSlopePart","inversePartD(λ(z:ℝ).z<3,(λ(x:ℝ).sin(x+a⁻¹),))","Distribution(ℝ)","Λ(x:ℝ). if a≠0 then ([(guard(a≠0,sin(x+a⁻¹)<3))]·(guard(a≠0,abs(cos(x+a⁻¹)))))·λ[x] else λ[undefined(ℝ) | z. z<3]"),
	Case("UniformSlopeState","λ(n:ℕ).Λx.λ[cos(x+(n:ℝ)⁻¹)]","ℕ→Distribution(ℝ)","λ(n:ℕ). Λ(x:ℝ). if n≠0 then (abs(sin(x+n⁻¹)))·λ[x] else λ[(undefined(ℝ))]"),
	Case("MixedAxisBeyond","∫dx λ[(1/2)^((1+exp(x))^2)]","ℝ","1/2"),
	Case("MixedAxisCrossing","∫dx λ[(1/2)^((exp(x)-1)^2)]","ℝ","3/2"),
	Case("MixedAxisReversed","∫dx λ[(1/2)^((1-exp(-x))^2)]","ℝ","3/2"),
	Case("MixedAxisNegativeRange","∫dx λ[(1/2)^((-2-exp(x))^2)]","ℝ","1/16"),
	Case("MixedAxisFourth","∫dx λ[(3/4)^((exp(x)-1)^4)]","ℝ","5/4"),
	Case("MixedAxisScale","∫dx λ[-3*(1/2)^((exp(x)-1)^4)+7]","ℝ","9/2"),
	Case("MixedAxisBaseTwo","∫dx λ[(1/2)^((1+2^x)^2)]","ℝ","1/2"),
	Case("MixedAxisBaseTwoLeft","∫dx λ[(1/2)^((2^(-x)-2)^2)]","ℝ","31/16"),
	Case("MixedAxisLowerZero","∫dx λ[(1/2)^((exp(x))^2)]","ℝ","1"),
	Case("MixedAxisUpperZero","∫dx λ[(1/2)^((-exp(-x))^2)]","ℝ","1"),
	Case("MixedAxisUnbounded","∫dx λ[2^((exp(x)-1)^2)]","ℝ","∫dx (2·abs(exp(x)-1)·2^((exp(x)-1)^2)·exp(x)·log(2))·λ[x]"),
	Case("MixedAxisPole","∫dx λ[(1/2)^((1+1/x)^2)]","ℝ","∫dx λ[((1/2)^((1+x⁻¹)^2))]"),
	Case("MixedAxisHole","∫dx λ[(1/2)^((guard(x≠0,exp(x)))^2)]","ℝ","∫dx λ[((1/2)^((guard(x≠0,exp(x)))^2))]"),
	Case("MixedAxisPeriodic","∫dx λ[(1/2)^((sin(x))^2)]","ℝ","∫dx (abs(sin(2·x))·(1/2)^(sin(x)^2)·log(2))·λ[x]"),
	Case("MixedAxisRisingRay","∫dx [0≤x]·λ[(1/2)^((exp(x)-1)^2)]","ℝ","1"),
	Case("MixedAxisFallingRay","∫dx [x≤0]·λ[(1/2)^((exp(x)-1)^2)]","ℝ","1/2"),
	Case("MixedAxisFiniteBoth","∫dx λ[(1/2)^((tanh(x))^2)]","ℝ","1"),
	Case("AlgebraicTailEven","lim[x→∞] (1/2)^((1+exp(x))^2)","ℝ","0"),
	Case("AlgebraicTailOddPositive","lim[x→∞] atan((1+exp(x))^3)","ℝ","1/2·π"),
	Case("AlgebraicTailOddNegative","lim[x→∞] atan((1-exp(x))^3)","ℝ","-1/2·π"),
	Case("AlgebraicTailEvenNegative","lim[x→∞] tanh((1-exp(x))^4)","ℝ","1"),
	Case("AlgebraicTailProductPP","lim[x→∞] atan(x*exp(x))","ℝ","1/2·π"),
	Case("AlgebraicTailProductPN","lim[x→∞] tanh(x*(1-exp(x)))","ℝ","-1"),
	Case("AlgebraicTailProductNP","lim[x→-∞] tanh(x*exp(-x))","ℝ","-1"),
	Case("AlgebraicTailProductNN","lim[x→-∞] atan(x*(1-exp(-x)))","ℝ","1/2·π"),
	Case("AlgebraicTailExpDecay","lim[x→∞] exp(-(2^x))","ℝ","0"),
	Case("AlgebraicTailExpNegativeProduct","lim[x→∞] exp(x*(1-exp(x)))","ℝ","0"),
	Case("AlgebraicTailInverse","lim[x→∞] ((1+exp(x))^4)⁻¹","ℝ","0"),
	Case("AlgebraicTailNested","lim[x→∞] (3/4)^(x*2^x)","ℝ","0"),
	Case("AlgebraicTailRight","∫dx [0≤x]·λ[(1/2)^((1+exp(x))^2)]","ℝ","1/16"),
	Case("AlgebraicTailLeft","∫dx [x≤0]·λ[(1/2)^((exp(-x)-1)^2)]","ℝ","1"),
	Case("AlgebraicTailOscillatory","lim[x→∞] atan(exp(x)*sin(x))","ℝ","lim[x→∞] atan(exp(x)·sin(x))"),
	Case("AlgebraicTailWrongSign","lim[x→∞] exp((1+exp(x))^2)","ℝ","lim[x→∞] exp((exp(x)+1)^2)"),
	Case("AlgebraicTailZeroPower","lim[x→∞] atan((1-exp(x))^0)","ℝ","1/4·π"),
	Case("AlgebraicTailMissing","lim[x→∞] atan(exp(x)*undefined(ℝ))","ℝ","undefined(ℝ)"),
	Case("CapturedLimitParameter","λ(k:ℝ).lim[x→∞] if k<2^x then 7+(1/2)^x else exp(x)","ℝ→ℝ","λ(k:ℝ). (7:ℝ)"),
	Case("CapturedLimitPartial","λ(k:ℝ).lim[x→∞] if k⁻¹≤exp(x) then 2 else 3","ℝ→ℝ","λ(k:{k:ℝ | k≠0}). (2:ℝ)"),
	Case("CapturedLimitPartialAtZero","(λ(k:ℝ).lim[x→∞] if k⁻¹≤exp(x) then 2 else 3)(0)","ℝ","undefined(ℝ)"),
	Case("CapturedLimitPartialAtTwo","(λ(k:ℝ).lim[x→∞] if k⁻¹≤exp(x) then 2 else 3)(2)","ℝ","2"),
	Case("CapturedLimitReversed","λ(k:ℝ).lim[x→∞] if -2^x<k⁻¹ then 8+(1/2)^x else 4","ℝ→ℝ","λ(k:{k:ℝ | k≠0}). (8:ℝ)"),
	Case("CapturedLimitBelow","λ(k:ℝ).lim[x→-∞] if (1/2)^x≤k then exp(-x) else 2^x","ℝ→ℝ","λ(k:ℝ). (0:ℝ)"),
	Case("CapturedLimitStrict","λ(k:ℝ).lim[x→∞] [k⁻¹<exp(x)]","ℝ→ℝ","λ(k:ℝ). [(guard(k≠0,true))]"),
	Case("CapturedLimitMasked","λ(k:ℝ).lim[x→∞] [exp(x)<k⁻¹]·exp(x)","ℝ→ℝ","λ(k:ℝ). [(guard(k≠0,false))]·0"),
	Case("CapturedLimitGuard","λ(k:ℝ).lim[x→∞] guard(k⁻¹≤exp(x),(1/2)^x+4)","ℝ→ℝ","λ(k:{k:ℝ | guard(k≠0,true)}). (4:ℝ)"),
	Case("CapturedLimitApplication","λ(k:ℝ→ℝ).lim[x→∞] if k(0)≤exp(x) then 2 else 3","(ℝ→ℝ)→ℝ","λ(k:{k:ℝ→ℝ | ((0:ℝ)∈domain(k))}). (2:ℝ)"),
	Case("CapturedLimitAxis","λ(k:ℝ).lim[x→∞] if x≤k⁻¹ then exp(x) else (1/2)^x","ℝ→ℝ","λ(k:{k:ℝ | k≠0}). (0:ℝ)"),
	Case("CapturedLimitAxisBelow","λ(k:ℝ).lim[x→-∞] if x<k then 9 else exp(-x)","ℝ→ℝ","λ(k:ℝ). (9:ℝ)"),
	Case("CapturedLimitUndefined","lim[x→∞] if undefined(ℝ)<exp(x) then 2 else 3","ℝ","undefined(ℝ)"),
	Case("CapturedLimitMissingLive","λ(k:ℝ).lim[x→∞] if k<2^x then undefined(ℝ) else 3","ℝ→ℝ","λ(k:ℝ). undefined(ℝ)"),
	Case("CapturedLimitDivergent","λ(k:ℝ).lim[x→∞] [k<exp(x)]·exp(x)","ℝ→ℝ","λ(k:ℝ). lim[x→∞] [k<exp(x)]·exp(x)"),
	Case("TailComparisonUpper","lim[x→∞] if 2^x<3 then 7 else (1/2)^x","ℝ","0"),
	Case("TailComparisonLower","lim[x→∞] if 3≤2^x then (1/2)^x else 7","ℝ","0"),
	Case("TailComparisonNegative","lim[x→∞] if -2^x< -10 then 8+(1/2)^x else 4","ℝ","8"),
	Case("TailComparisonAtBot","lim[x→-∞] if 2<(1/2)^x then 2^x else 4","ℝ","0"),
	Case("TailComparisonOpen","lim[x→∞] [2^x<3]·exp(x)","ℝ","0"),
	Case("TailComparisonClosed","lim[x→∞] [3≤2^x]·(7+(1/2)^x)","ℝ","7"),
	Case("TailComparisonPolynomial","lim[x→∞] if x^4-3*x<2 then 7 else (1/2)^x","ℝ","0"),
	Case("TailComparisonOpposed","lim[x→∞] if exp(x)-x^2<2 then 1 else 2","ℝ","lim[x→∞] [-x^2+exp(x)<2]+[2≤-x^2+exp(x)]·2"),
	Case("TailComparisonMissing","λ(k:ℝ).lim[x→∞] [k⁻¹≤exp(x)]","ℝ→ℝ","λ(k:ℝ). [(guard(k≠0,true))]"),
	Case("TailComparisonOscillatory","lim[x→∞] [sin(x)≤2^sin(x)]","ℝ","lim[x→∞] [sin(x)≤2^sin(x)]"),
	Case("TailComparisonShifted","∫dx λ[(1/2)^((1-2*x)^2)]","ℝ","2"),
	Case("TailComparisonFourth","∫dx λ[(3/4)^((1-2*x)^4)]","ℝ","2"),
	Case("TailComparisonReversed","∫dx [2≤x]·λ[(1/2)^((3-2*x)^2)]","ℝ","1/2"),
	Case("TailComparisonLeft","∫dx [x≤2]·λ[(1/2)^((3-2*x)^2)]","ℝ","3/2"),
	Case("TailComparisonCubicAxis","∫dx λ[(1/2)^((x^3)^2)]","ℝ","2"),
	Case("PrimitiveEndWhole","∫dx λ[(1/2)^(x^2)]","ℝ","2"),
	Case("PrimitiveEndLeft","∫dx [x<0]·λ[(1/2)^(x^2)]","ℝ","1"),
	Case("PrimitiveEndRight","∫dx [0≤x]·λ[(1/2)^(x^2)]","ℝ","1"),
	Case("PrimitiveEndAcross","∫dx [-1≤x]·λ[(1/2)^(x^2)]","ℝ","3/2"),
	Case("PrimitiveEndSingleSide","∫dx [3≤x]·λ[(1/2)^(x^2)]","ℝ","1/512"),
	Case("PrimitiveEndScale","∫dx λ[3*(1/2)^(x^4)+4]","ℝ","6"),
	Case("PrimitiveEndGuardScale","∫dx [x≤1]·2·λ[(1/2)^(x^2)]","ℝ","3"),
	Case("PrimitiveEndGrowing","∫dx λ[2^(x^2)]","ℝ","∫dx (2·abs(x)·2^(x^2)·log(2))·λ[x]"),
	Case("PrimitiveEndPole","∫dx λ[(1/2)^((1/x)^2)]","ℝ","∫dx λ[(guard(x≠0,(1/2)^((x^2)⁻¹)))]"),
	Case("PrimitiveEndSymbolic","λ(b:ℝ).∫dx [b≤x]·λ[(1/2)^(x^2)]","ℝ→ℝ","λ(b:ℝ). [b<0]·(-(1/2)^(b^2)+1)+[0≤b]·((1/2)^(b^2)-1)+1"),
	Case("PrimitiveEndChooseLive","lim[x→∞] if x<0 then exp(x) else (1/2)^x","ℝ","0"),
	Case("PrimitiveEndChooseBelow","lim[x→-∞] if x<0 then 2^x else (1/2)^x","ℝ","0"),
	Case("PrimitiveEndChooseMissing","lim[x→∞] if x<0 then 1 else undefined(ℝ)","ℝ","undefined(ℝ)"),
	Case("PowerTailDecayAbove","lim[x→∞] (1/2)^x","ℝ","0"),
	Case("PowerTailDecayBelow","lim[x→-∞] 2^x","ℝ","0"),
	Case("PowerTailEvenAbove","lim[x→∞] (3/4)^(x^4)","ℝ","0"),
	Case("PowerTailReciprocal","lim[x→∞] (2^x)⁻¹","ℝ","0"),
	Case("PowerTailArc","lim[x→-∞] atan((1/2)^x)","ℝ","1/2·π"),
	Case("PowerTailTanh","lim[x→∞] tanh(2^(x^2))","ℝ","1"),
	Case("PowerTailNested","lim[x→∞] (1/2)^(2^x)","ℝ","0"),
	Case("PowerTailNegated","lim[x→∞] (3/2)^(-exp(x))","ℝ","0"),
	Case("PowerTailRightRay","∫dx [0≤x]·λ[(1/2)^x]","ℝ","1"),
	Case("PowerTailLeftRay","∫dx [x≤2]·λ[2^x]","ℝ","4"),
	Case("PowerTailOffsetRay","∫dx [0≤x]·λ[(1/2)^(3*x+2)]","ℝ","1/4"),
	Case("PowerTailSymbolic","λ(u:ℝ).∫dx [u≤x]·λ[(1/2)^x]","ℝ→ℝ","λ(u:ℝ). (1/2)^u"),
	Case("PowerTailGrowing","lim[x→∞] 2^x","ℝ","lim[x→∞] 2^x"),
	Case("PowerTailOscillatory","lim[x→∞] (1/2)^sin(x)","ℝ","lim[x→∞] (1/2)^sin(x)"),
	Case("PowerTailNonpositive","lim[x→∞] (-2)^x","ℝ","lim[x→∞] (-2)^x"),
	Case("PowerTurnPeak","∫dx [-1≤x≤1]·λ[(1/2)^(x^2)]","ℝ","1"),
	Case("PowerTurnFourth","∫dx [-1≤x≤1]·λ[3^(x^4)]","ℝ","4"),
	Case("PowerTurnPositiveSide","∫dx [1≤x≤2]·λ[2^(x^2)]","ℝ","14"),
	Case("PowerTurnNegativeSide","∫dx [-2≤x≤-1]·λ[2^(x^2)]","ℝ","14"),
	Case("PowerTurnAsymmetric","∫dx [-1≤x≤2]·λ[2^(x^2)]","ℝ","16"),
	Case("PowerTurnShifted","∫dx [0≤x≤1]·λ[2^((1-2*x)^2)]","ℝ","2"),
	Case("PowerTurnScaled","∫dx [-1≤x≤1]·λ[-3*(1/2)^(x^2)+4]","ℝ","3"),
	Case("PowerTurnSymbolic","λ(u:ℝ).∫dx [-1≤x≤u]·λ[2^(x^2)]","ℝ→ℝ","λ(u:ℝ). [-1≤u]·([u<0]·(-2^(u^2)+1)+[0≤u]·(2^(u^2)-1)+1)"),
	Case("PowerTurnHole","∫dx [-1≤x≤1]·λ[(1/2)^((1/x)^2)]","ℝ","∫dx [-1≤x∧x≤1]·λ[(guard(x≠0,(1/2)^((x^2)⁻¹)))]"),
	Case("PowerTurnZeroBase","∫dx [-1≤x≤1]·λ[0^(x^2)]","ℝ","∫dx [-1≤x∧x≤1]·λ[([x=0])]"),
	Case("PowerTurnRay","∫dx [0≤x]·λ[2^(tanh(x)^2)]","ℝ","1"),
	Case("PowerTurnLine","∫dx λ[(1/2)^(tanh(x)^2)]","ℝ","1"),
	Case("PowerTurnFraction","∫dx [-1≤x≤1]·λ[(3/2)^(x^4)]","ℝ","1"),
	Case("PowerTurnMissing","λ(b:ℝ).∫dx [0≤x≤b⁻¹]·λ[2^(x^2)]","ℝ→ℝ","λ(b:{b:ℝ | b≠0}). [0≤b]·(2^((b^2)⁻¹)-1)"),
	Case("RestrictedImagePositive","(Λx. λ[tanh([0≤x]) | u. 0<u])","Distribution(ℝ)","Λ(x:ℝ). ([0<tanh(1)]·tanh(1))·δ(0)[x]+0·λ[x]"),
	Case("RestrictedImagePositiveMass","massD((Λx. λ[tanh([0≤x]) | u. 0<u]))","ℝ","[0<tanh(1)]·tanh(1)"),
	Case("RestrictedImageHalf","massD((Λx. λ[tanh([0≤x]) | u. u<1/2]))","ℝ","[0<tanh(1)]·([tanh(1)<1/2]·tanh(1)+[1/2≤tanh(1)]·(1/2))+[tanh(1)<0]·-tanh(1)"),
	Case("RestrictedImageOutside","massD((Λx. λ[atan([0≤x]) | u. u<0]))","ℝ","0"),
	Case("RestrictedImageDown","massD((Λx. λ[erfc([0≤x]) | u. u<1]))","ℝ","[erfc(1)≠0∧erfc(1)<1]·(-erfc(1)+1)+[erfc(1)=0]"),
	Case("RestrictedImageRoot","(Λx. λ[sqrt(4+[0≤x]·3) | u. (2:ℝ)<u])","Distribution(ℝ)","Λ(x:ℝ). (sqrt(7)-2)·δ(0)[x]+0·λ[x]"),
	Case("RestrictedImageLog","massD((Λx. λ[log(2+[0≤x]·3) | u. u<1]))","ℝ","[[1≤log(5)∧log(2)<1]·(-log(2)+1)+[log(5)<1]·(-log(2)+log(5))≠1]·([1≤log(5)∧log(2)<1]·(-log(2)+1)+[log(5)<1]·(-log(2)+log(5)))+[[1≤log(5)∧log(2)<1]·(-log(2)+1)+[log(5)<1]·(-log(2)+log(5))=1]"),
	Case("RestrictedImageHigher","λ(k:ℝ→𝔹).(Λx. λ[exp([0≤x]) | u. k(u)])","(ℝ→𝔹)→Distribution(ℝ)","λ(k:ℝ→𝔹). Λ(x:ℝ). (if (∫dx [1≤x∧x≤e∧k(x)]·λ[x])=1 then δ(0)[x] else (∫dx [1≤x∧x≤e∧k(x)]·λ[x])·δ(0)[x])+([k(exp([0≤x]))]·0)·λ[x]"),
	Case("RestrictedImagePartial","massD((Λx. λ[exp([0≤x]) | u. (u-1)⁻¹<2]))","ℝ","undefined(ℝ)"),
	Case("RestrictedImageTrue","massD((Λx. λ[exp([0≤x]) | u. true]))","ℝ","[e≠2]·(e-1)+[e=2]"),
	Case("RestrictedImageMixed","(Λx. λ[tanh(abs(x)+[1≤x]) | u. u<1])","Distribution(ℝ)","Λ(y:ℝ). (∫dx λ[x]·δ(x^2)[y]·[x=0])+((if tanh(2)=tanh(1)+1 then δ(1)[y] else (-tanh(1)+tanh(2))·δ(1)[y])+((cosh(abs(y)+[1≤y])^2)⁻¹·([y<0]+[0<y∧y<1]+[1<y]))·λ[y])"),
	Case("RestrictedImageProbe","densityAtD((Λx. λ[tanh([0≤x]) | u. 0<u]),0)","ℝ","guard(tanh(1)≤0,(0:ℝ))"),
	Case("RestrictedImagePole","(Λx. λ[log(2·[0≤x]) | u. u<2])","Distribution(ℝ)","Λ(x:ℝ). λ[guard(0≤x,log([0≤x]·2)) | u. u<2]"),
	Case("ImageGapGaussian","(Λx.λ[erf(x+[0≤x]·2)])","Distribution(ℝ)","Λ(x:ℝ). (if erf(2)=1 then δ(0)[x] else (erf(2))·δ(0)[x])+(2·sqrt(π)⁻¹·([x<0]+[0<x])·exp(-(x+[0≤x]·2)^2))·λ[x]"),
	Case("ImageGapGaussianDecreasing","(Λx.λ[erfc(x+[0≤x]·2)])","Distribution(ℝ)","Λ(x:ℝ). (if erfc(2)=0 then δ(0)[x] else (-erfc(2)+1)·δ(0)[x])+(2·sqrt(π)⁻¹·([x<0]+[0<x])·exp(-(x+[0≤x]·2)^2))·λ[x]"),
	Case("ImageGapExponential","(Λx.λ[exp([0≤x])])","Distribution(ℝ)","Λ(x:ℝ). (if e=2 then δ(0)[x] else (e-1)·δ(0)[x])+0·λ[x]"),
	Case("ImageGapLogarithm","(Λx.λ[log(2+[0≤x]·3)])","Distribution(ℝ)","Λ(x:ℝ). (if e=5/2 then δ(0)[x] else (-log(2)+log(5))·δ(0)[x])+0·λ[x]"),
	Case("ImageGapBounded","(Λx.λ[tanh(x+[0≤x])])","Distribution(ℝ)","Λ(x:ℝ). (tanh(1))·δ(0)[x]+((cosh(x+[0≤x])^2)⁻¹·([x<0]+[0<x]))·λ[x]"),
	Case("ImageGapArc","(Λx.λ[atan(x+[0≤x])])","Distribution(ℝ)","Λ(x:ℝ). (1/4·π)·δ(0)[x]+(((x+[0≤x])^2+1)⁻¹·([x<0]+[0<x]))·λ[x]"),
	Case("ImageGapDown","(Λx.λ[sinh(x+[x<0])])","Distribution(ℝ)","Λ(x:ℝ). (if sinh(1)=1 then δ(0)[x] else (sinh(1))·δ(0)[x])+(([x<0]+[0<x])·cosh(x+[x<0]))·λ[x]"),
	Case("ImageGapMass","∫dx [-1≤x≤1]·λ[exp([0≤x])]","ℝ","[e≠2]·(e-1)+[e=2]"),
	Case("ImageGapEndpointOnly","∫dx [x=0]·λ[erf([0≤x]·2)]","ℝ","[erf(2)≠1]·erf(2)+[erf(2)=1]"),
	Case("ImageGapCut","densityAtD((Λx.λ[erfc(x+[0≤x]·2)]),0)","ℝ","undefined(ℝ)"),
	Case("ImageGapRegular","densityAtD((Λx.λ[exp([0≤x])]),1)","ℝ","0"),
	Case("ImageGapTwoJumps","(Λx.λ[exp([0≤x]+[1≤x])])","Distribution(ℝ)","Λ(x:ℝ). (if e=2 then δ(0)[x] else (e-1)·δ(0)[x])+((if exp(2)=e+1 then δ(1)[x] else (-e+exp(2))·δ(1)[x])+0·λ[x])"),
	Case("ImageGapBadTrace","(Λx.λ[log([0≤x]·2)])","Distribution(ℝ)","Λ(x:ℝ). λ[(guard(0≤x,log([0≤x]·2)))]"),
	Case("ErrorChartCorner","(Λx.λ[erf(abs(x))])","Distribution(ℝ)","Λ(y:ℝ). (∫dx λ[x]·δ(x^2)[y]·[x=0])+(2·sqrt(π)⁻¹·([y<0]+[0<y])·exp(-y^2))·λ[y]"),
	Case("ErrorChartCornerAtZero","densityAtD((Λx.λ[erf(abs(x))]),0)","ℝ","undefined(ℝ)"),
	Case("ErrorChartCornerAway","densityAtD((Λx.λ[erf(abs(x))]),1)","ℝ","2·sqrt(π)⁻¹·exp(-1)"),
	Case("ErrorChartComplementCorner","densityAtD((Λx.λ[erfc(abs(x-1))]),1)","ℝ","undefined(ℝ)"),
	Case("ErrorChartPureJumpMass","∫dx λ[erf([0≤x]·2)]","ℝ","abs(erf(2))"),
	Case("ErrorChartComplementMass","∫dx λ[erfc([x<0]·2)]","ℝ","abs(-erfc(2)+1)"),
	Case("ErrorChartJumpDensity","densityAtD((Λx.λ[erf(x+[0≤x]·2)]),0)","ℝ","undefined(ℝ)"),
	Case("ErrorChartJumpAway","densityAtD((Λx.λ[erfc(x+[0≤x]·2)]),(-1:ℝ))","ℝ","2·sqrt(π)⁻¹·exp(-1)"),
	Case("ErrorChartSmoothForward","∫dx [0≤x≤1]·λ[erf(sinh(x))]","ℝ","erf(sinh(1))"),
	Case("ErrorChartSmoothReverse","∫dx [0≤x≤1]·λ[erfc(sinh(x))]","ℝ","-erfc(sinh(1))+1"),
	Case("ErrorChartBothReverse","∫dx [0≤x≤1]·λ[erfc(-sinh(x))]","ℝ","erfc(-sinh(1))-1"),
	Case("ErrorChartSymbolic","λ(u:ℝ).∫dx [0≤x≤u]·λ[erf(sinh(x))]","ℝ→ℝ","λ(u:ℝ). [0≤u]·erf(sinh(u))"),
	Case("ErrorChartStrict","densityAtD((Λx.λ[erfc(1/x)]),0)","ℝ","(λ(x:ℝ). (λ[(erfc(x⁻¹))])//λ[x])((0:ℝ))"),
	Case("PowerEndpointsIncreasing","∫dx [0≤x≤3]·λ[2^x]","ℝ","7"),
	Case("PowerEndpointsDecreasing","∫dx [0≤x≤3]·λ[(1/2)^x]","ℝ","7/8"),
	Case("PowerEndpointsReflected","∫dx [0≤x≤2]·λ[2^(-x)]","ℝ","3/4"),
	Case("PowerEndpointsDoubleReverse","∫dx [0≤x≤2]·λ[(1/2)^(-x)]","ℝ","3"),
	Case("PowerEndpointsNested","∫dx [-1≤x≤1]·λ[2^(x^3)]","ℝ","3/2"),
	Case("PowerEndpointsSymbolic","λ(u:ℝ).∫dx [0≤x≤u]·λ[2^x]","ℝ→ℝ","λ(u:ℝ). [0≤u]·(2^u-1)"),
	Case("PowerEndpointsShift","∫dx [-1≤x≤1]·λ[2^(2*x+1)]","ℝ","15/2"),
	Case("PowerEndpointsSingleton","∫dx [1≤x≤1]·λ[2^x]","ℝ","0"),
	Case("PowerEndpointsEmpty","∫dx [2≤x≤1]·λ[2^x]","ℝ","0"),
	Case("PowerEndpointsMissing","∫dx [undefined(ℝ)≤x≤1]·λ[2^x]","ℝ","undefined(ℝ)"),
	Case("PowerEndpointsNonmonotone","∫dx [-1≤x≤1]·λ[2^(x^2)]","ℝ","2"),
	Case("PowerEndpointsDomain","∫dx [0≤x≤2]·λ[(-2)^x]","ℝ","∫dx [0≤x∧x≤2]·λ[((-2)^x)]"),
	Case("RealPowerCoordinateExponential","(Λx.λ[2^x])","Distribution(ℝ)","Λ(x:ℝ). (2^x·log(2))·λ[x]"),
	Case("RealPowerCoordinateDecreasing","(Λx.λ[(1/2)^x])","Distribution(ℝ)","Λ(x:ℝ). ((1/2)^x·log(2))·λ[x]"),
	Case("RealPowerCoordinateAtZero","densityAtD((Λx.λ[2^x]),0)","ℝ","log(2)"),
	Case("RealPowerCoordinateDecZero","densityAtD((Λx.λ[(1/2)^x]),0)","ℝ","log(2)"),
	Case("RealPowerCoordinateBoth","densityAtD((Λx.λ[(1+x^2)^x]),1)","ℝ","2·log(2)+2"),
	Case("RealPowerCoordinateStationary","densityAtD((Λx.λ[(1+x^2)^x]),0)","ℝ","0"),
	Case("RealPowerCoordinateVaryingPower","densityAtD((Λx.λ[2^(x^2)]),0)","ℝ","0"),
	Case("RealPowerCoordinatePartial","λ(n:ℕ).(Λx.λ[2^(x+(n:ℝ)⁻¹)])","ℕ→Distribution(ℝ)","λ(n:ℕ). Λ(x:ℝ). if n≠0 then (abs((0·(x+n⁻¹)+log(2))·2^(x+n⁻¹)))·λ[x] else λ[(undefined(ℝ))]"),
	Case("RealPowerCoordinateMissing","densityAtD((λ(n:ℕ).(Λx.λ[2^(x+(n:ℝ)⁻¹)]))(0),1)","ℝ","undefined(ℝ)"),
	Case("RealPowerCoordinateNonpositive","(Λx.λ[(-2)^x])","Distribution(ℝ)","Λ(x:ℝ). λ[((-2)^x)]"),
	Case("RealPowerCoordinateTouches","(Λx.λ[(x^2)^x])","Distribution(ℝ)","Λ(x:ℝ). λ[(abs(x)^(2·x))]"),
	Case("RealPowerCoordinatePole","(Λx.λ[(1/x)^x])","Distribution(ℝ)","Λ(x:ℝ). λ[((x⁻¹)^x)]"),
	Case("ErrorCoordinateMeasure","(Λx.λ[erf(x)])","Distribution(ℝ)","Λ(x:ℝ). (2·sqrt(π)⁻¹·exp(-x^2))·λ[x]"),
	Case("ErrorCoordinateComplement","(Λx.λ[erfc(x)])","Distribution(ℝ)","Λ(x:ℝ). (2·sqrt(π)⁻¹·exp(-x^2))·λ[x]"),
	Case("ErrorCoordinateAtZero","densityAtD((Λx.λ[erf(x)]),0)","ℝ","2·sqrt(π)⁻¹"),
	Case("ErrorCoordinateComplementZero","densityAtD((Λx.λ[erfc(x)]),0)","ℝ","2·sqrt(π)⁻¹"),
	Case("ErrorCoordinateAffine","densityAtD((Λx.λ[erf(2*x+1)]),(-1/2:ℝ))","ℝ","4·sqrt(π)⁻¹"),
	Case("ErrorCoordinateCritical","densityAtD((Λx.λ[erf(x^2)]),0)","ℝ","0"),
	Case("ErrorCoordinateWave","densityAtD((Λx.λ[erf(sin(x))]),0)","ℝ","2·sqrt(π)⁻¹"),
	Case("ErrorCoordinateWhole","∫dx λ[erf(x)]","ℝ","2"),
	Case("ErrorCoordinateHalf","∫dx [0≤x]·λ[erfc(x)]","ℝ","1"),
	Case("ErrorCoordinateUniform","λ(n:ℕ).(Λx.λ[erfc(x+(n:ℝ)⁻¹)])","ℕ→Distribution(ℝ)","λ(n:ℕ). Λ(x:ℝ). if n≠0 then (abs(2·sqrt(π)⁻¹·exp(-(x+n⁻¹)^2)))·λ[x] else λ[(undefined(ℝ))]"),
	Case("ErrorCoordinateMissing","densityAtD((λ(n:ℕ).(Λx.λ[erfc(x+(n:ℝ)⁻¹)]))(0),0)","ℝ","undefined(ℝ)"),
	Case("ErrorCoordinateSingularity","(Λx.λ[erf(1/x)])","Distribution(ℝ)","Λ(x:ℝ). λ[(erf(x⁻¹))]"),
	Case("ShiftedCosineCritical","densityAtD((λ(n:ℕ).Λx.λ[cos(x+(n:ℝ)⁻¹)])(2),(-1/2:ℝ))","ℝ","0"),
	Case("ShiftedCosineUnit","densityAtD((λ(n:ℕ).Λx.λ[cos(x+(n:ℝ)⁻¹)])(1),π/2-1)","ℝ","1"),
	Case("ShiftedCosineMissing","densityAtD((λ(n:ℕ).Λx.λ[cos(x+(n:ℝ)⁻¹)])(0),0)","ℝ","undefined(ℝ)"),
	Case("UniformSlopeDensity","densityAtD(Λx.λ[sin(x+a⁻¹)],0)","ℝ","guard(a≠0,abs(cos(a⁻¹)))"),
	Case("UniformSlopeInterval","∫dx [0≤x≤1]·λ[sin(x+a⁻¹)]","ℝ","guard(a≠0,(-1)^floor((1/2·π+1+a⁻¹)·π⁻¹)·sin(1+a⁻¹)-(-1)^floor((1/2·π+a⁻¹)·π⁻¹)·sin(a⁻¹)+2·floor((1/2·π+1+a⁻¹)·π⁻¹)-2·floor((1/2·π+a⁻¹)·π⁻¹))"),
	Case("UniformSlopeZero","densityAtD((λ(a:ℝ).Λx.λ[sin(x+a⁻¹)])(0),1)","ℝ","undefined(ℝ)"),
	Case("UniformSlopeFinite","densityAtD((λ(a:ℝ).Λx.λ[sin(x+a⁻¹)])(1),0)","ℝ","cos(1)"),
	Case("UniformSlopeAxisHole","Λx.λ[(x-a)⁻¹]","Distribution(ℝ)","Λ(x:ℝ). λ[((-a+x)⁻¹)]"),
	Case("UniformSlopeLogHole","Λx.λ[log(x+a⁻¹)]","Distribution(ℝ)","Λ(x:ℝ). λ[(log(x+a⁻¹))]"),
	Case("UniformSlopeUnknownFunction","λ(h:ℝ→ℝ).Λx.λ[h(x)]","(ℝ→ℝ)→Distribution(ℝ)","λ(h:ℝ→ℝ). Λ(x:ℝ). λ[(h(x))]"),
	Case("UniformSlopeEverywhereMissing","Λx.λ[(undefined(ℝ))]","Distribution(ℝ)","Λ(x:ℝ). λ[(undefined(ℝ))]"),
	Case("MissingOutputInverseMass","∫dx λ[(undefined(ℝ))]","ℝ","undefined(ℝ)"),
	Case("MissingOutputInverseDensity","densityAtD(Λx.λ[(undefined(ℝ))],z)","ℝ","undefined(ℝ)"),
	Case("MissingOutputInverseTest","∫dx [0<x<1]·λ[(undefined(ℝ))]","ℝ","undefined(ℝ)"),
	Case("MissingOutputInverseZero","massD(weightD(λ(x:ℝ).(0:ℝ),Λz.λ[(undefined(ℝ))]))","ℝ","undefined(ℝ)"),
	Case("MissingOutputPart","massD(inversePartD(λ(x:ℝ).false,(λ(y:ℝ).undefined(ℝ),)))","ℝ","undefined(ℝ)"),
	Case("MissingOutputPartDensity","densityAtD(inversePartD(λ(x:ℝ).x>0,(λ(y:ℝ).undefined(ℝ),)),a)","ℝ","undefined(ℝ)"),
	Case("MissingOutputForwardPole","massD(pushforwardOnD(λ(x:ℝ).true,λ(x:ℝ).x⁻¹))","ℝ","undefined(ℝ)"),
	Case("MissingOutputForwardPoleDensity","densityAtD(pushforwardOnD(λ(x:ℝ).true,λ(x:ℝ).x⁻¹),3)","ℝ","undefined(ℝ)"),
	Case("MissingOutputOutside","massD(pushforwardOnD(λ(x:ℝ).1<x,λ(x:ℝ).(2*x-1)⁻¹))","ℝ","undefined(ℝ)"),
	Case("MissingOutputZeroGuard","densityAtD(pushforwardOnD(λ(x:ℝ).false,λ(x:ℝ).(x^2-2)⁻¹),5)","ℝ","undefined(ℝ)"),
	Case("MissingOutputWeighted","densityAtD(weightD(λ(x:ℝ).x,pushforwardOnD(λ(x:ℝ).true,λ(x:ℝ).(x^2-3)⁻¹)),y)","ℝ","undefined(ℝ)"),
	Case("MissingOutputMaskedPole","massD(pushforwardOnD(λ(x:ℝ).true,λ(x:ℝ).[x≠0]·x⁻¹))","ℝ","undefined(ℝ)"),
	Case("MissingOutputNoRealRoot","densityAtD(pushforwardOnD(λ(x:ℝ).true,λ(x:ℝ).(x^2+1)⁻¹),0)","ℝ","(λ(x:ℝ). (∫dx1 λ[x1]·δ((x1^2+1)⁻¹)[x])//λ[x])((0:ℝ))"),
	Case("MissingOutputInversePartial","densityAtD(Λx.λ[x⁻¹],1)","ℝ","(λ(x:ℝ). (λ[(x⁻¹)])//λ[x])((1:ℝ))"),
	Case("MissingOutputAtom","massD(δ((2:ℝ)))","ℝ","1"),
	Case("MissingOutputUnknown","λ(h:ℝ→ℝ).massD(pushforwardOnD(λ(x:ℝ).true,h))","(ℝ→ℝ)→ℝ","λ(h:ℝ→ℝ). ∫dx (guard((x∈domain(h)),(1:ℝ)))·λ[x]"),
	Case("IversonParameterBoolean","λ(p:𝔹).Λx.λ[sin(x+[p])]","𝔹→Distribution(ℝ)","λ(p:𝔹). Λ(x:ℝ). (abs(cos(x+[p])))·λ[x]"),
	Case("IversonParameterCompare","Λx.λ[sin(x+[a<b])]","Distribution(ℝ)","Λ(x:ℝ). (abs(cos(x+[a<b])))·λ[x]"),
	Case("IversonParameterWeak","Λx.λ[sin(x+[a≤b])]","Distribution(ℝ)","Λ(x:ℝ). (abs(cos(x+[a≤b])))·λ[x]"),
	Case("IversonParameterAnd","Λx.λ[exp(([a<b∧b<c]+1)*x)]","Distribution(ℝ)","Λ(x:ℝ). (([a<b∧b<c]+1)·exp(x·([a<b∧b<c]+1)))·λ[x]"),
	Case("IversonParameterOr","Λx.λ[sin(([a<b∨c≤a]+1)*x)]","Distribution(ℝ)","Λ(x:ℝ). (abs(cos(x·([a<b∨c≤a]+1)))·([a<b∨c≤a]+1))·λ[x]"),
	Case("IversonParameterNegated","Λx.λ[sin(x+[a=0])]","Distribution(ℝ)","Λ(x:ℝ). (abs(cos(x+[a=0])))·λ[x]"),
	Case("IversonParameterMasked","Λx.λ[sin(x+[a<0]*a)]","Distribution(ℝ)","Λ(x:ℝ). (abs(cos(x+[a<0]·a)))·λ[x]"),
	Case("IversonParameterGuardedInverse","Λx.λ[sin(x+[a≠0]·a⁻¹)]","Distribution(ℝ)","Λ(x:ℝ). (abs(cos(x+[a≠0]·a⁻¹)))·λ[x]"),
	Case("IversonParameterInverseMagnitude","Λx.λ[sin(([a≠0]·a⁻¹)*x)]","Distribution(ℝ)","Λ(x:ℝ). λ[([a≠0]·sin(x·a⁻¹))]"),
	Case("IversonParameterInverseMass","∫dx [0≤x≤1]·λ[exp(x+[a≠0]·a⁻¹)]","ℝ","exp([a≠0]·a⁻¹+1)-exp([a≠0]·a⁻¹)"),
	Case("IversonParameterBooleanMass","λ(p:𝔹).∫dx [0≤x≤1]·λ[(x+[p])^3]","𝔹→ℝ","λ(p:𝔹). ([p]+1)^3+[p]·-1"),
	Case("IversonParameterOtherGuard","Λx.λ[sin(x+[b≠0]·a⁻¹)]","Distribution(ℝ)","Λ(x:ℝ). if b=0∨a≠0 then (guard(b=0∨a≠0,abs(cos(x+[b≠0]·a⁻¹))))·λ[x] else λ[(undefined(ℝ))]"),
	Case("IversonParameterPartialGuard","λ(h:ℕ→𝔹).Λx.λ[sin(x+[h(0)])]","(ℕ→𝔹)→Distribution(ℝ)","λ(h:ℕ→𝔹). Λ(x:ℝ). if defined([h(0)]) then (abs(cos(x+[h(0)])))·λ[x] else λ[(undefined(ℝ))]"),
	Case("IversonParameterPartialValue","λ(h:ℕ→ℝ).Λx.λ[sin(x+[a<0]·h(0))]","(ℕ→ℝ)→Distribution(ℝ)","λ(h:ℕ→ℝ). Λ(x:ℝ). if defined([a<0]·h(0)) then (abs(cos(x+[a<0]·h(0))))·λ[x] else λ[(undefined(ℝ))]"),
	Case("IversonParameterApplied","(λ(p:𝔹).Λx.λ[sin(x+[p])])(false)","Distribution(ℝ)","Λ(x:ℝ). (abs(cos(x)))·λ[x]"),
	Case("ScalarBinderNatural","λ(n:ℕ).Λx.λ[sin(x+(n:ℝ))]","ℕ→Distribution(ℝ)","λ(n:ℕ). Λ(x:ℝ). (abs(cos(x+n)))·λ[x]"),
	Case("ScalarBinderInteger","λ(k:ℤ).Λx.λ[sin((k:ℝ)*x)]","ℤ→Distribution(ℝ)","λ(k:ℤ). Λ(x:ℝ). (abs(k)·abs(cos(x·k)))·λ[x]"),
	Case("ScalarBinderRational","λ(q:ℚ).Λx.λ[exp((q:ℝ)*x)]","ℚ→Distribution(ℝ)","λ(q:ℚ). Λ(x:ℝ). (abs(q)·exp(x·q))·λ[x]"),
	Case("ScalarBinderComplex","λ(z:ℂ).Λx.λ[sin(x+creal(z))]","ℂ→Distribution(ℝ)","λ(z:ℂ). Λ(x:ℝ). (abs(cos(x+creal(z))))·λ[x]"),
	Case("ScalarBinderHigherOrder","λ(h:ℕ→ℝ).λ(n:ℕ).Λx.λ[sin(x+h(n))]","(ℕ→ℝ)→ℕ→Distribution(ℝ)","λ(h:ℕ→ℝ). λ(n:ℕ). Λ(x:ℝ). if holds((n∈domain(h))) then (abs(cos(x+h(n))))·λ[x] else λ[(undefined(ℝ))]"),
	Case("ScalarBinderNaturalMass","λ(n:ℕ).∫dx [0≤x≤1]·λ[exp(x+(n:ℝ))]","ℕ→ℝ","λ(n:ℕ). -exp(n)+exp(n+1)"),
	Case("ScalarBinderMixed","λ(n:ℕ).λ(a:ℝ).Λx.λ[sin(a*x+(n:ℝ))]","ℕ→ℝ→Distribution(ℝ)","λ(n:ℕ). λ(a:ℝ). Λ(x:ℝ). (abs(a)·abs(cos(a·x+n)))·λ[x]"),
	Case("ScalarBinderSameType","λ(n:ℕ).λ(m:ℕ).Λx.λ[sin((n:ℝ)*x+(m:ℝ))]","ℕ→ℕ→Distribution(ℝ)","λ(n:ℕ). λ(m:ℕ). Λ(x:ℝ). (abs(cos(x·n+m))·n)·λ[x]"),
	Case("ScalarBinderFree","λ(n:ℕ).Λx.λ[sin(x+(n:ℝ)+a)]","ℕ→Distribution(ℝ)","λ(n:ℕ). Λ(x:ℝ). (abs(cos(a+x+n)))·λ[x]"),
	Case("ScalarBinderSpecialized","(λ(n:ℕ).Λx.λ[sin(x+(n:ℝ))])(2)","Distribution(ℝ)","Λ(x:ℝ). (abs(cos(x+2)))·λ[x]"),
	Case("ScalarBinderPartial","λ(k:ℤ).Λx.λ[sin(x+(k:ℝ)⁻¹)]","ℤ→Distribution(ℝ)","λ(k:ℤ). Λ(x:ℝ). if k≠0 then (abs(cos(x+k⁻¹)))·λ[x] else λ[(undefined(ℝ))]"),
	Case("ScalarBinderIntegerMass","λ(k:ℤ).∫dx [0≤x≤1]·λ[(x+(k:ℝ))^3]","ℤ→ℝ","λ(k:ℤ). ((k+1)^3-k^3:ℝ)"),
	Case("ScalarBinderComplexMass","λ(z:ℂ).∫dx [0≤x≤1]·λ[exp(x+creal(z))]","ℂ→ℝ","λ(z:ℂ). exp(creal(z)+1)-exp(creal(z))"),
	Case("CoordinateParameterOffset","Λx.λ[sin(x+a)]","Distribution(ℝ)","Λ(x:ℝ). (abs(cos(a+x)))·λ[x]"),
	Case("CoordinateParameterFrequency","Λx.λ[sin(a*x)]","Distribution(ℝ)","Λ(x:ℝ). (abs(a)·abs(cos(a·x)))·λ[x]"),
	Case("CoordinateParameterScale","Λx.λ[(exp(a)+cos(b))*x]","Distribution(ℝ)","Λ(x:ℝ). (abs(exp(a)+cos(b)))·λ[x]"),
	Case("CoordinateParameterConstant","Λx.λ[exp(a)+cos(b)]","Distribution(ℝ)","Λ(x:ℝ). 0·λ[x]"),
	Case("CoordinateParameterPolynomial","Λx.λ[a*x²+b*x+c]","Distribution(ℝ)","Λ(x:ℝ). (abs(2·a·x+b))·λ[x]"),
	Case("CoordinateParameterExponential","Λx.λ[exp(a*x+b)]","Distribution(ℝ)","Λ(x:ℝ). (abs(a)·exp(a·x+b))·λ[x]"),
	Case("CoordinateParameterNegative","Λx.λ[cos(b-a*x)]","Distribution(ℝ)","Λ(x:ℝ). (abs(a)·abs(sin(-a·x+b)))·λ[x]"),
	Case("CoordinateParameterShared","Λx.λ[sin((a+b)*x+(a+b))]","Distribution(ℝ)","Λ(x:ℝ). (abs(a+b)·abs(cos(x·(a+b)+a+b)))·λ[x]"),
	Case("CoordinateParameterBound","λ(a:ℝ).Λx.λ[sin(x+a)]","ℝ→Distribution(ℝ)","λ(a:ℝ). Λ(x:ℝ). (abs(cos(a+x)))·λ[x]"),
	Case("CoordinateParameterIntegral","∫dx [0≤x≤1]·λ[exp(x+a)]","ℝ","-exp(a)+exp(a+1)"),
	Case("CoordinateParameterIncreasing","∫dx [0≤x≤1]·λ[(x+a)^3]","ℝ","-a^3+(a+1)^3"),
	Case("CoordinateParameterDecreasing","∫dx [0≤x≤1]·λ[(a-x)^3]","ℝ","a^3-(a-1)^3"),
	Case("CoordinateParameterConstantMass","∫dx [0≤x≤1]·λ[exp(a)]","ℝ","0"),
	Case("CoordinateParameterSingular","Λx.λ[sin(x+a⁻¹)]","Distribution(ℝ)","Λ(x:ℝ). if a≠0 then (guard(a≠0,abs(cos(x+a⁻¹))))·λ[x] else λ[(undefined(ℝ))]"),
	Case("CoordinateParameterMissing","Λx.λ[sin(x+undefined(ℝ))]","Distribution(ℝ)","Λ(x:ℝ). λ[(undefined(ℝ))]"),
	Case("CoordinateParameterLookup","λ(h:ℕ→ℝ).Λx.λ[sin(x+h(0))]","(ℕ→ℝ)→Distribution(ℝ)","λ(h:ℕ→ℝ). Λ(x:ℝ). if holds((0∈domain(h))) then (abs(cos(x+h(0))))·λ[x] else λ[(undefined(ℝ))]"),
	Case("CoordinateParameterMagnitude","Λx.λ[sin(abs(a)*x)]","Distribution(ℝ)","Λ(x:ℝ). (abs(a)·abs(cos(x·abs(a))))·λ[x]"),
	Case("IntervalFactorSigned","∫dx [0≤x≤2*π]·(-3/2*abs(cos(x)))·λ[x]","ℝ","-6"),
	Case("IntervalFactorPositive","∫dx [0≤x≤2*π]·(3/2*abs(cos(x)))·λ[x]","ℝ","6"),
	Case("IntervalFactorSymbolic","λ(c:ℝ).∫dx [0≤x≤2*π]·(c*abs(cos(x)))·λ[x]","ℝ→ℝ","λ(c:ℝ). 4·c"),
	Case("IntervalFactorConstantRight","λ(c:ℝ).∫dx [0≤x≤2*π]·mulR(abs(cos(x)),c)·λ[x]","ℝ→ℝ","λ(c:ℝ). 4·c"),
	Case("IntervalFactorSignedSine","λ(c:ℝ).∫dx [0≤x≤π]·mulR(c,sin(x))·λ[x]","ℝ→ℝ","λ(c:ℝ). 2·c"),
	Case("IntervalFactorHigherOrder","λ(h:ℕ→ℝ).λ(n:ℕ).∫dx [0≤x≤2*π]·(abs(sin(x))*h(n))·λ[x]","(ℕ→ℝ)→ℕ→ℝ","λ(h:ℕ→ℝ). λ(n:ℕ). 4·h(n)"),
	Case("IntervalFactorSum","λ(c:ℝ).∫dx [0≤x≤1]·(c*(abs(sin(x))+cos(x)))·λ[x]","ℝ→ℝ","λ(c:ℝ). c·(sin(1)-cos(1)+1)"),
	Case("IntervalFactorTwoCoefficients","λ(c:ℝ).λ(d:ℝ).∫dx [0≤x≤π]·mulR(c,mulR(sin(x),d))·λ[x]","ℝ→ℝ→ℝ","λ(c:ℝ). λ(d:ℝ). 2·c·d"),
	Case("IntervalFactorInsideSum","λ(c:ℝ).λ(d:ℝ).∫dx [0≤x≤π]·(c*abs(sin(x))+d*cos(x))·λ[x]","ℝ→ℝ→ℝ","λ(c:ℝ). λ(d:ℝ). 2·c"),
	Case("IntervalFactorCauchy","λ(c:ℝ).∫dx [0≤x≤1]·mulR(c,(1+x²)⁻¹)·λ[x]","ℝ→ℝ","λ(c:ℝ). c·(1/4)·π"),
	Case("IntervalFactorCauchySine","λ(c:ℝ).∫dx [0≤x≤1]·mulR(c,(1+x²)⁻¹+sin(x))·λ[x]","ℝ→ℝ","λ(c:ℝ). c·(-cos(1)+1/4·π+1)"),
	Case("IntervalFactorBounds","λ(l:ℝ).λ(u:ℝ).λ(c:ℝ).∫dx [l<x<u]·mulR(sin(x),c)·λ[x]","ℝ→ℝ→ℝ→ℝ","λ(l:ℝ). λ(u:ℝ). λ(c:ℝ). [l<u]·(c·(cos(l)-cos(u)))"),
	Case("IntervalFactorEmptyMissing","defined(∫dx [1≤x≤0]·mulR(undefined(ℝ),abs(cos(x)))·λ[x])","𝔹","true"),
	Case("IntervalFactorClosedSingletonMissing","defined(∫dx [0≤x≤0]·mulR(undefined(ℝ),abs(cos(x)))·λ[x])","𝔹","false"),
	Case("IntervalFactorOpenSingletonMissing","defined(∫dx [0<x≤0]·mulR(undefined(ℝ),abs(cos(x)))·λ[x])","𝔹","true"),
	Case("IntervalFactorZeroAreaPartial","λ(h:ℕ→ℝ).∫dx [0≤x≤π]·mulR(h(0),cos(x))·λ[x]","(ℕ→ℝ)→ℝ","λ(h:ℕ→ℝ). 0·h(0)"),
	Case("IntervalFactorActiveMissing","defined(∫dx [0≤x≤1]·mulR(undefined(ℝ),abs(cos(x)))·λ[x])","𝔹","false"),
	Case("IntervalFactorActiveMissingZeroArea","defined(∫dx [-π≤x≤π]·mulR(undefined(ℝ),sin(x))·λ[x])","𝔹","false"),
	Case("IntervalFactorSingular","defined(∫dx [0≤x≤1]·mulR(0,x⁻¹)·λ[x])","𝔹","false"),
	Case("IntervalFactorOpaque","λ(c:ℝ).∫dx [0≤x≤1]·mulR(c,sin(x²))·λ[x]","ℝ→ℝ"),
	Case("IntervalFactorImproper","λ(c:ℝ).∫dx [0≤x]·mulR(c,abs(sin(x)))·λ[x]","ℝ→ℝ"),
	Case("PromotedLiteralGuard","λ(h:ℕ→𝔹).[h(0)]·toℝ(floor(3/2))","(ℕ→𝔹)→ℝ","λ(h:ℕ→𝔹). [h(0)]"),
	Case("PromotedLiteralProduct","λ(h:ℕ→ℝ).mulR(h(0),toℝ(floor(9/2)))","(ℕ→ℝ)→ℝ","λ(h:ℕ→ℝ). 4·h(0)"),
	Case("PromotedLiteralStrict","λ(h:ℕ→𝔹).λ(k:ℕ→ℝ).mulR([h(0)]·toℝ(floor(3/2)),k(0))","(ℕ→𝔹)→(ℕ→ℝ)→ℝ","λ(h:ℕ→𝔹). λ(k:ℕ→ℝ). mulR(k(0),[h(0)])"),
	Case("TrigParameterCosine","λ(a:ℝ).∫dx [0≤x≤1]·cos(a*x)·λ[x]","ℝ→ℝ","λ(a:ℝ). [a≠0]·(a⁻¹·sin(a))+[a=0]"),
	Case("TrigParameterSine","λ(a:ℝ).∫dx [0≤x≤1]·sin(a*x)·λ[x]","ℝ→ℝ","λ(a:ℝ). [a≠0]·(-a⁻¹·cos(a)+a⁻¹)"),
	Case("TrigParameterShift","λ(a:ℝ).∫dx [0≤x≤π]·sin(x+a)·λ[x]","ℝ→ℝ","λ(a:ℝ). 2·cos(a)"),
	Case("TrigParameterNegativeShift","λ(a:ℝ).∫dx [0≤x≤π]·sin(a-x)·λ[x]","ℝ→ℝ","λ(a:ℝ). -2·cos(a)"),
	Case("TrigParameterCompound","λ(a:ℝ).λ(b:ℝ).∫dx [0≤x≤2]·sin(a*(2*x+b))·λ[x]","ℝ→ℝ→ℝ"),
	Case("TrigParameterCosineShift","λ(a:ℝ).λ(b:ℝ).∫dx [0≤x≤2]·cos(b+a*x)·λ[x]","ℝ→ℝ→ℝ"),
	Case("TrigParameterAbsSine","λ(a:ℝ).∫dx [0≤x≤1]·abs(sin(a*x))·λ[x]","ℝ→ℝ"),
	Case("TrigParameterAbsTranslated","λ(b:ℝ).∫dx [0≤x≤π]·abs(sin(x+b))·λ[x]","ℝ→ℝ"),
	Case("TrigParameterPartial","λ(h:ℕ→ℝ).λ(n:ℕ).∫dx [0≤x≤1]·cos(h(n)*x)·λ[x]","(ℕ→ℝ)→ℕ→ℝ"),
	Case("TrigParameterPartialShift","λ(h:ℕ→ℝ).∫dx [0≤x≤π]·sin(x+h(0))·λ[x]","(ℕ→ℝ)→ℝ","λ(h:ℕ→ℝ). cos(h(0))-cos(h(0)+π)"),
	Case("TrigParameterOnBounds","λ(l:ℝ).λ(u:ℝ).λ(a:ℝ).∫dx [l<x≤u]·sin(a*x)·λ[x]","ℝ→ℝ→ℝ→ℝ"),
	Case("TrigParameterZero","∫dx [0≤x≤2]·cos(0*x)·λ[x]","ℝ","2"),
	Case("TrigParameterFree","∫dx [-1≤x≤1]·sin(a*x+b)·λ[x]","ℝ"),
	Case("TrigParameterFactor","λ(c:ℝ).λ(a:ℝ).∫dx [0≤x≤1]·mulR(c,cos(a*x))·λ[x]","ℝ→ℝ→ℝ"),
	Case("TrigParameterUndefined","defined(∫dx [0≤x≤2]·cos(undefined(ℝ)*x)·λ[x])","𝔹","false"),
	Case("TrigParameterUndefinedShift","defined(∫dx [0≤x≤1]·cos(x+undefined(ℝ))·λ[x])","𝔹","false"),
	Case("TrigParameterClosedSingleton","defined(∫dx [0≤x≤0]·cos(undefined(ℝ)*x)·λ[x])","𝔹","false"),
	Case("TrigParameterOpenSingleton","defined(∫dx [0<x≤0]·cos(undefined(ℝ)*x)·λ[x])","𝔹","true"),
	Case("TrigParameterQuadratic","λ(a:ℝ).∫dx [0≤x≤1]·cos(a*x²)·λ[x]","ℝ→ℝ"),
	Case("TrigParameterRay","λ(a:ℝ).∫dx [0≤x]·sin(a*x)·λ[x]","ℝ→ℝ"),
	Case("TrigParameterCancellation","λ(a:ℝ).∫dx [-1≤x≤1]·sin(a*x)·λ[x]","ℝ→ℝ","λ(a:ℝ). (0:ℝ)"),
	Case("TrigIntegralCosinePeriod","∫dx [0≤x≤2*π]·abs(cos(x))·λ[x]","ℝ","4"),
	Case("TrigIntegralSinePeriod","∫dx [0≤x≤2*π]·abs(sin(x))·λ[x]","ℝ","4"),
	Case("TrigIntegralAffinePeriod","∫dx [0≤x≤π]·abs(cos(2*x+1))·λ[x]","ℝ","2"),
	Case("TrigIntegralNegativeSlope","∫dx [0≤x≤π]·abs(sin(1-2*x))·λ[x]","ℝ","2"),
	Case("TrigIntegralFractionalSlope","∫dx [0≤x≤4*π]·abs(cos((x+1)/2))·λ[x]","ℝ","8"),
	Case("TrigIntegralMillion","∫dx [0≤x≤2000000*π]·abs(cos(x))·λ[x]","ℝ","4000000"),
	Case("TrigIntegralSignedSine","∫dx [0≤x≤π]·sin(x)·λ[x]","ℝ","2"),
	Case("TrigIntegralSignedCosine","∫dx [0≤x≤π/2]·cos(x)·λ[x]","ℝ","1"),
	Case("TrigIntegralSignedCancellation","∫dx [-π≤x≤π]·sin(3*x+1)·λ[x]","ℝ","0"),
	Case("TrigIntegralMixed","∫dx [0≤x≤1]·(abs(cos(x))+abs(sin(x)))·λ[x]","ℝ","sin(1)-cos(1)+1"),
	Case("TrigIntegralPartialPeriod","∫dx [0≤x≤2]·abs(cos(x))·λ[x]","ℝ","-sin(2)+2"),
	Case("TrigIntegralPunctured","∫dx [0≤x≤2*π]·abs(cos(x))·[x≠a]·λ[x]","ℝ","4"),
	Case("TrigIntegralFromSquare","∫dx [0≤x≤1]·sqrt(1-sin(x)^2)·λ[x]","ℝ","sin(1)"),
	Case("TrigIntegralSymbolic","λ(l:ℝ).λ(u:ℝ).∫dx [l<x≤u]·abs(cos(x))·λ[x]","ℝ→ℝ→ℝ"),
	Case("TrigIntegralBounds","∫dx [1≤x≤0]·abs(sin(x))·λ[x]","ℝ","0"),
	Case("TrigIntegralMissing","defined(∫dx [0≤x≤undefined(ℝ)]·cos(x)·λ[x])","𝔹"),
	Case("TrigIntegralNonlinear","∫dx [0≤x≤1]·abs(cos(x²))·λ[x]","ℝ"),
	Case("TrigIntegralHalfLine","∫dx [0≤x]·abs(sin(x))·λ[x]","ℝ"),
	Case("TrigIntegralUnknownFrequency","λ(t:ℝ).∫dx [0≤x≤1]·abs(cos(t*x))·λ[x]","ℝ→ℝ"),
	Case("RepeatedIversonAdjacent","λ(p:𝔹).λ(h:ℕ→ℝ).[p]·([p]·h(0))","𝔹→(ℕ→ℝ)→ℝ","λ(p:𝔹). λ(h:ℕ→ℝ). [p]·h(0)"),
	Case("RepeatedIversonBetween","λ(p:𝔹).λ(q:𝔹).λ(h:ℕ→ℝ).[p]·([q]·([p]·h(0)))","𝔹→𝔹→(ℕ→ℝ)→ℝ","λ(p:𝔹). λ(q:𝔹). λ(h:ℕ→ℝ). [p]·([q]·h(0))"),
	Case("RepeatedIversonThreeGuards","λ(p:𝔹).λ(q:𝔹).λ(r:𝔹).λ(h:ℕ→ℝ).[p]·([q]·([r]·([p]·h(0))))","𝔹→𝔹→𝔹→(ℕ→ℝ)→ℝ","λ(p:𝔹). λ(q:𝔹). λ(r:𝔹). λ(h:ℕ→ℝ). [p]·([q]·([r]·h(0)))"),
	Case("RepeatedIversonNatural","λ(p:𝔹).λ(q:𝔹).λ(h:ℕ→ℕ).[p]·([q]·([p]·h(0)))","𝔹→𝔹→(ℕ→ℕ)→ℕ","λ(p:𝔹). λ(q:𝔹). λ(h:ℕ→ℕ). [p]·([q]·h(0))"),
	Case("RepeatedIversonOpaquePredicate","λ(h:ℕ→𝔹).λ(k:ℕ).λ(f:ℕ→ℝ).[h(k)]·([h(k)]·f(k))","(ℕ→𝔹)→ℕ→(ℕ→ℝ)→ℝ","λ(h:ℕ→𝔹). λ(k:ℕ). λ(f:ℕ→ℝ). [h(k)]·f(k)"),
	Case("RepeatedIversonDistinct","λ(p:𝔹).λ(q:𝔹).λ(h:ℕ→ℝ).[p]·([q]·h(0))","𝔹→𝔹→(ℕ→ℝ)→ℝ","λ(p:𝔹). λ(q:𝔹). λ(h:ℕ→ℝ). [p]·([q]·h(0))"),
	Case("RepeatedIversonDifferentOrder","λ(p:𝔹).λ(q:𝔹).λ(h:ℕ→ℝ).[p∨q]·([q∨p]·h(0))","𝔹→𝔹→(ℕ→ℝ)→ℝ","λ(p:𝔹). λ(q:𝔹). λ(h:ℕ→ℝ). [p∨q]·([q∨p]·h(0))"),
	Case("RepeatedIversonMissing","defined([undefined(𝔹)]·([undefined(𝔹)]·(1:ℝ)))","𝔹","false"),
	Case("RepeatedIversonHidden","defined([false]·([undefined(𝔹)]·([false]·undefined(ℝ))))","𝔹","true"),
	Case("RepeatedIversonCoordinate","λ(l:ℝ).λ(u:ℝ).∫dx [l≤x<u]·[x≠a]·λ[sinh(exp(x))]","ℝ→ℝ→ℝ","λ(l:ℝ). λ(u:ℝ). [l<u]·(-sinh(exp(l))+sinh(exp(u)))"),
	Case("CombinedMassJump","∫dx [0≤x≤1]·[x=a]·λ[[0≤x]·1]","ℝ","[a=0]"),
	Case("CombinedMassJumpPeriod","∫dx [0≤x≤2*π]·[x≠0]·λ[[0≤x]·1]","ℝ","0"),
	Case("CombinedMassJumpHit","∫dx [0≤x≤1]·[x=0]·λ[[0≤x]·1]","ℝ","1"),
	Case("CombinedMassZero","massD(weightD(λ(x:ℝ). [x≠a],weightD(λ(x:ℝ). 0,lebesgueD())))","ℝ","0"),
	Case("CombinedMassThree","massD(weightD(λ(x:ℝ). [0≤x≤1],weightD(λ(x:ℝ). (1+x²)⁻¹,weightD(λ(x:ℝ). 2,lebesgueD()))))","ℝ","1/2·π"),
	Case("CombinedMassFour","massD(weightD(λ(x:ℝ). [0≤x≤1],weightD(λ(x:ℝ). (1+x²)⁻¹,weightD(λ(x:ℝ). 2,weightD(λ(x:ℝ). -3,lebesgueD())))))","ℝ","-3/2·π"),
	Case("CombinedMassAfterMask","massD(weightD(λ(x:ℝ). 2,weightD(λ(x:ℝ). (1+x²)⁻¹,weightD(λ(x:ℝ). [0≤x≤1],lebesgueD()))))","ℝ","1/2·π"),
	Case("CombinedMassSignedInterval","massD(weightD(λ(x:ℝ). [a≤x≤b],weightD(λ(x:ℝ). (1+x²)⁻¹,weightD(λ(x:ℝ). -3/2,lebesgueD()))))","ℝ","[a≤b]·(3/2·atan(a)-3/2·atan(b))"),
	Case("CombinedMassWhole","massD(weightD(λ(x:ℝ). (1+x²)⁻¹,weightD(λ(x:ℝ). -3/2,lebesgueD())))","ℝ","-3/2·π"),
	Case("CombinedMassPole","defined(massD(weightD(λ(x:ℝ). 0,weightD(λ(x:ℝ). x⁻¹,lebesgueD()))))","𝔹","false"),
	Case("CombinedMassFalseOuter","defined(massD(weightD(λ(x:ℝ). [2≤x≤1],weightD(λ(x:ℝ). x⁻¹,lebesgueD()))))","𝔹","false"),
	Case("CombinedMassMissingGuard","defined(massD(weightD(λ(x:ℝ). [x≤undefined(ℝ)],weightD(λ(x:ℝ). 0,lebesgueD()))))","𝔹","false"),
	Case("CombinedMassOpaque","λ(h:ℝ→ℝ).massD(weightD(h,weightD(λ(x:ℝ). 0,lebesgueD())))","(ℝ→ℝ)→ℝ"),
	Case("CombinedMassDensity","densityAtD(weightD(λ(x:ℝ). [x≠0],weightD(λ(x:ℝ). 2,lebesgueD())),0)","ℝ","0"),
	Case("CombinedMassOtherBase","massD(weightD(λ(x:ℝ). [x=0],weightD(λ(x:ℝ). 2,δ((0:ℝ)))))","ℝ","2"),
	Case("CoordinatePuncturePeriod","∫dx [0≤x≤2*π]·[x≠a]·λ[sin(x)]","ℝ","4"),
	Case("CoordinatePunctureFront","∫dx [x≠a]·[0≤x≤2*π]·λ[sin(x)]","ℝ","4"),
	Case("CoordinatePunctureClosedPoint","∫dx [0≤x≤2*π]·[x≠1]·λ[sin(x)]","ℝ","4"),
	Case("CoordinatePunctureBetween","∫dx [0≤x]·[x≠a]·[x≤2*π]·λ[sin(x)]","ℝ","4"),
	Case("CoordinatePunctureAffine","∫dx [0≤x≤2*π]·[2*x+a≠0]·λ[sin(x)]","ℝ","4"),
	Case("CoordinatePunctureCrest","∫dx [0≤x≤2]·[x≠1]·λ[sin(x)^2]","ℝ","cos(2)^2+1"),
	Case("CoordinatePunctureSigned","∫dx [0≤x≤2*π]·[x≠a]·(-3/2)·λ[sin(x)]","ℝ","-6"),
	Case("CoordinatePunctureRay","∫dx [x≤0]·[x≠a]·λ[atan(x)]","ℝ","1/2·π"),
	Case("CoordinatePunctureSymbolic","λ(l:ℝ).λ(u:ℝ).∫dx [l≤x<u]·[x≠a]·λ[sinh(exp(x))]","ℝ→ℝ→ℝ"),
	Case("CoordinatePuncturePartial","λ(h:ℝ→ℝ).λ(t:ℝ).∫dx [0≤x≤2*π]·[x≠h(t)]·λ[sin(x)]","(ℝ→ℝ)→ℝ→ℝ"),
	Case("CoordinatePunctureMissing","defined(∫dx [0≤x≤1]·[x≠undefined(ℝ)]·λ[sin(x)])","𝔹","false"),
	Case("CoordinatePunctureEmpty","∫dx [1<x≤0]·[x≠undefined(ℝ)]·λ[sin(x)]","ℝ","0"),
	Case("CoordinatePunctureFirstMissing","defined(∫dx [x≠undefined(ℝ)]·[1<x≤0]·λ[sin(x)])","𝔹","false"),
	Case("CoordinatePuncturePointDensity","densityAtD(Λx. [x≠0]·λ[sin(x)],0)","ℝ","0"),
	Case("CoordinatePunctureJumpHit","∫dx [-1≤x≤1]·λ[[0≤x]·1]","ℝ","1"),
	Case("CoordinatePunctureJumpExcluded","∫dx [-1≤x≤1]·[x≠0]·λ[[0≤x]·1]","ℝ","0"),
	Case("CoordinatePunctureHiddenPole","∫dx [0≤x≤1]·[x≠0]·x⁻¹·λ[sin(x)]","ℝ"),
	Case("CoordinateWeightPeriod","∫dx [0≤x≤2*π]·2·λ[sin(x)]","ℝ","8"),
	Case("CoordinateWeightSigned","∫dx [0≤x≤2*π]·(-3/2)·λ[sin(x)]","ℝ","-6"),
	Case("CoordinateWeightCrest","∫dx [0≤x≤2]·(-3/2)·λ[sin(x)^2]","ℝ","-3/2·cos(2)^2-3/2"),
	Case("CoordinateWeightMonotone","∫dx [0≤x≤1]·(3/4)·λ[exp(x)]","ℝ","3/4·e-3/4"),
	Case("CoordinateWeightTangent","∫dx [0≤x≤π/2]·(-3/2)·λ[tan(sin(x))]","ℝ","-3/2·tan(1)"),
	Case("CoordinateWeightRay","∫dx [x≤1]·(2/3)·λ[atan(x)]","ℝ","1/2·π"),
	Case("CoordinateWeightNatural","∫dx toℝ(maskN(0≤x∧x≤2*π,3))·λ[sin(x)]","ℝ","12"),
	Case("CoordinateWeightInteger","∫dx toℝ(maskZ(0≤x∧x≤2*π,(-3:ℤ)))·λ[sin(x)]","ℝ","-12"),
	Case("CoordinateWeightRational","∫dx toℝ(maskQ(0≤x∧x≤2*π,(3/2:ℚ)))·λ[sin(x)]","ℝ","6"),
	Case("CoordinateWeightMissing","defined(∫dx [0≤x≤undefined(ℝ)]·2·λ[sin(x)])","𝔹","false"),
	Case("CoordinateWeightEmpty","∫dx [2<x≤1]·(-3/2)·λ[sin(x)]","ℝ","0"),
	Case("CoordinateWeightSymbolic","λ(l:ℝ).λ(u:ℝ).∫dx ([l<x]·[x≤u]·(-3/2:ℝ))·λ[sinh(exp(x))]","ℝ→ℝ→ℝ"),
	Case("CoordinateWeightInfinite","∫dx [-π≤x]·2·λ[sin(x)]","ℝ"),
	Case("CoordinateWeightZero","∫dx [0≤x≤1]·0·λ[sin(x)]","ℝ","0"),
	Case("CoordinateIntervalSinhExp","∫dx [0≤x≤1]·λ[sinh(exp(x))]","ℝ","-sinh(1)+sinh(e)"),
	Case("CoordinateIntervalArsinhExp","∫dx [-1≤x≤1]·λ[asinh(exp(2*x-3))]","ℝ","-asinh(exp(-5))+asinh(exp(-1))"),
	Case("CoordinateIntervalDecreasing","λ(l:ℝ).λ(u:ℝ).∫dx [l<x≤u]·λ[atan(exp(-x))]","ℝ→ℝ→ℝ","λ(l:ℝ). λ(u:ℝ). [l<u]·(atan(exp(-l))-atan(exp(-u)))"),
	Case("CoordinateIntervalOdd","λ(u:ℝ).∫dx [0≤x≤u]·λ[atan(x)^3]","ℝ→ℝ","λ(u:ℝ). [0≤u]·atan(u)^3"),
	Case("CoordinateIntervalSum","∫dx [0≤x≤1]·λ[sinh(x)+atan(x)]","ℝ","sinh(1)+1/4·π"),
	Case("CoordinateIntervalSumDown","∫dx [0≤x≤1]·λ[atan(-x)+exp(-x)]","ℝ","-exp(-1)+1/4·π+1"),
	Case("CoordinateIntervalTranslated","∫dx [0≤x≤1]·λ[2+sinh(exp(x))]","ℝ","-sinh(1)+sinh(e)"),
	Case("CoordinateIntervalStrict","∫dx [x<1∧0<x]·λ[sinh(exp(x))]","ℝ","-sinh(1)+sinh(e)"),
	Case("CoordinateIntervalReverse","∫dx [1≤x<0]·λ[atan(exp(-x))]","ℝ","0"),
	Case("CoordinateIntervalEqual","∫dx [1≤x≤1]·λ[sinh(exp(x))]","ℝ","0"),
	Case("CoordinateIntervalPartial","λ(h:ℝ→ℝ).λ(t:ℝ).∫dx [0<x≤h(t)]·λ[sinh(exp(x))]","(ℝ→ℝ)→ℝ→ℝ","λ(h:ℝ→ℝ). λ(t:ℝ). [0<h(t)]·(-sinh(1)+sinh(exp(h(t))))"),
	Case("CoordinateIntervalMissing","defined(∫dx [undefined(ℝ)<x<1]·λ[sinh(exp(x))])","𝔹","false"),
	Case("CoordinateIntervalTurning","∫dx [-1≤x≤1]·λ[exp(sin(x))]","ℝ"),
	Case("CoordinateIntervalOpposite","∫dx [-2≤x≤2]·λ[exp(x)+exp(-x)]","ℝ"),
	Case("CoordinateIntervalJump","∫dx [-1≤x≤1]·λ[[0≤x]·1]","ℝ","1"),
	Case("CauchyRayLower","∫dx [1≤x]·(1+x²)⁻¹·λ[x]","ℝ","1/4·π"),
	Case("CauchyRayUpper","∫dx [x<1]·(1+x²)⁻¹·λ[x]","ℝ","3/4·π"),
	Case("CauchyRayLowerNegative","∫dx [-1<x]·(-1-x²)⁻¹·λ[x]","ℝ","-3/4·π"),
	Case("CauchyRayUpperNegative","∫dx [x≤-1]·(-1-x²)⁻¹·λ[x]","ℝ","-1/4·π"),
	Case("CauchyRayUpperZero","∫dx [x≤0]·λ[atan(x)]","ℝ","1/2·π"),
	Case("CauchyRayTranslate","∫dx [3/2<x]·(1+(2*x-3)^2)⁻¹·λ[x]","ℝ","1/4·π"),
	Case("CauchyRayScaledAtan","∫dx [x≤3/2]·λ[atan(2*x-3)]","ℝ","1/2·π"),
	Case("CauchyRaySymbolic","λ(u:ℝ).∫dx [x≤u]·(1+x²)⁻¹·λ[x]","ℝ→ℝ","λ(u:ℝ). atan(u)+1/2·π"),
	Case("CauchyRayNormalized","λ(u:ℝ).∫dx [x≤u]·π⁻¹*(1+x²)⁻¹·λ[x]","ℝ→ℝ","λ(u:ℝ). (atan(u)+1/2·π)·π⁻¹"),
	Case("CauchyRayPartialFactor","λ(h:ℝ→ℝ).λ(t:ℝ).∫dx [1<x]·(h(t)*(1+x²)⁻¹)·λ[x]","(ℝ→ℝ)→ℝ→ℝ","λ(h:ℝ→ℝ). λ(t:ℝ). h(t)·(1/4)·π"),
	Case("CauchyRayBoth","λ(z:ℝ).(∫dx [x<z]·(1+x²)⁻¹·λ[x])+(∫dx [z≤x]·(1+x²)⁻¹·λ[x])","ℝ→ℝ","λ(z:ℝ). π"),
	Case("CauchyRayMissing","defined(∫dx [undefined(ℝ)<x]·(1+x²)⁻¹·λ[x])","𝔹","false"),
	Case("CauchyRayPole","∫dx [2<x]·(x²-2)⁻¹·λ[x]","ℝ"),
	Case("CauchyWindowUnit","∫dx [-1≤x≤1]·(1+x²)⁻¹·λ[x]","ℝ","1/2·π"),
	Case("CauchyWindowAtan","∫dx [-1≤x≤1]·λ[atan(x)]","ℝ","1/2·π"),
	Case("CauchyWindowAtanScaled","∫dx [1<x<2]·λ[atan(2*x-3)]","ℝ","1/2·π"),
	Case("CauchyWindowShift","∫dx [1≤x≤2]·(1+(2*x-3)^2)⁻¹·λ[x]","ℝ","1/4·π"),
	Case("CauchyWindowNegative","∫dx [0≤x≤1]·(-1-x²)⁻¹·λ[x]","ℝ","-1/4·π"),
	Case("CauchyWindowRational","∫dx [0<x<1/2]·(x²+1/4)⁻¹·λ[x]","ℝ","1/2·π"),
	Case("CauchyWindowUnknown","λ(l:ℝ).λ(u:ℝ).∫dx [l<x≤u]·(1+x²)⁻¹·λ[x]","ℝ→ℝ→ℝ","λ(l:ℝ). λ(u:ℝ). [l<u]·(-atan(l)+atan(u))"),
	Case("CauchyWindowReverse","∫dx [2≤x≤1]·(1+x²)⁻¹·λ[x]","ℝ","0"),
	Case("CauchyWindowSingleton","∫dx [1≤x≤1]·(1+x²)⁻¹·λ[x]","ℝ","0"),
	Case("CauchyWindowMean","∫dx [0≤x≤1]·(1+(1+x²)⁻¹)·λ[x]","ℝ","1/4·π+1"),
	Case("CauchyWindowFactor","λ(h:ℝ→ℝ).λ(t:ℝ).∫dx [-1<x<1]·(h(t)*(1+x²)⁻¹)·λ[x]","(ℝ→ℝ)→ℝ→ℝ","λ(h:ℝ→ℝ). λ(t:ℝ). h(t)·(1/2)·π"),
	Case("CauchyWindowZeroMask","∫dx [1<x<0]·undefined(ℝ)*(1+x²)⁻¹·λ[x]","ℝ","0"),
	Case("CauchyWindowMissing","defined(∫dx [undefined(ℝ)<x<1]·(1+x²)⁻¹·λ[x])","𝔹","false"),
	Case("CauchyWindowIrrational","∫dx [0≤x≤1]·(2*x²+2*x+3)⁻¹·λ[x]","ℝ","-1/5·sqrt(5)·atan(1/5·sqrt(5))+1/5·sqrt(5)·atan(3/5·sqrt(5))"),
	Case("CauchyWindowPole","∫dx [2<x<3]·(x²-2)⁻¹·λ[x]","ℝ"),
	Case("CauchyScaledAtan","∫dx λ[atan(2*x-3)]","ℝ","π"),
	Case("CauchyScaleNormal","∫dx (π⁻¹)·(1+x²)⁻¹·λ[x]","ℝ","1"),
	Case("CauchyScaleQuotient","∫dx 1/(π*(1+x²))·λ[x]","ℝ","1"),
	Case("CauchyScaleLeft","λ(a:ℝ).∫dx a*(1+x²)⁻¹·λ[x]","ℝ→ℝ","λ(a:ℝ). a·π"),
	Case("CauchyScaleRight","λ(a:ℝ).∫dx (1+x²)⁻¹*a·λ[x]","ℝ→ℝ","λ(a:ℝ). a·π"),
	Case("CauchyScaleSigned","λ(a:ℝ).∫dx a*(-2*x²-2*x-3)⁻¹·λ[x]","ℝ→ℝ","λ(a:ℝ). -a·(1/5)·sqrt(5)·π"),
	Case("CauchyScalePartial","λ(a:ℝ).∫dx a⁻¹*(1+x²)⁻¹·λ[x]","ℝ→ℝ","λ(a:ℝ). a⁻¹·π"),
	Case("CauchyScaleProbe","λ(h:ℝ→ℝ).λ(t:ℝ).∫dx h(t)*(1+x²)⁻¹·λ[x]","(ℝ→ℝ)→ℝ→ℝ","λ(h:ℝ→ℝ). λ(t:ℝ). h(t)·π"),
	Case("CauchyScaleZero","∫dx 0*(1+x²)⁻¹·λ[x]","ℝ","0"),
	Case("CauchyScalePole","λ(a:ℝ).∫dx a*(x²-1)⁻¹·λ[x]","ℝ→ℝ"),
	Case("CauchyScaleInner","λ(a:ℝ).massD(weightD(λ(x:ℝ).a,weightD(λ(x:ℝ).(1+x²)⁻¹,lebesgueD())))","ℝ→ℝ","λ(a:ℝ). a·π"),
	Case("CauchyScaleOuter","λ(a:ℝ).massD(weightD(λ(x:ℝ).(1+x²)⁻¹,weightD(λ(x:ℝ).a,lebesgueD())))","ℝ→ℝ","λ(a:ℝ). a·π"),
	Case("CauchyWhole","∫dx (1+x²)⁻¹·λ[x]","ℝ","π"),
	Case("CauchyScaledAxis","∫dx (1+4*x²)⁻¹·λ[x]","ℝ","1/2·π"),
	Case("CauchyTranslated","∫dx (1+(2*x-3)^2)⁻¹·λ[x]","ℝ","1/2·π"),
	Case("CauchyIrrationalWidth","∫dx (2*x²+2*x+3)⁻¹·λ[x]","ℝ","1/5·sqrt(5)·π"),
	Case("CauchyNegative","∫dx (-2*x²-2*x-3)⁻¹·λ[x]","ℝ","-1/5·sqrt(5)·π"),
	Case("CauchyRational","∫dx ((x-1)^2+1/4)⁻¹·λ[x]","ℝ","2·π"),
	Case("CauchyAtanWhole","∫dx λ[atan(x)]","ℝ","π"),
	Case("CauchyGuard","λ(p:𝔹).∫dx [p]·(1+x²)⁻¹·λ[x]","𝔹→ℝ","λ(p:𝔹). [p]·π"),
	Case("CauchyPole","∫dx (x²-1)⁻¹·λ[x]","ℝ"),
	Case("CauchyTouch","∫dx (1-2*x+x²)⁻¹·λ[x]","ℝ"),
	Case("CauchyQuartic","∫dx (1+x^4)⁻¹·λ[x]","ℝ"),
	Case("CauchyAffine","∫dx (1+x)⁻¹·λ[x]","ℝ"),
	Case("CauchyMeasure","Λx. (1+x²)⁻¹·λ[x]","Distribution(ℝ)","Λ(x:ℝ). ((x^2+1)⁻¹)·λ[x]"),
	Case("TurningWholeSquare","∫dx λ[atan(x)^2]","ℝ","1/2·π^2"),
	Case("TurningWholeFourth","∫dx λ[tanh(x)^4]","ℝ","2"),
	Case("TurningWholeCosh","∫dx λ[cosh(atan(x))]","ℝ","cosh(-1/2·π)+cosh(1/2·π)-2"),
	Case("TurningWholeReflected","∫dx λ[cosh(tanh(-2*x))]","ℝ","2·cosh(1)-2"),
	Case("TurningWholeShift","∫dx λ[(tanh(x)+1)^2]","ℝ","4"),
	Case("TurningWholeOffCentre","∫dx λ[(tanh(x)+2)^4]","ℝ","80"),
	Case("TurningWholeNonnegative","∫dx λ[atan(exp(x))^2]","ℝ","1/4·π^2"),
	Case("TurningRayCDF","λ(u:ℝ). ∫dx [x≤u]·λ[atan(x)^2]","ℝ→ℝ","λ(u:ℝ). atan(u)·atan(abs(u))+1/4·π^2"),
	Case("TurningRayRight","λ(l:ℝ). ∫dx [l<x]·λ[tanh(x)^4]","ℝ→ℝ","λ(l:ℝ). -tanh(abs(l))^3·tanh(l)+1"),
	Case("TurningRayReverse","∫dx [x≤0]·λ[tanh(-3*x)^2]","ℝ","1"),
	Case("TurningRayCosh","∫dx [0≤x]·λ[cosh(atan(x))]","ℝ","cosh(1/2·π)-1"),
	Case("TurningRayCoshCross","∫dx [x≤1]·λ[cosh(tanh(x))]","ℝ","[tanh(1)<0]·(-cosh(tanh(1))+1)+[0≤tanh(1)]·(cosh(tanh(1))-1)+cosh(1)-1"),
	Case("TurningRayDecay","∫dx [x≤0]·λ[cosh(exp(x))]","ℝ","cosh(1)-1"),
	Case("TurningRayPartial","λ(u:ℝ). ∫dx [x≤u⁻¹]·λ[tanh(x)^2]","ℝ→ℝ","λ(u:ℝ). (guard(u≠0,tanh(u⁻¹)·tanh(abs(u)⁻¹)))+1"),
	Case("TurningRayMissing","∫dx [x<undefined(ℝ)]·λ[tanh(x)^2]","ℝ","undefined(ℝ)"),
	Case("TurningRayHigher","λ(h:ℕ→ℝ). λ(n:ℕ). ∫dx [h(n)≤x]·λ[tanh(x)^2]","(ℕ→ℝ)→ℕ→ℝ","λ(h:ℕ→ℝ). λ(n:ℕ). -(guard((n∈domain(h)),abs(tanh(h(n)))·tanh(h(n))))+1"),
	Case("TurningControlOpaque","λ(h:ℝ→ℝ). ∫dx λ[cosh(h(x))]","(ℝ→ℝ)→ℝ","λ(h:ℝ→ℝ). ∫dx λ[(cosh(h(x)))]"),
	Case("TurningControlInfinite","∫dx λ[x^2]","ℝ","∫dx (2·abs(x))·λ[x]"),
	Case("TurningControlOscillating","∫dx λ[cosh(sin(x))]","ℝ","∫dx (abs(cos(x))·sinh(abs(sin(x))))·λ[x]"),
	Case("TurningControlOneEnd","∫dx λ[cosh(exp(x))]","ℝ","∫dx (exp(x)·sinh(exp(x)))·λ[x]"),
	Case("TanhCoordinateMeasure","Λx. λ[tanh(x)]","Distribution(ℝ)","Λ(x:ℝ). ((cosh(x)^2)⁻¹)·λ[x]"),
	Case("TanhCoordinateSmooth","Λx. λ[tanh(x^2+1)]","Distribution(ℝ)","Λ(x:ℝ). (2·(cosh(x^2+1)^2)⁻¹·abs(x))·λ[x]"),
	Case("TanhCoordinatePoint","densityAtD(Λx.λ[tanh(2*x)],0)","ℝ","2"),
	Case("TanhCoordinateNestedPoint","densityAtD(Λx.λ[tanh(atan(3*x))],0)","ℝ","3"),
	Case("TanhCoordinateCDF","λ(u:ℝ).∫dx [x≤u]·λ[tanh(x)]","ℝ→ℝ","λ(u:ℝ). tanh(u)+1"),
	Case("TanhCoordinateSurvival","λ(l:ℝ).∫dx [l<x]·λ[tanh(-x)]","ℝ→ℝ","λ(l:ℝ). -tanh(l)+1"),
	Case("TanhCoordinateWhole","∫dx λ[tanh(3*x+2)]","ℝ","2"),
	Case("TanhCoordinateNested","∫dx λ[tanh(atan(x))]","ℝ","-tanh(-1/2·π)+tanh(1/2·π)"),
	Case("TanhCoordinateWindow","∫dx [-1≤x≤1]·λ[tanh(-2*x)]","ℝ","-tanh(-2)+tanh(2)"),
	Case("TanhCoordinateSquareWindow","∫dx [-1≤x≤1]·λ[tanh(x)^2]","ℝ","2·tanh(1)^2"),
	Case("TanhCoordinateCorner","densityAtD(Λx.λ[tanh(abs(x))],0)","ℝ","undefined(ℝ)"),
	Case("TanhCoordinateBesideCorner","densityAtD(Λx.λ[tanh(abs(x))],-1)","ℝ","(cosh(1)^2)⁻¹"),
	Case("TanhCoordinateJump","∫dx λ[tanh([0≤x])]","ℝ","tanh(1)"),
	Case("TanhCoordinateJumpPoint","densityAtD(Λx.λ[tanh([0≤x])],0)","ℝ","undefined(ℝ)"),
	Case("TanhCoordinateJumpAway","densityAtD(Λx.λ[tanh([0≤x])],1)","ℝ","0"),
	Case("TanhCoordinateRemovable","∫dx λ[tanh([x=0])]","ℝ","∫dx λ[([x=0]·tanh(1))]"),
	Case("TanhCoordinateHole","defined(densityAtD(Λx.λ[tanh(x)],undefined(ℝ)))","𝔹","false"),
	Case("TanhCoordinateUnsupported","λ(h:ℝ→ℝ).∫dx λ[tanh(h(x))]","(ℝ→ℝ)→ℝ","λ(h:ℝ→ℝ). ∫dx λ[(tanh(h(x)))]"),
	Case("TanhCoordinatePole","∫dx λ[tanh(x⁻¹)]","ℝ","∫dx λ[(tanh(x⁻¹))]"),
	Case("AtanMeasure","Λx. λ[atan(x)]","Distribution(ℝ)","Λ(x:ℝ). ((x^2+1)⁻¹)·λ[x]"),
	Case("AtanPoint","densityAtD(Λx. λ[atan(2*x+1)],0)","ℝ","1"),
	Case("AtanAbs","densityAtD(Λx. λ[atan(abs(x))],1)","ℝ","1/2"),
	Case("AtanCorner","densityAtD(Λx. λ[atan(abs(x))],0)","ℝ","undefined(ℝ)"),
	Case("AtanAtom","∫dx λ[atan([0≤x]·1)]","ℝ","1/4·π"),
	Case("AtanJump","densityAtD(Λx. λ[atan(x+[0≤x]·1)],0)","ℝ","undefined(ℝ)"),
	Case("AtanLeft","densityAtD(Λx. λ[atan(x+[0≤x]·1)],-1)","ℝ","1/2"),
	Case("AtanRight","densityAtD(Λx. λ[atan(x+[0≤x]·1)],1)","ℝ","1/5"),
	Case("AtanWindow","densityAtD(Λx. λ[atan(abs(x)) | u. u<0],0)","ℝ","0"),
	Case("AtanNested","densityAtD(Λx. λ[atan(sin(x)+x)],0)","ℝ","2"),
	Case("AtanNestedDown","densityAtD(Λx. λ[atan(exp(-x))],0)","ℝ","1/2"),
	Case("AtanAsinh","densityAtD(Λx. λ[asinh(atan(-x))],0)","ℝ","1"),
	Case("AtanComposite","densityAtD(Λx. λ[atan(exp(-x))+2*x],0)","ℝ","3/2"),
	Case("ChangedCoordinateArsinh","densityAtD(Λx. λ[asinh(abs(x))],3/4)","ℝ","4/5"),
	Case("ChangedCoordinateMany","densityAtD(Λx. λ[log(1+abs(x-1)+abs(x+1))],2)","ℝ","2/5"),
	Case("ChangedCoordinateIverson","densityAtD(Λx. λ[exp([0<x]·x)],-1)","ℝ","0"),
	Case("ChangedCoordinateInactive","densityAtD(Λx. λ[exp(abs(x)) | u. u<1],0)","ℝ","0"),
	Case("ChangedCoordinateActive","densityAtD(Λx. λ[exp(abs(x)) | u. 1≤u],0)","ℝ","undefined(ℝ)"),
	Case("ChangedCoordinatePredicate","λ(k:ℝ→𝔹). Λx. λ[log(1+abs(x)) | u. k(u)]","(ℝ→𝔹)→Distribution(ℝ)"),
	Case("UnchangedCoordinateLogZero","densityAtD(Λx. λ[log(abs(x))],0)","ℝ"),
	Case("NegativeCoordinateQuadratic","densityAtD(Λx. λ[(-x^2+x-1)⁻¹],0)","ℝ","1"),
	Case("NegativeCoordinateStationary","densityAtD(Λx. λ[(-x^2+x-1)⁻¹],1/2)","ℝ","0"),
	Case("NegativeCoordinateProduct","densityAtD(Λx. λ[(-exp(x)*cosh(x))⁻¹],0)","ℝ","1"),
	Case("NegativeCoordinatePower","densityAtD(Λx. λ[((-x^2+x-1)^3)⁻¹],0)","ℝ","3"),
	Case("NegativeCoordinateNested","densityAtD(Λx. λ[((-x^2+x-1)⁻¹)⁻¹],0)","ℝ","1"),
	Case("NegativeCoordinateRestricted","densityAtD(Λx. λ[(-x^2+x-1)⁻¹ | t. t≤-1],0)","ℝ","1"),
	Case("CoordinateReciprocalPole","Λx. λ[(-x^2+2*x-1)⁻¹]","Distribution(ℝ)"),
	Case("CoordinateNegativeLog","Λx. λ[log(-x^2+x-1)]","Distribution(ℝ)"),
	Case("CoordinateQueryMissing","densityAtD(Λx. λ[log(1+x²)],undefined(ℝ))","ℝ","undefined(ℝ)"),
	Case("CoordinateQueryMissingGuard","densityAtD(Λx. λ[sqrt(9+16*x²) | u. (1/(u-5))<0],1)","ℝ","undefined(ℝ)"),
	Case("CoordinateLogPole","Λx. λ[log(x²)]","Distribution(ℝ)"),
	Case("CoordinatePartialSqrt","Λy. λ[sqrt(y)]","Distribution(ℝ)","Λ(y:ℝ). λ[(sqrt(y))]"),
	Case("CoordinatePartialLog","Λy. λ[log(y)]","Distribution(ℝ)","Λ(y:ℝ). λ[(log(y))]"),
	Case("RestrictedSmoothMass","∫dy λ[2*y+1 | x. 0<x<1]","ℝ","1"),
	Case("RestrictedSmoothSquare","densityAtD(Λy. λ[y² | x. x≤1],-1)","ℝ","2"),
	Case("RestrictedCornerOff","densityAtD(Λy. λ[abs(y) | x. 0<x],0)","ℝ","0"),
	Case("RestrictedCornerOn","densityAtD(Λy. λ[abs(y) | x. 0≤x],0)","ℝ","undefined(ℝ)"),
	Case("RestrictedCornerMass","∫dy λ[abs(y) | x. 0<x<1]","ℝ","2"),
	Case("RestrictedCornerPredicate","λ(p:ℝ→𝔹). Λy. λ[abs(y-1) | x. p(x)]","(ℝ→𝔹)→Distribution(ℝ)"),
	Case("RestrictedCornerWithJump","densityAtD(Λy. λ[abs(y-1)+2*[2≤y] | x. 0<x<2],1)","ℝ","0"),
	Case("RestrictedCornerJumpAtom","densityAtD(Λy. λ[abs(y-1)+2*[2≤y] | x. 0<x<2],2)","ℝ","undefined(ℝ)"),
	Case("RestrictedJumpWindow","∫dy λ[2*[0≤y] | x. 0<x<1]","ℝ","1"),
	Case("RestrictedJumpDescending","∫dy λ[2*[y<0] | x. 1/2≤x≤3/2]","ℝ","1"),
	Case("RestrictedJumpDisjoint","∫dy λ[2*[0≤y] | x. 2<x]","ℝ","0"),
	Case("RestrictedJumpEndpoint","∫dy λ[2*[0≤y] | x. x=2]","ℝ","0"),
	Case("RestrictedJumpTwo","∫dy λ[2*[0≤y]+[1≤y] | x. 1<x<5/2]","ℝ","3/2"),
	Case("RestrictedJumpDensity","densityAtD(Λy. λ[2*[0≤y] | x. 0<x<1],0)","ℝ","undefined(ℝ)"),
	Case("RestrictedJumpPartialProbe","∫dy y⁻¹·λ[2*[0≤y] | x. 0<x<1]","ℝ","undefined(ℝ)"),
	Case("RestrictedJumpSlope","densityAtD(Λy. λ[y+2*[0≤y] | x. 1<x<3],1/2)","ℝ","1"),
	Case("JumpPartialRestriction","∫dy λ[2*[0≤y] | x. x⁻¹<1]","ℝ","undefined(ℝ)"),
	Case("JumpOutputWindow","∫dy [0<y<1]·λ[2*[0≤y]]","ℝ","0"),
	Case("SheetPartPairing","λ(p:ℝ→𝔹). λ(t:ℝ→ℝ). ∫dy t(y)·λ[-sqrt(y),sqrt(y) | x. p(x)]","(ℝ→𝔹)→(ℝ→ℝ)→ℝ"),
	Case("SheetPartCritical","∫dy y⁻¹·λ[-sqrt(y),sqrt(y) | x. 0<x]","ℝ","undefined(ℝ)"),
	Case("SheetPartDensityPositive","densityAtD(Λy. λ[-sqrt(y),sqrt(y) | x. 0<x],4)","ℝ","1/4"),
	Case("SheetPartDensityExcluded","densityAtD(Λy. λ[-sqrt(y),sqrt(y) | x. 0<x],0)","ℝ","0"),
	Case("SheetPartDensityCritical","densityAtD(Λy. λ[-sqrt(y),sqrt(y) | x. x≤0],0)","ℝ","undefined(ℝ)"),
	Case("SheetPartMass","∫dy λ[-sqrt(y),sqrt(y) | x. 0<x<1]","ℝ","1"),
	Case("CoverAffineSum","Λy. λ[3-2*y]+λ[y+1]","Distribution(ℝ)"),
	Case("CoverPartSum","Λy. λ[-sqrt(y),sqrt(y) | x. x≤0] + λ[-sqrt(y),sqrt(y) | x. 0<x]","Distribution(ℝ)"),
	Case("CoverPartCapture","λ(a:ℝ). Λy. λ[y+a,y-a | x. a<x]","ℝ→Distribution(ℝ)"),
	Case("CoverPartMissing","inversePartD(undefined(ℝ→𝔹),(λ(y:ℝ).y,))","Distribution(ℝ)"),
	Case("CoverShadow","λ(a:ℝ).Λy. λ[a-y,a+y,a]","ℝ→Distribution(ℝ)"),
	Case("ChartComposition","Λy. ∫dx λ[±1/2·sqrt(x)]·δ(x)[y]","Distribution(ℝ)"),
	Case("BandAtEdge","densityAtD(Λy. [y≤1]·λ[1/2-1/2·sqrt(y), 1/2+1/2·sqrt(y)],1)","ℝ","1/2"),
	Case("BandAtCritical","densityAtD(Λy. [y≤1]·λ[1/2-1/2·sqrt(y), 1/2+1/2·sqrt(y)],0)","ℝ","undefined(ℝ)"),
	Case("BandAbove","densityAtD(Λy. [y≤1]·λ[1/2-1/2·sqrt(y), 1/2+1/2·sqrt(y)],2)","ℝ","0"),
	Case("BandOutsideImage","densityAtD(Λy. [y≤1]·λ[1/2-1/2·sqrt(y), 1/2+1/2·sqrt(y)],-1)","ℝ","0"),
	Case("BandMissing","densityAtD(Λy. [y≤1]·λ[1/2-1/2·sqrt(y), 1/2+1/2·sqrt(y)],undefined(ℝ))","ℝ","undefined(ℝ)"),
	Case("BandInside","densityAtD(Λy. ∫dx [0≤x≤1]·λ[x]·δ((1-2*x)^2)[y],1/4)","ℝ","1"),
	Case("BandTotalMass","∫dy [y≤1]·λ[1/2-1/2·sqrt(y), 1/2+1/2·sqrt(y)]","ℝ","1"),
	Case("ChartCaptured","λ(y:ℝ). Λz. λ[y ± 1/2·sqrt(z)]","ℝ→Distribution(ℝ)"),
	Case("PartialChart","radiusImageD(3,undefined(ℝ→ℝ))","Distribution(ℝ)"),
	Case("RadiusPositive","densityAtD(radiusImageD(1/2,λ(y:ℝ). 1/2·sqrt(y)),4)","ℝ","1/4"),
	Case("RadiusCritical","densityAtD(radiusImageD(3,λ(y:ℝ). sqrt(y)·3),0)","ℝ","undefined(ℝ)"),
	Case("RadiusEmpty","densityAtD(radiusImageD(0,λ(y:ℝ). sqrt(y)),-1)","ℝ","0"),
	Case("RadiusGuarded","densityAtD(radiusImageD(0,λ(y:{y:ℝ | 0≤y}). sqrt(y)),4)","ℝ","1/2"),
	Case("RadiusMissing","densityAtD(radiusImageD(0,λ(y:ℝ). sqrt(y)),undefined(ℝ))","ℝ","undefined(ℝ)"),
	Case("RadiusSublevel","massD(weightD(λ(y:ℝ).[y≤4],Λz. ∫dx λ[x]·δ((1-2*x)^2)[z]))","ℝ","2"),
	Case("RadiusSublevelGap","∫dy [y≤-1]·(radiusImageD(3,λ(y:ℝ).3*sqrt(y)))[y]","ℝ","0"),
	Case("RadiusSublevelCritical","∫dy [y≤0]·(radiusImageD(3,λ(y:ℝ).3*sqrt(y)))[y]","ℝ","0"),
	Case("RadiusSublevelShifted","∫dy [y≤4]·(radiusImageD(3,λ(y:ℝ).3*sqrt(y)))[y]","ℝ","12"),
	Case("RadiusSublevelMissing","∫dy [y≤undefined(ℝ)]·(radiusImageD(1/2,λ(y:ℝ).1/2*sqrt(y)))[y]","ℝ","undefined(ℝ)"),
	Case("RadiusSublevelSymbolic","λ(t:ℝ).∫dy [y≤t]·(radiusImageD(1/2,λ(y:ℝ).1/2*sqrt(y)))[y]","ℝ→ℝ","λ(t:ℝ). [0≤t]·sqrt(t)"),
	Case("BareCriticalPoint","densityAtD(Λy. ∫dx λ[x]·δ((1-2*x)^2)[y],0)","ℝ","undefined(ℝ)"),
	Case("BareCriticalNegative","densityAtD(Λy. ∫dx λ[x]·δ((1-2*x)^2)[y],-1)","ℝ","0"),
	Case("BareCriticalPositive","densityAtD(Λy. ∫dx λ[x]·δ((1-2*x)^2)[y],4)","ℝ","1/4"),
	Case("QuadraticChartRaised","Λy.∫dx λ[x]·δ(x^2+1)[y]","Distribution(ℝ)","Λ(y:ℝ). λ[-sqrt(y-1), sqrt(y-1)]"),
	Case("QuadraticChartShifted","Λy.∫dx λ[x]·δ(x^2+x)[y]","Distribution(ℝ)","Λ(y:ℝ). λ[-sqrt(y+1/4)-1/2, sqrt(y+1/4)-1/2]"),
	Case("QuadraticChartDown","Λy.∫dx λ[x]·δ(3-x^2)[y]","Distribution(ℝ)","Λ(y:ℝ). λ[-sqrt(-y+3), sqrt(-y+3)]"),
	Case("QuadraticChartNonsquare","Λy.∫dx λ[x]·δ(2*x^2)[y]","Distribution(ℝ)","Λ(y:ℝ). λ[-sqrt(y·(1/2)), sqrt(y·(1/2))]"),
	Case("QuadraticChartFraction","Λy.∫dx λ[x]·δ((3/2)*x^2-2*x+5)[y]","Distribution(ℝ)","Λ(y:ℝ). λ[-sqrt(y·(2/3)-26/9)+2/3, sqrt(y·(2/3)-26/9)+2/3]"),
	Case("QuadraticChartLinearTerm","Λy.∫dx λ[x]·δ(-3*x^2+x+1)[y]","Distribution(ℝ)","Λ(y:ℝ). λ[-sqrt(-y·(1/3)+13/36)+1/6, sqrt(-y·(1/3)+13/36)+1/6]"),
	Case("QuadraticChartHorizontal","Λy.∫dx λ[x]·δ((x-2)^2+1)[y]","Distribution(ℝ)","Λ(y:ℝ). λ[-sqrt(y-1)+2, sqrt(y-1)+2]"),
	Case("QuadraticChartExpanded","Λy.∫dx λ[x]·δ(x*x+4*x+3)[y]","Distribution(ℝ)","Λ(y:ℝ). λ[-sqrt(y+1)-2, sqrt(y+1)-2]"),
	Case("QuadraticChartCancelFourth","Λy.∫dx λ[x]·δ(x^4+x^2-x^4+2)[y]","Distribution(ℝ)","Λ(y:ℝ). λ[-sqrt(y-2), sqrt(y-2)]"),
	Case("QuadraticChartQuartic","Λy.∫dx λ[x]·δ(x^4+1)[y]","Distribution(ℝ)","Λ(y:ℝ). ∫dx λ[x]·δ(x^4+1)[y]"),
	Case("QuadraticChartPole","Λy.∫dx λ[x]·δ(x^2+x/x)[y]","Distribution(ℝ)","Λ(x:ℝ). (∫(x1:ℝ). (δ(x1^2+x1·x1⁻¹)[x])·(λ[x1]))"),
	Case("QuadraticChartCubic","Λy.∫dx λ[x]·δ(x^3+x)[y]","Distribution(ℝ)","Λ(y:ℝ). ∫dx λ[x]·δ(x^3+x)[y]"),
	Case("QuadraticChartSymbolic","Λy.∫dx λ[x]·δ(x^2+a)[y]","Distribution(ℝ)","Λ(y:ℝ). ∫dx λ[x]·δ(x^2+a)[y]"),
	Case("QuadraticSheetHole","Λy. λ[guard(1<y,-sqrt(y-1)),sqrt(y-1)]","Distribution(ℝ)","Λ(y:ℝ). λ[guard(1<y,-sqrt(y-1)), sqrt(y-1)]"),
	Case("QuadraticSheetCut","Λy. λ[guard(2≤y,-sqrt(y-1)),sqrt(y-1)]","Distribution(ℝ)","Λ(y:ℝ). λ[guard(2≤y,-sqrt(y-1)), sqrt(y-1)]"),
	Case("QuadraticSheetDomain","Λy. λ[guard(1≤y,-sqrt(y-1)),guard(1≤y,sqrt(y-1))]","Distribution(ℝ)","Λ(y:ℝ). λ[-sqrt(y-1), sqrt(y-1)]"),
	Case("QuadraticSheetMissing","Λy. λ[guard(undefined(𝔹),-sqrt(y-1)),sqrt(y-1)]","Distribution(ℝ)","Λ(y:ℝ). λ[undefined(ℝ), sqrt(y-1)]"),
	Case("QuadraticSheetThree","Λy. λ[guard(1≤y,-sqrt(y-1)),sqrt(y-1),guard(0<y,1/y)]","Distribution(ℝ)","Λ(y:ℝ). λ[-sqrt(y-1), sqrt(y-1), guard(0<y,y⁻¹)]"),
	Case("QuadraticDensityRaised","λ(y:ℝ).densityAtD(Λy.∫dx λ[x]·δ(x^2+1)[y],y)","ℝ→ℝ","λ(y:{y:ℝ | y≠1}). [1≤y]·sqrt(y-1)⁻¹"),
	Case("QuadraticDensityVertex","densityAtD(Λy.∫dx λ[x]·δ(x^2+1)[y],1)","ℝ","undefined(ℝ)"),
	Case("QuadraticDensityBelow","densityAtD(Λy.∫dx λ[x]·δ(x^2+1)[y],0)","ℝ","0"),
	Case("QuadraticDensityAbove","densityAtD(Λy.∫dx λ[x]·δ(x^2+1)[y],5)","ℝ","1/2"),
	Case("QuadraticDensityDownTop","densityAtD(Λy.∫dx λ[x]·δ(3-x^2)[y],3)","ℝ","undefined(ℝ)"),
	Case("QuadraticDensityDownAbove","densityAtD(Λy.∫dx λ[x]·δ(3-x^2)[y],4)","ℝ","0"),
	Case("QuadraticDensityDownBelow","densityAtD(Λy.∫dx λ[x]·δ(3-x^2)[y],-1)","ℝ","1/2"),
	Case("QuadraticDensityMarginal","λ(y:ℝ).∫dx λ[x]·δ(x^2+x)[y]//λ[y]","ℝ→ℝ","λ(y:{y:ℝ | y≠-1/4}). [-1/4≤y]·sqrt(y+1/4)⁻¹"),
	Case("QuadraticDensityMarginalVertex","(λ(y:ℝ).∫dx λ[x]·δ(x^2+x)[y]//λ[y])(-1/4)","ℝ","undefined(ℝ)"),
	Case("QuadraticDensityHalfScale","densityAtD(Λy.∫dx λ[x]·δ(2*x^2)[y],2)","ℝ","1/2"),
	Case("QuadraticDensityNegativeScale","densityAtD(Λy.∫dx λ[x]·δ(-2*x^2-1)[y],-3)","ℝ","1/2"),
	Case("QuadraticDensityClosedPush","densityAtD(pushforwardOnD(λ(x:ℝ).true,λ(x:ℝ).x*x+1),10)","ℝ","1/3"),
	Case("QuadraticDensityExplicitIntegral","densityAtD(integralD(λ(x:ℝ).δ(x^2+1)),5)","ℝ","1/2"),
	Case("QuadraticDensityMissing","densityAtD(Λy.∫dx λ[x]·δ(x^2+1)[y],undefined(ℝ))","ℝ","undefined(ℝ)"),
	Case("QuadraticDensityMissingAt","λ(h:ℕ→ℝ).densityAtD(Λy.∫dx λ[x]·δ(x^2+1)[y],h(0))","(ℕ→ℝ)→ℝ","λ(h:ℕ→ℝ). [0≤h(0)-1]·sqrt(h(0)-1)⁻¹"),
	Case("QuadraticDensityRejectPole","λ(y:ℝ).densityAtD(Λy.∫dx λ[x]·δ(x^2+1/x)[y],y)","ℝ→ℝ","λ(y:ℝ). ((∫(x:ℝ). (δ(x^2+x⁻¹)[y])·(λ[x])))//λ[y]"),
	Case("QuadraticSourceExcludedVertex","densityAtD(pushforwardOnD(λ(x:ℝ).x≠0,λ(x:ℝ).x^2+1),1)","ℝ","0"),
	Case("QuadraticSourceIncludedVertex","densityAtD(pushforwardOnD(λ(x:ℝ).0≤x,λ(x:ℝ).x^2+1),1)","ℝ","undefined(ℝ)"),
	Case("QuadraticSourceMissingVertex","densityAtD(pushforwardOnD(λ(x:ℝ).0<1/x,λ(x:ℝ).x^2+1),1)","ℝ","[0<0⁻¹]·(undefined(ℝ))"),
	Case("QuadraticSourceLower","densityAtD(pushforwardOnD(λ(x:ℝ).x<0,λ(x:ℝ).x^2+1),5)","ℝ","1/4"),
	Case("QuadraticSourceUpper","densityAtD(pushforwardOnD(λ(x:ℝ).0<x,λ(x:ℝ).x^2+1),5)","ℝ","1/4"),
	Case("QuadraticSourceBoth","densityAtD(pushforwardOnD(λ(x:ℝ).-2≤x∧x≤2,λ(x:ℝ).x^2+1),5)","ℝ","1/2"),
	Case("QuadraticSourceNeither","densityAtD(pushforwardOnD(λ(x:ℝ).-2<x∧x<2,λ(x:ℝ).x^2+1),5)","ℝ","0"),
	Case("QuadraticSourceOnlyRootHole","densityAtD(pushforwardOnD(λ(x:ℝ).0<1/(x-2),λ(x:ℝ).x^2+1),5)","ℝ","undefined(ℝ)"),
	Case("QuadraticSourceOffRootHole","densityAtD(pushforwardOnD(λ(x:ℝ).0<1/(x-3),λ(x:ℝ).x^2+1),5)","ℝ","0"),
	Case("QuadraticSourceGap","densityAtD(pushforwardOnD(λ(x:ℝ).0<1/x,λ(x:ℝ).x^2+1),0)","ℝ","0"),
	Case("QuadraticSourceDown","densityAtD(pushforwardOnD(λ(x:ℝ).x<0,λ(x:ℝ).3-x^2),-1)","ℝ","1/4"),
	Case("QuadraticSourceNegativeScale","densityAtD(pushforwardOnD(λ(x:ℝ).x<0,λ(x:ℝ).-2*x^2-1),-3)","ℝ","1/4"),
	Case("QuadraticSourceTranslated","densityAtD(pushforwardOnD(λ(x:ℝ).0≤x,λ(x:ℝ).x^2+x),0)","ℝ","1"),
	Case("QuadraticSourceGraph","densityAtD(Λy. ∫dx λ[x]·δ(x^2+1)[y]·[0<x≤2],5)","ℝ","1/4"),
	Case("QuadraticSourceGraphVertex","densityAtD(Λy. ∫dx λ[x]·δ(x^2+1)[y]·[0<x≤2],1)","ℝ","0"),
	Case("QuadraticSourcePredicateParam","λ(p:ℝ→𝔹).densityAtD(pushforwardOnD(p,λ(x:ℝ).x^2+1),5)","(ℝ→𝔹)→ℝ","λ(p:ℝ→𝔹). [p(-2)]·(1/4)+[p(2)]·(1/4)"),
	Case("QuadraticSourceVertexPredicate","λ(p:ℝ→𝔹).densityAtD(pushforwardOnD(p,λ(x:ℝ).x^2+1),1)","(ℝ→𝔹)→ℝ","λ(p:ℝ→𝔹). [p(0)]·(undefined(ℝ))"),
	Case("QuadraticSourceMissingPredicate","densityAtD(pushforwardOnD(undefined(ℝ→𝔹),λ(x:ℝ).x^2+1),0)","ℝ","undefined(ℝ)"),
	Case("QuadraticSourceMissingQuery","densityAtD(pushforwardOnD(λ(x:ℝ).x<0,λ(x:ℝ).x^2+1),undefined(ℝ))","ℝ","undefined(ℝ)"),
	Case("QuadraticSourceUnknownAtGap","λ(h:ℕ→(ℝ→𝔹)).densityAtD(pushforwardOnD(h(0),λ(x:ℝ).x^2+1),0)","(ℕ→ℝ→𝔹)→ℝ","λ(h:{h:ℕ→ℝ→𝔹 | (0∈domain(h))}). (0:ℝ)"),
	Case("QuadraticSourceIrrational","densityAtD(pushforwardOnD(λ(x:ℝ).0<x,λ(x:ℝ).x^2+1),3)","ℝ","1/4·sqrt(2)"),
	Case("QuadraticSourceNonquadratic","densityAtD(pushforwardOnD(λ(x:ℝ).0<x,λ(x:ℝ).x^4+1),5)","ℝ","(λ(x:ℝ). (∫dx1 λ[x1]·δ(x1^4+1)[x]·[0<x1])//λ[x])((5:ℝ))"),
	Case("QuadraticDensityIrrational","densityAtD(Λy.∫dx λ[x]·δ(x^2+1)[y],3)","ℝ","1/2·sqrt(2)"),
	Case("QuadraticDensityDefinedVertex","defined(densityAtD(Λy.∫dx λ[x]·δ(x^2+1)[y],1))","𝔹","false"),
	Case("QuadraticDensityDefinedOutside","defined(densityAtD(Λy.∫dx λ[x]·δ(x^2+1)[y],0))","𝔹","true"),
	Case("QuadraticDensityFractionPoint","densityAtD(Λy.∫dx λ[x]·δ(x^2+x)[y],0)","ℝ","2"),
	Case("SheetDensityQuery","λ(y:ℝ).densityAtD(Λz. λ[-sqrt(z-1),sqrt(z-1)],y)","ℝ→ℝ","λ(y:{y:ℝ | y≠1}). [1≤y]·sqrt(y-1)⁻¹"),
	Case("SheetDensityVertex","densityAtD(Λz. λ[-sqrt(z-1),sqrt(z-1)],1)","ℝ","undefined(ℝ)"),
	Case("SheetDensityOutside","densityAtD(Λz. λ[-sqrt(z-1),sqrt(z-1)],0)","ℝ","0"),
	Case("SheetDensityRegular","densityAtD(Λz. λ[-sqrt(z-1),sqrt(z-1)],5)","ℝ","1/2"),
	Case("SheetDensityReversed","densityAtD(Λz. λ[sqrt(z-1),-sqrt(z-1)],5)","ℝ","1/2"),
	Case("SheetDensityDown","densityAtD(Λz. λ[-sqrt(3-z),sqrt(3-z)],-1)","ℝ","1/2"),
	Case("SheetDensityCentre","densityAtD(Λz. λ[3-sqrt(z-1),3+sqrt(z-1)],5)","ℝ","1/2"),
	Case("SheetDensityScaled","densityAtD(Λz. λ[-2*sqrt(z-1),2*sqrt(z-1)],5)","ℝ","1"),
	Case("SheetDensityScaledReversed","densityAtD(Λz. λ[3+2*sqrt(z-1),3-2*sqrt(z-1)],5)","ℝ","1"),
	Case("SheetDensityScaledNegative","densityAtD(Λz. λ[-3*sqrt(3-z),3*sqrt(3-z)],-1)","ℝ","3/2"),
	Case("SheetDensityFraction","λ(y:ℝ).densityAtD(Λz. λ[-1/2-sqrt(2*z+1),-1/2+sqrt(2*z+1)],y)","ℝ→ℝ","λ(y:{y:ℝ | y≠-1/2}). [-1/2≤y]·(2·sqrt(2·y+1)⁻¹)"),
	Case("SheetDensityDefinedBoundary","defined(densityAtD(Λz. λ[-sqrt(z-1),sqrt(z-1)],1))","𝔹","false"),
	Case("SheetDensityMissing","densityAtD(Λz. λ[-sqrt(z-1),sqrt(z-1)],undefined(ℝ))","ℝ","undefined(ℝ)"),
	Case("SheetDensityGuardDomain","densityAtD(Λz. λ[guard(1≤z,-sqrt(z-1)),guard(1≤z,sqrt(z-1))],5)","ℝ","1/2"),
	Case("SheetDensityGuardHole","densityAtD(Λz. λ[guard(1<z,-sqrt(z-1)),sqrt(z-1)],1)","ℝ","(λ(x:ℝ). (λ[guard(1<x,-sqrt(x-1)), sqrt(x-1)])//λ[x])((1:ℝ))"),
	Case("SheetDensityAsymmetric","densityAtD(Λz. λ[-2*sqrt(z-1),sqrt(z-1)],5)","ℝ","(λ(x:ℝ). (λ[-2·sqrt(x-1), sqrt(x-1)])//λ[x])((5:ℝ))"),
	Case("SheetDensityDifferentCentres","densityAtD(Λz. λ[2-sqrt(z-1),3+sqrt(z-1)],5)","ℝ","(λ(x:ℝ). (λ[-sqrt(x-1)+2, sqrt(x-1)+3])//λ[x])((5:ℝ))"),
	Case("SheetDensityDifferentInputs","densityAtD(Λz. λ[-sqrt(3-z),sqrt(z-1)],5)","ℝ","(λ(x:ℝ). (λ[-sqrt(-x+3), sqrt(x-1)])//λ[x])((5:ℝ))"),
	Case("CompactSheetTwoRoots","Λy.λ[-sqrt((2/3)*y-26/9)+2/3,sqrt((2/3)*y-26/9)+2/3]","Distribution(ℝ)","Λ(y:ℝ). λ[-sqrt(y·(2/3)-26/9)+2/3, sqrt(y·(2/3)-26/9)+2/3]"),
	Case("CompactSheetGrouped","λ(y:ℝ).2*(sqrt(3-y)+1/3)+3","ℝ→ℝ","λ(y:ℝ). 2·sqrt(-y+3)+11/3"),
	Case("CompactSheetReordered","λ(y:ℝ).1/3+sqrt(3-y)*2","ℝ→ℝ","λ(y:ℝ). 2·sqrt(-y+3)+1/3"),
	Case("CompactSheetNegative","λ(y:ℝ).(-3)*(2-sqrt(2*y-1))","ℝ→ℝ","λ(y:ℝ). 3·sqrt(2·y-1)-6"),
	Case("CompactSheetReciprocal","λ(y:ℝ).1/sqrt(y-1)","ℝ→ℝ","λ(y:ℝ). sqrt(y-1)⁻¹"),
	Case("CompactSheetRequiredCut","λ(y:ℝ).guard(y≠2,sqrt(y-1)+1)","ℝ→ℝ","λ(y:{y:ℝ | y≠2}). sqrt(y-1)+1"),
	Case("CompactSheetBoth","λ(y:ℝ).sqrt(y-1)-sqrt(y-3)","ℝ→ℝ","λ(y:{y:ℝ | 3≤y}). -sqrt(y-3)+sqrt(y-1)"),
	Case("CompactSheetPrintedDifference","λ(y:ℝ). 3·sqrt(2·y-1)-6","ℝ→ℝ","λ(y:ℝ). 3·sqrt(2·y-1)-6"),
	Case("RepeatedSheetIdentity","Λy. λ[y,y]","Distribution(ℝ)","Λ(x:ℝ). λ[x]"),
	Case("RepeatedSheetSquare","Λy. λ[y^2,y*y]","Distribution(ℝ)","Λ(y:ℝ). (2·abs(y))·λ[y]"),
	Case("RepeatedSheetJump","Λy. λ[[0≤y],[0≤y]]","Distribution(ℝ)","Λ(x:ℝ). δ(0)[x]+0·λ[x]"),
	Case("RepeatedSheetJumpDensity","densityAtD(Λy. λ[[0≤y],[0≤y]],0)","ℝ","undefined(ℝ)"),
	Case("RepeatedSheetRestricted","Λy. λ[2*y,2*y | x. x<3]","Distribution(ℝ)","Λ(y:ℝ). ([y<3/2]·2)·λ[y]"),
	Case("RepeatedSheetRoots","Λy. λ[-sqrt(y-1),sqrt(y-1),-sqrt(y-1)]","Distribution(ℝ)","Λ(y:ℝ). λ[-sqrt(y-1), sqrt(y-1)]"),
	Case("RepeatedSheetRootDensity","densityAtD(Λy. λ[-sqrt(y-1),sqrt(y-1),-sqrt(y-1)],5)","ℝ","1/2"),
	Case("RepeatedSheetRootVertex","densityAtD(Λy. λ[-sqrt(y-1),sqrt(y-1),-sqrt(y-1)],1)","ℝ","undefined(ℝ)"),
	Case("RepeatedSheetRootOutside","densityAtD(Λy. λ[-sqrt(y-1),sqrt(y-1),-sqrt(y-1)],0)","ℝ","0"),
	Case("RepeatedSheetMultiplicity","Λy. λ[sqrt(y-1),-sqrt(y-1),sqrt(y-1),-sqrt(y-1),sqrt(y-1)]","Distribution(ℝ)","Λ(y:ℝ). λ[sqrt(y-1), -sqrt(y-1)]"),
	Case("RepeatedSheetNonadjacent","Λy. λ[y,sqrt(y-1),y,y+1]","Distribution(ℝ)","Λ(y:ℝ). λ[y, sqrt(y-1), y+1]"),
	Case("RepeatedSheetPrefix","Λy. λ[sqrt(y-1),y,y+1,y]","Distribution(ℝ)","Λ(y:ℝ). λ[sqrt(y-1), y, y+1]"),
	Case("RepeatedSheetPartialFunction","λ(h:ℕ→(ℝ→ℝ)). defined(inverseCoverD((h(0),h(0))))","(ℕ→ℝ→ℝ)→𝔹","λ(h:ℕ→ℝ→ℝ). holds((0∈domain(h)))"),
	Case("RepeatedSheetPartialUnobserved","λ(h:ℕ→(ℝ→ℝ)). inverseCoverD((h(0),h(0)))","(ℕ→ℝ→ℝ)→Distribution(ℝ)","λ(h:ℕ→ℝ→ℝ). Λ(x:ℝ). (inverseCoverD((h(0),)))[x]"),
	Case("RepeatedSheetSameHole","Λy. λ[guard(y≠2,sqrt(y-1)),sqrt(y-1),guard(y≠2,sqrt(y-1))]","Distribution(ℝ)","Λ(y:ℝ). λ[guard(y≠2,sqrt(y-1)), sqrt(y-1)]"),
	Case("RepeatedSheetDifferentHole","Λy. λ[guard(y≠2,sqrt(y-1)),guard(y≠3,sqrt(y-1))]","Distribution(ℝ)","Λ(y:ℝ). λ[guard(y≠2,sqrt(y-1)), guard(y≠3,sqrt(y-1))]"),
	Case("RepeatedSheetRestrictedRoots","Λy. λ[-sqrt(y-1),sqrt(y-1),-sqrt(y-1) | x. 0<x]","Distribution(ℝ)","Λ(y:ℝ). λ[-sqrt(y-1), sqrt(y-1) | x. 0<x]"),
	Case("RepeatedSheetSum","addD(Λy.λ[y],Λy.λ[y])","Distribution(ℝ)","Λ(x:ℝ). λ[x]+λ[x]"),
	Case("QuadraticBranchesBothIrrational","densityAtD(pushforwardOnD(λ(x:ℝ).x≠0,λ(x:ℝ).x^2+1),3)","ℝ","1/2·sqrt(2)"),
	Case("QuadraticBranchesIrrationalHole","densityAtD(pushforwardOnD(λ(x:ℝ).0<1/(x^2-2),λ(x:ℝ).x^2+1),3)","ℝ","undefined(ℝ)"),
	Case("QuadraticBranchesPositive","λ(y:ℝ).densityAtD(pushforwardOnD(λ(x:ℝ).0<x,λ(x:ℝ).x^2+1),y)","ℝ→ℝ"),
	Case("QuadraticBranchesClosed","λ(y:ℝ).densityAtD(pushforwardOnD(λ(x:ℝ).0≤x,λ(x:ℝ).x^2+1),y)","ℝ→ℝ"),
	Case("QuadraticBranchesPunctured","λ(y:ℝ).densityAtD(pushforwardOnD(λ(x:ℝ).x≠0,λ(x:ℝ).x^2+1),y)","ℝ→ℝ"),
	Case("QuadraticBranchesWindow","λ(y:ℝ).densityAtD(pushforwardOnD(λ(x:ℝ).0<x∧x<1,λ(x:ℝ).x^2+1),y)","ℝ→ℝ"),
	Case("QuadraticBranchesDown","λ(y:ℝ).densityAtD(pushforwardOnD(λ(x:ℝ).0<x,λ(x:ℝ).4-2*x^2),y)","ℝ→ℝ"),
	Case("QuadraticBranchesPredicate","λ(p:ℝ→𝔹).λ(y:ℝ).densityAtD(pushforwardOnD(p,λ(x:ℝ).x^2+1),y)","(ℝ→𝔹)→ℝ→ℝ"),
	Case("QuadraticBranchesQueryFunction","λ(h:ℕ→ℝ).densityAtD(pushforwardOnD(λ(x:ℝ).0<x,λ(x:ℝ).x^2+1),h(0))","(ℕ→ℝ)→ℝ"),
	Case("QuadraticBranchesMissingOffRoot","λ(y:ℝ).densityAtD(pushforwardOnD(λ(x:ℝ).0<1/(x-2),λ(x:ℝ).x^2+1),y)","ℝ→ℝ"),
	Case("QuadraticBranchesGapReapplied","(λ(y:ℝ).densityAtD(pushforwardOnD(λ(x:ℝ).0<1/(x-2),λ(x:ℝ).x^2+1),y))(0)","ℝ","0"),
	Case("QuadraticBranchesBoundaryReapplied","(λ(y:ℝ).densityAtD(pushforwardOnD(λ(x:ℝ).0≤x,λ(x:ℝ).x^2+1),y))(1)","ℝ","undefined(ℝ)"),
	Case("QuadraticBranchesIrrationalExcluded","densityAtD(pushforwardOnD(λ(x:ℝ).x^2<1,λ(x:ℝ).x^2+1),3)","ℝ","0"),
	Case("QuadraticBranchesPartialPred","λ(h:ℕ→(ℝ→𝔹)).λ(y:ℝ).densityAtD(pushforwardOnD(h(0),λ(x:ℝ).x^2+1),y)","(ℕ→ℝ→𝔹)→ℝ→ℝ"),
	Case("QuadraticBranchesSameInput","λ(y:ℝ).densityAtD(pushforwardOnD(λ(x:ℝ).x≠y,λ(x:ℝ).x^2+1),y)","ℝ→ℝ"),
	Case("QuadraticBranchesControl","λ(y:ℝ).densityAtD(pushforwardOnD(λ(x:ℝ).0<x,λ(x:ℝ).x^4+1),y)","ℝ→ℝ"),
	Case("OpenBoundaryOddVertex","(λ(y:ℝ).massD(weightD(λ(x:ℝ).x,graphFibreD(λ(x:ℝ).x^2+1,y))))(1)","ℝ","undefined(ℝ)"),
	Case("OpenBoundaryOddOutside","(λ(y:ℝ).massD(weightD(λ(x:ℝ).x,graphFibreD(λ(x:ℝ).x^2+1,y))))(0)","ℝ","0"),
	Case("OpenBoundaryOddInside","(λ(y:ℝ).massD(weightD(λ(x:ℝ).x,graphFibreD(λ(x:ℝ).x^2+1,y))))(5)","ℝ","0"),
	Case("OrderedMaskBoth","λ(g:ℝ→ℝ).λ(y:ℝ).massD(weightD(g,graphFibreD(λ(x:ℝ).x^2+1,y)))","(ℝ→ℝ)→ℝ→ℝ","λ(g:ℝ→ℝ). λ(y:ℝ). [1<y]·(g(-sqrt(y-1))·sqrt(y-1)⁻¹·(1/2)+g(sqrt(y-1))·sqrt(y-1)⁻¹·(1/2))+[y≤1]·(guard(y<1∧(defined(g)),(0:ℝ)))"),
	Case("OrderedMaskOne","λ(y:ℝ).massD(weightD(λ(x:ℝ).x^2,(maskedGraphD(λ(x:ℝ).0<x,λ(x:ℝ).x^2+1))(y)))","ℝ→ℝ","λ(y:ℝ). [1<y]·((y-1)·sqrt(y-1)⁻¹·(1/2))"),
	Case("OrderedMaskOpposite","λ(y:ℝ).massD(weightD(λ(x:ℝ).x,graphFibreD(λ(x:ℝ).x^2+1,y)))","ℝ→ℝ","λ(y:{y:ℝ | y≠1}). (0:ℝ)"),
	Case("OrdinaryQuadraticLeftFarClosed","Λy.∫dx [-1≤x<0]·λ[x]·δ(x²+1)[y]","Distribution(ℝ)","Λ(y:ℝ). ([1<y∧y≤2]·(sqrt(y-1)⁻¹·(1/2)))·λ[y]"),
	Case("OrdinaryQuadraticRightMovedClosed","Λy.∫dx [1<x≤3]·λ[x]·δ((x-1)^2+4)[y]","Distribution(ℝ)","Λ(y:ℝ). ([4<y∧y≤8]·(sqrt(y-4)⁻¹·(1/2)))·λ[y]"),
	Case("OrdinaryQuadraticLeftMovedOpen","Λy.∫dx [-2<x<1]·λ[x]·δ((x-1)^2+4)[y]","Distribution(ℝ)","Λ(y:ℝ). ([4<y∧y<13]·(sqrt(y-4)⁻¹·(1/2)))·λ[y]"),
	Case("OrdinaryQuadraticFractionalWidth","Λy.∫dx [1/2<x<5/4]·λ[x]·δ((x-1/2)^2-3)[y]","Distribution(ℝ)","Λ(y:ℝ). ([-3<y∧y<-39/16]·(sqrt(y+3)⁻¹·(1/2)))·λ[y]"),
	Case("OrdinaryQuadraticDownClosed","Λy.∫dx [-1≤x<0]·λ[x]·δ(3-x²)[y]","Distribution(ℝ)","Λ(y:ℝ). ([y<3∧2≤y]·(sqrt(-y+3)⁻¹·(1/2)))·λ[y]"),
	Case("OrdinaryQuadraticAway","Λy.∫dx [2<x<3]·λ[x]·δ(x²+1)[y]","Distribution(ℝ)","Λ(y:ℝ). ([5<y∧y<10]·(sqrt(y-1)⁻¹·(1/2)))·λ[y]"),
	Case("OrdinaryQuadraticEmpty","Λy.∫dx [0<x<0]·λ[x]·δ(x²+1)[y]","Distribution(ℝ)","Λ(y:ℝ). 0·λ[y]"),
	Case("OrdinaryQuadraticScaleTwo","Λy.∫dx [0<x<2]·λ[x]·δ(x²/2)[y]","Distribution(ℝ)","Λ(y:ℝ). ([0<y∧y<2]·sqrt(2·y)⁻¹)·λ[y]"),
	Case("OrdinaryQuadraticNegativeUnitGain","Λy.∫dx [-1<x≤0]·λ[x]·δ((1-(x+1)^2)/2)[y]","Distribution(ℝ)","Λ(y:ℝ). ([y<1/2∧0≤y]·sqrt(-2·y+1)⁻¹)·λ[y]"),
	Case("MaskedDomainOpen","∫dx ([0<x<1]·guard(x≠0,(2:ℝ)))·λ[x]","ℝ","2"),
	Case("MaskedDomainFraction","∫dx ([1/3<x≤4/3]·guard(x≠1/3,(2:ℝ)))·λ[x]","ℝ","2"),
	Case("MaskedDomainRightEdge","∫dx ([-1≤x<2/3]·guard(x≠2/3,(2:ℝ)))·λ[x]","ℝ","10/3"),
	Case("MaskedDomainTwoHoles","∫dx ([0<x<1]·guard(x≠0∧x≠1,(2:ℝ)))·λ[x]","ℝ","2"),
	Case("MaskedDomainInterior","∫dx ([3/4<x<5/4]·guard(x≠0,(2:ℝ)))·λ[x]","ℝ","1"),
	Case("MaskedDomainNegative","∫dx ([-3<x≤-2]·guard(x≠0,(2:ℝ)))·λ[x]","ℝ","2"),
	Case("MaskedDomainDisjoint","∫dx ([(-3<x∧x<-1)∨(1<x∧x<2)]·guard(x≠0,(2:ℝ)))·λ[x]","ℝ","6"),
	Case("MaskedDomainPolynomial","∫dx ([0<x<1]·guard(x≠0,x²))·λ[x]","ℝ","1/3"),
	Case("MaskedDomainOrdinary","Λx. ([0<x<1]·guard(x≠0,(2:ℝ)))·λ[x]","Distribution(ℝ)","Λ(x:ℝ). ([0<x∧x<1]·2)·λ[x]"),
	Case("MaskedDomainEndpoint","densityAtD(Λx. ([0<x<1]·guard(x≠0,(2:ℝ)))·λ[x],0)","ℝ","0"),
	Case("MaskedDomainInside","densityAtD(Λx. ([0<x<1]·guard(x≠0,(2:ℝ)))·λ[x],1/2)","ℝ","2"),
	Case("MaskedDomainUnknownPayload","λ(f:ℝ→ℝ).∫dx ([0<x<1]·guard(x≠0,f(x)))·λ[x]","(ℝ→ℝ)→ℝ","λ(f:ℝ→ℝ). ∫dx ([0<x∧x<1]·f(x))·λ[x]"),
	Case("MaskedDomainPartialPayload","∫dx ([0<x<1]·guard(x≠0,1/(x-1/2)))·λ[x]","ℝ","∫dx ([0<x∧x<1]·(guard(x≠0∧x≠1/2,(x-1/2)⁻¹)))·λ[x]"),
	Case("MaskedDomainCrosses","∫dx ([-1<x<1]·guard(x≠0,(2:ℝ)))·λ[x]","ℝ","∫dx ([-1<x∧x<1]·(guard(x≠0,(2:ℝ))))·λ[x]"),
	Case("MaskedDomainKeptEndpoint","∫dx ([0≤x≤1]·guard(x≠0,(2:ℝ)))·λ[x]","ℝ","∫dx ([0≤x∧x≤1]·(guard(x≠0,(2:ℝ))))·λ[x]"),
	Case("MaskedDomainOutsideOnly","∫dx [0<x<1]·λ[x]·guard(x≠0,(2:ℝ))","ℝ","undefined(ℝ)"),
	Case("MaskedDomainOpaque","λ(p:ℝ→𝔹).∫dx ([0<x<1]·guard(p(x),(2:ℝ)))·λ[x]","(ℝ→𝔹)→ℝ","λ(p:ℝ→𝔹). ∫dx ([0<x∧x<1]·(guard(p(x),(2:ℝ))))·λ[x]"),
	Case("MaskedDomainPartialPredicate","∫dx ([0<1/x]·guard(x≠0,(2:ℝ)))·λ[x]","ℝ","∫dx ([(guard(x≠0,0<x))]·(guard(x≠0,(2:ℝ))))·λ[x]"),
	Case("StrictGuardPointExcluded","massD(weightD(λ(x:ℝ).guard(x≠0,(1:ℝ)),lebesgueD()))","ℝ","undefined(ℝ)"),
	Case("StrictGuardPointRational","massD(weightD(λ(x:ℝ).guard(x≠2/3,(1:ℝ)),lebesgueD()))","ℝ","undefined(ℝ)"),
	Case("StrictGuardPointHalfSpace","massD(weightD(λ(x:ℝ).guard(2*x≤3,(7:ℝ)),lebesgueD()))","ℝ","undefined(ℝ)"),
	Case("StrictGuardPointFarSpace","massD(weightD(λ(x:ℝ).guard(-3<x,(7:ℝ)),lebesgueD()))","ℝ","undefined(ℝ)"),
	Case("StrictGuardPointNarrowGap","massD(weightD(λ(x:ℝ).guard(x≤4/7∨5/8≤x,(2:ℝ)),lebesgueD()))","ℝ","undefined(ℝ)"),
	Case("StrictGuardPointJustPoint","massD(weightD(λ(x:ℝ).guard(x<2/3∨2/3<x,(2:ℝ)),lebesgueD()))","ℝ","undefined(ℝ)"),
	Case("StrictGuardPointComposite","massD(weightD(λ(x:ℝ).exp(guard(x≤1∨3/2≤x,(2:ℝ))),lebesgueD()))","ℝ","undefined(ℝ)"),
	Case("StrictGuardPointWeightedOutside","∫dx [0<x<1]·λ[x]·guard(x≠0,(3:ℝ))","ℝ","undefined(ℝ)"),
	Case("StrictGuardPointForwardMass","massD(pushforwardOnD(λ(x:ℝ).0<x<1,λ(x:ℝ).guard(x≠2/3,(5:ℝ))))","ℝ","undefined(ℝ)"),
	Case("StrictGuardPointForwardDensity","densityAtD(pushforwardOnD(λ(x:ℝ).false,λ(x:ℝ).guard(x≠2/3,(5:ℝ))),7)","ℝ","undefined(ℝ)"),
	Case("StrictGuardPointPullback","massD(weightD(λ(y:ℝ).y,pushforwardOnD(λ(x:ℝ).0<x<1,λ(x:ℝ).1/x)))","ℝ","undefined(ℝ)"),
	Case("StrictGuardPointTarget","massD(weightD(λ(y:ℝ).1/y,Λy.∫dx [0<x<1]·λ[x]·δ(x²+1)[y]))","ℝ","undefined(ℝ)"),
	Case("StrictGuardPointBoolean","massD(weightD(λ(b:𝔹).if b then (2:ℝ) else undefined(ℝ),pushforwardOnD(λ(x:ℝ).0<x<1,λ(x:ℝ).x<1/2)))","ℝ","undefined(ℝ)"),
	Case("StrictGuardPointHidden","∫dx ([0<x<1]·guard(x≠0,(2:ℝ)))·λ[x]","ℝ","2"),
	Case("StrictGuardPointMasked","∫dx ([0<x<1]·(2:ℝ))·λ[x]","ℝ","2"),
	Case("StrictGuardPointTautology","∫dx guard(x<2/3∨2/3≤x,[0<x<1]·(2:ℝ))·λ[x]","ℝ","2"),
	Case("StrictGuardPointNoWitness","λ(p:ℝ→𝔹).massD(weightD(λ(x:ℝ).guard(p(x),[0<x<1]·(1:ℝ)),lebesgueD()))","(ℝ→𝔹)→ℝ","λ(p:ℝ→𝔹). ∫dx (guard(p(x),[0<x∧x<1]))·λ[x]"),
	Case("StrictGuardPointInverse","densityAtD(Λx.λ[guard(x≠0,x)],1)","ℝ","(λ(x:ℝ). (λ[(guard(x≠0,x))])//λ[x])((1:ℝ))"),
	Case("PullbackMomentMean","massD(weightD(λ(y:ℝ).y,Λy.∫dx [0<x<1]·λ[x]·δ(x²+1)[y]))","ℝ","4/3"),
	Case("PullbackMomentSecondMoment","massD(weightD(λ(y:ℝ).y²,Λy.∫dx [0<x<1]·λ[x]·δ(x²+1)[y]))","ℝ","28/15"),
	Case("PullbackMomentQuartic","massD(weightD(λ(y:ℝ).y,pushforwardOnD(λ(x:ℝ).0<x<1,λ(x:ℝ).x^4+1)))","ℝ","6/5"),
	Case("PullbackMomentQuarticSecond","massD(weightD(λ(y:ℝ).y²,pushforwardOnD(λ(x:ℝ).0<x<1,λ(x:ℝ).x^4+1)))","ℝ","68/45"),
	Case("PullbackMomentSigned","massD(weightD(λ(y:ℝ).y-2,Λy.∫dx [0<x<1]·λ[x]·δ(x²+1)[y]))","ℝ","-2/3"),
	Case("PullbackMomentThreshold","massD(weightD(λ(y:ℝ).[y≤5/4],Λy.∫dx [0<x<1]·λ[x]·δ(x²+1)[y]))","ℝ","1/2"),
	Case("PullbackMomentMissingMap","massD(weightD(λ(y:ℝ).y,pushforwardOnD(λ(x:ℝ).0<x<1,λ(x:ℝ).1/x)))","ℝ","undefined(ℝ)"),
	Case("PullbackMomentRealPartial","massD(weightD(λ(y:ℝ).1/y,Λy.∫dx [0<x<1]·λ[x]·δ(x²+1)[y]))","ℝ","undefined(ℝ)"),
	Case("PullbackMomentOpaqueReal","λ(t:ℝ→ℝ).massD(weightD(t,Λy.∫dx [0<x<1]·λ[x]·δ(x²+1)[y]))","(ℝ→ℝ)→ℝ","λ(t:ℝ→ℝ). ∫dx (mulR(t(x),[1<x∧x<2]·(sqrt(x-1)⁻¹·(1/2))))·λ[x]"),
	Case("PullbackMomentBool","massD(weightD(λ(b:𝔹).if b then (2:ℝ) else 0,pushforwardOnD(λ(x:ℝ).0<x<1,λ(x:ℝ).x<1/2)))","ℝ","1"),
	Case("PullbackMomentNat","massD(weightD(λ(n:ℕ).if n=2 then (3:ℝ) else 0,pushforwardOnD(λ(x:ℝ).0<x<1,λ(x:ℝ).(2:ℕ))))","ℝ","3"),
	Case("PullbackMomentFunction","massD(weightD(λ(h:ℝ→ℝ).h(1),pushforwardOnD(λ(x:ℝ).0<x<1,λ(x:ℝ).λ(z:ℝ).x+z)))","ℝ","3/2"),
	Case("PullbackMomentNested","massD(weightD(λ(d:Distribution(ℝ)).massD(d),pushforwardOnD(λ(x:ℝ).0<x<1,λ(x:ℝ).δ(x))))","ℝ","1"),
	Case("PullbackMomentBoolPartial","massD(weightD(λ(b:𝔹).if b then (2:ℝ) else undefined(ℝ),pushforwardOnD(λ(x:ℝ).0<x<1,λ(x:ℝ).x<1/2)))","ℝ","undefined(ℝ)"),
	Case("PullbackMomentOpaqueFunction","λ(t:(ℝ→ℝ)→ℝ).massD(weightD(t,pushforwardOnD(λ(x:ℝ).0<x<1,λ(x:ℝ).λ(z:ℝ).x+z)))","((ℝ→ℝ)→ℝ)→ℝ","λ(t:(ℝ→ℝ)→ℝ). ∫dx (mulR(t(λ(z:ℝ). x+z),[0<x∧x<1]))·λ[x]"),
	Case("PullbackMomentMissingTest","massD(weightD(undefined(ℕ→ℝ),pushforwardOnD(λ(x:ℝ).false,λ(x:ℝ).(2:ℕ))))","ℝ","undefined(ℝ)"),
	Case("PullbackMomentType","massD(weightD(λ(T:Type).if T=ℝ then (5:ℝ) else 0,pushforwardOnD(λ(x:ℝ).0<x<1,λ(x:ℝ).ℝ)))","ℝ","5"),
	Case("PullbackMomentSubset","massD(weightD(λ(S:Set(ℝ)).if 0∈S then (2:ℝ) else 0,pushforwardOnD(λ(x:ℝ).0<x<1,λ(x:ℝ).{z:ℝ|z<x})))","ℝ","2"),
	Case("PullbackMomentSelectedPredicate","λ(h:ℕ→(ℝ→𝔹)).massD(weightD(λ(n:ℕ).(n:ℝ),pushforwardOnD(h(0),λ(x:ℝ).(3:ℕ))))","(ℕ→ℝ→𝔹)→ℝ","λ(h:{h:ℕ→ℝ→𝔹 | (0∈domain(h))}). ∫dx (mulR(3,[(h(0))(x)]))·λ[x]"),
	Case("PullbackMomentSelectedMap","λ(h:ℕ→(ℝ→ℕ)).massD(weightD(λ(n:ℕ).(n:ℝ),pushforwardOnD(λ(x:ℝ).0<x<1,h(0))))","(ℕ→ℝ→ℕ)→ℝ","λ(h:{h:ℕ→ℝ→ℕ | (0∈domain(h))}). ∫dx (mulR((guard((x∈domain(h(0))),((h(0))(x):ℝ))),[0<x∧x<1]))·λ[x]"),
	Case("PullbackMomentMissingMapValue","massD(weightD(λ(n:ℕ).(n:ℝ),pushforwardOnD(λ(x:ℝ).false,undefined(ℝ→ℕ))))","ℝ","undefined(ℝ)"),
	Case("PullbackMomentMissingPredicateValue","massD(weightD(λ(n:ℕ).(n:ℝ),pushforwardOnD(undefined(ℝ→𝔹),λ(x:ℝ).(3:ℕ))))","ℝ","undefined(ℝ)"),
	Case("PullbackMomentMissingRealMapValue","massD(weightD(λ(y:ℝ).y,pushforwardOnD(λ(x:ℝ).false,undefined(ℝ→ℝ))))","ℝ","undefined(ℝ)"),
	Case("PullbackMomentConstant","massD(weightD(λ(y:ℝ).(2:ℝ),Λy.∫dx [0<x<1]·λ[x]·δ(x²+1)[y]))","ℝ","2"),
	Case("InvRootIntegralThird","∫dy ([1/3<y≤4/3]·(sqrt(y-1/3)⁻¹·(2/3)))·λ[y]","ℝ","4/3"),
	Case("InvRootIntegralThirdPole","∫dy ([1/3≤y≤4/3]·(sqrt(y-1/3)⁻¹))·λ[y]","ℝ","undefined(ℝ)"),
	Case("InvRootIntegralFifth","∫dy ([1≤y≤4]·((-2/5)·sqrt(y)⁻¹))·λ[y]","ℝ","-4/5"),
	Case("InvRootIntegralTwoRoots","∫dy ([9/4≤y<25/4]·(sqrt(y)⁻¹))·λ[y]","ℝ","2"),
	Case("StrictRootHolePositive","massD(weightD(λ(x:ℝ).sqrt(x),lebesgueD()))","ℝ","undefined(ℝ)"),
	Case("StrictRootHoleDecreasing","massD(weightD(λ(x:ℝ).sqrt(3-2*x),lebesgueD()))","ℝ","undefined(ℝ)"),
	Case("StrictRootHoleReciprocal","massD(weightD(λ(x:ℝ).sqrt(x)⁻¹,lebesgueD()))","ℝ","undefined(ℝ)"),
	Case("StrictRootHoleComposite","massD(weightD(λ(x:ℝ).exp(sqrt(3-2*x)),lebesgueD()))","ℝ","undefined(ℝ)"),
	Case("StrictRootHoleAbsolute","massD(weightD(λ(x:ℝ).abs(sqrt(x)),lebesgueD()))","ℝ","undefined(ℝ)"),
	Case("StrictRootHolePower","massD(weightD(λ(x:ℝ).sqrt(x)^3,lebesgueD()))","ℝ","undefined(ℝ)"),
	Case("StrictRootHoleNested","massD(weightD(λ(x:ℝ).sqrt(sqrt(x)+1),lebesgueD()))","ℝ","undefined(ℝ)"),
	Case("StrictRootHoleLog","massD(weightD(λ(x:ℝ).log(sqrt(x)+1),lebesgueD()))","ℝ","undefined(ℝ)"),
	Case("StrictRootHolePoleInRoot","massD(weightD(λ(x:ℝ).sqrt(1/x),lebesgueD()))","ℝ","undefined(ℝ)"),
	Case("StrictRootHoleForwardMass","massD(pushforwardOnD(λ(x:ℝ).true,λ(x:ℝ).sqrt(x)))","ℝ","undefined(ℝ)"),
	Case("StrictRootHoleForwardDensity","densityAtD(pushforwardOnD(λ(x:ℝ).true,λ(x:ℝ).sqrt(x)),2)","ℝ","undefined(ℝ)"),
	Case("StrictRootHoleMasked","∫dy ([1<y<2]·(sqrt(y-1)⁻¹·(1/2)))·λ[y]","ℝ","1"),
	Case("StrictRootHoleHidden","massD(weightD(λ(x:ℝ).[0≤x]·sqrt(x),lebesgueD()))","ℝ","∫dx ([0≤x]·sqrt(x))·λ[x]"),
	Case("StrictRootHolePositiveRadicand","massD(weightD(λ(x:ℝ).sqrt(x²+1),lebesgueD()))","ℝ","∫dx (sqrt(x^2+1))·λ[x]"),
	Case("StrictRootHoleSquare","massD(weightD(λ(x:ℝ).sqrt(x²),lebesgueD()))","ℝ","∫dx (abs(x))·λ[x]"),
	Case("StrictRootHoleInverse","densityAtD(Λy.λ[sqrt(y)],4)","ℝ","(λ(x:ℝ). (λ[(sqrt(x))])//λ[x])((4:ℝ))"),
	Case("StrictRootHoleUnknown","λ(f:ℝ→ℝ).massD(weightD(f,lebesgueD()))","(ℝ→ℝ)→ℝ","λ(f:ℝ→ℝ). ∫dx (weightD(f,Λ(x:ℝ). λ[x]))[x]"),
	Case("InvRootIntegralPrinted","∫dy ([1<y∧y<2]·(sqrt(y-1)⁻¹·(1/2)))·λ[y]","ℝ","1"),
	Case("InvRootIntegralOpen","∫dy ([1<y<2]·(sqrt(y-1)⁻¹))·λ[y]","ℝ","2"),
	Case("InvRootIntegralClosedFar","∫dy ([1<y≤2]·(sqrt(y-1)⁻¹))·λ[y]","ℝ","2"),
	Case("InvRootIntegralDescending","∫dy ([y<3∧2<y]·(sqrt(3-y)⁻¹))·λ[y]","ℝ","2"),
	Case("InvRootIntegralDescendingClosedFar","∫dy ([y<3∧2≤y]·(sqrt(3-y)⁻¹))·λ[y]","ℝ","2"),
	Case("InvRootIntegralSigned","∫dy ([1≤y≤4]·(-3·sqrt(y)⁻¹))·λ[y]","ℝ","-6"),
	Case("InvRootIntegralRadicals","∫dy ([2≤y<3]·(sqrt(y)⁻¹))·λ[y]","ℝ","-2·sqrt(2)+2·sqrt(3)"),
	Case("InvRootIntegralScaleTwo","∫dy ([0<y<2]·(sqrt(2*y)⁻¹))·λ[y]","ℝ","2"),
	Case("InvRootIntegralDownFraction","∫dy ([0≤y∧y<1/2]·(sqrt(1-2*y)⁻¹))·λ[y]","ℝ","1"),
	Case("InvRootIntegralPole","∫dy ([1≤y≤2]·(sqrt(y-1)⁻¹))·λ[y]","ℝ","undefined(ℝ)"),
	Case("InvRootIntegralUpperPole","∫dy ([2<y∧y≤3]·(sqrt(3-y)⁻¹))·λ[y]","ℝ","undefined(ℝ)"),
	Case("InvRootIntegralCrosses","∫dy ([0<y<2]·(sqrt(y-1)⁻¹))·λ[y]","ℝ","undefined(ℝ)"),
	Case("InvRootIntegralNegative","∫dy ([-4<y<-1]·(sqrt(y)⁻¹))·λ[y]","ℝ","undefined(ℝ)"),
	Case("InvRootIntegralReverseCrosses","∫dy ([0<y<2]·(sqrt(1-y)⁻¹))·λ[y]","ℝ","undefined(ℝ)"),
	Case("InvRootIntegralPointPole","∫dy ([1≤y≤1]·(sqrt(y-1)⁻¹))·λ[y]","ℝ","undefined(ℝ)"),
	Case("InvRootIntegralPointRegular","∫dy ([2≤y≤2]·(sqrt(y-1)⁻¹))·λ[y]","ℝ","0"),
	Case("InvRootIntegralEmpty","∫dy ([3<y<2]·(sqrt(y-1)⁻¹))·λ[y]","ℝ","0"),
	Case("InvRootIntegralNonlinear","∫dy ([1<y<2]·(sqrt(y²+1)⁻¹))·λ[y]","ℝ","∫dy ([1<y∧y<2]·sqrt(y^2+1)⁻¹)·λ[y]"),
	Case("InvRootIntegralStrictProduct","∫dy [1<y<2]·λ[y]/(2*sqrt(y-1))","ℝ","undefined(ℝ)"),
	Case("InvRootIntegralSourceMass","massD(Λy.∫dx [0<x<1]·λ[x]·δ(x²+1)[y])","ℝ","1"),
	Case("OrdinaryQuadraticWindow","Λy.∫dx [0<x<1]·λ[x]·δ(x²+1)[y]","Distribution(ℝ)","Λ(y:ℝ). ([1<y∧y<2]·(sqrt(y-1)⁻¹·(1/2)))·λ[y]"),
	Case("OrdinaryQuadraticTail","Λy.∫dx λ[x]·δ(x²+1)[y]·[0<x<1]","Distribution(ℝ)","Λ(y:ℝ). ([1<y∧y<2]·(sqrt(y-1)⁻¹·(1/2)))·λ[y]"),
	Case("OrdinaryQuadraticGraph","pushforwardOnD(λ(x:ℝ).0<x<1,λ(x:ℝ).x²+1)","Distribution(ℝ)","Λ(y:ℝ). ([1<y∧y<2]·(sqrt(y-1)⁻¹·(1/2)))·λ[y]"),
	Case("OrdinaryQuadraticNegative","Λy.∫dx [-1<x<0]·λ[x]·δ(x²+1)[y]","Distribution(ℝ)","Λ(y:ℝ). ([1<y∧y<2]·(sqrt(y-1)⁻¹·(1/2)))·λ[y]"),
	Case("OrdinaryQuadraticDown","Λy.∫dx [0<x<1]·λ[x]·δ(3-x²)[y]","Distribution(ℝ)","Λ(y:ℝ). ([y<3∧2<y]·(sqrt(-y+3)⁻¹·(1/2)))·λ[y]"),
	Case("OrdinaryQuadraticMoved","Λy.∫dx [1<x<2]·λ[x]·δ(x²-2*x+2)[y]","Distribution(ℝ)","Λ(y:ℝ). ([1<y∧y<2]·(sqrt(y-1)⁻¹·(1/2)))·λ[y]"),
	Case("OrdinaryQuadraticFraction","Λy.∫dx [0<x<1]·λ[x]·δ((2*x²+3)/4)[y]","Distribution(ℝ)","Λ(y:ℝ). ([3/4<y∧y<5/4]·sqrt(2·y-3/2)⁻¹)·λ[y]"),
	Case("OrdinaryQuadraticBoth","Λy.∫dx [x≠0]·λ[x]·δ(x²+1)[y]","Distribution(ℝ)","Λ(y:ℝ). ([1<y]·sqrt(y-1)⁻¹)·λ[y]"),
	Case("OrdinaryQuadraticNeither","Λy.∫dx [x<-1||1<x]·λ[x]·δ(x²+1)[y]","Distribution(ℝ)","Λ(y:ℝ). ([2<y]·sqrt(y-1)⁻¹)·λ[y]"),
	Case("OrdinaryQuadraticExcludedAtEnd","Λy.∫dx [0<x≤1]·λ[x]·δ(x²+1)[y]","Distribution(ℝ)","Λ(y:ℝ). ([1<y∧y≤2]·(sqrt(y-1)⁻¹·(1/2)))·λ[y]"),
	Case("OrdinaryQuadraticAtVertex","Λy.∫dx [0≤x<1]·λ[x]·δ(x²+1)[y]","Distribution(ℝ)","Λ(y:ℝ). ∫dx λ[x]·δ(x^2+1)[y]·[0≤x∧x<1]"),
	Case("OrdinaryQuadraticOpaque","λ(p:ℝ→𝔹).pushforwardOnD(p,λ(x:ℝ).x²+1)","(ℝ→𝔹)→Distribution(ℝ)","λ(p:ℝ→𝔹). Λ(y:ℝ). (pushforwardOnD(p,λ(x:ℝ). x^2+1))[y]"),
	Case("OrdinaryQuadraticPartial","Λy.∫dx [0<1/x]·λ[x]·δ(x²+1)[y]","Distribution(ℝ)","Λ(y:ℝ). ∫dx λ[x]·δ(x^2+1)[y]·[guard(x≠0,0<x)]"),
	Case("OrdinaryQuadraticQuartic","Λy.∫dx [0<x<1]·λ[x]·δ(x^4+1)[y]","Distribution(ℝ)","Λ(y:ℝ). ∫dx λ[x]·δ(x^4+1)[y]·[0<x∧x<1]"),
	Case("OrdinaryQuadraticAtOne","densityAtD(Λy.∫dx [0<x<1]·λ[x]·δ(x²+1)[y],1)","ℝ","0"),
	Case("OrdinaryQuadraticAtTwo","densityAtD(Λy.∫dx [0<x<1]·λ[x]·δ(x²+1)[y],2)","ℝ","0"),
	Case("OrdinaryQuadraticInside","densityAtD(Λy.∫dx [0<x<1]·λ[x]·δ(x²+1)[y],5/4)","ℝ","1"),
	Case("OrdinaryQuadraticBelow","densityAtD(Λy.∫dx [0<x<1]·λ[x]·δ(x²+1)[y],0)","ℝ","0"),
	Case("OrdinaryQuadraticUnitMass","massD(Λy.∫dx [0<x<1]·λ[x]·δ(x²+1)[y])","ℝ","1"),
	Case("WholeLineBare","∫dx λ[x]","ℝ","undefined(ℝ)"),
	Case("WholeLineMultiHole","∫dx [x≠0]·[x≠1]·λ[x]","ℝ","undefined(ℝ)"),
	Case("WholeLineStrictScaleZero","massD(scaleD((0:ℝ),lebesgueD()))","ℝ","undefined(ℝ)"),
	Case("WholeLineStrictSum","massD(addD(lebesgueD(),δ((2:ℝ))))","ℝ","undefined(ℝ)"),
	Case("WholeLineUnit","∫dx (1:ℝ)·λ[x]","ℝ","undefined(ℝ)"),
	Case("WholeLineFinite","∫dx [-2≤x≤3]·λ[x]","ℝ","5"),
	Case("WholeLineHoleDensity","λ(x:ℝ).densityAtD(Λy. [y≠0]·λ[y],x)","ℝ→ℝ","λ(x:ℝ). [x≠0]"),
	Case("WholeLinePlain","Λx. λ[x]","Distribution(ℝ)","Λ(x:ℝ). λ[x]"),
	Case("WholeLineNatural","massD(bindD(δ(3),λ(n:ℕ).lebesgueD()))","ℝ","undefined(ℝ)"),
	Case("ConstantWeightUnit","λ(d:Distribution(ℝ)).massD(weightD(λ(v:ℝ).(1:ℝ),d))","Distribution(ℝ)→ℝ","λ(d:Distribution(ℝ)). ∫dx d[x]"),
	Case("ConstantWeightNegative","λ(d:Distribution(ℝ)).massD(weightD(λ(v:ℝ).(-2:ℝ),d))","Distribution(ℝ)→ℝ","λ(d:Distribution(ℝ)). -2·(∫dx d[x])"),
	Case("ConstantWeightFraction","λ(d:Distribution(ℕ)).massD(weightD(λ(v:ℕ).(3/5:ℝ),d))","Distribution(ℕ)→ℝ","λ(d:Distribution(ℕ)). (∫(x:ℕ). d[x])·(3/5)"),
	Case("ConstantWeightFractionNeg","λ(d:Distribution(ℕ)).massD(weightD(λ(v:ℕ).(-5/7:ℝ),d))","Distribution(ℕ)→ℝ","λ(d:Distribution(ℕ)). -(∫(x:ℕ). d[x])·(5/7)"),
	Case("ConstantWeightFunction","λ(d:Distribution(ℝ→ℝ)).massD(weightD(λ(v:ℝ→ℝ).(1:ℝ),d))","Distribution(ℝ→ℝ)→ℝ","λ(d:Distribution(ℝ→ℝ)). ∫(x:ℝ→ℝ). d[x]"),
	Case("ConstantWeightDistribution","λ(d:Distribution(Distribution(ℝ))).massD(weightD(λ(v:Distribution(ℝ)).(2:ℝ),d))","Distribution(Distribution(ℝ))→ℝ","λ(d:Distribution(Distribution(ℝ))). 2·(∫(x:Distribution(ℝ)). d[x])"),
	Case("ConstantWeightZero","λ(d:Distribution(ℝ)).massD(weightD(λ(v:ℝ).(0:ℝ),d))","Distribution(ℝ)→ℝ","λ(d:Distribution(ℝ)). ∫dv 0·d[v]"),
	Case("ConstantWeightGuarded","λ(d:Distribution(ℝ)).massD(weightD(λ(v:ℝ).guard(v≠0,(1:ℝ)),d))","Distribution(ℝ)→ℝ","λ(d:Distribution(ℝ)). ∫dv (guard(v≠0,(1:ℝ)))·d[v]"),
	Case("ConstantWeightPartial","λ(k:ℕ→Distribution(ℝ)).massD(weightD(λ(v:ℝ).(2:ℝ),k(0)))","(ℕ→Distribution(ℝ))→ℝ","λ(k:ℕ→Distribution(ℝ)). 2·(∫dx (k(0))[x])"),
	Case("ConstantWeightMissing","massD(weightD(λ(v:ℝ).(-3/2:ℝ),undefined(Distribution(ℝ))))","ℝ","undefined(ℝ)"),
	Case("ConstantWeightInfiniteZero","massD(weightD(λ(v:ℝ).(0:ℝ),lebesgueD()))","ℝ","0"),
	Case("ConstantWeightInfiniteNegative","massD(weightD(λ(v:ℝ).(-2:ℝ),lebesgueD()))","ℝ","undefined(ℝ)"),
	Case("ConstantWeightEmpty","massD(weightD(λ(v:ℝ).(-2:ℝ),zeroD(ℝ)))","ℝ","0"),
	Case("ConstantWeightSignedAtoms","massD(weightD(λ(v:ℝ).(-2:ℝ),addD(δ((3:ℝ)),scaleD(-3,δ((8:ℝ))))))","ℝ","4"),
	Case("ConstantWeightStrictPole","(λ(d:Distribution(ℝ)).massD(weightD(λ(v:ℝ).guard(v≠0,(1:ℝ)),d)))(scaleD(0,δ((0:ℝ))))","ℝ","undefined(ℝ)"),
	Case("BindPairingAffine","λ(d:Distribution(ℝ)).massD(weightD(λ(y:ℝ).y,bindD(d,λ(x:ℝ).scaleD(x,δ(x+1)))))","Distribution(ℝ)→ℝ","λ(d:Distribution(ℝ)). ∫dx (x·(x+1))·d[x]"),
	Case("BindPairingSquare","λ(d:Distribution(ℝ)).massD(weightD(λ(y:ℝ).y^2,bindD(d,λ(x:ℝ).scaleD(x,δ(x+1)))))","Distribution(ℝ)→ℝ","λ(d:Distribution(ℝ)). ∫dx (x·(x+1)^2)·d[x]"),
	Case("BindPairingSigned","λ(d:Distribution(ℝ)).massD(weightD(λ(y:ℝ).-y,bindD(d,λ(x:ℝ).scaleD(x,δ(x+1)))))","Distribution(ℝ)→ℝ","λ(d:Distribution(ℝ)). ∫dx (x·(-x-1))·d[x]"),
	Case("BindPairingWindow","λ(d:Distribution(ℝ)).massD(weightD(λ(y:ℝ).[0<y<2],bindD(d,λ(x:ℝ).scaleD(x,δ(x+1)))))","Distribution(ℝ)→ℝ","λ(d:Distribution(ℝ)). ∫dx ([-1<x∧x<1]·x)·d[x]"),
	Case("BindPairingPole","λ(d:Distribution(ℝ)).massD(weightD(λ(y:ℝ).1/y,bindD(d,λ(x:ℝ).scaleD(x,δ(x+1)))))","Distribution(ℝ)→ℝ","λ(d:Distribution(ℝ)). ∫dy (y⁻¹)·(∫(x:ℝ). ((x)·δ(x+1)[y])·(d[x]))"),
	Case("BindPairingOpaqueReal","λ(g:ℝ→ℝ).λ(d:Distribution(ℝ)).massD(weightD(g,bindD(d,λ(x:ℝ).scaleD(x,δ(x+1)))))","(ℝ→ℝ)→Distribution(ℝ)→ℝ","λ(g:ℝ→ℝ). λ(d:Distribution(ℝ)). ∫dx (weightD(g,Λ(x:ℝ). (∫(x1:ℝ). ((x1)·δ(x1+1)[x])·(d[x1]))))[x]"),
	Case("BindPairingNatural","λ(d:Distribution(ℝ)).massD(weightD(λ(n:ℕ).(n:ℝ)^2,bindD(d,λ(x:ℝ).scaleD(x,δ((3:ℕ))))))","Distribution(ℝ)→ℝ","λ(d:Distribution(ℝ)). ∫dx (9·x)·d[x]"),
	Case("BindPairingNaturalPartial","λ(d:Distribution(ℝ)).massD(weightD(λ(n:ℕ).guard(0<n,(n:ℝ)),bindD(d,λ(x:ℝ).scaleD(x,δ((3:ℕ))))))","Distribution(ℝ)→ℝ","λ(d:Distribution(ℝ)). ∫dx (3·x)·d[x]"),
	Case("BindPairingFunction","λ(d:Distribution(ℝ)).massD(weightD(λ(f:ℝ→ℝ).f(2),bindD(d,λ(x:ℝ).δ(λ(a:ℝ).x+a))))","Distribution(ℝ)→ℝ","λ(d:Distribution(ℝ)). ∫dx (x+2)·d[x]"),
	Case("BindPairingDistribution","λ(d:Distribution(ℝ)).massD(weightD(λ(q:Distribution(ℝ)).massD(q),bindD(d,λ(x:ℝ).δ(δ(x)))))","Distribution(ℝ)→ℝ","λ(d:Distribution(ℝ)). ∫dx d[x]"),
	Case("BindPairingRealKernel","λ(k:ℝ→Distribution(ℝ)).λ(d:Distribution(ℝ)).massD(weightD(λ(y:ℝ).y,bindD(d,k)))","(ℝ→Distribution(ℝ))→Distribution(ℝ)→ℝ","λ(k:ℝ→Distribution(ℝ)). λ(d:{d:Distribution(ℝ) | defined(k)}). ∫dx (∫dy (y)·(k(x))[y])·d[x]"),
	Case("BindPairingTwoUnknown","λ(k:ℝ→Distribution(ℕ)).λ(g:ℕ→ℝ).λ(d:Distribution(ℝ)).massD(weightD(g,bindD(d,k)))","(ℝ→Distribution(ℕ))→(ℕ→ℝ)→Distribution(ℝ)→ℝ","λ(k:ℝ→Distribution(ℕ)). λ(g:ℕ→ℝ). λ(d:{d:Distribution(ℝ) | (defined(g))∧(defined(k))}). ∫dx (∫(x1:ℕ). (weightD(g,k(x)))[x1])·d[x]"),
	Case("BindPairingTestUnknown","λ(g:ℕ→ℝ).λ(d:Distribution(ℝ)).massD(weightD(g,bindD(d,λ(x:ℝ).scaleD(x,δ((3:ℕ))))))","(ℕ→ℝ)→Distribution(ℝ)→ℝ","λ(g:ℕ→ℝ). λ(d:{d:Distribution(ℝ) | defined(g)}). ∫dx (x·g(3))·d[x]"),
	Case("BindPairingTestSelected","λ(h:ℕ→ℕ→ℝ).λ(d:Distribution(ℝ)).massD(weightD(h(1),bindD(d,λ(x:ℝ).scaleD(x,δ((3:ℕ))))))","(ℕ→ℕ→ℝ)→Distribution(ℝ)→ℝ","λ(h:ℕ→ℕ→ℝ). λ(d:{d:Distribution(ℝ) | (1∈domain(h))}). ∫dx (x·(h(1))(3))·d[x]"),
	Case("BindPairingKnownPole","massD(weightD(λ(y:ℝ).1/y,bindD(δ((-1:ℝ)),λ(x:ℝ).scaleD(x,δ(x+1)))))","ℝ","undefined(ℝ)"),
	Case("BindPairingNoRows","massD(weightD(λ(n:ℕ).undefined(ℝ),bindD(zeroD(ℝ),λ(x:ℝ).scaleD(x,δ((3:ℕ))))))","ℝ","0"),
	Case("BindPairingMissingTest","massD(weightD(undefined(ℕ→ℝ),bindD(zeroD(ℝ),λ(x:ℝ).scaleD(x,δ((3:ℕ))))))","ℝ","undefined(ℝ)"),
	Case("BindPairingMissingKernel","massD(weightD(λ(n:ℕ).(n:ℝ),bindD(zeroD(ℝ),undefined(ℝ→Distribution(ℕ)))))","ℝ","undefined(ℝ)"),
	Case("BindPairingFinite","(λ(d:Distribution(ℝ)).massD(weightD(λ(y:ℝ).y,bindD(d,λ(x:ℝ).scaleD(x,δ(x+1))))))(addD(δ((2:ℝ)),scaleD(-1,δ((5:ℝ)))))","ℝ","-24"),
	Case("OrderedBindSigned","λ(d:Distribution(ℝ)).massD(bindD(d,λ(x:ℝ).scaleD(x,δ(0))))","Distribution(ℝ)→ℝ","λ(d:Distribution(ℝ)). ∫dx (x)·d[x]"),
	Case("OrderedBindReal","λ(d:Distribution(ℝ)).massD(bindD(d,λ(x:ℝ).scaleD(x+1,δ(x))))","Distribution(ℝ)→ℝ","λ(d:Distribution(ℝ)). ∫dx (x+1)·d[x]"),
	Case("OrderedBindPoint","λ(d:Distribution(ℝ)).massD(bindD(d,λ(x:ℝ).δ(x*x)))","Distribution(ℝ)→ℝ","λ(d:Distribution(ℝ)). ∫dx d[x]"),
	Case("OrderedBindEvaluate","λ(d:Distribution(ℝ→ℝ)).massD(bindD(d,λ(f:ℝ→ℝ).scaleD(f(0),δ((1:ℕ)))))","Distribution(ℝ→ℝ)→ℝ","λ(d:Distribution(ℝ→ℝ)). ∫(f:ℝ→ℝ). (f(0))·d[f]"),
	Case("OrderedBindDistributions","λ(d:Distribution(Distribution(ℝ))).massD(bindD(d,λ(q:Distribution(ℝ)).q))","Distribution(Distribution(ℝ))→ℝ","λ(d:Distribution(Distribution(ℝ))). ∫(q:Distribution(ℝ)). (∫dx q[x])·d[q]"),
	Case("OrderedBindNatural","λ(d:Distribution(ℕ)).massD(bindD(d,λ(n:ℕ).scaleD((n:ℝ),δ(true))))","Distribution(ℕ)→ℝ","λ(d:Distribution(ℕ)). ∫(n:ℕ). ((n:ℝ))·d[n]"),
	Case("OrderedBindFunctionOutput","λ(d:Distribution(ℝ)).massD(bindD(d,λ(x:ℝ).scaleD(x,δ(λ(a:ℝ).x+a))))","Distribution(ℝ)→ℝ","λ(d:Distribution(ℝ)). ∫dx (x)·d[x]"),
	Case("OrderedBindDistOutput","λ(d:Distribution(ℝ)).massD(bindD(d,λ(x:ℝ).scaleD(x,δ(δ(x)))))","Distribution(ℝ)→ℝ","λ(d:Distribution(ℝ)). ∫dx (x)·d[x]"),
	Case("OrderedBindTypeOutput","λ(d:Distribution(ℝ)).massD(bindD(d,λ(x:ℝ).scaleD(x,δ(Distribution(ℝ)))))","Distribution(ℝ)→ℝ","λ(d:Distribution(ℝ)). ∫dx (x)·d[x]"),
	Case("OrderedBindUnknownReal","λ(k:ℝ→Distribution(ℝ)).λ(d:Distribution(ℝ)).massD(bindD(d,k))","(ℝ→Distribution(ℝ))→Distribution(ℝ)→ℝ","λ(k:ℝ→Distribution(ℝ)). λ(d:{d:Distribution(ℝ) | defined(k)}). ∫dx (∫dx1 (k(x))[x1])·d[x]"),
	Case("OrderedBindUnknownNatural","λ(k:ℝ→Distribution(ℕ)).λ(d:Distribution(ℝ)).massD(bindD(d,k))","(ℝ→Distribution(ℕ))→Distribution(ℝ)→ℝ","λ(k:ℝ→Distribution(ℕ)). λ(d:{d:Distribution(ℝ) | defined(k)}). ∫dx (∫(x1:ℕ). (k(x))[x1])·d[x]"),
	Case("OrderedBindUnknownFunction","λ(k:(ℝ→ℝ)→Distribution(ℕ)).λ(d:Distribution(ℝ→ℝ)).massD(bindD(d,k))","((ℝ→ℝ)→Distribution(ℕ))→Distribution(ℝ→ℝ)→ℝ","λ(k:(ℝ→ℝ)→Distribution(ℕ)). λ(d:{d:Distribution(ℝ→ℝ) | defined(k)}). ∫(x:ℝ→ℝ). (∫(x1:ℕ). (k(x))[x1])·d[x]"),
	Case("OrderedBindSelected","λ(k:ℕ→ℝ→Distribution(ℝ)).λ(d:Distribution(ℝ)).massD(bindD(d,k(3)))","(ℕ→ℝ→Distribution(ℝ))→Distribution(ℝ)→ℝ","λ(k:ℕ→ℝ→Distribution(ℝ)). λ(d:{d:Distribution(ℝ) | (3∈domain(k))}). ∫dx (∫dx1 ((k(3))(x))[x1])·d[x]"),
	Case("OrderedBindMissing","massD(bindD(zeroD(ℝ),undefined(ℝ→Distribution(ℝ))))","ℝ","undefined(ℝ)"),
	Case("OrderedBindEmpty","massD(bindD(zeroD(ℝ),λ(x:ℝ).undefined(Distribution(ℝ))))","ℝ","0"),
	Case("OrderedBindZeroRetains","massD(bindD(scaleD(0,δ((2:ℝ))),λ(x:ℝ).undefined(Distribution(ℝ))))","ℝ","undefined(ℝ)"),
	Case("OrderedBindZeroSigned","massD(bindD(scaleD(0,δ((2:ℝ))),λ(x:ℝ).scaleD(x,δ(1))))","ℝ","0"),
	Case("OrderedBindTwice","λ(d:Distribution(ℝ)).massD(bindD(bindD(d,λ(x:ℝ).scaleD(x,δ(x+1))),λ(y:ℝ).scaleD(y,δ(y))))","Distribution(ℝ)→ℝ","λ(d:Distribution(ℝ)). ∫dx (x·(x+1))·d[x]"),
	Case("OrderedBindConcrete","(λ(d:Distribution(ℝ)).massD(bindD(d,λ(x:ℝ).scaleD(x+1,δ(x)))))(addD(δ((2:ℝ)),scaleD(-1,δ((5:ℝ)))))","ℝ","-3"),
	Case("OrderedBindMissingSource","massD(bindD(undefined(Distribution(ℝ)),λ(x:ℝ).δ(x)))","ℝ","undefined(ℝ)"),
	Case("WeightPairingPolynomial","λ(d:Distribution(ℝ)).massD(weightD(λ(x:ℝ).x+1,weightD(λ(x:ℝ).x-1,d)))","Distribution(ℝ)→ℝ","λ(d:Distribution(ℝ)). ∫dx (x^2-1)·d[x]"),
	Case("WeightPairingThree","λ(d:Distribution(ℝ)).massD(weightD(λ(x:ℝ).x,weightD(λ(x:ℝ).x+1,weightD(λ(x:ℝ).x-1,d))))","Distribution(ℝ)→ℝ","λ(d:Distribution(ℝ)). ∫dx (x·(x^2-1))·d[x]"),
	Case("WeightPairingPole","λ(d:Distribution(ℝ)).massD(weightD(λ(x:ℝ).x,weightD(λ(x:ℝ).1/x,d)))","Distribution(ℝ)→ℝ","λ(d:Distribution(ℝ)). ∫dx (guard(x≠0,(1:ℝ)))·d[x]"),
	Case("WeightPairingCaptured","λ(g:ℝ→ℝ).λ(d:Distribution(ℝ)).massD(weightD(λ(x:ℝ).g(-x),weightD(λ(x:ℝ).g(x),d)))","(ℝ→ℝ)→Distribution(ℝ)→ℝ","λ(g:ℝ→ℝ). λ(d:Distribution(ℝ)). ∫dx (g(-x)·g(x))·d[x]"),
	Case("WeightPairingFunctions","λ(d:Distribution(ℝ→ℝ)).massD(weightD(λ(f:ℝ→ℝ).f(1),weightD(λ(f:ℝ→ℝ).f(0),d)))","Distribution(ℝ→ℝ)→ℝ","λ(d:Distribution(ℝ→ℝ)). ∫(f:ℝ→ℝ). (f(0)·f(1))·d[f]"),
	Case("WeightPairingMeasures","λ(d:Distribution(Distribution(ℝ))).massD(weightD(λ(q:Distribution(ℝ)).densityAtD(q,0),weightD(λ(q:Distribution(ℝ)).massD(q),d)))","Distribution(Distribution(ℝ))→ℝ","λ(d:Distribution(Distribution(ℝ))). ∫(q:Distribution(ℝ)). (((λ(x:ℝ). (q[x])//λ[x])((0:ℝ)))·(∫dx q[x]))·d[q]"),
	Case("WeightPairingNatural","λ(d:Distribution(ℕ)).massD(weightD(λ(n:ℕ).(n:ℝ)+1,weightD(λ(n:ℕ).(n:ℝ),d)))","Distribution(ℕ)→ℝ","λ(d:Distribution(ℕ)). ∫(n:ℕ). ((n·(n+1):ℝ))·d[n]"),
	Case("WeightPairingBoolean","λ(d:Distribution(𝔹)).massD(weightD(λ(p:𝔹).if p then (3:ℝ) else 1,weightD(λ(p:𝔹).[p],d)))","Distribution(𝔹)→ℝ","λ(d:Distribution(𝔹)). ∫(p:𝔹). ([p]·3)·d[p]"),
	Case("WeightPairingKernelSource","λ(k:ℕ→Distribution(ℝ)).massD(weightD(λ(x:ℝ).x+1,weightD(λ(x:ℝ).x-1,k(0))))","(ℕ→Distribution(ℝ))→ℝ","λ(k:ℕ→Distribution(ℝ)). ∫dx (x^2-1)·(k(0))[x]"),
	Case("WeightPairingFinite","massD(weightD(λ(x:ℝ).x+1,weightD(λ(x:ℝ).x-1,δ((3:ℝ)))))","ℝ","8"),
	Case("WeightPairingZeroPole","massD(weightD(λ(x:ℝ).1/x,weightD(λ(x:ℝ).0*x,δ((0:ℝ)))))","ℝ","undefined(ℝ)"),
	Case("WeightPairingEmpty","massD(weightD(λ(x:ℝ).undefined(ℝ),weightD(λ(x:ℝ).undefined(ℝ),zeroD(ℝ))))","ℝ","0"),
	Case("WeightPairingMissingWeight","massD(weightD(λ(x:ℝ).x,weightD(undefined(ℝ→ℝ),zeroD(ℝ))))","ℝ","undefined(ℝ)"),
	Case("WeightPairingBothOpaque","λ(g:ℝ→ℝ).λ(d:Distribution(ℝ)).massD(weightD(g,weightD(g,d)))","(ℝ→ℝ)→Distribution(ℝ)→ℝ","λ(g:ℝ→ℝ). λ(d:{d:Distribution(ℝ) | (defined(g))∧(defined(g))}). ∫dx (g(x)·g(x))·d[x]"),
	Case("WeightPairingPartialWeights","λ(k:ℕ→(ℝ→ℝ)).λ(d:Distribution(ℝ)).massD(weightD(k(1),weightD(k(0),d)))","(ℕ→ℝ→ℝ)→Distribution(ℝ)→ℝ","λ(k:ℕ→ℝ→ℝ). λ(d:{d:Distribution(ℝ) | ((0∈domain(k)))∧((1∈domain(k)))}). ∫dx ((k(0))(x)·(k(1))(x))·d[x]"),
	Case("WeightPairingPartialApplied","(λ(k:ℕ→(ℝ→ℝ)).λ(d:Distribution(ℝ)).massD(weightD(k(1),weightD(k(0),d))))(λ(n:ℕ).undefined(ℝ→ℝ))(zeroD(ℝ))","ℝ","undefined(ℝ)"),
	Case("WeightPairingMixed","λ(g:ℝ→ℝ).λ(d:Distribution(ℝ)).massD(weightD(λ(x:ℝ).x+1,weightD(g,d)))","(ℝ→ℝ)→Distribution(ℝ)→ℝ","λ(g:ℝ→ℝ). λ(d:{d:Distribution(ℝ) | defined(g)}). ∫dx (g(x)·(x+1))·d[x]"),
	Case("WeightPairingMissingSource","massD(weightD(λ(x:ℝ).x+1,weightD(λ(x:ℝ).x-1,undefined(Distribution(ℝ)))))","ℝ","undefined(ℝ)"),
	Case("WeightPairingOne","λ(d:Distribution(ℝ)).massD(weightD(λ(x:ℝ).x-1,d))","Distribution(ℝ)→ℝ","λ(d:Distribution(ℝ)). ∫dx (x-1)·d[x]"),
	Case("BranchedFibreFull","λ(y:ℝ).graphFibreD(λ(x:ℝ).x^2+1,y)","ℝ→Distribution(ℝ)","λ(y:ℝ). Λ(x:ℝ). if 1<y then (2·sqrt(y-1))⁻¹·δ(-sqrt(y-1))[x]+(2·sqrt(y-1))⁻¹·δ(sqrt(y-1))[x] else (guard(y<1,Λ(x:ℝ). 0))[x]"),
	Case("BranchedFibreSource","λ(y:ℝ).(maskedGraphD(λ(x:ℝ).0<x,λ(x:ℝ).x^2+1))(y)","ℝ→Distribution(ℝ)","λ(y:ℝ). Λ(x:ℝ). if 1<y then ([(guard(defined(sqrt(y-1)),0<-sqrt(y-1)))]·(2·sqrt(y-1))⁻¹)·δ(-sqrt(y-1))[x]+([(guard(defined(sqrt(y-1)),0<sqrt(y-1)))]·(2·sqrt(y-1))⁻¹)·δ(sqrt(y-1))[x] else if y<1 then 0 else 0·δ(0)[x]"),
	Case("BranchedFibreJoint","λ(y:ℝ). Λx. λ[x]·δ(x^2+1)[y]//λ[y]","ℝ→Distribution(ℝ)","λ(y:ℝ). Λ(x:ℝ). if 1<y then (2·sqrt(y-1))⁻¹·δ(-sqrt(y-1))[x]+(2·sqrt(y-1))⁻¹·δ(sqrt(y-1))[x] else (guard(y<1,Λ(x:ℝ). 0))[x]"),
	Case("BranchedFibreJointMask","λ(y:ℝ). Λx. [0<x]·λ[x]·δ(x^2+1)[y]//λ[y]","ℝ→Distribution(ℝ)","λ(y:ℝ). Λ(x:ℝ). if 1<y then ([(guard(defined(sqrt(y-1)),0<-sqrt(y-1)))]·(2·sqrt(y-1))⁻¹)·δ(-sqrt(y-1))[x]+([(guard(defined(sqrt(y-1)),0<sqrt(y-1)))]·(2·sqrt(y-1))⁻¹)·δ(sqrt(y-1))[x] else if y<1 then 0 else 0·δ(0)[x]"),
	Case("BranchedFibreIrrational","graphFibreD(λ(x:ℝ).x^2+1,3)","Distribution(ℝ)","Λ(x:ℝ). (1/4·sqrt(2))·δ(-sqrt(2))[x]+(1/4·sqrt(2))·δ(sqrt(2))[x]"),
	Case("BranchedFibreIrrationalMask","(maskedGraphD(λ(x:ℝ).0<x,λ(x:ℝ).x^2+1))(3)","Distribution(ℝ)","Λ(x:ℝ). 0·δ(-sqrt(2))[x]+(1/4·sqrt(2))·δ(sqrt(2))[x]"),
	Case("BranchedFibreDown","λ(y:ℝ).graphFibreD(λ(x:ℝ).3-x^2,y)","ℝ→Distribution(ℝ)","λ(y:ℝ). Λ(x:ℝ). if y<3 then (2·sqrt(-y+3))⁻¹·δ(-sqrt(-y+3))[x]+(2·sqrt(-y+3))⁻¹·δ(sqrt(-y+3))[x] else (guard(3<y,Λ(x:ℝ). 0))[x]"),
	Case("BranchedFibreDownRoots","graphFibreD(λ(x:ℝ).3-x^2,1)","Distribution(ℝ)","Λ(x:ℝ). (1/4·sqrt(2))·δ(-sqrt(2))[x]+(1/4·sqrt(2))·δ(sqrt(2))[x]"),
	Case("BranchedFibreTranslated","λ(y:ℝ).graphFibreD(λ(x:ℝ).2*x^2-2*x+1,y)","ℝ→Distribution(ℝ)","λ(y:ℝ). Λ(x:ℝ). if 1/2<y then ((2·sqrt(y·(1/2)-1/4))⁻¹·(1/2))·δ(-sqrt(y·(1/2)-1/4)+1/2)[x]+((2·sqrt(y·(1/2)-1/4))⁻¹·(1/2))·δ(sqrt(y·(1/2)-1/4)+1/2)[x] else (guard(y<1/2,Λ(x:ℝ). 0))[x]"),
	Case("BranchedFibreFraction","graphFibreD(λ(x:ℝ).2*x^2-x-1,0)","Distribution(ℝ)","Λ(x:ℝ). 1/3·δ(-1/2)[x]+1/3·δ(1)[x]"),
	Case("BranchedFibreSourceHole","λ(y:ℝ).(maskedGraphD(λ(x:ℝ).0<1/x,λ(x:ℝ).x^2+1))(y)","ℝ→Distribution(ℝ)","λ(y:ℝ). Λ(x:ℝ). if 1<y then ([(guard(defined(sqrt(y-1)),0<(-sqrt(y-1))⁻¹))]·(2·sqrt(y-1))⁻¹)·δ(-sqrt(y-1))[x]+([(guard(defined(sqrt(y-1)),0<sqrt(y-1)⁻¹))]·(2·sqrt(y-1))⁻¹)·δ(sqrt(y-1))[x] else (guard(y<1,Λ(x:ℝ). 0))[x]"),
	Case("BranchedFibrePartial","λ(p:ℝ→𝔹).λ(y:ℝ).(maskedGraphD(p,λ(x:ℝ).x^2+1))(y)","(ℝ→𝔹)→ℝ→Distribution(ℝ)","λ(p:ℝ→𝔹). λ(y:{y:ℝ | defined(p)}). Λ(x:ℝ). if 1<y then ([p(-sqrt(y-1))]·(2·sqrt(y-1))⁻¹)·δ(-sqrt(y-1))[x]+([p(sqrt(y-1))]·(2·sqrt(y-1))⁻¹)·δ(sqrt(y-1))[x] else if y<1 then 0 else (guard(¬p(0),Λ(x:ℝ). 0·δ(0)[x]))[x]"),
	Case("BranchedFibreAbsent","λ(p:ℝ→𝔹).(maskedGraphD(p,λ(x:ℝ).x^2+1))(undefined(ℝ))","(ℝ→𝔹)→Distribution(ℝ)","λ(p:ℝ→𝔹). undefined(Distribution(ℝ))"),
	Case("BranchedFibreBadTarget","λ(y:ℝ).graphFibreD(λ(x:ℝ).x^2+1,1/y)","ℝ→Distribution(ℝ)","λ(y:ℝ). Λ(x:ℝ). if guard(y≠0,0<y∧y<1) then (2·sqrt(-1+y⁻¹))⁻¹·δ(-sqrt(-1+y⁻¹))[x]+(2·sqrt(-1+y⁻¹))⁻¹·δ(sqrt(-1+y⁻¹))[x] else (guard(guard(y≠0,y<0∨1<y),Λ(x:ℝ). 0))[x]"),
	Case("BranchedFibreMissing","graphFibreD(λ(x:ℝ).x^2+1,undefined(ℝ))","Distribution(ℝ)","undefined(Distribution(ℝ))"),
	Case("BranchedFibreTest","massD(weightD(λ(x:ℝ).x^2,(maskedGraphD(λ(x:ℝ).0<x,λ(x:ℝ).x^2+1))(3)))","ℝ","1/2·sqrt(2)"),
	Case("BranchedFibreSum","massD(weightD(λ(x:ℝ).1,graphFibreD(λ(x:ℝ).x^2+1,3)))","ℝ","1/2·sqrt(2)"),
	Case("BranchedFibreHigher","λ(h:ℕ→ℝ).graphFibreD(λ(x:ℝ).x^2+1,h(0))","(ℕ→ℝ)→Distribution(ℝ)","λ(h:ℕ→ℝ). Λ(x:ℝ). if 0<h(0)-1 then (2·sqrt(h(0)-1))⁻¹·δ(-sqrt(h(0)-1))[x]+(2·sqrt(h(0)-1))⁻¹·δ(sqrt(h(0)-1))[x] else (guard(h(0)-1<0,Λ(x:ℝ). 0))[x]"),
	Case("BranchedFibreControl","λ(y:ℝ).graphFibreD(λ(x:ℝ).x^4+1,y)","ℝ→Distribution(ℝ)","λ(y:ℝ). Λ(x:ℝ). λ[x]·δ(x^4+1)[y]//λ[y]"),
	Case("BranchedFibreProductWeight","λ(a:ℝ).λ(b:ℝ).scaleD(a*b⁻¹,δ((0:ℝ)))","ℝ→ℝ→Distribution(ℝ)","λ(a:ℝ). λ(b:ℝ). Λ(x:ℝ). (a·b⁻¹)·δ(0)[x]"),
	Case("BranchedFibreSumWeight","λ(a:ℝ).λ(b:ℝ).scaleD(a+b⁻¹,δ((0:ℝ)))","ℝ→ℝ→Distribution(ℝ)","λ(a:ℝ). λ(b:ℝ). Λ(x:ℝ). (a+b⁻¹)·δ(0)[x]"),
	Case("QuadraticAtomRegular","graphFibreD(λ(x:ℝ).x^2+1,5)","Distribution(ℝ)","Λ(x:ℝ). 1/4·δ(-2)[x]+1/4·δ(2)[x]"),
	Case("QuadraticAtomOutside","graphFibreD(λ(x:ℝ).x^2+1,0)","Distribution(ℝ)","Λ(x:ℝ). 0"),
	Case("QuadraticAtomVertex","graphFibreD(λ(x:ℝ).x^2+1,1)","Distribution(ℝ)","undefined(Distribution(ℝ))"),
	Case("QuadraticAtomReverse","graphFibreD(λ(x:ℝ).3-x^2,-1)","Distribution(ℝ)","Λ(x:ℝ). 1/4·δ(-2)[x]+1/4·δ(2)[x]"),
	Case("QuadraticAtomShift","graphFibreD(λ(x:ℝ).x^2+x,0)","Distribution(ℝ)","Λ(x:ℝ). 1·δ(-1)[x]+1·δ(0)[x]"),
	Case("QuadraticAtomOne","(maskedGraphD(λ(x:ℝ).0<x,λ(x:ℝ).x^2+1))(5)","Distribution(ℝ)","Λ(x:ℝ). 0·δ(-2)[x]+1/4·δ(2)[x]"),
	Case("QuadraticAtomBoth","(maskedGraphD(λ(x:ℝ).x≠0,λ(x:ℝ).x^2+1))(5)","Distribution(ℝ)","Λ(x:ℝ). 1/4·δ(-2)[x]+1/4·δ(2)[x]"),
	Case("QuadraticAtomNeither","(maskedGraphD(λ(x:ℝ).-1<x∧x<1,λ(x:ℝ).x^2+1))(5)","Distribution(ℝ)","Λ(x:ℝ). 0·δ(-2)[x]+0·δ(2)[x]"),
	Case("QuadraticAtomAtVertex","(maskedGraphD(λ(x:ℝ).0≤x,λ(x:ℝ).x^2+1))(1)","Distribution(ℝ)","undefined(Distribution(ℝ))"),
	Case("QuadraticAtomOffVertex","(maskedGraphD(λ(x:ℝ).0<x,λ(x:ℝ).x^2+1))(1)","Distribution(ℝ)","Λ(x:ℝ). 0·δ(0)[x]"),
	Case("QuadraticAtomEmpty","(maskedGraphD(λ(x:ℝ).0<1/x,λ(x:ℝ).x^2+1))(0)","Distribution(ℝ)","Λ(x:ℝ). 0"),
	Case("QuadraticAtomRootHole","(maskedGraphD(λ(x:ℝ).0<1/(x-2),λ(x:ℝ).x^2+1))(5)","Distribution(ℝ)","undefined(Distribution(ℝ))"),
	Case("QuadraticAtomVertexHole","(maskedGraphD(λ(x:ℝ).0<1/x,λ(x:ℝ).x^2+1))(1)","Distribution(ℝ)","guard(¬(0<0⁻¹),Λ(x:ℝ). 0·δ(0)[x])"),
	Case("QuadraticAtomMissingKernel","(maskedGraphD(undefined(ℝ→𝔹),λ(x:ℝ).x^2+1))(0)","Distribution(ℝ)","undefined(Distribution(ℝ))"),
	Case("QuadraticAtomMissingTarget","graphFibreD(λ(x:ℝ).x^2+1,undefined(ℝ))","Distribution(ℝ)","undefined(Distribution(ℝ))"),
	Case("QuadraticAtomIrrational","graphFibreD(λ(x:ℝ).x^2+1,3)","Distribution(ℝ)","Λ(x:ℝ). (1/4·sqrt(2))·δ(-sqrt(2))[x]+(1/4·sqrt(2))·δ(sqrt(2))[x]"),
	Case("QuadraticAtomQuartic","graphFibreD(λ(x:ℝ).x^4+1,5)","Distribution(ℝ)","Λ(x:ℝ). (graphFibreD(λ(x:ℝ). x^4+1,(5:ℝ)))[x]"),
	Case("QuadraticAtomWeight","massD(weightD(λ(x:ℝ).x^2,(maskedGraphD(λ(x:ℝ).0<x,λ(x:ℝ).x^2+1))(5)))","ℝ","1"),
	Case("QuadraticAtomWeightHole","massD(weightD(λ(x:ℝ).1/(x+2),(maskedGraphD(λ(x:ℝ).0<x,λ(x:ℝ).x^2+1))(5)))","ℝ","undefined(ℝ)"),
	Case("QuadraticAtomWeightZero","massD(weightD(λ(x:ℝ).1/x,(maskedGraphD(λ(x:ℝ).0<x,λ(x:ℝ).x^2+1))(1)))","ℝ","undefined(ℝ)"),
	Case("QuadraticAtomHigher","λ(p:ℝ→𝔹).(maskedGraphD(p,λ(x:ℝ).x^2+1))(5)","(ℝ→𝔹)→Distribution(ℝ)","λ(p:ℝ→𝔹). Λ(x:ℝ). ([p(-2)]·(1/4))·δ(-2)[x]+([p(2)]·(1/4))·δ(2)[x]"),
	Case("QuadraticAtomHigherAbsent","λ(h:ℕ→(ℝ→𝔹)).(maskedGraphD(h(0),λ(x:ℝ).x^2+1))(0)","(ℕ→ℝ→𝔹)→Distribution(ℝ)","λ(h:{h:ℕ→ℝ→𝔹 | (0∈domain(h))}). Λ(x:ℝ). 0"),
	Case("QuadraticAtomFunction","λ(y:ℝ).graphFibreD(λ(x:ℝ).x^2+1,y)","ℝ→Distribution(ℝ)","λ(y:ℝ). Λ(x:ℝ). if 1<y then (2·sqrt(y-1))⁻¹·δ(-sqrt(y-1))[x]+(2·sqrt(y-1))⁻¹·δ(sqrt(y-1))[x] else (guard(y<1,Λ(x:ℝ). 0))[x]"),
	Case("QuadraticAtomJoint","(λ(y:ℝ). Λx. λ[x]·δ(x^2+1)[y]//λ[y])(5)","Distribution(ℝ)","Λ(x:ℝ). 1/4·δ(-2)[x]+1/4·δ(2)[x]"),
	Case("QuadraticAtomJointGuard","(λ(y:ℝ). Λx. [0<x]·λ[x]·δ(x^2+1)[y]//λ[y])(5)","Distribution(ℝ)","Λ(x:ℝ). 0·δ(-2)[x]+1/4·δ(2)[x]"),
	Case("FibreMarginalWindow","λ(y:ℝ).∫dx λ[x]·δ(x^2+1)[y]·[0<x<1]//λ[y]","ℝ→ℝ","λ(y:ℝ). [1<y∧y<2]·(sqrt(y-1)⁻¹·(1/2))"),
	Case("FibreMarginalWindowVertex","(λ(y:ℝ).∫dx λ[x]·δ(x^2+1)[y]·[0<x<1]//λ[y])(1)","ℝ","0"),
	Case("FibreMarginalWindowEdge","(λ(y:ℝ).∫dx λ[x]·δ(x^2+1)[y]·[0<x<1]//λ[y])(2)","ℝ","0"),
	Case("FibreMarginalWindowInterior","(λ(y:ℝ).∫dx λ[x]·δ(x^2+1)[y]·[0<x<1]//λ[y])(5/4)","ℝ","1"),
	Case("FibreMarginalHalf","massD((maskedGraphD(λ(x:ℝ).0<x,λ(x:ℝ).x^2+1))(5))","ℝ","1/4"),
	Case("FibreMarginalNeither","massD((maskedGraphD(λ(x:ℝ).1<x∧x<2,λ(x:ℝ).x^2+1))(5))","ℝ","0"),
	Case("FibreMarginalBoth","massD((maskedGraphD(λ(x:ℝ).-2≤x∧x≤2,λ(x:ℝ).x^2+1))(5))","ℝ","1/2"),
	Case("FibreMarginalExcluded","massD((maskedGraphD(λ(x:ℝ).x≠0,λ(x:ℝ).x^2+1))(1))","ℝ","0"),
	Case("FibreMarginalIncluded","massD((maskedGraphD(λ(x:ℝ).0≤x,λ(x:ℝ).x^2+1))(1))","ℝ","undefined(ℝ)"),
	Case("FibreMarginalUnevaluatedHole","massD((maskedGraphD(λ(x:ℝ).0<1/x,λ(x:ℝ).x^2+1))(0))","ℝ","0"),
	Case("FibreMarginalRootHole","massD((maskedGraphD(λ(x:ℝ).0<1/(x-2),λ(x:ℝ).x^2+1))(5))","ℝ","undefined(ℝ)"),
	Case("FibreMarginalDown","massD((maskedGraphD(λ(x:ℝ).x<0,λ(x:ℝ).3-x^2))(-1))","ℝ","1/4"),
	Case("FibreMarginalTranslated","massD((maskedGraphD(λ(x:ℝ).0≤x,λ(x:ℝ).x^2+x))(0))","ℝ","1"),
	Case("FibreMarginalIrrational","massD((maskedGraphD(λ(x:ℝ).0<x,λ(x:ℝ).x^2+1))(3))","ℝ","1/4·sqrt(2)"),
	Case("FibreMarginalPartial","λ(p:ℝ→𝔹).λ(y:ℝ).massD((maskedGraphD(p,λ(x:ℝ).x^2+1))(y))","(ℝ→𝔹)→ℝ→ℝ"),
	Case("FibreMarginalHigher","λ(h:ℕ→(ℝ→𝔹)).massD((maskedGraphD(h(0),λ(x:ℝ).x^2+1))(0))","(ℕ→ℝ→𝔹)→ℝ"),
	Case("FibreMarginalMissing","massD((maskedGraphD(λ(x:ℝ).0<x,λ(x:ℝ).x^2+1))(undefined(ℝ)))","ℝ","undefined(ℝ)"),
	Case("FibreMarginalConstant","λ(y:ℝ).massD((maskedGraphD(λ(x:ℝ).0<x,λ(x:ℝ).1))(y))","ℝ→ℝ"),
	Case("FibreMarginalQuartic","λ(y:ℝ).massD((maskedGraphD(λ(x:ℝ).0<x,λ(x:ℝ).x^4+1))(y))","ℝ→ℝ"),
	Case("ActiveGuardStrictRoot","λ(y:ℝ).densityAtD(pushforwardOnD(λ(x:ℝ).0<x,λ(x:ℝ).x^2+1),y)","ℝ→ℝ","λ(y:ℝ). [1<y]·(sqrt(y-1)⁻¹·(1/2))"),
	Case("ActiveGuardIncludedRoot","λ(y:ℝ).densityAtD(pushforwardOnD(λ(x:ℝ).0≤x,λ(x:ℝ).x^2+1),y)","ℝ→ℝ"),
	Case("ActiveGuardHole","λ(y:ℝ).densityAtD(pushforwardOnD(λ(x:ℝ).0<1/(x-2),λ(x:ℝ).x^2+1),y)","ℝ→ℝ","λ(y:{y:ℝ | y<1∨sqrt(y-1)≠2}). [5<y]·(sqrt(y-1)⁻¹·(1/2))"),
	Case("ClosedSquareDensity","λ(y:ℝ).densityAtD(Λz. ∫dx λ[x]·δ((1-2*x)^2)[z],y)","ℝ→ℝ","λ(y:{y:ℝ | y≠0}). [0≤y]·(sqrt(y)⁻¹·(1/2))"),
	Case("ClosedSquareMass","λ(y:ℝ).∫dx λ[x]·δ((1-2*x)^2)[y]//λ[y]","ℝ→ℝ","λ(y:{y:ℝ | y≠0}). [0≤y]·(sqrt(y)⁻¹·(1/2))"),
	Case("ClosedSquareMissing","densityAtD(pushforwardOnD(λ(x:ℝ).true,λ(x:ℝ).(x/3-1)*(x/3-1)),undefined(ℝ))","ℝ","undefined(ℝ)"),
	Case("ClosedSquareRational","densityAtD(pushforwardOnD(λ(x:ℝ).true,λ(x:ℝ).(x/3-1)*(x/3-1)),4)","ℝ","3/2"),
	Case("NativeTruePartial","pushforwardOnD(λ(x:ℝ).true,λ(x:ℝ).x⁻¹)","Distribution(ℝ)"),
	Case("WeightedAbsObservation","λ(z:ℝ). densityAtD(Λy. ∫dx λ[x]·δ(x²)[y]·abs(x),z)","ℝ→ℝ","λ(z:ℝ). [0<z]"),
	Case("WeightedSquareSource","bindD(weightD(λ(x:ℝ).abs(x),lebesgueD()),λ(x:ℝ).δ(x*x))","Distribution(ℝ)","Λ(y:ℝ). [0<y]·λ[y]"),
	Case("WeightedSquareAsymmetric","Λy. ∫dx λ[x]·δ(x²)[y]·(x*(x+1))^2","Distribution(ℝ)"),
	Case("WeightedSquareChanging","integralD(λ(x:ℝ).scaleD(x²*(x²-1)*(1+x)^2,δ(x²)))","Distribution(ℝ)"),
	Case("WeightedSquareMasked","Λy. ∫dx ([0<x]·(1+x²))·λ[x]·δ(x²)[y]","Distribution(ℝ)"),
	Case("WeightedSquareNegative","integralD(λ(x:ℝ).scaleD(-x²,δ(x*x)))","Distribution(ℝ)"),
	Case("WeightedSquareCancels","Λy. ∫dx λ[x]·δ(x²)[y]·x","Distribution(ℝ)"),
	Case("WeightedSquareCritical","integralD(λ(x:ℝ).scaleD(1+x²,δ(x²)))","Distribution(ℝ)"),
	Case("WeightedSquarePartial","integralD(λ(x:ℝ).scaleD(abs((x-1)⁻¹)*x²,δ(x²)))","Distribution(ℝ)"),
	Case("SquareChartShifted","Λy. ∫dx λ[x]·δ((2*x+1)^2)[y]·[0<x<1]","Distribution(ℝ)"),
	Case("SquareChartOverlap","Λy. ∫dx λ[x]·δ(x²)[y]·[x≠0∧-2<x]","Distribution(ℝ)"),
	Case("SquareChartBoth","Λy. ∫dx λ[x]·δ((1-2*x)^2)[y]·[2*x≠1]","Distribution(ℝ)","Λ(y:ℝ). ([0<y]·(sqrt(y)⁻¹·(1/2)))·λ[y]"),
	Case("SquareChartRational","pushforwardOnD(λ(x:ℝ).x<3,λ(x:ℝ).(x/3-1)*(x/3-1))","Distribution(ℝ)"),
	Case("SquareChartScaledPuncture","Λy. ∫dx λ[x]·δ((x/3-1)^2)[y]·[x≠3]","Distribution(ℝ)","Λ(y:ℝ). ([0<y]·(3·sqrt(y)⁻¹))·λ[y]"),
	Case("SquareChartWrongPuncture","pushforwardOnD(λ(x:ℝ).x≠0,λ(x:ℝ).(x/3-1)^2)","Distribution(ℝ)"),
	Case("SquareChartBare","Λy. ∫dx λ[x]·δ(x²)[y]·[x≠0]","Distribution(ℝ)","Λ(y:ℝ). ([0<y]·sqrt(y)⁻¹)·λ[y]"),
	Case("SquareChartActive","Λy. ∫dx λ[x]·δ((1-2*x)^2)[y]·[0<x]","Distribution(ℝ)"),
	Case("SquareChartPartial","pushforwardOnD(λ(x:ℝ).0<(x+2)⁻¹,λ(x:ℝ).(x/3-1)^2)","Distribution(ℝ)"),
	Case("AffineSquareSymbolic","λ[x]·δ((2*x+1)^2)[y]//λ[y]","Distribution(ℝ)"),
	Case("AffineSquareIncreasing","(λ(y:ℝ). λ[x]·δ((2*x+1)^2)[y]//λ[y])(9)","Distribution(ℝ)","Λ(x:ℝ). 1/12·δ(-2)[x]+1/12·δ(1)[x]"),
	Case("AffineSquareDecreasing","(λ(y:ℝ). λ[x]·δ((1-2*x)^2)[y]//λ[y])(9)","Distribution(ℝ)","Λ(x:ℝ). 1/12·δ(-1)[x]+1/12·δ(2)[x]"),
	Case("AffineSquareMasked","(λ(y:ℝ). [0<x]·λ[x]·δ((1-2*x)^2)[y]//λ[y])(9)","Distribution(ℝ)","Λ(x:ℝ). 0·δ(-1)[x]+1/12·δ(2)[x]"),
	Case("AffineSquareExcluded","(λ(y:ℝ). [2*x≠1]·λ[x]·δ((1-2*x)^2)[y]//λ[y])(0)","Distribution(ℝ)","Λ(x:ℝ). 0·δ(1/2)[x]"),
	Case("AffineSquareCritical","(λ(y:ℝ). λ[x]·δ((1-2*x)^2)[y]//λ[y])(0)","Distribution(ℝ)","undefined(Distribution(ℝ))"),
	Case("AffineSquareNegative","(λ(y:ℝ). λ[x]·δ((1-2*x)^2)[y]//λ[y])(-1)","Distribution(ℝ)","Λ(x:ℝ). 0"),
	Case("AffineSquareMass","(λ(y:ℝ). ∫dx λ[x]·δ((2*x+1)^2)[y]//λ[y])(9)","ℝ","1/6"),
	Case("AffineSquareInterior","densityAtD(Λy. ∫dx λ[x]·δ((2*x+1)^2)[y]·[0<x],9)","ℝ","1/12"),
	Case("AffineSquareActiveDensity","densityAtD(pushforwardOnD(λ(x:ℝ).x<0,λ(x:ℝ).(2*x+1)^2),0)","ℝ","undefined(ℝ)"),
	Case("AffineSquareExcludedDensity","densityAtD(pushforwardOnD(λ(x:ℝ).0<x,λ(x:ℝ).(2*x+1)^2),0)","ℝ","0"),
	Case("AffineSquareEmptyDensity","densityAtD(pushforwardOnD(λ(x:ℝ).0<x⁻¹,λ(x:ℝ).x^2),-1)","ℝ","0"),
	Case("AffineSquarePartialDensity","densityAtD(pushforwardOnD(λ(x:ℝ).0<(x+2)⁻¹,λ(x:ℝ).(2*x+1)^2),9)","ℝ","undefined(ℝ)"),
	Case("AffineSquareRationalProduct","λ[x]·δ((x/3-1)*(x/3-1))[y]//λ[y]","Distribution(ℝ)"),
	Case("AffineSquareRationalAt","(λ(y:ℝ). λ[x]·δ((x/3-1)*(x/3-1))[y]//λ[y])(4)","Distribution(ℝ)","Λ(x:ℝ). 3/4·δ(-3)[x]+3/4·δ(9)[x]"),
	Case("AffineSquareMissingQuery","densityAtD(pushforwardOnD(λ(x:ℝ).false,λ(x:ℝ).(2*x+1)^2),undefined(ℝ))","ℝ","undefined(ℝ)"),
	Case("AffineSquarePredicate","λ(p:ℝ→𝔹).densityAtD(pushforwardOnD(p,λ(x:ℝ).(2*x+1)^2),-1)","(ℝ→𝔹)→ℝ"),
	Case("AffineSquareZeroSlope","λ[x]·δ((0*x+2)^2)[y]//λ[y]","Distribution(ℝ)"),
	Case("AffineOddSymbolic","λ[x]·δ((2*x+1)^3)[y]//λ[y]","Distribution(ℝ)"),
	Case("AffineOddRational","λ[x]·δ((x/2-1)^3)[y]//λ[y]","Distribution(ℝ)","(2·(3·cbrt(y)^2)⁻¹)·δ(2·cbrt(y)+2)[x]"),
	Case("AffineOddRationalAt","(λ(y:ℝ). (λ[x]·δ((x/2-1)^3)[y])//λ[y])(8)","Distribution(ℝ)","Λ(x:ℝ). 1/6·δ(6)[x]"),
	Case("AffineOddIncreasing","(λ(y:ℝ). (λ[x]·δ((2*x+1)^3)[y])//λ[y])(8)","Distribution(ℝ)","Λ(x:ℝ). 1/24·δ(1/2)[x]"),
	Case("AffineOddDecreasing","(λ(y:ℝ). (λ[x]·δ((1-2*x)^3)[y])//λ[y])(-8)","Distribution(ℝ)","Λ(x:ℝ). 1/24·δ(3/2)[x]"),
	Case("AffineOddFifth","(λ(y:ℝ). (λ[x]·δ((3*x-2)^5)[y])//λ[y])(-32)","Distribution(ℝ)","Λ(x:ℝ). 1/240·δ(0)[x]"),
	Case("AffineOddMass","(λ(y:ℝ). ∫dx λ[x]·δ((1-2*x)^3)[y]//λ[y])(-8)","ℝ","1/24"),
	Case("AffineOddCritical","(λ(y:ℝ). (λ[x]·δ((2*x+1)^3)[y])//λ[y])(0)","Distribution(ℝ)","undefined(Distribution(ℝ))"),
	Case("AffineOddExcluded","(λ(y:ℝ). [2*x≠-1]·λ[x]·δ((2*x+1)^3)[y]//λ[y])(0)","Distribution(ℝ)","Λ(x:ℝ). 0·δ(-1/2)[x]"),
	Case("AffineOddCapture","(λ(t:ℝ).maskedGraphD(λ(x:ℝ).x<t,λ(x:ℝ).(2*x+1)^3)(t))(8)","Distribution(ℝ)","Λ(x:ℝ). 1/24·δ(1/2)[x]"),
	Case("AffineOddHole","densityAtD(pushforwardOnD(λ(x:ℝ).0<(2*x-1)⁻¹,λ(x:ℝ).(2*x+1)^3),8)","ℝ","undefined(ℝ)"),
	Case("AffineOddMissingDensity","densityAtD(pushforwardOnD(λ(x:ℝ).false,λ(x:ℝ).(2*x+1)^3),undefined(ℝ))","ℝ","undefined(ℝ)"),
	Case("AffineOddActiveDensity","densityAtD(pushforwardOnD(λ(x:ℝ).x<0,λ(x:ℝ).(2*x+1)^3),0)","ℝ","0⁻¹"),
	Case("AffineOddExcludedDensity","densityAtD(pushforwardOnD(λ(x:ℝ).0<x,λ(x:ℝ).(2*x+1)^3),0)","ℝ","0"),
	Case("AffineOddInterior","densityAtD(Λy. ∫dx λ[x]·δ((2*x+1)^3)[y]·[0<x<1],8)","ℝ","1/24"),
	Case("AffineOddChart","Λy. ∫dx λ[x]·δ((2*x+1)^3)[y]·[2*x≠-1]","Distribution(ℝ)"),
	Case("AffineOddCriticalSource","Λy. ∫dx λ[x]·δ((2*x+1)^3)[y]·[x≠0]","Distribution(ℝ)"),
	Case("OddNonAffineSource","λ[x]·δ((x²+1)^3)[y]//λ[y]","Distribution(ℝ)","λ[x]·δ((x^2+1)^3)[y]//λ[y]"),
	Case("QuarticGraph","λ[x]·δ(x^4)[y]//λ[y]","Distribution(ℝ)","λ[x]·δ(x^4)[y]//λ[y]"),
	Case("MaskedJointSymbolic","[0≤x<1]·λ[x]·δ(1-2*x)[y]//λ[y]","Distribution(ℝ)","([y≤1∧-1<y]·(1/2))·δ(-y·(1/2)+1/2)[x]"),
	Case("MaskedJointIncluded","(λ(y:ℝ). (δ(1-2*x)[y]·([0≤x<1]·λ[x]))//λ[y])(1)","Distribution(ℝ)","Λ(x:ℝ). 1/2·δ(0)[x]"),
	Case("MaskedJointExcluded","(λ(y:ℝ). (λ[x]·δ(1-2*x)[y]·[0≤x<1])//λ[y])(-1)","Distribution(ℝ)","Λ(x:ℝ). 0·δ(1)[x]"),
	Case("MaskedJointMass","∫dx [x≠0]·λ[x]·δ(2*x+1)[y]//λ[y]","ℝ","[y≠1]·(1/2)"),
	Case("MaskedJointMissingWeight","(λ(y:ℝ). ∫dx ([0<x⁻¹]·λ[x]·δ(2*x+1)[y])//λ[y])(1)","ℝ","undefined(ℝ)"),
	Case("MaskedJointPartialElsewhere","(λ(y:ℝ). ∫du ([0<u⁻¹]·λ[u]·δ(2*u+1)[y])//λ[y])(3)","ℝ","1/2"),
	Case("MaskedJointHoleDensity","(λ(y:ℝ).densityAtD(([0≤x<1]·λ[x]·δ(1-2*x)[y])//λ[y],1))(-1)","ℝ","0"),
	Case("MaskedJointActiveDensity","(λ(y:ℝ).densityAtD(([0≤x<1]·λ[x]·δ(1-2*x)[y])//λ[y],0))(1)","ℝ","undefined(ℝ)"),
	Case("MaskedJointPredicate","λ(p:ℝ→𝔹).maskedGraphD(p,λ(x:ℝ).2*x+1)(3)","(ℝ→𝔹)→Distribution(ℝ)"),
	Case("MaskedMissingTarget","(λ(y:ℝ). (λ[x]·δ(x+1)[y]·[0<x])//λ[y])(undefined(ℝ))","Distribution(ℝ)","undefined(Distribution(ℝ))"),
	Case("MaskedCapture","λ(y:ℝ).maskedGraphD(λ(u:ℝ).u<y,λ(u:ℝ).u^3)(y)","ℝ→Distribution(ℝ)"),
	Case("MaskedSquareSymbolic","λ[x]·δ(x²)[y]·[0<x]//λ[y]","Distribution(ℝ)"),
	Case("MaskedSquareFour","(λ(y:ℝ). [0<x]·λ[x]·δ(x²)[y]//λ[y])(4)","Distribution(ℝ)","Λ(x:ℝ). 0·δ(-2)[x]+1/4·δ(2)[x]"),
	Case("MaskedSquareProduct","(λ(y:ℝ). ∫dx [0<x]·λ[x]·δ(x*x)[y]//λ[y])(4)","ℝ","1/4"),
	Case("MaskedSquareBoth","(λ(y:ℝ). ∫dx [0<x²]·λ[x]·δ(x²)[y]//λ[y])(4)","ℝ","1/2"),
	Case("MaskedSquareExcluded","(λ(y:ℝ). [0<x]·λ[x]·δ(x²)[y]//λ[y])(0)","Distribution(ℝ)","Λ(x:ℝ). 0·δ(0)[x]"),
	Case("MaskedSquareCritical","(λ(y:ℝ). [0≤x]·λ[x]·δ(x²)[y]//λ[y])(0)","Distribution(ℝ)","undefined(Distribution(ℝ))"),
	Case("MaskedSquareMissingAtZero","(λ(y:ℝ). [0<x⁻¹]·λ[x]·δ(x²)[y]//λ[y])(0)","Distribution(ℝ)","undefined(Distribution(ℝ))"),
	Case("MaskedSquareNegative","(λ(y:ℝ). [0<x⁻¹]·λ[x]·δ(x²)[y]//λ[y])(-1)","Distribution(ℝ)","Λ(x:ℝ). 0"),
	Case("MaskedSquareMissingNegativeRoot","(λ(y:ℝ). ∫dx [0<(x+2)⁻¹]·λ[x]·δ(x²)[y]//λ[y])(4)","ℝ","undefined(ℝ)"),
	Case("MaskedSquareMissingPositiveRoot","(λ(y:ℝ). ∫dx [0<(x-2)⁻¹]·λ[x]·δ(x²)[y]//λ[y])(4)","ℝ","undefined(ℝ)"),
	Case("MaskedSquarePredicate","λ(p:ℝ→𝔹).maskedGraphD(p,λ(x:ℝ).x*x)(-1)","(ℝ→𝔹)→Distribution(ℝ)"),
	Case("MaskedSquareMissingQuery","(λ(y:ℝ). [0<x]·λ[x]·δ(x²)[y]//λ[y])(undefined(ℝ))","Distribution(ℝ)","undefined(Distribution(ℝ))"),
	Case("PartialBracketProduct","defined(([guard(true,false)]·2)·(0:ℝ)⁻¹)","𝔹","true"),
	Case("TypedBracketProduct","defined(([guard(true,false)]:ℝ)·(0:ℝ)⁻¹)","𝔹","true"),
	Case("StrictBracketProduct","defined(mulR([guard(true,false)],(0:ℝ)⁻¹))","𝔹","false"),
	Case("JointAffineSymbolic","λ[x]·δ(2*x+1)[y]//λ[y]","Distribution(ℝ)","1/2·δ(y·(1/2)-1/2)[x]"),
	Case("JointAffineDecreasing","(λ(y:ℝ). (λ[x]·δ(1-2*x)[y])//λ[y])(5)","Distribution(ℝ)","Λ(x:ℝ). 1/2·δ(-2)[x]"),
	Case("JointAffineFraction","(λ(v:ℝ). (δ((3/2)*u-1)[v]·λ[u])//λ[v])(2)","Distribution(ℝ)","Λ(x:ℝ). 2/3·δ(2)[x]"),
	Case("JointAffineMass","∫dx λ[x]·δ(1-2*x)[y]//λ[y]","ℝ","1/2"),
	Case("JointAffineMassDomain","λ(t:ℝ).massD(graphFibreD(λ(x:ℝ).1-2*x,t⁻¹))","ℝ→ℝ","λ(t:{t:ℝ | t≠0}). (1/2:ℝ)"),
	Case("JointAffineMissing","(λ(y:ℝ). (λ[x]·δ(1-2*x)[y])//λ[y])(undefined(ℝ))","Distribution(ℝ)","undefined(Distribution(ℝ))"),
	Case("JointAffineMassMissing","(λ(y:ℝ). ∫dx λ[x]·δ(1-2*x)[y]//λ[y])(undefined(ℝ))","ℝ","undefined(ℝ)"),
	Case("JointAffineAtAtom","(λ(y:ℝ).densityAtD((λ[x]·δ(1-2*x)[y])//λ[y],-2))(5)","ℝ","undefined(ℝ)"),
	Case("JointAffineOffAtom","(λ(y:ℝ).densityAtD((λ[x]·δ(1-2*x)[y])//λ[y],2))(5)","ℝ","0"),
	Case("JointConstant","λ[x]·δ((3:ℝ))[y]//λ[y]","Distribution(ℝ)","λ[x]·δ((3:ℝ))[y]//λ[y]"),
	Case("SquareGraph","λ[x]·δ(x²)[y]//λ[y]","Distribution(ℝ)"),
	Case("SquareGraphMass","massD((λ[x]·δ(x²)[y])//λ[y])","ℝ","[0≤y]·sqrt(y)⁻¹"),
	Case("SquareGraphIntegral","∫dx λ[x]·δ(x²)[y]//λ[y]","ℝ","[0≤y]·sqrt(y)⁻¹"),
	Case("SquareGraphMassZero","(λ(y:ℝ).∫dx λ[x]·δ(x²)[y]//λ[y])(0)","ℝ","0⁻¹"),
	Case("SquareGraphMassMissing","(λ(y:ℝ).∫dx λ[x]·δ(x²)[y]//λ[y])(undefined(ℝ))","ℝ","undefined(ℝ)"),
	Case("IdentityGraphMask","densityAtD(Λy. ∫dx λ[x]·δ(x)[y]·[x≠0],0)","ℝ","0"),
	Case("IdentityGraphInside","densityAtD(Λy. ∫dx λ[x]·δ(x)[y]·[x≠0],2)","ℝ","1"),
	Case("RestrictedSquare","Λy. ∫dx λ[x]·δ(x²)[y]·[0<x<1]","Distribution(ℝ)","Λ(y:ℝ). ([0<y∧y<1]·(sqrt(y)⁻¹·(1/2)))·λ[y]"),
	Case("SquareProductChart","Λz. ∫du [0<u<1]·δ(u*u)[z]·λ[u]","Distribution(ℝ)","Λ(y:ℝ). ([0<y∧y<1]·(sqrt(y)⁻¹·(1/2)))·λ[y]"),
	Case("NestedPositiveChart","δ(Λy. ∫dx λ[x]·δ(x²)[y]·[0<x<1])","Distribution(Distribution(ℝ))"),
	Case("CriticalSquareSource","Λy. ∫dx λ[x]·δ(x²)[y]·[0≤x<1]","Distribution(ℝ)"),
	Case("LegacyPositiveChart","Λy. ([0<y∧y<1]·(sqrt(y)⁻¹·(1/2)))·λ₊[y]","Distribution(ℝ)","Λ(y:ℝ). ([0<y∧y<1]·(sqrt(y)⁻¹·(1/2)))·λ[y]"),
	Case("LegacyPositiveMass","massD(Λy. ([0<y∧y<1]·(sqrt(y)⁻¹·(1/2)))·λ₊[y])","ℝ","1"),
	Case("PositiveChartMass","massD(Λ(y:ℝ). ([0<y∧y<1]·(sqrt(y)⁻¹·(1/2)))·λ[y])","ℝ","1"),
	Case("PositiveChartInterior","densityAtD(Λ(y:ℝ). ([0<y∧y<1]·(sqrt(y)⁻¹·(1/2)))·λ[y],1/4)","ℝ","1"),
	Case("PositiveChartEndpoint","densityAtD(Λ(y:ℝ). ([0<y∧y<1]·(sqrt(y)⁻¹·(1/2)))·λ[y],0)","ℝ","0"),
	Case("PositiveLebesgue","λ₊[y]","Distribution(ℝ)","[0<y]·λ[y]"),
	Case("PositiveLebesgueDensity","densityAtD(positiveLebesgueD(),1)","ℝ","1"),
	Case("PositiveLebesgueZero","densityAtD(positiveLebesgueD(),0)","ℝ","0"),
	Case("RestrictedSquareDensity","λ(y:ℝ).densityAtD(Λy. ∫dx λ[x]·δ(x²)[y]·[0<x<1],y)","ℝ→ℝ"),
	Case("RestrictedSquareMass","massD(Λy. ∫dx λ[x]·δ(x²)[y]·[0<x<1])","ℝ","1"),
	Case("RestrictedSquareInterior","densityAtD(Λy. ∫dx λ[x]·δ(x²)[y]·[0<x<1],1/4)","ℝ","1"),
	Case("RestrictedSquareCritical","densityAtD(Λy. ∫dx λ[x]·δ(x²)[y]·[0<x<1],0)","ℝ","0"),
	Case("RestrictedSquareEndpoint","densityAtD(Λy. ∫dx λ[x]·δ(x²)[y]·[0<x<1],1)","ℝ","0"),
	Case("RestrictedSquareNegative","densityAtD(Λy. ∫dx λ[x]·δ(x²)[y]·[0<x<1],-1)","ℝ","0"),
	Case("RestrictedSquarePartial","densityAtD(Λy. ∫dx λ[x]·δ(x²)[y]·[0<x<1],undefined(ℝ))","ℝ","undefined(ℝ)"),
	Case("RestrictedSquareProduct","densityAtD(Λv. ∫du [0<u<1]·δ(u*u)[v]·λ[u],1/4)","ℝ","1"),
	Case("RestrictedRatio","(λ(v:ℝ).(∫du λ[u]·δ(u²)[v]·[0<u<1])//λ[v])(1/4)","ℝ","1"),
	Case("RestrictedHigherType","Λ(y:Distribution(ℝ)). ∫dx λ[x]·δ(δ(x))[y]·[x<1]","Distribution(Distribution(ℝ))"),
	Case("RestrictedCubic","densityAtD(Λy. ∫dx λ[x]·δ(x³)[y]·[0<x<1],1/4)","ℝ"),
	Case("ExplicitRestrictedBind","bindD(lebesgueD(),λ(x:ℝ).scaleD([0<x<1],δ(x²)))","Distribution(ℝ)"),
	Case("ExplicitBindQuarter","densityAtD(bindD(lebesgueD(),λ(x:ℝ).scaleD([0<x<1],δ(x²))),1/4)","ℝ","1"),
	Case("ExplicitWeightedBind","densityAtD(bindD(weightD(λ(x:ℝ).[0<x<1],lebesgueD()),λ(x:ℝ).δ(x*x)),1/4)","ℝ","1"),
	Case("ExplicitAtomIntegral","densityAtD(integralD(λ(x:ℝ).scaleD([0<x<1],δ(x²))),0)","ℝ","0"),
	Case("ExplicitIdentityRows","densityAtD(integralD(λ(x:ℝ).scaleD([0<x<1],δ(x))),1/2)","ℝ","1"),
	Case("ExplicitCubicRows","integralD(λ(x:ℝ).scaleD([0<x<1],δ(x³)))","Distribution(ℝ)"),
	Case("PartialDiracRows","bindD(lebesgueD(),λ(x:ℝ).scaleD([0<x<1],δ(x⁻¹)))","Distribution(ℝ)"),
	Case("TotalRowsPuncture","densityAtD(bindD(lebesgueD(),λ(x:ℝ).scaleD([x≠2],δ(x))),2)","ℝ","0"),
	Case("TotalRowsAffine","integralD(λ(x:ℝ).scaleD([-2≤x<3],δ(2*x+1)))","Distribution(ℝ)"),
	Case("TotalRowsMaskedInverse","bindD(weightD(λ(x:ℝ).[x≠2],lebesgueD()),λ(x:ℝ).δ([x≠0]·x⁻¹))","Distribution(ℝ)"),
	Case("TotalRowsPositiveDenominator","integralD(λ(x:ℝ).scaleD([x≠0],δ((1+x²)⁻¹)))","Distribution(ℝ)"),
	Case("TotalRowsFreeParameter","integralD(λ(x:ℝ).scaleD([x≠z],δ(x+z)))","Distribution(ℝ)"),
	Case("PartialRowPredicate","bindD(lebesgueD(),λ(x:ℝ).scaleD([0<x⁻¹],δ(x)))","Distribution(ℝ)"),
	Case("TotalRowsGuardedPredicate","densityAtD(integralD(λ(x:ℝ).scaleD([x=0∨0<x⁻¹],δ(x))),0)","ℝ","1"),
	Case("PartialRowGuardTooLate","integralD(λ(x:ℝ).scaleD([0<x⁻¹∧x≠0],δ(x)))","Distribution(ℝ)"),
	Case("PartialRowOffSupport","integralD(λ(x:ℝ).scaleD([x≠0],δ(x⁻¹)))","Distribution(ℝ)"),
	Case("AffineRowMass","massD(integralD(λ(x:ℝ).scaleD([-2≤x<3],δ(2*x+1))))","ℝ","5"),
	Case("AffineChartUnrestricted","Λy. ∫dx λ[x]·δ(2*x+1)[y]","Distribution(ℝ)","Λ(y:ℝ). 1/2·λ[y]"),
	Case("AffineChartBareIntegral","densityAtD(integralD(λ(x:ℝ).δ(1-2*x)),3)","ℝ","1/2"),
	Case("AffineChartIncreasing","Λy. ∫dx λ[x]·δ(2*x+1)[y]·[0<x<1]","Distribution(ℝ)","Λ(y:ℝ). ([1<y∧y<3]·(1/2))·λ[y]"),
	Case("AffineChartDecreasing","Λy. ∫dx λ[x]·δ(1-2*x)[y]·[0≤x<1]","Distribution(ℝ)","Λ(y:ℝ). ([y≤1∧-1<y]·(1/2))·λ[y]"),
	Case("AffineChartIncluded","densityAtD(Λy. ∫dx λ[x]·δ(1-2*x)[y]·[0≤x<1],1)","ℝ","1/2"),
	Case("AffineChartExcluded","densityAtD(Λy. ∫dx λ[x]·δ(1-2*x)[y]·[0≤x<1],-1)","ℝ","0"),
	Case("AffineChartHole","densityAtD(Λy. ∫dx λ[x]·δ(2*x+1)[y]·[x≠0],1)","ℝ","0"),
	Case("AffineChartRational","densityAtD(Λy. ∫dx λ[x]·δ((3/2)*x-1)[y]·[0≤x<1],-1)","ℝ","2/3"),
	Case("AffineChartParameter","Λy. ∫dx λ[x]·δ(1-2*x)[y]·[x≠z]","Distribution(ℝ)"),
	Case("ConstantGraph","Λy. ∫dx λ[x]·δ((3:ℝ))[y]·[0<x<1]","Distribution(ℝ)"),
	Case("PartialAffinePredicate","Λy. ∫dx λ[x]·δ(1-2*x)[y]·[0<x⁻¹]","Distribution(ℝ)"),
	Case("NativeTotalMapMass","massD(Λy. ∫dx λ[x]·δ((1+x²)⁻¹)[y]·[0<x<1])","ℝ","1"),
	Case("NativePartialMapMass","massD(Λy. ∫dx λ[x]·δ(x⁻¹)[y]·[0<x<1])","ℝ"),
	Case("CubicMarginal","∫du λ[u]·δ(u^3)[v]//λ[v]","ℝ"),
	Case("IndirectCubicMarginal","(λ(d:Distribution(ℝ)).massD(d))((λ[x]·δ(x^3)[y])//λ[y])","ℝ"),
	Case("CapturedGraphQuery","λ(y:ℝ).graphFibreD(λ(x:ℝ).x+y,y)","ℝ→Distribution(ℝ)"),
	Case("StrictConstantAtom","massD(Λ(x:ℝ).undefined(ℝ)·δ(1)[x])","ℝ"),
	Case("TypedZeroBranches","Λ(x:ℝ).if y<0 then 0 else undefined(Distribution(ℝ))","Distribution(ℝ)"),
	Case("SquareGraphNegative","(λ(y:ℝ).massD((λ[x]·δ(x²)[y])//λ[y]))(-1)","ℝ","0"),
	Case("SquareGraphCritical","(λ(y:ℝ).(λ[x]·δ(x²)[y])//λ[y])(0)","Distribution(ℝ)","undefined(Distribution(ℝ))"),
	Case("SquareGraphFour","(λ(v:ℝ).(λ[u]·δ(u²)[v])//λ[v])(4)","Distribution(ℝ)","Λ(x:ℝ). 1/4·δ(-2)[x]+1/4·δ(2)[x]"),
	Case("SquareGraphOneBranch","(λ(y:ℝ).densityAtD((λ[x]·δ(x²)[y])//λ[y],-2))(4)","ℝ","undefined(ℝ)"),
	Case("SquareGraphOffBranch","(λ(y:ℝ).densityAtD((λ[x]·δ(x²)[y])//λ[y],0))(4)","ℝ","0"),
	Case("SquareGraphMassFour","(λ(y:ℝ).massD((δ(x*x)[y]·λ[x])//λ[y]))(4)","ℝ","1/2"),
	Case("MixedUnitIntervalMass","∫dx δ(0)[x]+[0≤x≤1]*λ[x]","ℝ","2"),
	Case("MixedIntegral","∫dx δ(0)[x]+[-1≤x≤1]·λ[x]","ℝ","3"),
	Case("BoundRectangle","massD(bindD(weightD(λ(x:ℝ).[0≤x≤1],lebesgueD()),λ(x:ℝ).weightD(λ(y:ℝ).[0≤y≤2],lebesgueD())))","ℝ","2"),
	Case("SignedRectangle","massD(bindD(weightD(λ(x:ℝ).(-3)*[0≤x≤1],lebesgueD()),λ(x:ℝ).weightD(λ(y:ℝ).[0≤y≤2],lebesgueD())))","ℝ","-6"),
	Case("IntegralRectangle","massD(integralD(λ(x:ℝ).scaleD([0≤x≤1],weightD(λ(y:ℝ).[0≤y≤2],lebesgueD()))))","ℝ","2"),
	Case("ParametricWeight","λ(a:ℝ).massD(weightD(λ(y:ℝ).a,weightD(λ(y:ℝ).[0≤y≤2],lebesgueD())))","ℝ→ℝ"),
	Case("ParametricPartialWeight","λ(a:ℝ).massD(weightD(λ(y:ℝ).1/a,weightD(λ(y:ℝ).[0≤y≤2],lebesgueD())))","ℝ→ℝ"),
	Case("ParametricNestedWeights","λ(a:ℝ).λ(b:ℝ).massD(weightD(λ(y:ℝ).a,weightD(λ(y:ℝ).[0≤y≤2],weightD(λ(y:ℝ).b,lebesgueD()))))","ℝ→ℝ→ℝ"),
	Case("WeightedRows","massD(integralD(λ(x:ℝ).weightD(λ(y:ℝ).[0≤x≤1],weightD(λ(y:ℝ).[0≤y≤2],lebesgueD()))))","ℝ","2"),
	Case("TripleBind","massD(bindD(weightD(λ(x:ℝ).[0≤x≤1],lebesgueD()),λ(x:ℝ).bindD(weightD(λ(y:ℝ).[0≤y≤2],lebesgueD()),λ(y:ℝ).weightD(λ(z:ℝ).[0≤z≤3],lebesgueD()))))","ℝ","6"),
	Case("BoundFunction","massD(bindD(weightD(λ(x:ℝ).[0≤x≤1],lebesgueD()),λ(x:ℝ).δ(λ(n:ℕ).n)))","ℝ","1"),
	Case("BoundDistribution","massD(bindD(weightD(λ(x:ℝ).[0≤x≤1],lebesgueD()),λ(x:ℝ).δ(δ(x))))","ℝ","1"),
	Case("BoundType","massD(bindD(weightD(λ(x:ℝ).[0≤x≤1],lebesgueD()),λ(x:ℝ).δ(Distribution(ℝ))))","ℝ","1"),
	Case("UnboundedParameter","λ(a:ℝ).massD(weightD(λ(y:ℝ).a,lebesgueD()))","ℝ→ℝ"),
	Case("ZeroInfiniteRow","massD(bindD(weightD(λ(x:ℝ).0,lebesgueD()),λ(x:ℝ).lebesgueD()))","ℝ","undefined(ℝ)"),
	Case("NestedMaskedRectangle","∫dx ∫dy [0≤x≤1]*[0≤y≤2]*λ[y]*λ[x]","ℝ","2"),
	Case("ReversedMaskedRectangle","∫dx ∫dy [0≤y≤2]*[0≤x≤1]*λ[y]*λ[x]","ℝ","2"),
	Case("SignedMaskedRectangle","∫dx ∫dy (-3)*[0≤x≤1]*[0≤y≤2]*λ[y]*λ[x]","ℝ","-6"),
	Case("PuncturedMaskedRectangle","∫dx ∫dy [x≠0]*[-1≤x≤1]*[0≤y≤2]*λ[y]*λ[x]","ℝ","4"),
	Case("MaskedParameter","λ(a:ℝ).∫dx [0≤x≤2]*a*λ[x]","ℝ→ℝ"),
	Case("MaskedPartialParameter","λ(a:ℝ).∫dx [0≤x≤2]*(1/a)*λ[x]","ℝ→ℝ"),
	Case("OuterParameterMask","λ(p:𝔹).∫dx [p]*[0≤x≤2]*λ[x]","𝔹→ℝ"),
	Case("InnerParameterMask","λ(p:𝔹).∫dx [0≤x≤2]*[p]*λ[x]","𝔹→ℝ"),
	Case("MaskedPartialBranch","λ(p:𝔹).λ(a:ℝ).∫dx [p]*[0≤x≤2]*(1/a)*λ[x]","𝔹→ℝ→ℝ"),
	Case("MixedParameterMasks","λ(p:𝔹).λ(q:𝔹).∫dx [p]*[0≤x≤2]*[q]*λ[x]","𝔹→𝔹→ℝ"),
	Case("NullPointParameter","λ(a:ℝ).∫dx [x=0]*(1/a)*λ[x]","ℝ→ℝ","λ(a:{a:ℝ | a≠0}). (0:ℝ)"),
	Case("ClosedSingletonParameter","λ(a:ℝ).∫dx [0≤x≤0]*(1/a)*λ[x]","ℝ→ℝ","λ(a:{a:ℝ | a≠0}). (0:ℝ)"),
	Case("OpenEmptyParameter","λ(a:ℝ).∫dx [0<x<0]*(1/a)*λ[x]","ℝ→ℝ","λ(a:ℝ). (0:ℝ)"),
	Case("EmptyMaskedParameter","λ(a:ℝ).∫dx [x<0]*[1<x]*(1/a)*λ[x]","ℝ→ℝ","λ(a:ℝ). (0:ℝ)"),
	Case("DisjointPartialWeights","λ(a:ℝ).massD(weightD(λ(x:ℝ).[x=0]*(1/a),weightD(λ(x:ℝ).[x=1],lebesgueD())))","ℝ→ℝ","λ(a:{a:ℝ | a≠0}). (0:ℝ)"),
	Case("DisjointOpenSupports","λ(a:ℝ).massD(weightD(λ(x:ℝ).[0<x<1]*(1/a),weightD(λ(x:ℝ).[2<x<3],lebesgueD())))","ℝ→ℝ","λ(a:{a:ℝ | a≠0}). (0:ℝ)"),
	Case("DisjointTwoParameters","λ(a:ℝ).λ(b:ℝ).massD(weightD(λ(x:ℝ).[x=0]*(1/a),weightD(λ(x:ℝ).[x=1]*(1/b),lebesgueD())))","ℝ→ℝ→ℝ"),
	Case("MaskedNullPoint","λ(p:𝔹).λ(a:ℝ).∫dx [p]*[x=0]*(1/a)*λ[x]","𝔹→ℝ→ℝ"),
	Case("ShiftedNullPoint","λ(a:ℝ).∫dx [2*x=1]*(1/a)*λ[x]","ℝ→ℝ","λ(a:{a:ℝ | a≠0}). (0:ℝ)"),
	Case("NullPointDensity","λ(a:ℝ).densityAtD(weightD(λ(x:ℝ).[x=0]*a,lebesgueD()),0)","ℝ→ℝ"),
	Case("StepSum","∫dx ([0≤x≤1]+2*[1≤x≤3])*λ[x]","ℝ","5"),
	Case("StepUnion","∫dx [(0<x<1)∨(2<x<3)]*λ[x]","ℝ","2"),
	Case("StepOverlap","∫dx ([0≤x≤2]+[1≤x≤3])*λ[x]","ℝ","4"),
	Case("StepSigned","∫dx ((-3)*[0<x<1]+2*[1<x<2])*λ[x]","ℝ","-1"),
	Case("StepPartialParameter","λ(a:ℝ).∫dx ([0≤x≤1]*a+[2≤x≤3]*(1/a))*λ[x]","ℝ→ℝ","λ(a:{a:ℝ | a≠0}). a+a⁻¹"),
	Case("StepTwoParameters","λ(a:ℝ).λ(b:ℝ).∫dx ([0<x<1]*a+[1<x<2]*b)*λ[x]","ℝ→ℝ→ℝ"),
	Case("StepBoundaryParameter","λ(a:ℝ).∫dx ([0<x<1]+[1<x<2]+[x=1]*(1/a))*λ[x]","ℝ→ℝ","λ(a:{a:ℝ | a≠0}). (2:ℝ)"),
	Case("StepProduct","∫dx ([0<x<1]+[1<x<3])*λ[x]*[0≤x≤2]","ℝ","2"),
	Case("StepUnbounded","∫dx [x<0∨1<x]*λ[x]","ℝ"),
	Case("StepNonconstant","∫dx x*[0≤x≤1]*λ[x]","ℝ","1/2"),
	Case("PolynomialMoment","∫dx [0≤x≤1]*x^2*λ[x]","ℝ","1/3"),
	Case("PolynomialQuadratic","∫dx [0≤x≤2]*(x^2+3*x+1)*λ[x]","ℝ","32/3"),
	Case("PolynomialVariance","∫dx ([0≤x≤1]*λ[x])*(x-1/2)^2","ℝ","1/12"),
	Case("PolynomialTriangle","∫dx [0≤x≤2]*([x≤1]*x+[1<x]*(2-x))*λ[x]","ℝ","1"),
	Case("PolynomialBeta","∫dx [0≤x≤1]*x^2*(1-x)^3*λ[x]","ℝ","1/60"),
	Case("PolynomialOdd","∫dx [-1≤x≤1]*x^3*λ[x]","ℝ","0"),
	Case("PolynomialRationalCuts","∫dx [1/3≤x≤1/2]*x*λ[x]","ℝ","5/72"),
	Case("PolynomialOpenCell","∫dx [0<x<1]*[x≠1/2]*x*λ[x]","ℝ","1/2"),
	Case("PolynomialTwoIntervals","∫dx ([0≤x≤1]+[2≤x≤3])*x*λ[x]","ℝ","3"),
	Case("PolynomialMixedMean","∫dx (1/2*δ(0)[x]+1/2*[0≤x≤1]*λ[x])*x","ℝ","1/4"),
	Case("PolynomialMixedMoment","∫dx (1/3*δ(1)[x]+2/3*[0≤x≤3]*(1/3)*λ[x])*x^2","ℝ","7/3"),
	Case("PolynomialAbsolute","∫dx [-1≤x≤1]*abs(x)*λ[x]","ℝ","1"),
	Case("PolynomialAbsoluteShifted","∫dx [-1≤x≤2]*abs(x-1)*x*λ[x]","ℝ","1/6"),
	Case("PolynomialAbsoluteTurning","∫dx [-2≤x≤2]·λ[x³-3*x]","ℝ","12"),
	Case("PolynomialAbsoluteRoots","∫dx [-1≤x≤1]*abs(6*x^2+x-1)*λ[x]","ℝ","341/108"),
	Case("RepeatedAbsoluteRoot","∫dx [-2≤x≤2]*abs((x-1)^2*(x+1))*λ[x]","ℝ","35/6"),
	Case("UnsplitAbsolute","∫dx [-2≤x≤2]*abs(x^2-2)*λ[x]","ℝ"),
	Case("PolynomialAbsoluteScaled","∫dx [0≤x≤1]*abs(2*x-1)*λ[x]","ℝ","1/2"),
	Case("PolynomialAbsoluteCube","∫dx [-1≤x≤1]*abs(x)^3*λ[x]","ℝ","1/2"),
	Case("PolynomialAbsoluteCoordinate","∫dx [-1≤x≤1]·x²·λ[x²]","ℝ","1"),
	Case("PolynomialAbsoluteMixture","∫dx (1/2*δ(0)[x]+1/2*[-1≤x≤1]*(1/2)*λ[x])*abs(x)","ℝ","1/4"),
	Case("PolynomialAbsoluteNested","∫dx [-2≤x≤2]*abs(abs(x)-1)*λ[x]","ℝ"),
	Case("PolynomialUnbounded","∫dx [0≤x]*x*λ[x]","ℝ"),
	Case("PolynomialEverywhere","∫dx x^2*λ[x]","ℝ"),
	Case("SymbolicIntervalLength","∫dx [a≤x]*[x≤b]*λ[x]","ℝ","[a≤b]·(-a+b)"),
	Case("SymbolicIntervalSwapped","∫dx [x≤b]*[a≤x]*λ[x]","ℝ","[a≤b]·(b-a)"),
	Case("SymbolicIntervalHalf","∫dx [0≤x]*[x≤a]*λ[x]","ℝ","[0≤a]·a"),
	Case("SymbolicIntervalStrict","∫dx c*[a<x]*[x<b]*x*λ[x]","ℝ","[a<b]·(c·(-1/2·a^2+1/2·b^2))"),
	Case("SymbolicIntervalMoment","∫dx [a≤x]*[x≤b]*x^2*λ[x]","ℝ","[a≤b]·(-1/3·a^3+1/3·b^3)"),
	Case("SymbolicIntervalMean","∫dx ([a≤x]*[x≤b]*λ[x])*x","ℝ","[a≤b]·(-1/2·a^2+1/2·b^2)"),
	Case("SymbolicIntervalScaledMoment","∫dx ([a≤x]*[x≤b]*c*λ[x])*x^2","ℝ","[a≤b]·(c·(-1/3·a^3+1/3·b^3))"),
	Case("SymbolicIntervalCoefficients","∫dx [a≤x≤b]*(x^2+c*x+d)*λ[x]","ℝ","[a≤b]·(-1/3·a^3+1/3·b^3+c·(-1/2·a^2+1/2·b^2)+d·(-a+b))"),
	Case("SymbolicIntervalParameter","∫dx [0≤x≤1]*(x+y)*λ[x]","ℝ","y+1/2"),
	Case("SymbolicIntervalPartialScale","∫dx [a≤x≤b]*(1/c)*λ[x]","ℝ","[a≤b]·((-a+b)·c⁻¹)"),
	Case("SymbolicIntervalBoundCoefficient","λ(a:ℝ).∫dx [0≤x≤1]*(x+a)*λ[x]","ℝ→ℝ","λ(a:ℝ). a+1/2"),
	Case("SymbolicIntervalBoundVariable","λ(a:ℝ).∫dx [0≤x]*[x≤a]*x*λ[x]","ℝ→ℝ","λ(a:ℝ). [0≤a]·(1/2·a^2)"),
	Case("SymbolicIntervalTwoBinders","λ(a:ℝ).λ(b:ℝ).∫dx [a<x]*[x≤b]*λ[x]","ℝ→ℝ→ℝ","λ(a:ℝ). λ(b:ℝ). [a<b]·(-a+b)"),
	Case("SymbolicIntervalNested","∫dx [0≤x≤1]*λ[x]*∫dy [0≤y]*[y≤x]*λ[y]","ℝ","1/2"),
	Case("SymbolicIntervalNestedMoment","∫dx [0≤x≤1]*λ[x]*∫dy [0≤y]*[y≤x]*y*λ[y]","ℝ","1/6"),
	Case("SymbolicIntervalNestedSum","∫dx [0≤x≤2]*λ[x]*∫dy [x≤y]*[y≤2]*(x+y)*λ[y]","ℝ","4"),
	Case("SymbolicIntervalSimplex","∫dx [0≤x≤1]*λ[x]*∫dy [0≤y]*[y≤1-x]*λ[y]","ℝ","1/2"),
	Case("SymbolicIntervalDensity","Λ(x:ℝ). (∫dy [0≤y]*[y≤x]*λ[y])*[0≤x≤1]*λ[x]","Distribution(ℝ)","Λ(x:ℝ). ([0≤x∧x≤1]·x)·λ[x]"),
	Case("GuardedIntervalParameter","∫dx [c≤d]*[a≤x]*[x≤b]*x*λ[x]","ℝ","[c≤d∧a≤b]·(-1/2·a^2+1/2·b^2)"),
	Case("GuardedIntervalBracket","∫dx [c≤d]*[a≤x]*[x≤b]*λ[x]","ℝ","[c≤d∧a≤b]·(-a+b)"),
	Case("GuardedPolynomial","∫dx [c≤d]*[0≤x≤1]*x*λ[x]","ℝ","[c≤d]·(1/2)"),
	Case("GuardedBoundVariable","λ(c:ℝ). ∫dx [0≤c]*[0≤x]*[x≤c]*x*λ[x]","ℝ→ℝ","λ(c:ℝ). [0≤c]·(1/2·c^2)"),
	Case("GuardedJointTriangle","∫dx ∫dy [0≤x]*[x≤1]*[0≤y]*[y≤x]*λ[x]*λ[y]","ℝ","1/2"),
	Case("GuardedJointMoment","∫dx ∫dy [0≤x]*[x≤1]*[0≤y]*[y≤x]*x*y*λ[x]*λ[y]","ℝ","1/8"),
	Case("GuardedSine","∫dx [c≤d]*sin(x)*[0≤x≤1]*λ[x]","ℝ","[c≤d]·(-cos(1)+1)"),
	Case("GuardedUnobserved","∫dx [c≤d]*sin(x²)*[0≤x≤1]*λ[x]","ℝ"),
	Case("ExponentialGuarded","∫dx [c≤d]*e^x*[0≤x≤1]*λ[x]","ℝ","[c≤d]·(e-1)"),
	Case("ExponentialInterval","∫dx [0≤x≤1]*exp(2*x)*λ[x]","ℝ","1/2·exp(2)-1/2"),
	Case("ExponentialSymbolicBounds","∫dx [a≤x≤b]*exp(-x)*λ[x]","ℝ","[a≤b]·(exp(-a)-exp(-b))"),
	Case("ExponentialMoment","∫dx [0≤x≤1]*x^3*exp(-2*x)*λ[x]","ℝ","-19/8·exp(-2)+3/8"),
	Case("ExponentialScaled","∫dx [a≤x≤b]*c*exp(3*x)*x*λ[x]","ℝ","[a≤b]·(c·(-(a·(1/3)-1/9)·exp(3·a)+(b·(1/3)-1/9)·exp(3·b)))"),
	Case("ExponentialWeight","∫dx ([a≤x≤b]*c*λ[x])*x*exp(x)","ℝ","[a≤b]·(c·(-(a-1)·exp(a)+(b-1)·exp(b)))"),
	Case("ExponentialSum","∫dx [0≤x≤1]*(c*exp(x)+d*x)*λ[x]","ℝ","c·(e-1)+d·(1/2)"),
	Case("ExponentialTwoScales","∫dx [a≤x≤b]*c*x*d*λ[x]","ℝ","[a≤b]·(c·d·(-1/2·a^2+1/2·b^2))"),
	Case("ExponentialCdf","λ(a:ℝ).∫dx [0≤x]*[x≤a]*2*exp(-2*x)*λ[x]","ℝ→ℝ","λ(a:ℝ). [0≤a]·(-exp(-2·a)+1)"),
	Case("ExponentialNested","∫dx [0≤x≤2]*λ[x]*∫dy [0≤y]*[y≤x]*exp(-y)*λ[y]","ℝ","exp(-2)+1"),
	Case("HalfLineExponential","∫dx [0≤x]*exp(-x)*λ[x]","ℝ","1"),
	Case("HalfLineGamma","∫dx [0≤x]*x^3*exp(-2*x)*λ[x]","ℝ","3/8"),
	Case("HalfLineSymbolicBound","∫dx [a≤x]*exp(-x)*λ[x]","ℝ","exp(-a)"),
	Case("HalfLineStrictScaled","∫dx [a<x]*c*exp(-3*x)*x*λ[x]","ℝ","-c·(-a·(1/3)-1/9)·exp(-3·a)"),
	Case("HalfLineLawMean","∫dx ([0≤x]*2*exp(-2*x)*λ[x])*x","ℝ","1/2"),
	Case("HalfLineLawMoment","∫dx ([0≤x]*2*exp(-2*x)*λ[x])*x^2","ℝ","1/2"),
	Case("HalfLineBracketWeight","∫dx ([0≤x]*λ[x])*exp(-x)","ℝ","1"),
	Case("HalfLineSum","∫dx [0≤x]*(exp(-x)+exp(-2*x))*λ[x]","ℝ","3/2"),
	Case("HalfLineBoundVariable","λ(a:ℝ).∫dx [a≤x]*exp(-x)*λ[x]","ℝ→ℝ","λ(a:ℝ). exp(-a)"),
	Case("HalfLineGuarded","∫dx [c≤d]*[0≤x]*exp(-x)*λ[x]","ℝ","[c≤d]"),
	Case("HalfLineNested","∫dx [0≤x]*λ[x]*exp(-x)*∫dy [0≤y]*[y≤x]*λ[y]","ℝ","1"),
	Case("HalfLineGrowing","∫dx [0≤x]*exp(x)*λ[x]","ℝ"),
	Case("UpperExponential","∫dx [x≤0]*exp(x)*λ[x]","ℝ","1"),
	Case("UpperSymbolicBound","∫dx [x≤a]*exp(x)*λ[x]","ℝ","exp(a)"),
	Case("UpperStrictScaled","∫dx [x<a]*c*exp(3*x)*x*λ[x]","ℝ","c·(a·(1/3)-1/9)·exp(3·a)"),
	Case("UpperSum","∫dx [x≤0]*(exp(x)+exp(2*x))*λ[x]","ℝ","3/2"),
	Case("UpperOffset","∫dx [x≤0]*exp(a+x)*λ[x]","ℝ","exp(a)"),
	Case("UpperDomain","∫dx [x≤0]*exp(x)/a*λ[x]","ℝ","guard(a≠0,a⁻¹)"),
	Case("UpperGuarded","∫dx [c≤d]*[x≤0]*exp(x)*λ[x]","ℝ","[c≤d]"),
	Case("UpperBoundVariable","λ(a:ℝ).∫dx [x≤a]*exp(x)*λ[x]","ℝ→ℝ","λ(a:ℝ). exp(a)"),
	Case("UpperLawMean","∫dx ([x≤0]*exp(x)*λ[x])*x","ℝ","-1"),
	Case("UpperCurve","∫dx [x≤0]*x*exp(-x^2)*λ[x]","ℝ","-1/2"),
	Case("UpperCurveBound","∫dx [x≤a]*x*exp(-x^2)*λ[x]","ℝ","-1/2·exp(-a^2)"),
	Case("UpperCurveCubic","∫dx [x≤0]*x^2*exp(x^3)*λ[x]","ℝ","1/3"),
	Case("UpperCurveScaled","∫dx [x≤0]*x*exp(b-x^2)*c*λ[x]","ℝ","-c·(1/2)·exp(b)"),
	Case("UpperGrowing","∫dx [x≤0]*exp(-x)*λ[x]","ℝ"),
	Case("UpperCurveGrowing","∫dx [x≤0]*x*exp(x^2)*λ[x]","ℝ"),
	Case("UpperBracket","∫dx [x≤0]*λ[x]","ℝ"),
	Case("ScalarAsymptoteLogisticLower","lim[x→-∞] (1+exp(-x))⁻¹","ℝ","0"),
	Case("ScalarAsymptoteLogisticUpper","lim[x→∞] (exp(x)+1)⁻¹","ℝ","0"),
	Case("ScalarAsymptoteLogisticRegular","lim[x→∞] (1+exp(-x))⁻¹","ℝ","1"),
	Case("ScalarAsymptoteAtanPlus","lim[x→∞] atan(x)","ℝ","1/2·π"),
	Case("ScalarAsymptoteAtanMinus","lim[x→-∞] atan(x)","ℝ","-1/2·π"),
	Case("ScalarAsymptoteAtanCubic","lim[x→-∞] atan(3*x-x^3)","ℝ","1/2·π"),
	Case("ScalarAsymptoteAtanQuartic","lim[x→-∞] atan(7-x^4)","ℝ","-1/2·π"),
	Case("ScalarAsymptoteAtanExp","lim[x→∞] atan(exp(x))","ℝ","1/2·π"),
	Case("ScalarAsymptoteAtanExpSigned","lim[x→∞] atan(-2*exp(x)+7)","ℝ","-1/2·π"),
	Case("ScalarAsymptoteTwoGrowing","lim[x→∞] atan(x²+exp(x))","ℝ","1/2·π"),
	Case("ScalarAsymptoteTanhPositive","lim[x→∞] tanh(x)","ℝ","1"),
	Case("ScalarAsymptoteTanhNegative","lim[x→-∞] tanh(x)","ℝ","-1"),
	Case("ScalarAsymptoteTanhNested","lim[x→∞] tanh(-2*exp(x))","ℝ","-1"),
	Case("ScalarAsymptoteTanhWeighted","lim[x→-∞] 7*tanh(x)^2","ℝ","7"),
	Case("ScalarAsymptotePoleAway","lim[x→∞] (exp(x)-2)⁻¹","ℝ","0"),
	Case("ScalarAsymptoteGaussianEdge","lim[x→-∞] (exp(x^2)+3)⁻¹","ℝ","0"),
	Case("ScalarAsymptoteOuter","lim[x→-∞] exp(atan(x))","ℝ","exp(-1/2·π)"),
	Case("ScalarAsymptoteOpposite","lim[x→∞] atan(exp(x)-x^2)","ℝ","lim[x→∞] atan(-x^2+exp(x))"),
	Case("ScalarAsymptoteOscillation","lim[x→∞] tanh(sin(x))","ℝ","lim[x→∞] tanh(sin(x))"),
	Case("ScalarAsymptoteOpaque","λ(h:ℝ→ℝ).lim[x→∞] atan(h(x))","(ℝ→ℝ)→ℝ","λ(h:ℝ→ℝ). lim[x→∞] atan(h(x))"),
	Case("ScalarAsymptoteMissing","defined(lim[x→∞] atan(undefined(ℝ)))","𝔹","false"),
	Case("LimitDecay","lim[x→∞] exp(-x)*x^2","ℝ","0"),
	Case("LimitBottom","lim[x→-∞] x^3*exp(x/2)","ℝ","0"),
	Case("LimitConstant","lim[x→∞] 1/a","ℝ","a⁻¹"),
	Case("LimitParameter","lim[t→∞] a*exp(-t)+b","ℝ","b"),
	Case("LimitScale","lim[x→∞] a*x*exp(-x)*b","ℝ","0"),
	Case("LimitPartialScale","λ(a:ℝ). lim[x→∞] exp(-x)/a","ℝ→ℝ","λ(a:{a:ℝ | a≠0}). (0:ℝ)"),
	Case("LimitProduct","lim[x→∞] (a+exp(-x))*(b+x*exp(-2*x))","ℝ","a·b"),
	Case("LimitPower","lim[x→-∞] (exp(x)+c)^2+1","ℝ","c^2+1"),
	Case("LimitBinder","λ(y:ℝ). lim[x→∞] y*exp(-x)","ℝ→ℝ","λ(y:ℝ). (0:ℝ)"),
	Case("LimitNested","lim[x→∞] lim[y→-∞] exp(-x)*exp(y)+x*exp(-x)","ℝ","0"),
	Case("LimitBracket","lim[x→∞] [3≤x]*5","ℝ","5"),
	Case("LimitBracketBottom","lim[x→-∞] [x≤3]","ℝ","1"),
	Case("LimitBracketAffine","lim[x→∞] [2*x+1≤x+5]+[x≠7]","ℝ","1"),
	Case("LimitBracketBounds","lim[x→∞] [a≤x]*[x≤b]","ℝ","0"),
	Case("LimitBracketPartialBound","λ(a:ℝ). lim[x→∞] [1/a≤x]","ℝ→ℝ"),
	Case("LimitConditional","lim[x→∞] (if x≤3 then 1 else 2)","ℝ","2"),
	Case("LimitMask","lim[t→∞] [0≤t]*(1-exp(-t))","ℝ","1"),
	Case("LimitIntegral","lim[t→∞] ∫dx [0≤x≤t]*exp(-x)*λ[x]","ℝ","1"),
	Case("LimitIntegralBound","lim[t→∞] ∫dx [a≤x≤t]*exp(-x)*λ[x]","ℝ","exp(-a)"),
	Case("LimitIntegralBottom","lim[t→-∞] ∫dx [t≤x≤0]*exp(x)*λ[x]","ℝ","1"),
	Case("LimitIntegralMoment","lim[t→∞] ∫dx [0≤x≤t]*x*exp(-x)*λ[x]","ℝ","1"),
	Case("LimitGuardOscillating","lim[x→∞] [sin(x)≤2]","ℝ"),
	Case("LimitHiddenGrowth","lim[x→∞] [x≤0]*exp(x)","ℝ","0"),
	Case("LimitHiddenGrowthBottom","lim[x→-∞] [0≤x≤1]*exp(-x)","ℝ","0"),
	Case("LimitHiddenGrowthBound","lim[x→∞] [x≤a]*exp(x)/b","ℝ","0"),
	Case("LimitHiddenOscillation","lim[x→∞] [x≤0]*sin(x)","ℝ","0"),
	Case("LimitTwoSided","lim[x→∞] [x≤0]*exp(x)/2+[0≤x]*exp(-x)/2","ℝ","0"),
	Case("LimitTwoSidedBottom","lim[x→-∞] [x≤0]*exp(x)/2+[0≤x]*exp(-x)/2","ℝ","0"),
	Case("LimitConditionalDecay","lim[x→∞] (if x<0 then exp(x) else exp(-x))","ℝ","0"),
	Case("LimitAbsolute","lim[x→∞] |x|*exp(-x)","ℝ","0"),
	Case("LimitAbsoluteBottom","lim[x→-∞] a*|x-1|*exp(x)","ℝ","0"),
	Case("LimitPiecewiseFactor","lim[x→∞] ([x≤0]+[1≤x])*x*exp(-x)*c","ℝ","0"),
	Case("LimitPiecewiseZero","lim[x→∞] ([x≤0]+[x≤1])*exp(x)","ℝ","0"),
	Case("LimitPiecewiseGrowing","lim[x→∞] ([x≤0]+[1≤x])*exp(x)","ℝ"),
	Case("LimitVisibleGrowth","lim[x→∞] [0≤x]*x^2","ℝ"),
	Case("LimitLogistic","lim[x→∞] 1/(1+exp(-x))","ℝ","1"),
	Case("LimitReciprocal","lim[x→∞] 3/(2+exp(-x))","ℝ","3/2"),
	Case("LimitReciprocalStep","lim[x→∞] 1/(2-[0≤x])","ℝ","1"),
	Case("LimitReciprocalZero","lim[x→∞] 1/(1-[0≤x])","ℝ","0⁻¹"),
	Case("LimitReciprocalParameter","lim[x→∞] 1/(a+exp(-x))","ℝ"),
	Case("LimitContinuous","lim[x→∞] cos(exp(-x))+sin(x*exp(-x))","ℝ","1"),
	Case("LimitContinuousNested","lim[x→∞] exp(exp(-x))","ℝ","1"),
	Case("LimitContinuousAbsolute","lim[x→∞] |exp(-x)-2|","ℝ","2"),
	Case("LimitContinuousComplex","lim[x→∞] exp(ⅈ*exp(-x))","ℂ","1"),
	Case("LimitInterior","lim[x→∞] log(1+exp(-x))","ℝ","0"),
	Case("LimitInteriorRoot","lim[x→∞] sqrt(4+exp(-x))","ℝ","2"),
	Case("LimitInteriorArc","lim[x→∞] asin(exp(-x))","ℝ","0"),
	Case("LimitInteriorBoundary","lim[x→∞] acos(1+exp(-x))","ℝ"),
	Case("LimitStrictGuard","lim[x→∞] log(2*x)-log(x)","ℝ","log(2)"),
	Case("LimitStrictGuardUndefined","lim[x→-∞] log(2*x)-log(x)","ℝ","undefined(ℝ)"),
	Case("LimitStrictGuardDecay","lim[x→∞] exp(-x)+log(x)-log(x)","ℝ","0"),
	Case("LimitQuotientReciprocal","lim[x→∞] 1/x","ℝ","0"),
	Case("LimitQuotientDegrees","lim[x→∞] (2*x+1)/(x+3)","ℝ","2"),
	Case("LimitQuotientBottom","lim[x→-∞] (x^3-x)/(1-2*x^3)","ℝ","-1/2"),
	Case("LimitQuotientSmaller","lim[x→∞] x/(x^2+1)","ℝ","0"),
	Case("LimitQuotientSum","lim[x→∞] 1/x+1/x^2+y","ℝ","y"),
	Case("LimitQuotientScale","lim[x→∞] a/x","ℝ","0"),
	Case("LimitQuotientPower","lim[x→-∞] 3*x/(1+x^2)^2","ℝ","0"),
	Case("LimitQuotientInside","lim[x→∞] exp(1/x)+cos(1/x)","ℝ","2"),
	Case("LimitQuotientDecay","lim[x→∞] exp(-x)/(1+x^2)","ℝ","0"),
	Case("LimitQuotientLarger","lim[x→∞] x^3/(x^2+1)","ℝ"),
	Case("LimitQuotientParameter","lim[x→∞] (a*x+1)/x","ℝ"),
	Case("LimitGaussian","lim[x→∞] exp(-x^2/2)/sqrt(2*π)","ℝ","0"),
	Case("LimitGaussianMoment","lim[x→-∞] x^3*exp(-x^2/2)","ℝ","0"),
	Case("LimitGaussianShifted","lim[x→∞] a*exp(-(x-1)^2)","ℝ","0"),
	Case("LimitGaussianTilted","lim[x→∞] exp(-x^2)*exp(3*x)","ℝ","0"),
	Case("LimitGaussianPiecewise","lim[x→∞] |x|*exp(-x^2)","ℝ","0"),
	Case("LimitExponentShifted","lim[x→∞] exp(1-x)","ℝ","0"),
	Case("LimitExponentShiftedBottom","lim[x→-∞] exp(x+5)*x","ℝ","0"),
	Case("LimitExponentCubic","lim[x→-∞] exp(x^3)","ℝ","0"),
	Case("LimitExponentCubicGrowing","lim[x→∞] exp(x^3)","ℝ"),
	Case("LimitGaussianSymbolic","lim[x→∞] exp(-(x-m)^2)","ℝ","0"),
	Case("LimitGaussianSymbolicMoment","lim[x→-∞] x*exp(-(x-m)^2+a)","ℝ","0"),
	Case("LimitGaussianSymbolicScaled","lim[x→∞] c*x^3*exp(-x^2+b*x)","ℝ","0"),
	Case("LimitGaussianSymbolicSum","lim[x→∞] (1+exp(-(x-m)^2))*b","ℝ","b"),
	Case("LimitGaussianSymbolicPartial","λ(a:ℝ). lim[x→∞] exp(-(x-1/a)^2)","ℝ→ℝ","λ(a:{a:ℝ | a≠0}). (0:ℝ)"),
	Case("LimitGaussianSymbolicCurvature","lim[x→∞] exp(-a*x^2)","ℝ"),
	Case("LimitGaussianSymbolicGrowing","lim[x→∞] exp((x-m)^2)","ℝ"),
	Case("LimitGrowing","lim[x→∞] exp(x)","ℝ"),
	Case("LimitPolynomial","lim[x→∞] x^2","ℝ"),
	Case("LimitWrongEnd","lim[x→-∞] exp(-x)","ℝ"),
	Case("LimitOscillating","lim[x→∞] sin(x)","ℝ"),
	Case("LimitComplex","lim[x→∞] ⅈ*exp(-x)","ℂ","0"),
	Case("GaussianMass","∫dx exp(-x^2)*λ[x]","ℝ","sqrt(π)"),
	Case("GaussianNormal","∫dx exp(-x^2/2)/sqrt(2*π)*λ[x]","ℝ","1"),
	Case("GaussianVariance","∫dx x^2*exp(-x^2/2)/sqrt(2*π)*λ[x]","ℝ","1"),
	Case("GaussianOdd","∫dx x*exp(-x^2/2)*λ[x]","ℝ","0"),
	Case("GaussianMean","∫dx x*exp(-(x-3)^2/8)/sqrt(8*π)*λ[x]","ℝ","3"),
	Case("GaussianFourth","∫dx x^4*exp(-x^2)*λ[x]","ℝ","3/4·sqrt(π)"),
	Case("GaussianTilted","∫dx exp(-x^2)*exp(2*x)*λ[x]","ℝ","sqrt(π)·e"),
	Case("GaussianCentral","∫dx (x-1)^2*exp(-(x-1)^2/2)/sqrt(2*π)*λ[x]","ℝ","1"),
	Case("GaussianScaled","∫dx a*exp(-x^2)*λ[x]","ℝ","a·sqrt(π)"),
	Case("GaussianGuarded","∫dx [c≤d]*exp(-x^2)*λ[x]","ℝ","[c≤d]·sqrt(π)"),
	Case("GaussianPartialScale","λ(a:ℝ). ∫dx exp(-x^2)/a*λ[x]","ℝ→ℝ"),
	Case("GaussianTwoWeights","∫dx exp(-x^2)*λ[x]*x^2","ℝ","1/2·sqrt(π)"),
	Case("GaussianGrowing","∫dx exp(x^2)*λ[x]","ℝ"),
	Case("GaussianQuartic","∫dx exp(-x^4)*λ[x]","ℝ"),
	Case("VertexHalfLine","∫dx [0≤x]*exp(-x^2)*λ[x]","ℝ","1/2·sqrt(π)"),
	Case("VertexEven","∫dx [0≤x]*x^2*exp(-x^2)*λ[x]","ℝ","1/4·sqrt(π)"),
	Case("VertexFourth","∫dx [0≤x]*x^4*exp(-x^2/2)*λ[x]","ℝ","3/2·sqrt(2·π)"),
	Case("VertexShifted","∫dx [1≤x]*exp(-(x-1)^2)*λ[x]","ℝ","1/2·sqrt(π)"),
	Case("VertexTilted","∫dx [1/2≤x]*exp(x-x^2)*λ[x]","ℝ","1/2·sqrt(π)·exp(1/4)"),
	Case("VertexMixed","∫dx [0≤x]*(1+x)*exp(-(x^2))*λ[x]","ℝ","1/2·sqrt(π)+1/2"),
	Case("VertexUpper","∫dx [x≤0]*exp(-x^2)*λ[x]","ℝ","1/2·sqrt(π)"),
	Case("VertexUpperPolynomial","∫dx [x≤0]*(x+1)^2*exp(-x^2)*λ[x]","ℝ","3/4·sqrt(π)-1"),
	Case("VertexScaled","∫dx [0≤x]*c*exp(-x^2/2)*λ[x]","ℝ","c·(1/2)·sqrt(2·π)"),
	Case("VertexOffset","∫dx [0≤x]*exp(a-x^2)*λ[x]","ℝ","1/2·sqrt(π)·exp(a)"),
	Case("VertexSum","∫dx [0≤x]*(exp(-x^2)+exp(-x))*λ[x]","ℝ","1/2·sqrt(π)+1"),
	Case("VertexDomain","∫dx [0≤x]*exp(-x^2)/a*λ[x]","ℝ","guard(a≠0,a⁻¹·(1/2)·sqrt(π))"),
	Case("VertexNormal","∫dx [0≤x]*exp(-x^2)/sqrt(π)*2*λ[x]","ℝ","1"),
	Case("ErfInterval","∫dx [0≤x≤1]*exp(-x^2)*λ[x]","ℝ","1/2·sqrt(π)·erf(1)"),
	Case("ErfAbove","∫dx [1≤x]*exp(-x^2)*λ[x]","ℝ","1/2·sqrt(π)·erfc(1)"),
	Case("ErfBelow","∫dx [x≤1]*exp(-x^2)*λ[x]","ℝ","1/2·sqrt(π)·erfc(-1)"),
	Case("ErfSymbolicBounds","∫dx [a≤x≤b]*exp(-x^2/2)*λ[x]","ℝ","[a≤b]·(-1/2·sqrt(2·π)·erf(a·(1/2)·sqrt(2))+1/2·sqrt(2·π)·erf(b·(1/2)·sqrt(2)))"),
	Case("ErfPolynomial","∫dx [0≤x≤1]*x^2*exp(-x^2)*λ[x]","ℝ","1/4·sqrt(π)·erf(1)-1/2·exp(-1)"),
	Case("ErfCubic","∫dx [0≤x≤2]*(x^3+1)*exp(-(x-1)^2)*λ[x]","ℝ","-7/4·sqrt(π)·erf(-1)+7/4·sqrt(π)·erf(1)-3·exp(-1)"),
	Case("ErfNormalTail","∫dx [0≤x]*exp(-(x-1)^2/2)/sqrt(2*π)*λ[x]","ℝ","1/2·erfc(-1/2·sqrt(2))"),
	Case("ErfNormalCdf","λ(t:ℝ).∫dx [x≤t]*exp(-x^2/2)/sqrt(2*π)*λ[x]","ℝ→ℝ","λ(t:ℝ). 1/2·erfc(-t·(1/2)·sqrt(2))"),
	Case("ErfNormalInterval","∫dx [-1≤x≤1]*exp(-x^2/2)/sqrt(2*π)*λ[x]","ℝ","(-1/2·sqrt(2·π)·erf(-1/2·sqrt(2))+1/2·sqrt(2·π)·erf(1/2·sqrt(2)))·sqrt(2·π)⁻¹"),
	Case("ErfScaled","∫dx [0≤x≤1]*c*exp(-x^2)*λ[x]","ℝ","c·(1/2)·sqrt(π)·erf(1)"),
	Case("ErfAboveScaled","∫dx [1≤x]*c*exp(-x^2)*λ[x]","ℝ","c·(1/2)·sqrt(π)·erfc(1)"),
	Case("ErfBelowScaled","∫dx [x≤1]*c*exp(-x^2)*λ[x]","ℝ","c·(1/2)·sqrt(π)·erfc(-1)"),
	Case("ErfOffset","∫dx [0≤x≤1]*exp(a-x^2)*λ[x]","ℝ","1/2·sqrt(π)·exp(a)·erf(1)"),
	Case("ErfBelowPolynomial","∫dx [x≤a]*x*exp(-(x-1)^2)*λ[x]","ℝ","1/2·sqrt(π)·erfc(-a+1)-1/2·exp(a·(-a+2)-1)"),
	Case("ErfDomain","∫dx [0≤x≤1]*exp(-x^2)/a*λ[x]","ℝ","guard(a≠0,a⁻¹·(1/2)·sqrt(π)·erf(1))"),
	Case("ErfSum","∫dx [0≤x≤1]*(exp(-x^2)+exp(-x))*λ[x]","ℝ","1/2·sqrt(π)·erf(1)-exp(-1)+1"),
	Case("ErfVertexSum","∫dx [0≤x]*(exp(-x^2)+exp(-(x-1)^2))*λ[x]","ℝ","1/2·sqrt(π)·erfc(-1)+1/2·sqrt(π)"),
	Case("ErfStrict","∫dx [0<x]*[x<1]*exp(-x^2)*λ[x]","ℝ","1/2·sqrt(π)·erf(1)"),
	Case("ErfNested","λ(t:ℝ).∫dx [0≤x]*[x≤t]*exp(-x^2)*λ[x]","ℝ→ℝ","λ(t:ℝ). [0≤t]·(1/2·sqrt(π)·erf(t))"),
	Case("ErfGuarded","∫dx [c≤d]*[1≤x]*exp(-x^2)*λ[x]","ℝ","[c≤d]·(1/2·sqrt(π)·erfc(1))"),
	Case("ErfGrowing","∫dx [0≤x≤1]*exp(x^2)*λ[x]","ℝ"),
	Case("ErfQuartic","∫dx [0≤x≤1]*exp(-x^4)*λ[x]","ℝ"),
	Case("ErfSymbolicMean","∫dx [0≤x≤1]*exp(-(x-m)^2)*λ[x]","ℝ","1/2·sqrt(π)·erf(-m+1)-1/2·sqrt(π)·erf(-m)"),
	Case("ErfSymbolicCdf","∫dx [x≤t]*exp(-(x-m)^2/2)/sqrt(2*π)*λ[x]","ℝ","1/2·erfc((-t+m)·(1/2)·sqrt(2))"),
	Case("ErfSymbolicTail","∫dx [a≤x]*exp(-(x-m)^2/2)/sqrt(2*π)*λ[x]","ℝ","1/2·erfc((a-m)·(1/2)·sqrt(2))"),
	Case("ErfSymbolicScaled","∫dx [a≤x≤b]*c*exp(m*x-x^2)*λ[x]","ℝ","[a≤b]·(c·(-1/2·sqrt(π)·exp(1/4·m^2)·erf(a-m·(1/2))+1/2·sqrt(π)·exp(1/4·m^2)·erf(b-m·(1/2))))"),
	Case("ErfSymbolicSum","∫dx [0≤x]*(exp(-(x-m)^2)+exp(-x))*λ[x]","ℝ","1/2·sqrt(π)·erfc(-m)+1"),
	Case("ErfSymbolicUndefined","∫dx [x≤t]*exp(-(x-1/m)^2)/c*λ[x]","ℝ","guard(m≠0∧c≠0,c⁻¹·(1/2)·sqrt(π)·erfc(-t+m⁻¹))"),
	Case("ErfSymbolicFunction","λ(t:ℝ).∫dx [x<t]*exp(-(x-m)^2/2)/sqrt(2*π)*λ[x]","ℝ→ℝ","λ(t:ℝ). 1/2·erfc((m-t)·(1/2)·sqrt(2))"),
	Case("ErfSymbolicPolynomial","∫dx [0≤x≤1]*x*exp(-(x-m)^2)*λ[x]","ℝ","m·(1/2·sqrt(π)·erf(-m+1)-1/2·sqrt(π)·erf(-m))-1/2·exp(-m^2+2·m-1)+1/2·exp(-m^2)"),
	Case("ErfSymbolicPositive","∫dx [0≤x]*x*exp(-(x-m)^2/2)/sqrt(2*π)*λ[x]","ℝ","(m·(1/2)·sqrt(2·π)·erfc(-m·(1/2)·sqrt(2))+exp(-1/2·m^2))·sqrt(2·π)⁻¹"),
	Case("ErfSymbolicSecond","∫dx [x≤t]*x^2*exp(-(x-m)^2/2)*λ[x]","ℝ","(m^2+1)·(1/2)·sqrt(2·π)·erfc((-t+m)·(1/2)·sqrt(2))+(-t-m)·exp(-1/2·t^2+t·m-1/2·m^2)"),
	Case("ErfSymbolicQuadratic","∫dx [a≤x≤b]*(x^2+1)*exp(c+m*x-x^2)*λ[x]","ℝ",
		"[a≤b]·(-(-a·(1/2)-m·(1/4))·exp(-a^2+a·m+c)+(-b·(1/2)-m·(1/4))·exp(-b^2+b·m+c)+(1/4·m^2+3/2)·(-1/2·sqrt(π)·exp(1/4·m^2+c)·erf(a-m·(1/2))+1/2·sqrt(π)·exp(1/4·m^2+c)·erf(b-m·(1/2))))"),
	Case("ErfSymbolicDegree","∫dx [0≤x≤1]*x^17*exp(-(x-m)^2)*λ[x]","ℝ"),
	Case("ErfSymbolicCurvature","∫dx [0≤x≤1]*exp(-a*x^2)*λ[x]","ℝ"),
	Case("PiecesLaplace","∫dx ([x≤0]*exp(x)+[0≤x]*exp(-x))*λ[x]","ℝ","2"),
	Case("PiecesShifted","∫dx ([0≤x]*exp(-x)+[1≤x]*exp(-2*x))*λ[x]","ℝ","1/2·exp(-2)+1"),
	Case("PiecesStrict","∫dx ([x≤0]*exp(x)+[0<x]*exp(-x))*λ[x]/2","ℝ","1"),
	Case("PiecesSymbolicBounds","∫dx ([x≤a]*exp(x)+[b≤x]*exp(-x))*λ[x]","ℝ","exp(a)+exp(-b)"),
	Case("PiecesInterval","∫dx ([0≤x≤1]*exp(x)+[1≤x]*exp(-x))*λ[x]","ℝ","2·cosh(1)-1"),
	Case("PiecesPolynomial","∫dx ([0≤x≤1]*x+[2≤x]*exp(-x))*λ[x]","ℝ","exp(-2)+1/2"),
	Case("PiecesVertex","∫dx ([x≤0]*exp(x)+[0≤x]*exp(-x^2))*λ[x]","ℝ","1/2·sqrt(π)+1"),
	Case("PiecesThree","∫dx ([x≤-1]*exp(x)+[-1≤x≤1]+[1≤x]*exp(-x))*λ[x]","ℝ","2·exp(-1)+2"),
	Case("PiecesFour","∫dx (([x≤0]*exp(x)+[0≤x]*exp(-x))+([x≤-1]*exp(2*x)+[1≤x]*exp(-2*x)))*λ[x]","ℝ","exp(-2)+2"),
	Case("PiecesScaled","∫dx ([x≤0]*c*exp(x)+[0≤x]*d*exp(-x))*λ[x]","ℝ","c+d"),
	Case("PiecesMoment","∫dx ([x≤0]*exp(x)*x^2+[0≤x]*exp(-x)*x^2)*λ[x]","ℝ","4"),
	Case("PiecesGuarded","∫dx [c≤d]*([x≤0]*exp(x)+[0≤x]*exp(-x))*λ[x]","ℝ","[c≤d]·2"),
	Case("PiecesNested","λ(t:ℝ).∫dx ([x≤0]*exp(x)+[0≤x]*[x≤t]*exp(-x))*λ[x]","ℝ→ℝ","λ(t:ℝ). [0≤t]·(-exp(-t)+1)+1"),
	Case("PiecesGrowing","∫dx ([x≤0]*exp(x)+[0≤x]*exp(x))*λ[x]","ℝ"),
	Case("PiecesWhole","∫dx ([x≤0]*exp(x)+exp(-x^2))*λ[x]","ℝ","sqrt(π)+1"),
	Case("Fronted","∫dx ([0≤x]*[x≤1]+[0<d]*[0≤x]*[x≤2])*λ[x]","ℝ","[0<d]·2+1"),
	Case("FrontedBoth","∫dx ([0<d]*[0≤x]*[x≤1]+[d≤0]*[0≤x]*[x≤2])*λ[x]","ℝ","[0<d]+[d≤0]·2"),
	Case("FrontedWeights","∫dx ([0≤x]*[x≤1]*x+[0<d]*[0≤x]*[x≤2]*x^2)*λ[x]","ℝ","[0<d]·(8/3)+1/2"),
	Case("FrontedHalfLine","∫dx ([0≤x]*[x≤1]+[0<d]*[0≤x]*e^(-x))*λ[x]","ℝ","[0<d]+1"),
	Case("FrontedEqual","∫dx ([0<d]*[0≤x]*[x≤1]*x+[d≤0]*[0≤x]*e^(-2*x))*λ[x]","ℝ","1/2"),
	Case("FrontedCompeting","∫dx ([0≤x]*[x≤1]*[d≤0]+[0<d]*[0≤x]*[x≤1]*[b≤x])*λ[x]","ℝ","[0<d]·([0<b∧b≤1]·(-b+1)+[b≤0])+[d≤0]"),
	Case("FrontedTwo","∫dx ([0≤x]*[x≤1]+[0<d]*[0<c]*[0≤x]*[x≤2])*λ[x]","ℝ","[0<d∧0<c]·2+1"),
	Case("FrontedPartial","∫dx ([0≤x]*[x≤1]+[0<log(d)]*[0≤x]*[x≤2])*λ[x]","ℝ","guard(0<d,[1<d]·2+1)"),
	Case("FrontedRoot","∫dx ([0≤x]*[x≤1]*[a≤0]+[0<a]*[0≤x]*[x≤1]*[sqrt(a)≤x])*λ[x]","ℝ","[0<a∧a≤1]·(-sqrt(a)+1)+[a≤0]"),
	Case("FrontedThree","∫dx ([d<0]*[0≤x]*[x≤1]+[d=0]*[0≤x]*[x≤2]+[0<d]*[0≤x]*[x≤3])*λ[x]","ℝ","[d<0]+[d=0]·2+[0<d]·3"),
	Case("FrontedBeside","∫dx ([0<d]*[0≤x]*[x≤1]+[d≤0]*[0≤x]*[x≤2]+[0≤x]*[x≤1]*a)*λ[x]","ℝ","a+[0<d]+[d≤0]·2"),
	Case("FrontedBounds","∫dx ([0<d]*[a≤x]*[x≤b]+[d≤0]*[b≤x]*[x≤c])*λ[x]","ℝ","[0<d∧a≤b]·(-a+b)+[d≤0∧b≤c]·(-b+c)"),
	Case("FrontedDomain","∫dx ([0≤x]*[x≤1]+[0<d]*[0≤x]*[x≤2]*e^(-x)/c)*λ[x]","ℝ","[0<d]·(guard(c≠0,(-exp(-2)+1)·c⁻¹))+1"),
	Case("FrontedWhole","∫dx ([0≤x]*[x≤1]+[0<d]*e^(-x^2))*λ[x]","ℝ","[0<d]·sqrt(π)+1"),
	Case("ApartFactor","∫dx ([0≤x]*[x≤1]*(1/c)+[0<d]*[0≤x]*[x≤2]*(1/c))*λ[x]","ℝ","(guard(c≠0,c⁻¹))+[0<d]·(guard(c≠0,2·c⁻¹))"),
	Case("ApartOne","∫dx ([0≤x]*[x≤1]+[0<d]*[0≤x]*[x≤2]*(1/c))*λ[x]","ℝ","[0<d]·(guard(c≠0,2·c⁻¹))+1"),
	Case("ApartBounds","∫dx ([0≤x]*[x≤1]*[x≤b]*(1/c)+[1≤x]*[x≤2]*(1/c))*λ[x]","ℝ","(guard(c≠0,c⁻¹))+[b<1]·([0≤b]·(guard(c≠0,b·c⁻¹)))+[1≤b]·(guard(c≠0,c⁻¹))"),
	Case("ApartCondition","∫dx ([0<a]*[0≤x]*[x≤1]*[x≤b]*(1/c)+[a≤0]*[0≤x]*[x≤1]*(1/c))*λ[x]","ℝ","[0<a]·([b<1]·([0≤b]·(guard(c≠0,b·c⁻¹)))+[1≤b]·(guard(c≠0,c⁻¹)))+[a≤0]·(guard(c≠0,c⁻¹))"),
	Case("ApartTwo","∫dx ([0≤x]*[x≤1]*(1/c)+[1≤x]*[x≤2]*(1/d))*λ[x]","ℝ","(guard(c≠0,c⁻¹))+(guard(d≠0,d⁻¹))"),
	Case("ApartLogarithm","∫dx ([0≤x]*[x≤log(a)]+[1≤x]*[x≤2]*(1/c))*λ[x]","ℝ","(guard(0<a,[1≤a]·log(a)))+(guard(c≠0,c⁻¹))"),
	Case("ApartThree","∫dx ([0≤x]*[x≤1]*(1/c)+[1≤x]*[x≤2]*sqrt(d)+[2≤x]*[x≤3])*λ[x]","ℝ","(guard(0≤d,sqrt(d)))+(guard(c≠0,c⁻¹))+1"),
	Case("ApartNegation","∫dx [0≤x]*[x≤1]*[¬(a≤x∧x≤b)]*(1/c)*λ[x]","ℝ","[1<a]·(guard(c≠0,c⁻¹))+[a<0]·([b<0]·(guard(c≠0,c⁻¹))+[0≤b]·([b<1]·(guard(c≠0,(-b+1)·c⁻¹))))+[0≤a]·([a≤1]·([b<a]·([a≤1]·(guard(c≠0,(-a+1)·c⁻¹)))+[a≤b]·([b<1]·(guard(c≠0,(-b+1)·c⁻¹)))))+[a≤1]·([0<a]·(guard(c≠0,a·c⁻¹)))"),
	Case("ApartSquare","∫dx ([0≤x]*[x≤1]*(1/c)+[0≤x]*[x^2≤a])*λ[x]","ℝ","(guard(c≠0,c⁻¹))+[0≤a]·sqrt(a)"),
	Case("ApartWhole","∫dx ([0≤x]*[x≤1]*(1/c)+e^(-x^2))*λ[x]","ℝ","(guard(c≠0,c⁻¹))+sqrt(π)"),
	Case("WholeBeside","∫dx ([0≤x]*[x≤1]+e^(-x^2))*λ[x]","ℝ","sqrt(π)+1"),
	Case("WholeTwo","∫dx (e^(-x^2)+e^(-(x-1)^2/2)*x^2)*λ[x]","ℝ","2·sqrt(2·π)+sqrt(π)"),
	Case("WholeMoment","∫dx ([0≤x]*[x≤1]+e^(-x^2)*x^2)*λ[x]","ℝ","1/2·sqrt(π)+1"),
	Case("WholeScaled","∫dx ([0≤x]*[x≤1]*x+c*e^(-x^2/2))*λ[x]","ℝ","c·sqrt(2·π)+1/2"),
	Case("WholePartial","∫dx ([0≤x]*e^(-x)+e^(-x^2)/c)*λ[x]","ℝ","guard(c≠0,1+c⁻¹·sqrt(π))"),
	Case("WholeCondition","∫dx (e^(-x^2)+[0≤x]*[x≤b])*[0≤c]*λ[x]","ℝ","[0≤c]·([0≤b]·b+sqrt(π))"),
	Case("WholeFactor","∫dx ([0≤x]*[x≤1]+e^(-x^2))*x*λ[x]","ℝ","1/2"),
	Case("WholeCentre","∫dx ([0≤x]*[x≤1]+e^(-(x-m)^2))*λ[x]","ℝ","sqrt(π)+1"),
	Case("WholeOffset","∫dx ([0≤x]*[x≤1]+e^(c-x^2)*x^2)*λ[x]","ℝ","1/2·sqrt(π)·exp(c)+1"),
	Case("WholeTilt","∫dx ([0≤x]*[x≤1]+e^(m*x-x^2))*λ[x]","ℝ","sqrt(π)·exp(1/4·m^2)+1"),
	Case("WholeCoefficients","∫dx ([0≤x]*[x≤1]+(x+m)*e^(-(x-m)^2))*λ[x]","ℝ","2·m·sqrt(π)+1"),
	Case("WholeCentrePartial","∫dx ([0≤x]*[x≤1]+e^(-(x-1/m)^2)/c)*λ[x]","ℝ","guard(m≠0∧c≠0,1+c⁻¹·sqrt(π))"),
	Case("WholeCentreFronted","∫dx ([0≤x]*[x≤1]+[0<d]*e^(-(x-m)^2))*λ[x]","ℝ","[0<d]·sqrt(π)+1"),
	Case("WholeFunction","λ(t:ℝ).∫dx ([0≤x]*[x≤t]+e^(-(x-t)^2))*λ[x]","ℝ→ℝ","λ(t:ℝ). [0≤t]·t+sqrt(π)"),
	Case("WholeMixture","∫dx (e^(-(x-m)^2/2)/2+e^(-(x-n)^2/2)/2)/sqrt(2*π)*λ[x]","ℝ","1"),
	Case("WholeMixtureMean","∫dx x*(e^(-(x-m)^2/2)/2+e^(-(x-n)^2/2)/2)/sqrt(2*π)*λ[x]","ℝ","m·(1/2)+n·(1/2)"),
	Case("WholeMixtureWeights","∫dx (p*e^(-(x-m)^2/2)+(1-p)*e^(-(x-n)^2/2))/sqrt(2*π)*λ[x]","ℝ","1"),
	Case("WholeMixtureTilted","∫dx (e^(c+m*x-x^2)+e^(-(x-n)^2)*(a*x+b))*λ[x]","ℝ","(n·a+b)·sqrt(π)+sqrt(π)·exp(1/4·m^2+c)"),
	Case("WholeCurvature","∫dx ([0≤x]*[x≤1]+e^(-a*x^2))*λ[x]","ℝ","sqrt(a⁻¹·π)+1"),
	Case("WholeGrowing","∫dx ([0≤x]*[x≤1]+e^(x^2))*λ[x]","ℝ"),
	Case("WholeRate","∫dx ([0≤x]*[x≤1]+e^(-x))*λ[x]","ℝ"),
	Case("AloneNormal","∫dx ([0≤x]*[x≤1]+e^(-(x-m)^2/(2*v))/sqrt(2*π*v))*λ[x]","ℝ","guard(0<v,(2:ℝ))"),
	Case("AloneMixture","∫dx (e^(-(x-m)^2/(2*v))/sqrt(2*π*v)+e^(-(x-n)^2/(2*w))/sqrt(2*π*w))/2*λ[x]","ℝ","guard(0<v∧0<w,(1:ℝ))"),
	Case("AloneMixtureMean","∫dx x*(e^(-(x-m)^2/(2*v))/sqrt(2*π*v)+e^(-(x-n)^2/(2*w))/sqrt(2*π*w))/2*λ[x]","ℝ","guard(0<v∧0<w,m·(1/2)+n·(1/2))"),
	Case("AloneMixtureWeights","∫dx (p*e^(-(x-m)^2/(2*v))/sqrt(2*π*v)+(1-p)*e^(-(x-n)^2/(2*w))/sqrt(2*π*w))*λ[x]","ℝ","guard(0<v∧0<w,(guard(0<v,[p≠0]·p))+(guard(0<w,[p≠1]·(-p+1))))"),
	Case("AloneFronted","∫dx ([0≤x]*[x≤1]+[0<d]*e^(-(x-m)^2/(2*v))/sqrt(2*π*v))*λ[x]","ℝ","guard(d≤0∨0<v,[0<d]·(guard(0<v,(1:ℝ)))+1)"),
	Case("AloneFunction","λ(t:ℝ).∫dx ([0≤x]*[x≤t]+e^(-x^2/(2*v))/sqrt(2*π*v))*λ[x]","ℝ→ℝ","λ(t:ℝ). (guard(0<v,(1:ℝ)))+[0≤t]·t"),
	Case("AloneCurvature","∫dx ([0≤x]*[x≤1]+e^(-(a^2+1)*x^2))*λ[x]","ℝ","sqrt(-(-a^2-1)⁻¹·π)+1"),
	Case("AloneRate","∫dx ([0≤x]*e^(-x*(a^2+1))+[0≤x]*[x≤1])*λ[x]","ℝ","1-(-a^2-1)⁻¹"),
	Case("AloneQuotient","∫dx ([1/2<x]*[x≤1]*(1/x)+[0≤x]*[x≤1/2])*λ[x]","ℝ","log(2)+1/2"),
	Case("AloneTail","∫dx ([1≤x]*(1/x^2)+[0≤x]*[x≤1])*λ[x]","ℝ","2"),
	Case("AloneConstant","∫dx ([1<x]*[x≤2]*(c+1/x)+[0≤x]*[x≤1])*λ[x]","ℝ","c+log(2)+1"),
	Case("AloneThree","∫dx ([1<x]*[x≤2]*(1/x)+[2<x]*[x≤3]*(1/x^2)+e^(-x^2))*λ[x]","ℝ","sqrt(π)+log(2)+1/6"),
	Case("AloneScale","∫dx ([0≤x]*[x≤1]+c*e^(-(x-m)^2/(2*v)))*λ[x]","ℝ","guard(v≠0,(guard(v≠0∧c=0∨0<v,[c≠0]·(c·sqrt(2·v·π))))+1)"),
	Case("AloneRateTerm","∫dx ([0≤x]*e^(-a*x)+[0≤x]*[x≤1])*λ[x]","ℝ","(guard(0<a,a⁻¹))+1"),
	Case("AloneBoundTerm","∫dx ([a<x]*[x≤1]*(1/x)+[0≤x]*[x≤1/2])*λ[x]","ℝ","[a<1]·(guard(0<a,-log(abs(a))))+1/2"),
	Case("BesideFour","∫dx ([0≤x]*[x≤1]+[1≤x]*[x≤2]*x+[2≤x]*[x≤3]*x^2+e^(-a*x^2))*λ[x]","ℝ","sqrt(a⁻¹·π)+53/6"),
	Case("BesideMiddle","∫dx ([0≤x]*[x≤1]*x^2+e^(-a*x^2)+[1≤x]*[x≤2]*x+[2≤x]*[x≤3])*λ[x]","ℝ","sqrt(a⁻¹·π)+17/6"),
	Case("BesideMoment","∫dx (e^(-a*x^2)*x^2+[0≤x]*[x≤1]+e^(-x^2))*λ[x]","ℝ","sqrt(π)+1+a⁻¹·(1/2)·sqrt(a⁻¹·π)"),
	Case("BesideScaled","∫dx ([0≤x]*[x≤1]+c*e^(-a*x^2)+e^(-(x-m)^2))*λ[x]","ℝ","[c≠0]·(c·sqrt(a⁻¹·π))+sqrt(π)+1"),
	Case("BesideFronted","∫dx ([0≤x]*[x≤1]+[0<d]*e^(-a*x^2))*λ[x]","ℝ","[0<d]·sqrt(a⁻¹·π)+1"),
	Case("BesideFactor","∫dx ([0≤x]*[x≤1]+e^(-a*x^2))*x^2*λ[x]","ℝ","1/3+a⁻¹·(1/2)·sqrt(a⁻¹·π)"),
	Case("BesideQuotient","∫dx ([1<x]*[x≤2]*(1/x)+e^(-a*x^2))*λ[x]","ℝ","sqrt(a⁻¹·π)+log(2)"),
	Case("BesideRate","∫dx ([0≤x]*[x≤1]+[1≤x]*e^(-a*x))*λ[x]","ℝ","(guard(0<a,a⁻¹·exp(-a)))+1"),
	Case("BesideBelow","∫dx ([x≤0]*e^(x)+[1≤x]*e^(-a*x))*λ[x]","ℝ","(guard(0<a,a⁻¹·exp(-a)))+1"),
	Case("BesideFunction","λ(t:ℝ).∫dx ([0≤x]*[x≤t]+e^(-a*x^2))*λ[x]","ℝ→ℝ","λ(t:{t:ℝ | 0<a}). [0≤t]·t+sqrt(a⁻¹·π)"),
	Case("BesideTwo","∫dx ([0≤x]*[x≤1]+e^(-a*x^2)+e^(-b*x^2))*λ[x]","ℝ"),
	Case("Disjoined","∫dx [0≤x]*[x≤3]*[x≤a∨b≤x]*λ[x]","ℝ","[a<3∧0≤a]·a+[0≤a∧a<3]·([a<b∧b≤3]·(-b+3)+[b≤a]·(-a+3))+[a<0]·([0<b∧b≤3]·(-b+3)+[b≤0]·3)+[3≤a]·3"),
	Case("DisjoinedStrict","∫dx [0≤x]*[x≤1]*[x<a∨b<x]*λ[x]","ℝ","[0≤a∧a≤1]·([a≤b∧b<1]·(-b+1)+[b<a]·(-a+1))+[a≤1∧0<a]·a+[a<0]·([0≤b∧b<1]·(-b+1)+[b<0])+[1<a]"),
	Case("DisjoinedRate","∫dx [0≤x]*[x<a∨b<x]*e^(-x)*λ[x]","ℝ","[0<a]·(-exp(-a)+1)+[a<0]·([0≤b]·exp(-b)+[b<0])+[0≤a]·([b<a]·exp(-a)+[a≤b]·exp(-b))"),
	Case("DisjoinedLine","∫dx [x≤a∨b≤x]*e^(-x^2)*λ[x]","ℝ","1/2·sqrt(π)·erfc(-a)+[a<b]·(1/2·sqrt(π)·erfc(b))+[b≤a]·(1/2·sqrt(π)·erfc(a))"),
	Case("DisjoinedWeight","∫dx [0≤x]*[x≤1]*[x≤a∨b≤x]*x*λ[x]","ℝ","[a<1∧0≤a]·(1/2·a^2)+[0≤a∧a<1]·([a<b∧b≤1]·(-1/2·b^2+1/2)+[b≤a]·(-1/2·a^2+1/2))+[a<0]·([0<b∧b≤1]·(-1/2·b^2+1/2)+[b≤0]·(1/2))+[1≤a]·(1/2)"),
	Case("DisjoinedCondition","∫dx [0≤x]*[x≤1]*[a≤0∨b≤x]*λ[x]","ℝ","[0<a]·([0<b∧b≤1]·(-b+1)+[b≤0])+[a≤0]"),
	Case("DisjoinedNegation","∫dx [0≤x]*[x≤3]*[¬(a≤x∧x≤b)]*λ[x]","ℝ","[0≤a∧a≤3]·([a≤b∧b<3]·(-b+3)+[b<a]·(-a+3))+[a≤3∧0<a]·a+[a<0]·([0≤b∧b<3]·(-b+3)+[b<0]·3)+[3<a]·3"),
	Case("DisjoinedThree","∫dx [0≤x]*[x≤4]*[x≤a∨(b≤x∧x≤c)]*λ[x]","ℝ","[a<4∧0≤a]·a+[0≤a∧a<4]·([a<b∧b≤4]·([c<4∧b≤c]·(-b+c)+[4≤c]·(-b+4))+[b≤a]·([c<4∧a<c]·(-a+c)+[4≤c]·(-a+4)))+[a<0]·([0<b∧b≤4]·([c<4∧b≤c]·(-b+c)+[4≤c]·(-b+4))+[b≤0]·([c<4∧0≤c]·c+[4≤c]·4))+[4≤a]·4"),
	Case("DisjoinedFunction","λ(t:ℝ).∫dx [0≤x]*[x≤1]*[x≤t∨2*t≤x]*λ[x]","ℝ→ℝ","λ(t:ℝ). [t<1∧0≤t]·t+[0≤t∧t<1]·([t≠0∧t≤1/2]·(-2·t+1)+[t=0])+[t<0]+[1≤t]"),
	Case("DisjoinedNested","∫dy ∫dx [0≤y]*[y≤1]*[0≤x]*[x≤1]*[x≤y/2∨y≤x]*λ[x]*λ[y]","ℝ","3/4"),
	Case("DisjoinedSquares","∫dx [a<x^2]*[x^2≤b]*λ[x]","ℝ","[a<0∧0≤b]·(2·sqrt(b))+[0≤a∧a<b]·([sqrt(b)<-sqrt(a)]·(2·sqrt(b))+[-sqrt(a)≤sqrt(b)]·(-sqrt(a)+sqrt(b)))+[0≤a∧0≤b]·([-sqrt(b)≤sqrt(a)∧a<b]·(-sqrt(a)+sqrt(b))+[sqrt(a)<-sqrt(b)]·(2·sqrt(b)))"),
	Case("DisjoinedPartial","∫dx [0≤x]*[x≤1]*[x≤log(a)∨b≤x]*λ[x]","ℝ","(guard(0<a,[1≤a∧log(a)<1]·([log(a)<b∧b≤1]·(-b+1)+[b≤log(a)]·(-log(a)+1))+[a<1]·([0<b∧b≤1]·(-b+1)+[b≤0])))+(guard(0<a,[log(a)<1∧1≤a]·log(a)+[1≤log(a)]))"),
	Case("DisjoinedDomain","∫dx [0≤x]*[x≤1]*[x≤a∨b≤x]*(x/c)*λ[x]","ℝ","[a<0]·([0<b]·([b≤1]·(guard(c≠0,(-1/2·b^2+1/2)·c⁻¹)))+[b≤0]·(guard(c≠0,c⁻¹·(1/2))))+[a<1]·([0≤a]·(guard(c≠0,c⁻¹·(1/2)·a^2)))+[0≤a]·([a<1]·([a<b]·([b≤1]·(guard(c≠0,(-1/2·b^2+1/2)·c⁻¹)))+[b≤a]·([a<1]·(guard(c≠0,(-1/2·a^2+1/2)·c⁻¹)))))+[1≤a]·(guard(c≠0,c⁻¹·(1/2)))"),
	Case("DisjoinedWhole","∫dx [a≤x^2]*e^(-x^2)*λ[x]","ℝ","[0<a]·(sqrt(π)·erfc(sqrt(a)))+[a≤0]·sqrt(π)"),
	Case("SpreadMoment","∫dx ([x≤0]*exp(x)+[0≤x]*exp(-x))*x^2*λ[x]","ℝ","4"),
	Case("SpreadMean","∫dx ([x≤0]*exp(x)+[0≤x]*exp(-x))*λ[x]*x","ℝ","0"),
	Case("SpreadScaled","∫dx c*([x≤0]*exp(x)+[0≤x]*exp(-x))*λ[x]","ℝ","2·c"),
	Case("SpreadDomain","∫dx ([x≤0]*exp(x)+[0≤x]*exp(-x))/a*λ[x]","ℝ","guard(a≠0,2·a⁻¹)"),
	Case("SpreadRoot","∫dx sqrt(b)*([x≤0]*exp(x)+[0≤x]*exp(-x))*x^2*λ[x]","ℝ","guard(0≤b,4·sqrt(b))"),
	Case("SpreadNested","∫dx x*([x≤0]*exp(x)+[0≤x]*exp(-x))*(x+1)/2*λ[x]","ℝ","2"),
	Case("SpreadSummand","∫dx (([x≤0]*exp(x)+[0≤x]*exp(-x))*x+[1≤x]*exp(-x))*λ[x]","ℝ","exp(-1)"),
	Case("SpreadThree","∫dx ([x≤-1]*exp(x)+[-1≤x≤1]+[1≤x]*exp(-x))*x^2*λ[x]","ℝ","10·exp(-1)+2/3"),
	Case("SpreadGuarded","∫dx [c≤d]*([x≤0]*exp(x)+[0≤x]*exp(-x))*x^2*λ[x]","ℝ","[c≤d]·4"),
	Case("SpreadMask","∫dx [x≤1]*([x≤0]*exp(x)+[0≤x]*exp(-x))*λ[x]","ℝ","-exp(-1)+2"),
	Case("SpreadMaskInterval","∫dx [-1≤x≤1]*([x≤0]*exp(x)+[0≤x]*exp(-x))*λ[x]","ℝ","-2·exp(-1)+2"),
	Case("SpreadMaskPolynomial","∫dx [0≤x]*([x≤1]*x+[1≤x]*exp(1-x))*x*λ[x]","ℝ","7/3"),
	Case("SpreadGrowing","∫dx ([x≤0]*exp(x)+[0≤x]*exp(x))*x^2*λ[x]","ℝ"),
	Case("SpreadGaussian","∫dx ([x≤0]*exp(x)+[0≤x]*exp(-x))*exp(-x^2)*λ[x]","ℝ","sqrt(π)·exp(1/4)·erfc(1/2)"),
	Case("SpreadSymbolicBound","∫dx [x≤t]*([x≤0]*exp(x)+[0≤x]*exp(-x))*λ[x]","ℝ","[0≤t]·(-exp(-t)+1)+[t≤0]·exp(t)+[0<t]"),
	Case("SpreadPower","∫dx ([x≤0]*exp(x)+[0≤x]*exp(-x))^2*λ[x]","ℝ","1"),
	Case("SpreadAxisDomain","∫dx (([x≤0]*exp(x)+[0≤x]*exp(-x))/a+[1≤x]*exp(-x)*sqrt(b))*λ[x]","ℝ","guard(a≠0∧0≤b,sqrt(b)·exp(-1)+2·a⁻¹)"),
	Case("AbsoluteLaplace","∫dx exp(-abs(x))*λ[x]","ℝ","2"),
	Case("AbsoluteDensity","∫dx exp(-abs(x-1)/2)/4*λ[x]","ℝ","1"),
	Case("AbsoluteSlope","∫dx exp(-abs(2*x-1))*λ[x]","ℝ","1"),
	Case("AbsoluteTwo","∫dx exp(-abs(x-1)-abs(x+1))*λ[x]","ℝ","3·exp(-2)"),
	Case("AbsoluteThree","∫dx exp(-abs(x)-2*abs(x-1)-abs(x-3))*λ[x]","ℝ","-1/4·exp(-7)-1/4·exp(-5)+exp(-3)"),
	Case("AbsoluteMoment","∫dx x^2*exp(-abs(x))/2*λ[x]","ℝ","2"),
	Case("AbsoluteFactor","∫dx abs(x)*exp(-abs(x))*λ[x]","ℝ","2"),
	Case("AbsoluteGaussian","∫dx abs(x)*exp(-x^2)*λ[x]","ℝ","1"),
	Case("AbsoluteNormal","∫dx abs(x)*exp(-x^2/2)/sqrt(2*π)*λ[x]","ℝ","2·sqrt(2·π)⁻¹"),
	Case("AbsoluteErf","∫dx abs(x-1)*exp(-x^2)*λ[x]","ℝ","1/2·sqrt(π)·erfc(-1)-1/2·sqrt(π)·erfc(1)+exp(-1)"),
	Case("AbsoluteProduct","∫dx abs(x)*abs(x-1)*abs(x-2)*exp(-x^2)*λ[x]","ℝ","-3/2·sqrt(π)·erf(1)+3/4·sqrt(π)·erf(2)-3/4·sqrt(π)·erfc(2)+3/4·sqrt(π)+exp(-4)-exp(-1)+3"),
	Case("AbsoluteInterval","∫dx [0≤x≤3]*abs(x-1)*exp(-x)*λ[x]","ℝ","-3·exp(-3)+2·exp(-1)"),
	Case("AbsoluteScaled","∫dx c*exp(-abs(x))*λ[x]","ℝ","2·c"),
	Case("AbsoluteDomain","∫dx exp(-abs(x))/a*λ[x]","ℝ","guard(a≠0,2·a⁻¹)"),
	Case("AbsoluteRoot","∫dx sqrt(b)*abs(x)*exp(-x^2)*λ[x]","ℝ","guard(0≤b,sqrt(b))"),
	Case("AbsoluteGuarded","∫dx [c≤d]*exp(-abs(x))*λ[x]","ℝ","[c≤d]·2"),
	Case("AbsolutePieces","∫dx ([x≤0]*exp(x)+[0≤x]*exp(-x))*abs(x)*λ[x]","ℝ","2"),
	Case("AbsoluteSymbolic","∫dx exp(-abs(x-m))*λ[x]","ℝ","2"),
	Case("AbsoluteSquare","∫dx exp(-abs(x^2-1))*λ[x]","ℝ"),
	Case("AbsoluteGrowing","∫dx abs(x)*λ[x]","ℝ"),
	Case("AbsoluteMany","∫dx exp(-abs(x)-abs(x-1)-abs(x-2)-abs(x-3))*λ[x]","ℝ","-1/2·exp(-6)+2·exp(-4)"),
	Case("AbsoluteTermInterval","∫dx [0≤x]*[x≤1]*abs(x-a)*λ[x]","ℝ","[0≤a∧a≤1]·(-1/2·a^2-a·(-a+1)+1/2)+[0<a]·([1<a]·(a-1/2)+[a≤1]·(1/2·a^2))+[a<0]·(-a+1/2)"),
	Case("AbsoluteTermSlope","∫dx exp(-abs(2*x-a)/3)*λ[x]","ℝ","3"),
	Case("AbsoluteTermSum","∫dx exp(-abs(x-a-b))*λ[x]","ℝ","2"),
	Case("AbsoluteTermFactor","∫dx exp(-abs(x-a))*abs(x-a)*λ[x]","ℝ","2"),
	Case("AbsoluteTermMoment","∫dx exp(-abs(x-a))*x^2*λ[x]","ℝ","a·(a-2)-a·(-a-2)+4"),
	Case("AbsoluteTermProduct","∫dx [0≤x]*[x≤1]*abs(2*x-a)*x*λ[x]","ℝ","[0≤a∧a≤2]·(-1/12·a^3+a·(1/8·a^2-1/2)+2/3)+[0<a]·([2<a]·(a·(1/2)-2/3)+[a≤2]·(1/24·a^3))+[a<0]·(-a·(1/2)+2/3)"),
	Case("AbsoluteTermRate","∫dx [0≤x]*exp(-x)*abs(x-a)*λ[x]","ℝ","[0<a]·(a·(-exp(-a)+1)+(a+1)·exp(-a)-1)+[a<0]·(-a+1)+[0≤a]·(-a·exp(-a)-(-a-1)·exp(-a))"),
	Case("AbsoluteTermGaussian","∫dx exp(-x^2)*abs(x-a)*λ[x]","ℝ","-a·(1/2)·sqrt(π)·erfc(a)+a·(1/2)·sqrt(π)·erfc(-a)+exp(-a^2)"),
	Case("AbsoluteTermCurve","∫dx exp(-abs(x-a)-x^2)*λ[x]","ℝ","1/2·sqrt(π)·exp(a+1/4)·erfc(a+1/2)+1/2·sqrt(π)·exp(-a+1/4)·erfc(-a+1/2)"),
	Case("AbsoluteTermTwo","∫dx exp(-abs(x-a))*exp(-abs(x-b))*λ[x]","ℝ","[a<b]·((-a+b)·exp(a-b)+1/2·exp(a-b))+[b<a]·((a-b)·exp(-a+b)+1/2·exp(-a+b))+[a≤b]·(1/2·exp(a-b))+[b≤a]·(1/2·exp(-a+b))"),
	Case("AbsoluteTermMixed","∫dx exp(-abs(x-a)-abs(x-1))*λ[x]","ℝ","[1<a]·((a-1)·exp(-a+1)+1/2·exp(-a+1))+[a<1]·((-a+1)·exp(a-1)+1/2·exp(a-1))+[1≤a]·(1/2·exp(-a+1))+[a≤1]·(1/2·exp(a-1))"),
	Case("AbsoluteTermScaled","∫dx c*exp(-abs(x-a))*λ[x]","ℝ","2·c"),
	Case("AbsoluteTermDomain","∫dx exp(-abs(x-a))/c*λ[x]","ℝ","guard(c≠0,2·c⁻¹)"),
	Case("AbsoluteTermGuarded","∫dx [c≤d]*exp(-abs(x-a))*λ[x]","ℝ","[c≤d]·2"),
	Case("AbsoluteTermFunction","λ(t:ℝ).∫dx exp(-abs(x-t))*abs(x)*λ[x]","ℝ→ℝ","λ(t:ℝ). [0<t]·(((t-1)·exp(t)+1)·exp(-t)+exp(-t))+[t<0]·((-(t+1)·exp(-t)+1)·exp(t)+exp(t))+[0≤t]·(t+1)+[t≤0]·(-t+1)"),
	Case("AbsoluteTermNested","∫dx ∫dy [0≤x]*[x≤1]*[0≤y]*[y≤1]*abs(x-y)*λ[x]*λ[y]","ℝ","1/3"),
	Case("AbsoluteTermPartial","∫dx [0≤x]*[x≤1]*abs(x-log(a))*λ[x]","ℝ"),
	Case("AbsoluteTermThree","∫dx exp(-abs(x-a)-abs(x-b)-abs(x-c))*λ[x]","ℝ"),
	Case("AbsoluteTermInner","∫dx [0≤x]*[x≤1]*abs(abs(x-a)-b)*λ[x]","ℝ"),
	Case("AbsoluteTermRateTerm","∫dx exp(-abs(a-x)/b)*λ[x]","ℝ"),
	Case("GaussianSymbolic","∫dx exp(-(x-m)^2)*λ[x]","ℝ","sqrt(π)"),
	Case("GaussianSymbolicOffset","∫dx exp(-x^2+a)*λ[x]","ℝ","sqrt(π)·exp(a)"),
	Case("GaussianSymbolicMean","∫dx x*exp(-(x-m)^2/2)/sqrt(2*π)*λ[x]","ℝ","m"),
	Case("GaussianSymbolicSecond","∫dx x^2*exp(-(x-m)^2/2)*λ[x]","ℝ","(m^2+1)·sqrt(2·π)"),
	Case("GaussianSymbolicCubic","∫dx (x^3+2*x)*exp(-(x-m)^2)*λ[x]","ℝ","(m^3+m·(7/2))·sqrt(π)"),
	Case("GaussianSymbolicTilt","∫dx exp(-x^2+b*x)*λ[x]","ℝ","sqrt(π)·exp(1/4·b^2)"),
	Case("GaussianSymbolicMixed","∫dx exp(a+2*x-x^2)*λ[x]","ℝ","sqrt(π)·exp(a+1)"),
	Case("GaussianSymbolicSlope","∫dx exp(-(2*x-m)^2)*λ[x]","ℝ","sqrt(1/4·π)"),
	Case("GaussianSymbolicProduct","∫dx exp(-(x-a)*(x-b))*λ[x]","ℝ","sqrt(π)·exp(-a·b+1/4·(a+b)^2)"),
	Case("GaussianSymbolicConvolution","∫dx exp(-x^2)*exp(-(y-x)^2)*λ[x]","ℝ","sqrt(1/2·π)·exp(-1/2·y^2)"),
	Case("GaussianSymbolicPosterior","∫dx x*exp(-(x-m)^2/2)*exp(-(y-x)^2/2)/(2*π)*λ[x]","ℝ"),
	Case("GaussianSymbolicNested","∫dy (∫dx exp(-x^2-y^2)*λ[x])*λ[y]","ℝ","π"),
	Case("GaussianSymbolicFunction","λ(m:ℝ). ∫dx exp(-(x-m)^2)*λ[x]","ℝ→ℝ","λ(m:ℝ). sqrt(π)"),
	Case("GaussianSymbolicScaled","∫dx b*x*exp(-(x-m)^2)*a*λ[x]","ℝ","b·m·a·sqrt(π)"),
	Case("GaussianSymbolicGuarded","∫dx [c≤d]*exp(-(x-m)^2)*λ[x]","ℝ","[c≤d]·sqrt(π)"),
	Case("GaussianSymbolicTwoWeights","∫dx exp(-x^2)*λ[x]*exp(a*x)","ℝ","sqrt(π)·exp(1/4·a^2)"),
	Case("GaussianSymbolicPartial","∫dx exp(-x^2+1/a)*λ[x]","ℝ","sqrt(π)·exp(a⁻¹)"),
	Case("Curvature","∫dx exp(a*x^2)*λ[x]","ℝ","sqrt(-a⁻¹·π)"),
	Case("CurvatureVariance","∫dx exp(-(x-m)^2/(2*v))*λ[x]","ℝ","guard(0<v,sqrt(2·v·π))"),
	Case("CurvatureNormal","∫dx exp(-(x-m)^2/(2*v))/sqrt(2*π*v)*λ[x]","ℝ","guard(0<v,(1:ℝ))"),
	Case("CurvatureDeviation","∫dx exp(-(x-m)^2/(2*s^2))/(s*sqrt(2*π))*λ[x]","ℝ","guard(s≠0,s⁻¹·abs(s))"),
	Case("CurvatureFactor","∫dx 2*exp(-a*x^2+b*x)*λ[x]","ℝ","2·sqrt(a⁻¹·π)·exp(a⁻¹·(1/4)·b^2)"),
	Case("CurvatureInverse","∫dx exp(c-a*x^2)/b*λ[x]","ℝ","b⁻¹·sqrt(a⁻¹·π)·exp(c)"),
	Case("CurvatureInverses","∫dx exp(-a*x^2)/(b*c)*λ[x]","ℝ","guard(b≠0∧(c≠0∧0<a),b⁻¹·c⁻¹·sqrt(a⁻¹·π))"),
	Case("CurvatureCircle","∫dx 2*π*exp(-a*x^2)*λ[x]","ℝ","2·sqrt(a⁻¹·π)·π"),
	Case("CurvatureSquare","∫dx exp(-a^2*x^2)*λ[x]","ℝ","sqrt((a^2)⁻¹·π)"),
	Case("CurvatureFunction","λ(v:ℝ).∫dx exp(-x^2/(2*v))*λ[x]","ℝ→ℝ","λ(v:{v:ℝ | 0<v}). sqrt(2·v·π)"),
	Case("CurvatureBound","λ(b:ℝ).∫dx exp(-a*x^2)*π/b*λ[x]","ℝ→ℝ","λ(b:{b:ℝ | b≠0∧0<a}). b⁻¹·sqrt(a⁻¹·π)·π"),
	Case("CurvatureGuarded","∫dx [c≤d]*exp(-a*x^2)*λ[x]","ℝ","[c≤d]·sqrt(a⁻¹·π)"),
	Case("CurvatureScale","∫dx c*exp(-a*x^2)*λ[x]","ℝ","[c≠0]·(c·sqrt(a⁻¹·π))"),
	Case("CurvatureRoot","∫dx sqrt(c)*exp(-a*x^2)*λ[x]","ℝ","guard(c=0∨0<c∧0<a,[c≠0]·sqrt(c·a⁻¹·π))"),
	Case("CurvatureScaleFunction","λ(a:ℝ).∫dx c*exp(-a*x^2)*λ[x]","ℝ→ℝ","λ(a:{a:ℝ | c=0∨0<a}). [c≠0]·(c·sqrt(a⁻¹·π))"),
	Case("CurvatureScaleNormal","∫dx c*exp(-x^2/(2*v))/sqrt(2*π*v)*λ[x]","ℝ","guard(0<v,[c≠0]·c)"),
	Case("CurvaturePolynomial","∫dx x^2*exp(-a*x^2)*λ[x]","ℝ","a⁻¹·(1/2)·sqrt(a⁻¹·π)"),
	Case("CurvatureMean","∫dx x*exp(-(x-m)^2/(2*v))/sqrt(2*π*v)*λ[x]","ℝ","guard(0<v,m)"),
	Case("CurvatureSecond","∫dx x^2*exp(-(x-m)^2/(2*v))/sqrt(2*π*v)*λ[x]","ℝ","guard(0<v,m^2+v)"),
	Case("CurvatureFourth","∫dx x^4*exp(-x^2/(2*v))/sqrt(2*π*v)*λ[x]","ℝ","guard(0<v,3·v^2)"),
	Case("CurvatureOdd","∫dx (x^3+x)*exp(-a*x^2)*λ[x]","ℝ","0"),
	Case("CurvatureMixed","∫dx (1+x^2)*exp(-a*x^2)*λ[x]","ℝ","(1+a⁻¹·(1/2))·sqrt(a⁻¹·π)"),
	Case("CurvatureLinear","∫dx x^2*exp(-a*x^2-b*x)*λ[x]","ℝ","((a^2)⁻¹·(1/4)·b^2+a⁻¹·(1/2))·sqrt(a⁻¹·π)·exp(a⁻¹·(1/4)·b^2)"),
	Case("CurvatureOddFunction","λ(a:ℝ).∫dx (x^3+x)*exp(-a*x^2)*λ[x]","ℝ→ℝ","λ(a:{a:ℝ | 0<a}). (0:ℝ)"),
	Case("CurvatureDegree","∫dx x^17*exp(-a*x^2)*λ[x]","ℝ"),
	Case("CurvatureCentral","∫dx (x-m)^2*exp(-(x-m)^2/(2*v))/sqrt(2*π*v)*λ[x]","ℝ","guard(0<v,v)"),
	Case("CurvatureShifted","∫dx (x-m)^2*exp(-a*x^2)*λ[x]","ℝ","(m^2+a⁻¹·(1/2))·sqrt(a⁻¹·π)"),
	Case("CurvatureClosed","∫dx (a*x+1)^2*exp(-b*x^2)*λ[x]","ℝ","(b⁻¹·(1/2)·a^2+1)·sqrt(b⁻¹·π)"),
	Case("CurvatureForm","∫dx (x/b+π*c)*x*exp(-a*x^2+x)*λ[x]","ℝ","guard(b≠0∧0<a,(c·a⁻¹·(1/2)·π+b⁻¹·a⁻¹·(1/2)+b⁻¹·(a^2)⁻¹·(1/4))·sqrt(a⁻¹·π)·exp(a⁻¹·(1/4)))"),
	Case("CurvatureAbsent","∫dx (x^2+m)*exp(-a*x^2)*λ[x]","ℝ","(m+a⁻¹·(1/2))·sqrt(a⁻¹·π)"),
	Case("CurvatureVanishing","∫dx (c*x)^2*exp(-a*x^2)*λ[x]","ℝ","[c≠0]·(a⁻¹·(1/2)·c^2·sqrt(a⁻¹·π))"),
	Case("CurvatureEither","∫dx (c*x+d)*exp(-a*x^2)*λ[x]","ℝ","[d≠0∨c≠0]·(d·sqrt(a⁻¹·π))"),
	Case("CurvatureSteady","∫dx (c*x+d)*exp(-a*x^2)/b*λ[x]","ℝ","guard(b≠0∧(d=0∧c=0)∨b≠0∧0<a,[d≠0∨c≠0]·(d·b⁻¹·sqrt(a⁻¹·π)))"),
	Case("CurvatureBoth","∫dx b*(c*x+d)*exp(-a*x^2)*λ[x]","ℝ","[b≠0∧d≠0∨b≠0∧c≠0]·(b·d·sqrt(a⁻¹·π))"),
	Case("CurvatureScaleMonic","∫dx b*(x+d)*exp(-a*x^2)*λ[x]","ℝ","[b≠0]·(b·d·sqrt(a⁻¹·π))"),
	Case("CurvatureSkipped","∫dx (1-x/2)*exp(-a*x^2)*λ[x]","ℝ","sqrt(a⁻¹·π)"),
	Case("CurvatureSkippedOdd","∫dx (-x)*exp(-a*x^2)*λ[x]","ℝ","0"),
	Case("CurvatureSkippedTerms","∫dx (b+x)*(1-x/3)*exp(-a*x^2)*λ[x]","ℝ","(b-a⁻¹·(1/6))·sqrt(a⁻¹·π)"),
	Case("GaussianSymbolicLinear","∫dx exp(a*x)*λ[x]","ℝ"),
	Case("GaussianSymbolicPrefactor","∫dx (x-m)^2*exp(-(x-m)^2/2)*λ[x]","ℝ","sqrt(2·π)"),
	Case("GaussianSymbolicPrefactorShift","∫dx (x+a)*exp(-x^2)*λ[x]","ℝ","a·sqrt(π)"),
	Case("GaussianSymbolicPrefactorSquare","∫dx (a*x+b)^2*exp(-x^2)*λ[x]","ℝ","(1/2·a^2+b^2)·sqrt(π)"),
	Case("GaussianSymbolicPrefactorRoots","∫dx (x-m)*(x-n)*exp(-x^2)*λ[x]","ℝ","(m·n+1/2)·sqrt(π)"),
	Case("GaussianSymbolicPrefactorKurtosis","∫dx (x-m)^4*exp(-(x-m)^2/2)/sqrt(2*π)*λ[x]","ℝ","3"),
	Case("GaussianSymbolicPrefactorSkewness","∫dx (x-m)^3*exp(-(x-m)^2/2)*λ[x]","ℝ","0"),
	Case("GaussianSymbolicPrefactorMixed","∫dx x*(x-m)*exp(-(x-m)^2)*λ[x]","ℝ","1/2·sqrt(π)"),
	Case("GaussianSymbolicPrefactorPartial","∫dx (x+1/a)*exp(-x^2)*λ[x]","ℝ","a⁻¹·sqrt(π)"),
	Case("GaussianSymbolicPrefactorTilted","∫dx (c*x^2+d)*exp(-x^2+b*x)*λ[x]","ℝ","(c·(1/4)·b^2+c·(1/2)+d)·sqrt(π)·exp(1/4·b^2)"),
	Case("GaussianSymbolicPrefactorScaled","∫dx (x-m)^2*exp(-(x-n)^2)*a*λ[x]","ℝ","a·(m^2-2·m·n+n^2+1/2)·sqrt(π)"),
	Case("GaussianSymbolicPrefactorProduct","∫dx (x*(x-a)+b)*exp(-x^2)*λ[x]","ℝ","(b+1/2)·sqrt(π)"),
	Case("GaussianSymbolicPrefactorDegree","∫dx (x-m)^17*exp(-x^2)*λ[x]","ℝ"),
	Case("StrictGuardGaussian","∫dx exp(-(x-1/a)^2)*λ[x]*x","ℝ","guard(a≠0,a⁻¹·sqrt(π))"),
	Case("StrictGuardTwo","∫dx x*λ[x]*exp(-(x-1/a)^2)*exp(-x^2+1/b)","ℝ","guard(b≠0∧a≠0,a⁻¹·(1/2)·sqrt(1/2·π)·exp(b⁻¹-(a^2)⁻¹·(1/2)))"),
	Case("StrictGuardSquare","∫dx (x*exp(-x^2+1/b))^2*λ[x]","ℝ","guard(b≠0,1/4·sqrt(1/2·π)·exp(2·b⁻¹))"),
	Case("StrictGuardMasked","∫dx exp(-(x-1/a)^2)*λ[x]*x^2*[c≤d]","ℝ","guard(a≠0,[c≤d]·((1/2+(a^2)⁻¹)·sqrt(π)))"),
	Case("StrictGuardLeft","∫dx λ[x]*exp(-(x-1/b)^2)*x","ℝ","guard(b≠0,b⁻¹·sqrt(π))"),
	Case("StrictGuardPower","∫dx λ[x]*(exp(-(x-1/b)^2)*x)^2","ℝ","guard(b≠0,(1/4+(b^2)⁻¹)·sqrt(1/2·π))"),
	Case("StrictGuardRetained","∫dx exp(-(x-1/a)^4)*λ[x]*x","ℝ","guard(a≠0,∫dx (x·exp(-(x-a⁻¹)^4))·λ[x])"),
	Case("StrictGuardAxis","∫dx (x+1/a)*λ[x]*[0≤x]*[x≤1]","ℝ","guard(a≠0,1/2+a⁻¹)"),
	Case("ExponentialShifted","∫dx [0≤x≤1]*exp(x+1)*λ[x]","ℝ","(e-1)·e"),
	Case("ExponentialOffsetSum","∫dx [0≤x≤1]*exp(2*x+a+b)*λ[x]","ℝ","(1/2·exp(2)-1/2)·exp(a+b)"),
	Case("ExponentialOffsetTerms","∫dx [0≤x≤1]*(x+exp(a+x))*λ[x]","ℝ","(e-1)·exp(a)+1/2"),
	Case("ExponentialOffsetScaled","∫dx [0≤x≤1]*c*exp(x+1)*x*λ[x]","ℝ","c·e"),
	Case("ExponentialOffsetWeight","∫dx [0≤x≤1]*exp(x+1)*λ[x]*exp(x)","ℝ","(1/2·exp(2)-1/2)·e"),
	Case("HalfLineOffset","∫dx [0≤x]*exp(a-x)*λ[x]","ℝ","exp(a)"),
	Case("HalfLineOffsetMoment","∫dx [0≤x]*x*exp(1-2*x)*λ[x]","ℝ","1/4·e"),
	Case("HalfLineOffsetBound","∫dx [a≤x]*exp(b-x)*λ[x]","ℝ","exp(-a+b)"),
	Case("HalfLineOffsetGrowing","∫dx [0≤x]*exp(a+x)*λ[x]","ℝ"),
	Case("CdfNormal","∫dx [x≤t]*exp(-(x-m)^2/(2*v))/sqrt(2*π*v)*λ[x]","ℝ","guard(0<v,1/2·erfc((-t+m)·sqrt(v⁻¹·(1/2))))"),
	Case("CdfTail","∫dx [a≤x]*exp(-x^2/(2*v))*λ[x]","ℝ","guard(0<v,1/2·sqrt(2·v·π)·erfc(a·sqrt(v⁻¹·(1/2))))"),
	Case("CdfDeviation","∫dx [x≤t]*exp(-(x-m)^2/(2*s^2))/(s*sqrt(2*π))*λ[x]","ℝ","guard(s≠0,s⁻¹·(1/2)·abs(s)·erfc((-t+m)·sqrt((s^2)⁻¹·(1/2))))"),
	Case("CdfScale","∫dx [0≤x]*c*exp(-x^2/v)*λ[x]","ℝ","guard(v≠0∧c=0∨0<v,[c≠0]·(c·(1/2)·sqrt(v·π)))"),
	Case("CdfFunction","λ(t:ℝ).∫dx [x≤t]*exp(-(x-m)^2/(2*v))/sqrt(2*π*v)*λ[x]","ℝ→ℝ","λ(t:{t:ℝ | 0<v}). 1/2·erfc((m-t)·sqrt(v⁻¹·(1/2)))"),
	Case("CdfBelowScale","∫dx [x<b]*c*exp(m*x-x^2/v)*λ[x]","ℝ","guard(v≠0∧c=0∨0<v,[c≠0]·(c·(1/2)·sqrt(v·π)·exp(v·(1/4)·m^2)·erfc((m·v·(1/2)-b)·sqrt(v⁻¹))))"),
	Case("CdfVanishing","∫dx [0≤x]*exp(-a*x^2)*λ[x]","ℝ"),
	Case("CdfPolynomial","∫dx [0≤x]*x^2*exp(-x^2/v)*λ[x]","ℝ"),
	Case("RateAbove","∫dx [0≤x]*exp(-r*x)*λ[x]","ℝ","guard(0<r,r⁻¹)"),
	Case("RateDensity","∫dx [0≤x]*r*exp(-r*x)*λ[x]","ℝ","guard(r=0∨0<r,[r≠0])"),
	Case("RateBound","∫dx [a≤x]*exp(-r*x)*λ[x]","ℝ","guard(0<r,r⁻¹·exp(-a·r))"),
	Case("RateBelow","∫dx [x≤b]*exp(r*x+c)*λ[x]","ℝ","guard(0<r,r⁻¹·exp(b·r+c))"),
	Case("RateScale","∫dx [0≤x]*exp(-x/s)/s*λ[x]","ℝ","guard(0<s,(1:ℝ))"),
	Case("RateCircle","∫dx [x≤0]*2*exp(r*x)/π*λ[x]","ℝ","guard(0<r,2·r⁻¹·π⁻¹)"),
	Case("RateSurvival","λ(t:ℝ).∫dx [t<x]*r*exp(-r*x)*λ[x]","ℝ→ℝ","λ(t:{t:ℝ | r=0∨0<r}). [r≠0]·exp(-r·t)"),
	Case("RateBelowMasked","∫dx [x<b]*c*exp(r*x)*λ[x]","ℝ","guard(c=0∨0<r,[c≠0]·(c·r⁻¹·exp(b·r)))"),
	Case("RateSquare","∫dx [0≤x]*exp(-r^2*x)*λ[x]","ℝ","guard(r≠0,(r^2)⁻¹)"),
	Case("RateGuarded","∫dx [c≤d]*[0≤x]*exp(-r*x)*λ[x]","ℝ","[c≤d]·(guard(0<r,r⁻¹))"),
	Case("RatePolynomial","∫dx [0≤x]*x*exp(-r*x)*λ[x]","ℝ","guard(0<r,(r^2)⁻¹)"),
	Case("RateMean","∫dx [0≤x]*x*r*exp(-r*x)*λ[x]","ℝ","guard(r=0∨0<r,[r≠0]·r⁻¹)"),
	Case("RateSecond","∫dx [0≤x]*x^2*r*exp(-r*x)*λ[x]","ℝ","guard(r=0∨0<r,[r≠0]·(2·(r^2)⁻¹))"),
	Case("RateShifted","∫dx [a≤x]*x^2*exp(-r*x)*λ[x]","ℝ","guard(0<r,(r⁻¹·a^2+2·a·(r^2)⁻¹+2·(r^3)⁻¹)·exp(-a·r))"),
	Case("RateClosed","∫dx [1/2<x]*(2*x-1)^2*exp(-r*x)*λ[x]","ℝ","guard(0<r,8·(r^3)⁻¹·exp(-r·(1/2)))"),
	Case("RateFraction","∫dx [0≤x]*(x/2-1/3)*exp(-r*x)*λ[x]","ℝ","guard(0<r,-r⁻¹·(1/3)+(r^2)⁻¹·(1/2))"),
	Case("RateGamma","∫dx [0<x]*x^3*exp(-x/s)*λ[x]","ℝ","guard(0<s,6·s^4)"),
	Case("RateFactorial","∫dx [0≤x]*x^16*exp(-r*x)*λ[x]","ℝ","guard(0<r,20922789888000·(r^17)⁻¹)"),
	Case("RateInverse","∫dx [0≤x]*x^2*exp(-r*x-c)/b*λ[x]","ℝ","guard(b≠0∧0<r,2·b⁻¹·(r^3)⁻¹·exp(-c))"),
	Case("RateBelowPolynomial","∫dx [x≤b]*(x+1)*exp(r*x)*λ[x]","ℝ","guard(0<r,(b·r⁻¹+r⁻¹-(r^2)⁻¹)·exp(b·r))"),
	Case("RateBelowZero","∫dx [x<0]*x*exp(r*x)*λ[x]","ℝ","guard(0<r,-(r^2)⁻¹)"),
	Case("RateBelowMean","∫dx [x≤b]*x*c*exp(r*x)*λ[x]","ℝ","guard(c=0∨0<r,[c≠0]·(c·(b·r⁻¹-(r^2)⁻¹)·exp(b·r)))"),
	Case("RateMeanFunction","λ(t:ℝ).∫dx [t≤x]*x*r*exp(-r*x)*λ[x]","ℝ→ℝ","λ(t:{t:ℝ | r=0∨0<r}). [r≠0]·(r·(t·r⁻¹+(r^2)⁻¹)·exp(-r·t))"),
	Case("RatePolynomialGuarded","∫dx [c≤d]*[1≤x]*x*exp(-r*x)*λ[x]","ℝ","[c≤d]·(guard(0<r,(r⁻¹+(r^2)⁻¹)·exp(-r)))"),
	Case("RateDegree","∫dx [0≤x]*x^17*exp(-r*x)*λ[x]","ℝ"),
	Case("RateTerms","∫dx [0≤x]*(x+m)*exp(-r*x)*λ[x]","ℝ"),
	Case("RateBetween","∫dx [0≤x≤1]*exp(-r*x)*λ[x]","ℝ","[r≠0]·(-r⁻¹·exp(-r)+r⁻¹)+[r=0]"),
	Case("RateBetweenPolynomial","∫dx [0≤x≤1]*x*exp(-r*x)*λ[x]","ℝ","[r≠0]·((-r⁻¹-(r^2)⁻¹)·exp(-r)+(r^2)⁻¹)+[r=0]·(1/2)"),
	Case("RateBetweenBounds","∫dx [a≤x≤b]*exp(r*x)*λ[x]","ℝ","[a≤b]·([r≠0]·(-r⁻¹·exp(a·r)+r⁻¹·exp(b·r))+[r=0]·(-a+b))"),
	Case("RateBetweenScaled","∫dx [a≤x≤b]*x*c*exp(r*x+d)*λ[x]","ℝ",
		"[a≤b]·(c·([r≠0]·(-(a·r⁻¹-(r^2)⁻¹)·exp(a·r+d)+(b·r⁻¹-(r^2)⁻¹)·exp(b·r+d))+[r=0]·((-1/2·a^2+1/2·b^2)·exp(d))))"),
	Case("RateBetweenStrict","∫dx [0<x<t]*r*exp(-r*x)*λ[x]","ℝ","[0<t]·(r·([r≠0]·(-r⁻¹·exp(-t·r)+r⁻¹)+[r=0]·t))"),
	Case("RateBetweenSum","∫dx [0≤x≤1]*(exp(-r*x)+exp(-x))*λ[x]","ℝ","[r≠0]·(-r⁻¹·exp(-r)+r⁻¹)+[r=0]-exp(-1)+1"),
	Case("RateBetweenInverse","∫dx [0≤x≤1]*exp(-x/s)*λ[x]","ℝ","guard(s≠0,-s·exp(-s⁻¹)+s)"),
	Case("RateBetweenCircle","∫dx [0≤x≤1]*x^2*exp(π*x)*λ[x]","ℝ","(π⁻¹-2·(π^2)⁻¹+2·(π^3)⁻¹)·exp(π)-2·(π^3)⁻¹"),
	Case("RateBetweenFunction","λ(t:ℝ).∫dx [0≤x≤t]*r*exp(-r*x)*λ[x]","ℝ→ℝ","λ(t:ℝ). [0≤t]·(r·([r≠0]·(-r⁻¹·exp(-r·t)+r⁻¹)+[r=0]·t))"),
	Case("RateBetweenGuarded","∫dx [c≤d]*[0≤x≤1]*exp(-r*x)*λ[x]","ℝ","[c≤d]·([r≠0]·(-r⁻¹·exp(-r)+r⁻¹)+[r=0])"),
	Case("RateBetweenDegree","∫dx [0≤x≤1]*x^17*exp(-r*x)*λ[x]","ℝ"),
	Case("RateBetweenTerms","∫dx [0≤x≤1]*(x+m)*exp(-r*x)*λ[x]","ℝ","[r≠0]·((-m·r⁻¹-r⁻¹-(r^2)⁻¹)·exp(-r)+m·r⁻¹+(r^2)⁻¹)+[r=0]·(m+1/2)"),
	Case("RateBetweenTermsBounds","∫dx [a≤x≤b]*(c*x^2+d)*exp(r*x)*λ[x]","ℝ",
		"[a≤b]·([r≠0]·(-(c·r⁻¹·a^2-2·a·c·(r^2)⁻¹+d·r⁻¹+2·c·(r^3)⁻¹)·exp(a·r)+(c·r⁻¹·b^2-2·b·c·(r^2)⁻¹+d·r⁻¹+2·c·(r^3)⁻¹)·exp(b·r))+[r=0]·(-c·(1/3)·a^3+c·(1/3)·b^3-a·d+b·d))"),
	Case("RateBetweenTermsScaled","∫dx [0≤x≤1]*(x-m)^2*r*exp(-r*x)*λ[x]","ℝ",
		"r·([r≠0]·((-r⁻¹·m^2+2·m·r⁻¹+2·m·(r^2)⁻¹-r⁻¹-2·(r^2)⁻¹-2·(r^3)⁻¹)·exp(-r)+r⁻¹·m^2-2·m·(r^2)⁻¹+2·(r^3)⁻¹)+[r=0]·(m^2-m+1/3))"),
	Case("RateBetweenTermsProduct","∫dx [0≤x≤t]*(m*x+1)*(x-1)*exp(-x/s)*λ[x]","ℝ",
		"[0≤t]·(guard(s≠0,2·m·s^3-m·s^2+s^2+(-m·s·t^2-2·t·m·s^2-2·m·s^3+t·m·s+m·s^2-t·s-s^2+s)·exp(-t·s⁻¹)-s))"),
	Case("RateBetweenTermsDegree","∫dx [0≤x≤1]*(x^17+m)*exp(-r*x)*λ[x]","ℝ"),
	Case("RateBetweenTermsFactor","∫dx [0≤x≤1]*(x+m)*(exp(-r*x)+1)*λ[x]","ℝ",
		"m·([r≠0]·(-r⁻¹·exp(-r)+r⁻¹)+[r=0])+m+[r≠0]·((-r⁻¹-(r^2)⁻¹)·exp(-r)+(r^2)⁻¹)+[r=0]·(1/2)+1/2"),
	Case("RateSum","∫dx [0≤x]*(exp(-r*x)+exp(-x))*λ[x]","ℝ","(guard(0<r,r⁻¹))+1"),
	Case("LimitOffset","lim[x→∞] exp(a-x)","ℝ","0"),
	Case("LimitOffsetBottom","lim[x→-∞] x*exp(a+b+3*x)","ℝ","0"),
	Case("LimitOffsetGrowing","lim[x→∞] exp(a+x)","ℝ"),
	Case("ExponentialSymbolicRate","∫dx [0≤x≤1]*r*exp(-r*x)*λ[x]","ℝ","r·([r≠0]·(-r⁻¹·exp(-r)+r⁻¹)+[r=0])"),
	Case("CurveHalfLine","∫dx [0≤x]*x*exp(-x^2)*λ[x]","ℝ","1/2"),
	Case("CurveInterval","∫dx [0≤x≤1]*x*exp(-x^2)*λ[x]","ℝ","-1/2·exp(-1)+1/2"),
	Case("CurveSymbolicBound","∫dx [a≤x]*x*exp(-x^2)*λ[x]","ℝ","1/2·exp(-a^2)"),
	Case("CurveSymbolicBounds","∫dx [a≤x≤b]*x*exp(-x^2/2)*λ[x]","ℝ","[a≤b]·(exp(-1/2·a^2)-exp(-1/2·b^2))"),
	Case("CurveGrowing","∫dx [0≤x≤1]*(2*x+1)*exp(x^2+x)*λ[x]","ℝ","exp(2)-1"),
	Case("CurveMoment","∫dx [0≤x]*x^3*exp(-x^2)*λ[x]","ℝ","1/2"),
	Case("CurveCubic","∫dx [0≤x]*x^2*exp(-x^3)*λ[x]","ℝ","1/3"),
	Case("CurveScaled","∫dx [0≤x]*c*x*exp(-x^2)*λ[x]","ℝ","c·(1/2)"),
	Case("CurveTwoScales","∫dx [0<x]*[x<1]*c*x*exp(x^2)*d*λ[x]","ℝ","c·d·(1/2·e-1/2)"),
	Case("CurveSum","∫dx [0≤x]*(x*exp(-x^2)+exp(-x))*λ[x]","ℝ","3/2"),
	Case("CurveConstant","∫dx [0≤x]*x*exp(-x^2+1)*λ[x]","ℝ","1/2·e"),
	Case("CurveCdf","λ(a:ℝ).∫dx [0≤x]*[x≤a]*2*x*exp(-x^2)*λ[x]","ℝ→ℝ","λ(a:ℝ). [0≤a]·(-exp(-a^2)+1)"),
	Case("CurveGuarded","∫dx [c≤d]*[0≤x]*x*exp(-x^2)*λ[x]","ℝ","[c≤d]·(1/2)"),
	Case("CurveLaw","∫dx ([0≤x]*2*x*exp(-x^2)*λ[x])*x^2","ℝ","1"),
	Case("CurveHalfLineGrowing","∫dx [0≤x]*x*exp(x^2)*λ[x]","ℝ"),
	Case("CurveOffset","∫dx [0≤x]*x*exp(-x^2+a)*λ[x]","ℝ","1/2·exp(a)"),
	Case("CurveOffsetInterval","∫dx [0≤x≤1]*x*exp(b-x^2)*c*λ[x]","ℝ","c·(-1/2·exp(-1)+1/2)·exp(b)"),
	Case("CurveOffsetShift","∫dx [1≤x]*(x-1)*exp(a-(x-1)^2)*λ[x]","ℝ","1/2·exp(a)"),
	Case("CurveOffsetLinear","∫dx [0≤x]*x*exp(a-x)*exp(-x^2+x)*λ[x]","ℝ","1/2·exp(a)"),
	Case("CurveOffsetSum","∫dx [0≤x]*(x*exp(-x^2+a)+exp(b-x))*λ[x]","ℝ","1/2·exp(a)+exp(b)"),
	Case("CurveOffsetBounds","∫dx [u≤x≤v]*(2*x+1)*exp(x^2+x+w)*λ[x]","ℝ","[u≤v]·((-exp(u·(u+1))+exp(v·(v+1)))·exp(w))"),
	Case("CurveMean","∫dx [m≤x]*(x-m)*exp(-(x-m)^2)*λ[x]","ℝ","1/2"),
	Case("CurveCurvature","∫dx [0≤x]*x*exp(-a*x^2)*λ[x]","ℝ"),
	Case("DomainHalfLine","∫dx [0≤x]*exp(-x)/a*λ[x]","ℝ","guard(a≠0,a⁻¹)"),
	Case("DomainInterval","∫dx [0≤x]*[x≤1]*exp(x)/a*λ[x]","ℝ","guard(a≠0,(e-1)·a⁻¹)"),
	Case("DomainSwapped","∫dx [x≤1]*[0≤x]*exp(x)/a*λ[x]","ℝ","guard(a≠0,(e-1)·a⁻¹)"),
	Case("DomainStrict","∫dx [0<x]*[x<1]*(x+1/a)*λ[x]","ℝ","guard(a≠0,1/2+a⁻¹)"),
	Case("DomainRoot","∫dx [0≤x]*exp(-x)*sqrt(a)*λ[x]","ℝ","guard(0≤a,sqrt(a))"),
	Case("DomainLogarithm","∫dx [0≤x]*exp(-x)*log(a)*λ[x]","ℝ","guard(0<a,log(a))"),
	Case("DomainSum","∫dx [0≤x]*(x*exp(-x^2)/a+exp(-x)/b)*λ[x]","ℝ","guard(a≠0∧b≠0,b⁻¹+a⁻¹·(1/2))"),
	Case("DomainOffset","∫dx [0≤x≤1]*x*exp(-x^2+1/a)*λ[x]","ℝ","guard(a≠0,(-1/2·exp(-1)+1/2)·exp(a⁻¹))"),
	Case("DomainSymbolicBounds","∫dx [u≤x≤v]*exp(x)/a*λ[x]","ℝ","[u≤v]·(guard(a≠0,(-exp(u)+exp(v))·a⁻¹))"),
	Case("DomainGuarded","∫dx [c≤d]*[0≤x]*exp(-x)/a*λ[x]","ℝ","[c≤d]·(guard(a≠0,a⁻¹))"),
	Case("DomainGuardedStrict","∫dx [c<d]*[0≤x≤1]*sqrt(a)*x*λ[x]","ℝ","[c<d]·(guard(0≤a,1/2·sqrt(a)))"),
	Case("DomainTwoGuards","∫dx [c≤d]*[e<f]*[0≤x]*exp(-x)/a*λ[x]","ℝ","[c≤d]·([e<f]·(guard(a≠0,a⁻¹)))"),
	Case("DomainNested","λ(t:ℝ).∫dx [0≤x]*[x≤t]*exp(-x)/a*λ[x]","ℝ→ℝ","λ(t:ℝ). [0≤t]·(guard(a≠0,(-exp(-t)+1)·a⁻¹))"),
	Case("DomainAxis","∫dx [1≤x≤2]*(1/x)*λ[x]","ℝ","log(2)"),
	Case("DomainAxisRoot","∫dx [1≤x≤2]*sqrt(x)*λ[x]","ℝ","4/3·sqrt(2)-2/3"),
	Case("Quotient","∫dx [1≤x≤2]*x^(-2)*λ[x]","ℝ","1/2"),
	Case("QuotientSum","∫dx [1≤x≤2]*(1/x+x)*λ[x]","ℝ","log(2)+3/2"),
	Case("QuotientProduct","∫dx [1≤x≤2]*(x+1)^2/x^3*λ[x]","ℝ","log(2)+11/8"),
	Case("QuotientScaled","∫dx [1/2≤x≤3]*(x^2+1)/(2*x^4)*λ[x]","ℝ","175/81"),
	Case("QuotientDifference","∫dx [1<x<2]*(2/x^2-1/x)*λ[x]","ℝ","-log(2)+1"),
	Case("QuotientMinus","∫dx [1≤x≤2]*(1/x-x^2)*λ[x]","ℝ","log(2)-7/3"),
	Case("QuotientFactors","∫dx [1≤x≤2]*(1/x+1)*(1/x+2)*λ[x]","ℝ","3·log(2)+5/2"),
	Case("QuotientNegative","∫dx [-2≤x≤-1]*(1/x)*λ[x]","ℝ","-log(2)"),
	Case("QuotientAcross","∫dx [-1≤x≤1]*(1/x)*λ[x]","ℝ","undefined(ℝ)"),
	Case("QuotientEdge","∫dx [0<x≤1]*(1/x^2)*λ[x]","ℝ","undefined(ℝ)"),
	Case("QuotientUpper","∫dx [1≤x≤t]*(1/x)*λ[x]","ℝ","[1≤t]·log(t)"),
	Case("QuotientLower","∫dx [a≤x≤1]*(1/x)*λ[x]","ℝ","[a≤1]·(guard(0<a,-log(abs(a))))"),
	Case("QuotientBounds","∫dx [a≤x≤b]*(1/x^2)*λ[x]","ℝ","[a≤b]·(guard(0<a∧b≠0∨b<0∧a≠0,-b⁻¹+a⁻¹))"),
	Case("QuotientFunction","λ(t:ℝ).∫dx [1≤x≤t]*(1/x^2)*λ[x]","ℝ→ℝ","λ(t:ℝ). [1≤t]·(1-t⁻¹)"),
	Case("QuotientGuarded","∫dx [c≤d]*[1≤x≤2]*(1/x)*λ[x]","ℝ","[c≤d]·log(2)"),
	Case("QuotientAbove","∫dx [1≤x]*(1/x^2)*λ[x]","ℝ","1"),
	Case("QuotientAboveTerm","∫dx [a≤x]*(1/x^2)*λ[x]","ℝ","guard(0<a,a⁻¹)"),
	Case("QuotientAboveSum","∫dx [2≤x]*(1/x^3+3/x^2)*λ[x]","ℝ","13/8"),
	Case("QuotientAboveZero","∫dx [0≤x]*(1/x^2)*λ[x]","ℝ","undefined(ℝ)"),
	Case("QuotientAboveEdge","∫dx [0<x]*(1/x^2)*λ[x]","ℝ","undefined(ℝ)"),
	Case("QuotientAboveFunction","λ(t:ℝ).∫dx [t≤x]*(1/x^3)*λ[x]","ℝ→ℝ","λ(t:{t:ℝ | 0<t}). (t^2)⁻¹·(1/2)"),
	Case("QuotientAboveGuarded","∫dx [c≤d]*[1≤x]*(1/x^2)*λ[x]","ℝ","[c≤d]"),
	Case("QuotientAbovePolynomial","∫dx [1≤x]*(1/x^2+1)*λ[x]","ℝ"),
	Case("QuotientBelow","∫dx [x≤-1]*(1/x^2)*λ[x]","ℝ","1"),
	Case("QuotientBelowLowest","∫dx [x<b]*(2/x^3-1/x^4)*λ[x]","ℝ","guard(b<0,(-b+1/3)·(b^3)⁻¹)"),
	Case("QuotientDiverges","∫dx [1≤x]*(1/x)*λ[x]","ℝ"),
	Case("QuotientDomain","∫dx [a≤x≤b]*(1/x+x)*λ[x]","ℝ","[a≤b]·(guard(0<a∧b≠0∨b<0∧a≠0,-1/2·a^2+1/2·b^2-log(abs(a))+log(abs(b))))"),
	Case("QuotientDomainStrict","∫dx [a<x≤b]*(x+1)/x^4*λ[x]","ℝ","[a<b]·(guard(0<a∧b≠0∨b<0∧a≠0,(-b·(1/2)-1/3)·(b^3)⁻¹-(-a·(1/2)-1/3)·(a^3)⁻¹))"),
	Case("QuotientDomainAbove","∫dx [a<x]*(x+1)/x^4*λ[x]","ℝ","guard(0<a,-(-a·(1/2)-1/3)·(a^3)⁻¹)"),
	Case("QuotientDomainBelow","∫dx [x≤b]*(x+1)/x^4*λ[x]","ℝ","guard(b<0,(-b·(1/2)-1/3)·(b^3)⁻¹)"),
	Case("QuotientDomainCancelled","∫dx [a≤x]*x^2/x^5*λ[x]","ℝ","guard(0<a,(a^2)⁻¹·(1/2))"),
	Case("QuotientRemovable","∫dx [a≤x≤b]*x^3/x*λ[x]","ℝ"),
	Case("QuotientPole","∫dx [1≤x≤2]*1/(x+1)*λ[x]","ℝ","-log(2)+log(3)"),
	Case("QuotientPoleBounds","∫dx [a≤x≤b]*1/(x+1)*λ[x]","ℝ","[a≤b]·(guard(-1<a∧b≠-1∨b<-1∧a≠-1,-log(abs(a+1))+log(abs(b+1))))"),
	Case("QuotientPoleSquare","∫dx [1≤x≤2]*(1/(2*x+1)^2)*λ[x]","ℝ","1/15"),
	Case("QuotientPoleProduct","∫dx [1≤x≤2]*x/(x+1)*λ[x]","ℝ","log(2)-log(3)+1"),
	Case("QuotientPoleDivision","∫dx [0≤x≤1]*(x^2+1)/(x+1)*λ[x]","ℝ","2·log(2)-1/2"),
	Case("QuotientPoleReversed","∫dx [a≤x≤b]*1/(1-x)*λ[x]","ℝ","[a≤b]·(guard(1<a∧b≠1∨b<1∧a≠1,log(abs(a-1))-log(abs(b-1))))"),
	Case("QuotientPoleFunction","λ(t:ℝ).∫dx [0≤x]*[x≤t]*1/(x+1)^2*λ[x]","ℝ→ℝ","λ(t:ℝ). [0≤t]·(1-(t+1)⁻¹)"),
	Case("QuotientPoleAbove","∫dx [0≤x]*1/(x+1)^2*λ[x]","ℝ","1"),
	Case("QuotientPoleAboveTerm","∫dx [a≤x]*1/(x-2)^3*λ[x]","ℝ","guard(2<a,((a-2)^2)⁻¹·(1/2))"),
	Case("QuotientPoleBelow","∫dx [x<b]*1/(2-x)^2*λ[x]","ℝ","guard(b<2,-(b-2)⁻¹)"),
	Case("QuotientPoleScale","∫dx [1≤x≤2]*c/(x+1)*λ[x]","ℝ","c·(-log(2)+log(3))"),
	Case("QuotientPoleScaleStrict","∫dx [a<x≤b]*c/(x+1)*λ[x]","ℝ","[a<b]·(guard(c=0∧-1≤a∨(-1<a∧b≠-1∨b<-1∧a≠-1),[c≠0]·(c·(-log(abs(a+1))+log(abs(b+1))))))"),
	Case("QuotientPoleScaleClosed","∫dx [0<x<1]*c/(x+1)*λ[x]","ℝ","c·log(2)"),
	Case("QuotientPoleScaleBelow","∫dx [x≤b]*c/(x-2)^2*λ[x]","ℝ","guard(b<2,-c·(b-2)⁻¹)"),
	Case("QuotientPoleUniform","∫dx [a≤x≤b]*(1/(x+1))/log(b/a)*λ[x]","ℝ","[a≤b]·(guard(a≠0∧(0<b·a⁻¹∧(b≠a∧(-1<a∧b≠-1)))∨a<0∧(b≠a∧(b<-1∧a≠-1)),(-log(abs(a+1))+log(abs(b+1)))·log(b·a⁻¹)⁻¹))"),
	Case("QuotientPoleInside","∫dx [-2≤x≤0]*1/(x+1)*λ[x]","ℝ","undefined(ℝ)"),
	Case("Logarithm","∫dx [1≤x≤2]*log(x)*λ[x]","ℝ","2·log(2)-1"),
	Case("LogarithmProduct","∫dx [1≤x≤2]*x*log(x)*λ[x]","ℝ","2·log(2)-3/4"),
	Case("LogarithmPolynomial","∫dx [1≤x≤2]*(x^2-1)*log(x)*λ[x]","ℝ","2/3·log(2)+2/9"),
	Case("LogarithmSum","∫dx [1≤x≤2]*(log(x)+x*log(x))*λ[x]","ℝ","4·log(2)-7/4"),
	Case("LogarithmMinus","∫dx [1≤x≤2]*(x*log(x)-x)*λ[x]","ℝ","2·log(2)-9/4"),
	Case("LogarithmMixed","∫dx [1≤x≤2]*(log(x)*x^2+log(x)+1)*λ[x]","ℝ","14/3·log(2)-7/9"),
	Case("LogarithmZero","∫dx [0<x≤1]*log(x)*λ[x]","ℝ","-1"),
	Case("LogarithmEntropy","∫dx [0<x≤1]*x*log(x)*λ[x]","ℝ","-1/4"),
	Case("LogarithmClosed","∫dx [0≤x≤1]*log(x)*λ[x]","ℝ","undefined(ℝ)"),
	Case("LogarithmAcross","∫dx [-1≤x≤1]*log(x)*λ[x]","ℝ","undefined(ℝ)"),
	Case("LogarithmBounds","∫dx [a≤x≤b]*log(x)*λ[x]","ℝ","[a≤b]·(guard(0<a∧0<b,-a·log(a)+b·log(b)+a-b))"),
	Case("LogarithmStrict","∫dx [a<x≤b]*log(x)*λ[x]","ℝ","[a<b]·(guard(0≤a∧0<b,b·log(b)+a-b+[a≠0]·(-a·log(a))))"),
	Case("LogarithmDomain","∫dx [a≤x≤b]*(log(x)+x)*λ[x]","ℝ","[a≤b]·(guard(0<a∧0<b,-a·(a·(1/2)-1)-a·log(a)+b·(b·(1/2)-1)+b·log(b)))"),
	Case("LogarithmDomainProduct","∫dx [a≤x≤b]*(x+1)*log(x)*λ[x]","ℝ","[a≤b]·(guard(0<a∧0<b,-a·(a·(1/2)+1)·log(a)+b·(b·(1/2)+1)·log(b)-a·(-a·(1/4)-1)+b·(-b·(1/4)-1)))"),
	Case("LogarithmFunction","λ(t:ℝ).∫dx [1≤x]*[x≤t]*log(x)*λ[x]","ℝ→ℝ","λ(t:ℝ). [1≤t]·(t·log(t)-t+1)"),
	Case("LogarithmPole","∫dx [1≤x≤2]*log(x+1)*λ[x]","ℝ","-2·log(2)+3·log(3)-1"),
	Case("LogarithmPoleBounds","∫dx [a≤x≤b]*log(x+1)*λ[x]","ℝ","[a≤b]·(guard(-1<a∧-1<b,-(a+1)·log(a+1)+(b+1)·log(b+1)+a-b))"),
	Case("LogarithmPoleProduct","∫dx [0≤x≤1]*x*log(x+1)*λ[x]","ℝ","1/4"),
	Case("LogarithmPoleStrict","∫dx [2<x≤3]*log(x-2)*λ[x]","ℝ","-1"),
	Case("LogarithmSquare","∫dx [1≤x≤2]*log(x)^2*λ[x]","ℝ","2·(log(2)-2)·log(2)+2"),
	Case("LogarithmQuotient","∫dx [1≤x≤2]*log(x)/x*λ[x]","ℝ","1/2·log(2)^2"),
	Case("LogarithmScale","∫dx [1≤x≤2]*c*log(x)*λ[x]","ℝ","c·(2·log(2)-1)"),
	Case("LogarithmScaleFactors","∫dx [1≤x≤2]*x*c*log(x)*d*λ[x]","ℝ","c·d·(2·log(2)-3/4)"),
	Case("LogarithmScaleSum","∫dx [1≤x≤2]*c*(log(x)+x)*λ[x]","ℝ","c·(2·log(2)+1/2)"),
	Case("LogarithmScaleStrict","∫dx [a<x≤b]*c*log(x)*λ[x]","ℝ","[a<b]·(guard(0≤a∧0<b,c·(b·log(b)+a-b+[a≠0]·(-a·log(a)))))"),
	Case("LogarithmScaleEntropy","∫dx [0<x≤1]*c*x*log(x)*λ[x]","ℝ","-c·(1/4)"),
	Case("LogarithmScaleDomain","∫dx [1≤x≤2]*log(x)/c*λ[x]","ℝ","guard(c≠0,(2·log(2)-1)·c⁻¹)"),
	Case("LogarithmScaleGuarded","∫dx [a≤x≤b]*c*(x+1)*log(x)*λ[x]","ℝ","[a≤b]·(guard(0<a∧0<b,c·(-a·(a·(1/2)+1)·log(a)+b·(b·(1/2)+1)·log(b)-a·(-a·(1/4)-1)+b·(-b·(1/4)-1))))"),
	Case("LogarithmScaleJoined","∫dx [a≤x≤b]*(x+1)*log(x)/sqrt(c)*λ[x]","ℝ","[a≤b]·(guard(0<c∧(0<a∧0<b),(-a·(a·(1/2)+1)·log(a)+b·(b·(1/2)+1)·log(b)-a·(-a·(1/4)-1)+b·(-b·(1/4)-1))·sqrt(c)⁻¹))"),
	Case("LogarithmScaleJoinedFirst","∫dx [a≤x≤b]*(1/sqrt(c))*(log(x)+x)*λ[x]","ℝ","[a≤b]·(guard(0<c∧(0<a∧0<b),(-a·(a·(1/2)-1)-a·log(a)+b·(b·(1/2)-1)+b·log(b))·sqrt(c)⁻¹))"),
	Case("LogarithmScalePole","∫dx [1≤x≤2]*c*log(x+1)*λ[x]","ℝ","c·(-2·log(2)+3·log(3)-1)"),
	Case("LogarithmScalePoleBounds","∫dx [a≤x≤b]*log(x+1)*exp(m)*λ[x]","ℝ","[a≤b]·(guard(-1<a∧-1<b,(-(a+1)·log(a+1)+(b+1)·log(b+1)+a-b)·exp(m)))"),
	Case("LogarithmScaleFunction","λ(t:ℝ).∫dx [1≤x]*[x≤t]*c*log(x)*λ[x]","ℝ→ℝ","λ(t:ℝ). [1≤t]·(c·(t·log(t)-t+1))"),
	Case("LogarithmScaleConstant","∫dx [1≤x≤2]*(c*log(x)+d)*λ[x]","ℝ","c·(2·log(2)-1)+d"),
	Case("LogarithmAbove","∫dx [1≤x]*log(x)*λ[x]","ℝ"),
	Case("LogarithmTwo","∫dx [1≤x≤2]*(log(x)-log(x+1))*λ[x]","ℝ","4·log(2)-3·log(3)"),
	Case("LogarithmMultiple","∫dx [1≤x≤2]*log(2*x)*λ[x]","ℝ","3·log(2)-1"),
	Case("MaskedRestParabola","∫dy [0≤y≤1]·(∫dx [0≤x≤1]·[x^2≤y]·λ[x])·λ[y]","ℝ","2/3"),
	Case("MaskedRestExp","∫dy [0≤y≤1]·([y<1]·e^y+[1≤y])·λ[y]","ℝ","e-1"),
	Case("MaskedRestReordered","∫dy [0≤y≤1]·([1≤y]+[y<1]·sqrt(y))·λ[y]","ℝ","2/3"),
	Case("MaskedRestClosedPole","∫dy [0≤y≤1]·([y<1]·sqrt(y)+[1≤y]·(y-1)⁻¹)·λ[y]","ℝ","undefined(ℝ)"),
	Case("MaskedRestOpenPole","∫dy [0≤y<1]·([y<1]·sqrt(y)+[1≤y]·(y-1)⁻¹)·λ[y]","ℝ","2/3"),
	Case("MaskedRestWeightedEndpoint","∫dy [0≤y≤4]·([y<4]·sqrt(y)+[4≤y]·y)·λ[y]","ℝ","16/3"),
	Case("MaskedRestDensity","densityAtD(Λy. [0≤y≤1]·([y<1]·sqrt(y)+[1≤y]·7)·λ[y],1)","ℝ","7"),
	Case("AxisRoot","∫dx [0≤x≤1]*sqrt(x)*λ[x]","ℝ","2/3"),
	Case("AxisRootProduct","∫dx [0≤x≤1]*x*sqrt(x)*λ[x]","ℝ","2/5"),
	Case("AxisRootPolynomial","∫dx [0≤x≤1]*sqrt(x)*(x^2-1)*λ[x]","ℝ","-8/21"),
	Case("AxisRootSum","∫dx [0≤x≤4]*(sqrt(x)+x*sqrt(x))*λ[x]","ℝ","272/15"),
	Case("AxisRootMinus","∫dx [0≤x≤4]*(x*sqrt(x)-x)*λ[x]","ℝ","24/5"),
	Case("AxisRootMixed","∫dx [0≤x≤1]*(sqrt(x)*x^2+sqrt(x)+1)*λ[x]","ℝ","41/21"),
	Case("AxisRootSquare","∫dx [0≤x≤1]*(sqrt(x)+1)*(sqrt(x)+2)*λ[x]","ℝ","9/2"),
	Case("AxisRootPower","∫dx [0≤x≤1]*x^(3/2)*λ[x]","ℝ","2/5"),
	Case("AxisRootPowerBounds","∫dx [a≤x≤b]*x^(5/2)*λ[x]","ℝ","[a≤b]·(guard(0≤a∧0≤b,-2/7·a^3·sqrt(a)+2/7·b^3·sqrt(b)))"),
	Case("AxisRootPowerProduct","∫dx [0≤x≤1]*x^(5/2)*x^(1/2)*λ[x]","ℝ","1/4"),
	Case("AxisRootInverseProduct","∫dx [1≤x≤4]*(x+1)/sqrt(x)*λ[x]","ℝ","20/3"),
	Case("AxisRootInverseSum","∫dx [0<x≤1]*(1/sqrt(x)+x/sqrt(x)+1)*λ[x]","ℝ","11/3"),
	Case("AxisRootAcross","∫dx [-1≤x≤1]*sqrt(x)*λ[x]","ℝ","undefined(ℝ)"),
	Case("AxisRootBounds","∫dx [a≤x≤b]*sqrt(x)*λ[x]","ℝ","[a≤b]·(guard(0≤a∧0≤b,-a·(2/3)·sqrt(a)+b·(2/3)·sqrt(b)))"),
	Case("AxisRootStrict","∫dx [a<x≤b]*sqrt(x)*λ[x]","ℝ","[a<b]·(guard(0≤a∧0≤b,-a·(2/3)·sqrt(a)+b·(2/3)·sqrt(b)))"),
	Case("AxisRootInverseBounds","∫dx [a≤x≤b]*(1/sqrt(x))*λ[x]","ℝ","[a≤b]·(guard(0<a∧0≤b,-2·sqrt(a)+2·sqrt(b)))"),
	Case("AxisRootInverseStrict","∫dx [a<x≤b]*(1/sqrt(x))*λ[x]","ℝ","[a<b]·(guard(0≤a∧0≤b,-2·sqrt(a)+2·sqrt(b)))"),
	Case("AxisRootInverseDomain","∫dx [a≤x≤b]*(1/sqrt(x)+x)*λ[x]","ℝ","[a≤b]·(guard(0<a∧0≤b,-1/2·a^2+1/2·b^2-2·sqrt(a)+2·sqrt(b)))"),
	Case("AxisRootDomain","∫dx [a≤x≤b]*(sqrt(x)+x)*λ[x]","ℝ","[a≤b]·(guard(0≤a∧0≤b,-1/2·a^2-a·(2/3)·sqrt(a)+1/2·b^2+b·(2/3)·sqrt(b)))"),
	Case("AxisRootDomainProduct","∫dx [a≤x≤b]*(x+1)*sqrt(x)*λ[x]","ℝ","[a≤b]·(guard(0≤a∧0≤b,-(2/5·a^2+a·(2/3))·sqrt(a)+(2/5·b^2+b·(2/3))·sqrt(b)))"),
	Case("AxisRootFunction","λ(t:ℝ).∫dx [0≤x]*[x≤t]*sqrt(x)*λ[x]","ℝ→ℝ","λ(t:ℝ). [0≤t]·(t·(2/3)·sqrt(t))"),
	Case("AxisRootPole","∫dx [0≤x≤1]*sqrt(1+x)*λ[x]","ℝ","4/3·sqrt(2)-2/3"),
	Case("AxisRootPoleBounds","∫dx [a≤x≤b]*sqrt(x+1)*λ[x]","ℝ","[a≤b]·(guard(-1≤a∧-1≤b,-(a·(2/3)+2/3)·sqrt(a+1)+(b·(2/3)+2/3)·sqrt(b+1)))"),
	Case("AxisRootPoleProduct","∫dx [0≤x≤1]*x*sqrt(x+1)*λ[x]","ℝ","4/15·sqrt(2)+4/15"),
	Case("AxisRootPoleInverseProduct","∫dx [2<x≤3]*x/sqrt(x-2)*λ[x]","ℝ","14/3"),
	Case("AxisRootPoleInverseFirst","∫dx [1≤x≤2]*x/sqrt(x+1)*λ[x]","ℝ","2/3·sqrt(2)"),
	Case("AxisRootPoleInverseBounds","∫dx [a≤x≤b]*(1/sqrt(x-2))*λ[x]","ℝ","[a≤b]·(guard(2<a∧2≤b,-2·sqrt(a-2)+2·sqrt(b-2)))"),
	Case("AxisRootPolePower","∫dx [0≤x≤1]*(1+x)^(3/2)*λ[x]","ℝ","8/5·sqrt(2)-2/5"),
	Case("AxisRootPoleFirst","∫dx [1≤x≤2]*sqrt(x+1)*λ[x]","ℝ","-4/3·sqrt(2)+2·sqrt(3)"),
	Case("AxisRootPolePowerFirst","∫dx [1≤x≤2]*(x+1)^(3/2)*λ[x]","ℝ","-8/5·sqrt(2)+18/5·sqrt(3)"),
	Case("AxisRootScale","∫dx [0≤x≤1]*c*sqrt(x)*λ[x]","ℝ","c·(2/3)"),
	Case("AxisRootScaleFactors","∫dx [0≤x≤1]*x*c*sqrt(x)*d*λ[x]","ℝ","c·d·(2/5)"),
	Case("AxisRootScaleSum","∫dx [0≤x≤1]*c*(sqrt(x)+x)*λ[x]","ℝ","c·(7/6)"),
	Case("AxisRootScaleSquare","∫dx [a≤x≤b]*(sqrt(x+1)+x)*(2*sqrt(x+1)-1)*d*λ[x]","ℝ","[a≤b]·(guard(-1≤a∧-1≤b,d·(-(a+1)·(a·(1/2)+3/2)+(b+1)·(b·(1/2)+3/2)-(4/5·(a+1)^2-2·a-2)·sqrt(a+1)+(4/5·(b+1)^2-2·b-2)·sqrt(b+1))))"),
	Case("AxisRootScaleInverse","∫dx [a<x≤b]*c/sqrt(x)*λ[x]","ℝ","[a<b]·(guard(0≤a∧0≤b,c·(-2·sqrt(a)+2·sqrt(b))))"),
	Case("AxisRootScaleDomain","∫dx [0≤x≤1]*sqrt(x)/c*λ[x]","ℝ","guard(c≠0,c⁻¹·(2/3))"),
	Case("AxisRootScaleGuarded","∫dx [a≤x≤b]*c*(x+1)*sqrt(x)*λ[x]","ℝ","[a≤b]·(guard(0≤a∧0≤b,c·(-(2/5·a^2+a·(2/3))·sqrt(a)+(2/5·b^2+b·(2/3))·sqrt(b))))"),
	Case("AxisRootScaleJoined","∫dx [a≤x≤b]*(x+1)*sqrt(x)/sqrt(c)*λ[x]","ℝ","[a≤b]·(guard(0<c∧(0≤a∧0≤b),(-(2/5·a^2+a·(2/3))·sqrt(a)+(2/5·b^2+b·(2/3))·sqrt(b))·sqrt(c)⁻¹))"),
	Case("AxisRootScaleJoinedFirst","∫dx [a≤x≤b]*(1/sqrt(c))*(sqrt(x)+x)*λ[x]","ℝ","[a≤b]·(guard(0<c∧(0≤a∧0≤b),(-1/2·a^2-a·(2/3)·sqrt(a)+1/2·b^2+b·(2/3)·sqrt(b))·sqrt(c)⁻¹))"),
	Case("AxisRootScalePole","∫dx [0≤x≤1]*c*sqrt(1+x)*λ[x]","ℝ","c·(4/3·sqrt(2)-2/3)"),
	Case("AxisRootScalePoleBounds","∫dx [a≤x≤b]*sqrt(x+1)*exp(m)*λ[x]","ℝ","[a≤b]·(guard(-1≤a∧-1≤b,(-(a·(2/3)+2/3)·sqrt(a+1)+(b·(2/3)+2/3)·sqrt(b+1))·exp(m)))"),
	Case("AxisRootScaleFunction","λ(t:ℝ).∫dx [0≤x]*[x≤t]*c*sqrt(x)*λ[x]","ℝ→ℝ","λ(t:ℝ). [0≤t]·(c·t·(2/3)·sqrt(t))"),
	Case("AxisRootScaleConstant","∫dx [0≤x≤1]*(c*sqrt(x)+d)*λ[x]","ℝ","c·(2/3)+d"),
	Case("AxisRootConstant","∫dx [0≤x≤1]*(c+sqrt(x))*λ[x]","ℝ","c+2/3"),
	Case("AxisRootPieces","∫dx ([0≤x]*[x≤1]*sqrt(x)+[1≤x]*[x≤2]*x)*λ[x]","ℝ","13/6"),
	Case("AxisRootBound","∫dx [0≤x]*[x≤1]*[a≤x]*sqrt(x)*λ[x]","ℝ","[0<a]·([a≤1]·(guard(0≤a,-a·(2/3)·sqrt(a)+2/3)))+[a≤0]·(2/3)"),
	Case("AxisRootAbove","∫dx [1≤x]*sqrt(x)*λ[x]","ℝ"),
	Case("AxisRootTwo","∫dx [0≤x≤1]*(sqrt(x)+sqrt(x+1))*λ[x]","ℝ","4/3·sqrt(2)"),
	Case("AxisRootBoth","∫dx [0<x≤1]*(sqrt(x)+1/sqrt(x))*λ[x]","ℝ","8/3"),
	Case("AxisRootInverseSquare","∫dx [1≤x≤2]*(1/sqrt(x))*(1/sqrt(x)+1)*λ[x]","ℝ","2·sqrt(2)+log(2)-2"),
	Case("AxisRootCube","∫dx [0≤x≤1]*x^(1/3)*λ[x]","ℝ"),
	Case("AxisRootExponential","∫dx [0≤x≤1]*sqrt(x)*e^(-x)*λ[x]","ℝ"),
	Case("AxisRootQuadratic","∫dx [0≤x≤1]*sqrt(1-x^2)*λ[x]","ℝ"),
	Case("InverseBound","∫dx [0<x]*[x≤1]*[2≤1/x]*λ[x]","ℝ","1/2"),
	Case("InverseBoundStrict","∫dx [0<x]*[x≤1]*[2<1/x]*x*λ[x]","ℝ","1/8"),
	Case("InverseBoundBelow","∫dx [0<x]*[x≤1]*[1/x≤3]*λ[x]","ℝ","2/3"),
	Case("InverseBoundNegative","∫dx [-1≤x]*[x<0]*[1/x≤-2]*λ[x]","ℝ","1/2"),
	Case("InverseBoundScaled","∫dx [0<x]*[x≤1]*[3≤2/x]*λ[x]","ℝ","2/3"),
	Case("InverseBoundScaledNegative","∫dx [-1≤x]*[x<0]*[3<-2/x]*λ[x]","ℝ","2/3"),
	Case("InverseBoundCompeting","∫dx [0<x]*[x≤a]*[2≤1/x]*λ[x]","ℝ","[0<a]·([a≤1/2]·a+[1/2<a]·(1/2))"),
	Case("InverseBoundQuotient","∫dx [0<x]*[x≤1]*[y/x≤2]*λ[x]","ℝ","[0<y∧y≤2]·(-y·(1/2)+1)+[y≤0]"),
	Case("InverseBoundPoint","∫dx [2≤1/x]*x*λ[x]","ℝ","undefined(ℝ)"),
	Case("InverseBoundTerm","∫dx [0<x]*[x≤1]*[c≤1/x]*λ[x]","ℝ","[0<c]·([1<c]·c⁻¹+[c≤1])+[c=0]+[c<0]"),
	Case("InverseBoundTermStrict","∫dx [0<x]*[x≤1]*[1/x<c]*λ[x]","ℝ","[1<c]·(1-c⁻¹)"),
	Case("InverseBoundTermNegative","∫dx [-1≤x]*[x<0]*[1/x≤a]*λ[x]","ℝ","[a<0]·([a<-1]·-a⁻¹+[-1≤a])+[a=0]+[0<a]"),
	Case("InverseBoundTermMoment","∫dx [0<x]*[x≤1]*[c≤1/x]*x*λ[x]","ℝ","[0<c]·([1<c]·((c^2)⁻¹·(1/2))+[c≤1]·(1/2))+[c=0]·(1/2)+[c<0]·(1/2)"),
	Case("InverseBoundTermRate","∫dx [0<x]*[c<1/x]*e^(-x)*λ[x]","ℝ","[0<c]·(-exp(-c⁻¹)+1)+[c=0]+[c<0]"),
	Case("InverseBoundTermFunction","λ(c:ℝ).∫dx [0<x]*[x≤1]*[c≤1/x]*λ[x]","ℝ→ℝ","λ(c:ℝ). [0<c]·([1<c]·c⁻¹+[c≤1])+[c=0]+[c<0]"),
	Case("InverseBoundTermQuotient","∫dy [0<y]*[y≤1]*[x/y≤t]*λ[y]","ℝ","[0<t]·([0<x∧x≤t]·(-x·t⁻¹+1)+[x≤0])+[t<0]·([t<x∧x<0]·(x·t⁻¹)+[x≤t])+[t=0∧x≤0]"),
	Case("InverseBoundTermRatio","∫dx ∫dy [0≤x]*[x≤1]*[0<y]*[y≤1]*[x/y≤t]*λ[x]*λ[y]","ℝ","[t≠0]·([t<1∧0<t]·(t·(1/2))+[1≤t]·(1-t⁻¹·(1/2)))"),
	Case("InverseBoundTermBehind","∫dx [0<x]*[x≤1]*[1/(s*x)≤c]*λ[x]","ℝ","guard(s≠0,(guard(0≤c∨s≠0,[c<0]·([s<0∧s<c⁻¹]·(s⁻¹·c⁻¹)+[1≤s⁻¹·c⁻¹])))+(guard(c≠0∨s≠0,[c=0∧s≤0]))+(guard(c≤0∨s≠0,[0<c]·([0<s∧c⁻¹≤s]·(1-s⁻¹·c⁻¹)+[s≤0]))))"),
	Case("InverseBoundTermPartial","∫dx [0<x]*[x≤1]*[c≤log(t)/x]*λ[x]","ℝ","guard(0<t,(guard(0≤c∨0<t,[c<0]·([t<1∧c≤log(t)]·(1-c⁻¹·log(t))+[1≤t])))+(guard(c≠0∨0<t,[c=0∧1≤t]))+(guard(c≤0∨0<t,[0<c]·([log(t)<c∧1<t]·(c⁻¹·log(t))+[c≤log(t)]))))"),
	Case("InverseBoundTermShifted","∫dx [0<x]*[x≤1]*[a≤1/(x+1)]*λ[x]","ℝ","[0<a]·([1/2<a∧a<1]·((-a+1)·a⁻¹)+[a≤1/2])+[a=0]+[a<0]"),
	Case("InverseBoundTermScaled","∫dx [0≤x]*[x≤1]*[c/(2*x+1)≤a]*λ[x]","ℝ","[0<a]·([0<c-a∧c·(1/2)-a·(1/2)≤a]·(1-(c-a)·a⁻¹·(1/2))+[c-a≤0])+[a<0]·([a<c·(1/2)-a·(1/2)∧c-a≤0]·((c-a)·a⁻¹·(1/2))+[c·(1/2)-a·(1/2)≤a])+[a=0∧c≤0]"),
	Case("InverseBoundTermBoth","∫dx [0<x]*[x≤1]*[c≤1/x]*[1/x≤d]*λ[x]","ℝ","[c=0∧1≤d]·(1-d⁻¹)+[c<0∧1≤d]·(1-d⁻¹)+[0<c]·([1<c∧c≤d]·(-d⁻¹+c⁻¹)+[c≤1∧1≤d]·(1-d⁻¹))"),
	Case("InverseBoundTermNumber","∫dx [-1≤x]*[x≤1]*[x≠0]*[c/x≤2]*λ[x]","ℝ","[0<c∧c≤2]·(-c·(1/2)+1)+[c<0∧-2≤c]·(c·(1/2)+1)+[0≤c]+[c≤0]"),
	Case("InverseBoundTermAcross","∫dx [-1≤x]*[x≤1]*[1/x≤a]*λ[x]","ℝ","undefined(ℝ)"),
	Case("InverseBoundTermSquare","∫dx [0<x]*[x≤1]*[c≤1/x^2]*λ[x]","ℝ"),
	Case("InverseBoundTermOffset","∫dx [0<x]*[x≤1]*[1/x+b≤a]*λ[x]","ℝ"),
	Case("InverseBoundApart","∫dx [-1≤x]*[x≤1]*[x≠0]*[1/x≤2]*λ[x]","ℝ","3/2"),
	Case("InverseBoundApartStrict","∫dx [-1≤x]*[x≤1]*[x≠0]*[1/x<2]*x^2*λ[x]","ℝ","5/8"),
	Case("InverseBoundApartNegative","∫dx [-1≤x]*[x≤1]*[x≠0]*[-2<1/x]*λ[x]","ℝ","3/2"),
	Case("InverseBoundApartScaled","∫dx [-1≤x]*[x≤1]*[x≠0]*[2/x≤3]*λ[x]","ℝ","4/3"),
	Case("InverseBoundApartBelow","∫dx [-2≤x]*[x<0]*[-1≤1/x]*λ[x]","ℝ","1"),
	Case("InverseBoundAcross","∫dx [-1≤x]*[x≤1]*[1/x≤2]*λ[x]","ℝ","undefined(ℝ)"),
	Case("InverseBoundApartTerm","∫dx [-1≤x]*[x≤1]*[x≠0]*[1/x≤a]*λ[x]","ℝ","[a<0]·([a<-1]·-a⁻¹+[-1≤a])+[1≤a]·(1-a⁻¹)+[a=0]+[0<a]"),
	Case("ExpBound","∫dx [0≤x]*[x≤1]*[e^x≤2]*λ[x]","ℝ","[log(2)<1]·log(2)+[1≤log(2)]"),
	Case("ExpBoundTerm","∫dx [0≤x]*[x≤1]*[e^x≤a]*λ[x]","ℝ","[0<a]·([log(a)<1∧1≤a]·log(a)+[1≤log(a)])"),
	Case("ExpBoundStrict","∫dx [0≤x]*[x≤1]*[e^x<a]*λ[x]","ℝ","[0<a]·([log(a)≤1∧1<a]·log(a)+[1<log(a)])"),
	Case("ExpBoundBelow","∫dx [0≤x]*[x≤1]*[a≤e^x]*λ[x]","ℝ","[0<a]·([1<a∧log(a)≤1]·(-log(a)+1)+[a≤1])+[a≤0]"),
	Case("ExpBoundBelowStrict","∫dx [0≤x]*[x≤1]*[a<e^x]*λ[x]","ℝ","[0<a]·([1≤a∧log(a)<1]·(-log(a)+1)+[a<1])+[a≤0]"),
	Case("ExpBoundNegative","∫dx [0≤x]*[x≤1]*[e^x≤-1]*λ[x]","ℝ","0"),
	Case("ExpBoundRate","∫dx [0≤x]*[e^x≤a]*e^(-x)*λ[x]","ℝ","[1≤a]·(1-a⁻¹)"),
	Case("ExpBoundFunction","λ(a:ℝ).∫dx [0≤x]*[x≤1]*[e^x≤a]*λ[x]","ℝ→ℝ","λ(a:ℝ). [0<a]·([log(a)<1∧1≤a]·log(a)+[1≤log(a)])"),
	Case("ExpBoundAffine","∫dx [0≤x]*[x≤1]*[e^(2*x+1)≤a]*λ[x]","ℝ","[0<a]·([log(a)<3∧1≤log(a)]·(1/2·log(a)-1/2)+[3≤log(a)])"),
	Case("ExpBoundDecay","∫dx [0≤x]*[x≤1]*[e^(-x)≤a]*λ[x]","ℝ","[0<a]·([a<1∧-1≤log(a)]·(log(a)+1)+[1≤a])"),
	Case("ExpBoundSquare","∫dx [0≤x]*[x≤1]*[e^(x^2)≤a]*λ[x]","ℝ","[1≤a]·([log(a)<1]·sqrt(log(a))+[1≤log(a)])"),
	Case("ExpBoundInverse","∫dx [0<x]*[x≤1]*[e^(1/x)≤a]*λ[x]","ℝ","[0<a∧(1<a∧1≤log(a))]·(1-log(a)⁻¹)"),
	Case("ExpBoundOffset","∫dx [0≤x]*[x≤1]*[e^x+b≤a]*λ[x]","ℝ","[0<-b+a]·([log(-b+a)<1∧1≤-b+a]·log(-b+a)+[1≤log(-b+a)])"),
	Case("ExpBoundScaled","∫dx [0≤x]*[x≤1]*[a<2*e^x+b]*λ[x]","ℝ","[0<a·(1/2)-b·(1/2)]·([1≤a·(1/2)-b·(1/2)∧log(a·(1/2)-b·(1/2))<1]·(-log(a·(1/2)-b·(1/2))+1)+[a·(1/2)-b·(1/2)<1])+[a·(1/2)-b·(1/2)≤0]"),
	Case("ExpBoundBoth","∫dx [0≤x]*[e^x≤a]*[b≤e^x]*e^(-x)*λ[x]","ℝ","[1≤a∧0<b]·([1<b∧b≤a]·(b⁻¹-a⁻¹)+[b≤1]·(1-a⁻¹))+[1≤a∧b≤0]·(1-a⁻¹)"),
	Case("ExpBoundPower","∫dx [0≤x]*[x≤1]*[2^x≤a]*λ[x]","ℝ","[0<a]·([a<2∧1≤a]·(log(2)⁻¹·log(a))+[2≤a])"),
	Case("ExpBoundPowerBelow","∫dx [0≤x]*[x≤1]*[a<2^x]*λ[x]","ℝ","[0<a]·([1≤a∧a<2]·(1-log(2)⁻¹·log(a))+[a<1])+[a≤0]"),
	Case("ExpBoundPowerHalf","∫dx [0≤x]*[x≤1]*[(1/2)^x≤a]*λ[x]","ℝ","[0<a]·([a<1∧-1≤log(2)⁻¹·log(a)]·(1+log(2)⁻¹·log(a))+[1≤a])"),
	Case("ExpBoundPowerAffine","∫dx [0≤x]*[x≤1]*[3^(2*x+1)≤a]*λ[x]","ℝ","[0<a]·([-1/2·log(3)+1/2·log(a)<log(3)∧0≤-log(3)+log(a)]·((-log(3)+log(a))·log(3)⁻¹·(1/2))+[log(3)≤-1/2·log(3)+1/2·log(a)])"),
	Case("ExpBoundPowerOffset","∫dx [0≤x]*[x≤1]*[2^x+b≤a]*λ[x]","ℝ","[0<-b+a]·([-b+a<2∧1≤-b+a]·(log(2)⁻¹·log(-b+a))+[2≤-b+a])"),
	Case("ExpBoundPowerNumber","∫dx [0≤x]*[x≤1]*[2^x≤3]*λ[x]","ℝ","1"),
	Case("ExpBoundPowerBase","∫dx [0≤x]*[x≤1]*[a^x≤b]*λ[x]","ℝ"),
	Case("ExpBoundFactor","∫dx [0≤x]*[x≤1]*[c*e^x≤a]*λ[x]","ℝ"),
	Case("ExpBoundAxis","∫dx [0≤x]*[x≤1]*[e^x≤a*x]*λ[x]","ℝ"),
	Case("LogBound","∫dx [0<x]*[x≤1]*[log(x)≤-1]*λ[x]","ℝ","exp(-1)"),
	Case("LogBoundTerm","∫dx [0<x]*[x≤1]*[log(x)≤a]*λ[x]","ℝ","[a<0]·exp(a)+[0≤a]"),
	Case("LogBoundBelow","∫dx [0<x]*[x≤1]*[a<log(x)]*λ[x]","ℝ","[a<0]·(-exp(a)+1)"),
	Case("LogBoundNegated","∫dx [0<x]*[x≤1]*[-log(x)≤a]*λ[x]","ℝ","[0≤a]·(-exp(-a)+1)"),
	Case("LogBoundNegatedBelow","∫dx [0<x]*[x≤1]*[a≤-log(x)]*λ[x]","ℝ","[0<a]·exp(-a)+[a≤0]"),
	Case("LogBoundMoment","∫dx [0<x]*[x≤1]*[-log(x)≤a]*x*λ[x]","ℝ","[0≤a]·(-1/2·exp(-2·a)+1/2)"),
	Case("LogBoundBoth","∫dx [0<x]*[x≤1]*[a≤-log(x)]*[-log(x)≤b]*λ[x]","ℝ","[0<a∧a≤b]·(exp(-a)-exp(-b))+[a≤0∧0≤b]·(-exp(-b)+1)"),
	Case("LogBoundScaled","∫dx [0<x]*[x≤1]*[2*log(x)≤a]*λ[x]","ℝ","[a<0]·exp(a·(1/2))+[0≤a]"),
	Case("LogBoundProduct","∫dx [0<x]*[x≤1]*[log(2*x)≤a]*λ[x]","ℝ","[exp(a)<2]·(1/2·exp(a))+[2≤exp(a)]"),
	Case("LogBoundOffset","∫dx [0<x]*[x≤1]*[a<b-3*log(x)]*λ[x]","ℝ","[-a·(1/3)+b·(1/3)≤0]·exp(-a·(1/3)+b·(1/3))+[0<-a·(1/3)+b·(1/3)]"),
	Case("LogBoundSum","∫dy ∫dx [0<x]*[x≤1]*[0≤y]*[y≤1]*[log(x)+y≤a]*λ[x]*λ[y]","ℝ","[a<1∧0≤a]·a+[0≤a∧a<1]·((-exp(-1)+exp(-a))·exp(a))+[a<0]·((-exp(-1)+1)·exp(a))+[1≤a]"),
	Case("LogBoundSquare","∫dx [-1≤x]*[x≤1]*[x≠0]*[log(x^2)≤a]*λ[x]","ℝ","[a<0∧-1≤exp(a·(1/2))]·(2·exp(a·(1/2)))+[0≤a]·2"),
	Case("LogBoundDomain","∫dx [x≤1]*[log(x)≤a]*λ[x]","ℝ","undefined(ℝ)"),
	Case("LogBoundFactor","∫dx [0<x]*[x≤1]*[-log(x)/k≤t]*λ[x]","ℝ"),
	Case("LogBoundSquared","∫dx [0<x]*[x≤1]*[log(x)^2≤a]*λ[x]","ℝ"),
	Case("Summand","∫dx [1≤x≤2]*(log(x)+c)*λ[x]","ℝ","c+2·log(2)-1"),
	Case("SummandQuotient","∫dx [1≤x≤2]*(1/x+c)*λ[x]","ℝ","c+log(2)"),
	Case("SummandBounds","∫dx [a≤x≤b]*(log(x)+c)*λ[x]","ℝ","[a≤b]·(c·(-a+b)+(guard(0<a∧0<b,-a·log(a)+b·log(b)+a-b)))"),
	Case("SummandQuotientBounds","∫dx [a≤x≤b]*(1/x+c)*λ[x]","ℝ","[a≤b]·(c·(-a+b)+(guard(0<a∧b≠0∨b<0∧a≠0,-log(abs(a))+log(abs(b)))))"),
	Case("SummandScale","∫dx [a≤x≤b]*(c/x+d)*λ[x]","ℝ","[a≤b]·(d·(-a+b)+(guard(0<a∧b≠0∨b<0∧a≠0,c·(-log(abs(a))+log(abs(b))))))"),
	Case("SummandPole","∫dx [1≤x≤2]*(1/(x+1)+c)*λ[x]","ℝ","c-log(2)+log(3)"),
	Case("SummandPoleStrict","∫dx [a<x≤b]*(log(x+1)+c)*λ[x]","ℝ","[a<b]·(c·(-a+b)+(guard(-1<b∧a=-1∨-1<b∧-1<a,(b+1)·log(b+1)+a-b+[a≠-1]·(-(a+1)·log(a+1)))))"),
	Case("SummandDomain","∫dx [1≤x≤2]*(log(x)+sqrt(c))*λ[x]","ℝ","guard(0≤c,sqrt(c)+2·log(2)-1)"),
	Case("SummandFunction","λ(t:ℝ).∫dx [1≤x]*[x≤t]*(log(x)+c)*λ[x]","ℝ→ℝ","λ(t:ℝ). [1≤t]·(c·(t-1)+t·log(t)-t+1)"),
	Case("SummandAbove","∫dx [1≤x]*(1/x^2+c)*λ[x]","ℝ"),
	Case("SummandNested","∫dx [1≤x≤2]*(log(2*x)+x)*λ[x]","ℝ","3·log(2)+1/2"),
	Case("Competing","∫dx [0≤x]*[x≤1]*[x≤a]*λ[x]","ℝ","[a<1∧0≤a]·a+[1≤a]"),
	Case("CompetingLower","∫dx [0≤x]*[x≤1]*[a≤x]*λ[x]","ℝ","[0<a∧a≤1]·(-a+1)+[a≤0]"),
	Case("CompetingStrict","∫dx [0<x]*[x<1]*[x<a]*λ[x]","ℝ","[a<1∧0<a]·a+[1≤a]"),
	Case("CompetingStrictLower","∫dx [0≤x]*[x≤1]*[a<x]*x*λ[x]","ℝ","[0≤a∧a<1]·(-1/2·a^2+1/2)+[a<0]·(1/2)"),
	Case("CompetingValue","∫dx [0≤x]*[x≤1]*[x≤a]*x*λ[x]","ℝ","[a<1∧0≤a]·(1/2·a^2)+[1≤a]·(1/2)"),
	Case("CompetingUpperFirst","∫dx [x<a]*[b<x]*[x≤c]*x*λ[x]","ℝ","[b<a]·([c<a∧b<c]·(-1/2·b^2+1/2·c^2)+[a≤c]·(1/2·a^2-1/2·b^2))"),
	Case("CompetingUpperFirstLower","∫dx [x<a]*[b<x]*[c≤x]*x*λ[x]","ℝ","[b<a]·([b<c∧c<a]·(1/2·a^2-1/2·c^2)+[c≤b]·(1/2·a^2-1/2·b^2))"),
	Case("CompetingFour","∫dx [0≤x]*[x≤1]*[a≤x]*[x≤b]*λ[x]","ℝ","[0<a∧a≤1]·([b<1∧a≤b]·(-a+b)+[1≤b]·(-a+1))+[a≤0]·([b<1∧0≤b]·b+[1≤b])"),
	Case("CompetingFourValue","∫dx [0≤x]*[x≤1]*[a≤x]*[x≤b]*x*λ[x]","ℝ","[0<a∧a≤1]·([b<1∧a≤b]·(-1/2·a^2+1/2·b^2)+[1≤b]·(-1/2·a^2+1/2))+[a≤0]·([b<1∧0≤b]·(1/2·b^2)+[1≤b]·(1/2))"),
	Case("CompetingHalfLine","∫dx [0≤x]*[a≤x]*exp(-x)*λ[x]","ℝ","[0<a]·exp(-a)+[a≤0]"),
	Case("CompetingBelow","∫dx [x≤1]*[x≤a]*exp(x)*λ[x]","ℝ","[a<1]·exp(a)+[1≤a]·e"),
	Case("CompetingSameSide","∫dx [x≤a]*[x≤b]*[0≤x]*x*λ[x]","ℝ","[b<a∧0≤b]·(1/2·b^2)+[a≤b∧0≤a]·(1/2·a^2)"),
	Case("CompetingSameSideUnit","∫dx [x≤a]*[x≤b]*[0≤x]*λ[x]","ℝ","[b<a∧0≤b]·b+[a≤b∧0≤a]·a"),
	Case("CompetingSameSideLower","∫dx [a≤x]*[b≤x]*[x≤1]*x*λ[x]","ℝ","[a<b∧b≤1]·(-1/2·b^2+1/2)+[b≤a∧a≤1]·(-1/2·a^2+1/2)"),
	Case("CompetingDomain","∫dx [0≤x]*[x≤1]*[x≤a]*(1/c)*λ[x]","ℝ","[a<1]·([0≤a]·(guard(c≠0,a·c⁻¹)))+[1≤a]·(guard(c≠0,c⁻¹))"),
	Case("CompetingDomainSameSide","∫dx [x≤a]*[x≤b]*[0≤x]*(1/c)*x*λ[x]","ℝ","[b<a]·([0≤b]·(guard(c≠0,c⁻¹·(1/2)·b^2)))+[a≤b]·([0≤a]·(guard(c≠0,c⁻¹·(1/2)·a^2)))"),
	Case("CompetingDomainFour","∫dx [0≤x]*[x≤1]*[a≤x]*[x≤b]*log(c)*x*λ[x]","ℝ"),
	Case("CompetingDomainHalfLine","∫dx [a≤x]*[b≤x]*log(c)*exp(-x)*λ[x]","ℝ","[a<b]·(guard(0<c,exp(-b)·log(c)))+[b≤a]·(guard(0<c,exp(-a)·log(c)))"),
	Case("CompetingGaussian","∫dx [0≤x]*[x≤1]*[x≤a]*exp(-x^2)*λ[x]","ℝ","[a<1∧0≤a]·(1/2·sqrt(π)·erf(a))+[1≤a]·(1/2·sqrt(π)·erf(1))"),
	Case("CompetingQuotient","∫dx [1≤x]*[x≤a]*[x≤b]*(c/x)*λ[x]","ℝ","[1≤a]·([b<a∧1≤b]·(c·log(b))+[a≤b]·(c·log(a)))"),
	Case("CompetingLogarithm","∫dx [1≤x]*[x≤a]*[x≤b]*log(x)*λ[x]","ℝ","[1≤a]·([b<a∧1≤b]·(b·log(b)-b+1)+[a≤b]·(a·log(a)-a+1))"),
	Case("CompetingRate","∫dx [0≤x]*[x≤1]*[x≤a]*exp(c*x)*λ[x]","ℝ","[a<1∧0≤a]·([c≠0]·(c⁻¹·exp(a·c)-c⁻¹)+[c=0]·a)+[1≤a]·([c≠0]·(c⁻¹·exp(c)-c⁻¹)+[c=0])"),
	Case("CompetingRateHalfLine","∫dx [0≤x]*[a≤x]*exp(-c*x)*λ[x]","ℝ","[0<a]·(guard(0<c,c⁻¹·exp(-a·c)))+[a≤0]·(guard(0<c,c⁻¹))"),
	Case("CompetingGuard","∫dx [1≤c]*[0≤x]*[x≤1]*[x≤a]*x*λ[x]","ℝ","[1≤c]·([a<1∧0≤a]·(1/2·a^2)+[1≤a]·(1/2))"),
	Case("CompetingFactor","∫dx c*[0≤x]*[x≤1]*[x≤a]*λ[x]","ℝ","[a<1∧0≤a]·(c·a)+[1≤a]·c"),
	Case("CompetingFunction","λ(t:ℝ).∫dx [0≤x]*[x≤1]*[x≤t]*λ[x]","ℝ→ℝ","λ(t:ℝ). [t<1∧0≤t]·t+[1≤t]"),
	Case("CompetingFunctionValue","λ(t:ℝ).∫dx [0≤x]*[x≤1]*[x≤t]*x*λ[x]","ℝ→ℝ","λ(t:ℝ). [t<1∧0≤t]·(1/2·t^2)+[1≤t]·(1/2)"),
	Case("CompetingFunctionHalfLine","λ(t:ℝ).∫dx [0≤x]*[t≤x]*exp(-x)*λ[x]","ℝ→ℝ","λ(t:ℝ). [0<t]·exp(-t)+[t≤0]"),
	Case("CompetingNested","∫dy [0≤y]*[y≤2]*λ[y]*∫dx [0≤x]*[x≤1]*[x≤y]*λ[x]","ℝ","3/2"),
	Case("CompetingNestedValue","∫dy [0≤y]*[y≤1]*(∫dx [0≤x]*[x≤1]*[x≤y]*x*λ[x])*λ[y]","ℝ","1/6"),
	Case("CompetingCurvature","∫dx [0≤x]*[x≤1]*[x≤a]*exp(-c*x^2)*λ[x]","ℝ"),
	Case("CompetingPole","∫dx [0≤x]*[x≤1]*[x≤a]*(1/x)*λ[x]","ℝ","[a<1]·([0≤a]·(undefined(ℝ)))+[1≤a]·(undefined(ℝ))"),
	Case("CompetingUnbounded","∫dx [0≤x]*[a≤x]*λ[x]","ℝ"),
	Case("BracketNatural","∫dx [0≤x]*[x≤a]*2*λ[x]","ℝ","[0≤a]·(2·a)"),
	Case("BracketInteger","∫dx [0≤x]*[x≤a]*(-3)*λ[x]","ℝ","[0≤a]·(-3·a)"),
	Case("BracketRational","∫dx [0≤x]*[x≤a]*(1/2)*λ[x]","ℝ","[0≤a]·(a·(1/2))"),
	Case("BracketStrict","∫dx [a<x]*[x<b]*(3/4)*λ[x]","ℝ","[a<b]·(-a·(3/4)+b·(3/4))"),
	Case("BracketGuard","∫dx [1≤c]*[0≤x]*[x≤a]*2*λ[x]","ℝ","[1≤c∧0≤a]·(2·a)"),
	Case("BracketGuardInteger","∫dx [1≤c]*[0≤x]*[x≤a]*(-3)*λ[x]","ℝ","[1≤c∧0≤a]·(-3·a)"),
	Case("BracketGuardRational","∫dx [1≤c]*[0≤x]*[x≤a]*(1/2)*λ[x]","ℝ","[1≤c∧0≤a]·(a·(1/2))"),
	Case("BracketCompeting","∫dx [0≤x]*[x≤2]*(1/2)*[x≤t]*λ[x]","ℝ","[t<2∧0≤t]·(t·(1/2))+[2≤t]"),
	Case("BracketCompetingNatural","∫dx [0≤x]*[x≤a]*[x≤b]*2*λ[x]","ℝ"),
	Case("BracketCompetingInteger","∫dx [0≤x]*[x≤a]*[x≤b]*(-3)*λ[x]","ℝ"),
	Case("BracketSolved","∫dx [0≤x]*[2*x≤a]*3*λ[x]","ℝ","[0≤a]·(a·(3/2))"),
	Case("BracketFunction","λ(t:ℝ).∫dx [0≤x]*[x≤t]*2*λ[x]","ℝ→ℝ","λ(t:ℝ). [0≤t]·(2·t)"),
	Case("BracketUnbounded","∫dx [a≤x]*2*λ[x]","ℝ"),
	Case("PieceCases","∫dx [0≤x]*[x≤1]*([x≤a]*x+[a<x]*a)*λ[x]","ℝ","[a<1∧0≤a]·(1/2·a^2)+[0≤a∧a<1]·(a·(-a+1))+[a<0]·a+[1≤a]·(1/2)"),
	Case("PieceCasesSpread","∫dx [0≤x]*[x≤1]*[x≤a]*(x+[x≤1/2])*λ[x]","ℝ","[a<1∧0≤a]·(1/2·a^2)+[0≤a]·([a≤1/2]·a+[1/2<a]·(1/2))+[1≤a]·(1/2)"),
	Case("PieceCasesHalfLine","∫dx [0≤x]*([x≤a]*exp(-x)+[a<x]*exp(-2*x))*λ[x]","ℝ","[0≤a]·(1/2·exp(-2·a)-exp(-a)+1)+[a<0]·(1/2)"),
	Case("PieceCasesSameSide","∫dx ([a≤x]*[b≤x]*exp(-x)+[0≤x]*[x≤1]*x)*λ[x]","ℝ","[a<b]·exp(-b)+[b≤a]·exp(-a)+1/2"),
	Case("PieceCasesUpperFirst","∫dx ([x<a]*[b<x]*[c≤x]*x+[0≤x]*[x≤1]*x^2)*λ[x]","ℝ","[b<a]·([b<c∧c<a]·(1/2·a^2-1/2·c^2)+[c≤b]·(1/2·a^2-1/2·b^2))+1/3"),
	Case("PieceCasesUpperFirstUpper","∫dx ([x<a]*[b<x]*[x≤c]*x+[0≤x]*[x≤1]*x^2)*λ[x]","ℝ","[b<a]·([c<a∧b<c]·(-1/2·b^2+1/2·c^2)+[a≤c]·(1/2·a^2-1/2·b^2))+1/3"),
	Case("PieceCasesNested","∫dy [0≤y]*[y≤a]*λ[y]*∫dx [0≤x]*[x≤1]*[x≤y]*λ[x]","ℝ","[0≤a]·([a<1]·(1/2·a^2)+[1≤a]·(1/2))+[1≤a]·(a-1)"),
	Case("PieceCasesHat","∫dx [0≤x]*[x≤a]*([x≤1]*x+[1<x]*(2-x)*[x≤2])*λ[x]","ℝ","[1<a]·([a≤2]·(a·(-a·(1/2)+2)-3/2)+[2<a]·(1/2))+[0≤a]·([a≤1]·(1/2·a^2)+[1<a]·(1/2))"),
	Case("PieceCasesAbsolute","∫dx [0≤x]*[x≤1]*[x≤a]*abs(x-1/2)*λ[x]","ℝ","[a<1∧1/2≤a]·(a·(a·(1/2)-1/2)+1/8)+[a<1/2∧0≤a]·(a·(-a·(1/2)+1/2))+[1≤a]·(1/8)+[1/2≤a]·(1/8)"),
	Case("PieceCasesSolved","∫dx [0≤x]*[x≤1]*([2*x≤a]*x+[a<2*x]*x^2)*λ[x]","ℝ","[a<2∧0≤a]·(1/8·a^2)+[0≤a∧a<2]·(-1/24·a^3+1/3)+[a<0]·(1/3)+[2≤a]·(1/2)"),
	Case("CastSum","∫dx ([0≤x]*[x≤a]+[0≤x]*[x≤b]*2)*λ[x]","ℝ","[0≤a]·a+[0≤b]·(2·b)"),
	Case("CastSumThree","∫dx ([0≤x]*[x≤a]+[1≤x]*[x≤b]*2+[2≤x]*[x≤c]*3)*λ[x]","ℝ","[0≤a]·a+[1≤b]·(2·b-2)+[2≤c]·(3·c-6)"),
	Case("CastSumInteger","∫dx ([0≤x]*[x≤a]-[0≤x]*[x≤b]*2)*λ[x]","ℝ","[0≤a]·a+[0≤b]·(-2·b)"),
	Case("CastSumRational","∫dx [0≤x]*[x≤1]*([x≤a]/2+[a<x]/3)*λ[x]","ℝ","[a<1∧0≤a]·(a·(1/2))+[0≤a∧a<1]·(-a·(1/3)+1/3)+[a<0]·(1/3)+[1≤a]·(1/2)"),
	Case("CastSumCompeting","∫dx [0≤x]*[x≤1]*([x≤a]+[a<x]*2)*λ[x]","ℝ","[a<1∧0≤a]·a+[0≤a∧a<1]·(-2·a+2)+[a<0]·2+[1≤a]"),
	Case("CastSumCompetingInteger","∫dx [0≤x]*[x≤1]*([x≤a]-[a<x]*2)*λ[x]","ℝ","[a<1∧0≤a]·a+[0≤a∧a<1]·(2·a-2)+[a<0]·-2+[1≤a]"),
	Case("CastSumClosed","∫dx ([0≤x]*[x≤1]+[1/2≤x]*[x≤a])*λ[x]","ℝ","[1/2≤a]·(a-1/2)+1"),
	Case("CastSumMany","∫dx [0≤x]*[x≤1]*([x≤a]+[x≤b]+[x≤c])*λ[x]","ℝ","[a<1∧0≤a]·a+[b<1∧0≤b]·b+[c<1∧0≤c]·c+[1≤a]+[1≤b]+[1≤c]"),
	Case("CastSumOne","∫dx [0≤x]*[x≤1]*([x≤a]+1)*λ[x]","ℝ","[a<1∧0≤a]·a+[1≤a]+1"),
	Case("CastSumMixed","∫dx [0≤x]*[x≤1]*(([x≤a]+[a<x]*2)+([x≤b]-[b<x]*3)/2)*λ[x]","ℝ","[a<1∧0≤a]·a+[b<1∧0≤b]·(b·(1/2))+[0≤a∧a<1]·(-2·a+2)+[0≤b∧b<1]·(b·(3/2)-3/2)+[b<0]·(-3/2)+[1≤b]·(1/2)+[a<0]·2+[1≤a]"),
	Case("CastSumBound","∫dx [0≤x]*[x≤1]*[x≤c]*([x≤a]+[a<x]*2)*λ[x]","ℝ","[c<1∧0≤c]·([a<c∧0≤a]·a+[0≤a∧a<c]·(2·c-2·a)+[a<0]·(2·c)+[c≤a]·c)+[1≤c]·([a<1∧0≤a]·a+[0≤a∧a<1]·(-2·a+2)+[a<0]·2+[1≤a])"),
	Case("CastSumWeight","∫dx [0≤x]*[x≤1]*x*([x≤a]+[a<x]*2)*λ[x]","ℝ","[a<1∧0≤a]·(1/2·a^2)+[0≤a∧a<1]·(-a^2+1)+[1≤a]·(1/2)+[a<0]"),
	Case("CastSumExponential","∫dx [0≤x]*[x≤2]*e^(-x)*([x≤1]+[1<x]*2)*λ[x]","ℝ","-2·exp(-2)+exp(-1)+1"),
	Case("CastSumHalfLine","∫dx [0≤x]*e^(-x)*([x≤a]+[a<x]*2)*λ[x]","ℝ","[0≤a]·(exp(-a)+1)+[a<0]·2"),
	Case("CastSumUnbounded","∫dx ([0≤x]*[x≤a]+[0≤x]*2)*λ[x]","ℝ"),
	Case("SumFactorsProduct","∫dx [0≤x]*[x≤1]*([x≤a]+[a<x]*2)*([x≤b]+[b<x]*3)*λ[x]","ℝ",
		"[a<1∧0≤a]·([b<a∧0≤b]·b+[a≤b]·a)+[0≤a∧a<1]·([a<b∧b<1]·(-6·b+6)+[b<1∧a<b]·(-2·a+2·b)+[1≤b]·(-2·a+2)+[b≤a]·(-6·a+6))+[0≤b∧b<1]·([a<1∧b<a]·(3·a-3·b)+[1≤a]·(-3·b+3))+[a<0]·([b<1∧0≤b]·(2·b)+[0≤b∧b<1]·(-6·b+6)+[b<0]·6+[1≤b]·2)+[b<0]·([a<1∧0≤a]·(3·a)+[1≤a]·3)+[1≤a]·([b<1∧0≤b]·b+[1≤b])"),
	Case("SumFactorsProductSame","∫dx [0≤x]*[x≤1]*([x≤a]+[a<x]*2)*([x≤a]+[a<x]*3)*λ[x]","ℝ","[a<1∧0≤a]·a+[0≤a∧a<1]·(-6·a+6)+[a<0]·6+[1≤a]"),
	Case("SumFactorsOnes","∫dx [0≤x]*[x≤1]*(1+[x≤a])*(1+[x≤b])*λ[x]","ℝ","[a<1∧0≤a]·(a+[b<a∧0≤b]·b+[a≤b]·a)+[b<1∧0≤b]·b+[1≤a]·([b<1∧0≤b]·b+[1≤b]+1)+[1≤b]+1"),
	Case("SumFactorsInteger","∫dx [0≤x]*[x≤1]*(1-[x≤a])*(1-[x≤b])*λ[x]","ℝ","[a<1∧0≤a]·(-a+[b<a∧0≤b]·b+[a≤b]·a)+[b<1∧0≤b]·-b+[1≤a]·([b<1∧0≤b]·b+[1≤b]-1)+[1≤b]·-1+1"),
	Case("SumFactorsRational","∫dx [0≤x]*[x≤1]*([x≤a]/2+[a<x]/3)*([x≤a]/5+[a<x]/7)*λ[x]","ℝ","[a<1∧0≤a]·(a·(1/10))+[0≤a∧a<1]·(-a·(1/21)+1/21)+[a<0]·(1/21)+[1≤a]·(1/10)"),
	Case("SumFactorsSquare","∫dx [0≤x]*[x≤1]*([x≤a]+[a<x]*2)^2*λ[x]","ℝ","[a<1∧0≤a]·a+[0≤a∧a<1]·(-4·a+4)+[a<0]·4+[1≤a]"),
	Case("SumFactorsSquareInteger","∫dx [0≤x]*[x≤1]*([x≤a]-[a<x]*2)^2*λ[x]","ℝ","[a<1∧0≤a]·a+[0≤a∧a<1]·(-4·a+4)+[a<0]·4+[1≤a]"),
	Case("SumFactorsSquareRational","∫dx [0≤x]*[x≤1]*([x≤a]/2+[a<x]/3)^2*λ[x]","ℝ","[a<1∧0≤a]·(a·(1/4))+[0≤a∧a<1]·(-a·(1/9)+1/9)+[a<0]·(1/9)+[1≤a]·(1/4)"),
	Case("SumFactorsSquareWeight","∫dx [0≤x]*[x≤1]*x*([x≤a]+[a<x]*2)^2*λ[x]","ℝ","[a<1∧0≤a]·(1/2·a^2)+[0≤a∧a<1]·(-2·a^2+2)+[1≤a]·(1/2)+[a<0]·2"),
	Case("SumFactorsSquareBounds","∫dx ([0≤x]*[x≤a]+[1≤x]*[x≤b]*2)^2*λ[x]","ℝ","[0≤a]·a+[1≤a]·([b<a∧1≤b]·(4·b-4)+[a≤b]·(4·a-4))+[1≤b]·(4·b-4)"),
	Case("SumFactorsCube","∫dx [0≤x]*[x≤1]*([x≤a]+[a<x]*2)^3*λ[x]","ℝ","[a<1∧0≤a]·a+[0≤a∧a<1]·(-8·a+8)+[a<0]·8+[1≤a]"),
	Case("SumFactorsMixed","∫dx [0≤x]*[x≤1]*([x≤a]+[a<x]*2)^2*([x≤a]+3)*λ[x]","ℝ","[a<1∧0≤a]·(4·a)+[0≤a∧a<1]·(-12·a+12)+[a<0]·12+[1≤a]·4"),
	Case("SumFactorsFourth","∫dx [0≤x]*[x≤1]*([x≤a]+[a<x]*2)^4*λ[x]","ℝ"),
	Case("SumFactorsReal","∫dx [0≤x]*[x≤1]*([x≤a]*x+[a<x]*2)*([x≤a]*x+[a<x]*3)*λ[x]","ℝ","[a<1∧0≤a]·(1/3·a^3)+[0≤a∧a<1]·(-6·a+6)+[1≤a]·(1/3)+[a<0]·6"),
	Case("SumFactorsRealSquare","∫dx [0≤x]*[x≤1]*([x≤a]*x+[a<x]*2)^2*λ[x]","ℝ","[a<1∧0≤a]·(1/3·a^3)+[0≤a∧a<1]·(-4·a+4)+[1≤a]·(1/3)+[a<0]·4"),
	Case("SumFactorsRealCube","∫dx [0≤x]*[x≤1]*([x≤a]*x+[a<x]*2)^3*λ[x]","ℝ","[a<1∧0≤a]·(1/4·a^4)+[0≤a∧a<1]·(-8·a+8)+[1≤a]·(1/4)+[a<0]·8"),
	Case("SumFactorsMasked","∫dx [0≤x]*[x≤1]*([x≤a]*x)^2*λ[x]","ℝ","[a<1∧0≤a]·(1/3·a^3)+[1≤a]·(1/3)"),
	Case("BehindBetween","∫dx [0≤x]*[x≤a]*[0<a]*λ[x]","ℝ","[0<a]·a"),
	Case("BehindBetweenUniform","∫dx [0≤x]*[x≤a]*[0<a]*(1/a)*λ[x]","ℝ","[0<a]"),
	Case("BehindBetweenUniformTerms","∫dx [a≤x]*[x≤b]*[a<b]*(1/(b-a))*λ[x]","ℝ","[a<b]"),
	Case("BehindBetweenOther","∫dx [0≤x]*[x≤a]*[b≠0]*λ[x]","ℝ","[0≤a∧b≠0]·a"),
	Case("BehindBetweenTerms","∫dx [a≤x]*[x≤b]*[0<c]*λ[x]","ℝ","[a≤b∧0<c]·(-a+b)"),
	Case("BehindBetweenStrict","∫dx [a≤x]*[x<b]*[0<c]*x*λ[x]","ℝ","[a<b∧0<c]·(-1/2·a^2+1/2·b^2)"),
	Case("BehindBetweenTwo","∫dy [0≤y]*[y≤1]*[0≤x]*[x≤1]*λ[y]","ℝ","[0≤x∧x≤1]"),
	Case("BehindBoundThenBetween","∫dy [0≤y]*[0≤x]*[y≤1]*[x≤1]*λ[y]","ℝ","[0≤x∧x≤1]"),
	Case("BehindBoundStrict","∫dx [x<1]*[0<a]*[0<x]*[b<a]*λ[x]","ℝ","[0<a∧b<a]"),
	Case("BehindBoundHalfLine","∫dx [0≤x]*e^(-x)*[0<a]*λ[x]","ℝ","[0<a]"),
	Case("BehindBoundUpper","∫dx [x≤0]*e^x*[0<a]*[b<1]*λ[x]","ℝ","[0<a∧b<1]"),
	Case("BehindNested","∫dx ∫dy [0≤y]*[y≤1]*[0≤x]*[x≤1]*[x+y≤1]*λ[x]*λ[y]","ℝ","1/2"),
	Case("BehindPieces","∫dx ([0≤x]*[x≤1]*[0<a]+[1≤x]*[x≤2]*[b<1]*3)*λ[x]","ℝ","[0<a]+[b<1]·3"),
	Case("BehindPiecesHalfLine","∫dx ([0≤x]*e^(-x)*[0<a]+[x≤0]*e^x*[b<1])*λ[x]","ℝ","[b<1]+[0<a]"),
	Case("BehindPiecesSpread","∫dx [0≤x]*[x≤1]*[0<a]*([x≤a]+[a<x]*2)*λ[x]","ℝ","[a≠0]·([a<1∧0<a]·a+[1≤a])+[0<a∧a<1]·(-2·a+2)"),
	Case("BehindBetweenDomain","∫dx [0≤x]*[x≤1]*[c<1]*(1/b)*λ[x]","ℝ","[c<1]·(guard(b≠0,b⁻¹))"),
	Case("BehindBoundDomain","∫dx [0≤x]*[c<1]*[x≤1]*(1/b)*λ[x]","ℝ","[c<1]·(guard(b≠0,b⁻¹))"),
	Case("BehindBetweenDomainTwo","∫dx [0≤x]*[x≤1]*[c<1]*[0<d]*(1/b)*λ[x]","ℝ","guard(1≤c∨(d≤0∨b≠0),[c<1∧0<d]·(guard(b≠0,b⁻¹)))"),
	Case("OriginUniform","∫dx [0≤x]*[x≤a]*(1/a)*λ[x]","ℝ","guard(a≠0,[0≤a])"),
	Case("OriginLogarithm","∫dx [0≤x]*[x≤a]*log(a)*λ[x]","ℝ","guard(a≠0,[0≤a]·(a·log(a)))"),
	Case("OriginBelow","∫dx [a≤x]*[x≤0]*(1/a)*λ[x]","ℝ","guard(a≠0,[a≤0]·-1)"),
	Case("OriginMoment","∫dx [0≤x]*[x≤a]*x*(1/a)*λ[x]","ℝ","guard(a≠0,[0≤a]·(a·(1/2)))"),
	Case("OriginCompeting","∫dx [0≤x]*[x≤a]*[x≤1]*(1/a)*λ[x]","ℝ","guard(a≠0,[0≤a]·([1<a]·(guard(a≠0,a⁻¹))+[a≤1]·([0≤a]·(a·a⁻¹))))"),
	Case("OriginOther","∫dx [1≤x]*[x≤a]*(1/(a-1))*λ[x]","ℝ","[1≤a]·(guard(a≠1,(1:ℝ)))"),
	Case("TermDomainLogarithm","∫dx [0≤x]*[x≤log(a)]*λ[x]","ℝ","guard(0<a,[1≤a]·log(a))"),
	Case("TermDomainRoot","∫dx [0≤x]*[x≤sqrt(a)]*x*λ[x]","ℝ","guard(0≤a,a·(1/2))"),
	Case("TermDomainLower","∫dx [x≤0]*[log(a)≤x]*λ[x]","ℝ","guard(0<a,[a≤1]·-log(a))"),
	Case("TermDomainExponential","∫dx [0≤x]*[x≤log(a)]*e^(-x)*λ[x]","ℝ","guard(0<a,[1≤a]·(1-a⁻¹))"),
	Case("TermDomainCondition","∫dx [0≤x]*[x≤1/a]*[0<a]*λ[x]","ℝ","guard(a≠0,[0<a]·a⁻¹)"),
	Case("TermDomainBetween","∫dx [0≤x]*[x≤1]*[x≤1/a]*x*λ[x]","ℝ","guard(a≠0,[1<a]·((a^2)⁻¹·(1/2))+[0<a∧a≤1]·(1/2))"),
	Case("TermDomainBetweenLower","∫dx [0≤x]*[x≤1]*[log(a)≤x]*λ[x]","ℝ","guard(0<a,[1<a∧log(a)≤1]·(-log(a)+1)+[a≤1])"),
	Case("TermDomainBetweenStrict","∫dx [0<x]*[x<1]*[x<1/a]*λ[x]","ℝ","guard(a≠0,[1<a]·a⁻¹+[0<a∧a≤1])"),
	Case("TermDomainSum","∫dx ([0≤x]*[x≤log(a)]+[0≤x]*[x≤1]*2)*λ[x]","ℝ","guard(0<a,(guard(0<a,[1≤a]·log(a)))+2)"),
	Case("TermDomainSumBetween","∫dx [0≤x]*[x≤1]*x*([x≤1/a]+2)*λ[x]","ℝ","guard(a≠0,(guard(a≠0,[1<a]·((a^2)⁻¹·(1/2))+[0<a∧a≤1]·(1/2)))+1)"),
	Case("TermDomainSumValue","∫dx [0≤x]*[x≤1]*([x≤c]+2)*(1/b)*λ[x]","ℝ","guard(b≠0,(guard(b≠0,2·b⁻¹))+(guard(b≠0,[c<1∧0≤c]·(c·b⁻¹)+[1≤c]·b⁻¹)))"),
	Case("TermDomainSumApart","∫dx ([0≤x]*[x≤1]*[x≤1/a]+[1≤x]*[x≤2]*3)*λ[x]","ℝ","(guard(a≠0,[1<a]·a⁻¹+[0<a∧a≤1]))+3"),
	Case("TermDomainTwo","∫dx [0≤x]*[x≤log(a)]*[x≤log(b)]*λ[x]","ℝ","guard(0<a∧a<1∨0<a∧0<b,[1≤a]·([b<a∧1≤b]·log(b)+[a≤b]·log(a)))"),
	Case("TermDomainValue","∫dx [0≤x]*[x≤log(a)]*(1/b)*λ[x]","ℝ","guard(0<a∧a<1∨0<a∧b≠0,[1≤a]·(b⁻¹·log(a)))"),
	Case("OwnDomain","∫dx [x≤1]*[a≤x]*(1/x)*λ[x]","ℝ","[a≤1]·(guard(0<a,-log(abs(a))))"),
	Case("OwnDomainSquare","∫dx [x≤1]*[a≤x]*(1/x^2)*λ[x]","ℝ","[a≤1]·(guard(0<a,-1+a⁻¹))"),
	Case("OwnDomainLogarithm","∫dx [x≤2]*[a<x]*log(x)*λ[x]","ℝ","[a<2]·(guard(0≤a,a+[a≠0]·(-a·log(a))+2·log(2)-2))"),
	Case("OwnDomainMoment","∫dx [x≤1]*[a≤x]*x*log(x)*λ[x]","ℝ","[a≤1]·(guard(0<a,-1/2·a^2·log(a)+1/4·a^2-1/4))"),
	Case("OwnDomainRoot","∫dx [x≤2]*[a≤x]*sqrt(x-1)*λ[x]","ℝ","[a≤2]·(guard(1≤a,-(a·(2/3)-2/3)·sqrt(a-1)+2/3))"),
	Case("OwnDomainInverseRoot","∫dx [a≤x]*[x≤1]*(1/sqrt(x))*λ[x]","ℝ","[a≤1]·(guard(0<a,-2·sqrt(a)+2))"),
	Case("OwnDomainConstant","∫dx [x≤1]*[c≤x]*((a-1)/x-1)*λ[x]","ℝ","[c≤1]·(c+(guard(0<c,-(a-1)·log(abs(c))))-1)"),
	Case("OwnDomainThree","∫dx [a≤x]*[x≤b]*[x≤1]*(1/x)*λ[x]","ℝ","[a≤b]·([1<b]·([a≤1]·(guard(0<a,-log(abs(a)))))+[b≤1]·([a≤b]·(guard(0<a∧b≠0∨b<0∧a≠0,-log(abs(a))+log(abs(b))))))"),
	Case("OwnDomainTerm","∫dx [0≤x]*[a≤x]*[x≤sqrt(b)]*λ[x]","ℝ","[0<a∧a≤sqrt(b)]·(-a+sqrt(b))+[a≤0]·sqrt(b)"),
	Case("OwnDomainTermFour","∫dx [x≤1]*[a≤x]*[0≤x]*[x≤sqrt(b)]*λ[x]","ℝ","[a≤1]·([a<0]·([b<1]·sqrt(b)+[1≤b])+[0≤a]·([b<1∧a≤sqrt(b)]·(-a+sqrt(b))+[1≤b]·(-a+1)))"),
	Case("OwnDomainTerms","∫dx [log(b)≤x]*[x≤log(a)]*λ[x]","ℝ","guard(0<b∧0<a,[b≤a]·(-log(b)+log(a)))"),
	Case("OwnDomainTermsMoment","∫dx [sqrt(b)≤x]*[x≤sqrt(a)]*x*λ[x]","ℝ","guard(0≤b∧0≤a,[b≤a]·(-b·(1/2)+a·(1/2)))"),
	Case("OwnDomainInverses","∫dx [1/b≤x]*[x≤1/a]*λ[x]","ℝ","[b⁻¹≤a⁻¹]·(a⁻¹-b⁻¹)"),
	Case("OwnDomainApplied","(λ(x:ℝ). [0≤log(x)]*(1/b))(a)","ℝ","guard(0<a∧a<1∨0<a∧b≠0,[1≤a]·b⁻¹)"),
	Case("OwnDomainExcluded","∫dx [x≤2]*[a^2-x≤-1]*[x≠1]*sqrt(x-1)*λ[x]","ℝ"),
	Case("OwnDomainPole","∫dx [1≤x]*[x≤2]*log(a-x^2)*λ[x]","ℝ"),
	Case("OwnDomainRate","∫dx [x≤1]*[a≤x]*e^(-x)*(1/x)*λ[x]","ℝ"),
	Case("EverySum","∫dx [1≤x]*[x≤2]*(log(x)+1/(x+1))*λ[x]","ℝ","log(2)+log(3)-1"),
	Case("EverySumScales","∫dx [1≤x]*[x≤2]*(a*log(x)+b*x)*λ[x]","ℝ","a·(2·log(2)-1)+b·(3/2)"),
	Case("EverySumRoot","∫dx [1≤x]*[x≤2]*(sqrt(x)+log(x))*λ[x]","ℝ","4/3·sqrt(2)+2·log(2)-5/3"),
	Case("EverySumExponential","∫dx [1≤x]*[x≤2]*(e^x+log(x))*λ[x]","ℝ","-e+exp(2)+2·log(2)-1"),
	Case("EverySumQuotients","∫dx [1≤x]*[x≤2]*(a/x+b/x^2)*λ[x]","ℝ","a·log(2)+b·(1/2)"),
	Case("EverySumPoles","∫dx [1≤x]*[x≤2]*(1/x+1/(x+1)+1/(x+2))*λ[x]","ℝ","2·log(2)"),
	Case("EverySumThree","∫dx [1≤x]*[x≤2]*(-1-1/x+a/x)*λ[x]","ℝ","a·log(2)-log(2)-1"),
	Case("EverySumSine","∫dx [1≤x]*[x≤2]*(sin(x)+1/x)*λ[x]","ℝ","cos(1)-cos(2)+log(2)"),
	Case("EverySumProduct","∫dx [1≤x]*[x≤2]*(a-x)*log(x)*λ[x]","ℝ","a·(2·log(2)-1)-2·log(2)+3/4"),
	Case("EverySumFactor","∫dx [1≤x]*[x≤2]*(x+1)*(log(x)+1/(x+2))*λ[x]","ℝ","2·log(2)+log(3)-3/4"),
	Case("EverySumStrict","∫dx [0<x]*[x≤1]*(log(x)+1/sqrt(x))*λ[x]","ℝ","1"),
	Case("EverySumBound","∫dx [1≤x]*[x≤a]*(log(x)+1/(x+1))*λ[x]","ℝ","[1≤a]·(a·log(a)-a-log(2)+log(a+1)+1)"),
	Case("EverySumHalfLine","∫dx [1≤x]*(1/x^2+e^(-x))*λ[x]","ℝ","exp(-1)+1"),
	Case("EverySumRest","∫dx [c≤x]*[x≤2]*(a/x+x)*λ[x]","ℝ","[c≤2]·(guard(0<c,a·(log(2)-log(abs(c)))))+[c≤2]·(-1/2·c^2+2)"),
	Case("EverySumFunction","λ(c:ℝ).∫dx [1≤x]*[x≤2]*(c/x+x)*λ[x]","ℝ→ℝ","λ(c:ℝ). c·log(2)+3/2"),
	Case("EverySumInner","∫dy ∫dx [0≤y]*[y≤1]*[1≤x]*[x≤2]*(y/x+x)*λ[x]*λ[y]","ℝ","1/2·log(2)+3/2"),
	Case("EverySumRests","∫dx [c≤x]*[x≤2]*(a/x-1/x-1)*λ[x]","ℝ","[c≤2]·(guard(0<c,-log(2)+log(abs(c))))+[c≤2]·(guard(0<c,a·(log(2)-log(abs(c)))))+[c≤2]·(c-2)"),
	Case("EverySumOther","∫dx [1≤x]*[x≤2]*(log(x)*log(x+1)+1/x)*λ[x]","ℝ"),
	Case("TameLogarithm","∫dx ([1≤x]*[x≤2]*log(x)+[0≤x]*[x≤1])*λ[x]","ℝ","2·log(2)"),
	Case("TameConstant","∫dx ([1≤x]*[x≤2]*(c+1/x)+[0≤x]*[x≤1])*λ[x]","ℝ","c+log(2)+1"),
	Case("TameThree","∫dx ([1≤x]*[x≤2]*(1/x)+[2≤x]*[x≤3]*(1/x^2)+e^(-x^2))*λ[x]","ℝ","sqrt(π)+log(2)+1/6"),
	Case("TameRest","∫dx ([1≤x]*[x≤2]*(1/x)+e^(-a*x^2))*λ[x]","ℝ","sqrt(a⁻¹·π)+log(2)"),
	Case("TameBounds","∫dx [a≤x]*[x≤b]*(c*log(x)-x*log(x))*λ[x]","ℝ","[a≤b]·(guard(0<a∧0<b,1/2·a^2·log(a)-1/2·b^2·log(b)-1/4·a^2+1/4·b^2))+[a≤b]·(guard(0<a∧0<b,c·(-a·log(a)+b·log(b)+a-b)))"),
	Case("TameKinds","∫dx [1≤x]*[x≤2]*(x^2+a*log(x)+b/x+c*sqrt(x))*λ[x]","ℝ","a·(2·log(2)-1)+b·log(2)+c·(4/3·sqrt(2)-2/3)+7/3"),
	Case("TameStrict","∫dx [0<x]*[x≤1]*(log(x)+c*log(x)^2)*λ[x]","ℝ","2·c-1"),
	Case("TameStrictBounds","∫dx [a<x]*[x<b]*(c*sqrt(x)+log(x))*λ[x]","ℝ","[a<b]·(guard(0≤a∧0<b,b·log(b)+a-b+[a≠0]·(-a·log(a))))+[a<b]·(guard(0≤a∧0≤b,c·(-a·(2/3)·sqrt(a)+b·(2/3)·sqrt(b))))"),
	Case("TamePowers","∫dx [1≤x]*[x≤2]*(log(x)^2+sqrt(x))*λ[x]","ℝ","2·(log(2)-2)·log(2)+4/3·sqrt(2)+4/3"),
	Case("TameOver","∫dx [1≤x]*[x≤2]*(log(x)^2/x+a*log(x)/x^2)*λ[x]","ℝ","1/3·log(2)^3+a·(-1/2·log(2)+1/2)"),
	Case("TameNegative","∫dx [-2≤x]*[x≤-1]*(a/x+b/x^2)*λ[x]","ℝ","-a·log(2)+b·(1/2)"),
	Case("TameAcross","∫dx [-1≤x]*[x≤1]*(a/x+x)*λ[x]","ℝ","undefined(ℝ)"),
	Case("TameRoots","∫dx [0<x]*[x≤1]*(a*sqrt(x)+b/sqrt(x))*λ[x]","ℝ","a·(2/3)+2·b"),
	Case("TamePole","∫dx [1<x]*[x≤2]*(a/sqrt(x-1)+sqrt(x-1))*λ[x]","ℝ","2·a+2/3"),
	Case("TamePoles","∫dx [1≤x≤2]*(log(x)+log(x+1)+1/(x+2))*λ[x]","ℝ","2·log(2)+2·log(3)-2"),
	Case("TamePolePowers","∫dx [2≤x]*[x≤3]*(a*log(x-1)+b*log(x-1)^2)*λ[x]","ℝ","a·(2·log(2)-1)+b·(2·(log(2)-2)·log(2)+2)"),
	Case("TameCompeting","∫dx [a≤x]*[b≤x]*[x≤2]*(log(x)+c/x)*λ[x]","ℝ","[a<b]·([b≤2]·(guard(0<b,-b·log(b)+b+2·log(2)-2))+[b≤2]·(guard(0<b,c·(log(2)-log(abs(b))))))+[b≤a]·([a≤2]·(guard(0<a,-a·log(a)+a+2·log(2)-2))+[a≤2]·(guard(0<a,c·(log(2)-log(abs(a))))))"),
	Case("TameFunction","λ(t:ℝ).∫dx [1≤x]*[x≤t]*(log(x)+c/x)*λ[x]","ℝ→ℝ","λ(t:ℝ). [1≤t]·(c·log(t)+t·log(t)-t+1)"),
	Case("TameInner","∫dy [0≤y≤1]*(∫dx [1≤x≤2]*(y*log(x)+1/x)*λ[x])*λ[y]","ℝ","2·log(2)-1/2"),
	Case("TameMoved","∫dx [0≤x≤1]*(x*log(a-x)+sqrt(x))*λ[x]","ℝ","(guard(1<a,-1/2·a^2·log(a)-(a-1)·(-a·(1/2)+1/2)·log(a-1)+1/4·a^2-(a-1)·(a·(1/4)-1/4)))+(guard(1<a,a·(a·log(a)-(a-1)·log(a-1)-1)))+2/3"),
	Case("TameDomain","∫dx [a≤x]*[x≤1]*(c/x+log(x)/x)*λ[x]","ℝ","[a≤1]·(guard(0<a,-1/2·log(a)^2))+[a≤1]·(guard(0<a,-c·log(abs(a))))"),
	Case("TameDomainRoot","∫dx [a≤x]*[x≤1]*(c*sqrt(x)+log(x)/x)*λ[x]","ℝ","[a≤1]·(guard(0<a,-1/2·log(a)^2))+[a≤1]·(guard(0≤a,c·(-a·(2/3)·sqrt(a)+2/3)))"),
	Case("TameDifference","∫dx [w≤x]*[x≤1]*(log(x)-log(w))/x*λ[x]","ℝ","[w≤1]·(guard(0<w,[w≤1]·(guard(0<w,[w≤1]·(guard(0<w,-1/2·log(w)^2))+[w≤1]·(guard(0<w,log(w)·log(abs(w))))))))"),
	Case("TameOverStrict","∫dx [0<x]*[x≤1]*(log(x)/x-log(w)/x)*λ[x]","ℝ"),
	Case("TameQuotientStrict","∫dx [0<x]*[x≤1]*(a/x+b/x^2)*λ[x]","ℝ"),
	Case("TameQuotientTerm","∫dx [a<x]*[x≤2]*(1/x+c/x^2)*λ[x]","ℝ"),
	Case("LogPower","∫dx [1≤x≤2]*log(x)^3*λ[x]","ℝ","2·((log(2)-3)·log(2)+6)·log(2)-6"),
	Case("LogPowerZero","∫dx [0<x≤1]*log(x)^2*λ[x]","ℝ","2"),
	Case("LogPowerCube","∫dx [0<x≤1]*log(x)^3*λ[x]","ℝ","-6"),
	Case("LogPowerClosed","∫dx [0≤x≤1]*log(x)^2*λ[x]","ℝ","undefined(ℝ)"),
	Case("LogPowerAcross","∫dx [-1≤x≤1]*log(x)^2*λ[x]","ℝ","undefined(ℝ)"),
	Case("LogPowerPolynomial","∫dx [1≤x≤2]*x*log(x)^2*λ[x]","ℝ","2·(log(2)-1)·log(2)+3/4"),
	Case("LogPowerProduct","∫dx [1≤x≤2]*log(x)*(log(x)+x)*λ[x]","ℝ","2·(log(2)-1)·log(2)+5/4"),
	Case("LogPowerNinth","∫dx [1≤x≤2]*log(x)^9*λ[x]","ℝ","2·((((((((log(2)-9)·log(2)+72)·log(2)-504)·log(2)+3024)·log(2)-15120)·log(2)+60480)·log(2)-181440)·log(2)+362880)·log(2)-362880"),
	Case("LogPowerBounds","∫dx [a≤x≤b]*log(x)^2*λ[x]","ℝ","[a≤b]·(guard(0<a∧0<b,-a·((log(a)-2)·log(a)+2)+b·((log(b)-2)·log(b)+2)))"),
	Case("LogPowerStrict","∫dx [a<x≤b]*log(x)^2*λ[x]","ℝ","[a<b]·(guard(0≤a∧0<b,b·((log(b)-2)·log(b)+2)+[a≠0]·(-a·((log(a)-2)·log(a)+2))))"),
	Case("LogPowerScale","∫dx [1≤x≤2]*c*log(x)^2*λ[x]","ℝ","c·(2·(log(2)-2)·log(2)+2)"),
	Case("LogPowerScaleStrict","∫dx [a<x≤b]*c*log(x)^2*λ[x]","ℝ","[a<b]·(guard(0≤a∧0<b,c·(b·((log(b)-2)·log(b)+2)+[a≠0]·(-a·((log(a)-2)·log(a)+2)))))"),
	Case("LogPowerConstant","∫dx [1≤x≤2]*(log(x)^2+c)*λ[x]","ℝ","2·(log(2)-2)·log(2)+c+2"),
	Case("LogPowerPole","∫dx [1≤x≤2]*log(x+1)^2*λ[x]","ℝ","-2·(log(2)-2)·log(2)+3·(log(3)-2)·log(3)+2"),
	Case("LogPowerPoleBounds","∫dx [a≤x≤b]*log(x+1)^2*λ[x]","ℝ","[a≤b]·(guard(-1<a∧-1<b,-(a+1)·((log(a+1)-2)·log(a+1)+2)+(b+1)·((log(b+1)-2)·log(b+1)+2)))"),
	Case("LogPowerMultiple","∫dx [1≤x≤2]*log(2*x)^2*λ[x]","ℝ","7·log(2)^2-6·log(2)+2"),
	Case("LogPowerFunction","λ(t:ℝ).∫dx [1≤x]*[x≤t]*log(x)^2*λ[x]","ℝ→ℝ","λ(t:ℝ). [1≤t]·(t·((log(t)-2)·log(t)+2)-2)"),
	Case("LogPowerTerms","∫dx [0<x]*[x≤1/8]*(1/2*log(x)^2+3*log(2)*log(x)+5/2*log(2)^2)*λ[x]","ℝ","-1/4·log(2)^2+1/8"),
	Case("LogPowerOver","∫dx [1≤x≤2]*log(x)^2/x*λ[x]","ℝ","1/3·log(2)^3"),
	Case("LogPowerOverSquare","∫dx [1≤x≤2]*log(x)/x^2*λ[x]","ℝ","-1/2·log(2)+1/2"),
	Case("LogPowerOverSum","∫dx [1≤x]*[x≤2]*(log(x)+1/x)*λ[x]","ℝ","3·log(2)-1"),
	Case("LogPowerOverSumBound","∫dx [1≤x]*[x≤a]*(log(x)+1/x)*λ[x]","ℝ","[1≤a]·((a+1)·log(a)-a+1)"),
	Case("LogPowerOverSumSquare","∫dx [1≤x]*[x≤2]*(log(x)+1/x)^2*λ[x]","ℝ","3·log(2)^2-4·log(2)+5/2"),
	Case("LogPowerOverMixed","∫dx [1≤x≤2]*(x+1)*log(x)^2/x^2*λ[x]","ℝ","((2/3·log(2)-1)·log(2)-2)·(1/2)·log(2)+1"),
	Case("LogPowerOverBounds","∫dx [a≤x≤b]*log(x)/x*λ[x]","ℝ","[a≤b]·(guard(0<a∧0<b,-1/2·log(a)^2+1/2·log(b)^2))"),
	Case("LogPowerOverStrict","∫dx [a<x≤b]*log(x)/x*λ[x]","ℝ","[a<b]·(guard(0<a∧0<b,-1/2·log(a)^2+1/2·log(b)^2))"),
	Case("LogPowerOverZero","∫dx [0<x≤1]*log(x)/x*λ[x]","ℝ","undefined(ℝ)"),
	Case("LogPowerOverClosed","∫dx [0≤x≤1]*log(x)/x*λ[x]","ℝ","undefined(ℝ)"),
	Case("LogPowerOverCompeting","∫dx [r≤x]*[x≤1]*[0<x]*log(x)^2/x*λ[x]","ℝ","[r≤1]·([0<r∧r≤1]·(-1/3·log(r)^3)+[r≤0]·(undefined(ℝ)))"),
	Case("LogPowerOverScale","∫dx [1≤x≤2]*c*log(x)/x*λ[x]","ℝ","c·(1/2)·log(2)^2"),
	Case("LogPowerOverScaleClosed","∫dx [1<x≤2]*c*log(x)/x*λ[x]","ℝ","c·(1/2)·log(2)^2"),
	Case("LogPowerOverScaleBounds","∫dx [a≤x≤b]*c*log(x)/x*λ[x]","ℝ","[a≤b]·(guard(0<a∧0<b,c·(-1/2·log(a)^2+1/2·log(b)^2)))"),
	Case("LogPowerOverPole","∫dx [2≤x≤3]*log(x-1)^2/(x-1)*λ[x]","ℝ","1/3·log(2)^3"),
	Case("LogPowerOverScalePole","∫dx [3<x≤4]*c*log(x-2)/(x-2)^2*λ[x]","ℝ","c·(-1/2·log(2)+1/2)"),
	Case("LogPowerOverDifference","∫dx [1/2≤x≤1]*(log(x)-log(w))/x*λ[x]","ℝ","guard(0<w,-1/2·log(2)^2+(guard(0<w,-log(2)·log(w))))"),
	Case("LogPowerOverScaleStrict","∫dx [a<x≤b]*c*log(x)/x*λ[x]","ℝ"),
	Case("LogPowerOverTerms","∫dx [w≤x]*[x≤1]*(log(x)-c)/x*λ[x]","ℝ","[w≤1]·(guard(0<w,-1/2·log(w)^2))+[w≤1]·(guard(0<w,c·log(abs(w))))"),
	Case("LogPowerTwoPoles","∫dx [1≤x≤2]*log(x)*log(x+1)*λ[x]","ℝ"),
	Case("LogPowerOtherPole","∫dx [1≤x≤2]*log(x)^2/(x+1)*λ[x]","ℝ"),
	Case("LogPowerAbove","∫dx [1≤x]*log(x)/x^2*λ[x]","ℝ"),
	Case("LogPowerSeventeenth","∫dx [1≤x≤2]*log(x)^17*λ[x]","ℝ"),
	Case("MovedAxis","∫dx [1≤x]*[x≤2]*log(a-x)*λ[x]","ℝ","guard(2<a,-(a-2)·log(a-2)+(a-1)·log(a-1)-1)"),
	Case("MovedAxisOrigin","∫dx [-1≤x]*[x<0]*log(-x)*λ[x]","ℝ","-1"),
	Case("MovedAxisFactor","∫dx [1≤x]*[x≤2]*c*log(a-x)*λ[x]","ℝ","guard(2<a,c·(-(a-2)·log(a-2)+(a-1)·log(a-1)-1))"),
	Case("MovedAxisTerms","∫dx [1≤x≤2]*log(a+b-x)*λ[x]","ℝ","guard(2<a+b,-(a+b-2)·log(a+b-2)+(a+b-1)·log(a+b-1)-1)"),
	Case("MovedAxisCompeting","∫dx [0≤x]*[x≤1]*[a-1≤x]*[x<a]*log(a-x)*λ[x]","ℝ","[1<a∧a≤2]·(-(a-1)·log(a-1)+a-2)+[a≤1∧0<a]·(a·log(a)-a)"),
	Case("MovedAxisLogSquare","∫dx [0≤x≤1]*log(2-x)^2*λ[x]","ℝ","2·(log(2)-2)·log(2)+2"),
	Case("MovedAxisQuotient","∫dx [0≤x≤1]*log(a-x)/(a-x)*λ[x]","ℝ","guard(1<a,1/2·log(a)^2-1/2·log(a-1)^2)"),
	Case("MovedAxisRoot","∫dx [0≤x≤1]*sqrt(1-x)*λ[x]","ℝ","2/3"),
	Case("MovedAxisRootProduct","∫dx [0≤x≤1]*x*sqrt(1-x)*λ[x]","ℝ","4/15"),
	Case("MovedAxisInverseRoot","∫dx [0≤x≤1]*1/(a-x)^(1/2)*λ[x]","ℝ","guard(1<a,2·sqrt(a)-2·sqrt(a-1))"),
	Case("MovedAxisInverse","∫dx [1≤x≤2]*1/(a-x)*λ[x]","ℝ","guard(2<a∨a<1,-log(abs(a-2))+log(abs(a-1)))"),
	Case("MovedAxisShift","∫dx [1≤x≤2]*log(x+a)*λ[x]","ℝ","guard(-1<a,-(a+1)·log(a+1)+(a+2)·log(a+2)-1)"),
	Case("MovedAxisShiftBelow","∫dx [1≤x≤2]*log(x-a)*λ[x]","ℝ","guard(a<1,-(-a+1)·log(-a+1)+(-a+2)·log(-a+2)-1)"),
	Case("MovedAxisShiftLogSquare","∫dx [0≤x≤1]*log(x-a)^2*λ[x]","ℝ","guard(a<0,a·((log(-a)-2)·log(-a)+2)+(-a+1)·((log(-a+1)-2)·log(-a+1)+2))"),
	Case("MovedAxisShiftRoot","∫dx [1≤x≤2]*sqrt(x+a)*λ[x]","ℝ","guard(-1≤a,-(a·(2/3)+2/3)·sqrt(a+1)+(a·(2/3)+4/3)·sqrt(a+2))"),
	Case("MovedAxisShiftInverse","∫dx [1≤x≤2]*1/(x+a)*λ[x]","ℝ","guard(-1<a∨a<-2,-log(abs(a+1))+log(abs(a+2)))"),
	Case("MovedAxisShiftSquare","∫dx [1≤x≤2]*1/(x+a)^2*λ[x]","ℝ","guard(-1<a∨a<-2,-(a+2)⁻¹+(a+1)⁻¹)"),
	Case("MovedAxisSum","∫dx [0≤x≤1]*(log(a-x)+x)*λ[x]","ℝ","(guard(1<a,a·log(a)-(a-1)·log(a-1)-1))+1/2"),
	Case("MovedAxisSumNumber","∫dx [0≤x≤1]*(log(3-x)+log(x+1))*λ[x]","ℝ","3·log(3)-2"),
	Case("MovedAxisNested","∫dy [0≤y≤1]*(∫dx [0≤x≤1]*log(2+y-x)*λ[x])*λ[y]","ℝ","-4·log(2)+9/2·log(3)-3/2"),
	Case("MovedAxisUniform","∫dx [a-1≤x]*[x≤1]*[x≤a]*[x≠a]*[0≤x]*log(a-x)*λ[x]","ℝ","[a≤2]·([1<a]·(-(a-1)·log(a-1)+a-2)+[a≤1]·([a<1∧0<a]·(a·log(a)-a)+[1≤a]·-1))"),
	Case("MovedAxisUniformProduct","∫dx [x≤1]*[a-2≤x]*[x≠a-1]*[x≤a-1]*[0≤x]*(2*a-2-2*x)*log(a-1-x)*λ[x]","ℝ","[a≤3]·([2<a]·(-(a-2)^2·log(a-2)-(a-2)·(-a·(1/2)+1)-1/2)+[a≤2]·([a<2∧1<a]·((a-1)^2·log(a-1)+(a-1)·(-a·(1/2)+1/2))+[2≤a]·(-1/2)))"),
	Case("MovedAxisUniformTerms","∫dx [a-k-1≤x]*[x≤1]*[x≤a-k]*[x≠a-k]*[0≤x]*[x≠0]*log(a-k-x)*λ[x]","ℝ","[a-k≤2]·([a-k≤1∧0<a-k]·((a-k)·log(a-k)-a+k)+[1<a-k]·(-(a-k-1)·log(a-k-1)+a-k-2))"),
	Case("MovedAxisSlope","∫dx [0≤x≤1]*log(a-2*x)*λ[x]","ℝ","guard(2<a,a·(1/2)·log(a)-(a·(1/2)-1)·log(a-2)-1)"),
	Case("MovedAxisSlopeNumber","∫dx [0≤x≤1]*log(2*x+1)*λ[x]","ℝ","3/2·log(3)-1"),
	Case("MovedAxisSlopeShift","∫dx [0≤x≤1]*log(2*x+a)*λ[x]","ℝ","guard(0<a,-a·(1/2)·log(a)+(a·(1/2)+1)·log(a+2)-1)"),
	Case("MovedAxisSlopeHalf","∫dx [0≤x≤1]*log(a+x/2)*λ[x]","ℝ","guard(0<a,-2·a·log(a)+(2·a+1)·log(a+1/2)-1)"),
	Case("MovedAxisSlopeBounds","∫dx [a≤x]*[x≤b]*log(3*x-1)*λ[x]","ℝ","[a≤b]·(guard(1/3<a∧1/3<b,-(a-1/3)·log(3·a-1)+(b-1/3)·log(3·b-1)+a-b))"),
	Case("MovedAxisSlopeFactor","∫dx [0≤x≤1]*c*log(2*x+a)*λ[x]","ℝ","guard(0<a,c·(-a·log(a)+(a+2)·log(a+2)-2)·(1/2))"),
	Case("MovedAxisSlopeLogSquare","∫dx [0≤x≤1]*log(1-x/2)^2*λ[x]","ℝ","-log(2)^2-2·log(2)+2"),
	Case("MovedAxisSlopeRoot","∫dx [0≤x≤1/4]*sqrt(1-2*x)*λ[x]","ℝ","-1/12·sqrt(2)+1/3"),
	Case("MovedAxisSlopeMultiple","∫dx [0≤x≤1]*sqrt(2*x)*λ[x]","ℝ","2/3·sqrt(2)"),
	Case("MovedAxisSlopeInverse","∫dx [0≤x≤1]*1/(2*x+a)*λ[x]","ℝ","guard(0<a∨a<-2,-1/2·log(abs(a))+1/2·log(abs(a+2)))"),
	Case("MovedAxisSlopeSum","∫dx [0≤x≤1]*(log(2*x+1)+x)*λ[x]","ℝ","3/2·log(3)-1/2"),
	Case("MovedAxisSlopeProduct","∫dx [0≤x≤1]*x*log(2*x+1)*λ[x]","ℝ","3/8·log(3)"),
	Case("MovedAxisSlopeNested","∫dy [0≤y≤1]*(∫dx [0≤x≤1]*log(1+y+2*x)*λ[x])*λ[y]","ℝ","7·log(2)-9/4·log(3)-3/2"),
	Case("MovedAxisSlopeTwo","∫dx [0≤x≤1]*log(2*x+1)*log(3*x+1)*λ[x]","ℝ"),
	Case("MovedAxisSlopeTerm","∫dx [0≤x≤1]*log(c*x+1)*λ[x]","ℝ"),
	Case("MovedAxisPartial","∫dx [0≤x≤1]*log(1/c-x)*λ[x]","ℝ"),
	Case("MovedAxisTwo","∫dx [0≤x≤1]*(log(3-x)+log(a-x))*λ[x]","ℝ"),
	Case("MovedAxisProduct","∫dx [0≤x≤1]*log(a-x)*log(x)*λ[x]","ℝ"),
	Case("MovedAxisTimes","∫dx [0≤x≤1]*x*log(a-x)*λ[x]","ℝ","(guard(1<a,-1/2·a^2·log(a)-(a-1)·(-a·(1/2)+1/2)·log(a-1)+1/4·a^2-(a-1)·(a·(1/4)-1/4)))+(guard(1<a,a·(a·log(a)-(a-1)·log(a-1)-1)))"),
	Case("MovedAxisExponential","∫dx [0≤x≤1]*exp(-x)*log(a-x)*λ[x]","ℝ"),
	Case("HighPowerCells","∫dx [0≤x≤1]*x^16*λ[x]","ℝ","1/17"),
	Case("HighPowerBeta","∫dx [0≤x≤1]*x^11*(1-x)^7*λ[x]","ℝ","1/604656"),
	Case("HighPowerFactorial","∫dx [0≤x]*x^16*exp(-x)*λ[x]","ℝ","20922789888000"),
	Case("HighPower","∫dx [0≤x≤1]*x^17*λ[x]","ℝ","1/18"),
	Case("HighPowerLong","∫dx [0≤x≤1]*x^63*λ[x]","ℝ","1/64"),
	Case("HighPowerSum","∫dx [0≤x≤1]*(x^11-7*x^12+21*x^13-35*x^14+35*x^15-21*x^16+7*x^17-x^18)*λ[x]","ℝ","1/604656"),
	Case("HighPowerProduct","∫dx [0≤x≤1]*x^20*(1-x)^30*λ[x]","ℝ","1/2403589824441960"),
	Case("HighPowerBounds","∫dx [a≤x]*[x≤b]*x^20*λ[x]","ℝ","[a≤b]·(-1/21·a^21+1/21·b^21)"),
	Case("HighPowerRate","∫dx [0≤x]*x^17*exp(-x)*λ[x]","ℝ","355687428096000"),
	Case("HighPowerGaussian","∫dx x^18*exp(-x^2)*λ[x]","ℝ","34459425/512·sqrt(π)"),
	Case("HighPowerLonger","∫dx [0≤x≤1]*x^64*λ[x]","ℝ"),
	Case("ExcludedEnd","∫dx [0≤x]*[x≤a]*[x≠a]*λ[x]","ℝ","[0<a]·a"),
	Case("ExcludedEndSwapped","∫dx [0≤x]*[x≤a]*[a≠x]*λ[x]","ℝ","[0<a]·a"),
	Case("ExcludedEndStrict","∫dx [0≤x]*[x<a]*[x≠a]*λ[x]","ℝ","[0<a]·a"),
	Case("ExcludedEnds","∫dx [a≤x]*[x≠a]*[x≤b]*[b≠x]*λ[x]","ℝ","[a<b]·(-a+b)"),
	Case("ExcludedEndsOrigin","∫dx [0≤x]*[0≠x]*[x≤a]*[a≠x]*λ[x]","ℝ","[0<a]·a"),
	Case("ExcludedEndMoment","∫dx [0≤x]*[x≤a]*[a≠x]*x*λ[x]","ℝ","[0<a]·(1/2·a^2)"),
	Case("ExcludedEndOffset","∫dx [0≤x]*[x≤a+1]*[x-a≠1]*λ[x]","ℝ","[-1<a]·(a+1)"),
	Case("ExcludedEndScaled","∫dx [0≤x]*[2*x≤a]*[a≠2*x]*λ[x]","ℝ","[0<a]·(a·(1/2))"),
	Case("ExcludedEndExponential","∫dx [0≤x]*[x≤a]*[x≠a]*[x≠0]*e^(-x)*λ[x]","ℝ","[0<a]·(-exp(-a)+1)"),
	Case("TermPointExcluded","∫dx [0≤x]*[x≤1]*[x≠a]*λ[x]","ℝ","1"),
	Case("TermPointExcludedFirst","∫dx [x≠a]*[0≤x]*[x≤1]*λ[x]","ℝ","1"),
	Case("TermPointExcludedBetween","∫dx [0≤x]*[x≠a]*[x≤1]*λ[x]","ℝ","1"),
	Case("TermPointExcludedSwapped","∫dx [0≤x]*[x≤1]*[a≠x]*λ[x]","ℝ","1"),
	Case("TermPointExcludedScaled","∫dx [0≤x]*[x≤1]*[2*x≠a]*x*λ[x]","ℝ","1/2"),
	Case("TermPointExcludedTerms","∫dx [0≤x]*[x≤1]*[x+a≠b]*λ[x]","ℝ","1"),
	Case("TermPointExcludedTwo","∫dx [0≤x]*[x≤1]*[x≠a]*[x≠b]*λ[x]","ℝ","1"),
	Case("TermPointExcludedRational","∫dx [0≤x]*[x≤1]*[x≠1/2]*[x≠a]*λ[x]","ℝ","1"),
	Case("TermPointExcludedLine","∫dx [x≠a]*e^(-x^2)*λ[x]","ℝ","sqrt(π)"),
	Case("TermPointExcludedHalfLine","∫dx [0≤x]*[x≠a]*e^(-x)*λ[x]","ℝ","1"),
	Case("TermPointExcludedBound","∫dx [0≤x]*[x≤b]*[x≠a]*λ[x]","ℝ","[0≤b]·b"),
	Case("TermPointExcludedCompeting","∫dx [0≤x]*[x≤1]*[x≠a]*[x≤b]*λ[x]","ℝ","[b<1∧0≤b]·b+[1≤b]"),
	Case("TermPointExcludedCondition","∫dx [0≤x]*[x≤1]*[x≠a]*[0<b]*λ[x]","ℝ","[0<b]"),
	Case("TermPointExcludedSum","∫dx ([0≤x]*[x≤1]*[x≠a]+[1≤x]*[x≤2]*[x≠b]*3)*λ[x]","ℝ","4"),
	Case("TermPointExcludedQuotient","∫dx [0≤x]*[x≤1]*[x≠a]*(1/(1+x^2))*λ[x]","ℝ","1/4·π"),
	Case("TermPointOnly","∫dx [0≤x]*[x≤1]*[x=a]*λ[x]","ℝ","0"),
	Case("TermPointOnlyValue","∫dx [0≤x]*[x≤1]*[x=a]*x*λ[x]","ℝ","0"),
	Case("TermPointOnlySummand","∫dx [0≤x]*[x≤1]*([x=a]+2)*λ[x]","ℝ","2"),
	Case("TermPointCases","∫dx [0≤x]*[x≤1]*([x=a]*3+[x≠a]*x)*λ[x]","ℝ","1/2"),
	Case("TermPointExcludedDomain","∫dx [0≤x]*[x≤1]*[x≠a]*(1/b)*λ[x]","ℝ"),
	Case("TermPointExcludedPartial","∫dx [0≤x]*[x≤1]*[x≠log(a)]*λ[x]","ℝ","guard(0<a,(1:ℝ))"),
	Case("TermPointExcludedTermDomain","∫dx [0≤x]*[x≤log(b)]*[x≠a]*λ[x]","ℝ","guard(0<b,[1≤b]·log(b))"),
	Case("TermPointExcludedNested","∫dx ∫dy [0≤x]*[x≤1]*[0≤y]*[y≤1]*[x≠y]*λ[x]*λ[y]","ℝ","1"),
	Case("TermPointMissingLine","∫dx [x≠log(a)]*e^(-x^2)*λ[x]","ℝ","guard(0<a,sqrt(π))"),
	Case("TermPointMissingHalfLine","∫dx [0≤x]*[x≠log(a)]*e^(-x)*λ[x]","ℝ","guard(0<a,(1:ℝ))"),
	Case("TermPointMissingFront","∫dx [x≠log(a)]*[0≤x]*[x≤1]*λ[x]","ℝ","guard(0<a,(1:ℝ))"),
	Case("TermPointMissingScaled","∫dx [0≤x]*[x≤1]*[2*x≠log(a)]*x*λ[x]","ℝ","guard(0<a,(1/2:ℝ))"),
	Case("TermPointMissingBound","∫dx [0≤x]*[x≤b]*[x≠log(a)]*λ[x]","ℝ","[0≤b]·(guard(0<a,[0≤b]·b))"),
	Case("TermPointMissingRoot","∫dx [0≤x]*[x≤1]*[x≠sqrt(a)]*λ[x]","ℝ","guard(0≤a,(1:ℝ))"),
	Case("TermPointMissingValue","∫dx [0≤x]*[x≤1]*[x≠log(a)]*x*λ[x]","ℝ","guard(0<a,(1/2:ℝ))"),
	Case("TermPointMissingTwo","∫dx [0≤x]*[x≤1]*[x≠log(a)]*[x≠b]*λ[x]","ℝ","guard(0<a,(1:ℝ))"),
	Case("TermPointMissingOrder","∫dx [0≤x]*[x≤1]*[x≠b]*[x≠log(a)]*λ[x]","ℝ"),
	Case("TermPointMissingSum","∫dx ([0≤x]*[x≤1]*[x≠log(a)]+[1≤x]*[x≤2]*3)*λ[x]","ℝ","(guard(0<a,(1:ℝ)))+3"),
	Case("TermPointMissingOnly","∫dx [0≤x]*[x≤1]*[x=log(a)]*λ[x]","ℝ","guard(0<a,(0:ℝ))"),
	Case("TermPointMissingOnlyLine","∫dx [x=log(a)]*e^(-x^2)*λ[x]","ℝ","guard(0<a,(0:ℝ))"),
	Case("TermPointMissingOnlyHalfLine","∫dx [0≤x]*[x=log(a)]*e^(-x)*λ[x]","ℝ","guard(0<a,(0:ℝ))"),
	Case("TermPointMissingOnlyBound","∫dx [0≤x]*[x≤b]*[x=log(a)]*λ[x]","ℝ","[0≤b]·(guard(0<a,(0:ℝ)))"),
	Case("TermPointNestedFront","∫dx ∫dy [0≤x]*[x≤1]*[x≠y]*[0≤y]*[y≤1]*λ[x]*λ[y]","ℝ","1"),
	Case("TermPointNestedScaled","∫dx ∫dy [0≤x]*[x≤1]*[0≤y]*[y≤1]*[2*y≠x]*λ[x]*λ[y]","ℝ","1"),
	Case("TermPointNestedFactor","∫dx ∫dy [0≤x]*[x≤1]*[0≤y]*[y≤1]*[x≠y]*2*λ[x]*λ[y]","ℝ","2"),
	Case("TermPointNestedTwo","∫dx ∫dy [0≤x]*[x≤1]*[0≤y]*[y≤1]*[x≠y]*[y≠a]*λ[x]*λ[y]","ℝ","1"),
	Case("TermPointNestedThree","∫dx ∫dy ∫dz [0≤x]*[x≤1]*[0≤y]*[y≤1]*[0≤z]*[z≤1]*[x≠y]*[y≠z]*λ[x]*λ[y]*λ[z]","ℝ","1"),
	Case("TermPointNestedOnly","∫dx ∫dy [0≤x]*[x≤1]*[0≤y]*[y≤1]*[x=y]*λ[x]*λ[y]","ℝ","0"),
	Case("TermPointNestedValue","∫dx ∫dy [0≤x]*[x≤1]*[0≤y]*[y≤1]*[x≠y]*x*y*λ[x]*λ[y]","ℝ","1/4"),
	Case("TermPointNestedCases","∫dx ∫dy [0≤x]*[x≤1]*[0≤y]*[y≤1]*([x=y]*3+[x≠y]*2)*λ[x]*λ[y]","ℝ","2"),
	Case("TermPointExcludedSquare","∫dx [0≤x]*[x≤1]*[x^2≠a]*λ[x]","ℝ"),
	Case("MultipliedSquare","∫dx [0≤x]*[x≤1]*(a+x)^2*λ[x]","ℝ","a^2+a+1/3"),
	Case("MultipliedCube","∫dx [0≤x]*[x≤1]*(a+x)^3*λ[x]","ℝ","a^3+3/2·a^2+a+1/4"),
	Case("MultipliedProduct","∫dx [0≤x]*[x≤1]*(a+x)*(b+x)*λ[x]","ℝ","a·b+a·(1/2)+b·(1/2)+1/3"),
	Case("MultipliedFactor","∫dx [0≤x]*[x≤1]*a*(b+x)*λ[x]","ℝ","a·(b+1/2)"),
	Case("MultipliedSlope","∫dx [0≤x]*[x≤1]*(a*x+b)^2*λ[x]","ℝ","1/3·a^2+a·b+b^2"),
	Case("MultipliedBound","∫dx [0≤x]*[x≤a]*(x-a)^2*λ[x]","ℝ","[0≤a]·(1/3·a^3)"),
	Case("MultipliedCompeting","∫dx [0≤x]*[x≤1]*[x≤b]*(a+x)^2*λ[x]","ℝ","[b<1∧0≤b]·(1/3·b^3+a·b^2+b·a^2)+[1≤b]·(a^2+a+1/3)"),
	Case("MultipliedCondition","∫dx [0≤x]*[x≤1]*[0<c]*(a+x)^2*λ[x]","ℝ","[0<c]·(a^2+a+1/3)"),
	Case("MultipliedExcluded","∫dx [0≤x]*[x≤1]*[x≠b]*(a+x)^2*λ[x]","ℝ","a^2+a+1/3"),
	Case("MultipliedDomain","∫dx [0≤x]*[x≤1]*(a+x)^2*(1/a)*λ[x]","ℝ","guard(a≠0,a+1+a⁻¹·(1/3))"),
	Case("MultipliedTermDomain","∫dx [0≤x]*[x≤1]*(x+a)*(x+log(b))*λ[x]","ℝ","guard(0<b,a·log(b)+a·(1/2)+1/2·log(b)+1/3)"),
	Case("MultipliedSum","∫dx ([0≤x]*[x≤1]*(a+x)^2+[1≤x]*[x≤2]*3)*λ[x]","ℝ","a^2+a+10/3"),
	Case("MultipliedHalfLine","∫dx [0≤x]*e^(-x)*(a+x)^2*λ[x]","ℝ","a^2+2·a+2"),
	Case("MultipliedExponentials","∫dx [0≤x]*(1-e^(-2*x))*e^(-x)*λ[x]","ℝ","2/3"),
	Case("MultipliedNested","∫dx ∫dy [0≤x]*e^(-x)*[0≤y]*e^(-y)*[x+y≤a]*λ[x]*λ[y]","ℝ","[0≤a]·(-a·exp(-a)-exp(-a)+1)"),
	Case("MultipliedNestedRates","∫dx ∫dy [0≤x]*e^(-x)*[0≤y]*e^(-2*y)*[y≤x]*λ[x]*λ[y]","ℝ","1/3"),
	Case("MultipliedKept","∫dx [0≤x]*[x≤1]*(a+x)^2*sin(x)*λ[x]","ℝ","∫dx ([0≤x∧x≤1]·((a+x)^2·sin(x)))·λ[x]"),
	Case("MultipliedOuter","∫dx ∫dy [0≤x]*[x≤1]*[0≤y]*[y≤1]*(x+y)^2*λ[x]*λ[y]","ℝ","7/6"),
	Case("OpenedMaximum","∫dx ∫dy [0≤x]*[x≤1]*[0≤y]*[y≤1]*([x≤y]*y+[y<x]*x)*λ[x]*λ[y]","ℝ","2/3"),
	Case("OpenedDistance","∫dx ∫dy [0≤x]*[x≤1]*[0≤y]*[y≤1]*([x≤y]*(y-x)+[y<x]*(x-y))*λ[x]*λ[y]","ℝ","1/3"),
	Case("OpenedGaussian","∫dx ∫dy e^(-x^2/2)*e^(-(y-x)^2/2)*λ[x]*λ[y]","ℝ","2·π"),
	Case("OpenedGaussianMoment","∫dx ∫dy e^(-x^2/2)*e^(-(y-x)^2/2)*y^2*λ[x]*λ[y]","ℝ","4·π"),
	Case("OpenedExponential","∫dx ∫dy [0≤x]*[x≤1]*[0≤y]*[y≤1]*e^(x+y)*λ[x]*λ[y]","ℝ","(e-1)^2"),
	Case("OpenedRates","∫dx ∫dy [0≤x]*e^(-x)*[0≤y]*e^(-y)*(x-y)^2*λ[x]*λ[y]","ℝ","2"),
	Case("OpenedCube","∫dx ∫dy ∫dz [0≤x]*[x≤1]*[0≤y]*[y≤1]*[0≤z]*[z≤1]*(x+y+z)^2*λ[x]*λ[y]*λ[z]","ℝ","5/2"),
	Case("OpenedSimplex","∫dx ∫dy ∫dz [0≤x]*[0≤y]*[0≤z]*[x+y+z≤1]*λ[x]*λ[y]*λ[z]","ℝ","1/6"),
	Case("OpenedFunction","λ(t:ℝ).∫dx [0≤x]*[x≤1]*(x+t)^2*λ[x]","ℝ→ℝ","λ(t:ℝ). t^2+t+1/3"),
	Case("OpenedInner","∫dx ∫dy [0≤x]*[x≤1]*[0≤y]*[y≤1]*e^(-x*y)*λ[x]*λ[y]","ℝ","∫dx ([0≤x∧x≤1]·([x≠0]·(-x⁻¹·exp(-x)+x⁻¹)+[x=0]))·λ[x]"),
	Case("OpenedSlope","∫dx ∫dy [0≤x]*[x≤1]*[0≤y]*[y≤1]*[x*y≤1/2]*λ[x]*λ[y]","ℝ","1/2·log(2)+1/2"),
	Case("OpenedSlopeAway","∫dx ∫dy [1≤x]*[x≤2]*[1≤y]*[y≤2]*[x*y≤2]*λ[x]*λ[y]","ℝ","2·log(2)-1"),
	Case("OpenedSlopeMoment","∫dx ∫dy [0≤x]*[x≤1]*[0≤y]*[y≤1]*[x*y≤1/3]*x*λ[x]*λ[y]","ℝ","5/18"),
	Case("OpenedSlopeTerm","∫dx ∫dy [0≤x]*[x≤1]*[0≤y]*[y≤1]*[x*y≤t]*λ[x]*λ[y]","ℝ","[t<1∧0≤t]·t+[t<1]·([0≤t]·(guard(0<t∨t=0,[t≠0]·(-t·log(abs(t))))))+[1≤t]"),
	Case("OpenedSlopeRatio","∫dx ∫dy [0≤x]*[x≤1]*[0<y]*[y≤1]*[x/y≤1/2]*λ[x]*λ[y]","ℝ","1/4"),
	Case("OpenedKept","∫dx ∫dy [0≤x]*[x≤1]*[0≤y]*[y≤1]*[x*y^2≤1/2]*λ[x]*λ[y]","ℝ","∫dx (∫dy [0≤x∧(x≤1∧(0≤y∧(y≤1∧x·y^2≤1/2)))]·λ[y])·λ[x]"),
	Case("OpenedDirect","∫dx ∫dy [0≤x]*[x≤1]*[x≤y]*[y≤2*x]*λ[x]*λ[y]","ℝ","1/2"),
	Case("PieceCasesDomain","∫dx [0≤x]*[x≤1]*([x≤a]*x*(1/c)+[a<x]*x^2)*λ[x]","ℝ","[0≤a∧a<1]·(-1/3·a^3+1/3)+[a<1]·([0≤a]·(guard(c≠0,c⁻¹·(1/2)·a^2)))+[1≤a]·(guard(c≠0,c⁻¹·(1/2)))+[a<0]·(1/3)"),
	Case("Solved","∫dx [0≤x]*[2*x≤a]*λ[x]","ℝ","[0≤a]·(a·(1/2))"),
	Case("SolvedStrict","∫dx [0<x]*[2*x<a]*λ[x]","ℝ","[0<a]·(a·(1/2))"),
	Case("SolvedOffset","∫dx [0≤x]*[x+1≤a]*λ[x]","ℝ","[1≤a]·(a-1)"),
	Case("SolvedNegative","∫dy [0≤y]*[0≤x-y]*λ[y]","ℝ","[0≤x]·x"),
	Case("SolvedNegativeLeft","∫dx [1-x≤a]*[x≤1]*λ[x]","ℝ","[0≤a]·a"),
	Case("SolvedRight","∫dx [a≤2*x+1]*[x≤1]*x*λ[x]","ℝ","[a≤3]·(-(a·(1/4)-1/4)·(a·(1/2)-1/2)+1/2)"),
	Case("SolvedRightNegative","∫dx [0≤x]*[a≤3-2*x]*x*λ[x]","ℝ","[a≤3]·((-a·(1/2)+3/2)·(-a·(1/4)+3/4))"),
	Case("SolvedTerms","∫dx [0≤x]*[3*x-a≤b+1]*x*λ[x]","ℝ","[-1/3≤a·(1/3)+b·(1/3)]·((a·(1/6)+b·(1/6)+1/6)·(a·(1/3)+b·(1/3)+1/3))"),
	Case("SolvedHalf","∫dx [x/2+b≤a]*[0≤x]*exp(x)*λ[x]","ℝ","[0≤-2·b+2·a]·(exp(-2·b+2·a)-1)"),
	Case("SolvedDomain","∫dx [0≤x]*[2*x≤a]*(1/c)*λ[x]","ℝ","[0≤a]·(guard(c≠0,a·c⁻¹·(1/2)))"),
	Case("SolvedCompeting","∫dx [0≤x]*[x≤1]*[2*x≤a]*λ[x]","ℝ","[a<2∧0≤a]·(a·(1/2))+[2≤a]"),
	Case("SolvedConvolution","∫dy [0≤y]*[y≤1]*[0≤x-y]*[x-y≤1]*λ[y]","ℝ","[x<1∧0≤x]·x+[1≤x]·([1<x∧x≤2]·(-x+2)+[x≤1])"),
	Case("SolvedFunction","λ(t:ℝ).∫dx [0≤x]*[2*x≤t]*λ[x]","ℝ→ℝ","λ(t:ℝ). [0≤t]·(t·(1/2))"),
	Case("SolvedFunctionSum","λ(t:ℝ).∫dx [0≤x]*[2*x+t+3*x≤1]*λ[x]","ℝ→ℝ","λ(t:ℝ). [t≤1]·(-t·(1/5)+1/5)"),
	Case("SolvedNested","∫dx ∫dy [0≤x]*[x≤1]*[0≤y]*[y≤1]*[x+y≤1]*λ[x]*λ[y]","ℝ","1/2"),
	Case("SolvedNestedSum","∫dy [0≤y]*[y≤1]*λ[y]*∫dx [0≤x]*[x+y+x≤1]*λ[x]","ℝ","1/4"),
	Case("SolvedBothSides","∫dx [0≤x]*[x≤1]*[x+a≤2*x+b]*λ[x]","ℝ","[0<a-b∧a-b≤1]·(-a+b+1)+[a-b≤0]"),
	Case("SolvedBothUpper","∫dx [0≤x]*[x≤1]*[3*x+a≤2*x+b]*λ[x]","ℝ","[-a+b<1∧0≤-a+b]·(-a+b)+[1≤-a+b]"),
	Case("SolvedBothAxis","∫dx [0≤x]*[x≤1]*[x≤2*x+b]*λ[x]","ℝ","[b<0∧-1≤b]·(b+1)+[0≤b]"),
	Case("SolvedBothStrict","∫dx [0≤x]*[x≤1]*[2*x+a<x/2+b]*λ[x]","ℝ","[-a·(2/3)+b·(2/3)≤1∧0<-a·(2/3)+b·(2/3)]·(-a·(2/3)+b·(2/3))+[1<-a·(2/3)+b·(2/3)]"),
	Case("SolvedBothNegative","∫dx [0≤x]*[x≤1]*[a-x≤b-3*x]*λ[x]","ℝ","[-a·(1/2)+b·(1/2)<1∧0≤-a·(1/2)+b·(1/2)]·(-a·(1/2)+b·(1/2))+[1≤-a·(1/2)+b·(1/2)]"),
	Case("SolvedBothValue","∫dx [0≤x]*[x+a≤2*x]*e^(-x)*λ[x]","ℝ","[0<a]·exp(-a)+[a≤0]"),
	Case("SolvedBothMoment","∫dx [0≤x]*[x≤1]*[x+a≤2*x+b]*x*λ[x]","ℝ","[0<a-b∧a-b≤1]·(-(a-b)·(a·(1/2)-b·(1/2))+1/2)+[a-b≤0]·(1/2)"),
	Case("SolvedBothTwo","∫dx [x+a≤2*x]*[3*x≤x+b]*λ[x]","ℝ","[a≤b·(1/2)]·(-a+b·(1/2))"),
	Case("SolvedBothChain","∫dx [0≤x]*[x≤1]*[x+a<2*x+b]*[2*x+b≤3*x+c]*λ[x]","ℝ","[0≤a-b∧a-b<1]·([a-b<b-c∧b-c≤1]·(-b+c+1)+[b-c≤a-b]·(-a+b+1))+[a-b<0]·([0<b-c∧b-c≤1]·(-b+c+1)+[b-c≤0])"),
	Case("SolvedBothDomain","∫dx [0≤x]*[x≤1]*[x≤2*x+b]*(1/c)*λ[x]","ℝ","[b<0]·([-1≤b]·(guard(c≠0,(b+1)·c⁻¹)))+[0≤b]·(guard(c≠0,c⁻¹))"),
	Case("SolvedBothDomainUpper","∫dx [0≤x]*[x≤1]*[3*x+a≤2*x+b]*(1/c)*λ[x]","ℝ","[-a+b<1]·([0≤-a+b]·(guard(c≠0,(-a+b)·c⁻¹)))+[1≤-a+b]·(guard(c≠0,c⁻¹))"),
	Case("SolvedBothPartial","∫dx [0≤x]*[x≤1]*[x+log(a)≤2*x]*λ[x]","ℝ","guard(0<a,[1<a∧log(a)≤1]·(-log(a)+1)+[a≤1])"),
	Case("SolvedBothFunction","λ(t:ℝ).∫dx [0≤x]*[x≤1]*[x+t≤3*x]*λ[x]","ℝ→ℝ","λ(t:ℝ). [0<t∧t≤2]·(-t·(1/2)+1)+[t≤0]"),
	Case("SolvedBothNested","∫dx ∫dy [0≤x]*[x≤1]*[0≤y]*[y≤1]*[2*x+y≤x+2*y]*λ[x]*λ[y]","ℝ","1/2"),
	Case("SolvedBothNestedValue","∫dx ∫dy [0≤x]*[x≤1]*[0≤y]*[y≤1]*[2*x+y≤x+2*y]*x*y*λ[x]*λ[y]","ℝ","1/8"),
	Case("SolvedBothEqual","∫dx [0≤x]*[x≤1]*[x+a≤x+b]*λ[x]","ℝ","[a≤b]"),
	Case("SolvedSlope","∫dx [0≤x]*[x≤1]*[a*x≤1]*λ[x]","ℝ","[0<a]·([1<a]·a⁻¹+[a≤1])+[a=0]+[a<0]"),
	Case("SolvedSlopeTerm","∫dx [0≤x]*[x≤1]*[a*x≤c]*λ[x]","ℝ","[0<a]·([c<a∧0≤c]·(c·a⁻¹)+[a≤c])+[a<0]·([c<0∧a≤c]·(1-c·a⁻¹)+[0≤c])+[a=0∧0≤c]"),
	Case("SolvedSlopeOffset","∫dx [0≤x]*[x≤1]*[a*x+b≤c]*λ[x]","ℝ","[0<a]·([-b+c<a∧0≤-b+c]·((-b+c)·a⁻¹)+[a≤-b+c])+[a<0]·([-b+c<0∧a≤-b+c]·(1-(-b+c)·a⁻¹)+[0≤-b+c])+[a=0∧b≤c]"),
	Case("SolvedSlopeFactor","∫dx [0≤x]*[x≤1]*[a*(x+b)≤1]*λ[x]","ℝ","[0<a]·([-a·b+1<a∧a·b≤1]·((-a·b+1)·a⁻¹)+[a≤-a·b+1])+[a<0]·([1<a·b∧a≤-a·b+1]·(1-(-a·b+1)·a⁻¹)+[a·b≤1])+[a=0]"),
	Case("SolvedSlopeRight","∫dx [0≤x]*[x≤1]*[1≤a*x]*λ[x]","ℝ","[1≤a]·(1-a⁻¹)"),
	Case("SolvedSlopeStrict","∫dx [0≤x]*[x≤1]*[x*a<1]*λ[x]","ℝ","[0<a]·([1≤a]·a⁻¹+[a<1])+[a=0]+[a<0]"),
	Case("SolvedSlopeNegative","∫dx [0≤x]*[x≤1]*[-a*x≤1]*λ[x]","ℝ","[a<0]·([a<-1]·-a⁻¹+[-1≤a])+[a=0]+[0<a]"),
	Case("SolvedSlopeSum","∫dx [0≤x]*[x≤1]*[a*x-x≤1]*λ[x]","ℝ","[1<a]·([2<a]·(a-1)⁻¹+[a≤2])+[a=1]+[a<1]"),
	Case("SolvedSlopeScaled","∫dx [0≤x]*[x≤1]*[2*a*x≤1]*λ[x]","ℝ","[0<a]·([1/2<a]·(a⁻¹·(1/2))+[a≤1/2])+[a=0]+[a<0]"),
	Case("SolvedSlopeSquared","∫dx [0≤x]*[x≤1]*[a^2*x≤1]*λ[x]","ℝ","[a≠0]·([a<-1∨1<a]·(a^2)⁻¹+[-1≤a∧a≤1])+[a=0]"),
	Case("SolvedSlopePositive","∫dx [0≤x]*[x≤1]*[e^a*x≤1]*λ[x]","ℝ","[0<a]·exp(-a)+[a≤0]"),
	Case("SolvedSlopeRate","∫dx [0≤x]*[a*x≤1]*e^(-x)*λ[x]","ℝ","[0<a]·(-exp(-a⁻¹)+1)+[a=0]+[a<0]"),
	Case("SolvedSlopeMoment","∫dx [0≤x]*[x≤1]*[a*x≤1]*x*λ[x]","ℝ","[0<a]·([1<a]·((a^2)⁻¹·(1/2))+[a≤1]·(1/2))+[a=0]·(1/2)+[a<0]·(1/2)"),
	Case("SolvedSlopePartial","∫dx [0≤x]*[x≤1]*[log(a)*x≤1]*λ[x]","ℝ","guard(0<a,(guard(0<a,[1<a]·([1<log(a)]·log(a)⁻¹+[log(a)≤1])))+(guard(0<a,[a<1]))+(guard(0<a,[a=1])))"),
	Case("SolvedSlopeFunction","λ(t:ℝ).∫dx [0≤x]*[x≤1]*[t*x≤1]*λ[x]","ℝ→ℝ","λ(t:ℝ). [0<t]·([1<t]·t⁻¹+[t≤1])+[t=0]+[t<0]"),
	Case("SolvedSlopeBoth","∫dx [0≤x]*[x≤1]*[x≤a*x+1]*λ[x]","ℝ"),
	Case("SolvedSlopeProduct","∫dx [0≤x]*[x≤1]*[a*b*x≤1]*λ[x]","ℝ","[0<a·b]·([a⁻¹·b⁻¹<1∧0≤a⁻¹·b⁻¹]·(a⁻¹·b⁻¹)+[1≤a⁻¹·b⁻¹])+[a·b<0]·([0<a⁻¹·b⁻¹∧a⁻¹·b⁻¹≤1]·(1-a⁻¹·b⁻¹)+[a⁻¹·b⁻¹≤0])+[a=0∨b=0]"),
	Case("SolvedSlopeDomain","∫dx [0≤x]*[x≤1]*[a*x≤1]*(1/c)*λ[x]","ℝ","(guard(a≠0∨c≠0,[a=0]·c⁻¹))+[0<a]·([a⁻¹<1]·([0≤a⁻¹]·(guard(c≠0∧a≠0,a⁻¹·c⁻¹)))+[1≤a⁻¹]·(guard(c≠0,c⁻¹)))+[a<0]·(guard(c≠0,c⁻¹))"),
	Case("SolvedSlopeCurved","∫dx [0≤x]*[x≤1]*[a*x^2≤1]*λ[x]","ℝ"),
	Case("SolvedSquare","∫dx [0≤x]*[x≤1]*[x^2≤a]*λ[x]","ℝ","[0≤a]·([a<1]·sqrt(a)+[1≤a])"),
	Case("SolvedSquareLine","∫dx [x^2≤a]*λ[x]","ℝ","[0≤a]·(2·sqrt(a))"),
	Case("SolvedSquareStrict","∫dx [0≤x]*[x≤1]*[x^2<a]*λ[x]","ℝ","[0<a]·([a≤1]·sqrt(a)+[1<a])"),
	Case("SolvedSquareOffset","∫dx [0≤x]*[x≤1]*[x^2+b≤a]*λ[x]","ℝ","[0≤-b+a]·([-b+a<1]·sqrt(-b+a)+[1≤-b+a])"),
	Case("SolvedSquareShifted","∫dx [(x-m)^2≤a]*λ[x]","ℝ","[0≤a]·(2·sqrt(a))"),
	Case("SolvedSquareLinear","∫dx [0≤x]*[x≤1]*[x^2-x≤a]*λ[x]","ℝ","[-1/4≤a]·([a<0]·(2·sqrt(a+1/4))+[0≤a])"),
	Case("SolvedSquareScaled","∫dx [0≤x]*[x≤1]*[2*x^2≤a]*λ[x]","ℝ","[0≤a]·([a<2]·sqrt(a·(1/2))+[2≤a])"),
	Case("SolvedSquareGeneral","∫dx [3*x^2-2*x+1≤a]*λ[x]","ℝ","[2/3≤a]·(2·sqrt(a·(1/3)-2/9))"),
	Case("SolvedSquareSlope","∫dx [(2*x+1)^2≤a]*λ[x]","ℝ","[0≤a]·(2·sqrt(a·(1/4)))"),
	Case("SolvedSquareRight","∫dx [0≤x]*[x≤1]*[a≤1-x^2]*λ[x]","ℝ","[a≤1]·([0<a]·sqrt(-a+1)+[a≤0])"),
	Case("SolvedSquareRightStrict","∫dx [0<a-x^2]*λ[x]","ℝ","[0<a]·(2·sqrt(a))"),
	Case("SolvedSquareMoment","∫dx [x^2≤a]*x^2*λ[x]","ℝ","[0≤a]·(a·(2/3)·sqrt(a))"),
	Case("SolvedSquareRate","∫dx [x^2≤a]*e^(-x)*λ[x]","ℝ","[0≤a]·(2·sinh(sqrt(a)))"),
	Case("SolvedSquareBound","∫dx [0≤x]*[x^2≤a]*[x≤b]*λ[x]","ℝ","[0≤a]·([b<sqrt(a)∧0≤b]·b+[sqrt(a)≤b]·sqrt(a))"),
	Case("SolvedSquareTwo","∫dx [x^2≤a]*[x^2≤b]*λ[x]","ℝ","[0≤a∧0≤b]·([b<a∧-sqrt(b)≤sqrt(a)]·(2·sqrt(b))+[a≤b]·(2·sqrt(a)))"),
	Case("SolvedSquareDomain","∫dx [x^2≤a]*(1/c)*λ[x]","ℝ","[0≤a]·([-sqrt(a)≤sqrt(a)]·(guard(c≠0∧0≤a,2·c⁻¹·sqrt(a))))"),
	Case("SolvedSquareDomainWeight","∫dx [x^2≤a]*(1/c)*x^2*λ[x]","ℝ","[0≤a]·([-sqrt(a)≤sqrt(a)]·(guard(c≠0∧0≤a,a·c⁻¹·(2/3)·sqrt(a))))"),
	Case("SolvedSquareDomainRate","∫dx [x^2≤a]*e^(-x)*(1/c)*λ[x]","ℝ","[0≤a]·([-sqrt(a)≤sqrt(a)]·(guard(c≠0∧0≤a,2·c⁻¹·sinh(sqrt(a)))))"),
	Case("SolvedSquareDomainBounds","∫dx [0≤x]*[x≤1]*[x^2≤a]*(1/c)*x*λ[x]","ℝ","[0≤a]·([sqrt(a)<1]·([0≤sqrt(a)]·(guard(c≠0∧0≤a,a·c⁻¹·(1/2))))+[1≤sqrt(a)]·(guard(c≠0,c⁻¹·(1/2))))"),
	Case("SolvedSquareDomainRight","∫dx [0≤x]*[x≤1]*[a≤1-x^2]*sqrt(c)*x*λ[x]","ℝ","[a≤1]·([sqrt(-a+1)<1]·([0≤sqrt(-a+1)]·(guard(0≤c∧a≤1,(-a·(1/2)+1/2)·sqrt(c))))+[1≤sqrt(-a+1)]·(guard(0≤c,1/2·sqrt(c))))"),
	Case("SolvedSquarePartial","∫dx [x^2≤log(a)]*λ[x]","ℝ","guard(0<a,[1≤a]·(2·sqrt(log(a))))"),
	Case("SolvedSquareFunction","λ(t:ℝ).∫dx [x^2≤t]*λ[x]","ℝ→ℝ","λ(t:ℝ). [0≤t]·(2·sqrt(t))"),
	Case("SolvedSquareDisc","∫dx ∫dy [x^2+y^2≤1]*λ[x]*λ[y]","ℝ","∫dx ([-1≤x∧x≤1]·(2·sqrt(-x^2+1)))·λ[x]"),
	Case("SolvedSquareOutside","∫dx [0≤x]*[x≤1]*[a≤x^2]*λ[x]","ℝ","[0<a∧a≤1]·(-sqrt(a)+1)+[a≤0]"),
	Case("SolvedSquareOutsideLeft","∫dx [0≤x]*[x≤1]*[1-x^2≤a]*λ[x]","ℝ","[a<1∧0≤a]·(-sqrt(-a+1)+1)+[1≤a]"),
	Case("SolvedSquareOutsideDomain","∫dx [0≤x]*[x≤1]*[a≤x^2]*(1/c)*x*λ[x]","ℝ","[0<a]·([0<sqrt(a)]·([sqrt(a)≤1]·(guard(c≠0∧0≤a,(-a·(1/2)+1/2)·c⁻¹)))+[sqrt(a)≤0]·(guard(c≠0,c⁻¹·(1/2))))+[a≤0]·(guard(c≠0,c⁻¹·(1/2)))"),
	Case("SolvedSquareCubic","∫dx [0≤x]*[x≤1]*[x^3≤a]*λ[x]","ℝ"),
	Case("QuotientPoleTwo","∫dx [1≤x≤2]*(1/(x+1)+1/x)*λ[x]","ℝ","log(3)"),
	Case("QuotientPoleQuadratic","∫dx [1≤x≤2]*(1/(x^2+1))*λ[x]","ℝ","atan(2)-1/4·π"),
	Case("QuotientScale","∫dx [1≤x≤2]*c/x*λ[x]","ℝ","c·log(2)"),
	Case("QuotientScaleBounds","∫dx [a≤x≤b]*c/x*λ[x]","ℝ","[a≤b]·(guard(0<a∧b≠0∨b<0∧a≠0,c·(-log(abs(a))+log(abs(b)))))"),
	Case("QuotientScaleStrict","∫dx [a<x≤b]*c/x*λ[x]","ℝ","[a<b]·(guard(c=0∧0≤a∨(0<a∧b≠0∨b<0∧a≠0),[c≠0]·(c·(-log(abs(a))+log(abs(b))))))"),
	Case("QuotientScaleClosed","∫dx [1<x<2]*c/x*λ[x]","ℝ","c·log(2)"),
	Case("QuotientScaleFactors","∫dx [1≤x≤2]*c*(1/x+x)*d*λ[x]","ℝ","c·d·(log(2)+3/2)"),
	Case("QuotientScaleEdge","∫dx [0<x≤1]*c/x*λ[x]","ℝ","guard(c=0,[c≠0]·(-c·log(0)))"),
	Case("QuotientScaleAcross","∫dx [-1≤x≤1]*c/x*λ[x]","ℝ","undefined(ℝ)"),
	Case("QuotientScaleFunction","λ(t:ℝ).∫dx [1≤x]*[x≤t]*c/x*λ[x]","ℝ→ℝ","λ(t:ℝ). [1≤t]·(c·log(t))"),
	Case("QuotientScaleAbove","∫dx [1≤x]*c/x^2*λ[x]","ℝ","c"),
	Case("QuotientScaleAboveTerm","∫dx [a≤x]*c/x^2*λ[x]","ℝ","guard(0<a,c·a⁻¹)"),
	Case("QuotientScaleAboveStrict","∫dx [a<x]*c/x^2*λ[x]","ℝ","guard(0<a∨c=0∧0≤a,[c≠0]·(c·a⁻¹))"),
	Case("QuotientScaleAboveClosed","∫dx [1<x]*(c+1)/x^2*λ[x]","ℝ","c+1"),
	Case("QuotientScaleBelow","∫dx [x≤b]*c/x^2*λ[x]","ℝ","guard(b<0,-c·b⁻¹)"),
	Case("QuotientScaleBelowStrict","∫dx [x<b]*c/x^2*λ[x]","ℝ","guard(b<0∨c=0∧b=0,[c≠0]·(-c·b⁻¹))"),
	Case("QuotientScaleBelowClosed","∫dx [x<-1]*c/x^3*λ[x]","ℝ","-c·(1/2)"),
	Case("QuotientScaleDomain","∫dx [1≤x≤2]*(1/x)/(b-a)*λ[x]","ℝ","guard(b≠a,(b-a)⁻¹·log(2))"),
	Case("QuotientScaleUniform","∫dx [a≤x≤b]*(1/x)/log(b/a)*λ[x]","ℝ","[a≤b]·(guard(b≠a∧(0<a∧0<b)∨b≠a∧(b<0∧a<0),(-log(abs(a))+log(abs(b)))·log(b·a⁻¹)⁻¹))"),
	Case("QuotientScaleDomainFirst","∫dx [a≤x≤b]*(1/sqrt(c))*((x+1)/x^2)*λ[x]","ℝ","[a≤b]·(guard(0<c∧(0<a∧b≠0)∨0<c∧(b<0∧a≠0),(-log(abs(a))+log(abs(b))-b⁻¹+a⁻¹)·sqrt(c)⁻¹))"),
	Case("QuotientScaleDomainAbove","∫dx [a≤x]*(1/x^2)/sqrt(c)*λ[x]","ℝ","guard(0<c∧0<a,a⁻¹·sqrt(c)⁻¹)"),
	Case("QuotientScaleDomainBelow","∫dx [x<b]*(1/x^2)/(d-c)*λ[x]","ℝ","guard(d≠c∧b<0,-b⁻¹·(d-c)⁻¹)"),
	Case("QuotientScaleDomainNested","λ(t:ℝ).∫dx [1≤x]*[x≤t]*(1/x)/(b-a)*λ[x]","ℝ→ℝ","λ(t:ℝ). [1≤t]·(guard(b≠a∧t≠0,(b-a)⁻¹·log(abs(t))))"),
	Case("QuotientScaleSum","∫dx [1≤x≤2]*(c/x+x)*λ[x]","ℝ","c·log(2)+3/2"),
	Case("QuotientScaleDiverges","∫dx [1≤x]*c/x*λ[x]","ℝ"),
	Case("QuotientExponential","∫dx [1≤x≤2]*(1/x)*exp(x)*λ[x]","ℝ"),
	Case("SymbolicIntervalThreeBounds","∫dx [a≤x]*[x≤b]*[x≤c]*λ[x]","ℝ","[a≤b]·([c<b∧a≤c]·(-a+c)+[b≤c]·(-a+b))"),
	Case("SymbolicIntervalUnbounded","∫dx [a≤x]*λ[x]","ℝ"),
	Case("SymbolicIntervalSine","∫dx [a≤x≤b]*sin(x)*λ[x]","ℝ","[a≤b]·(cos(a)-cos(b))"),
	Case("WeightedAffineChart","Λx. ∫dy [0≤y≤1]*y*λ[y]*δ(2*y+1)[x]","Distribution(ℝ)","Λ(y:ℝ). ([1≤y∧y≤3]·(y·(1/4)-1/4))·λ[y]"),
	Case("WeightedAffineReflection","Λx. ∫dy [0≤y≤1]*2*y*λ[y]*δ(1-y)[x]","Distribution(ℝ)","Λ(y:ℝ). ([y≤1∧0≤y]·(-2·y+2))·λ[y]"),
	Case("WeightedAffineMixture","Λx. ∫dy (1/2*δ(0)[y]+1/2*[0≤y≤1]*λ[y])*δ(y+1)[x]","Distribution(ℝ)","Λ(x:ℝ). 1/2·δ(1)[x]+([1≤x∧x≤2]·(1/2))·λ[x]"),
	Case("WeightedAffineGaussian","Λx. ∫dy exp(-y^2/2)/sqrt(2*π)*λ[y]*δ(3*y+1)[x]","Distribution(ℝ)","Λ(y:ℝ). (sqrt(2·π)⁻¹·(1/3)·exp(-1/2·(y·(1/3)-1/3)^2))·λ[y]"),
	Case("WeightedAffineExponential","Λx. ∫dy exp(-y)*[0≤y]*λ[y]*δ(y/2)[x]","Distribution(ℝ)","Λ(y:ℝ). ([0≤y]·(2·exp(-2·y)))·λ[y]"),
	Case("WeightedAffineRows","integralD(λ(y:ℝ). scaleD(y^2+1, δ(1-y)))","Distribution(ℝ)","Λ(y:ℝ). ((-y+1)^2+1)·λ[y]"),
	Case("WeightedAffineBindRows","bindD(Λ(y:ℝ). λ[y], λ(y:ℝ). scaleD(y^2+1, δ(1-y)))","Distribution(ℝ)","Λ(y:ℝ). ((-y+1)^2+1)·λ[y]"),
	Case("WeightedAffineMean","∫dx (∫dy [0≤y≤1]*λ[y]*δ(2*y+1)[x])*x","ℝ","2"),
	Case("WeightedAffineMoment","∫dx (∫dy [0≤y≤1]*2*y*λ[y]*δ(3-y)[x])*x^2","ℝ","11/2"),
	Case("WeightedAffinePartialWeight","Λx. ∫dy (1/y)*λ[y]*δ(2*y)[x]","Distribution(ℝ)"),
	Case("Puncture","Λ(x:ℝ).[x≠0]*λ[x]","Distribution(ℝ)"),
	Case("WeightedDirac","Λ(x:ℝ).x*δ(2)[x]","Distribution(ℝ)","Λ(x:ℝ). 2·δ(2)[x]"),
	Case("MixtureExpectation","∫dx (1/2*δ(0)[x]+1/2*δ(1)[x])*x","ℝ","1/2"),
	Case("MixtureEvent","∫dx (1/2*δ(0)[x]+1/2*δ(1)[x])*[x=1]","ℝ","1/2"),
	Case("MixtureSymbolicMean","λ(p:ℝ). ∫dx (p*δ(1)[x]+(1-p)*δ(0)[x])*x","ℝ→ℝ","λ(p:ℝ). p"),
	Case("MixtureWeightedAtoms","Λx. (1/3*δ(1)[x]+2/3*δ(2)[x])*x","Distribution(ℝ)"),
	Case("MixtureAtomBind","Λx. ∫dy δ(0)[y]*δ(y+1)[x]","Distribution(ℝ)","δ((1:ℝ))"),
	Case("MixtureBind","Λx. ∫dy (1/2*δ(0)[y]+1/2*δ(1)[y])*δ(y+1)[x]","Distribution(ℝ)","Λ(x:ℝ). 1/2·δ(1)[x]+1/2·δ(2)[x]"),
	Case("MixtureBranch","Λr. ∫dx (1/2*δ(0)[x]+1/2*δ(1)[x])*(if x=1 then δ(10)[r] else δ(20)[r])","Distribution(ℝ)","Λ(x:ℝ). 1/2·δ(20)[x]+1/2·δ(10)[x]"),
	Case("MixtureBindDensityOff","densityAtD(Λx. ∫dy (1/2*δ(0)[y]+1/2*δ(1)[y])*δ(y+1)[x],3)","ℝ","0"),
	Case("MixtureBindDensityAtom","densityAtD(Λx. ∫dy (1/2*δ(0)[y]+1/2*δ(1)[y])*δ(y+1)[x],2)","ℝ","undefined(ℝ)"),
	Case("MixtureTwoSources","∫dx x*(∫dy ∫dz (1/2*δ(0)[y]+1/2*δ(1)[y])*(1/2*δ(0)[z]+1/2*δ(1)[z])*δ(y+z)[x])","ℝ","1"),
	Case("MixtureProductExpectation","∫dx ∫dy (1/2*δ(0)[x]+1/2*δ(1)[x])*(1/3*δ(1)[y]+2/3*δ(2)[y])*x*y","ℝ","5/6"),
	Case("MixtureDependentKernel","∫dx ∫dy (1/2*δ(0)[x]+1/2*δ(1)[x])*δ(x+1)[y]*y","ℝ","3/2"),
	Case("MixtureNestedKernel","∫dx (1/2*δ(0)[x]+1/2*δ(1)[x])*∫dy (1/2*δ(x)[y]+1/2*δ(x+1)[y])*y","ℝ","1"),
	Case("MixtureHigherAtoms","bindD(addD(δ(λ(n:ℕ).n),δ(λ(n:ℕ).n+1)),λ(f:ℕ→ℕ).δ(f(1)))","Distribution(ℕ)","Λ(x:ℕ). δ(1)[x]+δ(2)[x]"),
	Case("MixtureZeroSource","massD(bindD(zeroD(ℝ),λ(y:ℝ). δ(y+1)))","ℝ","0"),
	Case("MixturePartialAtom","∫dx (1/2*δ(0)[x]+1/2*δ(1/0)[x])*x","ℝ","undefined(ℝ)"),
	Case("MixturePartialWeight","∫dx (δ(0)[x]+δ(1)[x])*(1/x)","ℝ","undefined(ℝ)"),
	Case("MixtureMissingKernel","bindD(δ((1:ℝ)),undefined(ℝ→Distribution(ℝ)))","Distribution(ℝ)","undefined(Distribution(ℝ))"),
	Case("MixtureMissingSummand","densityAtD(addD(undefined(Distribution(ℝ)),lebesgueD()),1)","ℝ","undefined(ℝ)"),
	Case("MixtureChartSummand","λ(d:Distribution(ℝ)). bindD(addD(d,δ((0:ℝ))),λ(y:ℝ). δ(y+1))","Distribution(ℝ)→Distribution(ℝ)"),
	Case("MixtureScaledChart","bindD(scaleD(2,lebesgueD()),λ(y:ℝ). δ(y+1))","Distribution(ℝ)"),
	Case("MixtureMaskedChart","Λx. ∫dy (1/2*δ(0)[y]+[0≤y]*[y≤1]*λ[y])*δ(y+1)[x]","Distribution(ℝ)","Λ(x:ℝ). 1/2·δ(1)[x]+[1≤x∧x≤2]·λ[x]"),
	Case("MixtureMaskedChartMass","∫dx ∫dy (1/2*δ(0)[y]+1/2*[0≤y]*[y≤1]*λ[y])*δ(y+1)[x]","ℝ","1"),
	Case("MixtureStrictSummand","addD(lebesgueD(),undefined(Distribution(ℝ)))","Distribution(ℝ)","undefined(Distribution(ℝ))"),
	Case("MixtureStrictScale","scaleD(2,undefined(Distribution(ℝ)))","Distribution(ℝ)","undefined(Distribution(ℝ))"),
	Case("MixtureStrictWeight","weightD(λ(x:ℝ). x,undefined(Distribution(ℝ)))","Distribution(ℝ)","undefined(Distribution(ℝ))"),
	Case("MixtureStrictSource","bindD(undefined(Distribution(ℝ)),λ(y:ℝ). δ(y+1))","Distribution(ℝ)","undefined(Distribution(ℝ))"),
	Case("MixtureStrictHigherSource","bindD(undefined(Distribution(ℕ)),λ(n:ℕ). δ(λ(m:ℕ).n))","Distribution(ℕ→ℕ)","undefined(Distribution(ℕ→ℕ))"),
	Case("MixtureStrictQuery","λ(d:Distribution(ℝ)). densityAtD(d,undefined(ℝ))","Distribution(ℝ)→ℝ","λ(d:Distribution(ℝ)). undefined(ℝ)"),
	Case("MixtureHigherZero","bindD(zeroD(ℕ),λ(n:ℕ). δ(λ(m:ℕ).n))","Distribution(ℕ→ℕ)","Λ(x:ℕ→ℕ). 0"),
	Case("MixtureHigherScale","bindD(scaleD(2,δ(3)),λ(n:ℕ). δ(λ(m:ℕ).n+1))","Distribution(ℕ→ℕ)","Λ(x:ℕ→ℕ). 2·δ(λ(m:ℕ). 4)[x]"),
	Case("MixtureNaturalWeight","weightD(λ(n:ℕ). (n:ℝ),addD(δ(1),δ(2)))","Distribution(ℕ)","Λ(x:ℕ). 1·δ(1)[x]+2·δ(2)[x]"),
	Case("MixtureScaledSum","bindD(scaleD(2,addD(δ((1:ℝ)),zeroD(ℝ))),λ(y:ℝ). δ(y+1))","Distribution(ℝ)"),
	Case("CountingMeasure","Λx. ∑_i δ(i)[x]","Distribution(ℝ)","Λ(x:ℝ). (∑(i:ℤ). δ((i:ℝ))[x])"),
	Case("CountingExplicit","sumD(λ(i:ℤ). δ((i:ℝ)))","Distribution(ℝ)","Λ(x:ℝ). (∑(i:ℤ). δ((i:ℝ))[x])"),
	Case("CountingMass","∫dx ∑_i δ(i)[x]","ℝ","undefined(ℝ)"),
	Case("SumUniform","Λx. ∑_i [0≤i]·[i≤3]·(1/4)·δ(i)[x]","Distribution(ℝ)"),
	Case("SumMean","∫dx (∑_i [0≤i]·[i≤3]·(1/4)·δ(i)[x])·x","ℝ","3/2"),
	Case("SumGeometricMass","∫dx (∑_i [0≤i]·(1/2)^(i+1)·δ(i)[x])","ℝ","1"),
	Case("SumGeometricMean","∫dx (∑_i [0≤i]·(1/2)^(i+1)·δ(i)[x])·x","ℝ","1"),
	Case("SumDieVariance","∫dx (∑_i [1≤i≤6]·(1/6)·δ(i)[x])·(x-7/2)^2","ℝ","35/12"),
	Case("SumIntegerAtoms","∫(x:ℤ). ∑_i δ(i)[x]·(1/2)^i·[0≤x]","ℝ","2"),
	Case("SumBind","Λx. ∫dy (∑_i [0≤i]·[i≤1]·(1/2)·δ(i)[y])·δ(y+1)[x]","Distribution(ℝ)"),
	Case("SumMissingWeight","weightD(undefined(ℝ→ℝ),sumD(λ(i:ℤ). δ((i:ℝ))))","Distribution(ℝ)","undefined(Distribution(ℝ))"),
	Case("NaturalCounting","Λx. ∑(n:ℕ). δ(n)[x]","Distribution(ℝ)","Λ(x:ℝ). (∑(n:ℕ). δ((n:ℝ))[x])"),
	Case("NaturalAtoms","sumD(λ(n:ℕ). δ(n))","Distribution(ℕ)","Λ(x:ℕ). (∑(n:ℕ). δ(n)[x])"),
	Case("NaturalCountingMass","∫dx ∑(n:ℕ). δ(n)[x]","ℝ","undefined(ℝ)"),
	Case("NaturalGeometricMass","∫dx (∑(n:ℕ). (1/2)^(n+1)·δ(n)[x])","ℝ","1"),
	Case("NaturalGeometricMean","∫dx (∑(n:ℕ). (1/3)·(2/3)^n·δ(n)[x])·x","ℝ","2"),
	Case("NaturalDieMean","∫dx (∑(n:ℕ). [n<6]·(1/6)·δ(n+1)[x])·x","ℝ","7/2"),
	Case("NaturalDieVariance","∫dx (∑(n:ℕ). [n<6]·(1/6)·δ(n+1)[x])·(x-7/2)^2","ℝ","35/12"),
	Case("NaturalBind","Λx. ∫dy (∑(n:ℕ). [n≤1]·(1/2)·δ(n)[y])·δ(y+1)[x]","Distribution(ℝ)"),
	Case("TwoMaskGraph","Λx. ∫dy [0≤y]*[y≤1]*λ[y]*δ(2*y+1)[x]","Distribution(ℝ)","Λ(y:ℝ). ([1≤y∧y≤3]·(1/2))·λ[y]"),
	Case("TwoMaskJoint","(λ[y]*[0≤y]*[y≤1]*δ(2*y)[x])//λ[x]","Distribution(ℝ)","([0≤x∧x≤2]·(1/2))·δ(x·(1/2))[y]"),
	Case("TwoSourceGraph","Λx. ∫dy ∫dz [0≤y]*[y≤1]*λ[y]*[0≤z]*[z≤1]*λ[z]*δ(y+z)[x]","Distribution(ℝ)"),
	Case("Mixture","Λ(x:ℝ).δ(0)[x]+[x≠0]*λ[x]","Distribution(ℝ)"),
	Case("Signed","Λ(x:ℝ).-δ(0)[x]","Distribution(ℝ)"),
	Case("Integral","∫(x:ℝ).x*δ(2)[x]","ℝ"),
	Case("DensityRecovery","([x≠0]*λ[x])//λ[x]","ℝ"),
	Case("DensityOne","λ[x]//λ[x]","ℝ","1"),
	Case("Capture","(λ(a:ℝ).Λ(x:ℝ).(a+x)*λ[x])(2)","Distribution(ℝ)"),
	Case("Shadow","λ(x:ℝ).Λ(x:ℝ).x*λ[x]","ℝ→Distribution(ℝ)"),
	Case("FormalIntegral","integralD(λ(x:ℝ).δ(x))","Distribution(ℝ)"),
	Case("RetryObservationSigned","massD(weightD(λ(x:ℝ).x-3,"~retry~"))","ℝ","-2"),
	Case("RetryObservationPartialOutside","massD(weightD(λ(x:ℝ).1/(x-1),"~retry~"))","ℝ","0"),
	Case("RetryObservationZeroVisit","massD(weightD(λ(x:ℝ).1/x,μ(d:Distribution(ℝ)).addD(addD(scaleD(0,δ(0)),scaleD(1/4,δ(2))),scaleD(1/2,d))))","ℝ","undefined(ℝ)"),
	Case("RetryObservationPartialInside","massD(weightD(λ(x:ℝ).1/x,"~retry~"))","ℝ","undefined(ℝ)"),
	Case("RetryObservationBind","massD(bindD("~retry~",λ(x:ℝ).scaleD(x+1,δ((1:ℕ)))))","ℝ","2"),
	Case("RetryObservationRealBind","massD(bindD("~retry~",λ(x:ℝ).scaleD(x-4,δ(x))))","ℝ","-3"),
	Case("RetryObservationMappedMoment","massD(weightD(λ(y:ℝ).y²,bindD("~retry~",λ(x:ℝ).δ(x+1))))","ℝ","5"),
	Case("RetryObservationMappedNatural","massD(weightD(λ(y:ℕ).(y:ℝ),bindD("~retry~",λ(x:ℝ).δ((3:ℕ)))))","ℝ","3"),
	Case("RetryObservationFreeProbe","λ(f:ℝ→ℝ).massD(weightD(f,"~retry~"))","(ℝ→ℝ)→ℝ","λ(f:ℝ→ℝ). 2·(f(0)·(1/4)+f(2)·(1/4))"),
	Case("RetryObservationMissingProbe","massD(weightD(undefined(ℝ→ℝ),"~retry~"))","ℝ","undefined(ℝ)"),
	Case("RetryObservationMissingKernel","massD(bindD("~retry~",undefined(ℝ→Distribution(ℝ))))","ℝ","undefined(ℝ)"),
	Case("RetryObservationContinuousOutput","massD(bindD("~retry~",λ(x:ℝ).Λy. [0≤y≤1]·λ[y]))","ℝ","1"),
	Case("InfiniteSeriesVarying","λ(x:ℝ).densityAtD(sumD(λ(i:ℤ).δ((i:ℝ))),x)","ℝ→ℝ","λ(x:{x:ℝ | x≠floor(x)}). (0:ℝ)"),
	Case("SeriesFibreNaturalCounting","λ(x:ℝ).densityAtD(sumD(λ(i:ℕ).δ((i:ℝ))),x)","ℝ→ℝ","λ(x:{x:ℝ | x≠floorN(x)}). (0:ℝ)"),
	Case("SeriesFibreIntegerHit","densityAtD(sumD(λ(i:ℤ).δ((i:ℝ))),2)","ℝ","undefined(ℝ)"),
	Case("SeriesFibreIntegerGap","densityAtD(sumD(λ(i:ℤ).δ((i:ℝ))),1/2)","ℝ","0"),
	Case("SeriesFibreNaturalHit","densityAtD(sumD(λ(i:ℕ).δ((i:ℝ))),2)","ℝ","undefined(ℝ)"),
	Case("SeriesFibreNaturalGap","densityAtD(sumD(λ(i:ℕ).δ((i:ℝ))),-1)","ℝ","0"),
	Case("SeriesFibreNaturalRepeat","densityAtD(sumD(λ(i:ℕ).δ((0:ℝ))),0)","ℝ","undefined(ℝ)"),
	Case("SeriesFibreSigned","densityAtD(sumD(λ(i:ℤ).addD(δ((i:ℝ)),scaleD(-1,δ((i:ℝ))))),1)","ℝ","0"),
	Case("SeriesFibreLebesgue","densityAtD(sumD(λ(n:ℕ).scaleD((1/2)^(n+1),lebesgueD())),0)","ℝ","1"),
	Case("SeriesFibreParameter","λ(a:ℝ).λ(x:ℝ).densityAtD(sumD(λ(i:ℤ).δ(a+(i:ℝ))),x)","ℝ→ℝ→ℝ"),
	Case("SeriesFibreMissing","densityAtD(sumD(λ(i:ℤ).δ((i:ℝ))),undefined(ℝ))","ℝ","undefined(ℝ)"),
	Case("SeriesFibreMissingPoint","densityAtD(sumD(λ(i:ℕ).δ(undefined(ℝ))),2)","ℝ","undefined(ℝ)"),
	Case("SeriesFibreMissingRow","densityAtD(sumD(λ(i:ℕ).undefined(Distribution(ℝ))),2)","ℝ","undefined(ℝ)"),
	Case("RetryUnboundedMass","massD("~mixedLoop~")","ℝ","undefined(ℝ)"),
	Case("RetryUnboundedCancel","massD(weightD(λ(x:ℝ).x-1,"~mixedLoop~"))","ℝ","0"),
	Case("RetryUnboundedNegative","massD(weightD(λ(x:ℝ).x-3,"~mixedLoop~"))","ℝ","undefined(ℝ)"),
	Case("RetryUnboundedPartial","massD(weightD(λ(x:ℝ).x⁻¹,"~mixedLoop~"))","ℝ","undefined(ℝ)"),
	Case("RetryUnboundedPartialAway","massD(weightD(λ(x:ℝ).(x-1)⁻¹,"~mixedLoop~"))","ℝ","0"),
	Case("RetryUnboundedSupercritical","massD(weightD(λ(x:ℝ).x-1,μ(d:Distribution(ℝ)).addD(addD(δ(0),δ(2)),scaleD(3,d))))","ℝ","0"),
	Case("RetryUnboundedZeroWeightMissing","massD(weightD(λ(x:ℝ).x⁻¹,μ(d:Distribution(ℝ)).addD(addD(scaleD(0,δ(0)),scaleD(0,δ(2))),d)))","ℝ","undefined(ℝ)"),
	Case("RetryUnboundedZeroWeights","massD(μ(d:Distribution(ℝ)).addD(addD(scaleD(0,δ(0)),scaleD(0,δ(2))),d))","ℝ","0"),
	Case("RetryUnboundedBind","massD(bindD("~mixedLoop~",λ(x:ℝ).scaleD(x-1,δ((2:ℕ)))))","ℝ","0"),
	Case("RetryUnboundedRealBind","massD(weightD(λ(y:ℝ).y,bindD("~mixedLoop~",λ(x:ℝ).δ(x-1))))","ℝ","0"),
	Case("RetryUnboundedFreeProbe","λ(f:ℝ→ℝ).massD(weightD(f,"~mixedLoop~"))","(ℝ→ℝ)→ℝ","λ(f:{f:ℝ→ℝ | f(0)+f(2)=0}). (0:ℝ)"),
	Case("RetryUnboundedMissingProbe","massD(weightD(undefined(ℝ→ℝ),"~mixedLoop~"))","ℝ","undefined(ℝ)"),
	Case("LoopDensityCritical","λ(x:ℝ).densityAtD(μ(d:Distribution(ℝ)).addD(addD(δ(0),δ(2)),d),x)","ℝ→ℝ","λ(x:{x:ℝ | x≠0∧x≠2}). (0:ℝ)"),
	Case("LoopDensityZeroRatio","densityAtD(μ(d:Distribution(ℝ)).addD(addD(δ(0),δ(2)),scaleD(0,d)),2)","ℝ","undefined(ℝ)"),
	Case("LoopDensitySupercritical","densityAtD(μ(d:Distribution(ℝ)).addD(addD(δ(0),δ(2)),scaleD(3,d)),1)","ℝ","0"),
	Case("LoopDensitySupercriticalAt","densityAtD(μ(d:Distribution(ℝ)).addD(addD(δ(0),δ(2)),scaleD(3,d)),0)","ℝ","undefined(ℝ)"),
	Case("LoopDensityZeroWeight","densityAtD(μ(d:Distribution(ℝ)).addD(addD(scaleD(0,δ(0)),δ(2)),d),0)","ℝ","0"),
	Case("LoopDensityZeroWeightAt","densityAtD(μ(d:Distribution(ℝ)).addD(addD(scaleD(0,δ(0)),δ(2)),d),2)","ℝ","undefined(ℝ)"),
	Case("LoopDensityMissingSeed","densityAtD(μ(d:Distribution(ℝ)).addD(addD(δ(undefined(ℝ)),δ(2)),d),1)","ℝ","undefined(ℝ)"),
	Case("LoopDensityMissingQuery","densityAtD(μ(d:Distribution(ℝ)).addD(addD(δ(0),δ(2)),d),undefined(ℝ))","ℝ","undefined(ℝ)"),
	Case("LoopExistsCritical","defined(μ(d:Distribution(ℝ)).addD(addD(δ(0),δ(2)),d))","𝔹","true"),
	Case("LoopExistsSupercritical","defined(μ(d:Distribution(ℝ)).addD(addD(scaleD(0,δ(0)),δ(2)),scaleD(3,d)))","𝔹","true"),
	Case("LoopExistsContracting","defined("~retry~")","𝔹","true"),
	Case("LoopExistsHigher","defined(μ(d:Distribution(ℕ→ℕ)).addD(addD(δ(λ(n:ℕ).n),δ(λ(n:ℕ).n+1)),d))","𝔹","true"),
	Case("LoopExistsDistribution","defined(μ(d:Distribution(Distribution(ℝ))).addD(addD(δ(δ((0:ℝ))),δ(δ((2:ℝ)))),d))","𝔹","true"),
	Case("LoopExistsPartial","λ(x:ℝ).defined(μ(d:Distribution(ℝ)).addD(addD(δ(x⁻¹),δ(2)),d))","ℝ→𝔹","λ(x:ℝ). x≠0"),
	Case("LoopExistsMissing","defined(μ(d:Distribution(ℝ)).addD(addD(δ(undefined(ℝ)),δ(2)),d))","𝔹","false"),
	Case("InfiniteRetryFunction","μ(d:Distribution(ℕ→ℕ)).addD(δ(λ(n:ℕ).n),d)","Distribution(ℕ→ℕ)","Λ(x:ℕ→ℕ). (∑(i:ℤ). δ(λ(n:ℕ). n)[x])"),
	Case("InfiniteRetrySupercritical","μ(d:Distribution(ℝ)).addD(scaleD(3/4,δ(2)),scaleD(4,d))","Distribution(ℝ)","Λ(x:ℝ). (∑(i:ℤ). δ(2)[x])"),
	Case("InfiniteRetryMass","massD("~endless~")","ℝ","undefined(ℝ)"),
	Case("InfiniteRetryAt","densityAtD("~endless~",0)","ℝ","undefined(ℝ)"),
	Case("InfiniteRetryAway","densityAtD("~endless~",2)","ℝ","0"),
	Case("InfiniteRetryDensity","λ(x:ℝ).densityAtD("~endless~",x)","ℝ→ℝ","λ(x:{x:ℝ | x≠0}). (0:ℝ)"),
	Case("InfiniteRetryZeroProbe","massD(weightD(λ(x:ℝ).x,"~endless~"))","ℝ","0"),
	Case("InfiniteRetryNegativeProbe","massD(weightD(λ(x:ℝ).x-1,"~endless~"))","ℝ","undefined(ℝ)"),
	Case("InfiniteRetryMissing","μ(d:Distribution(ℝ)).addD(δ(undefined(ℝ)),d)","Distribution(ℝ)","undefined(Distribution(ℝ))"),
	Case("InfiniteRetryCaptured","λ(x:ℝ).μ(d:Distribution(ℝ)).addD(δ(x),d)","ℝ→Distribution(ℝ)","λ(x:ℝ). Λ(x1:ℝ). (∑(i:ℤ). δ(x)[x1])"),
	Case("InfiniteRetryDirectSeries","densityAtD(sumD(λ(i:ℤ).δ((0:ℝ))),1)","ℝ","0"),
	Case("WeightEmptyPartialBody","massD(weightD(λ(x:ℝ).undefined(ℝ),zeroD(ℝ)))","ℝ","0"),
	Case("WeightEmptyReciprocal","massD(weightD(λ(x:ℝ).1/x,zeroD(ℝ)))","ℝ","0"),
	Case("WeightEmptyMissing","massD(weightD(undefined(ℝ→ℝ),zeroD(ℝ)))","ℝ","undefined(ℝ)"),
	Case("WeightEmptyFunction","weightD(λ(k:ℕ→ℕ).undefined(ℝ),zeroD(ℕ→ℕ))","Distribution(ℕ→ℕ)","Λ(x:ℕ→ℕ). 0"),
	Case("WeightEmptyLoop","massD(weightD(λ(x:ℝ).undefined(ℝ),μ(d:Distribution(ℝ)).addD(d,d)))","ℝ","0"),
	Case("BareCompletedLebesgue","μ(d:Distribution(ℝ)).lebesgueD()","Distribution(ℝ)","Λ(x:ℝ). λ[x]"),
	Case("BareCompletedHole","densityAtD((μ(d:Distribution(ℝ)).Λx. [x≠0]·λ[x]),0)","ℝ","0"),
	Case("BareCompletedRegular","densityAtD((μ(d:Distribution(ℝ)).Λx. [x≠0]·λ[x]),2)","ℝ","1"),
	Case("BareCompletedSigned","massD((μ(d:Distribution(ℕ)).scaleD(-2,δ(3))))","ℝ","-2"),
	Case("BareCompletedNested","massD((μ(d:Distribution(Distribution(ℝ))).δ(Λx.[x≠0]·λ[x])))","ℝ","1"),
	Case("BareCompletedFunction","massD((μ(d:Distribution(ℕ→ℕ)).δ(λ(n:ℕ).n+1)))","ℝ","1"),
	Case("BareCompletedType","μ(d:Distribution(Type)).δ(Distribution(ℝ))","Distribution(Type)","δ(Distribution(ℝ))"),
	Case("BareCompletedSet","μ(d:Distribution(Set(ℝ))).δ({x:ℝ|x≠0})","Distribution(Set(ℝ))","δ({x:ℝ | x≠0})"),
	Case("BareCompletedSingular","densityAtD((μ(d:Distribution(ℝ)).addD(δ((0:ℝ)),lebesgueD())),0)","ℝ","undefined(ℝ)"),
	Case("BareCompletedOffAtom","densityAtD((μ(d:Distribution(ℝ)).addD(δ((0:ℝ)),lebesgueD())),1)","ℝ","1"),
	Case("BareCompletedMissing","defined((μ(d:Distribution(ℕ)).undefined(Distribution(ℕ))))","𝔹","false"),
	Case("BareCompletedGuard","λ(b:𝔹).defined((μ(d:Distribution(ℝ)).guard(b,lebesgueD())))","𝔹→𝔹","λ(b:𝔹). b"),
	Case("BareCompletedBranch","λ(b:𝔹).(μ(d:Distribution(ℝ)).if b then (Λx. [x≠0]·λ[x]) else d)","𝔹→Distribution(ℝ)","λ(b:𝔹). Λ(x:ℝ). if b then [x≠0]·λ[x] else 0"),
	Case("BareCompletedContinuousBranch","densityAtD(((λ(b:𝔹).(μ(d:Distribution(ℝ)).if b then (Λx. [x≠0]·λ[x]) else d))(true)),1)","ℝ","1"),
	Case("BareCompletedEmptyBranch","massD(((λ(b:𝔹).(μ(d:Distribution(ℝ)).if b then (Λx. [x≠0]·λ[x]) else d))(false)))","ℝ","0"),
	Case("BareCompletedMixedRetry","λ(b:𝔹).(μ(d:Distribution(ℝ)).if b then scaleD(-3,δ((7:ℝ))) else addD(scaleD(1/2,δ((4:ℝ))),scaleD(1/2,d)))","𝔹→Distribution(ℝ)","λ(b:𝔹). Λ(x:ℝ). if b then -3·δ(7)[x] else δ(4)[x]"),
	Case("BareCompletedStrictVisit","massD(weightD(λ(n:ℕ).undefined(ℝ),(μ(d:Distribution(ℕ)).scaleD(0,δ(7)))))","ℝ","undefined(ℝ)"),
	Case("BareCompletedCaptured","λ(g:ℕ→Distribution(ℝ)).(μ(d:Distribution(ℝ)).g(2))","(ℕ→Distribution(ℝ))→Distribution(ℝ)","λ(g:ℕ→Distribution(ℝ)). g(2)"),
	Case("AffineBodyFair","μ(d:Distribution(ℝ)).scaleD(1/2,addD(δ(3),d))","Distribution(ℝ)","δ((3:ℝ))"),
	Case("AffineBodyWeight","μ(d:Distribution(ℝ)).Λx. 1/2·(δ(3)[x]+d[x])","Distribution(ℝ)","δ((3:ℝ))"),
	Case("AffineBodyConstant","μ(d:Distribution(ℝ)).δ(5)","Distribution(ℝ)","δ((5:ℝ))"),
	Case("AffineBodyConstantPair","μ(d:Distribution(ℝ)).addD(δ(0),δ(1))","Distribution(ℝ)","Λ(x:ℝ). δ(0)[x]+δ(1)[x]"),
	Case("AffineBodyPartial","μ(d:Distribution(ℝ)).scaleD(1/2,addD(undefined(Distribution(ℝ)),d))","Distribution(ℝ)","undefined(Distribution(ℝ))"),
	Case("AffineBodyCapture","λ(x:ℝ).μ(d:Distribution(ℝ)).scaleD(1/2,addD(δ(x),d))","ℝ→Distribution(ℝ)","λ(x:ℝ). δ(x)"),
	Case("AffineBodyType","μ(d:Distribution(Type)).scaleD(1/2,addD(δ(Distribution(ℝ)),d))","Distribution(Type)","δ(Distribution(ℝ))"),
	Case("AffineBodySet","μ(d:Distribution(Set(ℝ))).scaleD(1/2,addD(δ({x:ℝ|x≠0}),d))","Distribution(Set(ℝ))","δ({x:ℝ | x≠0})"),
	Case("AffineBodyHigher","μ(d:Distribution(ℕ→ℕ)).scaleD(1/2,addD(δ(λ(n:ℕ).n),d))","Distribution(ℕ→ℕ)","δ(λ(n:ℕ). n)"),
	Case("AffineBodyMixed",twoArms,"Distribution(ℝ)","μ(d:Distribution(ℝ)). addD(Λ(x:ℝ). 1/4·δ(0)[x]+1/4·δ(2)[x],scaleD(1/2,d))"),
	Case("AffineBodyMass","massD("~twoArms~")","ℝ","1"),
	Case("AffineBodyFirstMoment","massD(weightD(λ(x:ℝ).x,"~twoArms~"))","ℝ","1"),
	Case("AffineBodyDuplicate","μ(d:Distribution(ℝ)).addD(scaleD(1/4,addD(δ(3),d)),scaleD(1/4,addD(δ(3),d)))","Distribution(ℝ)","δ((3:ℝ))"),
	Case("AffineBodyNested","μ(d:Distribution(ℝ)).scaleD(1/2,addD(addD(δ(2),d),scaleD(1/2,d)))","Distribution(ℝ)","Λ(x:ℝ). 2·δ(2)[x]"),
	Case("AffineBodyZeroVisit","massD(weightD(λ(x:ℝ).1/(x-1),μ(d:Distribution(ℝ)).addD(scaleD(1/2,addD(δ(0),d)),scaleD(0,δ(1)))))","ℝ","undefined(ℝ)"),
	Case("AffineBodyNoMass","μ(d:Distribution(ℝ)).scaleD(0,addD(δ(4),d))","Distribution(ℝ)","Λ(x:ℝ). 0·δ(4)[x]"),
	Case("RetryVisitsCoincident","μ(d:Distribution(ℝ)).addD(addD(scaleD(1/4,δ(2)),scaleD(1/4,δ(2))),scaleD(1/2,d))","Distribution(ℝ)","δ((2:ℝ))"),
	Case("RetryVisitsLeftEmpty","μ(d:Distribution(ℝ)).addD(addD(zeroD(ℝ),scaleD(1/2,δ(2))),scaleD(1/2,d))","Distribution(ℝ)","δ((2:ℝ))"),
	Case("RetryVisitsRightEmpty","μ(d:Distribution(ℝ)).addD(addD(scaleD(1/2,δ(2)),scaleD(8,zeroD(ℝ))),scaleD(1/2,d))","Distribution(ℝ)","δ((2:ℝ))"),
	Case("RetryVisitsEmpty","μ(d:Distribution(ℝ)).addD(addD(zeroD(ℝ),scaleD(2,zeroD(ℝ))),scaleD(3,d))","Distribution(ℝ)","Λ(x:ℝ). 0"),
	Case("RetryVisitsCritical","μ(d:Distribution(ℝ)).addD(scaleD(0,δ(2)),scaleD(1,d))","Distribution(ℝ)","Λ(x:ℝ). 0·δ(2)[x]"),
	Case("RetryVisitsSupercritical","massD(weightD(λ(x:ℝ).1/(2-x),μ(d:Distribution(ℝ)).addD(scaleD(0,δ(2)),scaleD(3,d))))","ℝ","undefined(ℝ)"),
	Case("RetryVisitsZeroDensity","λ(x:ℝ).densityAtD(μ(d:Distribution(ℝ)).addD(scaleD(0,δ(2)),scaleD(3,d)),x)","ℝ→ℝ","λ(x:ℝ). (0:ℝ)"),
	Case("RetryVisitsCapture","λ(x:ℝ).μ(d:Distribution(ℝ)).addD(addD(scaleD(1/4,δ(x)),scaleD(1/4,δ(x))),scaleD(1/2,d))","ℝ→Distribution(ℝ)","λ(x:ℝ). δ(x)"),
	Case("RetryVisitsDistinct","μ(d:Distribution(ℝ)).addD(addD(scaleD(0,δ(2)),scaleD(0,δ(3))),scaleD(2,d))","Distribution(ℝ)","μ(d:Distribution(ℝ)). addD(Λ(x:ℝ). 0·δ(2)[x]+0·δ(3)[x],scaleD(2,d))"),
	Case("LinearTailSelf","μ(d:Distribution(ℝ)).d","Distribution(ℝ)","Λ(x:ℝ). 0"),
	Case("LinearTailScaled","μ(d:Distribution(ℝ)).scaleD(2,d)","Distribution(ℝ)","Λ(x:ℝ). 0"),
	Case("LinearTailCopied","μ(d:Distribution(ℝ)).addD(d,d)","Distribution(ℝ)","Λ(x:ℝ). 0"),
	Case("LinearTailFunction","μ(d:Distribution(ℕ→ℕ)).addD(scaleD(9,d),scaleD(2,addD(d,d)))","Distribution(ℕ→ℕ)","Λ(x:ℕ→ℕ). 0"),
	Case("LinearTailEmissions","μ(d:Distribution(ℝ)).addD(scaleD(1/4,δ(7)),addD(scaleD(1/4,d),scaleD(1/2,d)))","Distribution(ℝ)","δ((7:ℝ))"),
	Case("LinearTailWeights","μ(d:Distribution(ℝ)).Λx. 1/4·δ(7)[x]+1/2·(1/2·d[x]+d[x])","Distribution(ℝ)","δ((7:ℝ))"),
	Case("LinearTailSwapped","μ(d:Distribution(ℝ)).addD(addD(scaleD(1/4,d),scaleD(1/4,d)),scaleD(1/2,δ(2)))","Distribution(ℝ)","δ((2:ℝ))"),
	Case("LinearTailUnitGain","μ(d:Distribution(ℝ)).addD(δ(0),d)","Distribution(ℝ)","Λ(x:ℝ). (∑(i:ℤ). δ(0)[x])"),
	Case("LinearTailNestedScale","μ(d:Distribution(ℝ)).addD(δ(3),scaleD(1/2,scaleD(1/2,d)))","Distribution(ℝ)","Λ(x:ℝ). 4/3·δ(3)[x]"),
	Case("LinearTailZeroVisit","μ(d:Distribution(ℝ)).addD(addD(scaleD(0,d),scaleD(0,d)),scaleD(0,δ(0)))","Distribution(ℝ)","Λ(x:ℝ). 0·δ(0)[x]"),
	Case("CompactMomentMonicTail","λ(q:ℝ).∑(n:ℕ). (((n:ℝ)+1)^2)*powRN(q,n)","ℝ→ℝ","λ(q:{q:ℝ | -1<q∧q<1}). (q+1)·((-q+1)^3)⁻¹"),
	Case("CompactMomentConstantNumerator","λ(q:ℝ).∑(n:ℕ). ((n:ℝ)+1)*powRN(q,n)","ℝ→ℝ","λ(q:{q:ℝ | -1<q∧q<1}). ((-q+1)^2)⁻¹"),
	Case("CompactMomentScaledTail","λ(q:ℝ).∑(n:ℕ). (3*(n:ℝ)^2-3*(n:ℝ))*powRN(q,n)","ℝ→ℝ","λ(q:{q:ℝ | -1<q∧q<1}). 6·((-q+1)^3)⁻¹·q^2"),
	Case("CompactMomentInternalZeros","λ(q:ℝ).∑(n:ℕ). ((n:ℝ)^4-6*(n:ℝ)^3+11*(n:ℝ)^2-6*(n:ℝ))*powRN(q,n)","ℝ→ℝ","λ(q:{q:ℝ | -1<q∧q<1}). 24·((-q+1)^5)⁻¹·q^4"),
	Case("UnweightedSeriesReal","∑(n:ℕ). (n:ℝ)^2","ℝ","undefined(ℝ)"),
	Case("UnweightedSeriesNatural","∑(n:ℕ). n^2","ℕ","undefined(ℕ)"),
	Case("UnweightedSeriesInteger","∑(n:ℕ). (n:ℤ)^2","ℤ","undefined(ℤ)"),
	Case("UnweightedSeriesRational","∑(n:ℕ). (n:ℚ)^2","ℚ","undefined(ℚ)"),
	Case("UnweightedSeriesIndex","∑(n:ℕ). (n:ℝ)","ℝ","undefined(ℝ)"),
	Case("UnweightedSeriesSigned","∑(n:ℕ). (3-2*(n:ℝ))","ℝ","undefined(ℝ)"),
	Case("UnweightedSeriesDelayed","∑(n:ℕ). (n:ℝ)*((n:ℝ)-1)*((n:ℝ)-2)*((n:ℝ)-3)","ℝ","undefined(ℝ)"),
	Case("UnweightedSeriesPositiveConstant","∑(n:ℕ). ((((n:ℝ)+1)^2-(n:ℝ)^2-2*(n:ℝ)-1)+1)","ℝ","undefined(ℝ)"),
	Case("UnweightedSeriesZeroIdentity","∑(n:ℕ). (((n:ℝ)+1)^2-(n:ℝ)^2-2*(n:ℝ)-1)","ℝ","0"),
	Case("UnweightedSeriesExactZero","∑(n:ℕ). (((n:ℤ)+1)^2-(n:ℤ)^2-2*(n:ℤ)-1)","ℤ","0"),
	Case("UnweightedSeriesZeroRate","λ(q:ℝ).∑(n:ℕ). (((n:ℝ)+1)^2-(n:ℝ)^2-2*(n:ℝ)-1)*powRN(q,n)","ℝ→ℝ","λ(q:ℝ). (0:ℝ)"),
	Case("UnweightedSeriesZeroDivergent","∑(n:ℕ). (((n:ℝ)+1)^2-(n:ℝ)^2-2*(n:ℝ)-1)*powRN(2,n)","ℝ","0"),
	Case("UnweightedSeriesZeroMissing","∑(n:ℕ). (((n:ℝ)+1)^2-(n:ℝ)^2-2*(n:ℝ)-1)*powRN(undefined(ℝ),n)","ℝ","undefined(ℝ)"),
	Case("UnweightedSeriesConstantGeometric","λ(q:ℝ).∑(n:ℕ). powRN(q,n)*((((n:ℝ)+1)^2-(n:ℝ)^2-2*(n:ℝ)-1)+3)","ℝ→ℝ","λ(q:ℝ). 3·(guard(-1<q∧q<1,(-q+1)⁻¹))"),
	Case("UnweightedSeriesMissingProbe","λ(h:ℕ→ℝ).∑(n:ℕ). (((n:ℝ)+1)^2-(n:ℝ)^2-2*(n:ℝ)-1)*h(n)","(ℕ→ℝ)→ℝ","λ(h:ℕ→ℝ). ∑(n:ℕ). 0·h(n)"),
	Case("UnweightedSeriesMissingEverywhere","(λ(h:ℕ→ℝ).∑(n:ℕ). (((n:ℝ)+1)^2-(n:ℝ)^2-2*(n:ℝ)-1)*h(n))(λ(n:ℕ).undefined(ℝ))","ℝ","undefined(ℝ)"),
	Case("UnweightedSeriesUnitLoop","(λ(q:ℝ).massD(weightD(λ(n:ℕ).(n:ℝ)^2,(μ(d:Distribution(ℕ)).addD(δ(0),scaleD(q,bindD(d,λ(n:ℕ).δ(n+1))))))))(1)","ℝ","undefined(ℝ)"),
	Case("UnweightedSeriesUnitLiteral","∑(n:ℕ). (n:ℝ)^2*powRN(1,n)","ℝ","undefined(ℝ)"),
	Case("UnweightedSeriesFreeProbe","λ(h:ℕ→ℝ).∑(n:ℕ). h(n)","(ℕ→ℝ)→ℝ","λ(h:ℕ→ℝ). ∑(n:ℕ). h(n)"),
	Case("UnweightedSeriesNegativeAxis","∑(n:ℤ). (n:ℝ)^2","ℝ","∑(n:ℤ). (n^2:ℝ)"),
	Case("ExactMomentNatural","λ(q:ℝ).∑(n:ℕ). (((n^2+3*n+1):ℝ))*powRN(q,n)","ℝ→ℝ","λ(q:{q:ℝ | -1<q∧q<1}). (q·(-q+2)+1)·((-q+1)^3)⁻¹"),
	Case("ExactMomentInteger","λ(q:ℝ).∑(n:ℕ). ((((n:ℤ)*(-2)+(n:ℤ)^2):ℝ))*powRN(q,n)","ℝ→ℝ","λ(q:{q:ℝ | -1<q∧q<1}). q·(3·q-1)·((-q+1)^3)⁻¹"),
	Case("ExactMomentRational","λ(q:ℝ).∑(n:ℕ). (((1/3*(n:ℚ)^2-(n:ℚ)/2):ℝ))*powRN(q,n)","ℝ→ℝ","λ(q:{q:ℝ | -1<q∧q<1}). q·(q·(5/6)-1/6)·((-q+1)^3)⁻¹"),
	Case("ExactMomentCrossed","λ(q:ℝ).∑(n:ℕ). (((3*n+1:ℤ)^2:ℝ))*powRN(q,n)","ℝ→ℝ","λ(q:{q:ℝ | -1<q∧q<1}). (q·(4·q+13)+1)·((-q+1)^3)⁻¹"),
	Case("ExactMomentMixed","λ(q:ℝ).∑(n:ℕ). (((n^2:ℕ):ℝ)+(n:ℝ)+1/3)*powRN(q,n)","ℝ→ℝ","λ(q:{q:ℝ | -1<q∧q<1}). (q·(q·(1/3)+4/3)+1/3)·((-q+1)^3)⁻¹"),
	Case("ExactMomentShiftSquare","λ(q:ℝ).massD(weightD(λ(n:ℕ).(n:ℝ)^2,(μ(d:Distribution(ℕ)).addD(δ(0),scaleD(q,bindD(d,λ(n:ℕ).δ(n+1)))))))","ℝ→ℝ","λ(q:{q:ℝ | 0≤q∧q<1}). q·(q+1)·((-q+1)^3)⁻¹"),
	Case("ExactMomentShiftStride","λ(q:ℝ).massD(weightD(λ(n:ℕ).(n:ℝ),(μ(d:Distribution(ℕ)).addD(δ(3),scaleD(q,bindD(d,λ(n:ℕ).δ(n+2)))))))","ℝ→ℝ","λ(q:{q:ℝ | 0≤q∧q<1}). (-q+3)·((-q+1)^2)⁻¹"),
	Case("ExactMomentShiftStrideSquare","λ(q:ℝ).massD(weightD(λ(n:ℕ).(n:ℝ)^2,(μ(d:Distribution(ℕ)).addD(δ(2),scaleD(q,bindD(d,λ(n:ℕ).δ(n+3)))))))","ℝ→ℝ","λ(q:{q:ℝ | 0≤q∧q<1}). (q·(q+13)+4)·((-q+1)^3)⁻¹"),
	Case("ExactMomentNormalizedShift","λ(q:ℝ).massD(weightD(λ(n:ℕ).(n:ℝ)^2,(μ(d:Distribution(ℕ)).addD(scaleD(1-q,δ(0)),scaleD(q,bindD(d,λ(n:ℕ).δ(n+1)))))))","ℝ→ℝ","λ(q:{q:ℝ | q≤1∧0≤q}). [q<1]·(q·(q+1)·((-q+1)^2)⁻¹)"),
	Case("ExactMomentScaledShift","λ(w:ℝ).λ(q:ℝ).massD(weightD(λ(n:ℕ).(n:ℝ)^2,(μ(d:Distribution(ℕ)).addD(scaleD(w,δ(0)),scaleD(q,bindD(d,λ(n:ℕ).δ(n+1)))))))","ℝ→ℝ→ℝ","λ(w:ℝ). λ(q:{q:ℝ | 0≤w∧0≤q}). [w≠0]·(w·(guard(-1<q∧q<1,q·(q+1)·((-q+1)^3)⁻¹)))"),
	Case("ExactMomentStrideHalf","(λ(q:ℝ).massD(weightD(λ(n:ℕ).(n:ℝ),(μ(d:Distribution(ℕ)).addD(δ(3),scaleD(q,bindD(d,λ(n:ℕ).δ(n+2))))))))(1/2)","ℝ","10"),
	Case("ExactMomentShiftHalf","(λ(q:ℝ).massD(weightD(λ(n:ℕ).(n:ℝ)^2,(μ(d:Distribution(ℕ)).addD(δ(0),scaleD(q,bindD(d,λ(n:ℕ).δ(n+1))))))))(1/2)","ℝ","6"),
	Case("ExactMomentShiftOne","(λ(q:ℝ).massD(weightD(λ(n:ℕ).(n:ℝ)^2,(μ(d:Distribution(ℕ)).addD(δ(0),scaleD(q,bindD(d,λ(n:ℕ).δ(n+1))))))))(1)","ℝ","undefined(ℝ)"),
	Case("ExactMomentShiftNegative","(λ(q:ℝ).massD(weightD(λ(n:ℕ).(n:ℝ)^2,(μ(d:Distribution(ℕ)).addD(δ(0),scaleD(q,bindD(d,λ(n:ℕ).δ(n+1))))))))(-1/2)","ℝ","undefined(ℝ)"),
	Case("ExactMomentRawSigned","λ(q:ℝ).∑(n:ℕ). (((n^2+1:ℕ):ℝ))*powRN(q,n)","ℝ→ℝ","λ(q:{q:ℝ | -1<q∧q<1}). (q·(2·q-1)+1)·((-q+1)^3)⁻¹"),
	Case("ExactMomentMissingAxis","λ(h:ℕ→ℕ).λ(q:ℝ).∑(n:ℕ). (((h(n)*n:ℕ):ℝ))*powRN(q,n)","(ℕ→ℕ)→ℝ→ℝ","λ(h:ℕ→ℕ). λ(q:ℝ). ∑(n:ℕ). n·h(n)·q^n"),
	Case("ExactMomentPartialSub","λ(q:ℝ).∑(n:ℕ). (((n sub 1):ℝ))*powRN(q,n)","ℝ→ℝ","λ(q:ℝ). undefined(ℝ)"),
	Case("PointwiseOrderPartialProduct","λ(x:ℝ).(1+1/x)*(2+1/x)","ℝ→ℝ","λ(x:{x:ℝ | x≠0}). (1+x⁻¹)·(2+x⁻¹)"),
	Case("PointwiseOrderUnderDomain","λ(x:ℝ).guard(0<x,(1+1/x)*(2+1/x))","ℝ→ℝ","λ(x:{x:ℝ | 0<x}). (1+x⁻¹)·(2+x⁻¹)"),
	Case("PointwiseOrderComplexProduct","λ(x:ℂ).(1+x)*(2+x)","ℂ→ℂ","λ(x:ℂ). (x+1)·(x+2)"),
	Case("PointwiseOrderConditionalProduct","λ(h:ℕ→𝔹).λ(x:ℝ).if h(0) then (1+1/x)*(2+1/x) else x","(ℕ→𝔹)→ℝ→ℝ","λ(h:ℕ→𝔹). λ(x:ℝ). [h(0)]·(guard(x≠0,(1+x⁻¹)·(2+x⁻¹)))+[¬h(0)]·x"),
	Case("PointwiseOrderMemberProduct","{x:ℝ | (1+1/x)*(2+1/x)<3}","Set(ℝ)","{x:ℝ | x≠0∧(1+x⁻¹)·(2+x⁻¹)<3}"),
	Case("PointwiseOrderPairProduct","λ(x:ℝ).(((1+x)*(2+x),true):ℝ×𝔹)","ℝ→ℝ×𝔹","λ(x:ℝ). (((x+1)·(x+2),true):ℝ×𝔹)"),
	Case("PointwiseOrderZeroMasked","(λ(x:ℝ).[x<0]·((1+1/x)*(2+1/x)))(0)","ℝ","0"),
	Case("PointwiseOrderNestedSwaps","λ(x:ℝ).(1+x)*(3+(2+x)^3)","ℝ→ℝ","λ(x:ℝ). (x+1)·((x+2)^3+3)"),
	Case("PointwiseOrderStrictZero","λ(x:ℝ).0*(1/x)","ℝ→ℝ","λ(x:{x:ℝ | x≠0}). (0:ℝ)"),
	Case("PointwiseOrderAtPole","defined((λ(x:ℝ).(1+1/x)*(2+1/x))(0))","𝔹","false"),
	Case("NormalizedMomentFirst","λ(q:ℝ).∑(n:ℕ).(1-q)*(n:ℝ)*powRN(q,n)","ℝ→ℝ","λ(q:{q:ℝ | -1<q∧q≤1}). [q<1]·(q·(-q+1)⁻¹)"),
	Case("NormalizedMomentSecond","λ(q:ℝ).∑(n:ℕ).(1-q)*(n:ℝ)^2*powRN(q,n)","ℝ→ℝ","λ(q:{q:ℝ | -1<q∧q≤1}). [q<1]·(q·(q+1)·((-q+1)^2)⁻¹)"),
	Case("NormalizedMomentRight","λ(q:ℝ).∑(n:ℕ).(powRN(q,n)*(n:ℝ)^3)*(1-q)","ℝ→ℝ","λ(q:{q:ℝ | -1<q∧q≤1}). [q<1]·(q·(q·(q+4)+1)·((-q+1)^3)⁻¹)"),
	Case("NormalizedMomentBetween","λ(q:ℝ).∑(n:ℕ).((n:ℝ)^2*(1-q))*powRN(q,n)","ℝ→ℝ","λ(q:{q:ℝ | -1<q∧q≤1}). [q<1]·(q·(q+1)·((-q+1)^2)⁻¹)"),
	Case("NormalizedMomentSparse","λ(q:ℝ).∑(n:ℕ).(1-q)*((n:ℝ)^3-(n:ℝ))*powRN(q,n)","ℝ→ℝ","λ(q:{q:ℝ | -1<q∧q≤1}). [q<1]·(6·((-q+1)^3)⁻¹·q^2)"),
	Case("NormalizedMomentStride","λ(q:ℝ).massD(weightD(λ(n:ℕ).(n:ℝ),(μ(d:Distribution(ℕ)).addD(scaleD(1-q,δ(3)),scaleD(q,bindD(d,λ(n:ℕ).δ(n+2)))))))","ℝ→ℝ","λ(q:{q:ℝ | q≤1∧0≤q}). [q<1]·((-q+3)·(-q+1)⁻¹)"),
	Case("NormalizedMomentLifted","λ(q:ℚ).∑(n:ℕ).(1-castQR(q))*(n:ℝ)^2*castQR(powQN(q,n))","ℚ→ℝ","λ(q:{q:ℚ | -1<q∧q≤1}). ([q<1]·(q·(q+1)·((-q+1)⁻¹)^2):ℝ)"),
	Case("NormalizedMomentPartialRate","λ(h:ℕ→ℝ).∑(n:ℕ).(1-h(0))*(n:ℝ)^2*powRN(h(0),n)","(ℕ→ℝ)→ℝ","λ(h:{h:ℕ→ℝ | -1<h(0)∧h(0)≤1}). [h(0)<1]·(h(0)·(h(0)+1)·((-h(0)+1)^2)⁻¹)"),
	Case("NormalizedMomentHalf","(λ(q:ℝ).∑(n:ℕ).(1-q)*(n:ℝ)^2*powRN(q,n))(1/2)","ℝ","3"),
	Case("NormalizedMomentAlternating","(λ(q:ℝ).∑(n:ℕ).(1-q)*(n:ℝ)^2*powRN(q,n))(-1/2)","ℝ","-1/9"),
	Case("NormalizedMomentAtOne","(λ(q:ℝ).∑(n:ℕ).(1-q)*(n:ℝ)^2*powRN(q,n))(1)","ℝ","0"),
	Case("NormalizedMomentAtMinusOne","(λ(q:ℝ).∑(n:ℕ).(1-q)*(n:ℝ)^2*powRN(q,n))(-1)","ℝ","undefined(ℝ)"),
	Case("NormalizedMomentAbove","(λ(q:ℝ).∑(n:ℕ).(1-q)*(n:ℝ)^2*powRN(q,n))(2)","ℝ","undefined(ℝ)"),
	Case("NormalizedMomentMissing","(λ(q:ℝ).∑(n:ℕ).(1-q)*(n:ℝ)^2*powRN(q,n))(undefined(ℝ))","ℝ","undefined(ℝ)"),
	Case("NormalizedMomentOtherWeight","λ(q:ℝ).∑(n:ℕ).(2-q)*(n:ℝ)^2*powRN(q,n)","ℝ→ℝ","λ(q:ℝ). [q≠2]·((guard(-1<q∧q<1,q·(q+1)·((-q+1)^3)⁻¹))·(-q+2))"),
	Case("NormalizedMomentPartialProbeAtOne","(λ(q:ℝ).∑(n:ℕ).(1-q)*(1/(n:ℝ))*powRN(q,n))(1)","ℝ","undefined(ℝ)"),
	Case("GroupedMomentFallingFourth","λ(q:ℝ).∑(n:ℕ).(n:ℝ)*((n:ℝ)-1)*((n:ℝ)-2)*((n:ℝ)-3)*powRN(q,n)","ℝ→ℝ","λ(q:{q:ℝ | -1<q∧q<1}). 24·((-q+1)^5)⁻¹·q^4"),
	Case("GroupedMomentBuriedLeft","λ(q:ℝ).∑(n:ℕ).(n:ℝ)*(powRN(q,n)*((n:ℝ)-1))*((n:ℝ)-2)","ℝ→ℝ","λ(q:{q:ℝ | -1<q∧q<1}). 6·((-q+1)^4)⁻¹·q^3"),
	Case("GroupedMomentBuriedRight","λ(q:ℝ).∑(n:ℕ).((n:ℝ)+1)*(((n:ℝ)-2)*(powRN(q,n)*((n:ℝ)+3)))","ℝ→ℝ","λ(q:{q:ℝ | -1<q∧q<1}). (q·(-4·q+16)-6)·((-q+1)^4)⁻¹"),
	Case("GroupedMomentScaled","λ(q:ℝ).∑(n:ℕ).3*(n:ℝ)*((n:ℝ)-1)*powRN(q,n)","ℝ→ℝ","λ(q:{q:ℝ | -1<q∧q<1}). 6·((-q+1)^3)⁻¹·q^2"),
	Case("GroupedMomentExactMixed","λ(q:ℝ).∑(n:ℕ).((n+1):ℝ)*(powRN(q,n)*((n^2+2):ℝ))","ℝ→ℝ","λ(q:{q:ℝ | -1<q∧q<1}). (q·(6·q-2)+2)·((-q+1)^4)⁻¹"),
	Case("GroupedMomentPartialRatio","λ(h:ℕ→ℝ).∑(n:ℕ).((n:ℝ)+1)*(powRN(h(0),n)*((n:ℝ)+2))","(ℕ→ℝ)→ℝ","λ(h:{h:ℕ→ℝ | -1<h(0)∧h(0)<1}). 2·((-h(0)+1)^3)⁻¹"),
	Case("GroupedMomentLifted","λ(q:ℚ).∑(n:ℕ).((n:ℝ)+1)*(castQR(powQN(q,n))*((n:ℝ)+2))","ℚ→ℝ","λ(q:{q:ℚ | -1<q∧(q<1∧q≠1)}). (2·((-q+1)⁻¹)^3:ℝ)"),
	Case("GroupedMomentHalf","(λ(q:ℝ).∑(n:ℕ).(n:ℝ)*((n:ℝ)-1)*((n:ℝ)-2)*((n:ℝ)-3)*powRN(q,n))(1/2)","ℝ","48"),
	Case("GroupedMomentAlternating","(λ(q:ℝ).∑(n:ℕ).(n:ℝ)*((n:ℝ)-1)*((n:ℝ)-2)*((n:ℝ)-3)*powRN(q,n))(-1/2)","ℝ","16/81"),
	Case("GroupedMomentUnit","(λ(q:ℝ).∑(n:ℕ).(n:ℝ)*((n:ℝ)-1)*((n:ℝ)-2)*((n:ℝ)-3)*powRN(q,n))(1)","ℝ","undefined(ℝ)"),
	Case("GroupedMomentMissing","(λ(q:ℝ).∑(n:ℕ).(n:ℝ)*((n:ℝ)-1)*((n:ℝ)-2)*((n:ℝ)-3)*powRN(q,n))(undefined(ℝ))","ℝ","undefined(ℝ)"),
	Case("GroupedMomentPole","λ(q:ℝ).∑(n:ℕ).(1/(n:ℝ))*(powRN(q,n)*((n:ℝ)+1))","ℝ→ℝ","λ(q:ℝ). undefined(ℝ)"),
	Case("GroupedMomentMixedRates","λ(q:ℝ).λ(r:ℝ).∑(n:ℕ).(n:ℝ)*(powRN(q,n)*powRN(r,n))","ℝ→ℝ→ℝ","λ(q:ℝ). λ(r:{r:ℝ | abs(q·r)<1}). q·r·((-q·r+1)⁻¹)^2"),
	Case("CombinedMomentSum","λ(q:ℝ).∑(n:ℕ).(n:ℝ)^2*powRN(q,n)+((n:ℝ)+1)*powRN(q,n)","ℝ→ℝ","λ(q:{q:ℝ | -1<q∧q<1}). (q^2+1)·((-q+1)^3)⁻¹"),
	Case("CombinedMomentCubic","λ(q:ℝ).∑(n:ℕ).(n:ℝ)*(powRN(q,n)*((n:ℝ)+1))+powRN(q,n)*(n:ℝ)^3","ℝ→ℝ","λ(q:{q:ℝ | -1<q∧q<1}). q·(q·(q+2)+3)·((-q+1)^4)⁻¹"),
	Case("CombinedMomentDropLeading","λ(q:ℝ).∑(n:ℕ).((n:ℝ)+1)^2*powRN(q,n)-powRN(q,n)*((n*n):ℝ)","ℝ→ℝ","λ(q:{q:ℝ | -1<q∧q<1}). (q+1)·((-q+1)^2)⁻¹"),
	Case("CombinedMomentConstant","λ(q:ℝ).∑(n:ℕ).(((n:ℝ)+1)^2*powRN(q,n))-(powRN(q,n)*((n*n+2*n):ℝ))","ℝ→ℝ","λ(q:{q:ℝ | -1<q∧q<1}). (-q+1)⁻¹"),
	Case("CombinedMomentCancel","λ(q:ℝ).∑(n:ℕ).(((n:ℝ)+1)^2*powRN(q,n))-(powRN(q,n)*((n*n+2*n+1):ℝ))","ℝ→ℝ","λ(q:ℝ). (0:ℝ)"),
	Case("CombinedMomentNegativeConstant","λ(q:ℝ).∑(n:ℕ).(powRN(q,n)*((n*n+2*n):ℝ))-(((n:ℝ)+1)^2*powRN(q,n))","ℝ→ℝ","λ(q:ℝ). -(guard(-1<q∧q<1,(-q+1)⁻¹))"),
	Case("CombinedMomentUnboundedZero","∑(n:ℕ).(((n:ℝ)+1)^2*powRN(2,n))-(powRN(2,n)*((n*n+2*n+1):ℝ))","ℝ","0"),
	Case("CombinedMomentUnitZero","∑(n:ℕ).(((n:ℝ)+1)^2*powRN(1,n))-(powRN(1,n)*((n*n+2*n+1):ℝ))","ℝ","0"),
	Case("CombinedMomentUnitConstant","(λ(q:ℝ).∑(n:ℕ).(((n:ℝ)+1)^2*powRN(q,n))-(powRN(q,n)*((n*n+2*n):ℝ)))(1)","ℝ","undefined(ℝ)"),
	Case("CombinedMomentAtHalf","(λ(q:ℝ).∑(n:ℕ).(((n:ℝ)+1)^2*powRN(q,n))-(powRN(q,n)*((n*n+2*n):ℝ)))(1/2)","ℝ","2"),
	Case("CombinedMomentCapturedZero","λ(h:ℕ→ℝ).∑(n:ℕ).(((n:ℝ)+1)^2*powRN(h(0),n))-(powRN(h(0),n)*((n*n+2*n+1):ℝ))","(ℕ→ℝ)→ℝ","λ(h:{h:ℕ→ℝ | (0∈domain(h))}). (0:ℝ)"),
	Case("CombinedMomentMissingZero","(λ(h:ℕ→ℝ).∑(n:ℕ).(((n:ℝ)+1)^2*powRN(h(0),n))-(powRN(h(0),n)*((n*n+2*n+1):ℝ)))(λ(k:ℕ).undefined(ℝ))","ℝ","undefined(ℝ)"),
	Case("CombinedMomentLifted","λ(q:ℚ).∑(n:ℕ).(n:ℝ)^2*castQR(powQN(q,n))+powRN(castQR(q),n)*((n:ℝ)+1)","ℚ→ℝ","λ(q:{q:ℚ | -1<q∧(q<1∧q≠1)}). ((q^2+1)·((-q+1)⁻¹)^3:ℝ)"),
	Case("CombinedMomentMixedRates","λ(q:ℝ).λ(r:ℝ).∑(n:ℕ).(n:ℝ)^2*powRN(q,n)+powRN(r,n)*((n:ℝ)+1)","ℝ→ℝ→ℝ","λ(q:ℝ). λ(r:ℝ). ∑(n:ℕ). n^2·q^n+(n+1)·r^n"),
	Case("CombinedMomentPartialProbe","λ(q:ℝ).λ(h:ℕ→ℝ).∑(n:ℕ).(n:ℝ)*powRN(q,n)+powRN(q,n)*h(n)","ℝ→(ℕ→ℝ)→ℝ","λ(q:ℝ). λ(h:ℕ→ℝ). ∑(n:ℕ). h(n)·q^n+n·q^n"),
	Case("NewtonMomentSquare","λ(q:ℝ).∑(n:ℕ). ((n:ℝ)^2)*powRN(q,n)","ℝ→ℝ","λ(q:{q:ℝ | -1<q∧q<1}). q·(q+1)·((-q+1)^3)⁻¹"),
	Case("NewtonMomentReverse","λ(q:ℝ).∑(n:ℕ). powRN(q,n)*(n:ℝ)^2","ℝ→ℝ","λ(q:{q:ℝ | -1<q∧q<1}). q·(q+1)·((-q+1)^3)⁻¹"),
	Case("NewtonMomentAffine","λ(q:ℝ).∑(n:ℕ). (2*(n:ℝ)+3)*powRN(q,n)","ℝ→ℝ","λ(q:{q:ℝ | -1<q∧q<1}). (-q+3)·((-q+1)^2)⁻¹"),
	Case("NewtonMomentCubic","λ(q:ℝ).∑(n:ℕ). ((n:ℝ)^3-2*(n:ℝ)+1)*powRN(q,n)","ℝ→ℝ","λ(q:{q:ℝ | -1<q∧q<1}). (q·(q·(-2·q+11)-4)+1)·((-q+1)^4)⁻¹"),
	Case("NewtonMomentFractional","λ(q:ℝ).∑(n:ℕ). ((n:ℝ)^2/3-(n:ℝ)/2+1/4)*powRN(q,n)","ℝ→ℝ","λ(q:{q:ℝ | -1<q∧q<1}). (q·(q·(13/12)-2/3)+1/4)·((-q+1)^3)⁻¹"),
	Case("NewtonMomentFourth","λ(q:ℝ).∑(n:ℕ). ((n:ℝ)^4)*powRN(q,n)","ℝ→ℝ","λ(q:{q:ℝ | -1<q∧q<1}). q·(q·(q·(q+11)+11)+1)·((-q+1)^5)⁻¹"),
	Case("NewtonMomentOffsetPower","λ(q:ℝ).∑(n:ℕ). (((n:ℝ)-2)^3)*powRN(q,n)","ℝ→ℝ","λ(q:{q:ℝ | -1<q∧q<1}). (q·(q·(27·q-44)+31)-8)·((-q+1)^4)⁻¹"),
	Case("NewtonMomentMissingOrigin","λ(q:ℝ).∑(n:ℕ). ((n:ℝ)*((n:ℝ)-1)*((n:ℝ)-2))*powRN(q,n)","ℝ→ℝ","λ(q:{q:ℝ | -1<q∧q<1}). 6·((-q+1)^4)⁻¹·q^3"),
	Case("NewtonMomentPartial","λ(h:ℕ→ℝ).∑(n:ℕ). ((n:ℝ)^2)*powRN(h(0),n)","(ℕ→ℝ)→ℝ","λ(h:{h:ℕ→ℝ | -1<h(0)∧h(0)<1}). h(0)·(h(0)+1)·((-h(0)+1)^3)⁻¹"),
	Case("NewtonMomentLifted","λ(q:ℚ).∑(n:ℕ). ((n:ℝ)^2+1)*castQR(powQN(q,n))","ℚ→ℝ","λ(q:{q:ℚ | -1<q∧(q<1∧q≠1)}). ((q·(2·q-1)+1)·((-q+1)⁻¹)^3:ℝ)"),
	Case("NewtonMomentShiftSquare","λ(q:ℝ).massD(weightD(λ(n:ℕ).(n:ℝ)^2,(μ(d:Distribution(ℕ)).addD(δ(0),scaleD(q,bindD(d,λ(n:ℕ).δ(n+1)))))))","ℝ→ℝ","λ(q:{q:ℝ | 0≤q∧q<1}). q·(q+1)·((-q+1)^3)⁻¹"),
	Case("NewtonMomentShiftStride","λ(q:ℝ).massD(weightD(λ(n:ℕ).(n:ℝ),(μ(d:Distribution(ℕ)).addD(δ(3),scaleD(q,bindD(d,λ(n:ℕ).δ(n+2)))))))","ℝ→ℝ","λ(q:{q:ℝ | 0≤q∧q<1}). (-q+3)·((-q+1)^2)⁻¹"),
	Case("NewtonMomentAtHalf","(λ(q:ℝ).∑(n:ℕ). ((n:ℝ)^2)*powRN(q,n))(1/2)","ℝ","6"),
	Case("NewtonMomentAlternating","(λ(q:ℝ).∑(n:ℕ). ((n:ℝ)^2)*powRN(q,n))(-1/2)","ℝ","-2/27"),
	Case("NewtonMomentAtZero","(λ(q:ℝ).∑(n:ℕ). ((n:ℝ)^2)*powRN(q,n))(0)","ℝ","0"),
	Case("NewtonMomentAtOne","(λ(q:ℝ).∑(n:ℕ). ((n:ℝ)^2)*powRN(q,n))(1)","ℝ","undefined(ℝ)"),
	Case("NewtonMomentAtNegativeOne","(λ(q:ℝ).∑(n:ℕ). ((n:ℝ)^2)*powRN(q,n))(-1)","ℝ","undefined(ℝ)"),
	Case("NewtonMomentBelow","(λ(q:ℝ).∑(n:ℕ). ((n:ℝ)^2)*powRN(q,n))(-2)","ℝ","undefined(ℝ)"),
	Case("NewtonMomentAtMissing","(λ(q:ℝ).∑(n:ℕ). ((n:ℝ)^2)*powRN(q,n))(undefined(ℝ))","ℝ","undefined(ℝ)"),
	Case("NewtonMomentNonpolynomial","λ(q:ℝ).∑(n:ℕ). (sin((n:ℝ)))*powRN(q,n)","ℝ→ℝ","λ(q:ℝ). ∑(n:ℕ). q^n·sin(n)"),
	Case("WeightedMomentLeft","λ(c:ℝ).λ(q:ℝ).∑(n:ℕ). (c*(n:ℝ))*powRN(q,n)","ℝ→ℝ→ℝ","λ(c:ℝ). λ(q:ℝ). [c≠0]·(c·(guard(-1<q∧q<1,q·((-q+1)^2)⁻¹)))"),
	Case("WeightedMomentOuter","λ(c:ℝ).λ(q:ℝ).∑(n:ℕ). c*((n:ℝ)*powRN(q,n))","ℝ→ℝ→ℝ","λ(c:ℝ). λ(q:ℝ). [c≠0]·(c·(guard(-1<q∧q<1,q·((-q+1)^2)⁻¹)))"),
	Case("WeightedMomentPowerFirst","λ(c:ℝ).λ(q:ℝ).∑(n:ℕ). (powRN(q,n)*c)*(n:ℝ)","ℝ→ℝ→ℝ","λ(c:ℝ). λ(q:ℝ). [c≠0]·(c·(guard(-1<q∧q<1,q·((-q+1)^2)⁻¹)))"),
	Case("WeightedMomentRight","λ(c:ℝ).λ(q:ℝ).∑(n:ℕ). ((n:ℝ)*powRN(q,n))*c","ℝ→ℝ→ℝ","λ(c:ℝ). λ(q:ℝ). [c≠0]·(c·(guard(-1<q∧q<1,q·((-q+1)^2)⁻¹)))"),
	Case("WeightedMomentPartial","λ(h:ℕ→ℝ).λ(q:ℝ).∑(n:ℕ). (n:ℝ)*h(0)*powRN(q,n)","(ℕ→ℝ)→ℝ→ℝ","λ(h:ℕ→ℝ). λ(q:ℝ). [h(0)≠0]·((guard(-1<q∧q<1,q·((-q+1)^2)⁻¹))·h(0))"),
	Case("WeightedMomentLifted","λ(c:ℝ).λ(q:ℚ).∑(n:ℕ). c*(n:ℝ)*castQR(powQN(q,n))","ℝ→ℚ→ℝ","λ(c:ℝ). λ(q:ℚ). [c≠0]·(c·(guard(-1<q∧(q<1∧q≠1),(q·((-q+1)⁻¹)^2:ℝ))))"),
	Case("WeightedMomentPolynomial","λ(c:ℝ).λ(q:ℝ).∑(n:ℕ). c*((n:ℝ)^2+2)*powRN(q,n)","ℝ→ℝ→ℝ","λ(c:ℝ). λ(q:ℝ). [c≠0]·(c·(guard(-1<q∧q<1,(q·(3·q-3)+2)·((-q+1)^3)⁻¹)))"),
	Case("WeightedMomentNormalizedShift","λ(q:ℝ).massD(weightD(λ(n:ℕ).(n:ℝ),(μ(d:Distribution(ℕ)).addD(scaleD(1-q,δ(0)),scaleD(q,bindD(d,λ(n:ℕ).δ(n+1)))))))","ℝ→ℝ","λ(q:{q:ℝ | q≤1∧0≤q}). [q<1]·(q·(-q+1)⁻¹)"),
	Case("WeightedMomentWeightedShift","λ(c:ℝ).λ(q:ℝ).massD(weightD(λ(n:ℕ).(n:ℝ),(μ(d:Distribution(ℕ)).addD(scaleD(c,δ(0)),scaleD(q,bindD(d,λ(n:ℕ).δ(n+1)))))))","ℝ→ℝ→ℝ","λ(c:ℝ). λ(q:{q:ℝ | 0≤c∧0≤q}). [c≠0]·(c·(guard(-1<q∧q<1,q·((-q+1)^2)⁻¹)))"),
	Case("WeightedMomentNormalizedUnit","(λ(q:ℝ).massD(weightD(λ(n:ℕ).(n:ℝ),(μ(d:Distribution(ℕ)).addD(scaleD(1-q,δ(0)),scaleD(q,bindD(d,λ(n:ℕ).δ(n+1))))))))(1)","ℝ","0"),
	Case("WeightedMomentSigned","((λ(c:ℝ).λ(q:ℝ).∑(n:ℕ). (c*(n:ℝ))*powRN(q,n))(-3))(-1/2)","ℝ","2/3"),
	Case("WeightedMomentZeroUnbounded","((λ(c:ℝ).λ(q:ℝ).∑(n:ℕ). (c*(n:ℝ))*powRN(q,n))(0))(2)","ℝ","0"),
	Case("WeightedMomentZeroMissing","((λ(c:ℝ).λ(q:ℝ).∑(n:ℕ). (c*(n:ℝ))*powRN(q,n))(0))(undefined(ℝ))","ℝ","undefined(ℝ)"),
	Case("WeightedMomentUnknownProbe","λ(c:ℝ).λ(q:ℝ).λ(h:ℕ→ℝ).∑(n:ℕ). c*h(n)*powRN(q,n)","ℝ→ℝ→(ℕ→ℝ)→ℝ","λ(c:ℝ). λ(q:ℝ). λ(h:ℕ→ℝ). ∑(n:ℕ). c·h(n)·q^n"),
	Case("WeightedMomentMixedPowers","λ(c:ℝ).λ(q:ℝ).∑(n:ℕ). c*powRN(q,n)*powRN(c,n)","ℝ→ℝ→ℝ","λ(c:ℝ). λ(q:ℝ). ∑(n:ℕ). c·c^n·q^n"),
	Case("GeometricFirstReal","λ(q:ℝ).∑(n:ℕ). (n:ℝ)*powRN(q,n)","ℝ→ℝ","λ(q:{q:ℝ | -1<q∧q<1}). q·((-q+1)^2)⁻¹"),
	Case("GeometricFirstReverse","λ(q:ℝ).∑(n:ℕ). powRN(q,n)*(n:ℝ)","ℝ→ℝ","λ(q:{q:ℝ | -1<q∧q<1}). q·((-q+1)^2)⁻¹"),
	Case("GeometricFirstPartial","λ(h:ℕ→ℝ).∑(n:ℕ). (n:ℝ)*powRN(h(0),n)","(ℕ→ℝ)→ℝ","λ(h:{h:ℕ→ℝ | abs(h(0))<1}). h(0)·((-h(0)+1)⁻¹)^2"),
	Case("GeometricFirstLifted","λ(q:ℚ).∑(n:ℕ). (n:ℝ)*castQR(powQN(q,n))","ℚ→ℝ","λ(q:{q:ℚ | -1<q∧(q<1∧q≠1)}). (q·((-q+1)⁻¹)^2:ℝ)"),
	Case("GeometricFirstCastRow","λ(q:ℚ).∑(n:ℕ). castQR((n:ℚ)*powQN(q,n))","ℚ→ℝ","λ(q:{q:ℚ | -1<q∧(q<1∧q≠1)}). (q·((-q+1)⁻¹)^2:ℝ)"),
	Case("GeometricFirstLiftedRatio","λ(q:ℚ).∑(n:ℕ). (n:ℝ)*powRN(castQR(q),n)","ℚ→ℝ","λ(q:{q:ℚ | -1<q∧(q<1∧q≠1)}). (q·((-q+1)⁻¹)^2:ℝ)"),
	Case("GeometricFirstNaturalShift","λ(q:ℝ).massD(weightD(λ(n:ℕ).(n:ℝ),(μ(d:Distribution(ℕ)).addD(δ(0),scaleD(q,bindD(d,λ(n:ℕ).δ(n+1)))))))","ℝ→ℝ","λ(q:{q:ℝ | 0≤q∧q<1}). q·((-q+1)^2)⁻¹"),
	Case("GeometricFirstNormalizedShift","λ(q:ℝ).massD(weightD(λ(n:ℕ).(n:ℝ),(μ(d:Distribution(ℕ)).addD(scaleD(1-q,δ(0)),scaleD(q,bindD(d,λ(n:ℕ).δ(n+1)))))))","ℝ→ℝ","λ(q:{q:ℝ | q≤1∧0≤q}). [q<1]·(q·(-q+1)⁻¹)"),
	Case("GeometricFirstAtHalf","(λ(q:ℝ).∑(n:ℕ). (n:ℝ)*powRN(q,n))(1/2)","ℝ","2"),
	Case("GeometricFirstAlternating","(λ(q:ℝ).∑(n:ℕ). (n:ℝ)*powRN(q,n))(-1/2)","ℝ","-2/9"),
	Case("GeometricFirstAtZero","(λ(q:ℝ).∑(n:ℕ). (n:ℝ)*powRN(q,n))(0)","ℝ","0"),
	Case("GeometricFirstAtOne","(λ(q:ℝ).∑(n:ℕ). (n:ℝ)*powRN(q,n))(1)","ℝ","undefined(ℝ)"),
	Case("GeometricFirstNegativeOne","(λ(q:ℝ).∑(n:ℕ). (n:ℝ)*powRN(q,n))(-1)","ℝ","undefined(ℝ)"),
	Case("GeometricFirstOutside","(λ(q:ℝ).∑(n:ℕ). (n:ℝ)*powRN(q,n))(-2)","ℝ","undefined(ℝ)"),
	Case("GeometricFirstMissing","(λ(q:ℝ).∑(n:ℕ). (n:ℝ)*powRN(q,n))(undefined(ℝ))","ℝ","undefined(ℝ)"),
	Case("GeometricFirstVariablePower","λ(q:ℝ).λ(h:ℕ→ℕ).∑(n:ℕ). (n:ℝ)*powRN(q,h(n))","ℝ→(ℕ→ℕ)→ℝ","λ(q:ℝ). λ(h:ℕ→ℕ). ∑(n:ℕ). n·q^h(n)"),
	Case("ComplementSeriesClosedForm","λ(q:ℝ).∑(i:ℕ). (1-q)*powRN(q,i)","ℝ→ℝ","λ(q:{q:ℝ | -1<q∧q≤1}). [q<1]"),
	Case("ComplementSeriesRight","λ(q:ℝ).∑(i:ℕ). powRN(q,i)*(1-q)","ℝ→ℝ","λ(q:{q:ℝ | -1<q∧q≤1}). [q<1]"),
	Case("ComplementSeriesSwapped","λ(q:ℝ).∑(i:ℕ). (q*(-1)+1)*powRN(q,i)","ℝ→ℝ","λ(q:{q:ℝ | -1<q∧q≤1}). [q<1]"),
	Case("ComplementSeriesPartialRate","λ(h:ℕ→ℝ).∑(i:ℕ). (1-h(0))*powRN(h(0),i)","(ℕ→ℝ)→ℝ","λ(h:{h:ℕ→ℝ | -1<h(0)∧h(0)≤1}). [h(0)<1]"),
	Case("ComplementSeriesLifted","λ(u:ℚ).∑(i:ℕ). (1-castQR(u))*castQR(powQN(u,i))","ℚ→ℝ","λ(u:{u:ℚ | -1<u∧u≤1}). [u<1]"),
	Case("ComplementSeriesNaturalShift","λ(q:ℝ).massD((μ(d:Distribution(ℕ)).addD(scaleD(1-q,δ(0)),scaleD(q,bindD(d,λ(n:ℕ).δ(n+1))))))","ℝ→ℝ","λ(q:{q:ℝ | q≤1∧0≤q}). [q<1]"),
	Case("ComplementSeriesNegativeInterior","(λ(q:ℝ).∑(i:ℕ). (1-q)*powRN(q,i))(-1/2)","ℝ","1"),
	Case("ComplementSeriesNegativeOne","(λ(q:ℝ).∑(i:ℕ). (1-q)*powRN(q,i))(-1)","ℝ","undefined(ℝ)"),
	Case("ComplementSeriesAtZero","(λ(q:ℝ).∑(i:ℕ). (1-q)*powRN(q,i))(0)","ℝ","1"),
	Case("ComplementSeriesAtOne","(λ(q:ℝ).∑(i:ℕ). (1-q)*powRN(q,i))(1)","ℝ","0"),
	Case("ComplementSeriesAboveOne","(λ(q:ℝ).∑(i:ℕ). (1-q)*powRN(q,i))(2)","ℝ","undefined(ℝ)"),
	Case("ComplementSeriesMissing","(λ(q:ℝ).∑(i:ℕ). (1-q)*powRN(q,i))(undefined(ℝ))","ℝ","undefined(ℝ)"),
	Case("ComplementSeriesOtherCoefficient","λ(q:ℝ).∑(i:ℕ). (2-q)*powRN(q,i)","ℝ→ℝ","λ(q:ℝ). [q≠2]·((guard(-1<q∧q<1,(-q+1)⁻¹))·(-q+2))"),
	Case("ScaledSeriesReal","λ(c:ℝ).λ(q:ℝ).∑(i:ℕ). c*powRN(q,i)","ℝ→ℝ→ℝ","λ(c:ℝ). λ(q:ℝ). [c≠0]·(c·(guard(-1<q∧q<1,(-q+1)⁻¹)))"),
	Case("ScaledSeriesRight","λ(c:ℝ).λ(q:ℝ).∑(i:ℕ). powRN(q,i)*c","ℝ→ℝ→ℝ","λ(c:ℝ). λ(q:ℝ). [c≠0]·(c·(guard(-1<q∧q<1,(-q+1)⁻¹)))"),
	Case("ScaledSeriesComplex","λ(c:ℂ).λ(q:ℂ).∑(i:ℕ). c*powCN(q,i)","ℂ→ℂ→ℂ","λ(c:ℂ). λ(q:ℂ). [c≠0]·(c·(guard(cabs(q)<1,(-q+1)⁻¹)))"),
	Case("ScaledSeriesRational","λ(c:ℚ).λ(q:ℚ).∑(i:ℕ). powQN(q,i)*c","ℚ→ℚ→ℚ","λ(c:ℚ). λ(q:ℚ). [c≠0]·(c·(guard(-1<q∧(q<1∧q≠1),(-q+1)⁻¹)))"),
	Case("ScaledSeriesPartialCoefficient","λ(h:ℕ→ℝ).λ(q:ℝ).∑(i:ℕ). h(0)*powRN(q,i)","(ℕ→ℝ)→ℝ→ℝ","λ(h:ℕ→ℝ). λ(q:ℝ). [h(0)≠0]·((guard(-1<q∧q<1,(-q+1)⁻¹))·h(0))"),
	Case("ScaledSeriesPartialRatio","λ(c:ℝ).λ(h:ℕ→ℝ).∑(i:ℕ). c*powRN(h(0),i)","ℝ→(ℕ→ℝ)→ℝ","λ(c:ℝ). λ(h:{h:ℕ→ℝ | (0∈domain(h))}). [c≠0]·(c·(guard(abs(h(0))<1,(-h(0)+1)⁻¹)))"),
	Case("ScaledSeriesZeroDivergent","∑(i:ℕ). (0:ℝ)*powRN(-2,i)","ℝ","0"),
	Case("ScaledSeriesZeroMissing","∑(i:ℕ). (0:ℝ)*powRN(undefined(ℝ),i)","ℝ","undefined(ℝ)"),
	Case("ScaledSeriesMissingCoefficient","∑(i:ℕ). undefined(ℝ)*powRN(1/2,i)","ℝ","undefined(ℝ)"),
	Case("ScaledSeriesAlternates","∑(i:ℕ). (3:ℝ)*powRN(-1/2,i)","ℝ","2"),
	Case("ScaledSeriesNegativeBoundary","∑(i:ℕ). (3:ℝ)*powRN(-1,i)","ℝ","undefined(ℝ)"),
	Case("ScaledSeriesZeroBoundary","∑(i:ℕ). (0:ℝ)*powRN(-1,i)","ℝ","0"),
	Case("ScaledSeriesComplement","λ(q:ℝ).∑(i:ℕ). (1-q)*powRN(q,i)","ℝ→ℝ","λ(q:{q:ℝ | -1<q∧q≤1}). [q<1]"),
	Case("ScaledSeriesCastPower","λ(q:ℚ).∑(i:ℕ). castQR(powQN(q,i))","ℚ→ℝ","λ(q:{q:ℚ | -1<q∧(q<1∧q≠1)}). ((-q+1)⁻¹:ℝ)"),
	Case("ScaledSeriesCastFactor","λ(c:ℝ).λ(q:ℚ).∑(i:ℕ). c*castQR(powQN(q,i))","ℝ→ℚ→ℝ","λ(c:ℝ). λ(q:ℚ). [c≠0]·(c·(guard(-1<q∧(q<1∧q≠1),((-q+1)⁻¹:ℝ))))"),
	Case("ScaledSeriesCastPartial","λ(h:ℕ→ℝ).∑(i:ℕ). h(0)*castQR(powQN(1/2,i))","(ℕ→ℝ)→ℝ","λ(h:ℕ→ℝ). 2·h(0)"),
	Case("ScaledSeriesIndexFactor","λ(q:ℝ).λ(h:ℕ→ℝ).∑(i:ℕ). h(i)*powRN(q,i)","ℝ→(ℕ→ℝ)→ℝ","λ(q:ℝ). λ(h:ℕ→ℝ). ∑(i:ℕ). h(i)·q^i"),
	Case("ParameterShiftRaw","λ(q:ℝ).(μ(d:Distribution(ℕ)).addD(δ(0),scaleD(q,bindD(d,λ(n:ℕ).δ(n+1)))))","ℝ→Distribution(ℕ)","λ(q:ℝ). μ(d:Distribution(ℕ)). Λ(x:ℕ). δ(0)[x]+(scaleD(q,Λ(x:ℕ). (∫(n:ℕ). (δ(n+1)[x])·(d[n]))))[x]"),
	Case("ParameterShiftMass","λ(q:ℝ).massD((μ(d:Distribution(ℕ)).addD(δ(0),scaleD(q,bindD(d,λ(n:ℕ).δ(n+1))))))","ℝ→ℝ","λ(q:{q:ℝ | 0≤q∧q<1}). (-q+1)⁻¹"),
	Case("ParameterShiftNormalized","λ(q:ℝ).massD((μ(d:Distribution(ℕ)).addD(scaleD(1-q,δ(0)),scaleD(q,bindD(d,λ(n:ℕ).δ(n+1))))))","ℝ→ℝ","λ(q:{q:ℝ | q≤1∧0≤q}). [q<1]"),
	Case("ParameterShiftProbe","λ(q:ℝ).λ(h:ℕ→ℝ).massD(weightD(h,(μ(d:Distribution(ℕ)).addD(δ(0),scaleD(q,bindD(d,λ(n:ℕ).δ(n+1)))))))","ℝ→(ℕ→ℝ)→ℝ","λ(q:ℝ). λ(h:{h:ℕ→ℝ | 0≤q}). ∑(i:ℕ). h(i)·q^i"),
	Case("ParameterShiftStride","λ(q:ℝ).λ(h:ℕ→ℝ).massD(weightD(h,(μ(d:Distribution(ℕ)).addD(scaleD(1-q,δ(3)),scaleD(q,bindD(d,λ(n:ℕ).δ(2+n)))))))","ℝ→(ℕ→ℝ)→ℝ","λ(q:ℝ). λ(h:{h:ℕ→ℝ | 0≤-q+1∧0≤q}). ∑(i:ℕ). h(3+i·2)·(-q+1)·q^i"),
	Case("ParameterShiftIndependent","λ(w:ℝ).λ(q:ℝ).massD((μ(d:Distribution(ℕ)).addD(scaleD(w,δ(0)),scaleD(q,bindD(d,λ(n:ℕ).δ(n+1))))))","ℝ→ℝ→ℝ","λ(w:ℝ). λ(q:{q:ℝ | 0≤w∧0≤q}). [w≠0]·(w·(guard(-1<q∧q<1,(-q+1)⁻¹)))"),
	Case("ParameterShiftPartialStart","λ(q:ℝ).λ(h:ℕ→ℕ).massD((μ(d:Distribution(ℕ)).addD(δ(h(0)),scaleD(q,bindD(d,λ(n:ℕ).δ(n+1))))))","ℝ→(ℕ→ℕ)→ℝ","λ(q:ℝ). λ(h:{h:ℕ→ℕ | 0≤q∧(((0∈domain(h)))∧(defined(q)))}). [(guard((0∈domain(h)),(1:ℝ)))≠0]·((guard((0∈domain(h)),(1:ℝ)))·(guard(abs(q)<1,(-q+1)⁻¹)))"),
	Case("ParameterShiftPartialRate","λ(h:ℕ→ℝ).massD((μ(d:Distribution(ℕ)).addD(δ(0),scaleD(h(0),bindD(d,λ(n:ℕ).δ(n+1))))))","(ℕ→ℝ)→ℝ","λ(h:{h:ℕ→ℝ | 0≤h(0)∧abs(h(0))<1}). (-h(0)+1)⁻¹"),
	Case("ParameterShiftPartialWeight","λ(h:ℕ→ℝ).massD((μ(d:Distribution(ℕ)).addD(scaleD(h(0),δ(0)),scaleD(1/2,bindD(d,λ(n:ℕ).δ(n+1))))))","(ℕ→ℝ)→ℝ","λ(h:{h:ℕ→ℝ | 0≤h(0)}). 2·h(0)"),
	Case("ParameterShiftNegativeRatio","massD((μ(d:Distribution(ℕ)).addD(δ(0),scaleD(-1,bindD(d,λ(n:ℕ).δ(n+1))))))","ℝ","undefined(ℝ)"),
	Case("ParameterShiftNegativeEmission","massD((μ(d:Distribution(ℕ)).addD(scaleD(-1,δ(0)),scaleD(1/2,bindD(d,λ(n:ℕ).δ(n+1))))))","ℝ","undefined(ℝ)"),
	Case("ParameterShiftMissingEmission","massD((μ(d:Distribution(ℕ)).addD(scaleD(undefined(ℝ),δ(0)),scaleD(1/2,bindD(d,λ(n:ℕ).δ(n+1))))))","ℝ","undefined(ℝ)"),
	Case("ParameterShiftUnbounded","(λ(q:ℝ).massD((μ(d:Distribution(ℕ)).addD(δ(0),scaleD(q,bindD(d,λ(n:ℕ).δ(n+1)))))))(2)","ℝ","undefined(ℝ)"),
	Case("ParameterShiftAtZero","(λ(q:ℝ).massD((μ(d:Distribution(ℕ)).addD(scaleD(1-q,δ(0)),scaleD(q,bindD(d,λ(n:ℕ).δ(n+1)))))))(0)","ℝ","1"),
	Case("ParameterShiftAtHalf","(λ(q:ℝ).massD((μ(d:Distribution(ℕ)).addD(scaleD(1-q,δ(0)),scaleD(q,bindD(d,λ(n:ℕ).δ(n+1)))))))(1/2)","ℝ","1"),
	Case("ParameterShiftUnitRate","(λ(q:ℝ).massD((μ(d:Distribution(ℕ)).addD(scaleD(1-q,δ(0)),scaleD(q,bindD(d,λ(n:ℕ).δ(n+1)))))))(1)","ℝ","0"),
	Case("NormalizedRetryMass","λ(q:ℝ).massD((μ(d:Distribution(ℕ)).addD(scaleD(1-q,δ((0:ℕ))),scaleD(q,d))))","ℝ→ℝ","λ(q:{q:ℝ | 0≤q∧q≤1}). [q<1]"),
	Case("NormalizedRetryReverseSum","λ(q:ℝ).massD((μ(d:Distribution(ℕ)).addD(scaleD((-q)+1,δ((0:ℕ))),scaleD(q,d))))","ℝ→ℝ","λ(q:{q:ℝ | 0≤q∧q≤1}). [q<1]"),
	Case("NormalizedRetryReverseProduct","λ(q:ℝ).massD((μ(d:Distribution(ℕ)).addD(scaleD(1+q*(-1),δ((0:ℕ))),scaleD(q,d))))","ℝ→ℝ","λ(q:{q:ℝ | 0≤q∧q≤1}). [q<1]"),
	Case("NormalizedRetryReverseBoth","λ(q:ℝ).massD((μ(d:Distribution(ℕ)).addD(scaleD(q,d),scaleD(q*(-1)+1,δ((0:ℕ))))))","ℝ→ℝ","λ(q:{q:ℝ | 0≤q∧q≤1}). [q<1]"),
	Case("NormalizedRetryTwoAtoms","λ(q:ℝ).massD((μ(d:Distribution(ℕ)).addD(scaleD(1-q,addD(δ(0),δ(1))),scaleD(q,d))))","ℝ→ℝ","λ(q:{q:ℝ | 0≤q∧q≤1}). [q<1]·2"),
	Case("NormalizedRetryWeightedRound","λ(q:ℝ).massD(weightD(λ(n:ℕ).3,(μ(d:Distribution(ℕ)).addD(scaleD(1-q,addD(δ((0:ℕ)),δ(1))),scaleD(q,d)))))","ℝ→ℝ","λ(q:{q:ℝ | 0≤q∧q≤1}). [q<1]·6"),
	Case("NormalizedRetryRoundFunction","λ(q:ℝ).λ(h:ℕ→ℝ).massD(weightD(h,(μ(d:Distribution(ℕ)).addD(scaleD(1-q,addD(δ((0:ℕ)),δ(1))),scaleD(q,d)))))","ℝ→(ℕ→ℝ)→ℝ","λ(q:ℝ). λ(h:{h:ℕ→ℝ | 0≤q∧q≤1}). mulR(h(0)+h(1),[q<1])"),
	Case("NormalizedRetryBound","λ(q:ℝ).massD(bindD((μ(d:Distribution(ℕ)).addD(scaleD(1-q,δ((0:ℕ))),scaleD(q,d))),λ(n:ℕ).scaleD(4,δ(n))))","ℝ→ℝ","λ(q:{q:ℝ | 0≤q∧q≤1}). [q<1]·4"),
	Case("NormalizedRetryPartialRate","λ(h:ℕ→ℝ).massD((μ(d:Distribution(ℕ)).addD(scaleD(1-h(0),δ((0:ℕ))),scaleD(h(0),d))))","(ℕ→ℝ)→ℝ","λ(h:{h:ℕ→ℝ | 0≤h(0)∧h(0)≤1}). [h(0)<1]"),
	Case("NormalizedRetryPartialSeed","λ(q:ℝ).λ(h:ℕ→ℕ).massD((μ(d:Distribution(ℕ)).addD(scaleD(1-q,δ(h(0))),scaleD(q,d))))","ℝ→(ℕ→ℕ)→ℝ","λ(q:ℝ). λ(h:{h:ℕ→ℕ | 0≤q∧q≤1}). mulR((guard((0∈domain(h)),(1:ℝ))),[q<1])"),
	Case("NormalizedRetryMissingAtOne","(λ(q:ℝ).massD(weightD(λ(n:ℕ).undefined(ℝ),(μ(d:Distribution(ℕ)).addD(scaleD(1-q,addD(δ((0:ℕ)),δ(1))),scaleD(q,d))))))(1)","ℝ","undefined(ℝ)"),
	Case("NormalizedRetryPresentAtOne","(λ(q:ℝ).massD(weightD(λ(n:ℕ).3,(μ(d:Distribution(ℕ)).addD(scaleD(1-q,addD(δ((0:ℕ)),δ(1))),scaleD(q,d))))))(1)","ℝ","0"),
	Case("NormalizedRetryUndefinedRate","(λ(q:ℝ).massD((μ(d:Distribution(ℕ)).addD(scaleD(1-q,δ((0:ℕ))),scaleD(q,d)))))(undefined(ℝ))","ℝ","undefined(ℝ)"),
	Case("NormalizedRetryDifferentCoefficient","λ(q:ℝ).massD((μ(d:Distribution(ℕ)).addD(scaleD(2-q,δ((0:ℕ))),scaleD(q,d))))","ℝ→ℝ","λ(q:{q:ℝ | q≤2∧0≤q}). [q≠2]·(guard(q<1,(-q+1)⁻¹·abs(-q+2)))"),
	Case("WeightedRetryNormalized","λ(q:ℝ).massD((μ(d:Distribution(ℕ)).addD(scaleD(1-q,δ((0:ℕ))),scaleD(q,d))))","ℝ→ℝ","λ(q:{q:ℝ | 0≤q∧q≤1}). [q<1]"),
	Case("WeightedRetryDomain","λ(q:ℝ).defined((μ(d:Distribution(ℕ)).addD(scaleD(1-q,δ((0:ℕ))),scaleD(q,d))))","ℝ→𝔹","λ(q:ℝ). q≤1∧0≤q"),
	Case("WeightedRetryRaw","λ(q:ℝ).(μ(d:Distribution(ℕ)).addD(scaleD(1-q,δ((0:ℕ))),scaleD(q,d)))","ℝ→Distribution(ℕ)","λ(q:{q:ℝ | q≤1}). μ(d:Distribution(ℕ)). addD(Λ(x:ℕ). (abs(-q+1))·δ(0)[x],scaleD(q,d))"),
	Case("WeightedRetryIndependent","λ(w:ℝ).λ(q:ℝ).massD((μ(d:Distribution(ℕ)).addD(scaleD(w,δ((0:ℕ))),scaleD(q,d))))","ℝ→ℝ→ℝ","λ(w:ℝ). λ(q:{q:ℝ | 0≤w∧0≤q}). [abs(w)≠0]·(guard(q<1,(-q+1)⁻¹·abs(w)))"),
	Case("WeightedRetrySquareBase","λ(w:ℝ).λ(x:ℝ).massD((μ(d:Distribution(ℕ)).addD(scaleD(w,scaleD(x^2,δ(1))),scaleD(1/2,d))))","ℝ→ℝ→ℝ","λ(w:ℝ). λ(x:{x:ℝ | 0≤w}). 2·x^2·abs(w)"),
	Case("WeightedRetrySumBase","λ(w:ℝ).massD((μ(d:Distribution(ℕ)).addD(scaleD(w,addD(δ(0),δ(1))),scaleD(1/2,d))))","ℝ→ℝ","λ(w:{w:ℝ | 0≤w}). 4·abs(w)"),
	Case("WeightedRetryPartialWeight","λ(h:ℕ→ℝ).defined((μ(d:Distribution(ℕ)).addD(scaleD(h(0),δ((0:ℕ))),scaleD(1/2,d))))","(ℕ→ℝ)→𝔹","λ(h:ℕ→ℝ). (holds(0≤h(0)))∧(holds((0∈domain(h))))"),
	Case("WeightedRetryPartialPoint","λ(w:ℝ).λ(h:ℕ→ℕ).defined((μ(d:Distribution(ℕ)).addD(scaleD(w,δ(h(0))),scaleD(1/2,d))))","ℝ→(ℕ→ℕ)→𝔹","λ(w:ℝ). λ(h:ℕ→ℕ). (holds(0≤w))∧((defined(w))∧(holds((0∈domain(h)))))"),
	Case("WeightedRetrySwapped","λ(q:ℝ).massD((μ(d:Distribution(ℕ)).addD(scaleD(q,d),scaleD(1-q,δ((0:ℕ))))))","ℝ→ℝ","λ(q:{q:ℝ | 0≤q∧q≤1}). [q<1]"),
	Case("WeightedRetryAtZero","(λ(q:ℝ).massD((μ(d:Distribution(ℕ)).addD(scaleD(1-q,δ((0:ℕ))),scaleD(q,d)))))(0)","ℝ","1"),
	Case("WeightedRetryAtHalf","(λ(q:ℝ).massD((μ(d:Distribution(ℕ)).addD(scaleD(1-q,δ((0:ℕ))),scaleD(q,d)))))(1/2)","ℝ","1"),
	Case("WeightedRetryAtOne","(λ(q:ℝ).massD((μ(d:Distribution(ℕ)).addD(scaleD(1-q,δ((0:ℕ))),scaleD(q,d)))))(1)","ℝ","0"),
	Case("WeightedRetryAboveOne","(λ(q:ℝ).massD((μ(d:Distribution(ℕ)).addD(scaleD(1-q,δ((0:ℕ))),scaleD(q,d)))))(2)","ℝ","undefined(ℝ)"),
	Case("WeightedRetryNegative","(λ(q:ℝ).massD((μ(d:Distribution(ℕ)).addD(scaleD(1-q,δ((0:ℕ))),scaleD(q,d)))))(-1/2)","ℝ","undefined(ℝ)"),
	Case("WeightedRetryNegativeSeed","defined((μ(d:Distribution(ℕ)).addD(scaleD(-1,δ((0:ℕ))),scaleD(1/2,d))))","𝔹","false"),
	Case("WeightedRetryNoWeight","massD((μ(d:Distribution(ℕ)).addD(scaleD(undefined(ℝ),δ((0:ℕ))),scaleD(1/2,d))))","ℝ","undefined(ℝ)"),
	Case("WeightedRetryScaleDomain","λ(h:ℕ→ℝ).λ(k:ℕ→ℕ).defined(scaleD(h(0),δ(k(1))))","(ℕ→ℝ)→(ℕ→ℕ)→𝔹","λ(h:ℕ→ℝ). λ(k:ℕ→ℕ). (holds((0∈domain(h))))∧(holds((1∈domain(k))))"),
	Case("WeightedRetrySumDomain","λ(h:ℕ→ℕ).λ(k:ℕ→ℕ).defined(addD(δ(h(0)),δ(k(1))))","(ℕ→ℕ)→(ℕ→ℕ)→𝔹","λ(h:ℕ→ℕ). λ(k:ℕ→ℕ). (holds((0∈domain(h))))∧(holds((1∈domain(k))))"),
	Case("WeightedRetryDensity","λ(w:ℝ).λ(y:ℝ).densityAtD((μ(d:Distribution(ℝ)).addD(scaleD(w,δ((0:ℝ))),scaleD(1/2,d))),y)","ℝ→ℝ→ℝ","λ(w:ℝ). λ(y:{y:ℝ | 0≤w∧mulR(abs(w),[y=0])=0}). 0·abs(w)"),
	Case("RetryEmissionSquare","λ(x:ℝ).massD(μ(d:Distribution(ℕ)).addD(scaleD(x^2,δ((0:ℕ))),scaleD(1/2,d)))","ℝ→ℝ","λ(x:ℝ). 2·x^2"),
	Case("RetryEmissionAbsolute","λ(x:ℝ).massD(μ(d:Distribution(ℕ)).addD(scaleD(abs(x),δ((0:ℕ))),scaleD(1/2,d)))","ℝ→ℝ","λ(x:ℝ). 2·abs(x)"),
	Case("RetryEmissionExponential","λ(x:ℝ).massD(μ(d:Distribution(ℕ)).addD(scaleD(exp(x),δ((0:ℕ))),scaleD(1/2,d)))","ℝ→ℝ","λ(x:ℝ). 2·exp(x)"),
	Case("RetryEmissionCosh","λ(x:ℝ).massD(μ(d:Distribution(ℕ)).addD(scaleD(cosh(x),δ((0:ℕ))),scaleD(1/2,d)))","ℝ→ℝ","λ(x:ℝ). 2·cosh(x)"),
	Case("RetryEmissionSum","λ(x:ℝ).massD(μ(d:Distribution(ℕ)).addD(scaleD(1+x^2,δ((0:ℕ))),scaleD(1/2,d)))","ℝ→ℝ","λ(x:ℝ). 2·x^2+2"),
	Case("RetryEmissionProduct","λ(x:ℝ).λ(y:ℝ).massD(μ(d:Distribution(ℕ)).addD(scaleD(abs(x)*abs(y),δ((0:ℕ))),scaleD(1/2,d)))","ℝ→ℝ→ℝ","λ(x:ℝ). λ(y:ℝ). 2·abs(x)·abs(y)"),
	Case("RetryEmissionGuarded","λ(p:𝔹).λ(x:ℝ).massD(μ(d:Distribution(ℕ)).addD(scaleD([p]*x^2,δ((0:ℕ))),scaleD(1/2,d)))","𝔹→ℝ→ℝ","λ(p:𝔹). λ(x:ℝ). mulR(2,[p]·x^2)"),
	Case("RetryEmissionPartial","λ(h:ℕ→ℝ).defined(μ(d:Distribution(ℕ)).addD(scaleD(h(0)^2,δ((0:ℕ))),scaleD(1/2,d)))","(ℕ→ℝ)→𝔹","λ(h:ℕ→ℝ). holds((0∈domain(h)))"),
	Case("RetryEmissionPartialMask","λ(p:𝔹).λ(h:ℕ→ℝ).defined(μ(d:Distribution(ℕ)).addD(scaleD([p]*abs(h(0)),δ((0:ℕ))),scaleD(1/2,d)))","𝔹→(ℕ→ℝ)→𝔹","λ(p:𝔹). λ(h:ℕ→ℝ). defined([p]·abs(h(0)))"),
	Case("RetryEmissionSymbolicRate","λ(q:ℝ).λ(x:ℝ).massD(μ(d:Distribution(ℕ)).addD(scaleD(x^4,δ((0:ℕ))),scaleD(q,d)))","ℝ→ℝ→ℝ","λ(q:ℝ). λ(x:{x:ℝ | 0≤q}). [x≠0]·(guard(q<1,(-q+1)⁻¹·x^4))"),
	Case("RetryEmissionSwapped","λ(x:ℝ).massD(μ(d:Distribution(ℕ)).addD(scaleD(1/2,d),scaleD(abs(x),δ((0:ℕ)))))","ℝ→ℝ","λ(x:ℝ). 2·abs(x)"),
	Case("RetryEmissionZero","(λ(x:ℝ).massD(μ(d:Distribution(ℕ)).addD(scaleD(x^2,δ((0:ℕ))),scaleD(2,d))))(0)","ℝ","0"),
	Case("RetryEmissionPositiveDiverges","(λ(x:ℝ).massD(μ(d:Distribution(ℕ)).addD(scaleD(x^2,δ((0:ℕ))),scaleD(2,d))))(2)","ℝ","undefined(ℝ)"),
	Case("RetryProbeTwoAtoms","λ(q:ℝ).massD((μ(d:Distribution(ℕ)).addD(addD(δ((0:ℕ)),δ((1:ℕ))),scaleD(q,d))))","ℝ→ℝ","λ(q:{q:ℝ | 0≤q∧q<1}). 2·(-q+1)⁻¹"),
	Case("RetryProbeZeroSeed","λ(q:ℝ).massD((μ(d:Distribution(ℕ)).addD(zeroD(ℕ),scaleD(q,d))))","ℝ→ℝ","λ(q:{q:ℝ | 0≤q}). (0:ℝ)"),
	Case("RetryProbeZeroPoint","λ(q:ℝ).massD((μ(d:Distribution(ℕ)).addD(scaleD(0,δ((2:ℕ))),scaleD(q,d))))","ℝ→ℝ","λ(q:{q:ℝ | 0≤q}). (0:ℝ)"),
	Case("RetryProbeRationalWeights","λ(q:ℝ).massD((μ(d:Distribution(ℕ)).addD(addD(scaleD(1/3,δ((0:ℕ))),scaleD(1/2,δ(1))),scaleD(q,d))))","ℝ→ℝ","λ(q:{q:ℝ | 0≤q∧q<1}). (-q+1)⁻¹·(5/6)"),
	Case("RetryProbeSignedRound","λ(q:ℝ).massD(weightD(λ(x:ℝ).x,(μ(d:Distribution(ℝ)).addD(addD(δ((-1:ℝ)),δ((1:ℝ))),scaleD(q,d)))))","ℝ→ℝ","λ(q:{q:ℝ | 0≤q}). (0:ℝ)"),
	Case("RetryProbePartialProbe","λ(q:ℝ).massD(weightD(λ(x:ℝ).1/x,(μ(d:Distribution(ℝ)).addD(addD(scaleD(0,δ((0:ℝ))),δ((1:ℝ))),scaleD(q,d)))))","ℝ→ℝ","λ(q:ℝ). undefined(ℝ)"),
	Case("RetryProbeVariableRound","λ(q:ℝ).λ(w:ℕ→ℝ).massD(weightD(w,(μ(d:Distribution(ℕ)).addD(addD(δ((0:ℕ)),δ((1:ℕ))),scaleD(q,d)))))","ℝ→(ℕ→ℝ)→ℝ","λ(q:ℝ). λ(w:{w:ℕ→ℝ | 0≤q}). [w(0)+w(1)≠0]·(guard(q<1,(w(0)+w(1))·(-q+1)⁻¹))"),
	Case("RetryProbeMissingWeight","λ(q:ℝ).massD(weightD(undefined(ℕ→ℝ),(μ(d:Distribution(ℕ)).addD(addD(δ((0:ℕ)),δ((1:ℕ))),scaleD(q,d)))))","ℝ→ℝ","λ(q:ℝ). undefined(ℝ)"),
	Case("RetryProbeMissingRate","λ(h:ℕ→ℝ).massD((μ(d:Distribution(ℕ)).addD(zeroD(ℕ),scaleD(h(0),d))))","(ℕ→ℝ)→ℝ","λ(h:{h:ℕ→ℝ | 0≤h(0)}). (0:ℝ)"),
	Case("RetryProbeBoundRound","λ(q:ℝ).massD(bindD((μ(d:Distribution(ℕ)).addD(addD(δ((0:ℕ)),δ((1:ℕ))),scaleD(q,d))),λ(n:ℕ).scaleD(3,δ(n))))","ℝ→ℝ","λ(q:{q:ℝ | 0≤q∧q<1}). 6·(-q+1)⁻¹"),
	Case("RetryProbeRealBoundRound","λ(q:ℝ).massD(bindD((μ(d:Distribution(ℕ)).addD(addD(δ((0:ℕ)),δ((1:ℕ))),scaleD(q,d))),λ(n:ℕ).δ((1:ℝ))))","ℝ→ℝ","λ(q:{q:ℝ | 0≤q∧q<1}). 2·(-q+1)⁻¹"),
	Case("RetryProbeContracting","(λ(q:ℝ).massD((μ(d:Distribution(ℕ)).addD(addD(δ((0:ℕ)),δ((1:ℕ))),scaleD(q,d)))))(1/2)","ℝ","4"),
	Case("RetryProbeNoncontracting","(λ(q:ℝ).massD((μ(d:Distribution(ℕ)).addD(addD(δ((0:ℕ)),δ((1:ℕ))),scaleD(q,d)))))(1)","ℝ","undefined(ℝ)"),
	Case("RetryProbeCancellationAtTwo","(λ(q:ℝ).massD(weightD(λ(x:ℝ).x,(μ(d:Distribution(ℝ)).addD(addD(δ((-1:ℝ)),δ((1:ℝ))),scaleD(q,d))))))(2)","ℝ","0"),
	Case("RetryProbeZeroNegative","(λ(q:ℝ).massD((μ(d:Distribution(ℕ)).addD(zeroD(ℕ),scaleD(q,d)))))(-1)","ℝ","undefined(ℝ)"),
	Case("RetryDensityPoint","λ(q:ℝ).λ(y:ℝ).densityAtD(μ(d:Distribution(ℝ)).addD(δ((0:ℝ)),scaleD(q,d)),y)","ℝ→ℝ→ℝ","λ(q:ℝ). λ(y:{y:ℝ | 0≤q∧y≠0}). (0:ℝ)"),
	Case("RetryDensityOn","λ(q:ℝ).densityAtD(μ(d:Distribution(ℝ)).addD(δ((0:ℝ)),scaleD(q,d)),0)","ℝ→ℝ","λ(q:ℝ). undefined(ℝ)"),
	Case("RetryDensityOff","λ(q:ℝ).densityAtD(μ(d:Distribution(ℝ)).addD(δ((0:ℝ)),scaleD(q,d)),1)","ℝ→ℝ","λ(q:{q:ℝ | 0≤q}). (0:ℝ)"),
	Case("RetryDensitySwapped","λ(q:ℝ).densityAtD(μ(d:Distribution(ℝ)).addD(scaleD(q,d),δ((0:ℝ))),1)","ℝ→ℝ","λ(q:{q:ℝ | 0≤q}). (0:ℝ)"),
	Case("RetryDensityTwoAtoms","λ(q:ℝ).λ(y:ℝ).densityAtD(μ(d:Distribution(ℝ)).addD(addD(δ((0:ℝ)),δ((1:ℝ))),scaleD(q,d)),y)","ℝ→ℝ→ℝ","λ(q:ℝ). λ(y:{y:ℝ | 0≤q∧(y≠0∧y≠1)}). (0:ℝ)"),
	Case("RetryDensityZeroSeed","λ(q:ℝ).λ(y:ℝ).densityAtD(μ(d:Distribution(ℝ)).addD(zeroD(ℝ),scaleD(q,d)),y)","ℝ→ℝ→ℝ","λ(q:ℝ). λ(y:{y:ℝ | 0≤q}). (0:ℝ)"),
	Case("RetryDensityZeroCharge","λ(q:ℝ).densityAtD(μ(d:Distribution(ℝ)).addD(scaleD(0,δ((0:ℝ))),scaleD(q,d)),0)","ℝ→ℝ","λ(q:{q:ℝ | 0≤q}). (0:ℝ)"),
	Case("RetryDensityPartialRate","λ(h:ℕ→ℝ).densityAtD(μ(d:Distribution(ℝ)).addD(δ((0:ℝ)),scaleD(h(0),d)),1)","(ℕ→ℝ)→ℝ","λ(h:{h:ℕ→ℝ | 0≤h(0)}). (0:ℝ)"),
	Case("RetryDensityPartialPoint","λ(q:ℝ).λ(h:ℕ→ℝ).densityAtD(μ(d:Distribution(ℝ)).addD(δ((0:ℝ)),scaleD(q,d)),h(0))","ℝ→(ℕ→ℝ)→ℝ","λ(q:ℝ). λ(h:{h:ℕ→ℝ | 0≤q∧h(0)≠0}). (0:ℝ)"),
	Case("RetryDensityMissingSeed","λ(q:ℝ).densityAtD(μ(d:Distribution(ℝ)).addD(δ(undefined(ℝ)),scaleD(q,d)),1)","ℝ→ℝ","λ(q:ℝ). undefined(ℝ)"),
	Case("RetryDensityUnboundedOff","(λ(q:ℝ).densityAtD(μ(d:Distribution(ℝ)).addD(δ((0:ℝ)),scaleD(q,d)),1))(2)","ℝ","0"),
	Case("RetryDensityUnboundedOn","(λ(q:ℝ).densityAtD(μ(d:Distribution(ℝ)).addD(δ((0:ℝ)),scaleD(q,d)),0))(2)","ℝ","undefined(ℝ)"),
	Case("RetryDensityNegativeOff","(λ(q:ℝ).densityAtD(μ(d:Distribution(ℝ)).addD(δ((0:ℝ)),scaleD(q,d)),1))(-1/2)","ℝ","undefined(ℝ)"),
	Case("RetryMassClosedForm","λ(q:ℝ).massD(μ(d:Distribution(ℕ)).addD(δ(0),scaleD(q,d)))","ℝ→ℝ","λ(q:{q:ℝ | 0≤q∧q<1}). (-q+1)⁻¹"),
	Case("RetryMassSwapped","λ(q:ℝ).massD(μ(d:Distribution(ℕ)).addD(scaleD(q,d),δ(3)))","ℝ→ℝ","λ(q:{q:ℝ | 0≤q∧q<1}). (-q+1)⁻¹"),
	Case("RetryMassPartialRate","λ(h:ℕ→ℝ).massD(μ(d:Distribution(ℕ)).addD(δ(4),scaleD(h(0),d)))","(ℕ→ℝ)→ℝ","λ(h:{h:ℕ→ℝ | 0≤h(0)∧h(0)<1}). (-h(0)+1)⁻¹"),
	Case("RetryMassPartialPoint","λ(q:ℝ).λ(h:ℕ→ℕ).massD(μ(d:Distribution(ℕ)).addD(δ(h(0)),scaleD(q,d)))","ℝ→(ℕ→ℕ)→ℝ","λ(q:ℝ). λ(h:{h:ℕ→ℕ | 0≤q∧q<1∧((0∈domain(h)))}). (-q+1)⁻¹"),
	Case("RetryMassFunctionPoint","λ(q:ℝ).massD(μ(d:Distribution(ℕ→ℕ)).addD(δ(λ(n:ℕ).n),scaleD(q,d)))","ℝ→ℝ","λ(q:{q:ℝ | 0≤q∧q<1}). (-q+1)⁻¹"),
	Case("RetryMassDistributionPoint","λ(q:ℝ).massD(μ(d:Distribution(Distribution(ℕ))).addD(δ(zeroD(ℕ)),scaleD(q,d)))","ℝ→ℝ","λ(q:{q:ℝ | 0≤q∧q<1}). (-q+1)⁻¹"),
	Case("RetryMassDomain","λ(q:ℝ).defined(massD(μ(d:Distribution(ℕ)).addD(δ(0),scaleD(q,d))))","ℝ→𝔹","λ(q:ℝ). 0≤q∧q<1"),
	Case("RetryMassNegative","(λ(q:ℝ).massD(μ(d:Distribution(ℕ)).addD(δ(0),scaleD(q,d))))(-1/2)","ℝ","undefined(ℝ)"),
	Case("RetryMassZero","(λ(q:ℝ).massD(μ(d:Distribution(ℕ)).addD(δ(0),scaleD(q,d))))(0)","ℝ","1"),
	Case("RetryMassHalf","(λ(q:ℝ).massD(μ(d:Distribution(ℕ)).addD(δ(0),scaleD(q,d))))(1/2)","ℝ","2"),
	Case("RetryMassBoundary","(λ(q:ℝ).massD(μ(d:Distribution(ℕ)).addD(δ(0),scaleD(q,d))))(1)","ℝ","undefined(ℝ)"),
	Case("RetryMassUnbounded","(λ(q:ℝ).massD(μ(d:Distribution(ℕ)).addD(δ(0),scaleD(q,d))))(2)","ℝ","undefined(ℝ)"),
	Case("RetryMassMissingPoint","λ(q:ℝ).massD(μ(d:Distribution(ℕ)).addD(δ(undefined(ℕ)),scaleD(q,d)))","ℝ→ℝ","λ(q:ℝ). undefined(ℝ)"),
	Case("SymbolicRetryRate","λ(q:ℝ).μ(d:Distribution(ℕ)).addD(δ(0),scaleD(q,d))","ℝ→Distribution(ℕ)","λ(q:ℝ). μ(d:Distribution(ℕ)). addD(δ(0),scaleD(q,d))"),
	Case("SymbolicRetryDefined","λ(q:ℝ).defined(μ(d:Distribution(ℕ)).addD(δ(0),scaleD(q,d)))","ℝ→𝔹","λ(q:ℝ). 0≤q"),
	Case("SymbolicRetrySwapped","λ(q:ℝ).defined(μ(d:Distribution(ℕ)).addD(scaleD(q,d),δ(0)))","ℝ→𝔹","λ(q:ℝ). 0≤q"),
	Case("SymbolicRetryPartialRate","λ(h:ℕ→ℝ).defined(μ(d:Distribution(ℕ)).addD(δ(0),scaleD(h(0),d)))","(ℕ→ℝ)→𝔹","λ(h:ℕ→ℝ). holds(0≤h(0))"),
	Case("SymbolicRetryPartialSeed","λ(q:ℝ).λ(h:ℕ→ℝ).defined(μ(d:Distribution(ℝ)).addD(δ(h(0)),scaleD(q,d)))","ℝ→(ℕ→ℝ)→𝔹","λ(q:ℝ). λ(h:ℕ→ℝ). (holds(0≤q))∧(holds((0∈domain(h))))"),
	Case("SymbolicRetryNegative","μ(d:Distribution(ℝ)).addD(δ(0),scaleD(-1,d))","Distribution(ℝ)","undefined(Distribution(ℝ))"),
	Case("SymbolicRetryEmptyNegative","defined(μ(d:Distribution(ℕ)).addD(zeroD(ℕ),scaleD(-1,d)))","𝔹","false"),
	Case("SymbolicRetryUnset","μ(d:Distribution(ℕ)).addD(δ(0),scaleD(undefined(ℝ),d))","Distribution(ℕ)","undefined(Distribution(ℕ))"),
	Case("SymbolicRetryAtHalf","massD((λ(q:ℝ).μ(d:Distribution(ℕ)).addD(δ(0),scaleD(q,d)))(1/2))","ℝ","2"),
	Case("SymbolicRetryAtOne","defined((λ(q:ℝ).μ(d:Distribution(ℕ)).addD(δ(0),scaleD(q,d)))(1))","𝔹","true"),
	Case("SymbolicRetryAtTwoMass","massD((λ(q:ℝ).μ(d:Distribution(ℕ)).addD(δ(0),scaleD(q,d)))(2))","ℝ","undefined(ℝ)"),
	Case("SymbolicRetryConditional","λ(q:ℝ).defined(μ(d:Distribution(ℕ)).if q<0 then δ(9) else addD(scaleD(q,d),δ(2)))","ℝ→𝔹","λ(q:ℝ). true"),
	Case("SymbolicRetryFunctionAtom","λ(q:ℝ).defined(μ(d:Distribution(ℕ→ℕ)).addD(δ(λ(n:ℕ).n),scaleD(q,d)))","ℝ→𝔹","λ(q:ℝ). 0≤q"),
	Case("SymbolicRetryTwoSeeds","λ(q:ℝ).defined(μ(d:Distribution(ℕ)).addD(addD(δ(0),δ(1)),scaleD(q,d)))","ℝ→𝔹","λ(q:ℝ). 0≤q"),
	Case("SymbolicRetryNegativeChoice","(μ(d:Distribution(ℝ)).if a<0 then addD(δ((1:ℝ)),scaleD(-1,d)) else addD(δ((2:ℝ)),scaleD(1/4,d)))","Distribution(ℝ)","guard(0≤a,Λ(x:ℝ). 4/3·δ(2)[x])"),
	Case("SymbolicRetryNegativeChoiceDomain","λ(a:ℝ).defined(μ(d:Distribution(ℝ)).if a<0 then addD(δ((1:ℝ)),scaleD(-1,d)) else addD(δ((2:ℝ)),scaleD(1/4,d)))","ℝ→𝔹","λ(a:ℝ). 0≤a"),
	Case("PartialBooleanMassPredicate","λ(d:Distribution(ℝ)). (massD(d)<2)∧true","Distribution(ℝ)→𝔹","λ(d:Distribution(ℝ)). (∫dx d[x])<2"),
	Case("PartialBooleanDensityPredicate","λ(d:Distribution(ℝ)).λ(y:ℝ). (0<densityAtD(d,y))∨undefined(𝔹)","Distribution(ℝ)→ℝ→𝔹","λ(d:Distribution(ℝ)). λ(y:{y:ℝ | 0<(d[y]//λ[y])}). true"),
	Case("CoverConstructionPartial","λ(f:ℝ→ℝ).defined(Λx.λ[(f(x))])","(ℝ→ℝ)→𝔹","λ(f:ℝ→ℝ). true"),
	Case("CoverConstructionOpaqueVector","λ(h:ℕ→((ℝ→ℝ)^1)).defined(inverseCoverD(h(0)))","(ℕ→(ℝ→ℝ)^1)→𝔹","λ(h:ℕ→(ℝ→ℝ)^1). holds((0∈domain(h)))"),
	Case("CoverConstructionMissingCoordinate","defined(Λx.λ[(undefined(ℝ))])","𝔹","true"),
	Case("CoverConstructionRepeated","λ(f:ℝ→ℝ).defined(inverseCoverD((λ(x:ℝ).f(x),λ(y:ℝ).f(y))))","(ℝ→ℝ)→𝔹","λ(f:ℝ→ℝ). true"),
	Case("CoverConstructionNowhere","defined(inverseCoverD(undefined((ℝ→ℝ)^1)))","𝔹","false"),
	Case("CoverConstructionPartialFunction","λ(h:ℕ→(ℝ→ℝ)).defined(inverseCoverD((h(0),)))","(ℕ→ℝ→ℝ)→𝔹","λ(h:ℕ→ℝ→ℝ). holds((0∈domain(h)))"),
	Case("CoverConstructionInterior","defined(Λx.λ[[x<0]·x²])","𝔹","true"),
	Case("CoverConstructionJump","defined(Λx.λ[[0<x]·(x+1)])","𝔹","true"),
	Case("CoverConstructionCorner","defined(Λx.λ[abs(x)])","𝔹","true"),
	Case("CoverConstructionCornerDensity","densityAtD(Λx.λ[abs(x)],0)","ℝ","undefined(ℝ)"),
	Case("CoverConstructionRestrictedUnknown","λ(f:ℝ→ℝ).defined(inversePartD(λ(z:ℝ).undefined(𝔹),(λ(x:ℝ).f(x),)))","(ℝ→ℝ)→𝔹","λ(f:ℝ→ℝ). defined(Λ(x:ℝ). λ[f(x) | z. undefined(𝔹)])"),
	Case("CoverConstructionRestrictedJump","defined(inversePartD(λ(z:ℝ).undefined(𝔹),(λ(x:ℝ).[0<x]·(x+1),)))","𝔹","false"),
	Case("CoverConstructionRestrictedSmooth","defined(inversePartD(λ(z:ℝ).undefined(𝔹),(λ(x:ℝ).sin(x),)))","𝔹","true"),
	Case("ConstructorDomainPunctured","defined(Λx.[x≠0]·λ[x])","𝔹","true"),
	Case("ConstructorDomainMissingWeight","defined(Λx.undefined(ℝ)·λ[x])","𝔹","true"),
	Case("ConstructorDomainSquareCoordinate","defined(Λx.λ[(x^2)])","𝔹","true"),
	Case("ConstructorDomainMissingPoint","densityAtD(Λx.undefined(ℝ)·λ[x],0)","ℝ","undefined(ℝ)"),
	Case("ConstructorDomainAtomMissing","defined(weightD(λ(x:ℝ).undefined(ℝ),δ((0:ℝ))))","𝔹","false"),
	Case("ConstructorDomainIntegral","λ(h:ℕ→(ℝ→Distribution(ℕ))).defined(integralD(h(0)))","(ℕ→ℝ→Distribution(ℕ))→𝔹","λ(h:ℕ→ℝ→Distribution(ℕ)). holds((0∈domain(h)))"),
	Case("ConstructorDomainRealIntegral","defined(integralD(λ(x:ℝ).undefined(Distribution(ℝ))))","𝔹","true"),
	Case("ConstructorDomainIntegerSum","λ(h:ℕ→(ℤ→Distribution(ℝ))).defined(sumD(h(0)))","(ℕ→ℤ→Distribution(ℝ))→𝔹","λ(h:ℕ→ℤ→Distribution(ℝ)). holds((0∈domain(h)))"),
	Case("ConstructorDomainNaturalSum","defined(sumD(λ(i:ℕ).undefined(Distribution(ℕ))))","𝔹","true"),
	Case("ConstructorDomainPushforward","λ(h:ℕ→(ℝ→ℕ)).defined(pushforwardOnD(λ(x:ℝ).undefined(𝔹),h(0)))","(ℕ→ℝ→ℕ)→𝔹","λ(h:ℕ→ℝ→ℕ). holds((0∈domain(h)))"),
	Case("ConstructorDomainRealPushforward","defined(pushforwardOnD(λ(x:ℝ).undefined(𝔹),λ(x:ℝ).undefined(ℝ)))","𝔹","true"),
	Case("ConstructorDomainRadius","λ(h:ℕ→ℝ).defined(radiusImageD(h(0),λ(x:ℝ).undefined(ℝ)))","(ℕ→ℝ)→𝔹","λ(h:ℕ→ℝ). holds((0∈domain(h)))"),
	Case("ConstructorDomainBindLebesgue","λ(h:ℕ→(ℝ→Distribution(ℕ))).defined(bindD(lebesgueD(),h(0)))","(ℕ→ℝ→Distribution(ℕ))→𝔹","λ(h:ℕ→ℝ→Distribution(ℕ)). holds((0∈domain(h)))"),
	Case("ConstructorDomainBindLebesgueReal","λ(h:ℕ→(ℝ→Distribution(ℝ))).defined(bindD(lebesgueD(),h(0)))","(ℕ→ℝ→Distribution(ℝ))→𝔹","λ(h:ℕ→ℝ→Distribution(ℝ)). holds((0∈domain(h)))"),
	Case("ConstructorDomainWeightPartial","λ(h:ℕ→(ℝ→ℝ)).defined(weightD(h(0),lebesgueD()))","(ℕ→ℝ→ℝ)→𝔹","λ(h:ℕ→ℝ→ℝ). holds((0∈domain(h)))"),
	Case("ConstructorDomainOpaque","λ(d:Distribution(ℝ)).defined(weightD(λ(x:ℝ).undefined(ℝ),d))","Distribution(ℝ)→𝔹","λ(d:Distribution(ℝ)). defined(Λ(x:ℝ). (undefined(ℝ))·d[x])"),
	Case("ConstructorDomainPuncturedAway","(λ(y:ℝ).(λ(d:{r:Distribution(ℝ) | (r[y]//λ[y])=0}).(1:ℝ))(Λx.[x≠0]·λ[x]))(1)","ℝ","undefined(ℝ)"),
	Case("RefinedDistributionMass","λ(d:{d:Distribution(ℝ) | (∫dx (d)[x])<2}). (7:ℝ)","Distribution(ℝ)→ℝ","λ(d:{d:Distribution(ℝ) | (∫dx d[x])<2}). (7:ℝ)"),
	Case("RefinedDistributionDirac","(λ(d:{d:Distribution(ℝ) | (∫dx (d)[x])<2}). (7:ℝ))(δ((0:ℝ)))","ℝ","7"),
	Case("RefinedDistributionHeavy","(λ(d:{d:Distribution(ℝ) | (∫dx (d)[x])<2}). (7:ℝ))(scaleD(2,δ((0:ℝ))))","ℝ","undefined(ℝ)"),
	Case("RefinedDistributionDensity","λ(y:ℝ).λ(d:{r:Distribution(ℝ) | 0<(r[y]//λ[y])}).y","ℝ→Distribution(ℝ)→ℝ","λ(y:ℝ). λ(d:{r:Distribution(ℝ) | 0<(r[y]//λ[y])}). y"),
	Case("RefinedDistributionShadowing","λ(x:ℝ).λ(d:{r:Distribution(ℝ) | (∫dx r[x])<x}).x","ℝ→Distribution(ℝ)→ℝ","λ(x:ℝ). λ(d:{r:Distribution(ℝ) | (∫dx1 r[x1])<x}). x"),
	Case("RefinedDistributionDependentDensity","λ(f:ℝ→Distribution(ℝ)).λ(y:ℝ).densityAtD(f(y),y)","(ℝ→Distribution(ℝ))→ℝ→ℝ","λ(f:ℝ→Distribution(ℝ)). λ(y:ℝ). densityAtD(f(y),y)"),
	Case("RefinedDistributionPartialQuery","λ(h:ℕ→ℝ).λ(d:Distribution(ℝ)).densityAtD(d,h(0))","(ℕ→ℝ)→Distribution(ℝ)→ℝ","λ(h:ℕ→ℝ). λ(d:Distribution(ℝ)). densityAtD(d,h(0))"),
	Case("RefinedDistributionNatural","λ(d:{r:Distribution(ℕ) | (∫(n:ℕ).r[n])<2}).(1:ℝ)","Distribution(ℕ)→ℝ","λ(d:{r:Distribution(ℕ) | (∫(x:ℕ). r[x])<2}). (1:ℝ)"),
	Case("RefinedDistributionNested","λ(d:{q:{r:Distribution(ℝ) | (∫dx r[x])<2} | 0<(∫dy q[y])}).(3:ℝ)","Distribution(ℝ)→ℝ","λ(d:{q:Distribution(ℝ) | (∫dx q[x])<2∧0<(∫dx q[x])}). (3:ℝ)"),
	Case("RefinedDistributionSet","{d:{r:Distribution(ℝ) | (∫dx r[x])<2} | true}","Set(Distribution(ℝ))","{d:Distribution(ℝ) | holds((∫dx d[x])<2)}"),
	Case("RefinedDistributionContinuousHole","(λ(y:ℝ).(λ(d:{r:Distribution(ℝ) | (r[y]//λ[y])=0}).(1:ℝ))(Λx.[x≠0]·λ[x]))(0)","ℝ","1"),
	Case("RefinedDistributionHigherState","μ(f:Distribution(ℝ)→ℝ).λ(d:Distribution(ℝ)).if massD(d)<2 then 7 else f(if 0<massD(d) then d else undefined(Distribution(ℝ)))","Distribution(ℝ)→ℝ","λ(d:{d:Distribution(ℝ) | (∫dx d[x])<2}). (7:ℝ)"),
	Case("RefinedDistributionDomain","domain(λ(d:{r:Distribution(ℝ) | (∫dx r[x])<2}).(1:ℝ))","Set(Distribution(ℝ))","{d:Distribution(ℝ) | holds((∫dx d[x])<2)}"),
	Case("KernelForwardAdd","massD((μ(f:ℕ→Distribution(ℝ)).λ(x:ℕ).f(x+1))(4))","ℝ","0"),
	Case("KernelForwardPolynomial","massD((μ(f:ℕ→Distribution(ℝ)).λ(x:ℕ).f(x*x+2*x+1))(7))","ℝ","0"),
	Case("KernelForwardBranch","massD((μ(f:ℕ→Distribution(ℝ)).λ(x:ℕ).f(if x<4 then 2*x else x+2))(3))","ℝ","0"),
	Case("KernelForwardCosine","massD((μ(f:ℝ→Distribution(ℕ→ℕ)).λ(x:ℝ).f(cos(x)))(1/2))","ℝ","0"),
	Case("KernelForwardNegate","massD((μ(f:𝔹→Distribution(Distribution(ℕ))).λ(x:𝔹).f(!x))(true))","ℝ","0"),
	Case("KernelForwardConstant","massD((μ(f:ℕ→Distribution(ℝ)).λ(x:ℕ).f(7))(42))","ℝ","0"),
	Case("KernelForwardMissingConstant","massD((μ(f:ℕ→Distribution(ℝ)).λ(x:ℕ).f(guard(false,7)))(0))","ℝ","undefined(ℝ)"),
	Case("KernelForwardCapture","λ(a:ℕ).massD((μ(f:ℕ→Distribution(ℝ)).λ(x:ℕ).f(a))(0))","ℕ→ℝ","λ(a:ℕ). (0:ℝ)"),
	Case("KernelForwardPartialCapture","λ(a:ℕ).massD((μ(f:ℕ→Distribution(ℝ)).λ(x:ℕ).f(a sub 1))(4))","ℕ→ℝ","λ(a:{a:ℕ | a≠0}). (0:ℝ)"),
	Case("KernelForwardSub","massD((μ(f:ℕ→Distribution(ℝ)).λ(x:ℕ).f(x sub 1))(3))","ℝ","undefined(ℝ)"),
	Case("KernelForwardSubStride","massD((μ(f:ℕ→Distribution(ℝ)).λ(x:ℕ).f(x sub 3))(1000))","ℝ","undefined(ℝ)"),
	Case("KernelForwardMissingArgument","massD((μ(f:ℕ→Distribution(ℝ)).λ(x:ℕ).f(x+1))(undefined(ℕ)))","ℝ","undefined(ℝ)"),
	Case("KernelForwardUnknown","λ(g:ℕ→ℕ).μ(f:ℕ→Distribution(ℝ)).λ(x:ℕ).f(g(x))","(ℕ→ℕ)→ℕ→Distribution(ℝ)"),
	Case("KernelForwardHole","μ(f:ℕ→Distribution(ℝ)).λ(x:ℕ).f(guard(x≠2,x+1))","ℕ→Distribution(ℝ)"),
	Case("KernelHoleBelow","massD((μ(f:ℕ→Distribution(ℝ)).λ(x:ℕ).f(guard(x≠2,x+1)))(0))","ℝ","undefined(ℝ)"),
	Case("KernelHoleAt","massD((μ(f:ℕ→Distribution(ℝ)).λ(x:ℕ).f(guard(x≠2,x+1)))(2))","ℝ","undefined(ℝ)"),
	Case("KernelHoleAbove","massD((μ(f:ℕ→Distribution(ℝ)).λ(x:ℕ).f(guard(x≠2,x+1)))(3))","ℝ","0"),
	Case("KernelHolePairBelow","massD((μ(f:ℕ→Distribution(ℝ)).λ(x:ℕ).f(guard(x≠2∧x≠5,x+1)))(3))","ℝ","undefined(ℝ)"),
	Case("KernelHolePairAbove","massD((μ(f:ℕ→Distribution(ℝ)).λ(x:ℕ).f(guard(x≠2∧x≠5,x+1)))(6))","ℝ","0"),
	Case("KernelHoleWindow","μ(f:ℕ→Distribution(ℝ)).λ(x:ℕ).f(guard(x<2∨5<x,x+1))","ℕ→Distribution(ℝ)"),
	Case("KernelHoleMissing","massD((μ(f:ℕ→Distribution(ℝ)).λ(x:ℕ).f(guard(if x=4 then undefined(𝔹) else true,x+1)))(1))","ℝ","undefined(ℝ)"),
	Case("KernelHoleMissingAbove","massD((μ(f:ℕ→Distribution(ℝ)).λ(x:ℕ).f(guard(if x=4 then undefined(𝔹) else true,x+1)))(5))","ℝ","0"),
	Case("KernelHoleAtZero","massD((μ(f:ℕ→Distribution(ℕ→ℕ)).λ(x:ℕ).f(guard(x≠0,1+x)))(1))","ℝ","0"),
	Case("KernelHoleFirstLive","massD((μ(f:ℕ→Distribution(ℝ)).λ(x:ℕ).f(guard(5≤x,x+1)))(5))","ℝ","0"),
	Case("KernelHoleBeforeLive","massD((μ(f:ℕ→Distribution(ℝ)).λ(x:ℕ).f(guard(5≤x,x+1)))(4))","ℝ","undefined(ℝ)"),
	Case("KernelHoleLarge","massD((μ(f:ℕ→Distribution(ℝ)).λ(x:ℕ).f(guard(x≠1000000000,x+1)))(0))","ℝ","undefined(ℝ)"),
	Case("KernelHoleCapturedBelow","λ(p:ℕ→𝔹).μ(f:ℕ→Distribution(ℝ)).λ(x:ℕ).f(guard((5<x)∨(x≠5∧p(x)),x+1))","(ℕ→𝔹)→ℕ→Distribution(ℝ)","λ(p:ℕ→𝔹). λ(x:{x:ℕ | 6≤x}). Λ(x1:ℝ). 0"),
	Case("KernelHoleCaptured","λ(p:ℕ→𝔹).μ(f:ℕ→Distribution(ℝ)).λ(x:ℕ).f(guard(if x<5 then p(x) else x≠5,x+1))","(ℕ→𝔹)→ℕ→Distribution(ℝ)"),
	Case("KernelHoleUnbounded","μ(f:ℕ→Distribution(ℝ)).λ(x:ℕ).f(guard(x<9,x+1))","ℕ→Distribution(ℝ)","λ(x:ℕ). undefined(Distribution(ℝ))"),
	Case("KernelEqualSymbolic","λ(k:ℕ).μ(f:ℕ→Distribution(ℕ)).λ(n:ℕ).if n=k then δ(n) else f(n+2)","ℕ→ℕ→Distribution(ℕ)","λ(k:ℕ). λ(n:ℕ). Λ(x:ℕ). if n≤k∧k sub n≤divN(k sub n,2)·2 then δ(k)[x] else 0"),
	Case("KernelEqualUnit","λ(k:ℕ).μ(f:ℕ→Distribution(ℕ)).λ(n:ℕ).if k=n then δ(n) else f(n+1)","ℕ→ℕ→Distribution(ℕ)","λ(k:ℕ). λ(n:ℕ). Λ(x:ℕ). if n≤k then δ(k)[x] else 0"),
	Case("KernelEqualLanded","massD(weightD(λ(t:ℕ).(t:ℝ),(λ(k:ℕ).μ(f:ℕ→Distribution(ℕ)).λ(n:ℕ).if n=k then δ(n) else f(n+2))(8)(2)))","ℝ","8"),
	Case("KernelEqualSkipped","massD(weightD(λ(t:ℕ).(t:ℝ),(λ(k:ℕ).μ(f:ℕ→Distribution(ℕ)).λ(n:ℕ).if n=k then δ(n) else f(n+2))(8)(3)))","ℝ","0"),
	Case("KernelEqualPast","massD((λ(k:ℕ).μ(f:ℕ→Distribution(ℕ)).λ(n:ℕ).if n≠k then f(2+n) else δ(n))(4)(6))","ℝ","0"),
	Case("KernelEqualSame","massD(weightD(λ(t:ℕ).(t:ℝ),(λ(k:ℕ).μ(f:ℕ→Distribution(ℕ)).λ(n:ℕ).if k≠n then f(3+n) else δ(n))(7)(7)))","ℝ","7"),
	Case("KernelEqualOffset","massD(weightD(λ(t:ℕ).(t:ℝ),(λ(k:ℕ).μ(f:ℕ→Distribution(ℕ)).λ(n:ℕ).if 2+k=n then δ(n) else f(3+n))(9)(2)))","ℝ","11"),
	Case("KernelEqualMissing","defined((μ(f:ℕ→Distribution(ℕ)).λ(n:ℕ).if n=undefined(ℕ) then δ(n) else f(n+3))(1))","𝔹","false"),
	Case("KernelEqualHigher","λ(h:ℕ→ℕ).μ(f:ℕ→Distribution(ℕ)).λ(n:ℕ).if n=h(2) then δ(n) else f(2+n)","(ℕ→ℕ)→ℕ→Distribution(ℕ)","λ(h:ℕ→ℕ). λ(n:ℕ). Λ(x:ℕ). if n≤h(2)∧h(2) sub n≤divN(h(2) sub n,2)·2 then δ(h(2))[x] else 0"),
	Case("KernelEqualHigherMissing","defined((λ(h:ℕ→ℕ).μ(f:ℕ→Distribution(ℕ)).λ(n:ℕ).if n=h(2) then δ(n) else f(2+n))(λ(t:ℕ).undefined(ℕ))(1))","𝔹","false"),
	Case("KernelEqualCapturedLeaf","λ(d:ℕ→Distribution(ℕ)).λ(k:ℕ).μ(f:ℕ→Distribution(ℕ)).λ(n:ℕ).if n=k then d(n) else f(n+2)","(ℕ→Distribution(ℕ))→ℕ→ℕ→Distribution(ℕ)","λ(d:ℕ→Distribution(ℕ)). λ(k:ℕ). λ(n:ℕ). Λ(x:ℕ). if n≤k∧k sub n≤divN(k sub n,2)·2 then (d(k))[x] else 0"),
	Case("KernelEqualHole","λ(k:ℕ).μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).f(guard(k≠n,3+n))","ℕ→ℕ→Distribution(ℝ)","λ(k:ℕ). λ(n:{n:ℕ | ¬(n≤k∧k sub n≤divN(k sub n,3)·3)}). Λ(x:ℝ). 0"),
	Case("KernelEqualHoleHit","defined((λ(k:ℕ).μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).f(guard(k≠n,3+n)))(8)(2))","𝔹","false"),
	Case("KernelEqualHoleMiss","massD((λ(k:ℕ).μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).f(guard(k≠n,3+n)))(8)(1))","ℝ","0"),
	Case("KernelEqualHoleAbsent","defined((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).f(guard(n≠undefined(ℕ),n+3)))(1))","𝔹","false"),
	Case("KernelEqualSigned","massD((λ(k:ℕ).μ(f:ℕ→Distribution(ℕ)).λ(n:ℕ).if n=k then scaleD(-2,δ(n)) else f(2+n))(9)(1))","ℝ","-2"),
	Case("KernelEqualHoleDensity","densityAtD((λ(k:ℕ).μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if k=n then (Λx.[x≠(n:ℝ)]·λ[x]) else f(2+n))(8)(2),8)","ℝ","0"),
	Case("KernelEqualOtherDensity","densityAtD((λ(k:ℕ).μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if k=n then (Λx.[x≠(n:ℝ)]·λ[x]) else f(2+n))(8)(2),1)","ℝ","1"),
	Case("KernelEqualDependency","λ(h:ℕ→ℕ).μ(f:ℕ→Distribution(ℕ)).λ(n:ℕ).if n=h(n) then δ(n) else f(n+2)","(ℕ→ℕ)→ℕ→Distribution(ℕ)"),
	Case("KernelResetBool","μ(f:𝔹→Distribution(ℝ)).λ(z:𝔹).if z then δ(7) else f(true)","𝔹→Distribution(ℝ)","λ(z:𝔹). δ((7:ℝ))"),
	Case("KernelResetReturn","(μ(f:𝔹→Distribution(ℝ)).λ(z:𝔹).if z then δ(7) else f(true))(false)","Distribution(ℝ)","δ((7:ℝ))"),
	Case("KernelResetSilent","massD((μ(f:𝔹→Distribution(ℝ)).λ(z:𝔹).if z then δ(7) else f(false))(false))","ℝ","0"),
	Case("KernelResetAlready","massD((μ(f:𝔹→Distribution(ℝ)).λ(z:𝔹).if z then δ(7) else f(false))(true))","ℝ","1"),
	Case("KernelResetMissingTarget","massD((μ(f:𝔹→Distribution(ℝ)).λ(z:𝔹).if z then scaleD(-3,δ(7)) else f(undefined(𝔹)))(false))","ℝ","undefined(ℝ)"),
	Case("KernelResetUnusedTarget","massD((μ(f:𝔹→Distribution(ℝ)).λ(z:𝔹).if z then scaleD(-3,δ(7)) else f(undefined(𝔹)))(true))","ℝ","-3"),
	Case("KernelResetCaptured","λ(a:ℕ).μ(f:ℕ→Distribution(ℝ)).λ(z:ℕ).if z≤2 then δ((z:ℝ)) else f(a)","ℕ→ℕ→Distribution(ℝ)","λ(a:ℕ). λ(z:ℕ). Λ(x:ℝ). if z≤2 then δ((z:ℝ))[x] else (guard(defined(a),Λ(x:ℝ). if a≤2 then δ((a:ℝ))[x] else 0))[x]"),
	Case("KernelResetCapturedHit","((λ(a:ℕ).μ(f:ℕ→Distribution(ℝ)).λ(z:ℕ).if z≤2 then δ((z:ℝ)) else f(a))(1))(6)","Distribution(ℝ)","δ((1:ℝ))"),
	Case("KernelResetCapturedMiss","massD(((λ(a:ℕ).μ(f:ℕ→Distribution(ℝ)).λ(z:ℕ).if z≤2 then δ((z:ℝ)) else f(a))(4))(6))","ℝ","0"),
	Case("KernelResetCapturedGuard","λ(p:ℕ→𝔹).μ(f:ℕ→Distribution(ℝ)).λ(z:ℕ).if p(z) then δ((z:ℝ)) else f(2)","(ℕ→𝔹)→ℕ→Distribution(ℝ)","λ(p:ℕ→𝔹). λ(z:ℕ). Λ(x:ℝ). if p(z) then δ((z:ℝ))[x] else if p(2) then δ(2)[x] else 0"),
	Case("KernelResetGuardMissing","defined(((λ(p:ℕ→𝔹).μ(f:ℕ→Distribution(ℝ)).λ(z:ℕ).if p(z) then δ((z:ℝ)) else f(2))(λ(n:ℕ).guard(n≠2,false)))(3))","𝔹","false"),
	Case("KernelResetReturnMissing","defined((μ(f:ℕ→Distribution(ℝ)).λ(z:ℕ).if z=0 then undefined(Distribution(ℝ)) else f(0))(2))","𝔹","false"),
	Case("KernelResetFlipped","(μ(f:ℕ→Distribution(ℝ)).λ(z:ℕ).if 2≤z then f(1) else δ((z:ℝ)))(5)","Distribution(ℝ)","δ((1:ℝ))"),
	Case("KernelResetRealHole","densityAtD((μ(f:ℝ→Distribution(ℝ)).λ(z:ℝ).if z=0 then (Λx.[x≠z]·λ[x]) else f(0))(3),0)","ℝ","0"),
	Case("KernelResetRealRegular","densityAtD((μ(f:ℝ→Distribution(ℝ)).λ(z:ℝ).if z=0 then (Λx.[x≠z]·λ[x]) else f(0))(3),1)","ℝ","1"),
	Case("KernelResetDistState","(μ(f:Distribution(ℝ)→Distribution(ℝ)).λ(z:Distribution(ℝ)).if 1≤massD(z) then z else f(δ(4)))(zeroD(ℝ))","Distribution(ℝ)","δ((4:ℝ))"),
	Case("KernelResetNested","(μ(f:𝔹→Distribution(Distribution(ℝ))).λ(z:𝔹).if z then δ(δ((4:ℝ))) else f(true))(false)","Distribution(Distribution(ℝ))","δ(δ((4:ℝ)))"),
	Case("KernelResetInfiniteCap","massD((μ(f:ℕ→Distribution(ℝ)).λ(z:ℕ).if z=1 then δ(3) else f(1000000000))(0))","ℝ","0"),
	Case("KernelRetractAbs","μ(f:ℝ→Distribution(ℝ)).λ(z:ℝ).if 1≤z then δ(z) else f(abs(z))","ℝ→Distribution(ℝ)","λ(z:ℝ). Λ(x:ℝ). if 1≤z then δ(z)[x] else if z≤-1∨1≤z then δ(abs(z))[x] else 0"),
	Case("KernelRetractAbsLanding","(μ(f:ℝ→Distribution(ℝ)).λ(z:ℝ).if 1≤z then δ(z) else f(abs(z)))(-2)","Distribution(ℝ)","δ((2:ℝ))"),
	Case("KernelRetractAbsSilent","massD((μ(f:ℝ→Distribution(ℝ)).λ(z:ℝ).if 1≤z then δ(z) else f(abs(z)))(1/2))","ℝ","0"),
	Case("KernelRetractAbsZero","massD((μ(f:ℝ→Distribution(ℝ)).λ(z:ℝ).if 0<z then δ(z) else f(abs(z)))(0))","ℝ","0"),
	Case("KernelRetractAbsOriginal","(μ(f:ℝ→Distribution(ℝ)).λ(z:ℝ).if 1≤z then δ(z) else f(abs(z)))(3)","Distribution(ℝ)","δ((3:ℝ))"),
	Case("KernelRetractClamp","(μ(f:ℝ→Distribution(ℝ)).λ(z:ℝ).if 0≤z then δ(z) else f(if z<0 then 0 else z))(-4)","Distribution(ℝ)","δ((0:ℝ))"),
	Case("KernelRetractClampSigned","massD((μ(f:ℝ→Distribution(ℝ)).λ(z:ℝ).if z=0 then scaleD(-2,δ(z)) else f(if z<0 then 0 else z))(-2))","ℝ","-2"),
	Case("KernelRetractClampSilent","massD((μ(f:ℝ→Distribution(ℝ)).λ(z:ℝ).if z=0 then scaleD(-2,δ(z)) else f(if z<0 then 0 else z))(2))","ℝ","0"),
	Case("KernelRetractDensity","densityAtD((μ(f:ℝ→Distribution(ℝ)).λ(z:ℝ).if 1≤z then (Λx.[x≠z]·λ[x]) else f(abs(z)))(-2),2)","ℝ","0"),
	Case("KernelRetractNegativeControl","(μ(f:ℕ→Distribution(ℝ)).λ(z:ℕ).if z=0 then δ(2) else f(z sub 1))(4)","Distribution(ℝ)","δ((2:ℝ))"),
	Case("KernelRetractSquareControl","μ(f:ℝ→Distribution(ℝ)).λ(z:ℝ).if z=4 then δ(z) else f(z^2)","ℝ→Distribution(ℝ)"),
	Case("KernelRetractPair","μ(f:(ℕ×𝔹)→Distribution(ℝ)).λ(z:ℕ×𝔹).if get(z,1) then δ((get(z,0):ℝ)) else f((get(z,0),true))","ℕ×𝔹→Distribution(ℝ)"),
	Case("KernelRetractPairLanding","(μ(f:(ℕ×𝔹)→Distribution(ℝ)).λ(z:ℕ×𝔹).if get(z,1) then δ((get(z,0):ℝ)) else f((get(z,0),true)))((7,false))","Distribution(ℝ)","δ((7:ℝ))"),
	Case("KernelRetractPairReturn","(μ(f:(ℕ×𝔹)→Distribution(ℝ)).λ(z:ℕ×𝔹).if get(z,1) then δ((get(z,0):ℝ)) else f((get(z,0),false)))((7,true))","Distribution(ℝ)","δ((7:ℝ))"),
	Case("KernelRetractPairSilent","massD((μ(f:(ℕ×𝔹)→Distribution(ℝ)).λ(z:ℕ×𝔹).if get(z,1) then δ((get(z,0):ℝ)) else f((get(z,0),false)))((7,false)))","ℝ","0"),
	Case("KernelRetractDiagonal","(μ(f:(ℕ×ℕ)→Distribution(ℝ)).λ(z:ℕ×ℕ).if get(z,0)=get(z,1) then δ((get(z,0):ℝ)) else f((get(z,1),get(z,1))))((4,9))","Distribution(ℝ)","δ((9:ℝ))"),
	Case("KernelPathCountdown","(μ(f:ℕ→Distribution(ℝ)).λ(z:ℕ).if z=0 then δ(11) else f(z sub 1))(5)","Distribution(ℝ)","δ((11:ℝ))"),
	Case("KernelPathStrideReturn","massD((μ(f:ℕ→Distribution(ℝ)).λ(z:ℕ).if z=0 then δ(3) else f(z sub 2))(10))","ℝ","1"),
	Case("KernelPathStrideMissing","massD((μ(f:ℕ→Distribution(ℝ)).λ(z:ℕ).if z=0 then δ(3) else f(z sub 2))(7))","ℝ","undefined(ℝ)"),
	Case("KernelPathSquareHit","(μ(f:ℝ→Distribution(ℝ)).λ(z:ℝ).if z=4 then δ(z) else f(z^2))(-2)","Distribution(ℝ)","δ((4:ℝ))"),
	Case("KernelPathSquareLater","(μ(f:ℝ→Distribution(ℝ)).λ(z:ℝ).if z=16 then δ(z) else f(z^2))(-2)","Distribution(ℝ)","δ((16:ℝ))"),
	Case("KernelPathInitialMissing","defined((μ(f:ℕ→Distribution(ℝ)).λ(z:ℕ).if z=0 then δ(11) else f(z sub 1))(undefined(ℕ)))","𝔹","false"),
	Case("KernelPathTestMissing","defined((μ(f:ℕ→Distribution(ℝ)).λ(z:ℕ).if guard(z≠2,z=0) then δ(3) else f(z sub 1))(4))","𝔹","false"),
	Case("KernelPathBool","(μ(f:𝔹→Distribution(Distribution(ℝ))).λ(z:𝔹).if z then δ(δ((7:ℝ))) else f(¬z))(false)","Distribution(Distribution(ℝ))","δ(δ((7:ℝ)))"),
	Case("KernelPathUnknown","λ(h:ℕ→ℕ).μ(f:ℕ→Distribution(ℝ)).λ(z:ℕ).if z=0 then δ((z:ℝ)) else f(h(z))","(ℕ→ℕ)→ℕ→Distribution(ℝ)","λ(h:ℕ→ℕ). μ(f:ℕ→Distribution(ℝ)). λ(z:ℕ). Λ(x:ℝ). if z=0 then δ((z:ℝ))[x] else (f(h(z)))[x]"),
	Case("KernelPathHigherMissing","defined(((λ(h:ℕ→ℕ).μ(f:ℕ→Distribution(ℝ)).λ(z:ℕ).if z=0 then δ((z:ℝ)) else f(h(z)))(λ(z:ℕ).undefined(ℕ)))(5))","𝔹","false"),
	Case("KernelPathHigherDone","((λ(h:ℕ→ℕ).μ(f:ℕ→Distribution(ℝ)).λ(z:ℕ).if z=0 then δ((z:ℝ)) else f(h(z)))(λ(z:ℕ).undefined(ℕ)))(0)","Distribution(ℝ)","δ((0:ℝ))"),
	Case("KernelPathDiffuseHole","densityAtD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n=0 then (Λx.[x≠0]·λ[x]) else f(n sub 1))(4),0)","ℝ","0"),
	Case("KernelPathDiffuseRegular","densityAtD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n=0 then (Λx.[x≠0]·λ[x]) else f(n sub 1))(4),3)","ℝ","1"),
	Case("KernelPathBudget","(μ(f:ℕ→Distribution(ℝ)).λ(z:ℕ).if z=0 then δ(11) else f(z sub 1))(1000000)","Distribution(ℝ)","δ((11:ℝ))"),
	Case("KernelCycleTwo","massD((μ(f:ℝ→Distribution(ℝ)).λ(z:ℝ).if z=5 then δ(z) else f(-z))(3))","ℝ","0"),
	Case("KernelCycleTwoDensity","densityAtD((μ(f:ℝ→Distribution(ℝ)).λ(z:ℝ).if z=5 then δ(z) else f(-z))(-4),0)","ℝ","0"),
	Case("KernelCycleOne","massD((μ(f:ℝ→Distribution(ℝ)).λ(z:ℝ).if 1≤z then δ(z) else f(-z))(0))","ℝ","0"),
	Case("KernelCycleAtReturn","massD((μ(f:ℝ→Distribution(ℝ)).λ(z:ℝ).if z=5 then δ(z) else f(-z))(-5))","ℝ","1"),
	Case("KernelCycleThree","massD((μ(f:ℕ→Distribution(ℝ)).λ(z:ℕ).if z=99 then δ(9) else f(if z<2 then z+1 else if z=2 then 0 else if z=7 then 0 else z+1))(0))","ℝ","0"),
	Case("KernelCyclePrefix","massD((μ(f:ℕ→Distribution(ℝ)).λ(z:ℕ).if z=99 then δ(9) else f(if z<2 then z+1 else if z=2 then 0 else if z=7 then 0 else z+1))(7))","ℝ","0"),
	Case("KernelCycleCanReturn","massD((μ(f:ℕ→Distribution(ℝ)).λ(z:ℕ).if z=99 then δ(9) else f(if z<2 then z+1 else if z=2 then 0 else if z=7 then 0 else z+1))(98))","ℝ","1"),
	Case("KernelCyclePrefixAtReturn","massD((μ(f:ℕ→Distribution(ℝ)).λ(z:ℕ).if z=99 then δ(9) else f(if z<2 then z+1 else if z=2 then 0 else if z=7 then 0 else z+1))(99))","ℝ","1"),
	Case("KernelCycleMissing","massD((μ(f:ℕ→Distribution(ℝ)).λ(z:ℕ).if guard(z≠2,z=99) then δ(9) else f(if z<2 then z+1 else if z=2 then 0 else if z=7 then 0 else z+1))(0))","ℝ","undefined(ℝ)"),
	Case("KernelCycleExit","massD((μ(f:ℕ→Distribution(ℝ)).λ(z:ℕ).if z=1 then scaleD(-2,δ(4)) else f(if z<2 then z+1 else if z=2 then 0 else if z=7 then 0 else z+1))(0))","ℝ","-2"),
	Case("KernelCycleCaptured","λ(a:ℕ).μ(f:(ℕ×ℕ)→Distribution(ℝ)).λ(z:ℕ×ℕ).if get(z,0)=get(z,1) then δ((get(z,1):ℝ)) else f((get(z,0),a))","ℕ→ℕ^2→Distribution(ℝ)","λ(a:ℕ). μ(f:ℕ^2→Distribution(ℝ)). λ(z:ℕ^2). Λ(x:ℝ). if (get(z,0))=(get(z,1)) then δ(((get(z,1)):ℝ))[x] else (f((get(z,0),a)))[x]"),
	Case("KernelCycleCapturedSilent","massD(((λ(a:ℕ).μ(f:(ℕ×ℕ)→Distribution(ℝ)).λ(z:ℕ×ℕ).if get(z,0)=get(z,1) then δ((get(z,1):ℝ)) else f((get(z,0),a)))(4))((7,2)))","ℝ","0"),
	Case("KernelCycleCapturedReturn","((λ(a:ℕ).μ(f:(ℕ×ℕ)→Distribution(ℝ)).λ(z:ℕ×ℕ).if get(z,0)=get(z,1) then δ((get(z,1):ℝ)) else f((get(z,0),a)))(7))((7,2))","Distribution(ℝ)","δ((7:ℝ))"),
	Case("KernelCycleGrowth","(μ(f:ℕ→Distribution(ℝ)).λ(z:ℕ).if z=3 then δ(7) else f(z^2))(2)","Distribution(ℝ)"),
	Case("KernelDownUnit","μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n=0 then δ(9) else f(n sub 1)","ℕ→Distribution(ℝ)","λ(n:ℕ). δ((9:ℝ))"),
	Case("KernelDownBillion","(μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n=0 then δ(9) else f(n sub 1))(1000000000)","Distribution(ℝ)","δ((9:ℝ))"),
	Case("KernelDownCaptured","λ(k:ℕ).μ(f:ℕ→Distribution(ℕ)).λ(n:ℕ).if n=k then δ(n) else f(n sub 3)","ℕ→ℕ→Distribution(ℕ)","λ(k:ℕ). λ(n:{n:ℕ | k≤n∧n sub k≤divN(n sub k,3)·3}). δ(k)"),
	Case("KernelDownCapturedUnit","λ(k:ℕ).μ(f:ℕ→Distribution(ℕ)).λ(n:ℕ).if n=k then δ(n) else f(n sub 1)","ℕ→ℕ→Distribution(ℕ)","λ(k:ℕ). λ(n:{n:ℕ | k≤n}). δ(k)"),
	Case("KernelDownCapturedHit","massD(weightD(λ(t:ℕ).(t:ℝ),(λ(k:ℕ).μ(f:ℕ→Distribution(ℕ)).λ(n:ℕ).if n=k then δ(n) else f(n sub 3))(2)(11)))","ℝ","2"),
	Case("KernelDownCapturedSkipped","defined((λ(k:ℕ).μ(f:ℕ→Distribution(ℕ)).λ(n:ℕ).if n=k then δ(n) else f(n sub 3))(2)(12))","𝔹","false"),
	Case("KernelDownCapturedBelow","defined((λ(k:ℕ).μ(f:ℕ→Distribution(ℕ)).λ(n:ℕ).if n=k then δ(n) else f(n sub 3))(8)(2))","𝔹","false"),
	Case("KernelDownInitialReturn","massD(weightD(λ(t:ℕ).(t:ℝ),(λ(k:ℕ).μ(f:ℕ→Distribution(ℕ)).λ(n:ℕ).if n=k then δ(n) else f(n sub 3))(8)(8)))","ℝ","8"),
	Case("KernelDownReverse","massD(weightD(λ(t:ℕ).(t:ℝ),(λ(k:ℕ).μ(f:ℕ→Distribution(ℕ)).λ(n:ℕ).if k≠n then f(n sub 4) else δ(n))(1)(17)))","ℝ","1"),
	Case("KernelDownHigherMissing","defined((μ(f:ℕ→Distribution(ℕ)).λ(n:ℕ).if n=undefined(ℕ) then δ(n) else f(n sub 3))(6))","𝔹","false"),
	Case("KernelDownSigned","massD((λ(k:ℕ).μ(f:ℕ→Distribution(ℕ)).λ(n:ℕ).if n=k then scaleD(-4,δ(n)) else f(n sub 3))(5)(14))","ℝ","-4"),
	Case("KernelDownDiffuseHole","densityAtD((λ(k:ℕ).μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if k=n then (Λx.[x≠(n:ℝ)]·λ[x]) else f(n sub 2))(3)(17),3)","ℝ","0"),
	Case("KernelDownDiffuseRegular","densityAtD((λ(k:ℕ).μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if k=n then (Λx.[x≠(n:ℝ)]·λ[x]) else f(n sub 2))(3)(17),8)","ℝ","1"),
	Case("KernelDownHoleGuard","defined((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).f(guard(n≠2,n sub 3)))(10))","𝔹","false"),
	Case("KernelUniformSource","μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).addD(δ(3),scaleD(1/2,f(n+1)))","ℕ→Distribution(ℝ)","λ(n:ℕ). Λ(x:ℝ). 2·δ(3)[x]"),
	Case("KernelUniformMass","massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).addD(δ(3),scaleD(1/2,f(n+1))))(1000000000))","ℝ","2"),
	Case("KernelUniformMoment","massD(weightD(λ(x:ℝ).x,(μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).addD(δ(3),scaleD(1/2,f(n+1))))(1000000000)))","ℝ","6"),
	Case("KernelUniformSwapped","massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).addD(scaleD(1/2,f(7+n)),δ(3)))(1000000000))","ℝ","2"),
	Case("KernelUniformProbability","massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).addD(scaleD(1/2,δ(3)),scaleD(1/2,f(n+1))))(1000000000))","ℝ","1"),
	Case("KernelUniformZeroRate","massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).addD(δ(3),scaleD(0,f(n+1))))(1000000000))","ℝ","1"),
	Case("KernelUniformBool","massD((μ(f:𝔹→Distribution(ℝ)).λ(n:𝔹).addD(δ(3),scaleD(1/2,f(¬n))))(true))","ℝ","2"),
	Case("KernelUniformReal","massD((μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(δ(3),scaleD(1/2,f(abs(n)))))((-100)))","ℝ","2"),
	Case("KernelUniformNaturalOutput","massD((μ(f:ℕ→Distribution(ℕ)).λ(n:ℕ).addD(δ((3:ℕ)),scaleD(1/2,f(n+1))))(1000000000))","ℝ","2"),
	Case("KernelUniformNested","massD((μ(f:ℕ→Distribution(Distribution(ℝ))).λ(n:ℕ).addD(δ(Λx.[x≠0]·λ[x]),scaleD(1/2,f(n+1))))(1000000000))","ℝ","2"),
	Case("KernelUniformParameter","λ(q:ℝ).massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).addD(δ(3),scaleD(q,f(n+1))))(1000000000))","ℝ→ℝ","λ(q:{q:ℝ | 0≤q∧q<1}). (-q+1)⁻¹"),
	Case("KernelUniformUndefinedRate","massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).addD(δ(3),scaleD(undefined(ℝ),f(n+1))))(1000000000))","ℝ","undefined(ℝ)"),
	Case("KernelUniformUnbounded","massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).addD(δ(3),scaleD(1,f(n+1))))(1000000000))","ℝ","undefined(ℝ)"),
	Case("KernelUniformMissingNext","massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).addD(δ(3),scaleD(1/2,f(n sub 1))))(0))","ℝ","undefined(ℝ)"),
	Case("KernelUniformMissingAtZeroRate","massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).addD(δ(3),scaleD(0,f(n sub 1))))(0))","ℝ","undefined(ℝ)"),
	Case("KernelUniformUnknownUpdate","λ(h:ℕ→ℕ).μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).addD(δ(3),scaleD(1/2,f(h(n))))","(ℕ→ℕ)→ℕ→Distribution(ℝ)","λ(h:ℕ→ℕ). μ(f:ℕ→Distribution(ℝ)). λ(n:ℕ). Λ(x:ℝ). δ(3)[x]+(scaleD((1/2:ℝ),f(h(n))))[x]"),
	Case("KernelUniformAffineFunction","λ(i:ℕ).massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).addD(δ(3),scaleD(1/2,f(n+1))))(i))","ℕ→ℝ","λ(i:ℕ). (2:ℝ)"),
	Case("KernelAffinePathDown","μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).addD(δ(3),scaleD(1/2,f(n sub 3)))","ℕ→Distribution(ℝ)","λ(n:ℕ). undefined(Distribution(ℝ))"),
	Case("KernelAffinePathBillion","massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).addD(δ(3),scaleD(1/2,f(n sub 3))))(1000000000))","ℝ","undefined(ℝ)"),
	Case("KernelAffinePathZeroRate","massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).addD(δ(3),scaleD(0,f(guard(n<9,n+2)))))(1))","ℝ","undefined(ℝ)"),
	Case("KernelAffinePathBefore","massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).addD(δ(3),scaleD(1/2,f(guard(n≠1000000000,n+1)))))(7))","ℝ","undefined(ℝ)"),
	Case("KernelAffinePathAfter","massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).addD(δ(3),scaleD(1/2,f(guard(n≠1000000000,n+1)))))(1000000001))","ℝ","2"),
	Case("KernelAffinePathStrideHit","massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).addD(scaleD(1/2,f(guard(n≠8,3+n))),δ(3)))(2))","ℝ","undefined(ℝ)"),
	Case("KernelAffinePathStrideSkip","massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).addD(scaleD(1/2,f(guard(n≠8,3+n))),δ(3)))(1))","ℝ","2"),
	Case("KernelAffinePathStrideSource","μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).addD(scaleD(1/2,f(guard(n≠8,3+n))),δ(3))","ℕ→Distribution(ℝ)","λ(n:{n:ℕ | 9≤n∨n+3·divN(8 sub n,3)≤7}). Λ(x:ℝ). 2·δ(3)[x]"),
	Case("KernelAffinePathSkipMoment","massD(weightD(λ(x:ℝ).x,(μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).addD(scaleD(1/2,f(guard(n≠8,3+n))),δ(3)))(1)))","ℝ","6"),
	Case("KernelAffinePathReset","λ(h:ℕ→ℕ).massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).addD(δ(3),scaleD(1/2,f(h(3)))))(9))","(ℕ→ℕ)→ℝ","λ(h:{h:ℕ→ℕ | (3∈domain(h))}). (2:ℝ)"),
	Case("KernelAffinePathResetPresent","(λ(h:ℕ→ℕ).massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).addD(δ(3),scaleD(1/2,f(h(3)))))(9)))(λ(x:ℕ).x+1)","ℝ","2"),
	Case("KernelAffinePathResetMissing","(λ(h:ℕ→ℕ).massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).addD(δ(3),scaleD(1/2,f(h(3)))))(9)))(λ(x:ℕ).undefined(ℕ))","ℝ","undefined(ℝ)"),
	Case("KernelAffinePathPartialProbe","massD(weightD(λ(x:ℝ).undefined(ℝ),(μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).addD(scaleD(1/2,f(guard(n≠8,3+n))),δ(3)))(1)))","ℝ","undefined(ℝ)"),
	Case("KernelAffinePathZeroEmission","massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).addD(scaleD(0,δ(3)),scaleD(1/2,f(guard(n≠8,n+3)))))(2))","ℝ","undefined(ℝ)"),
	Case("KernelAffinePathNoEmission","massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).addD(scaleD(0,δ(3)),scaleD(1/2,f(guard(n≠8,n+3)))))(1))","ℝ","0"),
	Case("KernelAffinePathMissingRate","massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).addD(δ(3),scaleD(undefined(ℝ),f(guard(n≠8,n+3)))))(1))","ℝ","undefined(ℝ)"),
	Case("KernelAffinePathCaptured","λ(k:ℕ).μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).addD(δ(3),scaleD(1/2,f(guard(n≠k,n+2))))","ℕ→ℕ→Distribution(ℝ)","λ(k:ℕ). λ(n:{n:ℕ | ¬(n≤k∧k sub n≤divN(k sub n,2)·2)}). Λ(x:ℝ). 2·δ(3)[x]"),
	Case("KernelPresentTuple","λ(t:ℕ×ℝ).defined(t)","ℕ×ℝ→𝔹","λ(t:ℕ×ℝ). true"),
	Case("KernelPresentProjection","λ(t:ℕ×ℝ).defined(get(t,1))","ℕ×ℝ→𝔹","λ(t:ℕ×ℝ). true"),
	Case("KernelPresentPairUpdate","λ(t:ℕ×ℝ).defined((get(t,0)+1,get(t,1)))","ℕ×ℝ→𝔹","λ(t:ℕ×ℝ). true"),
	Case("KernelPresentFunction","λ(h:ℕ→ℕ).defined(h)","(ℕ→ℕ)→𝔹","λ(h:ℕ→ℕ). true"),
	Case("KernelPresentDistribution","λ(d:Distribution(ℝ)).seq(d,δ(3))","Distribution(ℝ)→Distribution(ℕ)","λ(d:Distribution(ℝ)). δ(3)"),
	Case("KernelPresentStillPartial","λ(h:ℕ→ℕ).defined(h(3))","(ℕ→ℕ)→𝔹","λ(h:ℕ→ℕ). holds((3∈domain(h)))"),
	Case("KernelPresentInnerScope","λ(t:ℕ×ℝ).λ(h:ℕ→ℕ).defined(h(get(t,0)))","ℕ×ℝ→(ℕ→ℕ)→𝔹","λ(t:ℕ×ℝ). λ(h:ℕ→ℕ). holds((get(t,0)∈domain(h)))"),
	Case("KernelPresentStrictArgument","(λ(t:ℕ×ℝ).defined(t))(undefined(ℕ×ℝ))","𝔹","undefined(𝔹)"),
	Case("KernelPresentTupleLoop","massD((μ(f:ℕ×ℝ→Distribution(ℝ)).λ(t:ℕ×ℝ).f((get(t,0)+1,get(t,1))))((1000000000,0)))","ℝ","0"),
	Case("KernelPresentTupleEmit","massD((μ(f:ℕ×ℝ→Distribution(ℝ)).λ(t:ℕ×ℝ).addD(δ(3),scaleD(1/2,f((get(t,0)+1,get(t,1))))))((1000000000,0)))","ℝ","2"),
	Case("KernelInvariantReal","μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(δ(abs(n)),scaleD(1/2,f(abs(n))))","ℝ→Distribution(ℝ)","λ(n:ℝ). Λ(x:ℝ). 2·δ(abs(n))[x]"),
	Case("KernelInvariantRealMass","massD((μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(δ(abs(n)),scaleD(1/2,f(abs(n)))))((-7)))","ℝ","2"),
	Case("KernelInvariantRealMoment","massD(weightD(λ(z:ℝ).z,(μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(δ(abs(n)),scaleD(1/2,f(abs(n)))))((-7))))","ℝ","14"),
	Case("KernelInvariantSquare","massD(weightD(λ(z:ℝ).z,(μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(scaleD(1/2,f(-n)),δ(n^2)))((-3))))","ℝ","18"),
	Case("KernelInvariantRate","massD((μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(δ(3),scaleD(1/(2+abs(n)),f(abs(n)))))((-2)))","ℝ","4/3"),
	Case("KernelInvariantTuple","μ(f:ℕ×ℝ→Distribution(ℝ)).λ(n:ℕ×ℝ).addD(δ(get(n,1)),scaleD(1/2,f((get(n,0)+1,get(n,1)))))","ℕ×ℝ→Distribution(ℝ)","λ(n:ℕ×ℝ). Λ(x:ℝ). 2·δ(get(n,1))[x]"),
	Case("KernelInvariantTupleMass","massD((μ(f:ℕ×ℝ→Distribution(ℝ)).λ(n:ℕ×ℝ).addD(δ(get(n,1)),scaleD(1/2,f((get(n,0)+1,get(n,1))))))((1000000000,7)))","ℝ","2"),
	Case("KernelInvariantTupleMoment","massD(weightD(λ(z:ℝ).z,(μ(f:ℕ×ℝ→Distribution(ℝ)).λ(n:ℕ×ℝ).addD(δ(get(n,1)),scaleD(1/2,f((get(n,0)+1,get(n,1))))))((1000000000,-7))))","ℝ","-14"),
	Case("KernelInvariantBoth","massD((μ(f:ℕ×ℝ→Distribution(ℝ)).λ(n:ℕ×ℝ).addD(δ(get(n,1)),scaleD(1/(2+abs(get(n,1))),f((get(n,0)+1,get(n,1))))))((7,2)))","ℝ","4/3"),
	Case("KernelInvariantBothMoment","massD(weightD(λ(z:ℝ).z,(μ(f:ℕ×ℝ→Distribution(ℝ)).λ(n:ℕ×ℝ).addD(δ(get(n,1)),scaleD(1/(2+abs(get(n,1))),f((get(n,0)+1,get(n,1))))))((7,-2))))","ℝ","-8/3"),
	Case("KernelInvariantMissingObs","massD(weightD(λ(z:ℝ).z,(μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(δ(abs(n)⁻¹),scaleD(1/2,f(abs(n)))))(0)))","ℝ","undefined(ℝ)"),
	Case("KernelInvariantMissingTransition","massD((μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(δ(abs(n)),scaleD(1/2,f(guard(n≠0,abs(n))))))(0))","ℝ","undefined(ℝ)"),
	Case("KernelInvariantDefinedTransition","massD(weightD(λ(z:ℝ).z,(μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(δ(abs(n)),scaleD(1/2,f(guard(n≠0,abs(n))))))((-3))))","ℝ","6"),
	Case("KernelInvariantVarying","μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).addD(δ((n:ℝ)),scaleD(1/2,f(n+2)))","ℕ→Distribution(ℝ)","μ(f:ℕ→Distribution(ℝ)). λ(n:ℕ). Λ(x:ℝ). δ((n:ℝ))[x]+(scaleD((1/2:ℝ),f(n+2)))[x]"),
	Case("KernelInvariantChangingRate","μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).addD(δ(3),scaleD(1/(2+(n:ℝ)),f(n+1)))","ℕ→Distribution(ℝ)","μ(f:ℕ→Distribution(ℝ)). λ(n:ℕ). Λ(x:ℝ). δ(3)[x]+(scaleD(((n+2)⁻¹:ℝ),f(n+1)))[x]"),
	Case("KernelLiveAbs","μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).f(guard(n≠0,abs(n)))","ℝ→Distribution(ℝ)","λ(n:{n:ℝ | n≠0}). Λ(x:ℝ). 0"),
	Case("KernelLiveAbsHole","massD((μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).f(guard(n≠0,abs(n))))(0))","ℝ","undefined(ℝ)"),
	Case("KernelLiveAbsNegative","massD((μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).f(guard(n≠0,abs(n))))((-3)))","ℝ","0"),
	Case("KernelLiveHalving","μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).f(guard(0<n,n/2))","ℝ→Distribution(ℝ)","λ(n:{n:ℝ | 0<n}). Λ(x:ℝ). 0"),
	Case("KernelLiveHalvingPositive","massD((μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).f(guard(0<n,n/2)))((1/1024)))","ℝ","0"),
	Case("KernelLiveHalvingBoundary","massD((μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).f(guard(0<n,n/2)))(0))","ℝ","undefined(ℝ)"),
	Case("KernelLiveReciprocal","μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).f(n⁻¹)","ℝ→Distribution(ℝ)","λ(n:{n:ℝ | n≠0}). Λ(x:ℝ). 0"),
	Case("KernelLiveReciprocalDefined","massD((μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).f(n⁻¹))((-3)))","ℝ","0"),
	Case("KernelLiveReciprocalMissing","massD((μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).f(n⁻¹))(0))","ℝ","undefined(ℝ)"),
	Case("KernelLiveClosedNegative","massD((μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).f(guard(n<0,-abs(n)-1)))((-9)))","ℝ","0"),
	Case("KernelLiveEmitting","massD((μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(δ(3),scaleD(1/2,f(guard(n≠0,abs(n))))))((-3)))","ℝ","2"),
	Case("KernelLiveEmittingHole","massD((μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(δ(3),scaleD(1/2,f(guard(n≠0,abs(n))))))(0))","ℝ","undefined(ℝ)"),
	Case("KernelLiveZeroWeightHole","massD((μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(δ(3),scaleD(0,f(guard(0<n,n/2)))))(0))","ℝ","undefined(ℝ)"),
	Case("KernelLiveZeroWeightInside","massD((μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(δ(3),scaleD(0,f(guard(0<n,n/2)))))(100))","ℝ","1"),
	Case("KernelLiveNotClosed","μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).f(guard(n≠0,n-1))","ℝ→Distribution(ℝ)","λ(n:{n:ℝ | n≠floorN(n)}). Λ(x:ℝ). 0"),
	Case("KernelLiveUnknownTransition","λ(h:ℝ→ℝ).μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).f(guard(n≠0,h(n)))","(ℝ→ℝ)→ℝ→Distribution(ℝ)","λ(h:ℝ→ℝ). μ(f:ℝ→Distribution(ℝ)). λ(n:ℝ). f(guard(n≠0,h(n)))"),
	Case("KernelPreservedGuard","μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(δ(abs(n)),scaleD(1/2,f(guard(n≠0,abs(n)))))","ℝ→Distribution(ℝ)","λ(n:{n:ℝ | n≠0}). Λ(x:ℝ). 2·δ(abs(n))[x]"),
	Case("KernelPreservedGuardHole","massD(weightD(λ(z:ℝ).z,(μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(δ(abs(n)),scaleD(1/2,f(guard(n≠0,abs(n))))))(0)))","ℝ","undefined(ℝ)"),
	Case("KernelPreservedGuardNegative","massD(weightD(λ(z:ℝ).z,(μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(δ(abs(n)),scaleD(1/2,f(guard(n≠0,abs(n))))))((-5))))","ℝ","10"),
	Case("KernelPreservedGuardPositive","massD(weightD(λ(z:ℝ).z,(μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(δ(abs(n)),scaleD(1/2,f(guard(n≠0,abs(n))))))(5)))","ℝ","10"),
	Case("KernelPreservedGuardSquare","massD(weightD(λ(z:ℝ).z,(μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(scaleD(1/2,f(guard(n≠0,-n))),δ(n^2)))((-3))))","ℝ","18"),
	Case("KernelPreservedGuardFlipHole","massD((μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(scaleD(1/2,f(guard(n≠0,-n))),δ(n^2)))(0))","ℝ","undefined(ℝ)"),
	Case("KernelPreservedGuardRate","massD((μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(δ(abs(n)),scaleD(1/(2+abs(n)),f(guard(n≠0,abs(n))))))((-2)))","ℝ","4/3"),
	Case("KernelPreservedGuardBoth","massD(weightD(λ(z:ℝ).z,(μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(δ(abs(n)),scaleD(1/(2+abs(n)),f(guard(n≠0,abs(n))))))((-2))))","ℝ","8/3"),
	Case("KernelPreservedGuardRateHole","massD((μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(δ(abs(n)),scaleD(1/(2+abs(n)),f(guard(n≠0,abs(n))))))(0))","ℝ","undefined(ℝ)"),
	Case("KernelPreservedPartialSeed","massD(weightD(λ(z:ℝ).z,(μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(δ(abs(n)⁻¹),scaleD(1/2,f(guard(n≠0,abs(n))))))((-4))))","ℝ","1/2"),
	Case("KernelPreservedChanging","μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(δ(n),scaleD(1/2,f(guard(n≠0,abs(n)))))","ℝ→Distribution(ℝ)","μ(f:ℝ→Distribution(ℝ)). λ(n:ℝ). Λ(x:ℝ). δ(n)[x]+(scaleD((1/2:ℝ),f(guard(n≠0,abs(n)))))[x]"),
	Case("KernelMovingCounter","massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).addD(δ((n:ℝ)),scaleD(1/2,f(n+3))))(1000000000))","ℝ","2"),
	Case("KernelMovingReal","massD((μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(δ(n),scaleD(1/2,f(n+1))))((-3)))","ℝ","2"),
	Case("KernelMovingNonlinear","massD((μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(δ(abs(n)+3),scaleD(1/2,f(1-n^2))))((3/5)))","ℝ","2"),
	Case("KernelMovingHigherOrder","massD((μ(f:ℕ→Distribution(ℕ→ℕ)).λ(n:ℕ).addD(δ(λ(k:ℕ).k+n),scaleD(1/2,f(n+2))))(1000000000))","ℝ","2"),
	Case("KernelMovingUnitRate","massD((μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(δ(n),scaleD(1,f(1-n^2))))(0))","ℝ","undefined(ℝ)"),
	Case("KernelMovingExplosive","massD((μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(δ(n),scaleD(2,f(1-n^2))))(0))","ℝ","undefined(ℝ)"),
	Case("KernelMovingNegative","massD((μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(δ(n),scaleD(-1/2,f(1-n^2))))(0))","ℝ","undefined(ℝ)"),
	Case("KernelMovingAbsentRate","massD((μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(δ(n),scaleD(undefined(ℝ),f(1-n^2))))(0))","ℝ","undefined(ℝ)"),
	Case("KernelMovingZero","massD((μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(δ(n),scaleD(0,f(1-n^2))))(0))","ℝ","1"),
	Case("KernelMovingParameter","λ(q:ℝ).massD((μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(δ(n),scaleD(q,f(1-n^2))))(0))","ℝ→ℝ","λ(q:{q:ℝ | 0≤q∧q<1}). (-q+1)⁻¹"),
	Case("KernelMovingMissingArgument","massD((μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(δ(n),scaleD(1/2,f(n+1))))(undefined(ℝ)))","ℝ","undefined(ℝ)"),
	Case("KernelMovingPartialInput","λ(h:ℕ→ℝ).massD((μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(δ(n),scaleD(1/2,f(n+1))))(h(2)))","(ℕ→ℝ)→ℝ","λ(h:{h:ℕ→ℝ | (2∈domain(h))}). (2:ℝ)"),
	Case("KernelMovingPartialRate","λ(h:ℝ→ℝ).massD((μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(δ(n),scaleD(h(3),f(1-n^2))))(0))","(ℝ→ℝ)→ℝ","λ(h:{h:ℝ→ℝ | 0≤h(3)∧h(3)<1}). (-h(3)+1)⁻¹"),
	Case("KernelMovingMissingEmission","massD((μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(δ(n⁻¹),scaleD(1/2,f(n+1))))(0))","ℝ","undefined(ℝ)"),
	Case("KernelMovingMissingStep","massD((μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(δ(n),scaleD(1/2,f(guard(n≠0,n+1)))))(0))","ℝ","undefined(ℝ)"),
	Case("KernelMovingVaryingRate","massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).addD(δ((n:ℝ)),scaleD(1/(2+(n:ℝ)),f(n+1))))(2))","ℝ","∫dx ((μ(f:ℕ→Distribution(ℝ)). λ(n:ℕ). Λ(x:ℝ). δ((n:ℝ))[x]+(scaleD(((n+2)⁻¹:ℝ),f(n+1)))[x])(2))[x]"),
	Case("KernelMovingDistribution","μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(δ(abs(n)+3),scaleD(1/2,f(1-n^2)))","ℝ→Distribution(ℝ)","μ(f:ℝ→Distribution(ℝ)). λ(n:ℝ). Λ(x:ℝ). δ(abs(n)+3)[x]+(scaleD((1/2:ℝ),f(-n^2+1)))[x]"),
	Case("KernelOrderMoving","massD((μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(scaleD(1/2,f(n+1)),δ(n)))(2))","ℝ","2"),
	Case("KernelOrderSource","μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(scaleD(1/2,f(n+1)),δ(n))","ℝ→Distribution(ℝ)","μ(f:ℝ→Distribution(ℝ)). λ(n:ℝ). Λ(x:ℝ). δ(n)[x]+(scaleD((1/2:ℝ),f(n+1)))[x]"),
	Case("KernelOrderNatMass","massD((μ(f:ℕ→Distribution(ℕ)).λ(n:ℕ).addD(scaleD(1/2,f(n+3)),δ(n)))(5))","ℝ","2"),
	Case("KernelOrderNatMoment","massD(weightD(λ(z:ℕ).(z:ℝ),(μ(f:ℕ→Distribution(ℕ)).λ(n:ℕ).addD(scaleD(1/2,f(n+3)),δ(n)))(5)))","ℝ","16"),
	Case("KernelOrderNatProbability","massD((μ(f:ℕ→Distribution(ℕ)).λ(n:ℕ).addD(scaleD(1/2,f(n+1)),scaleD(1/2,δ(n))))(10))","ℝ","1"),
	Case("KernelOrderGuarded","massD(weightD(λ(z:ℝ).z,(μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(scaleD(1/2,f(guard(n≠0,abs(n)))),δ(abs(n))))((-7))))","ℝ","14"),
	Case("KernelOrderMissingState","massD((μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(scaleD(1/2,f(guard(n≠0,abs(n)))),δ(abs(n))))(0))","ℝ","undefined(ℝ)"),
	Case("KernelOrderUndefinedInput","massD((μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(scaleD(1/2,f(n+1)),δ(n)))(undefined(ℝ)))","ℝ","undefined(ℝ)"),
	Case("KernelOrderNegative","massD((μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(scaleD(-1/2,f(n+1)),δ(n)))(0))","ℝ","undefined(ℝ)"),
	Case("KernelOrderMissingProbe","massD(weightD(λ(z:ℕ).undefined(ℝ),(μ(f:ℕ→Distribution(ℕ)).λ(n:ℕ).addD(scaleD(1/2,f(n+3)),δ(n)))(3)))","ℝ","undefined(ℝ)"),
	Case("KernelOrderChangingRate","μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).addD(scaleD(1/(2+(n:ℝ)),f(n+1)),δ((n:ℝ)))","ℕ→Distribution(ℝ)","μ(f:ℕ→Distribution(ℝ)). λ(n:ℕ). Λ(x:ℝ). δ((n:ℝ))[x]+(scaleD(((n+2)⁻¹:ℝ),f(n+1)))[x]"),
	Case("KernelOrderPartialTransition","μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(scaleD(1/2,f(guard(n≠0,n+1))),δ(n))","ℝ→Distribution(ℝ)","μ(f:ℝ→Distribution(ℝ)). λ(n:ℝ). Λ(x:ℝ). δ(n)[x]+(scaleD((1/2:ℝ),f(guard(n≠0,n+1))))[x]"),
	Case("KernelMovingWeightedProbability","massD((μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(scaleD(1/2,δ(abs(n))),scaleD(1/2,f(1-n^2))))((-3)))","ℝ","1"),
	Case("KernelMovingWeightedReverse","massD((μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(scaleD(1/2,f(1-n^2)),scaleD(1/2,δ(abs(n)))))((-3)))","ℝ","1"),
	Case("KernelMovingWeightedMass","massD((μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(scaleD(3,δ(abs(n))),scaleD(1/4,f(1-n^2))))((-3)))","ℝ","4"),
	Case("KernelMovingWeightedZero","massD((μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(scaleD(0,δ(abs(n))),scaleD(2,f(1-n^2))))((-3)))","ℝ","0"),
	Case("KernelMovingWeightedZeroRate","massD((μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(scaleD(3,δ(abs(n))),scaleD(0,f(1-n^2))))((-3)))","ℝ","3"),
	Case("KernelMovingWeightedNegative","massD((μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(scaleD(-1/2,δ(abs(n))),scaleD(1/2,f(1-n^2))))((-3)))","ℝ","undefined(ℝ)"),
	Case("KernelMovingWeightedMissing","massD((μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(scaleD(undefined(ℝ),δ(abs(n))),scaleD(1/2,f(1-n^2))))((-3)))","ℝ","undefined(ℝ)"),
	Case("KernelMovingWeightedBadRate","massD((μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(scaleD(0,δ(abs(n))),scaleD(-1,f(1-n^2))))((-3)))","ℝ","undefined(ℝ)"),
	Case("KernelMovingWeightedRateMissing","massD((μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(scaleD(0,δ(abs(n))),scaleD(undefined(ℝ),f(1-n^2))))((-3)))","ℝ","undefined(ℝ)"),
	Case("KernelMovingWeightedDiverges","massD((μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(scaleD(3,δ(abs(n))),scaleD(2,f(1-n^2))))((-3)))","ℝ","undefined(ℝ)"),
	Case("KernelMovingWeightedMissingInput","massD((μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(scaleD(0,δ(abs(n))),scaleD(1/2,f(1-n^2))))(undefined(ℝ)))","ℝ","undefined(ℝ)"),
	Case("KernelMovingWeightedSymbolic","λ(w:ℝ).massD((μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(scaleD(w,δ(abs(n))),scaleD(1/2,f(1-n^2))))((-3)))","ℝ→ℝ","λ(w:{w:ℝ | 0≤w}). 2·abs(w)"),
	Case("KernelMovingWeightedComplement","λ(q:ℝ).massD((μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(scaleD(1-q,δ(abs(n))),scaleD(q,f(1-n^2))))((-3)))","ℝ→ℝ","λ(q:{q:ℝ | 0≤q∧q≤1}). [q<1]"),
	Case("KernelMovingWeightedCaptured","λ(h:ℝ→ℝ).massD((μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(scaleD(h(2),δ(abs(n))),scaleD(h(3),f(1-n^2))))((-3)))","(ℝ→ℝ)→ℝ","λ(h:{h:ℝ→ℝ | 0≤h(2)∧0≤h(3)}). [abs(h(2))≠0]·(guard(h(3)<1,(-h(3)+1)⁻¹·abs(h(2))))"),
	Case("KernelMovingWeightedChanging","massD((μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(scaleD(abs(n),δ(abs(n))),scaleD(1/2,f(1-n^2))))(0))","ℝ","2/3"),
	Case("KernelMovingWeightedPartial","massD((μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(scaleD(0,δ(n⁻¹)),scaleD(1/2,f(1-n^2))))(0))","ℝ","undefined(ℝ)"),
	Case("KernelFirstMissingDist","(μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(δ(n⁻¹),scaleD(1/2,f(n+1))))(0)","Distribution(ℝ)","undefined(Distribution(ℝ))"),
	Case("KernelFirstMissingMass","massD((μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(δ(n⁻¹),scaleD(1/2,f(n+1))))(0))","ℝ","undefined(ℝ)"),
	Case("KernelFirstMissingDensity","densityAtD((μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(δ(n⁻¹),scaleD(1/2,f(n+1))))(0),2)","ℝ","undefined(ℝ)"),
	Case("KernelFirstMissingDefined","defined((μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(δ(n⁻¹),scaleD(1/2,f(n+1))))(0))","𝔹","false"),
	Case("KernelFirstMissingWeight","massD((μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(scaleD(0,δ(n⁻¹)),scaleD(1/2,f(n+1))))(0))","ℝ","undefined(ℝ)"),
	Case("KernelFirstMissingRate","massD((μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(δ(n),scaleD(n⁻¹,f(n+1))))(0))","ℝ","undefined(ℝ)"),
	Case("KernelFirstMissingNext","massD((μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(δ(n),scaleD(1/2,f(guard(n≠0,n+1)))))(0))","ℝ","undefined(ℝ)"),
	Case("KernelFirstZeroRate","defined((μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(scaleD(0,f(guard(n≠0,n+1))),δ(n)))(0))","𝔹","false"),
	Case("KernelFirstMissingArgument","massD((μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(δ(n),scaleD(1/2,f(guard(n≠0,n+1)))))(undefined(ℝ)))","ℝ","undefined(ℝ)"),
	Case("KernelFirstLiveUnknown","(μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(δ(n⁻¹),scaleD(1/2,f(n+1))))(3)","Distribution(ℝ)","(μ(f:ℝ→Distribution(ℝ)). λ(n:ℝ). Λ(x:ℝ). δ(n⁻¹)[x]+(scaleD((1/2:ℝ),f(n+1)))[x])(3)"),
	Case("KernelFirstLaterFailure","(μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(δ(n⁻¹),scaleD(1/2,f(n+1))))((-2))","Distribution(ℝ)","undefined(Distribution(ℝ))"),
	Case("KernelFirstPartialFunction","λ(h:ℝ→ℝ).(μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(δ(h(n)),scaleD(1/2,f(n+1))))(3)","(ℝ→ℝ)→Distribution(ℝ)","λ(h:ℝ→ℝ). (μ(f:ℝ→Distribution(ℝ)). λ(n:ℝ). Λ(x:ℝ). δ(h(n))[x]+(scaleD((1/2:ℝ),f(n+1)))[x])(3)"),
	Case("KernelTraceMissing","(μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(δ(n⁻¹),scaleD(1/2,f(n+1))))((-3))","Distribution(ℝ)","undefined(Distribution(ℝ))"),
	Case("KernelTraceMass","massD((μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(δ((n-7)⁻¹),scaleD(1/2,f(n+2))))(1))","ℝ","undefined(ℝ)"),
	Case("KernelTraceDensity","densityAtD((μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(δ((n-7)⁻¹),scaleD(1/2,f(n+2))))((-1)),2)","ℝ","undefined(ℝ)"),
	Case("KernelTraceDefined","defined((μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(δ((n-7)⁻¹),scaleD(1/2,f(n+2))))((-3)))","𝔹","false"),
	Case("KernelTraceSkipHole","(μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(δ((n-7)⁻¹),scaleD(1/2,f(n+2))))(2)","Distribution(ℝ)","(μ(f:ℝ→Distribution(ℝ)). λ(n:ℝ). Λ(x:ℝ). δ((n-7)⁻¹)[x]+(scaleD((1/2:ℝ),f(n+2)))[x])(2)"),
	Case("KernelTraceZeroRate","massD((μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(scaleD(0,f(n+1)),δ((n-4)⁻¹)))(0))","ℝ","undefined(ℝ)"),
	Case("KernelTraceZeroEmission","massD((μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(scaleD(0,δ((n-4)⁻¹)),scaleD(1/2,f(n+1))))(1))","ℝ","undefined(ℝ)"),
	Case("KernelTraceRateHole","(μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(δ(n²),scaleD((n-9)⁻¹,f(n+2))))(1)","Distribution(ℝ)","undefined(Distribution(ℝ))"),
	Case("KernelTraceStepHole","(μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(scaleD(1/2,f(guard(n≠6,n+2))),δ(n²)))((-2))","Distribution(ℝ)","undefined(Distribution(ℝ))"),
	Case("KernelTraceClosedCycle","(μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(δ((n-4)⁻¹),scaleD(1/2,f(1-n))))(0)","Distribution(ℝ)","(μ(f:ℝ→Distribution(ℝ)). λ(n:ℝ). Λ(x:ℝ). δ((n-4)⁻¹)[x]+(scaleD((1/2:ℝ),f(-n+1)))[x])(0)"),
	Case("KernelTraceLong","defined((μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(δ(n⁻¹),scaleD(1/2,f(n+1))))((-13)))","𝔹","false"),
	Case("KernelTraceUnknown","λ(v:ℝ).defined((μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(δ((n-7)⁻¹),scaleD(1/2,f(n+2))))(v))","ℝ→𝔹","λ(v:ℝ). v·(1/2)+floorN(-v·(1/2)+7/2)≠7/2"),
	Case("KernelPartialOrbitStart","massD((μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(δ(n⁻¹),scaleD(1/2,f(n/2))))(3))","ℝ","2"),
	Case("KernelPartialOrbitZero","massD((μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(δ(n⁻¹),scaleD(1/2,f(n/2))))(0))","ℝ","undefined(ℝ)"),
	Case("KernelPartialOrbitSquare","massD((μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(δ(n⁻¹),scaleD(1/2,f(n²))))((-3)))","ℝ","2"),
	Case("KernelPartialOrbitDomain","λ(v:ℝ).massD((μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(δ(n⁻¹),scaleD(1/2,f(n/2))))(v))","ℝ→ℝ","λ(v:{v:ℝ | v≠0}). (2:ℝ)"),
	Case("KernelPartialOrbitGate","massD((μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(δ(n+3),scaleD(1/2,f(guard(n≠0,2*n)))))(2))","ℝ","2"),
	Case("KernelPartialOrbitGateHole","massD((μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(δ(n+3),scaleD(1/2,f(guard(n≠0,2*n)))))(0))","ℝ","undefined(ℝ)"),
	Case("KernelPartialOrbitPositive","λ(v:ℝ).massD((μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(δ(guard(0<n,n)),scaleD(1/2,f(n+1))))(v))","ℝ→ℝ","λ(v:{v:ℝ | 0<v}). (2:ℝ)"),
	Case("KernelPartialOrbitMissingInput","massD((μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(δ(n⁻¹),scaleD(1/2,f(n/2))))(undefined(ℝ)))","ℝ","undefined(ℝ)"),
	Case("KernelPartialOrbitRateZero","massD((μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(δ(n⁻¹),scaleD(0,f(n/2))))(0))","ℝ","undefined(ℝ)"),
	Case("KernelPartialOrbitWeightZero","massD((μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(scaleD(0,δ(n⁻¹)),scaleD(4,f(n²))))(2))","ℝ","0"),
	Case("KernelPartialOrbitDeadWeight","massD((μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(scaleD(0,δ(n⁻¹)),scaleD(4,f(n²))))(0))","ℝ","undefined(ℝ)"),
	Case("KernelPartialOrbitNormalized","massD((μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(scaleD(1/4,f(n/2)),scaleD(3/4,δ(n⁻¹))))((-3)))","ℝ","1"),
	Case("KernelPartialOrbitCaptured","λ(q:ℝ).massD((μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(scaleD(1-q,δ(n⁻¹)),scaleD(q,f(n/2))))(3))","ℝ→ℝ","λ(q:{q:ℝ | 0≤q∧q≤1}). [q<1]"),
	Case("KernelPartialOrbitHighOrder","massD((μ(f:ℝ→Distribution(ℝ→ℝ)).λ(n:ℝ).addD(δ(λ(t:ℝ).n+t),scaleD(1/2,f(guard(n≠0,2*n)))))(3))","ℝ","2"),
	Case("KernelPartialOrbitRateNegative","massD((μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(δ(n⁻¹),scaleD(-1/2,f(n/2))))(3))","ℝ","undefined(ℝ)"),
	Case("KernelPartialOrbitUnproved","λ(v:ℝ).massD((μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(δ(n⁻¹),scaleD(1/2,f(n+1))))(v))","ℝ→ℝ","λ(v:{v:ℝ | v+floorN(-v)≠0}). (2:ℝ)"),
	Case("KernelPhaseReflect","massD(weightD(λ(z:ℝ).z,(μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(δ(n),scaleD(1/2,f(-n))))(3)))","ℝ","2"),
	Case("KernelPhaseSquare","massD(weightD(λ(z:ℝ).z²,(μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(δ(n),scaleD(1/2,f(-n))))(3)))","ℝ","18"),
	Case("KernelPhaseOffset","massD(weightD(λ(z:ℝ).z,(μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(δ(n),scaleD(1/2,f(1-n))))(3)))","ℝ","8/3"),
	Case("KernelPhaseNonlinear","massD(weightD(λ(z:ℝ).z,(μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(δ(n),scaleD(1/2,f(n²-1))))(0)))","ℝ","-2/3"),
	Case("KernelPhaseOtherStart","massD(weightD(λ(z:ℝ).z,(μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(δ(n),scaleD(1/2,f(n²-1))))((-1))))","ℝ","-4/3"),
	Case("KernelPhaseUnknownOrbit","massD(weightD(λ(z:ℝ).z,(μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(δ(n),scaleD(1/2,f(n²-1))))(3)))","ℝ","∫dz (z)·((μ(f:ℝ→Distribution(ℝ)). λ(n:ℝ). Λ(x:ℝ). δ(n)[x]+(scaleD((1/2:ℝ),f(n^2-1)))[x])(3))[z]"),
	Case("KernelPhaseCaptured","λ(h:ℝ→ℝ).massD(weightD(h,(μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(δ(n),scaleD(1/2,f(-n))))(3)))","(ℝ→ℝ)→ℝ","λ(h:ℝ→ℝ). h(-3)·(2/3)+h(3)·(4/3)"),
	Case("KernelPhaseSymbolic","λ(v:ℝ).massD(weightD(λ(z:ℝ).z,(μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(δ(n),scaleD(1/2,f(-n))))(v)))","ℝ→ℝ","λ(v:ℝ). v·(2/3)"),
	Case("KernelPhaseSwapped","massD(weightD(λ(z:ℝ).z,(μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(scaleD(1/2,f(1-n)),δ(n)))(3)))","ℝ","8/3"),
	Case("KernelPhaseHigherOrder","massD(weightD(λ(h:ℝ→ℝ).h(2),(μ(f:ℝ→Distribution(ℝ→ℝ)).λ(n:ℝ).addD(δ(λ(t:ℝ).n+t),scaleD(1/2,f(-n))))(3)))","ℝ","6"),
	Case("KernelPhaseZeroRateHole","massD(weightD(λ(z:ℝ).(z+2)⁻¹,(μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(δ(n),scaleD(0,f(1-n))))(3)))","ℝ","undefined(ℝ)"),
	Case("KernelPhaseMissingPoint","massD(weightD(λ(z:ℝ).z,(μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(δ((n+2)⁻¹),scaleD(1/2,f(1-n))))(3)))","ℝ","undefined(ℝ)"),
	Case("KernelPhaseMissingState","massD(weightD(λ(z:ℝ).z,(μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(δ(n),scaleD(1/2,f(-n))))(undefined(ℝ))))","ℝ","undefined(ℝ)"),
	Case("KernelPhaseQuarter","massD(weightD(λ(z:ℝ).z,(μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(δ(n),scaleD(1/4,f(-n))))(5)))","ℝ","4"),
	Case("KernelPhaseBind","massD(weightD(λ(z:ℝ).z,bindD((μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(δ(n),scaleD(1/2,f(-n))))(3),λ(z:ℝ).δ(z+1))))","ℝ","4"),
	Case("KernelParityUnboundedSign","massD(weightD(λ(z:ℝ).z,(μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(δ(n),scaleD(1,f(-n))))(3)))","ℝ","undefined(ℝ)"),
	Case("KernelParityUnboundedSquare","massD(weightD(λ(z:ℝ).z²,(μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(δ(n),scaleD(2,f(-n))))(3)))","ℝ","undefined(ℝ)"),
	Case("KernelParityUnboundedZero","massD(weightD(λ(z:ℝ).z²-9,(μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(δ(n),scaleD(2,f(-n))))(3)))","ℝ","0"),
	Case("KernelParityFirstZero","massD(weightD(λ(z:ℝ).z-3,(μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(δ(n),scaleD(1,f(-n))))(3)))","ℝ","undefined(ℝ)"),
	Case("KernelParitySecondZero","massD(weightD(λ(z:ℝ).z+3,(μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(δ(n),scaleD(1,f(-n))))(3)))","ℝ","undefined(ℝ)"),
	Case("KernelParityPole","massD(weightD(λ(z:ℝ).(z+3)⁻¹,(μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(δ(n),scaleD(2,f(-n))))(3)))","ℝ","undefined(ℝ)"),
	Case("KernelParitySame","massD(weightD(λ(z:ℝ).z,(μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(δ(n),scaleD(2,f(-n))))(0)))","ℝ","0"),
	Case("KernelParityNonlinear","massD(weightD(λ(z:ℝ).z*(z+1),(μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(δ(n),scaleD(3,f(n²-1))))(0)))","ℝ","0"),
	Case("KernelParityMissingPoint","massD(weightD(λ(z:ℝ).0,(μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(δ((n+2)⁻¹),scaleD(2,f(1-n))))(3)))","ℝ","undefined(ℝ)"),
	Case("KernelParitySwapped","massD(weightD(λ(z:ℝ).z²-9,(μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(scaleD(2,f(-n)),δ(n)))(3)))","ℝ","0"),
	Case("KernelParityCaptured","λ(h:ℝ→ℝ).massD(weightD(h,(μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(δ(n),scaleD(1,f(-n))))(3)))","(ℝ→ℝ)→ℝ","λ(h:ℝ→ℝ). (guard(h(-3)=0,(0:ℝ)))+(guard(h(3)=0,(0:ℝ)))"),
	Case("KernelParityMissingState","massD(weightD(λ(z:ℝ).z,(μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(δ(n),scaleD(2,f(-n))))(undefined(ℝ))))","ℝ","undefined(ℝ)"),
	Case("KernelTwoRatesMass","massD((μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(δ(n),scaleD(if n=0 then 2 else 1/4,f(1-n))))(0))","ℝ","6"),
	Case("KernelTwoRatesReverseStart","massD((μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(δ(n),scaleD(if n=0 then 2 else 1/4,f(1-n))))(1))","ℝ","5/2"),
	Case("KernelTwoRatesMean","massD(weightD(λ(z:ℝ).z,(μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(δ(n),scaleD(if n=0 then 2 else 1/4,f(1-n))))(0)))","ℝ","4"),
	Case("KernelTwoRatesOtherMean","massD(weightD(λ(z:ℝ).z,(μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(δ(n),scaleD(if n=0 then 2 else 1/4,f(1-n))))(1)))","ℝ","2"),
	Case("KernelTwoRatesCapturedProbe","λ(h:ℝ→ℝ).massD(weightD(h,(μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(δ(n),scaleD(if n=0 then 2 else 1/4,f(1-n))))(0)))","(ℝ→ℝ)→ℝ","λ(h:ℝ→ℝ). 2·h(0)+4·h(1)"),
	Case("KernelTwoRatesSwapped","massD(weightD(λ(z:ℝ).z,(μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(scaleD(if n=0 then 2 else 1/4,f(1-n)),δ(n)))(0)))","ℝ","4"),
	Case("KernelTwoRatesReachable","massD((μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(δ(n),scaleD(if n=0 then 2 else if n=1 then 1/4 else undefined(ℝ),f(1-n))))(0))","ℝ","6"),
	Case("KernelTwoRatesBadElsewhere","massD((μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(δ(n),scaleD(if n=0 then 2 else if n=1 then 1/4 else undefined(ℝ),f(1-n))))(3))","ℝ","undefined(ℝ)"),
	Case("KernelTwoRatesZero","massD((μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(δ(n),scaleD(if n=0 then 0 else 3,f(1-n))))(0))","ℝ","1"),
	Case("KernelTwoRatesZeroStrict","massD(weightD(λ(z:ℝ).(z-1)⁻¹,(μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(δ(n),scaleD(if n=0 then 0 else 3,f(1-n))))(0)))","ℝ","undefined(ℝ)"),
	Case("KernelTwoRatesLinear","massD((μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(δ(n),scaleD((7*n+1)/4,f(1-n))))(0))","ℝ","5/2"),
	Case("KernelTwoRatesNonlinear","massD(weightD(λ(z:ℝ).z,(μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(δ(n),scaleD(if n=0 then 3/2 else 1/3,f(n²-1))))(0)))","ℝ","-3"),
	Case("KernelTwoRatesLarger","massD((μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(δ(n),scaleD(if n=0 then 3 else 1/5,f(1-n))))(0))","ℝ","10"),
	Case("KernelTwoRatesBoundary","massD(weightD(λ(z:ℝ).z,(μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(δ(n),scaleD(if n=0 then 1/4 else 4,f(1-n))))(0)))","ℝ","undefined(ℝ)"),
	Case("KernelTwoRatesNegative","massD(weightD(λ(z:ℝ).z,(μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(δ(n),scaleD(if n=0 then 1/4 else -1,f(1-n))))(0)))","ℝ","∫dz (z)·((μ(f:ℝ→Distribution(ℝ)). λ(n:ℝ). Λ(x:ℝ). δ(n)[x]+(scaleD([n=0]·(1/4)+[¬(n=0)]·-1,f(-n+1)))[x])(0))[z]"),
	Case("KernelTwoRatesUnresolved","λ(p:ℝ→ℝ).massD((μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(δ(n),scaleD(p(n),f(1-n))))(0))","(ℝ→ℝ)→ℝ","λ(p:ℝ→ℝ). ∫dx ((μ(f:ℝ→Distribution(ℝ)). λ(n:ℝ). Λ(x:ℝ). δ(n)[x]+(scaleD(p(n),f(-n+1)))[x])(0))[x]"),
	Case("KernelRateBoundaryMass","massD((μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(δ(n),scaleD(if n=0 then 1/4 else 4,f(1-n))))(0))","ℝ","undefined(ℝ)"),
	Case("KernelRateBoundaryMoment","massD(weightD(λ(z:ℝ).z,(μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(δ(n),scaleD(if n=0 then 1/4 else 4,f(1-n))))(0)))","ℝ","undefined(ℝ)"),
	Case("KernelRateBoundaryZero","massD(weightD(λ(z:ℝ).z*(z-1),(μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(δ(n),scaleD(if n=0 then 1/4 else 4,f(1-n))))(0)))","ℝ","0"),
	Case("KernelRateBoundaryOther","massD(weightD(λ(z:ℝ).z*(z-1),(μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(δ(n),scaleD(if n=0 then 1/4 else 4,f(1-n))))(1)))","ℝ","0"),
	Case("KernelRateExplosive","massD(weightD(λ(z:ℝ).1-z,(μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(δ(n),scaleD(if n=0 then 1/4 else 8,f(1-n))))(1)))","ℝ","undefined(ℝ)"),
	Case("KernelRateExplosiveSigned","massD(weightD(λ(z:ℝ).2*z-1,(μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(δ(n),scaleD(if n=0 then 1/4 else 8,f(1-n))))(1)))","ℝ","undefined(ℝ)"),
	Case("KernelRateExplosiveZero","massD(weightD(λ(z:ℝ).z*(1-z),(μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(δ(n),scaleD(if n=0 then 1/4 else 8,f(1-n))))(0)))","ℝ","0"),
	Case("KernelRateExplosiveCaptured","λ(h:ℝ→ℝ).massD(weightD(h,(μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(δ(n),scaleD(if n=0 then 1/4 else 8,f(1-n))))(0)))","(ℝ→ℝ)→ℝ","λ(h:ℝ→ℝ). (guard(h(0)=0,(0:ℝ)))+(guard(h(1)=0,(0:ℝ)))"),
	Case("KernelRateExplosivePole","massD(weightD(λ(z:ℝ).z⁻¹,(μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(δ(n),scaleD(if n=0 then 1/4 else 8,f(1-n))))(0)))","ℝ","undefined(ℝ)"),
	Case("KernelRateComplexStep","massD(weightD(λ(z:ℝ).z*(z+1),(μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(δ(n),scaleD(if n=0 then 2 else 3,f(n²-1))))(0)))","ℝ","0"),
	Case("KernelSampledMass","massD((μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(addD(δ(n),scaleD(2,δ(n+1))),scaleD(1/2,f(1-n))))(0))","ℝ","6"),
	Case("KernelSampledMean","massD(weightD(λ(z:ℝ).z,(μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(addD(δ(n),scaleD(2,δ(n+1))),scaleD(1/2,f(1-n))))(0)))","ℝ","6"),
	Case("KernelSampledLocalMass","massD((μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(if n=0 then δ(4) else if n=1 then addD(δ(2),δ(7)) else lebesgueD(),scaleD(1/2,f(1-n))))(0))","ℝ","8/3"),
	Case("KernelSampledLocalMean","massD(weightD(λ(z:ℝ).z,(μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(if n=0 then δ(4) else if n=1 then addD(δ(2),δ(7)) else lebesgueD(),scaleD(1/2,f(1-n))))(0)))","ℝ","34/3"),
	Case("KernelSampledOffCycle","massD(weightD(λ(z:ℝ).z,(μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(if n=0 then δ(4) else if n=1 then addD(δ(2),δ(7)) else lebesgueD(),scaleD(1/2,f(1-n))))(3)))","ℝ","∫dz (z)·((μ(f:ℝ→Distribution(ℝ)). λ(n:ℝ). Λ(x:ℝ). (if n=0 then δ(4)[x] else if n=1 then δ(2)[x]+δ(7)[x] else λ[x])+(scaleD((1/2:ℝ),f(-n+1)))[x])(3))[z]"),
	Case("KernelSampledDifferentRates","massD((μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(if n=0 then δ(4) else if n=1 then addD(δ(2),δ(7)) else lebesgueD(),scaleD(if n=0 then 2 else 1/4,f(1-n))))(0))","ℝ","10"),
	Case("KernelSampledDifferentMean","massD(weightD(λ(z:ℝ).z,(μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(if n=0 then δ(4) else if n=1 then addD(δ(2),δ(7)) else lebesgueD(),scaleD(if n=0 then 2 else 1/4,f(1-n))))(0)))","ℝ","44"),
	Case("KernelSampledDifferentReverse","massD((μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(scaleD(if n=0 then 2 else 1/4,f(1-n)),if n=0 then δ(4) else if n=1 then addD(δ(2),δ(7)) else lebesgueD()))(1))","ℝ","9/2"),
	Case("KernelSampledScale","massD((μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(scaleD(1+n,δ(n)),scaleD(1/2,f(1-n))))(0))","ℝ","8/3"),
	Case("KernelSampledScaleMean","massD(weightD(λ(z:ℝ).z,(μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(scaleD(1+n,δ(n)),scaleD(1/2,f(1-n))))(0)))","ℝ","4/3"),
	Case("KernelSampledFunction","massD(weightD(λ(h:ℝ→ℝ).h(2),(μ(f:ℝ→Distribution(ℝ→ℝ)).λ(n:ℝ).addD(addD(δ(λ(t:ℝ).t+n),δ(λ(t:ℝ).n-t)),scaleD(1/2,f(1-n))))(0)))","ℝ","4/3"),
	Case("KernelSampledWithinPhaseCancellation","massD(weightD(λ(z:ℝ).z,(μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(if n=0 then addD(δ(-1),δ(1)) else scaleD(0,δ(n)),scaleD(2,f(1-n))))(0)))","ℝ","0"),
	Case("KernelSampledZeroVisit","massD(weightD(λ(z:ℝ).(1-z)⁻¹,(μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(if n=0 then addD(δ(-1),δ(1)) else scaleD(0,δ(n)),scaleD(2,f(1-n))))(0)))","ℝ","undefined(ℝ)"),
	Case("KernelSampledZeroRate","massD(weightD(λ(z:ℝ).(2-z)⁻¹,(μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(if n=0 then δ(4) else if n=1 then addD(δ(2),δ(7)) else lebesgueD(),scaleD(0,f(1-n))))(0)))","ℝ","undefined(ℝ)"),
	Case("KernelSampledMissing","massD((μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(if n=0 then δ(1) else undefined(Distribution(ℝ)),scaleD(1/2,f(1-n))))(0))","ℝ","undefined(ℝ)"),
	Case("KernelSampledCaptured","λ(h:ℝ→ℝ).massD(weightD(h,(μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(if n=0 then δ(4) else if n=1 then addD(δ(2),δ(7)) else lebesgueD(),scaleD(1/2,f(1-n))))(0)))","(ℝ→ℝ)→ℝ","λ(h:ℝ→ℝ). h(4)·(4/3)+(h(2)+h(7))·(2/3)"),
	Case("KernelChargeOutside","densityAtD((μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(δ(n),scaleD(1/2,f(1-n))))(0),2)","ℝ","0"),
	Case("KernelChargeFirst","densityAtD((μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(δ(n),scaleD(1/2,f(1-n))))(0),0)","ℝ","undefined(ℝ)"),
	Case("KernelChargeSecond","densityAtD((μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(δ(n),scaleD(1/2,f(1-n))))(0),1)","ℝ","undefined(ℝ)"),
	Case("KernelChargeUnboundedOutside","densityAtD((μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(δ(n),scaleD(3,f(1-n))))(0),8)","ℝ","0"),
	Case("KernelChargeUnboundedHit","densityAtD((μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(δ(n),scaleD(1,f(1-n))))(0),1)","ℝ","undefined(ℝ)"),
	Case("KernelChargeZeroLeg","densityAtD((μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(δ(n),scaleD(if n=0 then 0 else 23,f(1-n))))(0),1)","ℝ","0"),
	Case("KernelChargeZeroFirst","densityAtD((μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(δ(n),scaleD(if n=0 then 0 else 23,f(1-n))))(0),0)","ℝ","undefined(ℝ)"),
	Case("KernelChargeZeroEmission","densityAtD((μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(scaleD(0,δ(n)),scaleD(2,f(1-n))))(0),0)","ℝ","0"),
	Case("KernelChargeCompoundHit","densityAtD((μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(if n=0 then δ(4) else if n=1 then addD(δ(2),δ(7)) else lebesgueD(),scaleD(if n=0 then 2 else 1/4,f(1-n))))(0),7)","ℝ","undefined(ℝ)"),
	Case("KernelChargeCompoundOutside","densityAtD((μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(if n=0 then δ(4) else if n=1 then addD(δ(2),δ(7)) else lebesgueD(),scaleD(if n=0 then 2 else 1/4,f(1-n))))(0),5)","ℝ","0"),
	Case("KernelChargeUndefinedQuery","densityAtD((μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(scaleD(0,δ(n)),scaleD(2,f(1-n))))(0),undefined(ℝ))","ℝ","undefined(ℝ)"),
	Case("KernelChargeUndefinedState","densityAtD((μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(δ(n),scaleD(1/2,f(1-n))))(undefined(ℝ)),2)","ℝ","undefined(ℝ)"),
	Case("KernelChargeFailedEmission","densityAtD((μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(if n=1 then undefined(Distribution(ℝ)) else δ(0),scaleD(0,f(1-n))))(0),8)","ℝ","undefined(ℝ)"),
	Case("KernelChargeReversed","densityAtD((μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(scaleD(1/2,f(1-n)),δ(n)))(0),1)","ℝ","undefined(ℝ)"),
	Case("KernelChargeParameter","λ(y:ℝ).densityAtD((μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(δ(n),scaleD(1/2,f(1-n))))(0),y)","ℝ→ℝ","λ(y:{y:ℝ | y≠0∧y≠1}). (0:ℝ)"),
	Case("KernelChargeAfterReturn","densityAtD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n=0 then lebesgueD() else f(n sub 1))(2),0)","ℝ","1"),
	Case("KernelChargeResidual","densityAtD((μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(δ(n),scaleD(1/2,f(n²-1))))(2),1)","ℝ","(λ(x:ℝ). (((μ(f:ℝ→Distribution(ℝ)). λ(n:ℝ). Λ(x:ℝ). δ(n)[x]+(scaleD((1/2:ℝ),f(n^2-1)))[x])(2))[x])//λ[x])((1:ℝ))"),
	Case("KernelRayMean","massD(weightD(λ(z:ℝ).z,(μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(δ(n),scaleD(1/2,f(n+1))))(0)))","ℝ","2"),
	Case("KernelRaySecond","massD(weightD(λ(z:ℝ).z²,(μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(δ(n),scaleD(1/2,f(n+1))))(0)))","ℝ","6"),
	Case("KernelRayShifted","massD(weightD(λ(z:ℝ).z,(μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(δ(n),scaleD(1/2,f(2+n))))(1)))","ℝ","6"),
	Case("KernelRayDescending","massD(weightD(λ(z:ℝ).z,(μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(δ(n),scaleD(1/2,f(n-2))))(1)))","ℝ","-2"),
	Case("KernelRayFractional","massD(weightD(λ(z:ℝ).z,(μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(δ(n),scaleD(1/2,f(n+1/2))))(1)))","ℝ","3"),
	Case("KernelRaySquareEmission","massD(weightD(λ(z:ℝ).z,(μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(δ(n²),scaleD(1/2,f(n+1))))(0)))","ℝ","6"),
	Case("KernelRayNaturalCast","massD(weightD(λ(z:ℝ).z,(μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).addD(δ((n:ℝ)),scaleD(1/2,f(n+1))))(0)))","ℝ","2"),
	Case("KernelRayFunction","massD(weightD(λ(h:ℝ→ℝ).h(2),(μ(f:ℝ→Distribution(ℝ→ℝ)).λ(n:ℝ).addD(δ(λ(t:ℝ).n+t),scaleD(1/2,f(n+1))))(0)))","ℝ","6"),
	Case("KernelRayMissingState","massD(weightD(λ(z:ℝ).z,(μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(δ(n),scaleD(1/2,f(n+1))))(undefined(ℝ))))","ℝ","undefined(ℝ)"),
	Case("KernelRayMissingEmission","massD(weightD(λ(z:ℝ).z,(μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(δ((n-3)⁻¹),scaleD(1/2,f(n+1))))(0)))","ℝ","undefined(ℝ)"),
	Case("KernelRayCompound","massD(weightD(λ(z:ℝ).z,(μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(addD(δ(n),scaleD(2,δ(n+1))),scaleD(1/2,f(n+1))))(0)))","ℝ","10"),
	Case("KernelRayReversed","massD(weightD(λ(z:ℝ).z,(μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(scaleD(1/2,f(n+1)),δ(n)))(0)))","ℝ","2"),
	Case("KernelRayFiniteCharge","massD(weightD(λ(z:ℝ).[z=3],(μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(δ(n),scaleD(1/2,f(n+1))))(0)))","ℝ","1/8"),
	Case("KernelRayGrowingCharge","massD(weightD(λ(z:ℝ).[z=3],(μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(δ(n),scaleD(2,f(n+1))))(0)))","ℝ","8"),
	Case("KernelRayOffLattice","densityAtD((μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(δ(n),scaleD(1/2,f(n+1))))(0),3/2)","ℝ","0"),
	Case("KernelRayDensityHit","densityAtD((μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(δ(n),scaleD(1/2,f(n+1))))(0),3)","ℝ","undefined(ℝ)"),
	Case("KernelRayZeroLeg","densityAtD((μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(δ(n),scaleD(0,f(n+1))))(0),2)","ℝ","0"),
	Case("KernelRaySignedTest","massD(weightD(λ(z:ℝ).-z,(μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(δ(n),scaleD(1/2,f(n+1))))(0)))","ℝ","-2"),
	Case("KernelRayCaptured","λ(h:ℝ→ℝ).massD(weightD(h,(μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(δ(n),scaleD(1/2,f(n+1))))(0)))","(ℝ→ℝ)→ℝ","λ(h:ℝ→ℝ). ∑(i:ℕ). h((i:ℝ))·(1/2)^i"),
	Case("KernelRayFreeStart","λ(x:ℝ).massD(weightD(λ(z:ℝ).z,(μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(δ(n),scaleD(1/2,f(n+1))))(x)))","ℝ→ℝ","λ(x:ℝ). 2·x+2"),
	Case("KernelLatticeUp","λ(y:ℝ).densityAtD((μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(δ(n),scaleD(2,f(2+n))))(1),y)","ℝ→ℝ","λ(y:{y:ℝ | y·(1/2)≠floorN(y·(1/2)-1/2)+1/2}). (0:ℝ)"),
	Case("KernelLatticeDown","λ(y:ℝ).densityAtD((μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(δ(n),scaleD(1,f(n-2))))(1),y)","ℝ→ℝ","λ(y:{y:ℝ | y·(1/2)+floorN(-y·(1/2)+1/2)≠1/2}). (0:ℝ)"),
	Case("KernelLatticeNatural","λ(y:ℝ).densityAtD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).addD(δ((n:ℝ)),scaleD(2,f(n+3))))(1),y)","ℝ→ℝ","λ(y:{y:ℝ | y·(1/3)≠floorN(y·(1/3)-1/3)+1/3}). (0:ℝ)"),
	Case("KernelLatticeUnit","λ(y:ℝ).densityAtD((μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(δ(n),scaleD(1/2,f(n+1))))(0),y)","ℝ→ℝ","λ(y:{y:ℝ | y≠floorN(y)}). (0:ℝ)"),
	Case("KernelLatticeZeroRate","λ(y:ℝ).densityAtD((μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(δ(n),scaleD(0,f(3+n))))(2),y)","ℝ→ℝ","λ(y:{y:ℝ | y≠2}). (0:ℝ)"),
	Case("KernelLatticeBillion","densityAtD((μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(δ(n),scaleD(2,f(2+n))))(1),1000000001)","ℝ","undefined(ℝ)"),
	Case("KernelLatticeBelow","densityAtD((μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(δ(n),scaleD(2,f(2+n))))(1),-1)","ℝ","0"),
	Case("KernelLatticeBetween","densityAtD((μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(δ(n),scaleD(2,f(2+n))))(1),2)","ℝ","0"),
	Case("KernelLatticeDownHit","densityAtD((μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(δ(n),scaleD(1,f(n-2))))(1),-1001)","ℝ","undefined(ℝ)"),
	Case("KernelLatticeDownMiss","densityAtD((μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(δ(n),scaleD(1,f(n-2))))(1),3)","ℝ","0"),
	Case("KernelLatticeHalf","densityAtD((μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(δ(n),scaleD(1/2,f(n+1/2))))(-1/2),3/2)","ℝ","undefined(ℝ)"),
	Case("KernelLatticeZeroWeightLater","densityAtD((μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(δ(n),scaleD(0,f(2+n))))(2),4)","ℝ","0"),
	Case("KernelLatticeZeroWeightStart","densityAtD((μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(δ(n),scaleD(0,f(2+n))))(2),2)","ℝ","undefined(ℝ)"),
	Case("KernelLatticeNaturalHit","densityAtD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).addD(δ((n:ℝ)),scaleD(2,f(n+3))))(1),1000000000)","ℝ","undefined(ℝ)"),
	Case("KernelLatticeNaturalMiss","densityAtD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).addD(δ((n:ℝ)),scaleD(2,f(n+3))))(1),3)","ℝ","0"),
	Case("KernelLatticeMissingQuery","densityAtD((μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(δ(n),scaleD(1,f(n-2))))(1),undefined(ℝ))","ℝ","undefined(ℝ)"),
	Case("KernelLatticeMissingStart","densityAtD((μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(δ(n),scaleD(2,f(2+n))))(undefined(ℝ)),1)","ℝ","undefined(ℝ)"),
	Case("KernelLatticeFreeOrigin","λ(x:ℝ).λ(y:ℝ).densityAtD((μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(δ(n),scaleD(2,f(2+n))))(x),y)","ℝ→ℝ→ℝ","λ(x:ℝ). λ(y:{y:ℝ | (defined(x))∧(-x+y)·(1/2)≠floorN((-x+y)·(1/2))}). (0:ℝ)"),
	Case("KernelLatticeCollapsed","λ(y:ℝ).densityAtD((μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(δ(n),scaleD(2,f(n+0))))(1),y)","ℝ→ℝ","λ(y:{y:ℝ | y≠1}). (0:ℝ)"),
	Case("KernelParamRayMean","λ(q:ℝ).massD(weightD(λ(z:ℝ).z,(μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(δ(n),scaleD(q,f(n+1))))(0)))","ℝ→ℝ","λ(q:{q:ℝ | 0≤q∧q<1}). q·((-q+1)^2)⁻¹"),
	Case("KernelParamRayInitialAtom","λ(q:ℝ).massD(weightD(λ(z:ℝ).[z=0],(μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(δ(n),scaleD(q,f(n+1))))(0)))","ℝ→ℝ","λ(q:{q:ℝ | 0≤q}). (1:ℝ)"),
	Case("KernelParamRayAtom","λ(q:ℝ).massD(weightD(λ(z:ℝ).[z=3],(μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(δ(n),scaleD(q,f(n+1))))(0)))","ℝ→ℝ","λ(q:{q:ℝ | 0≤q}). q^3"),
	Case("KernelParamRayContract","(λ(q:ℝ).massD(weightD(λ(z:ℝ).z,(μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(δ(n),scaleD(q,f(n+1))))(0))))(1/2)","ℝ","2"),
	Case("KernelParamRayZero","(λ(q:ℝ).massD(weightD(λ(z:ℝ).z,(μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(δ(n),scaleD(q,f(n+1))))(0))))(0)","ℝ","0"),
	Case("KernelParamRayGrowingMoment","(λ(q:ℝ).massD(weightD(λ(z:ℝ).z,(μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(δ(n),scaleD(q,f(n+1))))(0))))(2)","ℝ","undefined(ℝ)"),
	Case("KernelParamRayGrowingAtom","(λ(q:ℝ).massD(weightD(λ(z:ℝ).[z=3],(μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(δ(n),scaleD(q,f(n+1))))(0))))(2)","ℝ","8"),
	Case("KernelParamRayNegativeNoHit","massD(weightD(λ(z:ℝ).[z=-1],(μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(δ(n),scaleD(-1,f(n+1))))(0)))","ℝ","undefined(ℝ)"),
	Case("KernelParamRayMissingRate","massD(weightD(λ(z:ℝ).[z=3],(μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(δ(n),scaleD(undefined(ℝ),f(n+1))))(0)))","ℝ","undefined(ℝ)"),
	Case("KernelParamRayMissingEmission","massD(weightD(λ(z:ℝ).z,(μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(δ((n-3)⁻¹),scaleD(-1,f(n+1))))(0)))","ℝ","undefined(ℝ)"),
	Case("KernelParamRayStoppedVisit","massD(weightD(λ(z:ℝ).(z-1)⁻¹,(μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(δ(n),scaleD(0,f(n+1))))(0)))","ℝ","undefined(ℝ)"),
	Case("KernelParamRayAbs","λ(q:ℝ).massD(weightD(λ(z:ℝ).[z=2],(μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(δ(n),scaleD(abs(q),f(n+1))))(0)))","ℝ→ℝ","λ(q:ℝ). q^2"),
	Case("KernelParamRayMixture","λ(q:ℝ).massD(weightD(λ(z:ℝ).z,(μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(addD(δ(n),scaleD(2,δ(n+1))),scaleD(q,f(n+1))))(0)))","ℝ→ℝ","λ(q:{q:ℝ | 0≤q∧q<1}). (q+2)·((-q+1)^2)⁻¹"),
	Case("KernelParamRayMixtureHalf","(λ(q:ℝ).massD(weightD(λ(z:ℝ).z,(μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(addD(δ(n),scaleD(2,δ(n+1))),scaleD(q,f(n+1))))(0))))(1/2)","ℝ","10"),
	Case("KernelParamRayUntestedOffOrbit","massD(weightD(λ(z:ℝ).z,(μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(δ(n),scaleD(if n=0 then 3 else 1/2,f(n+1))))(0)))","ℝ","∫dz (z)·((μ(f:ℝ→Distribution(ℝ)). λ(n:ℝ). Λ(x:ℝ). δ(n)[x]+(scaleD([n=0]·3+[¬(n=0)]·(1/2),f(n+1)))[x])(0))[z]"),
	Case("KernelParamRayNatural","λ(q:ℝ).massD(weightD(λ(z:ℝ).z,(μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).addD(δ((n:ℝ)),scaleD(q,f(n+1))))(0)))","ℝ→ℝ","λ(q:{q:ℝ | 0≤q∧q<1}). q·((-q+1)^2)⁻¹"),
	Case("KernelParamRayCapturedTest","λ(q:ℝ).λ(h:ℝ→ℝ).massD(weightD(h,(μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(δ(n),scaleD(q,f(n+1))))(0)))","ℝ→(ℝ→ℝ)→ℝ","λ(q:ℝ). λ(h:{h:ℝ→ℝ | 0≤q}). ∑(i:ℕ). h((i:ℝ))·q^i"),
	Case("ExactFirstNat","λ(k:ℕ). ∑(i:ℕ). ((powNN(k,i)·i):ℝ)","ℕ→ℝ","λ(k:{k:ℕ | k=0}). (0:ℝ)"),
	Case("ExactFirstNatLeft","λ(k:ℕ). ∑(i:ℕ). ((i·powNN(k,i)):ℝ)","ℕ→ℝ","λ(k:{k:ℕ | k=0}). (0:ℝ)"),
	Case("ExactFirstNatZero","∑(i:ℕ). ((powNN(0,i)·i):ℝ)","ℝ","0"),
	Case("ExactFirstNatOne","∑(i:ℕ). ((powNN(1,i)·i):ℝ)","ℝ","undefined(ℝ)"),
	Case("ExactFirstNatTwo","∑(i:ℕ). ((powNN(2,i)·i):ℝ)","ℝ","undefined(ℝ)"),
	Case("ExactFirstNatMissing","∑(i:ℕ). ((powNN(undefined(ℕ),i)·i):ℝ)","ℝ","undefined(ℝ)"),
	Case("ExactFirstInt","λ(k:ℤ). ∑(i:ℕ). ((powZN(k,i)·(i:ℤ)):ℝ)","ℤ→ℝ","λ(k:{k:ℤ | k=0}). (0:ℝ)"),
	Case("ExactFirstIntLeft","λ(k:ℤ). ∑(i:ℕ). (((i:ℤ)·powZN(k,i)):ℝ)","ℤ→ℝ","λ(k:{k:ℤ | k=0}). (0:ℝ)"),
	Case("ExactFirstIntAlternating","∑(i:ℕ). ((powZN(-1,i)·(i:ℤ)):ℝ)","ℝ","undefined(ℝ)"),
	Case("ExactFirstIntZero","∑(i:ℕ). ((powZN(0,i)·(i:ℤ)):ℝ)","ℝ","0"),
	Case("ExactFirstIntGrowing","∑(i:ℕ). ((powZN(-2,i)·(i:ℤ)):ℝ)","ℝ","undefined(ℝ)"),
	Case("ExactFirstIntMissing","∑(i:ℕ). (((i:ℤ)·powZN(undefined(ℤ),i)):ℝ)","ℝ","undefined(ℝ)"),
	Case("AffineDomainVariableRate","λ(v:ℝ).defined((μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(δ(n),scaleD(n,f(n+1))))(v))","ℝ→𝔹","λ(v:ℝ). 0≤v"),
	Case("AffineDomainPositivePath","defined((μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(δ(n),scaleD(n,f(n+1))))(0))","𝔹","true"),
	Case("AffineDomainNegativeStart","defined((μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(δ(n),scaleD(n,f(n+1))))(-2))","𝔹","false"),
	Case("AffineDomainAbsoluteRate","λ(v:ℝ).defined((μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(δ(n),scaleD(abs(n),f(n+1))))(v))","ℝ→𝔹","λ(v:ℝ). true"),
	Case("AffineDomainLaterNegative","defined((μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(δ(n),scaleD(3-n,f(n+1))))(0))","𝔹","false"),
	Case("AffineDomainZeroThenNegative","defined((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).addD(δ((n:ℝ)),scaleD(if n=7 then -1 else 0,f(n+1))))(0))","𝔹","false"),
	Case("AffineDomainPastNegative","defined((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).addD(δ((n:ℝ)),scaleD(if n=7 then -1 else 0,f(n+1))))(8))","𝔹","true"),
	Case("AffineDomainNaturalRate","defined((μ(f:ℕ→Distribution(ℕ)).λ(n:ℕ).addD(δ(n),scaleD((n:ℝ),f(n+1))))(0))","𝔹","true"),
	Case("AffineDomainSingularSeed","defined((μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(δ((n-5)⁻¹),scaleD(abs(n),f(n+1))))(0))","𝔹","false"),
	Case("AffineDomainMissingRate","defined((μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(δ(n),scaleD(undefined(ℝ),f(n+1))))(0))","𝔹","false"),
	Case("AffineDomainMissingStep","defined((μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(δ(n),scaleD(abs(n),f((n-1)⁻¹))))(1))","𝔹","false"),
	Case("AffineDomainMissingInput","defined((μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(δ(n),scaleD(abs(n),f(n+1))))(undefined(ℝ)))","𝔹","false"),
	Case("AffineDomainReordered","defined((μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(scaleD(n²,f(n+1)),δ(n)))(0))","𝔹","true"),
	Case("AffineDomainMixture","defined((μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(addD(δ(n),scaleD(n²,δ(n+1))),scaleD(2,f(n+1))))(0))","𝔹","true"),
	Case("AffineDomainNestedAtom","defined((μ(f:ℝ→Distribution(Distribution(ℝ))).λ(n:ℝ).addD(δ(δ(n)),scaleD(n²,f(n+1))))(0))","𝔹","true"),
	Case("AffineDomainFunctionAtom","defined((μ(f:ℝ→Distribution(ℝ→ℝ)).λ(n:ℝ).addD(δ(λ(z:ℝ).z+n),scaleD(n²,f(n+1))))(0))","𝔹","true"),
	Case("AffineDomainTypeAtom","defined((μ(f:ℝ→Distribution(Type)).λ(n:ℝ).addD(δ(Distribution(ℝ)),scaleD(abs(n),f(n+1))))(0))","𝔹","true"),
	Case("AffineDomainUnbounded","defined((μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(δ(n),scaleD(3,f(n+1))))(0))","𝔹","true"),
	Case("AffineDomainArbitraryRate","λ(q:ℝ).defined((μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(δ(n),scaleD(q,f(n+1))))(0))","ℝ→𝔹","λ(q:ℝ). 0≤q"),
	Case("AffineDomainFractional","defined((μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(δ(n),scaleD(n,f(n+1/3))))(0))","𝔹","true"),
	Case("AffineDomainExternalEmission","λ(h:ℝ→ℝ).defined((μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(δ(h(n)),scaleD(n,f(n+1))))(0))","(ℝ→ℝ)→𝔹","λ(h:ℝ→ℝ). holds(((0:ℝ)∈domain(μ(f:ℝ→Distribution(ℝ)). λ(n:ℝ). Λ(x:ℝ). δ(h(n))[x]+(scaleD(n,f(n+1)))[x])))"),
	Case("UniformForwardCaptured","λ(q:ℝ).defined((μ(f:ℝ→Distribution(ℝ)).λ(x:ℝ).f(guard(0≤q,x+1)))(0))","ℝ→𝔹","λ(q:ℝ). 0≤q"),
	Case("UniformForwardFunction","λ(q:ℝ).μ(f:ℝ→Distribution(ℝ)).λ(x:ℝ).f(guard(0≤q,x+1))","ℝ→ℝ→Distribution(ℝ)","λ(q:ℝ). λ(x:{x:ℝ | 0≤q}). Λ(x1:ℝ). 0"),
	Case("UniformForwardPresent","(λ(q:ℝ).defined((μ(f:ℝ→Distribution(ℝ)).λ(x:ℝ).f(guard(0≤q,x+1)))(0)))(3)","𝔹","true"),
	Case("UniformForwardFalse","(λ(q:ℝ).defined((μ(f:ℝ→Distribution(ℝ)).λ(x:ℝ).f(guard(0≤q,x+1)))(0)))(-1)","𝔹","false"),
	Case("UniformForwardMissing","defined((μ(f:ℝ→Distribution(ℝ)).λ(x:ℝ).f(guard(undefined(𝔹),x+1)))(0))","𝔹","false"),
	Case("UniformForwardStaysPartial","defined((μ(f:ℝ→Distribution(ℝ)).λ(x:ℝ).f(guard(x<3,x+1)))(0))","𝔹","false"),
	Case("UniformForwardExcluded","λ(q:ℝ).defined((μ(f:ℝ→Distribution(ℝ)).λ(x:ℝ).f(guard(q≠0,x+1)))(0))","ℝ→𝔹","λ(q:ℝ). q≠0"),
	Case("UniformForwardCompound","λ(q:ℝ).defined((μ(f:ℝ→Distribution(ℝ)).λ(x:ℝ).f(x+q⁻¹))(0))","ℝ→𝔹","λ(q:ℝ). q≠0"),
	Case("UniformForwardSecondInput","λ(q:ℝ).λ(u:ℝ).defined((μ(f:ℝ→Distribution(ℝ)).λ(x:ℝ).f(guard(0≤q,x+1)))(u))","ℝ→ℝ→𝔹","λ(q:ℝ). λ(u:ℝ). holds(0≤q)"),
	Case("UniformForwardNested","λ(q:ℝ).defined((μ(f:ℕ→Distribution(Distribution(ℝ))).λ(x:ℕ).f(guard(q≠0,x+1)))(0))","ℝ→𝔹","λ(q:ℝ). q≠0"),
	Case("UniformForwardPartialArg","λ(q:ℝ).defined((μ(f:ℝ→Distribution(ℝ)).λ(x:ℝ).f(guard(0≤q,x+1)))(undefined(ℝ)))","ℝ→𝔹","λ(q:ℝ). false"),
	Case("ForwardRankIncreasing","μ(f:ℝ→Distribution(ℝ)).λ(x:ℝ).f(guard(x≤3,x+1))","ℝ→Distribution(ℝ)","λ(x:ℝ). undefined(Distribution(ℝ))"),
	Case("ForwardRankBillion","defined((μ(f:ℝ→Distribution(ℝ)).λ(x:ℝ).f(guard(x<1000000000,x+1)))(0))","𝔹","false"),
	Case("ForwardRankDecreasing","defined((μ(f:ℝ→Distribution(ℝ)).λ(x:ℝ).f(guard(-1000000000≤x,x-1)))(2000000000))","𝔹","false"),
	Case("ForwardRankFraction","defined((μ(f:ℝ→Distribution(ℝ)).λ(x:ℝ).f(guard(x≤8,x+1/3)))(0))","𝔹","false"),
	Case("ForwardRankFractionDown","defined((μ(f:ℝ→Distribution(ℝ)).λ(x:ℝ).f(guard(x>2,x-1/7)))(9000000000))","𝔹","false"),
	Case("ForwardRankStrictBoundary","defined((μ(f:ℝ→Distribution(ℝ)).λ(x:ℝ).f(guard(x<3,x+1)))(3))","𝔹","false"),
	Case("ForwardRankClosedBoundary","defined((μ(f:ℝ→Distribution(ℝ)).λ(x:ℝ).f(guard(x≤3,x+1)))(3))","𝔹","false"),
	Case("ForwardRankCapturedBound","λ(b:ℝ).defined((μ(f:ℝ→Distribution(ℝ)).λ(x:ℝ).f(guard(x≤b,x+1)))(0))","ℝ→𝔹","λ(b:ℝ). false"),
	Case("ForwardRankTwoBounds","defined((μ(f:ℝ→Distribution(ℝ)).λ(x:ℝ).f(guard(0≤x∧x≤7,x+2)))(1))","𝔹","false"),
	Case("ForwardRankNaturalBound","defined((μ(f:ℕ→Distribution(ℝ)).λ(x:ℕ).f(guard(x≤7,x+2)))(0))","𝔹","false"),
	Case("ForwardRankIncreasingStays","defined((μ(f:ℝ→Distribution(ℝ)).λ(x:ℝ).f(guard(0≤x,x+2)))(0))","𝔹","true"),
	Case("ForwardRankDecreasingStays","defined((μ(f:ℝ→Distribution(ℝ)).λ(x:ℝ).f(guard(x<5,x-2)))(0))","𝔹","true"),
	Case("ForwardRankZeroStep","defined((μ(f:ℝ→Distribution(ℝ)).λ(x:ℝ).f(guard(x≤3,x)))(2))","𝔹","true"),
	Case("ForwardRankAsymptotic","defined((μ(f:ℝ→Distribution(ℝ)).λ(x:ℝ).f(guard(0<x,x/2)))(4))","𝔹","true"),
	Case("ForwardRankCapturedDrift","λ(q:ℝ).defined((μ(f:ℝ→Distribution(ℝ)).λ(x:ℝ).f(guard(0<x,x-q)))(4))","ℝ→𝔹","λ(q:ℝ). q≤0"),
	Case("ForwardRankNestedValue","defined((μ(f:ℝ→Distribution(Distribution(ℝ))).λ(x:ℝ).f(guard(x<8,x+1)))(0))","𝔹","false"),
	Case("ForwardRankMissingBound","defined((μ(f:ℝ→Distribution(ℝ)).λ(x:ℝ).f(guard(x<undefined(ℝ),x+1)))(0))","𝔹","false"),
	Case("KernelGuardRayCapturedDomain","λ(b:ℝ).λ(d:ℝ).defined((μ(f:ℝ→Distribution(ℝ)).λ(x:ℝ).f(guard(x≤b,x+d)))(0))","ℝ→ℝ→𝔹","λ(b:ℝ). λ(d:ℝ). holds(0≤b∧d≤0)"),
	Case("KernelGuardRayCapturedLower","λ(b:ℝ).λ(d:ℝ).defined((μ(f:ℝ→Distribution(ℝ)).λ(x:ℝ).f(guard(b<x,x+d)))(0))","ℝ→ℝ→𝔹","λ(b:ℝ). λ(d:ℝ). holds(b<0∧0≤d)"),
	Case("KernelGuardRayCapturedSource","λ(b:ℝ).λ(d:ℝ).μ(f:ℝ→Distribution(ℝ)).λ(x:ℝ).f(guard(b≤x,d+x))","ℝ→ℝ→ℝ→Distribution(ℝ)","λ(b:ℝ). λ(d:ℝ). λ(x:{x:ℝ | b≤x∧0≤d}). Λ(x1:ℝ). 0"),
	Case("KernelGuardRayNegativeStep","defined((μ(f:ℝ→Distribution(ℝ)).λ(x:ℝ).f(guard(x≤5,x-2)))(5))","𝔹","true"),
	Case("KernelGuardRayPositiveStep","defined((μ(f:ℝ→Distribution(ℝ)).λ(x:ℝ).f(guard(x≤5,x+2)))(5))","𝔹","false"),
	Case("KernelGuardRayStationaryStrict","defined((μ(f:ℝ→Distribution(ℝ)).λ(x:ℝ).f(guard(5<x,x+0)))(5))","𝔹","false"),
	Case("KernelGuardRayStationaryClosed","defined((μ(f:ℝ→Distribution(ℝ)).λ(x:ℝ).f(guard(5≤x,x+0)))(5))","𝔹","true"),
	Case("KernelGuardRayTestedStep","λ(d:ℝ).defined((μ(f:ℝ→Distribution(ℝ)).λ(x:ℝ).f(guard(x≤0,x+d)))(0))","ℝ→𝔹","λ(d:ℝ). d≤0"),
	Case("KernelGuardRayArbitraryBound","λ(b:ℝ).defined((μ(f:ℝ→Distribution(ℝ)).λ(x:ℝ).f(guard(x≤b,x+1)))(0))","ℝ→𝔹","λ(b:ℝ). false"),
	Case("KernelGuardRayPartialParameter","λ(q:ℝ).defined((μ(f:ℝ→Distribution(ℝ)).λ(x:ℝ).f(guard(0<x,x+q⁻¹)))(2))","ℝ→𝔹","λ(q:ℝ). 0<q"),
	Case("KernelGuardRayMissingBound","defined((μ(f:ℝ→Distribution(ℝ)).λ(x:ℝ).f(guard(undefined(ℝ)≤x,x+1)))(0))","𝔹","false"),
	Case("KernelGuardRayMissingStride","defined((μ(f:ℝ→Distribution(ℝ)).λ(x:ℝ).f(guard(x≤3,x+undefined(ℝ))))(0))","𝔹","false"),
	Case("KernelGuardRayNestedMass","λ(b:ℝ).λ(d:ℝ).massD((μ(f:ℝ→Distribution(Distribution(ℝ))).λ(x:ℝ).f(guard(b<x,d+x)))(1))","ℝ→ℝ→ℝ","λ(b:ℝ). λ(d:{d:ℝ | b<1∧0≤d}). (0:ℝ)"),
	Case("KernelGuardRaySignedStart","λ(b:ℝ).λ(d:ℝ).defined((μ(f:ℝ→Distribution(ℝ)).λ(x:ℝ).f(guard(x<b,x+d)))(-1/2))","ℝ→ℝ→𝔹","λ(b:ℝ). λ(d:ℝ). holds(-1/2<b∧d≤0)"),
	Case("KernelInvalidRateWhole","(μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(δ(n),scaleD(1000000000-n,f(n+1))))(0)","Distribution(ℝ)","undefined(Distribution(ℝ))"),
	Case("KernelInvalidRateMass","massD((μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(δ(n),scaleD(1000000000-n,f(n+1))))(0))","ℝ","undefined(ℝ)"),
	Case("KernelInvalidRateDensity","densityAtD((μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(δ(n),scaleD(1000000000-n,f(n+1))))(0),1/2)","ℝ","undefined(ℝ)"),
	Case("KernelInvalidRateDiffuse","(μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(lebesgueD(),scaleD(1000000000-n,f(n+1))))(0)","Distribution(ℝ)","undefined(Distribution(ℝ))"),
	Case("KernelInvalidRateDiffuseMass","massD((μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(lebesgueD(),scaleD(1000000000-n,f(n+1))))(0))","ℝ","undefined(ℝ)"),
	Case("KernelInvalidRateDiffuseDomain","defined((μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(lebesgueD(),scaleD(1000000000-n,f(n+1))))(0))","𝔹","false"),
	Case("KernelInvalidRateReordered","(μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(scaleD(n-3,f(n+1)),scaleD(-1,δ(n))))(0)","Distribution(ℝ)","undefined(Distribution(ℝ))"),
	Case("KernelInvalidRatePartialTest","massD(weightD(λ(z:ℝ).1/z,(μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(δ(n),scaleD(1000000000-n,f(n+1))))(0)))","ℝ","undefined(ℝ)"),
	Case("KernelInvalidRateZeroTrail","(μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).addD(δ((n:ℝ)),scaleD(if n=7 then -1 else 0,f(n+1))))(0)","Distribution(ℝ)","undefined(Distribution(ℝ))"),
	Case("KernelInvalidRatePastHole","defined((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).addD(δ((n:ℝ)),scaleD(if n=7 then -1 else 0,f(n+1))))(10))","𝔹","true"),
	Case("KernelInvalidRateHigherOrder","(μ(f:ℝ→Distribution(ℝ→ℝ)).λ(n:ℝ).addD(δ(λ(z:ℝ).z+n),scaleD(1000000000-n,f(n+1))))(0)","Distribution(ℝ→ℝ)","undefined(Distribution(ℝ→ℝ))"),
	Case("KernelInvalidRateType","(μ(f:ℝ→Distribution(Type)).λ(n:ℝ).addD(δ(Distribution(ℝ)),scaleD(-n-1,f(n+1))))(0)","Distribution(Type)","undefined(Distribution(Type))"),
	Case("KernelInvalidRateExternal","λ(h:ℝ→Distribution(ℝ)).(μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(h(n),scaleD(3-n,f(n+1))))(0)","(ℝ→Distribution(ℝ))→Distribution(ℝ)","λ(h:ℝ→Distribution(ℝ)). undefined(Distribution(ℝ))"),
	Case("KernelInvalidRatePartialUpdate","(μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(lebesgueD(),scaleD(abs(n),f((n-1)⁻¹))))(1)","Distribution(ℝ)","undefined(Distribution(ℝ))"),
	Case("KernelInvalidRateStillValid","defined((μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(δ(n),scaleD(n²,f(n+1))))(0))","𝔹","true"),
	Case("KernelInvalidRateOutside","defined((μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(δ(n),scaleD(if n<0 then -1 else 2,f(n+1))))(0))","𝔹","holds(((0:ℝ)∈domain(μ(f:ℝ→Distribution(ℝ)). λ(n:ℝ). Λ(x:ℝ). δ(n)[x]+(scaleD([¬(n<0)]·2+[n<0]·-1,f(n+1)))[x])))"),
	Case("StrictPowerInitial","λ(q:ℝ).∑(i:ℕ).mulR([i=0],powRN(q,i))","ℝ→ℝ","λ(q:ℝ). (1:ℝ)"),
	Case("StrictPowerThird","λ(q:ℝ).∑(i:ℕ).mulR([i=3],powRN(q,i))","ℝ→ℝ","λ(q:ℝ). q^3"),
	Case("StrictPowerReordered","λ(q:ℝ).∑(i:ℕ).mulR(powRN(q,i),[0=i])","ℝ→ℝ","λ(q:ℝ). (1:ℝ)"),
	Case("StrictPowerSuccessor","λ(q:ℝ).∑(i:ℕ).mulR([i=0],powRN(q,i+1))","ℝ→ℝ","λ(q:ℝ). q"),
	Case("StrictPowerRealQuery","λ(y:ℝ).λ(q:ℝ).∑(i:ℕ).mulR([((i:ℝ)=y)],powRN(q,i))","ℝ→ℝ→ℝ","λ(y:ℝ). λ(q:ℝ). [y=floorN(y)]·(guard(defined(y),q^floorN(y)))"),
	Case("StrictPowerLargeHit","∑(i:ℕ).mulR([i=1000000000],powRN(1,i))","ℝ","1"),
	Case("StrictPowerNoHitMissing","∑(i:ℕ).mulR([false],powRN(undefined(ℝ),i))","ℝ","undefined(ℝ)"),
	Case("StrictPowerInitialMissing","∑(i:ℕ).mulR([i=0],powRN(undefined(ℝ),i))","ℝ","undefined(ℝ)"),
	Case("StrictPowerZeroRate","∑(i:ℕ).mulR([i=0],powRN(0,i))","ℝ","1"),
	Case("StrictPowerZeroLater","∑(i:ℕ).mulR([i=2],powRN(0,i))","ℝ","0"),
	Case("StrictPowerNegative","∑(i:ℕ).mulR([i=3],powRN(-2,i))","ℝ","-8"),
	Case("StrictPowerRange","λ(q:ℝ).∑(i:ℕ).mulR([i≤2],powRN(q,i))","ℝ→ℝ","λ(q:ℝ). q^2+q+1"),
	Case("StrictPowerRangeOne","∑(i:ℕ).mulR([i≤2],powRN(1,i))","ℝ","3"),
	Case("StrictPowerRangeGrowing","∑(i:ℕ).mulR([i≤2],powRN(2,i))","ℝ","7"),
	Case("StrictPowerMaskedPole","λ(q:ℝ).∑(i:ℕ).mulR(([i=0]·((i:ℝ)-1)⁻¹),powRN(q,i))","ℝ→ℝ","λ(q:ℝ). (-1:ℝ)"),
	Case("StrictPowerSelectedPole","∑(i:ℕ).mulR(([i=1]·((i:ℝ)-1)⁻¹),powRN(0,i))","ℝ","undefined(ℝ)"),
	Case("StrictPowerCapturedTest","λ(h:ℕ→ℝ).λ(q:ℝ).∑(i:ℕ).mulR(([i=3]·h(i)),powRN(q,i))","(ℕ→ℝ)→ℝ→ℝ","λ(h:ℕ→ℝ). λ(q:ℝ). h(3)·q^3"),
	Case("StrictPowerUnknownPredicate","λ(p:ℕ→𝔹).λ(q:ℝ).∑(i:ℕ).mulR([p(i)],powRN(q,i))","(ℕ→𝔹)→ℝ→ℝ","λ(p:ℕ→𝔹). λ(q:ℝ). ∑(i:ℕ). mulR([p(i)],q^i)"),
	Case("MissingRowPole","∑(i:ℕ).mulR(guard(i≠1,(((i:ℝ)-1)⁻¹:ℝ)),[i=0])","ℝ","undefined(ℝ)"),
	Case("MissingRowOpposite","∑(i:ℕ).mulR([i=0],guard(i≠1,(1:ℝ)))","ℝ","undefined(ℝ)"),
	Case("MissingRowFar","∑(i:ℕ).mulR(guard(i≠1000000000,(1:ℝ)),[i=0])","ℝ","undefined(ℝ)"),
	Case("MissingRowEagerAdd","∑(i:ℕ).addR(mulR(guard(i≠5,(1:ℝ)),[i=0]),([i=0]:ℝ))","ℝ","undefined(ℝ)"),
	Case("MissingRowNegativeIndex","∑(i:ℤ).mulR(guard(i≠-13,(1:ℝ)),[i=0])","ℝ","undefined(ℝ)"),
	Case("MissingRowNonintegral","∑(i:ℕ).mulR(guard((i:ℝ)≠1/2,(1:ℝ)),[i=0])","ℝ","∑(i:ℕ). mulR((guard(i≠1/2,(1:ℝ))),[i=0])"),
	Case("MissingRowFiniteLast","∑(i:ℕ).[i<1000000]·(mulR(guard(i≠999999,(1:ℝ)),[i=0]))","ℝ","undefined(ℝ)"),
	Case("MissingRowFiniteOutside","∑(i:ℕ).[i<4]·(mulR(guard(i≠4,(1:ℝ)),[i=0]))","ℝ","1"),
	Case("MissingRowFiniteEmpty","∑(i:ℕ).[i<0]·(mulR(guard(i≠0,(1:ℝ)),[i=0]))","ℝ","0"),
	Case("MissingRowLazy","∑(i:ℕ).[i=0]·guard(i≠1,((i:ℝ)-1)⁻¹)","ℝ","-1"),
	Case("MissingRowLazyChosen","∑(i:ℕ).[i=1]·guard(i≠1,((i:ℝ)-1)⁻¹)","ℝ","undefined(ℝ)"),
	Case("MissingRowFunction","λ(h:ℕ→ℝ).∑(i:ℕ).mulR(guard(i≠14,(h(i):ℝ)),[i=0])","(ℕ→ℝ)→ℝ","λ(h:ℕ→ℝ). undefined(ℝ)"),
	Case("MissingRowUnknown","λ(p:ℕ→𝔹).∑(i:ℕ).mulR(guard(p(i),(1:ℝ)),[i=0])","(ℕ→𝔹)→ℝ","λ(p:ℕ→𝔹). ∑(i:ℕ). mulR((guard(p(i),(1:ℝ))),[i=0])"),
	Case("MissingRowOnlyNegative","∑(i:ℕ).mulR(guard(0≤(i:ℤ),(1:ℝ)),[i=0])","ℝ","1"),
	Case("KernelDensityRateFamily","λ(q:ℝ).λ(y:ℝ).densityAtD((μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(δ(n),scaleD(q,f(n+2))))(0),y)","ℝ→ℝ→ℝ","λ(q:ℝ). λ(y:{y:ℝ | 0≤q∧(q≠0∧y·(1/2)≠floorN(y·(1/2))∨q=0∧y≠0)}). (0:ℝ)"),
	Case("KernelDensityRateOrigin","λ(q:ℝ).densityAtD((μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(δ(n),scaleD(q,f(n+2))))(0),0)","ℝ→ℝ","λ(q:ℝ). undefined(ℝ)"),
	Case("KernelDensityRateBillion","λ(q:ℝ).densityAtD((μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(δ(n),scaleD(q,f(n+2))))(0),1000000000)","ℝ→ℝ","λ(q:{q:ℝ | q=0}). (0:ℝ)"),
	Case("KernelDensityRateOff","λ(q:ℝ).densityAtD((μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(δ(n),scaleD(q,f(n+2))))(0),1/2)","ℝ→ℝ","λ(q:{q:ℝ | 0≤q}). (0:ℝ)"),
	Case("KernelDensityRateBehind","λ(q:ℝ).densityAtD((μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(δ(n),scaleD(q,f(n+2))))(0),-2)","ℝ→ℝ","λ(q:{q:ℝ | 0≤q}). (0:ℝ)"),
	Case("KernelDensityRateDescending","λ(x:ℝ).λ(q:ℝ).λ(y:ℝ).densityAtD((μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(δ(n),scaleD(q,f(n-1/2))))(x),y)","ℝ→ℝ→ℝ→ℝ","λ(x:ℝ). λ(q:ℝ). λ(y:{y:ℝ | (defined(x))∧(0≤q∧(q≠0∧2·(-x+y)+floorN(-2·(-x+y))≠0∨q=0∧y≠x))}). (0:ℝ)"),
	Case("KernelDensityRateNatural","λ(q:ℝ).λ(y:ℝ).densityAtD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).addD(δ((n:ℝ)),scaleD(q,f(2+n))))(1),y)","ℝ→ℝ→ℝ","λ(q:ℝ). λ(y:{y:ℝ | 0≤q∧(q≠0∧y·(1/2)≠floorN(y·(1/2)-1/2)+1/2∨q=0∧y≠1)}). (0:ℝ)"),
	Case("KernelDensityRateZeroHit","(λ(q:ℝ).λ(y:ℝ).densityAtD((μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(δ(n),scaleD(q,f(n+2))))(0),y))(0)(2)","ℝ","0"),
	Case("KernelDensityRateZeroStart","(λ(q:ℝ).λ(y:ℝ).densityAtD((μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(δ(n),scaleD(q,f(n+2))))(0),y))(0)(0)","ℝ","undefined(ℝ)"),
	Case("KernelDensityRateGrowingHit","(λ(q:ℝ).λ(y:ℝ).densityAtD((μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(δ(n),scaleD(q,f(n+2))))(0),y))(3)(1000000000)","ℝ","undefined(ℝ)"),
	Case("KernelDensityRateGrowingMiss","(λ(q:ℝ).λ(y:ℝ).densityAtD((μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(δ(n),scaleD(q,f(n+2))))(0),y))(3)(1000000001)","ℝ","0"),
	Case("KernelDensityRateNegativeOff","(λ(q:ℝ).λ(y:ℝ).densityAtD((μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(δ(n),scaleD(q,f(n+2))))(0),y))(-1)(1/2)","ℝ","undefined(ℝ)"),
	Case("KernelDensityRateMissingOff","(λ(q:ℝ).λ(y:ℝ).densityAtD((μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(δ(n),scaleD(q,f(n+2))))(0),y))(undefined(ℝ))(1/2)","ℝ","undefined(ℝ)"),
	Case("KernelDensityRateMissingQuery","λ(q:ℝ).densityAtD((μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(δ(n),scaleD(q,f(n+2))))(0),undefined(ℝ))","ℝ→ℝ","λ(q:ℝ). undefined(ℝ)"),
	Case("KernelDensityRateMissingState","λ(q:ℝ).densityAtD((μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(δ(n),scaleD(q,f(n+2))))(undefined(ℝ)),1/2)","ℝ→ℝ","λ(q:ℝ). undefined(ℝ)"),
	Case("KernelDensityRateStationary","λ(q:ℝ).λ(y:ℝ).densityAtD((μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(δ(n),scaleD(q,f(n+0))))(3),y)","ℝ→ℝ→ℝ","λ(q:ℝ). λ(y:{y:ℝ | 0≤q∧y≠3}). (0:ℝ)"),
	Case("KernelDensityRateReversed","λ(q:ℝ).densityAtD((μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(scaleD(q,f(n+2)),δ(n)))(0),4)","ℝ→ℝ","λ(q:{q:ℝ | q=0}). (0:ℝ)"),
	Case("KernelDensityRateComputed","λ(q:ℝ).densityAtD((μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(δ(n),scaleD(q⁻¹,f(n+2))))(0),2)","ℝ→ℝ","λ(q:{q:ℝ | (guard(q≠0,0≤q))∧((guard(q≠0,false))∨(guard(q≠0,false)))}). (0:ℝ)"),
	Case("KernelDensityRateStateRate","densityAtD((μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(δ(n),scaleD(n,f(n+2))))(0),3/2)","ℝ","(λ(x:ℝ). (((μ(f:ℝ→Distribution(ℝ)). λ(n:ℝ). Λ(x:ℝ). δ(n)[x]+(scaleD(n,f(n+2)))[x])(0))[x])//λ[x])((3/2:ℝ))"),
	Case("KernelPunctureFamily","λ(b:ℝ).λ(d:ℝ).defined((μ(f:ℝ→Distribution(ℝ)).λ(x:ℝ).f(guard(x≠b,x+d)))(0))","ℝ→ℝ→𝔹","λ(b:ℝ). λ(d:ℝ). holds(d≠0∧b·d⁻¹≠floorN(b·d⁻¹)∨d=0∧-b≠0)"),
	Case("KernelPunctureNamedHole","λ(b:ℝ).defined((μ(f:ℝ→Distribution(ℝ)).λ(x:ℝ).f(guard(x≠b,x+1)))(0))","ℝ→𝔹","λ(b:ℝ). b≠floorN(b)"),
	Case("KernelPunctureStart","λ(a:ℝ).defined((μ(f:ℝ→Distribution(ℝ)).λ(x:ℝ).f(guard(x≠3,x+1/2)))(a))","ℝ→𝔹","λ(a:ℝ). 2·a+floorN(-2·a+6)≠6"),
	Case("KernelPunctureHit","defined((μ(f:ℝ→Distribution(ℝ)).λ(x:ℝ).f(guard(x≠1000000000,x+2)))(0))","𝔹","false"),
	Case("KernelPunctureMiss","defined((μ(f:ℝ→Distribution(ℝ)).λ(x:ℝ).f(guard(x≠1000000001,x+2)))(0))","𝔹","true"),
	Case("KernelPunctureBehind","defined((μ(f:ℝ→Distribution(ℝ)).λ(x:ℝ).f(guard(x≠-2,x+2)))(0))","𝔹","true"),
	Case("KernelPunctureNegativeStep","defined((μ(f:ℝ→Distribution(ℝ)).λ(x:ℝ).f(guard(x≠-1000000000,x-2)))(0))","𝔹","false"),
	Case("KernelPunctureOutsideLattice","defined((μ(f:ℝ→Distribution(ℝ)).λ(x:ℝ).f(guard(x≠1/2,x+1)))(0))","𝔹","true"),
	Case("KernelPunctureThirds","defined((μ(f:ℝ→Distribution(ℝ)).λ(x:ℝ).f(guard(x≠1,1/3+x)))(0))","𝔹","false"),
	Case("KernelPunctureStationary","defined((μ(f:ℝ→Distribution(ℝ)).λ(x:ℝ).f(guard(x≠1,x)))(0))","𝔹","true"),
	Case("KernelPunctureAtStart","defined((μ(f:ℝ→Distribution(ℝ)).λ(x:ℝ).f(guard(0≠x,x-1)))(0))","𝔹","false"),
	Case("KernelPunctureStationaryParam","(λ(b:ℝ).λ(d:ℝ).defined((μ(f:ℝ→Distribution(ℝ)).λ(x:ℝ).f(guard(x≠b,x+d)))(0)))(1)(0)","𝔹","true"),
	Case("KernelPunctureMissingStride","(λ(b:ℝ).λ(d:ℝ).defined((μ(f:ℝ→Distribution(ℝ)).λ(x:ℝ).f(guard(x≠b,x+d)))(0)))(1)(undefined(ℝ))","𝔹","undefined(𝔹)"),
	Case("KernelPunctureMissingHole","(λ(b:ℝ).λ(d:ℝ).defined((μ(f:ℝ→Distribution(ℝ)).λ(x:ℝ).f(guard(x≠b,x+d)))(0)))(undefined(ℝ))(3)","𝔹","undefined(𝔹)"),
	Case("KernelPunctureMissingStart","defined((μ(f:ℝ→Distribution(ℝ)).λ(x:ℝ).f(guard(x≠1,x+2)))(undefined(ℝ)))","𝔹","false"),
	Case("KernelPunctureAffinePole","λ(b:ℝ).defined((μ(f:ℝ→Distribution(ℝ)).λ(x:ℝ).f(guard(x+b≠0,x+1)))(0))","ℝ→𝔹","λ(b:ℝ). b+floorN(-b)≠0"),
	Case("KernelPunctureOtherSide","λ(b:ℝ).defined((μ(f:ℝ→Distribution(ℝ)).λ(x:ℝ).f(guard(b≠x,1+x)))(0))","ℝ→𝔹","λ(b:ℝ). b≠floorN(b)"),
	Case("KernelPunctureScaled","defined((μ(f:ℝ→Distribution(ℝ)).λ(x:ℝ).f(guard(2*x-3≠0,x+1/2)))(0))","𝔹","false"),
	Case("KernelPunctureNested","defined((μ(f:ℝ→Distribution(Distribution(ℝ))).λ(x:ℝ).f(guard(x≠3,x+2)))(0))","𝔹","true"),
	Case("KernelPunctureEmission","λ(b:ℝ).defined((μ(f:ℝ→Distribution(ℝ)).λ(x:ℝ).addD(δ((x+b)⁻¹),scaleD(1/2,f(x+1))))(0))","ℝ→𝔹","λ(b:ℝ). b+floorN(-b)≠0"),
	Case("KernelPunctureZeroEmission","λ(b:ℝ).defined((μ(f:ℝ→Distribution(ℝ)).λ(x:ℝ).addD(δ((x+b)⁻¹),scaleD(0,f(x+1))))(0))","ℝ→𝔹","λ(b:ℝ). b+floorN(-b)≠0"),
	Case("KernelPunctureCaptureMissingStride","defined((μ(f:ℝ→Distribution(ℝ)).λ(x:ℝ).f(guard(x≠1,x+undefined(ℝ))))(0))","𝔹","false"),
	Case("KernelPunctureCaptureMissingHole","defined((μ(f:ℝ→Distribution(ℝ)).λ(x:ℝ).f(guard(x≠undefined(ℝ),x+3)))(0))","𝔹","false"),
	Case("KernelPunctureExtraGuard","λ(b:ℝ).defined((μ(f:ℝ→Distribution(ℝ)).λ(x:ℝ).f(guard(x≠b∧x≠5,x+1)))(0))","ℝ→𝔹","λ(b:ℝ). false"),
	Case("GuardObserveHolds","λ(h:ℝ→𝔹).λ(x:ℝ).guard(holds(h(x)),(1:ℝ))","(ℝ→𝔹)→ℝ→ℝ","λ(h:ℝ→𝔹). λ(x:{x:ℝ | h(x)}). (1:ℝ)"),
	Case("GuardObserveNested","λ(h:ℝ→𝔹).λ(x:ℝ).holds(holds(h(x)))","(ℝ→𝔹)→ℝ→𝔹","λ(h:ℝ→𝔹). λ(x:ℝ). holds(h(x))"),
	Case("GuardObserveDefined","λ(h:ℝ→ℝ).λ(x:ℝ).holds(defined(h(x)))","(ℝ→ℝ)→ℝ→𝔹","λ(h:ℝ→ℝ). λ(x:ℝ). holds((x∈domain(h)))"),
	Case("GuardObserveReciprocal","λ(h:ℝ→ℝ).λ(x:ℝ).defined(h(x)⁻¹)","(ℝ→ℝ)→ℝ→𝔹","λ(h:ℝ→ℝ). λ(x:ℝ). holds(h(x)≠0)"),
	Case("GuardObserveRational","λ(h:ℕ→ℚ).λ(n:ℕ).defined(invQ(h(n)))","(ℕ→ℚ)→ℕ→𝔹","λ(h:ℕ→ℚ). λ(n:ℕ). holds(h(n)≠0)"),
	Case("GuardObserveComplex","λ(h:ℕ→ℂ).λ(n:ℕ).defined(h(n)⁻¹)","(ℕ→ℂ)→ℕ→𝔹","λ(h:ℕ→ℂ). λ(n:ℕ). holds(h(n)≠0)"),
	Case("GuardObserveRationalZero","defined(invQ((0:ℚ)))","𝔹","false"),
	Case("GuardObserveMissing","defined((undefined(ℝ))⁻¹)","𝔹","false"),
	Case("GuardObserveNonzero","defined((3:ℝ)⁻¹)","𝔹","true"),
	Case("GuardObserveMissingBool","holds(holds(undefined(𝔹)))","𝔹","false"),
	Case("GuardObserveCapturedPole","λ(b:ℝ).defined((μ(f:ℝ→Distribution(ℝ)).λ(x:ℝ).addD(δ((x+b)⁻¹),scaleD(1/2,f(x+1))))(0))","ℝ→𝔹","λ(b:ℝ). b+floorN(-b)≠0"),
	Case("GuardObserveZeroPole","λ(b:ℝ).massD((μ(f:ℝ→Distribution(ℝ)).λ(x:ℝ).addD(δ((x+b)⁻¹),scaleD(0,f(x+1))))(0))","ℝ→ℝ","λ(b:{b:ℝ | b+floorN(-b)≠0}). (1:ℝ)"),
	Case("GuardObserveHalfPole","λ(b:ℝ).massD((μ(f:ℝ→Distribution(ℝ)).λ(x:ℝ).addD(δ((x+b)⁻¹),scaleD(1/2,f(x+1))))(0))","ℝ→ℝ","λ(b:{b:ℝ | b+floorN(-b)≠0}). (2:ℝ)"),
	Case("GuardObserveSafeOffset","(λ(b:ℝ).massD((μ(f:ℝ→Distribution(ℝ)).λ(x:ℝ).addD(δ((x+b)⁻¹),scaleD(1/2,f(x+1))))(0)))(1/2)","ℝ","2"),
	Case("GuardObserveFarOffset","(λ(b:ℝ).massD((μ(f:ℝ→Distribution(ℝ)).λ(x:ℝ).addD(δ((x+b)⁻¹),scaleD(0,f(x+1))))(0)))(-1000000000)","ℝ","undefined(ℝ)"),
	Case("GuardObserveSilent","λ(b:ℝ).defined((μ(f:ℝ→Distribution(ℝ)).λ(x:ℝ).f(guard(holds(b≠x),x+1)))(0))","ℝ→𝔹","λ(b:ℝ). b≠floorN(b)"),
	Case("KernelIntersectTwoHoles","λ(a:ℝ).λ(b:ℝ).defined((μ(f:ℝ→Distribution(ℝ)).λ(x:ℝ).f(guard(x≠a∧x≠b,x+1)))(0))","ℝ→ℝ→𝔹","λ(a:ℝ). λ(b:ℝ). holds((holds(a≠floorN(a)))∧b≠floorN(b))"),
	Case("KernelIntersectOrder","λ(a:ℝ).λ(b:ℝ).defined((μ(f:ℝ→Distribution(ℝ)).λ(x:ℝ).f(guard(b≠x∧x≠a,x+1)))(0))","ℝ→ℝ→𝔹","λ(a:ℝ). λ(b:ℝ). holds(b≠floorN(b)∧(holds(a≠floorN(a))))"),
	Case("KernelIntersectBothMiss","(λ(a:ℝ).λ(b:ℝ).defined((μ(f:ℝ→Distribution(ℝ)).λ(x:ℝ).f(guard(x≠a∧x≠b,x+1)))(0)))(-2)(1/2)","𝔹","true"),
	Case("KernelIntersectLeftHit","(λ(a:ℝ).λ(b:ℝ).defined((μ(f:ℝ→Distribution(ℝ)).λ(x:ℝ).f(guard(x≠a∧x≠b,x+1)))(0)))(1000000000)(1/2)","𝔹","false"),
	Case("KernelIntersectRightHit","(λ(a:ℝ).λ(b:ℝ).defined((μ(f:ℝ→Distribution(ℝ)).λ(x:ℝ).f(guard(x≠a∧x≠b,x+1)))(0)))(-3)(999999999)","𝔹","false"),
	Case("KernelIntersectHalfLine","λ(b:ℝ).λ(d:ℝ).defined((μ(f:ℝ→Distribution(ℝ)).λ(x:ℝ).f(guard(0≤x∧x≠b,x+d)))(0))","ℝ→ℝ→𝔹","λ(b:ℝ). λ(d:ℝ). holds(0≤d∧(holds(d≠0∧b·d⁻¹≠floorN(b·d⁻¹)∨d=0∧-b≠0)))"),
	Case("KernelIntersectZeroStride","(λ(b:ℝ).λ(d:ℝ).defined((μ(f:ℝ→Distribution(ℝ)).λ(x:ℝ).f(guard(0≤x∧x≠b,x+d)))(0)))(1)(0)","𝔹","true"),
	Case("KernelIntersectZeroAtHole","(λ(b:ℝ).λ(d:ℝ).defined((μ(f:ℝ→Distribution(ℝ)).λ(x:ℝ).f(guard(0≤x∧x≠b,x+d)))(0)))(0)(0)","𝔹","false"),
	Case("KernelIntersectExit","(λ(b:ℝ).λ(d:ℝ).defined((μ(f:ℝ→Distribution(ℝ)).λ(x:ℝ).f(guard(0≤x∧x≠b,x+d)))(0)))(1)(-1)","𝔹","false"),
	Case("KernelIntersectInside","(λ(b:ℝ).λ(d:ℝ).defined((μ(f:ℝ→Distribution(ℝ)).λ(x:ℝ).f(guard(0≤x∧x≠b,x+d)))(0)))(1)(2)","𝔹","true"),
	Case("KernelIntersectThree","λ(a:ℝ).λ(b:ℝ).λ(c:ℝ).defined((μ(f:ℝ→Distribution(ℝ)).λ(x:ℝ).f(guard((x≠a∧x≠b)∧x≠c,x-2)))(1))","ℝ→ℝ→ℝ→𝔹","λ(a:ℝ). λ(b:ℝ). λ(c:ℝ). holds((holds((holds((a-1)·(1/2)+floorN(-(a-1)·(1/2))≠0))∧(holds((b-1)·(1/2)+floorN(-(b-1)·(1/2))≠0))))∧c·(1/2)+floorN(-c·(1/2)+1/2)≠1/2)"),
	Case("KernelIntersectSource","λ(b:ℝ).μ(f:ℝ→Distribution(Distribution(ℝ))).λ(x:ℝ).f(guard(x≠2∧x≠b,x+2))","ℝ→ℝ→Distribution(Distribution(ℝ))","λ(b:ℝ). λ(x:{x:ℝ | x·(1/2)+floorN(-x·(1/2)+1)≠1∧(holds((b-x)·(1/2)≠floorN((b-x)·(1/2))))}). Λ(x1:Distribution(ℝ)). 0"),
	Case("KernelIntersectScalarMissing","defined((μ(f:ℝ→Distribution(ℝ)).λ(x:ℝ).f(guard(x≠undefined(ℝ)∧x≠1,x+1)))(0))","𝔹","false"),
	Case("KernelIntersectPartialUpdate","defined((μ(f:ℝ→Distribution(ℝ)).λ(x:ℝ).f(guard(x≠2∧x≠3,guard(x≠0,x+1))))(0))","𝔹","false"),
	Case("KernelIntersectConstantTest","λ(b:ℝ).λ(q:ℝ).defined((μ(f:ℝ→Distribution(ℝ)).λ(x:ℝ).f(guard(0≤q∧x≠b,x+1)))(0))","ℝ→ℝ→𝔹","λ(b:ℝ). λ(q:ℝ). holds(0≤q∧(holds(b≠floorN(b))))"),
	Case("KernelIntersectOpaque","λ(h:ℝ→𝔹).defined((μ(f:ℝ→Distribution(ℝ)).λ(x:ℝ).f(guard(h(x)∧x≠1,x+2)))(0))","(ℝ→𝔹)→𝔹","λ(h:ℝ→𝔹). holds(((0:ℝ)∈domain(μ(f:ℝ→Distribution(ℝ)). λ(x:ℝ). f(guard(h(x)∧x≠1,x+2)))))"),
	Case("KernelIntersectNat","λ(a:ℕ).defined((μ(f:ℕ→Distribution(ℝ)).λ(x:ℕ).f(guard(x≠a∧x≠2,x+1)))(3))","ℕ→𝔹","λ(a:ℕ). a≤2"),
	Case("KernelNormalizedNestedAtStart","defined((μ(f:ℝ→Distribution(ℝ)).λ(x:ℝ).f(guard(x≠2∧x≠3,guard(x≠0,x+1))))(0))","𝔹","false"),
	Case("KernelNormalizedNestedAfter","defined((μ(f:ℝ→Distribution(ℝ)).λ(x:ℝ).f(guard(x≠2∧x≠3,guard(x≠0,x+1))))(4))","𝔹","true"),
	Case("KernelNormalizedNestedOrigin","λ(y:ℝ).defined((μ(f:ℝ→Distribution(ℝ)).λ(x:ℝ).f(guard(x≠2∧x≠3,guard(x≠0,x+1))))(y))","ℝ→𝔹","λ(y:ℝ). y+floorN(-y+2)≠2∧(y+floorN(-y+3)≠3∧y+floorN(-y)≠0)"),
	Case("KernelNormalizedNestedCaptured","λ(a:ℝ).λ(b:ℝ).defined((μ(f:ℝ→Distribution(ℝ)).λ(x:ℝ).f(guard(x≠a,guard(x≠b,x+1))))(0))","ℝ→ℝ→𝔹","λ(a:ℝ). λ(b:ℝ). holds((holds(a≠floorN(a)))∧b≠floorN(b))"),
	Case("KernelNormalizedBetaStep","λ(a:ℝ).defined((μ(f:ℝ→Distribution(ℝ)).λ(x:ℝ).f((λ(v:ℝ).guard(v≠a,v+2))(x)))(0))","ℝ→𝔹","λ(a:ℝ). a·(1/2)≠floorN(a·(1/2))"),
	Case("KernelNormalizedBetaHit","defined((μ(f:ℝ→Distribution(ℝ)).λ(x:ℝ).f((λ(v:ℝ).guard(v≠1000000000,v+2))(x)))(0))","𝔹","false"),
	Case("KernelNormalizedMissingTest","defined((μ(f:ℝ→Distribution(ℝ)).λ(x:ℝ).f(if undefined(𝔹) then x+1 else x-1))(0))","𝔹","false"),
	Case("KernelNormalizedSilentDistribution","μ(f:ℝ→Distribution(Distribution(ℝ))).λ(x:ℝ).f(guard(x≠1,guard(x≠2,x+1)))","ℝ→Distribution(Distribution(ℝ))","λ(x:{x:ℝ | x+floorN(-x+1)≠1∧x+floorN(-x+2)≠2}). Λ(x1:Distribution(ℝ)). 0"),
	Case("KernelNormalizedOpaque","λ(h:ℝ→𝔹).defined((μ(f:ℝ→Distribution(ℝ)).λ(x:ℝ).f(guard(h(x),guard(x≠2,x+1))))(0))","(ℝ→𝔹)→𝔹","λ(h:ℝ→𝔹). holds(((0:ℝ)∈domain(μ(x:ℝ→Distribution(ℝ)). λ(x1:ℝ). x(guard(h(x1)∧x1≠2,x1+1)))))"),
	Case("KernelNormalizedNatural","defined((μ(f:ℕ→Distribution(ℝ)).λ(x:ℕ).f(guard(x≠2,guard(x≠4,x+1))))(0))","𝔹","false"),
	Case("AbsentMaskReal","λ(h:ℕ→𝔹).λ(v:ℕ→ℝ).λ(n:ℕ).if h(n) then v(n) else undefined(ℝ)","(ℕ→𝔹)→(ℕ→ℝ)→ℕ→ℝ","λ(h:ℕ→𝔹). λ(v:ℕ→ℝ). λ(n:{n:ℕ | h(n)}). v(n)"),
	Case("AbsentMaskNatural","λ(h:ℕ→𝔹).λ(v:ℕ→ℕ).λ(n:ℕ).if h(n) then undefined(ℕ) else v(n)","(ℕ→𝔹)→(ℕ→ℕ)→ℕ→ℕ","λ(h:ℕ→𝔹). λ(v:ℕ→ℕ). λ(n:{n:ℕ | ¬h(n)}). v(n)"),
	Case("AbsentMaskInteger","λ(h:ℕ→𝔹).λ(v:ℕ→ℤ).λ(n:ℕ).if h(n) then v(n) else undefined(ℤ)","(ℕ→𝔹)→(ℕ→ℤ)→ℕ→ℤ","λ(h:ℕ→𝔹). λ(v:ℕ→ℤ). λ(n:{n:ℕ | h(n)}). v(n)"),
	Case("AbsentMaskRational","λ(h:ℕ→𝔹).λ(v:ℕ→ℚ).λ(n:ℕ).if h(n) then undefined(ℚ) else v(n)","(ℕ→𝔹)→(ℕ→ℚ)→ℕ→ℚ","λ(h:ℕ→𝔹). λ(v:ℕ→ℚ). λ(n:{n:ℕ | ¬h(n)}). v(n)"),
	Case("AbsentMaskComplex","λ(h:ℕ→𝔹).λ(v:ℕ→ℂ).λ(n:ℕ).if h(n) then v(n) else undefined(ℂ)","(ℕ→𝔹)→(ℕ→ℂ)→ℕ→ℂ","λ(h:ℕ→𝔹). λ(v:ℕ→ℂ). λ(n:{n:ℕ | h(n)}). v(n)"),
	Case("AbsentMaskExplicit","λ(p:𝔹).λ(v:ℝ). [¬p]·undefined(ℝ)+[p]·v","𝔹→ℝ→ℝ","λ(p:𝔹). λ(v:{v:ℝ | p}). v"),
	Case("AbsentMaskExplicitNegative","λ(p:𝔹).λ(v:ℝ). [¬p]·v+[p]·undefined(ℝ)","𝔹→ℝ→ℝ","λ(p:𝔹). λ(v:{v:ℝ | ¬p}). v"),
	Case("AbsentMaskBoth","λ(p:𝔹).if p then undefined(ℝ) else undefined(ℝ)","𝔹→ℝ","λ(p:𝔹). undefined(ℝ)"),
	Case("AbsentMaskMissingTest","if undefined(𝔹) then (4:ℝ) else undefined(ℝ)","ℝ","undefined(ℝ)"),
	Case("AbsentMaskOverlapping","λ(p:𝔹).λ(q:𝔹).[p]·(1:ℝ)+[q]·undefined(ℝ)","𝔹→𝔹→ℝ","λ(p:𝔹). λ(q:𝔹). [p]+[q]·(undefined(ℝ))"),
	Case("AbsentMaskRecursion","λ(a:ℝ).defined((μ(f:ℝ→Distribution(ℝ)).λ(x:ℝ).f(if x≠a then x+1 else undefined(ℝ)))(0))","ℝ→𝔹","λ(a:ℝ). a≠floorN(a)"),
	Case("AbsentMaskHit","defined((μ(f:ℝ→Distribution(ℝ)).λ(x:ℝ).f(if x=1000000000 then undefined(ℝ) else x+1))(0))","𝔹","false"),
	Case("AbsentMaskMiss","defined((μ(f:ℝ→Distribution(ℝ)).λ(x:ℝ).f(if x=1000000001 then undefined(ℝ) else x+2))(0))","𝔹","true"),
	Case("AbsentMaskUnknown","λ(p:ℝ→𝔹).defined((μ(f:ℝ→Distribution(ℝ)).λ(x:ℝ).f(if p(x) then x+2 else undefined(ℝ)))(0))","(ℝ→𝔹)→𝔹","λ(p:ℝ→𝔹). holds(((0:ℝ)∈domain(μ(x:ℝ→Distribution(ℝ)). λ(x1:ℝ). x(guard(p(x1),x1+2)))))"),
	Case("TelescopingGrowingAtom","massD(weightD(λ(z:ℝ).[z=3],(μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).addD(δ((n:ℝ)),scaleD(((n:ℝ)+2)*((n:ℝ)+1)⁻¹,f(n+1))))(0)))","ℝ","4"),
	Case("TelescopingFallingAtom","massD(weightD(λ(z:ℝ).[z=3],(μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).addD(δ((n:ℝ)),scaleD(((n:ℝ)+1)*((n:ℝ)+2)⁻¹,f(n+1))))(0)))","ℝ","1/4"),
	Case("TelescopingInitial","massD(weightD(λ(z:ℝ).[z=0],(μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).addD(δ((n:ℝ)),scaleD(((n:ℝ)+1)*((n:ℝ)+2)⁻¹,f(n+1))))(0)))","ℝ","1"),
	Case("TelescopingOffPath","massD(weightD(λ(z:ℝ).[z=3/2],(μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).addD(δ((n:ℝ)),scaleD(((n:ℝ)+2)*((n:ℝ)+1)⁻¹,f(n+1))))(0)))","ℝ","0"),
	Case("TelescopingInverseLeft","massD(weightD(λ(z:ℝ).[z=3],(μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).addD(δ((n:ℝ)),scaleD(((n:ℝ)+1)⁻¹*((n:ℝ)+2),f(n+1))))(0)))","ℝ","4"),
	Case("TelescopingBigAtom","massD(weightD(λ(z:ℝ).[z=1000000000],(μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).addD(δ((n:ℝ)),scaleD(((n:ℝ)+2)*((n:ℝ)+1)⁻¹,f(n+1))))(0)))","ℝ","1000000001"),
	Case("TelescopingShift","massD(weightD(λ(z:ℝ).[z=7],(μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).addD(δ((n:ℝ)),scaleD(((n:ℝ)+2)*((n:ℝ)+1)⁻¹,f(n+1))))(3)))","ℝ","2"),
	Case("TelescopingSymbolic","λ(x:ℝ).massD(weightD(λ(z:ℝ).[z=x],(μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).addD(δ((n:ℝ)),scaleD(((n:ℝ)+2)*((n:ℝ)+1)⁻¹,f(n+1))))(0)))","ℝ→ℝ","λ(x:ℝ). ([x=floorN(x)]·(floorN(x)+1):ℝ)"),
	Case("TelescopingReciprocalSymbolic","λ(x:ℝ).massD(weightD(λ(z:ℝ).[z=x],(μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).addD(δ((n:ℝ)),scaleD(((n:ℝ)+1)*((n:ℝ)+2)⁻¹,f(n+1))))(0)))","ℝ→ℝ","λ(x:ℝ). ([x=floorN(x)]·(floorN(x)+1)⁻¹:ℝ)"),
	Case("TelescopingReal","massD(weightD(λ(z:ℝ).[z=3],(μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(δ(n),scaleD((n+2)*(n+1)⁻¹,f(n+1))))(0)))","ℝ","4"),
	Case("TelescopingQuadratic","massD(weightD(λ(z:ℝ).[z=3],(μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(δ(n),scaleD(((n+1)^2+1)*(n^2+1)⁻¹,f(n+1))))(0)))","ℝ","10"),
	Case("TelescopingNegativeStride","massD(weightD(λ(z:ℝ).[z=-3],(μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(δ(n),scaleD(((n-1)^2+1)*(n^2+1)⁻¹,f(n-1))))(0)))","ℝ","10"),
	Case("TelescopingSwappedSum","massD(weightD(λ(z:ℝ).[z=3],(μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).addD(scaleD(((n:ℝ)+2)*((n:ℝ)+1)⁻¹,f(n+1)),δ((n:ℝ))))(0)))","ℝ","4"),
	Case("TelescopingPairEmission","massD(weightD(λ(z:ℝ).[z=3],(μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(addD(δ(n),δ(n+1)),scaleD((n+2)*(n+1)⁻¹,f(n+1))))(0)))","ℝ","7"),
	Case("TelescopingUnboundedMass","massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).addD(δ((n:ℝ)),scaleD(((n:ℝ)+2)*((n:ℝ)+1)⁻¹,f(n+1))))(0))","ℝ","undefined(ℝ)"),
	Case("TelescopingUnknownValidity","λ(a:ℝ).massD(weightD(λ(z:ℝ).[z=3],(μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(δ(n),scaleD((n+1+a)*(n+a)⁻¹,f(n+1))))(0)))","ℝ→ℝ","λ(a:ℝ). ∫dz [z=3]·((μ(f:ℝ→Distribution(ℝ)). λ(n:ℝ). Λ(x:ℝ). δ(n)[x]+(scaleD((a+n+1)·(a+n)⁻¹,f(n+1)))[x])(0))[z]"),
	Case("TelescopingPole","massD(weightD(λ(z:ℝ).[z=3],(μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(δ(n),scaleD((n+1)*n⁻¹,f(n+1))))(0)))","ℝ","undefined(ℝ)"),
	Case("TelescopingMissingUpdate","massD(weightD(λ(z:ℝ).[z=3],(μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).addD(δ((n:ℝ)),scaleD(((n:ℝ)+2)*((n:ℝ)+1)⁻¹,f(n+1))))(undefined(ℕ))))","ℝ","undefined(ℝ)"),
	Case("TelescopingOtherRatio","massD(weightD(λ(z:ℝ).[z=3],(μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).addD(δ((n:ℝ)),scaleD(((n:ℝ)+7)*((n:ℝ)+1)⁻¹,f(n+1))))(0)))","ℝ","∫dz [z=3]·((μ(f:ℕ→Distribution(ℝ)). λ(n:ℕ). Λ(x:ℝ). δ((n:ℝ))[x]+(scaleD(((n+7)·(n+1)⁻¹:ℝ),f(n+1)))[x])(0))[z]"),
	Case("TotalFactorSelection","λ(x:ℝ).∑(i:ℕ).mulR([(i:ℝ)=x],((i:ℝ)+1))","ℝ→ℝ","λ(x:ℝ). ([x=floorN(x)]·(floorN(x)+1):ℝ)"),
	Case("TotalFactorSelectionReciprocal","λ(x:ℝ).∑(i:ℕ).mulR(((i:ℝ)+1)⁻¹,[(i:ℝ)=x])","ℝ→ℝ","λ(x:ℝ). ([x=floorN(x)]·(floorN(x)+1)⁻¹:ℝ)"),
	Case("TotalFactorSelectionHit","(λ(x:ℝ).∑(i:ℕ).mulR([(i:ℝ)=x],((i:ℝ)+1)))(3)","ℝ","4"),
	Case("TotalFactorSelectionMiss","(λ(x:ℝ).∑(i:ℕ).mulR([(i:ℝ)=x],((i:ℝ)+1)))(3/2)","ℝ","0"),
	Case("TotalFactorSelectionLarge","(λ(x:ℝ).∑(i:ℕ).mulR(((i:ℝ)+1)⁻¹,[(i:ℝ)=x]))(1000000000)","ℝ","1/1000000001"),
	Case("TotalFactorSelectionSigned","λ(x:ℝ).∑(i:ℤ).mulR((i:ℝ)+1,[(i:ℝ)=x])","ℝ→ℝ","λ(x:ℝ). ([x=floor(x)]·(floor(x)+1):ℝ)"),
	Case("TotalFactorSelectionSignedHit","(λ(x:ℝ).∑(i:ℤ).mulR((i:ℝ)+1,[(i:ℝ)=x]))(-4)","ℝ","-3"),
	Case("TotalFactorSelectionSquare","λ(x:ℝ).∑(i:ℕ).mulR((i:ℝ)+1,[(i:ℝ)^2=x])","ℝ→ℝ","λ(x:ℝ). ([x=floorN(sqrt(abs(x)))^2]·(floorN(sqrt(abs(x)))+1):ℝ)"),
	Case("TotalFactorSelectionSquareMiss","(λ(x:ℝ).∑(i:ℕ).mulR((i:ℝ)+1,[(i:ℝ)^2=x]))(2)","ℝ","0"),
	Case("TotalFactorSelectionNested","λ(x:ℝ).∑(i:ℕ).mulR(mulR([(i:ℝ)=x],((i:ℝ)+1)),(i:ℝ)+2)","ℝ→ℝ","λ(x:ℝ). ([x=floorN(x)]·((floorN(x)+1)·(floorN(x)+2)):ℝ)"),
	Case("TotalFactorSelectionPole","(λ(x:ℝ).∑(i:ℕ).mulR([(i:ℝ)=x],((i:ℝ)-1)⁻¹))(3)","ℝ","undefined(ℝ)"),
	Case("TotalFactorSelectionMissingTest","(λ(x:ℝ).∑(i:ℕ).mulR([(i:ℝ)=x],((i:ℝ)+1)))(undefined(ℝ))","ℝ","undefined(ℝ)"),
	Case("TotalFactorSelectionPartialPayload","λ(x:ℝ).λ(h:ℕ→ℝ).∑(i:ℕ).mulR((i:ℝ)+1,[(i:ℝ)=x]·h(i))","ℝ→(ℕ→ℝ)→ℝ","λ(x:ℝ). λ(h:ℕ→ℝ). [x=floorN(x)]·(guard(defined(x),h(floorN(x))·(floorN(x)+1)))"),
	Case("TotalFactorSelectionOpaque","λ(x:ℝ).λ(h:ℕ→ℝ).∑(i:ℕ).mulR([(i:ℝ)=x],h(i))","ℝ→(ℕ→ℝ)→ℝ","λ(x:ℝ). λ(h:ℕ→ℝ). ∑(i:ℕ). mulR(h(i),[floorN(ceil(x))≤i∧i<floorN(floor(x)+1)])"),
	Case("UnboundedOffsetLinear","λ(x:ℝ).∑(i:ℕ).[(i+3:ℝ)=x]·((i:ℝ)+1)","ℝ→ℝ","λ(x:ℝ). ([x=floorN(x-3)+3]·(floorN(x-3)+1):ℝ)"),
	Case("UnboundedOffsetReverseStrict","λ(x:ℝ).∑(i:ℕ).mulR((i:ℝ)+1,[x=(3+i:ℝ)])","ℝ→ℝ","λ(x:ℝ). ([x=floorN(x-3)+3]·(floorN(x-3)+1):ℝ)"),
	Case("UnboundedOffsetAtStart","(λ(x:ℝ).∑(i:ℕ).[(i+3:ℝ)=x]·((i:ℝ)+1))(3)","ℝ","1"),
	Case("UnboundedOffsetBelow","(λ(x:ℝ).∑(i:ℕ).[(i+3:ℝ)=x]·((i:ℝ)+1))(2)","ℝ","0"),
	Case("UnboundedOffsetFraction","(λ(x:ℝ).∑(i:ℕ).[(i+3:ℝ)=x]·((i:ℝ)+1))(7/2)","ℝ","0"),
	Case("UnboundedOffsetSquare","λ(x:ℝ).∑(i:ℕ).[(i+3:ℝ)^2=x]·((i:ℝ)+1)","ℝ→ℝ","λ(x:ℝ). ([x=(floorN(sqrt(abs(x))-3)+3)^2]·(floorN(sqrt(abs(x))-3)+1):ℝ)"),
	Case("UnboundedOffsetSquareAt","(λ(x:ℝ).∑(i:ℕ).[(i+3:ℝ)^2=x]·((i:ℝ)+1))(25)","ℝ","3"),
	Case("UnboundedOffsetSquareBelow","(λ(x:ℝ).∑(i:ℕ).[(i+3:ℝ)^2=x]·((i:ℝ)+1))(4)","ℝ","0"),
	Case("UnboundedOffsetNaturalSquare","λ(x:ℝ).∑(i:ℕ).[x=((3+i)^2:ℝ)]·((i:ℝ)+1)","ℝ→ℝ","λ(x:ℝ). ([x=(floorN(sqrt(abs(x))-3)+3)^2]·(floorN(sqrt(abs(x))-3)+1):ℝ)"),
	Case("UnboundedOffsetNegative","(λ(x:ℝ).∑(i:ℕ).[((3+i)^2:ℝ)=x]·((i:ℝ)+1))(-9)","ℝ","0"),
	Case("UnboundedOffsetLarge","(λ(x:ℝ).∑(i:ℕ).[(1000000000+i:ℝ)=x]·((i:ℝ)+1))(1000000004)","ℝ","5"),
	Case("UnboundedOffsetParameter","λ(k:ℕ).λ(x:ℝ).∑(i:ℕ).[(k+i:ℝ)=x]·((i:ℝ)+1)","ℕ→ℝ→ℝ","λ(k:ℕ). λ(x:ℝ). [x=k+floorN(x-k)]·(guard(defined(k),(floorN(x-k)+1:ℝ)))"),
	Case("UnboundedOffsetPartialWeight","λ(h:ℕ→ℝ).λ(x:ℝ).∑(i:ℕ).[(i+3:ℝ)=x]·(h(i))","(ℕ→ℝ)→ℝ→ℝ","λ(h:ℕ→ℝ). λ(x:ℝ). [x=floorN(x-3)+3]·h(floorN(x-3))"),
	Case("UnboundedOffsetPartialWeightOff","λ(h:ℕ→ℝ).(λ(x:ℝ).∑(i:ℕ).[(i+3:ℝ)=x]·(h(i)))(1)","(ℕ→ℝ)→ℝ","λ(h:ℕ→ℝ). (0:ℝ)"),
	Case("UnboundedOffsetMissing","∑(i:ℕ).[(i+undefined(ℕ):ℝ)=2]·((i:ℝ)+1)","ℝ","undefined(ℝ)"),
	Case("UnboundedOffsetMissingTest","∑(i:ℕ).[(i+3:ℝ)=undefined(ℝ)]·((i:ℝ)+1)","ℝ","undefined(ℝ)"),
	Case("EmbeddedQuotientRise","massD(weightD(λ(z:ℝ).[z=3],(μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).addD(δ((n:ℝ)),scaleD(((n+2)/(n+1):ℝ),f(n+1))))(0)))","ℝ","4"),
	Case("EmbeddedQuotientFall","massD(weightD(λ(z:ℝ).[z=3],(μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).addD(δ((n:ℝ)),scaleD(((n+1)/(n+2):ℝ),f(n+1))))(0)))","ℝ","1/4"),
	Case("EmbeddedQuotientLarge","massD(weightD(λ(z:ℝ).[z=1000000000],(μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).addD(δ((n:ℝ)),scaleD(((n+2)/(n+1):ℝ),f(n+1))))(0)))","ℝ","1000000001"),
	Case("EmbeddedQuotientOrigin","massD(weightD(λ(z:ℝ).[z=0],(μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).addD(δ((n:ℝ)),scaleD(((n+1)/(n+2):ℝ),f(n+1))))(0)))","ℝ","1"),
	Case("EmbeddedQuotientShift","massD(weightD(λ(z:ℝ).[z=7],(μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).addD(δ((n:ℝ)),scaleD(((n+2)/(n+1):ℝ),f(n+1))))(3)))","ℝ","2"),
	Case("EmbeddedQuotientExplicit","massD(weightD(λ(z:ℝ).[z=3],(μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).addD(δ((n:ℝ)),scaleD(castQR((n+2)/(n+1)),f(n+1))))(0)))","ℝ","4"),
	Case("EmbeddedQuotientSwapped","massD(weightD(λ(z:ℝ).[z=3],(μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).addD(δ((n:ℝ)),scaleD((((n+1:ℚ)⁻¹)*(n+2:ℚ):ℝ),f(n+1))))(0)))","ℝ","4"),
	Case("EmbeddedQuotientSymbolic","λ(x:ℝ).massD(weightD(λ(z:ℝ).[z=x],(μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).addD(δ((n:ℝ)),scaleD(((n+2)/(n+1):ℝ),f(n+1))))(0)))","ℝ→ℝ","λ(x:ℝ). ([x=floorN(x)]·(floorN(x)+1):ℝ)"),
	Case("EmbeddedQuotientReparsed","massD(weightD(λ(z:ℝ).[z=3],(μ(f:ℕ→Distribution(ℝ)). λ(n:ℕ). Λ(x:ℝ). δ((n:ℝ))[x]+(scaleD(((n+2)·(n+1)⁻¹:ℝ),f(n+1)))[x])(0)))","ℝ","4"),
	Case("EmbeddedQuotientPole","massD(weightD(λ(z:ℝ).[z=3],(μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).addD(δ((n:ℝ)),scaleD(((n+1)/n:ℝ),f(n+1))))(0)))","ℝ","undefined(ℝ)"),
	Case("EmbeddedQuotientWrongShift","massD(weightD(λ(z:ℝ).[z=3],(μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).addD(δ((n:ℝ)),scaleD(((n+5)/(n+1):ℝ),f(n+1))))(0)))","ℝ","∫dz [z=3]·((μ(f:ℕ→Distribution(ℝ)). λ(n:ℕ). Λ(x:ℝ). δ((n:ℝ))[x]+(scaleD(((n+5)·(n+1)⁻¹:ℝ),f(n+1)))[x])(0))[z]"),
	Case("EmbeddedQuotientVisitEquality","massD(weightD(λ(z:ℝ).[z=3],(μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(δ(n),scaleD((if n<0 then 99 else n+2)*(n+1)⁻¹,f(n+1))))(0)))","ℝ","4"),
	Case("EmbeddedQuotientVisitGuard","massD(weightD(λ(z:ℝ).[z=3],(μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(δ(n),scaleD(guard(0≤n,n+2)*(n+1)⁻¹,f(n+1))))(0)))","ℝ","4"),
	Case("PrintReciprocalScaleLeft","λ(i:ℕ).(5*((i+4+1):ℚ)⁻¹*((i+4+2):ℚ)⁻¹:ℝ)","ℕ→ℝ","λ(i:ℕ). (5·(i+4+1)⁻¹·(i+4+2)⁻¹:ℝ)"),
	Case("PrintReciprocalScaleRight","λ(i:ℕ).(((i+4+2):ℚ)⁻¹*(((i+4+1):ℚ)⁻¹*5):ℝ)","ℕ→ℝ","λ(i:ℕ). (5·(i+4+1)⁻¹·(i+4+2)⁻¹:ℝ)"),
	Case("PrintReciprocalSeparated","λ(i:ℕ).(((i+4+2):ℚ)⁻¹*5*((i+4+1):ℚ)⁻¹:ℝ)","ℕ→ℝ","λ(i:ℕ). (5·(i+4+1)⁻¹·(i+4+2)⁻¹:ℝ)"),
	Case("PrintReciprocalNegative","λ(i:ℕ).((-5)*((i+4+2):ℚ)⁻¹*((i+4+1):ℚ)⁻¹:ℝ)","ℕ→ℝ","λ(i:ℕ). (-5·(i+4+1)⁻¹·(i+4+2)⁻¹:ℝ)"),
	Case("PrintReciprocalThree","λ(i:ℕ).(((i+4+2):ℚ)⁻¹*(((i+2):ℚ)⁻¹*((i+4+1):ℚ)⁻¹):ℝ)","ℕ→ℝ","λ(i:ℕ). ((i+2)⁻¹·(i+4+1)⁻¹·(i+4+2)⁻¹:ℝ)"),
	Case("PrintReciprocalPole","defined((λ(i:ℕ).(((i:ℚ)⁻¹)*5*((i+4+2):ℚ)⁻¹:ℝ))(0))","𝔹","false"),
	Case("PrintReciprocalZero","(λ(i:ℕ).(((i:ℚ)⁻¹)*0*((i+4+2):ℚ)⁻¹:ℝ))(0)","ℝ","undefined(ℝ)"),
	Case("PrintReciprocalMasked","λ(i:ℕ).([i=0]·(((i:ℚ)⁻¹)*5*((i+4+2):ℚ)⁻¹):ℝ)","ℕ→ℝ","λ(i:{i:ℕ | i≠0}). [i=0]·(5/6·0⁻¹)"),
	Case("ExitWeightAtom","massD(weightD(λ(z:ℝ).[z=3],(μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).addD(scaleD((1/(n+2):ℝ),δ((n:ℝ))),scaleD(((n+1)/(n+2):ℝ),f(n+1))))(0)))","ℝ","1/20"),
	Case("ExitWeightStart","massD(weightD(λ(z:ℝ).[z=0],(μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).addD(scaleD((1/(n+2):ℝ),δ((n:ℝ))),scaleD(((n+1)/(n+2):ℝ),f(n+1))))(0)))","ℝ","1/2"),
	Case("ExitWeightOrigin","massD(weightD(λ(z:ℝ).[z=4],(μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).addD(scaleD((1/(n+2):ℝ),δ((n:ℝ))),scaleD(((n+1)/(n+2):ℝ),f(n+1))))(4)))","ℝ","1/6"),
	Case("ExitWeightShifted","massD(weightD(λ(z:ℝ).[z=7],(μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).addD(scaleD((1/(n+2):ℝ),δ((n:ℝ))),scaleD(((n+1)/(n+2):ℝ),f(n+1))))(3)))","ℝ","1/18"),
	Case("ExitWeightOffPath","massD(weightD(λ(z:ℝ).[z=3/2],(μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).addD(scaleD((1/(n+2):ℝ),δ((n:ℝ))),scaleD(((n+1)/(n+2):ℝ),f(n+1))))(0)))","ℝ","0"),
	Case("ExitWeightSymbolic","λ(x:ℝ).massD(weightD(λ(z:ℝ).[z=x],(μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).addD(scaleD((1/(n+2):ℝ),δ((n:ℝ))),scaleD(((n+1)/(n+2):ℝ),f(n+1))))(0)))","ℝ→ℝ","λ(x:ℝ). ([x=floorN(x)]·((floorN(x)+1)⁻¹·(floorN(x)+2)⁻¹):ℝ)"),
	Case("ExitWeightMass","massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).addD(scaleD((1/(n+2):ℝ),δ((n:ℝ))),scaleD(((n+1)/(n+2):ℝ),f(n+1))))(0))","ℝ","1"),
	Case("ExitWeightMassShift","massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).addD(scaleD((1/(n+2):ℝ),δ((n:ℝ))),scaleD(((n+1)/(n+2):ℝ),f(n+1))))(4))","ℝ","1"),
	Case("ExitWeightDensityHole","densityAtD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).addD(scaleD((1/(n+2):ℝ),δ((n:ℝ))),scaleD(((n+1)/(n+2):ℝ),f(n+1))))(0),3)","ℝ","undefined(ℝ)"),
	Case("ExitWeightDensityZero","densityAtD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).addD(scaleD((1/(n+2):ℝ),δ((n:ℝ))),scaleD(((n+1)/(n+2):ℝ),f(n+1))))(0),3/2)","ℝ","0"),
	Case("ExitWeightLarge","massD(weightD(λ(z:ℝ).[z=1000000000],(μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).addD(scaleD((1/(n+2):ℝ),δ((n:ℝ))),scaleD(((n+1)/(n+2):ℝ),f(n+1))))(0)))","ℝ","1/1000000003000000002"),
	Case("ExitWeightPole","massD(weightD(λ(z:ℝ).[z=3],(μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).addD(scaleD((1/n:ℝ),δ((n:ℝ))),scaleD(((n+1)/(n+2):ℝ),f(n+1))))(0)))","ℝ","undefined(ℝ)"),
	Case("ExitWeightPassedPole","massD(weightD(λ(z:ℝ).[z=3],(μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).addD(scaleD((1/n:ℝ),δ((n:ℝ))),scaleD(((n+1)/(n+2):ℝ),f(n+1))))(1)))","ℝ","1/6"),
	Case("ExitWeightMixture","massD(weightD(λ(z:ℝ).[z=3],(μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).addD(addD(scaleD((1/(n+2):ℝ),δ((n:ℝ))),scaleD((1/(n+2):ℝ),δ((n+1:ℝ)))),scaleD(((n+1)/(n+2):ℝ),f(n+1))))(0)))","ℝ","2/15"),
	Case("ExitWeightAdded","massD(weightD(λ(z:ℝ).[z=3],(μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).addD(scaleD(((1/(n+2)+1/(n+2)):ℝ),δ((n:ℝ))),scaleD(((n+1)/(n+2):ℝ),f(n+1))))(0)))","ℝ","1/10"),
	Case("ExitWeightProduct","massD(weightD(λ(z:ℝ).[z=3],(μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).addD(scaleD(((1/(n+2)*(n+1)):ℝ),δ((n:ℝ))),scaleD(((n+1)/(n+2):ℝ),f(n+1))))(0)))","ℝ","1/5"),
	Case("ExitWeightRealSquareInv","massD(weightD(λ(z:ℝ).[z=3],(μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(scaleD((n^2)⁻¹,δ((n:ℝ))),scaleD(1/2,f(n+1))))(1)))","ℝ","1/36"),
	Case("ExitWeightNegative","massD(weightD(λ(z:ℝ).[z=3],(μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).addD(scaleD((-1/(n+2):ℝ),δ((n:ℝ))),scaleD(((n+1)/(n+2):ℝ),f(n+1))))(0)))","ℝ","∫dz [z=3]·((μ(f:ℕ→Distribution(ℝ)). λ(n:ℕ). Λ(x:ℝ). ((-(n+2)⁻¹:ℝ))·δ((n:ℝ))[x]+(scaleD(((n+1)·(n+2)⁻¹:ℝ),f(n+1)))[x])(0))[z]"),
	Case("DecreasingPairStandard","∑(i:ℕ).((i+1)⁻¹*(i+2)⁻¹:ℝ)","ℝ","1"),
	Case("DecreasingPairRational","∑(i:ℕ).((i+1)⁻¹*(i+2)⁻¹:ℚ)","ℚ","1"),
	Case("DecreasingPairShift","∑(i:ℕ).((i+4+1)⁻¹*5*(i+4+2)⁻¹:ℝ)","ℝ","1"),
	Case("DecreasingPairSigned","∑(i:ℕ).((-3)*(i+2)⁻¹*(i+3)⁻¹:ℚ)","ℚ","-3/2"),
	Case("DecreasingPairHalf","∑(i:ℕ).(((i:ℝ)+1/2)⁻¹*((i:ℝ)+3/2)⁻¹)","ℝ","2"),
	Case("DecreasingPairStride","∑(i:ℕ).((2*i+1)⁻¹*(2*i+3)⁻¹:ℝ)","ℝ","∑(i:ℕ). ((2·i+1)⁻¹·(2·i+3)⁻¹:ℝ)"),
	Case("DecreasingPairProduct","∑(i:ℕ).(((i+1)*(i+2))⁻¹:ℝ)","ℝ","1"),
	Case("DecreasingPairSquaredDenominator","∑(i:ℕ).((((i:ℝ)^2+3*i+2))⁻¹)","ℝ","∑(i:ℕ). ((i^2+3·i+2)⁻¹:ℝ)"),
	Case("DecreasingPairBillion","∑(i:ℕ).((i+1000000000)⁻¹*(i+1000000001)⁻¹:ℝ)","ℝ","1/1000000000"),
	Case("DecreasingPairExitMass","massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).addD(scaleD((1/(n+2):ℝ),δ((n:ℝ))),scaleD(((n+1)/(n+2):ℝ),f(n+1))))(0))","ℝ","1"),
	Case("DecreasingPairExitShifted","massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).addD(scaleD((1/(n+2):ℝ),δ((n:ℝ))),scaleD(((n+1)/(n+2):ℝ),f(n+1))))(4))","ℝ","1"),
	Case("DecreasingPairExitScaled","massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).addD(scaleD((2/(n+2):ℝ),δ((n:ℝ))),scaleD(((n+1)/(n+2):ℝ),f(n+1))))(0))","ℝ","2"),
	Case("DecreasingPairDifferentTail","∑(i:ℕ).((i+1)⁻¹*(i+3)⁻¹:ℝ)","ℝ","3/4"),
	Case("DecreasingPairHarmonic","∑(i:ℕ).((i+1)⁻¹:ℝ)","ℝ","∑(i:ℕ). ((i+1)⁻¹:ℝ)"),
	Case("DecreasingPairLateFault","∑(i:ℕ).guard(i≠4,((i+1)⁻¹*(i+2)⁻¹:ℝ))","ℝ","undefined(ℝ)"),
	Case("DecreasingPairSameSamples","∑(i:ℕ).((i+1)⁻¹*(i+2)⁻¹:ℝ)+[i=4]·1","ℝ","2"),
	Case("DecreasingPairMisleadingPrefix","∑(i:ℕ).((i+1)⁻¹*(i+2)⁻¹*(if i=2 then 7 else 1):ℝ)","ℝ","3/2"),
	Case("DecreasingPairLatePole","(λ(a:ℝ).∑(i:ℕ).(a+(i:ℝ))⁻¹*(a+1+(i:ℝ))⁻¹)(-2)","ℝ","undefined(ℝ)"),
	Case("StatePositiveStartAtom","λ(k:ℕ).massD(weightD(λ(z:ℝ).[z=3],(μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).addD(δ((n:ℝ)),scaleD(((n+2)/(n+1):ℝ),f(n+1))))(k)))","ℕ→ℝ","λ(k:ℕ). ∑(i:ℕ). (guard(defined(k),(guard(defined(k),(1:ℝ)))·(guard(defined(k),[(k+i)=3]))))·(guard(defined(k),(k+i+1:ℝ)))·(guard(defined(k),(k+1:ℝ)))⁻¹"),
	Case("StatePositiveStartQuery","λ(k:ℕ).λ(x:ℝ).massD(weightD(λ(z:ℝ).[z=x],(μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).addD(δ((n:ℝ)),scaleD(((n+2)/(n+1):ℝ),f(n+1))))(k)))","ℕ→ℝ→ℝ","λ(k:ℕ). λ(x:ℝ). ([x=k+floorN(x-k)]·((k+1)⁻¹·(k+floorN(x-k)+1)):ℝ)"),
	Case("StatePositiveExitAtom","λ(k:ℕ).λ(x:ℝ).massD(weightD(λ(z:ℝ).[z=x],(μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).addD(scaleD((1/(n+2):ℝ),δ((n:ℝ))),scaleD(((n+1)/(n+2):ℝ),f(n+1))))(k)))","ℕ→ℝ→ℝ","λ(k:ℕ). λ(x:ℝ). ([x=k+floorN(x-k)]·((k+floorN(x-k)+1)⁻¹·(k+floorN(x-k)+2)⁻¹·(k+1)):ℝ)"),
	Case("StatePositiveExitMass","λ(k:ℕ).massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).addD(scaleD((1/(n+2):ℝ),δ((n:ℝ))),scaleD(((n+1)/(n+2):ℝ),f(n+1))))(k))","ℕ→ℝ","λ(k:ℕ). (1:ℝ)"),
	Case("StatePositiveStartOrigin","λ(k:ℕ).massD(weightD(λ(z:ℝ).[z=(k:ℝ)],(μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).addD(δ((n:ℝ)),scaleD(((n+2)/(n+1):ℝ),f(n+1))))(k)))","ℕ→ℝ","λ(k:ℕ). ∑(i:ℕ). (guard(defined(k),(guard(defined(k),(1:ℝ)))·(guard(defined(k),[(k+i)=k]))))·(guard(defined(k),(k+i+1:ℝ)))·(guard(defined(k),(k+1:ℝ)))⁻¹"),
	Case("StatePositiveRealStart","λ(s:ℝ).massD(weightD(λ(z:ℝ).[z=3],(μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(δ(n),scaleD(((n+1)^2+1)*(n^2+1)⁻¹,f(n+1))))(s)))","ℝ→ℝ","λ(s:{s:ℝ | s+floorN(-s+3)≠3∨(-floorN(-s+3)+3)^2≠-1}). ([s+floorN(-s+3)=3]·(10·((-floorN(-s+3)+3)^2+1)⁻¹):ℝ)"),
	Case("StatePositiveMissingCall","λ(h:ℕ→ℕ).massD(weightD(λ(z:ℝ).[z=3],(μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).addD(δ((n:ℝ)),scaleD(((n+2)/(n+1):ℝ),f(n+1))))(h(0))))","(ℕ→ℕ)→ℝ","λ(h:{h:ℕ→ℕ | (0∈domain(h))}). ∑(i:ℕ). (guard((0∈domain(h)),(guard((0∈domain(h)),(1:ℝ)))·(guard((0∈domain(h)),[(h(0)+i)=3]))))·(guard((0∈domain(h)),(h(0)+i+1:ℝ)))·(guard((0∈domain(h)),(h(0)+1:ℝ)))⁻¹"),
	Case("StatePositiveMissingApplied","(λ(h:ℕ→ℕ).massD(weightD(λ(z:ℝ).[z=3],(μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).addD(δ((n:ℝ)),scaleD(((n+2)/(n+1):ℝ),f(n+1))))(h(0)))))(λ(j:ℕ).undefined(ℕ))","ℝ","undefined(ℝ)"),
	Case("StatePositivePresentApplied","(λ(h:ℕ→ℕ).massD(weightD(λ(z:ℝ).[z=3],(μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).addD(δ((n:ℝ)),scaleD(((n+2)/(n+1):ℝ),f(n+1))))(h(0)))))(λ(j:ℕ).2)","ℝ","4/3"),
	Case("StatePositiveStartBeyond","(λ(k:ℕ).massD(weightD(λ(z:ℝ).[z=3],(μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).addD(δ((n:ℝ)),scaleD(((n+2)/(n+1):ℝ),f(n+1))))(k))))(4)","ℝ","0"),
	Case("StatePositiveExitAt","(λ(k:ℕ).massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).addD(scaleD((1/(n+2):ℝ),δ((n:ℝ))),scaleD(((n+1)/(n+2):ℝ),f(n+1))))(k)))(4)","ℝ","1"),
	Case("StatePositiveRealHistory","massD(weightD(λ(z:ℝ).[z=3],(μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).addD(δ(n),scaleD((n+2)*(n+1)⁻¹,f(n+1))))(0)))","ℝ","4"),
	Case("PositiveBoundHalf","λ(i:ℕ).nonzeroQ((i:ℚ)+1/2)","ℕ→𝔹","λ(i:ℕ). true"),
	Case("PositiveBoundCast","λ(i:ℕ).nonzeroR((i:ℝ)+3/2)","ℕ→𝔹","λ(i:ℕ). true"),
	Case("PositiveBoundRationalTest","λ(i:ℕ).i≠-17/3","ℕ→𝔹","λ(i:ℕ). true"),
	Case("PositiveBoundPartial","λ(h:ℕ→ℕ).nonzeroQ((h(0):ℚ)+1/2)","(ℕ→ℕ)→𝔹","λ(h:{h:ℕ→ℕ | (0∈domain(h))}). true"),
	Case("PositiveBoundMissing","(λ(h:ℕ→ℕ).nonzeroQ((h(0):ℚ)+1/2))(λ(n:ℕ).undefined(ℕ))","𝔹","undefined(𝔹)"),
	Case("PositiveBoundPresent","(λ(h:ℕ→ℕ).nonzeroQ((h(0):ℚ)+1/2))(λ(n:ℕ).0)","𝔹","true"),
	Case("PositiveBoundEven","λ(x:ℝ).nonzeroR(x^2+1)","ℝ→𝔹","λ(x:ℝ). true"),
	Case("PositiveBoundReciprocal","λ(x:ℝ).nonzeroR((x^2)⁻¹)","ℝ→𝔹","λ(x:{x:ℝ | x≠0}). true"),
	Case("PositiveBoundPole","(λ(x:ℝ).nonzeroR((x^2)⁻¹))(0)","𝔹","undefined(𝔹)"),
	Case("PositiveBoundPossibleZero","λ(i:ℕ).i≠1/2+1/2","ℕ→𝔹","λ(i:ℕ). i≠1"),
	Case("PositiveBoundZeroAtOne","(λ(i:ℕ).i≠1/2+1/2)(1)","𝔹","false"),
	Case("PositiveBoundFractionSum","∑(i:ℕ).((i+1/2)⁻¹*(i+3/2)⁻¹:ℚ)","ℚ","2"),
	Case("PositiveBoundSignedSum","∑(i:ℕ).(-3*(i+2/3)⁻¹*(i+5/3)⁻¹:ℝ)","ℝ","-9/2"),
	Case("PositiveBoundShiftSum","∑(i:ℕ).((i+17/3)⁻¹*(i+20/3)⁻¹:ℝ)","ℝ","3/17"),
	Case("PositiveBoundMissingRow","∑(i:ℕ).guard(i≠4,((i+1/2)⁻¹*(i+3/2)⁻¹:ℚ))","ℚ","undefined(ℚ)"),
	Case("ExactPairSwapped","∑(i:ℕ).((i+3/2)⁻¹*(i+1/2)⁻¹:ℚ)","ℚ","2"),
	Case("ExactPairSigned","∑(i:ℕ).((i+7/4)⁻¹*(-2)*(i+3/4)⁻¹:ℚ)","ℚ","-8/3"),
	Case("ExactPairZero","∑(i:ℕ).(0*(i+1/2)⁻¹*(i+3/2)⁻¹:ℚ)","ℚ","0"),
	Case("ExactPairReal","∑(i:ℕ).(3*(i+8/5)⁻¹*(i+13/5)⁻¹:ℝ)","ℝ","15/8"),
	Case("ExactPairThird","∑(i:ℕ).((i+4/3)⁻¹*(i+1/3)⁻¹:ℚ)","ℚ","3"),
	Case("ExactPairProduct","∑(i:ℕ).(((i+1/4)*(i+5/4))⁻¹:ℚ)","ℚ","4"),
	Case("ExactPairNonAdjacent","∑(i:ℕ).((i+1/2)⁻¹*(i+7/2)⁻¹:ℚ)","ℚ","46/45"),
	Case("ExactPairHole","∑(i:ℕ).(guard(i≠7,(i+1/3)⁻¹*(i+4/3)⁻¹):ℚ)","ℚ","undefined(ℚ)"),
	Case("ExactPairMaskedLate","∑(i:ℕ).([i<10]*(i+1/2)⁻¹*(i+3/2)⁻¹:ℚ)","ℚ","40/21"),
	Case("ExactPairChangedLate","∑(i:ℕ).((i+1/2)⁻¹*(i+3/2)⁻¹+[i=3]:ℚ)","ℚ","3"),
	Case("GapPairNatural","∑(i:ℕ).((i+1)⁻¹*(i+3)⁻¹:ℝ)","ℝ","3/4"),
	Case("GapPairThree","∑(i:ℕ).((i+1)⁻¹*(i+4)⁻¹:ℚ)","ℚ","11/18"),
	Case("GapPairScaled","∑(i:ℕ).(4*(i+2)⁻¹*(i+5)⁻¹:ℚ)","ℚ","13/9"),
	Case("GapPairSwapped","∑(i:ℕ).((i+5)⁻¹*(-2)*(i+2)⁻¹:ℝ)","ℝ","-13/18"),
	Case("GapPairHalf","∑(i:ℕ).((i+1/2)⁻¹*(i+7/2)⁻¹:ℚ)","ℚ","46/45"),
	Case("GapPairShift","∑(i:ℕ).((i+3/2)⁻¹*(i+7/2)⁻¹:ℝ)","ℝ","8/15"),
	Case("GapPairProduct","∑(i:ℕ).(((i+1)*(i+5))⁻¹:ℚ)","ℚ","25/48"),
	Case("GapPairExplicitReal","∑(i:ℕ).(((i:ℝ)+1)⁻¹*((i:ℝ)+4)⁻¹:ℝ)","ℝ","11/18"),
	Case("GapPairZero","∑(i:ℕ).(0*(i+2)⁻¹*(i+5)⁻¹:ℚ)","ℚ","0"),
	Case("GapPairHole","∑(i:ℕ).(guard(i≠4,(i+1)⁻¹*(i+4)⁻¹):ℚ)","ℚ","undefined(ℚ)"),
	Case("GapPairChangedLater","∑(i:ℕ).((i+1)⁻¹*(i+4)⁻¹+[i=7]:ℚ)","ℚ","29/18"),
	Case("GapPairFakeSamples","∑(i:ℕ).([i<3]*(i+1)⁻¹*(i+3)⁻¹:ℚ)","ℚ","21/40"),
	Case("GapPairHarmonic","∑(i:ℕ).((i+1)⁻¹:ℚ)","ℚ","∑(i:ℕ). (i+1)⁻¹"),
	Case("GapPairNonintegral","∑(i:ℕ).((i+1)⁻¹*(i+5/2)⁻¹:ℚ)","ℚ","∑(i:ℕ). (i+1)⁻¹·(i+5/2)⁻¹"),
	Case("GapPairCoincident","∑(i:ℕ).((i+1)⁻¹*(i+1)⁻¹:ℚ)","ℚ","∑(i:ℕ). ((i+1)⁻¹)^2"),
	Case("GapPairSingularity","∑(i:ℕ).((i-3:ℚ)⁻¹*(i+2)⁻¹:ℚ)","ℚ","undefined(ℚ)"),
	Case("GapPairBillion","∑(i:ℕ).((i+1)⁻¹*(i+1000000001)⁻¹:ℚ)","ℚ","∑(i:ℕ). [i<1000000000]·(1/1000000000·(i+1)⁻¹)"),
	Case("GapPairWide","∑(i:ℕ).((i+1)⁻¹*(i+33)⁻¹:ℚ)","ℚ","586061125622639/4620913692595200"),
	Case("LatticePoleNatural","∑(i:ℕ).(((i:ℚ)-3)⁻¹*(i+2)⁻¹:ℚ)","ℚ","undefined(ℚ)"),
	Case("LatticePoleReal","∑(i:ℕ).((2*(i:ℝ)-14)⁻¹:ℝ)","ℝ","undefined(ℝ)"),
	Case("LatticePoleInteger","∑(i:ℤ).((i+5)⁻¹*(i+2)⁻¹:ℚ)","ℚ","undefined(ℚ)"),
	Case("LatticePoleLate","∑(i:ℕ).(((i:ℚ)-1000000000)⁻¹:ℚ)","ℚ","undefined(ℚ)"),
	Case("LatticePoleProduct","∑(i:ℕ).((((i:ℚ)-7)*(i+1))⁻¹:ℚ)","ℚ","undefined(ℚ)"),
	Case("LatticePoleSquare","∑(i:ℕ).((((i:ℚ)-5)^2)⁻¹:ℚ)","ℚ","undefined(ℚ)"),
	Case("LatticePoleFiniteInside","∑(i:ℕ).([i<4]*((i:ℚ)-3)⁻¹:ℚ)","ℚ","undefined(ℚ)"),
	Case("LatticePoleFiniteEndpoint","∑(i:ℕ).([i<3]*((i:ℚ)-3)⁻¹:ℚ)","ℚ","-11/6"),
	Case("LatticePoleEmpty","∑(i:ℕ).([i<0]*((i:ℚ)-3)⁻¹:ℚ)","ℚ","0"),
	Case("LatticePoleStrictIndicator","∑(i:ℕ).(mulQ([i<3],((i:ℚ)-3)⁻¹):ℚ)","ℚ","undefined(ℚ)"),
	Case("LatticePoleDiscarded","∑(i:ℕ).([i=2]*((i:ℚ)-3)⁻¹:ℚ)","ℚ","-1"),
	Case("LatticePoleActive","∑(i:ℕ).([i=3]*((i:ℚ)-3)⁻¹:ℚ)","ℚ","undefined(ℚ)"),
	Case("LatticePoleExcluded","∑(i:ℕ).([i≠3]*((i:ℚ)-3)⁻¹*(i+2)⁻¹:ℚ)","ℚ","-19/150"),
	Case("LatticePoleMaskedSecond","∑(i:ℕ).([i≠3]*(((i:ℚ)-3)⁻¹+((i:ℚ)-7)⁻¹):ℚ)","ℚ","undefined(ℚ)"),
	Case("LatticePoleNonIntegral","∑(i:ℕ).((2*(i:ℚ)-1)⁻¹*(i+3)⁻¹:ℚ)","ℚ","∑(i:ℕ). (2·i-1)⁻¹·(i+3)⁻¹"),
	Case("LatticePoleNegativeOutside","∑(i:ℕ).((i+5)⁻¹*(i+2)⁻¹:ℚ)","ℚ","13/36"),
	Case("LatticePoleCaptured","λ(k:ℕ).∑(i:ℕ).([i=k]*((i:ℚ)-3)⁻¹:ℚ)","ℕ→ℚ","λ(i:{i:ℕ | i≠3}). (i-3)⁻¹"),
	Case("ParameterPairUnit","λ(k:ℕ).∑(i:ℕ).((k+1)*(k+i+1)⁻¹*(k+i+2)⁻¹:ℚ)","ℕ→ℚ","λ(k:ℕ). (1:ℚ)"),
	Case("ParameterPairReal","λ(k:ℕ).∑(i:ℕ).((k+i+1)⁻¹*(k+1)*(k+i+2)⁻¹:ℝ)","ℕ→ℝ","λ(k:ℕ). (1:ℝ)"),
	Case("ParameterPairPlain","λ(k:ℕ).∑(i:ℕ).((k+i+1)⁻¹*(k+i+2)⁻¹:ℚ)","ℕ→ℚ","λ(k:ℕ). (k+1)⁻¹"),
	Case("ParameterPairSigned","λ(k:ℕ).∑(i:ℕ).((-3)*(k+1)*(k+i+2)⁻¹*(k+i+1)⁻¹:ℚ)","ℕ→ℚ","λ(k:ℕ). (-3:ℚ)"),
	Case("ParameterPairFraction","λ(k:ℕ).∑(i:ℕ).((k+1/2)*(i+k+1/2)⁻¹*(i+k+3/2)⁻¹:ℚ)","ℕ→ℚ","λ(k:ℕ). ∑(i:ℕ). (i+k+1/2)⁻¹·(i+k+3/2)⁻¹·(k+1/2)"),
	Case("ParameterPairSquare","λ(k:ℕ).∑(i:ℕ).((i+k^2+1)⁻¹*(i+k^2+2)⁻¹:ℚ)","ℕ→ℚ","λ(k:ℕ). (k^2+1)⁻¹"),
	Case("ParameterPairZeroStart","λ(k:ℕ).∑(i:ℕ).((k+i)⁻¹*(k+i+1)⁻¹:ℚ)","ℕ→ℚ","λ(k:{k:ℕ | k≠0}). k⁻¹"),
	Case("ParameterPairMissingIndex","λ(k:ℕ).∑(i:ℕ).(guard(i≠7,(k+1)*(k+i+1)⁻¹*(k+i+2)⁻¹):ℚ)","ℕ→ℚ","λ(k:ℕ). undefined(ℚ)"),
	Case("ParameterPairTwiceOffset","λ(k:ℕ).∑(i:ℕ).((2*k+1)/(i+2*k+1)/(i+2*k+2):ℚ)","ℕ→ℚ","λ(k:ℕ). (1:ℚ)"),
	Case("ParameterPairOuterScale","λ(c:ℚ).λ(k:ℕ).∑(i:ℕ).(c*(k+i+1)⁻¹*(k+i+2)⁻¹:ℚ)","ℚ→ℕ→ℚ","λ(c:ℚ). λ(k:ℕ). c·(k+1)⁻¹"),
	Case("ParameterPairAQuery","(λ(k:ℕ).∑(i:ℕ).((k+i+1)⁻¹*(k+i+2)⁻¹:ℚ))(4)","ℚ","1/5"),
	Case("ParameterPairAtPole","(λ(k:ℕ).∑(i:ℕ).((k+i)⁻¹*(k+i+1)⁻¹:ℚ))(0)","ℚ","undefined(ℚ)"),
	Case("ParameterPairAfterPole","(λ(k:ℕ).∑(i:ℕ).((k+i)⁻¹*(k+i+1)⁻¹:ℚ))(4)","ℚ","1/4"),
	Case("PartialPairOffset","λ(k:ℕ).∑(i:ℕ).mulQ(mulQ(1,invQ(addQ(i,k))),invQ(addQ(i,addQ(k,1))))","ℕ→ℚ","λ(k:{k:ℕ | k≠0}). k⁻¹"),
	Case("PartialPairMass","λ(k:ℕ).∑(i:ℕ).mulQ(mulQ(k,invQ(addQ(i,k))),invQ(addQ(i,addQ(k,1))))","ℕ→ℚ","λ(k:{k:ℕ | k≠0}). (1:ℚ)"),
	Case("PartialPairReal","λ(k:ℕ).∑(i:ℕ).(mulQ(mulQ(1,invQ(addQ(i,k))),invQ(addQ(i,addQ(k,1)))):ℝ)","ℕ→ℝ","λ(k:{k:ℕ | k≠0}). (k⁻¹:ℝ)"),
	Case("PartialPairSigned","λ(k:ℕ).∑(i:ℕ).mulQ(mulQ(-3,invQ(addQ(i,k))),invQ(addQ(i,addQ(k,1))))","ℕ→ℚ","λ(k:{k:ℕ | k≠0}). -3·k⁻¹"),
	Case("PartialPairSquare","λ(k:ℕ).∑(i:ℕ).mulQ(mulQ(1,invQ(addQ(i,k^2))),invQ(addQ(i,addQ(k^2,1))))","ℕ→ℚ","λ(k:{k:ℕ | k≠0}). (k^2)⁻¹"),
	Case("PartialPairDivision","λ(k:ℕ).∑(i:ℕ).((i:ℚ)+(k:ℚ))⁻¹*((i:ℚ)+((k:ℚ)+1))⁻¹","ℕ→ℚ","λ(k:{k:ℕ | k≠0}). k⁻¹"),
	Case("PartialPairZeroNumerator","λ(k:ℕ).∑(i:ℕ).mulQ(mulQ(0,invQ(addQ(i,k))),invQ(addQ(i,addQ(k,1))))","ℕ→ℚ","λ(k:{k:ℕ | k≠0}). (0:ℚ)"),
	Case("PartialPairMissingAtZero","(λ(k:ℕ).∑(i:ℕ).mulQ(mulQ(1,invQ(addQ(i,k))),invQ(addQ(i,addQ(k,1)))))(0)","ℚ","undefined(ℚ)"),
	Case("PartialPairScaleAtZero","(λ(k:ℕ).∑(i:ℕ).mulQ(mulQ(k,invQ(addQ(i,k))),invQ(addQ(i,addQ(k,1)))))(0)","ℚ","undefined(ℚ)"),
	Case("PartialPairZeroWeightAtZero","(λ(k:ℕ).∑(i:ℕ).mulQ(mulQ(0,invQ(addQ(i,k))),invQ(addQ(i,addQ(k,1)))))(0)","ℚ","undefined(ℚ)"),
	Case("PartialPairScaleAtThree","(λ(k:ℕ).∑(i:ℕ).mulQ(mulQ(k,invQ(addQ(i,k))),invQ(addQ(i,addQ(k,1)))))(3)","ℚ","1"),
	Case("PartialPairAfterZero","(λ(k:ℕ).∑(i:ℕ).mulQ(mulQ(1,invQ(addQ(i,k))),invQ(addQ(i,addQ(k,1)))))(4)","ℚ","1/4"),
	Case("PartialPairMismatched","λ(k:ℕ).∑(i:ℕ).mulQ(invQ(addQ(i,k)),invQ(addQ(i,addQ(k,2))))","ℕ→ℚ","λ(k:ℕ). ∑(i:ℕ). (i+k)⁻¹·(i+k+2)⁻¹"),
	Case("NatTailOffsetFirst","λ(k:ℕ).∑(i:ℕ).((k+i)⁻¹*(k+i+1)⁻¹:ℚ)","ℕ→ℚ","λ(k:{k:ℕ | k≠0}). k⁻¹"),
	Case("NatTailIndexFirst","λ(k:ℕ).∑(i:ℕ).((i+k)⁻¹*(i+k+1)⁻¹:ℚ)","ℕ→ℚ","λ(k:{k:ℕ | k≠0}). k⁻¹"),
	Case("NatTailReal","λ(k:ℕ).∑(i:ℕ).((k+i)⁻¹*(k+i+1)⁻¹:ℝ)","ℕ→ℝ","λ(k:{k:ℕ | k≠0}). (k⁻¹:ℝ)"),
	Case("NatTailUnitMass","λ(k:ℕ).∑(i:ℕ).(k*(k+i)⁻¹*(k+i+1)⁻¹:ℚ)","ℕ→ℚ","λ(k:{k:ℕ | k≠0}). (1:ℚ)"),
	Case("NatTailSigned","λ(k:ℕ).∑(i:ℕ).((-3)*(i+k)⁻¹*(i+k+1)⁻¹:ℚ)","ℕ→ℚ","λ(k:ℕ). ∑(i:ℕ). -3·(i+k)⁻¹·(i+k+1)⁻¹"),
	Case("NatTailSquare","λ(k:ℕ).∑(i:ℕ).((k^2+i)⁻¹*(k^2+i+1)⁻¹:ℚ)","ℕ→ℚ","λ(k:{k:ℕ | k≠0}). (k^2)⁻¹"),
	Case("NatTailPositiveShift","λ(k:ℕ).∑(i:ℕ).(((k+1)+i)⁻¹*((k+1)+i+1)⁻¹:ℚ)","ℕ→ℚ","λ(k:ℕ). (k+1)⁻¹"),
	Case("NatTailEvenOffset","λ(k:ℕ).∑(i:ℕ).(((2*k)+i)⁻¹*((2*k)+i+1)⁻¹:ℚ)","ℕ→ℚ","λ(k:{k:ℕ | k≠0}). (2·k)⁻¹"),
	Case("NatTailTruncated","λ(k:ℕ).∑(i:ℕ).([i<2]*(i+k)⁻¹*(i+k+1)⁻¹:ℚ)","ℕ→ℚ","λ(k:{k:ℕ | k≠0}). (k⁻¹+(k+1+1)⁻¹)·(k+1)⁻¹"),
	Case("NatTailZeroWeight","λ(k:ℕ).∑(i:ℕ).(0*(k+i)⁻¹*(k+i+1)⁻¹:ℚ)","ℕ→ℚ","λ(k:{k:ℕ | k≠0}). (0:ℚ)"),
	Case("NatTailUndefinedAtZero","(λ(k:ℕ).∑(i:ℕ).((k+i)⁻¹*(k+i+1)⁻¹:ℚ))(0)","ℚ","undefined(ℚ)"),
	Case("NatTailMassAtZero","(λ(k:ℕ).∑(i:ℕ).(k*(k+i)⁻¹*(k+i+1)⁻¹:ℚ))(0)","ℚ","undefined(ℚ)"),
	Case("NatTailValueAtSix","(λ(k:ℕ).∑(i:ℕ).((i+k)⁻¹*(i+k+1)⁻¹:ℚ))(6)","ℚ","1/6"),
	Case("NatTailZeroWeightAtZero","(λ(k:ℕ).∑(i:ℕ).(0*(k+i)⁻¹*(k+i+1)⁻¹:ℚ))(0)","ℚ","undefined(ℚ)"),
	Case("LiteralBindingNaturalSub","(λ(x:ℕ).δ(x sub 2))(7)","Distribution(ℕ)","δ(5)"),
	Case("LiteralBindingMissingSub","massD((λ(x:ℕ).δ(x sub 2))(1))","ℝ","undefined(ℝ)"),
	Case("LiteralBindingInteger","(λ(x:ℤ).δ(x*(-3)))((-4:ℤ))","Distribution(ℤ)","δ((12:ℤ))"),
	Case("LiteralBindingRational","(λ(x:ℚ).δ(x+1/5))((1/3:ℚ))","Distribution(ℚ)","δ(8/15)"),
	Case("LiteralBindingReal","(λ(x:ℝ).δ(x*(1/7)))((14:ℝ))","Distribution(ℝ)","δ((2:ℝ))"),
	Case("LiteralBindingComplex","(λ(x:ℂ).δ(x*(1+ⅈ)))(1-ⅈ)","Distribution(ℂ)","δ((2:ℂ))"),
	Case("LiteralBindingComparison","(λ(x:ℤ).δ(x≤-1))((-3:ℤ))","Distribution(𝔹)","δ(true)"),
	Case("LiveSampleValue","(μ(f:𝔹×𝔹→Distribution(ℝ)).λ(n:𝔹×𝔹).if get(n,1) then if get(n,0) then δ((1:ℝ)) else δ((2:ℝ)) else addD(scaleD(1/2,f((¬get(n,0),false))),scaleD(1/4,f((get(n,1),true)))))((true,false))","Distribution(ℝ)","Λ(x:ℝ). 1/2·δ(2)[x]"),
	Case("LiveSampleReversed","(μ(f:𝔹×𝔹→Distribution(ℝ)).λ(n:𝔹×𝔹).if get(n,1) then if get(n,0) then δ((1:ℝ)) else δ((2:ℝ)) else addD(scaleD(1/4,f((get(n,1),true))),scaleD(1/2,f((¬get(n,0),false)))))((false,false))","Distribution(ℝ)","Λ(x:ℝ). 1/2·δ(2)[x]"),
	Case("LiveSampleOpposite","(μ(f:𝔹×𝔹→Distribution(ℝ)).λ(n:𝔹×𝔹).if get(n,1) then addD(scaleD(1/2,f((¬get(n,0),true))),scaleD(1/4,f((get(n,1),false)))) else if get(n,0) then δ((1:ℝ)) else δ((2:ℝ)))((true,true))","Distribution(ℝ)","Λ(x:ℝ). 1/2·δ(1)[x]"),
	Case("LiveSampleMass","massD((μ(f:𝔹×𝔹→Distribution(ℝ)).λ(n:𝔹×𝔹).if get(n,1) then if get(n,0) then δ((1:ℝ)) else δ((2:ℝ)) else addD(scaleD(1/2,f((¬get(n,0),false))),scaleD(1/4,f((get(n,1),true)))))((true,false)))","ℝ","1/2"),
	Case("LiveSampleMoment","massD(weightD(λ(r:ℝ).r,(μ(f:𝔹×𝔹→Distribution(ℝ)).λ(n:𝔹×𝔹).if get(n,1) then if get(n,0) then δ((1:ℝ)) else δ((2:ℝ)) else addD(scaleD(1/2,f((¬get(n,0),false))),scaleD(1/4,f((get(n,1),true)))))((true,false))))","ℝ","1"),
	Case("LiveSampleOppositeMoment","massD(weightD(λ(r:ℝ).r,(μ(f:𝔹×𝔹→Distribution(ℝ)).λ(n:𝔹×𝔹).if get(n,1) then addD(scaleD(1/2,f((¬get(n,0),true))),scaleD(1/4,f((get(n,1),false)))) else if get(n,0) then δ((1:ℝ)) else δ((2:ℝ)))((true,true))))","ℝ","1/2"),
	Case("LiveSampleOwnTrue","(μ(f:𝔹×𝔹→Distribution(ℝ)).λ(n:𝔹×𝔹).if get(n,1) then if get(n,0) then δ((1:ℝ)) else δ((2:ℝ)) else addD(scaleD(1/2,f((¬get(n,0),false))),scaleD(1/4,f((get(n,1),true)))))((true,true))","Distribution(ℝ)","δ((1:ℝ))"),
	Case("LiveSampleOwnFalse","(μ(f:𝔹×𝔹→Distribution(ℝ)).λ(n:𝔹×𝔹).if get(n,1) then if get(n,0) then δ((1:ℝ)) else δ((2:ℝ)) else addD(scaleD(1/2,f((¬get(n,0),false))),scaleD(1/4,f((get(n,1),true)))))((false,true))","Distribution(ℝ)","δ((2:ℝ))"),
	Case("LiveSampleOppositeOwn","(μ(f:𝔹×𝔹→Distribution(ℝ)).λ(n:𝔹×𝔹).if get(n,1) then addD(scaleD(1/2,f((¬get(n,0),true))),scaleD(1/4,f((get(n,1),false)))) else if get(n,0) then δ((1:ℝ)) else δ((2:ℝ)))((false,false))","Distribution(ℝ)","δ((2:ℝ))"),
	Case("GuardSelectSame","λ(p:𝔹).guard(p,if p then δ((3:ℝ)) else δ((7:ℝ)))","𝔹→Distribution(ℝ)","λ(p:{p:𝔹 | p}). δ((3:ℝ))"),
	Case("GuardSelectOppositeGuard","λ(p:𝔹).guard(¬p,if p then δ((3:ℝ)) else δ((7:ℝ)))","𝔹→Distribution(ℝ)","λ(p:{p:𝔹 | ¬p}). δ((7:ℝ))"),
	Case("GuardSelectOppositeTest","λ(p:𝔹).guard(p,if ¬p then δ((3:ℝ)) else δ((7:ℝ)))","𝔹→Distribution(ℝ)","λ(p:{p:𝔹 | p}). δ((7:ℝ))"),
	Case("GuardSelectPresent","(λ(p:𝔹).guard(p,if ¬p then δ((3:ℝ)) else δ((7:ℝ))))(true)","Distribution(ℝ)","δ((7:ℝ))"),
	Case("GuardSelectAbsent","(λ(p:𝔹).guard(p,if p then δ((3:ℝ)) else δ((7:ℝ))))(false)","Distribution(ℝ)","undefined(Distribution(ℝ))"),
	Case("GuardSelectPartialTest","λ(x:ℝ).guard(0<(x⁻¹),if 0<(x⁻¹) then δ((3:ℝ)) else δ((7:ℝ)))","ℝ→Distribution(ℝ)","λ(x:{x:ℝ | guard(x≠0,0<x)}). δ((3:ℝ))"),
	Case("GuardSelectMissingTest","massD((λ(x:ℝ).guard(0<(x⁻¹),if 0<(x⁻¹) then δ((3:ℝ)) else δ((7:ℝ))))((0:ℝ)))","ℝ","undefined(ℝ)"),
	Case("GuardSelectUnrelated","λ(f:𝔹×𝔹).guard(get(f,0),if get(f,1) then δ((3:ℝ)) else δ((7:ℝ)))","𝔹^2→Distribution(ℝ)","λ(f:{f:𝔹^2 | get(f,0)}). Λ(x:ℝ). if get(f,1) then δ(3)[x] else δ(7)[x]"),
	Case("MovingRetryCounterFunction","(μ(f:(ℕ×ℝ)×𝔹→Distribution(ℝ)).λ(n:(ℕ×ℝ)×𝔹).if get(n,1) then δ(get(get(n,0),1)) else addD(scaleD(1/2,f(((get(get(n,0),0)+1,get(get(n,0),1)),false))),scaleD(1/4,f((get(n,0),true)))))","(ℕ×ℝ)×𝔹→Distribution(ℝ)","λ(n:(ℕ×ℝ)×𝔹). Λ(x:ℝ). if get(n,1) then δ(get(get(n,0),1))[x] else 1/2·δ(get(get(n,0),1))[x]"),
	Case("MovingRetryCounter","(μ(f:(ℕ×ℝ)×𝔹→Distribution(ℝ)).λ(n:(ℕ×ℝ)×𝔹).if get(n,1) then δ(get(get(n,0),1)) else addD(scaleD(1/2,f(((get(get(n,0),0)+1,get(get(n,0),1)),false))),scaleD(1/4,f((get(n,0),true)))))(((1000000,(7:ℝ)),false))","Distribution(ℝ)","Λ(x:ℝ). 1/2·δ(7)[x]"),
	Case("MovingRetryReversed","(μ(f:(ℕ×ℝ)×𝔹→Distribution(ℝ)).λ(n:(ℕ×ℝ)×𝔹).if get(n,1) then δ(get(get(n,0),1)) else addD(scaleD(1/4,f((get(n,0),true))),scaleD(1/2,f(((get(get(n,0),0)+1,get(get(n,0),1)),false)))))(((5,(-2:ℝ)),false))","Distribution(ℝ)","Λ(x:ℝ). 1/2·δ(-2)[x]"),
	Case("MovingRetryMass","massD((μ(f:(ℕ×ℝ)×𝔹→Distribution(ℝ)).λ(n:(ℕ×ℝ)×𝔹).if get(n,1) then δ(get(get(n,0),1)) else addD(scaleD(1/2,f(((get(get(n,0),0)+1,get(get(n,0),1)),false))),scaleD(1/4,f((get(n,0),true)))))(((1000000,(7:ℝ)),false)))","ℝ","1/2"),
	Case("MovingRetryTerminal","(μ(f:(ℕ×ℝ)×𝔹→Distribution(ℝ)).λ(n:(ℕ×ℝ)×𝔹).if get(n,1) then δ(get(get(n,0),1)) else addD(scaleD(1/2,f(((get(get(n,0),0)+1,get(get(n,0),1)),false))),scaleD(1/4,f((get(n,0),true)))))(((3,(-4:ℝ)),true))","Distribution(ℝ)","δ((-4:ℝ))"),
	Case("MovingRetryChangedValue","(μ(f:(ℕ×ℝ)×𝔹→Distribution(ℝ)).λ(n:(ℕ×ℝ)×𝔹).if get(n,1) then δ(get(get(n,0),1)) else addD(scaleD(1/2,f(((get(get(n,0),0)+1,get(get(n,0),1)+1),false))),scaleD(1/4,f((get(n,0),true)))))(((5,(3:ℝ)),false))","Distribution(ℝ)","(μ(f:(ℕ×ℝ)×𝔹→Distribution(ℝ)). λ(n:(ℕ×ℝ)×𝔹). Λ(x:ℝ). if get(n,1) then δ(get(get(n,0),1))[x] else (scaleD((1/2:ℝ),f((((((get(get(n,0),0))+1,(get(get(n,0),1))+1):ℕ×ℝ),false):(ℕ×ℝ)×𝔹))))[x]+(scaleD((1/4:ℝ),f(((get(n,0),true):(ℕ×ℝ)×𝔹))))[x])(((((5,(3:ℝ)):ℕ×ℝ),false):(ℕ×ℝ)×𝔹))"),
	Case("MovingRetryClassLiveOnly","(μ(f:ℝ×𝔹→Distribution(ℝ)).λ(n:ℝ×𝔹).if get(n,1) then δ(get(n,0)) else addD(scaleD(1/2,f((get(n,0),get(n,1)))),scaleD(1/4,f((get(n,0),true)))))(((8:ℝ),false))","Distribution(ℝ)","Λ(x:ℝ). 1/2·δ(8)[x]"),
	Case("MovingRetryMissing","massD((μ(f:(ℕ×ℝ)×𝔹→Distribution(ℝ)).λ(n:(ℕ×ℝ)×𝔹).if get(n,1) then δ(get(get(n,0),1)) else addD(scaleD(1/2,f(guard(get(get(n,0),0)≠2,((get(get(n,0),0)+1,get(get(n,0),1)),false)))),scaleD(1/4,f((get(n,0),true)))))(((2,(3:ℝ)),false)))","ℝ","undefined(ℝ)"),
	Case("MovingRetryNested","massD((μ(f:(ℕ×ℝ)×𝔹→Distribution(Distribution(ℝ))).λ(n:(ℕ×ℝ)×𝔹).if get(n,1) then δ(δ(get(get(n,0),1))) else addD(scaleD(1/2,f(((get(get(n,0),0)+1,get(get(n,0),1)),false))),scaleD(1/4,f((get(n,0),true)))))(((4,(5:ℝ)),false)))","ℝ","1/2"),
	Case("SampleExitFunction","(μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).if 0≤n then δ(n) else addD(scaleD(1/2,f(n)),scaleD(1/4,f(abs(n)))))","ℝ→Distribution(ℝ)","λ(n:ℝ). Λ(x:ℝ). if 0≤n then δ(n)[x] else 1/2·δ(abs(n))[x]"),
	Case("SampleExitValue","(μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).if 0≤n then δ(n) else addD(scaleD(1/2,f(n)),scaleD(1/4,f(abs(n)))))((-3:ℝ))","Distribution(ℝ)","Λ(x:ℝ). 1/2·δ(3)[x]"),
	Case("SampleExitMass","massD((μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).if 0≤n then δ(n) else addD(scaleD(1/2,f(n)),scaleD(1/4,f(abs(n)))))((-3:ℝ)))","ℝ","1/2"),
	Case("SampleExitDirect","(μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).if 0≤n then δ(n) else addD(scaleD(1/2,f(n)),scaleD(1/4,f(abs(n)))))((7:ℝ))","Distribution(ℝ)","δ((7:ℝ))"),
	Case("SampleExitReverse","(μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).if n<0 then addD(scaleD(1/4,f(-n)),scaleD(1/2,f(n))) else δ(n))((-3:ℝ))","Distribution(ℝ)","Λ(x:ℝ). 1/2·δ(3)[x]"),
	Case("SampleExitOtherRatio","massD((μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).if 0≤n then δ(n) else addD(scaleD(3/4,f(n)),scaleD(1/2,f(n^2))))((-3:ℝ)))","ℝ","2"),
	Case("SampleExitNatural","massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n=0 then δ((n:ℝ)) else addD(scaleD(1/2,f(n)),scaleD(1/4,f(n sub n))))(9))","ℝ","1/2"),
	Case("SampleExitNested","massD((μ(f:ℝ→Distribution(Distribution(ℝ))).λ(n:ℝ).if 0≤n then δ(δ(n)) else addD(scaleD(1/2,f(n)),scaleD(1/4,f(abs(n)))))((-3:ℝ)))","ℝ","1/2"),
	Case("SampleExitChart","densityAtD((μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).if 0≤n then Λy. [y≠n]·λ[y] else addD(scaleD(1/2,f(n)),scaleD(1/4,f(abs(n)))))((-3:ℝ)),3)","ℝ","(λ(x:ℝ). (((μ(x:𝔹→Distribution(ℝ)). λ(x1:𝔹). Λ(x2:ℝ). if x1 then [x2≠abs(-3)]·λ[x2] else (scaleD((1/2:ℝ),x(x1)))[x2]+(scaleD((1/4:ℝ),x(true)))[x2])(false))[x])//λ[x])((3:ℝ))"),
	Case("SampleExitWrongClass","massD((μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).if 0≤n then δ(n) else addD(scaleD(1/2,f(n)),scaleD(1/4,f(n+1))))((-3:ℝ)))","ℝ","∫dx ((μ(f:ℝ→Distribution(ℝ)). λ(n:ℝ). Λ(x:ℝ). if 0≤n then δ(n)[x] else (scaleD((1/2:ℝ),f(n)))[x]+(scaleD((1/4:ℝ),f(n+1)))[x])(-3))[x]"),
	Case("SampleExitPartial","massD((μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).if 0≤n then δ(n) else addD(scaleD(1/2,f(n)),scaleD(1/4,f(guard(n≠-2,abs(n))))))((-3:ℝ)))","ℝ","∫dx ((μ(f:ℝ→Distribution(ℝ)). λ(n:ℝ). Λ(x:ℝ). if 0≤n then δ(n)[x] else (scaleD((1/2:ℝ),f(n)))[x]+(scaleD((1/4:ℝ),f(guard(n≠-2,abs(n)))))[x])(-3))[x]"),
	Case("SampleExitPartialMissing","massD((μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).if 0≤n then δ(n) else addD(scaleD(1/2,f(n)),scaleD(1/4,f(guard(n≠-2,abs(n))))))((-2:ℝ)))","ℝ","undefined(ℝ)"),
	Case("OperandIdentityNaturalProjection","λ(n:ℕ×ℝ).get(n,0)+1=0","ℕ×ℝ→𝔹","λ(n:ℕ×ℝ). false"),
	Case("OperandIdentityNaturalCall","λ(f:ℕ→ℕ).f(0)+1=0","(ℕ→ℕ)→𝔹","λ(f:{f:ℕ→ℕ | (0∈domain(f))}). false"),
	Case("OperandIdentityNaturalStrict","λ(f:ℕ→ℕ).0<f(0)+1","(ℕ→ℕ)→𝔹","λ(f:{f:ℕ→ℕ | (0∈domain(f))}). true"),
	Case("OperandIdentitySquare","λ(f:ℝ→ℝ).0≤f(0)^2","(ℝ→ℝ)→𝔹","λ(f:{f:ℝ→ℝ | ((0:ℝ)∈domain(f))}). true"),
	Case("OperandIdentityRepeated","λ(f:ℝ→ℝ).f(0)*f(0)=f(0)^2","(ℝ→ℝ)→𝔹","λ(f:{f:ℝ→ℝ | ((0:ℝ)∈domain(f))}). true"),
	Case("OperandIdentityAbs","λ(f:ℝ→ℝ).abs(f(0))<0","(ℝ→ℝ)→𝔹","λ(f:{f:ℝ→ℝ | ((0:ℝ)∈domain(f))}). false"),
	Case("OperandIdentityMixed","λ(f:ℝ→ℝ).f(0)≤f(1)","(ℝ→ℝ)→𝔹","λ(f:ℝ→ℝ). f(0)≤f(1)"),
	Case("OperandIdentityPartialInverse","λ(f:ℝ→ℝ).0≤(1/f(0))^2","(ℝ→ℝ)→𝔹","λ(f:ℝ→ℝ). 0≤(f(0)⁻¹)^2"),
	Case("OperandIdentityMissing","(λ(f:ℝ→ℝ).0≤f(0)^2)(λ(x:ℝ).undefined(ℝ))","𝔹","undefined(𝔹)"),
	Case("OperandIdentityZero","(λ(f:ℝ→ℝ).0≤f(0)^2)(λ(x:ℝ).0)","𝔹","true"),
	Case("OperandIdentityPresentCounter",naturalRetry()~"((1000000,(7:ℝ)))","Distribution(ℝ)","Λ(x:ℝ). 1/2·δ(7)[x]"),
	Case("OperandIdentityTerminal",naturalRetry()~"((0,(-4:ℝ)))","Distribution(ℝ)","δ((-4:ℝ))"),
	Case("OperandIdentityChanged",naturalRetry("get(n,1)+1")~"((4,(2:ℝ)))","Distribution(ℝ)","(μ(f:ℕ×ℝ→Distribution(ℝ)). λ(n:ℕ×ℝ). Λ(x:ℝ). if (get(n,0))=0 then δ(get(n,1))[x] else (scaleD((1/2:ℝ),f((((get(n,0))+1,(get(n,1))+1):ℕ×ℝ))))[x]+(scaleD((1/4:ℝ),f(((0,get(n,1)):ℕ×ℝ))))[x])(((4,(2:ℝ)):ℕ×ℝ))"),
	Case("BindingAbsProjected","λ(n:ℝ×𝔹).abs(-get(n,0))","ℝ×𝔹→ℝ","λ(n:ℝ×𝔹). abs((get(n,0)))"),
	Case("BindingAbsApplied","λ(f:ℝ→ℝ).abs(-f(0))","(ℝ→ℝ)→ℝ","λ(f:ℝ→ℝ). abs(f(0))"),
	Case("BindingAbsNested","λ(f:ℝ→ℝ).abs(abs(f(0)))","(ℝ→ℝ)→ℝ","λ(f:ℝ→ℝ). abs(f(0))"),
	Case("BindingAbsUnitRight","λ(f:ℝ→ℝ).abs(f(0)*(-1:ℝ))","(ℝ→ℝ)→ℝ","λ(f:ℝ→ℝ). abs(f(0))"),
	Case("BindingAbsOtherCoefficient","λ(f:ℝ→ℝ).abs(f(0)*(-2:ℝ))","(ℝ→ℝ)→ℝ","λ(f:ℝ→ℝ). abs(-2·f(0))"),
	Case("BindingAbsPartial","(λ(f:ℝ→ℝ).abs(-f(0)))((λ(x:ℝ).undefined(ℝ)))","ℝ","undefined(ℝ)"),
	Case("BindingAbsSign",signRetry()~"(((-3:ℝ),false))","Distribution(ℝ)","Λ(x:ℝ). 1/2·δ(3)[x]"),
	Case("BindingAbsReversed",signRetry("abs(get(n,0))","-get(n,0)",true)~"(((3:ℝ),false))","Distribution(ℝ)","Λ(x:ℝ). 1/2·δ(3)[x]"),
	Case("BindingAbsIdempotent",signRetry("abs(get(n,0))","abs(get(n,0))")~"(((-3:ℝ),false))","Distribution(ℝ)","Λ(x:ℝ). 1/2·δ(3)[x]"),
	Case("BindingAbsOwn",signRetry()~"(((-4:ℝ),true))","Distribution(ℝ)","δ((4:ℝ))"),
	Case("BindingAbsMovingSample",signRetry("get(n,0)")~"(((3:ℝ),false))","Distribution(ℝ)","(μ(f:ℝ×𝔹→Distribution(ℝ)). λ(n:ℝ×𝔹). Λ(x:ℝ). if get(n,1) then δ(get(n,0))[x] else (scaleD((1/2:ℝ),f(((-(get(n,0)),false):ℝ×𝔹))))[x]+(scaleD((1/4:ℝ),f(((get(n,0),true):ℝ×𝔹))))[x])((((3:ℝ),false):ℝ×𝔹))"),
	Case("FiniteMergeUnscaled","massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n≤1 then δ((n:ℝ)) else addD(f(n sub 1),f(n sub 2)))(6))","ℝ","13"),
	Case("FiniteMergeScaleLeft","massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n≤1 then δ((n:ℝ)) else addD(scaleD(1/3,f(n sub 1)),f(n sub 2)))(6))","ℝ","607/243"),
	Case("FiniteMergeScaleRight","massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n≤1 then δ((n:ℝ)) else addD(f(n sub 1),scaleD(1/3,f(n sub 2))))(6))","ℝ","91/27"),
	Case("FiniteMergeBothSigned","massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n≤1 then δ((n:ℝ)) else addD(scaleD(-1/3,f(n sub 1)),scaleD(2,f(n sub 2))))(6))","ℝ","1229/243"),
	Case("FiniteMergeMissingValue","massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n≤1 then guard(n≠0,δ((n:ℝ))) else addD(scaleD(1/3,f(n sub 1)),f(n sub 2)))(6))","ℝ","undefined(ℝ)"),
	Case("RankedMassSymbolic","λ(k:ℕ).massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n≤1 then δ((n:ℝ)) else addD(scaleD(1/2,f(n sub 1)),scaleD(1/4,f(n sub 2))))(k))","ℕ→ℝ","λ(k:ℕ). (-3/10·sqrt(5)+1/2)·(-1/4·sqrt(5)+1/4)^k+(3/10·sqrt(5)+1/2)·(1/4·sqrt(5)+1/4)^k"),
	Case("RankedMassUnitMillion","massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n≤1 then δ((n:ℝ)) else addD(scaleD(1/2,f(n sub 1)),scaleD(1/2,f(n sub 2))))(1000000))","ℝ","1"),
	Case("RankedMassUnitParam","λ(k:ℕ).massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n≤1 then δ((n:ℝ)) else addD(scaleD(1/2,f(n sub 1)),scaleD(1/2,f(n sub 2))))(k))","ℕ→ℝ","λ(k:ℕ). (1:ℝ)"),
	Case("RankedMassNestedOutcome","massD((μ(f:ℕ→Distribution(Distribution(ℝ))).λ(n:ℕ).if n≤1 then δ(δ((n:ℝ))) else addD(scaleD(1/2,f(n sub 1)),scaleD(1/2,f(n sub 2))))(1000))","ℝ","1"),
	Case("RankedMassSigned","massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n≤1 then δ((n:ℝ)) else addD(scaleD(2,f(n sub 1)),scaleD(-1,f(n sub 2))))(1000))","ℝ","1"),
	Case("RankedKernelPuncture","λ(y:ℝ).densityAtD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n≤1 then (Λy.[y≠0]·λ[y]) else addD(scaleD((n:ℝ),f(n sub 1)),scaleD((1-(n:ℝ)),f(n sub 2))))(1000000),y)","ℝ→ℝ","λ(y:ℝ). [y≠0]"),
	Case("RankedKernelHole","densityAtD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n≤1 then pushforwardOnD(λ(x:ℝ).true,λ(x:ℝ).x^2) else addD(scaleD((n:ℝ),f(n sub 1)),scaleD((1-(n:ℝ)),f(n sub 2))))(1000),0)","ℝ","undefined(ℝ)"),
	Case("RankedKernelRegular","densityAtD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n≤1 then pushforwardOnD(λ(x:ℝ).true,λ(x:ℝ).x^2) else addD(scaleD((n:ℝ),f(n sub 1)),scaleD((1-(n:ℝ)),f(n sub 2))))(1000),4)","ℝ","1/2"),
	Case("RankedKernelAtomHit","densityAtD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n≤1 then δ((0:ℝ)) else addD(scaleD((n:ℝ),f(n sub 1)),scaleD((1-(n:ℝ)),f(n sub 2))))(1000000),0)","ℝ","undefined(ℝ)"),
	Case("RankedKernelAtomMiss","densityAtD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n≤1 then δ((0:ℝ)) else addD(scaleD((n:ℝ),f(n sub 1)),scaleD((1-(n:ℝ)),f(n sub 2))))(1000000),2)","ℝ","0"),
	Case("RankedKernelOpaque","λ(d:Distribution(ℝ)).λ(k:ℕ).massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n≤1 then d else addD(scaleD((n:ℝ),f(n sub 1)),scaleD((1-(n:ℝ)),f(n sub 2))))(k))","Distribution(ℝ)→ℕ→ℝ","λ(d:Distribution(ℝ)). λ(k:ℕ). ∫dx d[x]"),
	Case("RankedKernelNested","λ(d:Distribution(Distribution(ℝ))).massD(weightD(λ(z:Distribution(ℝ)).massD(z),(μ(f:ℕ→Distribution(Distribution(ℝ))).λ(n:ℕ).if n≤1 then d else addD(scaleD((n:ℝ),f(n sub 1)),scaleD((1-(n:ℝ)),f(n sub 2))))(1000)))","Distribution(Distribution(ℝ))→ℝ","λ(d:Distribution(Distribution(ℝ))). ∫(z:Distribution(ℝ)). (∫dx z[x])·d[z]"),
	Case("RankedKernelThreeWay","massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n≤2 then δ((0:ℝ)) else addD(scaleD(1/3,f(n sub 1)),addD(scaleD(1/3,f(n sub 2)),scaleD(1/3,f(n sub 3)))))(1000000))","ℝ","1"),
	Case("RankedKernelNestedTest","massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n≤1 then δ((2:ℝ)) else if n≤3 then f(n sub 1) else addD(scaleD((n:ℝ),f(n sub 1)),scaleD((1-(n:ℝ)),f(n sub 2))))(1000000))","ℝ","1"),
	Case("RankedKernelRaw","(μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n≤1 then δ((0:ℝ)) else addD(scaleD((n:ℝ),f(n sub 1)),scaleD((1-(n:ℝ)),f(n sub 2))))","ℕ→Distribution(ℝ)","μ(f:ℕ→Distribution(ℝ)). λ(n:ℕ). Λ(x:ℝ). if n≤1 then δ(0)[x] else (scaleD((n:ℝ),f(n sub 1)))[x]+(scaleD((-n+1:ℝ),f(n sub 2)))[x]"),
	Case("RankedKernelRawAt","(μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n≤1 then δ((0:ℝ)) else addD(scaleD((n:ℝ),f(n sub 1)),scaleD((1-(n:ℝ)),f(n sub 2))))(1000000)","Distribution(ℝ)","(μ(f:ℕ→Distribution(ℝ)). λ(n:ℕ). Λ(x:ℝ). if n≤1 then δ(0)[x] else (scaleD((n:ℝ),f(n sub 1)))[x]+(scaleD((-n+1:ℝ),f(n sub 2)))[x])(1000000)"),
	Case("RankedKernelAbsentState","densityAtD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n≤1 then δ((0:ℝ)) else addD(scaleD((n:ℝ),f(n sub 1)),scaleD((1-(n:ℝ)),f(n sub 2))))(0 sub 1),2)","ℝ","undefined(ℝ)"),
	Case("RankedKernelMissingExit","massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n≤1 then undefined(Distribution(ℝ)) else addD(scaleD((n:ℝ),f(n sub 1)),scaleD((1-(n:ℝ)),f(n sub 2))))(64))","ℝ","undefined(ℝ)"),
	Case("RankedKernelInvalidStride","massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n=0 then δ((0:ℝ)) else addD(scaleD((n:ℝ),f(n sub 1)),scaleD((1-(n:ℝ)),f(n sub 2))))(2))","ℝ","∫dx ((μ(f:ℕ→Distribution(ℝ)). λ(n:ℕ). Λ(x:ℝ). if n=0 then δ(0)[x] else (scaleD((n:ℝ),f(n sub 1)))[x]+(scaleD((-n+1:ℝ),f(n sub 2)))[x])(2))[x]"),
	Case("RankedKernelUnnormalized","massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n≤1 then δ((0:ℝ)) else addD(scaleD((n:ℝ),f(n sub 1)),scaleD(2,f(n sub 2))))(65))","ℝ","∫dx ((μ(f:ℕ→Distribution(ℝ)). λ(n:ℕ). Λ(x:ℝ). if n≤1 then δ(0)[x] else (scaleD((n:ℝ),f(n sub 1)))[x]+(scaleD((2:ℝ),f(n sub 2)))[x])(65))[x]"),
	Case("RankedKernelStationary","λ(k:ℕ).massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n≤1 then δ((0:ℝ)) else addD(scaleD((n:ℝ),f(n)),scaleD((1-(n:ℝ)),f(n sub 1))))(k))","ℕ→ℝ","λ(k:ℕ). ∫dx ((μ(f:ℕ→Distribution(ℝ)). λ(n:ℕ). Λ(x:ℝ). if n≤1 then δ(0)[x] else (scaleD((n:ℝ),f(n)))[x]+(scaleD((-n+1:ℝ),f(n sub 1)))[x])(k))[x]"),
	Case("RankedKernelStateExit","massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n≤1 then δ((n:ℝ)) else addD(scaleD((n:ℝ),f(n sub 1)),scaleD((1-(n:ℝ)),f(n sub 2))))(200))","ℝ","1"),
	Case("RankedKernelHigherOrder","λ(d:Distribution(ℝ→ℝ)).massD((μ(f:ℕ→Distribution(ℝ→ℝ)).λ(n:ℕ).if n≤1 then d else addD(scaleD((n:ℝ),f(n sub 1)),scaleD((1-(n:ℝ)),f(n sub 2))))(1000))","Distribution(ℝ→ℝ)→ℝ","λ(d:Distribution(ℝ→ℝ)). ∫(x:ℝ→ℝ). d[x]"),
	Case("RankedConstantTwo","(μ(f:ℕ→ℝ).λ(n:ℕ).if n≤1 then (2:ℝ) else 1/2*f(n sub 1)+1/2*f(n sub 2))","ℕ→ℝ","λ(n:ℕ). (2:ℝ)"),
	Case("RankedConstantRational","(μ(f:ℕ→ℝ).λ(n:ℕ).if n≤1 then (-3/2:ℝ) else (n:ℝ)*f(n sub 1)+(1-(n:ℝ))*f(n sub 2))","ℕ→ℝ","λ(n:ℕ). (-3/2:ℝ)"),
	Case("RankedConstantZero","(μ(f:ℕ→ℝ).λ(n:ℕ).if n≤1 then (0:ℝ) else 5*f(n sub 1)-3*f(n sub 2))","ℕ→ℝ","λ(n:ℕ). (0:ℝ)"),
	Case("RankedConstantLarge","(μ(f:ℕ→ℝ).λ(n:ℕ).if n≤1 then (-3/2:ℝ) else (n:ℝ)*f(n sub 1)+(1-(n:ℝ))*f(n sub 2))(1000000)","ℝ","-3/2"),
	Case("RankedConstantNonlinear","(μ(f:ℕ→ℝ).λ(n:ℕ).if n≤1 then (2:ℝ) else f(n sub 1)*f(n sub 2)/2)","ℕ→ℝ","λ(n:ℕ). (2:ℝ)"),
	Case("RankedConstantCapturedCopy","λ(r:ℝ).(μ(f:ℕ→ℝ).λ(n:ℕ).if n≤1 then r else f(n sub 1))","ℝ→ℕ→ℝ","λ(r:ℝ). λ(n:ℕ). r"),
	Case("RankedConstantCapturedPartial","λ(r:ℝ).(μ(f:ℕ→ℝ).λ(n:ℕ).if n≤1 then 1/r else f(n sub 2))","ℝ→ℕ→ℝ","λ(r:ℝ). λ(n:ℕ). r⁻¹"),
	Case("RankedConstantUndefined","(μ(f:ℕ→ℝ).λ(n:ℕ).if n≤1 then undefined(ℝ) else (n:ℝ)*f(n sub 1)+(1-(n:ℝ))*f(n sub 2))","ℕ→ℝ","λ(n:ℕ). undefined(ℝ)"),
	Case("RankedConstantDifferentExit","(μ(f:ℕ→ℝ).λ(n:ℕ).if n≤1 then if n=0 then (2:ℝ) else (3:ℝ) else (n:ℝ)*f(n sub 1)+(1-(n:ℝ))*f(n sub 2))(1)","ℝ","3"),
	Case("RankedConstantHoleArg","(μ(f:ℕ→ℝ).λ(n:ℕ).if n≤1 then (2:ℝ) else (n:ℝ)*f(n sub 1)+(1-(n:ℝ))*f(n sub 2))(0 sub 1)","ℝ","undefined(ℝ)"),
	Case("RankedConstantHoleEdge","(μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then (2:ℝ) else 1/2*f(n sub 1)+1/2*f(n sub 2))(1)","ℝ","undefined(ℝ)"),
	Case("RankedConstantMass","massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n=0 then scaleD(2,δ((0:ℝ))) else if n=1 then scaleD(2,δ((1:ℝ))) else addD(scaleD((n:ℝ),f(n sub 1)),scaleD((1-(n:ℝ)),f(n sub 2))))(999999))","ℝ","2"),
	Case("RankedConstantMoment","massD(weightD(λ(x:ℝ).x,(μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n=0 then δ((2:ℝ)) else if n=1 then scaleD(2,δ((1:ℝ))) else addD(scaleD((n:ℝ),f(n sub 1)),scaleD((1-(n:ℝ)),f(n sub 2))))(1000)))","ℝ","2"),
	Case("RankedConstantSignedDensity","densityAtD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n=0 then scaleD(-2,lebesgueD()) else if n=1 then weightD(λ(y:ℝ).(-2:ℝ),lebesgueD()) else addD(scaleD((n:ℝ),f(n sub 1)),scaleD((1-(n:ℝ)),f(n sub 2))))(1000),5)","ℝ","-2"),
	Case("RankedConstantCapturedMass","λ(r:ℝ).massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n=0 then scaleD(r,δ((0:ℝ))) else if n=1 then scaleD(r,δ((1:ℝ))) else addD(scaleD((n:ℝ),f(n sub 1)),scaleD((1-(n:ℝ)),f(n sub 2))))(1000))","ℝ→ℝ","λ(r:ℝ). r"),
	Case("RankedConstantMissingMass","massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n=0 then weightD(λ(y:ℝ).1/y,δ((0:ℝ))) else if n=1 then undefined(Distribution(ℝ)) else addD(scaleD((n:ℝ),f(n sub 1)),scaleD((1-(n:ℝ)),f(n sub 2))))(1000))","ℝ","undefined(ℝ)"),
	Case("RankedConstantNonunit","(μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then (7:ℝ) else 1+f(n sub 1))(10)","ℝ","17"),
	Case("RankedUnitFunction","μ(f:ℕ→ℝ).λ(n:ℕ).if n≤1 then (1:ℝ) else 1/2*f(n sub 1)+1/2*f(n sub 2)","ℕ→ℝ","λ(n:ℕ). (1:ℝ)"),
	Case("RankedUnitSymbolic","λ(k:ℕ).(μ(f:ℕ→ℝ).λ(n:ℕ).if n≤1 then (1:ℝ) else 1/2*f(n sub 1)+1/2*f(n sub 2))(k)","ℕ→ℝ","λ(k:ℕ). (1:ℝ)"),
	Case("RankedUnitBillion","(μ(f:ℕ→ℝ).λ(n:ℕ).if n≤1 then (1:ℝ) else 1/2*f(n sub 1)+1/2*f(n sub 2))(1000000000)","ℝ","1"),
	Case("RankedUnitSigned","μ(f:ℕ→ℝ).λ(n:ℕ).if n≤1 then (1:ℝ) else 2*f(n sub 1)-f(n sub 2)","ℕ→ℝ","λ(n:ℕ). (1:ℝ)"),
	Case("RankedUnitStateDependent","μ(f:ℕ→ℝ).λ(n:ℕ).if n≤1 then (1:ℝ) else ((n:ℝ))*f(n sub 1)+(1-(n:ℝ))*f(n sub 2)","ℕ→ℝ","λ(n:ℕ). (1:ℝ)"),
	Case("RankedUnitVaryingProducts","μ(f:ℕ→ℝ).λ(n:ℕ).if n≤1 then (1:ℝ) else f(n sub 1)*f(n sub 2)","ℕ→ℝ","λ(n:ℕ). (1:ℝ)"),
	Case("RankedUnitTriple","μ(f:ℕ→ℝ).λ(n:ℕ).if n≤2 then (1:ℝ) else 1/4*f(n sub 1)+1/4*f(n sub 2)+1/2*f(n sub 3)","ℕ→ℝ","λ(n:ℕ). (1:ℝ)"),
	Case("RankedUnitBranches","μ(f:ℕ→ℝ).λ(n:ℕ).if n≤1 then (1:ℝ) else if n≤4 then f(n sub 1) else 1/2*f(n sub 2)+1/2*f(n sub 4)","ℕ→ℝ","λ(n:ℕ). (1:ℝ)"),
	Case("RankedUnitMissingEdge","(μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then (1:ℝ) else 1/2*f(n sub 1)+1/2*f(n sub 2))(1)","ℝ","undefined(ℝ)"),
	Case("RankedUnitIncomplete","(μ(f:ℕ→ℝ).λ(n:ℕ).if n≤1 then (1:ℝ) else 1/2*f(n sub 1)+1/4*f(n sub 2))(2)","ℝ","3/4"),
	Case("RankedUnitWrongExit","(μ(f:ℕ→ℝ).λ(n:ℕ).if n≤1 then (2:ℝ) else 1/2*f(n sub 1)+1/2*f(n sub 2))(3)","ℝ","2"),
	Case("RankedUnitDeadUnderflow","μ(f:ℕ→ℝ).λ(n:ℕ).if n≤1 then (1:ℝ) else if n=0 then f(n sub 12) else f(n sub 1)","ℕ→ℝ","λ(n:ℕ). (1:ℝ)"),
	Case("RankedUnitMissingInput","(μ(f:ℕ→ℝ).λ(n:ℕ).if n≤1 then (1:ℝ) else 1/2*f(n sub 1)+1/2*f(n sub 2))(0 sub 1)","ℝ","undefined(ℝ)"),
	Case("RankedUnitCycleControl","(μ(f:ℕ→ℝ).λ(n:ℕ).if n≤1 then (1:ℝ) else f(n))(3)","ℝ","undefined(ℝ)"),
	Case("RankedUnitOpaqueMass","λ(d:Distribution(ℝ)).massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n≤1 then d else addD(scaleD(1/2,f(n sub 1)),scaleD(1/2,f(n sub 2))))(1000))","Distribution(ℝ)→ℝ","λ(d:Distribution(ℝ)). ∫dx d[x]"),
	Case("RankedUnitOpaqueDensity","λ(d:Distribution(ℝ)).λ(y:ℝ).densityAtD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n≤1 then d else addD(scaleD(1/2,f(n sub 1)),scaleD(1/2,f(n sub 2))))(1000),y)","Distribution(ℝ)→ℝ→ℝ","λ(d:Distribution(ℝ)). λ(y:ℝ). d[y]//λ[y]"),
	Case("RankedUnitCaptured","λ(r:ℝ).μ(f:ℕ→ℝ).λ(n:ℕ).if n≤1 then (1:ℝ) else r*f(n sub 1)+(1-r)*f(n sub 2)","ℝ→ℕ→ℝ","λ(r:ℝ). μ(f:ℕ→ℝ). λ(n:ℕ). [¬(n≤1)]·(r·f(n sub 1)+f(n sub 2)·(-r+1))+[n≤1]"),
	Case("RankedUnitSignedKernel","densityAtD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n≤1 then δ((2:ℝ)) else addD(scaleD(2,f(n sub 1)),scaleD(-1,f(n sub 2))))(1000),2)","ℝ","undefined(ℝ)"),
	Case("RankedFactorOpaque","λ(d:Distribution(ℝ)).densityAtD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n≤1 then d else addD(scaleD(1/2,f(n sub 1)),scaleD(1/2,f(n sub 2))))(65),0)","Distribution(ℝ)→ℝ","λ(d:Distribution(ℝ)). (λ(x:ℝ). (d[x])//λ[x])((0:ℝ))"),
	Case("RankedFactorDiscountedMass","λ(d:Distribution(ℝ)).massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n≤1 then d else addD(scaleD(1/2,f(n sub 1)),scaleD(1/4,f(n sub 2))))(64))","Distribution(ℝ)→ℝ","λ(d:Distribution(ℝ)). (∫dx d[x])·(3472236254411/2305843009213693952)"),
	Case("RankedFactorHigherMass","λ(d:Distribution(ℝ→ℝ)).massD((μ(f:ℕ→Distribution(ℝ→ℝ)).λ(n:ℕ).if n≤1 then d else addD(scaleD(1/2,f(n sub 1)),scaleD(1/2,f(n sub 2))))(65))","Distribution(ℝ→ℝ)→ℝ","λ(d:Distribution(ℝ→ℝ)). ∫(x:ℝ→ℝ). d[x]"),
	Case("RankedFactorNestedTest","λ(d:Distribution(Distribution(ℝ))).massD(weightD(λ(z:Distribution(ℝ)).massD(z),(μ(f:ℕ→Distribution(Distribution(ℝ))).λ(n:ℕ).if n≤1 then d else addD(scaleD(1/2,f(n sub 1)),scaleD(1/2,f(n sub 2))))(65)))","Distribution(Distribution(ℝ))→ℝ","λ(d:Distribution(Distribution(ℝ))). ∫(z:Distribution(ℝ)). (∫dx z[x])·d[z]"),
	Case("RankedFactorOpaqueZero","λ(d:Distribution(ℝ)).densityAtD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n≤1 then d else addD(f(n sub 1),scaleD(-1,f(n sub 2))))(65),0)","Distribution(ℝ)→ℝ","λ(d:Distribution(ℝ)). (λ(x:ℝ). ((scaleD((0:ℝ),d))[x])//λ[x])((0:ℝ))"),
	Case("RankedFactorSignedCancelled","densityAtD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n≤1 then δ((0:ℝ)) else addD(f(n sub 1),scaleD(-1,f(n sub 2))))(65),0)","ℝ","0"),
	Case("RankedFactorSignedSurviving","densityAtD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n≤1 then δ((0:ℝ)) else addD(f(n sub 1),scaleD(-1,f(n sub 2))))(64),0)","ℝ","undefined(ℝ)"),
	Case("RankedFactorSignedRegular","densityAtD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n≤1 then lebesgueD() else addD(f(n sub 1),scaleD(-1,f(n sub 2))))(64),0)","ℝ","-1"),
	Case("RankedFactorOpenChart","λ(y:ℝ).densityAtD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n≤1 then (Λy. [y≠0]·λ[y]) else addD(scaleD(1/2,f(n sub 1)),scaleD(1/2,f(n sub 2))))(1000),y)","ℝ→ℝ","λ(y:ℝ). [y≠0]"),
	Case("RankedFactorMissingSource","densityAtD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n≤1 then undefined(Distribution(ℝ)) else addD(scaleD(1/2,f(n sub 1)),scaleD(1/2,f(n sub 2))))(65),0)","ℝ","undefined(ℝ)"),
	Case("RankedFactorZeroWeight","λ(z:ℝ).densityAtD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n≤1 then scaleD(z,δ((0:ℝ))) else addD(scaleD(1/2,f(n sub 1)),scaleD(1/2,f(n sub 2))))(65),0)","ℝ→ℝ","λ(z:{z:ℝ | z=0}). (0:ℝ)"),
	Case("RankedFactorCapturedWeight","λ(w:ℝ).densityAtD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n≤1 then scaleD(w,lebesgueD()) else addD(scaleD(1/2,f(n sub 1)),scaleD(1/2,f(n sub 2))))(65),0)","ℝ→ℝ","λ(w:ℝ). w"),
	Case("RankedFactorMissingWeight","densityAtD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n≤1 then weightD(λ(z:ℝ).1/z,δ((0:ℝ))) else addD(scaleD(1/2,f(n sub 1)),scaleD(1/2,f(n sub 2))))(1000),2)","ℝ","undefined(ℝ)"),
	Case("NonzeroDensityUnit","λ(d:Distribution(ℝ)).λ(y:ℝ).densityAtD(scaleD(1,d),y)","Distribution(ℝ)→ℝ→ℝ","λ(d:Distribution(ℝ)). λ(y:ℝ). d[y]//λ[y]"),
	Case("NonzeroDensityNegative","λ(d:Distribution(ℝ)).λ(y:ℝ).densityAtD(scaleD(-3/2,d),y)","Distribution(ℝ)→ℝ→ℝ","λ(d:Distribution(ℝ)). λ(y:ℝ). -(d[y]//λ[y])·(3/2)"),
	Case("NonzeroDensityZeroOpaque","λ(d:Distribution(ℝ)).λ(y:ℝ).densityAtD(scaleD(0,d),y)","Distribution(ℝ)→ℝ→ℝ","λ(d:Distribution(ℝ)). λ(y:ℝ). ((scaleD((0:ℝ),d))[y])//λ[y]"),
	Case("NonzeroDensityPossibleZero","λ(d:Distribution(ℝ)).λ(r:ℝ).λ(y:ℝ).densityAtD(scaleD(r,d),y)","Distribution(ℝ)→ℝ→ℝ→ℝ","λ(d:Distribution(ℝ)). λ(r:ℝ). λ(y:ℝ). ((scaleD(r,d))[y])//λ[y]"),
	Case("NonzeroDensityExponential","λ(d:Distribution(ℝ)).λ(r:ℝ).λ(y:ℝ).densityAtD(scaleD(exp(r),d),y)","Distribution(ℝ)→ℝ→ℝ→ℝ","λ(d:Distribution(ℝ)). λ(r:ℝ). λ(y:ℝ). (d[y]//λ[y])·exp(r)"),
	Case("NonzeroDensityReciprocal","λ(d:Distribution(ℝ)).λ(r:ℝ).λ(y:ℝ).densityAtD(scaleD(r⁻¹,d),y)","Distribution(ℝ)→ℝ→ℝ→ℝ","λ(d:Distribution(ℝ)). λ(r:ℝ). λ(y:ℝ). (d[y]//λ[y])·r⁻¹"),
	Case("NonzeroDensityGuarded","λ(d:Distribution(ℝ)).λ(r:ℝ).λ(y:ℝ).densityAtD(scaleD(guard(0<r,2),d),y)","Distribution(ℝ)→ℝ→ℝ→ℝ","λ(d:Distribution(ℝ)). λ(r:ℝ). λ(y:ℝ). (d[y]//λ[y])·(guard(0<r,(2:ℝ)))"),
	Case("NonzeroDensityGuardedZero","λ(d:Distribution(ℝ)).λ(r:ℝ).λ(y:ℝ).densityAtD(scaleD(guard(0<r,0),d),y)","Distribution(ℝ)→ℝ→ℝ→ℝ","λ(d:Distribution(ℝ)). λ(r:ℝ). λ(y:ℝ). ((scaleD(guard(0<r,(0:ℝ)),d))[y])//λ[y]"),
	Case("NonzeroDensityPositivePolynomial","λ(d:Distribution(ℝ)).λ(r:ℝ).λ(y:ℝ).densityAtD(scaleD(r²+1,d),y)","Distribution(ℝ)→ℝ→ℝ→ℝ","λ(d:Distribution(ℝ)). λ(r:ℝ). λ(y:ℝ). (d[y]//λ[y])·(r^2+1)"),
	Case("NonzeroDensityMissing","λ(d:Distribution(ℝ)).λ(y:ℝ).densityAtD(scaleD(undefined(ℝ),d),y)","Distribution(ℝ)→ℝ→ℝ","λ(d:Distribution(ℝ)). λ(y:ℝ). undefined(ℝ)"),
	Case("NonzeroDensityAtomZero","densityAtD(scaleD(0,δ((0:ℝ))),0)","ℝ","0"),
	Case("NonzeroDensityAtomKept","densityAtD(scaleD(-2,δ((0:ℝ))),0)","ℝ","undefined(ℝ)"),
	Case("NonzeroDensityChartCritical","densityAtD(scaleD(-2,pushforwardOnD(λ(z:ℝ).true,λ(z:ℝ).z²)),0)","ℝ","undefined(ℝ)"),
	Case("NonzeroDensityChartRegular","densityAtD(scaleD(-2,pushforwardOnD(λ(z:ℝ).true,λ(z:ℝ).z²)),4)","ℝ","-1"),
	Case("InactiveGraphSine","densityAtD(pushforwardOnD(λ(x:ℝ).false,λ(x:ℝ).sin(x)),0)","ℝ","0"),
	Case("InactiveGraphConstant","densityAtD(pushforwardOnD(λ(x:ℝ).false,λ(x:ℝ).(3:ℝ)),3)","ℝ","0"),
	Case("InactiveGraphCubic","densityAtD(pushforwardOnD(λ(x:ℝ).false,λ(x:ℝ).x*(x^2-2)+4),4)","ℝ","0"),
	Case("InactiveGraphInfinitePreimage","densityAtD(pushforwardOnD(λ(x:ℝ).false,λ(x:ℝ).cos(x)),1)","ℝ","0"),
	Case("InactiveGraphUnsmooth","λ(y:ℝ).densityAtD(pushforwardOnD(λ(x:ℝ).false,λ(x:ℝ).abs(x)),y)","ℝ→ℝ","λ(y:ℝ). (0:ℝ)"),
	Case("InactiveGraphStep","λ(y:ℝ).densityAtD(pushforwardOnD(λ(x:ℝ).false,λ(x:ℝ).[0<x]·(1:ℝ)),y)","ℝ→ℝ","λ(y:ℝ). (∫dx λ[x]·δ([0<x])[y]·[false])//λ[y]"),
	Case("InactiveGraphSymbolic","λ(y:ℝ).densityAtD(pushforwardOnD(λ(x:ℝ).false,λ(x:ℝ).sin(x)),y)","ℝ→ℝ","λ(y:ℝ). (0:ℝ)"),
	Case("InactiveGraphPartialMap","densityAtD(pushforwardOnD(λ(x:ℝ).false,λ(x:ℝ).1/x),0)","ℝ","undefined(ℝ)"),
	Case("InactiveGraphMissing","densityAtD(pushforwardOnD(λ(x:ℝ).false,λ(x:ℝ).undefined(ℝ)),1)","ℝ","undefined(ℝ)"),
	Case("InactiveGraphMissingQuery","densityAtD(pushforwardOnD(λ(x:ℝ).false,λ(x:ℝ).sin(x)),undefined(ℝ))","ℝ","undefined(ℝ)"),
	Case("InactiveGraphContradiction","densityAtD(pushforwardOnD(λ(x:ℝ).x<1∧2<x,λ(x:ℝ).x*(x^2-2)+4),4)","ℝ","0"),
	Case("InactiveGraphUnknownMap","λ(f:ℝ→ℝ).densityAtD(pushforwardOnD(λ(x:ℝ).false,f),0)","(ℝ→ℝ)→ℝ","λ(f:ℝ→ℝ). (λ(x:ℝ). ((pushforwardOnD(λ(x:ℝ). false,f))[x])//λ[x])((0:ℝ))"),
	Case("InactiveGraphActive","densityAtD(pushforwardOnD(λ(x:ℝ).true,λ(x:ℝ).x*(x^2-2)+4),4)","ℝ","(λ(x:ℝ). (∫dx1 λ[x1]·δ(x1·(x1^2-2)+4)[x])//λ[x])((4:ℝ))"),
	Case("InactiveGraphGuardHole","densityAtD(pushforwardOnD(λ(x:ℝ).undefined(𝔹),λ(x:ℝ).x*(x^2-2)+4),4)","ℝ","(λ(x:ℝ). (∫dx1 λ[x1]·δ(x1·(x1^2-2)+4)[x]·[undefined(𝔹)])//λ[x])((4:ℝ))"),
	Case("InactiveGraphDisintegrated","(maskedGraphD(λ(x:ℝ).false,λ(x:ℝ).(3:ℝ)))(3)","Distribution(ℝ)","Λ(x:ℝ). (maskedGraphD(λ(x:ℝ). false,λ(x:ℝ). (3:ℝ))((3:ℝ)))[x]"),
	Case("InactiveGraphHalf","λ(y:ℝ).densityAtD(pushforwardOnD(λ(x:ℝ).false,λ(x:ℝ).cos(x)+abs(x)),y)","ℝ→ℝ","λ(y:ℝ). (0:ℝ)"),
	Case("InactiveGraphShiftedSource","(λ(y:ℝ).(∫dx [false]·λ[x]·δ(sin(x))[y])//λ[y])(0)","ℝ","0"),
	Case("InactiveGraphExp","λ(y:ℝ).densityAtD(pushforwardOnD(λ(x:ℝ).false,λ(x:ℝ).exp(x)),y)","ℝ→ℝ","λ(y:ℝ). (0:ℝ)"),
	Case("InactiveGraphSinh","λ(y:ℝ).densityAtD(pushforwardOnD(λ(x:ℝ).false,λ(x:ℝ).sinh(x)),y)","ℝ→ℝ","λ(y:ℝ). (0:ℝ)"),
	Case("InactiveGraphCosh","λ(y:ℝ).densityAtD(pushforwardOnD(λ(x:ℝ).false,λ(x:ℝ).cosh(x)),y)","ℝ→ℝ","λ(y:ℝ). (0:ℝ)"),
	Case("InactiveGraphAtan","λ(y:ℝ).densityAtD(pushforwardOnD(λ(x:ℝ).false,λ(x:ℝ).atan(x)),y)","ℝ→ℝ","λ(y:ℝ). (0:ℝ)"),
	Case("InactiveGraphAsinh","λ(y:ℝ).densityAtD(pushforwardOnD(λ(x:ℝ).false,λ(x:ℝ).asinh(x)),y)","ℝ→ℝ","λ(y:ℝ). (0:ℝ)"),
	Case("OutputGuardNegative","densityAtD(pushforwardOnD(λ(x:ℝ).0<sin(x),λ(x:ℝ).sin(x)),-1/2)","ℝ","0"),
	Case("OutputGuardZero","densityAtD(pushforwardOnD(λ(x:ℝ).0<sin(x),λ(x:ℝ).sin(x)),0)","ℝ","0"),
	Case("OutputGuardPositive","densityAtD(pushforwardOnD(λ(x:ℝ).0<sin(x),λ(x:ℝ).sin(x)),1/2)","ℝ","(λ(x:ℝ). (∫dx1 λ[x1]·δ(sin(x1))[x])//λ[x])((1/2:ℝ))"),
	Case("OutputGuardSymbolic","λ(y:ℝ).densityAtD(pushforwardOnD(λ(x:ℝ).0<sin(x),λ(x:ℝ).sin(x)),y)","ℝ→ℝ","λ(y:ℝ). [0<y]·((∫dx λ[x]·δ(sin(x))[y])//λ[y])"),
	Case("OutputGuardClosed","λ(y:ℝ).densityAtD(pushforwardOnD(λ(x:ℝ).-1/2≤sin(x)∧sin(x)≤1/2,λ(x:ℝ).sin(x)),y)","ℝ→ℝ","λ(y:ℝ). [-1/2≤y∧y≤1/2]·((∫dx λ[x]·δ(sin(x))[y])//λ[y])"),
	Case("OutputGuardBoolean","λ(y:ℝ).densityAtD(pushforwardOnD(λ(x:ℝ).cos(x)<0∨1/2<cos(x),λ(x:ℝ).cos(x)),y)","ℝ→ℝ","λ(y:ℝ). [y<0∨1/2<y]·((∫dx λ[x]·δ(cos(x))[y])//λ[y])"),
	Case("OutputGuardFalseAtCritical","densityAtD(pushforwardOnD(λ(x:ℝ).cos(x)<1,λ(x:ℝ).cos(x)),1)","ℝ","0"),
	Case("OutputGuardNested","λ(y:ℝ).densityAtD(pushforwardOnD(λ(x:ℝ).cos(sin(x))<1/2,λ(x:ℝ).sin(x)),y)","ℝ→ℝ","λ(y:ℝ). [cos(y)<1/2]·((∫dx λ[x]·δ(sin(x))[y])//λ[y])"),
	Case("OutputGuardUnsigned","λ(y:ℝ).densityAtD(pushforwardOnD(λ(x:ℝ).abs(x)<1,λ(x:ℝ).abs(x)),y)","ℝ→ℝ","λ(y:ℝ). (∫dx λ[x]·δ(abs(x))[y]·[-1<x∧x<1])//λ[y]"),
	Case("OutputGuardPolynomial","λ(y:ℝ).densityAtD(pushforwardOnD(λ(x:ℝ).sin(x^3+x)<1/2,λ(x:ℝ).x^3+x),y)","ℝ→ℝ","λ(y:ℝ). [sin(y)<1/2]·((∫dx λ[x]·δ(x^3+x)[y])//λ[y])"),
	Case("OutputGuardHoleGuard","densityAtD(pushforwardOnD(λ(x:ℝ).0<1/sin(x),λ(x:ℝ).sin(x)),0)","ℝ","(λ(x:ℝ). (∫dx1 λ[x1]·δ(sin(x1))[x]·[guard(sin(x1)≠0,0<sin(x1))])//λ[x])((0:ℝ))"),
	Case("OutputGuardAwayFromHole","densityAtD(pushforwardOnD(λ(x:ℝ).0<1/sin(x),λ(x:ℝ).sin(x)),-1/2)","ℝ","0"),
	Case("OutputGuardMissingTarget","densityAtD(pushforwardOnD(λ(x:ℝ).0<sin(x),λ(x:ℝ).sin(x)),undefined(ℝ))","ℝ","undefined(ℝ)"),
	Case("OutputGuardNotThrough","λ(y:ℝ).densityAtD(pushforwardOnD(λ(x:ℝ).x<1,λ(x:ℝ).sin(x)),y)","ℝ→ℝ","λ(y:ℝ). (∫dx λ[x]·δ(sin(x))[y]·[x<1])//λ[y]"),
	Case("OutputGuardPartlyThrough","λ(y:ℝ).densityAtD(pushforwardOnD(λ(x:ℝ).0<sin(x)∧x<1,λ(x:ℝ).sin(x)),y)","ℝ→ℝ","λ(y:ℝ). [0<y]·((∫dx λ[x]·δ(sin(x))[y]·[x<1])//λ[y])"),
	Case("OutputGuardMissingMap","densityAtD(pushforwardOnD(λ(x:ℝ).1/x<1,λ(x:ℝ).1/x),2)","ℝ","undefined(ℝ)"),
	Case("OutputGuardExcludedSparse","densityAtD(pushforwardOnD(λ(x:ℝ).x=0,λ(x:ℝ).x*(x^2-2)+4),4)","ℝ","1/2"),
	Case("OutputGuardSameTwice","λ(y:ℝ).densityAtD(pushforwardOnD(λ(x:ℝ).sin(x)*sin(x)<1/2,λ(x:ℝ).sin(x)),y)","ℝ→ℝ","λ(y:ℝ). [-1/2·sqrt(2)<y∧y<1/2·sqrt(2)]·((∫dx λ[x]·δ(sin(x))[y])//λ[y])"),
	Case("OutputGuardWholeFibre","(maskedGraphD(λ(x:ℝ).0<sin(x),λ(x:ℝ).sin(x)))(0)","Distribution(ℝ)","Λ(x:ℝ). (maskedGraphD(λ(x:ℝ). 0<sin(x),λ(x:ℝ). sin(x))((0:ℝ)))[x]"),
	Case("OutputGuardSurface","(λ(y:ℝ).(∫dx λ[x]·δ(sin(x))[y]·[0<sin(x)])//λ[y])(-1/2)","ℝ","0"),
	Case("FiniteMaskMassTwo","λ(f:ℝ→ℝ).massD(weightD(λ(x:ℝ).[x=-2∨x=1]·(f(x)),lebesgueD()))","(ℝ→ℝ)→ℝ","λ(f:{f:ℝ→ℝ | (((-2:ℝ)∈domain(f)))∧(((1:ℝ)∈domain(f)))}). (0:ℝ)"),
	Case("FiniteMaskMassThree","λ(f:ℝ→ℝ).massD(weightD(λ(x:ℝ).[x=0∨x=2∨x=-3]·(f(x)),lebesgueD()))","(ℝ→ℝ)→ℝ","λ(f:{f:ℝ→ℝ | (((0:ℝ)∈domain(f)))∧((((2:ℝ)∈domain(f)))∧(((-3:ℝ)∈domain(f))))}). (0:ℝ)"),
	Case("FiniteMaskMassPolynomial","λ(f:ℝ→ℝ).massD(weightD(λ(x:ℝ).[(x+2)*(3*x-1)^2*(x^2+1)=0]·(f(x)),lebesgueD()))","(ℝ→ℝ)→ℝ","λ(f:{f:ℝ→ℝ | (((-2:ℝ)∈domain(f)))∧(((1/3:ℝ)∈domain(f)))}). (0:ℝ)"),
	Case("FiniteMaskMassRepeated","λ(f:ℝ→ℝ).massD(weightD(λ(x:ℝ).[(x^2-1)^2=0]·(f(x)),lebesgueD()))","(ℝ→ℝ)→ℝ","λ(f:{f:ℝ→ℝ | (((-1:ℝ)∈domain(f)))∧(((1:ℝ)∈domain(f)))}). (0:ℝ)"),
	Case("FiniteMaskMassBranchPartial","λ(p:ℝ→𝔹).λ(f:ℝ→ℝ).massD(weightD(λ(x:ℝ).[(x=-2∧p(x))∨x=1]·(f(x)),lebesgueD()))","(ℝ→𝔹)→(ℝ→ℝ)→ℝ","λ(p:ℝ→𝔹). λ(f:{f:ℝ→ℝ | (defined([p(-2)]·f(-2)))∧(((1:ℝ)∈domain(f)))}). (0:ℝ)"),
	Case("FiniteMaskMassBoundedLeft","λ(p:ℝ→𝔹).massD(weightD(λ(x:ℝ).[(x=-2∨x=1)∧p(x)]·(1),lebesgueD()))","(ℝ→𝔹)→ℝ","λ(p:{p:ℝ→𝔹 | (defined([p(-2)]))∧(defined([p(1)]))}). (0:ℝ)"),
	Case("FiniteMaskMassPartialLeft","λ(p:ℝ→𝔹).massD(weightD(λ(x:ℝ).[p(x)∧(x=-2∨x=1)]·(1),lebesgueD()))","(ℝ→𝔹)→ℝ","λ(p:ℝ→𝔹). ∫dx [p(x)∧(x=-2∨x=1)]·λ[x]"),
	Case("FiniteMaskMassRightOrder","λ(f:ℝ→ℝ).massD(weightD(λ(x:ℝ).[sin(x)<1/2∧(x=-2∨x=1)]·(f(x)),lebesgueD()))","(ℝ→ℝ)→ℝ","λ(f:{f:ℝ→ℝ | (defined([sin(-2)<1/2]·f(-2)))∧(defined([sin(1)<1/2]·f(1)))}). (0:ℝ)"),
	Case("FiniteMaskMassGap","massD(weightD(λ(x:ℝ).[x=-2∨x=1]·(1/x),lebesgueD()))","ℝ","0"),
	Case("FiniteMaskMassHole","massD(weightD(λ(x:ℝ).[x=-2∨x=1]·(1/(x-1)),lebesgueD()))","ℝ","undefined(ℝ)"),
	Case("FiniteMaskMassDisabled","massD(weightD(λ(x:ℝ).[(x=-2∨x=1)∧x≠1]·(1/(x-1)),lebesgueD()))","ℝ","0"),
	Case("FiniteMaskMassNonfinite","λ(f:ℝ→ℝ).massD(weightD(λ(x:ℝ).[x=0∨0<x]·(f(x)),lebesgueD()))","(ℝ→ℝ)→ℝ","λ(f:ℝ→ℝ). ∫dx ([x=0∨0<x]·f(x))·λ[x]"),
	Case("FiniteMaskMassIrrational","λ(f:ℝ→ℝ).massD(weightD(λ(x:ℝ).[x=3∨x^2=2]·(f(x)),lebesgueD()))","(ℝ→ℝ)→ℝ","λ(f:{f:ℝ→ℝ | (((3:ℝ)∈domain(f)))∧(((-sqrt(2)∈domain(f)))∧((sqrt(2)∈domain(f))))}). (0:ℝ)"),
	Case("FiniteMaskMassOverlap","λ(f:ℝ→ℝ).massD(weightD(λ(x:ℝ).[(x^2-1=0)∨(x=1∨x=3)]·(f(x)),lebesgueD()))","(ℝ→ℝ)→ℝ","λ(f:{f:ℝ→ℝ | (((-1:ℝ)∈domain(f)))∧((((1:ℝ)∈domain(f)))∧(((3:ℝ)∈domain(f))))}). (0:ℝ)"),
	Case("FiniteMaskMassHigher","λ(k:ℝ→ℝ→ℝ).massD(weightD(λ(x:ℝ).[x=-2∨x=1]·(k(x)(-x)),lebesgueD()))","(ℝ→ℝ→ℝ)→ℝ","λ(k:{k:ℝ→ℝ→ℝ | (((2:ℝ)∈domain(k(-2))))∧(((-1:ℝ)∈domain(k(1))))}). (0:ℝ)"),
	Case("FiniteMaskMassSourceGraph","λ(p:ℝ→𝔹).massD(pushforwardOnD(λ(x:ℝ).(x=-2∨x=1)∧p(x),λ(x:ℝ).λ(y:ℝ).1/(x-y)))","(ℝ→𝔹)→ℝ","λ(p:{p:ℝ→𝔹 | (defined([p(-2)]))∧(defined([p(1)]))}). (0:ℝ)"),
	Case("FiniteMaskMassSurface","λ(f:ℝ→ℝ).∫dx [x=0∨x=1]·f(x)·λ[x]","(ℝ→ℝ)→ℝ","λ(f:{f:ℝ→ℝ | (((0:ℝ)∈domain(f)))∧(((1:ℝ)∈domain(f)))}). (0:ℝ)"),
	Case("FiniteMaskMassDisjunctionOrder","λ(p:ℝ→𝔹).massD(weightD(λ(x:ℝ).[(p(x)∧x=0)∨x=1]·(1),lebesgueD()))","(ℝ→𝔹)→ℝ","λ(p:ℝ→𝔹). ∫dx [p(x)∧x=0∨x=1]·λ[x]"),
	Case("FiniteMaskDensityCoincident","λ(y:ℝ).densityAtD(pushforwardOnD(λ(x:ℝ).x=-1∨x=0∨x=1,λ(x:ℝ).x^3-x+4),y)","ℝ→ℝ","λ(y:ℝ). [y=4]·2"),
	Case("FiniteMaskDensityAtCoincidence","densityAtD(pushforwardOnD(λ(x:ℝ).x=-1∨x=0∨x=1,λ(x:ℝ).x^3-x+4),4)","ℝ","2"),
	Case("FiniteMaskDensityOffCoincidence","densityAtD(pushforwardOnD(λ(x:ℝ).x=-1∨x=0∨x=1,λ(x:ℝ).x^3-x+4),5)","ℝ","0"),
	Case("FiniteMaskDensityTwoImages","λ(y:ℝ).densityAtD(pushforwardOnD(λ(x:ℝ).x=0∨x=1,λ(x:ℝ).x*(x^2-2)+4),y)","ℝ→ℝ","λ(y:ℝ). [y=4]·(1/2)+[y=3]"),
	Case("FiniteMaskDensityIrrationalOthers","densityAtD(pushforwardOnD(λ(x:ℝ).x=0∨x=1,λ(x:ℝ).x*(x^2-2)+4),4)","ℝ","1/2"),
	Case("FiniteMaskDensityMissingOtherSource","λ(p:ℝ→𝔹).λ(y:ℝ).densityAtD(pushforwardOnD(λ(x:ℝ).(x=0∨x=1)∧p(x),λ(x:ℝ).x*(x^2-2)+4),y)","(ℝ→𝔹)→ℝ→ℝ","λ(p:ℝ→𝔹). λ(y:ℝ). [y=4]·([p(0)]·(1/2))+[y=3∧p(1)]"),
	Case("FiniteMaskDensityConstant","λ(y:ℝ).densityAtD(pushforwardOnD(λ(x:ℝ).x=0∨x=1,λ(x:ℝ).(3:ℝ)),y)","ℝ→ℝ","λ(y:ℝ). [y=3]·(undefined(ℝ))"),
	Case("FiniteMaskDensityCriticalAndRegular","λ(y:ℝ).densityAtD(pushforwardOnD(λ(x:ℝ).x=0∨x=1,λ(x:ℝ).x^2*(x-1)+7),y)","ℝ→ℝ","λ(y:ℝ). [y=7]·(undefined(ℝ))"),
	Case("FiniteMaskDensityDisableCritical","λ(y:ℝ).densityAtD(pushforwardOnD(λ(x:ℝ).(x=0∨x=1)∧0<x,λ(x:ℝ).x^2*(x-1)+7),y)","ℝ→ℝ","λ(y:ℝ). [y=7]"),
	Case("FiniteMaskDensityMany","λ(y:ℝ).densityAtD(pushforwardOnD(λ(x:ℝ).(x+3)*(x-1)*(x-2)*(x-4)=0,λ(x:ℝ).x^3+2*x+1),y)","ℝ→ℝ","λ(y:ℝ). [y=-32]·(1/29)+[y=4]·(1/5)+[y=13]·(1/14)+[y=73]·(1/50)"),
	Case("FiniteMaskDensityRepeated","λ(y:ℝ).densityAtD(pushforwardOnD(λ(x:ℝ).(x^2-1=0)∨x=1,λ(x:ℝ).x*(x^2-2)+4),y)","ℝ→ℝ","λ(y:ℝ). [y=5]+[y=3]"),
	Case("FiniteMaskDensityFractional","λ(y:ℝ).densityAtD(pushforwardOnD(λ(x:ℝ).3*x=1∨2*x=5,λ(x:ℝ).x*(x^2-2)+4),y)","ℝ→ℝ","λ(y:ℝ). [y=91/27]·(3/5)+[y=117/8]·(4/67)"),
	Case("FiniteMaskDensityUnbounded","λ(y:ℝ).densityAtD(pushforwardOnD(λ(x:ℝ).x=0∨0<x,λ(x:ℝ).x*(x^2-2)+4),y)","ℝ→ℝ","λ(y:ℝ). (∫dx λ[x]·δ(x·(x^2-2)+4)[y]·[x=0∨0<x])//λ[y]"),
	Case("FiniteMaskDensityLeftPartial","λ(p:ℝ→𝔹).λ(y:ℝ).densityAtD(pushforwardOnD(λ(x:ℝ).p(x)∧(x=0∨x=1),λ(x:ℝ).x*(x^2-2)+4),y)","(ℝ→𝔹)→ℝ→ℝ","λ(p:ℝ→𝔹). λ(y:ℝ). (∫dx λ[x]·δ(x·(x^2-2)+4)[y]·[p(x)∧(x=0∨x=1)])//λ[y]"),
	Case("FiniteMaskDensityHoleMap","λ(y:ℝ).densityAtD(pushforwardOnD(λ(x:ℝ).x=0∨x=1,λ(x:ℝ).1/x),y)","ℝ→ℝ","λ(y:ℝ). undefined(ℝ)"),
	Case("FiniteMaskDensityMissingQuery","densityAtD(pushforwardOnD(λ(x:ℝ).x=0∨x=1,λ(x:ℝ).x*(x^2-2)+4),undefined(ℝ))","ℝ","undefined(ℝ)"),
	Case("FiniteMaskDensityWholeKernel","(maskedGraphD(λ(x:ℝ).x=0∨x=1,λ(x:ℝ).x*(x^2-2)+4))(4)","Distribution(ℝ)","Λ(x:ℝ). (maskedGraphD(λ(x:ℝ). x=0∨x=1,λ(x:ℝ). x·(x^2-2)+4)((4:ℝ)))[x]"),
	Case("FiniteMaskDensitySurface","λ(y:ℝ).(∫dx λ[x]·δ(x^3-x+4)[y]·[x=-1∨x=0∨x=1])//λ[y]","ℝ→ℝ","λ(y:ℝ). [y=4]·2"),
	Case("GraphOutputFilterLeftOpaque","λ(p:ℝ→𝔹).λ(y:ℝ).densityAtD(pushforwardOnD(λ(x:ℝ).0<sin(x)∧p(x),λ(x:ℝ).sin(x)),y)","(ℝ→𝔹)→ℝ→ℝ","λ(p:ℝ→𝔹). λ(y:ℝ). [0<y]·((∫dx λ[x]·δ(sin(x))[y]·[p(x)])//λ[y])"),
	Case("GraphOutputFilterRightOpaque","λ(p:ℝ→𝔹).λ(y:ℝ).densityAtD(pushforwardOnD(λ(x:ℝ).p(x)∧0<sin(x),λ(x:ℝ).sin(x)),y)","(ℝ→𝔹)→ℝ→ℝ","λ(p:ℝ→𝔹). λ(y:ℝ). (∫dx λ[x]·δ(sin(x))[y]·[p(x)∧0<sin(x)])//λ[y]"),
	Case("GraphOutputFilterLeftFalse","λ(p:ℝ→𝔹).densityAtD(pushforwardOnD(λ(x:ℝ).0<sin(x)∧p(x),λ(x:ℝ).sin(x)),-1/2)","(ℝ→𝔹)→ℝ","λ(p:ℝ→𝔹). (0:ℝ)"),
	Case("GraphOutputFilterLeftTrue","λ(p:ℝ→𝔹).densityAtD(pushforwardOnD(λ(x:ℝ).0<sin(x)∧p(x),λ(x:ℝ).sin(x)),1/2)","(ℝ→𝔹)→ℝ","λ(p:ℝ→𝔹). (λ(x:ℝ). (∫dx1 λ[x1]·δ(sin(x1))[x]·[p(x1)])//λ[x])((1/2:ℝ))"),
	Case("GraphOutputFilterRightTrue","λ(p:ℝ→𝔹).densityAtD(pushforwardOnD(λ(x:ℝ).p(x)∧0<sin(x),λ(x:ℝ).sin(x)),1/2)","(ℝ→𝔹)→ℝ","λ(p:ℝ→𝔹). (λ(x:ℝ). (∫dx1 λ[x1]·δ(sin(x1))[x]·[p(x1)])//λ[x])((1/2:ℝ))"),
	Case("GraphOutputFilterRightFalse","λ(p:ℝ→𝔹).densityAtD(pushforwardOnD(λ(x:ℝ).p(x)∧0<sin(x),λ(x:ℝ).sin(x)),-1/2)","(ℝ→𝔹)→ℝ","λ(p:ℝ→𝔹). (λ(x:ℝ). (∫dx1 λ[x1]·δ(sin(x1))[x]·[p(x1)∧0<sin(x1)])//λ[x])((-1/2:ℝ))"),
	Case("GraphOutputFilterSourceLeft","λ(y:ℝ).densityAtD(pushforwardOnD(λ(x:ℝ).x<1∧0<sin(x),λ(x:ℝ).sin(x)),y)","ℝ→ℝ","λ(y:ℝ). [0<y]·((∫dx λ[x]·δ(sin(x))[y]·[x<1])//λ[y])"),
	Case("GraphOutputFilterSourceRight","λ(y:ℝ).densityAtD(pushforwardOnD(λ(x:ℝ).0<sin(x)∧x<1,λ(x:ℝ).sin(x)),y)","ℝ→ℝ","λ(y:ℝ). [0<y]·((∫dx λ[x]·δ(sin(x))[y]·[x<1])//λ[y])"),
	Case("GraphOutputFilterSingularFalse","densityAtD(pushforwardOnD(λ(x:ℝ).cos(x)<1∧0<x,λ(x:ℝ).cos(x)),1)","ℝ","0"),
	Case("GraphOutputFilterNested","λ(p:ℝ→𝔹).λ(y:ℝ).densityAtD(pushforwardOnD(λ(x:ℝ).0<sin(x)∧(sin(x)<1/2∧p(x)),λ(x:ℝ).sin(x)),y)","(ℝ→𝔹)→ℝ→ℝ","λ(p:ℝ→𝔹). λ(y:ℝ). [0<y]·([y<1/2]·((∫dx λ[x]·δ(sin(x))[y]·[p(x)])//λ[y]))"),
	Case("GraphOutputFilterPartialAway","λ(p:ℝ→𝔹).densityAtD(pushforwardOnD(λ(x:ℝ).0<1/sin(x)∧p(x),λ(x:ℝ).sin(x)),-1/2)","(ℝ→𝔹)→ℝ","λ(p:ℝ→𝔹). (0:ℝ)"),
	Case("GraphOutputFilterPartialAt","λ(p:ℝ→𝔹).densityAtD(pushforwardOnD(λ(x:ℝ).0<1/sin(x)∧p(x),λ(x:ℝ).sin(x)),0)","(ℝ→𝔹)→ℝ","λ(p:ℝ→𝔹). (λ(x:ℝ). (∫dx1 λ[x1]·δ(sin(x1))[x]·[(guard(sin(x1)≠0,0<sin(x1)))∧p(x1)])//λ[x])((0:ℝ))"),
	Case("GraphOutputFilterDoublyOpaque","λ(p:ℝ→𝔹).λ(y:ℝ).densityAtD(pushforwardOnD(λ(x:ℝ).p(x)∧(x<2∨0<sin(x)),λ(x:ℝ).sin(x)),y)","(ℝ→𝔹)→ℝ→ℝ","λ(p:ℝ→𝔹). λ(y:ℝ). (∫dx λ[x]·δ(sin(x))[y]·[p(x)∧(x<2∨0<sin(x))])//λ[y]"),
	Case("GraphOutputFilterMissingTarget","λ(p:ℝ→𝔹).densityAtD(pushforwardOnD(λ(x:ℝ).0<sin(x)∧p(x),λ(x:ℝ).sin(x)),undefined(ℝ))","(ℝ→𝔹)→ℝ","λ(p:ℝ→𝔹). undefined(ℝ)"),
	Case("GraphOutputFilterOr","λ(p:ℝ→𝔹).λ(y:ℝ).densityAtD(pushforwardOnD(λ(x:ℝ).0<sin(x)∨p(x),λ(x:ℝ).sin(x)),y)","(ℝ→𝔹)→ℝ→ℝ","λ(p:ℝ→𝔹). λ(y:ℝ). (∫dx λ[x]·δ(sin(x))[y]·[0<sin(x)∨p(x)])//λ[y]"),
	Case("GraphOutputFilterKernel","(maskedGraphD(λ(x:ℝ).0<sin(x)∧x<1,λ(x:ℝ).sin(x)))(-1/2)","Distribution(ℝ)","Λ(x:ℝ). (maskedGraphD(λ(x:ℝ). 0<sin(x)∧x<1,λ(x:ℝ). sin(x))((-1/2:ℝ)))[x]"),
	Case("GraphOutputFilterSurface","λ(p:ℝ→𝔹).λ(y:ℝ).(∫dx λ[x]·δ(sin(x))[y]·[0<sin(x)∧p(x)])//λ[y]","(ℝ→𝔹)→ℝ→ℝ","λ(p:ℝ→𝔹). λ(y:ℝ). [0<y]·((∫dx λ[x]·δ(sin(x))[y]·[p(x)])//λ[y])"),
	Case("ParameterMaskMassParameter","λ(a:ℝ).λ(f:ℝ→ℝ).massD(weightD(λ(x:ℝ).[x=a]·(f(x)),lebesgueD()))","ℝ→(ℝ→ℝ)→ℝ","λ(a:ℝ). λ(f:{f:ℝ→ℝ | (defined(a))∧(holds((a∈domain(f))))}). (0:ℝ)"),
	Case("ParameterMaskMassSwapped","λ(a:ℝ).λ(f:ℝ→ℝ).massD(weightD(λ(x:ℝ).[a=x]·(f(x)),lebesgueD()))","ℝ→(ℝ→ℝ)→ℝ","λ(a:ℝ). λ(f:{f:ℝ→ℝ | (defined(a))∧(holds((a∈domain(f))))}). (0:ℝ)"),
	Case("ParameterMaskMassTranslate","λ(a:ℝ).λ(f:ℝ→ℝ).massD(weightD(λ(x:ℝ).[x=a+1]·(f(x)),lebesgueD()))","ℝ→(ℝ→ℝ)→ℝ","λ(a:ℝ). λ(f:{f:ℝ→ℝ | (defined(a))∧(holds((a+1∈domain(f))))}). (0:ℝ)"),
	Case("ParameterMaskMassNegative","λ(a:ℝ).λ(f:ℝ→ℝ).massD(weightD(λ(x:ℝ).[x=-a]·(f(x)),lebesgueD()))","ℝ→(ℝ→ℝ)→ℝ","λ(a:ℝ). λ(f:{f:ℝ→ℝ | (defined(a))∧(holds((-a∈domain(f))))}). (0:ℝ)"),
	Case("ParameterMaskMassAlgebraic","λ(f:ℝ→ℝ).massD(weightD(λ(x:ℝ).[x=sqrt(2)]·(f(x)),lebesgueD()))","(ℝ→ℝ)→ℝ","λ(f:{f:ℝ→ℝ | (sqrt(2)∈domain(f))}). (0:ℝ)"),
	Case("ParameterMaskMassComposition","λ(a:ℝ).λ(f:ℝ→ℝ).massD(weightD(λ(x:ℝ).[x=sin(a)]·(f(x)),lebesgueD()))","ℝ→(ℝ→ℝ)→ℝ","λ(a:ℝ). λ(f:{f:ℝ→ℝ | (defined(a))∧(holds((sin(a)∈domain(f))))}). (0:ℝ)"),
	Case("ParameterMaskMassSourceFunction","λ(g:ℝ→ℝ).λ(f:ℝ→ℝ).massD(weightD(λ(x:ℝ).[x=g(2)]·(f(x)),lebesgueD()))","(ℝ→ℝ)→(ℝ→ℝ)→ℝ","λ(g:ℝ→ℝ). λ(f:{f:ℝ→ℝ | (holds(((2:ℝ)∈domain(g))))∧(holds((g(2)∈domain(f))))}). (0:ℝ)"),
	Case("ParameterMaskMassMissingParameter","λ(a:ℝ).λ(f:ℝ→ℝ).massD(weightD(λ(x:ℝ).[x=1/a]·(f(x)),lebesgueD()))","ℝ→(ℝ→ℝ)→ℝ","λ(a:ℝ). λ(f:{f:ℝ→ℝ | (holds(a≠0))∧(holds((a⁻¹∈domain(f))))}). (0:ℝ)"),
	Case("ParameterMaskMassSelected","λ(a:ℝ).λ(p:ℝ→𝔹).λ(f:ℝ→ℝ).massD(weightD(λ(x:ℝ).[x=a∧p(x)]·(f(x)),lebesgueD()))","ℝ→(ℝ→𝔹)→(ℝ→ℝ)→ℝ","λ(a:ℝ). λ(p:ℝ→𝔹). λ(f:{f:ℝ→ℝ | (defined(a))∧(defined([p(a)]·f(a)))}). (0:ℝ)"),
	Case("ParameterMaskMassReverse","λ(a:ℝ).λ(p:ℝ→𝔹).λ(f:ℝ→ℝ).massD(weightD(λ(x:ℝ).[p(x)∧x=a]·(f(x)),lebesgueD()))","ℝ→(ℝ→𝔹)→(ℝ→ℝ)→ℝ","λ(a:ℝ). λ(p:ℝ→𝔹). λ(f:ℝ→ℝ). ∫dx ([p(x)∧x=a]·f(x))·λ[x]"),
	Case("ParameterMaskMassNonlinear","λ(a:ℝ).λ(f:ℝ→ℝ).massD(weightD(λ(x:ℝ).[x^2=a]·(f(x)),lebesgueD()))","ℝ→(ℝ→ℝ)→ℝ","λ(a:ℝ). λ(f:{f:ℝ→ℝ | a<0∨(defined(sqrt(a)))∧(holds((-sqrt(a)∈domain(f))))∧((defined(sqrt(a)))∧(holds((sqrt(a)∈domain(f)))))}). (0:ℝ)"),
	Case("ParameterMaskMassIrrationalNegative","λ(f:ℝ→ℝ).massD(weightD(λ(x:ℝ).[x=-sqrt(3)]·(f(x)),lebesgueD()))","(ℝ→ℝ)→ℝ","λ(f:{f:ℝ→ℝ | (-sqrt(3)∈domain(f))}). (0:ℝ)"),
	Case("ParameterMaskMassHole","λ(a:ℝ).massD(weightD(λ(x:ℝ).[x=a]·(1/x),lebesgueD()))","ℝ→ℝ","λ(a:{a:ℝ | a≠0}). (0:ℝ)"),
	Case("ParameterMaskMassGraph","λ(a:ℝ).λ(p:ℝ→𝔹).massD(pushforwardOnD(λ(x:ℝ).x=a∧p(x),λ(x:ℝ).λ(y:ℝ).x+y))","ℝ→(ℝ→𝔹)→ℝ","λ(a:ℝ). λ(p:{p:ℝ→𝔹 | (defined(a))∧(defined([p(a)]))}). (0:ℝ)"),
	Case("ParameterMaskMassSurface","λ(a:ℝ).λ(f:ℝ→ℝ).∫dx [x=a]·f(x)·λ[x]","ℝ→(ℝ→ℝ)→ℝ","λ(a:ℝ). λ(f:{f:ℝ→ℝ | (defined(a))∧(holds((a∈domain(f))))}). (0:ℝ)"),
	Case("ParameterMaskMassUnion","λ(a:ℝ).λ(f:ℝ→ℝ).massD(weightD(λ(x:ℝ).[x=0∨x=a]·(f(x)),lebesgueD()))","ℝ→(ℝ→ℝ)→ℝ","λ(a:ℝ). λ(f:{f:ℝ→ℝ | (((0:ℝ)∈domain(f)))∧((defined(a))∧(holds((a∈domain(f)))))}). (0:ℝ)"),
	Case("ParameterUnionMassZeroOrParameter","λ(a:ℝ).λ(f:ℝ→ℝ).massD(weightD(λ(x:ℝ).[x=0∨x=a]·(f(x)),lebesgueD()))","ℝ→(ℝ→ℝ)→ℝ","λ(a:ℝ). λ(f:{f:ℝ→ℝ | (((0:ℝ)∈domain(f)))∧((defined(a))∧(holds((a∈domain(f)))))}). (0:ℝ)"),
	Case("ParameterUnionMassBoth","λ(a:ℝ).λ(b:ℝ).λ(f:ℝ→ℝ).massD(weightD(λ(x:ℝ).[x=a∨x=b]·(f(x)),lebesgueD()))","ℝ→ℝ→(ℝ→ℝ)→ℝ","λ(a:ℝ). λ(b:ℝ). λ(f:{f:ℝ→ℝ | (defined(a))∧(holds((a∈domain(f))))∧((defined(b))∧(holds((b∈domain(f)))))}). (0:ℝ)"),
	Case("ParameterUnionMassIrrational","λ(f:ℝ→ℝ).massD(weightD(λ(x:ℝ).[x^2=2]·(f(x)),lebesgueD()))","(ℝ→ℝ)→ℝ","λ(f:{f:ℝ→ℝ | ((-sqrt(2)∈domain(f)))∧((sqrt(2)∈domain(f)))}). (0:ℝ)"),
	Case("ParameterUnionMassAlgebraicMixed","λ(a:ℝ).λ(f:ℝ→ℝ).massD(weightD(λ(x:ℝ).[x=a∨x^2=2]·(f(x)),lebesgueD()))","ℝ→(ℝ→ℝ)→ℝ","λ(a:ℝ). λ(f:{f:ℝ→ℝ | (defined(a))∧(holds((a∈domain(f))))∧(((-sqrt(2)∈domain(f)))∧((sqrt(2)∈domain(f))))}). (0:ℝ)"),
	Case("ParameterUnionMassFinitePolynomial","λ(a:ℝ).λ(f:ℝ→ℝ).massD(weightD(λ(x:ℝ).[(x+2)*(3*x-1)^2*(x^2+1)=0∨x=a]·(f(x)),lebesgueD()))","ℝ→(ℝ→ℝ)→ℝ","λ(a:ℝ). λ(f:{f:ℝ→ℝ | (((-2:ℝ)∈domain(f)))∧((((1/3:ℝ)∈domain(f)))∧((defined(a))∧(holds((a∈domain(f))))))}). (0:ℝ)"),
	Case("ParameterUnionMassNested","λ(a:ℝ).λ(p:ℝ→𝔹).λ(f:ℝ→ℝ).massD(weightD(λ(x:ℝ).[(x=a∧p(x))∨x=0]·(f(x)),lebesgueD()))","ℝ→(ℝ→𝔹)→(ℝ→ℝ)→ℝ","λ(a:ℝ). λ(p:ℝ→𝔹). λ(f:{f:ℝ→ℝ | (defined(a))∧(defined([(guard(defined(a),true))∧p(a)∨a=0]·f(a)))∧(defined([(guard(defined(-a=0∧p(0)),true))]·f(0)))}). (0:ℝ)"),
	Case("ParameterUnionMassTail","λ(a:ℝ).λ(p:ℝ→𝔹).λ(f:ℝ→ℝ).massD(weightD(λ(x:ℝ).[(x=a∨x=0)∧p(x)]·(f(x)),lebesgueD()))","ℝ→(ℝ→𝔹)→(ℝ→ℝ)→ℝ","λ(a:ℝ). λ(p:ℝ→𝔹). λ(f:{f:ℝ→ℝ | (defined(a))∧(defined([p(a)]·f(a)))∧(defined([p(0)]·f(0)))}). (0:ℝ)"),
	Case("ParameterUnionMassPartialParameter","λ(a:ℝ).λ(f:ℝ→ℝ).massD(weightD(λ(x:ℝ).[x=0∨x=1/a]·(f(x)),lebesgueD()))","ℝ→(ℝ→ℝ)→ℝ","λ(a:ℝ). λ(f:{f:ℝ→ℝ | (((0:ℝ)∈domain(f)))∧((holds(a≠0))∧(holds((a⁻¹∈domain(f)))))}). (0:ℝ)"),
	Case("ParameterUnionMassPartialCoefficient","λ(a:ℝ).massD(weightD(λ(x:ℝ).[x=0∨x=a]·(1/x),lebesgueD()))","ℝ→ℝ","λ(a:ℝ). undefined(ℝ)"),
	Case("ParameterUnionMassMissingLeft","massD(weightD(λ(x:ℝ).[x=undefined(ℝ)∨x=0]·(1),lebesgueD()))","ℝ","undefined(ℝ)"),
	Case("ParameterUnionMassMissingRight","massD(weightD(λ(x:ℝ).[x=0∨x=undefined(ℝ)]·(1),lebesgueD()))","ℝ","∫dx [(guard(x=0,true))]·λ[x]"),
	Case("ParameterUnionMassSame","λ(a:ℝ).λ(f:ℝ→ℝ).massD(weightD(λ(x:ℝ).[x=a∨x=a]·(f(x)),lebesgueD()))","ℝ→(ℝ→ℝ)→ℝ","λ(a:ℝ). λ(f:{f:ℝ→ℝ | (defined(a))∧(holds((a∈domain(f))))∧((defined(a))∧(holds((a∈domain(f)))))}). (0:ℝ)"),
	Case("ParameterUnionMassUnbounded","λ(a:ℝ).λ(f:ℝ→ℝ).massD(weightD(λ(x:ℝ).[x=a∨0<x]·(f(x)),lebesgueD()))","ℝ→(ℝ→ℝ)→ℝ","λ(a:ℝ). λ(f:ℝ→ℝ). ∫dx ([x=a∨0<x]·f(x))·λ[x]"),
	Case("ParameterUnionMassReverse","λ(a:ℝ).λ(p:ℝ→𝔹).λ(f:ℝ→ℝ).massD(weightD(λ(x:ℝ).[(p(x)∧x=a)∨x=0]·(f(x)),lebesgueD()))","ℝ→(ℝ→𝔹)→(ℝ→ℝ)→ℝ","λ(a:ℝ). λ(p:ℝ→𝔹). λ(f:ℝ→ℝ). ∫dx ([p(x)∧x=a∨x=0]·f(x))·λ[x]"),
	Case("ParameterUnionMassGraph","λ(a:ℝ).λ(p:ℝ→𝔹).massD(pushforwardOnD(λ(x:ℝ).(x=a∨x=2)∧p(x),λ(x:ℝ).λ(y:ℝ).x+y))","ℝ→(ℝ→𝔹)→ℝ","λ(a:ℝ). λ(p:{p:ℝ→𝔹 | (defined(a))∧(defined([p(a)]))∧(defined([p(2)]))}). (0:ℝ)"),
	Case("ParameterUnionMassSurface","λ(a:ℝ).λ(f:ℝ→ℝ).∫dx [x=a∨x=0]·f(x)·λ[x]","ℝ→(ℝ→ℝ)→ℝ","λ(a:ℝ). λ(f:{f:ℝ→ℝ | (defined(a))∧(holds((a∈domain(f))))∧(((0:ℝ)∈domain(f)))}). (0:ℝ)"),
	Case("MaskedMissingSumCritical","λ(y:ℝ).densityAtD(pushforwardOnD(λ(x:ℝ).x=0∨x=1,λ(x:ℝ).x^2*(x-1)+7),y)","ℝ→ℝ","λ(y:ℝ). [y=7]·(undefined(ℝ))"),
	Case("MaskedMissingSumTwoCritical","λ(y:ℝ).densityAtD(pushforwardOnD(λ(x:ℝ).x=0∨x=1,λ(x:ℝ).(3:ℝ)),y)","ℝ→ℝ","λ(y:ℝ). [y=3]·(undefined(ℝ))"),
	Case("MaskedMissingSumIdentical","λ(x:ℝ).[x=7]·undefined(ℝ)+[x=7]·(1)","ℝ→ℝ","λ(x:ℝ). [x=7]·(undefined(ℝ))"),
	Case("MaskedMissingSumCommuted","λ(x:ℝ).[x=7]·(2:ℝ)+[x=7]·undefined(ℝ)","ℝ→ℝ","λ(x:ℝ). [x=7]·(undefined(ℝ))"),
	Case("MaskedMissingSumSameMissing","λ(x:ℝ).[x=7]·undefined(ℝ)+[x=7]·(undefined(ℝ))","ℝ→ℝ","λ(x:ℝ). [x=7]·(undefined(ℝ))"),
	Case("MaskedMissingSumCast","λ(x:ℝ).[x=7]·undefined(ℝ)+toℝ([x=7]·(2:ℚ))","ℝ→ℝ","λ(x:ℝ). [x=7]·(undefined(ℝ))"),
	Case("MaskedMissingSumNestedPartial","λ(p:ℝ→𝔹).λ(x:ℝ).[x=1]·undefined(ℝ)+[x=1∧p(x)]·(1:ℝ)","(ℝ→𝔹)→ℝ→ℝ","λ(p:ℝ→𝔹). λ(x:ℝ). [x=1]·(undefined(ℝ))"),
	Case("MaskedMissingSumReversePartial","λ(p:ℝ→𝔹).λ(x:ℝ).[x=1]·undefined(ℝ)+[p(x)∧x=1]·(1:ℝ)","(ℝ→𝔹)→ℝ→ℝ","λ(p:ℝ→𝔹). λ(x:ℝ). [x=1]·(undefined(ℝ))+[p(x)∧x=1]"),
	Case("MaskedMissingSumOther","λ(x:ℝ).[x=1]·undefined(ℝ)+[x=2]·(1)","ℝ→ℝ","λ(x:ℝ). [x=1]·(undefined(ℝ))+[x=2]"),
	Case("MaskedMissingSumNegated","λ(x:ℝ).[x=1]·undefined(ℝ)+[x≠1]·(2)","ℝ→ℝ","λ(x:ℝ). [x=1]·(undefined(ℝ))+[x≠1]·2"),
	Case("MaskedMissingSumNatural","λ(x:ℝ).[x=7]·undefined(ℕ)+[x=7]·((2:ℕ))","ℝ→ℕ","λ(x:ℝ). [x=7]·(undefined(ℕ))"),
	Case("MaskedMissingSumComplex","λ(x:ℝ).[x=7]·undefined(ℂ)+[x=7]·((2:ℂ))","ℝ→ℂ","λ(x:ℝ). [x=7]·(undefined(ℂ))"),
	Case("MaskedMissingSumNotMissing","λ(f:ℝ→ℝ).λ(x:ℝ).[x=7]·f(x)+[x=7]","(ℝ→ℝ)→ℝ→ℝ","λ(f:ℝ→ℝ). λ(x:ℝ). [x=7]·f(x)+[x=7]"),
	Case("MaskedMissingSumOff","(λ(x:ℝ).[x=7]·undefined(ℝ)+[x=7])((0:ℝ))","ℝ","0"),
	Case("MaskedMissingSumHit","(λ(x:ℝ).[x=7]·undefined(ℝ)+[x=7])((7:ℝ))","ℝ","undefined(ℝ)"),
	Case("RetryCountdownFair","massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n=0 then δ((7:ℝ)) else addD(scaleD(1/2,f(n)),scaleD(1/2,f(n sub 1))))(2))","ℝ","1"),
	Case("RetryCountdownLarge","massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n=0 then δ((7:ℝ)) else addD(scaleD(1/2,f(n)),scaleD(1/2,f(n sub 1))))(1000))","ℝ","1"),
	Case("RetryCountdownSigned","massD(weightD(λ(x:ℝ).x,(μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n=0 then δ((7:ℝ)) else addD(scaleD(1/2,f(n)),scaleD(1/2,f(n sub 1))))(9)))","ℝ","7"),
	Case("RetryCountdownAttenuation","massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n=0 then δ((7:ℝ)) else addD(scaleD(1/2,f(n)),scaleD(1/4,f(n sub 1))))(3))","ℝ","1/8"),
	Case("RetryCountdownAmplification","massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n=0 then δ((7:ℝ)) else addD(scaleD(1/2,f(n)),scaleD(1,f(n sub 1))))(4))","ℝ","16"),
	Case("RetryCountdownZeroExit","massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n=0 then δ((7:ℝ)) else addD(scaleD(1/2,f(n)),scaleD(0,f(n sub 1))))(3))","ℝ","0"),
	Case("RetryCountdownZeroExitUndefined","massD(weightD(λ(x:ℝ).1/(x-7),(μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n=0 then δ((7:ℝ)) else addD(scaleD(1/2,f(n)),scaleD(0,f(n sub 1))))(3)))","ℝ","undefined(ℝ)"),
	Case("RetryCountdownTerminal","massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n=0 then δ((7:ℝ)) else addD(scaleD(1/2,f(n)),scaleD(0,f(n sub 1))))(0))","ℝ","1"),
	Case("RetryCountdownMissingSeed","massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n=0 then δ(undefined(ℝ)) else addD(scaleD(1/2,f(n)),scaleD(1/2,f(n sub 1))))(4))","ℝ","undefined(ℝ)"),
	Case("RetryCountdownReversed","massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n=0 then δ((7:ℝ)) else addD(scaleD(1/2,f(n sub 1)),scaleD(1/2,f(n))))(8))","ℝ","1"),
	Case("RetryCountdownElse","massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n≠0 then addD(scaleD(1/2,f(n)),scaleD(1/2,f(n sub 1))) else δ((7:ℝ)))(8))","ℝ","1"),
	Case("RetryCountdownNoRetry","massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n=0 then δ((7:ℝ)) else addD(scaleD(0,f(n)),scaleD(2,f(n sub 1))))(5))","ℝ","32"),
	Case("RetryCountdownMovingSeed","massD(weightD(λ(x:ℝ).x,(μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n=0 then δ(toℝ(n)+7) else addD(scaleD(1/2,f(n)),scaleD(1/2,f(n sub 1))))(4)))","ℝ","7"),
	Case("RetryCountdownMixture","massD(weightD(λ(x:ℝ).x,(μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n=0 then addD(δ((2:ℝ)),δ((5:ℝ))) else addD(scaleD(1/2,f(n)),scaleD(1/2,f(n sub 1))))(3)))","ℝ","7"),
	Case("RetryCountdownFunctionOutcome","massD((μ(f:ℕ→Distribution(ℝ→ℝ)).λ(n:ℕ).if n=0 then δ(λ(x:ℝ).x) else addD(scaleD(1/2,f(n)),scaleD(1/2,f(n sub 1))))(3))","ℝ","1"),
	Case("RetryCountdownDistributionOutcome","massD((μ(f:ℕ→Distribution(Distribution(ℝ))).λ(n:ℕ).if n=0 then δ(δ((3:ℝ))) else addD(scaleD(1/2,f(n)),scaleD(1/2,f(n sub 1))))(3))","ℝ","1"),
	Case("RetryCountdownCaptured","λ(a:ℝ).massD(weightD(λ(x:ℝ).x,(μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n=0 then δ(a) else addD(scaleD(1/2,f(n)),scaleD(1/2,f(n sub 1))))(4)))","ℝ→ℝ","λ(a:ℝ). a"),
	Case("RetryCountdownSymbolic","λ(n:ℕ).massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n=0 then δ((7:ℝ)) else addD(scaleD(1/2,f(n)),scaleD(1/2,f(n sub 1))))(n))","ℕ→ℝ","λ(n:ℕ). (1:ℝ)"),
	Case("RetryCountdownSymbolicWeighted","λ(n:ℕ).massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n=0 then δ((7:ℝ)) else addD(scaleD(1/2,f(n)),scaleD(1/4,f(n sub 1))))(n))","ℕ→ℝ","λ(n:ℕ). ((1/2)^n:ℝ)"),
	Case("RetryCountdownUncontracted","massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n=0 then δ((7:ℝ)) else addD(scaleD(1,f(n)),scaleD(1/2,f(n sub 1))))(2))","ℝ","∫dx ((μ(f:ℕ→Distribution(ℝ)). λ(n:ℕ). Λ(x:ℝ). if n=0 then δ(7)[x] else (scaleD((1:ℝ),f(n)))[x]+(scaleD((1/2:ℝ),f(n sub 1)))[x])(2))[x]"),
	Case("RetryCountdownNegative","massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n=0 then δ((7:ℝ)) else addD(scaleD(1/2,f(n)),scaleD(-1,f(n sub 1))))(2))","ℝ","∫dx ((μ(f:ℕ→Distribution(ℝ)). λ(n:ℕ). Λ(x:ℝ). if n=0 then δ(7)[x] else (scaleD((1/2:ℝ),f(n)))[x]+-((f(n sub 1))[x]))(2))[x]"),
	Case("RetryCountdownWrongStride","massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n=0 then δ((7:ℝ)) else addD(scaleD(1/2,f(n)),scaleD(1/2,f(n sub 2))))(3))","ℝ","undefined(ℝ)"),
	Case("RetryCountdownBareExit","massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n=0 then δ((7:ℝ)) else addD(scaleD(1/2,f(n)),f(n sub 1)))(3))","ℝ","8"),
	Case("RetryCountdownDensAtAtom","densityAtD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n=0 then δ((7:ℝ)) else addD(scaleD(1/2,f(n)),scaleD(1/2,f(n sub 1))))(5),7)","ℝ","undefined(ℝ)"),
	Case("RetryCountdownDensAway","densityAtD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n=0 then δ((7:ℝ)) else addD(scaleD(1/2,f(n)),scaleD(1/2,f(n sub 1))))(5),6)","ℝ","0"),
	Case("SelectedUnionMassTwo","λ(a:ℝ).λ(b:ℝ).λ(f:ℝ→ℝ).massD(weightD(λ(x:ℝ).[x=a∨x=b]·(f(x)),lebesgueD()))","ℝ→ℝ→(ℝ→ℝ)→ℝ","λ(a:ℝ). λ(b:ℝ). λ(f:{f:ℝ→ℝ | (defined(a))∧(holds((a∈domain(f))))∧((defined(b))∧(holds((b∈domain(f)))))}). (0:ℝ)"),
	Case("SelectedUnionMassThree","λ(a:ℝ).λ(b:ℝ).λ(f:ℝ→ℝ).massD(weightD(λ(x:ℝ).[x=a∨x=0∨x=b]·(f(x)),lebesgueD()))","ℝ→ℝ→(ℝ→ℝ)→ℝ","λ(a:ℝ). λ(b:ℝ). λ(f:{f:ℝ→ℝ | (defined(a))∧(holds((a∈domain(f))))∧((((0:ℝ)∈domain(f)))∧((defined(b))∧(holds((b∈domain(f))))))}). (0:ℝ)"),
	Case("SelectedUnionMassAlgebraic","λ(a:ℝ).λ(f:ℝ→ℝ).massD(weightD(λ(x:ℝ).[x=a∨x^2=3]·(f(x)),lebesgueD()))","ℝ→(ℝ→ℝ)→ℝ","λ(a:ℝ). λ(f:{f:ℝ→ℝ | (defined(a))∧(holds((a∈domain(f))))∧(((-sqrt(3)∈domain(f)))∧((sqrt(3)∈domain(f))))}). (0:ℝ)"),
	Case("SelectedUnionMassDouble","λ(a:ℝ).λ(f:ℝ→ℝ).massD(weightD(λ(x:ℝ).[x=a∨x=a]·(f(x)),lebesgueD()))","ℝ→(ℝ→ℝ)→ℝ","λ(a:ℝ). λ(f:{f:ℝ→ℝ | (defined(a))∧(holds((a∈domain(f))))∧((defined(a))∧(holds((a∈domain(f)))))}). (0:ℝ)"),
	Case("SelectedUnionMassSinglePolynomial","λ(a:ℝ).λ(f:ℝ→ℝ).massD(weightD(λ(x:ℝ).[x=a∨(x^2-1)*(x+5)^2=0]·(f(x)),lebesgueD()))","ℝ→(ℝ→ℝ)→ℝ","λ(a:ℝ). λ(f:{f:ℝ→ℝ | (defined(a))∧(holds((a∈domain(f))))∧((((-1:ℝ)∈domain(f)))∧((((1:ℝ)∈domain(f)))∧(((-5:ℝ)∈domain(f)))))}). (0:ℝ)"),
	Case("SelectedUnionMassConstantZero","λ(a:ℝ).massD(weightD(λ(x:ℝ).[x=a∨x=0]·(0),lebesgueD()))","ℝ→ℝ","λ(a:ℝ). (0:ℝ)"),
	Case("SelectedUnionMassTail","λ(a:ℝ).λ(p:ℝ→𝔹).λ(f:ℝ→ℝ).massD(weightD(λ(x:ℝ).[(x=a∨x=2)∧p(x)]·(f(x)),lebesgueD()))","ℝ→(ℝ→𝔹)→(ℝ→ℝ)→ℝ","λ(a:ℝ). λ(p:ℝ→𝔹). λ(f:{f:ℝ→ℝ | (defined(a))∧(defined([p(a)]·f(a)))∧(defined([p(2)]·f(2)))}). (0:ℝ)"),
	Case("SelectedUnionMassTwoTails","λ(a:ℝ).λ(p:ℝ→𝔹).λ(f:ℝ→ℝ).massD(weightD(λ(x:ℝ).[(x=a∨x=2)∧p(x)∧p(-x)]·(f(x)),lebesgueD()))","ℝ→(ℝ→𝔹)→(ℝ→ℝ)→ℝ","λ(a:ℝ). λ(p:ℝ→𝔹). λ(f:{f:ℝ→ℝ | (defined(a))∧(defined([p(a)∧p(-a)]·f(a)))∧(defined([p(2)∧p(-2)]·f(2)))}). (0:ℝ)"),
	Case("SelectedUnionMassMissing","λ(a:ℝ).λ(f:ℝ→ℝ).massD(weightD(λ(x:ℝ).[x=1/a∨x=-1]·(f(x)),lebesgueD()))","ℝ→(ℝ→ℝ)→ℝ","λ(a:ℝ). λ(f:{f:ℝ→ℝ | (holds(a≠0))∧(holds((a⁻¹∈domain(f))))∧(((-1:ℝ)∈domain(f)))}). (0:ℝ)"),
	Case("SelectedUnionMassTwoFunctions","λ(g:ℝ→ℝ).λ(f:ℝ→ℝ).massD(weightD(λ(x:ℝ).[x=g(2)∨x=g(3)]·(f(x)),lebesgueD()))","(ℝ→ℝ)→(ℝ→ℝ)→ℝ","λ(g:ℝ→ℝ). λ(f:{f:ℝ→ℝ | (holds(((2:ℝ)∈domain(g))))∧(holds((g(2)∈domain(f))))∧((holds(((3:ℝ)∈domain(g))))∧(holds((g(3)∈domain(f)))))}). (0:ℝ)"),
	Case("SelectedUnionMassInterior","λ(a:ℝ).λ(p:ℝ→𝔹).λ(f:ℝ→ℝ).massD(weightD(λ(x:ℝ).[(x=a∧p(x))∨x=2]·(f(x)),lebesgueD()))","ℝ→(ℝ→𝔹)→(ℝ→ℝ)→ℝ","λ(a:ℝ). λ(p:ℝ→𝔹). λ(f:{f:ℝ→ℝ | (defined(a))∧(defined([(guard(defined(a),true))∧p(a)∨a=2]·f(a)))∧(defined([(guard(defined(-a=-2∧p(2)),true))]·f(2)))}). (0:ℝ)"),
	Case("SelectedUnionMassOtherFirst","λ(a:ℝ).λ(p:ℝ→𝔹).λ(f:ℝ→ℝ).massD(weightD(λ(x:ℝ).[p(x)∧(x=a∨x=2)]·(f(x)),lebesgueD()))","ℝ→(ℝ→𝔹)→(ℝ→ℝ)→ℝ","λ(a:ℝ). λ(p:ℝ→𝔹). λ(f:ℝ→ℝ). ∫dx ([p(x)∧(x=a∨x=2)]·f(x))·λ[x]"),
	Case("SelectedUnionMassOpen","λ(a:ℝ).λ(f:ℝ→ℝ).massD(weightD(λ(x:ℝ).[x=a∨x<2]·(f(x)),lebesgueD()))","ℝ→(ℝ→ℝ)→ℝ","λ(a:ℝ). λ(f:ℝ→ℝ). ∫dx ([x=a∨x<2]·f(x))·λ[x]"),
	Case("QuadraticMaskMassSymbolic","λ(a:ℝ).λ(f:ℝ→ℝ).massD(weightD(λ(x:ℝ).[x^2=a]·(f(x)),lebesgueD()))","ℝ→(ℝ→ℝ)→ℝ","λ(a:ℝ). λ(f:{f:ℝ→ℝ | a<0∨(defined(sqrt(a)))∧(holds((-sqrt(a)∈domain(f))))∧((defined(sqrt(a)))∧(holds((sqrt(a)∈domain(f)))))}). (0:ℝ)"),
	Case("QuadraticMaskMassMovingCentre","λ(a:ℝ).λ(b:ℝ).λ(f:ℝ→ℝ).massD(weightD(λ(x:ℝ).[x^2+a*x=b]·(f(x)),lebesgueD()))","ℝ→ℝ→(ℝ→ℝ)→ℝ","λ(a:ℝ). λ(b:ℝ). λ(f:{f:ℝ→ℝ | a·a·(1/4)+b<0∨(holds((defined(a))∧(defined(sqrt(a·a·(1/4)+b)))))∧(holds((-a·(1/2)-sqrt(a·a·(1/4)+b)∈domain(f))))∧((holds((defined(a))∧(defined(sqrt(a·a·(1/4)+b)))))∧(holds((-a·(1/2)+sqrt(a·a·(1/4)+b)∈domain(f)))))}). (0:ℝ)"),
	Case("QuadraticMaskMassTranslated","λ(a:ℝ).λ(f:ℝ→ℝ).massD(weightD(λ(x:ℝ).[(2*x-3)^2=a]·(f(x)),lebesgueD()))","ℝ→(ℝ→ℝ)→ℝ","λ(a:ℝ). λ(f:{f:ℝ→ℝ | -(-a+9)·(1/4)+9/4<0∨(defined(sqrt(-(-a+9)·(1/4)+9/4)))∧(holds((-sqrt(-(-a+9)·(1/4)+9/4)+3/2∈domain(f))))∧((defined(sqrt(-(-a+9)·(1/4)+9/4)))∧(holds((sqrt(-(-a+9)·(1/4)+9/4)+3/2∈domain(f)))))}). (0:ℝ)"),
	Case("QuadraticMaskMassConcave","λ(a:ℝ).λ(f:ℝ→ℝ).massD(weightD(λ(x:ℝ).[-x^2+2*x=a]·(f(x)),lebesgueD()))","ℝ→(ℝ→ℝ)→ℝ","λ(a:ℝ). λ(f:{f:ℝ→ℝ | -a+1<0∨(defined(sqrt(-a+1)))∧(holds((-sqrt(-a+1)+1∈domain(f))))∧((defined(sqrt(-a+1)))∧(holds((sqrt(-a+1)+1∈domain(f)))))}). (0:ℝ)"),
	Case("QuadraticMaskMassPartialInput","λ(g:ℝ→ℝ).λ(f:ℝ→ℝ).massD(weightD(λ(x:ℝ).[x^2=g(2)]·(f(x)),lebesgueD()))","(ℝ→ℝ)→(ℝ→ℝ)→ℝ","λ(g:ℝ→ℝ). λ(f:{f:ℝ→ℝ | g(2)<0∨(defined(sqrt(g(2))))∧(holds((-sqrt(g(2))∈domain(f))))∧((defined(sqrt(g(2))))∧(holds((sqrt(g(2))∈domain(f)))))}). (0:ℝ)"),
	Case("QuadraticMaskMassShifted","λ(a:ℝ).λ(b:ℝ).λ(f:ℝ→ℝ).massD(weightD(λ(x:ℝ).[(x-a)^2=b]·(f(x)),lebesgueD()))","ℝ→ℝ→(ℝ→ℝ)→ℝ","λ(a:ℝ). λ(b:ℝ). λ(f:{f:ℝ→ℝ | (-a-a)·(-a-a)·(1/4)-(a·a-b)<0∨(holds((defined(a))∧(defined(a))∧(defined(sqrt((-a-a)·(-a-a)·(1/4)-(a·a-b))))))∧(holds((-(-a-a)·(1/2)-sqrt((-a-a)·(-a-a)·(1/4)-(a·a-b))∈domain(f))))∧((holds((defined(a))∧(defined(a))∧(defined(sqrt((-a-a)·(-a-a)·(1/4)-(a·a-b))))))∧(holds((-(-a-a)·(1/2)+sqrt((-a-a)·(-a-a)·(1/4)-(a·a-b))∈domain(f)))))}). (0:ℝ)"),
	Case("QuadraticMaskMassNegativeBranch","massD(weightD(λ(x:ℝ).[x^2=-1]·(undefined(ℝ)),lebesgueD()))","ℝ","0"),
	Case("QuadraticMaskMassPositiveHole","massD(weightD(λ(x:ℝ).[x^2=2]·(1/(x^2-2)),lebesgueD()))","ℝ","∫dx (guard(x≠-sqrt(2)∧x≠sqrt(2),[x=-sqrt(2)∨x=sqrt(2)]·0⁻¹))·λ[x]"),
	Case("QuadraticMaskMassVertexHole","massD(weightD(λ(x:ℝ).[x^2=0]·(1/x),lebesgueD()))","ℝ","undefined(ℝ)"),
	Case("QuadraticMaskMassParameterizedHole","λ(a:ℝ).massD(weightD(λ(x:ℝ).[x^2=a]·(1/x),lebesgueD()))","ℝ→ℝ","λ(a:{a:ℝ | a≠0}). (0:ℝ)"),
	Case("QuadraticMaskMassSelected","λ(a:ℝ).λ(p:ℝ→𝔹).λ(f:ℝ→ℝ).massD(weightD(λ(x:ℝ).[x^2=a∧p(x)]·(f(x)),lebesgueD()))","ℝ→(ℝ→𝔹)→(ℝ→ℝ)→ℝ","λ(a:ℝ). λ(p:ℝ→𝔹). λ(f:{f:ℝ→ℝ | a<0∨(defined(sqrt(a)))∧(defined([p(-sqrt(a))]·f(-sqrt(a))))∧((defined(sqrt(a)))∧(defined([p(sqrt(a))]·f(sqrt(a)))))}). (0:ℝ)"),
	Case("QuadraticMaskMassReverse","λ(a:ℝ).λ(p:ℝ→𝔹).λ(f:ℝ→ℝ).massD(weightD(λ(x:ℝ).[p(x)∧x^2=a]·(f(x)),lebesgueD()))","ℝ→(ℝ→𝔹)→(ℝ→ℝ)→ℝ","λ(a:ℝ). λ(p:ℝ→𝔹). λ(f:ℝ→ℝ). ∫dx ([p(x)∧x^2=a]·f(x))·λ[x]"),
	Case("QuadraticMaskMassLeading","λ(a:ℝ).λ(b:ℝ).λ(f:ℝ→ℝ).massD(weightD(λ(x:ℝ).[a*x^2=b]·(f(x)),lebesgueD()))","ℝ→ℝ→(ℝ→ℝ)→ℝ","λ(a:ℝ). λ(b:ℝ). λ(f:ℝ→ℝ). ∫dx ([a·x^2=b]·f(x))·λ[x]"),
	Case("QuadraticMaskMassCubic","λ(a:ℝ).λ(f:ℝ→ℝ).massD(weightD(λ(x:ℝ).[x^3=a]·(f(x)),lebesgueD()))","ℝ→(ℝ→ℝ)→ℝ","λ(a:ℝ). λ(f:ℝ→ℝ). ∫dx ([x^3=a]·f(x))·λ[x]"),
	Case("QuadraticMaskMassStrict","λ(a:ℝ).massD(weightD(λ(x:ℝ).[x^2=1/a]·(1),lebesgueD()))","ℝ→ℝ","λ(a:{a:ℝ | (guard(a≠0,a<0))∨0<a}). (0:ℝ)"),
	Case("QuadraticMaskMassCoefficientHole","λ(a:ℝ).λ(b:ℝ).λ(f:ℝ→ℝ).massD(weightD(λ(x:ℝ).[x^2+x/a=b]·(f(x)),lebesgueD()))","ℝ→ℝ→(ℝ→ℝ)→ℝ","λ(a:ℝ). λ(b:ℝ). λ(f:{f:ℝ→ℝ | b+a⁻¹·a⁻¹·(1/4)<0∨(holds((holds(a≠0))∧(defined(sqrt(b+a⁻¹·a⁻¹·(1/4))))))∧(holds((-sqrt(b+a⁻¹·a⁻¹·(1/4))-a⁻¹·(1/2)∈domain(f))))∧((holds((holds(a≠0))∧(defined(sqrt(b+a⁻¹·a⁻¹·(1/4))))))∧(holds((sqrt(b+a⁻¹·a⁻¹·(1/4))-a⁻¹·(1/2)∈domain(f)))))}). (0:ℝ)"),
	Case("QuadraticMaskMassSurface","λ(a:ℝ).λ(f:ℝ→ℝ).∫dx [x²=a]·f(x)·λ[x]","ℝ→(ℝ→ℝ)→ℝ","λ(a:ℝ). λ(f:{f:ℝ→ℝ | a<0∨(defined(sqrt(a)))∧(holds((-sqrt(a)∈domain(f))))∧((defined(sqrt(a)))∧(holds((sqrt(a)∈domain(f)))))}). (0:ℝ)"),
	Case("RetryCountdownObserverSymbolic","λ(n:ℕ).massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n=0 then δ((7:ℝ)) else addD(scaleD(1/2,f(n)),scaleD(1/4,f(n sub 1))))(n))","ℕ→ℝ","λ(n:ℕ). ((1/2)^n:ℝ)"),
	Case("RetryCountdownObserverSigned","λ(n:ℕ).massD(weightD(λ(x:ℝ).-x,(μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n=0 then δ((7:ℝ)) else addD(scaleD(1/2,f(n)),scaleD(1/4,f(n sub 1))))(n)))","ℕ→ℝ","λ(n:ℕ). (-7·(1/2)^n:ℝ)"),
	Case("RetryCountdownObserverAmplification","λ(n:ℕ).massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n=0 then δ((7:ℝ)) else addD(scaleD(1/2,f(n)),scaleD(1,f(n sub 1))))(n))","ℕ→ℝ","λ(n:ℕ). (2^n:ℝ)"),
	Case("RetryCountdownObserverPartialTest","λ(g:ℝ→ℝ).λ(n:ℕ).massD(weightD(λ(x:ℝ).g(x),(μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n=0 then δ((7:ℝ)) else addD(scaleD(1/2,f(n)),scaleD(1/4,f(n sub 1))))(n)))","(ℝ→ℝ)→ℕ→ℝ","λ(g:ℝ→ℝ). λ(n:ℕ). g(7)·(1/2)^n"),
	Case("RetryCountdownObserverBind","λ(n:ℕ).massD(bindD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n=0 then δ((7:ℝ)) else addD(scaleD(1/2,f(n)),scaleD(1/4,f(n sub 1))))(n),λ(x:ℝ).scaleD(x,δ(x))))","ℕ→ℝ","λ(n:ℕ). (7·(1/2)^n:ℝ)"),
	Case("RetryCountdownObserverZeroExit","λ(n:ℕ).massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n=0 then δ((7:ℝ)) else addD(scaleD(1/2,f(n)),scaleD(0,f(n sub 1))))(n))","ℕ→ℝ","λ(n:ℕ). [n=0]"),
	Case("RetryCountdownObserverZeroWeightHole","massD(weightD(λ(x:ℝ).1/(x-7),(μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n=0 then δ((7:ℝ)) else addD(scaleD(1/2,f(n)),scaleD(0,f(n sub 1))))(4)))","ℝ","undefined(ℝ)"),
	Case("RetryCountdownObserverZeroStateHole","massD(weightD(λ(x:ℝ).1/(x-7),(μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n=0 then δ((7:ℝ)) else addD(scaleD(1/2,f(n)),scaleD(1/4,f(n sub 1))))(0)))","ℝ","0⁻¹"),
	Case("RetryCountdownObserverMissingSeed","λ(n:ℕ).massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n=0 then δ(undefined(ℝ)) else addD(scaleD(1/2,f(n)),scaleD(1/4,f(n sub 1))))(n))","ℕ→ℝ","λ(n:ℕ). undefined(ℝ)"),
	Case("RetryCountdownObserverMissingIndex","massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n=0 then δ((7:ℝ)) else addD(scaleD(1/2,f(n)),scaleD(1/4,f(n sub 1))))(undefined(ℕ)))","ℝ","undefined(ℝ)"),
	Case("RetryCountdownObserverMissingFunction","λ(n:ℕ).massD(weightD(undefined(ℝ→ℝ),(μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n=0 then δ((7:ℝ)) else addD(scaleD(1/2,f(n)),scaleD(1/4,f(n sub 1))))(n)))","ℕ→ℝ","λ(n:ℕ). undefined(ℝ)"),
	Case("RetryCountdownObserverVarying","λ(n:ℕ).massD(weightD(λ(x:ℝ).x,(μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n=0 then δ(toℝ(n)+3) else addD(scaleD(1/2,f(n)),scaleD(1/4,f(n sub 1))))(n)))","ℕ→ℝ","λ(n:ℕ). (3·(1/2)^n:ℝ)"),
	Case("RetryCountdownObserverCaptured","λ(a:ℝ).λ(n:ℕ).massD(weightD(λ(x:ℝ).x,(μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n=0 then δ(a) else addD(scaleD(1/2,f(n)),scaleD(1/4,f(n sub 1))))(n)))","ℝ→ℕ→ℝ","λ(a:ℝ). λ(n:ℕ). a·(1/2)^n"),
	Case("RetryCountdownObserverReverse","λ(n:ℕ).massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n=0 then δ((7:ℝ)) else addD(scaleD(1/4,f(n sub 1)),scaleD(1/2,f(n))))(n))","ℕ→ℝ","λ(n:ℕ). ((1/2)^n:ℝ)"),
	Case("RetryCountdownObserverUnbounded","λ(n:ℕ).massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n=0 then δ((7:ℝ)) else addD(scaleD(1,f(n)),scaleD(1/4,f(n sub 1))))(n))","ℕ→ℝ","λ(n:ℕ). ∫dx ((μ(f:ℕ→Distribution(ℝ)). λ(n1:ℕ). Λ(x:ℝ). if n1=0 then δ(7)[x] else (scaleD((1:ℝ),f(n1)))[x]+(scaleD((1/4:ℝ),f(n1 sub 1)))[x])(n))[x]"),
	Case("BareExitCountdownThree","massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n=0 then δ((7:ℝ)) else addD(scaleD(1/2,f(n)),f(n sub 1)))(3))","ℝ","8"),
	Case("BareExitCountdownSymbolic","λ(n:ℕ).massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n=0 then δ((7:ℝ)) else addD(scaleD(1/2,f(n)),f(n sub 1)))(n))","ℕ→ℝ","λ(n:ℕ). (2^n:ℝ)"),
	Case("BareExitCountdownReverse","massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n=0 then δ((7:ℝ)) else addD(f(n sub 1),scaleD(1/2,f(n))))(3))","ℝ","8"),
	Case("BareExitCountdownElse","massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n≠0 then addD(scaleD(1/2,f(n)),f(n sub 1)) else δ((7:ℝ)))(3))","ℝ","8"),
	Case("BareExitCountdownSigned","massD(weightD(λ(x:ℝ).-x,(μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n=0 then δ((7:ℝ)) else addD(scaleD(1/2,f(n)),f(n sub 1)))(3)))","ℝ","-56"),
	Case("BareExitCountdownSlow","massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n=0 then δ((7:ℝ)) else addD(scaleD(3/4,f(n)),f(n sub 1)))(2))","ℝ","16"),
	Case("BareExitCountdownIdentity","massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n=0 then δ((7:ℝ)) else addD(scaleD(0,f(n)),f(n sub 1)))(4))","ℝ","1"),
	Case("BareExitCountdownMissing","massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n=0 then δ(undefined(ℝ)) else addD(scaleD(1/2,f(n)),f(n sub 1)))(4))","ℝ","undefined(ℝ)"),
	Case("BareExitCountdownVisited","massD(weightD(λ(x:ℝ).1/(x-7),(μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n=0 then scaleD(0,δ((7:ℝ))) else addD(scaleD(1/2,f(n)),f(n sub 1)))(2)))","ℝ","undefined(ℝ)"),
	Case("BareExitCountdownAt","densityAtD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n=0 then δ((7:ℝ)) else addD(scaleD(1/2,f(n)),f(n sub 1)))(3),7)","ℝ","undefined(ℝ)"),
	Case("BareExitCountdownOff","densityAtD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n=0 then δ((7:ℝ)) else addD(scaleD(1/2,f(n)),f(n sub 1)))(3),8)","ℝ","0"),
	Case("BareExitCountdownBothBare","massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n=0 then δ((7:ℝ)) else addD(f(n),f(n sub 1)))(3))","ℝ","∫dx ((μ(f:ℕ→Distribution(ℝ)). λ(n:ℕ). Λ(x:ℝ). if n=0 then δ(7)[x] else (f(n))[x]+(f(n sub 1))[x])(3))[x]"),
	Case("BareExitCountdownNegative","massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n=0 then δ((7:ℝ)) else addD(scaleD(-1/2,f(n)),f(n sub 1)))(3))","ℝ","∫dx ((μ(f:ℕ→Distribution(ℝ)). λ(n:ℕ). Λ(x:ℝ). if n=0 then δ(7)[x] else (scaleD((-1/2:ℝ),f(n)))[x]+(f(n sub 1))[x])(3))[x]"),
	Case("BareExitCountdownStride","massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n=0 then δ((7:ℝ)) else addD(scaleD(1/2,f(n)),f(n sub 2)))(3))","ℝ","undefined(ℝ)"),
	Case("StrideRetryCountdownEven","massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n=0 then δ((7:ℝ)) else addD(scaleD(1/2,f(n)),scaleD(1/2,f(n sub 2))))(4))","ℝ","1"),
	Case("StrideRetryCountdownOdd","massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n=0 then δ((7:ℝ)) else addD(scaleD(1/2,f(n)),scaleD(1/2,f(n sub 2))))(5))","ℝ","undefined(ℝ)"),
	Case("StrideRetryCountdownZero","massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n=0 then δ((7:ℝ)) else addD(scaleD(1/2,f(n)),scaleD(1/2,f(n sub 2))))(0))","ℝ","1"),
	Case("StrideRetryCountdownFirstGap","massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n=0 then δ((7:ℝ)) else addD(scaleD(1/2,f(n)),scaleD(1/2,f(n sub 5))))(3))","ℝ","undefined(ℝ)"),
	Case("StrideRetryCountdownLateGap","massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n=0 then δ((7:ℝ)) else addD(scaleD(1/2,f(n)),scaleD(1/2,f(n sub 5))))(37))","ℝ","undefined(ℝ)"),
	Case("StrideRetryCountdownAttenuated","massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n=0 then δ((7:ℝ)) else addD(scaleD(1/2,f(n)),scaleD(1/4,f(n sub 2))))(8))","ℝ","1/16"),
	Case("StrideRetryCountdownBare","massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n=0 then δ((7:ℝ)) else addD(scaleD(1/2,f(n)),f(n sub 2)))(6))","ℝ","8"),
	Case("StrideRetryCountdownZeroExitGap","massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n=0 then δ((7:ℝ)) else addD(scaleD(1/2,f(n)),scaleD(0,f(n sub 2))))(5))","ℝ","undefined(ℝ)"),
	Case("StrideRetryCountdownZeroExitHit","massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n=0 then δ((7:ℝ)) else addD(scaleD(1/2,f(n)),scaleD(0,f(n sub 2))))(6))","ℝ","0"),
	Case("StrideRetryCountdownSigned","massD(weightD(λ(x:ℝ).-x,(μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n=0 then δ((7:ℝ)) else addD(scaleD(1/2,f(n)),scaleD(1/4,f(n sub 3))))(12)))","ℝ","-7/16"),
	Case("StrideRetryCountdownReversed","massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n=0 then δ((7:ℝ)) else addD(scaleD(1/2,f(n sub 3)),scaleD(1/2,f(n))))(6))","ℝ","1"),
	Case("StrideRetryCountdownElse","massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n≠0 then addD(scaleD(1/2,f(n)),scaleD(1/2,f(n sub 3))) else δ((7:ℝ)))(4))","ℝ","undefined(ℝ)"),
	Case("StrideRetryCountdownVaryingSeed","massD(weightD(λ(x:ℝ).x,(μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n=0 then δ(toℝ(n)+3) else addD(scaleD(1/2,f(n)),scaleD(1/2,f(n sub 2))))(4)))","ℝ","3"),
	Case("StrideRetryCountdownAt","densityAtD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n=0 then δ((7:ℝ)) else addD(scaleD(1/2,f(n)),scaleD(1/2,f(n sub 2))))(6),7)","ℝ","undefined(ℝ)"),
	Case("StrideRetryCountdownAway","densityAtD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n=0 then δ((7:ℝ)) else addD(scaleD(1/2,f(n)),scaleD(1/2,f(n sub 2))))(6),5)","ℝ","0"),
	Case("StrideRetryCountdownSymbolic","λ(n:ℕ).massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n=0 then δ((7:ℝ)) else addD(scaleD(1/2,f(n)),scaleD(1/2,f(n sub 2))))(n))","ℕ→ℝ","λ(n:{n:ℕ | n≤2·divN(n,2)}). [¬((guard(n≤2·divN(n,2),divN(n,2)))=0)]·abs((1:ℝ)^(guard(n≤2·divN(n,2),divN(n,2))))+[(guard(n≤2·divN(n,2),divN(n,2)))=0]"),
	Case("StrideRetryCountdownCaptured","λ(a:ℝ).massD(weightD(λ(x:ℝ).x,(μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n=0 then δ(a) else addD(scaleD(1/2,f(n)),scaleD(1/2,f(n sub 2))))(4)))","ℝ→ℝ","λ(a:ℝ). a"),
	Case("StrideRetryCountdownDivergentGap","massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n=0 then δ((7:ℝ)) else addD(scaleD(1,f(n)),scaleD(1/2,f(n sub 2))))(3))","ℝ","undefined(ℝ)"),
	Case("StrideRetryCountdownMissingRateGap","massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n=0 then δ((7:ℝ)) else addD(scaleD(undefined(ℝ),f(n)),scaleD(1/2,f(n sub 2))))(3))","ℝ","undefined(ℝ)"),
	Case("StrideRetryCountdownNoChange","massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n=0 then δ((7:ℝ)) else addD(scaleD(1/2,f(n)),scaleD(1/2,f(n sub 1))))(3))","ℝ","1"),
	Case("StrideRetryCountdownOtherBase","massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n=1 then δ((7:ℝ)) else addD(scaleD(1/2,f(n)),scaleD(1/2,f(n sub 2))))(4))","ℝ","∫dx ((μ(f:ℕ→Distribution(ℝ)). λ(n:ℕ). Λ(x:ℝ). if n=1 then δ(7)[x] else (scaleD((1/2:ℝ),f(n)))[x]+(scaleD((1/2:ℝ),f(n sub 2)))[x])(4))[x]"),
	Case("ThresholdCountdownLe","massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n≤1 then δ((7:ℝ)) else addD(scaleD(1/2,f(n)),scaleD(1/4,f(n sub 1))))(4))","ℝ","1/8"),
	Case("ThresholdCountdownLt","massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n<3 then δ((7:ℝ)) else addD(scaleD(1/2,f(n)),scaleD(1/4,f(n sub 1))))(6))","ℝ","1/16"),
	Case("ThresholdCountdownLtOne","massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n<1 then δ((7:ℝ)) else addD(scaleD(1/2,f(n)),scaleD(1/4,f(n sub 1))))(4))","ℝ","1/16"),
	Case("ThresholdCountdownGt","massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if 2<n then addD(scaleD(1/2,f(n)),scaleD(1/4,f(n sub 1))) else δ((7:ℝ)))(6))","ℝ","1/16"),
	Case("ThresholdCountdownGe","massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if 3≤n then addD(scaleD(1/4,f(n sub 1)),scaleD(1/2,f(n))) else δ((7:ℝ)))(6))","ℝ","1/16"),
	Case("ThresholdCountdownPositive","massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if 0<n then addD(scaleD(1/2,f(n)),scaleD(1/4,f(n sub 1))) else δ((7:ℝ)))(2))","ℝ","1/4"),
	Case("ThresholdCountdownBelow","massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n≤5 then δ((7:ℝ)) else addD(scaleD(1/2,f(n)),scaleD(1/4,f(n sub 1))))(3))","ℝ","1"),
	Case("ThresholdCountdownAt","massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n≤5 then δ((7:ℝ)) else addD(scaleD(1/2,f(n)),scaleD(1/4,f(n sub 1))))(5))","ℝ","1"),
	Case("ThresholdCountdownMean","massD(weightD(λ(x:ℝ).x,(μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n≤2 then δ((n:ℝ)) else addD(scaleD(1/2,f(n)),scaleD(1/2,f(n sub 1))))(7)))","ℝ","2"),
	Case("ThresholdCountdownLowMean","massD(weightD(λ(x:ℝ).x,(μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n≤2 then δ((n:ℝ)) else addD(scaleD(1/2,f(n)),scaleD(1/2,f(n sub 1))))(1)))","ℝ","1"),
	Case("ThresholdCountdownCaptured","λ(a:ℝ).massD(weightD(λ(x:ℝ).x,(μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n≤2 then δ(a+(n:ℝ)) else addD(scaleD(1/2,f(n)),scaleD(1/2,f(n sub 1))))(7)))","ℝ→ℝ","λ(a:ℝ). a+2"),
	Case("ThresholdCountdownBare","massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n≤1 then δ((7:ℝ)) else addD(scaleD(1/2,f(n)),f(n sub 1)))(4))","ℝ","8"),
	Case("ThresholdCountdownDensAtom","densityAtD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n≤1 then δ((7:ℝ)) else addD(scaleD(1/2,f(n)),scaleD(1/2,f(n sub 1))))(5),7)","ℝ","undefined(ℝ)"),
	Case("ThresholdCountdownDensAway","densityAtD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n≤1 then δ((7:ℝ)) else addD(scaleD(1/2,f(n)),scaleD(1/2,f(n sub 1))))(5),6)","ℝ","0"),
	Case("ThresholdCountdownSymbolic","λ(m:ℕ).massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n≤1 then δ((7:ℝ)) else addD(scaleD(1/2,f(n)),scaleD(1/2,f(n sub 1))))(m))","ℕ→ℝ","λ(m:ℕ). [2≤m]·(guard(m≠0,[m≤1]+[2≤m]))+[m≤1]"),
	Case("ThresholdCountdownShifted","λ(m:ℕ).massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n≤1 then δ((7:ℝ)) else addD(scaleD(1/2,f(n)),scaleD(1/4,f(n sub 1))))(m+2))","ℕ→ℝ","λ(m:{m:ℕ | 0≤(1/2)^(m+2 sub 1)}). ((1/2)^(m+2 sub 1):ℝ)"),
	Case("ThresholdCountdownMissingSeed","massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n≤1 then δ(undefined(ℝ)) else addD(scaleD(1/2,f(n)),scaleD(1/2,f(n sub 1))))(4))","ℝ","undefined(ℝ)"),
	Case("ThresholdCountdownPartialSeed","massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n≤1 then guard(n≠0,δ((7:ℝ))) else addD(scaleD(1/2,f(n)),scaleD(1/4,f(n sub 1))))(4))","ℝ","∫dx ((μ(f:ℕ→Distribution(ℝ)). λ(n:ℕ). Λ(x:ℝ). if n=0 then (guard((n+1)≠0,δ((7:ℝ))))[x] else (scaleD((1/2:ℝ),f(n)))[x]+(scaleD((1/4:ℝ),f(n sub 1)))[x])(3))[x]"),
	Case("ThresholdCountdownPartialSeedLow","massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n≤1 then guard(n≠0,δ((7:ℝ))) else addD(scaleD(1/2,f(n)),scaleD(1/4,f(n sub 1))))(0))","ℝ","undefined(ℝ)"),
	Case("ThresholdCountdownMissingInput","massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n≤1 then δ((7:ℝ)) else addD(scaleD(1/2,f(n)),scaleD(1/4,f(n sub 1))))(undefined(ℕ)))","ℝ","undefined(ℝ)"),
	Case("ThresholdCountdownUncontracted","massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n≤1 then δ((7:ℝ)) else addD(scaleD(1,f(n)),scaleD(1/4,f(n sub 1))))(4))","ℝ","∫dx ((μ(f:ℕ→Distribution(ℝ)). λ(n:ℕ). Λ(x:ℝ). if n=0 then δ(7)[x] else (scaleD((1:ℝ),f(n)))[x]+(scaleD((1/4:ℝ),f(n sub 1)))[x])(3))[x]"),
	Case("ThresholdCountdownStride","massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n≤1 then δ((7:ℝ)) else addD(scaleD(1/2,f(n)),scaleD(1/4,f(n sub 2))))(4))","ℝ","∫dx ((μ(f:ℕ→Distribution(ℝ)). λ(n:ℕ). Λ(x:ℝ). if n≤1 then δ(7)[x] else (scaleD((1/2:ℝ),f(n)))[x]+(scaleD((1/4:ℝ),f(n sub 2)))[x])(4))[x]"),
	Case("ThresholdCountdownLiveBelow","massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n≤1 then addD(scaleD(1/2,f(n)),scaleD(1/4,f(n sub 1))) else δ((7:ℝ)))(4))","ℝ","1"),
	Case("ThresholdCountdownParameter","λ(b:ℕ).massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n≤b then δ((7:ℝ)) else addD(scaleD(1/2,f(n)),scaleD(1/4,f(n sub 1))))(4))","ℕ→ℝ","λ(b:ℕ). ∫dx ((μ(f:ℕ→Distribution(ℝ)). λ(n:ℕ). Λ(x:ℝ). if n≤b then δ(7)[x] else (scaleD((1/2:ℝ),f(n)))[x]+(scaleD((1/4:ℝ),f(n sub 1)))[x])(4))[x]"),
	Case("OffsetCountdownEqual","massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n=1 then δ((7:ℝ)) else addD(scaleD(1/2,f(n)),scaleD(1/4,f(n sub 1))))(4))","ℝ","1/8"),
	Case("OffsetCountdownAt","massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n=3 then δ((7:ℝ)) else addD(scaleD(1/2,f(n)),scaleD(1/4,f(n sub 1))))(3))","ℝ","1"),
	Case("OffsetCountdownBelow","massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n=3 then δ((7:ℝ)) else addD(scaleD(1/2,f(n)),scaleD(1/4,f(n sub 1))))(2))","ℝ","undefined(ℝ)"),
	Case("OffsetCountdownZeroBelow","massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n=3 then δ((7:ℝ)) else addD(scaleD(1/2,f(n)),scaleD(1/4,f(n sub 1))))(0))","ℝ","undefined(ℝ)"),
	Case("OffsetCountdownReversed","massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if 2=n then δ((7:ℝ)) else addD(scaleD(1/2,f(n)),scaleD(1/4,f(n sub 1))))(5))","ℝ","1/8"),
	Case("OffsetCountdownElse","massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n≠2 then addD(scaleD(1/4,f(n sub 1)),scaleD(1/2,f(n))) else δ((7:ℝ)))(5))","ℝ","1/8"),
	Case("OffsetCountdownMean","massD(weightD(λ(x:ℝ).x,(μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n=2 then δ((n:ℝ)+1) else addD(scaleD(1/2,f(n)),scaleD(1/2,f(n sub 1))))(9)))","ℝ","3"),
	Case("OffsetCountdownSymbolic","λ(m:ℕ).massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n=2 then δ((7:ℝ)) else addD(scaleD(1/2,f(n)),scaleD(1/2,f(n sub 1))))(m))","ℕ→ℝ","λ(m:{m:ℕ | 2≤m}). [m≤2]+[3≤m]"),
	Case("OffsetCountdownAbove","λ(m:ℕ).massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n=2 then δ((7:ℝ)) else addD(scaleD(1/2,f(n)),scaleD(1/4,f(n sub 1))))(m+2))","ℕ→ℝ","λ(m:ℕ). [3≤m+2]·(guard(0≤(1/2)^m,((1/2)^m:ℝ)))+[m+2≤2]"),
	Case("OffsetCountdownStride","massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n=1 then δ((7:ℝ)) else addD(scaleD(1/2,f(n)),scaleD(1/2,f(n sub 2))))(5))","ℝ","∫dx ((μ(f:ℕ→Distribution(ℝ)). λ(n:ℕ). Λ(x:ℝ). if n=1 then δ(7)[x] else (scaleD((1/2:ℝ),f(n)))[x]+(scaleD((1/2:ℝ),f(n sub 2)))[x])(5))[x]"),
	Case("OffsetCountdownDensity","densityAtD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n=1 then δ((7:ℝ)) else addD(scaleD(1/2,f(n)),scaleD(1/2,f(n sub 1))))(4),7)","ℝ","undefined(ℝ)"),
	Case("OffsetCountdownCaptured","λ(c:ℕ).massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n=c then δ((7:ℝ)) else addD(scaleD(1/2,f(n)),scaleD(1/4,f(n sub 1))))(4))","ℕ→ℝ","λ(c:ℕ). ∫dx ((μ(f:ℕ→Distribution(ℝ)). λ(n:ℕ). Λ(x:ℝ). if n=c then δ(7)[x] else (scaleD((1/2:ℝ),f(n)))[x]+(scaleD((1/4:ℝ),f(n sub 1)))[x])(4))[x]"),
	Case("AscentCountdownGe","massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if 5≤n then δ((7:ℝ)) else addD(scaleD(1/2,f(n)),scaleD(1/4,f(n+1))))(2))","ℝ","1/8"),
	Case("AscentCountdownGt","massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if 4<n then δ((7:ℝ)) else addD(scaleD(1/2,f(n)),scaleD(1/4,f(n+1))))(2))","ℝ","1/8"),
	Case("AscentCountdownLt","massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n<5 then addD(scaleD(1/4,f(n+1)),scaleD(1/2,f(n))) else δ((7:ℝ)))(2))","ℝ","1/8"),
	Case("AscentCountdownLe","massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n≤4 then addD(scaleD(1/2,f(n)),scaleD(1/4,f(n+1))) else δ((7:ℝ)))(2))","ℝ","1/8"),
	Case("AscentCountdownAbove","massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if 5≤n then δ((7:ℝ)) else addD(scaleD(1/2,f(n)),scaleD(1/4,f(n+1))))(9))","ℝ","1"),
	Case("AscentCountdownFair","massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if 5≤n then δ((7:ℝ)) else addD(scaleD(1/2,f(n)),scaleD(1/2,f(n+1))))(0))","ℝ","1"),
	Case("AscentCountdownMean","massD(weightD(λ(x:ℝ).x,(μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if 5≤n then δ((n:ℝ)) else addD(scaleD(1/2,f(n)),scaleD(1/2,f(n+1))))(1)))","ℝ","5"),
	Case("AscentCountdownMeanAbove","massD(weightD(λ(x:ℝ).x,(μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if 5≤n then δ((n:ℝ)) else addD(scaleD(1/2,f(n)),scaleD(1/2,f(n+1))))(8)))","ℝ","8"),
	Case("AscentCountdownBare","massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if 3≤n then δ((7:ℝ)) else addD(scaleD(1/2,f(n)),f(n+1)))(0))","ℝ","8"),
	Case("AscentCountdownSymbolic","λ(m:ℕ).massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if 5≤n then δ((7:ℝ)) else addD(scaleD(1/2,f(n)),scaleD(1/2,f(n+1))))(m))","ℕ→ℝ","λ(m:ℕ). [m≤4]·(guard(m≤5,[5≤m]+[m≤4]))+[5≤m]"),
	Case("AscentCountdownCaptured","λ(a:ℝ).massD(weightD(λ(x:ℝ).x,(μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if 3≤n then δ(a) else addD(scaleD(1/2,f(n)),scaleD(1/2,f(n+1))))(0)))","ℝ→ℝ","λ(a:ℝ). a"),
	Case("AscentCountdownDensity","densityAtD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if 5≤n then δ((7:ℝ)) else addD(scaleD(1/2,f(n)),scaleD(1/4,f(n+1))))(2),7)","ℝ","undefined(ℝ)"),
	Case("AscentCountdownStride","massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if 5≤n then δ((7:ℝ)) else addD(scaleD(1/2,f(n)),scaleD(1/4,f(n+2))))(2))","ℝ","∫dx ((μ(f:ℕ→Distribution(ℝ)). λ(n:ℕ). Λ(x:ℝ). if 5≤n then δ(7)[x] else (scaleD((1/2:ℝ),f(n)))[x]+(scaleD((1/4:ℝ),f(n+2)))[x])(2))[x]"),
	Case("AscentCountdownExact","massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n=5 then δ((7:ℝ)) else addD(scaleD(1/2,f(n)),scaleD(1/4,f(n+1))))(2))","ℝ","∫dx ((μ(f:ℕ→Distribution(ℝ)). λ(n:ℕ). Λ(x:ℝ). if n=5 then δ(7)[x] else (scaleD((1/2:ℝ),f(n)))[x]+(scaleD((1/4:ℝ),f(n+1)))[x])(2))[x]"),
	Case("AscentCountdownWrongSide","massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n≤5 then δ((7:ℝ)) else addD(scaleD(1/2,f(n)),scaleD(1/4,f(n+1))))(7))","ℝ","0"),
	Case("AscentCountdownMissingInput","massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if 5≤n then δ((7:ℝ)) else addD(scaleD(1/2,f(n)),scaleD(1/4,f(n+1))))(undefined(ℕ)))","ℝ","undefined(ℝ)"),
	Case("AscentCountdownUncontracted","massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if 5≤n then δ((7:ℝ)) else addD(scaleD(1,f(n)),scaleD(1/4,f(n+1))))(2))","ℝ","∫dx ((μ(f:ℕ→Distribution(ℝ)). λ(n:ℕ). Λ(x:ℝ). if n=0 then δ(7)[x] else (scaleD((1:ℝ),f(n)))[x]+(scaleD((1/4:ℝ),f(n sub 1)))[x])(3))[x]"),
	Case("SharedScaleCountdown","massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n=0 then δ((7:ℝ)) else scaleD(1/2,addD(f(n),f(n sub 1))))(3))","ℝ","1"),
	Case("SharedScaleCountdownReversed","massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n=0 then δ((7:ℝ)) else scaleD(1/3,addD(f(n sub 1),f(n))))(3))","ℝ","1/8"),
	Case("SharedScaleCountdownSymbolic","λ(m:ℕ).massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n=0 then δ((7:ℝ)) else scaleD(1/2,addD(f(n),f(n sub 1))))(m))","ℕ→ℝ","λ(m:ℕ). (1:ℝ)"),
	Case("SharedScaleCountdownSigned","massD(weightD(λ(x:ℝ).-x,(μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n=0 then δ((7:ℝ)) else scaleD(1/2,addD(f(n),f(n sub 1))))(5)))","ℝ","-7"),
	Case("SharedScaleCountdownElse","massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n≠0 then scaleD(1/3,addD(f(n),f(n sub 1))) else δ((7:ℝ)))(2))","ℝ","1/4"),
	Case("SharedScaleCountdownDensAtom","densityAtD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n=0 then δ((7:ℝ)) else scaleD(1/2,addD(f(n),f(n sub 1))))(3),7)","ℝ","undefined(ℝ)"),
	Case("SharedScaleCountdownDensAway","densityAtD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n=0 then δ((7:ℝ)) else scaleD(1/2,addD(f(n),f(n sub 1))))(3),6)","ℝ","0"),
	Case("SharedScaleCountdownMissingInput","massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n=0 then δ((7:ℝ)) else scaleD(1/2,addD(f(n),f(n sub 1))))(undefined(ℕ)))","ℝ","undefined(ℝ)"),
	Case("SharedScaleCountdownUncontracted","massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n=0 then δ((7:ℝ)) else scaleD(1,addD(f(n),f(n sub 1))))(3))","ℝ","∫dx ((μ(f:ℕ→Distribution(ℝ)). λ(n:ℕ). Λ(x:ℝ). if n=0 then δ(7)[x] else (scaleD((1:ℝ),f(n)))[x]+(scaleD((1:ℝ),f(n sub 1)))[x])(3))[x]"),
	Case("SharedScaleCountdownNegative","massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n=0 then δ((7:ℝ)) else scaleD(-1/2,addD(f(n),f(n sub 1))))(3))","ℝ","∫dx ((μ(f:ℕ→Distribution(ℝ)). λ(n:ℕ). Λ(x:ℝ). if n=0 then δ(7)[x] else (scaleD((-1/2:ℝ),f(n)))[x]+(scaleD((-1/2:ℝ),f(n sub 1)))[x])(3))[x]"),
	Case("SharedScaleCountdownParameter","λ(p:ℝ).massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n=0 then δ((7:ℝ)) else scaleD(p,addD(f(n),f(n sub 1))))(3))","ℝ→ℝ","λ(p:ℝ). ∫dx ((μ(f:ℕ→Distribution(ℝ)). λ(n:ℕ). Λ(x:ℝ). if n=0 then δ(7)[x] else (scaleD(p,f(n)))[x]+(scaleD(p,f(n sub 1)))[x])(3))[x]"),
	Case("SharedScaleThreshold","massD(weightD(λ(x:ℝ).x,(μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n≤2 then δ((n:ℝ)) else scaleD(1/2,addD(f(n),f(n sub 1))))(9)))","ℝ","2"),
	Case("SharedScaleAscent","massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if 5≤n then δ((7:ℝ)) else scaleD(1/2,addD(f(n),f(n+1))))(2))","ℝ","1"),
	Case("SharedScaleBoolState","massD((μ(f:𝔹→Distribution(ℝ)).λ(b:𝔹).if b then δ((7:ℝ)) else scaleD(1/2,addD(f(b),f(true))))(false))","ℝ","1"),
	Case("SharedScaleBoolLiteral","massD((μ(f:𝔹→Distribution(ℝ)).λ(b:𝔹).if b then δ((7:ℝ)) else scaleD(1/2,addD(f(false),f(true))))(false))","ℝ","1"),
	Case("SharedScaleBoolLiteralLive","massD((μ(f:𝔹→Distribution(ℝ)).λ(b:𝔹).if b then scaleD(1/3,addD(f(false),f(true))) else δ((7:ℝ)))(true))","ℝ","1/2"),
	Case("SharedScaleBoolMean","massD(weightD(λ(x:ℝ).x,(μ(f:𝔹→Distribution(ℝ)).λ(b:𝔹).if b then addD(δ((1:ℝ)),δ((3:ℝ))) else scaleD(1/4,addD(f(true),f(false))))(false)))","ℝ","4/3"),
	Case("SharedScaleBoolNoRetry","massD((μ(f:𝔹→Distribution(ℝ)).λ(b:𝔹).if b then δ((7:ℝ)) else scaleD(1/2,addD(f(true),f(true))))(false))","ℝ","1"),
	Case("SharedScaleBoolTerminal","massD((μ(f:𝔹→Distribution(ℝ)).λ(b:𝔹).if b then δ((7:ℝ)) else scaleD(1/2,addD(f(false),f(true))))(true))","ℝ","1"),
	Case("SharedScaleScaledCall","massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n=0 then δ((7:ℝ)) else scaleD(1/2,addD(scaleD(1/2,f(n)),f(n sub 1))))(0))","ℝ","1"),
	Case("SharedAffineGeometric","massD(weightD(λ(x:ℕ).toℝ(x),(μ(f:ℕ→Distribution(ℕ)).λ(n:ℕ).scaleD(1/2,addD(δ(n),f(n+1))))(0)))","ℝ","1"),
	Case("SharedAffineGeometricMass","massD((μ(f:ℕ→Distribution(ℕ)).λ(n:ℕ).scaleD(1/2,addD(δ(n),f(n+1))))(0))","ℝ","1"),
	Case("SharedAffineGeometricSwapped","massD(weightD(λ(x:ℕ).toℝ(x),(μ(f:ℕ→Distribution(ℕ)).λ(n:ℕ).scaleD(1/3,addD(f(n+1),δ(n))))(2)))","ℝ","5/4"),
	Case("SharedAffineGeometricPoint","massD(weightD(λ(x:ℕ).[x=3],(μ(f:ℕ→Distribution(ℕ)).λ(n:ℕ).scaleD(1/2,addD(δ(n),f(n+1))))(0)))","ℝ","1/16"),
	Case("SharedAffineRetry","massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).scaleD(1/2,addD(δ((7:ℝ)),f(n))))(4))","ℝ","1"),
	Case("SharedAffineDensity","densityAtD((μ(f:ℝ→Distribution(ℝ)).λ(x:ℝ).scaleD(1/2,addD(δ(x),f(x+1))))((0:ℝ)),3)","ℝ","undefined(ℝ)"),
	Case("SharedAffineDensityAway","densityAtD((μ(f:ℝ→Distribution(ℝ)).λ(x:ℝ).scaleD(1/2,addD(δ(x),f(x+1))))((0:ℝ)),5/2)","ℝ","0"),
	Case("SharedAffineSymbolicMass","λ(m:ℕ).massD((μ(f:ℕ→Distribution(ℕ)).λ(n:ℕ).scaleD(1/2,addD(δ(n),f(n+1))))(m))","ℕ→ℝ","λ(m:ℕ). (1:ℝ)"),
	Case("SharedAffineCaptured","λ(a:ℝ).massD(weightD(λ(x:ℝ).x,(μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).scaleD(1/2,addD(δ(a),f(n+1))))(0)))","ℝ→ℝ","λ(a:ℝ). a"),
	Case("SharedAffineNegative","massD((μ(f:ℕ→Distribution(ℕ)).λ(n:ℕ).scaleD(-1/2,addD(δ(n),f(n+1))))(0))","ℝ","undefined(ℝ)"),
	Case("SharedAffineGuarded","massD((μ(f:ℕ→Distribution(ℕ)).λ(n:ℕ).scaleD(1/2,addD(δ(n),f(guard(n≠0,n+1)))))(0))","ℝ","undefined(ℝ)"),
	Case("PointMassOpaque","λ(f:ℝ→ℝ).massD(weightD(λ(x:ℝ).[x=0]·(f(x)),lebesgueD()))","(ℝ→ℝ)→ℝ","λ(f:{f:ℝ→ℝ | ((0:ℝ)∈domain(f))}). (0:ℝ)"),
	Case("PointMassOffZero","λ(f:ℝ→ℝ).massD(weightD(λ(x:ℝ).[3*x=7]·(f(x)),lebesgueD()))","(ℝ→ℝ)→ℝ","λ(f:{f:ℝ→ℝ | ((7/3:ℝ)∈domain(f))}). (0:ℝ)"),
	Case("PointMassPartialGuard","λ(p:ℝ→𝔹).massD(weightD(λ(x:ℝ).[x=0∧p(x)]·(1),lebesgueD()))","(ℝ→𝔹)→ℝ","λ(p:{p:ℝ→𝔹 | defined([p(0)])}). (0:ℝ)"),
	Case("PointMassPartialBoth","λ(p:ℝ→𝔹).λ(f:ℝ→ℝ).massD(weightD(λ(x:ℝ).[x=0∧p(x)]·(f(x)),lebesgueD()))","(ℝ→𝔹)→(ℝ→ℝ)→ℝ","λ(p:ℝ→𝔹). λ(f:{f:ℝ→ℝ | defined([p(0)]·f(0))}). (0:ℝ)"),
	Case("PointMassRightOnly","λ(p:ℝ→𝔹).massD(weightD(λ(x:ℝ).[p(x)∧x=0]·(1),lebesgueD()))","(ℝ→𝔹)→ℝ","λ(p:ℝ→𝔹). ∫dx [p(x)∧x=0]·λ[x]"),
	Case("PointMassMissingAt","massD(weightD(λ(x:ℝ).[x=0]·(undefined(ℝ)),lebesgueD()))","ℝ","undefined(ℝ)"),
	Case("PointMassExcludedHole","massD(weightD(λ(x:ℝ).[x=0∧sin(x)>0]·(undefined(ℝ)),lebesgueD()))","ℝ","0"),
	Case("PointMassRealGraph","λ(p:ℝ→𝔹).massD(pushforwardOnD(λ(x:ℝ).x=0∧p(x),λ(x:ℝ).x*(x^2-2)+4))","(ℝ→𝔹)→ℝ","λ(p:{p:ℝ→𝔹 | defined([p(0)])}). (0:ℝ)"),
	Case("PointMassBare","λ(f:ℝ→ℝ).∫dx [x=1]·f(x)·λ[x]","(ℝ→ℝ)→ℝ","λ(f:{f:ℝ→ℝ | ((1:ℝ)∈domain(f))}). (0:ℝ)"),
	Case("PointMassHigher","λ(k:ℝ→ℝ→ℝ).massD(weightD(λ(x:ℝ).[x=1]·(k(x)(x)),lebesgueD()))","(ℝ→ℝ→ℝ)→ℝ","λ(k:{k:ℝ→ℝ→ℝ | ((1:ℝ)∈domain(k(1)))}). (0:ℝ)"),
	Case("PointMassPolynomial","λ(f:ℝ→ℝ).massD(weightD(λ(x:ℝ).[(3*x-7)^2*(x^2+1)=0]·(f(x)),lebesgueD()))","(ℝ→ℝ)→ℝ","λ(f:{f:ℝ→ℝ | ((7/3:ℝ)∈domain(f))}). (0:ℝ)"),
	Case("PointMassTwoPoints","λ(f:ℝ→ℝ).massD(weightD(λ(x:ℝ).[x=0∨x=1]·(f(x)),lebesgueD()))","(ℝ→ℝ)→ℝ","λ(f:{f:ℝ→ℝ | (((0:ℝ)∈domain(f)))∧(((1:ℝ)∈domain(f)))}). (0:ℝ)"),
	Case("PointMassUnbounded","λ(f:ℝ→ℝ).massD(weightD(λ(x:ℝ).[x≠0]·(f(x)),lebesgueD()))","(ℝ→ℝ)→ℝ","λ(f:ℝ→ℝ). ∫dx ([x≠0]·f(x))·λ[x]"),
	Case("PointMassTrans","λ(f:ℝ→ℝ).massD(weightD(λ(x:ℝ).[sin(x+1)<1/2∧x=0]·(f(x)),lebesgueD()))","(ℝ→ℝ)→ℝ","λ(f:{f:ℝ→ℝ | defined([sin(1)<1/2]·f(0))}). (0:ℝ)"),
	Case("PointMassIntegralDist","λ(h:ℝ→Distribution(ℕ)).massD(weightD(λ(x:ℝ).[x=2]·(massD(h(x))),lebesgueD()))","(ℝ→Distribution(ℕ))→ℝ","λ(h:{h:ℝ→Distribution(ℕ) | defined(∫(x:ℕ). (h(2))[x])}). (0:ℝ)"),
	Case("GraphSourceMassNatural","massD(pushforwardOnD(λ(x:ℝ).0≤x∧x≤1,λ(x:ℝ).(42:ℕ)))","ℝ","1"),
	Case("GraphSourceMassBoolean","massD(pushforwardOnD(λ(x:ℝ).0<x∧x<3,λ(x:ℝ).sin(x)<0))","ℝ","3"),
	Case("GraphSourceMassFunction","massD(pushforwardOnD(λ(x:ℝ).0≤x∧x≤1,λ(x:ℝ).λ(y:ℝ).1/(x-y)))","ℝ","1"),
	Case("GraphSourceMassMeasure","massD(pushforwardOnD(λ(x:ℝ).0≤x∧x≤1,λ(x:ℝ).δ(x^2)))","ℝ","1"),
	Case("GraphSourceMassType","massD(pushforwardOnD(λ(x:ℝ).0≤x∧x≤1,λ(x:ℝ).ℝ))","ℝ","1"),
	Case("GraphSourceMassSubset","massD(pushforwardOnD(λ(x:ℝ).0≤x∧x≤1,λ(x:ℝ).{n:ℕ | n<3}))","ℝ","1"),
	Case("GraphSourceMassZeroNat","massD(pushforwardOnD(λ(x:ℝ).false,λ(x:ℝ).(1:ℕ)))","ℝ","0"),
	Case("GraphSourceMassReturnMissingBody","massD(pushforwardOnD(λ(x:ℝ).0≤x∧x≤1,λ(x:ℝ).λ(y:ℝ).undefined(ℝ)))","ℝ","1"),
	Case("GraphSourceMassMissingMeasure","massD(pushforwardOnD(λ(x:ℝ).x≠0,λ(x:ℝ).δ(1/x)))","ℝ","undefined(ℝ)"),
	Case("GraphSourceMassFalseMissing","massD(pushforwardOnD(λ(x:ℝ).false,λ(x:ℝ).undefined(ℕ)))","ℝ","undefined(ℝ)"),
	Case("GraphSourceMassPartialPredicate","massD(pushforwardOnD(λ(x:ℝ).undefined(𝔹),λ(x:ℝ).λ(y:ℝ).y))","ℝ","undefined(ℝ)"),
	Case("GraphSourceMassBoundReal","λ(f:ℝ→ℝ).massD(pushforwardOnD(λ(x:ℝ).0<x∧x<1,f))","(ℝ→ℝ)→ℝ","λ(f:ℝ→ℝ). ∫dx (guard((x∈domain(f)),[0<x∧x<1]))·λ[x]"),
	Case("GraphSourceMassBoundNatural","λ(f:ℝ→ℕ).massD(pushforwardOnD(λ(x:ℝ).0<x∧x<1,f))","(ℝ→ℕ)→ℝ","λ(f:ℝ→ℕ). ∫dx (guard((x∈domain(f)),[0<x∧x<1]))·λ[x]"),
	Case("GraphSourceMassBoundPredicate","λ(p:ℝ→𝔹).massD(pushforwardOnD(p,λ(x:ℝ).(1:ℕ)))","(ℝ→𝔹)→ℝ","λ(p:ℝ→𝔹). ∫dx [p(x)]·λ[x]"),
	Case("GraphSourceMassBoth","λ(p:ℝ→𝔹).λ(f:ℝ→ℕ).massD(pushforwardOnD(p,f))","(ℝ→𝔹)→(ℝ→ℕ)→ℝ","λ(p:ℝ→𝔹). λ(f:{f:ℝ→ℕ | defined(p)}). ∫dx (guard((x∈domain(f)),[p(x)]))·λ[x]"),
	Case("GraphSourceMassPair","massD(pushforwardOnD(λ(x:ℝ).0≤x∧x≤1,λ(x:ℝ).(x,x^2)))","ℝ","1"),
	Case("GraphSourceMassWindowFunction","massD(pushforwardOnD(λ(x:ℝ).-2<x∧x≤5,λ(x:ℝ).λ(z:ℝ).1/x))","ℝ","7"),
	Case("GraphSourceMassFinitePoint","λ(p:ℝ→𝔹).massD(pushforwardOnD(λ(x:ℝ).x=0∧p(x),λ(x:ℝ).(0:ℕ)))","(ℝ→𝔹)→ℝ","λ(p:{p:ℝ→𝔹 | defined([p(0)])}). (0:ℝ)"),
	Case("GraphSourceMassTypeConstant","massD(pushforwardOnD(λ(x:ℝ).0≤x∧x≤1,λ(x:ℝ).Distribution(ℝ)))","ℝ","1"),
	Case("PointSourceOtherIrrational","densityAtD(pushforwardOnD(λ(x:ℝ).x=0,λ(x:ℝ).x*(x^2-2)+4),4)","ℝ","1/2"),
	Case("PointSourceGuardsAll","densityAtD(pushforwardOnD(λ(x:ℝ).x≠0,λ(x:ℝ).x*(x^2-2)+4),4)","ℝ","(λ(x:ℝ). (∫dx1 λ[x1]·δ(x1·(x1^2-2)+4)[x]·[x1≠0])//λ[x])((4:ℝ))"),
	Case("PointSourceSymbolic","λ(y:ℝ).densityAtD(pushforwardOnD(λ(x:ℝ).x=0,λ(x:ℝ).x*(x^2-2)+4),y)","ℝ→ℝ","λ(y:ℝ). [y=4]·(1/2)"),
	Case("PointSourceAway","densityAtD(pushforwardOnD(λ(x:ℝ).x=0,λ(x:ℝ).x*(x^2-2)+4),5)","ℝ","0"),
	Case("PointSourceAffineGuard","densityAtD(pushforwardOnD(λ(x:ℝ).3*x=6,λ(x:ℝ).(x-2)*((x-2)^2-2)+4),4)","ℝ","1/2"),
	Case("PointSourcePolynomialGuard","densityAtD(pushforwardOnD(λ(x:ℝ).x^2*(x^2+1)=0,λ(x:ℝ).x*(x^2-2)+4),4)","ℝ","1/2"),
	Case("PointSourceCriticalSymbolic","λ(y:ℝ).densityAtD(pushforwardOnD(λ(x:ℝ).x=1,λ(x:ℝ).(x-1)^4+2),y)","ℝ→ℝ","λ(y:ℝ). [y=2]·(undefined(ℝ))"),
	Case("PointSourceConstantSymbolic","λ(y:ℝ).densityAtD(pushforwardOnD(λ(x:ℝ).x=0,λ(x:ℝ).(3:ℝ)),y)","ℝ→ℝ","λ(y:ℝ). [y=3]·(undefined(ℝ))"),
	Case("PointSourceFractional","λ(y:ℝ).densityAtD(pushforwardOnD(λ(x:ℝ).3*x=7,λ(x:ℝ).(3*x-7)*((3*x-7)^2-2)+4),y)","ℝ→ℝ","λ(y:ℝ). [y=4]·(1/6)"),
	Case("PointSourcePartialRight","λ(p:ℝ→𝔹).densityAtD(pushforwardOnD(λ(x:ℝ).x=0∧p(x),λ(x:ℝ).x*(x^2-2)+4),4)","(ℝ→𝔹)→ℝ","λ(p:ℝ→𝔹). [p(0)]·(1/2)"),
	Case("PointSourcePartialLeft","λ(p:ℝ→𝔹).densityAtD(pushforwardOnD(λ(x:ℝ).p(x)∧x=0,λ(x:ℝ).x*(x^2-2)+4),4)","(ℝ→𝔹)→ℝ","λ(p:ℝ→𝔹). (λ(x:ℝ). (∫dx1 λ[x1]·δ(x1·(x1^2-2)+4)[x]·[p(x1)∧x1=0])//λ[x])((4:ℝ))"),
	Case("PointSourceMissingAt","densityAtD(pushforwardOnD(λ(x:ℝ).x=0∧undefined(𝔹),λ(x:ℝ).x*(x^2-2)+4),4)","ℝ","undefined(ℝ)"),
	Case("PointSourceMissingAway","densityAtD(pushforwardOnD(λ(x:ℝ).x=0∧undefined(𝔹),λ(x:ℝ).x*(x^2-2)+4),5)","ℝ","0"),
	Case("PointSourceTwoSourcePoints","densityAtD(pushforwardOnD(λ(x:ℝ).x²=1,λ(x:ℝ).x*(x^2-2)+4),4)","ℝ","0"),
	Case("PointSourceSurface","(λ(y:ℝ).(∫dx [x=0]·λ[x]·δ(x*(x^2-2)+4)[y])//λ[y])(4)","ℝ","1/2"),
	Case("PointSourceGraphKeepsRoots","(maskedGraphD(λ(x:ℝ).x=0,λ(x:ℝ).x*(x^2-2)+4))(4)","Distribution(ℝ)","Λ(x:ℝ). (maskedGraphD(λ(x:ℝ). x=0,λ(x:ℝ). x·(x^2-2)+4)((4:ℝ)))[x]"),
	Case("PointSourceGuardOnly","λ(y:ℝ).densityAtD(pushforwardOnD(λ(x:ℝ).x=0∧undefined(𝔹),λ(x:ℝ).x*(x^2-2)+4),y)","ℝ→ℝ","λ(y:ℝ). [y=4]·(undefined(ℝ))"),
	Case("PointSourceUnknownSecond","λ(y:ℝ).densityAtD(pushforwardOnD(λ(x:ℝ).x=0∧sin(x+1)<1/2,λ(x:ℝ).x*(x^2-2)+4),y)","ℝ→ℝ","λ(y:ℝ). [y=4∧sin(1)<1/2]·(1/2)"),
	Case("PointSourceNestedFirst","λ(y:ℝ).densityAtD(pushforwardOnD(λ(x:ℝ).cos(x+2)<1/2∧(sin(x+1)<1/2∧x=0),λ(x:ℝ).x*(x^2-2)+4),y)","ℝ→ℝ","λ(y:ℝ). [y=4∧(cos(2)<1/2∧sin(1)<1/2)]·(1/2)"),
	Case("RationalFibreRegular","graphFibreD(λ(x:ℝ).x*(x-1)*(x+2)+4,4)","Distribution(ℝ)","Λ(x:ℝ). 1/6·δ(-2)[x]+(1/2·δ(0)[x]+1/3·δ(1)[x])"),
	Case("RationalFibreRegularMass","massD(graphFibreD(λ(x:ℝ).x*(x-1)*(x+2)+4,4))","ℝ","1"),
	Case("RationalFibreCofactor","graphFibreD(λ(x:ℝ).(x²+1)*(x-1)*(x+2)+5,5)","Distribution(ℝ)","Λ(x:ℝ). 1/15·δ(-2)[x]+1/6·δ(1)[x]"),
	Case("RationalFibreExcluded","(maskedGraphD(λ(x:ℝ).0<x,λ(x:ℝ).x²*(x-1)+7))(7)","Distribution(ℝ)","Λ(x:ℝ). 0·δ(0)[x]+1·δ(1)[x]"),
	Case("RationalFibreExcludedMass","massD((maskedGraphD(λ(x:ℝ).0<x,λ(x:ℝ).x²*(x-1)+7))(7))","ℝ","1"),
	Case("RationalFibreStrictAtZero","massD(weightD(λ(x:ℝ).1/x,(maskedGraphD(λ(x:ℝ).0<x,λ(x:ℝ).x²*(x-1)+7))(7)))","ℝ","undefined(ℝ)"),
	Case("RationalFibreTotalTest","massD(weightD(λ(x:ℝ).2*x+3,(maskedGraphD(λ(x:ℝ).0<x,λ(x:ℝ).x²*(x-1)+7))(7)))","ℝ","5"),
	Case("RationalFibreBothExcluded","(maskedGraphD(λ(x:ℝ).4<x,λ(x:ℝ).((x+2)*(x-3))^2+1))(1)","Distribution(ℝ)","Λ(x:ℝ). 0·δ(-2)[x]+0·δ(3)[x]"),
	Case("RationalFibreBothExcludedMass","massD((maskedGraphD(λ(x:ℝ).4<x,λ(x:ℝ).((x+2)*(x-3))^2+1))(1))","ℝ","0"),
	Case("RationalFibreBothExcludedPole","massD(weightD(λ(x:ℝ).1/(x+2),(maskedGraphD(λ(x:ℝ).4<x,λ(x:ℝ).((x+2)*(x-3))^2+1))(1)))","ℝ","undefined(ℝ)"),
	Case("RationalFibreRegularMask","(maskedGraphD(λ(x:ℝ).0<x,λ(x:ℝ).x*(x-1)*(x+2)+4))(4)","Distribution(ℝ)","Λ(x:ℝ). 0·δ(-2)[x]+(0·δ(0)[x]+1/3·δ(1)[x])"),
	Case("RationalFibreHigherOrder","λ(p:ℝ→𝔹).(maskedGraphD(λ(x:ℝ).p(x),λ(x:ℝ).x*(x-1)*(x+2)+4))(4)","(ℝ→𝔹)→Distribution(ℝ)","λ(p:ℝ→𝔹). Λ(x:ℝ). ([p(-2)]·(1/6))·δ(-2)[x]+(([p(0)]·(1/2))·δ(0)[x]+([p(1)]·(1/3))·δ(1)[x])"),
	Case("RationalFibreCaptured","λ(b:ℝ).(maskedGraphD(λ(x:ℝ).b<x,λ(x:ℝ).x²*(x-1)+7))(7)","ℝ→Distribution(ℝ)","λ(b:ℝ). Λ(x:ℝ). ([b<0]·(undefined(ℝ)))·δ(0)[x]+([b<1])·δ(1)[x]"),
	Case("RationalFibreFraction","(maskedGraphD(λ(x:ℝ).x<2,λ(x:ℝ).(3*x-7)^2*(x-1)*(x^2+1)+9))(9)","Distribution(ℝ)","Λ(x:ℝ). 1/32·δ(1)[x]+0·δ(7/3)[x]"),
	Case("RationalFibreTriple","graphFibreD(λ(x:ℝ).x^3-6*x^2+11*x-6,0)","Distribution(ℝ)","Λ(x:ℝ). 1/2·δ(1)[x]+(1·δ(2)[x]+1/2·δ(3)[x])"),
	Case("RationalFibreUncovered","graphFibreD(λ(x:ℝ).x*(x*x-2)+4,4)","Distribution(ℝ)","Λ(x:ℝ). (graphFibreD(λ(x:ℝ). x·(x^2-2)+4,(4:ℝ)))[x]"),
	Case("RationalFibreSurface","(λ(y:ℝ). λ[x]·δ(x^2*(x-1)+7)[y]·[0<x]//λ[y])(7)","Distribution(ℝ)","Λ(x:ℝ). 0·δ(0)[x]+1·δ(1)[x]"),
	Case("RationalFibreSurfaceMass","(λ(y:ℝ).∫dx λ[x]·δ(x^2*(x-1)+7)[y]·[0<x]//λ[y])(7)","ℝ","1"),
	Case("RationalFibreSingle","graphFibreD(λ(x:ℝ).(x^2+1)*(x-2)+1,1)","Distribution(ℝ)","Λ(x:ℝ). 1/5·δ(2)[x]"),
	Case("RationalFibreSingleMass","massD(graphFibreD(λ(x:ℝ).(x^2+1)*(x-2)+1,1))","ℝ","1/5"),
	Case("RationalFibreMissing","(maskedGraphD(λ(x:ℝ).undefined(𝔹),λ(x:ℝ).x*(x-1)*(x+2)+4))(4)","Distribution(ℝ)","undefined(Distribution(ℝ))"),
	Case("RationalLevelExcludedAll","densityAtD(pushforwardOnD(λ(x:ℝ).2<x,λ(x:ℝ).x^2*(x-1)+7),7)","ℝ","0"),
	Case("RationalLevelAllRegular","densityAtD(pushforwardOnD(λ(x:ℝ).true,λ(x:ℝ).(x+2)*x*(x-1)+4),4)","ℝ","1"),
	Case("RationalLevelRightRegular","densityAtD(pushforwardOnD(λ(x:ℝ).0<x,λ(x:ℝ).(x+2)*x*(x-1)+4),4)","ℝ","1/3"),
	Case("RationalLevelMiddleRegular","densityAtD(pushforwardOnD(λ(x:ℝ).x=0,λ(x:ℝ).(x+2)*x*(x-1)+4),4)","ℝ","1/2"),
	Case("RationalLevelPuncture","λ(a:ℝ).densityAtD(pushforwardOnD(λ(x:ℝ).a<x,λ(x:ℝ).x^2*(x-1)+7),7)","ℝ→ℝ","λ(a:ℝ). [a<0]·(undefined(ℝ))+[a<1]"),
	Case("RationalLevelOpaque","λ(p:ℝ→𝔹).densityAtD(pushforwardOnD(λ(x:ℝ).p(x),λ(x:ℝ).(x+2)*x*(x-1)+4),4)","(ℝ→𝔹)→ℝ","λ(p:ℝ→𝔹). [p(-2)]·(1/6)+[p(0)]·(1/2)+[p(1)]·(1/3)"),
	Case("RationalLevelUndefinedPredicate","densityAtD(pushforwardOnD(λ(x:ℝ).undefined(𝔹),λ(x:ℝ).(x+2)*x*(x-1)+4),4)","ℝ","undefined(ℝ)"),
	Case("RationalLevelFractional","densityAtD(pushforwardOnD(λ(x:ℝ).x<2,λ(x:ℝ).(3*x-7)^2*(x-1)*(x^2+1)+9),9)","ℝ","1/32"),
	Case("RationalLevelResidualPositive","densityAtD(pushforwardOnD(λ(x:ℝ).true,λ(x:ℝ).(x^2+1)*(x+2)*(x-1)+5),5)","ℝ","7/30"),
	Case("RationalLevelResidualNegative","densityAtD(pushforwardOnD(λ(x:ℝ).true,λ(x:ℝ).-(x^2+1)*(x+2)*(x-1)+5),5)","ℝ","7/30"),
	Case("RationalLevelCenteredPositive","densityAtD(pushforwardOnD(λ(x:ℝ).true,λ(x:ℝ).((x-3)^2+2)*(x+2)*(x-1)+5),5)","ℝ","11/162"),
	Case("RationalLevelUncovered","densityAtD(pushforwardOnD(λ(x:ℝ).true,λ(x:ℝ).(x^2-2)*x+4),4)","ℝ","(λ(x:ℝ). (∫dx1 λ[x1]·δ(x1·(x1^2-2)+4)[x])//λ[x])((4:ℝ))"),
	Case("RationalLevelNegativeSlope","densityAtD(pushforwardOnD(λ(x:ℝ).true,λ(x:ℝ).(x+2)*(x-2)*(x^2+1)+5),5)","ℝ","1/10"),
	Case("RationalLevelExpanded","densityAtD(pushforwardOnD(λ(x:ℝ).true,λ(x:ℝ).x^3-6*x^2+11*x-6),0)","ℝ","2"),
	Case("RationalLevelBoundary","densityAtD(pushforwardOnD(λ(x:ℝ).x≠0,λ(x:ℝ).x^4+x^2+2),2)","ℝ","0"),
	Case("RationalLevelZeroScale","densityAtD(scaleD(0,pushforwardOnD(λ(x:ℝ).0<x,λ(x:ℝ).x^2*(x-1)+7)),7)","ℝ","0"),
	Case("RationalLevelDegreeSixteen","densityAtD(pushforwardOnD(λ(x:ℝ).x<2,λ(x:ℝ).(3*x-7)^15*(x-1)+1),1)","ℝ","1/1073741824"),
	Case("RationalLevelManyRoots","densityAtD(pushforwardOnD(λ(x:ℝ).true,λ(x:ℝ).(x+4)*(x+3)*(x+2)*(x+1)*x*(x-1)*(x-2)*(x-3)*(x-4)+1),1)","ℝ","2/315"),
	Case("RationalLevelSurface","(λ(y:ℝ).(∫dx λ[x]·δ(x^2*(x-1)+7)[y]·[0<x])//λ[y])(7)","ℝ","1"),
	Case("MissingGraphOperandPushLeft","pushforwardOnD(undefined(ℝ→𝔹),λ(x:ℝ).(3*x-7)^2*(x^3+x+4)+9)","Distribution(ℝ)","undefined(Distribution(ℝ))"),
	Case("MissingGraphOperandPushRight","pushforwardOnD(λ(x:ℝ).true,undefined(ℝ→ℝ))","Distribution(ℝ)","undefined(Distribution(ℝ))"),
	Case("MissingGraphOperandNatural","pushforwardOnD(undefined(ℝ→𝔹),λ(x:ℝ).(2:ℕ))","Distribution(ℕ)","undefined(Distribution(ℕ))"),
	Case("MissingGraphOperandNaturalRight","λ(p:ℝ→𝔹).pushforwardOnD(p,undefined(ℝ→ℕ))","(ℝ→𝔹)→Distribution(ℕ)","λ(p:ℝ→𝔹). undefined(Distribution(ℕ))"),
	Case("MissingGraphOperandHigher","pushforwardOnD(undefined(ℝ→𝔹),λ(x:ℝ).λ(y:ℝ).x+y)","Distribution(ℝ→ℝ)","undefined(Distribution(ℝ→ℝ))"),
	Case("MissingGraphOperandNested","pushforwardOnD(λ(x:ℝ).true,undefined(ℝ→Distribution(ℕ)))","Distribution(Distribution(ℕ))","undefined(Distribution(Distribution(ℕ)))"),
	Case("MissingGraphOperandMaskLeft","maskedGraphD(undefined(ℝ→𝔹),λ(x:ℝ).(3*x-7)^2*(x^3+x+4)+9)","ℝ→Distribution(ℝ)","undefined(ℝ→Distribution(ℝ))"),
	Case("MissingGraphOperandMaskRight","λ(p:ℝ→𝔹).maskedGraphD(p,undefined(ℝ→ℝ))","(ℝ→𝔹)→ℝ→Distribution(ℝ)","λ(p:ℝ→𝔹). undefined(ℝ→Distribution(ℝ))"),
	Case("MissingGraphOperandFibreLeft","λ(y:ℝ).graphFibreD(undefined(ℝ→ℝ),y)","ℝ→Distribution(ℝ)","λ(y:ℝ). undefined(Distribution(ℝ))"),
	Case("MissingGraphOperandFibreRight","λ(h:ℝ→ℝ).graphFibreD(h,undefined(ℝ))","(ℝ→ℝ)→Distribution(ℝ)","λ(h:ℝ→ℝ). undefined(Distribution(ℝ))"),
	Case("MissingGraphOperandMassLeft","massD(graphFibreD(undefined(ℝ→ℝ),9))","ℝ","undefined(ℝ)"),
	Case("MissingGraphOperandMassRight","massD(graphFibreD(λ(x:ℝ).(3*x-7)^2*(x^3+x+4)+9,undefined(ℝ)))","ℝ","undefined(ℝ)"),
	Case("MissingGraphOperandDensityUnknown","λ(h:ℝ→ℝ).densityAtD(pushforwardOnD(undefined(ℝ→𝔹),h),0)","(ℝ→ℝ)→ℝ","λ(h:ℝ→ℝ). undefined(ℝ)"),
	Case("MissingGraphOperandPresentMap","defined(pushforwardOnD(λ(x:ℝ).true,λ(x:ℝ).undefined(ℝ)))","𝔹","true"),
	Case("MissingGraphOperandPresentMask","defined(maskedGraphD(λ(x:ℝ).undefined(𝔹),λ(x:ℝ).(3*x-7)^2*(x^3+x+4)+9))","𝔹","true"),
	Case("GraphObserverEmptyFibre","graphFibreD(λ(x:ℝ).x^4+x^2+2,1)","Distribution(ℝ)","Λ(x:ℝ). 0"),
	Case("GraphObserverEmptyMarginal","massD(graphFibreD(λ(x:ℝ).x^4+x^2+2,1))","ℝ","0"),
	Case("GraphObserverCriticalMarginal","massD(graphFibreD(λ(x:ℝ).(3*x-7)^2*(x^3+x+4)+9,9))","ℝ","undefined(ℝ)"),
	Case("GraphObserverEmptyMasked","(maskedGraphD(λ(x:ℝ).undefined(𝔹),λ(x:ℝ).x^4+x^2+2))(1)","Distribution(ℝ)","Λ(x:ℝ). 0"),
	Case("GraphObserverAbsentMask","(maskedGraphD(undefined(ℝ→𝔹),λ(x:ℝ).x^4+x^2+2))(1)","Distribution(ℝ)","undefined(Distribution(ℝ))"),
	Case("GraphObserverCapturedMask","λ(p:ℝ→𝔹).(maskedGraphD(p,λ(x:ℝ).x^4+x^2+2))(1)","(ℝ→𝔹)→Distribution(ℝ)","λ(p:ℝ→𝔹). Λ(x:ℝ). 0"),
	Case("GraphObserverActiveCritical","(maskedGraphD(λ(x:ℝ).0<x,λ(x:ℝ).(3*x-7)^2*(x^3+x+4)+9))(9)","Distribution(ℝ)","undefined(Distribution(ℝ))"),
	Case("GraphObserverExcludedCritical","(maskedGraphD(λ(x:ℝ).x<0,λ(x:ℝ).(3*x-7)^2*(x^3+x+4)+9))(9)","Distribution(ℝ)","Λ(x:ℝ). (maskedGraphD(λ(x:ℝ). x<0,λ(x:ℝ). (x^3+x+4)·(3·x-7)^2+9)((9:ℝ)))[x]"),
	Case("GraphObserverMissingAtRoot","(maskedGraphD(λ(x:ℝ).undefined(𝔹),λ(x:ℝ).x^4+x^2+2))(2)","Distribution(ℝ)","undefined(Distribution(ℝ))"),
	Case("GraphObserverIntegralMass","massD((maskedGraphD(λ(x:ℝ).0<x,λ(x:ℝ).(3*x-7)^2*(x^3+x+4)+9))(9))","ℝ","undefined(ℝ)"),
	Case("GraphObserverMissingPoint","graphFibreD(λ(x:ℝ).x^4+x^2+2,undefined(ℝ))","Distribution(ℝ)","undefined(Distribution(ℝ))"),
	Case("GraphObserverSurfaceCritical","(λ(y:ℝ).λ[x]·δ(x^4+x^2+2)[y]//λ[y])(2)","Distribution(ℝ)","undefined(Distribution(ℝ))"),
	Case("GraphObserverSurfaceEmpty","(λ(y:ℝ).λ[x]·δ(x^4+x^2+2)[y]//λ[y])(1)","Distribution(ℝ)","Λ(x:ℝ). 0"),
	Case("CriticalGraphShifted","densityAtD(pushforwardOnD(λ(x:ℝ).true,λ(x:ℝ).x^4-4*x^3+6*x^2-4*x+2),1)","ℝ","undefined(ℝ)"),
	Case("CriticalGraphFractional","densityAtD(pushforwardOnD(λ(x:ℝ).true,λ(x:ℝ).(3*x-7)^2*(x^3+x+4)+9),9)","ℝ","undefined(ℝ)"),
	Case("CriticalGraphSecondRoot","densityAtD(pushforwardOnD(λ(x:ℝ).1<x,λ(x:ℝ).((x+2)*(x-3))^2+1),1)","ℝ","undefined(ℝ)"),
	Case("CriticalGraphFirstRoot","densityAtD(pushforwardOnD(λ(x:ℝ).x<0,λ(x:ℝ).((x+2)*(x-3))^2+1),1)","ℝ","undefined(ℝ)"),
	Case("CriticalGraphBothExcluded","densityAtD(pushforwardOnD(λ(x:ℝ).5<x,λ(x:ℝ).((x+2)*(x-3))^2+1),1)","ℝ","0"),
	Case("CriticalGraphRegularCompanion","densityAtD(pushforwardOnD(λ(x:ℝ).true,λ(x:ℝ).x^2*(x-1)+7),7)","ℝ","undefined(ℝ)"),
	Case("CriticalGraphCriticalExcluded","densityAtD(pushforwardOnD(λ(x:ℝ).0<x,λ(x:ℝ).x^2*(x-1)+7),7)","ℝ","1"),
	Case("CriticalGraphMissingAtRoot","densityAtD(pushforwardOnD(λ(x:ℝ).undefined(𝔹),λ(x:ℝ).x^4+x^2+2),2)","ℝ","undefined(ℝ)"),
	Case("CriticalGraphFractionalTarget","densityAtD(pushforwardOnD(λ(x:ℝ).true,λ(x:ℝ).(2*x+5)^6+2/3),2/3)","ℝ","undefined(ℝ)"),
	Case("CriticalGraphConstantWindow","densityAtD(pushforwardOnD(λ(x:ℝ).2<x∧x<3,λ(x:ℝ).(3:ℝ)),3)","ℝ","undefined(ℝ)"),
	Case("CriticalGraphZeroWeight","densityAtD(pushforwardOnD(λ(x:ℝ).false,λ(x:ℝ).x^4+x^2+2),2)","ℝ","0"),
	Case("CriticalGraphNonPolynomial","densityAtD(pushforwardOnD(λ(x:ℝ).true,λ(x:ℝ).sin(x)^2),0)","ℝ","(λ(x:ℝ). (∫dx1 λ[x1]·δ(sin(x1)^2)[x])//λ[x])((0:ℝ))"),
	Case("CriticalGraphRepeatedMixed","(λ(y:ℝ).(∫dx λ[x]·δ((3*x-7)^2*(x^3+x+4)+9)[y])//λ[y])(9)","ℝ","undefined(ℝ)"),
	Case("CriticalGraphScaledZero","densityAtD(scaleD(0,pushforwardOnD(λ(x:ℝ).true,λ(x:ℝ).x^4+x^2+2)),2)","ℝ","undefined(ℝ)"),
	Case("CriticalGraphIrrational","densityAtD(pushforwardOnD(λ(x:ℝ).true,λ(x:ℝ).(x^2-2)^2),0)","ℝ","(λ(x:ℝ). (∫dx1 λ[x1]·δ((x1^2-2)^2)[x])//λ[x])((0:ℝ))"),
	Case("EmptyGraphQuarticGap","densityAtD(pushforwardOnD(λ(x:ℝ).true,λ(x:ℝ).x^4+x^2+2),1)","ℝ","0"),
	Case("EmptyGraphShiftedQuartic","densityAtD(pushforwardOnD(λ(x:ℝ).true,λ(x:ℝ).x^4-4*x^3+6*x^2-4*x+2),0)","ℝ","0"),
	Case("EmptyGraphBelowMaximum","densityAtD(pushforwardOnD(λ(x:ℝ).true,λ(x:ℝ).-x^4-x^2),3)","ℝ","0"),
	Case("EmptyGraphVaryingPredicate","λ(p:ℝ→𝔹).densityAtD(pushforwardOnD(p,λ(x:ℝ).x^4+x^2+2),1)","(ℝ→𝔹)→ℝ","λ(p:ℝ→𝔹). (0:ℝ)"),
	Case("EmptyGraphMissingPredicate","densityAtD(pushforwardOnD(undefined(ℝ→𝔹),λ(x:ℝ).x^4+x^2+2),1)","ℝ","undefined(ℝ)"),
	Case("EmptyGraphMissingWeights","densityAtD(pushforwardOnD(λ(x:ℝ).undefined(𝔹),λ(x:ℝ).x^4+x^2+2),1)","ℝ","0"),
	Case("EmptyGraphEndpoint","densityAtD(pushforwardOnD(λ(x:ℝ).true,λ(x:ℝ).x^4+x^2+2),2)","ℝ","undefined(ℝ)"),
	Case("EmptyGraphInside","densityAtD(pushforwardOnD(λ(x:ℝ).true,λ(x:ℝ).x^4+x^2+2),3)","ℝ","(λ(x:ℝ). (∫dx1 λ[x1]·δ(x1^4+x1^2+2)[x])//λ[x])((3:ℝ))"),
	Case("EmptyGraphPartialMap","densityAtD(pushforwardOnD(λ(x:ℝ).true,λ(x:ℝ).abs(1/x)+3),1)","ℝ","undefined(ℝ)"),
	Case("EmptyGraphUnknownMap","λ(h:ℝ→ℝ).densityAtD(pushforwardOnD(λ(x:ℝ).true,λ(x:ℝ).abs(h(x))+3),1)","(ℝ→ℝ)→ℝ","λ(h:ℝ→ℝ). (λ(x:ℝ). ((pushforwardOnD(λ(x:ℝ). true,λ(x:ℝ). abs(h(x))+3))[x])//λ[x])((1:ℝ))"),
	Case("EmptyGraphBareIntegral","(λ(y:ℝ).(∫dx λ[x]·δ(x^4+x^2+2)[y])//λ[y])(1)","ℝ","0"),
	Case("EmptyGraphOverlap","densityAtD(addD(pushforwardOnD(λ(x:ℝ).true,λ(x:ℝ).x^4+x^2+2),lebesgueD()),1)","ℝ","1"),
	Case("EmptyGraphMissingPoint","densityAtD(pushforwardOnD(λ(x:ℝ).true,λ(x:ℝ).x^4+x^2+2),undefined(ℝ))","ℝ","undefined(ℝ)"),
	Case("CountedAffineScaledSine","densityAtD(addD(δ((2:ℝ)),pushforwardOnD(λ(x:ℝ).true,λ(x:ℝ).2·sin(x))),2)","ℝ","undefined(ℝ)"),
	Case("CountedAffineTranslatedCos","densityAtD(addD(δ((2:ℝ)),pushforwardOnD(λ(x:ℝ).true,λ(x:ℝ).cos(x)+3)),2)","ℝ","undefined(ℝ)"),
	Case("CountedAffineReflectedSine","densityAtD(addD(δ((2:ℝ)),pushforwardOnD(λ(x:ℝ).true,λ(x:ℝ).1-2·sin(x))),2)","ℝ","undefined(ℝ)"),
	Case("CountedAffineInputScale","λ(a:ℝ).densityAtD(addD(δ((2:ℝ)),pushforwardOnD(λ(x:ℝ).true,λ(x:ℝ).sin(exp(a)·x))),2)","ℝ→ℝ","λ(a:ℝ). undefined(ℝ)"),
	Case("CountedAffineCapturedOffset","λ(h:ℝ→ℝ).λ(a:ℝ).densityAtD(addD(δ((2:ℝ)),pushforwardOnD(λ(x:ℝ).true,λ(x:ℝ).h(a)+cos(x))),2)","(ℝ→ℝ)→ℝ→ℝ","λ(h:ℝ→ℝ). λ(a:ℝ). undefined(ℝ)"),
	Case("CountedAffineCapturedInverse","λ(a:ℝ).densityAtD(addD(δ((2:ℝ)),pushforwardOnD(λ(x:ℝ).true,λ(x:ℝ).sin(x)·(1/a))),2)","ℝ→ℝ","λ(a:ℝ). undefined(ℝ)"),
	Case("CountedAffineMaybeZero","λ(a:ℝ).densityAtD(addD(δ((2:ℝ)),pushforwardOnD(λ(x:ℝ).true,λ(x:ℝ).a·cos(x))),2)","ℝ→ℝ","λ(a:ℝ). (λ(x:ℝ). (δ(2)[x]+(pushforwardOnD(λ(x:ℝ). true,λ(x:ℝ). a·cos(x)))[x])//λ[x])((2:ℝ))"),
	Case("CountedAffineFlatZero","densityAtD(addD(δ((2:ℝ)),pushforwardOnD(λ(x:ℝ).true,λ(x:ℝ).0·cos(x))),2)","ℝ","(λ(x:ℝ). (δ(2)[x]+(∫dx1 λ[x1]·δ((0:ℝ))[x]))//λ[x])((2:ℝ))"),
	Case("CountedAffineDependentFactor","densityAtD(addD(δ((2:ℝ)),pushforwardOnD(λ(x:ℝ).true,λ(x:ℝ).(1+x)·sin(x))),2)","ℝ","(λ(x:ℝ). (δ(2)[x]+(∫dx1 λ[x1]·δ((x1+1)·sin(x1))[x]))//λ[x])((2:ℝ))"),
	Case("CountedAffineGuardScale","λ(a:ℝ).densityAtD(addD(δ((2:ℝ)),pushforwardOnD(λ(x:ℝ).true,λ(x:ℝ).guard(a<1,exp(a))·sin(x))),2)","ℝ→ℝ","λ(a:ℝ). undefined(ℝ)"),
	Case("CountedAffineTwoBranches","λ(a:ℝ).densityAtD(addD(δ((2:ℝ)),pushforwardOnD(λ(x:ℝ).true,λ(x:ℝ).if x<0 then 3·sin(x)+a else cos(x)-2)),2)","ℝ→ℝ","λ(a:ℝ). undefined(ℝ)"),
	Case("CountedAffineNestedPartial","densityAtD(addD(δ((2:ℝ)),pushforwardOnD(λ(x:ℝ).true,λ(x:ℝ).log(sqrt(x^2-x)))),2)","ℝ","undefined(ℝ)"),
	Case("CountedAffineBothPartial","λ(a:ℝ).densityAtD(addD(δ((2:ℝ)),pushforwardOnD(λ(x:ℝ).true,λ(x:ℝ).guard(a≠0,(1/a)·abs(sin(x)) + a))),2)","ℝ→ℝ","λ(a:ℝ). undefined(ℝ)"),
	Case("CountedAffineCancellation","densityAtD(addD(δ((2:ℝ)),addD(pushforwardOnD(λ(x:ℝ).true,λ(x:ℝ).3·sin(x)-1),scaleD(-1,δ((2:ℝ))))),2)","ℝ","(λ(x:ℝ). (∫dx1 λ[x1]·δ(3·sin(x1)-1)[x])//λ[x])((2:ℝ))"),
	Case("CountedAffineZeroPartial","λ(y:ℝ).densityAtD(scaleD(0,pushforwardOnD(λ(x:ℝ).true,λ(x:ℝ).log(sqrt(x^2-x)))),y)","ℝ→ℝ","λ(y:ℝ). undefined(ℝ)"),
	Case("CountedPiecePolynomial","densityAtD(addD(δ((0:ℝ)),pushforwardOnD(λ(x:ℝ).true,λ(x:ℝ).if x<0 then x^2+1 else x-2)),0)","ℝ","undefined(ℝ)"),
	Case("CountedPiecePeriodic","densityAtD(addD(δ((0:ℝ)),pushforwardOnD(λ(x:ℝ).true,λ(x:ℝ).if x<0 then sin(x) else x^3)),0)","ℝ","undefined(ℝ)"),
	Case("CountedPieceDiscontinuity","densityAtD(addD(δ((-2:ℝ)),pushforwardOnD(λ(x:ℝ).true,λ(x:ℝ).if x<0 then x^2+1 else x-2)),-2)","ℝ","undefined(ℝ)"),
	Case("CountedPieceMasked","densityAtD(addD(δ((1:ℝ)),pushforwardOnD(λ(x:ℝ).true,λ(x:ℝ).[x<0]·sin(x)+[¬(x<0)]·(x^3))),1)","ℝ","undefined(ℝ)"),
	Case("CountedPieceReversed","densityAtD(addD(δ((1:ℝ)),pushforwardOnD(λ(x:ℝ).true,λ(x:ℝ).[¬(x<0)]·sin(x)+[x<0]·(x^3))),1)","ℝ","undefined(ℝ)"),
	Case("CountedPieceShared","densityAtD(addD(δ((0:ℝ)),pushforwardOnD(λ(x:ℝ).true,λ(x:ℝ).if x<0 then sin(x^3-x) else cos(x^3-x))),0)","ℝ","undefined(ℝ)"),
	Case("CountedPieceGuarded","densityAtD(addD(δ((0:ℝ)),pushforwardOnD(λ(x:ℝ).true,λ(x:ℝ).guard(x≠0,sin(x^2)))),0)","ℝ","undefined(ℝ)"),
	Case("CountedPieceNoneArm","densityAtD(addD(δ((-1:ℝ)),pushforwardOnD(λ(x:ℝ).true,λ(x:ℝ).if x<0 then sin(x) else undefined(ℝ))),-1)","ℝ","undefined(ℝ)"),
	Case("CountedPieceAllMissing","densityAtD(addD(δ((0:ℝ)),pushforwardOnD(λ(x:ℝ).true,λ(x:ℝ).undefined(ℝ))),0)","ℝ","undefined(ℝ)"),
	Case("CountedPiecePartialTest","densityAtD(addD(δ((1:ℝ)),pushforwardOnD(λ(x:ℝ).true,λ(x:ℝ).if guard(x≠0,x<1) then x^2 else cos(x))),1)","ℝ","undefined(ℝ)"),
	Case("CountedPieceNested","densityAtD(addD(δ((1:ℝ)),pushforwardOnD(λ(x:ℝ).true,λ(x:ℝ).if x<0 then guard(x≠-1,sin(x)) else if x<1 then x^3 else cos(x))),1)","ℝ","undefined(ℝ)"),
	Case("CountedPieceCancellation","densityAtD(addD(δ((2:ℝ)),addD(pushforwardOnD(λ(x:ℝ).true,λ(x:ℝ).if x<0 then sin(x) else x^3),scaleD(-1,δ((2:ℝ))))),2)","ℝ","(λ(x:ℝ). (∫dx1 λ[x1]·δ([x1<0]·sin(x1)+[0≤x1]·x1^3)[x])//λ[x])((2:ℝ))"),
	Case("CountedPieceIversonZero","densityAtD(addD(δ((0:ℝ)),pushforwardOnD(λ(x:ℝ).true,λ(x:ℝ).[x<0]·sin(x))),0)","ℝ","(λ(x:ℝ). (δ(0)[x]+(∫dx1 λ[x1]·δ([x1<0]·sin(x1))[x]))//λ[x])((0:ℝ))"),
	Case("CountedPieceConstantGuard","densityAtD(addD(δ((7:ℝ)),pushforwardOnD(λ(x:ℝ).true,λ(x:ℝ).guard(x≠0,(7:ℝ)))),7)","ℝ","(λ(x:ℝ). (δ(7)[x]+(pushforwardOnD(λ(x:ℝ). true,λ(x:{x:ℝ | x≠0}). (7:ℝ)))[x])//λ[x])((7:ℝ))"),
	Case("CountedPieceUnknownPredicate","λ(p:ℝ→𝔹).densityAtD(addD(δ((0:ℝ)),pushforwardOnD(λ(x:ℝ).true,λ(x:ℝ).if p(x) then x^2 else cos(x))),0)","(ℝ→𝔹)→ℝ","λ(p:ℝ→𝔹). undefined(ℝ)"),
	Case("CountedPiecePartialWave","λ(y:ℝ).densityAtD(scaleD(0,pushforwardOnD(λ(x:ℝ).true,λ(x:ℝ).guard(x≠0,sin(x^2)))),y)","ℝ→ℝ","λ(y:ℝ). undefined(ℝ)"),
	Case("CountableGraphSine","densityAtD(addD(pushforwardOnD(λ(x:ℝ).true,λ(x:ℝ).sin(x)),δ((1:ℝ))),1)","ℝ","undefined(ℝ)"),
	Case("CountableGraphCosine","densityAtD(addD(pushforwardOnD(λ(x:ℝ).true,λ(x:ℝ).cos(x)),δ((0:ℝ))),0)","ℝ","undefined(ℝ)"),
	Case("CountableGraphWavePolynomial","densityAtD(addD(pushforwardOnD(λ(x:ℝ).true,λ(x:ℝ).sin(x^3-x)),δ((0:ℝ))),0)","ℝ","undefined(ℝ)"),
	Case("CountableGraphComposed","densityAtD(addD(pushforwardOnD(λ(x:ℝ).true,λ(x:ℝ).cos(sin(x^2+x))),δ((-1:ℝ))),-1)","ℝ","undefined(ℝ)"),
	Case("CountableGraphExponential","densityAtD(addD(pushforwardOnD(λ(x:ℝ).true,λ(x:ℝ).exp(x^5-x)),δ((1:ℝ))),1)","ℝ","undefined(ℝ)"),
	Case("CountableGraphHyperbolic","densityAtD(addD(pushforwardOnD(λ(x:ℝ).true,λ(x:ℝ).sinh(x)),δ((0:ℝ))),0)","ℝ","undefined(ℝ)"),
	Case("CountableGraphLogarithm","densityAtD(addD(pushforwardOnD(λ(x:ℝ).true,λ(x:ℝ).log(x)),δ((0:ℝ))),0)","ℝ","undefined(ℝ)"),
	Case("CountableGraphSquareRoot","densityAtD(addD(pushforwardOnD(λ(x:ℝ).true,λ(x:ℝ).sqrt(x)),δ((0:ℝ))),0)","ℝ","undefined(ℝ)"),
	Case("CountableGraphAbsolute","densityAtD(addD(pushforwardOnD(λ(x:ℝ).true,λ(x:ℝ).|x|),δ((1:ℝ))),1)","ℝ","undefined(ℝ)"),
	Case("CountableGraphReciprocal","densityAtD(addD(pushforwardOnD(λ(x:ℝ).true,λ(x:ℝ).1/x),δ((0:ℝ))),0)","ℝ","undefined(ℝ)"),
	Case("CountableGraphMissingGuard","densityAtD(addD(pushforwardOnD(undefined(ℝ→𝔹),λ(x:ℝ).sin(x)),δ((0:ℝ))),0)","ℝ","undefined(ℝ)"),
	Case("CountableGraphCancelled","densityAtD(addD(δ((1:ℝ)),addD(pushforwardOnD(λ(x:ℝ).true,λ(x:ℝ).sin(x)),scaleD(-1,δ((1:ℝ))))),1)","ℝ","(λ(x:ℝ). (∫dx1 λ[x1]·δ(sin(x1))[x])//λ[x])((1:ℝ))"),
	Case("CountableGraphSinExp","densityAtD(addD(pushforwardOnD(λ(x:ℝ).true,λ(x:ℝ).sin(exp(x))),δ((0:ℝ))),0)","ℝ","undefined(ℝ)"),
	Case("CountableGraphConstant","densityAtD(addD(pushforwardOnD(λ(x:ℝ).true,λ(x:ℝ).sin((0:ℝ))),δ((0:ℝ))),0)","ℝ","(λ(x:ℝ). ((∫dx1 λ[x1]·δ((0:ℝ))[x])+δ(0)[x])//λ[x])((0:ℝ))"),
	Case("CountableGraphUnknown","λ(f:ℝ→ℝ).densityAtD(addD(pushforwardOnD(λ(x:ℝ).true,λ(x:ℝ).sin(f(x))),δ((0:ℝ))),0)","(ℝ→ℝ)→ℝ","λ(f:ℝ→ℝ). (λ(x:ℝ). ((pushforwardOnD(λ(x:ℝ). true,λ(x:ℝ). sin(f(x))))[x]+δ(0)[x])//λ[x])((0:ℝ))"),
	Case("CountableGraphPeriodicZero","λ(y:ℝ).densityAtD(scaleD(0,pushforwardOnD(λ(x:ℝ).true,λ(x:ℝ).sin(x))),y)","ℝ→ℝ","λ(y:ℝ). 0·((∫dx λ[x]·δ(sin(x))[y])//λ[y])"),
	Case("CountableGraphFlatSide","densityAtD(addD(pushforwardOnD(λ(x:ℝ).true,λ(x:ℝ).[0<x]·sin(x)),δ((0:ℝ))),0)","ℝ","(λ(x:ℝ). ((∫dx1 λ[x1]·δ([0<x1]·sin(x1))[x])+δ(0)[x])//λ[x])((0:ℝ))"),
	Case("NullFibrePolyCubicCritical","densityAtD(scaleD(0,pushforwardOnD(λ(x:ℝ).true,λ(x:ℝ).x^3)),0)","ℝ","undefined(ℝ)"),
	Case("NullFibrePolyCubicRegular","densityAtD(scaleD(0,pushforwardOnD(λ(x:ℝ).true,λ(x:ℝ).x^3)),8)","ℝ","0"),
	Case("NullFibrePolyCubicQuery","λ(y:ℝ).densityAtD(scaleD(0,pushforwardOnD(λ(x:ℝ).true,λ(x:ℝ).x^3)),y)","ℝ→ℝ","λ(y:{y:ℝ | cbrt(y)≠0}). (0:ℝ)"),
	Case("NullFibrePolyCubicSigned","densityAtD(scaleD(-3,pushforwardOnD(λ(x:ℝ).true,λ(x:ℝ).x^3)),8)","ℝ","-1/4"),
	Case("NullFibrePolyCubicMixed","densityAtD(addD(δ((8:ℝ)),pushforwardOnD(λ(x:ℝ).true,λ(x:ℝ).x^3)),8)","ℝ","undefined(ℝ)"),
	Case("NullFibrePolyCubicCancelled","densityAtD(addD(δ((8:ℝ)),addD(pushforwardOnD(λ(x:ℝ).true,λ(x:ℝ).x^3),scaleD(-1,δ((8:ℝ))))),8)","ℝ","1/12"),
	Case("NullFibrePolySecondProbe","densityAtD(addD(pushforwardOnD(λ(x:ℝ).true,λ(x:ℝ).x^3-x),δ((3:ℝ))),3)","ℝ","undefined(ℝ)"),
	Case("NullFibrePolyMultipleProbes","densityAtD(addD(pushforwardOnD(λ(x:ℝ).true,λ(x:ℝ).(x*(x-1)*(x-2)*(x-3))),δ((0:ℝ))),0)","ℝ","undefined(ℝ)"),
	Case("NullFibrePolyUnknownRegular","densityAtD(addD(δ((2:ℝ)),addD(pushforwardOnD(λ(x:ℝ).true,λ(x:ℝ).x^4+x),scaleD(-1,δ((2:ℝ))))),2)","ℝ","(λ(x:ℝ). (∫dx1 λ[x1]·δ(x1^4+x1)[x])//λ[x])((2:ℝ))"),
	Case("NullFibrePolyPartialGuard","densityAtD(addD(pushforwardOnD(λ(x:ℝ).guard(x≠0,x<3),λ(x:ℝ).x^3-x),δ((1:ℝ))),1)","ℝ","undefined(ℝ)"),
	Case("NullFibrePolyMissingGuard","densityAtD(addD(pushforwardOnD(undefined(ℝ→𝔹),λ(x:ℝ).x^3-x),δ((1:ℝ))),1)","ℝ","undefined(ℝ)"),
	Case("NullFibrePolyScaledCoefficient","densityAtD(addD(pushforwardOnD(λ(x:ℝ).true,λ(x:ℝ).3/2*x^5-x),δ((0:ℝ))),0)","ℝ","undefined(ℝ)"),
	Case("NullFibrePolyConstantControl","densityAtD(addD(pushforwardOnD(λ(x:ℝ).true,λ(x:ℝ).(2:ℝ)),δ((0:ℝ))),0)","ℝ","(λ(x:ℝ). ((∫dx1 λ[x1]·δ((2:ℝ))[x])+δ(0)[x])//λ[x])((0:ℝ))"),
	Case("NullFibrePolyOpaqueMap","λ(f:ℝ→ℝ).densityAtD(addD(pushforwardOnD(λ(x:ℝ).true,f),δ((0:ℝ))),0)","(ℝ→ℝ)→ℝ","λ(f:ℝ→ℝ). (λ(x:ℝ). ((pushforwardOnD(λ(x:ℝ). true,f))[x]+δ(0)[x])//λ[x])((0:ℝ))"),
	Case("NullFibrePolyHigherDegree","densityAtD(addD(pushforwardOnD(λ(x:ℝ).true,λ(x:ℝ).x^16-x),δ((0:ℝ))),0)","ℝ","undefined(ℝ)"),
	Case("RetainedRadiusZeroCritical","densityAtD(scaleD(0,pushforwardOnD(λ(z:ℝ).true,λ(z:ℝ).z²)),0)","ℝ","undefined(ℝ)"),
	Case("RetainedRadiusZeroPositive","densityAtD(scaleD(0,pushforwardOnD(λ(z:ℝ).true,λ(z:ℝ).z²)),4)","ℝ","0"),
	Case("RetainedRadiusZeroNegative","densityAtD(scaleD(0,pushforwardOnD(λ(z:ℝ).true,λ(z:ℝ).z²)),-1)","ℝ","0"),
	Case("RetainedRadiusZeroCurve","λ(y:ℝ).densityAtD(scaleD(0,pushforwardOnD(λ(z:ℝ).true,λ(z:ℝ).z²)),y)","ℝ→ℝ","λ(y:{y:ℝ | y≠0}). (0:ℝ)"),
	Case("RetainedRadiusVariableScale","λ(r:ℝ).densityAtD(scaleD(r,pushforwardOnD(λ(z:ℝ).true,λ(z:ℝ).z²)),4)","ℝ→ℝ","λ(r:ℝ). r·(1/2)"),
	Case("RetainedRadiusMixedHit","densityAtD(addD(δ((1:ℝ)),pushforwardOnD(λ(z:ℝ).true,λ(z:ℝ).z²)),1)","ℝ","undefined(ℝ)"),
	Case("RetainedRadiusMixedRegular","densityAtD(addD(δ((1:ℝ)),pushforwardOnD(λ(z:ℝ).true,λ(z:ℝ).z²)),4)","ℝ","1/2"),
	Case("RetainedRadiusMixedCritical","densityAtD(addD(δ((1:ℝ)),pushforwardOnD(λ(z:ℝ).true,λ(z:ℝ).z²)),0)","ℝ","undefined(ℝ)"),
	Case("RetainedRadiusCancelledHit","densityAtD(addD(δ((1:ℝ)),addD(pushforwardOnD(λ(z:ℝ).true,λ(z:ℝ).z²),scaleD(-1,δ((1:ℝ))))),1)","ℝ","1"),
	Case("RetainedRadiusCancelledCritical","densityAtD(addD(δ((1:ℝ)),addD(pushforwardOnD(λ(z:ℝ).true,λ(z:ℝ).z²),scaleD(-1,δ((1:ℝ))))),0)","ℝ","undefined(ℝ)"),
	Case("RetainedRadiusOppositeChartsAtCritical","densityAtD(addD(pushforwardOnD(λ(z:ℝ).true,λ(z:ℝ).z²),scaleD(-1,pushforwardOnD(λ(z:ℝ).true,λ(z:ℝ).z²))),0)","ℝ","undefined(ℝ)"),
	Case("RetainedRadiusUnknownSheets","λ(r:ℝ→ℝ).densityAtD(addD(δ((1:ℝ)),radiusImageD(0,r)),3)","(ℝ→ℝ)→ℝ","λ(r:ℝ→ℝ). (λ(x:ℝ). ((radiusImageD((0:ℝ),r))[x])//λ[x])((3:ℝ))"),
	Case("RetainedRadiusMissingRadius","densityAtD(scaleD(0,radiusImageD(0,undefined(ℝ→ℝ))),1)","ℝ","undefined(ℝ)"),
	Case("RetainedRadiusMissingCenter","densityAtD(scaleD(0,radiusImageD(undefined(ℝ),λ(x:ℝ).sqrt(x))),4)","ℝ","undefined(ℝ)"),
	Case("RetainedRadiusMissingQuery","densityAtD(addD(δ((1:ℝ)),pushforwardOnD(λ(z:ℝ).true,λ(z:ℝ).z²)),undefined(ℝ))","ℝ","undefined(ℝ)"),
	Case("RankedDensityLebesgue","λ(k:ℕ).densityAtD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n≤1 then lebesgueD() else addD(scaleD(1/2,f(n sub 1)),scaleD(1/2,f(n sub 2))))(k),7)","ℕ→ℝ","λ(k:ℕ). (1:ℝ)"),
	Case("RankedDensityPuncture","densityAtD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n≤1 then (Λz. [z≠0]·λ[z]) else addD(scaleD(1/2,f(n sub 1)),scaleD(1/2,f(n sub 2))))(1000000),0)","ℝ","0"),
	Case("RankedDensityOffPuncture","densityAtD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n≤1 then (Λz. [z≠0]·λ[z]) else addD(scaleD(1/2,f(n sub 1)),scaleD(1/2,f(n sub 2))))(1000000),3)","ℝ","1"),
	Case("RankedDensitySurvivingAtom","densityAtD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n≤1 then addD(δ((0:ℝ)),scaleD((n:ℝ),lebesgueD())) else addD(scaleD(1,f(n sub 1)),scaleD(-1,f(n sub 2))))(64),0)","ℝ","undefined(ℝ)"),
	Case("RankedDensityCancelledAtom","densityAtD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n≤1 then addD(δ((0:ℝ)),scaleD((n:ℝ),lebesgueD())) else addD(scaleD(1,f(n sub 1)),scaleD(-1,f(n sub 2))))(65),0)","ℝ","-1"),
	Case("RankedDensityAwayFromAtom","densityAtD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n≤1 then addD(δ((0:ℝ)),scaleD((n:ℝ),lebesgueD())) else addD(scaleD(1,f(n sub 1)),scaleD(-1,f(n sub 2))))(65),3)","ℝ","-1"),
	Case("RankedDensityBeforeRank","densityAtD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n≤1 then addD(δ((0:ℝ)),scaleD((n:ℝ),lebesgueD())) else addD(scaleD(1,f(n sub 1)),scaleD(-1,f(n sub 2))))(2),0)","ℝ","1"),
	Case("RankedDensityVaryingChart","λ(k:ℕ).densityAtD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n≤1 then scaleD((n:ℝ),lebesgueD()) else addD(scaleD(1/2,f(n sub 1)),scaleD(1/2,f(n sub 2))))(k),1)","ℕ→ℝ","λ(k:ℕ). (-2/3·(-1/2)^k+2/3:ℝ)"),
	Case("RankedDensityAtStateAtom","densityAtD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n≤1 then δ((n:ℝ)) else addD(scaleD(1/2,f(n sub 1)),scaleD(1/2,f(n sub 2))))(64),0)","ℝ","undefined(ℝ)"),
	Case("RankedDensityAwayFromStateAtom","densityAtD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n≤1 then δ((n:ℝ)) else addD(scaleD(1/2,f(n sub 1)),scaleD(1/2,f(n sub 2))))(64),2)","ℝ","0"),
	Case("RankedDensityMissingPoint","densityAtD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n≤1 then lebesgueD() else addD(scaleD(1/2,f(n sub 1)),scaleD(1/2,f(n sub 2))))(64),undefined(ℝ))","ℝ","undefined(ℝ)"),
	Case("RankedDensityMissingState","densityAtD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n≤1 then lebesgueD() else addD(scaleD(1/2,f(n sub 1)),scaleD(1/2,f(n sub 2))))(undefined(ℕ)),1)","ℝ","undefined(ℝ)"),
	Case("RankedDensityReversed","densityAtD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if 1<n then addD(scaleD(1/2,f(n sub 1)),scaleD(1/2,f(n sub 2))) else (Λz. [z≠0]·λ[z]))(1000000),1)","ℝ","1"),
	Case("RankedDensityWeightedAtom","densityAtD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n≤1 then weightD(λ(z:ℝ).z,δ((0:ℝ))) else addD(scaleD(1/2,f(n sub 1)),scaleD(1/2,f(n sub 2))))(1000000),0)","ℝ","0"),
	Case("RankedDensityRegularOrigin","λ(k:ℕ).densityAtD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n≤1 then addD(δ((0:ℝ)),lebesgueD()) else addD(scaleD(1/2,f(n sub 1)),scaleD(1/2,f(n sub 2))))(k),2)","ℕ→ℝ","λ(k:ℕ). (1:ℝ)"),
	Case("RankedMassReversed","massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if 1<n then addD(scaleD(1/4,f(n sub 2)),scaleD(1/2,f(n sub 1))) else δ((n:ℝ)))(64))","ℝ","3472236254411/2305843009213693952"),
	Case("RankedMassCapturedSeed","λ(a:ℝ).massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n≤1 then scaleD(a,δ((n:ℝ))) else addD(scaleD(1/2,f(n sub 1)),scaleD(1/2,f(n sub 2))))(1000))","ℝ→ℝ","λ(a:ℝ). a"),
	Case("RankedMassMissingInput","massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n≤1 then δ((n:ℝ)) else addD(scaleD(1/2,f(n sub 1)),scaleD(1/4,f(n sub 2))))(undefined(ℕ)))","ℝ","undefined(ℝ)"),
	Case("RankedMassMissingExit","massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n≤1 then undefined(Distribution(ℝ)) else addD(scaleD(1/2,f(n sub 1)),scaleD(1/2,f(n sub 2))))(100))","ℝ",""),
	Case("RankedMassOpenUnderflow","λ(k:ℕ).massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n=0 then δ((n:ℝ)) else addD(scaleD(1/2,f(n sub 1)),scaleD(1/4,f(n sub 2))))(k))","ℕ→ℝ",""),
	Case("RankedMassStationary","massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n≤1 then δ((n:ℝ)) else addD(scaleD(1/2,f(n sub 0)),scaleD(1/4,f(n sub 2))))(3))","ℝ",""),
	Case("RankedMassIncreasing","massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n≤1 then δ((n:ℝ)) else addD(scaleD(1/2,f(n sub 1)),scaleD(1/4,f(n+1))))(3))","ℝ",""),
	Case("RankedMassChart","massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n≤1 then Λx. [0≤x≤2]·λ[x] else addD(scaleD(1/2,f(n sub 1)),scaleD(1/2,f(n sub 2))))(1000))","ℝ","2"),
	Case("StrictObserverMissingScale","massD(scaleD(undefined(ℝ),(μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n≤1 then δ((n:ℝ)) else addD(scaleD(1/2,f(n sub 1)),scaleD(1/2,f(n sub 2))))(1000000)))","ℝ","undefined(ℝ)"),
	Case("StrictObserverNestedMass","massD(weightD(λ(x:ℝ).1,scaleD(4,weightD(undefined(ℝ→ℝ),(μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n≤1 then δ((n:ℝ)) else addD(scaleD(1/2,f(n sub 1)),scaleD(1/2,f(n sub 2))))(1000000)))))","ℝ","undefined(ℝ)"),
	Case("StrictObserverNestedDensity","densityAtD(scaleD(-2,bindD(weightD(undefined(ℝ→ℝ),(μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n≤1 then δ((n:ℝ)) else addD(scaleD(1/2,f(n sub 1)),scaleD(1/2,f(n sub 2))))(1000000)),λ(z:ℝ).δ(z+1))),0)","ℝ","undefined(ℝ)"),
	Case("StrictObserverIntoNaturals","massD(weightD(λ(n:ℕ).(n:ℝ),bindD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n≤1 then δ((n:ℝ)) else addD(scaleD(1/2,f(n sub 1)),scaleD(1/2,f(n sub 2))))(1000000),undefined(ℝ→Distribution(ℕ)))))","ℝ","undefined(ℝ)"),
	Case("StrictObserverBackToReal","densityAtD(bindD(bindD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n≤1 then δ((n:ℝ)) else addD(scaleD(1/2,f(n sub 1)),scaleD(1/2,f(n sub 2))))(1000000),undefined(ℝ→Distribution(ℕ))),λ(n:ℕ).δ((n:ℝ))),0)","ℝ","undefined(ℝ)"),
	Case("StrictObserverNestedDistributions","massD(bindD(bindD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n≤1 then δ((n:ℝ)) else addD(scaleD(1/2,f(n sub 1)),scaleD(1/2,f(n sub 2))))(1000000),undefined(ℝ→Distribution(Distribution(ℝ)))),λ(z:Distribution(ℝ)).z))","ℝ","undefined(ℝ)"),
	Case("StrictObserverMissingQuery","densityAtD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n≤1 then δ((n:ℝ)) else addD(scaleD(1/2,f(n sub 1)),scaleD(1/2,f(n sub 2))))(1000000),undefined(ℝ))","ℝ","undefined(ℝ)"),
	Case("StrictObserverMissingPoint","λ(d:Distribution(ℝ)).densityAtD(d,undefined(ℝ))","Distribution(ℝ)→ℝ","λ(d:Distribution(ℝ)). undefined(ℝ)"),
	Case("StrictObserverPresentZero","massD(weightD(λ(x:ℝ).(0:ℝ),δ((1:ℝ))))","ℝ","0"),
	Case("StrictMixtureFreeWeight","λ(d:Distribution(ℝ)).weightD(undefined(ℝ→ℝ),d)","Distribution(ℝ)→Distribution(ℝ)","λ(d:Distribution(ℝ)). undefined(Distribution(ℝ))"),
	Case("StrictMixtureFreeScale","λ(d:Distribution(ℝ)).scaleD(undefined(ℝ),d)","Distribution(ℝ)→Distribution(ℝ)","λ(d:Distribution(ℝ)). undefined(Distribution(ℝ))"),
	Case("StrictMixtureBoundToReal","λ(d:Distribution(ℕ)).bindD(d,undefined(ℕ→Distribution(ℝ)))","Distribution(ℕ)→Distribution(ℝ)","λ(d:Distribution(ℕ)). undefined(Distribution(ℝ))"),
	Case("StrictMixtureBoundToNat","λ(d:Distribution(ℝ)).bindD(d,undefined(ℝ→Distribution(ℕ)))","Distribution(ℝ)→Distribution(ℕ)","λ(d:Distribution(ℝ)). undefined(Distribution(ℕ))"),
	Case("StrictMixtureBothMissing","bindD(undefined(Distribution(ℕ)),undefined(ℕ→Distribution(ℝ)))","Distribution(ℝ)","undefined(Distribution(ℝ))"),
	Case("StrictMixturePartialBodyZero","massD(weightD(λ(x:ℝ).undefined(ℝ),zeroD(ℝ)))","ℝ","0"),
	Case("StrictMixturePartialBodyDirac","massD(weightD(λ(x:ℝ).undefined(ℝ),δ((0:ℝ))))","ℝ","undefined(ℝ)"),
	Case("StrictMixtureDeadKernel","massD(bindD(zeroD(ℝ),λ(x:ℝ).undefined(Distribution(ℕ))))","ℝ","0"),
	Case("StrictMixtureFreeObserved","λ(d:Distribution(ℝ)).massD(weightD(undefined(ℝ→ℝ),d))","Distribution(ℝ)→ℝ","λ(d:Distribution(ℝ)). undefined(ℝ)"),
	Case("RankedTestMoment","λ(k:ℕ).massD(weightD(λ(y:ℝ).y,(μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n≤1 then δ((n:ℝ)) else addD(scaleD(1/2,f(n sub 1)),scaleD(1/2,f(n sub 2))))(k)))","ℕ→ℝ","λ(k:ℕ). (-2/3·(-1/2)^k+2/3:ℝ)"),
	Case("RankedTestMoment64","massD(weightD(λ(y:ℝ).y,(μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n≤1 then δ((n:ℝ)) else addD(scaleD(1/2,f(n sub 1)),scaleD(1/2,f(n sub 2))))(64)))","ℝ","6148914691236517205/9223372036854775808"),
	Case("RankedTestMassThree","massD(weightD(λ(y:ℝ).(3:ℝ),(μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n≤1 then δ((n:ℝ)) else addD(scaleD(1/2,f(n sub 1)),scaleD(1/2,f(n sub 2))))(1000000)))","ℝ","3"),
	Case("RankedTestSquareShift","λ(k:ℕ).massD(weightD(λ(y:ℝ).y^2,bindD((μ(f:ℕ→Distribution(ℕ)).λ(n:ℕ).if n≤1 then δ(n) else addD(scaleD(1/2,f(n sub 1)),scaleD(1/2,f(n sub 2))))(k),λ(u:ℕ).δ((u:ℝ)+1))))","ℕ→ℝ","λ(k:ℕ). (-2·(-1/2)^k+3:ℝ)"),
	Case("RankedTestIntegral","λ(k:ℕ). ∫dy y·((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n≤1 then δ((n:ℝ)) else addD(scaleD(1/2,f(n sub 1)),scaleD(1/2,f(n sub 2))))(k))[y]","ℕ→ℝ","λ(k:ℕ). (-2/3·(-1/2)^k+2/3:ℝ)"),
	Case("RankedTestBindNat","λ(k:ℕ).massD(weightD(λ(u:ℕ).(u:ℝ),bindD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n≤1 then δ((n:ℝ)) else addD(scaleD(1/2,f(n sub 1)),scaleD(1/2,f(n sub 2))))(k),λ(y:ℝ).δ((2:ℕ)))))","ℕ→ℝ","λ(k:ℕ). (2:ℝ)"),
	Case("RankedTestTwoWeights","λ(k:ℕ).massD(weightD(λ(y:ℝ).y+1,weightD(λ(y:ℝ).(2:ℝ),(μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n≤1 then δ((n:ℝ)) else addD(scaleD(1/2,f(n sub 1)),scaleD(1/2,f(n sub 2))))(k))))","ℕ→ℝ","λ(k:ℕ). (-4/3·(-1/2)^k+10/3:ℝ)"),
	Case("RankedTestCaptured","λ(a:ℝ).massD(weightD(λ(y:ℝ).a,(μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n≤1 then δ((n:ℝ)) else addD(scaleD(1/2,f(n sub 1)),scaleD(1/2,f(n sub 2))))(1000)))","ℝ→ℝ","λ(a:ℝ). a"),
	Case("RankedTestMissingTest","massD(weightD(undefined(ℝ→ℝ),(μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n≤1 then δ((n:ℝ)) else addD(scaleD(1/2,f(n sub 1)),scaleD(1/2,f(n sub 2))))(100)))","ℝ","undefined(ℝ)"),
	Case("RankedTestMissingStart","massD(weightD(λ(y:ℝ).y,(μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n≤1 then δ((n:ℝ)) else addD(scaleD(1/2,f(n sub 1)),scaleD(1/2,f(n sub 2))))(undefined(ℕ))))","ℝ","undefined(ℝ)"),
	Case("RankedTestMissingWeightValue","massD(weightD(λ(y:ℝ).1/y,(μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n≤1 then δ((n:ℝ)) else addD(scaleD(1/2,f(n sub 1)),scaleD(1/2,f(n sub 2))))(2)))","ℝ","undefined(ℝ)"),
	Case("RankedTestNested","massD(weightD(λ(d:Distribution(ℝ)).massD(d),(μ(f:ℕ→Distribution(Distribution(ℝ))).λ(n:ℕ).if n≤1 then δ(scaleD(3,δ((n:ℝ)))) else addD(scaleD(1/2,f(n sub 1)),scaleD(1/2,f(n sub 2))))(1000)))","ℝ","3"),
	Case("RankedTestSignedMoment","λ(k:ℕ).massD(weightD(λ(y:ℝ).y,(μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n≤1 then δ((n:ℝ)) else addD(scaleD(2,f(n sub 1)),scaleD(-1,f(n sub 2))))(k)))","ℕ→ℝ","λ(k:ℕ). (k:ℝ)"),
	Case("RankedTestGrowing","massD(weightD(λ(y:ℝ).y,(μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n≤1 then δ((n:ℝ)) else addD(scaleD(1/2,f(n sub 1)),scaleD(1/2,f(n+1))))(3)))","ℝ",""),
	Case("BranchTreeDepth24","massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n≤1 then δ((n:ℝ)) else addD(scaleD(1/2,f(n sub 1)),scaleD(1/4,f(n sub 2))))(24))","ℝ","121393/16777216"),
	Case("BranchTreeDepth48","massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n≤1 then δ((n:ℝ)) else addD(scaleD(1/2,f(n sub 1)),scaleD(1/4,f(n sub 2))))(48))","ℝ","12586269025/281474976710656"),
	Case("BranchTreeDepth63","massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n≤1 then δ((n:ℝ)) else addD(scaleD(1/2,f(n sub 1)),scaleD(1/4,f(n sub 2))))(63))","ℝ","17167680177565/9223372036854775808"),
	Case("BranchTreeDepth64","massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n≤1 then δ((n:ℝ)) else addD(scaleD(1/2,f(n sub 1)),scaleD(1/4,f(n sub 2))))(64))","ℝ","3472236254411/2305843009213693952"),
	Case("BranchTreeMissingAtDepth","massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n=0 then δ((n:ℝ)) else addD(scaleD(1/2,f(n sub 1)),scaleD(1/4,f(n sub 2))))(24))","ℝ","undefined(ℝ)"),
	Case("BranchTreeSharedChart","densityAtD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n≤1 then Λy. [y≠(n:ℝ)]·λ[y] else addD(scaleD(1/2,f(n sub 1)),scaleD(1/4,f(n sub 2))))(5),0)","ℝ","5/16"),
	Case("BranchTreeLargeDistribution","(μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n≤1 then δ((n:ℝ)) else addD(scaleD(1/2,f(n sub 1)),scaleD(1/4,f(n sub 2))))(24)","Distribution(ℝ)",""),
	Case("PresentDistributionReal","λ(n:ℝ).guard(defined(n),δ(n))","ℝ→Distribution(ℝ)","λ(n:ℝ). δ(n)"),
	Case("PresentDistributionNatural","λ(n:ℕ).seq(n,δ((n:ℝ)))","ℕ→Distribution(ℝ)","λ(n:ℕ). δ((n:ℝ))"),
	Case("PresentDistributionGuardedCharts","λ(n:ℝ).if n<0 then guard(defined(n),Λy. [y≠n]·λ[y]) else δ(n)","ℝ→Distribution(ℝ)","λ(n:ℝ). Λ(x:ℝ). if n<0 then [x≠n]·λ[x] else δ(n)[x]"),
	Case("PresentDistributionPartial","λ(n:ℝ).guard(defined(n⁻¹),δ(n))","ℝ→Distribution(ℝ)","λ(n:{n:ℝ | n≠0}). δ(n)"),
	Case("PresentDistributionPartialAtZero","massD((λ(n:ℝ).guard(defined(n⁻¹),δ(n)))((0:ℝ)))","ℝ","undefined(ℝ)"),
	Case("PresentDistributionPartialAtOne","massD((λ(n:ℝ).guard(defined(n⁻¹),δ(n)))((1:ℝ)))","ℝ","1"),
	Case("PresentDistributionOuterParameter","λ(g:ℝ→ℝ).λ(n:ℝ).guard(defined(g(n)),δ(n))","(ℝ→ℝ)→ℝ→Distribution(ℝ)","λ(g:ℝ→ℝ). λ(n:{n:ℝ | (n∈domain(g))}). δ(n)"),
	Case("MovingPairTerminalFunction","(μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).if 0≤n then δ(n) else addD(scaleD(1/2,f(n^2)),scaleD(1/4,f(abs(n)))))","ℝ→Distribution(ℝ)","λ(n:ℝ). Λ(x:ℝ). if 0≤n then δ(n)[x] else 1/2·δ(n^2)[x]+1/4·δ(abs(n))[x]"),
	Case("MovingPairTerminalGuard","massD((μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).if 0≤n then δ(n) else addD(scaleD(1/2,f(guard(n≠-2,n^2))),scaleD(1/4,f(seq((n+1)⁻¹,abs(n))))))((-3:ℝ)))","ℝ","3/4"),
	Case("MovingPairTerminalGuardHole","massD((μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).if 0≤n then δ(n) else addD(scaleD(1/2,f(guard(n≠-2,n^2))),scaleD(1/4,f(seq((n+1)⁻¹,abs(n))))))((-2:ℝ)))","ℝ","undefined(ℝ)"),
	Case("MovingPairTerminalChart","densityAtD((μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).if 0≤n then Λy. [y≠n]·λ[y] else addD(scaleD(1/2,f(n^2)),scaleD(1/4,f(abs(n)))))((-3:ℝ)),9)","ℝ","1/4"),
	Case("MovingPairTerminalReflection","(μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).if n<0 then addD(f(-n),scaleD(2,f(n^2))) else δ(n))((-3:ℝ))","Distribution(ℝ)","Λ(x:ℝ). δ(3)[x]+2·δ(9)[x]"),
	Case("MovingPairTerminalType","massD((μ(f:ℝ→Distribution(Type)).λ(n:ℝ).if 0≤n then δ(Distribution(ℝ)) else addD(scaleD(1/2,f(n^2)),scaleD(1/4,f(abs(n)))))((-3:ℝ)))","ℝ","3/4"),
	Case("MovingPairClosedFunction","(μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n=0 then δ((n:ℝ)) else addD(scaleD(1/2,f(n+1)),scaleD(1/4,f(2*n))))","ℕ→Distribution(ℝ)","λ(n:ℕ). Λ(x:ℝ). if n=0 then δ((n:ℝ))[x] else 0"),
	Case("MovingPairClosedMillion","massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n=0 then δ((n:ℝ)) else addD(scaleD(1/2,f(n+1)),scaleD(1/4,f(2*n))))(1000000))","ℝ","0"),
	Case("MovingPairClosedMissing","massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n=0 then δ((n:ℝ)) else addD(scaleD(1/2,f(guard(n≠18,n+1))),scaleD(1/4,f(2*n))))(18))","ℝ","undefined(ℝ)"),
	Case("MovingPairClosedPartial","massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n=0 then δ((n:ℝ)) else addD(scaleD(1/2,f(guard(n≠18,n+1))),scaleD(1/4,f(2*n))))(17))","ℝ","∫dx ((μ(f:ℕ→Distribution(ℝ)). λ(n:ℕ). Λ(x:ℝ). if n=0 then δ((n:ℝ))[x] else (scaleD((1/2:ℝ),f(guard(n≠18,n+1))))[x]+(scaleD((1/4:ℝ),f(2·n)))[x])(17))[x]"),
	Case("MovingPairClosedTerminalChart","densityAtD((μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).if 0≤n then Λy. [y≠n]·λ[y] else addD(scaleD(1/2,f(n-1)),scaleD(1/4,f(2*n))))((7:ℝ)),7)","ℝ","0"),
	Case("BranchIterationValue","(μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).if 0≤n then δ(n) else addD(scaleD(1/2,f(n^2)),scaleD(1/4,f(abs(n)))))((-3:ℝ))","Distribution(ℝ)","Λ(x:ℝ). 1/2·δ(9)[x]+1/4·δ(3)[x]"),
	Case("BranchIterationClassCrosses","massD((μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).if 0≤n then δ(n) else addD(scaleD(1/2,f(n+1)),scaleD(1/4,f(n^2))))((-3:ℝ)))","ℝ","9/16"),
	Case("BranchIterationHoleAtOne","densityAtD((μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).if 0≤n then Λy. [y≠n]·λ[y] else addD(scaleD(1/2,f(n+1)),scaleD(1/4,f(n^2))))((-3:ℝ)),1)","ℝ","1/2"),
	Case("BranchIterationHoleAtNine","densityAtD((μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).if 0≤n then Λy. [y≠n]·λ[y] else addD(scaleD(1/2,f(n+1)),scaleD(1/4,f(n^2))))((-3:ℝ)),9)","ℝ","5/16"),
	Case("BranchIterationWeightedSigned","massD((μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).if 0≤n then δ(n) else addD(scaleD(-2,f(n+1)),scaleD(5,f(n^2))))((-3:ℝ)))","ℝ","7"),
	Case("BranchIterationRepeatedEdge","massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n=0 then δ((n:ℝ)) else addD(scaleD(1/2,f(n sub 1)),scaleD(1/4,f(n sub 1))))(4))","ℝ","81/256"),
	Case("BranchIterationAbsentLeaf","massD((μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).if 0≤n then δ(n) else addD(scaleD(1/2,f(guard(n≠-2,n+1))),scaleD(1/4,f(n^2))))((-3:ℝ)))","ℝ","undefined(ℝ)"),
	Case("BranchIterationClosedLive","massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n=0 then δ((n:ℝ)) else addD(scaleD(1/2,f(n+1)),scaleD(1/4,f(2*n))))(18))","ℝ","0"),
	Case("BranchIterationCycle","massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n=0 then δ((n:ℝ)) else addD(scaleD(1/2,f(n+1)),scaleD(1/4,f(n sub 1))))(4))","ℝ","∫dx ((μ(f:ℕ→Distribution(ℝ)). λ(n:ℕ). Λ(x:ℝ). if n=0 then δ((n:ℝ))[x] else (scaleD((1/2:ℝ),f(n+1)))[x]+(scaleD((1/4:ℝ),f(n sub 1)))[x])(4))[x]"),
	Case("BranchIterationDiamond","massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n≤1 then δ((n:ℝ)) else addD(scaleD(1/2,f(n sub 1)),scaleD(1/4,f(n sub 2))))(5))","ℝ","13/32"),
	Case("OptionalExitGuard","λ(b:𝔹).massD((μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).if 0≤n then δ(n) else addD(scaleD(1/2,f(n^2)),scaleD(1/4,f(guard(b,(0:ℝ))))))((-3:ℝ)))","𝔹→ℝ","λ(b:𝔹). (guard(b,(1:ℝ)))·(1/4)+1/2"),
	Case("OptionalExitTerminal","λ(b:𝔹).(μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).if 0≤n then δ(n) else addD(scaleD(1/2,f(n^2)),scaleD(1/4,f(guard(b,(0:ℝ))))))((5:ℝ))","𝔹→Distribution(ℝ)","λ(b:𝔹). δ((5:ℝ))"),
	Case("OptionalExitEnabled","(λ(b:𝔹).massD((μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).if 0≤n then δ(n) else addD(scaleD(1/2,f(n^2)),scaleD(1/4,f(guard(b,(0:ℝ))))))((-3:ℝ))))(true)","ℝ","3/4"),
	Case("OptionalExitDisabled","(λ(b:𝔹).massD((μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).if 0≤n then δ(n) else addD(scaleD(1/2,f(n^2)),scaleD(1/4,f(guard(b,(0:ℝ))))))((-3:ℝ))))(false)","ℝ","undefined(ℝ)"),
	Case("OptionalExitSeq","λ(b:ℝ).massD((μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).if 0≤n then δ(n) else addD(scaleD(1/2,f(n^2)),scaleD(1/4,f(seq(b⁻¹,(0:ℝ))))))((-3:ℝ)))","ℝ→ℝ","λ(b:ℝ). (guard(b≠0,(1:ℝ)))·(1/4)+1/2"),
	Case("OptionalExitNested","λ(b:ℝ).massD((μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).if 0≤n then δ(n) else addD(scaleD(1/2,f(n^2)),scaleD(1/4,f(seq(b⁻¹,guard(b≠2,(0:ℝ)))))))((-3:ℝ)))","ℝ→ℝ","λ(b:ℝ). (guard(b≠0∧b≠2,(1:ℝ)))·(1/4)+1/2"),
	Case("OptionalExitBothCaptured","λ(b:𝔹).massD((μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).if 0≤n then δ(n) else addD(scaleD(1/2,f(guard(b,(7:ℝ)))),scaleD(1/4,f(guard(b,(2:ℝ))))))((-3:ℝ)))","𝔹→ℝ","λ(b:𝔹). (guard(b,(1:ℝ)))·(1/4)+(guard(b,(1:ℝ)))·(1/2)"),
	Case("OptionalExitChart","λ(b:𝔹).densityAtD((μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).if 0≤n then Λy. [y≠n]·λ[y] else addD(scaleD(1/4,f(guard(b,(0:ℝ)))),scaleD(1/2,f(n^2))))((-3:ℝ)),9)","𝔹→ℝ","λ(b:𝔹). (λ(x:ℝ). ((scaleD((1/4:ℝ),guard(b,Λ(y:ℝ). [y≠(guard(b,(0:ℝ)))]·λ[y])))[x]+(scaleD((1/2:ℝ),Λ(y:ℝ). [y≠9]·λ[y]))[x])//λ[x])((9:ℝ))"),
	Case("OptionalExitWrongClass","λ(b:𝔹).massD((μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).if 0≤n then δ(n) else addD(scaleD(1/2,f(n^2)),scaleD(1/4,f(guard(b,(-1:ℝ))))))((-3:ℝ)))","𝔹→ℝ","λ(b:𝔹). ∫dx ((μ(f:ℝ→Distribution(ℝ)). λ(n:ℝ). Λ(x:ℝ). if 0≤n then δ(n)[x] else (scaleD((1/2:ℝ),f(n^2)))[x]+(scaleD((1/4:ℝ),f(guard(b,(-1:ℝ)))))[x])(-3))[x]"),
	Case("TerminalFilterGuardPresent","massD((μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).if 0≤n then δ(n) else addD(scaleD(1/2,f(guard(n≠-2,n^2))),scaleD(1/4,f(0))))((-3:ℝ)))","ℝ","3/4"),
	Case("TerminalFilterGuardMissing","massD((μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).if 0≤n then δ(n) else addD(scaleD(1/2,f(guard(n≠-2,n^2))),scaleD(1/4,f(0))))((-2:ℝ)))","ℝ","undefined(ℝ)"),
	Case("TerminalFilterSeqPresent","massD((μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).if 0≤n then δ(n) else addD(scaleD(1/2,f(seq((n+2)⁻¹,n^2))),scaleD(1/4,f(0))))((-3:ℝ)))","ℝ","3/4"),
	Case("TerminalFilterSeqMissing","massD((μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).if 0≤n then δ(n) else addD(scaleD(1/2,f(seq((n+2)⁻¹,n^2))),scaleD(1/4,f(0))))((-2:ℝ)))","ℝ","undefined(ℝ)"),
	Case("TerminalFilterNestedPresent","massD((μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).if 0≤n then δ(n) else addD(scaleD(1/2,f(seq((n+1)⁻¹,guard(n≠-2,n^2)))),scaleD(1/4,f(0))))((-3:ℝ)))","ℝ","3/4"),
	Case("TerminalFilterNestedMissing","massD((μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).if 0≤n then δ(n) else addD(scaleD(1/2,f(seq((n+1)⁻¹,guard(n≠-2,n^2)))),scaleD(1/4,f(0))))((-2:ℝ)))","ℝ","undefined(ℝ)"),
	Case("TerminalFilterOuterMissing","massD((μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).if 0≤n then δ(n) else addD(scaleD(1/2,f(seq((n+1)⁻¹,guard(n≠-2,n^2)))),scaleD(1/4,f(0))))((-1:ℝ)))","ℝ","undefined(ℝ)"),
	Case("TerminalFilterHole","densityAtD((μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).if 0≤n then Λy. [y≠n]·λ[y] else addD(scaleD(1/2,f(guard(n<-1,n^2))),scaleD(1/4,f(0))))((-3:ℝ)),9)","ℝ","1/4"),
	Case("TerminalFilterCrosses","massD((μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).if 0≤n then δ(n) else addD(scaleD(1/2,f(guard(n≠-2,n+1))),scaleD(1/4,f(0))))((-3:ℝ)))","ℝ","undefined(ℝ)"),
	Case("TerminalFilterReflection","(μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).if n≤0 then δ(n) else addD(scaleD(1/2,f(guard(0<n,-n))),scaleD(1/4,f(0))))((3:ℝ))","Distribution(ℝ)","Λ(x:ℝ). 1/2·δ(-3)[x]+1/4·δ(0)[x]"),
	Case("MovingTerminalReflection","(μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).if n≤0 then δ(n) else addD(scaleD(1/2,f(-n)),scaleD(1/4,f(0))))((3:ℝ))","Distribution(ℝ)","Λ(x:ℝ). 1/2·δ(-3)[x]+1/4·δ(0)[x]"),
	Case("MovingTerminalSquare","(μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).if 0≤n then δ(n) else addD(scaleD(1/2,f(n^2)),scaleD(1/4,f(0))))((-3:ℝ))","Distribution(ℝ)","Λ(x:ℝ). 1/2·δ(9)[x]+1/4·δ(0)[x]"),
	Case("MovingTerminalAbs","(μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).if 0≤n then δ(n) else addD(scaleD(1/2,f(|n|)),scaleD(1/4,f(0))))((-3:ℝ))","Distribution(ℝ)","Λ(x:ℝ). 1/2·δ(3)[x]+1/4·δ(0)[x]"),
	Case("MovingTerminalNaturalZero","massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n=0 then δ((n:ℝ)) else addD(scaleD(1/2,f(n sub n)),scaleD(1/4,f(0))))(9))","ℝ","3/4"),
	Case("MovingTerminalChosen","massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n=0 then δ((n:ℝ)) else addD(scaleD(1/2,f(if n=0 then n else 0)),scaleD(1/4,f(0))))(9))","ℝ","3/4"),
	Case("MovingTerminalRealZero","massD((μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).if n=0 then δ(n) else addD(scaleD(1/2,f(n-n)),scaleD(1/4,f(0))))((3:ℝ)))","ℝ","3/4"),
	Case("MovingTerminalSquareHole","densityAtD((μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).if 0≤n then Λy. [y≠n]·λ[y] else addD(scaleD(1/2,f(n^2)),scaleD(1/4,f(0))))((-3:ℝ)),9)","ℝ","1/4"),
	Case("MovingTerminalHoleAtCapture","densityAtD((μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).if 0≤n then Λy. [y≠n]·λ[y] else addD(scaleD(1/2,f(n^2)),scaleD(1/4,f(0))))((-3:ℝ)),0)","ℝ","1/2"),
	Case("MovingTerminalRegularDensity","densityAtD((μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).if 0≤n then Λy. [y≠n]·λ[y] else addD(scaleD(1/2,f(n^2)),scaleD(1/4,f(0))))((-3:ℝ)),5)","ℝ","3/4"),
	Case("MovingTerminalOpposite","massD((μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).if n<0 then addD(scaleD(1/4,f(0)),scaleD(1/2,f(-n))) else δ(n))((-3:ℝ)))","ℝ","3/4"),
	Case("MovingTerminalSignedValue","(μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).if 0≤n then δ(n) else addD(scaleD(-2,f(n^2)),scaleD(5,f((0:ℝ)))))((-3:ℝ))","Distribution(ℝ)","Λ(x:ℝ). -2·δ(9)[x]+5·δ(0)[x]"),
	Case("MovingTerminalPartialClassifier","massD((μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).if 0≤n⁻¹ then δ(n) else addD(scaleD(1/2,f(n^2)),scaleD(1/4,f((1:ℝ)))))((0:ℝ)))","ℝ","undefined(ℝ)"),
	Case("MovingTerminalType","massD((μ(f:ℝ→Distribution(Type)).λ(n:ℝ).if 0≤n then δ(Distribution(ℝ)) else addD(f(n^2),f((0:ℝ))))((-3:ℝ)))","ℝ","2"),
	Case("MovingTerminalCrosses","massD((μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).if 0≤n then δ(n) else addD(scaleD(1/2,f(n+1)),scaleD(1/4,f(0))))((-3:ℝ)))","ℝ","9/16"),
	Case("MovingClosedNext","massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n=0 then δ((n:ℝ)) else addD(scaleD(2,f(n+1)),scaleD(3,f(7))))(6))","ℝ","0"),
	Case("MovingClosedFunction","(μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n=0 then δ((n:ℝ)) else addD(scaleD(2,f(n+1)),scaleD(3,f(7))))","ℕ→Distribution(ℝ)","λ(n:ℕ). Λ(x:ℝ). if n=0 then δ((n:ℝ))[x] else 0"),
	Case("MovingClosedDirectReturn","(μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n=0 then δ((n:ℝ)) else addD(scaleD(2,f(n+1)),scaleD(3,f(7))))(0)","Distribution(ℝ)","δ((0:ℝ))"),
	Case("MovingClosedReverse","massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n≠0 then addD(scaleD(3,f(7)),scaleD(2,f(2*n))) else δ((n:ℝ)))(6))","ℝ","0"),
	Case("MovingClosedGuard","massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n=0 then δ((n:ℝ)) else addD(scaleD(1/2,f(guard(n≠0,n+1))),f(7)))(6))","ℝ","0"),
	Case("MovingClosedMissingProbe","massD(weightD(λ(y:ℝ).undefined(ℝ),(μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n=0 then δ((n:ℝ)) else addD(scaleD(2,f(n+1)),scaleD(3,f(7))))(8)))","ℝ","0"),
	Case("MovingClosedRealLive","massD((μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).if 0<n⁻¹ then Λy. [y≠n]·λ[y] else addD(scaleD(2,f(n)),scaleD(3,f((-3:ℝ)))))((-8:ℝ)))","ℝ","0"),
	Case("MovingClosedMissingClass","massD((μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).if 0<n⁻¹ then Λy. [y≠n]·λ[y] else addD(scaleD(2,f(n)),scaleD(3,f((-3:ℝ)))))((0:ℝ)))","ℝ","undefined(ℝ)"),
	Case("MovingClosedChartHole","densityAtD((μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).if 0<n⁻¹ then Λy. [y≠n]·λ[y] else addD(scaleD(2,f(n)),scaleD(3,f((-3:ℝ)))))((2:ℝ)),2)","ℝ","0"),
	Case("MovingClosedCrosses","massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n=0 then δ((n:ℝ)) else addD(scaleD(2,f(n sub 1)),scaleD(3,f(7))))(6))","ℝ","∫dx ((μ(f:ℕ→Distribution(ℝ)). λ(n:ℕ). Λ(x:ℝ). if n=0 then δ((n:ℝ))[x] else (scaleD((2:ℝ),f(n sub 1)))[x]+(scaleD((3:ℝ),f(7)))[x])(6))[x]"),
	Case("ClosedBranchBareMass","massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n≤2 then δ((n:ℝ)) else addD(f(8),f(9)))(1234))","ℝ","0"),
	Case("ClosedBranchBareValue","(μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n≤2 then δ((n:ℝ)) else addD(f(8),f(9)))(1234)","Distribution(ℝ)","Λ(x:ℝ). 0"),
	Case("ClosedBranchTerminal","(μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n≤2 then δ((n:ℝ)) else addD(f(8),f(9)))(2)","Distribution(ℝ)","δ((2:ℝ))"),
	Case("ClosedBranchUnbounded","massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n≤2 then δ((n:ℝ)) else addD(scaleD(2,f(8)),scaleD(7,f(9))))(1234))","ℝ","0"),
	Case("ClosedBranchMissingProbe","massD(weightD(λ(y:ℝ).undefined(ℝ),(μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n≤2 then δ((n:ℝ)) else addD(f(8),f(9)))(1234)))","ℝ","0"),
	Case("ClosedBranchNegative","massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n≤2 then δ((n:ℝ)) else addD(scaleD(-1,f(8)),f(9)))(1234))","ℝ","∫dx ((μ(f:ℕ→Distribution(ℝ)). λ(n:ℕ). Λ(x:ℝ). if n≤2 then δ((n:ℝ))[x] else -((f(8))[x])+(f(9))[x])(1234))[x]"),
	Case("ClosedBranchMissingRate","massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n≤2 then δ((n:ℝ)) else addD(scaleD(undefined(ℝ),f(8)),f(9)))(1234))","ℝ","undefined(ℝ)"),
	Case("ClosedBranchTerminalMissingRate","(μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n≤2 then δ((n:ℝ)) else addD(scaleD(undefined(ℝ),f(8)),f(9)))(2)","Distribution(ℝ)","δ((2:ℝ))"),
	Case("ClosedBranchType","massD((μ(f:ℕ→Distribution(Type)).λ(n:ℕ).if n≤2 then δ(Distribution(ℝ)) else addD(f(8),f(9)))(1234))","ℝ","0"),
	Case("CapturedPairLive","(μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n≤2 then δ((n:ℝ)) else addD(scaleD(1/2,f(7)),scaleD(1/4,f(1))))(99)","Distribution(ℝ)","Λ(x:ℝ). 1/2·δ(1)[x]"),
	Case("CapturedPairReversed","(μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n≤2 then δ((n:ℝ)) else addD(scaleD(1/4,f(1)),scaleD(1/2,f(7))))(99)","Distribution(ℝ)","Λ(x:ℝ). 1/2·δ(1)[x]"),
	Case("CapturedPairTerminal","(μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n≤2 then δ((n:ℝ)) else addD(scaleD(1/4,f(1)),scaleD(1/2,f(7))))(2)","Distribution(ℝ)","δ((2:ℝ))"),
	Case("CapturedPairFunction","(μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n≤2 then δ((n:ℝ)) else addD(scaleD(1/4,f(1)),scaleD(1/2,f(7))))","ℕ→Distribution(ℝ)","λ(n:ℕ). Λ(x:ℝ). if n≤2 then δ((n:ℝ))[x] else 1/2·δ(1)[x]"),
	Case("CapturedPairConstantSeed","massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n≤2 then δ((3:ℝ)) else addD(scaleD(1/4,f(1)),scaleD(1/2,f(7))))(100))","ℝ","1/2"),
	Case("CapturedPairFalseTerminal","massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if 2<n then addD(f(1),scaleD(1/2,f(5))) else δ((n:ℝ)))(9))","ℝ","2"),
	Case("CapturedPairBothTerminal","massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n≤2 then δ((n:ℝ)) else addD(scaleD(1/2,f(0)),scaleD(1/4,f(1))))(9))","ℝ","3/4"),
	Case("CapturedPairBothLive","massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n≤2 then δ((n:ℝ)) else addD(scaleD(1/2,f(8)),scaleD(1/4,f(9))))(9))","ℝ","0"),
	Case("CapturedPairMissing","massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n≤2 then δ((n:ℝ)) else addD(scaleD(1/2,f(undefined(ℕ))),scaleD(1/4,f(1))))(9))","ℝ","undefined(ℝ)"),
	Case("StateReturnTerminal","(μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n≤2 then δ((n:ℝ)) else addD(scaleD(1/2,f(n)),scaleD(1/4,f(1))))(2)","Distribution(ℝ)","δ((2:ℝ))"),
	Case("StateReturnSampled","(μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n≤2 then δ((n:ℝ)) else addD(scaleD(1/2,f(n)),scaleD(1/4,f(1))))(5)","Distribution(ℝ)","Λ(x:ℝ). 1/2·δ(1)[x]"),
	Case("StateReturnLiveMoment","massD(weightD(λ(y:ℝ).y,(μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n≤2 then δ((n:ℝ)) else addD(scaleD(1/2,f(n)),scaleD(1/4,f(1))))(7)))","ℝ","1/2"),
	Case("StateReturnFunction","(μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n≤2 then δ((n:ℝ)) else addD(scaleD(1/2,f(n)),scaleD(1/4,f(1))))","ℕ→Distribution(ℝ)","λ(n:ℕ). Λ(x:ℝ). if n≤2 then δ((n:ℝ))[x] else 1/2·δ(1)[x]"),
	Case("StateReturnPartialMissing","massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n≤2 then if n=0 then undefined(Distribution(ℝ)) else δ((n:ℝ)) else addD(scaleD(1/2,f(n)),scaleD(1/4,f(1))))(0))","ℝ","undefined(ℝ)"),
	Case("StateReturnOtherTerminal","(μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n≤2 then if n=0 then undefined(Distribution(ℝ)) else δ((n:ℝ)) else addD(scaleD(1/2,f(n)),scaleD(1/4,f(1))))(2)","Distribution(ℝ)","δ((2:ℝ))"),
	Case("StateReturnOtherMissing","massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n≤2 then if n=0 then undefined(Distribution(ℝ)) else δ((n:ℝ)) else addD(scaleD(1/2,f(n)),scaleD(1/4,f(1))))(9))","ℝ","1/2"),
	Case("StateReturnExitMissing","massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n≤2 then if n=1 then undefined(Distribution(ℝ)) else δ((n:ℝ)) else addD(scaleD(1/2,f(n)),scaleD(1/4,f(1))))(9))","ℝ","undefined(ℝ)"),
	Case("StateReturnExitUnused","(μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n≤2 then if n=1 then undefined(Distribution(ℝ)) else δ((n:ℝ)) else addD(scaleD(1/2,f(n)),scaleD(1/4,f(1))))(2)","Distribution(ℝ)","δ((2:ℝ))"),
	Case("StateReturnChartHole","densityAtD((μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).if n<0 then Λy. [y≠n]·λ[y] else addD(scaleD(1/2,f(n)),f((-1:ℝ))))((-2:ℝ)),(-2:ℝ))","ℝ","0"),
	Case("StateReturnChartElsewhere","densityAtD((μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).if n<0 then Λy. [y≠n]·λ[y] else addD(scaleD(1/2,f(n)),f((-1:ℝ))))((-2:ℝ)),(-1:ℝ))","ℝ","1"),
	Case("StateReturnOtherSide","massD(weightD(λ(y:ℝ).y,(μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if 2<n then addD(f(2),scaleD(3/4,f(n))) else δ((n:ℝ)))(8)))","ℝ","8"),
	Case("StateReturnAdvances","massD(weightD(λ(y:ℝ).y,(μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n≤2 then δ((n:ℝ)) else addD(scaleD(1/2,f(n+1)),scaleD(1/4,f(1))))(100000)))","ℝ","1/2"),
	Case("StateReturnBadExit","massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n≤2 then δ((n:ℝ)) else addD(scaleD(1/2,f(n)),f(3)))(9))","ℝ","0"),
	Case("ClassGuardNext","massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n=0 then δ((7:ℝ)) else addD(scaleD(1/2,f(guard(n≠0,n+1))),scaleD(1/4,f(0))))(5))","ℝ","1/2"),
	Case("ClassGuardDouble","(μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n=0 then δ((7:ℝ)) else addD(scaleD(1/2,f(guard(0<n,2*n))),scaleD(1/4,f(0))))(12)","Distribution(ℝ)","Λ(x:ℝ). 1/2·δ(7)[x]"),
	Case("ClassGuardSelf","massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n=0 then δ((7:ℝ)) else addD(scaleD(1/2,f(guard(n≠0,n))),scaleD(1/4,f(0))))(42))","ℝ","1/2"),
	Case("ClassGuardFalseTerminal","massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if 0<n then addD(scaleD(1/4,f(0)),scaleD(1/2,f(guard(0<n,n+1)))) else δ((7:ℝ)))(8))","ℝ","1/2"),
	Case("ClassGuardReal","massD((μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).if n<0 then δ((7:ℝ)) else addD(scaleD(1/2,f(guard(0≤n,n^2))),scaleD(1/4,f((-1:ℝ)))))((0:ℝ)))","ℝ","1/2"),
	Case("ClassGuardPartial","massD((μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).if 0<n⁻¹ then δ((7:ℝ)) else addD(scaleD(1/2,f(guard(n≤0,2*n))),scaleD(1/4,f((1:ℝ)))))((-1:ℝ)))","ℝ","1/2"),
	Case("ClassGuardMissing","massD((μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).if 0<n⁻¹ then δ((7:ℝ)) else addD(scaleD(1/2,f(guard(n≤0,2*n))),scaleD(1/4,f((1:ℝ)))))((0:ℝ)))","ℝ","undefined(ℝ)"),
	Case("ClassGuardCrosses","massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n=0 then δ((7:ℝ)) else addD(scaleD(1/2,f(guard(n≠0,n sub 1))),scaleD(1/4,f(0))))(9))","ℝ","513/1024"),
	Case("ClassTransitionNext","massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n=0 then δ((7:ℝ)) else addD(scaleD(1/2,f(n+1)),scaleD(1/4,f(0))))(10000000))","ℝ","1/2"),
	Case("ClassTransitionDouble","(μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n=0 then δ((7:ℝ)) else addD(scaleD(1/2,f(2*n)),scaleD(1/4,f(0))))(4)","Distribution(ℝ)","Λ(x:ℝ). 1/2·δ(7)[x]"),
	Case("ClassTransitionRealShift","massD((μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).if n<0 then δ((7:ℝ)) else addD(scaleD(1/2,f(n+1)),scaleD(1/4,f((-1:ℝ)))))((0:ℝ)))","ℝ","1/2"),
	Case("ClassTransitionOtherSide","massD((μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).if 0≤n then addD(f((-1:ℝ)),scaleD(1/2,f(n+1))) else δ((7:ℝ)))((0:ℝ)))","ℝ","2"),
	Case("ClassTransitionSigned","massD(weightD(λ(y:ℝ).y,(μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n=0 then addD(δ((-1:ℝ)),δ((1:ℝ))) else addD(f(n+1),f(0)))(10)))","ℝ","0"),
	Case("ClassTransitionPartialClass","massD((μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).if 0<n⁻¹ then δ((7:ℝ)) else addD(scaleD(1/2,f(2*n)),f((1:ℝ))))((0:ℝ)))","ℝ","undefined(ℝ)"),
	Case("ClassTransitionLiveClass","massD((μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).if 0<n⁻¹ then δ((7:ℝ)) else addD(scaleD(1/2,f(2*n)),f((1:ℝ))))((-3:ℝ)))","ℝ","2"),
	Case("ClassTransitionLosesClass","massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n=0 then δ((7:ℝ)) else addD(scaleD(1/2,f(n sub 1)),scaleD(1/4,f(0))))(9))","ℝ","513/1024"),
	Case("ClassTransitionMissingStep","massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n=0 then δ((7:ℝ)) else addD(scaleD(1/2,f(guard(n≠1,n+1))),scaleD(1/4,f(0))))(9))","ℝ","∫dx ((μ(f:ℕ→Distribution(ℝ)). λ(n:ℕ). Λ(x:ℝ). if n=0 then δ(7)[x] else (scaleD((1/2:ℝ),f(guard(n≠1,n+1))))[x]+(scaleD((1/4:ℝ),f(0)))[x])(9))[x]"),
	Case("ClassifiedNaturalValue","(μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n=0 then δ((7:ℝ)) else addD(scaleD(1/2,f(n)),scaleD(1/4,f(0))))(9)","Distribution(ℝ)","Λ(x:ℝ). 1/2·δ(7)[x]"),
	Case("ClassifiedNaturalMass","massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n=0 then δ((7:ℝ)) else addD(scaleD(1/2,f(n)),scaleD(1/4,f(0))))(1000000))","ℝ","1/2"),
	Case("ClassifiedNaturalTerminal","(μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n=0 then δ((7:ℝ)) else addD(scaleD(1/2,f(n)),scaleD(1/4,f(0))))(0)","Distribution(ℝ)","δ((7:ℝ))"),
	Case("ClassifiedNaturalFunction","(μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n=0 then δ((7:ℝ)) else addD(scaleD(1/2,f(n)),scaleD(1/4,f(0))))","ℕ→Distribution(ℝ)","λ(n:ℕ). Λ(x:ℝ). if n=0 then δ(7)[x] else 1/2·δ(7)[x]"),
	Case("ClassifiedNaturalSymbol","λ(k:ℕ).massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n=0 then δ((7:ℝ)) else addD(scaleD(1/2,f(n)),scaleD(1/4,f(0))))(k))","ℕ→ℝ","λ(k:ℕ). [k=0]+[k≠0]·(1/2)"),
	Case("ClassifiedOtherSide","massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n≠0 then addD(f(0),scaleD(3/4,f(n))) else δ((7:ℝ)))(8))","ℝ","4"),
	Case("ClassifiedPartialMissing","massD((μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).if 0<n⁻¹ then δ((7:ℝ)) else addD(scaleD(1/2,f(n)),f((1:ℝ))))((0:ℝ)))","ℝ","undefined(ℝ)"),
	Case("ClassifiedPartialLive","massD((μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).if 0<n⁻¹ then δ((7:ℝ)) else addD(scaleD(1/2,f(n)),f((1:ℝ))))((-4:ℝ)))","ℝ","2"),
	Case("ClassifiedPartialTerminal","(μ(f:ℝ→Distribution(ℝ)).λ(n:ℝ).if 0<n⁻¹ then δ((7:ℝ)) else addD(scaleD(1/2,f(n)),f((1:ℝ))))((2:ℝ))","Distribution(ℝ)","δ((7:ℝ))"),
	Case("ClassifiedNested","massD((μ(f:ℕ→Distribution(Distribution(ℝ))).λ(n:ℕ).if n=0 then δ(δ((3:ℝ))) else addD(scaleD(1/2,f(n)),scaleD(1/4,f(0))))(9))","ℝ","1/2"),
	Case("ClassifiedCaptured","λ(v:ℝ).massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n=0 then δ(v) else addD(scaleD(1/4,f(n)),f(0)))(3))","ℝ→ℝ","λ(v:ℝ). (4/3:ℝ)"),
	Case("ClassifiedTerminalChart","(μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n=0 then Λx. [x≠0]·λ[x] else addD(scaleD(1/2,f(n)),scaleD(1/4,f(0))))(0)","Distribution(ℝ)","Λ(x:ℝ). [x≠0]·λ[x]"),
	Case("ClassifiedTerminalHole","densityAtD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n=0 then Λx. [x≠0]·λ[x] else addD(scaleD(1/2,f(n)),scaleD(1/4,f(0))))(0),0)","ℝ","0"),
	Case("ClassifiedBalanced","massD(weightD(λ(y:ℝ).y,(μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n=0 then addD(δ((-1:ℝ)),δ((1:ℝ))) else addD(f(n),f(0)))(9)))","ℝ","0"),
	Case("ClassifiedMissingProbe","massD(weightD(λ(y:ℝ).guard(y≠1,(0:ℝ)),(μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n=0 then addD(δ((-1:ℝ)),δ((1:ℝ))) else addD(f(n),f(0)))(9)))","ℝ","undefined(ℝ)"),
	Case("ClassifiedWrongEndpoint","massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n=0 then δ((7:ℝ)) else addD(scaleD(1/2,f(n)),f(1)))(9))","ℝ","0"),
	Case("BranchUnitMass","massD((μ(f:𝔹→Distribution(ℝ)).λ(s:𝔹).if s then δ((7:ℝ)) else addD(scaleD(1/2,f(false)),f(true)))(false))","ℝ","2"),
	Case("BranchUnitValue","(μ(f:𝔹→Distribution(ℝ)).λ(s:𝔹).if s then δ((7:ℝ)) else addD(scaleD(1/2,f(false)),f(true)))(false)","Distribution(ℝ)","Λ(x:ℝ). 2·δ(7)[x]"),
	Case("BranchUnitStopped","(μ(f:𝔹→Distribution(ℝ)).λ(s:𝔹).if s then δ((7:ℝ)) else addD(scaleD(1/2,f(false)),f(true)))(true)","Distribution(ℝ)","δ((7:ℝ))"),
	Case("BranchUnitSwapped","massD((μ(f:𝔹→Distribution(ℝ)).λ(s:𝔹).if s then δ((7:ℝ)) else addD(f(true),scaleD(1/2,f(false))))(false))","ℝ","2"),
	Case("BranchUnitOtherSide","massD((μ(f:𝔹→Distribution(ℝ)).λ(s:𝔹).if s then addD(scaleD(2/3,f(s)),f(!s)) else δ((7:ℝ)))(true))","ℝ","3"),
	Case("BranchUnitMissing","massD((μ(f:𝔹→Distribution(ℝ)).λ(s:𝔹).if s then undefined(Distribution(ℝ)) else addD(scaleD(1/2,f(false)),f(true)))(false))","ℝ","undefined(ℝ)"),
	Case("BranchUnitNegative","massD((μ(f:𝔹→Distribution(ℝ)).λ(s:𝔹).if s then δ((7:ℝ)) else addD(scaleD(-1,f(false)),f(true)))(false))","ℝ","undefined(ℝ)"),
	Case("BranchUnitZero","massD((μ(f:𝔹→Distribution(ℝ)).λ(s:𝔹).if s then δ((7:ℝ)) else addD(scaleD(0,f(false)),f(true)))(false))","ℝ","1"),
	Case("BranchUnitType","massD((μ(f:𝔹→Distribution(Type)).λ(s:𝔹).if s then δ(Distribution(ℝ)) else addD(scaleD(1/2,f(false)),f(true)))(false))","ℝ","2"),
	Case("BranchUnitNested","massD((μ(f:𝔹→Distribution(Distribution(ℕ))).λ(s:𝔹).if s then δ(δ((3:ℕ))) else addD(scaleD(1/2,f(false)),f(true)))(false))","ℝ","2"),
	Case("BranchUnitChart","densityAtD((μ(f:𝔹→Distribution(ℝ)).λ(s:𝔹).if s then Λx. [x≠0]·λ[x] else addD(scaleD(1/2,f(false)),f(true)))(true),0)","ℝ","0"),
	Case("BranchUnitCaptured","λ(r:ℝ).massD((μ(f:𝔹→Distribution(ℝ)).λ(s:𝔹).if s then δ((7:ℝ)) else addD(scaleD(r,f(false)),f(true)))(false))","ℝ→ℝ","λ(r:{r:ℝ | 0≤r∧r<1}). (-r+1)⁻¹"),
	Case("BranchUnitBothBalanced","massD(weightD(λ(y:ℝ). y,(μ(f:𝔹→Distribution(ℝ)).λ(s:𝔹).if s then addD(δ((-1:ℝ)),δ((1:ℝ))) else addD(f(false),f(true)))(false)))","ℝ","0"),
	Case("BranchUnitBothMass","massD((μ(f:𝔹→Distribution(ℝ)).λ(s:𝔹).if s then addD(δ((-1:ℝ)),δ((1:ℝ))) else addD(f(false),f(true)))(false))","ℝ","undefined(ℝ)"),
	Case("BranchUnitBothDensity","densityAtD((μ(f:𝔹→Distribution(ℝ)).λ(s:𝔹).if s then addD(δ((-1:ℝ)),δ((1:ℝ))) else addD(f(false),f(true)))(false),0)","ℝ","0"),
	Case("BranchUnitBothMissingProbe","massD(weightD(λ(y:ℝ). (y-7)⁻¹,(μ(f:𝔹→Distribution(ℝ)).λ(s:𝔹).if s then δ((7:ℝ)) else addD(f(false),scaleD(0,f(true))))(false)))","ℝ","undefined(ℝ)"),
	Case("BranchUnitResidual","(μ(f:𝔹→Distribution(ℝ)).λ(s:𝔹).if s then addD(δ((-1:ℝ)),δ((1:ℝ))) else addD(f(false),f(true)))(false)","Distribution(ℝ)","(μ(f:𝔹→Distribution(ℝ)). λ(s:𝔹). Λ(x:ℝ). if s then δ(-1)[x]+δ(1)[x] else (f(false))[x]+(f(true))[x])(false)"),
	Case("TerminalRetryMass","massD((μ(f:𝔹→Distribution(ℝ)).λ(s:𝔹).if s then δ((7:ℝ)) else addD(scaleD(1/2,f(false)),scaleD(1/4,f(true))))(false))","ℝ","1/2"),
	Case("TerminalRetryStopped","(μ(f:𝔹→Distribution(ℝ)).λ(s:𝔹).if s then δ((7:ℝ)) else addD(scaleD(1/2,f(false)),scaleD(1/4,f(true))))(true)","Distribution(ℝ)","δ((7:ℝ))"),
	Case("TerminalRetryValue","(μ(f:𝔹→Distribution(ℝ)).λ(s:𝔹).if s then δ((7:ℝ)) else addD(scaleD(1/2,f(false)),scaleD(1/4,f(true))))(false)","Distribution(ℝ)","Λ(x:ℝ). 1/2·δ(7)[x]"),
	Case("TerminalRetryFunction","μ(f:𝔹→Distribution(ℝ)).λ(s:𝔹).if s then δ((7:ℝ)) else addD(scaleD(1/2,f(false)),scaleD(1/4,f(true)))","𝔹→Distribution(ℝ)","λ(s:𝔹). Λ(x:ℝ). if s then δ(7)[x] else 1/2·δ(7)[x]"),
	Case("TerminalRetryReordered","massD((μ(f:𝔹→Distribution(ℝ)).λ(s:𝔹).if s then δ((7:ℝ)) else addD(scaleD(1/4,f(true)),scaleD(1/2,f(false))))(false))","ℝ","1/2"),
	Case("TerminalRetryOtherSide","massD((μ(f:𝔹→Distribution(ℝ)).λ(s:𝔹).if s then addD(scaleD(2/3,f(true)),scaleD(1/2,f(false))) else δ((7:ℝ)))(true))","ℝ","3/2"),
	Case("TerminalRetrySelfInput","massD((μ(f:𝔹→Distribution(ℝ)).λ(s:𝔹).if s then δ((7:ℝ)) else addD(scaleD(1/2,f(s)),scaleD(1/4,f(!s))))(false))","ℝ","1/2"),
	Case("TerminalRetryNegatedGuard","massD((μ(f:𝔹→Distribution(ℝ)).λ(s:𝔹).if !s then δ((7:ℝ)) else addD(scaleD(1/2,f(true)),scaleD(1/4,f(false))))(true))","ℝ","1/2"),
	Case("TerminalRetryUnnormalised","massD((μ(f:𝔹→Distribution(ℝ)).λ(s:𝔹).if s then δ((7:ℝ)) else addD(scaleD(1/2,f(false)),scaleD(3,f(true))))(false))","ℝ","6"),
	Case("TerminalRetryZeroRate","massD((μ(f:𝔹→Distribution(ℝ)).λ(s:𝔹).if s then δ((7:ℝ)) else addD(scaleD(0,f(false)),scaleD(1/4,f(true))))(false))","ℝ","1/4"),
	Case("TerminalRetryZeroExit","massD((μ(f:𝔹→Distribution(ℝ)).λ(s:𝔹).if s then δ((7:ℝ)) else addD(scaleD(1/2,f(false)),scaleD(0,f(true))))(false))","ℝ","0"),
	Case("TerminalRetryMissingReturn","massD((μ(f:𝔹→Distribution(ℝ)).λ(s:𝔹).if s then undefined(Distribution(ℝ)) else addD(scaleD(1/2,f(false)),scaleD(0,f(true))))(false))","ℝ","undefined(ℝ)"),
	Case("TerminalRetryReward","massD(weightD(λ(y:ℝ). -3,(μ(f:𝔹→Distribution(ℝ)).λ(s:𝔹).if s then δ((7:ℝ)) else addD(scaleD(1/2,f(false)),scaleD(1/4,f(true))))(false)))","ℝ","-3/2"),
	Case("TerminalRetryMissingProbe","massD(weightD(λ(y:ℝ). (y-7)⁻¹,(μ(f:𝔹→Distribution(ℝ)).λ(s:𝔹).if s then δ((7:ℝ)) else addD(scaleD(1/2,f(false)),scaleD(0,f(true))))(false)))","ℝ","undefined(ℝ)"),
	Case("TerminalRetrySeedSum","massD((μ(f:𝔹→Distribution(ℝ)).λ(s:𝔹).if s then addD(δ((7:ℝ)),scaleD(2,δ((8:ℝ)))) else addD(scaleD(1/2,f(false)),scaleD(1/4,f(true))))(false))","ℝ","3/2"),
	Case("TerminalRetryStateSeed","massD((μ(f:𝔹→Distribution(ℝ)).λ(s:𝔹).if s then δ(if s then (7:ℝ) else undefined(ℝ)) else addD(scaleD(1/2,f(false)),scaleD(1/4,f(true))))(false))","ℝ","1/2"),
	Case("TerminalRetryNested","massD((μ(f:𝔹→Distribution(Distribution(ℕ))).λ(s:𝔹).if s then δ(δ((4:ℕ))) else addD(scaleD(1/2,f(false)),scaleD(1/4,f(true))))(false))","ℝ","1/2"),
	Case("TerminalRetryType","massD((μ(f:𝔹→Distribution(Type)).λ(s:𝔹).if s then δ(Distribution(ℝ)) else addD(scaleD(1/2,f(false)),scaleD(1/4,f(true))))(false))","ℝ","1/2"),
	Case("TerminalRetryHigherPoint","massD((μ(f:𝔹→Distribution(ℕ→ℕ)).λ(s:𝔹).if s then δ(λ(n:ℕ).n+1) else addD(scaleD(1/2,f(false)),scaleD(1/4,f(true))))(false))","ℝ","1/2"),
	Case("TerminalRetryCaptured","λ(v:ℝ).massD((μ(f:𝔹→Distribution(ℝ)).λ(s:𝔹).if s then δ(v) else addD(scaleD(1/2,f(false)),scaleD(1/4,f(true))))(false))","ℝ→ℝ","λ(v:ℝ). (1/2:ℝ)"),
	Case("TerminalRetryDensityAway","densityAtD((μ(f:𝔹→Distribution(ℝ)).λ(s:𝔹).if s then δ((7:ℝ)) else addD(scaleD(1/2,f(false)),scaleD(1/4,f(true))))(false),4)","ℝ","0"),
	Case("TerminalRetryDensityAt","densityAtD((μ(f:𝔹→Distribution(ℝ)).λ(s:𝔹).if s then δ((7:ℝ)) else addD(scaleD(1/2,f(false)),scaleD(1/4,f(true))))(false),7)","ℝ","undefined(ℝ)"),
	Case("TerminalRetryUnitRate","massD((μ(f:𝔹→Distribution(ℝ)).λ(s:𝔹).if s then δ((7:ℝ)) else addD(scaleD(1,f(false)),scaleD(1/4,f(true))))(false))","ℝ","undefined(ℝ)"),
	Case("TerminalRetryUnknownRate","λ(r:ℝ).massD((μ(f:𝔹→Distribution(ℝ)).λ(s:𝔹).if s then δ((7:ℝ)) else addD(scaleD(r,f(false)),scaleD(1/4,f(true))))(false))","ℝ→ℝ","λ(r:{r:ℝ | 0≤r∧r<1}). (-r+1)⁻¹·(1/4)"),
	Case("KernelBranchReturnUnitRate","massD((μ(f:𝔹→Distribution(ℝ)).λ(s:𝔹).if s then δ((7:ℝ)) else addD(scaleD(1,f(false)),scaleD(1/4,f(true))))(true))","ℝ","1"),
	Case("KernelBranchReturnNegative","massD((μ(f:𝔹→Distribution(ℝ)).λ(s:𝔹).if s then scaleD(-3,δ((6:ℝ))) else addD(scaleD(-2,f(false)),scaleD(1/4,f(true))))(true))","ℝ","-3"),
	Case("KernelBranchReturnChart","(μ(f:𝔹→Distribution(ℝ)).λ(s:𝔹).if s then Λx.[x≠0]·λ[x] else addD(scaleD(1,f(false)),scaleD(1/4,f(true))))(true)","Distribution(ℝ)","Λ(x:ℝ). [x≠0]·λ[x]"),
	Case("KernelBranchReturnHole","densityAtD((μ(f:𝔹→Distribution(ℝ)).λ(s:𝔹).if s then Λx.[x≠0]·λ[x] else addD(scaleD(1,f(false)),scaleD(1/4,f(true))))(true),0)","ℝ","0"),
	Case("KernelBranchReturnInside","densityAtD((μ(f:𝔹→Distribution(ℝ)).λ(s:𝔹).if s then Λx.[x≠0]·λ[x] else addD(scaleD(1,f(false)),scaleD(1/4,f(true))))(true),1)","ℝ","1"),
	Case("KernelBranchReturnMissingResult","massD((μ(f:𝔹→Distribution(ℝ)).λ(s:𝔹).if s then undefined(Distribution(ℝ)) else addD(scaleD(2,f(false)),scaleD(1/4,f(true))))(true))","ℝ","undefined(ℝ)"),
	Case("KernelBranchReturnMissingCall","massD((μ(f:𝔹→Distribution(ℝ)).λ(s:𝔹).if s then δ((7:ℝ)) else addD(scaleD(2,f(false)),scaleD(1/4,f(true))))(undefined(𝔹)))","ℝ","undefined(ℝ)"),
	Case("KernelBranchReturnMissingRate","massD((μ(f:𝔹→Distribution(ℝ)).λ(s:𝔹).if s then δ((7:ℝ)) else addD(scaleD(undefined(ℝ),f(false)),scaleD(1/4,f(true))))(true))","ℝ","1"),
	Case("KernelBranchReturnCapturedRate","λ(r:ℝ).massD((μ(f:𝔹→Distribution(ℝ)).λ(s:𝔹).if s then δ((7:ℝ)) else addD(scaleD(r,f(false)),scaleD(1/4,f(true))))(true))","ℝ→ℝ","λ(r:ℝ). (1:ℝ)"),
	Case("KernelBranchReturnFalseSide","massD((μ(f:𝔹→Distribution(ℝ)).λ(s:𝔹).if s then addD(scaleD(1,f(true)),scaleD(1/4,f(false))) else scaleD(-2,δ((4:ℝ))))(false))","ℝ","-2"),
	Case("KernelBranchReturnFreeSeed","λ(d:Distribution(ℝ)).(μ(f:𝔹→Distribution(ℝ)).λ(s:𝔹).if s then d else addD(scaleD(1,f(false)),scaleD(1/4,f(true))))(true)","Distribution(ℝ)→Distribution(ℝ)","λ(d:Distribution(ℝ)). d"),
	Case("KernelBranchReturnMissingPoint","λ(v:ℝ).massD((μ(f:𝔹→Distribution(ℝ)).λ(s:𝔹).if s then δ(v⁻¹) else addD(scaleD(1,f(false)),scaleD(1/4,f(true))))(true))","ℝ→ℝ","λ(v:{v:ℝ | v≠0}). (1:ℝ)"),
	Case("KernelBranchReturnType","(μ(f:𝔹→Distribution(Type)).λ(s:𝔹).if s then δ(Distribution(ℝ)) else addD(scaleD(1,f(false)),scaleD(1/4,f(true))))(true)","Distribution(Type)","δ(Distribution(ℝ))"),
	Case("KernelBranchReturnCopiedChart","(μ(f:𝔹→Distribution(Distribution(ℝ))).λ(s:𝔹).if s then δ(Λx.[x≠0]·λ[x]) else addD(scaleD(1,f(false)),scaleD(1/4,f(true))))(true)","Distribution(Distribution(ℝ))","δ(Λ(x:ℝ). [x≠0]·λ[x])"),
	Case("KernelBranchReturnOtherBranch","massD((μ(f:𝔹→Distribution(ℝ)).λ(s:𝔹).if s then δ((7:ℝ)) else addD(scaleD(1,f(false)),scaleD(1/4,f(true))))(false))","ℝ","undefined(ℝ)"),
	Case("ObservedBranchCritical","massD((μ(f:𝔹→Distribution(ℝ)).λ(s:𝔹).if s then δ((7:ℝ)) else addD(scaleD(1,f(false)),scaleD(1/4,f(true))))(false))","ℝ","undefined(ℝ)"),
	Case("ObservedBranchSupercritical","massD((μ(f:𝔹→Distribution(ℝ)).λ(s:𝔹).if s then δ((7:ℝ)) else addD(scaleD(3,f(false)),scaleD(1/3,f(true))))(false))","ℝ","undefined(ℝ)"),
	Case("ObservedBranchCriticalZeroExit","massD((μ(f:𝔹→Distribution(ℝ)).λ(s:𝔹).if s then δ((7:ℝ)) else addD(scaleD(1,f(false)),scaleD(0,f(true))))(false))","ℝ","0"),
	Case("ObservedBranchCriticalEmpty","massD((μ(f:𝔹→Distribution(ℝ)).λ(s:𝔹).if s then zeroD(ℝ) else addD(scaleD(2,f(false)),scaleD(1/4,f(true))))(false))","ℝ","0"),
	Case("ObservedBranchCriticalMissing","massD((μ(f:𝔹→Distribution(ℝ)).λ(s:𝔹).if s then δ(undefined(ℝ)) else addD(scaleD(2,f(false)),scaleD(0,f(true))))(false))","ℝ","undefined(ℝ)"),
	Case("ObservedBranchBalanced","massD(weightD(λ(y:ℝ).y,(μ(f:𝔹→Distribution(ℝ)).λ(s:𝔹).if s then addD(δ((-1:ℝ)),δ((1:ℝ))) else addD(scaleD(1,f(false)),scaleD(1/4,f(true))))(false)))","ℝ","0"),
	Case("ObservedBranchSuperBalanced","massD(weightD(λ(y:ℝ).y,(μ(f:𝔹→Distribution(ℝ)).λ(s:𝔹).if s then addD(δ((-1:ℝ)),δ((1:ℝ))) else addD(scaleD(3,f(false)),scaleD(2,f(true))))(false)))","ℝ","0"),
	Case("ObservedBranchDivergentReward","massD(weightD(λ(y:ℝ).y+1,(μ(f:𝔹→Distribution(ℝ)).λ(s:𝔹).if s then addD(δ((-1:ℝ)),δ((1:ℝ))) else addD(scaleD(1,f(false)),scaleD(1/4,f(true))))(false)))","ℝ","undefined(ℝ)"),
	Case("ObservedBranchPartialReward","massD(weightD(λ(y:ℝ).(y+1)⁻¹,(μ(f:𝔹→Distribution(ℝ)).λ(s:𝔹).if s then addD(δ((-1:ℝ)),δ((1:ℝ))) else addD(scaleD(1,f(false)),scaleD(0,f(true))))(false)))","ℝ","undefined(ℝ)"),
	Case("ObservedBranchZeroVisits","massD(weightD(λ(y:ℝ).(y+4)⁻¹,(μ(f:𝔹→Distribution(ℝ)).λ(s:𝔹).if s then addD(δ((-1:ℝ)),δ((1:ℝ))) else addD(scaleD(1,f(false)),scaleD(0,f(true))))(false)))","ℝ","0"),
	Case("ObservedBranchBind","massD(bindD((μ(f:𝔹→Distribution(ℝ)).λ(s:𝔹).if s then addD(δ((-1:ℝ)),δ((1:ℝ))) else addD(scaleD(1,f(false)),scaleD(1/4,f(true))))(false),λ(y:ℝ).scaleD(y,δ(y))))","ℝ","0"),
	Case("ObservedBranchInfiniteAtom","densityAtD((μ(f:𝔹→Distribution(ℝ)).λ(s:𝔹).if s then addD(δ((-1:ℝ)),δ((1:ℝ))) else addD(scaleD(2,f(false)),scaleD(1/4,f(true))))(false),-1)","ℝ","undefined(ℝ)"),
	Case("ObservedBranchOffSupport","densityAtD((μ(f:𝔹→Distribution(ℝ)).λ(s:𝔹).if s then addD(δ((-1:ℝ)),δ((1:ℝ))) else addD(scaleD(2,f(false)),scaleD(1/4,f(true))))(false),0)","ℝ","0"),
	Case("ObservedBranchZeroAtomDensity","densityAtD((μ(f:𝔹→Distribution(ℝ)).λ(s:𝔹).if s then δ((7:ℝ)) else addD(scaleD(2,f(false)),scaleD(0,f(true))))(false),7)","ℝ","0"),
	Case("ObservedBranchNegativeRetry","massD((μ(f:𝔹→Distribution(ℝ)).λ(s:𝔹).if s then δ((7:ℝ)) else addD(scaleD(-1,f(false)),scaleD(1/4,f(true))))(false))","ℝ","undefined(ℝ)"),
	Case("ObservedBranchNegativeExit","massD((μ(f:𝔹→Distribution(ℝ)).λ(s:𝔹).if s then δ((7:ℝ)) else addD(scaleD(1/2,f(false)),scaleD(-1,f(true))))(false))","ℝ","undefined(ℝ)"),
	Case("ObservedBranchMissingRetry","massD((μ(f:𝔹→Distribution(ℝ)).λ(s:𝔹).if s then δ((7:ℝ)) else addD(scaleD(undefined(ℝ),f(false)),scaleD(1/4,f(true))))(false))","ℝ","undefined(ℝ)"),
	Case("ObservedBranchMissingExit","massD((μ(f:𝔹→Distribution(ℝ)).λ(s:𝔹).if s then δ((7:ℝ)) else addD(scaleD(1/2,f(false)),scaleD(undefined(ℝ),f(true))))(false))","ℝ","undefined(ℝ)"),
	Case("ObservedBranchParameterRate","λ(r:ℝ).massD((μ(f:𝔹→Distribution(ℝ)).λ(s:𝔹).if s then δ((7:ℝ)) else addD(scaleD(r,f(false)),scaleD(1/4,f(true))))(false))","ℝ→ℝ","λ(r:{r:ℝ | 0≤r∧r<1}). (-r+1)⁻¹·(1/4)"),
	Case("ObservedBranchParameterExit","λ(q:ℝ).massD((μ(f:𝔹→Distribution(ℝ)).λ(s:𝔹).if s then δ((7:ℝ)) else addD(scaleD(1/2,f(false)),scaleD(q,f(true))))(false))","ℝ→ℝ","λ(q:{q:ℝ | 0≤q}). 2·abs(q)"),
	Case("ObservedBranchBothParameters","λ(r:ℝ).λ(q:ℝ).massD((μ(f:𝔹→Distribution(ℝ)).λ(s:𝔹).if s then δ((7:ℝ)) else addD(scaleD(r,f(false)),scaleD(q,f(true))))(false))","ℝ→ℝ→ℝ","λ(r:ℝ). λ(q:{q:ℝ | 0≤q∧0≤r}). [q≠0]·(guard(r<1,(-r+1)⁻¹·abs(q)))"),
	Case("ObservedBranchParameterState","λ(s:𝔹).massD((μ(f:𝔹→Distribution(ℝ)).λ(s:𝔹).if s then δ((7:ℝ)) else addD(scaleD(1,f(false)),scaleD(1/4,f(true))))(s))","𝔹→ℝ","λ(s:{s:𝔹 | s}). (1:ℝ)"),
	Case("ObservedBranchDensityParam","λ(y:ℝ).densityAtD((μ(f:𝔹→Distribution(ℝ)).λ(s:𝔹).if s then δ((7:ℝ)) else addD(scaleD(1,f(false)),scaleD(1/4,f(true))))(false),y)","ℝ→ℝ","λ(y:{y:ℝ | y≠7}). (0:ℝ)"),
	Case("ObservedBranchRaw","(μ(f:𝔹→Distribution(ℝ)).λ(s:𝔹).if s then addD(δ((-1:ℝ)),δ((1:ℝ))) else addD(scaleD(1,f(false)),scaleD(1/4,f(true))))(false)","Distribution(ℝ)","(μ(f:𝔹→Distribution(ℝ)). λ(s:𝔹). Λ(x:ℝ). if s then δ(-1)[x]+δ(1)[x] else (scaleD((1:ℝ),f(false)))[x]+(scaleD((1/4:ℝ),f(true)))[x])(false)"),
	Case("KernelPointSource","μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n=5 then δ((n:ℝ)) else f(n+2)","ℕ→Distribution(ℝ)","λ(n:ℕ). Λ(x:ℝ). if n≤5∧5≤n+2·divN(5 sub n,2) then δ(5)[x] else 0"),
	Case("KernelPointEven","massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n=5 then δ((n:ℝ)) else f(n+2))(0))","ℝ","0"),
	Case("KernelPointOdd","(μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n=5 then δ((n:ℝ)) else f(n+2))(1)","Distribution(ℝ)","δ((5:ℝ))"),
	Case("KernelPointAt","(μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n=5 then δ((n:ℝ)) else f(n+2))(5)","Distribution(ℝ)","δ((5:ℝ))"),
	Case("KernelPointPast","massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n=5 then δ((n:ℝ)) else f(n+2))(7))","ℝ","0"),
	Case("KernelPointReversed","(μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n≠8 then f(3+n) else δ((n:ℝ)))(2)","Distribution(ℝ)","δ((8:ℝ))"),
	Case("KernelPointLargeHit","massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n=1000000000 then δ(3) else f(n+13))(12))","ℝ","1"),
	Case("KernelPointLargeMiss","massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n=1000000000 then δ(3) else f(n+13))(3))","ℝ","0"),
	Case("KernelPointHoleEven","defined((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).f(guard(n≠2,n+2)))(0))","𝔹","false"),
	Case("KernelPointHoleOdd","massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).f(guard(n≠2,n+2)))(1))","ℝ","0"),
	Case("KernelPointHoleAt","defined((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).f(guard(n≠2,n+2)))(2))","𝔹","false"),
	Case("KernelPointHolePast","defined((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).f(guard(n≠2,n+2)))(4))","𝔹","true"),
	Case("KernelPointMissingSkipped","massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).f(guard(if n=5 then undefined(𝔹) else true,n+2)))(0))","ℝ","0"),
	Case("KernelPointMissingVisited","massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).f(guard(if n=5 then undefined(𝔹) else true,n+2)))(1))","ℝ","undefined(ℝ)"),
	Case("KernelPointPuncture","densityAtD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n=8 then (Λx.[x≠(n:ℝ)]·λ[x]) else f(3+n))(2),8)","ℝ","0"),
	Case("KernelPointRegular","densityAtD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n=8 then (Λx.[x≠(n:ℝ)]·λ[x]) else f(3+n))(2),7)","ℝ","1"),
	Case("KernelPointUnreachableMissing","defined((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n=5 then undefined(Distribution(ℝ)) else f(n+2))(0))","𝔹","true"),
	Case("KernelPointMultiHole","μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).f(guard(n≠2∧n≠5,n+2))","ℕ→Distribution(ℝ)"),
	Case("KernelCrossOver","massD(weightD(λ(t:ℕ).(t:ℝ),(λ(k:ℕ).μ(f:ℕ→Distribution(ℕ)).λ(n:ℕ).if n<k then f(n+2) else δ(n))(5)(0)))","ℝ","6"),
	Case("KernelCrossHit","massD(weightD(λ(t:ℕ).(t:ℝ),(λ(k:ℕ).μ(f:ℕ→Distribution(ℕ)).λ(n:ℕ).if n<k then f(n+2) else δ(n))(5)(1)))","ℝ","5"),
	Case("KernelCrossAt","massD(weightD(λ(t:ℕ).(t:ℝ),(λ(k:ℕ).μ(f:ℕ→Distribution(ℕ)).λ(n:ℕ).if n<k then f(n+2) else δ(n))(5)(5)))","ℝ","5"),
	Case("KernelCrossPast","massD(weightD(λ(t:ℕ).(t:ℝ),(λ(k:ℕ).μ(f:ℕ→Distribution(ℕ)).λ(n:ℕ).if n<k then f(n+2) else δ(n))(5)(8)))","ℝ","8"),
	Case("KernelCrossInclusive","massD(weightD(λ(t:ℕ).(t:ℝ),(λ(k:ℕ).μ(f:ℕ→Distribution(ℕ)).λ(n:ℕ).if n≤k then f(2+n) else δ(n))(5)(1)))","ℝ","7"),
	Case("KernelCrossReversed","massD(weightD(λ(t:ℕ).(t:ℝ),(λ(k:ℕ).μ(f:ℕ→Distribution(ℕ)).λ(n:ℕ).if k<n then δ(n) else f(3+n))(5)(1)))","ℝ","7"),
	Case("KernelCrossReversedEq","massD(weightD(λ(t:ℕ).(t:ℝ),(λ(k:ℕ).μ(f:ℕ→Distribution(ℕ)).λ(n:ℕ).if k≤n then δ(n) else f(3+n))(5)(1)))","ℝ","7"),
	Case("KernelCrossZeroBound","massD(weightD(λ(t:ℕ).(t:ℝ),(λ(k:ℕ).μ(f:ℕ→Distribution(ℕ)).λ(n:ℕ).if n<k then f(n+2) else δ(n))(0)(0)))","ℝ","0"),
	Case("KernelCrossLarge","massD(weightD(λ(t:ℕ).(t:ℝ),(λ(k:ℕ).μ(f:ℕ→Distribution(ℕ)).λ(n:ℕ).if n<k then f(n+13) else δ(n))(1000000000)(3)))","ℝ","1000000004"),
	Case("KernelCrossSigned","massD((λ(k:ℕ).μ(f:ℕ→Distribution(ℕ)).λ(n:ℕ).if n≤k then f(n+3) else scaleD(-3,δ(n)))(5)(2))","ℝ","-3"),
	Case("KernelCrossPuncture","densityAtD((λ(k:ℕ).μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n<k then f(n+2) else (Λx.[x≠(n:ℝ)]·λ[x]))(5)(0),6)","ℝ","0"),
	Case("KernelCrossRegular","densityAtD((λ(k:ℕ).μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n<k then f(n+2) else (Λx.[x≠(n:ℝ)]·λ[x]))(5)(0),5)","ℝ","1"),
	Case("KernelCrossMissing","defined((μ(f:ℕ→Distribution(ℕ)).λ(n:ℕ).if n<undefined(ℕ) then f(n+3) else δ(n))(0))","𝔹","false"),
	Case("KernelCrossHiddenMissing","defined((λ(k:ℕ).μ(f:ℕ→Distribution(ℕ)).λ(n:ℕ).if n≤k then f(n+2) else undefined(Distribution(ℕ)))(5)(2))","𝔹","false"),
	Case("KernelCrossCapturedLeaf","λ(h:ℕ→Distribution(ℝ)).(μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n<5 then f(n+2) else h(n))(0)","(ℕ→Distribution(ℝ))→Distribution(ℝ)","λ(h:ℕ→Distribution(ℝ)). h(6)"),
	Case("KernelCrossConstant","λ(k:ℕ).μ(f:ℕ→Distribution(Type)).λ(n:ℕ).if n<k then f(n+7) else δ(Distribution(ℝ))","ℕ→ℕ→Distribution(Type)","λ(k:ℕ). λ(n:{n:ℕ | defined(k)}). δ(Distribution(ℝ))"),
	Case("KernelThresholdExclusive","λ(k:ℕ).μ(f:ℕ→Distribution(ℕ)).λ(n:ℕ).if n<k then f(n+1) else δ(n)","ℕ→ℕ→Distribution(ℕ)","λ(k:ℕ). λ(n:ℕ). Λ(x:ℕ). if n<k then δ(k)[x] else δ(n)[x]"),
	Case("KernelThresholdInclusive","λ(k:ℕ).μ(f:ℕ→Distribution(ℕ)).λ(n:ℕ).if n≤k then f(n+1) else δ(n)","ℕ→ℕ→Distribution(ℕ)","λ(k:ℕ). λ(n:ℕ). Λ(x:ℕ). if n≤k then δ(k+1)[x] else δ(n)[x]"),
	Case("KernelThresholdLessFlip","massD(weightD(λ(t:ℕ).(t:ℝ),(λ(k:ℕ).μ(f:ℕ→Distribution(ℕ)).λ(n:ℕ).if k≤n then δ(n) else f(n+1))(4)(1)))","ℝ","4"),
	Case("KernelThresholdLessEqFlip","massD(weightD(λ(t:ℕ).(t:ℝ),(λ(k:ℕ).μ(f:ℕ→Distribution(ℕ)).λ(n:ℕ).if k<n then δ(n) else f(n+1))(4)(1)))","ℝ","5"),
	Case("KernelThresholdAtExclusive","massD(weightD(λ(t:ℕ).(t:ℝ),(λ(k:ℕ).μ(f:ℕ→Distribution(ℕ)).λ(n:ℕ).if n<k then f(n+1) else δ(n))(4)(4)))","ℝ","4"),
	Case("KernelThresholdAtInclusive","massD(weightD(λ(t:ℕ).(t:ℝ),(λ(k:ℕ).μ(f:ℕ→Distribution(ℕ)).λ(n:ℕ).if n≤k then f(n+1) else δ(n))(4)(4)))","ℝ","5"),
	Case("KernelThresholdBeyond","massD(weightD(λ(t:ℕ).(t:ℝ),(λ(k:ℕ).μ(f:ℕ→Distribution(ℕ)).λ(n:ℕ).if n≤k then f(n+1) else δ(n))(4)(8)))","ℝ","8"),
	Case("KernelThresholdZero","massD(weightD(λ(t:ℕ).(t:ℝ),(λ(k:ℕ).μ(f:ℕ→Distribution(ℕ)).λ(n:ℕ).if n<k then f(n+1) else δ(n))(0)(0)))","ℝ","0"),
	Case("KernelThresholdBefore","massD(weightD(λ(t:ℕ).(t:ℝ),(λ(k:ℕ).μ(f:ℕ→Distribution(ℕ)).λ(n:ℕ).if n≤k then δ(n) else f(3+n))(4)(2)))","ℝ","2"),
	Case("KernelThresholdSilent","massD((λ(k:ℕ).μ(f:ℕ→Distribution(ℕ)).λ(n:ℕ).if n≤k then δ(n) else f(3+n))(4)(6))","ℝ","0"),
	Case("KernelThresholdAfter","massD((λ(k:ℕ).μ(f:ℕ→Distribution(ℕ)).λ(n:ℕ).if k<n then f(n+3) else δ(n))(4)(6))","ℝ","0"),
	Case("KernelThresholdMissing","defined((μ(f:ℕ→Distribution(ℕ)).λ(n:ℕ).if n≤undefined(ℕ) then f(n+1) else δ(n))(5))","𝔹","false"),
	Case("KernelThresholdMissingSilent","defined((μ(f:ℕ→Distribution(ℕ)).λ(n:ℕ).if undefined(ℕ)<n then f(3+n) else δ(n))(10))","𝔹","false"),
	Case("KernelThresholdHigher","λ(h:ℕ→ℕ).(μ(f:ℕ→Distribution(ℕ)).λ(n:ℕ).if n<h(7) then f(1+n) else δ(n))(0)","(ℕ→ℕ)→Distribution(ℕ)","λ(h:ℕ→ℕ). Λ(x:ℕ). if 0<h(7) then δ(h(7))[x] else δ(0)[x]"),
	Case("KernelThresholdComputed","massD(weightD(λ(t:ℕ).(t:ℝ),(λ(k:ℕ).μ(f:ℕ→Distribution(ℕ)).λ(n:ℕ).if n≤k+2 then f(n+1) else δ(n))(4)(1)))","ℝ","7"),
	Case("KernelThresholdDensity","densityAtD((λ(k:ℕ).μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n≤k then f(n+1) else (Λx.[x≠(n:ℝ)]·λ[x]))(4)(1),5)","ℝ","0"),
	Case("KernelThresholdRegular","densityAtD((λ(k:ℕ).μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n≤k then f(n+1) else (Λx.[x≠(n:ℝ)]·λ[x]))(4)(1),6)","ℝ","1"),
	Case("KernelThresholdStride","λ(k:ℕ).μ(f:ℕ→Distribution(ℕ)).λ(n:ℕ).if n<k then f(n+2) else δ(n)","ℕ→ℕ→Distribution(ℕ)","λ(k:ℕ). λ(n:ℕ). Λ(x:ℕ). if n<k then δ(n+divN((k sub n)+1,2)·2)[x] else δ(n)[x]"),
	Case("KernelThresholdStateDependent","λ(h:ℕ→ℕ).μ(f:ℕ→Distribution(ℕ)).λ(n:ℕ).if n<h(n) then f(n+1) else δ(n)","(ℕ→ℕ)→ℕ→Distribution(ℕ)"),
	Case("KernelHitSource","μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n=5 then δ((n:ℝ)) else f(n+1)","ℕ→Distribution(ℝ)","λ(n:ℕ). Λ(x:ℝ). if n≤5 then δ(5)[x] else 0"),
	Case("KernelHitBefore","(μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n=5 then δ((n:ℝ)) else f(n+1))(2)","Distribution(ℝ)","δ((5:ℝ))"),
	Case("KernelHitAt","massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n=5 then δ((n:ℝ)) else f(n+1))(5))","ℝ","1"),
	Case("KernelHitAbove","massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n=5 then δ((n:ℝ)) else f(n+1))(6))","ℝ","0"),
	Case("KernelHitBillion","massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n=1000000000 then δ(7) else f(n+1))(0))","ℝ","1"),
	Case("KernelHitBoundary","(μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if 3≤n∧n≤3 then δ((n:ℝ)) else f(n+1))(1)","Distribution(ℝ)","δ((3:ℝ))"),
	Case("KernelHitTail","μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n<5 then f(n+1) else δ((n:ℝ))","ℕ→Distribution(ℝ)","λ(n:ℕ). Λ(x:ℝ). if n≤4 then δ(5)[x] else δ((n:ℝ))[x]"),
	Case("KernelHitTailBelow","(μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n<5 then f(n+1) else δ((n:ℝ)))(0)","Distribution(ℝ)","δ((5:ℝ))"),
	Case("KernelHitTailAbove","(μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n<5 then f(n+1) else δ((n:ℝ)))(8)","Distribution(ℝ)","δ((8:ℝ))"),
	Case("KernelHitTailSigned","massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n<5 then f(n+1) else scaleD(-2,δ((n:ℝ))))(0))","ℝ","-2"),
	Case("KernelHitPuncture","densityAtD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n=5 then (Λx.[x≠(n:ℝ)]·λ[x]) else f(n+1))(0),5)","ℝ","0"),
	Case("KernelHitDensity","densityAtD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n=5 then (Λx.[x≠(n:ℝ)]·λ[x]) else f(n+1))(0),6)","ℝ","1"),
	Case("KernelHitCaptured","λ(h:ℕ→Distribution(ℝ)).(μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n<5 then f(1+n) else h(n))(1)","(ℕ→Distribution(ℝ))→Distribution(ℝ)","λ(h:ℕ→Distribution(ℝ)). h(5)"),
	Case("KernelHitMissing","defined((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n=5 then undefined(Distribution(ℝ)) else f(n+1))(0))","𝔹","false"),
	Case("KernelHitPastMissing","defined((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n=5 then undefined(Distribution(ℝ)) else f(n+1))(6))","𝔹","true"),
	Case("KernelHitNested","(μ(f:ℕ→Distribution(Distribution(ℝ))).λ(n:ℕ).if n=2 then δ(δ((n:ℝ))) else f(n+1))(0)","Distribution(Distribution(ℝ))","δ(δ((2:ℝ)))"),
	Case("KernelHitUnknownBelow","λ(p:ℕ→𝔹).μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if if n<5 then p(n) else n=5 then δ(2) else f(n+1)","(ℕ→𝔹)→ℕ→Distribution(ℝ)"),
	Case("KernelHitSkips","μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n=5 then δ(5) else f(n+2)","ℕ→Distribution(ℝ)","λ(n:ℕ). Λ(x:ℝ). if n≤5∧5≤n+2·divN(5 sub n,2) then δ(5)[x] else 0"),
	Case("KernelReturnSource","μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n=0 then δ(7) else f(n+1)","ℕ→Distribution(ℝ)","λ(n:ℕ). Λ(x:ℝ). if n=0 then δ(7)[x] else 0"),
	Case("KernelReturnHere","massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n=0 then δ(7) else f(n+1))(0))","ℝ","1"),
	Case("KernelReturnSilent","massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n=0 then δ(7) else f(n+1))(1))","ℝ","0"),
	Case("KernelReturnBillion","massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n=0 then δ(7) else f(n+1))(1000000000))","ℝ","0"),
	Case("KernelReturnSigned","massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n<5 then scaleD(-3,δ((n:ℝ))) else f(n+3))(4))","ℝ","-3"),
	Case("KernelReturnSignedPast","massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n<5 then scaleD(-3,δ((n:ℝ))) else f(n+3))(5))","ℝ","0"),
	Case("KernelReturnStrided","μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n<5 then scaleD(-3,δ((n:ℝ))) else f(n+3)","ℕ→Distribution(ℝ)","λ(n:ℕ). Λ(x:ℝ). if n≤4 then -3·δ((n:ℝ))[x] else 0"),
	Case("KernelReturnPuncture","densityAtD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if 2≤n then f(2+n) else (Λx.[x≠0]·λ[x]))(0),0)","ℝ","0"),
	Case("KernelReturnDensity","densityAtD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if 2≤n then f(2+n) else (Λx.[x≠0]·λ[x]))(1),3)","ℝ","1"),
	Case("KernelReturnQuietDensity","densityAtD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if 2≤n then f(2+n) else (Λx.[x≠0]·λ[x]))(2),0)","ℝ","0"),
	Case("KernelReturnMissing","defined((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n≤2 then undefined(Distribution(ℝ)) else f(n+1))(1))","𝔹","false"),
	Case("KernelReturnPastMissing","defined((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n≤2 then undefined(Distribution(ℝ)) else f(n+1))(3))","𝔹","true"),
	Case("KernelReturnMissingTest","massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if (if n=0 then undefined(𝔹) else false) then δ(4) else f(n+1))(0))","ℝ","undefined(ℝ)"),
	Case("KernelReturnPastTest","massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if (if n=0 then undefined(𝔹) else false) then δ(4) else f(n+1))(1))","ℝ","0"),
	Case("KernelReturnCaptured","λ(h:ℕ→Distribution(ℝ)).(μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n≤2 then h(n) else f(n+1))(2)","(ℕ→Distribution(ℝ))→Distribution(ℝ)","λ(h:ℕ→Distribution(ℝ)). h(2)"),
	Case("KernelReturnNested","massD((μ(f:ℕ→Distribution(Distribution(ℝ))).λ(n:ℕ).if n<2 then δ(Λx.[x≠0]·λ[x]) else f(n+1))(1))","ℝ","1"),
	Case("KernelReturnType","(μ(f:ℕ→Distribution(Type)).λ(n:ℕ).if n<2 then δ(Distribution(ℝ)) else f(n+1))(0)","Distribution(Type)","δ(Distribution(ℝ))"),
	Case("KernelReturnUnknown","λ(p:ℕ→𝔹).μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if p(n) then δ(3) else f(n+1)","(ℕ→𝔹)→ℕ→Distribution(ℝ)","λ(p:ℕ→𝔹). μ(f:ℕ→Distribution(ℝ)). λ(n:ℕ). Λ(x:ℝ). if p(n) then δ(3)[x] else (f(n+1))[x]"),
	Case("KernelReturnAtFive","μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n=5 then δ(4) else f(n+1)","ℕ→Distribution(ℝ)","λ(n:ℕ). Λ(x:ℝ). if n≤5 then δ(4)[x] else 0"),
	Case("KernelReturnLater","massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n=5 then δ(4) else f(n+1))(2))","ℝ","1"),
	Case("KernelBoundedStart","massD((μ(f:ℕ→Distribution(ℝ)).λ(x:ℕ).f(guard(x<9,x+1)))(0))","ℝ","undefined(ℝ)"),
	Case("KernelBoundedLeap","massD((μ(f:ℕ→Distribution(ℕ→ℕ)).λ(x:ℕ).f(guard(x≤9,3+x)))(1))","ℝ","undefined(ℝ)"),
	Case("KernelBoundedPast","massD((μ(f:ℕ→Distribution(ℝ)).λ(x:ℕ).f(guard(x≤9,x+11)))(1000))","ℝ","undefined(ℝ)"),
	Case("KernelBoundedBillion","massD((μ(f:ℕ→Distribution(ℝ)).λ(x:ℕ).f(guard(x<1000000000,x+3)))(0))","ℝ","undefined(ℝ)"),
	Case("KernelBoundedFunc","defined((μ(f:ℕ→Distribution(ℝ)).λ(x:ℕ).f(guard(x<8,x+1))))","𝔹","true"),
	Case("KernelBoundedCapture","λ(b:ℕ).μ(f:ℕ→Distribution(ℝ)).λ(x:ℕ).f(guard(x≤b,x+7))","ℕ→ℕ→Distribution(ℝ)","λ(b:ℕ). λ(x:ℕ). undefined(Distribution(ℝ))"),
	Case("KernelBoundedComputed","λ(b:ℕ).massD((μ(f:ℕ→Distribution(ℝ)).λ(x:ℕ).f(guard(x<b+3,2+x)))(1))","ℕ→ℝ","λ(b:ℕ). undefined(ℝ)"),
	Case("KernelBoundedHigherCap","λ(h:ℕ→ℕ).massD((μ(f:ℕ→Distribution(ℝ)).λ(x:ℕ).f(guard(x<h(7),x+1)))(0))","(ℕ→ℕ)→ℝ","λ(h:ℕ→ℕ). undefined(ℝ)"),
	Case("KernelBoundedAndLeft","λ(p:ℕ→𝔹).massD((μ(f:ℕ→Distribution(ℝ)).λ(x:ℕ).f(guard(x<10∧p(x),x+2)))(0))","(ℕ→𝔹)→ℝ","λ(p:ℕ→𝔹). undefined(ℝ)"),
	Case("KernelBoundedAndRight","λ(p:ℕ→𝔹).massD((μ(f:ℕ→Distribution(ℝ)).λ(x:ℕ).f(guard(p(x)∧x≤20,x+3)))(0))","(ℕ→𝔹)→ℝ","λ(p:ℕ→𝔹). undefined(ℝ)"),
	Case("KernelBoundedOr","λ(b:ℕ).massD((μ(f:ℕ→Distribution(ℝ)).λ(x:ℕ).f(guard(x<b∨(5<x∧x≤11),x+1)))(0))","ℕ→ℝ","λ(b:ℕ). undefined(ℝ)"),
	Case("KernelBoundedChoice","λ(p:ℕ→𝔹).massD((μ(f:ℕ→Distribution(ℝ)).λ(x:ℕ).f(guard(if p(x) then x<9 else x≤25,x+7)))(0))","(ℕ→𝔹)→ℝ","λ(p:ℕ→𝔹). undefined(ℝ)"),
	Case("KernelBoundedChoiceTest","λ(p:ℕ→𝔹).massD((μ(f:ℕ→Distribution(ℝ)).λ(x:ℕ).f(guard(if x<9 then p(x) else false,x+1)))(1))","(ℕ→𝔹)→ℝ","λ(p:ℕ→𝔹). undefined(ℝ)"),
	Case("KernelBoundedMissingCap","massD((μ(f:ℕ→Distribution(ℝ)).λ(x:ℕ).f(guard(x<undefined(ℕ),x+1)))(2))","ℝ","undefined(ℝ)"),
	Case("KernelBoundedMissingBranch","λ(p:ℕ→𝔹).massD((μ(f:ℕ→Distribution(ℝ)).λ(x:ℕ).f(guard(if p(x) then undefined(𝔹) else x<5,x+1)))(1))","(ℕ→𝔹)→ℝ","λ(p:ℕ→𝔹). undefined(ℝ)"),
	Case("KernelBoundedUnknownOr","λ(p:ℕ→𝔹).μ(f:ℕ→Distribution(ℝ)).λ(x:ℕ).f(guard(x<9∨p(x),x+2))","(ℕ→𝔹)→ℕ→Distribution(ℝ)","λ(p:ℕ→𝔹). μ(f:ℕ→Distribution(ℝ)). λ(x:ℕ). f(guard(x<9∨p(x),x+2))"),
	Case("KernelBoundedDepends","λ(h:ℕ→ℕ).μ(f:ℕ→Distribution(ℝ)).λ(x:ℕ).f(guard(x<h(x),x+3))","(ℕ→ℕ)→ℕ→Distribution(ℝ)","λ(h:ℕ→ℕ). μ(f:ℕ→Distribution(ℝ)). λ(x:ℕ). f(guard(x<h(x),x+3))"),
	Case("KernelBoundedStalls","μ(f:ℕ→Distribution(ℝ)).λ(x:ℕ).f(guard(x<9,x))","ℕ→Distribution(ℝ)","λ(x:{x:ℕ | x≤8}). Λ(x1:ℝ). 0"),
	Case("KernelBoundedSkipHole","μ(f:ℕ→Distribution(ℝ)).λ(x:ℕ).f(guard(x≠3,x+2))","ℕ→Distribution(ℝ)","λ(x:{x:ℕ | 4≤x∨x+2·divN(3 sub x,2)≤2}). Λ(x1:ℝ). 0"),
	Case("KernelHoleUnknown","λ(p:ℕ→𝔹).μ(f:ℕ→Distribution(ℝ)).λ(x:ℕ).f(guard(p(x),x+1))","(ℕ→𝔹)→ℕ→Distribution(ℝ)"),
	Case("KernelHoleStride","μ(f:ℕ→Distribution(ℝ)).λ(x:ℕ).f(guard(x≠2,x+2))","ℕ→Distribution(ℝ)","λ(x:{x:ℕ | 3≤x∨x+2·divN(2 sub x,2)≤1}). Λ(x1:ℝ). 0"),
	Case("KernelWalkMass","massD("~walk()~")","ℝ","1"),
	Case("KernelWalkMean","massD(weightD(λ(n:ℕ).(n:ℝ),"~walk()~"))","ℝ","1"),
	Case("KernelWalkSecond","massD(weightD(λ(n:ℕ).(n:ℝ)^2,"~walk()~"))","ℝ","3"),
	Case("KernelWalkStride","massD(weightD(λ(n:ℕ).(n:ℝ),"~walk("3","2+n")~"))","ℝ","5"),
	Case("KernelWalkUnnormalized","massD("~walk("0","n+1","")~")","ℝ","2"),
	Case("KernelWalkUnbounded","massD("~walk("0","n+1","1","1")~")","ℝ","undefined(ℝ)"),
	Case("KernelWalkZeroRate","massD(weightD(λ(n:ℕ).1/((n:ℝ)-2),"~walk("0","n+1","1/2","0")~"))","ℝ","undefined(ℝ)"),
	Case("KernelWalkMissingInput","massD("~walk("undefined(ℕ)")~")","ℝ","undefined(ℝ)"),
	Case("KernelWalkMissingRate","massD("~walk("0","n+1","1/2","undefined(ℝ)")~")","ℝ","undefined(ℝ)"),
	Case("KernelWalkMissingEmission","massD("~walk("0","n+1","undefined(ℝ)")~")","ℝ","undefined(ℝ)"),
	Case("KernelWalkSymbolicRate","λ(q:ℝ).massD("~walk("0","n+1","1/2","q")~")","ℝ→ℝ"),
	Case("KernelWalkCapturedRate","massD(((λ(q:ℝ)."~walk("0","n+1","1/2","q")~")(1/4)))","ℝ","2/3"),
	Case("KernelWalkSource",walk("3","2+n"),"Distribution(ℕ)"),
	Case("KernelFixDummyRetry","(μ(f:Unit→Distribution(ℕ)).λ(u:Unit).addD(scaleD(1/2,δ(7)),scaleD(1/2,f(u))))(())","Distribution(ℕ)","δ(7)"),
	Case("KernelFixStateRate","massD((μ(f:ℕ→Distribution(ℕ)).λ(n:ℕ).addD(scaleD(1/4,δ(n)),scaleD(1/2,f(n))))(8))","ℝ","1/2"),
	Case("KernelFixMissingInput","(μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).f(n))(0 sub 1)","Distribution(ℝ)","undefined(Distribution(ℝ))"),
	Case("KernelFixAbsentGuard","massD((μ(f:ℕ→Distribution(ℕ)).λ(n:ℕ).if n<3 then δ(n) else f(guard(n≠5,n)))(5))","ℝ","undefined(ℝ)"),
	Case("KernelFixActiveGuard","massD((μ(f:ℕ→Distribution(ℕ)).λ(n:ℕ).if n<3 then δ(n) else f(guard(n≠5,n)))(4))","ℝ","0"),
	Case("KernelFixContinuousSeed","densityAtD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n=0 then Λx. [x≠0]·λ[x] else f(n))(0),0)","ℝ","0"),
	Case("KernelFixZeroVisits","massD(weightD(λ(n:ℕ).undefined(ℝ),(μ(f:Unit→Distribution(ℕ)).λ(u:Unit).f(u))(())))","ℝ","0"),
	Case("KernelFixWeightedVisit","massD(weightD(λ(n:ℕ).undefined(ℝ),(μ(f:Unit→Distribution(ℕ)).λ(u:Unit).addD(scaleD(0,δ(7)),scaleD(1/2,f(u))))(())))","ℝ","undefined(ℝ)"),
	Case("KernelFixNestedSelf","massD((μ(f:Unit→Distribution(Distribution(ℝ))).λ(u:Unit).f(u))(()))","ℝ","0"),
	Case("KernelFixFunctionAtom","massD((μ(f:ℕ→Distribution(ℕ→ℕ)).λ(n:ℕ).addD(scaleD(1/2,δ(λ(i:ℕ).i+n)),scaleD(1/2,f(n))))(3))","ℝ","1"),
	Case("KernelFixMissingRate","defined((μ(f:Unit→Distribution(ℕ)).λ(u:Unit).addD(δ(7),scaleD(undefined(ℝ),f(u))))(()))","𝔹","false"),
	Case("KernelFixDummyLiteral","(μ(f:Unit→Distribution(ℕ)).λ(u:Unit).addD(scaleD(1/2,δ(7)),scaleD(1/2,f(()))))(())","Distribution(ℕ)","δ(7)"),
	Case("RestrictedCallGuardedAtoms","μ(f:ℕ→Distribution(ℕ)).λ(n:ℕ).if n<3 then δ(n) else f(guard(n≠5,n))","ℕ→Distribution(ℕ)","λ(n:ℕ). Λ(x:ℕ). if n≤2 then δ(n)[x] else (guard(n≠5,Λ(x:ℕ). 0))[x]"),
	Case("RestrictedCallIndependentTest","λ(h:ℕ→𝔹).μ(f:ℕ→Distribution(ℕ)).λ(n:ℕ).if h(n) then δ(n) else f(guard(h(0),n))","(ℕ→𝔹)→ℕ→Distribution(ℕ)","λ(h:ℕ→𝔹). λ(n:ℕ). Λ(x:ℕ). if h(n) then δ(n)[x] else (guard(h(0),Λ(x:ℕ). 0))[x]"),
	Case("RestrictedCallGuardedLebesgue","densityAtD((μ(f:ℝ→Distribution(ℝ)).λ(x:ℝ).if x<0 then lebesgueD() else f(guard(0<x,x)))(-1),0)","ℝ","1"),
	Case("RestrictedCallSeedMass","massD((μ(f:ℕ→Distribution(ℕ)).λ(n:ℕ).if n<3 then δ(n) else f(guard(n≠5,n)))(2))","ℝ","1"),
	Case("RestrictedCallOutsideMass","massD((μ(f:ℕ→Distribution(ℕ)).λ(n:ℕ).if n<3 then δ(n) else f(guard(n≠5,n)))(4))","ℝ","0"),
	Case("RestrictedCallDistBranch","(μ(f:Distribution(ℝ)→ℝ).λ(d:Distribution(ℝ)).if massD(d)<2 then 7 else f(if 0<massD(d) then d else undefined(Distribution(ℝ))))(δ((0:ℝ)))","ℝ","7"),
	Case("StrictMissingGuardedDist","λ(p:𝔹).guard(p,undefined(Distribution(ℝ)))","𝔹→Distribution(ℝ)","λ(p:𝔹). undefined(Distribution(ℝ))"),
	Case("StrictMissingGuardedDensity","λ(h:ℕ→𝔹).densityAtD(guard(h(0),undefined(Distribution(ℝ))),0)","(ℕ→𝔹)→ℝ","λ(h:ℕ→𝔹). undefined(ℝ)"),
	Case("StrictMissingSequencedMass","λ(h:ℕ→ℝ).massD(seq(h(0),undefined(Distribution(ℝ))))","(ℕ→ℝ)→ℝ","λ(h:ℕ→ℝ). undefined(ℝ)"),
	Case("StrictMissingDiracPair","λ(p:𝔹).massD(δ(((undefined(ℝ),p):ℝ×𝔹)))","𝔹→ℝ","λ(p:𝔹). undefined(ℝ)"),
	Case("PointwiseFixRestrictedAtoms","μ(f:ℕ→Distribution(ℕ)).λ(n:ℕ).if n<3 then δ(n) else f(n)","ℕ→Distribution(ℕ)","λ(n:ℕ). Λ(x:ℕ). if n≤2 then δ(n)[x] else 0"),
	Case("PointwiseFixRestrictedMass","λ(n:ℕ).massD((μ(f:ℕ→Distribution(ℕ)).λ(k:ℕ).if k<3 then δ(k) else f(k))(n))","ℕ→ℝ","λ(n:ℕ). [n≤2]"),
	Case("PointwiseFixEmitting","μ(f:ℕ→Distribution(ℕ)).λ(n:ℕ).if n<3 then δ(n) else addD(δ(n),f(n))","ℕ→Distribution(ℕ)","λ(n:ℕ). Λ(x:ℕ). if n≤2 then δ(n)[x] else (∑(i:ℤ). δ(n)[x])"),
	Case("PointwiseFixCaptured","λ(h:ℕ→𝔹).μ(f:ℕ→Distribution(ℕ)).λ(n:ℕ).if h(n) then δ(n) else f(n)","(ℕ→𝔹)→ℕ→Distribution(ℕ)","λ(h:ℕ→𝔹). λ(n:ℕ). Λ(x:ℕ). if h(n) then δ(n)[x] else 0"),
	Case("PointwiseFixDistributionState","(μ(f:Distribution(ℝ)→ℝ).λ(d:Distribution(ℝ)).if massD(d)<2 then 5 else f(d))(δ((3:ℝ)))","ℝ","5"),
	Case("PointwiseFixDistributionStateOutside","(μ(f:Distribution(ℝ)→ℝ).λ(d:Distribution(ℝ)).if massD(d)<2 then 5 else f(d))(scaleD(2,δ((3:ℝ))))","ℝ","undefined(ℝ)"),
	Case("PointwiseFixContinuousOutput","densityAtD((μ(f:ℝ→Distribution(ℝ)).λ(x:ℝ).if x<0 then lebesgueD() else f(x))(-1),0)","ℝ","1"),
	Case("PointwiseFixHigherOutcome","massD((μ(f:ℕ→Distribution(ℕ→ℕ)).λ(n:ℕ).if n=0 then δ(λ(j:ℕ).j) else f(n))(0))","ℝ","1"),
	Case("FlatFixedDistFunction","massD((μ(f:Unit→Distribution(ℝ)).λ(u:Unit).if a<0 then δ((3:ℝ)) else f(u))(()))","ℝ","[a<0]"),
	Case("FlatFixedDistribution","massD(μ(d:Distribution(ℝ)).addD(δ((1:ℝ)),scaleD(1/2,d)))","ℝ","2"),
	Case("ConditionalFixFamily","(μ(d:Distribution(ℝ)).if 0<a then "~retryHalf~" else "~retryQuarter~")","Distribution(ℝ)","Λ(x:ℝ). if 0<a then 2·δ(1)[x] else 4/3·δ(2)[x]"),
	Case("ConditionalFixMass","massD((μ(d:Distribution(ℝ)).if 0<a then "~retryHalf~" else "~retryQuarter~"))","ℝ","[0<a]·2+[a≤0]·(4/3)"),
	Case("ConditionalFixDensity","densityAtD((μ(d:Distribution(ℝ)).if 0<a then "~retryHalf~" else "~retryQuarter~"),1)","ℝ","guard(a≤0,(0:ℝ))"),
	Case("ConditionalFixNested","massD((μ(d:Distribution(ℝ)).if 0<a then (if b<1 then "~retryHalf~" else "~retryQuarter~") else d))","ℝ","[0<a]·([b<1]·2+[1≤b]·(4/3))"),
	Case("ConditionalFixPartial","λ(h:ℕ→𝔹).massD((μ(d:Distribution(ℝ)).if h(0) then d else "~retryHalf~"))","(ℕ→𝔹)→ℝ","λ(h:ℕ→𝔹). [h(0)]·0+[¬h(0)]·2"),
	Case("ConditionalFixMissing","massD((μ(d:Distribution(ℝ)).if undefined(𝔹) then "~retryHalf~" else "~retryQuarter~"))","ℝ","undefined(ℝ)"),
	Case("ConditionalFixDivergent","massD((μ(d:Distribution(ℝ)).if a<0 then "~retryHalf~" else addD(δ((0:ℝ)),d)))","ℝ","guard(a<0,(2:ℝ))"),
	Case("ConditionalFixShift","massD((μ(d:Distribution(ℕ)).if a<0 then addD(δ(0),scaleD(1/2,bindD(d,λ(n:ℕ).δ(n+1)))) else δ(0)))","ℝ","[a<0]·2+[0≤a]"),
	Case("ConditionalFixInvolution","massD((μ(d:Distribution(ℝ)).if a<0 then addD(δ((1:ℝ)),scaleD(1/2,bindD(d,λ(x:ℝ).δ(-x)))) else d))","ℝ","[a<0]·2"),
	Case("ConditionalFixFunctionOutcome","massD((μ(d:Distribution(ℕ→ℕ)).if a<0 then δ(λ(n:ℕ).n) else addD(δ(λ(n:ℕ).n),scaleD(1/2,d))))","ℝ","[a<0]+[0≤a]·2"),
	Case("ConditionalFixDistributionOutcome","massD((μ(d:Distribution(Distribution(ℕ))).if a<0 then δ(δ(0)) else addD(δ(δ(1)),scaleD(1/2,d))))","ℝ","[a<0]+[0≤a]·2"),
	Case("ConditionalFixScalarArgument","λ(n:ℕ).massD((μ(d:Distribution(ℝ)).if n=0 then "~retryHalf~" else "~retryQuarter~"))","ℕ→ℝ","λ(n:ℕ). [n=0]·2+[n≠0]·(4/3)"),
	Case("ConditionalFixGuarded","massD(μ(d:Distribution(ℝ)).guard(a<0,"~retryHalf~"))","ℝ","guard(a<0,(2:ℝ))"),
	Case("ConditionalFixGuardedZero","massD(μ(d:Distribution(ℝ)).guard(a<0,d))","ℝ","guard(a<0,(0:ℝ))"),
	Case("ConditionalFixGuardedFalse","massD(μ(d:Distribution(ℝ)).guard(false,d))","ℝ","undefined(ℝ)"),
	Case("ConditionalFixGuardedNested","massD((μ(d:Distribution(ℝ)).if a<0 then guard(b<1,"~retryHalf~") else "~retryQuarter~"))","ℝ","[a<0]·(guard(b<1,(2:ℝ)))+[0≤a]·(4/3)"),
	Case("ConditionalFixGuardedFunction","λ(h:ℕ→𝔹).massD(μ(d:Distribution(ℝ)).guard(h(0),"~retryHalf~"))","(ℕ→𝔹)→ℝ","λ(h:{h:ℕ→𝔹 | h(0)}). (2:ℝ)"),
	Case("AtomicRetryFair","μ(d:Distribution(ℝ)).Λx. 1/2·δ(0)[x]+1/2·d[x]","Distribution(ℝ)","δ((0:ℝ))"),
	Case("AtomicRetrySwapped","μ(d:Distribution(ℝ)).Λx. 1/2·d[x]+1/2·δ(0)[x]","Distribution(ℝ)","δ((0:ℝ))"),
	Case("AtomicRetryFiniteWeight","μ(d:Distribution(ℝ)).addD(scaleD(1/4,δ(3)),scaleD(1/2,d))","Distribution(ℝ)","Λ(x:ℝ). 1/2·δ(3)[x]"),
	Case("AtomicRetryCapture","λ(x:ℝ).μ(d:Distribution(ℝ)).addD(scaleD(1/2,δ(x)),scaleD(1/2,d))","ℝ→Distribution(ℝ)","λ(x:ℝ). δ(x)"),
	Case("AtomicRetryFunction","μ(d:Distribution(ℕ→ℕ)).addD(scaleD(1/2,δ(λ(x:ℕ).x)),scaleD(1/2,d))","Distribution(ℕ→ℕ)","δ(λ(x:ℕ). x)"),
	Case("AtomicRetryHigher","μ(d:Distribution(Distribution(ℕ))).addD(scaleD(1/2,δ(δ(3))),scaleD(1/2,d))","Distribution(Distribution(ℕ))","δ(δ(3))"),
	Case("AtomicRetryZeroRatio","μ(d:Distribution(ℝ)).addD(δ(0),scaleD(0,d))","Distribution(ℝ)","δ((0:ℝ))"),
	Case("AtomicRetryZeroSeed","μ(d:Distribution(ℝ)).addD(zeroD(ℝ),scaleD(1,d))","Distribution(ℝ)","Λ(x:ℝ). 0"),
	Case("AtomicRetryMissing","μ(d:Distribution(ℝ)).addD(undefined(Distribution(ℝ)),scaleD(1/2,d))","Distribution(ℝ)","undefined(Distribution(ℝ))"),
	Case("AtomicRetryZeroVisit","massD(weightD(λ(x:ℝ).undefined(ℝ),μ(d:Distribution(ℝ)).addD(scaleD(0,δ(0)),scaleD(1/2,d))))","ℝ","undefined(ℝ)"),
	Case("AtomicRetryAtomDensity","densityAtD(μ(d:Distribution(ℝ)).Λx. 1/2·δ(0)[x]+1/2·d[x],0)","ℝ","undefined(ℝ)"),
	Case("AtomicRetryTwo","μ(d:Distribution(ℝ)).addD(addD(scaleD(1/4,δ(0)),scaleD(1/4,δ(1))),scaleD(1/2,d))","Distribution(ℝ)","μ(d:Distribution(ℝ)). addD(Λ(x:ℝ). 1/4·δ(0)[x]+1/4·δ(1)[x],scaleD(1/2,d))"),
	Case("AtomicRetryMass","massD(μ(d:Distribution(ℝ)).addD(addD(scaleD(1/4,δ(0)),scaleD(1/4,δ(1))),scaleD(1/2,d)))","ℝ","1"),
	Case("AtomicRetryDensity","λ(x:ℝ).densityAtD(μ(d:Distribution(ℝ)).addD(addD(scaleD(1/4,δ(0)),scaleD(1/4,δ(1))),scaleD(1/2,d)),x)","ℝ→ℝ","λ(x:{x:ℝ | x≠0∧x≠1}). (0:ℝ)"),
	Case("AtomicRetryUnitRatio","μ(d:Distribution(ℝ)).addD(δ(0),scaleD(1,d))","Distribution(ℝ)","Λ(x:ℝ). (∑(i:ℤ). δ(0)[x])"),
	Case("CountdownGeometric","λ(k:ℕ).massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n=0 then δ((0:ℝ)) else scaleD(1/2,f(n sub 1)))(k))","ℕ→ℝ","λ(k:ℕ). ((1/2)^k:ℝ)"),
	Case("ObservedGuardSeed","λ(t:ℝ).massD(weightD(λ(x:ℝ).x,"~reflectAcross("5-x","δ(t)")~"))","ℝ→ℝ","λ(t:ℝ). t·(2/3)+10/3"),
	Case("ObservedGuardWeight","λ(p:𝔹).massD(weightD(λ(x:ℝ).x,guard(p,δ((3:ℝ)))))","𝔹→ℝ","λ(p:{p:𝔹 | p}). (3:ℝ)"),
	Case("ObservedGuardMass","λ(p:𝔹).massD(guard(p,δ((3:ℝ))))","𝔹→ℝ","λ(p:{p:𝔹 | p}). (1:ℝ)"),
	Case("ObservedGuardBind","λ(p:𝔹).massD(bindD(guard(p,δ((3:ℝ))),λ(x:ℝ).scaleD(x,δ(x))))","𝔹→ℝ","λ(p:{p:𝔹 | p}). (3:ℝ)"),
	Case("ObservedGuardDensity","λ(p:𝔹).densityAtD(guard(p,Λx.[x≠0]·λ[x]),0)","𝔹→ℝ","λ(p:{p:𝔹 | p}). (0:ℝ)"),
	Case("ObservedGuardPoint","λ(p:𝔹).densityAtD(Λx.[x≠0]·λ[x],guard(p,(1:ℝ)))","𝔹→ℝ","λ(p:{p:𝔹 | p}). (1:ℝ)"),
	Case("ObservedGuardCritical","defined(densityAtD(guard(true,δ((0:ℝ))),0))","𝔹","false"),
	Case("ObservedGuardAbsent","defined(massD(weightD(λ(x:ℝ).x,guard(undefined(𝔹),δ((3:ℝ))))))","𝔹","false"),
	Case("ObservedGuardEmpty","defined(massD(weightD(undefined(ℝ→ℝ),guard(true,zeroD(ℝ)))))","𝔹","false"),
	Case("ObservedGuardMasked","λ(p:𝔹).∫dx [p]·λ[x]","𝔹→ℝ","λ(p:𝔹). ∫dx [p]·λ[x]"),
	Case("ObservedGuardUnknown","λ(h:ℝ→ℝ).λ(t:ℝ).massD(weightD(h,guard(t≠0,δ(t))))","(ℝ→ℝ)→ℝ→ℝ","λ(h:ℝ→ℝ). λ(t:{t:ℝ | t≠0}). h(t)"),
	Case("ObservedGuardPartialPoint","defined(densityAtD(guard(false,Λx. λ[x]),(1:ℝ)))","𝔹","false"),
	Case("AffineCycleMass","massD("~reflectAcross()~")","ℝ","2"),
	Case("AffineCycleFirst","massD(weightD(λ(x:ℝ).x,"~reflectAcross()~"))","ℝ","4"),
	Case("AffineCycleSecond","massD(weightD(λ(x:ℝ).x^2,"~reflectAcross()~"))","ℝ","12"),
	Case("AffineCycleNested","massD(weightD(λ(x:ℝ).x,"~reflectAcross("2*(3-x/2)")~"))","ℝ","14/3"),
	Case("AffineCycleCenter","massD(weightD(λ(x:ℝ).x,"~reflectAcross("5-x","scaleD(1/2,δ((5/2:ℝ)))")~"))","ℝ","5/2"),
	Case("AffineCyclePartial","λ(h:ℝ→ℝ).massD(weightD(h,"~reflectAcross()~"))","(ℝ→ℝ)→ℝ"),
	Case("AffineCycleUnusedWeight","defined(massD(weightD(λ(x:ℝ).(x-4)⁻¹,"~reflectAcross("5-x","δ((1:ℝ))","0")~")))","𝔹","false"),
	Case("AffineCycleDiverges","defined(massD(weightD(λ(x:ℝ).x-2,"~reflectAcross("4-x","δ((1:ℝ))","1")~")))","𝔹","false"),
	Case("AffineCycleZero","massD(weightD(λ(x:ℝ).x-1,"~reflectAcross("2-x","δ((1:ℝ))","1")~"))","ℝ","0"),
	Case("AffineCycleFraction","massD(weightD(λ(x:ℝ).x,"~reflectAcross("1/2-x")~"))","ℝ","1"),
	Case("CycleBoolMass","massD("~flip()~")","ℝ","2"),
	Case("CycleBoolFalse","massD(weightD(λ(b:𝔹).[¬b],"~flip("scaleD(1/2,δ(false))")~"))","ℝ","2/3"),
	Case("CycleBoolTrue","massD(weightD(λ(b:𝔹).[b],"~flip("scaleD(1/2,δ(false))")~"))","ℝ","1/3"),
	Case("CycleBoolZero","massD(weightD(λ(b:𝔹).if b then undefined(ℝ) else 1,"~flip("δ(false)","0")~"))","ℝ","undefined(ℝ)"),
	Case("CycleBoolMissing","massD("~flip("δ(undefined(𝔹))")~")","ℝ","undefined(ℝ)"),
	Case("CycleDivergentMass","massD("~flip("δ(false)","1")~")","ℝ","undefined(ℝ)"),
	Case("CycleDivergentAlternation","massD(weightD(λ(x:ℝ).x,"~reflect("δ((2:ℝ))","2")~"))","ℝ","undefined(ℝ)"),
	Case("CycleDivergentBalanced","massD(weightD(λ(x:ℝ).x,"~reflect("addD(δ((2:ℝ)),δ((-2:ℝ)))","2")~"))","ℝ","0"),
	Case("CycleDivergentMissing","massD(weightD(λ(b:𝔹).if b then undefined(ℝ) else 0,"~flip("scaleD(0,δ(false))","2")~"))","ℝ","undefined(ℝ)"),
	Case("CycleDivergentZeroCharge","massD("~flip("scaleD(0,δ(false))","3")~")","ℝ","0"),
	Case("CycleDivergentBareAlternation","massD(weightD(λ(x:ℝ).x,μ(d:Distribution(ℝ)).addD(δ((2:ℝ)),bindD(d,λ(x:ℝ).δ(-x)))))","ℝ","undefined(ℝ)"),
	Case("CycleDivergentBareBalanced","massD(weightD(λ(x:ℝ).x,μ(d:Distribution(ℝ)).addD(addD(δ((2:ℝ)),δ((-2:ℝ))),bindD(d,λ(x:ℝ).δ(-x)))))","ℝ","0"),
	Case("InvolutionBare","μ(d:Distribution(ℝ)).addD(δ((1:ℝ)),bindD(d,λ(x:ℝ).δ(-x)))","Distribution(ℝ)"),
	Case("CycleRealMean","massD(weightD(λ(x:ℝ).x,"~reflect()~"))","ℝ","4/3"),
	Case("CycleRealConstant","massD(weightD(λ(x:ℝ).x^2,"~reflect()~"))","ℝ","8"),
	Case("CycleRealFixedPoint","massD(weightD(λ(x:ℝ).x+1,"~reflect("δ((0:ℝ))")~"))","ℝ","2"),
	Case("CycleRealMixture","massD(weightD(λ(x:ℝ).x,"~reflect("addD(δ((2:ℝ)),scaleD(1/2,δ((-2:ℝ))))")~"))","ℝ","2/3"),
	Case("CycleRealBind","massD(bindD("~reflect()~",λ(x:ℝ).scaleD(x,δ((0:ℕ)))))","ℝ","4/3"),
	Case("ReemitNat","massD("~shift("3","n")~")","ℝ","1"),
	Case("ReemitNatZeroRight","massD(weightD(λ(n:ℕ).(n:ℝ),"~shift("3","n+0")~"))","ℝ","3"),
	Case("ReemitNatZeroLeft","massD(weightD(λ(n:ℕ).(n:ℝ),"~shift("3","0+n")~"))","ℝ","3"),
	Case("ReemitMissing","massD("~shift("0 sub 1","n")~")","ℝ","undefined(ℝ)"),
	Case("ReemitReal","densityAtD(μ(d:Distribution(ℝ)).addD(δ((2:ℝ)),scaleD(1/2,bindD(d,λ(x:ℝ).δ(x)))),2)","ℝ","undefined(ℝ)"),
	Case("ReemitOutside","densityAtD(μ(d:Distribution(ℝ)).addD(δ((2:ℝ)),scaleD(1/2,bindD(d,λ(x:ℝ).δ(x)))),3)","ℝ","0"),
	Case("ReemitFunction","massD(μ(d:Distribution(ℕ→ℕ)).addD(δ(λ(n:ℕ).n),scaleD(1/2,bindD(d,λ(f:ℕ→ℕ).δ(f)))))","ℝ","2"),
	Case("ReemitNested","massD(μ(d:Distribution(Distribution(ℕ))).addD(δ(δ((2:ℕ))),scaleD(1/2,bindD(d,λ(u:Distribution(ℕ)).δ(u)))))","ℝ","2"),
	Case("ReemitAffine","massD(μ(d:Distribution(ℕ)).bindD(addD(δ((2:ℕ)),scaleD(1/4,d)),λ(n:ℕ).δ(n)))","ℝ","4/3"),
	Case("ShiftOrbitBare",counter,"Distribution(ℕ)"),
	Case("ShiftOrbitMass","massD("~counter~")","ℝ","1"),
	Case("ShiftOrbitMean","massD(weightD(λ(n:ℕ).(n:ℝ),"~counter~"))","ℝ","1"),
	Case("ShiftOrbitAlternating","massD(weightD(λ(n:ℕ).(-1:ℝ)^n,"~counter~"))","ℝ","1/3"),
	Case("ShiftOrbitAmplified","massD(weightD(λ(n:ℕ).(2:ℝ)^n,"~counter~"))","ℝ","undefined(ℝ)"),
	Case("ShiftOrbitSecond","massD(weightD(λ(n:ℕ).(n:ℝ)^2,"~counter~"))","ℝ","3"),
	Case("ShiftOrbitCubic","massD(weightD(λ(n:ℕ).(n:ℝ)^3,"~counter~"))","ℝ","13"),
	Case("ShiftOrbitSixth","massD(weightD(λ(n:ℕ).(n:ℝ)^6,"~counter~"))","ℝ","4683"),
	Case("ShiftOrbitPolynomial","massD(weightD(λ(n:ℕ).2*(n:ℝ)^3-3*(n:ℝ)+4,"~counter~"))","ℝ","27"),
	Case("ShiftOrbitPowerOfSum","massD(weightD(λ(n:ℕ).(1+(n:ℝ))^12,"~counter~"))","ℝ","56183135190"),
	Case("ShiftOrbitFractional","massD(weightD(λ(n:ℕ).(1/3*(n:ℝ)-1/2)^2,"~shift("0","n+1","1/3","2/3")~"))","ℝ","25/36"),
	Case("ShiftOrbitOffsetSquare","massD(weightD(λ(n:ℕ).(n:ℝ)^2,"~shift("3","2+n")~"))","ℝ","33"),
	Case("ShiftOrbitUnnormalizedSecond","massD(weightD(λ(n:ℕ).(n:ℝ)^2,"~shift("0","n+1","2")~"))","ℝ","12"),
	Case("ShiftOrbitStride","massD(weightD(λ(n:ℕ).(n:ℝ),"~shift("3","2+n")~"))","ℝ","5"),
	Case("ShiftOrbitEven","massD(weightD(λ(n:ℕ).(n:ℝ),"~shift("0","n+2")~"))","ℝ","2"),
	Case("ShiftOrbitOffset","massD(weightD(λ(n:ℕ).(n:ℝ),"~shift("3")~"))","ℝ","4"),
	Case("ShiftOrbitUnnormalized","massD("~shift("0","n+1","2")~")","ℝ","4"),
	Case("ShiftOrbitUnitEmission","massD("~shift("0","n+1","")~")","ℝ","2"),
	Case("ShiftOrbitNoRetry","massD("~shift("0","n+1","1/2","0")~")","ℝ","1/2"),
	Case("ShiftOrbitDiverges","massD("~shift("0","n+1","1","1")~")","ℝ","undefined(ℝ)"),
	Case("ShiftOrbitMissing","massD("~shift("undefined(ℕ)")~")","ℝ","undefined(ℝ)"),
	Case("ShiftOrbitProbe","λ(f:ℕ→ℝ).massD(weightD(f,"~counter~"))","(ℕ→ℝ)→ℝ"),
	Case("ShiftOrbitPole","massD(weightD(λ(n:ℕ).1/((n:ℝ)-2),"~counter~"))","ℝ","undefined(ℝ)"),
	Case("ShiftOrbitPoleAfterZero","massD(weightD(λ(n:ℕ).1/((n:ℝ)-2),"~shift("0","n+1","1/2","0")~"))","ℝ","undefined(ℝ)"),
	Case("ShiftOrbitBind","massD(bindD("~counter~",λ(n:ℕ).scaleD(2,δ(n))))","ℝ"),
	Case("ShiftOrbitStart","λ(a:ℕ).massD("~shift("a")~")","ℕ→ℝ","λ(a:ℕ). (1:ℝ)"),
	Case("ShiftOrbitZeroCharge","massD("~shift("0","n+1","0","2")~")","ℝ","0"),
	Case("ShiftOrbitMissingProbe","massD(weightD(λ(n:ℕ).undefined(ℝ),"~shift("0","n+1","0","0")~"))","ℝ","undefined(ℝ)"),
	Case("PrintedOperandBinder","λ(qsymOperand0:ℝ).λ(h:ℝ→ℝ).h(qsymOperand0)^2+qsymOperand0","ℝ→(ℝ→ℝ)→ℝ","λ(qsymOperand0:ℝ). λ(h:ℝ→ℝ). h(qsymOperand0)^2+qsymOperand0"),
	Case("PrintedOperandFraction","λ(h:ℝ→ℝ).h(1/2)","(ℝ→ℝ)→ℝ","λ(h:ℝ→ℝ). h(1/2)"),
	Case("PrintedOperandDisjunction","λ(p:𝔹).λ(q:𝔹).λ(x:ℝ).maskR(p,[q∨x<0])","𝔹→𝔹→ℝ→ℝ","λ(p:𝔹). λ(q:𝔹). λ(x:ℝ). [p∧(q∨x<0)]"),
	Case("PrintedOperandSignedIndicator","λ(p:𝔹).λ(q:𝔹).λ(x:ℝ).maskR(p,-([q∨x<0]:ℝ))","𝔹→𝔹→ℝ→ℝ","λ(p:𝔹). λ(q:𝔹). λ(x:ℝ). [p]·mulR(-1,[q∨x<0])"),

	Case("PrintedOperandParity","λ(l:ℝ).λ(u:ℝ).mulR(powRZ(-1,floor(l)),sin(u))","ℝ→ℝ→ℝ","λ(l:ℝ). λ(u:ℝ). (-1:ℝ)^floor(l)·sin(u)"),
	Case("PrintedOperandComplexPower","λ(h:ℕ→ℕ).λ(k:ℕ).mulC(powCN(toℂ(h(2)),k),ⅈ)","(ℕ→ℕ)→ℕ→ℂ","λ(h:ℕ→ℕ). λ(k:ℕ). ⅈ·(h(2):ℂ)^k"),
	Case("PrintedOperandIntegerPower","λ(h:ℕ→ℕ).λ(k:ℤ).mulR(powRZ(toℝ(h(1)),k),sin(1))","(ℕ→ℕ)→ℤ→ℝ","λ(h:ℕ→ℕ). λ(k:ℤ). (h(1):ℝ)^k·sin(1)"),
	Case("PrintedOperandKnownBase","λ(h:ℕ→ℝ).λ(k:ℤ).powRZ(h(0),k)","(ℕ→ℝ)→ℤ→ℝ","λ(h:ℕ→ℝ). λ(k:ℤ). h(0)^k"),
	Case("PrintedOperandOverload","λ(h:ℕ→ℕ).λ(k:ℕ).powRN(toℝ(h(1)),k)","(ℕ→ℕ)→ℕ→ℝ","λ(h:ℕ→ℕ). λ(k:ℕ). (h(1):ℝ)^k"),
	Case("MaskContextHigher","λ(h:ℝ→ℝ).λ(x:ℝ).[h(x)≠0]·abs(h(x))","(ℝ→ℝ)→ℝ→ℝ","λ(h:ℝ→ℝ). λ(x:ℝ). abs(h(x))"),
	Case("MaskContextWeight","λ(h:ℝ→ℝ).Λx. [h(x)≠0]·(2·abs(h(x)))·λ[x]","(ℝ→ℝ)→Distribution(ℝ)","λ(h:ℝ→ℝ). Λ(x:ℝ). (2·abs(h(x)))·λ[x]"),
	Case("MaskContextRepeated","λ(h:ℝ→ℝ).λ(x:ℝ).[h(x)≠0]·(h(x)·(h(x)-1))","(ℝ→ℝ)→ℝ→ℝ","λ(h:ℝ→ℝ). λ(x:ℝ). h(x)·(h(x)-1)"),
	Case("MaskContextSine","λ(x:ℝ).[sin(x)≠0]·abs(sin(x))","ℝ→ℝ","λ(x:ℝ). abs(sin(x))"),
	Case("MaskContextCosine","λ(h:ℝ→ℝ).λ(x:ℝ).[h(x)≠0]·(cos(h(x))-1)","(ℝ→ℝ)→ℝ→ℝ","λ(h:ℝ→ℝ). λ(x:ℝ). cos(h(x))-1"),
	Case("MaskContextReciprocal","λ(h:ℝ→ℝ).λ(x:ℝ).[h(x)≠0]·h(x)⁻¹","(ℝ→ℝ)→ℝ→ℝ","λ(h:ℝ→ℝ). λ(x:ℝ). [h(x)≠0]·h(x)⁻¹"),
	Case("MaskContextNonstrict","λ(h:ℝ→ℝ).λ(x:ℝ).[h(x)≠0]·([false]·h(x))","(ℝ→ℝ)→ℝ→ℝ","λ(h:ℝ→ℝ). λ(x:ℝ). [h(x)≠0]·0"),
	Case("MaskContextOtherPoint","λ(h:ℝ→ℝ).λ(x:ℝ).[h(x)≠0]·abs(h(x+1))","(ℝ→ℝ)→ℝ→ℝ","λ(h:ℝ→ℝ). λ(x:ℝ). [h(x)≠0]·abs(h(x+1))"),
	Case("MaskContextMissing","defined((λ(h:ℝ→ℝ).λ(x:ℝ).[h(x)≠0]·abs(h(x)))(λ(x:ℝ).x⁻¹)(0))","𝔹","false"),
	Case("MaskContextMissingGuard","defined((λ(h:ℝ→ℝ).λ(x:ℝ).[h(x)≠0]·([false]·h(x)))(λ(x:ℝ).x⁻¹)(0))","𝔹","false"),
	Case("OpaquePunctureWeight","λ(h:ℝ→ℝ).λ(x:ℝ).[x≠3∧cos(x-3)<0]·h(x)","(ℝ→ℝ)→ℝ→ℝ","λ(h:ℝ→ℝ). λ(x:ℝ). [cos(x-3)<0]·h(x)"),
	Case("OpaquePunctureKept","λ(h:ℝ→ℝ).λ(x:ℝ).[x≠3∧cos(x-3)>0]·h(x)","(ℝ→ℝ)→ℝ→ℝ","λ(h:ℝ→ℝ). λ(x:ℝ). [x≠3∧0<cos(x-3)]·h(x)"),
	Case("OpaquePuncturePrefix","λ(k:ℝ→𝔹).λ(h:ℝ→ℝ).λ(x:ℝ).[x≠3∧(cos(x-3)<0∧k(x))]·h(x)","(ℝ→𝔹)→(ℝ→ℝ)→ℝ→ℝ","λ(k:ℝ→𝔹). λ(h:ℝ→ℝ). λ(x:ℝ). [cos(x-3)<0∧k(x)]·h(x)"),
	Case("OpaquePunctureOrder","λ(k:ℝ→𝔹).λ(h:ℝ→ℝ).λ(x:ℝ).[x≠3∧(k(x)∧cos(x-3)<0)]·h(x)","(ℝ→𝔹)→(ℝ→ℝ)→ℝ→ℝ","λ(k:ℝ→𝔹). λ(h:ℝ→ℝ). λ(x:ℝ). [x≠3∧(k(x)∧cos(x-3)<0)]·h(x)"),
	Case("OpaquePunctureSquare","λ(h:ℝ→ℝ).λ(x:ℝ).[x≠2∧x^2<3]·h(x)","(ℝ→ℝ)→ℝ→ℝ","λ(h:ℝ→ℝ). λ(x:ℝ). [-sqrt(3)<x∧x<sqrt(3)]·h(x)"),
	Case("OpaquePunctureDensity","λ(h:ℝ→ℝ).Λx. [x≠3∧cos(x-3)<0]·h(x)·λ[x]","(ℝ→ℝ)→Distribution(ℝ)","λ(h:ℝ→ℝ). Λ(x:ℝ). ([cos(x-3)<0]·h(x))·λ[x]"),
	Case("OpaquePunctureAt","(λ(h:ℝ→ℝ).λ(x:ℝ).[x≠3∧cos(x-3)<0]·h(x))(λ(x:ℝ).(x-3)⁻¹)(3)","ℝ","0"),
	Case("OrderedPunctureCoordinate","Λx. [x≠3∧x<4]·λ[(x-3)^2]","Distribution(ℝ)","Λ(x:ℝ). ([x<4]·abs(2·x-6))·λ[x]"),
	Case("OrderedPunctureLeft","λ(x:ℝ).[x≠3∧cos(x-3)>0∧x≠4]·abs(x-3)","ℝ→ℝ","λ(x:ℝ). [0<cos(x-3)∧x≠4]·abs(x-3)"),
	Case("OrderedPunctureRight","λ(x:ℝ).[x≠3∧(x≠4∧cos(x-3)>0)]·abs(x-3)","ℝ→ℝ","λ(x:ℝ). [x≠4∧0<cos(x-3)]·abs(x-3)"),
	Case("OrderedPunctureHiddenPole","λ(x:ℝ).[x≠3∧cos(x-3)<0]·(x-3)⁻¹","ℝ→ℝ","λ(x:ℝ). [cos(x-3)<0]·(x-3)⁻¹"),
	Case("OrderedPunctureExposedPole","λ(x:ℝ).[x≠3∧cos(x-3)>0]·(x-3)⁻¹","ℝ→ℝ","λ(x:ℝ). [x≠3∧0<cos(x-3)]·(x-3)⁻¹"),
	Case("OrderedPunctureAfterPartial","λ(h:ℝ→𝔹).λ(x:ℝ).[h(x)∧(x≠3∧cos(x-3)>0)]·abs(x-3)","(ℝ→𝔹)→ℝ→ℝ","λ(h:ℝ→𝔹). λ(x:ℝ). [h(x)∧0<cos(x-3)]·abs(x-3)"),
	Case("OrderedPunctureAt","densityAtD(Λx. [x≠3∧x<4]·λ[(x-3)^2],3)","ℝ","0"),
	Case("OrderedPunctureCut","densityAtD(Λx. [x≠3∧x<4]·λ[(x-3)^2],4)","ℝ","0"),
	Case("OrderedPunctureMass","∫dx [2≤x≤4]·[x≠3∧x<4]·λ[(x-3)^2]","ℝ","2"),
	Case("MaskRootCoordinate","Λx. [x≠3]·λ[(x-3)^2]","Distribution(ℝ)","Λ(x:ℝ). (abs(2·x-6))·λ[x]"),
	Case("MaskRootFraction","Λx. [x≠1/2]·abs(2*x-1)·λ[x]","Distribution(ℝ)","Λ(x:ℝ). (abs(2·x-1))·λ[x]"),
	Case("MaskRootPolynomial","λ(x:ℝ).[x^2≠1]·abs(x^2-1)","ℝ→ℝ","λ(x:ℝ). abs(x^2-1)"),
	Case("MaskRootThree","λ(x:ℝ).[x≠1∧x≠2∧x≠3]·((x-1)*(x-2)*(x-3))","ℝ→ℝ","λ(x:ℝ). (x-3)·(x-2)·(x-1)"),
	Case("MaskRootOneKept","λ(x:ℝ).[x≠2∧x≠3]·abs(x-3)","ℝ→ℝ","λ(x:ℝ). [x≠2]·abs(x-3)"),
	Case("MaskRootAfterPartial","λ(h:ℝ→𝔹).λ(x:ℝ).[h(x)∧x≠3]·abs(x-3)","(ℝ→𝔹)→ℝ→ℝ","λ(h:ℝ→𝔹). λ(x:ℝ). [h(x)]·abs(x-3)"),
	Case("MaskRootBeforePartial","λ(h:ℝ→𝔹).λ(x:ℝ).[x≠3∧h(x)]·abs(x-3)","(ℝ→𝔹)→ℝ→ℝ","λ(h:ℝ→𝔹). λ(x:ℝ). [x≠3∧h(x)]·abs(x-3)"),
	Case("MaskRootPole","λ(x:ℝ).[x≠2]·(x-2)⁻¹","ℝ→ℝ","λ(x:ℝ). [x≠2]·(x-2)⁻¹"),
	Case("MaskRootAt","densityAtD(Λx. [x≠3]·λ[(x-3)^2],3)","ℝ","0"),
	Case("MaskRootOff","densityAtD(Λx. [x≠3]·λ[(x-3)^2],4)","ℝ","2"),
	Case("MaskRootMass","∫dx [2≤x≤4]·[x≠3]·λ[(x-3)^2]","ℝ","2"),
	Case("EraseMaskNatural","λ(k:ℕ).[k≠0]·k","ℕ→ℕ","λ(k:ℕ). k"),
	Case("EraseMaskInteger","λ(i:ℤ).[i≠0]·(-2*i)","ℤ→ℤ","λ(i:ℤ). -2·i"),
	Case("EraseMaskRational","λ(q:ℚ).[q≠0]·q^2","ℚ→ℚ","λ(q:ℚ). q^2"),
	Case("EraseMaskComplex","λ(z:ℂ).[z≠0]·z","ℂ→ℂ","λ(z:ℂ). z"),
	Case("EraseMaskJacobian","Λx. [x≠0]·(2·abs(x))·λ[x]","Distribution(ℝ)","Λ(x:ℝ). (2·abs(x))·λ[x]"),
	Case("EraseMaskExponential","λ(x:ℝ).[x≠0]·(exp(x)-1)","ℝ→ℝ","λ(x:ℝ). exp(x)-1"),
	Case("KeepMaskReciprocal","λ(x:ℝ).[x≠0]·x⁻¹","ℝ→ℝ","λ(x:ℝ). [x≠0]·x⁻¹"),
	Case("KeepMaskHigher","λ(h:ℝ→ℝ).λ(x:ℝ).[x≠0]·(h(x)·x)","(ℝ→ℝ)→ℝ→ℝ","λ(h:ℝ→ℝ). λ(x:ℝ). [x≠0]·(x·h(x))"),
	Case("KeepMaskLebesgue","Λx. [x≠0]·λ[x]","Distribution(ℝ)","Λ(x:ℝ). [x≠0]·λ[x]"),
	Case("IndexedVisitCount","λ(k:ℕ).massD("~indexedAtoms~"(k))","ℕ→ℝ","λ(k:ℕ). (k:ℝ)"),
	Case("IndexedVisitFirstMoment","λ(k:ℕ).massD(weightD(λ(x:ℝ).x,"~indexedAtoms~"(k)))","ℕ→ℝ","λ(k:ℕ). (k·(1/2·k+1/2):ℝ)"),
	Case("IndexedVisitSecondMoment","λ(k:ℕ).massD(weightD(λ(x:ℝ).x^2,"~indexedAtoms~"(k)))","ℕ→ℝ","λ(k:ℕ). (k·(k·(1/3·k+1/2)+1/6):ℝ)"),
	Case("IndexedVisitThousand","massD(weightD(λ(x:ℝ).x,"~indexedAtoms~"(1000)))","ℝ","500500"),
	Case("IndexedVisitHigher","λ(h:ℝ→ℝ).λ(k:ℕ).massD(weightD(h,(μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n=0 then δ((0:ℝ)) else addD(δ((n:ℝ)),f(n sub 1)))(k)))","(ℝ→ℝ)→ℕ→ℝ","λ(h:ℝ→ℝ). λ(k:ℕ). h(0)+(∑(i:ℕ). [i<k]·(h((i+1:ℝ))))"),
	Case("IndexedVisitOffset","λ(t:ℝ).λ(k:ℕ).massD(weightD(λ(x:ℝ).x,(μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n=0 then δ(t) else addD(scaleD(1,f(n sub 1)),δ((n:ℝ)+t)))(k)))","ℝ→ℕ→ℝ","λ(t:ℝ). λ(k:ℕ). t+[k≠0]·(t·k)+k·(1/2·k+1/2)"),
	Case("IndexedVisitEmpty","massD(weightD(λ(x:ℝ).(x-2)⁻¹,"~indexedAtoms~"(0)))","ℝ","0"),
	Case("IndexedVisitBeforeHole","massD(weightD(λ(x:ℝ).(x-2)⁻¹,"~indexedAtoms~"(1)))","ℝ","-1"),
	Case("IndexedVisitIncludesHole","defined(massD(weightD(λ(x:ℝ).(x-2)⁻¹,"~indexedAtoms~"(3))))","𝔹","false"),
	Case("IndexedVisitMissingIndex","defined(massD("~indexedAtoms~"(0 sub 1)))","𝔹","false"),
	Case("UnitEmissionMass","λ(k:ℕ).massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n=0 then δ((0:ℝ)) else addD(δ((1:ℝ)),f(n sub 1)))(k))","ℕ→ℝ","λ(k:ℕ). (k+1:ℝ)"),
	Case("UnitEmissionWeighted","λ(k:ℕ).massD(weightD(λ(x:ℝ).x,(μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n=0 then δ((5:ℝ)) else addD(f(n sub 1),δ((-2:ℝ))))(k)))","ℕ→ℝ","λ(k:ℕ). (-2·k+5:ℝ)"),
	Case("UnitEmissionMillion","massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n=0 then zeroD(ℝ) else addD(f(n sub 1),δ((3:ℝ))))(1000000))","ℝ","1000000"),
	Case("UnitEmissionUnused","massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n=0 then δ((3:ℝ)) else addD(f(n sub 1),undefined(Distribution(ℝ))))(0))","ℝ","1"),
	Case("UnitEmissionMissing","defined(massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n=0 then δ((3:ℝ)) else addD(f(n sub 1),undefined(Distribution(ℝ))))(1)))","𝔹","false"),
	Case("UnitEmissionHigher","λ(h:ℝ→ℝ).λ(k:ℕ).massD(weightD(h,(μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n=0 then δ((5:ℝ)) else addD(δ((2:ℝ)),f(n sub 1)))(k)))","(ℝ→ℝ)→ℕ→ℝ","λ(h:ℝ→ℝ). λ(k:ℕ). h(5)+[k≠0]·(h(2)·k)"),
	Case("EmittingSeries","λ(k:ℕ).massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n=0 then zeroD(ℝ) else addD(δ((3:ℝ)),scaleD(1/2,f(n sub 1))))(k))","ℕ→ℝ","λ(k:ℕ). (-2·(1/2)^k+2:ℝ)"),
	Case("EmittingWeighted","λ(k:ℕ).massD(weightD(λ(x:ℝ).x,(μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n=0 then δ((5:ℝ)) else addD(scaleD(1/2,f(n sub 1)),δ((2:ℝ))))(k)))","ℕ→ℝ","λ(k:ℕ). [k=0]·5+[k≠0]·((1/2)^k+4)"),
	Case("EmittingThousand","massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n=0 then δ((0:ℝ)) else addD(δ((2:ℝ)),scaleD(1,f(n sub 1))))(1000))","ℝ","1001"),
	Case("EmittingSigned","λ(k:ℕ).massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n=0 then zeroD(ℝ) else addD(δ((3:ℝ)),scaleD(-1,f(n sub 1))))(k))","ℕ→ℝ","λ(k:ℕ). (-1/2·(-1)^k+1/2:ℝ)"),
	Case("EmittingUnused","massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n=0 then δ((0:ℝ)) else addD(undefined(Distribution(ℝ)),scaleD(undefined(ℝ),f(n sub 1))))(0))","ℝ","1"),
	Case("EmittingMissing","defined(massD(weightD(λ(x:ℝ).x⁻¹,(μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n=0 then δ((2:ℝ)) else addD(δ((0:ℝ)),scaleD(0,f(n sub 1))))(2))))","𝔹","false"),
	Case("EmittingParameter","λ(r:ℝ).λ(k:ℕ).massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n=0 then zeroD(ℝ) else addD(δ((1:ℝ)),scaleD(r,f(n sub 1))))(k))","ℝ→ℕ→ℝ"),
	Case("VaryingEmission","λ(k:ℕ).massD("~discountedAtoms("k")~")","ℕ→ℝ","λ(k:ℕ). ((1/2)^k·(2·2^k-2):ℝ)"),
	Case("ConvolutionSymbolic","λ(r:ℝ).λ(k:ℕ).massD(weightD(λ(x:ℝ).x,"~discountedAtoms("k","r","δ((3:ℝ))")~"))","ℝ→ℕ→ℝ"),
	Case("ConvolutionTwo","λ(r:ℝ).massD(weightD(λ(x:ℝ).x,"~discountedAtoms("2","r","δ((3:ℝ))")~"))","ℝ→ℝ","λ(r:ℝ). 3·r^2+r+2"),
	Case("StableApplicationSum","λ(h:ℝ→ℝ).h(3)+h(1)+h(2)+h(0)","(ℝ→ℝ)→ℝ","λ(h:ℝ→ℝ). h(0)+h(1)+h(2)+h(3)"),
	Case("StableApplicationRows","λ(h:ℝ→ℝ).∑(i:ℕ).[i<4]·(h((i:ℝ)))","(ℝ→ℝ)→ℝ","λ(h:ℝ→ℝ). h(0)+h(1)+h(2)+h(3)"),
	Case("StableApplicationNested","λ(h:ℝ→ℝ).λ(g:ℝ→ℝ).h(g(2))+g(h(1))+h(g(0))","(ℝ→ℝ)→(ℝ→ℝ)→ℝ","λ(h:ℝ→ℝ). λ(g:ℝ→ℝ). g(h(1))+h(g(0))+h(g(2))"),
	Case("StableApplicationShadow","λ(qsymOperand0:ℝ).λ(h:ℝ→ℝ).h(qsymOperand0)+h(2)","ℝ→(ℝ→ℝ)→ℝ","λ(qsymOperand0:ℝ). λ(h:ℝ→ℝ). h(2)+h(qsymOperand0)"),
	Case("OpaqueUnitPairLeft","λ(h:ℝ→ℝ).λ(n:ℕ).(n+1:ℝ)*(h((n:ℝ))*(n+1:ℝ)⁻¹)","(ℝ→ℝ)→ℕ→ℝ","λ(h:ℝ→ℝ). λ(n:ℕ). h((n:ℝ))"),
	Case("OpaqueUnitPairInner","λ(h:ℝ→ℝ).λ(n:ℕ).(n+1:ℝ)*((n+1:ℝ)⁻¹*h((n:ℝ)))","(ℝ→ℝ)→ℕ→ℝ","λ(h:ℝ→ℝ). λ(n:ℕ). h((n:ℝ))"),
	Case("OpaqueUnitPairRight","λ(h:ℝ→ℝ).λ(n:ℕ).((n+1:ℝ)⁻¹*h((n:ℝ)))*(n+1:ℝ)","(ℝ→ℝ)→ℕ→ℝ","λ(h:ℝ→ℝ). λ(n:ℕ). h((n:ℝ))"),
	Case("OpaqueUnitPairRational","λ(h:ℝ→ℝ).λ(n:ℕ).(n+1)⁻¹*(h((n:ℝ))*(n+1))","(ℝ→ℝ)→ℕ→ℝ","λ(h:ℝ→ℝ). λ(n:ℕ). h((n:ℝ))"),
	Case("OpaqueUnitPairZero","λ(h:ℝ→ℝ).λ(n:ℕ).(n:ℝ)*(h((n:ℝ))*0)","(ℝ→ℝ)→ℕ→ℝ"),
	Case("OpaqueUnitPairPole","λ(h:ℝ→ℝ).λ(n:ℕ).(n:ℝ)*(h((n:ℝ))*(n:ℝ)⁻¹)","(ℝ→ℝ)→ℕ→ℝ","λ(h:ℝ→ℝ). λ(n:{n:ℕ | n≠0}). h((n:ℝ))"),
	Case("OpaqueUnitPairAtPole","defined((λ(h:ℝ→ℝ).λ(n:ℕ).(n:ℝ)*(h((n:ℝ))*(n:ℝ)⁻¹))(λ(x:ℝ).1)(0))","𝔹","false"),
	Case("OpaqueUnitPairMissing","defined((λ(h:ℝ→ℝ).λ(n:ℕ).(n+1:ℝ)*(h((n:ℝ))*(n+1:ℝ)⁻¹))(λ(x:ℝ).(x-2)⁻¹)(2))","𝔹","false"),
	Case("IntegratingFactorMass","λ(k:ℕ).massD("~discountedAtoms("k","n/(n+1)")~")","ℕ→ℝ","λ(k:ℕ). (k·(k+1)⁻¹·(1/2·k+3/2):ℝ)"),
	Case("IntegratingFactorMean","λ(k:ℕ).massD(weightD(λ(x:ℝ).x,"~discountedAtoms("k","n/(n+1)","zeroD(ℝ)",true)~"))","ℕ→ℝ"),
	Case("IntegratingFactorMillion","massD(weightD(λ(x:ℝ).x,"~discountedAtoms("1000000","n/(n+1)")~"))","ℝ","333334000000"),
	Case("IntegratingFactorHigher","λ(h:ℝ→ℝ).λ(k:ℕ).massD(weightD(h,"~discountedAtoms("k","n/(n+1)","δ((7:ℝ))")~"))","(ℝ→ℝ)→ℕ→ℝ"),
	Case("IntegratingFactorHarmonic","λ(k:ℕ).massD("~discountedAtoms("k","(n+1)/n")~")","ℕ→ℝ"),
	Case("IntegratingFactorGap","λ(k:ℕ).massD("~discountedAtoms("k","n/(n+2)")~")","ℕ→ℝ"),
	Case("IntegratingFactorBeforeHole","massD(weightD(λ(x:ℝ).(x-2)⁻¹,"~discountedAtoms("1","n/(n+1)")~"))","ℝ","-1"),
	Case("IntegratingFactorAtHole","defined(massD(weightD(λ(x:ℝ).(x-2)⁻¹,"~discountedAtoms("3","n/(n+1)")~")))","𝔹","false"),
	Case("IntegratingFactorSeed","defined(massD("~discountedAtoms("3","n/(n+1)","undefined(Distribution(ℝ))")~"))","𝔹","false"),
	Case("IntegratingFactorMissingIndex","defined(massD("~discountedAtoms("0 sub 1","n/(n+1)")~"))","𝔹","false"),
	Case("IntegratingFactorEmpty","massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n=0 then δ((3:ℝ)) else addD(undefined(Distribution(ℝ)),scaleD(n/(n+1),f(n sub 1))))(0))","ℝ","1"),
	Case("IntegratingFactorMissingEmission","defined(massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n=0 then δ((3:ℝ)) else addD(undefined(Distribution(ℝ)),scaleD(n/(n+1),f(n sub 1))))(1)))","𝔹","false"),
	Case("IntegratingFactorPole","λ(k:ℕ).massD("~discountedAtoms("k","(n+1)/(n-1)")~")","ℕ→ℝ"),
	Case("UniformCountdownFive","massD("~uniformCountdown~"(5))","ℝ","1"),
	Case("UniformCountdownFiveMean","massD(weightD(λ(x:ℝ).x,"~uniformCountdown~"(5)))","ℝ","5/2"),
	Case("UniformCountdownFiveSecond","massD(weightD(λ(x:ℝ).x^2,"~uniformCountdown~"(5)))","ℝ","55/6"),
	Case("SmallRangePolynomial","∑(i:ℕ).[i<8]·((i:ℝ)^2+i+1)","ℝ","176"),
	Case("SmallRangePartial","defined(∑(i:ℕ).[i<4]·(i-2:ℝ)⁻¹)","𝔹","false"),
	Case("UniformCountdownMass","λ(k:ℕ).massD("~uniformCountdown~"(k))","ℕ→ℝ","λ(k:ℕ). (1:ℝ)"),
	Case("UniformCountdownMean","massD(weightD(λ(x:ℝ).x,"~uniformCountdown~"(1000000)))","ℝ","500000"),
	Case("UniformCountdownSecond","massD(weightD(λ(x:ℝ).x^2,"~uniformCountdown~"(1000000)))","ℝ","333333500000"),
	Case("UniformCountdownProbe","λ(h:ℝ→ℝ).λ(k:ℕ).massD(weightD(h,"~uniformCountdown~"(k)))","(ℝ→ℝ)→ℕ→ℝ"),
	Case("ExactProductLifted","λ(k:ℕ). 2*(k:ℝ)*(k+1)⁻¹*(k+3/2)","ℕ→ℝ","λ(k:ℕ). (2·k·(k+1)⁻¹·(k+3/2):ℝ)"),
	Case("ExactProductGrouped","λ(k:ℕ). ((2*k)*((k+1)⁻¹*(k+3/2)):ℝ)","ℕ→ℝ","λ(k:ℕ). (2·k·(k+1)⁻¹·(k+3/2):ℝ)"),
	Case("ExactProductSign","λ(k:ℕ). (-(2*k)*((k+1)⁻¹*(k+3/2)):ℝ)","ℕ→ℝ","λ(k:ℕ). (-2·k·(k+1)⁻¹·(k+3/2):ℝ)"),
	Case("ExactProductInteger","λ(z:ℤ). (2*z*((z+1)⁻¹*(z+3/2)):ℝ)","ℤ→ℝ","λ(z:{z:ℤ | z≠-1}). (2·z·(z+1)⁻¹·(z+3/2):ℝ)"),
	Case("ExactProductStrict","defined((λ(k:ℕ). (mulQ([k≠0],(2*k)*k⁻¹):ℝ))(0))","𝔹","false"),
	Case("GapProductPair","λ(k:ℕ).massD("~scaledSteps("(n+2)/n")~")","ℕ→ℝ","λ(k:ℕ). (k·(1/2·k+3/2)+1:ℝ)"),
	Case("GapProductReverse","λ(k:ℕ).massD("~scaledSteps("n/(n+3)")~")","ℕ→ℝ","λ(k:ℕ). (6·(k·(k·(k+6)+11)+6)⁻¹:ℝ)"),
	Case("GapProductShift","λ(k:ℕ).massD("~scaledSteps("(n+5)/(n+2)")~")","ℕ→ℝ","λ(k:ℕ). (k·(k·(1/60·k+1/5)+47/60)+1:ℝ)"),
	Case("GapProductMillion","massD("~scaledSteps("(n+2)/n","1000000")~")","ℝ","500001500001"),
	Case("GapProductReciprocalAt","massD("~scaledSteps("n/(n+3)","4")~")","ℝ","1/35"),
	Case("GapProductNonunitSlope","massD("~scaledSteps("(3*n+7)/(3*n+1)","1")~")","ℝ","5/2"),
	Case("GapProductWide","λ(k:ℕ).massD("~scaledSteps("(n+8)/n")~")","ℕ→ℝ"),
	Case("GapProductWideInverse","λ(k:ℕ).massD("~scaledSteps("n/(n+8)")~")","ℕ→ℝ"),
	Case("GapProductSeed","defined(massD("~scaledSteps("(n+2)/n","3","undefined(Distribution(ℝ))")~"))","𝔹","false"),
	Case("GapProductPole","λ(k:ℕ).massD("~scaledSteps("(n+1)/(n-1)")~")","ℕ→ℝ"),
	Case("GapProductHitsPole","defined(massD("~scaledSteps("(n+1)/(n-1)","2")~"))","𝔹","false"),
	Case("GapProductHalfStep","λ(k:ℕ).massD("~scaledSteps("(2*n+4)/(2*n+1)")~")","ℕ→ℝ"),
	Case("ProductCrossForward","λ(k:ℕ).massD("~scaledSteps("(2*n+5)/(2*n+3)")~")","ℕ→ℝ","λ(k:ℕ). (1/5·(2·k+5):ℝ)"),
	Case("ProductCrossReverse","λ(k:ℕ).massD("~scaledSteps("(2*n+3)/(2*n+5)")~")","ℕ→ℝ","λ(k:ℕ). (5·(2·k+5)⁻¹:ℝ)"),
	Case("ProductCrossSquared","λ(k:ℕ).massD("~scaledSteps("(2*n+5)^2/(2*n+3)^2")~")","ℕ→ℝ","λ(k:ℕ). (1/25·(2·k+5)^2:ℝ)"),
	Case("ProductCrossReversedQ","λ(k:ℕ).massD("~scaledSteps("invQ(n)*(n+1)")~")","ℕ→ℝ","λ(k:ℕ). (k+1:ℝ)"),
	Case("ProductCrossReversedR","λ(k:ℕ).massD("~scaledSteps("(n:ℝ)⁻¹*(n+1:ℝ)")~")","ℕ→ℝ","λ(k:ℕ). (k+1:ℝ)"),
	Case("ProductCrossDepth","massD("~scaledSteps("(2*n+3)/(2*n+5)","3")~")","ℝ","5/11"),
	Case("VisitQuotientNatural","λ(k:ℕ).massD("~scaledSteps("(n+1)/n")~")","ℕ→ℝ","λ(k:ℕ). (k+1:ℝ)"),
	Case("VisitQuotientReciprocal","λ(k:ℕ).massD("~scaledSteps("n/(n+1)")~")","ℕ→ℝ","λ(k:ℕ). ((k+1)⁻¹:ℝ)"),
	Case("VisitQuotientSquare","λ(k:ℕ).massD("~scaledSteps("(n+1)^2/n^2")~")","ℕ→ℝ","λ(k:ℕ). ((k+1)^2:ℝ)"),
	Case("VisitQuotientOffset","λ(k:ℕ).massD("~scaledSteps("(n+3)/(n+2)")~")","ℕ→ℝ","λ(k:ℕ). (1/3·(k+3):ℝ)"),
	Case("VisitQuotientMillion","massD("~scaledSteps("n/(n+1)","1000000")~")","ℝ","1/1000001"),
	Case("VisitQuotientCrossesZero","defined(massD("~scaledSteps("(n-1)/(n-2)","3")~"))","𝔹","false"),
	Case("ProductScaleGrowing","λ(k:ℕ).massD("~scaledSteps(growing)~")","ℕ→ℝ","λ(k:ℕ). (k+1:ℝ)"),
	Case("ProductScaleShrinking","λ(k:ℕ).massD("~scaledSteps(shrinking)~")","ℕ→ℝ","λ(k:ℕ). ((k+1)⁻¹:ℝ)"),
	Case("ProductScaleShifted","λ(k:ℕ).massD("~scaledSteps("(2*(n:ℝ)+5)/(2*(n:ℝ)+3)")~")","ℕ→ℝ","λ(k:ℕ). (2/5·k+1:ℝ)"),
	Case("ProductScaleSquared","λ(k:ℕ).massD("~scaledSteps("(n+1:ℝ)^2/(n:ℝ)^2")~")","ℕ→ℝ","λ(k:ℕ). ((k+1)^2:ℝ)"),
	Case("ProductScaleMillion","massD("~scaledSteps(growing,"1000000")~")","ℝ","1000001"),
	Case("ProductScaleMoment","λ(k:ℕ).massD(weightD(λ(x:ℝ).x,"~scaledSteps(growing)~"))","ℕ→ℝ","λ(k:ℕ). (3·(k+1):ℝ)"),
	Case("ProductScalePartialProbe","λ(h:ℝ→ℝ).λ(k:ℕ).massD(weightD(h,"~scaledSteps(shrinking)~"))","(ℝ→ℝ)→ℕ→ℝ","λ(h:ℝ→ℝ). λ(k:ℕ). h(3)·(k+1)⁻¹"),
	Case("ProductScaleZeroDepth","massD("~scaledSteps(growing,"0")~")","ℝ","1"),
	Case("ProductScaleMissing","defined(massD("~scaledSteps(growing,"0 sub 1")~"))","𝔹","false"),
	Case("ProductScalePartialSeed","defined(massD("~scaledSteps(growing,"4","undefined(Distribution(ℝ))")~"))","𝔹","false"),
	Case("ProductScalePole","λ(k:ℕ).massD("~scaledSteps("(n-1:ℝ)/(n-2:ℝ)")~")","ℕ→ℝ"),
	Case("ProductScaleHitsPole","defined(massD("~scaledSteps("(n-1:ℝ)/(n-2:ℝ)","3")~"))","𝔹","false"),
	Case("ConvolutionZeroRate","massD(weightD(λ(x:ℝ).x,"~discountedAtoms("4","0","δ((3:ℝ))")~"))","ℝ","4"),
	Case("ConvolutionZeroHole","defined(massD(weightD(λ(x:ℝ).(x-2)⁻¹,"~discountedAtoms("4","0","δ((3:ℝ))")~")))","𝔹","false"),
	Case("ConvolutionSeedHole","defined(massD(weightD(λ(x:ℝ).(x-2)⁻¹,"~discountedAtoms("1","0","δ((2:ℝ))")~")))","𝔹","false"),
	Case("ConvolutionUnusedRate","massD(weightD(λ(x:ℝ).x,"~discountedAtoms("0","undefined(ℝ)","δ((3:ℝ))")~"))","ℝ","3"),
	Case("ConvolutionMissingRate","defined(massD(weightD(λ(x:ℝ).x,"~discountedAtoms("1","undefined(ℝ)","δ((3:ℝ))")~")))","𝔹","false"),
	Case("ConvolutionMissingIndex","defined(massD(weightD(λ(x:ℝ).x,"~discountedAtoms("0 sub 1","undefined(ℝ)","δ((3:ℝ))")~")))","𝔹","false"),
	Case("ConvolutionHigher","λ(h:ℝ→ℝ).λ(k:ℕ).massD("~discountedAtoms("k","h((1:ℝ))","δ((3:ℝ))",true)~")","(ℝ→ℝ)→ℕ→ℝ"),
	Case("ConvolutionReciprocal","λ(r:ℝ).massD(weightD(λ(x:ℝ).x,"~discountedAtoms("2","r⁻¹","δ((3:ℝ))")~"))","ℝ→ℝ","λ(r:{r:ℝ | r≠0}). 2+r⁻¹+3·(r^2)⁻¹"),
	Case("DiscountVisitFirst","λ(k:ℕ).massD(weightD(λ(x:ℝ).x,"~discountedAtoms("k")~"))","ℕ→ℝ","λ(k:ℕ). ((1/2)^k·((2·k-2)·2^k+2):ℝ)"),
	Case("DiscountVisitFour","massD(weightD(λ(x:ℝ).x,"~discountedAtoms("4")~"))","ℝ","49/8"),
	Case("DiscountVisitSquares","massD(weightD(λ(x:ℝ).x^2,"~discountedAtoms("4")~"))","ℝ","173/8"),
	Case("DiscountVisitSigned","massD(weightD(λ(x:ℝ).x,"~discountedAtoms("4","-2/3","δ((3:ℝ))",true)~"))","ℝ","86/27"),
	Case("DiscountVisitEmpty","massD(weightD(λ(x:ℝ).(x-2)⁻¹,"~discountedAtoms("0")~"))","ℝ","0"),
	Case("DiscountVisitHole","defined(massD(weightD(λ(x:ℝ).(x-2)⁻¹,"~discountedAtoms("4")~")))","𝔹","false"),
	Case("DiscountVisitHigher","λ(h:ℝ→ℝ).λ(k:ℕ).massD(weightD(h,"~discountedAtoms("k","1/2","δ((0:ℝ))")~"))","(ℝ→ℝ)→ℕ→ℝ"),
	Case("DiscountVisitMissingIndex","defined(massD("~discountedAtoms("0 sub 1","-1")~"))","𝔹","false"),
	Case("CapturedScale","λ(r:ℝ).λ(k:ℕ).massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n=0 then δ((3:ℝ)) else scaleD(r,f(n sub 1)))(k))","ℝ→ℕ→ℝ","λ(r:ℝ). λ(k:ℕ). [k≠0]·r^k+[k=0]"),
	Case("CapturedScaleMoment","λ(r:ℝ).λ(k:ℕ).massD(weightD(λ(x:ℝ).x^2,(μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n=0 then δ((3:ℝ)) else scaleD(r⁻¹,f(n sub 1)))(k)))","ℝ→ℕ→ℝ","λ(r:ℝ). λ(k:ℕ). [k≠0]·(9·(r⁻¹)^k)+[k=0]·9"),
	Case("CapturedScaleHundred","massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n=0 then δ((3:ℝ)) else scaleD(undefined(ℝ),f(n sub 1)))(100))","ℝ","undefined(ℝ)"),
	Case("CapturedScaleMissingIndex","λ(r:ℝ).massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n=0 then δ((3:ℝ)) else scaleD(r,f(n sub 1)))(0 sub 1))","ℝ→ℝ","λ(r:ℝ). undefined(ℝ)"),
	Case("VariableScaleByIndex","λ(r:ℝ).λ(k:ℕ).massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n=0 then δ((3:ℝ)) else scaleD((n:ℝ),f(n sub 1)))(k))","ℝ→ℕ→ℝ"),
	Case("ProductFibreUniformMillionHit","densityAtD("~uniformCountdown~"(1000000),1000000)","ℝ","undefined(ℝ)"),
	Case("ProductFibreUniformMillionMiss","densityAtD("~uniformCountdown~"(1000000),1000001)","ℝ","0"),
	Case("ProductFibreUniformSymbolic","λ(k:ℕ).λ(x:ℝ).densityAtD("~uniformCountdown~"(k),x)","ℕ→ℝ→ℝ"),
	Case("ProductFibreUnweighted","λ(k:ℕ).λ(x:ℝ).densityAtD("~emittedSteps("lebesgueD()","δ((n:ℝ))","n/(n+1)","k")~",x)","ℕ→ℝ→ℝ"),
	Case("RootMissingDomain","defined(floorN(sqrt(-1)))","𝔹","false"),
	Case("SquareSelectorNatural","λ(x:ℝ). ∑(i:ℕ). [x=(i:ℝ)^2]·(i+1:ℝ)","ℝ→ℝ"),
	Case("SquareSelectorShifted","λ(k:ℕ).λ(x:ℝ).∑(i:ℕ).[i<k]·[x=(i+1:ℝ)^2]·(i+1:ℝ)","ℕ→ℝ→ℝ"),
	Case("SquareSelectorColumn","λ(k:ℕ).λ(o:ℕ).λ(x:ℝ).∑(i:ℕ).[i<k]·[((o+i)^2:ℝ)=x]·(i+1:ℝ)","ℕ→ℕ→ℝ→ℝ"),
	Case("SquareSelectorHit","∑(i:ℕ). [i<1000000]·[81=(i:ℝ)^2]·(i+1:ℝ)","ℝ","10"),
	Case("SquareSelectorReverse","∑(i:ℕ). [(i^2:ℝ)=81]·(i+1:ℝ)","ℝ","10"),
	Case("SquareSelectorGap","∑(i:ℕ). [i<1000000]·[82=(i:ℝ)^2]·undefined(ℝ)","ℝ","0"),
	Case("SquareSelectorNegative","∑(i:ℕ). [i<1000000]·[-1=(i:ℝ)^2]·undefined(ℝ)","ℝ","0"),
	Case("SquareSelectorExcluded","∑(i:ℕ). [i<9]·[81=(i:ℝ)^2]·undefined(ℝ)","ℝ","0"),
	Case("SquareSelectorMissingWeight","∑(i:ℕ). [i<10]·[81=(i:ℝ)^2]·undefined(ℝ)","ℝ","undefined(ℝ)"),
	Case("SquareSelectorEmpty","∑(i:ℕ).[i<0]·[undefined(ℝ)=(i:ℝ)^2]·undefined(ℝ)","ℝ","0"),
	Case("SquareSelectorMissingQuery","defined(∑(i:ℕ).[i<1000000]·[undefined(ℝ)=(i:ℝ)^2]·(1:ℝ))","𝔹","false"),
	Case("SquareSelectorCaptured","λ(k:ℕ).λ(o:ℕ).λ(f:ℕ→ℝ).λ(x:ℝ).∑(i:ℕ).[i<k]·[x=(i+o:ℝ)^2]·f(i)","ℕ→ℕ→(ℕ→ℝ)→ℝ→ℝ"),
	Case("SquareSelectorInteger","λ(x:ℝ). ∑(i:ℤ). [(i:ℝ)^2=x]·(1:ℝ)","ℝ→ℝ"),
	Case("SquareSelectorRecursive","λ(k:ℕ).λ(x:ℝ).densityAtD("~emittedSteps("lebesgueD()","δ((n:ℝ)^2)","","k")~",x)","ℕ→ℝ→ℝ"),
	Case("SquareSelectorRecursiveHit","densityAtD("~emittedSteps("lebesgueD()","δ((n:ℝ)^2)","","1000000")~",81)","ℝ","undefined(ℝ)"),
	Case("SquareSelectorRecursiveOutside","densityAtD("~emittedSteps("lebesgueD()","δ((n:ℝ)^2)","","8")~",81)","ℝ","1"),
	Case("SquareSelectorRecursiveGap","densityAtD("~emittedSteps("lebesgueD()","δ((n:ℝ)^2)","","1000000")~",82)","ℝ","1"),
	Case("SquareSelectorRecursiveMissing","defined(densityAtD("~emittedSteps("lebesgueD()","δ((n:ℝ)^2)","","undefined(ℕ)")~",81))","𝔹","false"),
	Case("SquareSelectorRecursiveZero","densityAtD("~emittedSteps("lebesgueD()","δ((n:ℝ)^2)","","0")~",81)","ℝ","1"),
	Case("SquareSelectorStrictBranch","λ(x:ℝ). ∑(i:ℕ). [x=(i:ℝ)^2]·(1/((i:ℝ)-9))","ℝ→ℝ"),
	Case("SelectedRowReciprocal","∑(i:ℕ). [i<1000000]·mulR((i+1:ℝ)⁻¹,[999999=(i:ℝ)]·(3:ℝ))","ℝ","3/1000000"),
	Case("SelectedRowRight","∑(i:ℕ). [i<1000000]·mulR([999999=(i:ℝ)]·(3:ℝ),(i+1:ℝ))","ℝ","3000000"),
	Case("SelectedRowNested","∑(i:ℕ). [i<1000000]·mulR((i+1:ℝ),mulR([999999=(i:ℝ)]·(3:ℝ),((i+1:ℝ)^2+1)⁻¹))","ℝ","3000000/1000000000001"),
	Case("SelectedRowMissingWeight","∑(i:ℕ). [i<1000000]·mulR((i+1:ℝ),[999999=(i:ℝ)]·undefined(ℝ))","ℝ","undefined(ℝ)"),
	Case("SelectedRowUnusedWeight","∑(i:ℕ). [i<1000000]·mulR((i+1:ℝ),[1000000=(i:ℝ)]·undefined(ℝ))","ℝ","0"),
	Case("SelectedRowPole","defined(∑(i:ℕ). [i<1000000]·mulR((i:ℝ)⁻¹,[999999=(i:ℝ)]·1))","𝔹","false"),
	Case("SelectedRowEmptyPole","∑(i:ℕ). [i<0]·mulR((i:ℝ)⁻¹,[999999=(i:ℝ)]·undefined(ℝ))","ℝ","0"),
	Case("SelectedRowOpaque","λ(h:ℕ→ℝ).∑(i:ℕ). [i<1000000]·mulR(mulR((i+1:ℝ),[999999=(i:ℝ)]·h(i)),(i+1:ℝ)⁻¹)","(ℕ→ℝ)→ℝ","λ(h:ℕ→ℝ). h(999999)"),
	Case("SelectedRowTranslated","λ(k:ℕ).λ(x:ℝ).∑(i:ℕ). [i<k]·mulR([x=(i+3:ℝ)]·(1:ℝ),(i+1:ℝ)⁻¹)","ℕ→ℝ→ℝ"),
	Case("SelectedRowFreePole","λ(r:ℝ).defined(∑(i:ℕ). [i<2]·mulR((r-(i:ℝ))⁻¹,[5=(i:ℝ)]·1))","ℝ→𝔹","λ(r:ℝ). r≠0∧r≠1"),
	Case("ProductFibreUniformSeed","densityAtD("~uniformCountdown~"(0),0)","ℝ","undefined(ℝ)"),
	Case("ProductFibreUniformEmpty","densityAtD("~uniformCountdown~"(0),1)","ℝ","0"),
	Case("ProductFibreUniformFirst","densityAtD("~uniformCountdown~"(5),0)","ℝ","undefined(ℝ)"),
	Case("ProductFibreUniformLast","densityAtD("~uniformCountdown~"(5),5)","ℝ","undefined(ℝ)"),
	Case("ProductFibreUniformFraction","densityAtD("~uniformCountdown~"(5),9/2)","ℝ","0"),
	Case("ProductFibreUniformBeyond","densityAtD("~uniformCountdown~"(5),6)","ℝ","0"),
	Case("ProductFibreRegular","densityAtD("~emittedSteps("lebesgueD()","(Λx. ((n:ℝ)+x)·λ[x])","n/(n+1)","3",true)~",1)","ℝ","15/2"),
	Case("ProductFibreCancel","densityAtD("~emittedSteps("addD(δ((2:ℝ)),lebesgueD())","scaleD(-1/(n+1),δ((n:ℝ)))","n/(n+1)","2",true)~",2)","ℝ","1/3"),
	Case("ProductFibreBefore","densityAtD("~emittedSteps("addD(δ((2:ℝ)),lebesgueD())","scaleD(-1/(n+1),δ((n:ℝ)))","n/(n+1)","1",true)~",2)","ℝ","undefined(ℝ)"),
	Case("ProductFibreAfter","densityAtD("~emittedSteps("addD(δ((2:ℝ)),lebesgueD())","scaleD(-1/(n+1),δ((n:ℝ)))","n/(n+1)","3",true)~",2)","ℝ","1/4"),
	Case("ProductFibreMissingUnused","densityAtD("~emittedSteps("lebesgueD()","undefined(Distribution(ℝ))","n/(n+1)","0")~",0)","ℝ","1"),
	Case("ProductFibreMissingVisit","defined(densityAtD("~emittedSteps("lebesgueD()","undefined(Distribution(ℝ))","n/(n+1)","1")~",0))","𝔹","false"),
	Case("ProductFibreRegularHole","defined(densityAtD("~emittedSteps("(Λx. x⁻¹·λ[x])","δ((n:ℝ))","n/(n+1)","2")~",0))","𝔹","false"),
	Case("ProductFibreMissingBound","defined(densityAtD("~emittedSteps("δ((0:ℝ))","scaleD(1/(n+1),δ((n:ℝ)))","n/(n+1)","0 sub 1")~",0))","𝔹","false"),
	Case("ProductFibreMissingQuery","defined(densityAtD("~emittedSteps("δ((0:ℝ))","scaleD(1/(n+1),δ((n:ℝ)))","n/(n+1)","3")~",undefined(ℝ)))","𝔹","false"),
	Case("ProductFibreGrowth","densityAtD("~emittedSteps("lebesgueD()","lebesgueD()","(n+1)/n","3")~",0)","ℝ","25/3"),
	Case("ProductFibreGap","densityAtD("~emittedSteps("lebesgueD()","δ((n:ℝ))","n/(n+2)","3")~",4)","ℝ","1/10"),
	Case("ProductFibrePole","λ(k:ℕ).densityAtD("~emittedSteps("lebesgueD()","δ((n:ℝ))","(n+1)/(n-1)","k")~",1)","ℕ→ℝ"),
	Case("ProductFibreOpaque","λ(b:Distribution(ℝ)).λ(k:ℕ).densityAtD("~emittedSteps("b","δ((n:ℝ))","n/(n+1)","k")~",1)","Distribution(ℝ)→ℕ→ℝ"),
	Case("PowerSelectIndex","λ(r:ℝ). λ(n:ℕ). λ(x:ℝ). ∑(i:ℕ). [i<n]·mulR(r^i,[x=(i:ℝ)]·1)","ℝ→ℕ→ℝ→ℝ"),
	Case("PowerSelectSucc","λ(r:ℝ). λ(x:ℝ). ∑(i:ℕ). [i<1000000]·mulR([x=(i+2:ℝ)]·1,r^(i+1))","ℝ→ℝ→ℝ"),
	Case("PowerSelectRemaining","λ(r:ℝ). λ(n:ℕ). λ(x:ℝ). ∑(i:ℕ). [i<n]·mulR(r^(n sub (i+1)),[x=(i+1:ℝ)]·1)","ℝ→ℕ→ℝ→ℝ"),
	Case("PowerSelectZero","λ(r:ℝ). λ(n:ℕ). ∑(i:ℕ). [i<n]·mulR(r^(n sub (i+1)),(0:ℝ))","ℝ→ℕ→ℝ"),
	Case("PowerSelectMissingEmpty","∑(i:ℕ). [i<0]·mulR((undefined(ℝ))^i,[9=(i:ℝ)]·(1:ℝ))","ℝ","0"),
	Case("PowerSelectMissingMiss","∑(i:ℕ). [i<5]·mulR((undefined(ℝ))^i,[9=(i:ℝ)]·(1:ℝ))","ℝ","undefined(ℝ)"),
	Case("PowerSelectMissingZero","∑(i:ℕ). [i<5]·mulR((0:ℝ),(undefined(ℝ))^(5 sub (i+1)))","ℝ","undefined(ℝ)"),
	Case("PowerSelectMiss","∑(i:ℕ). [i<1000000]·mulR((-1:ℝ)^i,[1000000=(i:ℝ)]·undefined(ℝ))","ℝ","0"),
	Case("PowerSelectHit","∑(i:ℕ). [i<1000000]·mulR((-1:ℝ)^i,[999999=(i:ℝ)]·(2:ℝ))","ℝ","-2"),
	Case("PowerSelectOpaqueWeight","λ(f:ℕ→ℝ). ∑(i:ℕ). [i<1000000]·mulR([999999=(i:ℝ)]·f(i),(-1:ℝ)^(i+1))","(ℕ→ℝ)→ℝ"),
	Case("PowerSelectUnsafeExponent","defined(∑(i:ℕ). [i<2]·mulR((2:ℝ)^(i sub 1),[5=(i:ℝ)]·1))","𝔹","false"),
	Case("DiscountProbeAlternatingLast","densityAtD("~emittedSteps("lebesgueD()","δ((n:ℝ))","-1","1000000")~",1000000)","ℝ","undefined(ℝ)"),
	Case("DiscountProbeAlternatingBeyond","densityAtD("~emittedSteps("lebesgueD()","δ((n:ℝ))","-1","1000000")~",1000001)","ℝ","1"),
	Case("DiscountProbeZeroPast","densityAtD("~emittedSteps("lebesgueD()","δ((n:ℝ))","0","1000000")~",999999)","ℝ","0"),
	Case("DiscountProbeZeroLatest","densityAtD("~emittedSteps("lebesgueD()","δ((n:ℝ))","0","1000000")~",1000000)","ℝ","undefined(ℝ)"),
	Case("DiscountProbeZeroAfter","densityAtD("~emittedSteps("lebesgueD()","δ((n:ℝ))","0","1000000")~",1000001)","ℝ","0"),
	Case("DiscountFibreCancel","densityAtD("~emittedSteps("addD(δ((2:ℝ)),lebesgueD())","scaleD(-1/4,δ((n:ℝ)))","1/2","2")~",2)","ℝ","1/4"),
	Case("DiscountFibreAfter","densityAtD("~emittedSteps("addD(δ((2:ℝ)),lebesgueD())","scaleD(-1/4,δ((n:ℝ)))","1/2","3",true)~",2)","ℝ","1/8"),
	Case("DiscountFibreBefore","densityAtD("~emittedSteps("addD(δ((2:ℝ)),lebesgueD())","scaleD(-1/4,δ((n:ℝ)))","1/2","1")~",2)","ℝ","undefined(ℝ)"),
	Case("DiscountFibreAlternating","densityAtD("~emittedSteps("addD(δ((1:ℝ)),lebesgueD())","δ((n:ℝ))","-1","1",true)~",1)","ℝ","-1"),
	Case("DiscountFibreZeroClears","densityAtD("~emittedSteps("lebesgueD()","δ((n:ℝ))","0","2")~",1)","ℝ","0"),
	Case("DiscountFibreZeroLatest","densityAtD("~emittedSteps("lebesgueD()","δ((n:ℝ))","0","2",true)~",2)","ℝ","undefined(ℝ)"),
	Case("DiscountFibreZeroHole","defined(densityAtD("~emittedSteps("(Λx. x⁻¹·λ[x])","δ((n:ℝ))","0","2")~",0))","𝔹","false"),
	Case("DiscountFibreZeroVisits","densityAtD("~emittedSteps("lebesgueD()","δ(((n:ℝ)-1)⁻¹)","undefined(ℝ)","0")~",1)","ℝ","1"),
	Case("DiscountFibreMissingRate","defined(densityAtD("~emittedSteps("lebesgueD()","δ((n:ℝ))","undefined(ℝ)","1")~",1))","𝔹","false"),
	Case("DiscountFibreMissingRow","defined(densityAtD("~emittedSteps("lebesgueD()","δ(((n:ℝ)-1)⁻¹)","0","2")~",3))","𝔹","false"),
	Case("DiscountFibreMissingBound","defined(densityAtD("~emittedSteps("lebesgueD()","δ((n:ℝ))","1/2","0 sub 1")~",1))","𝔹","false"),
	Case("DiscountFibreMissingQuery","defined(densityAtD("~emittedSteps("lebesgueD()","δ((n:ℝ))","-1","2")~",undefined(ℝ)))","𝔹","false"),
	Case("DiscountFibreSmooth","densityAtD("~emittedSteps("lebesgueD()","(Λx. ((n:ℝ)+x)·λ[x])","1/2","3")~",1)","ℝ","49/8"),
	Case("DiscountFibreCaptured","λ(r:ℝ).λ(k:ℕ).λ(x:ℝ).densityAtD("~emittedSteps("lebesgueD()","δ((n:ℝ))","r","k")~",x)","ℝ→ℕ→ℝ→ℝ"),
	Case("DiscountFibreMixed","densityAtD("~emittedSteps("lebesgueD()","addD(δ((n:ℝ)),scaleD((n:ℝ),lebesgueD()))","-1","3")~",4)","ℝ","1"),
	Case("DiscountFibreOpaqueSeed","λ(b:Distribution(ℝ)).densityAtD("~emittedSteps("b","δ((n:ℝ))","1/2","2")~",0)","Distribution(ℝ)→ℝ"),
	Case("VisitFibreMillion","densityAtD("~emittedSteps("lebesgueD()","δ((n:ℝ))","","1000000")~",1000001)","ℝ","1"),
	Case("VisitFibreLast","densityAtD("~emittedSteps("lebesgueD()","δ((n:ℝ))","","1000000")~",1000000)","ℝ","undefined(ℝ)"),
	Case("VisitFibreSymbolic","λ(k:ℕ).densityAtD("~emittedSteps("lebesgueD()","δ((n:ℝ))","","k")~",2)","ℕ→ℝ","λ(k:{k:ℕ | k≤1}). (1:ℝ)"),
	Case("IndexAddendLast","∑(i:ℕ). [i<1000000]·([((i+3):ℝ)=1000002]·(i:ℝ))","ℝ","999999"),
	Case("IndexAddendOutside","∑(i:ℕ). [i<1000000]·([((i+3):ℝ)=1000003]·undefined(ℝ))","ℝ","0"),
	Case("IndexAddendFraction","∑(i:ℕ). [i<1000000]·([((i+3):ℝ)=7/2]·undefined(ℝ))","ℝ","0"),
	Case("IndexAddendZero","∑(i:ℕ). [i<1000000]·([((i+3):ℝ)=3]·(-7:ℝ))","ℝ","-7"),
	Case("IndexAddendPositive","∑(i:ℕ). [i<1000000]·([((i:ℝ)+1)=0]·undefined(ℝ))","ℝ","0"),
	Case("IndexAddendDependent","λ(y:ℝ). ∑(i:ℕ). [i<1000000]·([((i+3):ℝ)+y=0]·(i:ℝ))","ℝ→ℝ","λ(y:ℝ). ([floorN(-y-3)≤999999∧y+floorN(-y-3)=-3]·floorN(-y-3):ℝ)"),
	Case("IndexAddendFirst","λ(y:ℝ). ∑(i:ℕ). [i<1000000]·([y+((3+i):ℝ)=0]·(i:ℝ))","ℝ→ℝ","λ(y:ℝ). ([floorN(-y-3)≤999999∧y+floorN(-y-3)=-3]·floorN(-y-3):ℝ)"),
	Case("IndexAddendMissing","∑(i:ℕ). [i<0]·([((i:ℝ)+undefined(ℝ))=0]·undefined(ℝ))","ℝ","0"),
	Case("IndexAddendRowHole","∑(i:ℕ). [i<1000000]·([((i+3):ℝ)=1000002]·undefined(ℝ))","ℝ","undefined(ℝ)"),
	Case("IndexAddendUnbounded","∑(i:ℤ). [(i:ℝ)=-7]·(i:ℝ)","ℝ","-7"),
	Case("IndexAddendUnboundedNat","∑(i:ℕ). [(i:ℝ)=17]·(i:ℝ)","ℝ","17"),
	Case("IndexAddendFunction","λ(f:ℕ→ℝ). ∑(i:ℕ). [i<1000000]·([((i+3):ℝ)=1000002]·f(i))","(ℕ→ℝ)→ℝ","λ(f:ℕ→ℝ). f(999999)"),
	Case("RangeProbeBare","λ(n:ℕ). λ(x:ℝ). ∑(i:ℕ). [i<n]·([x=(i:ℝ)]·1)","ℕ→ℝ→ℝ","λ(n:ℕ). λ(x:ℝ). [n≠0∧(floorN(x)<n∧x=floorN(x))]"),
	Case("RangeProbeShift","λ(n:ℕ). λ(x:ℝ). ∑(i:ℕ). [i<n]·([x=(i+3:ℝ)]·1)","ℕ→ℝ→ℝ","λ(n:ℕ). λ(x:ℝ). [n≠0∧(floorN(x-3)<n∧x=floorN(x-3)+3)]"),
	Case("RangeProbeFlipped","λ(n:ℕ). λ(x:ℝ). ∑(i:ℕ). [i<n]·([(3+i:ℝ)=x]·1)","ℕ→ℝ→ℝ","λ(n:ℕ). λ(x:ℝ). [n≠0∧(floorN(x-3)<n∧x=floorN(x-3)+3)]"),
	Case("RangeProbeCaptured","λ(o:ℕ). λ(x:ℝ). ∑(i:ℕ). [i<1000000]·([x=(o+i:ℝ)]·(i:ℝ))","ℕ→ℝ→ℝ","λ(o:ℕ). λ(x:ℝ). [floorN(x-o)<1000000]·([x=o+floorN(x-o)]·(guard(defined(o),(floorN(x-o):ℝ))))"),
	Case("RangeProbeLazy","∑(i:ℕ). [i<1000000]·([1/2=(i+3:ℝ)]·undefined(ℝ))","ℝ","0"),
	Case("RangeProbeRight","∑(i:ℕ). [i<1000000]·([1000003=(i+3:ℝ)]·undefined(ℝ))","ℝ","0"),
	Case("RangeProbeInside","∑(i:ℕ). [i<1000000]·([1000002=(i+3:ℝ)]·(i:ℝ))","ℝ","999999"),
	Case("RangeProbeMissingEmpty","∑(i:ℕ). [i<0]·([undefined(ℝ)=(i:ℝ)]·undefined(ℝ))","ℝ","0"),
	Case("RangeProbeMissingVisit","∑(i:ℕ). [i<2]·([undefined(ℝ)=(i:ℝ)]·1)","ℝ","undefined(ℝ)"),
	Case("RangeProbePartialOffset","λ(o:ℕ). ∑(i:ℕ). [i<5]·([2=(i+(o sub 1):ℝ)]·1)","ℕ→ℝ","λ(o:ℕ). [(guard(o≠0,floorN(-(o-1)+2)≤4))]·([(guard(o≠0,(floorN(-(o-1)+2)+(o sub 1))=2))]·(guard(o≠0,(1:ℝ))))"),
	Case("RangeProbeOpaque","λ(f:ℕ→ℝ). λ(x:ℝ). ∑(i:ℕ). [i<1000000]·([x=(i+1:ℝ)]·f(i))","(ℕ→ℝ)→ℝ→ℝ","λ(f:ℕ→ℝ). λ(x:ℝ). [floorN(x-1)≤999999]·([x=floorN(x-1)+1]·f(floorN(x-1)))"),
	Case("VisitFibreStart","densityAtD("~emittedSteps("lebesgueD()","δ((n:ℝ))","","0")~",1)","ℝ","1"),
	Case("VisitFibreEnd","densityAtD("~emittedSteps("lebesgueD()","δ((n:ℝ))","1","5",true)~",5)","ℝ","undefined(ℝ)"),
	Case("VisitFibreBetween","densityAtD("~emittedSteps("lebesgueD()","δ((n:ℝ))","","5")~",3/2)","ℝ","1"),
	Case("VisitFibreBeyond","densityAtD("~emittedSteps("lebesgueD()","δ((n:ℝ))","","5")~",6)","ℝ","1"),
	Case("VisitFibreQuery","λ(k:ℕ).λ(x:ℝ).densityAtD("~emittedSteps("lebesgueD()","δ((n:ℝ))","","k")~",x)","ℕ→ℝ→ℝ","λ(k:ℕ). λ(x:{x:ℝ | [k≠0∧(floorN(x-1)<k∧x=floorN(x-1)+1)]=0}). (guard(defined(k),(0:ℝ)))+1"),
	Case("VisitFibreSigned","densityAtD("~emittedSteps("addD(δ((2:ℝ)),lebesgueD())","scaleD(-1,δ((n:ℝ)))","","5")~",2)","ℝ","1"),
	Case("VisitFibreBefore","densityAtD("~emittedSteps("addD(δ((2:ℝ)),lebesgueD())","scaleD(-1,δ((n:ℝ)))","","1")~",2)","ℝ","undefined(ℝ)"),
	Case("VisitFibreRegular","densityAtD("~emittedSteps("lebesgueD()","(Λx. ((n:ℝ)+x)·λ[x])","","4")~",2)","ℝ","19"),
	Case("VisitFibreMixed","densityAtD("~emittedSteps("lebesgueD()","addD(δ((n:ℝ)),scaleD((n:ℝ),lebesgueD()))","","4",true)~",5)","ℝ","11"),
	Case("VisitFibreMixedAtom","densityAtD("~emittedSteps("lebesgueD()","addD(δ((n:ℝ)),scaleD((n:ℝ),lebesgueD()))","","4")~",3)","ℝ","undefined(ℝ)"),
	Case("VisitFibreEmptyPole","densityAtD("~emittedSteps("lebesgueD()","δ(((n:ℝ)-1)⁻¹)","","0")~",3)","ℝ","1"),
	Case("VisitFibreRowPole","defined(densityAtD("~emittedSteps("lebesgueD()","δ(((n:ℝ)-1)⁻¹)","","1")~",3))","𝔹","false"),
	Case("VisitFibreAwayHole","densityAtD("~emittedSteps("lebesgueD()","(Λx. (x-(n:ℝ))⁻¹·λ[x])","","2")~",3)","ℝ","5/2"),
	Case("VisitFibreHitHole","defined(densityAtD("~emittedSteps("lebesgueD()","(Λx. (x-(n:ℝ))⁻¹·λ[x])","","2")~",1))","𝔹","false"),
	Case("VisitFibreMissingQuery","defined(densityAtD("~emittedSteps("lebesgueD()","δ((n:ℝ))","","2")~",undefined(ℝ)))","𝔹","false"),
	Case("VisitFibreMissingBound","defined(densityAtD("~emittedSteps("lebesgueD()","δ((n:ℝ))","","0 sub 1")~",1))","𝔹","false"),
	Case("VisitFibreHigherOrder","λ(h:ℕ→ℝ).λ(k:ℕ).λ(x:ℝ).densityAtD("~emittedSteps("lebesgueD()","δ(h(n))","","k")~",x)","(ℕ→ℝ)→ℕ→ℝ→ℝ"),
	Case("VisitFibreOpaqueSeed","λ(b:Distribution(ℝ)).densityAtD("~emittedSteps("b","δ((n:ℝ))","","2")~",2)","Distribution(ℝ)→ℝ","λ(b:Distribution(ℝ)). (λ(x:ℝ). (δ(2)[x]+(δ(1)[x]+b[x]))//λ[x])((2:ℝ))"),
	Case("FibreWeightsCancellation","densityAtD("~emittedSteps("addD(scaleD(3,δ((0:ℝ))),lebesgueD())","scaleD(-(n:ℝ),δ((0:ℝ)))","","2")~",0)","ℝ","1"),
	Case("FibreWeightsBefore","densityAtD("~emittedSteps("addD(scaleD(3,δ((0:ℝ))),lebesgueD())","scaleD(-(n:ℝ),δ((0:ℝ)))","1","1",true)~",0)","ℝ","undefined(ℝ)"),
	Case("FibreWeightsAfter","densityAtD("~emittedSteps("addD(scaleD(3,δ((0:ℝ))),lebesgueD())","scaleD(-(n:ℝ),δ((0:ℝ)))","","3")~",0)","ℝ","undefined(ℝ)"),
	Case("FibreWeightsSymbolic","λ(k:ℕ).densityAtD("~emittedSteps("addD(scaleD(3,δ((0:ℝ))),lebesgueD())","scaleD(-(n:ℝ),δ((0:ℝ)))","","k")~",0)","ℕ→ℝ","λ(k:{k:ℕ | k≠0∧k·(-1/2·k-1/2)=-3}). (1:ℝ)"),
	Case("FibreWeightsMillion","densityAtD("~emittedSteps("lebesgueD()","scaleD((n:ℝ),lebesgueD())","","1000000",true)~",2)","ℝ","500000500001"),
	Case("FibreWeightsPolynomial","λ(k:ℕ).densityAtD("~emittedSteps("lebesgueD()","scaleD((n:ℝ)^2,lebesgueD())","","k")~",0)","ℕ→ℝ","λ(k:ℕ). ([k=0]+[k≠0]·(k·(k·(1/3·k+1/2)+1/6)+1):ℝ)"),
	Case("FibreWeightsZero","densityAtD("~emittedSteps("lebesgueD()","scaleD((n:ℝ),undefined(Distribution(ℝ)))","","0")~",0)","ℝ","1"),
	Case("FibreWeightsMissing","defined(densityAtD("~emittedSteps("lebesgueD()","scaleD((n:ℝ),undefined(Distribution(ℝ)))","","1")~",0))","𝔹","false"),
	Case("FibreWeightsDefinedPrefix","densityAtD("~emittedSteps("lebesgueD()","scaleD(((n:ℝ)-3)⁻¹,lebesgueD())","","2")~",0)","ℝ","-1/2"),
	Case("FibreWeightsPole","defined(densityAtD("~emittedSteps("lebesgueD()","scaleD(((n:ℝ)-3)⁻¹,lebesgueD())","","3")~",0))","𝔹","false"),
	Case("FibreWeightsPartialCore","defined(densityAtD("~emittedSteps("(Λx. x⁻¹·λ[x])","scaleD((n:ℝ),lebesgueD())","","2")~",0))","𝔹","false"),
	Case("FibreWeightsMissingIndex","defined(densityAtD("~emittedSteps("lebesgueD()","scaleD((n:ℝ),lebesgueD())","","0 sub 1")~",0))","𝔹","false"),
	Case("FibreWeightsMissingQuery","defined(densityAtD("~emittedSteps("lebesgueD()","scaleD((n:ℝ),lebesgueD())","","2")~",undefined(ℝ)))","𝔹","false"),
	Case("FibreWeightsFunction","λ(w:ℕ→ℝ).λ(k:ℕ).densityAtD("~emittedSteps("lebesgueD()","scaleD(w(n),lebesgueD())","","k")~",0)","(ℕ→ℝ)→ℕ→ℝ","λ(w:ℕ→ℝ). λ(k:ℕ). [k≠0]·(guard(0·(∑(i:ℕ). [i<k]·(w(i+1)))=0,(∑(i:ℕ). [i<k]·(w(i+1)))+1))+[k=0]"),
	Case("FibreWeightsDistribution","λ(b:Distribution(ℝ)).λ(v:Distribution(ℝ)).λ(w:ℕ→ℝ).λ(k:ℕ).densityAtD("~emittedSteps("b","scaleD(w(n),v)","1","k",true)~",0)","Distribution(ℝ)→Distribution(ℝ)→(ℕ→ℝ)→ℕ→ℝ"),
	Case("FibreWeightsMoving","densityAtD("~emittedSteps("lebesgueD()","scaleD((n:ℝ),δ((n:ℝ)))","","2")~",1)","ℝ","undefined(ℝ)"),
	Case("FibreEmissionAtCancellation","densityAtD("~emittedSteps("addD(δ((0:ℝ)),lebesgueD())","scaleD(-1,δ((0:ℝ)))","","1")~",0)","ℝ","1"),
	Case("FibreEmissionBeforeCancellation","densityAtD("~emittedSteps("addD(δ((0:ℝ)),lebesgueD())","scaleD(-1,δ((0:ℝ)))","","0")~",0)","ℝ","undefined(ℝ)"),
	Case("FibreEmissionAfterCancellation","densityAtD("~emittedSteps("addD(δ((0:ℝ)),lebesgueD())","scaleD(-1,δ((0:ℝ)))","","2")~",0)","ℝ","undefined(ℝ)"),
	Case("FibreEmissionSymbolic","λ(k:ℕ).densityAtD("~emittedSteps("addD(δ((0:ℝ)),lebesgueD())","scaleD(-1,δ((0:ℝ)))","","k")~",0)","ℕ→ℝ"),
	Case("FibreEmissionSwapped","densityAtD("~emittedSteps("addD(δ((0:ℝ)),lebesgueD())","scaleD(-1,δ((0:ℝ)))","1","1",true)~",0)","ℝ","1"),
	Case("FibreEmissionRegular","λ(k:ℕ).densityAtD("~emittedSteps("lebesgueD()","scaleD(2,lebesgueD())","","k")~",7)","ℕ→ℝ"),
	Case("FibreEmissionSeparate","densityAtD("~emittedSteps("addD(δ((0:ℝ)),lebesgueD())","δ((1:ℝ))","","1000000",true)~",2)","ℝ","1"),
	Case("FibreEmissionMissingEmpty","densityAtD("~emittedSteps("lebesgueD()","undefined(Distribution(ℝ))","","0")~",0)","ℝ","1"),
	Case("FibreEmissionMissingVisit","defined(densityAtD("~emittedSteps("lebesgueD()","undefined(Distribution(ℝ))","","1")~",0))","𝔹","false"),
	Case("FibreEmissionPole","defined(densityAtD("~emittedSteps("(Λx. (1/x)·λ[x])","scaleD(-1,δ((0:ℝ)))","","1")~",0))","𝔹","false"),
	Case("FibreEmissionMissingIndex","defined(densityAtD("~emittedSteps("lebesgueD()","lebesgueD()","","0 sub 1",true)~",1))","𝔹","false"),
	Case("FibreEmissionMissingQuery","defined(densityAtD("~emittedSteps("lebesgueD()","lebesgueD()","","3")~",undefined(ℝ)))","𝔹","false"),
	Case("FibreEmissionGeometric","λ(k:ℕ).densityAtD("~emittedSteps("lebesgueD()","scaleD(3,lebesgueD())","1/2","k")~",0)","ℕ→ℝ"),
	Case("FibreEmissionSignedCancel","densityAtD("~emittedSteps("addD(δ((0:ℝ)),lebesgueD())","δ((0:ℝ))","-1","1",true)~",0)","ℝ","-1"),
	Case("FibreEmissionSignedReturn","densityAtD("~emittedSteps("addD(δ((0:ℝ)),lebesgueD())","δ((0:ℝ))","-1","2")~",0)","ℝ","undefined(ℝ)"),
	Case("FibreEmissionZeroClears","densityAtD("~emittedSteps("addD(δ((0:ℝ)),lebesgueD())","lebesgueD()","0","3")~",0)","ℝ","1"),
	Case("FibreEmissionZeroPole","defined(densityAtD("~emittedSteps("(Λx. (1/x)·λ[x])","lebesgueD()","0","3",true)~",0))","𝔹","false"),
	Case("FibreEmissionUnknownEmpty","densityAtD("~emittedSteps("addD(δ((0:ℝ)),lebesgueD())","undefined(Distribution(ℝ))","undefined(ℝ)","0")~",2)","ℝ","1"),
	Case("FibreEmissionUnknownUsed","defined(densityAtD("~emittedSteps("lebesgueD()","lebesgueD()","undefined(ℝ)","1")~",2))","𝔹","false"),
	Case("FibreEmissionSymbolicScale","λ(r:ℝ).λ(k:ℕ).densityAtD("~emittedSteps("lebesgueD()","lebesgueD()","r","k")~",2)","ℝ→ℕ→ℝ"),
	Case("FibreEmissionParameters","λ(b:Distribution(ℝ)).λ(v:Distribution(ℝ)).λ(k:ℕ).densityAtD("~emittedSteps("b","v","","k",true)~",0)","Distribution(ℝ)→Distribution(ℝ)→ℕ→ℝ"),
	Case("FibreProductGrowing","λ(k:ℕ).densityAtD("~scaledSteps("(n+1)/n","k","lebesgueD()")~",1)","ℕ→ℝ","λ(k:ℕ). (k+1:ℝ)"),
	Case("FibreProductShrinking","λ(k:ℕ).densityAtD("~scaledSteps("n/(n+1)","k","lebesgueD()")~",1)","ℕ→ℝ","λ(k:ℕ). ((k+1)⁻¹:ℝ)"),
	Case("FibreProductMixed","densityAtD("~scaledSteps("(n+2)/n","4","addD(lebesgueD(),δ((0:ℝ)))")~",2)","ℝ","15"),
	Case("FibreProductSupport","densityAtD("~scaledSteps("(n+2)/n","4","addD(lebesgueD(),δ((0:ℝ)))")~",0)","ℝ","undefined(ℝ)"),
	Case("FibreProductCancelled","densityAtD("~scaledSteps("n/(n+3)","4","addD(addD(lebesgueD(),δ((0:ℝ))),scaleD(-1,δ((0:ℝ))))")~",0)","ℝ","1/35"),
	Case("FibreProductPuncture","densityAtD("~scaledSteps("(n+2)/n","4","(Λx. [x≠0]·λ[x])")~",0)","ℝ","0"),
	Case("FibreProductPole","defined(densityAtD("~scaledSteps("(n+2)/n","4","(Λx. (1/x)·λ[x])")~",0))","𝔹","false"),
	Case("FibreProductOffset","densityAtD("~scaledSteps("(2*n+3)/(2*n+5)","3","lebesgueD()")~",0)","ℝ","5/11"),
	Case("FibreProductMissingIndex","defined(densityAtD("~scaledSteps("(n+1)^2/n^2","0 sub 1","lebesgueD()")~",1))","𝔹","false"),
	Case("FibreProductMissingPoint","defined(densityAtD("~scaledSteps("(n+3)/(n+2)","3","lebesgueD()")~",undefined(ℝ)))","𝔹","false"),
	Case("FibreProductMissingSeed","defined(densityAtD("~scaledSteps("(n+1)/n","0","undefined(Distribution(ℝ))")~",1))","𝔹","false"),
	Case("FibreProductParameter","λ(d:Distribution(ℝ)).λ(k:ℕ).λ(y:ℝ).densityAtD("~scaledSteps("(n+1)/n","k","d")~",y)","Distribution(ℝ)→ℕ→ℝ→ℝ"),
	Case("FibreProductMillion","densityAtD("~scaledSteps("n/(n+1)","1000000","lebesgueD()")~",4)","ℝ","1/1000001"),
	Case("FibreProductCrossesPole","defined(densityAtD("~scaledSteps("(n+1)/(n-1)","2","lebesgueD()")~",1))","𝔹","false"),
	Case("FibreCountdownRegular","λ(k:ℕ).λ(y:ℝ).densityAtD("~scaledSteps("1/2","k","(Λx. [x≠0]·λ[x])")~",y)","ℕ→ℝ→ℝ","λ(k:ℕ). λ(y:ℝ). mulR([y≠0],(1/2:ℝ)^k)"),
	Case("FibreCountdownHole","densityAtD("~scaledSteps("1/2","31","(Λx. [x≠0]·λ[x])")~",0)","ℝ","0"),
	Case("FibreCountdownSigned","densityAtD("~scaledSteps("-2","9","addD(lebesgueD(),δ((0:ℝ)))")~",1)","ℝ","-512"),
	Case("FibreCountdownSingular","densityAtD("~scaledSteps("-2","9","addD(lebesgueD(),δ((0:ℝ)))")~",0)","ℝ","undefined(ℝ)"),
	Case("FibreCountdownZeroAtom","densityAtD("~scaledSteps("0","37","δ((0:ℝ))")~",0)","ℝ","0"),
	Case("FibreCountdownZeroAtZero","densityAtD("~scaledSteps("0","0","δ((0:ℝ))")~",0)","ℝ","undefined(ℝ)"),
	Case("FibreCountdownPartialRegular","defined("~"densityAtD("~scaledSteps("0","9","(Λx. (1/x)·λ[x])")~",0)"~")","𝔹","false"),
	Case("FibreCountdownCancelled","densityAtD("~scaledSteps("-2","7","addD(addD(lebesgueD(),δ((0:ℝ))),scaleD(-1,δ((0:ℝ))))")~",0)","ℝ","-128"),
	Case("FibreCountdownParameter","λ(d:Distribution(ℝ)).λ(k:ℕ).λ(y:ℝ).densityAtD("~scaledSteps("1/2","k","d")~",y)","Distribution(ℝ)→ℕ→ℝ→ℝ"),
	Case("FibreCountdownCaptured","λ(h:ℝ→ℝ).λ(t:ℝ).λ(k:ℕ).densityAtD("~scaledSteps("h(t)","k","δ((0:ℝ))")~",0)","(ℝ→ℝ)→ℝ→ℕ→ℝ"),
	Case("FibreCountdownCapturedZero","densityAtD("~scaledSteps("undefined(ℝ)","0","lebesgueD()")~",2)","ℝ","1"),
	Case("FibreCountdownCapturedOne","densityAtD("~scaledSteps("undefined(ℝ)","1","lebesgueD()")~",2)","ℝ","undefined(ℝ)"),
	Case("FibreCountdownMissingIndex","defined("~"densityAtD("~scaledSteps("-2","0 sub 1","lebesgueD()")~",4)"~")","𝔹","false"),
	Case("FibreCountdownMissingPoint","densityAtD("~scaledSteps("-2","4","lebesgueD()")~",undefined(ℝ))","ℝ","undefined(ℝ)"),
	Case("FibreCountdownMillion","densityAtD("~scaledSteps("-1","1000000","lebesgueD()")~",1)","ℝ","1"),
	Case("CountdownTestMoment","λ(k:ℕ).massD(weightD(λ(x:ℝ). x^2,(μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ). if n=0 then δ((3:ℝ)) else scaleD(1/2,f(n sub 1)))(k)))","ℕ→ℝ","λ(k:ℕ). (9·(1/2)^k:ℝ)"),
	Case("CountdownTestFree","λ(h:ℝ→ℝ). λ(k:ℕ).massD(weightD(h,(μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ). if n=0 then δ((3:ℝ)) else scaleD(-2,f(n sub 1)))(k)))","(ℝ→ℝ)→ℕ→ℝ","λ(h:ℝ→ℝ). λ(k:ℕ). h(3)·(-2)^k"),
	Case("CountdownTestBind","λ(k:ℕ).massD(weightD(λ(y:ℝ).y^2,bindD((μ(f:ℕ→Distribution(ℕ)).λ(n:ℕ). if n=0 then δ((2:ℕ)) else scaleD(1/2,f(n sub 1)))(k),λ(x:ℕ).δ((x:ℝ)+1))))","ℕ→ℝ","λ(k:ℕ). (9·(1/2)^k:ℝ)"),
	Case("CountdownTestMissing","λ(k:ℕ). massD(bindD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ). if n=0 then δ((2:ℝ)) else scaleD(1/2,f(n sub 1)))(k),undefined(ℝ→Distribution(ℕ))))","ℕ→ℝ","λ(k:ℕ). undefined(ℝ)"),
	Case("CountdownTestPole","λ(k:ℕ).massD(weightD(λ(x:ℝ).1/x,(μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ). if n=0 then δ((0:ℝ)) else scaleD(0,f(n sub 1)))(k)))","ℕ→ℝ","λ(k:ℕ). undefined(ℝ)"),
	Case("CountdownTestSeedWeight","λ(k:ℕ).massD(weightD(λ(x:ℝ).x,(μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n=0 then weightD(λ(x:ℝ).x+1,δ((2:ℝ))) else scaleD(1/2,f(n sub 1)))(k)))","ℕ→ℝ","λ(k:ℕ). (6·(1/2)^k:ℝ)"),
	Case("CountdownSigned","λ(k:ℕ).massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n=0 then scaleD(-3,δ((0:ℝ))) else scaleD(-2,f(n sub 1)))(k))","ℕ→ℝ","λ(k:ℕ). (-3·(-2)^k:ℝ)"),
	Case("CountdownCapturedSeed","λ(d:Distribution(ℕ→ℕ)).λ(k:ℕ).massD((μ(f:ℕ→Distribution(ℕ→ℕ)).λ(n:ℕ).if n=0 then d else scaleD(1/2,f(n sub 1)))(k))",
		"Distribution(ℕ→ℕ)→ℕ→ℝ","λ(d:Distribution(ℕ→ℕ)). λ(k:ℕ). (∫(x:ℕ→ℕ). d[x])·(1/2)^k"),
	Case("CountdownHundred","massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n=0 then δ((0:ℝ)) else scaleD(1/2,f(n sub 1)))(100))","ℝ","1/1267650600228229401496703205376"),
	Case("CountdownZeroAtZero","massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n=0 then δ((0:ℝ)) else scaleD(0,f(n sub 1)))(0))","ℝ","1"),
	Case("CountdownPartialIndex","defined(massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n=0 then δ((0:ℝ)) else scaleD(1/2,f(n sub 1)))(0 sub 1)))","𝔹","false"),
	Case("CountdownPartialRatioZero","massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n=0 then δ((0:ℝ)) else scaleD(undefined(ℝ),f(n sub 1)))(0))","ℝ","1"),
	Case("CountdownPartialRatioOne","massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n=0 then δ((0:ℝ)) else scaleD(undefined(ℝ),f(n sub 1)))(1))","ℝ","undefined(ℝ)"),
	Case("CountdownDifferentStride","massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n=0 then δ((0:ℝ)) else scaleD(1/2,f(n sub 2)))(4))","ℝ","1/4"),
	Case("RecursiveScaledMass","massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n=0 then δ((0:ℝ)) else scaleD(1/2,f(n sub 1)))(3))","ℝ","1/8"),
	Case("RecursiveScaledAtom","densityAtD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n=0 then δ((0:ℝ)) else scaleD(1/2,f(n sub 1)))(3),0)","ℝ","undefined(ℝ)"),
	Case("RecursiveMixtureMass","massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n=0 then δ((0:ℝ)) else addD(δ((1:ℝ)),scaleD(1/2,f(n sub 1))))(2))","ℝ","7/4"),
	Case("RecursiveStatePair","massD((μ(f:ℕ×𝔹→Distribution(ℝ)).λ(t:ℕ×𝔹).if get(t,0)=0 then δ((0:ℝ)) else scaleD(1/2,f((get(t,0) sub 1,get(t,1)))) )((2,true)))","ℝ","1/4"),
	Case("RecursiveDistributionState","(μ(f:Distribution(ℝ)→ℝ).λ(d:Distribution(ℝ)).if massD(d)=1 then 4 else f(δ((0:ℝ))))(scaleD(2,δ((7:ℝ))))","ℝ","4"),
	Case("RecursiveDistributionOutcome","(μ(f:ℕ→Distribution(Distribution(ℝ))).λ(n:ℕ).if n=0 then δ(δ((0:ℝ))) else f(n sub 1))(1)","Distribution(Distribution(ℝ))","δ(δ((0:ℝ)))"),
	Case("RecursiveFunctionOutcome","(μ(f:ℕ→Distribution(ℕ→ℕ)).λ(n:ℕ).if n=0 then δ(λ(k:ℕ).k) else f(n sub 1))(1)","Distribution(ℕ→ℕ)","δ(λ(k:ℕ). k)"),
	Case("RecursiveDistributionBottom","(μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).f(n))(3)","Distribution(ℝ)","Λ(x:ℝ). 0"),
	Case("RecursivePartialArgument","defined((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n=0 then δ((0:ℝ)) else f(n sub 1))(0 sub 1))","𝔹","false"),
	Case("RecursiveAtom","(μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then 0 else massD(δ(f(n sub 1))))(2)","ℝ"),
	Case("RecursiveConstant","μ(f:ℕ→ℝ).λ(n:ℕ).massD(δ(1))","ℕ→ℝ")
]; }

private void run(string directory){
	foreach(c;cases()){
		scope(failure) writeln("Failed distribution case: ",c.name);
		auto owner=Session.open(),a=owner.arena; FunctionSyntax s;
		enforce(s.inspectType(a,c.source)==c.type,c.name~" type: "~s.inspectType(a,c.source));
		auto r=s.run(a,c.source,[],Options(DensityMode.preserve,true));
		enforce(!r.exhausted,c.name~" exhausted");
		auto text=s.format(a,r);
		if(c.expected.length) enforce(text==c.expected,c.name~": "~text);
		if(c.name=="DensityRecovery") enforce(text=="[x≠0]",c.name~": "~text);
		if(c.name=="Interval"||c.name=="PuncturedInterval") enforce(text=="2",c.name~": "~text);
		if(c.name=="Integral") enforce(text=="2",c.name~": "~text);
		if(c.name=="RecursiveAtom") enforce(text=="1",c.name~": "~text);
		auto again=s.run(a,text,[],Options(DensityMode.preserve,true));
		auto roundTrip=s.format(a,again);
		enforce(roundTrip==text,c.name~" round trip: "~text~" -> "~roundTrip);
		auto certificate=s.exportCertificate(a,r);
		// These existing rules now cross a proved bridge to the reference-aware
		// model. Keep their proof dependencies from silently reverting to the
		// presentation-only lemmas while the remaining backend is migrated.
		import std.string:indexOf;
		if(c.name=="LatticePoleLate"||c.name=="LatticePoleStrictIndicator")
			enforce(certificate.indexOf("Summation.undefined_term ")>=0&&certificate.indexOf("SummationLinearity.missing_at_application ")>=0,c.name);
		if(c.name=="GapPairNatural"||c.name=="GapPairBillion")
			enforce(certificate.indexOf(c.name=="GapPairNatural"?"Summation.match_rational_shift ":"Summation.match_rational_shift_Q ")>=0,c.name);
		if(c.name=="PositiveBoundFractionSum"||c.name=="PositiveBoundSignedSum")
			enforce(certificate.indexOf(c.name=="PositiveBoundFractionSum"?"Summation.match_rational_pair_Q ":"Summation.match_rational_pair ")>=0,c.name);
		if(c.name=="PositiveBoundPartial"||c.name=="PositiveBoundEven")
			enforce(certificate.indexOf(c.name=="PositiveBoundPartial"?"Grid.Lower.rationalNonzeroAt ":"Grid.Lower.nonzeroAt ")>=0,c.name);
		if(c.name=="ObservedBranchBalanced"||c.name=="ObservedBranchBind"||c.name=="ObservedBranchBothParameters")
			enforce(certificate.indexOf("CountableObservation.terminal_retry ")>=0,c.name);
		if(c.name=="ImageWindowMixed"||c.name=="BoundType")
			enforce(certificate.indexOf(".ofDirect (fun _ _ => rfl)")>=0,c.name~" direct definitional equality");
		if(c.name=="ClassGuardPartial"||c.name=="StateReturnChartHole"||c.name=="ClosedBranchType")
			enforce(certificate.indexOf(".ofDirect (fun ξ ρ => Distribution.Atomic.functionValue_")>=0,c.name~" direct evaluation");
		if(c.name.indexOf("LiteralBinding")==0)
			enforce((certificate.indexOf("Numeric.check_eq ξ ")>=0)==(c.name!="LiteralBindingMissingSub"),c.name~" checked literal operation");
		if(c.name=="BranchTreeDepth24")
			enforce(certificate.indexOf(":= .massAdd ")>=0&&certificate.indexOf(":= .massScale ")>=0,c.name~" structural mass certificates");
		if(c.name=="NonzeroDensityGuarded"||c.name=="NonzeroDensityExponential"||c.name=="NonzeroDensityReciprocal")
			enforce(certificate.indexOf("RealDensityFibre.density_scale_source ")>=0,c.name);
		if(c.name=="InactiveGraphSine"||c.name=="InactiveGraphConstant"||c.name=="InactiveGraphSymbolic"||c.name=="InactiveGraphPartialMap"||c.name=="InactiveGraphUnknownMap"||c.name=="InactiveGraphDisintegrated")
			enforce((certificate.indexOf("GraphFibre.densityFalse ")>=0)==(c.name=="InactiveGraphSine"||c.name=="InactiveGraphConstant"||c.name=="InactiveGraphSymbolic"),c.name);
		if(c.name=="OutputGuardNegative"||c.name=="OutputGuardFalseAtCritical"||c.name=="OutputGuardSymbolic"||c.name=="OutputGuardHoleGuard"||c.name=="OutputGuardNotThrough"||c.name=="OutputGuardMissingMap")
			enforce((certificate.indexOf("GraphFibre.densityOutputGuard ")>=0)==(c.name=="OutputGuardNegative"||c.name=="OutputGuardFalseAtCritical"||c.name=="OutputGuardSymbolic"),c.name);
		if(c.name=="FiniteMaskMassTwo"||c.name=="FiniteMaskMassHigher"||c.name=="FiniteMaskMassBranchPartial"||c.name=="FiniteMaskMassNonfinite"||c.name=="FiniteMaskMassDisjunctionOrder")
			enforce((certificate.indexOf("PointSupport.maskedMassFinite ")>=0)==(c.name=="FiniteMaskMassTwo"||c.name=="FiniteMaskMassHigher"||c.name=="FiniteMaskMassBranchPartial"),c.name);
		if(c.name=="FiniteMaskDensityCoincident"||c.name=="FiniteMaskDensityIrrationalOthers"||c.name=="FiniteMaskDensityFractional"||c.name=="FiniteMaskDensityUnbounded"||c.name=="FiniteMaskDensityWholeKernel")
			enforce((certificate.indexOf("PointSupport.polynomialFinite ")>=0)==(c.name=="FiniteMaskDensityCoincident"||c.name=="FiniteMaskDensityIrrationalOthers"||c.name=="FiniteMaskDensityFractional"),c.name);
		if(c.name=="GraphOutputFilterLeftOpaque"||c.name=="GraphOutputFilterRightOpaque"||c.name=="GraphOutputFilterRightTrue"||c.name=="GraphOutputFilterRightFalse"||c.name=="GraphOutputFilterPartialAway"||c.name=="GraphOutputFilterKernel")
			enforce((certificate.indexOf("GraphFibre.densityOutputFilter ")>=0)==(c.name=="GraphOutputFilterLeftOpaque"||c.name=="GraphOutputFilterRightTrue"||c.name=="GraphOutputFilterPartialAway"),c.name);
		if(c.name=="ParameterMaskMassParameter"||c.name=="ParameterMaskMassSourceFunction"||c.name=="ParameterMaskMassAlgebraic"||c.name=="ParameterMaskMassNonlinear"||c.name=="ParameterMaskMassReverse"||c.name=="ParameterMaskMassUnion")
			enforce((certificate.indexOf("PointSupport.parameterMass ")>=0)==(c.name=="ParameterMaskMassParameter"||c.name=="ParameterMaskMassSourceFunction"||c.name=="ParameterMaskMassAlgebraic"),c.name);
		if(c.name=="ParameterUnionMassZeroOrParameter"||c.name=="ParameterUnionMassBoth"||c.name=="ParameterUnionMassAlgebraicMixed"||c.name=="ParameterUnionMassUnbounded"||c.name=="ParameterUnionMassReverse")
			enforce((certificate.indexOf("PointSupport.parameterCoverMass ")>=0||certificate.indexOf("PointSupport.parameterSelectedMass ")>=0)==(c.name=="ParameterUnionMassZeroOrParameter"||c.name=="ParameterUnionMassBoth"||c.name=="ParameterUnionMassAlgebraicMixed"),c.name);
		if(c.name=="MaskedMissingSumCritical"||c.name=="MaskedMissingSumIdentical"||c.name=="MaskedMissingSumCast"||c.name=="MaskedMissingSumOther"||c.name=="MaskedMissingSumReversePartial"||c.name=="MaskedMissingSumNotMissing")
			enforce((certificate.indexOf("Binding.mask_missing_absorb ")>=0)==(c.name=="MaskedMissingSumCritical"||c.name=="MaskedMissingSumIdentical"||c.name=="MaskedMissingSumCast"),c.name);
		if(c.name=="RetryCountdownFair"||c.name=="RetryCountdownAttenuation"||c.name=="RetryCountdownZeroExitUndefined"||c.name=="RetryCountdownUncontracted"||c.name=="RetryCountdownNegative"||c.name=="RetryCountdownWrongStride"||c.name=="RetryCountdownBareExit")
			enforce((certificate.indexOf("Atomic.functionValue_countdown_retry ")>=0)==(c.name=="RetryCountdownFair"||c.name=="RetryCountdownAttenuation"||c.name=="RetryCountdownZeroExitUndefined"||c.name=="RetryCountdownWrongStride"),c.name);
		if(c.name=="SelectedUnionMassTwo"||c.name=="SelectedUnionMassThree"||c.name=="SelectedUnionMassTail"||c.name=="SelectedUnionMassInterior"||c.name=="SelectedUnionMassOtherFirst"||c.name=="SelectedUnionMassOpen")
			enforce((certificate.indexOf("PointSupport.parameterSelectedMass ")>=0)==(c.name=="SelectedUnionMassTwo"||c.name=="SelectedUnionMassThree"||c.name=="SelectedUnionMassTail"),c.name);
		if(c.name=="QuadraticMaskMassSymbolic"||c.name=="QuadraticMaskMassMovingCentre"||c.name=="QuadraticMaskMassPartialInput"||c.name=="QuadraticMaskMassNegativeBranch"||c.name=="QuadraticMaskMassCubic"||c.name=="QuadraticMaskMassLeading"||c.name=="QuadraticMaskMassReverse")
			enforce((certificate.indexOf("PointSupport.quadraticMaskMass ")>=0)==(c.name=="QuadraticMaskMassSymbolic"||c.name=="QuadraticMaskMassMovingCentre"||c.name=="QuadraticMaskMassPartialInput"),c.name);
		if(c.name=="RetryCountdownObserverSymbolic"||c.name=="RetryCountdownObserverPartialTest"||c.name=="RetryCountdownObserverBind"||c.name=="RetryCountdownObserverMissingIndex"||c.name=="RetryCountdownObserverMissingFunction"||c.name=="RetryCountdownObserverUnbounded")
			enforce((certificate.indexOf("Atomic.Observation.countdown_retry ")>=0)==(c.name=="RetryCountdownObserverSymbolic"||c.name=="RetryCountdownObserverPartialTest"||c.name=="RetryCountdownObserverBind"||c.name=="RetryCountdownObserverMissingIndex"),c.name);
		if(c.name=="BareExitCountdownThree"||c.name=="BareExitCountdownSymbolic"||c.name=="BareExitCountdownReverse"||c.name=="BareExitCountdownSlow"||c.name=="BareExitCountdownBothBare"||c.name=="BareExitCountdownNegative"||c.name=="BareExitCountdownStride")
			enforce((certificate.indexOf("Atomic.functionValue_countdown_calls ")>=0)==(c.name=="BareExitCountdownThree"||c.name=="BareExitCountdownSymbolic"||c.name=="BareExitCountdownReverse"||c.name=="BareExitCountdownSlow"||c.name=="BareExitCountdownStride"),c.name);
		if(c.name=="RetryCountdownWrongStride"||c.name=="BareExitCountdownStride"||c.name=="StrideRetryCountdownEven"||c.name=="StrideRetryCountdownOdd"||c.name=="StrideRetryCountdownZeroExitGap"||c.name=="StrideRetryCountdownNoChange"||c.name=="StrideRetryCountdownOtherBase")
			enforce((certificate.indexOf("Atomic.functionValue_stride_calls ")>=0)==(c.name=="RetryCountdownWrongStride"||c.name=="BareExitCountdownStride"||c.name=="StrideRetryCountdownEven"||c.name=="StrideRetryCountdownOdd"||c.name=="StrideRetryCountdownZeroExitGap"),c.name);
		// A literal threshold is shifted to zero exactly when the comparison
		// holds the counter on the side that keeps the lower states terminal.
		if(c.name.indexOf("ThresholdCountdown")==0)
			enforce((certificate.indexOf("Atomic.functionValue_threshold_calls ")>=0)==(c.name!="ThresholdCountdownLiveBelow"&&
				c.name!="ThresholdCountdownParameter"&&c.name!="ThresholdCountdownStride"),c.name);
		// A scale shared by a retry and another bare call is distributed first.
		if(c.name.indexOf("SharedScale")==0)
			enforce((certificate.indexOf("Atomic.functionValue_shared_scale ")>=0)==(c.name!="SharedScaleBoolNoRetry"&&c.name!="SharedScaleScaledCall"),c.name);
		// So is a scale shared by an emission and the call of an affine row.
		if(c.name.indexOf("SharedAffine")==0)
			enforce((certificate.indexOf("Atomic.functionValue_shared_affine ")>=0)==(c.name!="SharedAffineRetry"),c.name);
		// A climbing retry is reflected at its ceiling.
		if(c.name.indexOf("AscentCountdown")==0)
			enforce((certificate.indexOf("Atomic.functionValue_ascent_calls ")>=0)==(c.name!="AscentCountdownStride"&&c.name!="AscentCountdownExact"&&
				c.name!="AscentCountdownWrongSide"),c.name);
		// An exact literal test also shifts, and every smaller state underflows.
		if(c.name.indexOf("OffsetCountdown")==0)
			enforce((certificate.indexOf("Atomic.functionValue_offset_calls ")>=0)==(c.name!="OffsetCountdownStride"&&c.name!="OffsetCountdownCaptured"),c.name);
		if(c.name=="PointMassOpaque"||c.name=="PointMassIntegralDist"||c.name=="PointMassRightOnly"||c.name=="PointMassTwoPoints")
			enforce((certificate.indexOf("PointSupport.maskedMass ")>=0)==(c.name=="PointMassOpaque"||c.name=="PointMassIntegralDist"),c.name);
		if(c.name=="GraphSourceMassFunction"||c.name=="GraphSourceMassBoth"||c.name=="GraphSourceMassMeasure")
			enforce(certificate.indexOf("Distribution.mass_source_values ")>=0,c.name);
		if(c.name=="GraphSourceMassBoundReal") enforce(certificate.indexOf("GraphFibre.real_mass_source_values ")>=0,c.name);
		if(c.name=="PointSourceOtherIrrational"||c.name=="PointSourceSymbolic"||c.name=="PointSourcePartialLeft"||c.name=="PointSourceGraphKeepsRoots")
			enforce((certificate.indexOf("PointSupport.polynomial ")>=0)==(c.name=="PointSourceOtherIrrational"||c.name=="PointSourceSymbolic"),c.name);
		if(c.name=="PointSourceNestedFirst") enforce(certificate.indexOf("PointSupport.andRight ")>=0,c.name);
		if(c.name=="PointSourceGuardOnly") enforce(certificate.indexOf("PointSupport.guardedFalse ")>=0,c.name);
		if(c.name=="RationalFibreExcluded"||c.name=="RationalFibreBothExcludedPole")
			enforce(certificate.indexOf("RationalLevel.masked ")>=0,c.name);
		if(c.name=="RationalFibreRegularMass"||c.name=="RationalFibreSingle"||c.name=="RationalFibreUncovered")
			enforce((certificate.indexOf("RationalLevel.fibre ")>=0)==(c.name!="RationalFibreUncovered"),c.name);
		if(c.name=="RationalLevelOpaque"||c.name=="RationalLevelUncovered"||c.name=="RationalLevelDegreeSixteen"||
			c.name=="CriticalGraphCriticalExcluded"||c.name=="CriticalGraphBothExcluded")
			enforce((certificate.indexOf("RationalLevel.density ")>=0)==(c.name!="RationalLevelUncovered"),c.name);
		if(c.name=="MissingGraphOperandNaturalRight"||c.name=="MissingGraphOperandMassRight"||c.name=="BranchedFibreMissing")
			enforce(certificate.indexOf("GraphFibre.absentArgument ")>=0,c.name);
		if(c.name=="MissingGraphOperandPresentMask") enforce(certificate.indexOf("Binding.defined_binary_constructor ")>=0,c.name);
		if(c.name=="GraphObserverSurfaceCritical") enforce(certificate.indexOf("ValueAndDerivative.fibreCritical ")>=0,c.name);
		if(c.name=="GraphObserverEmptyMasked") enforce(certificate.indexOf("GraphFibre.maskedOutsideDifference ")>=0,c.name);
		if(c.name=="GraphObserverCriticalMarginal") enforce(certificate.indexOf("ValueAndDerivative.marginalCritical ")>=0,c.name);
		if(c.name=="CriticalGraphFractional"||c.name=="EmptyGraphEndpoint"||c.name=="CriticalGraphCriticalExcluded"||c.name=="CriticalGraphBothExcluded")
			enforce((certificate.indexOf("ValueAndDerivative.critical ")>=0)==(c.name=="CriticalGraphFractional"||c.name=="EmptyGraphEndpoint"),c.name);
		if(c.name=="EmptyGraphQuarticGap"||c.name=="EmptyGraphBareIntegral"||c.name=="EmptyGraphEndpoint"||c.name=="EmptyGraphPartialMap")
			enforce((certificate.indexOf("GraphFibre.densityOutsideDifference ")>=0)==(c.name=="EmptyGraphQuarticGap"||c.name=="EmptyGraphBareIntegral"),c.name);
		if(c.name=="CountedAffineGuardScale"||c.name=="CountedAffineScaledSine"||c.name=="CountedAffineMaybeZero")
			enforce((certificate.indexOf("CountableOperator.scale ")>=0)==(c.name!="CountedAffineMaybeZero"),c.name);
		if(c.name=="CountedAffineCapturedOffset") enforce(certificate.indexOf("CountableOperator.translate ")>=0,c.name);
		if(c.name=="CountedPieceDiscontinuity"||c.name=="CountedPiecePartialTest"||c.name=="CountedPieceIversonZero")
			enforce((certificate.indexOf("CountableFibres.maskSum ")>=0)==(c.name!="CountedPieceIversonZero"),c.name);
		if(c.name=="CountableGraphComposed"||c.name=="CountableGraphWavePolynomial"||c.name=="CountableGraphFlatSide"||c.name=="CountableGraphUnknown")
			enforce((certificate.indexOf("FibreCertificate.countableGraph ")>=0)==(c.name=="CountableGraphComposed"||c.name=="CountableGraphWavePolynomial"),c.name);
		if(c.name=="NullFibrePolySecondProbe"||c.name=="NullFibrePolyMultipleProbes"||c.name=="NullFibrePolyConstantControl"||c.name=="NullFibrePolyOpaqueMap")
			enforce((certificate.indexOf("FibreCertificate.polynomialGraph ")>=0)==(c.name=="NullFibrePolySecondProbe"||c.name=="NullFibrePolyMultipleProbes"),c.name);
		if(c.name=="RetainedRadiusZeroCurve"||c.name=="RetainedRadiusCancelledCritical")
			enforce(certificate.indexOf("FibreCertificate.radiusImage ")>=0,c.name);
		if(c.name=="RankedDensityCancelledAtom")
			enforce(certificate.indexOf("Distribution.RealDensityFibre.extract_components ")>=0,c.name);
		if(c.name=="RankedConstantMoment"||c.name=="RankedConstantRational"||c.name=="RankedConstantUndefined")
			enforce(certificate.indexOf("Recursion.RankedRow.expectPartial ")>=0,c.name);
		if(c.name=="RankedKernelPuncture"||c.name=="RankedKernelThreeWay"||c.name=="RankedKernelStationary")
			enforce((certificate.indexOf("Distribution.Atomic.ranked_fixed_kernel ")>=0)==(c.name!="RankedKernelStationary"),c.name);
		if(c.name=="RankedUnitBillion"||c.name=="RankedUnitStateDependent"||c.name=="RankedUnitMissingEdge"||c.name=="RankedUnitIncomplete")
			enforce((certificate.indexOf("Recursion.RankedRow.solution ")>=0)==(c.name=="RankedUnitBillion"||c.name=="RankedUnitStateDependent"),c.name);
		if(c.name=="RankedFactorOpenChart"||c.name=="RankedFactorDiscountedMass")
			enforce(certificate.indexOf("Distribution.Atomic.functionValue_ranked_scaling ")>=0,c.name);
		if(c.name=="BranchTreeDepth24")
			enforce(certificate.indexOf(".scalarSimplify ")<0&&certificate.indexOf("Numeric.check_eq ξ ")>=0,c.name~" compact finite arithmetic");
		if(c.name.indexOf("LiveSample")==0)
			enforce(certificate.indexOf("Distribution.Atomic.value_agreement_on_retry ")>=0,c.name~" return selected on the live class");
		if(c.name.indexOf("GuardSelect")==0){
			bool selected=c.name=="GuardSelectSame"||c.name=="GuardSelectOppositeGuard"||c.name=="GuardSelectOppositeTest"||c.name=="GuardSelectPartialTest";
			enforce((certificate.indexOf("Binding.guard_conditional_selected ")>=0)==selected,c.name~" selected guarded branch");
		}
		if(c.name.indexOf("MovingRetry")==0){
			bool sampled=certificate.indexOf("Distribution.Atomic.functionValue_classified_samples ")>=0;
			enforce(sampled==(c.name!="MovingRetryChangedValue"&&c.name!="MovingRetryMissing"),c.name~" invariant terminal return");
		}
		if(c.name.indexOf("SampleExit")==0){
			bool sampled=certificate.indexOf("Distribution.Atomic.functionValue_classified_samples ")>=0;
			enforce(sampled==(c.name!="SampleExitWrongClass"&&c.name!="SampleExitPartial"&&c.name!="SampleExitPartialMissing"),c.name~" state-dependent terminal sample");
		}
		if(c.name.indexOf("OperandIdentity")==0){
			if(c.name=="OperandIdentityPresentCounter"){
				enforce(certificate.indexOf("Binding.fill_operand ")>=0,c.name~" checked classifier");
				enforce(certificate.indexOf("Distribution.Atomic.functionValue_classified_samples ")>=0,c.name~" sampled payload");
			}
			if(c.name=="OperandIdentityNaturalCall") enforce(certificate.indexOf("Binding.guard_map_strict Value.not ")>=0,c.name);
			if(c.name=="OperandIdentityChanged") enforce(certificate.indexOf("Distribution.Atomic.functionValue_classified_samples ")<0,c.name);
		}
		if(c.name.indexOf("BindingAbs")==0){
			if(c.name=="BindingAbsApplied"||c.name=="BindingAbsProjected"||c.name=="BindingAbsUnitRight")
				enforce(certificate.indexOf(".absNeg ")>=0,c.name~" checked absolute value of a negation");
			if(c.name=="BindingAbsNested") enforce(certificate.indexOf(".absAbs ")>=0,c.name~" checked idempotence");
			if(c.name=="BindingAbsMovingSample")
				enforce(certificate.indexOf("Distribution.Atomic.functionValue_classified_samples ")<0,c.name~" changing terminal value");
		}
		if(c.name.indexOf("FiniteMerge")==0){
			enforce(certificate.indexOf("Distribution.Atomic.BindingIteratesAt.join ")>=0,c.name~" syntax of merged states");
			if(c.name=="FiniteMergeMissingValue")
				enforce(certificate.indexOf("Distribution.Atomic.BindingIteratesAt.reduce ")>=0,c.name~" normalized missing state");
		}
		if(c.name=="RankedMassSymbolic"||c.name=="RankedMassUnitMillion"||c.name=="RankedMassCapturedSeed"||c.name=="RankedMassChart")
			enforce(certificate.indexOf("Distribution.Atomic.functionValue_ranked_observation ")>=0&&
				certificate.indexOf("Distribution.Atomic.RankedMass.constant ")>=0,c.name);
		if(c.name=="RankedMassStationary"||c.name=="RankedMassIncreasing")
			enforce(certificate.indexOf("Distribution.Atomic.functionValue_ranked_observation ")<0,c.name);
		if(c.name=="StrictMixtureFreeWeight"||c.name=="RankedTestMissingTest")
			enforce(certificate.indexOf("Distribution.weight_none_left ")>=0,c.name);
		if(c.name=="StrictObserverNestedDensity"||c.name=="StrictObserverMissingScale"||c.name=="RankedTestMissingTest")
			enforce(certificate.indexOf("Recursion.RankedRow.solution ")<0&&certificate.indexOf("Distribution.Atomic.functionValue_ranked_")<0,c.name);
		if(c.name=="StrictMixtureBoundToReal") enforce(certificate.indexOf("Distribution.GraphFibre.realBind_none_right ")>=0,c.name);
		if(c.name=="StrictMixtureBoundToNat") enforce(certificate.indexOf("Distribution.bind_none_right ")>=0,c.name);
		if(c.name=="RankedTestMoment"||c.name=="RankedTestSignedMoment"||c.name=="RankedTestIntegral"||
			c.name=="RankedTestSquareShift"||c.name=="RankedTestBindNat"||c.name=="RankedTestNested")
			enforce(certificate.indexOf("Distribution.Atomic.RankedObservation.constant ")>=0,c.name);
		if(c.name=="RankedTestSquareShift") enforce(certificate.indexOf("Distribution.Atomic.Observation.realBind ")>=0,c.name);
		if(c.name=="RankedTestBindNat") enforce(certificate.indexOf("Distribution.Atomic.Observation.bind ")>=0,c.name);
		if(c.name=="RankedTestGrowing") enforce(certificate.indexOf("Distribution.Atomic.RankedObservation.sub ")<0,c.name);
		if(c.name.indexOf("BranchTree")==0){
			bool joined=certificate.indexOf("Distribution.Atomic.BindingIteratesAt.join ")>=0;
			if(c.name=="BranchTreeDepth64"){
				enforce(certificate.indexOf("Distribution.Atomic.functionValue_ranked_observation ")>=0,c.name);
			}else if(c.name=="BranchTreeLargeDistribution") enforce(text.length<256,c.name~" compact printed distribution");
			else enforce(joined,c.name~" finite call graph");
			if(c.name=="BranchTreeDepth24"||c.name=="BranchTreeDepth63"){
				import std.string:count;
				auto states=c.name=="BranchTreeDepth24"?25:64;
				enforce(certificate.count(" : Distribution.Atomic.BindingIteratesAt (finite")==states,c.name~" one checked declaration per state");
			}
		}
		if(c.name=="MovingPairTerminalFunction")
			enforce(certificate.indexOf(".lamPointwiseDirect ")>=0,c.name~" present scalar argument");
		if(c.name.indexOf("MovingPairTerminal")==0||c.name=="BranchIterationValue")
			enforce(certificate.indexOf("Distribution.Atomic.functionValue_terminal_transitions ")>=0,c.name~" both moving successors return");
		if(c.name.indexOf("MovingPairClosed")==0||c.name=="BranchIterationClosedLive")
			enforce((certificate.indexOf("Distribution.Atomic.functionValue_closed_transitions ")>=0)==
				(c.name!="MovingPairClosedPartial"&&c.name!="MovingPairClosedMissing"),c.name~" both live successors present");
		if(c.name.indexOf("BranchIteration")==0||c.name=="TerminalFilterCrosses"||c.name=="MovingTerminalCrosses"||
			c.name=="ClassGuardCrosses"||c.name=="ClassTransitionLosesClass"){
			bool finite=c.name!="BranchIterationClosedLive"&&c.name!="BranchIterationCycle"&&c.name!="BranchIterationValue";
			enforce((certificate.indexOf("Distribution.Atomic.functionValue_iterates_at ")>=0)==finite,c.name~" finite iteration proof");
		}
		if(c.name=="OptionalExitGuard"||c.name=="OptionalExitSeq"||c.name=="OptionalExitNested"||c.name=="OptionalExitBothCaptured"||c.name=="OptionalExitChart")
			enforce(certificate.indexOf("Distribution.Atomic.functionValue_terminal_transitions ")>=0,c.name~" optional captured terminal");
		if(c.name=="OptionalExitWrongClass")
			enforce(certificate.indexOf("Distribution.Atomic.functionValue_terminal_transitions ")<0,c.name~" live captured destination");
		if(c.name=="TerminalFilterGuardPresent"||c.name=="TerminalFilterHole"||c.name=="TerminalFilterReflection")
			enforce(certificate.indexOf("Distribution.Atomic.terminal_class_guard ")>=0,c.name~" partial guarded argument");
		if(c.name=="TerminalFilterSeqPresent"||c.name=="TerminalFilterNestedPresent")
			enforce(certificate.indexOf("Distribution.Atomic.terminal_class_seq ")>=0,c.name~" sequenced argument");
		if(c.name=="TerminalFilterCrosses")
			enforce(certificate.indexOf("Distribution.Atomic.functionValue_terminal_transitions ")<0,c.name~" uncertified destination");
		if(c.name.indexOf("MovingTerminal")==0&&c.name!="MovingTerminalPartialClassifier"){
			bool finite=certificate.indexOf("Distribution.Atomic.functionValue_terminal_transitions ")>=0;
			enforce(finite==(c.name!="MovingTerminalCrosses"),c.name~" certified terminal successors");
		}
		if(c.name.indexOf("MovingClosed")==0||c.name=="ClassifiedWrongEndpoint"||c.name=="StateReturnBadExit"){
			bool closed=certificate.indexOf("Distribution.Atomic.functionValue_closed_transitions ")>=0;
			enforce(closed==(c.name!="MovingClosedCrosses"),c.name~" preservation of the live class");
		}
		if(c.name.indexOf("ClosedBranch")==0||c.name=="CapturedPairBothLive"){
			bool finite=c.name=="ClosedBranchMissingRate"||c.name=="ClosedBranchTerminalMissingRate";
			bool closed=certificate.indexOf("Distribution.Atomic.functionValue_closed_calls ")>=0;
			enforce(closed==(!finite&&c.name!="ClosedBranchNegative"),c.name~" closed retry class");
			if(finite) enforce(certificate.indexOf("Distribution.Atomic.functionValue_two_rounds ")>=0,c.name~" strict missing coefficient");
		}
		if(c.name.indexOf("CapturedPair")==0){
			bool finite=c.name=="CapturedPairBothTerminal"||c.name=="CapturedPairMissing";
			bool project=certificate.indexOf("Distribution.Atomic.functionValue_classified_")>=0;
			enforce((certificate.indexOf("Distribution.Atomic.functionValue_two_rounds ")>=0)==finite,c.name~" finite return");
			enforce(project==(!finite&&c.name!="CapturedPairBothLive"),c.name~" captured retry and exit");
		}
		if(c.name.indexOf("StateReturn")==0){
			bool checked=certificate.indexOf("Distribution.Atomic.functionValue_classified_returns ")>=0;
			enforce(checked==(c.name!="StateReturnBadExit"),c.name~" state-specific terminal return");
		}
		if(c.name.indexOf("ClassGuard")==0){
			bool certified=certificate.indexOf("Distribution.Atomic.classify_guard_on_retry ")>=0;
			enforce(certified==(c.name!="ClassGuardCrosses"),c.name~" guard on the live retry");
		}
		if(c.name.indexOf("ClassTransition")==0){
			bool rejected=c.name=="ClassTransitionLosesClass"||c.name=="ClassTransitionMissingStep";
			enforce((certificate.indexOf("Distribution.Atomic.functionValue_classified_calls ")>=0)!=rejected,c.name~" retry class");
			if(c.name=="ClassTransitionNext"||c.name=="ClassTransitionRealShift")
				enforce(certificate.indexOf("Distribution.Atomic.class_preserved_on_retry ")>=0,c.name~" class on the live branch");
		}
		if(c.name.indexOf("Classified")==0){
			bool projected=certificate.indexOf("Distribution.Atomic.functionValue_classified_calls ")>=0;
			enforce(projected==(c.name!="ClassifiedWrongEndpoint"),c.name~" classifier and recursive destinations");
			if(c.name=="ClassifiedBalanced"||c.name=="ClassifiedMissingProbe")
				enforce(certificate.indexOf("CountableObservation.terminal_retry ")>=0,c.name~" signed retry observer");
		}
		if(c.name=="TerminalRetryFunction"||c.name=="BranchUnitBothBalanced"||c.name=="ObservedBranchBind")
			enforce(certificate.indexOf(".ofDirect (fun ξ ρ => Distribution.Atomic.")>=0,c.name~" direct retry proof");
		if(c.name=="BranchUnitBothBalanced"||c.name=="BranchUnitCaptured"||c.name=="BranchUnitValue")
			enforce(certificate.indexOf("functionValue_explicit_calls")>=0,c.name~" unit-scale equivalence");
		if(c.name=="ObservedBranchInfiniteAtom"||c.name=="ObservedBranchZeroAtomDensity")
			enforce(certificate.indexOf("Distribution.Atomic.density_terminal_retry ")>=0,c.name);
		if(c.name=="ObservedBranchNegativeExit"||c.name=="ObservedBranchParameterExit")
			enforce(certificate.indexOf("Distribution.Atomic.retry_weighted_emission ")>=0,c.name);
		if(c.name.indexOf("KernelBranchReturn")==0&&c.name!="KernelBranchReturnOtherBranch")
			enforce(certificate.indexOf("Distribution.Atomic.functionValue_constant_at ")>=0,c.name);
		if(c.name.indexOf("TerminalRetry")==0&&c.name!="TerminalRetryUnitRate"&&c.name!="TerminalRetryUnknownRate")
			enforce(certificate.indexOf("Distribution.Atomic.functionValue_terminal_retry ")>=0,c.name);
		if(c.name=="NatTailOffsetFirst"||c.name=="NatTailReal"){
			enforce(certificate.indexOf("Summation.unit_mulQ ")>=0,c.name);
			enforce(certificate.indexOf(c.name=="NatTailOffsetFirst"?"Summation.natural_parameter_pair_Q ":"Summation.natural_parameter_pair ")>=0,c.name);
		}
		if(c.name=="PartialPairMass"||c.name=="PartialPairReal")
			enforce(certificate.indexOf(c.name=="PartialPairMass"?"Summation.partial_parameter_pair_Q ":"Summation.partial_parameter_pair ")>=0,c.name);
		if(c.name=="StatePositiveExitMass")
			enforce(certificate.indexOf("Summation.match_parameter_pair ")>=0&&certificate.indexOf(".lamOpened ")>=0,c.name);
		if(c.name=="ParameterPairSigned"||c.name=="ParameterPairOuterScale")
			enforce(certificate.indexOf("Summation.match_parameter_pair_Q ")>=0,c.name);
		if(c.name=="StatePositiveStartQuery"||c.name=="StatePositiveMissingCall")
			enforce(certificate.indexOf("Distribution.Atomic.reduce_enumerated_quotient_with true ")>=0,c.name);
		if(c.name=="DecreasingPairStandard"||c.name=="DecreasingPairSigned"||c.name=="DecreasingPairExitMass")
			enforce(certificate.indexOf("Summation.match_reciprocal_pair")>=0,c.name);
		if(c.name=="ExitWeightAtom")
			enforce(certificate.indexOf("Grid.Lower.natural ")>=0&&certificate.indexOf("Grid.Lower.rationalInv ")>=0&&
				certificate.indexOf("Distribution.Atomic.reduce_enumerated_quotient ")>=0,c.name);
		if(c.name=="EmbeddedQuotientRise"||c.name=="EmbeddedQuotientSwapped"||c.name=="EmbeddedQuotientReparsed")
			enforce(certificate.indexOf("Distribution.Atomic.cast_quotient ")>=0&&
				certificate.indexOf("Distribution.Atomic.reduce_enumerated_quotient ")>=0,c.name);
		if(c.name.indexOf("PrintedOperand")==0) enforce(s.inspectType(a,text)==c.type,c.name~" printed type");
		if(c.name=="InfiniteSeriesVarying"||c.name=="SeriesFibreNaturalCounting"||c.name=="SeriesFibreIntegerHit"||
			c.name=="SeriesFibreIntegerGap"||c.name=="SeriesFibreNaturalHit"||c.name=="SeriesFibreNaturalGap"||c.name=="SeriesFibreMissing")
			enforce(certificate.indexOf("Distribution.counting_")>=0,c.name);
		else if(c.name.indexOf("SeriesFibre")==0)
			enforce(certificate.indexOf("Distribution.FibreCertificate.extract_sum")>=0||
				certificate.indexOf("Distribution.FibreCertificate.extract_nat_sum")>=0,c.name);
		if(c.name=="ShiftOrbitMean"||c.name=="ShiftOrbitSecond"||c.name=="ShiftOrbitCubic"||c.name=="ShiftOrbitSixth"||
				c.name=="ShiftOrbitPolynomial"||c.name=="ShiftOrbitPowerOfSum"||c.name=="ShiftOrbitFractional"||
				c.name=="ShiftOrbitOffsetSquare"||c.name=="ShiftOrbitUnnormalizedSecond"){
			enforce(certificate.indexOf("Atomic.nat_shift_polynomial")>=0,c.name~" polynomial proof");
			enforce(certificate.indexOf("Summation.tail_solution")<0,c.name~" replayed a symbolic antidifference");
		}
		if(c.name=="ShiftOrbitAlternating"||c.name=="ShiftOrbitAmplified")
			enforce(certificate.indexOf("SummationElementary.PowerAt.product")>=0,c.name);
		if(c.name=="ShiftOrbitPole"||c.name=="ShiftOrbitPoleAfterZero")
			enforce(certificate.indexOf("SummationLinearity.missing_guard")>=0,c.name);
		if(c.name=="InvolutionBare")
			enforce(text.indexOf("μ")>=0&&certificate.indexOf("fixed_involution_q")<0,c.name~" noncontracting source");
		if(c.name.indexOf("CycleDivergent")==0)
			enforce(certificate.indexOf(c.name.indexOf("CycleDivergentBare")==0?"fixed_involution_unscaled":"fixed_involution_noncontracting")>=0,c.name~" separate parity tests");
		if(c.name.indexOf("CycleBool")==0||c.name.indexOf("CycleReal")==0)
			enforce(certificate.indexOf("CountableObservation.fixed_involution_q")>=0,c.name~" involution certificate");
		if(c.name.indexOf("Reemit")==0)
			enforce(certificate.indexOf("Affine.bind_self")>=0||certificate.indexOf("Affine.realBind_self")>=0,c.name~" identity kernel");
		if(c.name.indexOf("ShiftOrbit")==0&&c.name!="ShiftOrbitBare")
			enforce(certificate.indexOf("CountableObservation.nat_shift")>=0||certificate.indexOf("Atomic.nat_shift_mass")>=0||
				certificate.indexOf("Atomic.nat_shift_polynomial")>=0,c.name~" shift observation");
		if(c.name.indexOf("RetryUnbounded")==0&&c.name!="RetryUnboundedMissingProbe")
			enforce(certificate.indexOf("CountableObservation.retry_noncontracting")>=0,c.name);
		if(c.name.indexOf("LoopDensity")==0&&c.name!="LoopDensityMissingSeed"&&c.name!="LoopDensityMissingQuery")
			enforce(certificate.indexOf("Atomic.density_retry_seed")>=0,c.name);
		if(c.name.indexOf("LoopExists")==0&&c.name!="LoopExistsMissing")
			enforce(certificate.indexOf("Atomic.retry_isSome")>=0,c.name);
		if(c.name.indexOf("InfiniteRetry")==0){
			if(c.name!="InfiniteRetryDirectSeries") enforce(certificate.indexOf("Atomic.retry_infinite_point")>=0,c.name);
			if(c.name=="InfiniteRetryAt"||c.name=="InfiniteRetryAway"||c.name=="InfiniteRetryDensity"||c.name=="InfiniteRetryDirectSeries")
				enforce(certificate.indexOf("Atomic.density_constant_dirac_series")>=0,c.name);
		}
		if(c.name.indexOf("WeightEmpty")==0&&c.name!="WeightEmptyMissing") enforce(certificate.indexOf("Distribution.weight_zeroValue")>=0,c.name);
		if(c.name=="AffineBodyConstant"||c.name=="AffineBodyConstantPair"||c.name=="BareCompletedLebesgue")
			enforce(certificate.indexOf("Recursion.fixed_unit_first ")>=0,c.name);
		else if(c.name.indexOf("AffineBody")==0) enforce(certificate.indexOf("Distribution.Atomic.fixed_affine")>=0,c.name);
		if(c.name.indexOf("RetryVisits")==0){
			if(c.name=="RetryVisitsEmpty") enforce(certificate.indexOf("Atomic.retry_empty")>=0,c.name);
			else if(c.name=="RetryVisitsDistinct") enforce(certificate.indexOf("Atomic.retry_zero_point")<0&&text.indexOf("μ")>=0,c.name);
			else if(c.name=="RetryVisitsCritical"||c.name=="RetryVisitsSupercritical"||c.name=="RetryVisitsZeroDensity")
				enforce(certificate.indexOf("Atomic.retry_zero_point")>=0,c.name);
			else enforce(certificate.indexOf("Atomic.point_add")>=0,c.name);
		}
		if(c.name.indexOf("LinearTail")==0){
			bool empty=c.name=="LinearTailSelf"||c.name=="LinearTailScaled"||c.name=="LinearTailCopied"||c.name=="LinearTailFunction";
			enforce(certificate.indexOf(empty?"Distribution.Atomic.fixed_tail":"Distribution.Atomic.fixed_add_tail")>=0,c.name);
		}
		if(c.name=="RetryObservationContinuousOutput"){
			enforce(certificate.indexOf("Distribution.mass_weight_one ")>=0,c.name);
			enforce(certificate.indexOf("Distribution.Atomic.mass_retry ")>=0,c.name);
		}else if(c.name.indexOf("RetryObservation")==0&&c.name!="RetryObservationMissingProbe"&&c.name!="RetryObservationMissingKernel"){
			enforce(certificate.indexOf("Distribution.Atomic.Observation.retry")>=0,c.name);
			if(c.name=="RetryObservationMappedMoment") enforce(certificate.indexOf("Distribution.GraphFibre.realBind_weight_total ")>=0,c.name);
		}
		if(c.name=="CoverConstructionOpaqueVector"||c.name=="CoverConstructionMissingCoordinate"||c.name=="CoverConstructionNowhere")
			enforce(certificate.indexOf("Coordinates.value_isSome ")>=0,c.name);
		if(c.name=="PointwiseOrderUnderDomain"||c.name=="PointwiseOrderPairProduct"||
				c.name=="PointwiseOrderNestedSwaps"){
			enforce(certificate.indexOf("Generated.r_real_add_comm")>=0,c.name~" pointwise equality");
			enforce(certificate.indexOf("namespace QSym.BindingScalar")<0,c.name~" redundant domain proof");
		}
		if(c.name=="PointwiseOrderComplexProduct")
			enforce(certificate.indexOf("Generated.r_complex_add_comm")>=0,c.name);
		if(c.name.indexOf("QuadraticDensity")==0){
			bool supported=c.name!="QuadraticDensityRejectPole";
			enforce((certificate.indexOf("Coordinates.Quadratic.observation ")>=0)==supported,c.name);
			if(c.name=="QuadraticDensityVertex"||c.name=="QuadraticDensityDownTop")
				enforce(certificate.indexOf("unrestrictedSquareDensity_zero")>=0,c.name);
			if(c.name=="QuadraticDensityAbove"||c.name=="QuadraticDensityNegativeScale")
				enforce(certificate.indexOf("Quadratic.literal_regular")>=0,c.name);
		}
		if(c.name=="QuadraticChartDown"||c.name=="QuadraticChartFraction"||c.name=="QuadraticChartLinearTerm"||
				c.name=="CompactSheetGrouped"||c.name=="CompactSheetNegative"||c.name=="CompactSheetTwoRoots"){
			enforce(certificate.indexOf("theorem rootEquality")>=0,c.name~" square-root sheet equation");
			enforce(certificate.length<45000,c.name~" redundant scalar proof");
		}
		if(c.name.indexOf("QuadraticSource")==0){
			bool supported=c.name!="QuadraticSourceNonquadratic"&&c.name!="QuadraticSourceIrrational"&&c.name!="QuadraticSourceMissingQuery";
			enforce((certificate.indexOf("Quadratic.guarded_observation ")>=0)==supported,c.name);
		}
		if(c.name.indexOf("QuadraticBranches")==0||c.name=="QuadraticSourceIrrational"||c.name=="QuadraticSourceMissingQuery"){
			bool symbolic=c.name!="QuadraticBranchesControl"&&c.name!="QuadraticBranchesGapReapplied"&&c.name!="QuadraticBranchesBoundaryReapplied";
			enforce((certificate.indexOf("Quadratic.guarded_symbolic ")>=0)==symbolic,c.name);
		}
		if(c.name=="FibreMarginalWindow"||c.name.indexOf("ActiveGuard")==0)
			enforce(certificate.indexOf("Binding.guard_of_true ")>=0,c.name);
		if(c.name=="OrderedMaskOpposite") enforce(certificate.indexOf("Binding.mask_closed_open_zero ")>=0,c.name);
		if(c.name.indexOf("OrderedMask")==0) enforce(certificate.indexOf("Binding.le_of_lt_true ")>=0,c.name);
		if(c.name=="FibreMarginalPartial"||c.name=="SquareChartOverlap")
			enforce(certificate.indexOf("export QSym.BindingScalar")>=0,c.name~" repeated scalar certificate");
		if(c.name.indexOf("MaskedDomain")==0){
			import std.algorithm : canFind;
			auto form=c.name["MaskedDomain".length..$];
			bool active=!["PartialPayload","Crosses","KeptEndpoint","OutsideOnly","Opaque","PartialPredicate"].canFind(form);
			enforce((certificate.indexOf("Binding.mask_guard_implication ")>=0)==active,c.name);
		}
		if(c.name.indexOf("StrictGuardPoint")==0){
			import std.algorithm : canFind;
			auto form=c.name["StrictGuardPoint".length..$];
			bool witness=!["Hidden","Masked","Tautology","NoWitness","Inverse"].canFind(form);
			enforce((certificate.indexOf("MissingPoint.guard_false_at ")>=0)==witness,c.name);
		}
		if(c.name.indexOf("PullbackMoment")==0){
			import std.algorithm : canFind;
			auto form=c.name["PullbackMoment".length..$];
			bool realChart=["Mean","SecondMoment","Quartic","QuarticSecond","Signed","Threshold","MissingMap","MissingRealMapValue"].canFind(form);
			bool pulled=!["RealPartial","OpaqueReal","Constant"].canFind(form);
			enforce((certificate.indexOf("Distribution.mass_weight_push_values ")>=0)==pulled,c.name);
			enforce((certificate.indexOf("GraphFibre.mass_weight_real_push_total ")>=0)==realChart,c.name);
		}
		if(c.name.indexOf("StrictRootHole")==0||c.name=="InvRootIntegralStrictProduct"){
			import std.algorithm : canFind;
			auto form=c.name=="InvRootIntegralStrictProduct"?"StrictProduct":c.name["StrictRootHole".length..$];
			bool safe=["Masked","Hidden","PositiveRadicand","Square","Inverse","Unknown"].canFind(form);
			enforce((certificate.indexOf("MissingPoint.affine_preimage ")>=0)==(!safe&&form!="PoleInRoot"),c.name);
			bool unary=["Reciprocal","Composite","Absolute","Power","Nested","Log","PoleInRoot","StrictProduct"].canFind(form);
			enforce((certificate.indexOf("MissingPoint.unary ")>=0)==unary,c.name);
		}
		if(c.name.indexOf("InvRootIntegral")==0){
			import std.algorithm : canFind;
			auto form=c.name["InvRootIntegral".length..$];
			bool missing=["Pole","UpperPole","Crosses","Negative","ReverseCrosses","PointPole","ThirdPole"].canFind(form);
			bool other=["Empty","Nonlinear","StrictProduct","SourceMass"].canFind(form);
			enforce((certificate.indexOf("RootInterval.mass_missing ")>=0)==missing,c.name);
			enforce((certificate.indexOf("RootInterval.exact_result ")>=0)==(!missing&&!other&&form!="Radicals"),c.name);
			enforce((certificate.indexOf("RootInterval.mass ")>=0)==(!missing&&!other),c.name);
		}
		if(c.name.indexOf("OrdinaryQuadratic")==0){
			import std.algorithm : canFind;
			auto form=c.name["OrdinaryQuadratic".length..$];
			bool band=["Window","Tail","Graph","Negative","Down","Moved","Fraction","ExcludedAtEnd","LeftFarClosed",
				"RightMovedClosed","LeftMovedOpen","FractionalWidth","DownClosed","ScaleTwo","NegativeUnitGain"].canFind(form);
			bool generic=["Both","Neither","Away","Empty"].canFind(form);
			enforce((certificate.indexOf("Quadratic.target_band_chart ")>=0)==band,c.name);
			enforce((certificate.indexOf("Quadratic.masked_chart_source ")>=0)==generic,c.name);
			if(form=="UnitMass") enforce(certificate.indexOf("GraphFibre.mass_total_graph ")>=0,c.name);
		}
		if(c.name.indexOf("WholeLine")==0||c.name=="UnboundedPuncture"||c.name=="ZeroInfiniteRow"||
			c.name=="ConstantWeightInfiniteNegative"||c.name=="MissingOutputMaskedPole"){
			bool infinite=c.name!="WholeLineFinite"&&c.name!="WholeLineHoleDensity"&&c.name!="WholeLinePlain";
			enforce((certificate.indexOf("Distribution.mass_lebesgue")>=0)==infinite,c.name);
		}
		if(c.name.indexOf("ConstantWeight")==0){
			import std.algorithm : canFind;
			auto form=c.name["ConstantWeight".length..$];
			bool unit=form=="Unit"||form=="Function";
			bool scaled=["Negative","Fraction","FractionNeg","Distribution","Partial","InfiniteNegative"].canFind(form);
			enforce((certificate.indexOf("Distribution.mass_weight_one ")>=0)==unit,c.name);
			enforce((certificate.indexOf("Distribution.mass_weight_constant ")>=0)==scaled,c.name);
		}
		if(c.name=="OrderedBindPoint"||c.name=="BindPairingDistribution")
			enforce(certificate.indexOf("Distribution.mass_weight_one ")>=0,c.name);
		if(c.name.indexOf("BindPairing")==0){
			import std.algorithm : canFind;
			auto form=c.name["BindPairing".length..$];
			bool realChart=["Affine","Square","Signed","Window","RealKernel"].canFind(form);
			bool pushed=realChart||["Natural","NaturalPartial","Function","Distribution","TwoUnknown","TestUnknown","TestSelected"].canFind(form);
			enforce((certificate.indexOf("Distribution.mass_weight_bind_values ")>=0)==pushed,c.name);
			enforce((certificate.indexOf("Distribution.GraphFibre.realBind_weight_total ")>=0)==realChart,c.name);
		}
		if(c.name=="OrderedBindTwice")
			enforce(certificate.indexOf("Distribution.GraphFibre.realBind_weight_total ")>=0,c.name);
		if(c.name.indexOf("OrderedBind")==0){
			import std.algorithm : canFind;
			auto form=c.name["OrderedBind".length..$];
			if(["Signed","Real","Point","Evaluate","Distributions","Natural","FunctionOutput","DistOutput","TypeOutput","Twice"].canFind(form))
				enforce(certificate.indexOf("Distribution.mass_bind_test ")>=0,c.name);
			if(["UnknownReal","UnknownNatural","UnknownFunction","Selected"].canFind(form))
				enforce(certificate.indexOf("Distribution.mass_bind_kernel ")>=0,c.name);
			if(["Real","Point","Distributions","UnknownReal","Selected","Twice"].canFind(form))
				enforce(certificate.indexOf("Distribution.GraphFibre.realBind_mass ")>=0,c.name);
		}
		if(c.name.indexOf("WeightPairing")==0){
			import std.algorithm : canFind;
			auto form=c.name["WeightPairing".length..$];
			if(["Polynomial","Three","Pole","Captured","Functions","Measures","Natural","Boolean","KernelSource"].canFind(form))
				enforce(certificate.indexOf("Distribution.mass_two_weights ")>=0,c.name);
			if(["BothOpaque","PartialWeights","Mixed"].canFind(form))
				enforce(certificate.indexOf("Distribution.mass_weight_pair ")>=0,c.name);
			if(form=="PartialApplied") enforce(certificate.indexOf("Distribution.weight_none_left ")>=0,c.name);
		}
		if(c.name.indexOf("BranchedFibre")==0){
			bool symbolic=c.name!="BranchedFibreMissing"&&c.name!="BranchedFibreAbsent"&&c.name!="BranchedFibreControl"&&c.name!="BranchedFibreFraction"&&
				c.name!="BranchedFibreSumWeight"&&c.name!="BranchedFibreProductWeight";
			enforce((certificate.indexOf("Quadratic.fibre_symbolic ")>=0)==symbolic,c.name);
		}
		if(c.name.indexOf("QuadraticAtom")==0){
			bool expanded=c.name!="QuadraticAtomMissingTarget"&&c.name!="QuadraticAtomIrrational"&&
				c.name!="QuadraticAtomQuartic"&&c.name!="QuadraticAtomFunction";
			enforce((certificate.indexOf("Quadratic.fibre_sample ")>=0)==expanded,c.name);
		}
		if(c.name.indexOf("FibreMarginal")==0){
			import std.string:count;
			bool supported=c.name!="FibreMarginalConstant"&&c.name!="FibreMarginalQuartic"&&c.name!="FibreMarginalMissing";
			enforce((certificate.indexOf("Quadratic.masked_marginal ")>=0)==supported,c.name);
			if(supported) enforce(certificate.count("theorem zero ")==1,c.name~" repeated source identity");
		}
		if(c.name.indexOf("RepeatedSheet")==0){
			bool duplicate=c.name!="RepeatedSheetSum"&&c.name!="RepeatedSheetDifferentHole";
			enforce((certificate.indexOf("SameSheets.duplicate ")>=0)==duplicate,c.name);
			if(c.name=="RepeatedSheetPrefix") enforce(certificate.indexOf("SameSheets.between ")>=0,c.name);
		}
		if(c.name.indexOf("SheetDensity")==0){
			bool supported=c.name!="SheetDensityGuardHole"&&c.name!="SheetDensityAsymmetric"&&
				c.name!="SheetDensityDifferentCentres"&&c.name!="SheetDensityDifferentInputs";
			enforce((certificate.indexOf("RootSheet.density ")>=0)==supported,c.name);
		}
		if(c.name.indexOf("QuadraticChart")==0){
			bool supported=c.name!="QuadraticChartQuartic"&&c.name!="QuadraticChartPole"&&
				c.name!="QuadraticChartCubic"&&c.name!="QuadraticChartSymbolic";
			enforce((certificate.indexOf("Coordinates.Quadratic.image ")>=0)==supported,c.name);
		}
		if(c.name=="QuadraticSheetDomain"||c.name=="QuadraticSheetThree")
			enforce(certificate.indexOf("(Value.refines_refl _)).symm")>=0,c.name);
		if(c.name=="NormalizedMomentFirst"||c.name=="NormalizedMomentSecond"||c.name=="NormalizedMomentRight"||
				c.name=="NormalizedMomentBetween"||c.name=="NormalizedMomentSparse"||c.name=="NormalizedMomentLifted"||
				c.name=="NormalizedMomentPartialRate"||c.name=="NormalizedMomentStride"||
				c.name=="WeightedMomentNormalizedShift"||c.name=="ExactMomentNormalizedShift")
			enforce(certificate.indexOf("GeometricMoments.Newton.normalized_fraction")>=0,c.name);
		if(c.name=="GroupedMomentFallingFourth"||c.name=="GroupedMomentBuriedLeft"||
				c.name=="GroupedMomentBuriedRight"||c.name=="GroupedMomentExactMixed"||
				c.name=="GroupedMomentPartialRatio"||c.name=="GroupedMomentLifted"||c.name=="GroupedMomentScaled")
			enforce(certificate.indexOf("GeometricMoments.Newton.row_fraction")>=0,c.name);
		if(c.name.indexOf("CombinedMoment")==0){
			bool supported=c.name!="CombinedMomentMixedRates"&&c.name!="CombinedMomentPartialProbe";
			enforce((certificate.indexOf("GeometricMoments.Newton.PowerRow.add")>=0)==supported,c.name);
			if(c.name=="CombinedMomentCancel"||c.name=="CombinedMomentConstant"||
					c.name=="CombinedMomentUnboundedZero"||c.name=="CombinedMomentCapturedZero")
				enforce(certificate.indexOf("PowerRow.constant_rows")>=0,c.name);
		}
		if(c.name=="NewtonMomentSquare"){
			enforce(certificate.indexOf("GeometricMoments.Newton.series_fraction")>=0,c.name);
			enforce(certificate.indexOf("namespace QSym.BindingScalar")<0,c.name~" redundant scalar proof");
		}
		if(c.name=="UnweightedSeriesReal"||c.name=="UnweightedSeriesUnitLoop"||c.name=="UnweightedSeriesDelayed")
			enforce(certificate.indexOf("GeometricMoments.Newton.plain_nonzero")>=0,c.name);
		if(c.name=="UnweightedSeriesNatural"||c.name=="UnweightedSeriesInteger"||c.name=="UnweightedSeriesRational")
			enforce(certificate.indexOf("GeometricMoments.ExactTest.sum_nonzero")>=0,c.name);
		if(c.name=="UnweightedSeriesZeroMissing"||c.name=="UnweightedSeriesMissingProbe")
			enforce(certificate.indexOf("GeometricMoments.Newton.constant_factor")>=0,c.name);
		if(c.name=="ExactMomentNatural"||c.name=="ExactMomentShiftStride"||c.name=="ExactMomentShiftSquare"||c.name=="ExactMomentRational")
			enforce(certificate.indexOf("GeometricMoments.ExactTest")>=0,c.name);
		if(c.name=="NewtonMomentSquare"||c.name=="NewtonMomentCubic"||c.name=="NewtonMomentAffine"||c.name=="NewtonMomentLifted")
			enforce(certificate.indexOf("GeometricMoments.Newton.series")>=0,c.name);
		if(c.name=="WeightedMomentLeft"||c.name=="WeightedMomentPolynomial")
			enforce(certificate.indexOf("SummationLinearity.factor_present")>=0,c.name);
		if(c.name=="GeometricFirstReal"||c.name=="GeometricFirstNaturalShift"||c.name=="GeometricFirstCastRow")
			enforce(certificate.indexOf("SummationLinearity.first_geometric")>=0,c.name);
		if(c.name=="ComplementSeriesClosedForm"||c.name=="ComplementSeriesNaturalShift"||c.name=="ComplementSeriesLifted")
			enforce(certificate.indexOf("SummationLinearity.normalized_geometric")>=0,c.name);
		if(c.name=="ScaledSeriesReal"||c.name=="ScaledSeriesRational"||c.name=="ScaledSeriesComplex"||c.name=="ScaledSeriesCastFactor")
			enforce(certificate.indexOf("SummationLinearity.factor_geometric")>=0,c.name);
		if(c.name=="ScaledSeriesCastPower") enforce(certificate.indexOf("SummationLinearity.geometricQR_literals ")>=0,c.name);
		if(c.name=="ParameterShiftProbe"||c.name=="ParameterShiftStride"||c.name=="ParameterShiftNegativeRatio"||c.name=="ParameterShiftPartialStart")
			enforce(certificate.indexOf("CountableObservation.nat_shift_parameter ")>=0,c.name);
		if(c.name=="NormalizedRetryMass"||c.name=="NormalizedRetryRoundFunction"||c.name=="NormalizedRetryReverseBoth"||c.name=="WeightedRetryNormalized")
			enforce(certificate.indexOf("CountableObservation.fixed_normalized ")>=0,c.name);
		if(c.name=="WeightedRetryRaw"||c.name=="WeightedRetryPartialPoint")
			enforce(certificate.indexOf("fixed_weighted_emission ")>=0,c.name);
		if(c.name=="WeightedRetryScaleDomain"||c.name=="WeightedRetrySumDomain")
			enforce(certificate.indexOf("Binding.defined_binary_constructor ")>=0,c.name);
		if(c.name=="RetryEmissionSquare"||c.name=="RetryEmissionProduct"||c.name=="RetryEmissionPartialMask")
			enforce(certificate.indexOf("admissible_scale_lower ")>=0,c.name);
		if(c.name=="RetryProbeTwoAtoms"||c.name=="RetryProbeSignedRound"||c.name=="RetryProbePartialProbe"||c.name=="RetryProbeRealBoundRound")
			enforce(certificate.indexOf("CountableObservation.retry_parameter ")>=0,c.name);
		if(c.name=="RetryDensityPoint"||c.name=="RetryDensityTwoAtoms"||c.name=="RetryDensityZeroCharge")
			enforce(certificate.indexOf("density_retry_parameter ")>=0,c.name);
		if(c.name=="RetryMassClosedForm"||c.name=="RetryMassPartialPoint"||c.name=="RetryMassDistributionPoint")
			enforce(certificate.indexOf("mass_retry_parameter_dirac ")>=0,c.name);
		if(c.name=="SymbolicRetryDefined"||c.name=="SymbolicRetryPartialRate"||c.name=="SymbolicRetryNegative")
			enforce(certificate.indexOf("fixed_scaled_parameter ")>=0,c.name);
		if(c.name.indexOf("RestrictedCall")==0) enforce(certificate.indexOf("Pointwise.restricted ")>=0,c.name);
		if(c.name.indexOf("PointwiseFix")==0){
			bool scalar=c.name=="PointwiseFixDistributionState"||c.name=="PointwiseFixDistributionStateOutside";
			enforce(certificate.indexOf(scalar?"Recursion.fixed_pointwise_first ":"Distribution.Atomic.functionValue_local_source ")>=0,c.name);
		}
		if(c.name=="KernelRetractPairLanding"||c.name=="KernelRetractPairSilent")
			enforce(certificate.indexOf("Distribution.Atomic.retract_checked ")>=0&&certificate.indexOf("Tensor.first_pair ")>=0,c.name);
		if(c.name=="KernelRetractAbsLanding"||c.name=="KernelRetractAbsSilent"||c.name=="KernelRetractClampSigned"||c.name=="KernelRetractDensity")
			enforce(certificate.indexOf("Distribution.Atomic.retract_checked ")>=0,c.name~" checked idempotence");
		if(c.name=="KernelRetractSquareControl"||c.name=="KernelRetractNegativeControl")
			enforce(certificate.indexOf("Distribution.Atomic.retract_checked ")<0,c.name);
		if(c.name=="KernelCycleTwo"||c.name=="KernelCycleThree"||c.name=="KernelCyclePrefix")
			enforce(certificate.indexOf("Distribution.Atomic.reduce_forward_cycle ")>=0,c.name~" closed forwarding cycle");
		if(c.name=="KernelCycleMissing"||c.name=="KernelCycleExit"||c.name=="KernelCycleGrowth")
			enforce(certificate.indexOf("Distribution.Atomic.reduce_forward_cycle ")<0,c.name);
		if(c.name=="KernelDownBillion"||c.name=="KernelDownCaptured"||c.name=="KernelDownDiffuseHole"||
				c.name=="KernelPathCountdown"||c.name=="KernelPathStrideMissing"||c.name=="KernelPathBudget"||c.name=="KernelPathDiffuseHole")
			enforce(certificate.indexOf("Distribution.Atomic.reduce_descending_equality ")>=0,c.name~" descending counter");
		if(c.name=="KernelPathTestMissing"||c.name=="KernelPathSquareLater"||c.name=="KernelPathBool")
			enforce(certificate.indexOf("Distribution.Atomic.reduce_forward_at ")>=0,c.name~" finite source path");
		if(c.name=="KernelPathUnknown")
			enforce(certificate.indexOf("Distribution.Atomic.functionValue")>=0&&certificate.indexOf("Distribution.Atomic.reduce_forward_at ")<0&&text.indexOf("μ(")>=0,c.name);
		if(c.name=="KernelResetReturn"||c.name=="KernelResetCapturedGuard"||c.name=="KernelResetGuardMissing"||
				c.name=="KernelResetRealHole"||c.name=="KernelResetDistState")
			enforce(certificate.indexOf("Distribution.Atomic.reduce_forward_retract ")>=0,c.name~" idempotent transition");
		if(c.name=="KernelEqualUnit"||c.name=="KernelEqualHigher"||c.name=="KernelEqualHoleMiss"||
				c.name=="KernelPointOdd"||c.name=="KernelHitSkips"||c.name=="KernelPointPuncture"||
				c.name=="KernelHoleStride"||c.name=="KernelPointHoleOdd"||c.name=="KernelHitBefore"||
				c.name=="KernelHitBillion"||c.name=="KernelReturnHere"||c.name=="KernelForwardHole")
			enforce(certificate.indexOf("Distribution.Atomic.reduce_forward_equality ")>=0,c.name~" counter equality");
		if(c.name=="KernelPointMissingVisited")
			enforce(certificate.indexOf("Distribution.Atomic.reduce_forward_point_hole ")>=0,c.name~" missing guard at the reachable point");
		if(c.name=="KernelEqualDependency")
			enforce(certificate.indexOf("Distribution.Atomic.reduce_forward_equality ")<0&&text.indexOf("μ(")>=0,c.name);
		if(c.name=="KernelCrossOver"||c.name=="KernelCrossInclusive"||c.name=="KernelCrossCapturedLeaf"||c.name=="KernelThresholdStride")
			enforce(certificate.indexOf("Distribution.Atomic.reduce_forward_stride_comparison ")>=0,c.name~" first strided return");
		if(c.name=="KernelThresholdInclusive"||c.name=="KernelThresholdHigher"||c.name=="KernelHitTailBelow"||
				c.name=="KernelHitCaptured"||c.name=="KernelReturnSigned"||c.name=="KernelReturnPuncture")
			enforce(certificate.indexOf("Distribution.Atomic.reduce_forward_comparison ")>=0,c.name~" counter comparison");
		if(c.name=="KernelReturnPastTest")
			enforce(certificate.indexOf("Distribution.Atomic.reduce_forward_return ")>=0,c.name~" return domain");
		if(c.name=="KernelReturnUnknown") enforce(certificate.indexOf("Distribution.Atomic.functionValue")>=0&&text.indexOf("μ(")>=0,c.name);
		if(c.name=="KernelHoleUnbounded"||c.name=="KernelBoundedHigherCap"||c.name=="KernelBoundedChoice"||c.name=="KernelBoundedOr")
			enforce(certificate.indexOf("Distribution.Atomic.reduce_forward_bounded ")>=0,c.name~" bounded progress");
		if(c.name=="KernelBoundedUnknownOr"||c.name=="KernelBoundedDepends"||c.name=="KernelBoundedSkipHole")
			enforce(certificate.indexOf("Distribution.Atomic.reduce_forward_bounded ")<0,c.name);
		if(c.name=="KernelForwardAdd"||c.name=="KernelForwardBranch"||c.name=="KernelForwardCosine")
			enforce(certificate.indexOf("Distribution.Atomic.reduce_forward_total ")>=0,c.name~" transition domain certificate");
		if(c.name=="KernelHolePairBelow"||c.name=="KernelHoleMissing"||c.name=="KernelHoleCapturedBelow")
			enforce(certificate.indexOf("Distribution.Atomic.reduce_forward_last_failure ")>=0,c.name~" last failure certificate");
		if(c.name=="KernelForwardUnknown"||c.name=="KernelHoleUnknown")
			enforce(certificate.indexOf("Distribution.Atomic.functionValue")>=0&&text.indexOf("μ(")>=0,c.name~" partial transition");
		if(c.name=="KernelWalkMass"||c.name=="KernelWalkMean"||c.name=="KernelWalkZeroRate"||c.name=="KernelWalkSource")
			enforce(certificate.indexOf("Distribution.Atomic.reduce_function_shift ")>=0,c.name~" kernel transport certificate");
		if(c.name.indexOf("KernelFix")==0) enforce(certificate.indexOf("Distribution.Atomic.functionValue_local_source ")>=0,c.name);
		if(c.name=="FlatFixedDistFunction"||c.name=="RecursiveDistributionState"||c.name=="DiscountFibreCaptured"){
			enforce((certificate.indexOf("Recursion.program_unfold ")>=0)==(c.name=="RecursiveDistributionState"),c.name);
			enforce((certificate.indexOf("theorem body")>=0)==(c.name!="DiscountFibreCaptured"),c.name);
		}
		if(c.name=="FlatFixedDistFunction"||c.name=="FlatFixedDistribution")
			enforce((certificate.indexOf("Distribution.Atomic.functionValue_local_source ")>=0)==(c.name=="FlatFixedDistFunction"),c.name);
		if(c.name.indexOf("ConditionalFix")==0){
			bool guarded=c.name.indexOf("ConditionalFixGuarded")==0;
			bool completed=c.name=="ConditionalFixShift"||c.name=="ConditionalFixFunctionOutcome"||c.name=="ConditionalFixDistributionOutcome";
			auto lemma=completed?"functionValue_local_source":guarded?"fixed_guard_rule":"fixed_conditional_rule";
			enforce(certificate.indexOf("Distribution.Atomic."~lemma~" ")>=0,c.name);
		}
		if(c.name.indexOf("AtomicRetry")==0) enforce(certificate.indexOf("Distribution.Atomic.fixed_retry")>=0,c.name);
		if(c.name=="AtomicRetryMass"||c.name=="AtomicRetryDensity")
			enforce(certificate.indexOf(c.name=="AtomicRetryMass"?"Atomic.mass_retry":"Atomic.density_retry")>=0,c.name);
		if(c.name.indexOf("DensityHole")==0){
			bool witness=c.name!="DensityHoleDirac"&&c.name!="DensityHoleAbstract"&&c.name!="DensityHoleUnknown"&&c.name!="DensityHoleMasked";
			enforce((certificate.indexOf("MissingPoint.InDensity.mass ")>=0)==witness,c.name);
		}
		if(c.name.indexOf("MissingQuadratic")==0){
			bool witness=c.name!="MissingQuadraticInactive"&&c.name!="MissingQuadraticOutside"&&
				c.name!="MissingQuadraticHoleHidden"&&c.name!="MissingQuadraticSafe";
			enforce((certificate.indexOf("MissingPoint.InDensity.mass ")>=0)==witness,c.name);
		}
		if(c.name.indexOf("DirectedRange")==0){
			bool changed=c.name!="DirectedRangePole"&&c.name!="DirectedRangeGap"&&c.name!="DirectedRangeTouch";
			bool integrated=certificate.indexOf("Grid.Directed.interval ")>=0||certificate.indexOf("Grid.VariationChange.interval ")>=0;
			enforce(integrated==changed,c.name);
		}
		if(c.name.indexOf("Variation")==0){
			bool changed=c.name!="VariationJump";
			enforce((certificate.indexOf("Grid.VariationChange.interval ")>=0)==changed,c.name);
		}
		if(c.name.indexOf("ScalarParameterDomain")==0){
			bool unary=c.name=="ScalarParameterDomainSine"||c.name=="ScalarParameterDomainComposite"||c.name=="ScalarParameterDomainCast";
			if(unary) enforce(certificate.indexOf("Binding.defined_total_function1 ")>=0,c.name);
			if(c.name=="ScalarParameterDomainInteger") enforce(certificate.indexOf("Binding.defined_total_function2 ")>=0,c.name);
			if(c.name=="ScalarParameterDomainInverse") enforce(certificate.indexOf("Binding.defined_reciprocal ")>=0,c.name);
			if(c.name=="ScalarParameterDomainSquareRoot"||c.name=="ScalarParameterDomainMask")
				enforce(certificate.indexOf("Binding.defined_total_function")<0&&text.indexOf("defined(")>=0,c.name);
		}
		if(c.name.indexOf("ConditionalChart")==0){
			if(c.name=="ConditionalChartInterval"||c.name=="ConditionalChartAffine"||c.name=="ConditionalChartDensity"){
				enforce(certificate.indexOf("Binding.conditional_map ")>=0,c.name);
				enforce(text.indexOf("∫")<0&&text.indexOf("λ[")<0,c.name);
			}
			if(c.name=="ConditionalChartMissingYes") enforce(certificate.indexOf("Binding.conditional_none_left ")>=0,c.name);
			if(c.name=="ConditionalChartMissingYes") enforce(certificate.indexOf("Binding.guard_map_strict ")>=0,c.name);
		}
		if(c.name=="SymbolicIntervalTwoBinders"||c.name=="BareCompletedEmptyBranch"){
			import std.string:splitLines;
			foreach(line;certificate.splitLines) if(line.indexOf("abbrev c")==0){
				auto ctx=line[7..$]; ctx=ctx[0..ctx.indexOf(" ")];
				enforce(certificate.indexOf("Binding.Expr "~ctx~" ")>=0||certificate.indexOf(" :: "~ctx~"\n")>=0,
					c.name~" unreferenced binding context "~ctx);
			}
		}
		if(c.name.indexOf("PowerEndpoints")==0){
			if(c.name=="PowerEndpointsSymbolic"||c.name=="PowerEndpointsDoubleReverse"||c.name=="PowerEndpointsNested")
				enforce(certificate.indexOf("Grid.Directed.constRpow ")>=0,c.name~" exponent orientation");
			if(c.name=="PowerEndpointsNonmonotone"||c.name=="PowerEndpointsDomain")
				enforce(certificate.indexOf("Grid.Directed.constRpow ")<0,c.name~" uncertified exponent or base");
		}
		if(c.name.indexOf("RealPowerCoordinate")==0){
			if(c.name=="RealPowerCoordinateBoth"||c.name=="RealPowerCoordinateStationary")
				enforce(certificate.indexOf("Grid.Slope.rpow ")>=0,c.name~" positive-base chain rule");
			if(c.name=="RealPowerCoordinatePartial") enforce(certificate.indexOf("Grid.UniformSlope.rpow ")>=0,c.name);
			if(c.name=="RealPowerCoordinateNonpositive"||c.name=="RealPowerCoordinateTouches"||c.name=="RealPowerCoordinatePole")
				enforce(certificate.indexOf("Grid.Slope.rpow ")<0,c.name~" uncertified base");
		}
		if(c.name=="MixedAxisCrossing"||c.name=="MixedAxisReversed"||c.name=="MixedAxisScale"||c.name=="MixedAxisBaseTwoLeft")
			enforce(certificate.indexOf("Grid.VariationChange.wholeEndpoints ")>=0&&certificate.indexOf(" (.inner ")>=0&&certificate.indexOf(" (.direct ")>=0,c.name);
		if(c.name=="MixedAxisUnbounded"||c.name=="MixedAxisHole"||c.name=="MixedAxisPeriodic")
			enforce(certificate.indexOf("Grid.VariationChange.wholeEndpoints ")<0,c.name);
		if(c.name=="AlgebraicTailEven"||c.name=="AlgebraicTailOddNegative"||c.name=="AlgebraicTailRight")
			enforce(certificate.indexOf("Limit.Escapes.pow ")>=0,c.name);
		if(c.name=="AlgebraicTailProductPN"||c.name=="AlgebraicTailProductNP"||c.name=="AlgebraicTailProductNN")
			enforce(certificate.indexOf("Limit.Escapes.mulBoth ")>=0,c.name);
		if(c.name=="AlgebraicTailExpNegativeProduct")
			enforce(certificate.indexOf("Limit.Escapes.expZero ")>=0&&certificate.indexOf("Limit.Escapes.mulBoth ")>=0,c.name);
		if(c.name=="CapturedLimitPartial"||c.name=="CapturedLimitParameter"||c.name=="CapturedLimitApplication"||c.name=="CapturedLimitReversed")
			enforce(certificate.indexOf("Limit.Exact.conditionalBound ")>=0&&certificate.indexOf("Limit.Escapes.compareBound ")>=0,c.name);
		if(c.name=="CapturedLimitAxis"||c.name=="CapturedLimitAxisBelow")
			enforce(certificate.indexOf("Limit.Exact.conditionalBound ")>=0,c.name);
		if(c.name=="CapturedLimitDivergent") enforce(certificate.indexOf("Limit.Exact.conditionalBound ")<0,c.name);
		if(c.name=="TailComparisonUpper"||c.name=="TailComparisonLower"||c.name=="TailComparisonOpen"||c.name=="TailComparisonCubicAxis")
			enforce(certificate.indexOf("Limit.Escapes.compareAtEnd ")>=0,c.name);
		if(c.name=="TailComparisonOpposed"||c.name=="TailComparisonMissing"||c.name=="TailComparisonOscillatory")
			enforce(certificate.indexOf("Limit.Escapes.compareAtEnd ")<0,c.name);
		if(c.name=="PrimitiveEndWhole"||c.name=="PrimitiveEndScale")
			enforce(certificate.indexOf("Grid.VariationChange.wholeOfLimits ")>=0,c.name);
		if(c.name=="PrimitiveEndSymbolic"||c.name=="PrimitiveEndGuardScale")
			enforce(certificate.indexOf("Grid.VariationChange.rayOfLimit ")>=0,c.name);
		if(c.name=="PrimitiveEndGrowing"||c.name=="PrimitiveEndPole")
			enforce(certificate.indexOf("Grid.VariationChange.wholeOfLimits ")<0,c.name);
		if(c.name=="PowerTailDecayBelow"||c.name=="PowerTailSymbolic"||c.name=="PowerTailNested")
			enforce(certificate.indexOf("Limit.Escapes.constRpowZero ")>=0,c.name);
		if(c.name=="PowerTailArc"||c.name=="PowerTailNested")
			enforce(certificate.indexOf("Limit.Escapes.constRpowInf ")>=0,c.name);
		if(c.name=="PowerTailOscillatory"||c.name=="PowerTailNonpositive")
			enforce(certificate.indexOf("Limit.Escapes.constRpow")<0,c.name);
		if(c.name=="PowerEndpointsNonmonotone"||c.name=="PowerTurnSymbolic"||c.name=="PowerTurnRay"||c.name=="PowerTurnFraction")
			enforce(certificate.indexOf("Grid.VariationChange.constRpowEvenPower ")>=0,c.name);
		if(c.name=="PowerTurnHole"||c.name=="PowerTurnZeroBase")
			enforce(certificate.indexOf("Grid.VariationChange.constRpowEvenPower ")<0,c.name);
		if(c.name=="RootImagePartial"||c.name=="RestrictedImageHigher"||c.name=="RestrictedImagePartial"||c.name=="RestrictedImageRoot")
			enforce(certificate.indexOf("Grid.restrictedSymbolicImageJump ")>=0,c.name);
		if(c.name=="RestrictedImagePole")
			enforce(certificate.indexOf("Grid.restrictedSymbolicImageJump ")<0,c.name);
		if(c.name=="ImageGapGaussian"||c.name=="ImageGapArc"||c.name=="ImageGapTwoJumps")
			enforce(certificate.indexOf("Grid.symbolicImageJump ")>=0,c.name);
		if(c.name=="ImageGapBadTrace")
			enforce(certificate.indexOf("Grid.symbolicImageJump ")<0,c.name);
		if(c.name=="ErrorChartCorner"||c.name=="ErrorChartJumpDensity")
			enforce(certificate.indexOf("Grid.ScalarChange.erf ")>=0,c.name);
		if(c.name=="ErrorChartComplementMass"||c.name=="ErrorChartJumpAway")
			enforce(certificate.indexOf("Grid.ScalarChange.erfc ")>=0,c.name);
		if(c.name=="ErrorChartSymbolic"||c.name=="ErrorChartBothReverse")
			enforce(certificate.indexOf("Grid.Directed.erf")>=0,c.name);
		if(c.name.indexOf("ErrorCoordinate")==0){
			if(c.name=="ErrorCoordinateMeasure"||c.name=="ErrorCoordinateWhole")
				enforce(certificate.indexOf("Grid.Slope.erf ")>=0,c.name~" error function chain rule");
			if(c.name=="ErrorCoordinateComplement"||c.name=="ErrorCoordinateUniform")
				enforce(certificate.indexOf("Grid.Slope.erfc ")>=0,c.name~" complementary chain rule");
			if(c.name=="ErrorCoordinateSingularity") enforce(certificate.indexOf("Grid.Slope.erf ")<0,c.name~" missing input");
		}
		if(c.name.indexOf("UniformSlope")==0){
			bool split=c.name!="UniformSlopeZero"&&c.name!="UniformSlopeFinite"&&c.name!="UniformSlopeAxisHole"&&
				c.name!="UniformSlopeLogHole"&&c.name!="UniformSlopeUnknownFunction"&&c.name!="UniformSlopeEverywhereMissing";
			enforce((certificate.indexOf("Grid.UniformSlope.parameter ")>=0)==split,c.name);
			if(c.name=="UniformSlopePart") enforce(certificate.indexOf("Grid.UniformSlope.restricted ")>=0,c.name);
			if(c.name=="UniformSlopeZero") enforce(certificate.indexOf("MissingOutput.density ")>=0,c.name);
		}
		if(c.name.indexOf("MissingOutput")==0){
			bool witnessed=c.expected=="undefined(ℝ)"&&c.name!="MissingOutputMaskedPole";
			enforce((certificate.indexOf("GraphFibre.MissingOutput.")>=0)==witnessed,c.name);
			if(c.name=="MissingOutputWeighted"||c.name=="MissingOutputInverseZero")
				enforce(certificate.indexOf("MissingOutput.weight ")>=0,c.name);
			if(c.name=="MissingOutputZeroGuard"||c.name=="MissingOutputOutside")
				enforce(certificate.indexOf("MissingPoint.quadratic ")>=0,c.name);
		}
		if(c.name.indexOf("IversonParameter")==0){
			bool reciprocal=c.name=="IversonParameterGuardedInverse"||c.name=="IversonParameterInverseMass";
			bool masked=c.name=="IversonParameterBoolean"||c.name=="IversonParameterCompare"||c.name=="IversonParameterWeak"||
				c.name=="IversonParameterAnd"||c.name=="IversonParameterOr"||c.name=="IversonParameterNegated"||
				c.name=="IversonParameterMasked"||c.name=="IversonParameterBooleanMass";
			enforce((certificate.indexOf("Value.defined_guarded_inv ")>=0)==reciprocal,c.name);
			enforce((certificate.indexOf("Value.defined_mask_total ")>=0)==masked,c.name);
			if(c.name=="IversonParameterAnd") enforce(certificate.indexOf("Value.defined_and_total ")>=0,c.name);
			if(c.name=="IversonParameterOr") enforce(certificate.indexOf("Value.defined_or_total ")>=0,c.name);
		}
		if(c.name.indexOf("ScalarBinder")==0){
			import std.string:count;
			bool nested=c.name=="ScalarBinderMixed"||c.name=="ScalarBinderSameType";
			bool direct=c.name=="ScalarBinderHigherOrder"||c.name=="ScalarBinderPartial"||c.name=="ScalarBinderSpecialized";
			enforce(certificate.count(".lamOpened ")==(nested?2:direct?0:1),c.name);
			enforce(s.inspectType(a,text)==c.type,c.name~" parameter type after printing");
		}
		if(c.name.indexOf("CoordinateParameter")==0){
			bool directed=c.name=="CoordinateParameterIntegral"||c.name=="CoordinateParameterIncreasing"||
				c.name=="CoordinateParameterDecreasing"||c.name=="CoordinateParameterConstantMass";
			bool partial=c.name=="CoordinateParameterSingular"||c.name=="CoordinateParameterMissing"||c.name=="CoordinateParameterLookup";
			enforce((certificate.indexOf("Grid.Slope.parameter ")>=0)==(!directed&&!partial),c.name);
			enforce((certificate.indexOf("Grid.Directed.parameter ")>=0)==directed,c.name);
			if(c.name=="CoordinateParameterBound") enforce(certificate.indexOf(".lamOpened ")>=0,c.name);
			if(c.name=="CoordinateParameterLookup"||c.name=="CoordinateParameterSingular")
				enforce(certificate.indexOf("Grid.UniformSlope.length ")>=0,c.name);
		}
		if(c.name.indexOf("IntervalFactor")==0){
			bool factored=c.name=="IntervalFactorSigned"||c.name=="IntervalFactorPositive"||c.name=="IntervalFactorSymbolic"||
				c.name=="IntervalFactorConstantRight"||c.name=="IntervalFactorSignedSine"||c.name=="IntervalFactorHigherOrder"||
				c.name=="IntervalFactorSum"||c.name=="IntervalFactorTwoCoefficients"||c.name=="IntervalFactorInsideSum"||
				c.name=="IntervalFactorCauchySine"||c.name=="IntervalFactorBounds"||c.name=="IntervalFactorZeroAreaPartial";
			bool left=certificate.indexOf("StepSource.IntervalTerms.factor ")>=0,right=certificate.indexOf("StepSource.IntervalTerms.factorRight ")>=0;
			enforce((left||right)==factored,c.name);
			if(c.name=="IntervalFactorTwoCoefficients") enforce(left&&right,c.name);
			if(c.name=="IntervalFactorOpaque"||c.name=="IntervalFactorImproper") enforce(text.indexOf("∫")>=0,c.name);
			if(c.name=="IntervalFactorSingular") enforce(certificate.indexOf("MissingPoint.guard_false_at ")>=0,c.name);
		}
		if(c.name.indexOf("TrigIntegral")==0){
			bool residual=c.name=="TrigIntegralMissing"||c.name=="TrigIntegralNonlinear"||c.name=="TrigIntegralHalfLine";
			bool parameters=c.name=="TrigIntegralUnknownFrequency";
			enforce((certificate.indexOf("StepSource.HasPrimitive.parameters ")>=0)==parameters,c.name);
			enforce((certificate.indexOf("StepSource.HasPrimitive.interval ")>=0)==(!residual&&!parameters&&c.name!="TrigIntegralBounds"),c.name);
			enforce((text.indexOf("∫")>=0)==residual,c.name);
		}
		if(c.name.indexOf("TrigParameter")==0){
			bool residual=c.name=="TrigParameterQuadratic"||c.name=="TrigParameterRay";
			bool constantCase=c.name=="TrigParameterZero"||c.name=="TrigParameterUndefined"||c.name=="TrigParameterUndefinedShift"||
				c.name=="TrigParameterClosedSingleton"||c.name=="TrigParameterOpenSingleton";
			enforce((certificate.indexOf("StepSource.HasPrimitive.parameters ")>=0)==(!residual&&!constantCase),c.name);
			enforce((text.indexOf("∫")>=0)==residual,c.name);
		}
		if(c.name.indexOf("RepeatedIverson")==0){
			bool repeated=c.name!="RepeatedIversonDistinct"&&c.name!="RepeatedIversonDifferentOrder"&&
				c.name!="RepeatedIversonMissing"&&c.name!="RepeatedIversonHidden";
			enforce((certificate.indexOf("Value.UnderMask.sound ")>=0)==repeated,c.name);
			if(c.name=="RepeatedIversonThreeGuards") enforce(certificate.indexOf("Value.UnderMask.nested ")>=0,c.name);
		}
		if(c.name.indexOf("CombinedMass")==0){
			bool combined=c.name=="CombinedMassJump"||c.name=="CombinedMassJumpPeriod"||c.name=="CombinedMassZero"||
				c.name=="CombinedMassThree"||c.name=="CombinedMassFour"||c.name=="CombinedMassSignedInterval";
			enforce((certificate.indexOf("DensityProgram.presentation_extractedWeight ")>=0)==combined,c.name);
		}
		if(c.name.indexOf("CoordinatePuncture")==0){
			bool smooth=c.name!="CoordinatePuncturePointDensity"&&c.name!="CoordinatePunctureJumpHit"&&
				c.name!="CoordinatePunctureJumpExcluded"&&c.name!="CoordinatePunctureHiddenPole";
			enforce((certificate.indexOf("SmoothSource.excluded_mass ")>=0)==smooth,c.name);
			if(smooth) enforce(text.indexOf("∫")<0,c.name);
		}
		if(c.name.indexOf("CoordinateWeight")==0){
			bool scaled=c.name!="CoordinateWeightInfinite"&&c.name!="CoordinateWeightZero";
			enforce((certificate.indexOf("Grid.scale_masked_mass ")>=0)==scaled,c.name);
			if(scaled) enforce(text.indexOf("∫")<0,c.name);
		}
		if(c.name.indexOf("CoordinateInterval")==0||c.name=="CauchyWindowAtan"||c.name=="CauchyWindowAtanScaled"){
			bool directed=c.name!="CoordinateIntervalTurning"&&c.name!="CoordinateIntervalOpposite"&&c.name!="CoordinateIntervalJump";
			enforce((certificate.indexOf("Grid.Directed.interval ")>=0)==directed,c.name);
		}else if(c.name.indexOf("CauchyRay")==0){
			bool integrated=c.name!="CauchyRayMissing"&&c.name!="CauchyRayPole";
			auto law=c.name=="CauchyRayUpperZero"||c.name=="CauchyRayScaledAtan"?"Grid.Directed.ray ":"Distribution.StepSource.cauchyRay ";
			enforce((certificate.indexOf(law)>=0)==integrated,c.name);
		}else if(c.name.indexOf("CauchyWindow")==0||c.name=="QuotientPoleQuadratic"){
			bool integrated=c.name!="CauchyWindowReverse"&&c.name!="CauchyWindowSingleton"&&c.name!="CauchyWindowZeroMask"&&
				c.name!="CauchyWindowMissing"&&c.name!="CauchyWindowPole";
			enforce((certificate.indexOf("IntervalTerms.cauchy")>=0)==integrated,c.name);
		}else if(c.name=="CauchyScaledAtan"||c.name=="CauchyAtanWhole"){
			enforce(certificate.indexOf("Grid.Directed.whole ")>=0,c.name);
		}else if(c.name.indexOf("CauchyScale")==0&&c.name!="CauchyScaledAxis"){
			bool scaled=c.name!="CauchyScalePole"&&c.name!="CauchyScaleZero";
			enforce((certificate.indexOf("StepSource.cauchy_scaled_mass ")>=0)==scaled,c.name);
		}else if(c.name.indexOf("Cauchy")==0){
			bool finite=c.name!="CauchyPole"&&c.name!="CauchyTouch"&&c.name!="CauchyQuartic"&&c.name!="CauchyAffine"&&c.name!="CauchyMeasure";
			enforce((certificate.indexOf("StepSource.cauchy_mass ")>=0)==finite,c.name);
		}
		if(c.name.indexOf("Turning")==0){
			bool whole=certificate.indexOf("Grid.VariationChange.whole ")>=0,half=certificate.indexOf("Grid.VariationChange.ray ")>=0;
			enforce(whole==(c.name.indexOf("TurningWhole")==0)&&half==(c.name.indexOf("TurningRay")==0),c.name);
			if(whole||half) enforce(text.indexOf("∫")<0&&text.indexOf("lim[")<0,c.name);
		}
		if(c.name.indexOf("TanhCoordinate")==0&&c.name!="TanhCoordinateRemovable"&&c.name!="TanhCoordinateHole"&&
			c.name!="TanhCoordinateUnsupported"&&c.name!="TanhCoordinatePole")
			enforce(certificate.indexOf("ScalarChange.tanh")>=0,c.name);
		if(c.name.indexOf("Atan")==0)
			enforce(certificate.indexOf("ScalarChange.arctan")>=0&&text.indexOf("λ[atan(")<0,c.name);
		if(c.name.indexOf("ObservedGuard")==0)
			enforce((certificate.indexOf("Binding.map_guard_of_strict ")>=0)==(c.name!="ObservedGuardMasked"),c.name);
		if(c.name.indexOf("AffineCycle")==0){
			enforce(certificate.indexOf("Distribution.Atomic.dirac_reflection ")>=0&&text.indexOf("μ")<0,c.name);
			if(c.name=="AffineCyclePartial") enforce(text.indexOf("h(1)")>=0&&text.indexOf("h(4)")>=0,c.name);
		}
		if(c.name.indexOf("IndexedVisit")==0)
			enforce(certificate.indexOf("Distribution.observe_indexed_countdown ")>=0&&text.indexOf("μ")<0,c.name);
		if(c.name.indexOf("MaskContext")==0){
			bool erased=c.name!="MaskContextReciprocal"&&c.name!="MaskContextNonstrict"&&c.name!="MaskContextOtherPoint"&&c.name!="MaskContextMissingGuard";
			enforce((certificate.indexOf("Value.mask_nonzero_context ")>=0)==erased,c.name);
		}
		if(c.name=="OpaquePunctureWeight"||c.name=="OpaquePuncturePrefix"||c.name=="OpaquePunctureSquare"||c.name=="OpaquePunctureDensity")
			enforce(certificate.indexOf("Distribution.StepSource.affine_mask_of_zero ")>=0,c.name);
		if(c.name=="OrderedPunctureCoordinate"||c.name=="OrderedPunctureLeft"||c.name=="OrderedPunctureRight"||
			c.name=="OrderedPunctureHiddenPole"||c.name=="OrderedPunctureAfterPartial")
			enforce(certificate.indexOf("Distribution.StepSource.affine_mask_of_zero ")>=0&&
				certificate.indexOf("Distribution.StepSource.mask_mask ")>=0,c.name);
		if(c.name=="MaskRootCoordinate"||c.name=="MaskRootFraction"||c.name=="MaskRootPolynomial"||
			c.name=="MaskRootThree"||c.name=="MaskRootOneKept"||c.name=="MaskRootAfterPartial")
			enforce(certificate.indexOf("Distribution.StepSource.affine_mask_of_zero ")>=0,c.name);
		if(c.name=="MaskRootThree") enforce(certificate.indexOf("Value.mask_and_congr_right ")>=0,c.name);
		if(c.name.indexOf("EraseMask")==0||c.name.indexOf("KeepMask")==0)
			enforce((certificate.indexOf("Value.mask_nonzero_of_zero ")>=0)==(c.name.indexOf("EraseMask")==0),c.name);
		if(c.name.indexOf("UnitEmission")==0||c.name=="EmittingThousand"){
			enforce(certificate.indexOf("Distribution.observe_unit_countdown ")>=0,c.name~" accumulated emission");
			if(c.name=="UnitEmissionMillion") enforce(certificate.length<60_000,c.name~" expanded recursive visits");
		}else if(c.name.indexOf("Emitting")==0)
			enforce(certificate.indexOf("Distribution.observe_emitting_countdown ")>=0&&text.indexOf("μ")<0&&text.indexOf("∑")<0,c.name~" finite geometric observation");
		if(c.name.indexOf("UniformCountdownFive")==0||c.name=="SmallRangePolynomial")
			enforce(certificate.indexOf("Summation.range_step ")<0&&certificate.indexOf("Summation.range_solution_partial ")>=0,c.name);
		if(c.name=="UniformCountdownFive") enforce(certificate.length<225_000,c.name~" expanded scalar visits");
		if(c.name.indexOf("OpaqueUnitPair")==0)
			enforce((certificate.indexOf("Value.mul_pair_one ")>=0)==(c.name!="OpaqueUnitPairZero"),c.name);
		if(c.name=="UniformCountdownProbe")
			enforce(certificate.indexOf("Value.mul_pair_one ")>=0&&text.indexOf("i+1+1")<0,c.name~": "~text);
		if(c.name.indexOf("IntegratingFactor")==0||c.name.indexOf("UniformCountdown")==0){
			bool solved=c.name!="IntegratingFactorPole";
			enforce((certificate.indexOf("Distribution.observe_product_emitting_countdown ")>=0)==solved,c.name);
			enforce((text.indexOf("μ")<0)==solved,c.name);
			bool finiteSum=c.name=="IntegratingFactorHarmonic"||c.name=="IntegratingFactorHigher"||c.name=="UniformCountdownProbe";
			if(solved) enforce((text.indexOf("∑")>=0)==finiteSum,c.name~": "~text);
		}
		if(c.name.indexOf("GapProduct")==0){
			bool solved=c.name!="GapProductPole"&&c.name!="GapProductHitsPole"&&c.name!="GapProductHalfStep";
			enforce((certificate.indexOf("Distribution.product_step_cross ")>=0)==solved,c.name);
			if(c.name!="GapProductHitsPole") enforce((text.indexOf("μ")<0)==solved,c.name);
			if(c.name=="GapProductMillion") enforce(certificate.length<125_000,c.name~" expanded visits");
		}
		if(c.name.indexOf("ProductCross")==0){
			enforce(certificate.indexOf("Distribution.product_step_cross ")>=0&&text.indexOf("μ")<0,c.name);
			if(c.name=="ProductCrossReversedR") enforce(certificate.indexOf("Distribution.product_ratio_comm ")>=0,c.name);
			if(c.name=="ProductCrossReversedQ") enforce(certificate.indexOf("Distribution.product_ratio_cast ")>=0,c.name);
		}
		if(c.name.indexOf("VisitQuotient")==0)
			enforce((certificate.indexOf("Distribution.observe_product_countdown ")>=0)==(c.name!="VisitQuotientCrossesZero"),c.name);
		if(c.name.indexOf("ProductScale")==0){
			bool solved=c.name!="ProductScalePole"&&c.name!="ProductScaleHitsPole";
			enforce((certificate.indexOf("Distribution.observe_product_countdown ")>=0)==solved,c.name);
			if(solved) enforce(text.indexOf("μ")<0,c.name);
			if(c.name=="ProductScalePole") enforce(text.indexOf("μ")>=0,c.name);
			if(c.name=="ProductScaleMillion") enforce(certificate.length<75_000,c.name~" expanded countdown");
		}
		if(c.name.indexOf("Convolution")==0){
			enforce(certificate.indexOf("Distribution.observe_convolution_countdown ")>=0&&text.indexOf("μ")<0,c.name);
			if(c.name=="ConvolutionMissingIndex") enforce(certificate.indexOf("Binding.conditional_undefined ")>=0,c.name);
			if(c.name=="ConvolutionHigher") enforce(text.indexOf("h(1)^")>=0&&text.indexOf("powRN(")<0,c.name);
		}
		if(c.name=="VaryingEmission"||c.name.indexOf("DiscountVisit")==0)
			enforce(certificate.indexOf("Distribution.observe_discounted_countdown ")>=0&&text.indexOf("μ")<0,c.name);
		if(c.name.indexOf("CapturedScale")==0||c.name=="CountdownPartialRatioZero"||c.name=="CountdownPartialRatioOne")
			enforce(certificate.indexOf("Distribution.observe_partial_scale_countdown ")>=0,c.name~" captured recursive scale");
		if(c.name=="VariableScaleByIndex")
			enforce(certificate.indexOf("observe_partial_scale_countdown")<0&&text.indexOf("μ")>=0,c.name~" index-dependent scale");
		if(c.name.indexOf("AffineTurn")==0){
			bool changed=c.name!="AffineTurnNonlinear"&&c.name!="AffineTurnMissingCoefficient"&&c.name!="AffineTurnOpaque";
			enforce((certificate.indexOf("Grid.VariationChange.translate ")>=0)==changed,c.name);
			enforce((certificate.indexOf("Grid.VariationChange.scale ")>=0)==(changed&&c.name!="AffineTurnOffset"),c.name);
			bool missing=c.name=="AffineTurnMissingCoefficient"||c.name=="AffineTurnOpaque";
			if(c.name=="AffineTurnOpaque") enforce(certificate.indexOf("Grid.UniformSlope.length ")>=0,c.name);
			enforce((certificate.indexOf("MissingOutput.mass ")>=0)==missing,c.name);
			enforce((text.indexOf("∫")<0)==(changed||missing),c.name);
		}
		if(c.name.indexOf("PowerWave")==0||c.name=="VariationOscillating"){
			bool solved=c.name!="PowerWaveUnknownVelocity"&&c.name!="PowerWaveInfinite";
			enforce((certificate.indexOf("WaveProfile.power ")>=0)==solved,c.name);
			enforce((text.indexOf("∫")<0)==solved,c.name);
		}
		if(c.name=="SmoothWaveSymbolic")
			enforce(text.indexOf("λ(u:ℝ).")==0&&certificate.indexOf("r_real_cos_nonzero_unit")>=0,c.name);
		if(c.name.indexOf("SmoothWave")==0||c.name=="PeriodicSpanNonmonotone"){
			bool solved=c.name!="SmoothWavePole"&&c.name!="SmoothWaveReciprocal"&&c.name!="SmoothWaveUnknown";
			enforce((certificate.indexOf("WaveProfile.variation ")>=0)==solved,c.name);
			enforce((text.indexOf("∫")<0)==solved,c.name);
		}
		if(c.name.indexOf("PeriodicSpan")==0&&c.name!="PeriodicSpanNonmonotone"){
			bool solved=c.name!="PeriodicSpanUnbounded";
			enforce((text.indexOf("∫")<0)==solved,c.name~": "~text);
			enforce((certificate.indexOf("Grid.VariationChange.sine")>=0||certificate.indexOf("Grid.VariationChange.cosine")>=0)==solved,c.name);
		}
		if(c.name.indexOf("DirectedTotal")==0){
			bool closed=c.name!="DirectedTotalPole"&&c.name!="DirectedTotalOneEnd"&&
				c.name!="DirectedTotalOscillation"&&c.name!="DirectedTotalTurning";
			enforce((certificate.indexOf("Grid.Directed.whole ")>=0)==closed,c.name);
			if(closed) enforce(text.indexOf("∫")<0&&text.indexOf("lim[")<0,c.name);
		}
		if(c.name.indexOf("DirectedRay")==0){
			bool closed=c.name!="DirectedRayPole"&&c.name!="DirectedRayUnbounded";
			enforce((certificate.indexOf("Grid.Directed.ray ")>=0)==closed,c.name);
			if(closed) enforce(text.indexOf("∫")<0&&text.indexOf("lim[")<0,c.name);
		}
		if(c.name.indexOf("ScalarAsymptote")==0){
			bool uses=c.name!="ScalarAsymptoteLogisticRegular"&&c.name!="ScalarAsymptoteOpposite"&&
				c.name!="ScalarAsymptoteOscillation"&&c.name!="ScalarAsymptoteOpaque"&&c.name!="ScalarAsymptoteMissing";
			enforce((certificate.indexOf("Limit.Escapes.")>=0)==uses,c.name);
		}
		if(c.name.indexOf("IndexAddend")==0){
			enforce(text.indexOf("∑")<0,c.name);
			if(c.name!="IndexAddendMissing") enforce(certificate.indexOf("Summation.mask_addend ")>=0,c.name);
		}
		if(c.name.indexOf("RangeProbe")==0||c.name=="VisitFibreMillion"||c.name=="VisitFibreLast"||c.name=="VisitFibreSymbolic"){
			enforce(text.indexOf("∑")<0,c.name);
			if(c.name!="RangeProbeMissingEmpty"&&c.name!="RangeProbeMissingVisit"&&c.name!="RangeProbeLazy")
				enforce(certificate.indexOf("Summation.range_real_N ")>=0||certificate.indexOf("Summation.range_shifted_real_N ")>=0,c.name);
		}
		if(c.name.indexOf("SquareSelector")==0){
			bool selected=c.name!="SquareSelectorInteger";
			enforce((certificate.indexOf("_chart_N Summation.NaturalIndexMap.square")>=0)==selected,c.name);
			if(selected) enforce(text.indexOf("∑")<0,c.name);
		}
		if(c.name.indexOf("SelectedRow")==0||c.name.indexOf("ProductFibreUniformMillion")==0||
			c.name=="ProductFibreUniformSymbolic"||c.name=="ProductFibreUnweighted"){
			enforce(text.indexOf("∑")<0,c.name~": "~text);
			bool total=c.name!="SelectedRowPole"&&c.name!="SelectedRowFreePole"&&c.name!="SelectedRowEmptyPole";
			enforce((certificate.indexOf("Summation.SelectedRow.range ")>=0)==total,c.name);
			if(total) enforce(certificate.indexOf("Summation.range_step ")<0,c.name);
			if(c.name=="SelectedRowNested"||c.name=="SelectedRowOpaque") enforce(certificate.indexOf("Summation.SelectedRow.factor ")>=0,c.name);
		}
		string expectedFibre(string law){
			if(c.name.indexOf("MissingQuery")>=0||c.name.indexOf("MissingPoint")>=0)
				return "Distribution.densityAt_none_right ";
			return "Distribution.RealDensityFibre."~law~" ";
		}
		if(c.name.indexOf("ProductFibre")==0){
			bool solved=c.name!="ProductFibreOpaque"&&c.name!="ProductFibrePole";
			enforce((certificate.indexOf(expectedFibre("product_emitting_countdown"))>=0)==solved,c.name);
			enforce((text.indexOf("μ")<0)==solved,c.name);
		}
		if(c.name.indexOf("PowerSelect")==0||c.name.indexOf("DiscountProbe")==0||c.name=="DiscountFibreCaptured"){
			enforce(text.indexOf("∑")<0&&text.indexOf("μ")<0,c.name~": "~text);
			if(c.name=="PowerSelectIndex"||c.name=="PowerSelectSucc"||c.name=="PowerSelectRemaining"||c.name=="DiscountFibreCaptured")
				enforce(certificate.indexOf("Summation.RangeDefined.mask ")>=0,c.name);
			if(c.name=="PowerSelectZero") enforce(certificate.indexOf("Summation.RangeDefined.zero ")>=0,c.name);
			if(c.name=="PowerSelectUnsafeExponent") enforce(certificate.indexOf("Summation.RangeDefined.")<0,c.name);
		}
		if(c.name.indexOf("DiscountFibre")==0){
			bool solved=c.name!="DiscountFibreOpaqueSeed";
			enforce((certificate.indexOf(expectedFibre("convolution_countdown"))>=0)==solved,c.name);
			if(solved) enforce(text.indexOf("μ")<0,c.name);
		}
		if(c.name.indexOf("VisitFibre")==0){
			bool indexed=c.name!="VisitFibreOpaqueSeed";
			enforce((certificate.indexOf(expectedFibre("indexed_countdown"))>=0)==indexed,c.name);
			if(indexed) enforce(text.indexOf("μ")<0,c.name);
		}
		if(c.name.indexOf("FibreWeights")==0){
			bool factored=c.name!="FibreWeightsMoving";
			enforce((certificate.indexOf(expectedFibre("factored_countdown"))>=0)==factored,c.name);
			if(factored) enforce(text.indexOf("μ")<0,c.name);
		}
		if(c.name.indexOf("FibreEmission")==0){
			bool constant=c.name.indexOf("Geometric")>=0||c.name.indexOf("Signed")>=0||c.name.indexOf("Zero")>=0;
			bool captured=c.name.indexOf("Unknown")>=0||c.name=="FibreEmissionSymbolicScale";
			auto law=constant?"centered_countdown":captured?"emitting_countdown":"unit_countdown";
			enforce(certificate.indexOf(expectedFibre(law))>=0&&text.indexOf("μ")<0,c.name);
		}
		if(c.name.indexOf("FibreProduct")==0){
			bool solved=c.name!="FibreProductCrossesPole";
			enforce((certificate.indexOf(expectedFibre("product_countdown"))>=0)==solved,c.name);
			if(solved) enforce(text.indexOf("μ")<0,c.name);
		}
		if(c.name.indexOf("FibreCountdown")==0){
			auto law=c.name.indexOf("Captured")>=0?"partial_scale_countdown":
				(c.name=="FibreCountdownPartialRegular"||c.name.indexOf("Zero")>=0)?"scale_countdown":"nonzero_scale_countdown";
			enforce(certificate.indexOf(expectedFibre(law))>=0&&text.indexOf("μ")<0,c.name);
			if(c.name=="FibreCountdownMillion") enforce(certificate.length<65_000,c.name);
		}
		if(c.name.indexOf("CountdownTest")==0)
			enforce(certificate.indexOf(c.name=="CountdownTestMissing"?"Distribution.bind_none_right ":"Distribution.observe_scale_countdown ")>=0,c.name);
		else if(c.name.length>=9&&c.name[0..9]=="Countdown"){
			bool fallback=c.name=="CountdownDifferentStride"||c.name=="CountdownPartialRatioZero"||c.name=="CountdownPartialRatioOne";
			enforce((certificate.indexOf("Distribution.mass_scale_countdown")>=0)!=fallback,c.name~" countdown certificate");
		}
		if(c.name=="SymbolicJumpLong"||c.name=="SymbolicJumpReversed"||c.name=="ImageWindowPartial"||c.name=="SymbolicJumpOutside"){
			enforce(certificate.indexOf("Grid.restrictedPartialJump ")>=0,c.name~" partial traversal");
			enforce(text.indexOf("∫")>=0||c.name=="SymbolicJumpOutside",c.name~" retained a partial integrand");
			if(c.name=="SymbolicJumpLong"||c.name=="SymbolicJumpReversed") enforce(text.indexOf("if ")>=0,c.name~" unit weight");
			if(c.name=="ImageWindowPartial") enforce(text.indexOf("if ")<0,c.name~" subunit jump");
		}
		if(c.name=="SymbolicJumpDistant"||c.name=="ImageWindowEndpoint"||c.name=="JumpPartialRestriction"||
			c.name=="TraversalHoleInterior"||c.name=="TraversalHoleReversed"||c.name=="TraversalHoleCell")
			enforce(certificate.indexOf("Grid.restrictedMissingJump ")>=0,c.name~" strict traversal");
		if(c.name=="TraversalHoleMasked"||c.name=="TraversalHoleShortCircuit"||c.name=="SymbolicJumpOutside")
			enforce(certificate.indexOf("Grid.restrictedMissingJump ")<0,c.name~" masked or unreachable pole");
		if(c.name=="UnsplitAbsolute") enforce(text.indexOf("∫")>=0,c.name~": "~text);
		if(c.name.indexOf("PositiveCoordinate")==0)
			enforce(certificate.indexOf("Coordinates.Grid.Lower")>=0&&certificate.indexOf("Grid.Slope.")>=0,c.name);
		if(c.name=="CenteredCoordinateQuartic"||c.name=="PositiveCoordinateNestedInverse")
			enforce(certificate.indexOf(".ofEq (fun ξ _ => (Numeric.calculate_sound ξ ")>=0,c.name~" direct rational evaluation");
		if(c.name.indexOf("FlatCoordinate")==0)
			enforce((certificate.indexOf("Grid.massFlatChange")>=0)==(c.name!="FlatCoordinateGrowing"&&c.name!="FlatCoordinateBoundary"),c.name~" flat mass");
		if(c.name.indexOf("TraceCoordinate")==0)
			enforce((certificate.indexOf("Grid.probeRange")>=0)==(c.name!="TraceCoordinateDomain"),c.name~" traced coordinate domain");
		if(c.name.indexOf("ProbeGrid")==0)
			enforce(certificate.indexOf("Grid.probe")>=0,c.name~" missing direct point observation");
		if(c.name.indexOf("BoundNeutral")==0)
			enforce(certificate.indexOf("Value.add_zero_")>=0||certificate.indexOf("Value.mul_one_")>=0,c.name~" binding scalar identity");
		if(c.name.indexOf("DecreasingSmooth")==0)
			enforce(certificate.indexOf("Grid.magnitudeAt ")>=0,c.name~" normalized negative slope");
		if(c.name.indexOf("WindowProbe")==0||c.name.indexOf("ImageWindowCorner")==0){
			enforce(certificate.indexOf("Grid.probeImageAt ")>=0,c.name~" direct restricted point observation");
			if(c.name.indexOf("ImageWindowCorner")==0)
				enforce(certificate.length<120_000,c.name~" expanded a whole distribution for one point");
		}else if(c.name.indexOf("ImageWindow")==0){
			enforce(certificate.indexOf("Grid.finishImageRestricted ")>=0,c.name~" restricted change");
			if(c.name!="ImageWindowPartial"&&c.name!="ImageWindowEndpoint")
				enforce(certificate.indexOf("Grid.restrictedJumpFromLimits ")>=0,c.name~" clipped traversal");
		}
		if(c.name.indexOf("RootImage")==0||c.name=="ImageCoordinateIrrational")
			enforce((certificate.indexOf("Grid.sqrtImageJump ")>=0)==(c.name!="RootImagePartial"),c.name~" exact radical jump");
		if(c.name.indexOf("ImageCoordinate")==0)
			enforce(certificate.indexOf("Grid.finishImage ")>=0,c.name~" image events");
		if(c.name.indexOf("ChangedCoordinate")==0)
			enforce(certificate.indexOf("Grid.finishChange")>=0||certificate.indexOf("Grid.probeChange")>=0,c.name~" missing smooth change of a grid");
		if(c.name=="UnchangedCoordinateLogZero")
			enforce(certificate.indexOf("Grid.finishChange")<0,c.name~" lost a domain boundary");
		if(c.name.indexOf("NegativeCoordinate")==0)
			enforce(certificate.indexOf("Grid.Slope.inv_nonzero")>=0,c.name~" certified denominator");
		if(c.name=="CoordinateReciprocalPole"||c.name=="CoordinateNegativeLog")
			enforce(certificate.indexOf("Grid.Slope.inv_nonzero")<0&&certificate.indexOf("Grid.Slope.log")<0,c.name~" preserved domain");
		if(c.name.indexOf("CenteredCoordinate")==0)
			enforce(certificate.indexOf("Grid.Lower.centered")>=0,c.name~" rational translation");
		if(c.name=="CoordinateLogPole"||c.name=="CoordinateTouchingLog"||c.name=="CoordinateSignChangeLog")
			enforce(certificate.indexOf("Grid.Slope.log")<0,c.name~" lost the domain boundary");
		if(c.name.indexOf("RestrictedSmooth")==0) enforce(certificate.indexOf("Grid.polynomialRestricted")>=0,c.name);
		if(c.name.indexOf("RestrictedCorner")==0) enforce(certificate.indexOf("Grid.restrictedCorner")>=0,c.name);
		if(c.name.indexOf("RestrictedJump")==0) enforce(certificate.indexOf("Grid.restrictedJump")>=0,c.name);
		if(c.name.indexOf("Grid")==0){
			auto compiled=certificate.indexOf("GraphFibre.Coordinates.Grid.cell ")>=0;
			enforce(compiled==(c.name!="GridSpike"),c.name);
			if(c.name=="GridPartialTest") enforce(certificate.indexOf("Grid.shifted_pairing ")<0,c.name);
		}
		if(c.name=="SheetPartDensityPositive"||c.name=="SheetPartDensityExcluded"||c.name=="SheetPartDensityCritical")
			enforce(certificate.indexOf("GraphFibre.Coordinates.square_density")>=0,c.name);
		if(c.name=="SheetPartPairing"||c.name=="SheetPartCritical"||c.name=="SheetPartMass")
			enforce(certificate.indexOf("GraphFibre.Coordinates.square_"~(c.name=="SheetPartMass"?"mass":"pairing"))>=0,c.name);
		if(c.name.indexOf("CoordinateCorner")==0)
			enforce(certificate.indexOf("GraphFibre.Coordinates.rayLinear ")>=0,c.name);
		if(c.name=="CoordinateCornerPartial")
			enforce(certificate.indexOf("Coordinates.corner_pairing ")<0,c.name);
		if(c.name=="CoordinateCornerMass")
			enforce(certificate.indexOf("Coordinates.corner_pairing ")>=0,c.name);
		if(c.name.indexOf("CoordinateJumps")==0)
			enforce(certificate.indexOf("GraphFibre.Coordinates.twoRayJumps ")>=0,c.name);
		if(c.name.indexOf("CoordinateRay")==0)
			enforce(certificate.indexOf("GraphFibre.Coordinates.rayPower ")>=0,c.name);
		if(c.name=="CoordinateSquareLeftMass"||c.name=="CoordinateSquareRightMass")
			enforce(certificate.indexOf("Grid.VariationChange.square")>=0,c.name);
		else if(c.name.indexOf("CoordinateSquare")==0)
			enforce(certificate.indexOf("GraphFibre.Coordinates.square ")>=0,c.name);
		if(c.name=="CoverRegularSum") enforce(certificate.indexOf("GraphFibre.Coordinates.sinh")>=0&&
			certificate.indexOf("GraphFibre.Coordinates.asinh")>=0,c.name);
		if(c.name=="CoverPairing"||c.name=="CoverPairingMissingEndpoint"||c.name=="CoverPairingShifted"){
			enforce(certificate.indexOf("GraphFibre.radius_sqrt_pairing")>=0,c.name);
			if(c.name!="CoverPairingMissingEndpoint") enforce(text.indexOf("λ[y]")>=0&&text.indexOf("domain(t)")>=0,c.name);
		}
		if(c.name=="CoverAffineSum") enforce(certificate.indexOf("GraphFibre.Coordinates.affine")>=0&&certificate.indexOf("Distribution.addValue")>=0,c.name);
		if(c.name=="CoverPartSum")
			enforce(certificate.indexOf("Distribution.addValue")>=0&&certificate.indexOf("GraphFibre.Coordinates.restricted")>=0,c.name);
		if(c.name=="CoverDensityZero"||c.name=="CoverScaled"||c.name=="CoverShifted"||c.name=="BandAtEdge")
			enforce(certificate.indexOf("GraphFibre.Coordinates.sqrtCover ")>=0,c.name~" requires the inverse-cover certificate");
		if(c.name=="ExpandedSquare"||c.name=="ScaledFour"||c.name=="ExpandedBand")
			enforce(certificate.indexOf("GraphFibre.graph_square_congr")>=0,c.name);
		if(c.name=="OpenSquareWindow"||c.name=="OpenSquareExpanded"||c.name=="OpenSquareArgument")
			enforce(certificate.indexOf("GraphFibre.openBand_square_chart")>=0,c.name);
		if(c.name=="OpenSquareAtCritical"||c.name=="OpenSquareAtEdge"||c.name=="OpenSquareExcludedCritical")
			enforce(certificate.indexOf("GraphFibre.radius_sqrt_window_density true")>=0,c.name);
		if(c.name=="OpenSquareMass")
			enforce(certificate.indexOf("GraphFibre.radius_sqrt_open_sublevel")>=0,c.name);
		if(c.name=="SymmetricBand"||c.name=="ExpandedBand"||c.name=="PointBand")
			enforce(certificate.indexOf("GraphFibre.closedBand_square_chart")>=0,c.name);
		if(c.name=="BandAtEdge"||c.name=="BandAtCritical"||c.name=="BandCutBelow")
			enforce(certificate.indexOf("GraphFibre.radius_sqrt_cutoff_density")>=0,c.name);
		if(c.name=="BareCriticalGraph"||c.name=="RadiusRational"||c.name=="RadiusUnit"){
			enforce(certificate.indexOf("GraphFibre.affineSquare_radius_image")>=0,c.name);
			enforce(s.inspectType(a,text)==c.type&&text.indexOf("∫")<0,c.name);
		}else if(c.name=="RadiusSublevelMissing")
			enforce(certificate.indexOf("Value.le other none = none")>=0,c.name);
		else if(c.name.indexOf("RadiusSublevel")==0)
			enforce(certificate.indexOf("GraphFibre.radius_sqrt_sublevel")>=0&&text.indexOf("∫")<0,c.name~": "~text);
		else if(c.name.indexOf("Radius")==0)
			enforce(certificate.indexOf("GraphFibre.radius_sqrt_density")>=0,c.name);
		if(c.name=="NativeTruePartial")
			enforce(text.indexOf("pushforwardOnD(")>=0&&text.indexOf("[true]")<0,c.name~": "~text);
		if(c.name=="SquareGraph"||c.name=="SquareGraphFour"||c.name=="CubicGraph"){
			enforce(text.indexOf("scaleD")<0&&text.indexOf("graphFibreD")<0,c.name~": "~text);
			enforce(s.inspectType(a,text)==c.type,c.name~" printed type");
		}
		if(c.name.indexOf("MaskedJoint")==0)
			enforce(certificate.indexOf("GraphFibre.maskedKernel")>=0&&certificate.indexOf("GraphFibre.masked_affine_rule")>=0,c.name);
		if(c.name=="MaskedCapture"||c.name=="CubicExcludedFibre") enforce(certificate.indexOf("GraphFibre.oddPower_masked_rule")>=0,c.name);
		if(c.name.indexOf("MaskedSquare")==0&&c.name!="MaskedSquareMissingQuery"){
			enforce(certificate.indexOf("GraphFibre.masked_square")>=0,c.name);
			enforce(text.indexOf("maskedGraphD")<0&&text.indexOf("//")<0,c.name~": "~text);
		}
		if(c.name.indexOf("JointAffine")==0 && c.name.indexOf("Missing")<0){
			auto lemma=c.name.indexOf("JointAffineMass")==0?"affine_mass_rule":"affine_fibre_rule";
			enforce(certificate.indexOf("GraphFibre."~lemma)>=0,c.name);
		}
		if(c.name=="JointConstant") enforce(certificate.indexOf("affine_fibre_rule")<0,c.name);
		if(c.name.indexOf("RestrictedSquare")==0){
			enforce(certificate.indexOf("GraphFibre.realPushforwardOnValue")>=0,c.name);
			if(c.name=="RestrictedSquare") enforce(certificate.indexOf("GraphFibre.square_openUnit_chart")>=0,c.name);
			if(c.name=="RestrictedSquareMass") enforce(certificate.indexOf("realPushforward_mass_total")>=0,c.name);
			else if(c.name!="RestrictedSquare")
				enforce(certificate.indexOf("_openUnit_rule")>=0,c.name~": "~text);
		}
		if(c.name=="NestedPositiveChart"||c.name=="SquareProductChart")
			enforce(text.indexOf("λ₊")<0&&text.indexOf("λ[")>=0&&certificate.indexOf("_openUnit_chart")>=0,c.name);
		if(c.name=="CriticalSquareSource") enforce(text.indexOf("∫")>=0&&text.indexOf("λ₊")<0,c.name);
		if(c.name.indexOf("IdentityGraph")==0) enforce(certificate.indexOf("realPushforward_identity")>=0,c.name);
		if(c.name=="RestrictedRatio") enforce(certificate.indexOf("square_openUnit_rule")>=0,c.name);
		if(c.name=="RestrictedHigherType") enforce(certificate.indexOf("Distribution.pushforwardOnValue")>=0&&certificate.indexOf("_openUnit_rule")<0,c.name);
		if(c.name=="ExplicitRestrictedBind"||c.name=="ExplicitBindQuarter")
			enforce(certificate.indexOf("GraphFibre.realBindValue")>=0&&certificate.indexOf("GraphFibre.bind_openUnit_graph")>=0,c.name);
		if(c.name=="ExplicitWeightedBind") enforce(certificate.indexOf("GraphFibre.weighted_bind_openUnit_graph")>=0,c.name);
		if(c.name=="ExplicitAtomIntegral"||c.name=="ExplicitIdentityRows")
			enforce(certificate.indexOf("GraphFibre.integral_openUnit_graph")>=0,c.name);
		if(c.name=="ExplicitCubicRows") enforce(certificate.indexOf("GraphFibre.integral_openUnit_graph")>=0&&
			certificate.indexOf("GraphFibre.oddPower_chart_rule")>=0,c.name);
		if(c.name.indexOf("TotalRows")==0){
			auto kind=c.name=="TotalRowsPuncture"?"bind":c.name=="TotalRowsMaskedInverse"?"weighted_bind":"integral";
			enforce(certificate.indexOf("GraphFibre."~kind~"_total_graph")>=0&&
				certificate.indexOf("DomainCertificate.domain_correct")>=0,c.name);
		}
		if(c.name=="PartialDiracRows"||c.name=="PartialRowOffSupport"||c.name=="PartialRowPredicate"||c.name=="PartialRowGuardTooLate")
			enforce(certificate.indexOf(c.name=="PartialDiracRows"||c.name=="PartialRowPredicate"?"GraphFibre.realBindValue":"GraphFibre.realIntegralValue")>=0&&
				certificate.indexOf("_total_graph")<0&&certificate.indexOf("_openUnit_graph")<0,c.name);
		if(c.name=="AffineChartUnrestricted"||c.name=="AffineChartBareIntegral"){
			auto kind=c.name=="AffineChartUnrestricted"?"bind":"integral";
			enforce(certificate.indexOf("GraphFibre."~kind~"_dirac_graph")>=0,c.name);
		}
		if(c.name.indexOf("AffineChart")==0||c.name=="TotalRowsAffine")
			enforce(certificate.indexOf("GraphFibre.affine_chart_rule")>=0,c.name);
		if(c.name=="ConstantGraph"||c.name=="PartialAffinePredicate")
			enforce(text.indexOf("∫")>=0&&certificate.indexOf("GraphFibre.affine_chart_rule")<0,c.name);
		if(c.name=="AffineRowMass"||c.name=="NativeTotalMapMass")
			enforce(certificate.indexOf("GraphFibre.mass_total_graph")>=0,c.name);
		if(c.name=="NativePartialMapMass") enforce(certificate.indexOf("GraphFibre.mass_total_graph")<0,c.name);
		if(c.name=="CapturedGraphQuery") enforce(text.indexOf("graphFibreD")>=0,c.name~" would capture the query");
		if(c.name=="SquareGraphMass"||c.name=="SquareGraphIntegral"||c.name=="CubicMarginal")
			enforce(certificate.indexOf("Distribution.GraphFibre.marginal")>=0&&certificate.indexOf("Distribution.GraphFibre.value")<0,c.name);
		if(c.name=="IndirectCubicMarginal") enforce(certificate.indexOf("Distribution.GraphFibre.mass_eq_marginal")>=0,c.name);
		if(c.name=="CubicGraph"||c.name=="FifthSymbolicFibre"||c.name=="FifthNegativeFibre")
			enforce(certificate.indexOf("GraphFibre.oddPower_fibre_rule")>=0,c.name);
		if(c.name=="CubicSymbolicPartialDensity")
			enforce(text.indexOf("guard(")>=0&&certificate.indexOf("Reduction.sound")>=0,c.name~": "~text);
		if(c.name=="CubicMarginal"||c.name=="SeventhPositiveMass") enforce(certificate.indexOf("GraphFibre.oddPower_mass_rule")>=0,c.name);
		if(c.name=="RestrictedCubic"||c.name=="CubicPartialDensity"||c.name=="CubicExcludedDensity"||c.name=="CubicCriticalDensity"||c.name=="CubicPredicateParameter")
			enforce(certificate.indexOf("GraphFibre.oddPower_density_rule")>=0,c.name);
		if(c.name.indexOf("WeightedFibre")==0) enforce(certificate.indexOf("GraphFibre.SquareRows.density")>=0,c.name);
		if(c.name.indexOf("WeightedSquare")==0){
			bool absolute=c.name=="WeightedSquareAbs"||c.name=="WeightedSquareSource";
			bool general=c.name=="WeightedSquareAsymmetric"||c.name=="WeightedSquareNegative"||
				c.name=="WeightedSquareChanging"||c.name=="WeightedSquareMasked";
			enforce((certificate.indexOf("GraphFibre.absSquareChart")>=0)==absolute,c.name);
			enforce((certificate.indexOf("GraphFibre.squareWeightSource_of_product")>=0)==general,c.name~": "~text);
			if(general){
				enforce(text.indexOf("∫")<0&&text.indexOf("bindD")<0,c.name~": "~text);
				string[] expected=c.name=="WeightedSquareNegative"?["0","0","-1/2","-1","-2"]:
					c.name=="WeightedSquareChanging"?["0","0","-15/32","0","30"]:
					c.name=="WeightedSquareMasked"?["0","0","5/4","1","5/4"]:["0","0","5/8","2","10"];
				foreach(i,y;["-1","0","1/4","1","4"]){
					auto obs=s.run(a,"densityAtD("~text~","~y~")",[],Options(DensityMode.preserve,true));
					enforce(s.format(a,obs)==expected[i],c.name~" at "~y~": "~s.format(a,obs));
				}
			}
		}
		if(c.name.indexOf("SquareChart")==0){
			bool fallback=c.name=="SquareChartWrongPuncture"||c.name=="SquareChartActive"||c.name=="SquareChartPartial";
			bool puncture=c.name=="SquareChartScaledPuncture"||c.name=="SquareChartBare"||c.name=="SquareChartBoth";
			auto lemma=puncture?"GraphFibre.affineSquare_puncture_rule":"GraphFibre.affineSquare_chart_rule";
			enforce((certificate.indexOf(lemma)>=0)==!fallback,c.name~": "~text);
			enforce((text.indexOf("∫")>=0)==fallback,c.name~": "~text);
			if(c.name=="SquareChartOverlap"){
				// Observe the printed chart itself at a gap, the critical value,
				// an overlap, and the open endpoint of the negative branch.
				string[] expected=["0","0","1","1/4"];
				foreach(i,y;["-1","0","1","4"]){
					auto obs=s.run(a,"densityAtD("~text~","~y~")",[],Options(DensityMode.preserve,true));
					enforce(s.format(a,obs)==expected[i],c.name~" at "~y~": "~s.format(a,obs));
				}
			}
		}
		if(c.name.indexOf("ClosedSquare")==0||c.name=="AffineSquareMass"){
			auto observer=c.name=="ClosedSquareMass"||c.name=="AffineSquareMass"?"mass":"density";
			enforce(certificate.indexOf("GraphFibre.affineSquare_unrestricted_"~observer)>=0||
				observer=="density"&&certificate.indexOf("GraphFibre.radius_sqrt_density")>=0,c.name);
		}
		else if(c.name=="AffineSquareZeroSlope") enforce(certificate.indexOf("affineSquareExpression")<0,c.name);
		else if(c.name.indexOf("AffineSquare")==0)
			enforce(certificate.indexOf("GraphFibre.affineSquareExpression")>=0,c.name);
		if(c.name=="AffineOddChart")
			enforce(certificate.indexOf("GraphFibre.affineOdd_chart_rule")>=0&&text.indexOf("∫")<0,c.name);
		else if(c.name=="AffineOddCriticalSource")
			enforce(certificate.indexOf("affineOdd_chart_rule")<0&&text.indexOf("∫")>=0,c.name);
		else if(c.name.indexOf("AffineOdd")==0)
			enforce(certificate.indexOf("GraphFibre.affineOddExpression")>=0,c.name);
		if(c.name=="OddNonAffineSource") enforce(certificate.indexOf("GraphFibre.affineOddExpression")<0,c.name);
		if(c.name=="FifthChart") enforce(certificate.indexOf("GraphFibre.oddPower_chart_rule")>=0&&text.indexOf("∫")<0,c.name);
		if(c.name=="CubicPartialSource"||c.name=="CubicCriticalSource"||c.name=="QuarticGraph")
			enforce(certificate.indexOf("GraphFibre.oddPower_")<0,c.name);
		if(c.name.indexOf("SquareGraph")==0&&c.name!="SquareGraphMassMissing") enforce(certificate.indexOf("Distribution.GraphFibre.square_")>=0,c.name~": "~text);
		// A weight that is missing at its atom is now a missing coefficient
		// before any fibre is extracted.
		if(c.name=="SignedFibrePartialWeight")
			enforce(certificate.indexOf("Distribution.weight_diracValue")>=0&&certificate.indexOf("Distribution.add_none_left")>=0,c.name);
		else if(c.name.indexOf("SignedFibre")==0) enforce(certificate.indexOf("Distribution.FibreCertificate.extract")>=0,c.name);
		if(c.name=="MixtureExpectation"||c.name=="MixtureEvent"||c.name=="MixtureSymbolicMean")
			enforce(certificate.indexOf("Distribution.weight_addValue")>=0&&certificate.indexOf("Distribution.weight_scaleValue")>=0&&
				certificate.indexOf("Distribution.weight_diracValue")>=0,c.name);
		if(c.name=="WeightedDirac"||c.name=="MixtureWeightedAtoms") enforce(certificate.indexOf("Distribution.weight_diracValue")>=0,c.name);
		if(c.name=="MixtureAtomBind") enforce(certificate.indexOf("GraphFibre.realBind_diracValue")>=0,c.name);
		if(c.name=="MixtureBind"||c.name=="MixtureBranch")
			enforce(certificate.indexOf("GraphFibre.realBind_addValue")>=0&&certificate.indexOf("GraphFibre.realBind_scaleValue")>=0,c.name);
		if(c.name=="MixtureHigherAtoms") enforce(certificate.indexOf("Distribution.bind_addValue")>=0&&certificate.indexOf("realBind")<0,c.name);
		if(c.name=="MixtureZeroSource") enforce(certificate.indexOf("GraphFibre.realBind_zeroValue")>=0,c.name);
		foreach(lemma;[["MixtureStrictSummand","Distribution.add_none_right"],["MixtureStrictScale","Distribution.scale_none_right"],
			["MixtureStrictWeight","Distribution.weight_none_right"],["MixtureStrictSource","GraphFibre.realBind_none_left"],
			["MixtureStrictHigherSource","Distribution.bind_none_left"],["MixtureStrictQuery","Distribution.densityAt_none_right"],
			["MixtureHigherZero","Distribution.bind_zeroValue"],["MixtureHigherScale","Distribution.bind_scaleValue"],
			["MixtureNaturalWeight","Distribution.weight_addValue"],["MixtureScaledSum","GraphFibre.realBind_addValue"]])
			if(c.name==lemma[0]) enforce(certificate.indexOf(lemma[1])>=0,c.name);
		// The real bind is structural, so a chart below a sum or a scaling
		// is reached and keeps its row interpreter.
		if(c.name=="MixtureChartSummand"||c.name=="MixtureMaskedChart"||c.name=="MixtureMaskedChartMass")
			enforce(certificate.indexOf("GraphFibre.realBind_addValue")>=0&&certificate.indexOf("mixture_")<0,c.name~": "~text);
		if(c.name=="MixtureChartSummand") enforce(text.indexOf("δ(1)[x]")>=0&&text.indexOf("d[y]")>=0,c.name~": "~text);
		if(c.name=="MixtureScaledChart") enforce(text.indexOf("∫")<0&&certificate.indexOf("GraphFibre.realBind_scaleValue")>=0,c.name~": "~text);
		if(c.name=="MixtureMaskedChart") enforce(certificate.indexOf("GraphFibre.affine_chart_rule")>=0,c.name);
		// A sum of presentations is observed through the scalar sum of its terms.
		if(c.name=="CountingMass"||c.name=="SumGeometricMass") enforce(certificate.indexOf("Distribution.mass_sumValue")>=0,c.name);
		if(c.name=="SumMean") enforce(certificate.indexOf("Distribution.mass_sumValue")>=0&&certificate.indexOf("Distribution.weight_sumValue")>=0,c.name~": "~text);
		if(c.name=="SumBind") enforce(certificate.indexOf("GraphFibre.realBind_sumValue")>=0,c.name);
		if(c.name=="NaturalCountingMass"||c.name=="NaturalGeometricMass") enforce(certificate.indexOf("Distribution.mass_sumNatValue")>=0,c.name);
		if(c.name=="NaturalGeometricMean"||c.name=="NaturalDieMean"||c.name=="NaturalDieVariance")
			enforce(certificate.indexOf("Distribution.mass_sumNatValue")>=0&&certificate.indexOf("Distribution.weight_sumNatValue")>=0,c.name);
		if(c.name=="NaturalBind") enforce(certificate.indexOf("GraphFibre.realBind_sumNatValue")>=0,c.name);
		if(c.name=="TwoMaskGraph") enforce(certificate.indexOf("GraphFibre.affine_chart_rule")>=0,c.name);
		if(c.name=="TwoMaskJoint") enforce(certificate.indexOf("GraphFibre.masked_affine_rule")>=0,c.name);
		if(c.name.indexOf("MixedDensity")==0) enforce(certificate.indexOf("Distribution.model_density_atom_add")>=0,c.name);
		if(c.name.indexOf("AtomDensity")==0) enforce(certificate.indexOf("Distribution.model_density_dirac")>=0,c.name);
		if(c.name=="DensityRecovery") enforce(certificate.indexOf("Distribution.model_density_weight_lebesgueValue")>=0);
		if(c.name=="DensityOne") enforce(certificate.indexOf("Distribution.model_density_lebesgueValue")>=0);
		if(c.name=="Integral") enforce(certificate.indexOf(":= .massWeightDirac ")>=0);
		if(c.name=="RecursiveAtom") enforce(certificate.indexOf(":= .massDirac ")>=0);
		if(c.name=="Interval"||c.name=="PuncturedInterval"||c.name=="SignedInterval"||c.name=="MixedIntegral"){
			enforce(certificate.indexOf("Distribution.DensityProgram.presentation_mass_grid")>=0);
			enforce(certificate.indexOf("Distribution.DensityProgram.weight")>=0);
		}
		if(c.name=="UnboundedPuncture") enforce(certificate.indexOf("Distribution.DensityProgram.presentation_mass_grid_null_edit")>=0);
		if(c.name=="BoundRectangle"||c.name=="TripleBind"||c.name=="BoundFunction"||c.name=="BoundDistribution"||c.name=="BoundType")
			enforce(certificate.indexOf("Distribution.model_mass_bind_density")>=0);
		if(c.name=="IntegralRectangle"||c.name=="WeightedRows") enforce(certificate.indexOf("Distribution.model_mass_integralValue")>=0);
		if(c.name=="ParametricWeight"||c.name=="ParametricPartialWeight"||c.name=="ParametricNestedWeights"||c.name=="WeightedRows")
			enforce(certificate.indexOf("Distribution.DensityProgram.presentation_mass_grid")>=0);
		if(c.name=="UnboundedParameter"){
			enforce(certificate.indexOf("Distribution.DensityProgram.presentation_mass_grid")<0);
			enforce(text.indexOf("∫")>=0,c.name~" must retain its unsupported integral");
		}
		if(c.name=="NestedMaskedRectangle"||c.name=="ReversedMaskedRectangle"||c.name=="SignedMaskedRectangle"||
			c.name=="PuncturedMaskedRectangle"||c.name=="MaskedParameter"||c.name=="MaskedPartialParameter"||
			c.name=="OuterParameterMask"||c.name=="InnerParameterMask"||c.name=="MaskedPartialBranch"||c.name=="MixedParameterMasks")
			enforce(certificate.indexOf("Distribution.DensityProgram.presentation_mass_grid")>=0,c.name~" must use a domain-checked parameter certificate");
		if(c.name=="NullPointParameter"||c.name=="ClosedSingletonParameter"||c.name=="EmptyMaskedParameter"||
			c.name=="DisjointPartialWeights"||c.name=="DisjointOpenSupports"||c.name=="DisjointTwoParameters"||c.name=="MaskedNullPoint"||c.name=="ShiftedNullPoint")
			enforce(certificate.indexOf("Distribution.DensityProgram.presentation_mass_grid")>=0,c.name~" must check pointwise definedness on null supports");
		if(c.name=="NullPointDensity") enforce(certificate.indexOf("Distribution.model_density_weight_lebesgueValue")>=0);
		if(c.name=="StepSum"||c.name=="StepUnion"||c.name=="StepOverlap"||c.name=="StepSigned"||
			c.name=="StepPartialParameter"||c.name=="StepTwoParameters"||c.name=="StepBoundaryParameter"||c.name=="StepProduct")
			enforce(certificate.indexOf("Distribution.DensityProgram.presentation_mass_grid")>=0,c.name~" must use a checked step certificate");
		if(c.name=="StepUnbounded"||c.name=="StepNonconstant"){
			enforce(certificate.indexOf("Distribution.DensityProgram.presentation_mass_grid")<0,c.name~" must not invent a step certificate");
			enforce(c.name=="StepNonconstant"||text.indexOf("∫")>=0,c.name~" must retain its unsupported integral");
		}
		// One lower and one upper bound around polynomial and exponential
		// terms. An open side and other integrands keep their integral; a
		// third bound is a case distinction with two such observations.
		if(c.name.indexOf("SymbolicInterval")==0){
			bool retained=c.name=="SymbolicIntervalUnbounded";
			enforce((certificate.indexOf("Distribution.DensityProgram.presentation_mass_interval")>=0)!=retained,c.name~" interval certificate");
			enforce((text.indexOf("∫")>=0)==retained,c.name~": "~text);
		}
		// A guard free of the axis leaves the observation, but only when the
		// rest can then be observed.
		if(c.name.indexOf("Guarded")==0){
			enforce((certificate.indexOf("Distribution.DensityProgram.mass_guard")>=0)==(c.name!="GuardedUnobserved"),c.name~" guard certificate");
			enforce((text.indexOf("∫")>=0)==(c.name=="GuardedUnobserved"),c.name~": "~text);
		}
		// A polynomial times an exponential of rational rate has an
		// antiderivative of the same kind. A constant part of the exponent that
		// does not mention the axis is a scale: its exponential leaves the
		// integral. A rate that is a term has the antiderivative of a table
		// instead, with the case of a rate that is zero beside it.
		bool offset=c.name=="ExponentialShifted"||c.name.indexOf("ExponentialOffset")==0||c.name.indexOf("HalfLineOffset")==0||c.name.indexOf("LimitOffset")==0;
		if(c.name.indexOf("Exponential")==0){
			bool symbolic=c.name=="ExponentialSymbolicRate";
			enforce(certificate.indexOf("Distribution.DensityProgram.presentation_mass_interval")>=0,c.name~" interval certificate");
			if(c.name!="ExponentialTwoScales"&&!offset) enforce((certificate.indexOf("StepSource.exp_affine")>=0)!=symbolic,c.name~" exponential evidence");
			enforce((certificate.indexOf("Distribution.StepSource.IntervalTerms.rate (")>=0)==symbolic,c.name~" rate that is a term");
			enforce(text.indexOf("∫")<0,c.name~": "~text);
		}
		// Above one lower bound every term must decay; the antiderivative
		// then vanishes at infinity. A growing term keeps its integral.
		if(c.name.indexOf("HalfLine")==0){
			bool retained=c.name=="HalfLineGrowing"||c.name=="HalfLineOffsetGrowing";
			enforce((certificate.indexOf("Distribution.DensityProgram.presentation_mass_halfline")>=0)!=retained,c.name~" half-line certificate");
			enforce((text.indexOf("∫")>=0)==retained,c.name~": "~text);
		}
		// Below one upper bound, the mirror image: every term must decay at
		// minus infinity, where the antiderivative then vanishes, so the result
		// is its value at the bound. A term that grows there and a bracket
		// alone keep their integral.
		if(c.name.indexOf("Upper")==0){
			bool retained=c.name=="UpperGrowing"||c.name=="UpperCurveGrowing"||c.name=="UpperBracket";
			bool curved=c.name.indexOf("UpperCurve")==0,scaled=c.name=="UpperStrictScaled"||c.name=="UpperOffset"||c.name=="UpperDomain"||c.name=="UpperCurveScaled";
			enforce((certificate.indexOf("Distribution.DensityProgram.presentation_mass_upper")>=0)!=retained,c.name~" certificate");
			enforce((certificate.indexOf("Distribution.StepSource.UpperTerms."~(curved?scaled?"scaledCurve ":"curve ":scaled?"scaled ":"pure "))>=0)!=retained,c.name~" antiderivative");
			enforce((text.indexOf("∫")>=0)==retained,c.name~": "~text);
			if(c.name=="UpperSum") enforce(certificate.indexOf("Distribution.StepSource.UpperTerms.add")>=0,c.name~" terms");
			if(c.name=="UpperDomain") enforce(certificate.indexOf("Distribution.StepSource.UpperTerms.guard")>=0&&certificate.indexOf("Distribution.StepSource.MaskDomain.last")>=0,c.name~" domain");
			if(c.name=="UpperGuarded") enforce(certificate.indexOf("Distribution.DensityProgram.mass_guard")>=0,c.name~" guard free of the axis");
			if(c.name=="UpperOffset") enforce(certificate.indexOf("Distribution.StepSource.scaled_exp_offset")>=0,c.name~" offset");
		}
		// A polynomial times the exponential of a polynomial is integrated
		// between bounds and above a bound where an antiderivative has the same
		// shape: R'+E'·R=P has a polynomial solution. Above a bound the exponent
		// must descend. The constant part of an exponent of degree at most two
		// may be a term that does not mention the axis: its exponential is a
		// scale. With an exponent that grows above a bound and with a
		// curvature that is such a term the integral stays, and without such
		// a solution away from the vertex of a Gaussian. With a mean that is
		// such a term the weight is not of this shape as it is written; it is
		// multiplied out, and is then a sum of moments of a Gaussian above a
		// bound.
		if(c.name=="CurveMean"){
			enforce(text.indexOf("∫")<0,c.name~": "~text);
			enforce(certificate.indexOf("Distribution.DensityProgram.presentation_mass_halfline")>=0&&certificate.indexOf("Distribution.StepSource.HalfLineTerms.symbolicErfPolynomial")>=0,
				c.name~" moments above a bound");
		}else if(c.name.indexOf("Curve")==0){
			bool retained=c.name=="CurveHalfLineGrowing"||c.name=="CurveCurvature";
			bool half=c.name!="CurveInterval"&&c.name!="CurveSymbolicBounds"&&c.name!="CurveGrowing"&&c.name!="CurveTwoScales"&&c.name!="CurveCdf"&&
				c.name!="CurveOffsetInterval"&&c.name!="CurveOffsetBounds";
			bool shifted=c.name.indexOf("CurveOffset")==0,scaled=c.name=="CurveScaled"||c.name=="CurveTwoScales"||shifted;
			enforce((certificate.indexOf("Distribution.DensityProgram.presentation_mass_"~(half?"halfline":"interval"))>=0)!=retained,c.name~" certificate");
			enforce((certificate.indexOf("Distribution.StepSource."~(half?"HalfLineTerms":"IntervalTerms")~(scaled?".scaledCurve ":".curve "))>=0)!=retained,c.name~" antiderivative");
			enforce((text.indexOf("∫")>=0)==retained,c.name~": "~text);
			if(c.name=="CurveSum") enforce(certificate.indexOf("HalfLineTerms.pure")>=0&&certificate.indexOf("HalfLineTerms.add")>=0,c.name~" terms");
			enforce((certificate.indexOf("Limit.EventualScaled.exp_curve")>=0)==shifted,c.name~" offset evidence");
			if(shifted) enforce(certificate.indexOf("Distribution.StepSource.Quadratic.")>=0,c.name~" exponent");
			if(c.name=="CurveOffset") enforce(certificate.indexOf("Distribution.StepSource.coefValue_absent")>=0,c.name~" absent coefficient");
			if(c.name=="CurveOffsetSum") enforce(certificate.indexOf("HalfLineTerms.scaled ")>=0&&certificate.indexOf("scaled_exp_offset")>=0,c.name~" terms");
		}
		// A value between bounds may be missing where a term that does not
		// mention the axis is. The mask is then under the guard of its domain:
		// the negations of its comparisons in order, then the domain of the
		// value. That is the mask of the value under the guard of its own
		// domain, so the result is under that guard, inside the test of the
		// bounds. A comparison that does not mention the axis leaves the
		// observation with its negation. Below a binder the value itself is
		// under the guard. A domain that mentions the axis is that of a
		// quotient by a power of the axis, or of a root of it: see below.
		if(c.name.indexOf("Domain")==0&&c.name!="DomainAxis"&&c.name!="DomainAxisRoot"){
			bool half=c.name=="DomainHalfLine"||c.name=="DomainRoot"||c.name=="DomainLogarithm"||c.name=="DomainSum"||c.name=="DomainGuarded"||c.name=="DomainTwoGuards";
			bool guarded=c.name.indexOf("DomainGuarded")==0||c.name=="DomainTwoGuards",nested=c.name=="DomainNested";
			enforce(certificate.indexOf("Distribution.DensityProgram.presentation_mass_"~(half?"halfline":"interval"))>=0,c.name~" certificate");
			enforce(certificate.indexOf("Distribution.StepSource."~(half?"HalfLineTerms":"IntervalTerms")~".guard ")>=0,c.name~" guard of the result");
			enforce((certificate.indexOf("Distribution.StepSource.MaskDomain.mask")>=0)!=nested,c.name~" domain of the mask");
			enforce((certificate.indexOf("Distribution.StepSource.MaskDomain.cons")>=0)==(!half&&!nested),c.name~" comparisons");
			enforce((certificate.indexOf("Distribution.StepSource.mask_domain_split")>=0)==guarded,c.name~" comparison free of the axis");
			if(guarded) enforce(certificate.indexOf("Distribution.DensityProgram.mass_guard")>=0,c.name~" guard free of the axis");
			enforce(text.indexOf("∫")<0,c.name~": "~text);
		}
		// A polynomial over a power of the axis between two bounds: sums and
		// products of polynomials and of inverses of monomials, of which a
		// negative power is left. It is undefined at zero and not integrable
		// next to it, so the difference of its antiderivative stands under
		// the guard that both bounds are on one side of zero, inside the test
		// of the bounds: with zero between them or next to them the
		// observation is missing. The antiderivative has a polynomial, a
		// polynomial over a power of the bound, in lowest terms, and a
		// logarithm of its absolute value; the certificate has the value as
		// such a quotient by its structure, and the kernel differentiates.
		// Beyond one bound a quotient with no power above the inverse square
		// is observed on that side of zero, by the polynomial over the power
		// alone; any other one is not integrable out there and keeps its
		// integral. Bounds that are terms leave the mask under the guard of
		// its domain, that the axis is not zero: the quotient is undefined
		// there anyway. A polynomial under that guard, another denominator
		// and an exponential keep their integral.
		// Factors that do not mention the axis may stand anywhere in a
		// product with the quotient. Their product `c` does not simply come
		// out: where it is zero the product is zero also next to zero, where
		// the quotient is not integrable. Where a bound is strict the value
		// is under the mask `[c≠0]`, and its guard also holds where `c` is
		// zero and zero is not in the guard of the bounds; where no bound is
		// strict, or the bounds are closed on one side of zero, `c` stands
		// in front. A domain of such a factor is a guard of the observation,
		// inside the mask of two bounds; around the mask it may be joined
		// with the domain of the quotient, in either order. A tail that
		// diverges keeps its integral; a factor inside a sum is in one of
		// two summands, which are observed one by one as below.
		// The powers may be those of the axis minus a rational pole: the
		// inverse of a power of a linear polynomial. Moved along the axis
		// by the pole that is a quotient around zero, between the bounds
		// moved along with it, and the polynomials are moved as well. The
		// domain is then that the axis is not at the pole. A denominator
		// without a root keeps its integral; two poles are two summands,
		// observed one by one as below. A strict domain guard that excludes
		// a pole can instead supply a missing point.
		if(c.name=="QuotientPoleInside") enforce(certificate.indexOf("MissingPoint.guard_false_at ")>=0,c.name);
		else if(c.name.indexOf("Quotient")==0&&c.name!="QuotientPoleQuadratic"||c.name=="DomainAxis"){
			enum src="Distribution.StepSource.";
			bool among(string[] names...){ foreach(name;names) if(c.name==name) return true; return false; }
			bool has(string evidence){ return certificate.indexOf(src~evidence)>=0; }
			bool retained=among("QuotientDiverges","QuotientAbovePolynomial","QuotientRemovable","QuotientExponential","QuotientScaleDiverges");
			bool pole=c.name.indexOf("QuotientPole")==0&&!retained;
			bool scaled=c.name.indexOf("QuotientScale")==0&&c.name!="QuotientScaled"||c.name.indexOf("QuotientPoleScale")==0||c.name=="QuotientPoleUniform";
			bool above=c.name.indexOf("QuotientAbove")==0||c.name.indexOf("QuotientScaleAbove")==0||c.name.indexOf("QuotientPoleAbove")==0||
				among("QuotientDomainAbove","QuotientDomainCancelled","QuotientScaleDomainAbove");
			bool below=c.name.indexOf("QuotientBelow")==0||c.name.indexOf("QuotientScaleBelow")==0||
				among("QuotientDomainBelow","QuotientScaleDomainBelow","QuotientPoleBelow","QuotientPoleScaleBelow");
			// With a strict bound that is not closed on one side of the pole
			// the factor is under its mask.
			bool masked=among("QuotientScaleStrict","QuotientScaleEdge","QuotientScaleAboveStrict","QuotientScaleBelowStrict","QuotientScaleDomainBelow","QuotientPoleScaleStrict");
			auto kind=scaled?(masked?"_scaled ":"_scaled_plain "):" ";
			enforce(has("ratio_between"~kind)==(!retained&&!above&&!below),c.name~" quotient between bounds");
			enforce(has("ratio_above"~kind)==(!retained&&above),c.name~" quotient above a bound");
			enforce(has("ratio_below"~kind)==(!retained&&below),c.name~" quotient below a bound");
			// Two quotients between bounds that are not strict add, each by its structure.
			bool added=among("QuotientPoleTwo","QuotientScaleSum");
			enforce((certificate.indexOf("Distribution.DensityProgram.presentation_mass_direct")>=0)!=(retained||added),c.name~" certificate");
			enforce(has("between_piece ")==added,c.name~" summands that add");
			enforce(has("ratio_inv ")!=retained,c.name~" inverse of a monomial");
			enforce((text.indexOf("∫")>=0)==retained,c.name~": "~text);
			// The evidence follows the structure of the value.
			bool sums=among("QuotientDifference","QuotientAboveSum","QuotientBelowLowest");
			enforce(has("ratio_add_left ")==among("QuotientSum","QuotientFactors","QuotientDomain","QuotientScaleFactors"),c.name~" polynomial and quotient");
			enforce(has("ratio_add_right ")==among("QuotientMinus"),c.name~" quotient and polynomial");
			enforce(has("ratio_add ")==sums,c.name~" sum of quotients");
			enforce(has("ratio_mul_left ")==(sums||among("QuotientScaled","QuotientPoleProduct","QuotientPoleDivision")),c.name~" polynomial times quotient");
			enforce(has("ratio_mul_right ")==among("QuotientProduct","QuotientDomainStrict","QuotientDomainAbove","QuotientDomainBelow","QuotientScaleDomainFirst"),
				c.name~" quotient times polynomial");
			enforce(has("ratio_mul ")==among("QuotientFactors"),c.name~" product of quotients");
			enforce(has("Fraction.mul ")==(scaled&&!retained),c.name~" product with a factor");
			enforce(has("Fraction.scale ")==(scaled&&!retained),c.name~" factor");
			// Closed bounds on one side of the pole, where one of them is strict.
			enforce(has("side_closed ")==among("QuotientScaleClosed","QuotientPoleScaleClosed"),c.name~" closed bounds");
			enforce(has("above_closed ")==among("QuotientScaleAboveClosed"),c.name~" closed lower bound");
			enforce(has("below_closed ")==among("QuotientScaleBelowClosed"),c.name~" closed upper bound");
			// Under the guard of its domain around the mask it is the same
			// quotient. The domain of a factor is a guard of the observation;
			// the two may be joined.
			bool first=among("QuotientScaleDomainFirst"),nested=among("QuotientScaleDomainNested");
			bool joined=among("QuotientScaleUniform","QuotientScaleDomainAbove","QuotientScaleDomainBelow","QuotientPoleUniform")||nested;
			bool guardedPole=among("QuotientPoleBounds","QuotientPoleReversed","QuotientPoleAboveTerm","QuotientPoleBelow");
			bool guardedFactor=among("QuotientPoleScaleStrict","QuotientPoleScaleBelow");
			enforce(has("ratio_guard ")==(c.name.indexOf("QuotientDomain")==0||guardedPole),c.name~" guard of the domain");
			enforce(has("Fraction.guard ")==(joined||first||guardedFactor),c.name~" guard of the domain under a factor");
			enforce(has("MaskDomain.mask ")==(c.name.indexOf("QuotientDomain")==0||among("QuotientScaleDomain")||(joined||first||guardedPole||guardedFactor)&&
				!nested),c.name~" domain around the mask");
			enforce(has("guard_and_left ")==joined,c.name~" domain of the axis first");
			enforce(has("guard_and_right ")==first,c.name~" domain of the factor first");
			enforce(has("between_guard_integral ")==(among("QuotientScaleDomain","QuotientScaleUniform","QuotientPoleUniform")||first||nested),c.name~" guard inside the mask of the bounds");
			enforce(has("masked_guard_integral ")==among("QuotientScaleDomainAbove","QuotientScaleDomainBelow"),c.name~" guard of the observation");
			// Around a pole that is not zero.
			enforce(has("shift_between ")==(pole&&!above&&!below),c.name~" pole between bounds");
			enforce(has("shift_above ")==(pole&&above),c.name~" pole below a bound");
			enforce(has("shift_below ")==(pole&&below),c.name~" pole above a bound");
			enforce(has("polynomial_translate ")==pole,c.name~" polynomial around the pole");
			enforce(has("shifted_nonzero ")==(guardedPole||guardedFactor||among("QuotientPoleUniform")),c.name~" domain of the pole");
			// Zero between the bounds, next to them or beyond the only one:
			// nothing is observed.
			enforce((text=="undefined(ℝ)")==among("QuotientAcross","QuotientEdge","QuotientAboveZero","QuotientAboveEdge","QuotientScaleAcross"),c.name~": "~text);
			if(among("QuotientGuarded","QuotientAboveGuarded")) enforce(certificate.indexOf("Distribution.DensityProgram.mass_guard")>=0,c.name~" guard free of the axis");
		}
		// A polynomial times the logarithm of the axis, plus a polynomial,
		// between two bounds: sums and products of polynomials and of the
		// logarithm in which a logarithm meets polynomials only. The
		// logarithm is defined on the positive axis, so the difference of
		// the antiderivative `x·P₁(x)·log(x) + x·S₁(x)` stands under the
		// guard that the lower bound is positive; with zero or a negative
		// point in the guard of the bounds nothing is observed. Next to
		// zero the value is integrable: a lower bound that is strict may be
		// zero, its guard is `0≤a`, and the part of the antiderivative with
		// the logarithm is under the mask `[a≠0]` there. The certificate
		// has the value by its structure, and the kernel differentiates.
		// The logarithm may be that of the axis minus a rational pole, on
		// either side of the closed term; a guard of the domain around the
		// mask leaves the value as it is. Factors that do not mention the
		// axis may stand anywhere in a product with the value: on the
		// positive axis it is integrable whatever they are, so their
		// product stands in front of the difference, under the same guard,
		// and a domain of such a factor is a guard inside the mask of the
		// bounds. A single bound keeps its integral. A power of the
		// logarithm and a quotient with it are values of another kind, see
		// below. Two poles are two summands, observed one by one as below.
		if(c.name.indexOf("Logarithm")==0){
			enum src="Distribution.StepSource.";
			bool among(string[] names...){ foreach(name;names) if(c.name==name) return true; return false; }
			bool has(string evidence){ return certificate.indexOf(src~evidence)>=0; }
			bool retained=among("LogarithmAbove"),power=among("LogarithmSquare","LogarithmQuotient");
			// A summand that is a term: see below.
			enforce(has("between_add_constant ")==among("LogarithmMultiple","LogarithmScaleConstant"),c.name~" summand that is a term");
			bool scaled=c.name.indexOf("LogarithmScale")==0&&!retained;
			bool pole=c.name.indexOf("LogarithmPole")==0||among("LogarithmScalePole","LogarithmScalePoleBounds","LogarithmTwo");
			enforce(has("log_between"~(scaled?"_scaled ":" "))!=(retained||power),c.name~" logarithm between bounds");
			// Two logarithms around two poles add, each by its structure.
			bool added=among("LogarithmTwo");
			enforce((certificate.indexOf("Distribution.DensityProgram.presentation_mass_direct")>=0)!=(retained||added),c.name~" certificate");
			enforce(has("between_piece ")==added,c.name~" summands that add");
			enforce((text.indexOf("∫")>=0)==retained,c.name~": "~text);
			// The evidence follows the structure of the value.
			enforce(has("log_axis")!=retained,c.name~" logarithm of the axis");
			enforce(has("log_axis_shifted ")==among("LogarithmPoleBounds","LogarithmPoleProduct","LogarithmPoleStrict","LogarithmScalePoleBounds"),c.name~" axis before the closed term");
			enforce(has("log_axis_shifted' ")==among("LogarithmPole","LogarithmScalePole","LogarithmTwo"),c.name~" closed term before the axis");
			enforce(has("log_mul_left ")==among("LogarithmProduct","LogarithmSum","LogarithmMinus","LogarithmEntropy","LogarithmPoleProduct","LogarithmTwo"),c.name~" polynomial times logarithm");
			enforce(has("log_mul_right ")==among("LogarithmPolynomial","LogarithmMixed","LogarithmDomainProduct","LogarithmScaleJoined"),c.name~" logarithm times polynomial");
			enforce(has("log_add ")==among("LogarithmSum","LogarithmMixed"),c.name~" sum of logarithms");
			enforce(has("log_add_left ")==among("LogarithmMixed","LogarithmDomain","LogarithmScaleSum","LogarithmScaleJoinedFirst"),c.name~" polynomial and logarithm");
			enforce(has("log_add_right ")==among("LogarithmMinus"),c.name~" logarithm and polynomial");
			// Factors that do not mention the axis.
			enforce(has("LogFraction.scale ")==scaled,c.name~" factor");
			enforce(has("LogFraction.log ")==scaled,c.name~" value under a factor");
			enforce(has("LogFraction.mul_left ")==scaled,c.name~" product with a factor");
			enforce(has("LogFraction.mul_right ")==among("LogarithmScaleGuarded"),c.name~" product with a factor behind");
			enforce(has("LogFraction.polynomial ")==among("LogarithmScaleFactors","LogarithmScaleGuarded","LogarithmScaleEntropy"),c.name~" polynomial next to a factor");
			// The guard of the domain around the mask, the domain of a
			// factor, and the pole.
			bool guardedFactor=among("LogarithmScaleGuarded","LogarithmScaleJoined","LogarithmScaleJoinedFirst","LogarithmScalePoleBounds");
			bool guarded=among("LogarithmDomain","LogarithmDomainProduct","LogarithmPoleBounds");
			enforce(has("log_guard ")==guarded,c.name~" guard of the domain");
			enforce(has("LogFraction.guard ")==guardedFactor,c.name~" guard of the domain under a factor");
			enforce(has("MaskDomain.mask ")==(guarded||guardedFactor||among("LogarithmScaleDomain")),c.name~" domain around the mask");
			enforce(has("axis_positive ")==among("LogarithmDomain","LogarithmDomainProduct","LogarithmScaleGuarded","LogarithmScaleJoined","LogarithmScaleJoinedFirst"),
				c.name~" domain of the logarithm");
			enforce(has("shifted_positive ")==among("LogarithmPoleBounds","LogarithmScalePoleBounds"),c.name~" domain of the logarithm around the pole");
			enforce(has("between_guard_integral ")==among("LogarithmScaleDomain","LogarithmScaleJoined","LogarithmScaleJoinedFirst"),c.name~" guard inside the mask of the bounds");
			enforce(has("guard_and_left ")==among("LogarithmScaleJoined"),c.name~" domain of the axis first");
			enforce(has("guard_and_right ")==among("LogarithmScaleJoinedFirst"),c.name~" domain of the factor first");
			enforce(has("shift_between ")==pole,c.name~" pole");
			enforce(has("polynomial_translate ")==among("LogarithmPoleProduct","LogarithmTwo"),c.name~" polynomial around the pole");
			// Zero or a negative point in the guard: nothing is observed.
			enforce((text=="undefined(ℝ)")==among("LogarithmClosed","LogarithmAcross"),c.name~": "~text);
		}
		// A polynomial times the square root of the axis, or times the
		// inverse of that root, plus a polynomial, between two bounds: sums
		// and products of polynomials and of the root, which times itself
		// is the axis, or of the inverse of the root, which meets
		// polynomials only. A power of the axis with half an odd natural
		// number for its exponent is whole powers times the root. The root
		// is defined from zero on and its inverse above zero, so the
		// difference of the antiderivative `R(x)·√x + x·S₁(x)` stands under
		// the guard that the lower bound is not negative, under the inverse
		// that it is positive; with a point in the guard of the bounds
		// where the value is undefined nothing is observed. Next to zero
		// the inverse of the root is integrable: a lower bound that is
		// strict may be zero, and its guard is `0≤a`. The certificate has
		// the value by its structure, and the kernel differentiates. The
		// root may be that of the axis minus a rational pole, on either
		// side of the closed term; a guard of the domain around the mask
		// leaves the value as it is. Factors that do not mention the axis
		// may stand anywhere in a product with the value, as for a
		// logarithm. A single bound, the root of a polynomial of the
		// axis, another root and a product with an exponential keep their
		// integral. Two poles, a root next to its inverse and the inverse
		// times itself are sums of such values, observed summand by
		// summand as below.
		if(c.name=="MaskedRestParabola"||c.name=="MaskedRestExp"||c.name=="MaskedRestReordered"||
			c.name=="MaskedRestClosedPole"||c.name=="MaskedRestWeightedEndpoint")
			enforce(certificate.indexOf("Value.mask_add")>=0,c.name~" pointwise mask of a sum");
		if(c.name.indexOf("AxisRoot")==0||c.name=="DomainAxisRoot"){
			enum src="Distribution.StepSource.";
			bool among(string[] names...){ foreach(name;names) if(c.name==name) return true; return false; }
			bool has(string evidence){ return certificate.indexOf(src~evidence)>=0; }
			bool retained=among("AxisRootAbove","AxisRootCube","AxisRootExponential","AxisRootQuadratic");
			// A summand that is a term adds its multiple by the distance of the bounds.
			enforce(has("between_add_constant ")==among("AxisRootScaleConstant","AxisRootConstant"),c.name~" summand that is a term");
			bool scaled=c.name.indexOf("AxisRootScale")==0;
			bool pole=c.name.indexOf("AxisRootPole")==0||among("AxisRootScaleSquare","AxisRootScalePole","AxisRootScalePoleBounds","AxisRootTwo");
			enforce(has("root_between"~(scaled?"_scaled ":" "))!=retained,c.name~" root between bounds");
			// The sums add, each summand by its structure.
			bool added=among("AxisRootPieces","AxisRootTwo","AxisRootBoth","AxisRootInverseSquare");
			enforce((certificate.indexOf("Distribution.DensityProgram.presentation_mass_direct")>=0)!=(retained||added),c.name~" certificate");
			enforce(has("between_piece ")==added,c.name~" summands that add");
			enforce((text.indexOf("∫")>=0)==retained,c.name~": "~text);
			// The evidence follows the structure of the value.
			enforce((has("root_axis")||has("root_power"))!=retained,c.name~" root of the axis");
			enforce(has("root_axis_inv")==((c.name.indexOf("Inverse")>=0||among("AxisRootBoth"))&&!retained),c.name~" inverse of the root");
			enforce(has("root_axis_shifted ")==among("AxisRootPole","AxisRootPoleBounds","AxisRootPoleProduct","AxisRootScaleSquare","AxisRootScalePole","AxisRootScalePoleBounds","AxisRootTwo"),c.name~" axis before the closed term");
			enforce(has("root_axis_shifted' ")==among("AxisRootPoleFirst"),c.name~" closed term before the axis");
			enforce(has("root_axis_inv_shifted ")==among("AxisRootPoleInverseProduct","AxisRootPoleInverseBounds"),c.name~" axis before the closed term under the inverse");
			enforce(has("root_axis_inv_shifted' ")==among("AxisRootPoleInverseFirst"),c.name~" closed term before the axis under the inverse");
			enforce(has("root_power ")==among("AxisRootPower","AxisRootPowerBounds","AxisRootPowerProduct"),c.name~" power with half an odd exponent");
			enforce(has("root_power_shifted ")==among("AxisRootPolePower"),c.name~" such a power around a pole");
			enforce(has("root_power_shifted' ")==among("AxisRootPolePowerFirst"),c.name~" such a power with the closed term first");
			enforce(has("root_mul ")==among("AxisRootSquare","AxisRootPowerProduct"),c.name~" root times root");
			enforce(has("root_mul_left ")==among("AxisRootProduct","AxisRootSum","AxisRootMinus","AxisRootInverseSum","AxisRootPoleProduct","AxisRootPoleInverseProduct","AxisRootPoleInverseFirst","AxisRootScaleSquare"),c.name~" polynomial times root");
			enforce(has("root_mul_right ")==among("AxisRootPolynomial","AxisRootMixed","AxisRootInverseProduct","AxisRootDomainProduct","AxisRootScaleJoined"),c.name~" root times polynomial");
			enforce(has("root_add ")==among("AxisRootSum","AxisRootMixed","AxisRootInverseSum"),c.name~" sum of roots");
			enforce(has("root_add_left ")==among("AxisRootMixed","AxisRootSquare","AxisRootInverseSum","AxisRootInverseDomain","AxisRootDomain","AxisRootScaleSum","AxisRootScaleSquare","AxisRootScaleJoinedFirst"),c.name~" polynomial and root");
			enforce(has("root_add_right ")==among("AxisRootMinus"),c.name~" root and polynomial");
			// Factors that do not mention the axis.
			enforce(has("RootFraction.scale ")==scaled,c.name~" factor");
			enforce(has("RootFraction.root ")==scaled,c.name~" value under a factor");
			enforce(has("RootFraction.mul_left ")==scaled,c.name~" product with a factor");
			enforce(has("RootFraction.mul_right ")==among("AxisRootScaleGuarded"),c.name~" product with a factor behind");
			enforce(has("RootFraction.mul ")==among("AxisRootScaleSquare"),c.name~" product of roots next to a factor");
			enforce(has("RootFraction.polynomial ")==among("AxisRootScaleFactors","AxisRootScaleGuarded"),c.name~" polynomial next to a factor");
			// The guard of the domain around the mask, the domain of a
			// factor, and the pole.
			bool guardedFactor=among("AxisRootScaleSquare","AxisRootScaleGuarded","AxisRootScaleJoined","AxisRootScaleJoinedFirst","AxisRootScalePoleBounds");
			bool guarded=among("AxisRootInverseDomain","AxisRootDomain","AxisRootDomainProduct","AxisRootPoleBounds","AxisRootPoleInverseBounds");
			enforce(has("root_guard ")==guarded,c.name~" guard of the domain");
			enforce(has("RootFraction.guard ")==guardedFactor,c.name~" guard of the domain under a factor");
			enforce(has("MaskDomain.mask ")==(guarded||guardedFactor||among("AxisRootScaleDomain")),c.name~" domain around the mask");
			enforce(has("axis_nonnegative ")==among("AxisRootDomain","AxisRootDomainProduct","AxisRootScaleGuarded","AxisRootScaleJoined","AxisRootScaleJoinedFirst"),c.name~" domain of the root");
			enforce(has("axis_above ")==among("AxisRootInverseDomain"),c.name~" domain of the inverse of the root");
			enforce(has("shifted_nonnegative ")==among("AxisRootPoleBounds","AxisRootScaleSquare","AxisRootScalePoleBounds"),c.name~" domain of the root around the pole");
			enforce(has("shifted_above ")==among("AxisRootPoleInverseBounds"),c.name~" domain of the inverse around the pole");
			enforce(has("between_guard_integral ")==among("AxisRootScaleDomain","AxisRootScaleJoined","AxisRootScaleJoinedFirst"),c.name~" guard inside the mask of the bounds");
			enforce(has("guard_and_left ")==among("AxisRootScaleJoined"),c.name~" domain of the axis first");
			enforce(has("guard_and_right ")==among("AxisRootScaleJoinedFirst"),c.name~" domain of the factor first");
			enforce(has("shift_between ")==pole,c.name~" pole");
			enforce(has("polynomial_translate ")==among("AxisRootPoleProduct","AxisRootPoleInverseProduct","AxisRootPoleInverseFirst","AxisRootScaleSquare"),c.name~" polynomial around the pole");
			// A summand of a sum of pieces is this observation by itself.
			enforce(certificate.indexOf("Distribution.DensityProgram.observed_piece")<0,c.name~" summand without its value at a point");
			// A point of the guard where the value is undefined: nothing is observed.
			enforce((text=="undefined(ℝ)")==among("AxisRootAcross"),c.name~": "~text);
		}
		// A comparison of a number with the inverse of the axis is a bound of
		// the axis: the scalar simplifier solves it where the signs leave one
		// comparison of the axis. A positive number below the inverse, and a
		// negative one above it, say which sign the axis has; on the other
		// side, and with a term or a number in front of the inverse, the sign
		// is that of the mask around the comparison. The rules are those of
		// `InverseBounds.lean`. Where the comparison is missing at a point of
		// the weight, as at zero without a mask, the observation is missing,
		// whatever the rule makes of the comparison there.
		//
		// On the other side, a positive number above the inverse and a
		// negative one below it, the comparison holds for one sign of the
		// axis altogether and is a bound for the other: a disjunction. Under
		// a mask with one sign that is the bound or nothing. Around a pole
		// that the mask excludes it is two pieces; with the pole inside the
		// bounds the observation is missing.
		//
		// A term on the other side of a quotient gives the rules no sign to
		// go by. Such a comparison is solved as one of degree two is: it is
		// the disjunction of two cases by the sign of the inverse, each the
		// comparison of the products with the denominator,
		// `solve_quotient_left` and `solve_quotient_right` of
		// `DistributionInverseBound.lean`. All is missing where the
		// denominator is zero, as the comparison is. The simplifier drops
		// the case that a mask with one sign excludes, and the slope step
		// solves what remains for the axis, by the sign of the term. Around
		// a pole that the mask excludes both cases remain, and with the
		// pole inside the bounds the observation is missing. The quotient
		// is taken as it is written: a term in front of the inverse or
		// behind it, or the inverse alone; and the denominator is the axis
		// or a term of degree one in it with a rational slope. With a
		// number on the other side and a term in front, the cases are
		// bounds by a multiple of that term. A square under the inverse and
		// a summand beside the quotient keep their integral.
		if(c.name.indexOf("InverseBound")==0){
			bool among(string[] names...){ foreach(name;names) if(c.name==name) return true; return false; }
			bool rule(string name){ return certificate.indexOf("Generated.r_real_"~name~" ")>=0; }
			bool term=c.name.indexOf("InverseBoundTerm")==0||among("InverseBoundApartTerm");
			bool retained=among("InverseBoundTermSquare","InverseBoundTermOffset");
			enforce((text.indexOf("∫")>=0)==retained,c.name~": "~text);
			enforce((text=="undefined(ℝ)")==among("InverseBoundPoint","InverseBoundAcross","InverseBoundTermAcross"),c.name~": "~text);
			// With a term, the rules see the comparisons of the result, which
			// have the term where the cases above have the axis.
			if(!term){
				enforce(rule("inverse_le_positive_bound")==among("InverseBoundApart","InverseBoundApartScaled","InverseBoundAcross"),c.name~" positive number above the inverse");
				enforce(rule("inverse_lt_positive_bound")==among("InverseBoundApartStrict"),c.name~" positive number strictly above the inverse");
				enforce(rule("lt_inverse_negative_bound")==among("InverseBoundApartNegative"),c.name~" negative number strictly below the inverse");
				enforce(rule("le_inverse_negative_bound")==among("InverseBoundApartBelow"),c.name~" negative number below the inverse");
				enforce(rule("le_inverse_positive_bound")==among("InverseBound","InverseBoundCompeting","InverseBoundPoint"),c.name~" positive number below the inverse");
				enforce(rule("lt_inverse_positive_bound")==among("InverseBoundStrict"),c.name~" positive number strictly below the inverse");
				enforce(rule("inverse_le_negative_bound")==among("InverseBoundNegative"),c.name~" negative number above the inverse");
				enforce(rule("quotient_le_bound")==among("InverseBoundBelow","InverseBoundQuotient"),c.name~" inverse of a positive axis below a number");
				enforce(rule("le_quotient_bound")==among("InverseBoundScaled"),c.name~" number below a multiple of the inverse");
				enforce(rule("negative_lt_quotient_bound")==among("InverseBoundScaledNegative"),c.name~" number below a multiple of the inverse of a negative axis");
			}
			enum src="Distribution.StepSource.";
			bool has(string evidence){ return certificate.indexOf(src~evidence)>=0; }
			bool solved=term&&!retained&&!among("InverseBoundTermAcross"),both=among("InverseBoundTermBoth");
			bool onRight=among("InverseBoundTerm","InverseBoundTermMoment","InverseBoundTermRate","InverseBoundTermFunction","InverseBoundTermPartial","InverseBoundTermShifted")||both;
			bool alone=among("InverseBoundTerm","InverseBoundTermStrict","InverseBoundTermNegative","InverseBoundTermMoment","InverseBoundTermRate","InverseBoundTermFunction",
				"InverseBoundTermShifted","InverseBoundApartTerm")||both;
			bool behind=among("InverseBoundTermBehind"),number=among("InverseBoundTermNumber"),apart=among("InverseBoundApartTerm")||number;
			enforce(has("solve_quotient_left ")==(solved&&(!onRight||both)),c.name~" quotient on the left of a term");
			enforce(has("solve_quotient_right ")==onRight,c.name~" quotient on the right of a term");
			enforce(has("solve_quotient_left true ")==among("InverseBoundTermStrict"),c.name~" quotient strictly below a term");
			enforce(has("solve_quotient_right true ")==among("InverseBoundTermRate"),c.name~" term strictly below a quotient");
			enforce(has("Quotient.bare ")==alone,c.name~" inverse alone");
			enforce(has("Quotient.right ")==behind,c.name~" term behind the inverse");
			enforce(has("Quotient.left ")==(solved&&!alone&&!behind),c.name~" term in front of the inverse");
			enforce(has("Exclusive.or ")==apart,c.name~" both signs of the denominator");
			enforce(has("Exclusive.signs ")==(solved&&!number),c.name~" the signs of the term");
			enforce((has("solve_left ")&&has("solve_right "))==number,c.name~" bounds by a multiple of the term in front");
		}
		// A comparison of an exponential or a logarithm that mentions the
		// axis with a side that does not is solved for what the function is
		// of, with the comparisons of degree one and two: `solve_exp_left`,
		// `solve_exp_right`, `solve_log_left` and `solve_log_right` of
		// `DistributionExponentialBound.lean`. An exponential is below a
		// side that is positive where its argument is below the logarithm of
		// that side, and a logarithm is below a side where its argument is
		// below the exponential of that side. A power of a positive number
		// is the exponential of its exponent times the logarithm of the
		// number, `solve_power_left` and `solve_power_right`, and the
		// simplifier knows the sign of that logarithm. What is left is a
		// comparison of the argument, which is solved for the axis in its
		// turn: of degree one, of degree two, a quotient. The function may
		// have a rational factor and summands that do not mention the axis;
		// then the comparison is first one of the value of the function
		// alone, `solve_value_left` and the like, a negative factor turning
		// it round. A logarithm that is missing on a part of the weight
		// leaves the observation missing. A factor that is a term, the
		// square of a logarithm, a power with a term for its base and the
		// axis on the other side as well keep their integral.
		if(c.name.indexOf("ExpBound")==0||c.name.indexOf("LogBound")==0){
			enum src="Distribution.StepSource.";
			bool among(string[] names...){ foreach(name;names) if(c.name==name) return true; return false; }
			bool has(string evidence){ return certificate.indexOf(src~evidence)>=0; }
			bool exponential=c.name.indexOf("ExpBound")==0;
			bool retained=among("ExpBoundFactor","ExpBoundAxis","ExpBoundPowerBase","LogBoundFactor","LogBoundSquared");
			bool missing=among("LogBoundDomain");
			enforce((text.indexOf("∫")>=0)==retained,c.name~": "~text);
			enforce((text=="undefined(ℝ)")==missing,c.name~": "~text);
			bool solved=!retained&&!missing;
			bool power=c.name.indexOf("ExpBoundPower")==0;
			bool right=among("ExpBoundBelow","ExpBoundBelowStrict","ExpBoundScaled","ExpBoundPowerBelow","LogBoundBelow","LogBoundNegated","LogBoundMoment");
			bool both=among("ExpBoundBoth","LogBoundBoth");
			enforce(has("solve_exp_left ")==(exponential&&!power&&solved&&(!right||both)),c.name~" exponential below a side");
			enforce(has("solve_exp_right ")==(exponential&&!power&&(right||both)),c.name~" side below an exponential");
			enforce(has("solve_power_left ")==(power&&solved&&!right),c.name~" power of a number below a side");
			enforce(has("solve_power_right ")==(power&&right),c.name~" side below a power of a number");
			enforce(has("Exclusive.signs ")==(power&&solved||among("ExpBoundInverse")),c.name~" the signs of a slope that is a term");
			enforce(has("solve_log_left ")==(!exponential&&solved&&(!right||both)),c.name~" logarithm below a side");
			enforce(has("solve_log_right ")==(!exponential&&(right||both)),c.name~" side below a logarithm");
			enforce((has("solve_exp_left true ")||has("solve_exp_right true ")||has("solve_log_left true ")||has("solve_log_right true "))==
				among("ExpBoundStrict","ExpBoundBelowStrict","ExpBoundScaled","LogBoundBelow","LogBoundOffset"),c.name~" strict comparison");
			enforce(has("solve_power_right true ")==among("ExpBoundPowerBelow"),c.name~" strict comparison with a power of a number");
			// The value of the function alone, behind a factor or a summand.
			bool negated=among("LogBoundNegated","LogBoundNegatedBelow","LogBoundMoment","LogBoundOffset")||among("LogBoundBoth");
			bool alone=among("ExpBoundOffset","ExpBoundScaled","ExpBoundPowerOffset","LogBoundScaled","LogBoundProduct","LogBoundSum","LogBoundSquare");
			enforce((has("solve_value_left ")||has("solve_value_right "))==alone,c.name~" value with a positive factor");
			enforce((has("solve_value_left_neg ")||has("solve_value_right_neg "))==negated,c.name~" value with a negative factor");
			enforce(has("ValueLinear.value ")==(alone||negated),c.name~" value of the function");
			enforce(has("ValueLinear.scale ")==(negated||among("ExpBoundScaled","LogBoundScaled","LogBoundSquare")),c.name~" rational factor");
			enforce(has("ValueLinear.add_right ")==among("ExpBoundOffset","ExpBoundScaled","ExpBoundPowerOffset","LogBoundProduct","LogBoundOffset","LogBoundSum"),c.name~" summand beside the function");
			// What is left is solved for the axis in its turn.
			enforce(has("solve_square_left ")==among("ExpBoundSquare"),c.name~" square under the exponential");
			enforce(has("solve_quotient_left ")==among("ExpBoundInverse"),c.name~" inverse under the exponential");
		}
		// A summand that does not mention the axis, in front of such a
		// quotient or logarithm between two bounds. The bounds are a bounded
		// set, so the sum is integrable exactly where the other summand is,
		// and it is defined exactly where both are: inside the mask of the
		// bounds the term adds its multiple by their distance to the
		// observation of the other summand, whatever that is. Under the
		// guard of the domain of the other summand the term comes out of
		// that guard first; a domain of the term is a guard inside the
		// mask. Beyond one bound the sum is not integrable and keeps its
		// integral. A term inside a longer sum is not in front: there the
		// mask goes under the sum, as below.
		if(c.name.indexOf("Summand")==0){
			enum src="Distribution.StepSource.";
			bool among(string[] names...){ foreach(name;names) if(c.name==name) return true; return false; }
			bool has(string evidence){ return certificate.indexOf(src~evidence)>=0; }
			bool retained=among("SummandAbove");
			bool guarded=among("SummandBounds","SummandQuotientBounds","SummandScale","SummandPoleStrict");
			// A sum under a product has its mask and its factors under it instead.
			bool spread=among("SummandNested");
			enforce(has("between_add_constant ")==(!retained&&!spread),c.name~" summand that is a term");
			enforce((text.indexOf("∫")>=0)==retained,c.name~": "~text);
			enforce(has("value_add_comm ")==(!retained&&!guarded&&!spread),c.name~" term in front");
			enforce(has("guard_add_first ")==guarded,c.name~" term under the guard of a domain");
			enforce(has("between_guard_integral ")==among("SummandDomain"),c.name~" domain of the term");
			enforce(has("shift_between ")==among("SummandPole","SummandPoleStrict"),c.name~" pole");
			bool logarithm=among("Summand","SummandBounds","SummandPoleStrict","SummandDomain","SummandFunction")||spread;
			enforce(has("log_between ")==logarithm,c.name~" logarithm next to the term");
			enforce(has("ratio_between ")==among("SummandQuotient","SummandQuotientBounds","SummandPole"),c.name~" quotient next to the term");
			enforce(has("ratio_between_scaled_plain ")==among("SummandScale"),c.name~" quotient under a factor next to the term");
		}
		// Several bounds of the axis on one side. A guard is evaluated from
		// the left, so a bound whose term is missing makes the weight
		// missing only where the comparisons before it hold. Two bounds on
		// one side at the front: the observation with the first under the
		// test that the first implies the second, plus that with the second
		// under the negation; a half-line is never empty. A third bound
		// after a lower and an upper one: the same for it and the bound on
		// its side, under the test that the first two leave a point, since
		// otherwise the observation is a zero whatever the third term is.
		// Each case has one bound less, and a guard with more bounds takes
		// as many steps. The weights are the masks of their comparisons
		// around the same rest, by the structure of the guard: a
		// conjunction however it is nested, masks of masks below a binder,
		// the cast of a bracket, or a mask under the guard of its domain.
		// A case that has no closed form keeps the whole integral: a
		// curvature that is a term, a half-line of infinite length. A pole
		// between the bounds leaves no value where they reach it.
		if(c.name.indexOf("Competing")==0){
			enum program="Distribution.DensityProgram.",src="Distribution.StepSource.";
			bool among(string[] names...){ foreach(name;names) if(c.name==name) return true; return false; }
			bool has(string evidence){ return certificate.indexOf(evidence)>=0; }
			bool retained=among("CompetingCurvature","CompetingUnbounded");
			enforce((text.indexOf("∫")>=0)==retained,c.name~": "~text);
			bool sameLower=among("CompetingHalfLine","CompetingSameSideLower","CompetingDomainHalfLine","CompetingRateHalfLine","CompetingFunctionHalfLine");
			bool sameUpper=among("CompetingBelow","CompetingSameSide","CompetingSameSideUnit","CompetingDomainSameSide");
			enforce(has(program~"mass_same_side true ")==sameLower,c.name~" two lower bounds");
			enforce(has(program~"mass_same_side false ")==sameUpper,c.name~" two upper bounds");
			bool upperFirst=among("CompetingUpperFirst","CompetingUpperFirstLower");
			bool third=!retained&&!sameLower&&!sameUpper&&!upperFirst;
			bool lowerThird=among("CompetingLower","CompetingStrictLower","CompetingFour","CompetingFourValue","CompetingDomainFour");
			enforce(has(program~"mass_third_second true ")==(third&&!among("CompetingLower","CompetingStrictLower")),c.name~" third bound from above");
			enforce(has(program~"mass_third_first true ")==lowerThird,c.name~" third bound from below");
			enforce(has(program~"mass_third_second false ")==among("CompetingUpperFirstLower"),c.name~" third bound from below after an upper one");
			enforce(has(program~"mass_third_first false ")==among("CompetingUpperFirst"),c.name~" third bound from above after an upper one");
			bool bracket=among("Competing","CompetingLower","CompetingStrict","CompetingFour","CompetingSameSideUnit");
			bool domain=among("CompetingDomain","CompetingDomainSameSide","CompetingDomainFour","CompetingDomainHalfLine");
			enforce(has(src~"Masks.bracket ")==bracket,c.name~" cast of a bracket");
			enforce(has(src~"Masks.under ")==domain,c.name~" mask under its domain");
			enforce(has(src~"Masks.under_last ")==domain,c.name~" value under its domain");
			enforce(has(src~"Masks.mask ")==(!retained&&!bracket&&!domain),c.name~" mask of a value");
			bool nested=among("CompetingFunction","CompetingFunctionValue","CompetingFunctionHalfLine","CompetingNested","CompetingNestedValue");
			enforce(has(src~"Conjunction.and ")==among("CompetingFunction","CompetingNested"),c.name~" conjunction nested to the left");
			if(among("CompetingFunctionValue","CompetingFunctionHalfLine","CompetingNestedValue"))
				enforce(has(src~"Masks.mask ("~src~"Conjunction.one "),c.name~" masks of masks");
			enforce(has(src~"Conjunction.cons ")!=(retained||domain||among("CompetingFunctionHalfLine")),c.name~" conjunction nested to the right");
			enforce(has(program~"mass_guard ")==among("CompetingGuard"),c.name~" guard that does not mention the axis");
		}
		// The cast of a bracket of a rational number: the simplifier keeps a
		// constant under a mask in the least sort that has it, a natural
		// number below all three casts to the reals, an integer below two
		// and a rational below one. Each is the real mask of that number, a
		// constant polynomial, and is observed as a polynomial is between
		// two bounds. The rules that take a comparison out of a guard see
		// through the casts that are there. Below a binder the mask is real
		// and was observed before. Beyond a single bound nothing is observed.
		if(c.name.indexOf("Bracket")==0){
			enum src="Distribution.StepSource.";
			bool among(string[] names...){ foreach(name;names) if(c.name==name) return true; return false; }
			bool has(string evidence){ return certificate.indexOf(src~evidence)>=0; }
			bool retained=among("BracketUnbounded");
			enforce((text.indexOf("∫")>=0)==retained,c.name~": "~text);
			bool natural=among("BracketNatural","BracketGuard","BracketCompetingNatural","BracketSolved");
			bool integer=among("BracketInteger","BracketGuardInteger","BracketCompetingInteger");
			bool rational=among("BracketRational","BracketStrict","BracketGuardRational","BracketCompeting");
			enforce(has("bracket_natural ")==natural,c.name~" natural number below three casts");
			enforce(has("bracket_integer ")==integer,c.name~" integer below two casts");
			enforce(has("bracket_rational ")==rational,c.name~" rational below one cast");
			enforce(has("polynomial_constant ")!=retained,c.name~" constant polynomial");
			enforce(has("cast_mask_and ")==among("BracketGuard"),c.name~" guard out of three casts");
			enforce(has("cast_mask_and_integer ")==among("BracketGuardInteger"),c.name~" guard out of two casts");
			enforce(has("cast_mask_and_rational ")==among("BracketGuardRational"),c.name~" guard out of one cast");
			enforce(has("Masks.bracket ")==among("BracketCompetingNatural"),c.name~" bounds that compete below three casts");
			enforce(has("Masks.bracket_integer ")==among("BracketCompetingInteger"),c.name~" bounds that compete below two casts");
			enforce(has("Masks.bracket_rational ")==among("BracketCompeting"),c.name~" bounds that compete below one cast");
			enforce(has("solve_left ")==among("BracketSolved"),c.name~" comparison solved below the casts");
			if(among("BracketFunction")) enforce(certificate.indexOf("Distribution.DensityProgram.presentation_mass_interval")>=0,c.name~" real mask below a binder");
		}
		// A sum of brackets: the simplifier keeps it in the least sort that has
		// its numbers, a sum of natural numbers below all three casts to the
		// reals, of integers below two, of rationals below one, also under a
		// mask that the summands share. The casts are additive and commute
		// with a mask for every definedness pattern, so the weight is the sum
		// of the casts of the summands at every point: the brackets of
		// numbers, each an observation between bounds of its own. Under a
		// common mask that mask goes under the sum first, and so does a factor
		// of the sum; the bounds of a summand may then compete. A summand
		// beyond a single bound keeps the integral.
		if(c.name.indexOf("CastSum")==0){
			enum src="Distribution.StepSource.";
			bool among(string[] names...){ foreach(name;names) if(c.name==name) return true; return false; }
			bool has(string evidence){ return certificate.indexOf(src~evidence)>=0; }
			bool retained=among("CastSumUnbounded");
			enforce((text.indexOf("∫")>=0)==retained,c.name~": "~text);
			enforce((certificate.indexOf("Distribution.DensityProgram.presentation_mass_pieces")>=0)!=retained,c.name~" sum of observations");
			enforce(has("cast_add_natural ")==among("CastSum","CastSumThree","CastSumCompeting","CastSumClosed","CastSumMany","CastSumOne","CastSumMixed","CastSumBound","CastSumWeight","CastSumExponential","CastSumHalfLine"),c.name~" sum of natural numbers below three casts");
			enforce(has("cast_add_integer ")==among("CastSumInteger","CastSumCompetingInteger"),c.name~" sum of integers below two casts");
			enforce(has("cast_add_rational ")==among("CastSumRational","CastSumMixed"),c.name~" sum of rationals below one cast");
			bool common=!retained&&!among("CastSumThree","CastSumInteger","CastSumClosed");
			enforce((certificate.indexOf("Distribution.DensityProgram.mass_pointwise")>=0)==common,c.name~" mask that the summands share");
			enforce((certificate.indexOf("Value.mul_add ")>=0)==among("CastSumWeight","CastSumExponential","CastSumHalfLine"),c.name~" factor of the sum");
			enforce(has("third_second_piece ")==among("CastSumRational","CastSumCompeting","CastSumCompetingInteger","CastSumMany","CastSumOne","CastSumMixed","CastSumBound","CastSumWeight"),c.name~" bounds of a summand that compete");
			enforce(has("same_side_piece ")==among("CastSumHalfLine"),c.name~" bounds of a summand on one side");
		}
		// A bound whose term is not total, behind other bounds: `[x≤log(a)]`,
		// `[x≤1/a]`, `[x≤sqrt(a)]`. The term is asked for only where the bounds
		// in front hold, and the domain of the weight says so: the negations
		// of those bounds, or the domain of the term, which does not mention
		// the axis. That guard leaves the observation as the guard by the
		// domain of the term, under the test that the bounds in front leave a
		// point: behind a single bound that its term exists, behind a lower
		// and an upper one the test of a third bound. The same shape has the
		// domain of a value that the interval does not read: a sum under its
		// bounds, with such a term in a summand or with a value that is not
		// total. There the guard leaves first, and the summands under the
		// bounds are observed one by one, each under the guard of its own
		// domain. A second such term and one together with the domain of the
		// value have a domain that is no longer of that shape: there the
		// weight is observed without its guard, as below, and the domain of
		// the value stays around what the simplifier makes of it.
		// A sum of summands with bounds of their own is under one guard for
		// the simplifier; its summands are apart as below.
		if(c.name.indexOf("TermDomain")==0){
			bool among(string[] names...){ foreach(name;names) if(c.name=="TermDomain"~name) return true; return false; }
			bool has(string evidence){ return certificate.indexOf(evidence)>=0; }
			bool own=among("Two","Value");
			enforce(text.indexOf("∫")<0,c.name~": "~text);
			enforce(has("Distribution.StepSource.guard_domain ")==own,c.name~" guard that is the domain of the weight");
			if(own) enforce(text.indexOf("guard(0<a∧a<1∨")==0&&has(".guardTrue "),c.name~" domain of the value as the simplifier writes it");
			bool between=c.name.indexOf("TermDomainBetween")==0||among("SumBetween","SumValue");
			enforce(has("Distribution.StepSource.between_domain_piece ")==among("SumBetween","SumValue","SumApart"),c.name~" domain of a term of a summand behind two bounds");
			enforce(has("Distribution.StepSource.beyond_domain_piece ")==among("Sum"),c.name~" domain of a term of a summand behind a bound");
			enforce(has("Distribution.DensityProgram.mass_between_domain ")==between,c.name~" domain of a term behind a lower and an upper bound");
			enforce(has("Distribution.DensityProgram.mass_beyond_domain ")==(!between&&!own&&!among("SumApart")),c.name~" domain of a term behind a single bound");
		}
		// A guard that is the domain of the weight under it, as the simplifier
		// writes that domain. Such a guard says nothing: the guarded weight
		// is missing where the weight is, and is the weight elsewhere. The
		// simplifier leaves a value that may be missing under the guard of
		// its domain, and the steps read that guard by its shape: the
		// negations of the bounds in their order, then one condition. A
		// guard that is written otherwise is read by none of them. A
		// negation that implies the rest has left it: around `[a≤x∧x≤1]·x⁻¹`
		// it is `x<a∨x≠0`, since `1<x` implies `x≠0`; so around a logarithm,
		// a root and the inverse of one, and with a third bound. And the
		// domain of a term of a bound stands behind as many bounds as are in
		// front of that one, or there are two such terms. There the
		// observation of the weight without the guard is taken, where that
		// can be observed and no other step applies, by the certificate that
		// the guard is the domain, or the normal form of it. The steps are
		// taken at that weight as it stands, since the simplifier would put
		// the guard back; what they leave is normalized as ever, with its
		// guards, and takes the step again where it needs it. The value has
		// no guard around what may be missing in it: a bound that is `log(b)`
		// is there as it is. Where the simplifier then fills that in, the
		// domain of the value stays around it, as for the value of an
		// application; and it is written as the simplifier writes it, which
		// is how it is read again. A guard that is not the domain of what is
		// under it stays, as the one that still has the point of an
		// exclusion that has left the mask; and so does one around a weight
		// that is not observed without it.
		if(c.name.indexOf("OwnDomain")==0){
			bool among(string[] names...){ foreach(name;names) if(c.name=="OwnDomain"~name) return true; return false; }
			bool has(string evidence){ return certificate.indexOf(evidence)>=0; }
			bool retained=among("Excluded","Pole","Rate"),applied=among("Applied");
			enforce((text.indexOf("∫")>=0)==retained,c.name~": "~text);
			enforce(has("Distribution.StepSource.guard_domain ")==(!retained&&!applied),c.name~" guard that is the domain of the weight");
			bool written=among("Terms","TermsMoment","Inverses");
			enforce(has(") (Value.refines_refl (n")==(!retained&&!applied&&!written),c.name~" guard that is the domain as it stands");
			enforce(has("Distribution.DensityProgram.mass_pointwise ")==(!retained&&!applied),c.name~" the same weight at every point");
			enforce(has("Distribution.StepSource.ratio_between")==among("","Square","Constant","Three"),c.name~" quotient between bounds");
			enforce(has("Distribution.StepSource.log_between ")==among("Logarithm","Moment"),c.name~" logarithm between bounds");
			enforce(has("Distribution.StepSource.root_between ")==among("Root","InverseRoot"),c.name~" root between bounds");
			enforce(has("Distribution.DensityProgram.mass_same_side ")==among("Term"),c.name~" two bounds on one side in front of the term");
			enforce(has("Distribution.DensityProgram.mass_third_")==among("Three","TermFour"),c.name~" third bound");
			// The domain of the value, around what the simplifier makes of it.
			enforce((text.indexOf("guard(")==0)==(among("Terms","TermsMoment")||applied),c.name~" domain of the value");
			if(applied){ import std.string:count; enforce(certificate.count(".scalarSimplify ")==2&&has(".guardTrue "),c.name~" domain as the simplifier writes it"); }
		}
		// A sum of values of two kinds under one mask: `log(x)+(x+1)⁻¹`.
		// The steps observe a value of one kind, a polynomial, a polynomial
		// times an exponential, a quotient, a logarithm, a root; and a sum
		// with a masked summand goes summand by summand. A sum under one
		// mask stayed where its summands are of several kinds: a quotient
		// with a factor beside a polynomial, two poles, a root beside its
		// inverse. Where no step applies the mask goes under such a sum as
		// well, `[g]·(a+b)` is `[g]·a+[g]·b` at every point, and each
		// summand is observed by itself as a summand of a sum of
		// observations is: each adds by its structure, see `Tame` below.
		// The simplifier puts a mask that the summands
		// share back in front, so the steps are taken at the sum as it
		// stands, as they are at a weight without the guard that is its
		// domain; and after that one, where a bound is a term. A product
		// with a sum is multiplied out first, as it is for a sum of one
		// kind. A summand that the simplifier has rewritten stands under
		// the guard of its own domain, and is what is under it: so two
		// quotients between bounds that are terms add. A summand that is
		// not observed keeps the integral, a product of two logarithms.
		if(c.name.indexOf("EverySum")==0){
			enum src="Distribution.StepSource.",program="Distribution.DensityProgram.";
			bool among(string[] names...){ foreach(name;names) if(c.name=="EverySum"~name) return true; return false; }
			bool has(string evidence){ return certificate.indexOf(evidence)>=0; }
			bool retained=among("Other"),rest=false,own=among("Rest","Rests");
			enforce((text.indexOf("∫")>=0)==retained,c.name~": "~text);
			enforce(has("Value.mask_add ")!=retained,c.name~" mask under the sum");
			enforce(has(program~"mass_pointwise ")!=retained,c.name~" the same weight at every point");
			enforce(has(program~"presentation_mass_pieces")==(!retained&&!rest),c.name~" sum of observations");
			enforce(has(program~"presentation_mass_rest")==rest,c.name~" rest beside an observation");
			enforce(has(src~"guard_domain ")==own,c.name~" guard that is the domain of a summand");
			enforce(has(src~"Piece.of_domain ")==own,c.name~" summand under the guard of its domain");
			// Each summand by its kind.
			enforce(has(src~"log_between")==among("","Scales","Root","Exponential","Product","Factor","Strict","Bound"),c.name~" logarithm between bounds");
			enforce(has(src~"ratio_between")==among("","Quotients","Poles","Three","Sine","Factor","Bound","Rest","Rests","Function","Inner"),c.name~" quotient between bounds");
			enforce(has(src~"ratio_above")==among("HalfLine"),c.name~" quotient above a bound");
			enforce(has(src~"root_between")==among("Root","Strict"),c.name~" root between bounds");
			enforce(has(src~"shift_between ")==among("","Poles","Factor","Bound"),c.name~" pole");
			enforce(has("interval_piece")==among("Scales","Exponential","Three","Sine","Rest","Rests","Function","Inner"),c.name~" term between bounds");
			enforce(has("halfline_piece")==among("HalfLine"),c.name~" term beyond a bound");
			enforce(has(".lamOpened ")==among("Function","Inner"),c.name~" variable of a function as a parameter");
		}
		// A polynomial in the logarithm of the axis whose coefficients are
		// polynomials in the axis, over a power of the axis, between two
		// bounds: sums, products and natural powers of the values above
		// and of quotients by a power of the axis. The certificate has the
		// value by its structure, then in lowest terms, which the kernel
		// compares; and the kernel differentiates the antiderivative.
		// Over no power the value is integrable next to zero and observed
		// as a logarithm is: its antiderivative `x·Σ T_k(x)·log(x)^k`
		// stands under the guard that the lower bound is positive, or not
		// negative where it is strict, and factors that do not mention the
		// axis stand in front. Over a power the antiderivative is
		// `Σ S_k(x)·log(x)^k / x^M`, unbounded next to zero, and the value
		// is not integrable there: the guard is that the lower bound is
		// positive, and between zero and a number nothing is observed.
		// Under factors that is so where the lower bound is not strict or
		// a number above zero, as a factor of zero would be integrable
		// next to zero; between a strict bound that is a term and another
		// the integral stays. The logarithm may be that of the axis minus
		// a rational pole. Logarithms around two poles, another pole
		// below the value, a single bound and a seventeenth power keep
		// their integral. Two summands over the axis of which one is
		// under a factor add between bounds that are not strict.
		if(c.name.indexOf("LogPower")==0||c.name=="LogarithmSquare"||c.name=="LogarithmQuotient"){
			enum src="Distribution.StepSource.";
			bool among(string[] names...){ foreach(name;names) if(c.name=="LogPower"~name) return true; return false; }
			bool has(string evidence){ return certificate.indexOf(src~evidence)>=0; }
			bool retained=among("OverScaleStrict","TwoPoles","OtherPole","Above","Seventeenth");
			bool over=c.name.indexOf("LogPowerOver")==0&&!retained||c.name=="LogarithmQuotient";
			bool scaled=!retained&&c.name.indexOf("Scale")>=0;
			enforce((text.indexOf("∫")>=0)==retained,c.name~": "~text);
			enforce((text=="undefined(ℝ)")==among("Closed","Across","OverZero","OverClosed"),c.name~": "~text);
			enforce(has("logpow_between"~(scaled?"_scaled ":" "))==(!retained&&!over),c.name~" antiderivative that continues at zero");
			enforce(has("logratio_between"~(scaled?"_scaled ":" "))==over,c.name~" antiderivative over a power");
			enforce(has("LogPower.congr ")!=retained,c.name~" lowest terms");
			enforce(has("LogRows.cons ")!=retained,c.name~" rows of the antiderivative");
			// The evidence follows the structure of the value.
			enforce(has("LogPower.log ")!=retained,c.name~" logarithm");
			enforce(has("LogPower.pow ")==(c.name=="LogarithmSquare"||among("","Zero","Cube","Closed","Across","Polynomial","Ninth","Bounds","Strict","Scale","ScaleStrict",
				"Constant","Pole","PoleBounds","Multiple","Function","Terms","Over","OverSumSquare","OverMixed","OverCompeting","OverPole")),c.name~" power");
			enforce(has("LogPower.add ")==among("OverSum","OverSumBound","OverSumSquare"),c.name~" sum");
			enforce(has("LogPower.ratio ")==over,c.name~" quotient by a power of the axis");
			enforce(has("LogPower.polynomial ")==among("Polynomial","Terms","OverMixed"),c.name~" polynomial");
			enforce(has("LogPower.scale ")==scaled,c.name~" factor");
			// The guard of the domain around the mask, the pole, a summand
			// that is a term, and a strict lower bound under a factor.
			enforce(has("LogPower.guard ")==among("PoleBounds"),c.name~" guard of the domain");
			enforce(has("shift_between ")==among("Pole","PoleBounds","OverPole","OverScalePole"),c.name~" pole");
			enforce(has("between_add_constant ")==among("Constant"),c.name~" summand that is a term");
			enforce(has("above_closed ")==among("OverScaleClosed","OverScalePole"),c.name~" lower bound that is a number");
			// Summands of two kinds are observed one by one, as above.
			enforce((certificate.indexOf("Distribution.DensityProgram.presentation_mass_pieces")>=0)==among("Multiple","Terms","OverDifference","OverTerms"),c.name~" sum of observations");
			enforce(has("between_piece ")==among("Multiple","Terms","OverDifference","OverTerms"),c.name~" summands that add");
		}
		// The axis moved to a pole that is a term. A logarithm, a root and
		// an inverse are observed around the axis or around a rational
		// number, and `log(a-x)`, `sqrt(1-x)`, `1/(x+a)` are none of these
		// as they stand. `x ↦ a-x` and `x ↦ x+a` map the Lebesgue measure
		// to itself, so the mass of a weight is that of the weight with
		// `a-y`, or with `y-a`, for its axis, for every definedness
		// pattern of the weight; and there the logarithm is that of the
		// axis. The term `a` does not mention the axis and is defined
		// everywhere; several such summands make one term. The step is
		// tried last, where no other applies, and it is taken only if the
		// simplifier then writes a weight without such a value that can
		// be observed: the weight moved back would be the first again.
		// The certificate names the weight and the term, and the checker
		// computes the new weight from them by substitution, as for an
		// application. A sum is spread first where its other summands
		// are observed, so that only the summand around the term is
		// moved; under a second integral the term may be the outer axis.
		// Bounds that compete are cases before or after the step. With
		// another rational slope, `c·x+a`, the axis is `(y-a)/c`, which
		// scales the Lebesgue measure: the weight there has the factor
		// `1/|c|`, under the guard of its domain where it has one, and
		// the pole may then be a number or absent, as in `sqrt(2·x)`. A
		// slope that is a term, two slopes, a term that may be missing,
		// two such terms in a sum, and a product with a logarithm of the
		// axis, with the axis between bounds or with an exponential keep
		// their integral.
		if(c.name.indexOf("MovedAxis")==0){
			enum src="Distribution.StepSource.";
			bool among(string[] names...){ foreach(name;names) if(c.name=="MovedAxis"~name) return true; return false; }
			bool has(string evidence){ return certificate.indexOf(evidence)>=0; }
			bool retained=among("SlopeTwo","SlopeTerm","Partial","Two","Product","Exponential");
			bool shifted=c.name.indexOf("MovedAxisShift")==0,scaled=c.name.indexOf("MovedAxisSlope")==0&&!retained;
			enforce((text.indexOf("∫")>=0)==retained,c.name~": "~text);
			enforce(has(".massReflected ")==(!retained&&!shifted&&!scaled),c.name~" axis reflected at the term");
			enforce(has(".massShifted ")==shifted,c.name~" axis moved by the term");
			// With a slope: the factor at the value, under the guard of the
			// domain where the weight has one.
			bool guarded=among("Slope","SlopeShift","SlopeHalf","SlopeBounds","SlopeFactor","SlopeInverse");
			enforce(has(".massScaled ")==(scaled&&!guarded),c.name~" axis scaled");
			enforce(has(".massScaledGuarded ")==guarded,c.name~" axis scaled under a guard");
			enforce(has("(of_decide_eq_true rfl) (of_decide_eq_true rfl) QSym.BindingScalar")==scaled,c.name~" slope and its absolute value");
			enforce(has("DomainCertificate.domain_correct (fun _ => rfl)")!=retained,c.name~" term that is defined");
			// What is then observed is a value of the axis itself.
			enforce(has(src~"log_between")==among("","Origin","Factor","Terms","Competing","Shift","ShiftBelow","Sum","SumNumber","Nested","Uniform","UniformProduct","UniformTerms","Times",
				"Slope","SlopeNumber","SlopeShift","SlopeHalf","SlopeBounds","SlopeFactor","SlopeSum","SlopeProduct","SlopeNested"),c.name~" logarithm");
			enforce(has(src~"logpow_between")==among("LogSquare","ShiftLogSquare","SlopeLogSquare"),c.name~" power of the logarithm");
			enforce(has(src~"logratio_between")==among("Quotient"),c.name~" logarithm over the axis");
			enforce(has(src~"root_between")==among("Root","RootProduct","InverseRoot","ShiftRoot","SlopeRoot","SlopeMultiple"),c.name~" root");
			enforce(has(src~"ratio_between")==among("Inverse","ShiftInverse","ShiftSquare","SlopeInverse"),c.name~" quotient");
			// A pole that is a number is one where a summand or the outer
			// integral has it.
			enforce(has(src~"shift_between ")==among("SumNumber","Nested","SlopeNested"),c.name~" pole that is a number");
			// The other summands stay where they are.
			enforce(has("Distribution.DensityProgram.presentation_mass_rest")==among("Sum","SumNumber","SlopeSum"),c.name~" rest beside an observation");
			// The summands of the weight at the moved axis add, each by its
			// structure: the axis times the logarithm, `(a-y)·log(y)`.
			enforce(has(src~"between_piece ")==among("Times","SumNumber","Nested","SlopeNested"),c.name~" summands that add");
		}
		// Summands that add by their structure. An observation that may be
		// missing where its weight is defined adds where it is missing only
		// where the weight is undefined at a point. That is so for a value
		// that is integrable between any two points between which it is
		// defined everywhere: a logarithm, a power of one, a root and the
		// inverse of a root between any two bounds, strict or not, since
		// they are integrable next to their pole; and a quotient by a power
		// of the axis between bounds that are not strict, or a power of the
		// logarithm over one above a bound that is not strict, since there
		// the pole is a point of the guard or away from it. Such a summand
		// needs no value at a point, and its bounds may be terms. So a sum
		// of them is observed summand by summand, beside a polynomial, an
		// exponential or one rest: under one mask or each under its own,
		// between bounds that compete, in a function, in an integral, at
		// the axis moved to a pole. Around a rational pole, beside a term
		// and under a guard that does not mention the axis the value is
		// such a one as well. A summand under the guard of its own domain,
		// as the simplifier leaves one that it has rewritten, is what is
		// under the guard, however the guard is written: `x<a∨x≠0` around
		// `[a≤x∧x≤1]·c·x⁻¹`, where the negation of the upper bound has left
		// it. A pole between the bounds leaves nothing. What stays: two
		// summands over the axis above a strict bound, where the summands
		// are not integrable next to the pole and their sum may be.
		if(c.name.indexOf("Tame")==0){
			enum src="Distribution.StepSource.",program="Distribution.DensityProgram.";
			bool among(string[] names...){ foreach(name;names) if(c.name=="Tame"~name) return true; return false; }
			bool has(string evidence){ return certificate.indexOf(evidence)>=0; }
			bool retained=among("OverStrict","QuotientStrict","QuotientTerm"),missing=among("Across");
			enforce((text.indexOf("∫")>=0)==retained,c.name~": "~text);
			enforce((text=="undefined(ℝ)")==missing,c.name~": "~text);
			enforce(has(src~"between_piece ")==!(retained||missing),c.name~" summand that adds by its structure");
			enforce(!has(program~"observed_piece ")&&!has(program~"presentation_mass_direct"),c.name~" summand without its value at a point");
			enforce(has(program~"presentation_mass_pieces")==!(retained||missing||among("Rest")),c.name~" sum of observations");
			enforce(has(program~"presentation_mass_rest")==among("Rest","Moved"),c.name~" rest beside an observation");
			// Each summand by its kind, with a factor and without.
			enforce(has(src~"LogOn.tame ")==among("Logarithm","Bounds","Strict","StrictBounds","Poles","Competing","Function","Moved"),c.name~" logarithm");
			enforce(has(src~"LogFraction.tame ")==among("Bounds","Kinds","PolePowers","Inner","Moved"),c.name~" logarithm under a factor");
			enforce(has(src~"LogPower.tame ")==among("Powers"),c.name~" power of the logarithm");
			enforce(has(src~"LogPower.tame_scaled ")==among("Strict","PolePowers"),c.name~" power of the logarithm under a factor");
			enforce(has(src~"LogPower.tame_over ")==among("Over","Domain","DomainRoot","Difference"),c.name~" logarithm over the axis");
			enforce(has(src~"LogPower.tame_over_scaled ")==among("Over"),c.name~" logarithm over the axis under a factor");
			enforce(has(src~"RatioOn.tame ")==among("Constant","Three","Rest","Poles","Inner"),c.name~" quotient");
			enforce(has(src~"Fraction.tame ")==among("Kinds","Negative","Competing","Function","Domain","Difference"),c.name~" quotient under a factor");
			enforce(has(src~"RootOn.tame ")==among("Powers","Pole","Moved"),c.name~" root");
			enforce(has(src~"RootFraction.tame ")==among("Kinds","StrictBounds","Roots","Pole","DomainRoot"),c.name~" root under a factor");
			// Around a pole, beside a term, under a guard, and under the
			// guard of its own domain.
			enforce(has(src~"Tame.shift ")==among("Pole","Poles","PolePowers"),c.name~" pole");
			enforce(has(src~"Tame.add_constant ")==among("Constant"),c.name~" summand that is a term");
			enforce(has(src~"Tame.guard ")==among("Difference"),c.name~" guard that does not mention the axis");
			enforce(has(src~"Piece.of_domain ")==among("Competing","Domain","DomainRoot","Difference"),c.name~" summand under the guard of its domain");
		}
		// A power of the axis is a polynomial as a product of lower powers
		// is, up to the sixty-four coefficients that a polynomial may have:
		// the weight of a beta law of a high order, a high moment. The
		// steps whose tables grow with the degree keep their own bound,
		// as the cases above that are named for the degree show. The
		// steps compare the polynomial with the derivative of another by
		// evaluating both, which for the first three cases was deeper than
		// the elaborator goes by default: the certificate asks for more.
		if(c.name.indexOf("HighPower")==0){
			bool retained=c.name=="HighPowerLonger";
			enforce((text.indexOf("∫")>=0)==retained,c.name~": "~text);
			enforce((certificate.indexOf("StepSource.polynomial_pow")>=0)!=retained,c.name~" power of a polynomial");
			enforce(certificate.indexOf("namespace QSym.BindingCertificate\nset_option maxRecDepth 8192\n")>=0,c.name~" depth of the evaluation");
			if(c.name=="HighPowerCells") enforce(certificate.indexOf("Distribution.DensityProgram.presentation_mass_polynomial")>=0,c.name~" polynomial certificate");
			if(c.name=="HighPower"||c.name=="HighPowerLong"||c.name=="HighPowerSum"||c.name=="HighPowerProduct"||c.name=="HighPowerBounds")
				enforce(certificate.indexOf("Distribution.DensityProgram.presentation_mass_interval")>=0,c.name~" interval certificate");
			if(c.name=="HighPowerRate"||c.name=="HighPowerFactorial") enforce(certificate.indexOf("Distribution.DensityProgram.presentation_mass_halfline")>=0,c.name~" half-line certificate");
			if(c.name=="HighPowerGaussian") enforce(certificate.indexOf("Distribution.DensityProgram.presentation_mass_gaussian")>=0,c.name~" Gaussian certificate");
		}
		// An integral inside the body of a function of a real number, as the
		// inner one of two integrals is, with a weight that mentions the
		// variable of the function. A step that asks the scalar simplifier
		// does not reach that variable: it is a variable of the binding
		// language, which may be missing, and not a term. But a function
		// evaluates its body at arguments that exist only. So where the body
		// keeps an observation, it is normalized once more with the variable
		// as a scalar variable, a term in the context around the function,
		// where every step treats it as a parameter; the result is the body
		// again. Used where fewer observations are kept then: the weight of
		// an inner integral that is a polynomial in both variables, the two
		// branches of a comparison of the variables, a Gaussian around the
		// outer variable, a bound of the inner variable with the outer one
		// as its slope. Where the inner integral is kept either way, the
		// function stays as it is written, and where the steps reach the
		// outer variable as it is, nothing is opened.
		if(c.name.indexOf("Opened")==0){
			bool retained=c.name=="OpenedKept";
			enforce((text.indexOf("∫dy")>=0)==retained,c.name~": "~text);
			bool simplex=c.name=="OpenedSimplex";
			if(simplex) enforce(certificate.indexOf("StepSource.IntervalTerms.factor")>=0,c.name~" factor the outer parameter directly");
			enforce((certificate.indexOf(".lamOpened ")>=0)==(!retained&&!simplex&&c.name!="OpenedDirect"),c.name~" variable of the function as a parameter");
		}
		// A weight whose value is a product or a power of sums that mention
		// the axis: `(a+x)^2`, `(a+x)·(b+x)`, `(1-e^(-2·x))·e^(-x)`. The
		// scalar simplifier keeps such a value as it is written, and the
		// steps of an observation read a sum of terms. So where they have
		// failed, the weight is multiplied out by the expanding mode of the
		// simplifier, the same weight at every point, if it can then be
		// observed: a polynomial whose coefficients are terms, between
		// bounds or in front of a rate, and the product of exponentials that
		// an inner integral leaves. A weight that cannot be observed either
		// way stays as it is written. The variable of an outer integral is
		// not a term for the simplifier; there the weight of the inner
		// integral is read with that variable as a parameter, below.
		if(c.name.indexOf("Multiplied")==0){
			bool retained=c.name=="MultipliedKept";
			enforce((certificate.indexOf(".lamOpened ")>=0)==(c.name=="MultipliedOuter"),c.name~" variable of the outer integral as a parameter");
			enforce((text.indexOf("∫")>=0)==retained,c.name~": "~text);
			enforce((certificate.indexOf("Distribution.DensityProgram.presentation_mass_")>=0)!=retained,c.name~" certificate");
		}
		// A point that a weight excludes, `[x≠a]`, and a weight on a point
		// only, `[x=a]`: the exclusion is the term `x-a` being not zero, and
		// the other its negation. A term of degree one in the axis vanishes
		// at one point, so the weight differs at that point only from the
		// weight without the exclusion, and the weight on the point only
		// from a zero.
		//
		// Where the exclusion is a condition of the guard right behind a
		// lower and an upper bound, behind a single bound, or at the front,
		// it leaves the observation from there, and the point may be
		// missing, as `log(a)` is and as the variable of an outer integral
		// is in the model: the result is under the test that the point
		// exists, which `t≤t` says of the rest of its term, and that under
		// the test that the bounds in front leave a point, as for a
		// condition that does not mention the axis. What is behind the
		// exclusion exists at every point; the certificate carries that
		// check. The weight on such a point only is a zero under the same
		// tests.
		//
		// Elsewhere, in a summand or with a value behind it whose
		// observation is kept, the exclusion is taken to hold in the whole
		// weight: an equation of partial values where both weights and the
		// rest of the term exist at every point, three checks.
		//
		// A point that is the variable of an outer integral with a value
		// behind it that mentions that variable, or in a summand, is neither:
		// there the weight of the inner integral is read with that variable
		// as a parameter, below.
		//
		// Kept are a weight with a value that is not total, where a missing
		// value could be asked for at the excluded point only; a term that
		// may be missing behind another exclusion; and an
		// exclusion whose term is not of degree one.
		if(c.name.indexOf("TermPoint")==0){
			bool among(string[] names...){ foreach(name;names) if(c.name=="TermPoint"~name) return true; return false; }
			import std.algorithm.searching:count;
			size_t steps(string lemma){ return certificate.count("Distribution.DensityProgram."~lemma~" "); }
			bool retained=among("ExcludedDomain","ExcludedSquare","MissingOrder");
			enforce((text.indexOf("∫")>=0)==retained,c.name~": "~text);
			if(among("ExcludedQuotient")) enforce(certificate.indexOf("Distribution.StepSource.IntervalTerms.cauchy ")>=0,c.name);
			enforce((text.indexOf("≠")>=0)==retained,c.name~": "~text);
			enforce(steps("mass_null_point")==(among("ExcludedSum")?2:among("OnlySummand","Cases","NestedCases")?1:0),c.name~" exclusion in a weight at every point");
			enforce((certificate.indexOf(".lamOpened ")>=0)==among("NestedValue","NestedCases"),c.name~" variable of the outer integral as a parameter");
			bool only=c.name.indexOf("TermPointMissingOnly")==0||among("Only","OnlyValue","NestedOnly");
			bool front=among("ExcludedFirst","ExcludedLine","MissingLine","MissingFront","MissingOnlyLine","NestedFront");
			bool beyond=among("ExcludedBetween","ExcludedHalfLine","MissingHalfLine","MissingOnlyHalfLine");
			bool between=!retained&&!steps("mass_null_point")&&!front&&!beyond;
			size_t twice=among("ExcludedTwo","ExcludedRational","MissingTwo","NestedTwo","NestedThree")?2:1;
			enforce(steps("mass_front_excluded")==(front&&!only?1:0),c.name~" excluded point at the front");
			enforce(steps("mass_beyond_excluded")==(beyond&&!only?1:0),c.name~" excluded point behind a bound");
			enforce(steps("mass_between_excluded")==(between&&!only?twice:0),c.name~" excluded point behind two bounds");
			enforce(steps("mass_front_only")==(front&&only?1:0),c.name~" point only at the front");
			enforce(steps("mass_beyond_only")==(beyond&&only?1:0),c.name~" point only behind a bound");
			enforce(steps("mass_between_only")==(between&&only?1:0),c.name~" point only behind two bounds");
		}
		// An end of an interval that a condition excludes: `[x≤a]·[x≠a]`,
		// `[x≤a]·[a≠x]`, `[x<a]·[x≠a]`. The scalar simplifier knows the two
		// sides to be distinct from the exclusion or from the strict bound,
		// whichever of them the exclusion has on the left and however their
		// difference is split between its sides: the bound becomes strict,
		// the exclusion goes, and what is left is a weight between bounds.
		if(c.name.indexOf("Excluded")==0){
			bool among(string[] names...){ foreach(name;names) if(c.name=="Excluded"~name) return true; return false; }
			bool has(string evidence){ return certificate.indexOf(evidence)>=0; }
			enforce(text.indexOf("∫")<0,c.name~": "~text);
			enforce(has("Generated.r_real_le_strict ")==!among("EndStrict"),c.name~" bound made strict");
			enforce(has("Generated.r_real_distinct_reverse ")==among("EndSwapped","Ends","EndsOrigin","EndMoment","EndScaled"),c.name~" exclusion known the other way round");
			enforce(has("Generated.r_real_lt_from_lt ")||!among("EndStrict"),c.name~" distinct below a strict bound");
		}
		// A weight between bounds that meet at the origin exactly where its
		// value is missing: the density of a uniform variable on `[0,a]`,
		// `[0≤x∧x≤a]·a⁻¹`. The simplifier writes its domain as `x≠0∨a≠0`, a
		// guard that can fail at the origin only: it leaves the observation
		// as the guard by `a≠0`. Bounds that meet elsewhere keep the domain
		// in the order of the bounds, which the interval reads as before.
		if(c.name.indexOf("Origin")==0){
			enforce(text.indexOf("∫")<0,c.name~": "~text);
			enforce((certificate.indexOf("Distribution.DensityProgram.mass_guard_origin ")>=0)==(c.name!="OriginOther"),c.name~" guard that can fail at the origin only");
		}
		// A condition that does not mention the axis, behind bounds of the
		// axis in a guard. A guard is evaluated from the left, so the condition
		// is asked for only where the bounds in front of it hold: it leaves
		// the observation as a mask under the test that those bounds leave a
		// point, the test of a third bound behind a lower and an upper one,
		// and behind a single bound, whose half-line is never empty, the test
		// that its term exists. So the factors of a density may come in any
		// order: the condition on the parameter of a uniform density behind
		// its bounds, the bounds of an outer variable behind those of the
		// inner one. The same in a summand of a sum of observations, and
		// under the guard of the domain of the value. Two such conditions
		// behind the bounds are one scalar under such a guard, and so is the
		// rest of the guard: that leaves as a whole first, from behind the
		// bounds, and then the conditions.
		if(c.name.indexOf("Behind")==0){
			bool among(string[] names...){ foreach(name;names) if(c.name=="Behind"~name) return true; return false; }
			bool has(string evidence){ return certificate.indexOf(evidence)>=0; }
			bool retained=false;
			enforce((text.indexOf("∫")>=0)==retained,c.name~": "~text);
			enforce(has("Distribution.DensityProgram.mass_between_domain ")==among("BetweenDomainTwo"),c.name~" rest of the guard of a domain");
			bool pieces=among("Pieces","PiecesHalfLine","PiecesSpread");
			bool between=c.name.indexOf("BehindBetween")==0||among("BoundThenBetween","BoundStrict","Nested");
			bool beyond=c.name.indexOf("BehindBound")==0;
			enforce(has("Distribution.DensityProgram.mass_between_guard ")==(between&&!retained),c.name~" condition behind a lower and an upper bound");
			enforce(has("Distribution.DensityProgram.mass_beyond_guard ")==beyond,c.name~" condition behind a single bound");
			enforce(has("Distribution.StepSource.between_guard_piece ")==among("Pieces","PiecesSpread"),c.name~" condition behind two bounds of a summand");
			enforce(has("Distribution.StepSource.beyond_guard_piece ")==among("PiecesHalfLine","PiecesSpread"),c.name~" condition behind a bound of a summand");
			enforce(has("Distribution.DensityProgram.presentation_mass_pieces")==pieces,c.name~" sum of observations");
			enforce(has("Distribution.StepSource.Masks.under_last ")==among("BetweenDomain","BoundDomain"),c.name~" under the guard of the domain");
		}
		// A product and a power of sums of brackets. Below the casts they are
		// a product and a power of a lesser sort; the casts are multiplicative
		// for every definedness pattern, so they go to the factors and to the
		// base, where they meet the sums. A square and a cube of a sum with a
		// masked summand are two and three factors, and a product of such sums
		// goes under them, one summand of each at a time. The simplifier joins
		// the masks of each product, where a power of a masked term is the
		// masked power, and the summands whose masks exclude each other
		// vanish. A fourth power keeps the integral.
		if(c.name.indexOf("SumFactors")==0){
			enum src="Distribution.StepSource.";
			bool among(string[] names...){ foreach(name;names) if(c.name=="SumFactors"~name) return true; return false; }
			bool has(string evidence){ return certificate.indexOf(src~evidence)>=0; }
			bool retained=among("Fourth");
			enforce((text.indexOf("∫")>=0)==retained,c.name~": "~text);
			enforce((certificate.indexOf("Distribution.DensityProgram.presentation_mass_pieces")>=0)==(!retained&&!among("Masked")),c.name~" sum of observations");
			enforce(has("cast_mul_natural ")==among("Product","ProductSame","Ones","Mixed"),c.name~" product of natural numbers below three casts");
			enforce(has("cast_mul_integer ")==among("Integer"),c.name~" product of integers below two casts");
			enforce(has("cast_mul_rational ")==among("Rational"),c.name~" product of rationals below one cast");
			enforce(has("cast_pow_natural ")==among("Square","SquareWeight","SquareBounds","Cube","Mixed"),c.name~" power of a natural number below three casts");
			enforce(has("cast_pow_integer ")==among("SquareInteger"),c.name~" power of an integer below two casts");
			enforce(has("cast_pow_rational ")==among("SquareRational"),c.name~" power of a rational below one cast");
			enforce(has("power_two ")==among("Square","SquareInteger","SquareRational","SquareWeight","SquareBounds","Mixed","RealSquare"),c.name~" square of a sum");
			enforce(has("power_three ")==among("Cube","RealCube"),c.name~" cube of a sum");
			if(among("Masked","Real")) enforce(certificate.indexOf("r_real_mask_pow")>=0,c.name~" power of a masked term");
		}
		// A summand of a sum of observations with several bounds on one side:
		// the two cases of the order of two of its bounds, each such a summand
		// with one bound less. Observations that add are integrable or
		// missing somewhere, and that stays so under a case distinction: a
		// weight that is a zero is integrable, and one whose test is missing
		// is missing somewhere. So a mask or a factor of a sum goes under the
		// sum also where the bounds of a summand then compete with those of
		// the whole, a sum of a masked and an unmasked summand included, and
		// a comparison in a summand is solved for the axis first. A summand
		// with a value that may be missing has a domain of its own, as the
		// summands apart below have.
		if(c.name.indexOf("PieceCases")==0){
			enum src="Distribution.StepSource.";
			bool among(string[] names...){ foreach(name;names) if(c.name==name) return true; return false; }
			bool has(string evidence){ return certificate.indexOf(src~evidence)>=0; }
			bool retained=false;
			enforce((text.indexOf("∫")>=0)==retained,c.name~": "~text);
			enforce((certificate.indexOf("Distribution.DensityProgram.presentation_mass_pieces")>=0)!=retained,c.name~" sum of observations");
			enforce(has("Piece.add ")!=retained,c.name~" observations that add");
			enforce(has("same_side_piece true ")==among("PieceCasesHalfLine","PieceCasesSameSide"),c.name~" two lower bounds of a summand");
			enforce(has("third_second_piece true ")==among("PieceCases","PieceCasesSpread","PieceCasesNested","PieceCasesHat","PieceCasesAbsolute","PieceCasesSolved","PieceCasesDomain"),
				c.name~" third bound of a summand from above");
			enforce(has("third_first_piece true ")==among("PieceCases","PieceCasesSolved","PieceCasesDomain"),c.name~" third bound of a summand from below");
			enforce(has("third_second_piece false ")==among("PieceCasesUpperFirst"),c.name~" third bound of a summand from below after an upper one");
			enforce(has("third_first_piece false ")==among("PieceCasesUpperFirstUpper","PieceCasesHat","PieceCasesAbsolute"),
				c.name~" third bound of a summand from above after an upper one");
			if(among("PieceCasesSpread")) enforce(has("Masks.bracket ")&&certificate.indexOf("Value.mask_add")>=0,c.name~" mask of a sum with a bracket");
			enforce(has("solve_left ")==among("PieceCasesSolved"),c.name~" comparison of a summand solved for the axis");
			enforce((certificate.indexOf("Value.split")>=0)==among("PieceCasesAbsolute"),c.name~" split at a change of sign");
		}
		// A comparison that is not solved for the axis: one side is of
		// degree one in the axis, a rational multiple of the axis plus terms
		// that do not mention it, and the other side does not mention it.
		// The comparison is a bound of the axis by the difference of the
		// other side and those terms, times the inverse of the slope, from
		// the other side where the slope is negative; both are missing
		// exactly where a term is, so the weight with the bound is the same
		// at every point. The step is taken only if the observation then has
		// a closed form, by whatever rule: a bound that competes with
		// others, also below a binder. The domain of a value takes the
		// negation of the comparison along, and that is solved with it. A
		// comparison with the axis on both sides, each of degree one, is a
		// bound too: an upper one where the larger slope is on the left, a
		// lower one otherwise, by one term for the comparison and for its
		// negation; with equal slopes the simplifier has taken the axis out
		// before. A slope that is a term is the choice of three cases, by
		// its sign: the bound from one side, from the other side, and none
		// where the slope is zero, as the sum of three masks that exclude
		// each other. A symbolic slope on both sides, a square of the axis times a term
		// and a third power of the axis keep their integral.
		if(c.name.indexOf("Solved")==0){
			enum src="Distribution.StepSource.";
			bool among(string[] names...){ foreach(name;names) if(c.name==name) return true; return false; }
			bool has(string evidence){ return certificate.indexOf(src~evidence)>=0; }
			bool square=c.name.indexOf("SolvedSquare")==0,squareRight=among("SolvedSquareRight","SolvedSquareRightStrict","SolvedSquareDomainRight");
			bool squareDomain=among("SolvedSquareDomainWeight","SolvedSquareDomainRate","SolvedSquareDomainBounds");
			bool slope=c.name.indexOf("SolvedSlope")==0;
			bool retained=among("SolvedSlopeBoth","SolvedSlopeCurved","SolvedSquareCubic");
			bool outside=among("SolvedSquareOutside","SolvedSquareOutsideDomain"),outsideLeft=among("SolvedSquareOutsideLeft");
			bool both=c.name.indexOf("SolvedBoth")==0,cancelled=among("SolvedBothEqual");
			enforce((text.indexOf("∫")>=0)==(retained||among("SolvedSquareDisc")),c.name~": "~text);
			enforce(has("Linear.axis ")==(!retained&&!cancelled),c.name~" axis");
			bool rightNegative=among("SolvedNegative","SolvedRightNegative","SolvedConvolution");
			bool leftNegative=among("SolvedNegativeLeft","SolvedConvolution");
			bool bothUpper=among("SolvedBothUpper","SolvedBothStrict","SolvedBothNegative","SolvedBothTwo","SolvedBothDomain","SolvedBothDomainUpper");
			bool bothLower=both&&!cancelled&&!among("SolvedBothUpper","SolvedBothStrict","SolvedBothNegative");
			enforce(has("solve_both ")==bothUpper,c.name~" upper bound from both sides");
			enforce(has("solve_both_neg ")==bothLower,c.name~" lower bound from both sides");
			enforce(has("solve_both true ")==among("SolvedBothStrict","SolvedBothDomain"),c.name~" strict upper bound from both sides");
			enforce(has("solve_both_neg true ")==among("SolvedBothChain","SolvedBothDomainUpper"),c.name~" strict lower bound from both sides");
			enforce(has("solve_left ")==(!retained&&!both&&!square&&!slope&&!leftNegative&&!rightNegative&&!among("SolvedRight")),c.name~" upper bound from the left");
			enforce(has("solve_left_neg ")==leftNegative,c.name~" lower bound from the left");
			enforce(has("solve_right ")==among("SolvedRight","SolvedDomain"),c.name~" lower bound from the right");
			enforce(has("solve_right_neg ")==rightNegative,c.name~" upper bound from the right");
			enforce(has("solve_left true ")==among("SolvedStrict"),c.name~" strict comparison");
			enforce(has("solve_right true ")==among("SolvedDomain"),c.name~" negation in the domain");
			enforce(has("Linear.add ")==among("SolvedFunctionSum","SolvedNestedSum"),c.name~" axis in two summands");
			enforce(has("solve_square_left ")==(square&&!retained&&!squareRight&&!outside&&!outsideLeft),c.name~" between the roots, the square on the left");
			enforce(has("solve_square_right_neg ")==squareRight,c.name~" between the roots, the square on the right");
			enforce(has("solve_square_left true ")==among("SolvedSquareStrict"),c.name~" strictly between the roots");
			enforce(has("solve_square_right_neg true ")==among("SolvedSquareRightStrict"),c.name~" strictly between the roots, the square on the right");
			enforce(has("solve_square_right ")==(squareDomain||outside)&&has("solve_square_right true ")==squareDomain,c.name~" outside the roots, the negation in the domain");
			enforce(has("solve_square_left_neg ")==(among("SolvedSquareDomainRight")||outsideLeft)&&has("solve_square_left_neg true ")==among("SolvedSquareDomainRight"),
				c.name~" outside the roots, the negation in the domain with the square on the left");
			enforce(has("Exclusive.or ")==(outside||outsideLeft||among("SolvedSlopeProduct")),c.name~" disjoint alternatives as a weight");
			bool slopeRight=among("SolvedSlopeRight","SolvedSlopeNegative");
			enforce(has("Exclusive.slope_left ")==(slope&&!retained&&!slopeRight),c.name~" slope that is a term, on the left");
			enforce(has("Exclusive.slope_right ")==slopeRight,c.name~" slope that is a term, on the right");
			enforce(has("Exclusive.slope_left true ")==among("SolvedSlopeStrict"),c.name~" strict comparison with a slope that is a term");
			enforce(has("Exclusive.signs ")==(slope&&!retained),c.name~" the two signs of a slope");
			enforce((has("Parabola.times ")||has("Parabola.timed "))==(slope&&!retained),c.name~" term times a side of degree one");
			if(among("SolvedSlopeOffset")) enforce(has("Parabola.add ")&&has("Parabola.constant "),c.name~" term beside the axis");
			if(among("SolvedSlopeFactor")) enforce(has("Parabola.times "),c.name~" term in front of a sum");
			enforce(has("Parabola.square ")==(square&&!retained),c.name~" square of a term of degree one");
			if(among("Solved")) enforce(has("Linear.scaled "),c.name~" literal behind the axis");
			if(among("SolvedNegativeLeft")) enforce(has("Linear.scale "),c.name~" literal in front of the axis");
			if(among("SolvedOffset")) enforce(has("Linear.add_left "),c.name~" term behind the axis");
			if(among("SolvedNegative")) enforce(has("Linear.add_right "),c.name~" term in front of the axis");
			enforce((certificate.indexOf("Distribution.DensityProgram.mass_third_")>=0)==(among("SolvedCompeting","SolvedConvolution","SolvedNested")||
				both&&!cancelled&&!among("SolvedBothValue","SolvedBothTwo")||
				among("SolvedSquare","SolvedSquareStrict","SolvedSquareOffset","SolvedSquareLinear","SolvedSquareScaled","SolvedSquareRight","SolvedSquareBound",
					"SolvedSquareTwo","SolvedSquareDomainBounds","SolvedSquareDomainRight")||
				among("SolvedSlopeRight","SolvedSlopePositive")),c.name~" competing bounds");
		}
		if(offset){
			bool retained=c.name=="HalfLineOffsetGrowing"||c.name=="LimitOffsetGrowing",limit=c.name.indexOf("Limit")==0;
			enforce((certificate.indexOf(limit?"Limit.EventualScaled.exp_offset":"Distribution.StepSource.scaled_exp_offset")>=0)!=retained,c.name~" offset evidence");
			if(!retained) enforce(certificate.indexOf("Distribution.StepSource.Quadratic.")>=0,c.name~" exponent");
		}
		// A rational polynomial times the exponential of a quadratic whose
		// curvature is a term that does not mention the axis either: the
		// moments are a polynomial in the linear coefficient and in
		// `h = -1/(2·c₂)`, a row for each power of `h`, and the closed form is
		// missing where the curvature is not negative, as the observation is.
		// The coefficients of a polynomial may be terms: each meets the table
		// of the moments of its power. That holds under factors that cannot
		// vanish, a polynomial with a coefficient that is a closed rational
		// other than zero and a scale that is π, an inverse or a product of
		// these. A factor of zero leaves the zero function, which has an
		// integral whatever the curvature is: a scale that may vanish and a
		// polynomial whose coefficients may all vanish have the closed form
		// under their mask, after everything the integrand is strict in. A
		// polynomial of too high a degree keeps its integral. A vanishing
		// integral is missing where the curvature is not negative all the
		// same: under a binder it keeps that domain.
		if(c.name.indexOf("Curvature")==0){
			bool retained=c.name=="CurvatureDegree";
			// The factors that may vanish: a scale, the coefficients, or both.
			bool maskScale=c.name=="CurvatureScale"||c.name=="CurvatureRoot"||c.name=="CurvatureScaleFunction"||c.name=="CurvatureScaleNormal"||
				c.name=="CurvatureVanishing"||c.name=="CurvatureScaleMonic"||c.name=="CurvatureBoth";
			bool maskPolynomial=c.name=="CurvatureEither"||c.name=="CurvatureSteady"||c.name=="CurvatureBoth";
			bool terms=c.name=="CurvatureCentral"||c.name=="CurvatureShifted"||c.name=="CurvatureClosed"||c.name=="CurvatureForm"||c.name=="CurvatureAbsent"||
				c.name=="CurvatureScaleMonic"||c.name=="CurvatureSkippedTerms"||maskPolynomial;
			// A row that is zero is absent; the first has no power of `h`, and
			// stands under its coefficient where that is a term.
			bool mixed=c.name=="CurvatureMixed"||c.name=="CurvatureSkipped";
			bool moments=c.name=="CurvaturePolynomial"||c.name=="CurvatureMean"||c.name=="CurvatureSecond"||c.name=="CurvatureFourth"||c.name=="CurvatureOdd"||
				c.name=="CurvatureLinear"||c.name=="CurvatureOddFunction"||c.name=="CurvatureVanishing"||c.name=="CurvatureSkippedOdd"||terms;
			if(!retained){
				// The statement evaluates the table to decide which rows are
				// zero, so the table is elaborated to its end before the rows
				// meet it. Without a linear coefficient the monomials after the
				// constant are skipped and do not name their coefficients: a
				// row that starts with a zero is then decided by a rational
				// that only the table names, a negative one or a fraction in
				// the last three cases.
				enforce(certificate.indexOf("]] :) ")>=0,c.name~" table elaborated to its end");
				enforce((certificate.indexOf("Distribution.StepSource.MomentTerms.bare")>=0)!=moments,c.name~" constant row");
				enforce((certificate.indexOf("Distribution.StepSource.MomentTerms.present")>=0)==(moments||mixed),c.name~" rows of the powers");
				enforce((certificate.indexOf("Distribution.StepSource.MomentTerms.absent")>=0)==moments,c.name~" rows that are zero");
			}
			enforce((certificate.indexOf("Distribution.DensityProgram.presentation_mass_gaussian_curvature")>=0)!=retained,c.name~" certificate");
			enforce((certificate.indexOf("Distribution.DensityProgram.presentation_mass_gaussian_curvature_moments")>=0)==terms,c.name~" tables");
			enforce((certificate.indexOf("Distribution.DensityProgram.presentation_mass_gaussian_curvature_masked")>=0)==(maskScale&&!terms),c.name~" mask of the scale");
			enforce((certificate.indexOf("Distribution.DensityProgram.presentation_mass_gaussian_curvature_moments_masked")>=0)==(terms&&(maskScale||maskPolynomial)),c.name~" mask");
			enforce((certificate.indexOf("Distribution.StepSource.VanishMask.scale")>=0)==(terms&&maskScale&&!maskPolynomial),c.name~" mask of a scale");
			enforce((certificate.indexOf("Distribution.StepSource.VanishMask.polynomial")>=0)==(maskPolynomial&&!maskScale),c.name~" mask of the coefficients");
			enforce((certificate.indexOf("Distribution.StepSource.VanishMask.both")>=0)==(maskPolynomial&&maskScale),c.name~" mask of both");
			enforce((text.indexOf("∫")>=0)==retained,c.name~": "~text);
			enforce((text.indexOf("≠0]")>=0)==(maskScale||maskPolynomial),c.name~": "~text);
			// The coefficient that cannot vanish is the first or a later one.
			bool witness=terms&&!maskPolynomial;
			enforce((certificate.indexOf("Distribution.StepSource.SomeNonvanishing.here")>=0)==witness,c.name~" coefficient that cannot vanish");
			enforce((certificate.indexOf("Distribution.StepSource.SomeNonvanishing.later")>=0)==(witness&&c.name!="CurvatureClosed"),c.name~" its place");
			// The lemma of every shape of a scale is exercised, in a scalar and
			// under a binder; such a coefficient is a closed rational or has one
			// of these shapes.
			bool inverse=c.name=="CurvatureNormal"||c.name=="CurvatureDeviation"||c.name=="CurvatureInverse"||c.name=="CurvatureInverses"||c.name=="CurvatureBound"||
				c.name=="CurvatureMean"||c.name=="CurvatureSecond"||c.name=="CurvatureFourth"||c.name=="CurvatureCentral"||c.name=="CurvatureForm"||c.name=="CurvatureSteady";
			bool product=c.name=="CurvatureDeviation"||c.name=="CurvatureInverses"||c.name=="CurvatureCircle"||c.name=="CurvatureBound"||c.name=="CurvatureForm";
			bool circle=c.name=="CurvatureCircle"||c.name=="CurvatureBound";
			enforce((certificate.indexOf("Distribution.StepSource.Nonvanishing.inv")>=0)==inverse,c.name~" inverse");
			enforce((certificate.indexOf("Distribution.StepSource.Nonvanishing.mul")>=0)==product,c.name~" product");
			enforce((certificate.indexOf("Distribution.StepSource.Nonvanishing.pi")>=0)==circle,c.name~" circle");
			enforce((certificate.indexOf("Distribution.StepSource.Nonvanishing.literal")>=0)==(c.name=="CurvatureCircle"||witness),c.name~" literal");
			if(c.name=="CurvatureGuarded") enforce(certificate.indexOf("Distribution.DensityProgram.mass_guard")>=0,c.name~" guard free of the axis");
		}
		// The whole line under a polynomial times the exponential of a quadratic
		// with negative curvature: the polynomial is a constant up to a
		// derivative that vanishes at both ends. The constant and linear
		// coefficients of the exponent may be terms that do not mention the
		// axis: the exponent is then a quadratic by its structure, and the
		// moments of the polynomial are a polynomial in the linear coefficient,
		// a sum of its monomials. So may the coefficients of a polynomial in
		// front: the integral is linear in them, and each meets the moments of
		// its power. Other exponents and a polynomial of too high a degree keep
		// their integral.
		if(c.name.indexOf("Gaussian")==0){
			bool symbolic=c.name.indexOf("GaussianSymbolic")==0,prefactor=c.name.indexOf("GaussianSymbolicPrefactor")==0;
			bool retained=c.name=="GaussianGrowing"||c.name=="GaussianQuartic"||
				c.name=="GaussianSymbolicLinear"||c.name=="GaussianSymbolicPrefactorDegree";
			auto scaled=c.name=="GaussianNormal"||c.name=="GaussianVariance"||c.name=="GaussianMean"||c.name=="GaussianCentral"||c.name=="GaussianScaled"||c.name=="GaussianPartialScale"||
				c.name=="GaussianSymbolicNested";
			enforce((certificate.indexOf("Distribution.DensityProgram.presentation_mass_gaussian")>=0)!=retained,c.name~" Gaussian certificate");
			enforce((text.indexOf("∫")>=0)==retained,c.name~": "~text);
			if(!retained) enforce((certificate.indexOf("presentation_mass_gaussian_scaled")>=0)==scaled,c.name~" scale");
			if(!retained) enforce((certificate.indexOf(prefactor?"presentation_mass_gaussian_moments":"presentation_mass_gaussian_symbolic")>=0&&certificate.indexOf("Distribution.StepSource.Quadratic.")>=0)==symbolic,c.name~" coefficients");
			if(symbolic&&!retained) enforce(certificate.indexOf("Distribution.StepSource.RowTerms.term")>=0&&certificate.indexOf("Distribution.StepSource.Sums.one")>=0,c.name~" monomials");
			if(prefactor&&!retained){
				// The lemma of every shape of such a polynomial is exercised, and
				// those of the monomials that are skipped.
				auto shape=c.name=="GaussianSymbolicPrefactorRoots"?"Bell.cast":c.name=="GaussianSymbolicPrefactorProduct"?"Symbolic.mul":
					c.name=="GaussianSymbolicPrefactorShift"||c.name=="GaussianSymbolicPrefactorPartial"?"RowTerms.vanish":c.name=="GaussianSymbolicPrefactorTilted"?"MomentTerms.absent":
					c.name=="GaussianSymbolicPrefactorMixed"?"polynomial_variable":"Powers.step";
				enforce(certificate.indexOf("Distribution.StepSource."~shape)>=0,c.name~" "~shape);
				enforce(certificate.indexOf("Distribution.StepSource.Symbolic.cast")>=0&&certificate.indexOf("Distribution.StepSource.MomentTerms.present")>=0&&
					certificate.indexOf("Distribution.StepSource.Sums.add")>=0,c.name~" polynomial");
			}
			if(symbolic&&!prefactor&&!retained){
				// The lemma of every shape of an exponent is exercised.
				auto shape=c.name=="GaussianSymbolicProduct"?"Quadratic.product":c.name=="GaussianSymbolicTilt"||c.name=="GaussianSymbolicTwoWeights"?"Quadratic.scale ":
					c.name=="GaussianSymbolicOffset"||c.name=="GaussianSymbolicNested"||c.name=="GaussianSymbolicPartial"?"Quadratic.fill1":c.name=="GaussianSymbolicMixed"?"Quadratic.add":"Quadratic.square";
				enforce(certificate.indexOf("Distribution.StepSource."~shape)>=0,c.name~" "~shape);
				if(c.name=="GaussianSymbolicCubic") enforce(certificate.indexOf("Distribution.StepSource.RowTerms.zero")>=0&&certificate.indexOf("Distribution.StepSource.Sums.add")>=0,c.name);
				if(c.name=="GaussianSymbolicScaled") enforce(certificate.indexOf("Distribution.StepSource.bell_constant")>=0,c.name);
				if(c.name=="GaussianSymbolicGuarded") enforce(certificate.indexOf("Distribution.DensityProgram.mass_guard")>=0,c.name);
			}
			if(c.name=="GaussianGuarded") enforce(certificate.indexOf("Distribution.DensityProgram.mass_guard")>=0,c.name);
			if(c.name=="GaussianPartialScale") enforce(text.indexOf("a≠0")>=0&&text.indexOf("sqrt(π)")>=0,c.name~": "~text);
		}
		// A half-line that starts or ends at the vertex of a Gaussian: the
		// exponential has half its integral on either side, and the polynomial
		// is a constant up to a derivative that vanishes at the end.
		if(c.name.indexOf("Vertex")==0){
			bool upper=c.name.indexOf("VertexUpper")==0;
			bool scaled=c.name=="VertexScaled"||c.name=="VertexOffset"||c.name=="VertexDomain"||c.name=="VertexNormal";
			enforce(certificate.indexOf("Distribution.DensityProgram.presentation_mass_"~(upper?"upper":"halfline"))>=0,c.name~" certificate");
			enforce(certificate.indexOf("Distribution.StepSource."~(upper?"UpperTerms":"HalfLineTerms")~(scaled?".scaledGaussian ":".gaussian "))>=0,c.name~" vertex");
			enforce(text.indexOf("∫")<0,c.name~": "~text);
			if(c.name=="VertexSum") enforce(certificate.indexOf("HalfLineTerms.pure")>=0&&certificate.indexOf("HalfLineTerms.add")>=0,c.name~" terms");
			if(c.name=="VertexOffset") enforce(certificate.indexOf("Limit.EventualScaled.exp_curve")>=0,c.name~" offset");
			if(c.name=="VertexDomain") enforce(certificate.indexOf("HalfLineTerms.guard")>=0,c.name~" domain");
		}
		// A mask by a disjunction that mentions the axis: the sum of two masks
		// of which at most one holds at a point. The part of a mask that
		// leaves the whole line is a summand on the whole line.
		if(c.name.indexOf("Disjoined")==0){
			bool has(string evidence){ return certificate.indexOf("Distribution.StepSource."~evidence)>=0; }
			enforce(text.indexOf("∫")<0,c.name~": "~text);
			enforce(has("Exclusive.or "),c.name~" mask by a disjunction");
			enforce((has("Exclusive.and_right ")&&has("Exclusive.and_left "))==(c.name=="DisjoinedSquares"),c.name~" disjunction below a conjunction");
			if(c.name=="Disjoined") enforce(has("cast_mask "),c.name~" bracket below its casts");
			enforce(has("gaussian_piece ")==(c.name=="DisjoinedWhole"),c.name~" part on the whole line");
		}
		// A summand with a condition that does not mention the axis in front
		// of its bounds: the mask by the condition of the summand without it.
		if(c.name.indexOf("Fronted")==0){
			enforce(text.indexOf("∫")<0,c.name~": "~text);
			enforce(certificate.indexOf("Distribution.StepSource.front_guard_piece ")>=0,c.name~" condition in front of a summand");
			enforce(certificate.indexOf("Distribution.DensityProgram.presentation_mass_pieces")>=0,c.name~" sum of observations");
			enforce((certificate.indexOf("Distribution.StepSource.gaussian_piece ")>=0)==(c.name=="FrontedWhole"),c.name~" summand on the whole line");
		}
		// A sum of observations of which one has a value or a bound that may
		// be missing. The simplifier takes the weight for one value and
		// leaves it under the guard of the domain of the whole; no step reads
		// a sum under a guard, and the summands do not have that domain: each
		// has one of its own. So where every other step has failed, the
		// summands of the weight as it was before are taken, each in its
		// normal form under the guard of its own domain; or else the weight
		// without its guard, where the guard is the domain of the value
		// under it and so holds wherever that exists. A mask by a
		// disjunction and a comparison with a slope that is a term are
		// summands in this way too. Only where the simplifier then leaves
		// another weight than there was, and that can be observed.
		if(c.name.indexOf("Apart")==0){
			bool among(string[] names...){ foreach(name;names) if(c.name=="Apart"~name) return true; return false; }
			bool has(string evidence){ return certificate.indexOf(evidence)>=0; }
			enforce(text.indexOf("∫")<0,c.name~": "~text);
			enforce(has("Distribution.DensityProgram.mass_pointwise"),c.name~" summands with domains of their own");
			enforce(has("Distribution.DensityProgram.presentation_mass_pieces"),c.name~" sum of observations");
			enforce(has("Distribution.StepSource.guard_domain ")==among("Negation","Square"),c.name~" weight without the guard of its domain");
			enforce(has("Distribution.StepSource.front_guard_piece ")==among("Factor","One","Condition"),c.name~" condition in front of a summand");
			enforce(has("Distribution.StepSource.beyond_domain_piece ")==among("Logarithm"),c.name~" bound that may be missing");
			enforce(has("Distribution.StepSource.Exclusive.or ")==among("Negation"),c.name~" mask by a disjunction");
			enforce(has("Distribution.StepSource.gaussian_piece ")==among("Whole"),c.name~" summand on the whole line");
		}
		// A summand on the whole line: a polynomial times the exponential of
		// a quadratic whose curvature is a negative number. Where its
		// coefficients and its factors exist it is integrable, and where one
		// does not the weight is undefined: so it is an observation that adds
		// like the ones between bounds, beside them or beside others of its
		// kind. The constant and the linear coefficient of the exponent and
		// the coefficients of the polynomial may be terms: a mixture of
		// normal densities with means that are terms has its mass and its
		// moments. With a curvature that is a term the observation is
		// missing where that is not negative, though the weight is defined
		// there, and it is not such a summand by its form: beside the other
		// summands it is the rest. An exponential that is not integrable
		// keeps the integral.
		if(c.name.indexOf("Whole")==0&&c.name.indexOf("WholeLine")!=0){
			bool among(string[] names...){ foreach(name;names) if(c.name=="Whole"~name) return true; return false; }
			bool has(string evidence){ return certificate.indexOf("Distribution.StepSource."~evidence)>=0; }
			bool retained=among("Growing","Rate"),rest=among("Curvature");
			bool scaled=among("Scaled","Partial"),moments=among("Coefficients","MixtureTilted");
			bool terms=among("Centre","Offset","Tilt","CentrePartial","CentreFronted","Function","Mixture","MixtureMean","MixtureWeights","MixtureTilted");
			enforce((text.indexOf("∫")>=0)==retained,c.name~": "~text);
			enforce((certificate.indexOf("Distribution.DensityProgram.presentation_mass_pieces")>=0&&has("Piece.add "))!=(retained||rest),c.name~" sum of observations");
			enforce((certificate.indexOf("Distribution.DensityProgram.presentation_mass_rest")>=0)==rest,c.name~" rest beside an observation");
			enforce(has("gaussian_piece ")==!(retained||scaled||moments||terms||rest),c.name~" coefficients that are numbers");
			enforce(has("gaussian_piece_scaled ")==scaled,c.name~" factor that does not mention the axis");
			enforce(has("gaussian_symbolic_piece ")==terms,c.name~" coefficients of the exponent that are terms");
			enforce(has("gaussian_moments_piece ")==moments,c.name~" coefficients of the polynomial that are terms");
			enforce(has("interval_piece ")==among("Beside","Moment","Scaled","Condition","Factor","Centre","Offset","Tilt","Coefficients","CentrePartial","CentreFronted","Function","Curvature"),c.name~" summand between bounds");
			enforce(has("front_guard_piece ")==among("CentreFronted"),c.name~" condition in front of a summand");
			enforce(has("Quadratic.fill1 ")==among("Offset","Curvature"),c.name~" exponent without a linear coefficient");
			enforce(has("Quadratic.fill0 ")==among("Tilt","Curvature"),c.name~" exponent without a constant");
			if(c.name=="WholeCondition") enforce(certificate.indexOf("Distribution.DensityProgram.mass_guard")>=0,c.name~" guard free of the axis");
			if(c.name=="WholeFactor") enforce(certificate.indexOf("Distribution.DensityProgram.mass_pointwise")>=0,c.name~" factor of a sum");
		}
		// A summand that is an observation of another kind: a Gaussian whose
		// curvature is a term, an exponential beyond a bound whose rate is a
		// term, a quotient next to a strict bound. Such an observation
		// may be missing where its weight is defined and not integrable, and
		// then it does not add. It adds where its value exists wherever the
		// summand exists at a point: a value that is missing then has a
		// weight that is undefined there. The domain of the summand and the
		// domain of the value are computed, and the first has the normal
		// form of both together. So a normal density with a variance that
		// is a term is a summand, since it is undefined where the variance
		// is not positive, and a mixture of such has its mass and its mean;
		// so is a rate or a curvature that is negative by its form, and a
		// quotient between bounds that are numbers of which one is strict;
		// between bounds that are not strict a quotient adds by its
		// structure, see `Tame` below. A value
		// that may be missing stands under the guard of its domain: the
		// guards leave the sum together where every value is a term for the
		// scalar simplifier, and stay beside a value of another form. A
		// summand under a guard that does not mention the axis is such a
		// summand without it, under the guard. Not such summands: a
		// Gaussian with a factor that exists whatever the variance is and an
		// exponential with a symbolic rate. Each is observed as the rest.
		// The quotient with a symbolic bound is observed as the rest too:
		// the guard over the sum is the domain of the sum, and leaves.
		if(c.name.indexOf("Alone")==0){
			bool among(string[] names...){ foreach(name;names) if(c.name=="Alone"~name) return true; return false; }
			bool has(string evidence){ return certificate.indexOf("Distribution."~evidence)>=0; }
			bool retained=false,rest=among("Scale","RateTerm","BoundTerm");
			bool guarded=among("Normal","Mixture","MixtureMean","MixtureWeights","Fronted","Function");
			enforce((text.indexOf("∫")>=0)==retained,c.name~": "~text);
			enforce(has("DensityProgram.presentation_mass_pieces")!=(retained||rest),c.name~" sum of observations");
			enforce(has("DensityProgram.presentation_mass_rest")==rest,c.name~" rest beside an observation");
			enforce(has("DensityProgram.observed_piece ")==!(retained||guarded||rest),c.name~" value that exists everywhere");
			enforce(has("DensityProgram.observed_piece_guarded ")==guarded,c.name~" value under the guard of its domain");
			enforce(has("DensityProgram.GuardedSum.sound")==among("Normal","Mixture","MixtureMean"),c.name~" guards that leave the sum together");
			enforce(has("StepSource.guard_piece ")==among("Function"),c.name~" guard in front of a summand");
			enforce(has("DensityProgram.domain_guard ")==among("Rate","Quotient","Tail","Constant","Three"),c.name~" value under a guard");
			enforce(has("DensityProgram.domain_after ")==among("MixtureWeights"),c.name~" value after its factors");
			enforce(has("DensityProgram.domain_add ")==among("Constant"),c.name~" value that is a sum");
			enforce(has("DensityProgram.presentation_mass_gaussian_curvature")==(guarded||among("Curvature","Scale")),c.name~" curvature that is a term");
			enforce(has("DensityProgram.mass_strict_guard")==among("Normal","Mixture","MixtureMean","MixtureWeights","Fronted","Scale"),c.name~" strict guard around the weight");
			if(c.name=="AloneFronted") enforce(has("StepSource.front_guard_piece "),c.name~" condition in front of a summand");
		}
		// The rest of a sum. Beside observations that add, the last summand
		// may be anything: where they exist the sum is integrable exactly
		// where that summand is, and where one of them is missing the sum is
		// undefined somewhere. So the weight has their values plus the
		// observation of the rest, which is then taken by itself in any of
		// the ways there are: a Gaussian whose curvature is a term, an
		// exponential beyond a bound whose rate is a term. Only where that
		// can be observed, and where no other step applies. The rest may
		// stand anywhere in the sum. Two summands that are not observations
		// that add keep the integral: their sum may be integrable where
		// neither of them is.
		if(c.name.indexOf("Beside")==0){
			bool among(string[] names...){ foreach(name;names) if(c.name=="Beside"~name) return true; return false; }
			bool has(string evidence){ return certificate.indexOf("Distribution."~evidence)>=0; }
			bool retained=among("Two");
			enforce((text.indexOf("∫")>=0)==retained,c.name~": "~text);
			enforce(has("DensityProgram.presentation_mass_rest")!=retained,c.name~" rest beside observations");
			enforce(!has("DensityProgram.presentation_mass_pieces"),c.name~" sum of observations only");
			enforce(has("StepSource.Apart.left ")==among("Middle","Moment","Scaled","Fronted","Factor","Rate"),c.name~" rest in front");
			enforce(has("StepSource.Apart.right ")==among("Four","Quotient","Below","Function"),c.name~" rest behind");
			enforce(has("StepSource.Apart.inLeft ")==among("Four","Moment","Scaled"),c.name~" rest in the first summand");
			enforce(has("StepSource.Apart.inRight ")==among("Four","Middle"),c.name~" rest in the second summand");
			enforce(has("StepSource.Piece.add ")==among("Four","Middle","Moment","Scaled"),c.name~" several observations");
			enforce(has("DensityProgram.presentation_mass_gaussian_curvature")==!(retained||among("Rate","Below")),c.name~" curvature that is a term");
			enforce(has("DensityProgram.presentation_mass_direct")==among("Quotient","Rate","Below"),c.name~" rate that is a term, or a quotient");
			if(c.name=="BesideQuotient") enforce(has("DensityProgram.observed_piece "),c.name~" observation by itself");
			if(c.name=="BesideFronted") enforce(has("DensityProgram.mass_guard"),c.name~" condition in front of the rest");
		}
		// A sum of observations between bounds, each with bounds of its own:
		// every summand is integrable or missing somewhere, so the observation
		// of the sum is the sum of the observations. A summand that cannot be
		// observed keeps the integral.
		if(c.name.indexOf("Pieces")==0){
			bool retained=c.name=="PiecesGrowing";
			enforce((certificate.indexOf("Distribution.DensityProgram.presentation_mass_pieces")>=0&&certificate.indexOf("Distribution.StepSource.Piece.add")>=0)!=retained,c.name~" certificate");
			enforce((text.indexOf("∫")>=0)==retained,c.name~": "~text);
			if(!retained){
				// The lemma of every kind of summand is exercised.
				bool interval=c.name=="PiecesInterval"||c.name=="PiecesPolynomial"||c.name=="PiecesThree"||c.name=="PiecesNested";
				bool above=c.name!="PiecesNested"&&c.name!="PiecesWhole",below=c.name!="PiecesShifted"&&c.name!="PiecesInterval"&&c.name!="PiecesPolynomial";
				enforce((certificate.indexOf("Distribution.StepSource.interval_piece")>=0)==interval,c.name~" between two bounds");
				enforce((certificate.indexOf("Distribution.StepSource.halfline_piece")>=0)==above,c.name~" above a bound");
				enforce((certificate.indexOf("Distribution.StepSource.upper_piece")>=0)==below,c.name~" below a bound");
			}
			if(c.name=="PiecesVertex") enforce(certificate.indexOf("Distribution.StepSource.HalfLineTerms.gaussian")>=0,c.name~" vertex");
			if(c.name=="PiecesWhole") enforce(certificate.indexOf("Distribution.StepSource.gaussian_piece ")>=0,c.name~" summand on the whole line");
			if(c.name=="PiecesScaled") enforce(certificate.indexOf("Distribution.StepSource.HalfLineTerms.scaled")>=0&&certificate.indexOf("Distribution.StepSource.UpperTerms.scaled")>=0,c.name~" scale");
			if(c.name=="PiecesGuarded") enforce(certificate.indexOf("Distribution.DensityProgram.mass_guard")>=0,c.name~" guard free of the axis");
		}
		// A factor or a mask of such a sum goes under it, where every summand is
		// then such an observation: a product and a mask distribute over a sum
		// for every definedness pattern, and each summand takes its normal
		// form by itself, the guards of the domains around the sum. A growing
		// exponential can still prevent elimination. With a domain that mentions
		// the axis the simplifier leaves the weight under a guard that does not.
		// That guard leaves
		// the observation whatever is under it, so a step that is tried
		// looks under it for what can be observed.
		if(c.name.indexOf("Spread")==0){
			bool retained=c.name=="SpreadGrowing";
			bool mask=c.name.indexOf("SpreadMask")==0||c.name=="SpreadSymbolicBound"||c.name=="SpreadPower",guarded=c.name=="SpreadDomain"||c.name=="SpreadRoot"||c.name=="SpreadAxisDomain";
			enforce((certificate.indexOf("Distribution.DensityProgram.mass_pointwise")>=0)!=retained,c.name~" certificate");
			enforce((text.indexOf("∫")>=0)==retained,c.name~": "~text);
			if(!retained){
				enforce((certificate.indexOf("Value.mask_add")>=0)==mask,c.name~" mask of a sum");
				enforce(certificate.indexOf("Value.add_mul")>=0||certificate.indexOf("Value.mul_add")>=0||mask,c.name~" factor of a sum");
				enforce((certificate.indexOf("Distribution.DensityProgram.GuardedSum.sound")>=0)==guarded,c.name~" domains");
				enforce(certificate.indexOf("Binding.preserveDomain")>=0,c.name~" normal forms");
				enforce(certificate.indexOf("Distribution.DensityProgram.presentation_mass_pieces")>=0,c.name~" observations");
			}
			if(c.name=="SpreadNested") enforce(certificate.indexOf("Value.add_mul")>=0&&certificate.indexOf("Value.mul_add")>=0,c.name~" both sides");
			if(c.name=="SpreadGuarded") enforce(certificate.indexOf("Distribution.DensityProgram.mass_guard")>=0,c.name~" guard free of the axis");
		}
		// A weight with absolute values is first split where their arguments
		// change sign: a partial value is the sum of its masks on the pieces
		// between those points, and under the mask of a piece each absolute
		// value is its argument or the opposite. The guards of the domains of
		// the observations beyond a single bound leave their sum. A point
		// that is a term, as in `abs(x-a)`, splits the weight the same way
		// where it exists for every value of the parameters: into its masks
		// below the point and from it on, which asks nothing else of the
		// point. Under the bound of a piece the simplifier knows the sign of
		// the argument, also where the slope is not one. Two such points give
		// four pieces, and with a point that is a number the pieces of the
		// pieces. A piece whose value is a product of sums is multiplied out.
		// A remaining piece may split again at another numeric point.
		// Nonlinear arguments, more than two symbolic points, a point
		// that may be missing, an absolute value inside another, a rate that
		// is a term and a piece that is not observed keep the integral.
		if(c.name.indexOf("Absolute")==0){
			bool among(string[] names...){ foreach(name;names) if(c.name==name) return true; return false; }
			bool term=c.name.indexOf("AbsoluteTerm")==0||c.name=="AbsoluteSymbolic";
			bool retained=among("AbsoluteSquare","AbsoluteGrowing","AbsoluteTermPartial","AbsoluteTermThree","AbsoluteTermInner","AbsoluteTermRateTerm");
			bool number=!term||among("AbsoluteTermMixed","AbsoluteTermFunction");
			bool several=among("AbsoluteTwo","AbsoluteThree","AbsoluteMany","AbsoluteProduct"),domain=among("AbsoluteDomain","AbsoluteRoot","AbsoluteTermDomain");
			enforce((certificate.indexOf("Value.split ")>=0)==(number&&!retained),c.name~" split at a number");
			enforce((certificate.indexOf("Value.split_at ")>=0)==(term&&!retained),c.name~" split at a term");
			enforce((certificate.indexOf("Distribution.DensityProgram.mass_pointwise")>=0)!=retained,c.name~" certificate");
			enforce((text.indexOf("∫")>=0)==retained,c.name~": "~text);
			if(!retained){
				enforce((certificate.indexOf("Value.split_between")>=0)==several,c.name~" pieces between two points");
				enforce(certificate.indexOf("Distribution.DensityProgram.presentation_mass_pieces")>=0,c.name~" observations");
				enforce((certificate.indexOf("Distribution.DensityProgram.GuardedSum.sound")>=0)==domain,c.name~" domains");
			}
			// The second split is of a sum already: its masks go under that sum.
			if(among("AbsoluteTermTwo","AbsoluteTermMixed","AbsoluteTermFunction")) enforce(certificate.indexOf("Value.mask_add")>=0,c.name~" pieces of pieces");
			// The variable of an outer integral, and of a function, is a
			// parameter where the body is normalized once more.
			if(among("AbsoluteTermFunction","AbsoluteTermNested")) enforce(certificate.indexOf(".lamOpened ")>=0,c.name~" variable of the function as a parameter");
			if(c.name=="AbsoluteTermGuarded") enforce(certificate.indexOf("Distribution.DensityProgram.mass_guard")>=0,c.name~" guard free of the axis");
			if(c.name=="AbsoluteGuarded") enforce(certificate.indexOf("Distribution.DensityProgram.mass_guard")>=0,c.name~" guard free of the axis");
			// A factor of a sum of pieces: the masks of the split go under the
			// sum, and a summand on the other side vanishes.
			if(c.name=="AbsolutePieces") enforce(certificate.indexOf("Value.mask_add")>=0&&certificate.indexOf("Value.mul_add")>=0,c.name~" factor of a sum");
		}
		// Other bounds of a Gaussian: an antiderivative with the error function
		// around the vertex, after that of the polynomial up to its constant.
		// Between two bounds it has the error function itself, beyond a single
		// bound its complement, which vanishes at that end, below a bound with
		// the argument reflected. The constant and linear coefficients of the
		// exponent may be terms that do not mention the axis: the exponent is
		// then a quadratic by its structure, the vertex a multiple of the
		// linear coefficient, and a coefficient that is undefined leaves the
		// observation undefined. A curvature that is not negative or a term,
		// another exponent and a polynomial of too high a degree in front of
		// such coefficients keep their integral.
		if(c.name.indexOf("Erf")==0){
			bool retained=c.name=="ErfGrowing"||c.name=="ErfQuartic"||c.name=="ErfSymbolicCurvature"||c.name=="ErfSymbolicDegree";
			bool symbolic=c.name.indexOf("ErfSymbolic")==0&&c.name!="ErfSymbolicBounds"&&!retained;
			// Under a polynomial the rest of the antiderivative stands beside
			// the error function: a polynomial in the bound and in the linear
			// coefficient times the exponential of the quadratic, at each bound.
			bool polynomial=c.name=="ErfSymbolicPolynomial"||c.name=="ErfSymbolicPositive"||c.name=="ErfSymbolicSecond"||c.name=="ErfSymbolicQuadratic";
			bool above=c.name=="ErfAbove"||c.name=="ErfNormalTail"||c.name=="ErfAboveScaled"||c.name=="ErfVertexSum"||c.name=="ErfGuarded"||
				c.name=="ErfSymbolicTail"||c.name=="ErfSymbolicSum"||c.name=="ErfSymbolicPositive";
			bool below=c.name.indexOf("ErfBelow")==0||c.name=="ErfNormalCdf"||c.name=="ErfSymbolicCdf"||c.name=="ErfSymbolicUndefined"||c.name=="ErfSymbolicFunction"||
				c.name=="ErfSymbolicSecond";
			bool scaled=c.name=="ErfNormalTail"||c.name=="ErfNormalCdf"||c.name=="ErfNormalInterval"||c.name=="ErfScaled"||c.name=="ErfAboveScaled"||c.name=="ErfBelowScaled"||
				c.name=="ErfOffset"||c.name=="ErfDomain";
			auto terms="Distribution.StepSource."~(below?"UpperTerms":above?"HalfLineTerms":"IntervalTerms")~
				(polynomial?".symbolicErfPolynomial ":symbolic?".symbolicErf ":scaled?".scaledErf ":".erf ");
			enforce((certificate.indexOf(terms)>=0)!=retained,c.name~" certificate");
			enforce((text.indexOf("∫")>=0)==retained,c.name~": "~text);
			// The table of the rest is elaborated to its end, and its first
			// row has no power of the linear coefficient in front.
			enforce((certificate.indexOf(".symbolicErfPolynomial ([[")>=0)==polynomial,c.name~" rest");
			enforce((certificate.indexOf("]] :) ([")>=0)==polynomial,c.name~" table elaborated to its end");
			if(polynomial) enforce(certificate.indexOf("Distribution.StepSource.MomentTerms.bare")>=0,c.name~" first row");
			// An exponent without a constant part has a zero in its place.
			if(symbolic) enforce((certificate.indexOf("Distribution.StepSource.Quadratic.fill0")>=0)==(c.name=="ErfSymbolicScaled"),c.name~" constant part");
			if(c.name=="ErfSymbolicSum") enforce(certificate.indexOf("HalfLineTerms.pure")>=0&&certificate.indexOf("HalfLineTerms.add")>=0,c.name~" terms");
			if(c.name=="ErfSymbolicUndefined") enforce(certificate.indexOf("UpperTerms.guard")>=0,c.name~" domain");
			if(c.name=="ErfSum") enforce(certificate.indexOf("IntervalTerms.pure")>=0&&certificate.indexOf("IntervalTerms.add")>=0,c.name~" terms");
			if(c.name=="ErfVertexSum") enforce(certificate.indexOf("HalfLineTerms.gaussian")>=0&&certificate.indexOf("HalfLineTerms.add")>=0,c.name~" vertex");
			if(c.name=="ErfOffset") enforce(certificate.indexOf("Limit.EventualScaled.exp_curve")>=0,c.name~" offset");
			if(c.name=="ErfDomain") enforce(certificate.indexOf("IntervalTerms.guard")>=0,c.name~" domain");
			if(c.name=="ErfGuarded") enforce(certificate.indexOf("Distribution.DensityProgram.mass_guard")>=0,c.name~" guard free of the axis");
		}
		// Beyond a single bound, a constant times the exponential of a
		// quadratic whose curvature is a term that does not mention the axis
		// and cannot vanish, by its form: the exponential is integrable
		// exactly where the curvature is negative, and the closed form with
		// the complement of the error function is missing exactly where it is
		// positive, the root of a negative number. So the distribution function
		// of a normal law whose variance is a term needs no guard but that of
		// its domain. A scale that may vanish has the result under its mask.
		// A curvature that may be zero, where the exponent is linear, and a
		// polynomial in front keep their integral.
		if(c.name.indexOf("Cdf")==0){
			bool retained=c.name=="CdfVanishing"||c.name=="CdfPolynomial";
			bool below=c.name=="CdfNormal"||c.name=="CdfDeviation"||c.name=="CdfFunction"||c.name=="CdfBelowScale";
			bool masked=c.name=="CdfScale"||c.name=="CdfBelowScale";
			enforce((certificate.indexOf("Distribution.DensityProgram.presentation_mass_direct")>=0)!=retained,c.name~" certificate");
			enforce((certificate.indexOf("Distribution.StepSource.curvature_"~(below?"below":"above")~(masked?"_masked ":" "))>=0)!=retained,c.name~" curvature");
			enforce((certificate.indexOf("Distribution.StepSource.masked_guard_integral")>=0)!=retained,c.name~" domain");
			enforce((text.indexOf("∫")>=0)==retained,c.name~": "~text);
			// An exponent without a constant or a linear part has a zero there.
			if(!retained){
				enforce((certificate.indexOf("Distribution.StepSource.Quadratic.fill0")>=0)==(c.name=="CdfTail"||c.name=="CdfScale"||c.name=="CdfBelowScale"),c.name~" constant part");
				enforce((certificate.indexOf("Distribution.StepSource.Quadratic.fill1")>=0)==(c.name=="CdfTail"||c.name=="CdfScale"),c.name~" linear part");
			}
		}
		// Beyond a single bound, a rational polynomial times the exponential of
		// a linear exponent whose rate is a term that does not mention the
		// axis: it is integrable exactly where the rate has the sign of decay,
		// and the value of the antiderivative at the bound stands under the
		// guard of that sign. That value is the exponential times a polynomial
		// in the bound and in the inverse of the rate: the certificate has its
		// rows as a table, whose first row is zero, and the monomials of the
		// others at the bound. Where the rate has the other sign the integrand
		// is defined and not integrable, so this is the integral of the mask
		// itself and not a term of an observation that adds. A scale that may
		// vanish leaves the zero function: the guard then holds there too,
		// around the mask of the scale. A polynomial of too high a degree or
		// with coefficients that are terms keeps its integral. Beside
		// another summand it is the rest of the sum, as below.
		//
		// Between two bounds the same is integrable whatever the rate, and a
		// term like any other, also of a sum. Where the rate is not zero its
		// integral is the difference of that antiderivative at the bounds;
		// where it is zero, the exponential of the constant times the
		// difference of an antiderivative of the polynomial. The two stand
		// under the masks of that test. The certificate has the table and
		// that antiderivative, and at each bound the monomials of both.
		if(c.name=="RateBetweenTermsFactor"){
			// A product with a sum of such terms is not read as it is
			// written: it is multiplied out, and is then a sum of them.
			enforce(text.indexOf("∫")<0,c.name~": "~text);
			enforce(certificate.indexOf("Distribution.DensityProgram.presentation_mass_interval")>=0&&certificate.indexOf("Distribution.StepSource.IntervalTerms.rate (")>=0&&
				certificate.indexOf("Distribution.StepSource.IntervalTerms.add")>=0,c.name~" sum of rates between bounds");
		}else if(c.name.indexOf("RateBetween")==0){
			bool retained=c.name=="RateBetweenDegree"||c.name=="RateBetweenTermsDegree";
			// Under a polynomial whose coefficients are terms the integral is
			// linear in them: each meets the table and the antiderivative of
			// its power times the rational polynomial.
			bool terms=c.name.indexOf("RateBetweenTerms")==0&&!retained;
			enforce((certificate.indexOf("Distribution.StepSource.IntervalTerms.rate (")>=0)==(!retained&&!terms),c.name~" rate between bounds");
			enforce((certificate.indexOf("Distribution.StepSource.IntervalTerms.rateTerms (")>=0)==terms,c.name~" coefficients that are terms");
			enforce((certificate.indexOf("Distribution.DensityProgram.presentation_mass_interval")>=0)!=retained,c.name~" certificate");
			enforce((text.indexOf("∫")>=0)==retained,c.name~": "~text);
			// The tables and the antiderivatives of the polynomial are
			// elaborated to their end, one after the other.
			enforce((certificate.indexOf("]] :) ([(0 : ℚ), ")>=0)==(!retained&&!terms),c.name~" table and antiderivative");
			enforce((certificate.indexOf("]]] :) ([[(0 : ℚ), ")>=0)==terms,c.name~" tables and antiderivatives");
			// A bound that is a closed zero leaves only the constants; at
			// another one a monomial is skipped where its coefficient is zero.
			bool origin=c.name!="RateBetweenBounds"&&c.name!="RateBetweenScaled"&&c.name!="RateBetweenTermsBounds"&&!retained;
			bool skipped=c.name=="RateBetweenPolynomial"||c.name=="RateBetweenScaled"||c.name=="RateBetweenCircle"||terms;
			enforce((certificate.indexOf("Distribution.StepSource.RowTerms.vanish")>=0)==origin,c.name~" bound that is zero");
			enforce((certificate.indexOf("Distribution.StepSource.RowTerms.zero")>=0)==skipped,c.name~" coefficient that is zero");
			enforce((certificate.indexOf("Distribution.StepSource.IntervalTerms.add")>=0)==(c.name=="RateBetweenSum"),c.name~" sum");
			bool domain=c.name=="RateBetweenInverse"||c.name=="RateBetweenTermsProduct";
			enforce((certificate.indexOf("Distribution.StepSource.IntervalTerms.guard")>=0)==domain,c.name~" domain");
			// A coefficient that is absent meets nothing: neither the rows of
			// its table nor its antiderivative.
			enforce((certificate.indexOf("Distribution.StepSource.MomentTerms.absent [(0 : ℚ), (0 : ℚ), ((1) / (2) : ℚ)]")>=0)==(c.name=="RateBetweenTermsBounds"),c.name~" absent coefficient");
			// The masks of the test stay where the rate may vanish.
			enforce((text.indexOf("≠0]")>=0)==(!retained&&!domain&&c.name!="RateBetweenCircle"),c.name~": "~text);
			if(c.name=="RateBetweenGuarded") enforce(certificate.indexOf("Distribution.DensityProgram.mass_guard")>=0,c.name~" guard free of the axis");
		}else if(c.name.indexOf("Rate")==0){
			bool retained=c.name=="RateDegree"||c.name=="RateTerms";
			bool below=c.name=="RateBelow"||c.name=="RateCircle"||c.name=="RateBelowMasked"||c.name=="RateBelowPolynomial"||c.name=="RateBelowZero"||c.name=="RateBelowMean";
			bool masked=c.name=="RateDensity"||c.name=="RateSurvival"||c.name=="RateBelowMasked"||c.name=="RateMean"||c.name=="RateSecond"||c.name=="RateBelowMean"||
				c.name=="RateMeanFunction";
			enforce((certificate.indexOf("Distribution.DensityProgram.presentation_mass_direct")>=0)!=retained,c.name~" certificate");
			enforce((certificate.indexOf("Distribution.StepSource.rate_"~(below?"below":"above")~(masked?"_masked ":" "))>=0)!=retained,c.name~" rate");
			enforce((text.indexOf("∫")>=0)==retained,c.name~": "~text);
			// The table is elaborated to its end before the rows meet it, and
			// its first row is absent. At a bound that is a closed zero only
			// the constants of the rows stand; elsewhere a monomial is skipped
			// where its coefficient is zero.
			bool origin=c.name=="RatePolynomial"||c.name=="RateMean"||c.name=="RateSecond"||c.name=="RateFraction"||c.name=="RateGamma"||c.name=="RateFactorial"||
				c.name=="RateInverse"||c.name=="RateBelowZero";
			enforce((certificate.indexOf("]] :) ")>=0)!=retained,c.name~" table elaborated to its end");
			enforce((certificate.indexOf("Distribution.StepSource.MomentTerms.absent [(0 : ℚ)]")>=0)!=retained,c.name~" row without a power");
			enforce((certificate.indexOf("Distribution.StepSource.RowTerms.vanish")>=0)==origin,c.name~" bound that is zero");
			enforce((certificate.indexOf("Distribution.StepSource.RowTerms.zero")>=0)==(c.name=="RateShifted"),c.name~" coefficient that is zero");
			// The lemma of a scale that cannot vanish is exercised, and the
			// strict guard of the domain of the value.
			enforce((certificate.indexOf("Distribution.StepSource.masked_guard_integral")>=0)==(c.name=="RateScale"||c.name=="RateGamma"||c.name=="RateInverse"),c.name~" domain");
			enforce((certificate.indexOf("Distribution.StepSource.Nonvanishing.")>=0)==(c.name=="RateScale"||c.name=="RateCircle"||c.name=="RateInverse"),c.name~" scale");
			if(c.name=="RateGuarded"||c.name=="RatePolynomialGuarded") enforce(certificate.indexOf("Distribution.DensityProgram.mass_guard")>=0,c.name~" guard free of the axis");
		}
		// A strict guard that does not mention the axis leaves the observation,
		// from the top of a weight or of a factor of it, whether or not the
		// rest is then observed; the scalar under it is simplified there. A
		// guard that mentions the axis as the negation of the bound in front,
		// or else the domain of the value, leaves from behind that bound.
		if(c.name.indexOf("StrictGuard")==0&&c.name.indexOf("StrictGuardPoint")!=0){
			enforce(certificate.indexOf("Distribution.DensityProgram.mass_strict_guard")>=0,c.name~" strict guard certificate");
			enforce(certificate.indexOf("Distribution.DensityProgram.Hoists.here")>=0,c.name~" guard");
			bool retained=c.name=="StrictGuardRetained";
			enforce((text.indexOf("∫")>=0)==retained,c.name~": "~text);
			if(!retained&&c.name!="StrictGuardAxis") enforce(certificate.indexOf("presentation_mass_gaussian_")>=0&&certificate.indexOf(".scalarSimplify ")>=0,c.name~" under the guard");
			if(c.name=="StrictGuardTwo") enforce(certificate.indexOf("Hoists.right")>=0,c.name~" factor");
			if(c.name=="StrictGuardAxis") enforce(certificate.indexOf("Hoists.left")>=0&&certificate.indexOf("Distribution.DensityProgram.mass_beyond_domain ")>=0,c.name~": "~text);
		}
		// A limit is evaluated by structure with evidence for every term. A
		// body that has no limit, or one outside the fragment, keeps its binder.
		if(c.name.indexOf("Limit")==0){
			bool retained=c.name=="LimitGrowing"||c.name=="LimitPolynomial"||c.name=="LimitWrongEnd"||c.name=="LimitOscillating"||
				c.name=="LimitGuardOscillating"||c.name=="LimitPiecewiseGrowing"||c.name=="LimitVisibleGrowth"||
				c.name=="LimitReciprocalParameter"||c.name=="LimitInteriorBoundary"||c.name=="LimitQuotientLarger"||c.name=="LimitQuotientParameter"||
				c.name=="LimitExponentCubicGrowing"||c.name=="LimitGaussianSymbolicCurvature"||c.name=="LimitGaussianSymbolicGrowing"||c.name=="LimitOffsetGrowing";
			enforce((certificate.indexOf("Limit.Exact.sound")>=0)!=retained,c.name~" limit certificate");
			enforce((text.indexOf("lim[")>=0)==retained,c.name~": "~text);
			// A bracket or a guard is decided beyond its last cut, and a bound
			// that does not mention the variable is passed where it is defined.
			if(c.name.indexOf("LimitBracket")==0) enforce(certificate.indexOf("Limit.Exact.of_eventual")>=0,c.name);
			if(c.name=="LimitBracket"||c.name=="LimitBracketBottom"||c.name=="LimitBracketAffine") enforce(certificate.indexOf("Limit.Eventual.step")>=0,c.name);
			if(c.name=="LimitBracketBounds"||c.name=="LimitBracketPartialBound")
				enforce(certificate.indexOf("Limit.Eventual.bound_le")>=0&&certificate.indexOf("Limit.Eventual.step")<0,c.name);
			if(c.name=="LimitBracketPartialBound") enforce(text.indexOf("a≠0")>=0,c.name~": "~text);
			// A guard that is eventually false masks whatever it guards, and a
			// piecewise polynomial factor counts beyond its last cut: where it
			// is zero there the product vanishes whatever the exponential does.
			if(c.name=="LimitConditionalDecay") enforce(certificate.indexOf("Limit.Exact.conditional ")>=0&&certificate.indexOf("Limit.Exact.decay ")>=0,c.name);
			if(c.name.indexOf("LimitHidden")==0||c.name.indexOf("LimitTwoSided")==0)
				enforce(certificate.indexOf("Limit.Eventual.mask_never")>=0,c.name);
			if(c.name=="LimitHiddenGrowthBound") enforce(certificate.indexOf("Limit.never_bound")>=0,c.name);
			if(c.name.indexOf("LimitAbsolute")==0||c.name=="LimitPiecewiseFactor"||c.name=="LimitPiecewiseZero")
				enforce(certificate.indexOf("Limit.EventualExp.piece ")>=0,c.name);
			if(c.name=="LimitPiecewiseZero") enforce(certificate.indexOf("Limit.vanishes_zero")>=0,c.name);
			if(c.name=="LimitAbsoluteBottom"||c.name=="LimitPiecewiseFactor") enforce(certificate.indexOf("Limit.EventualScaled.")>=0,c.name);
			// Continuous operations keep a limit: builtins that are defined
			// everywhere, partial ones at a rational limit inside their domain,
			// and the reciprocal of a rational limit other than zero. A strict
			// guard that is eventually decided lets its value through.
			if(c.name=="LimitLogistic"||c.name=="LimitReciprocal") enforce(certificate.indexOf("Limit.Exact.inv")>=0&&certificate.indexOf("Limit.nonzero_literal")>=0,c.name);
			if(c.name=="LimitReciprocalStep"||c.name=="LimitReciprocalZero") enforce(certificate.indexOf("Limit.Exact.inv")<0&&certificate.indexOf("Limit.Exact.of_eventual")>=0,c.name);
			if(c.name.indexOf("LimitContinuous")==0||c.name=="LimitComplex") enforce(certificate.indexOf(c.name=="LimitContinuousAbsolute"?"Limit.Exact.abs":"Limit.Exact.regular")>=0,c.name);
			if(c.name.indexOf("LimitInterior")==0&&!retained) enforce(certificate.indexOf("Limit.Exact.interior")>=0,c.name);
			if(c.name=="LimitStrictGuard"||c.name=="LimitStrictGuardUndefined") enforce(certificate.indexOf("Limit.Eventual.binary Binding.guardValue")>=0,c.name);
			if(c.name=="LimitStrictGuardDecay") enforce(certificate.indexOf("Limit.Exact.guard")>=0,c.name);
			// A quotient of polynomials tends at both ends to the quotient of
			// the coefficients at the degree of its denominator, unless the
			// numerator has a larger one.
			if(c.name.indexOf("LimitQuotient")==0&&!retained)
				enforce(certificate.indexOf("Limit.Exact.quotient Limit.Infinite."~(c.name=="LimitQuotientBottom"||c.name=="LimitQuotientPower"?"bottom":"top"))>=0,c.name);
			// The exponential of a polynomial that descends dominates every
			// polynomial: the exponent stays below a decaying linear rate.
			bool symbolic=c.name.indexOf("LimitGaussianSymbolic")==0;
			if(c.name=="LimitGaussian")
				enforce(certificate.indexOf("Limit.Escapes.expZero ")>=0&&certificate.indexOf("Limit.Escapes.polynomial ")>=0,c.name);
			else if((c.name.indexOf("LimitGaussian")==0||c.name.indexOf("LimitExponent")==0)&&!retained&&!symbolic)
				enforce(certificate.indexOf("Limit.EventualExp.exp")>=0&&certificate.indexOf("Limit.decays_at"~(c.name=="LimitGaussianMoment"||
					c.name=="LimitExponentShiftedBottom"||c.name=="LimitExponentCubic"?"Bot":"Top"))>=0,c.name);
			// With a constant or linear coefficient that does not mention the
			// variable the exponent is a quadratic by its structure: a negative
			// rational curvature decides the limit at both ends.
			if(symbolic&&!retained)
				enforce(certificate.indexOf("Limit.Exact.gaussian Limit.Infinite."~(c.name=="LimitGaussianSymbolicMoment"?"bottom":"top"))>=0&&
					certificate.indexOf("Distribution.StepSource.Quadratic.")>=0,c.name);
			// The limit of an integral between bounds is the limit of its
			// closed form behind the guard that orders the bounds.
			if(c.name=="LimitMask"||c.name.indexOf("LimitIntegral")==0) enforce(certificate.indexOf("Limit.Exact.mask")>=0,c.name);
			if(c.name.indexOf("LimitIntegral")==0) enforce(certificate.indexOf("Distribution.DensityProgram.presentation_mass_interval")>=0,c.name);
		}
		// A total weight is evaluated at the inverse point of an affine graph.
		// A weight that is missing somewhere keeps the ordered rows.
		if(c.name.indexOf("WeightedAffine")==0&&c.name!="WeightedAffineMean"&&c.name!="WeightedAffineMoment")
			enforce((certificate.indexOf("_affine_weighted_rule")>=0)==(c.name!="WeightedAffinePartialWeight"),c.name~": "~text);
		// A polynomial on every cell of a rational grid is integrated cell by
		// cell. Nonzero tails are not.
		if(c.name=="StepNonconstant"||c.name.indexOf("Polynomial")==0){
			bool retained=c.name=="PolynomialUnbounded"||c.name=="PolynomialEverywhere"||c.name=="PolynomialAbsoluteNested";
			// The kink of an absolute value of an affine expression is a cut.
			if(c.name.indexOf("PolynomialAbsolute")==0) enforce((certificate.indexOf("StepSource.polynomial_abs")>=0)!=retained,c.name~" absolute value");
			enforce((certificate.indexOf("Distribution.DensityProgram.presentation_mass_polynomial")>=0)!=retained,c.name~" polynomial certificate");
			enforce((text.indexOf("∫")>=0)==retained,c.name~": "~text);
		}
		write(buildPath(directory,c.name~".lean"),certificate);
	}
	auto owner=Session.open(),a=owner.arena; FunctionSyntax s;
	foreach(source;[
		"μ(d:Distribution(ℝ)).addD(δ((1:ℝ)),scaleD(1/2,bindD(d,λ(x:ℝ).δ(5-2*x))))",
		"μ(d:Distribution(ℝ)).addD(δ((1:ℝ)),scaleD(1/2,bindD(d,λ(x:ℝ).δ(5-x/0))))",
		"μ(d:Distribution(ℕ)).addD(δ(0),scaleD(massD(d),bindD(d,λ(n:ℕ).δ(n+1))))",
		"μ(d:Distribution(ℕ)).addD(scaleD(massD(d),δ(0)),scaleD(1/2,bindD(d,λ(n:ℕ).δ(n+1))))",
		"μ(d:Distribution(ℕ)).addD(δ(0),scaleD(1/2,bindD(d,λ(n:ℕ).δ(n+n))))",
		"μ(d:Distribution(ℝ)).scaleD(1/2,addD(δ(massD(d)),d))", "μ(d:Distribution(ℝ)).scaleD(-1,addD(δ(0),d))",
		"μ(d:Distribution(ℝ)).addD(scaleD(-1,d),d)", "μ(d:Distribution(ℝ)).Λx. x·d[x]",
		"μ(d:Distribution(ℝ)).addD(δ(0),scaleD(massD(d),d))", "μ(d:Distribution(ℝ)).addD(Λx.λ[x],scaleD(1/2,d))",
		"(μ(d:Distribution(ℝ)).guard(massD(d)=0,addD(δ((1:ℝ)),scaleD(1/2,d))))",
		"(μ(d:Distribution(ℝ)).if massD(d)=0 then addD(δ((1:ℝ)),scaleD(1/2,d)) else addD(δ((2:ℝ)),scaleD(1/4,d)))",
		"(μ(d:Distribution(ℝ)).if a<0 then addD(δ((1:ℝ)),scaleD(1/2,d)) else addD(δ(massD(d)),scaleD(1/2,d)))",
		"μ(d:Distribution(ℝ)).addD(δ(massD(d)),scaleD(1/2,d))",
		"if x<0 then δ(0)[x] else λ[x]", "(λ[x]·δ(x+y)[y])//λ[y]", "Λ(z:ℝ).(λ[x]·δ(x²)[y])//λ[y]",
		"μ(f:ℝ→ℝ).λ(y:ℝ).massD((λ[x]·δ(f(x))[y])//λ[y])",
		"([x<y]·λ[x]·δ(x)[y])//λ[y]", "([0<x]·λ[x]·δ(x+y)[y])//λ[y]",
		"Λy. λ[y ± sqrt(y)]","Λ(n:ℕ). λ[±n]","Λy. δ(0)[1 ± y]","Λy. λ[1+y,]","λ[±sqrt(y)]","λ[-sqrt(y),sqrt(y)]","Λ(n:ℕ). λ[n,n]","Λy. λ[y,true]","inverseCoverD(3)","Λy. λ[y,y | x. x<y]","Λy. λ[y,y | x. x]",
		"radiusImageD(0)","radiusImageD(true,λ(x:ℝ).x)","radiusImageD(0,λ(x:ℝ).x<0)",
		"maskedGraphD(λ(x:ℝ).x,λ(x:ℝ).x)", "maskedGraphD(λ(x:ℝ).0<x,λ(n:ℕ).n)",
		"pushforwardOnD(λ(x:ℝ).x,λ(x:ℝ).x)", "pushforwardOnD(λ(x:ℝ).x<1,λ(n:ℕ).n)",
		"Λ(x:ℕ).λ[x]", "Λ(x:ℝ).δ(x)[x]", "Λ(x:ℝ).λ[x]*λ[x]",
		"λ(d:{q:Distribution(ℝ) | (∫dq q[q])<2}).d", "Λx. ∑(q:ℚ). δ(q)[x]", "Λx. ∑_x δ(x)[x]", "sumD(λ(x:ℝ). δ(x))",
		"Λ(x:ℝ).δ(2)[y]", "δ(2)=δ(2)", "(δ(2):Distribution(𝔹))",
			"μ(f:ℕ→Distribution(ℕ)).λ(n:ℕ).if massD(f(n))<1 then δ(n) else δ(0)",
		"μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if defined(f(n)) then δ((0:ℝ)) else f(n)",
		"μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).Λy. massD(f(n))*λ[y]",
		"μ(f:ℕ→ℝ).λ(n:ℕ).massD(Λ(x:ℝ).f(n)*λ[x])",
		"μ(f:ℕ→ℝ).λ(n:ℕ).densityAtD(Λ(x:ℝ).f(n)*λ[x],0)"
	]) assertThrown(s.run(a,source),source);
	s.declare("n:ℕ");
	assertThrown(s.run(a,"Λ(n:ℕ).δ(λ(n:ℝ^n).0)[n]"),"output-axis dependency in a shadowing binder annotation");
}

int main(string[] args){
	auto dir=args.length>1?args[1]:"build/distributions"; mkdirRecurse(dir); run(dir);
	writeln(cases().length," distribution syntax certificates and rejection tests"); return 0;
}
