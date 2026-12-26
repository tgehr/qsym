module ascending_recurrences_tests;
import qsym;
import std.exception:enforce;
import std.conv:to;
import std.file:write,mkdirRecurse;
import std.path:buildPath;
import std.stdio:writeln;
import std.string:indexOf;
import std.numeric:gcd;
@safe:
// Recursions on ℕ that climb to a literal ceiling c: at or above c they
// return a terminal value, below it they read the successor. The distance
// c - n counts down to zero, so below the ceiling the value is the solved
// countdown read at the distance.
private struct Fraction{ long num,den=1; }
private Fraction reduce(Fraction x){
	auto g=gcd(x.num<0?-x.num:x.num,x.den<0?-x.den:x.den); if(g){ x.num/=g; x.den/=g; }
	if(x.den<0){ x.num=-x.num; x.den=-x.den; }
	return x;
}
private Fraction add(Fraction x,Fraction y){ return reduce(Fraction(x.num*y.den+y.num*x.den,x.den*y.den)); }
private Fraction mul(Fraction x,Fraction y){ return reduce(Fraction(x.num*y.num,x.den*y.den)); }
private struct Case{
	string name,source,sort; ulong ceiling;
	Fraction delegate(ulong) @safe terminal;
	Fraction delegate(ulong,Fraction) @safe step;
	bool closed=true; string parameter; bool reflected=true; ulong stride=1;
}
private Case[] cases(){
	Fraction constant(long v){ return Fraction(v); }
	return [
	// f(n)=10-n below the ceiling.
	Case("Counter","μ(f:ℕ→ℕ).λ(n:ℕ).if n≥10 then 0 else f(n+1)+1","ℕ",10,(n)=>constant(0),(n,v)=>add(v,constant(1))),
	// A power of two.
	Case("Doubling","μ(f:ℕ→ℝ).λ(n:ℕ).if n≥10 then 1 else 2*f(n+1)","ℝ",10,(n)=>constant(1),(n,v)=>mul(v,constant(2))),
	// The other comparisons with the literal, and the climbing row first.
	Case("StrictCeiling","μ(f:ℕ→ℕ).λ(n:ℕ).if n>9 then 3 else f(n+1)+2","ℕ",10,(n)=>constant(3),(n,v)=>add(v,constant(2))),
	Case("ClimbFirst","μ(f:ℕ→ℤ).λ(n:ℕ).if n<10 then f(n+1)-1 else 0","ℤ",10,(n)=>constant(0),(n,v)=>add(v,constant(-1))),
	Case("InclusiveBelow","μ(f:ℕ→ℚ).λ(n:ℕ).if n≤4 then f(n+1)/2 else 1","ℚ",5,(n)=>constant(1),(n,v)=>mul(v,Fraction(1,2))),
	// An affine climb, and a terminal row that reads the state.
	Case("Affine","μ(f:ℕ→ℝ).λ(n:ℕ).if n≥6 then 1 else 3*f(n+1)+1","ℝ",6,(n)=>constant(1),(n,v)=>add(mul(v,constant(3)),constant(1))),
	Case("TerminalState","μ(f:ℕ→ℕ).λ(n:ℕ).if n≥10 then n else f(n+1)+1","ℕ",10,(n)=>constant(cast(long)n),(n,v)=>add(v,constant(1))),
	// A captured rate, here evaluated at p=1/2.
	Case("CapturedRate","λ(p:ℝ).μ(f:ℕ→ℝ).λ(n:ℕ).if n≥8 then 1 else p*f(n+1)","ℝ",8,(n)=>constant(1),(n,v)=>mul(v,Fraction(1,2)),true,"1/2"),
	// Two reads of the successor, and a low ceiling, where the climb is
	// unrolled instead.
	Case("LowCeiling","μ(f:ℕ→ℝ).λ(n:ℕ).if n≥2 then 5 else 2*f(n+1)","ℝ",2,(n)=>constant(5),(n,v)=>mul(v,constant(2)),true,"",false),
	Case("TwoReads","μ(f:ℕ→ℂ).λ(n:ℕ).if n≥4 then 1 else f(n+1)+f(n+1)","ℂ",4,(n)=>constant(1),(n,v)=>add(v,v)),
	// A ceiling that is a captured bound, here evaluated at N=7, the bounds
	// one below the ceiling, and a ceiling that is a term.
	Case("CapturedCeiling","λ(N:ℕ).μ(f:ℕ→ℕ).λ(n:ℕ).if n≥N then 0 else f(n+1)+1","ℕ",7,(n)=>constant(0),(n,v)=>add(v,constant(1)),true,"7"),
	Case("CapturedStrict","λ(N:ℕ).μ(f:ℕ→ℕ).λ(n:ℕ).if n>N then 1 else 3*f(n+1)","ℕ",8,(n)=>constant(1),(n,v)=>mul(v,constant(3)),true,"7"),
	Case("CapturedBelow","λ(N:ℕ).μ(f:ℕ→ℤ).λ(n:ℕ).if n≤N then f(n+1)+2 else 5","ℤ",8,(n)=>constant(5),(n,v)=>add(v,constant(2)),true,"7"),
	Case("CapturedTerm","λ(N:ℕ).μ(f:ℕ→ℕ).λ(n:ℕ).if n<2*N then f(n+1)+3 else 4","ℕ",14,(n)=>constant(4),(n,v)=>add(v,constant(3)),true,"7"),
	// A countdown whose rows read the distance is guessed from its values. A
	// climb by two is solved by the number of its steps.
	Case("StateRatio","μ(f:ℕ→ℝ).λ(n:ℕ).if n≥10 then 1 else f(n+1)*(n+1)/(n+2)","ℝ",10,(n)=>constant(1),(n,v)=>mul(v,Fraction(cast(long)n+1,cast(long)n+2)),true,"",false),
	Case("ClimbByTwo","μ(f:ℕ→ℕ).λ(n:ℕ).if n≥10 then 0 else f(n+2)+1","ℕ",10,(n)=>constant(0),(n,v)=>add(v,constant(1)),true,"",false,2),
	// Tests of the state against literals are tests of the distance: phases
	// of the countdown, its choices decided beyond the ceiling, and its
	// forcing piece by piece.
	Case("PhaseBelow","μ(f:ℕ→ℝ).λ(n:ℕ).if n≥10 then 1 else (if n<5 then f(n+1)+1 else 2*f(n+1))","ℝ",10,(n)=>constant(1),(n,v)=>n<5?add(v,constant(1)):mul(v,constant(2))),
	Case("PhaseAtMost","μ(f:ℕ→ℝ).λ(n:ℕ).if n≥10 then 1 else (if n≤4 then f(n+1)+1 else 2*f(n+1))","ℝ",10,(n)=>constant(1),(n,v)=>n<=4?add(v,constant(1)):mul(v,constant(2))),
	Case("PhaseAbove","μ(f:ℕ→ℚ).λ(n:ℕ).if n≥10 then 1 else (if 4≤n then f(n+1)+1 else f(n+1)/2)","ℚ",10,(n)=>constant(1),(n,v)=>4<=n?add(v,constant(1)):mul(v,Fraction(1,2))),
	Case("PhaseStrict","μ(f:ℕ→ℤ).λ(n:ℕ).if n≥10 then 1 else (if 4<n then f(n+1)+1 else 3*f(n+1))","ℤ",10,(n)=>constant(1),(n,v)=>4<n?add(v,constant(1)):mul(v,constant(3))),
	Case("PhaseAtCeiling","μ(f:ℕ→ℝ).λ(n:ℕ).if 7≤n then 2 else (if n<7 then 2*f(n+1) else f(n+1))","ℝ",7,(n)=>constant(2),(n,v)=>mul(v,constant(2))),
	Case("BeyondBelow","μ(f:ℕ→ℝ).λ(n:ℕ).if n≥10 then 1 else (if n<12 then f(n+1)+1 else 2*f(n+1))","ℝ",10,(n)=>constant(1),(n,v)=>add(v,constant(1))),
	Case("BeyondAtMost","μ(f:ℕ→ℕ).λ(n:ℕ).if n≥10 then 1 else (if n≤12 then 2*f(n+1) else f(n+1)+1)","ℕ",10,(n)=>constant(1),(n,v)=>mul(v,constant(2))),
	Case("BeyondAbove","μ(f:ℕ→ℝ).λ(n:ℕ).if n≥10 then 1 else (if 12≤n then f(n+1)+1 else 2*f(n+1))","ℝ",10,(n)=>constant(1),(n,v)=>mul(v,constant(2))),
	Case("BeyondStrict","μ(f:ℕ→ℝ).λ(n:ℕ).if n>9 then 1 else (if 12<n then f(n+1)+1 else 2*f(n+1))","ℝ",10,(n)=>constant(1),(n,v)=>mul(v,constant(2))),
	Case("PiecewiseClimb","μ(f:ℕ→ℝ).λ(n:ℕ).if n≥10 then 1 else f(n+1)+(if n<3 then 1 else 2)","ℝ",10,(n)=>constant(1),(n,v)=>add(v,constant(n<3?1:2))),
	// A forcing that reads the state through its cast to ℤ is the same
	// polynomial of the distance on ℤ, a polynomial of the countdown.
	Case("CastForcing","μ(f:ℕ→ℝ).λ(n:ℕ).if n≥10 then 1 else 2*f(n+1)+n","ℝ",10,(n)=>constant(1),(n,v)=>add(mul(v,constant(2)),constant(cast(long)n))),
	Case("CastSum","μ(f:ℕ→ℝ).λ(n:ℕ).if 10≤n then 1 else 3+(f(n+1)+n)","ℝ",10,(n)=>constant(1),(n,v)=>add(v,constant(3+cast(long)n))),
	Case("CastRational","μ(f:ℕ→ℚ).λ(n:ℕ).if n≥3 then 2 else 3*f(n+1)+n","ℚ",3,(n)=>constant(2),(n,v)=>add(mul(v,constant(3)),constant(cast(long)n))),
	Case("CastInteger","μ(f:ℕ→ℤ).λ(n:ℕ).if n≤8 then 3*f(n+1)+n else 1","ℤ",9,(n)=>constant(1),(n,v)=>add(mul(v,constant(3)),constant(cast(long)n))),
	Case("CastPrefix","μ(f:ℕ→ℚ).λ(n:ℕ).if 7≤n then 0 else f(n+1)+n","ℚ",7,(n)=>constant(0),(n,v)=>add(v,constant(cast(long)n))),
	Case("CastSquare","μ(f:ℕ→ℝ).λ(n:ℕ).if n≥5 then 2 else 3*f(n+1)+n*n","ℝ",5,(n)=>constant(2),(n,v)=>add(mul(v,constant(3)),constant(cast(long)(n*n)))),
	// A forcing that reads the state otherwise sums up to the distance, where
	// the guard of the subtraction that the summand reads holds.
	Case("DistancePower","μ(f:ℕ→ℝ).λ(n:ℕ).if n≥10 then 1 else f(n+1)+2^n","ℝ",10,(n)=>constant(1),(n,v)=>add(v,constant(1L<<n))),
	// With values in ℕ, a climb that reads its state in sums and products is
	// lifted to ℝ, where the cast of the state is read on the distance.
	Case("LiftedForcing","μ(f:ℕ→ℕ).λ(n:ℕ).if n≤8 then 3*f(n+1)+n else 3","ℕ",9,(n)=>constant(3),(n,v)=>add(mul(v,constant(3)),constant(cast(long)n))),
	Case("LiftedSquare","μ(f:ℕ→ℕ).λ(n:ℕ).if n≥10 then 1 else f(n+1)+n*n","ℕ",10,(n)=>constant(1),(n,v)=>add(v,constant(cast(long)(n*n)))),
	Case("LiftedUnit","μ(f:ℕ→ℕ).λ(n:ℕ).if n<3 then 1*f(n+1)+n else 0","ℕ",3,(n)=>constant(0),(n,v)=>add(v,constant(cast(long)n))),
]; }
private Fraction oracle(Case c,ulong n){
	if(n>=c.ceiling) return c.terminal(n);
	return c.step(n,oracle(c,n+c.stride));
}
int main(string[] args){
	auto directory=args.length>1?args[1]:"build/ascending-recurrences"; mkdirRecurse(directory);
	uint certificates,evaluations;
	foreach(c;cases()){
		auto owner=Session.open(); FunctionSyntax s;
		auto r=s.run(owner.arena,c.source,[],Options(DensityMode.preserve,true)),text=s.format(owner.arena,r);
		writeln(c.name,": ",text);
		enforce(!r.exhausted,c.name~" exhausted");
		enforce((text.indexOf("μ(")<0)==c.closed,c.name~" closed form");
		auto proof=s.exportCertificate(owner.arena,r);
		enforce((proof.indexOf("Ascent.solve")>=0)==(c.closed&&c.reflected),c.name~" ascent proof");
		if(c.name.indexOf("Phase")==0||c.name.indexOf("Beyond")==0||c.name.indexOf("Piecewise")==0)
			enforce(proof.indexOf("_distance (sv := ")>=0||proof.indexOf("_beyond (sv := ")>=0,c.name~" missing test of the distance");
		if(c.stride>1) enforce(proof.indexOf("Recursion.fixed_orbit ")>=0,c.name~" missing number of the steps");
		if(c.name.indexOf("Distance")==0) enforce(proof.indexOf("SummationElementary.range_guard_distance")>=0||proof.indexOf("guard_upto")>=0,c.name~" missing guard on the distance");
		if(c.name.indexOf("Cast")==0) enforce(proof.indexOf("Ascent.cast_distance (sv := ")>=0,c.name~" missing cast of the distance");
		if(c.name.indexOf("Lifted")==0) enforce(proof.indexOf("Ascent.cast_distance (sv := ")>=0&&proof.indexOf("NaturalLift.")>=0,c.name~" missing lifted climb");
		auto again=s.run(owner.arena,text);
		enforce(!again.exhausted&&s.format(owner.arena,again)==text,c.name~" round trip");
		auto plainOwner=Session.open(); FunctionSyntax plain;
		auto untraced=plain.run(plainOwner.arena,c.source,[],Options(DensityMode.preserve,false));
		enforce(!untraced.exhausted&&plain.format(plainOwner.arena,untraced)==text,c.name~" trace disagreement");
		write(buildPath(directory,c.name~".lean"),proof); ++certificates;
		if(c.closed) foreach(ulong n;0..c.ceiling+4){
			auto applied=c.parameter.length?"("~text~")("~c.parameter~")":text;
			auto value=s.run(owner.arena,"("~applied~")("~to!string(n)~")",[],Options(DensityMode.preserve,true));
			auto q=oracle(c,n);
			auto want=s.run(owner.arena,"("~to!string(q.num)~(q.den==1?"":"/"~to!string(q.den))~":"~c.sort~")");
			enforce(!value.exhausted&&s.format(owner.arena,value)==s.format(owner.arena,want),c.name~" value "~to!string(n)~": "~s.format(owner.arena,value));
			++evaluations;
		}
	}
	writeln("ascending recurrences: ",certificates," certificates, ",evaluations," evaluations");
	return 0;
}
