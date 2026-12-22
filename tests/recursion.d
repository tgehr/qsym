module recursion_tests;
import qsym;
import std.exception:enforce,assertThrown;
import std.file:write,mkdirRecurse;
import std.path:buildPath;
import std.stdio:writeln;
@safe:

private struct Case{ string name,source,expected,variables; bool domain; }
private Case[] cases(){
	return [
		Case("Constant","(μ(f:ℕ→ℕ).λ(n:ℕ).7)(2)","7"),
		Case("ConstantDomain","domain(μ(f:ℕ→ℕ).λ(n:ℕ).7)","{n:ℕ | true}"),
		Case("Identity","μ(f:ℕ→ℕ).f","λ(x:ℕ). undefined(ℕ)"),
		Case("IdentityEta","μ(f:ℕ→ℕ).λ(n:ℕ).f(n)","λ(n:ℕ). undefined(ℕ)"),
		Case("IdentityCall","(μ(f:ℕ→ℕ).f)(2)","undefined(ℕ)"),
		Case("IdentityDomain","domain(μ(f:ℕ→ℕ).f)","{x:ℕ | false}"),
		Case("IdentityMember","0∈domain(μ(f:ℕ→ℕ).f)","false"),
		Case("Defined","defined(μ(f:ℕ→ℕ).λ(n:ℕ).f(n+1))","true"),
		Case("Count","(μ(f:ℕ→ℕ).λ(n:ℕ).if n=0 then 0 else f(n sub 1)+1)(3)","3"),
		Case("Fibonacci","(μ(f:ℕ→ℕ).λ(n:ℕ).if n≤1 then n else f(n sub 1)+f(n sub 2))(6)","8"),
		Case("Factorial","(mu(f:Nat→Nat).lambda(n:Nat).if n=0 then 1 else n*f(n sub 1))(4)","24"),
		Case("DeadDivergence","(μ(f:ℕ→ℕ).λ(n:ℕ).if n=0 then 1 else f(n+1))(0)","1"),
		Case("MaskedDivergence","(μ(f:ℕ→ℕ).λ(n:ℕ).[n≠0]*f(n+1))(0)","0"),
		Case("Divergence","(μ(f:ℕ→ℕ).λ(n:ℕ).f(n+1))(0)","undefined(ℕ)"),
		Case("DivergenceSum","(μ(f:ℕ→ℕ).λ(n:ℕ).f(n+1)+1)(0)","undefined(ℕ)"),
		Case("DivergenceReal","(μ(f:ℕ→ℝ).λ(n:ℕ).exp(f(n+1)))(0)","undefined(ℝ)"),
		Case("DivergenceTest","(μ(f:ℕ→ℕ).λ(n:ℕ).if f(n+1)=0 then 1 else 2)(0)","undefined(ℕ)"),
		Case("DivergenceBoth","(μ(f:ℤ→ℤ).λ(n:ℤ).f(n-1)+f(n+1))(0)","undefined(ℤ)"),
		Case("DivergenceFunction","μ(f:ℕ→ℕ).λ(n:ℕ).2*f(n+1)","λ(n:ℕ). undefined(ℕ)"),
		Case("DivergenceDistribution","(μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).bindD(f(n+1),λ(x:ℝ).δ(x+1)))(0)","undefined(Distribution(ℝ))"),
		Case("FlatConstant","μ(f:ℕ).0","0"),
		Case("EscapeAbove","(μ(f:ℕ→ℕ).λ(n:ℕ).if n=0 then 1 else f(n+1))(5)","undefined(ℕ)"),
		Case("EscapeSum","(μ(f:ℕ→ℕ).λ(n:ℕ).if n=0 then 1 else f(n+1)+1)(5)","undefined(ℕ)"),
		Case("EscapeStride","(μ(f:ℕ→ℕ).λ(n:ℕ).if n=0 then 1 else f(n+2))(1)","undefined(ℕ)"),
		Case("EscapeThreshold","(μ(f:ℕ→ℕ).λ(n:ℕ).if n<3 then n else f(n+1))(7)","undefined(ℕ)"),
		Case("EscapeInteger","(μ(f:ℤ→ℤ).λ(n:ℤ).if n≤0 then 1 else f(n+1))(2)","undefined(ℤ)"),
		Case("InsideThreshold","(μ(f:ℕ→ℕ).λ(n:ℕ).if n<3 then n else f(n+1))(2)","2"),
		Case("ClosedFirst","μ(f:ℕ→ℕ).λ(n:ℕ).if n<3 then n*n else f(n+1)","λ(n:{n:ℕ | n≤2}). n^2"),
		Case("ClosedFirstCall","λ(k:ℕ).(μ(f:ℕ→ℕ).λ(n:ℕ).if n=0 then 1 else f(n+1))(k)","λ(k:{k:ℕ | k=0}). 1"),
		Case("ClosedFirstInteger","μ(f:ℤ→ℤ).λ(n:ℤ).if n≤0 then 1 else f(n+1)","λ(n:{n:ℤ | n≤0}). (1:ℤ)"),
		Case("ClosedFirstPartial","μ(f:ℕ→ℕ).λ(n:ℕ).if n=0 then 3 else f(n sub 1)+f(n sub 2)","λ(n:{n:ℕ | n=0}). 3"),
		Case("ClosedFirstRational","μ(f:ℚ→ℚ).λ(x:ℚ).if x≤0 then 1 else f(x+1/2)","λ(x:{x:ℚ | x≤0}). (1:ℚ)"),
		Case("ClosedFirstRationalCall","(μ(f:ℚ→ℚ).λ(x:ℚ).if x≤0 then 1 else f(x+1/2))(2)","undefined(ℚ)"),
		Case("SettledOutside","(μ(f:ℕ→ℕ).λ(n:ℕ).if n=0 then 1 else if n=1 then f(0)+1 else f(n+1))(5)","undefined(ℕ)"),
		Case("SettledStride","(μ(f:ℕ→ℕ).λ(n:ℕ).if n<2 then n else if n<4 then f(n sub 2)+1 else f(n+1))(6)","undefined(ℕ)"),
		Case("SettledInside","(μ(f:ℕ→ℕ).λ(n:ℕ).if n=0 then 1 else if n=1 then f(0)+1 else f(n+1))(1)","2"),
		Case("OutsideRanked","(μ(f:ℕ→ℕ).λ(n:ℕ).if n=0 then 1 else if n<10 then f(n sub 1)*f(n sub 1)+1 else f(n+1))(15)","undefined(ℕ)"),
		Case("SettledFunction","μ(f:ℕ→ℕ).λ(n:ℕ).if n=0 then 5 else if n=1 then f(0)*2 else f(n+1)","λ(n:ℕ). [n=0]·5+[n≠0]·(guard(n=1,10))"),
		Case("SettledCall","λ(k:ℕ).(μ(f:ℕ→ℕ).λ(n:ℕ).if n=0 then 1 else if n=1 then f(0)+1 else f(n+1))(k)","λ(k:ℕ). [k=0]+[k≠0]·(guard(k=1,2))"),
		Case("HalfLineInteger","(μ(f:ℤ→ℤ).λ(n:ℤ).if n=0 then 1 else 2*f(n-1))(-5)","undefined(ℤ)"),
		Case("HalfLineReal","(μ(f:ℝ→ℝ).λ(x:ℝ).if x=0 then 1 else f(x-1))(-3)","undefined(ℝ)"),
		Case("HalfLineSkipped","(μ(f:ℤ→ℤ).λ(n:ℤ).if n=10 then n else f(n+3))(-7)","undefined(ℤ)"),
		Case("HalfLineInside","(μ(f:ℤ→ℤ).λ(n:ℤ).if n=0 then 1 else 2*f(n-1))(5)","32"),
		Case("ConstantMask","(μ(f:ℕ→ℕ).λ(n:ℕ).[false]*f(n))(3)","0"),
		Case("NestedCall","(μ(f:ℕ→ℕ).λ(n:ℕ).if n=0 then 0 else f(f(n sub 1)))(2)","0"),
		Case("Sequence","(μ(f:ℕ→ℕ).λ(n:ℕ).if n=0 then 0 else seq(f(n sub 1),1))(2)","1"),
		Case("GuardedDivergence","(μ(f:ℕ→ℕ).λ(n:ℕ|n≠0).f(n+1))(0)","undefined(ℕ)"),
		Case("BoundedDomainInside","(μ(f:ℕ→ℕ).λ(n:ℕ).if n=0 then 0 else if n<10 then f(n sub 1) else f(n+1))(3)","true","",true),
		Case("DomainMembership","2∈domain(μ(f:ℕ→ℕ).λ(n:ℕ).if n=0 then 0 else f(n sub 1))","true"),
		Case("BooleanOr","(μ(f:ℕ→𝔹).λ(n:ℕ).n=0∨f(n sub 1))(2)","true"),
		Case("BooleanAnd","(μ(f:ℕ→𝔹).λ(n:ℕ).n≠0∧f(n sub 1))(2)","false"),
		Case("BooleanNot","(μ(f:ℕ→𝔹).λ(n:ℕ).if n=0 then true else ¬f(n sub 1))(3)","false"),
		Case("Integer","(μ(f:ℤ→ℤ).λ(n:ℤ).if n≤0 then 0 else f(n-1)-1)(2)","-2"),
		Case("Rational","(μ(f:ℕ→ℚ).λ(n:ℕ).if n=0 then 1 else f(n sub 1)/2)(2)","1/4"),
		Case("Real","(μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then 1 else sqrt(f(n sub 1)))(2)","1"),
		Case("Complex","(μ(f:ℕ→ℂ).λ(n:ℕ).if n=0 then 1 else f(n sub 1)*ⅈ)(2)","-1"),
		Case("Capture","(λ(x:ℕ).μ(f:ℕ→ℕ).λ(n:ℕ).if n=0 then x else f(n sub 1))(7)(2)","7"),
		Case("Shadow","(λ(f:ℕ).μ(f:ℕ→ℕ).λ(n:ℕ).if n=0 then 1 else f(n sub 1))(9)(2)","1"),
		Case("SymbolicCall","(μ(f:ℕ→ℕ).λ(n:ℕ).if n=0 then 0 else f(n sub 1))(n)","","n:ℕ"),
		Case("SymbolicDomain","domain(μ(f:ℕ→ℕ).λ(n:ℕ).if n=0 then 0 else f(n sub 1))"),
		Case("BottomDomain","domain(undefined(ℕ→ℕ))","{x:ℕ | false}"),
		Case("BottomDefined","defined(undefined(ℝ))","false"),
		Case("BottomHolds","holds(undefined(𝔹))","false"),
		Case("UndefinedInput","(μ(f:ℕ→ℕ).λ(n:ℕ).if n=0 then 0 else f(n sub 1))(0 sub 1)","false","",true)
	];
}
private void run(string directory=""){
	foreach(c;cases()){
		auto owner=Session.open(),a=owner.arena; FunctionSyntax s;
		if(c.variables.length) s.declare(c.variables);
		auto r=s.run(a,c.source,[],Options(DensityMode.preserve,true),c.domain),output=s.format(a,r);
		enforce(!r.exhausted,c.name~" exhausted");
		if(c.expected.length) enforce(output==c.expected,c.name~": "~output);
		if(!r.scalarOnly){
			auto n=r.bindings.normalize(r.reduction.output,4096,true);
			enforce(n.output==r.reduction.output,c.name~" not a normal form");
		}
		auto again=s.run(a,output); enforce(s.format(a,again)==output,c.name~" round trip: "~output~" -> "~s.format(a,again));
		auto code=s.exportCertificate(a,r);
		import std.string:indexOf;
		if(c.name.indexOf("Divergence")==0) enforce(code.indexOf("Recursion.fixed_nowhere")>=0,c.name);
		if(c.name.indexOf("Escape")==0||c.name.indexOf("ClosedFirst")==0) enforce(code.indexOf("SetFixed.fixed_first_closed")>=0,c.name);
		if(c.name.indexOf("Outside")==0) enforce(code.indexOf(" := .undefined (p")>=0,c.name);
		if(c.name.indexOf("Settled")==0) enforce(code.indexOf("SetFixed.fixed_below_closed")>=0,c.name);
		if(c.name.indexOf("HalfLine")==0) enforce((code.indexOf("SetFixed.app_outside")>=0)==(c.name=="HalfLineReal"),c.name);
		if(c.name=="HalfLineInteger"||c.name=="HalfLineSkipped") enforce(code.indexOf("Recursion.fixed_completed ")>=0,c.name);
		if(directory.length) write(buildPath(directory,c.name~".lean"),code);
	}
}
unittest{
	run(); auto owner=Session.open(),a=owner.arena; FunctionSyntax s;
	foreach(source;["μ(f:ℕ→ℕ).0","μ(f:ℕ→ℕ).λ(n:ℕ).if defined(f(n)) then 0 else 1",
		"μ(f:ℕ→ℕ).λ(n:ℕ).if n∈domain(f) then 0 else 1"])
		assertThrown(s.run(a,source));
	// Rows that read no value, on functions too, and rows that are a value at
	// the same argument once their functions are applied.
	foreach(pair;[["μ(f:(ℕ→ℕ)→ℕ).λ(g:ℕ→ℕ).0","λ(g:ℕ→ℕ). 0"],
		["μ(f:ℕ→ℕ).λ(n:ℕ).(λ(x:ℕ).x)(f(n))","λ(n:ℕ). undefined(ℕ)"]]){
		auto r=s.run(a,pair[0]),text=s.format(a,r); enforce(!r.exhausted&&text==pair[1],pair[0]~": "~text);
	}
}
int main(string[] args){
	auto directory=args.length>1?args[1]:"build/recursion"; mkdirRecurse(directory); run(directory);
	writeln(cases().length," recursion certificates"); return 0;
}
