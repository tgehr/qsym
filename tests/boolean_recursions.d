module boolean_recursions_tests;
import qsym;
import std.exception:enforce;
import std.conv:to;
import std.file:write,mkdirRecurse;
import std.path:buildPath;
import std.stdio:writeln;
import std.string:indexOf;
@safe:
// Recursions with Boolean values, solved through the indicators of their
// values: a recursion with values in ℝ that the numeric solvers close.
private struct Case{ string name,source; bool delegate(ulong) @safe oracle; bool closed=true; string parameter; bool cycle; }
private Case[] cases(){ return [
	// Negation at each step: the even numbers.
	Case("Parity","μ(f:ℕ→𝔹).λ(n:ℕ).if n=0 then true else ¬f(n sub 1)",(n)=>n%2==0),
	// A test whose rows do not read the recursion: the even numbers again.
	Case("ParityByTwo","μ(f:ℕ→𝔹).λ(n:ℕ).if n=0 then true else if n=1 then false else f(n sub 2)",(n)=>n%2==0),
	// Constant values: a base that is copied, and a disjunction with the base.
	Case("CopiedBase","μ(f:ℕ→𝔹).λ(n:ℕ).if n=0 then false else f(n sub 1)",(n)=>false),
	Case("Disjunction","μ(f:ℕ→𝔹).λ(n:ℕ).n=0∨f(n sub 1)",(n)=>true),
	Case("DoubleNegation","μ(f:ℕ→𝔹).λ(n:ℕ).if n=0 then false else ¬¬f(n sub 1)",(n)=>false),
	// A climb to a ceiling, whose indicator is reflected into a countdown.
	Case("Climb","μ(f:ℕ→𝔹).λ(n:ℕ).if n≥10 then true else f(n+1)",(n)=>true),
	// The climbing row first.
	Case("ClimbFirst","μ(f:ℕ→𝔹).λ(n:ℕ).if n<10 then f(n+1) else true",(n)=>true),
	// A Boolean parameter in the base, read at either value.
	Case("Parameter","λ(b:𝔹).μ(f:ℕ→𝔹).λ(n:ℕ).if n=0 then b else ¬f(n sub 1)",(n)=>n%2==0,true,"true"),
	Case("ParameterFalse","λ(b:𝔹).μ(f:ℕ→𝔹).λ(n:ℕ).if n=0 then b else ¬f(n sub 1)",(n)=>n%2==1,true,"false"),
	// By the cycles of their values: a disjunction whose test follows the call,
	// and a choice whose both rows read the recursion.
	Case("CallFirst","μ(f:ℕ→𝔹).λ(n:ℕ).if n=0 then false else f(n sub 1)∨n=5",(n)=>n>=5,true,"",true),
	Case("Alternation","μ(f:ℕ→𝔹).λ(n:ℕ).if n=0 then true else if n≤3 then ¬f(n sub 1) else f(n sub 1)",(n)=>n<=3?n%2==0:false,true,"",true),
]; }
int main(string[] args){
	auto directory=args.length>1?args[1]:"build/boolean-recursions"; mkdirRecurse(directory);
	uint certificates,evaluations;
	foreach(c;cases()){
		auto owner=Session.open(); FunctionSyntax s;
		auto r=s.run(owner.arena,c.source,[],Options(DensityMode.preserve,true)),text=s.format(owner.arena,r);
		writeln(c.name,": ",text);
		enforce(!r.exhausted,c.name~" exhausted");
		enforce((text.indexOf("μ(")<0)==c.closed,c.name~" closed form");
		auto proof=s.exportCertificate(owner.arena,r);
		enforce((proof.indexOf("Indicator.solve")>=0)==(c.closed&&!c.cycle),c.name~" indicator proof");
		enforce((proof.indexOf("Recursion.Cycle.")>=0)==c.cycle,c.name~" cycle proof");
		auto again=s.run(owner.arena,text);
		enforce(!again.exhausted&&s.format(owner.arena,again)==text,c.name~" round trip");
		auto plainOwner=Session.open(); FunctionSyntax plain;
		auto untraced=plain.run(plainOwner.arena,c.source,[],Options(DensityMode.preserve,false));
		enforce(!untraced.exhausted&&plain.format(plainOwner.arena,untraced)==text,c.name~" trace disagreement");
		write(buildPath(directory,c.name~".lean"),proof); ++certificates;
		if(c.closed) foreach(ulong n;0..13){
			auto applied="("~text~")"~(c.parameter.length?"("~c.parameter~")":"");
			auto value=s.run(owner.arena,applied~"("~to!string(n)~")",[],Options(DensityMode.preserve,true));
			enforce(!value.exhausted&&s.format(owner.arena,value)==(c.oracle(n)?"true":"false"),c.name~" value "~to!string(n)~": "~s.format(owner.arena,value));
			++evaluations;
		}
	}
	writeln("boolean recursions: ",certificates," certificates, ",evaluations," evaluations");
	return 0;
}
