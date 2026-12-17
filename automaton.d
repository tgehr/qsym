module qsym.automaton;

import qsym.number : BigInt, Rational;
import std.conv : to;
import std.exception : enforce;
@safe:

/// A deterministic machine over the alphabet 0 .. next[0].length.
/// State labels are row indices. Acceptance is tested after the last draw.
struct Automaton{
	uint[][] next;
	bool[] accepting;
	uint start;

	void check(size_t alphabet)const{
		enforce(alphabet>0,"empty input alphabet");
		enforce(start<next.length,"invalid initial state");
		enforce(accepting.length==next.length,"missing acceptance labels");
		foreach(row;next){
			enforce(row.length==alphabet,"incomplete transition table");
			foreach(dest;row) enforce(dest<next.length,"invalid destination state");
		}
	}
}

/// Compile substring search in O(needle.length * alphabet) time. Until
/// acceptance, i records the longest prefix of needle that is a suffix of
/// what has been read. State needle.length remembers any previous match.
Automaton substringAutomaton(const(uint)[] needle,uint alphabet=2){
	enforce(alphabet>0,"empty input alphabet");
	enforce(needle.length<uint.max,"too many states");
	foreach(symbol;needle) enforce(symbol<alphabet,"pattern symbol outside alphabet");
	auto states=needle.length+1;
	auto next=new uint[][](states,alphabet);
	uint fallback;
	foreach(i,symbol;needle){
		// A mismatch reads from the longest proper border, whose row
		// has already been constructed. This also handles overlaps.
		if(i) next[i][]=next[fallback][];
		next[i][symbol]=cast(uint)(i+1);
		if(i) fallback=next[fallback][symbol];
	}
	next[$-1][]=cast(uint)needle.length;
	auto accepting=new bool[](states);
	accepting[$-1]=true;
	return Automaton(next,accepting);
}

/// Weights of independent, identically distributed symbols, pushed through
/// the transition table. Each row of matrix sums to denominator. Keeping one
/// common denominator avoids rational normalization inside matrix products.
MachineLaw machineLaw(const(Automaton) machine,const(Rational)[] weights){
	import std.numeric : lcm;
	machine.check(weights.length);
	BigInt denominator=1;
	foreach(p;weights){
		enforce(p.numerator>=0,"negative symbol probability");
		denominator=lcm(denominator,p.denominator);
	}
	auto scaled=new BigInt[](weights.length);
	BigInt total;
	foreach(i,p;weights){
		scaled[i]=p.numerator*(denominator/p.denominator);
		total+=scaled[i];
	}
	enforce(total==denominator,"symbol probabilities must sum to one");
	auto n=machine.next.length;
	auto matrix=new BigInt[][](n,n);
	foreach(i,row;machine.next) foreach(symbol,j;row)
		matrix[i][j]+=scaled[symbol];
	return MachineLaw(matrix,denominator,machine.accepting.dup,machine.start);
}

/// Share the decision to print a rational or a matrix power with certificate
/// generation. After n draws matrix entries have at most n·ceil(log₂ d)+1
/// bits. Bound both the integer size and the cost of dense matrix products.
/// A deterministic source keeps exactly one unit entry per row at every step.
bool exactMachineLength(size_t states,Rational p,ulong length){
	import core.bitop : bsr;
	if(!length||p.denominator==1) return true;
	auto x=p.denominator-1;
	auto k=x.uintLength-1;
	auto bits=32*k+bsr(x.getDigit!uint(k))+1;
	enum maxBits=32_768;
	enum work=32_000_000;
	return states&&length<=maxBits/bits&&length*bits<=work/states/states/states;
}

struct MachineLaw{
	BigInt[][] matrix;
	BigInt denominator;
	bool[] accepting;
	uint start;

	private static BigInt[] advance(const(BigInt)[] row,const(BigInt[])[] transition){
		auto result=new BigInt[](row.length);
		foreach(i,x;row) if(x!=0)
			foreach(j,y;transition[i]) if(y!=0) result[j]+=x*y;
		return result;
	}

	// Compute e_start M^n by squaring, including n=0 and nonzero start.
	private BigInt[] counts(ulong n,out BigInt scale)const{
		auto row=new BigInt[](matrix.length);
		row[start]=1;
		scale=1;
		const(BigInt[])[] power=matrix;
		BigInt factor=denominator;
		while(n){
			if(n&1){
				row=advance(row,power);
				scale*=factor;
			}
			n>>=1;
			if(!n) break;
			auto square=new BigInt[][](matrix.length);
			foreach(i,r;power) square[i]=advance(r,power);
			power=square;
			factor*=factor;
		}
		return row;
	}

	/// Exact probabilities of all terminal states, in state order.
	Rational[] distribution(ulong n)const{
		BigInt scale;
		auto row=counts(n,scale);
		auto result=new Rational[](row.length);
		foreach(i,x;row) result[i]=Rational(x,scale);
		return result;
	}

	/// Exact probability of accepting (or rejecting) after n draws.
	Rational probability(ulong n,bool accept=true)const{
		BigInt scale,total;
		auto row=counts(n,scale);
		foreach(i,x;row) if(accepting[i]==accept) total+=x;
		return Rational(total,scale);
	}

	/// qsym expression for (M^n @ indicator)[start] / denominator^n.
	/// n may be any qsym natural-number expression.
	string formula(string n,bool accept=true)const{
		import std.algorithm : all;
		import std.array : appender;
		import std.ascii : isAlphaNum;
		auto s=appender!string();
		auto end=matrix.length==1?",)":")";
		s.put("(");
		foreach(i,row;matrix){
			if(i) s.put(",");
			s.put("(");
			foreach(j,x;row){
				if(j) s.put(",");
				s.put(x.to!string);
			}
			s.put(end);
		}
		s.put(end);
		auto power=n.all!(c=>isAlphaNum(c)||c=='_')?"^"~n:"^("~n~")";
		auto result="get("~s.data~power~"@(";
		foreach(i,a;accepting){
			if(i) result~=",";
			result~=a==accept?"1":"0";
		}
		return result~end~","~start.to!string~")/"~denominator.to!string~power;
	}
}

unittest{
	// Check every state and symbol against the suffix specification,
	// independently of the construction of failure links.
	foreach(word;[cast(uint[])[],[0u],[1u,0,1],[0u,0,0],[1u,0,1,0,1],[2u,2,1,2,2,0]]){
		auto machine=substringAutomaton(word,3);
		machine.check(3);
		assert(machine.start==0&&machine.next.length==word.length+1);
		foreach(i,row;machine.next){
			assert(machine.accepting[i]==(i==word.length));
			foreach(c,j;row){
				auto text=word[0..i]~cast(uint)c;
				auto k=word.length;
				if(i<word.length){
					k=i+1;
					while(k&&text[$-k..$]!=word[0..k]) --k;
				}
				assert(j==k);
			}
		}
	}
}

unittest{
	auto half=Rational(1)/Rational(2);
	auto law=machineLaw(substringAutomaton([1,0,1]),[half,half]);
	assert(law.probability(0).zero&&law.probability(2).zero);
	assert(law.probability(3)==Rational(1)/Rational(8));
	// 10101 contains two matches and must be counted once.
	assert(law.probability(5)==Rational(11)/Rational(32));
	assert(law.probability(5,false)==Rational(21)/Rational(32));
	// Independent recurrence for the number of words avoiding 101.
	// Their generating function is (1+z²)/(1-2z+z²-z³).
	BigInt a=1,b=2,c=4,all=4;
	foreach(i;3..10_001){
		auto next=2*c-b+a;
		a=b; b=c; c=next;
		all*=2;
	}
	assert(exactMachineLength(4,half,10_000));
	assert(exactMachineLength(4,Rational(1)/Rational(3),10_000));
	assert(!exactMachineLength(4,half,ulong.max));
	assert(!exactMachineLength(size_t.max,half,10_000));
	assert(exactMachineLength(4,Rational(1),ulong.max));
	auto success=law.probability(10_000);
	assert(success.numerator*all==(all-c)*success.denominator);
	auto empty=machineLaw(substringAutomaton([]),[half,half]);
	assert(empty.probability(0).one&&empty.probability(100).one);
}

unittest{
	// Count the symbol 2 modulo three, starting at state 1. Two symbols
	// share a destination, and the acceptance set is not absorbing.
	auto machine=Automaton([[0,0,1],[1,1,2],[2,2,0]],[true,false,true],1);
	auto law=machineLaw(machine,[Rational(1)/Rational(2),Rational(1)/Rational(3),Rational(1)/Rational(6)]);
	assert(law.denominator==6&&law.matrix[1][1]==5&&law.matrix[1][2]==1);
	assert(law.distribution(0)==[Rational(0),Rational(1),Rational(0)]);
	assert(law.distribution(2)==[Rational(1)/Rational(36),Rational(25)/Rational(36),Rational(10)/Rational(36)]);
	assert(law.probability(2)==Rational(11)/Rational(36));
	auto cycle=machineLaw(machine,[Rational(0),Rational(0),Rational(1)]);
	assert(cycle.probability(ulong.max).zero); // 2^64-1 is divisible by 3.
	assert(cycle.probability(ulong.max-1).one);
}

unittest{
	import std.exception : assertThrown;
	assertThrown(substringAutomaton([2]));
	assertThrown(substringAutomaton([],0));
	assertThrown(Automaton.init.check(1));
	assertThrown(Automaton([[0]],[],0).check(1));
	assertThrown(Automaton([[0]],[true],1).check(1));
	assertThrown(Automaton([[1]],[true],0).check(1));
	auto machine=substringAutomaton([1,0]);
	assertThrown(machineLaw(machine,[Rational(1)]));
	assertThrown(machineLaw(machine,[Rational(-1),Rational(2)]));
	assertThrown(machineLaw(machine,[Rational(0),Rational(0)]));
	assertThrown(machineLaw(machine,[Rational(1),Rational(1)]));
}

unittest{
	import qsym.ir : Session;
	import qsym.functional : FunctionSyntax;
	auto owner=Session.open(),arena=owner.arena;
	FunctionSyntax syntax;
	syntax.declare("n:ℕ");
	auto half=Rational(1)/Rational(2);
	auto law=machineLaw(substringAutomaton([1,0,1]),[half,half]);
	auto symbolic=syntax.run(arena,law.formula("n+1"));
	assert(!symbolic.exhausted);
	foreach(accept;[false,true]){
		auto value=syntax.run(arena,law.formula("4+1",accept));
		assert(syntax.format(arena,value)==law.probability(5,accept).toString);
	}
}
