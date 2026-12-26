module qsym.orbit;

import qsym.binding : Bindings, BoundOp, BoundTerm, BoundNode;
import qsym.ir : Arena, Builtin, Number, Op, Rational;
import qsym.types : TypeKind;
import std.conv : to;
@safe:

/// An inclusive lower ray and the certificate of its value at any threshold.
struct LatticeCDF{
	string display, lean, tactic;
	bool conditioned;
	string scalar; // Typed input for external printers.
	string proof;  // A term about the program, in place of the tactic.
	bool available() const{ return tactic.length||proof.length; }
}

/// The coefficients of a generating function on origin + stride*n.
/// Geometric and Pascal weights use initial/(1-ratio*z)^shape.
/// Poisson weights use initial*exp(ratio*(z-1)).
/// A nonempty finite interval has count > 0. Zero denotes the full ray.
/// This is a terminal observer. Replacing an intensional distribution
/// inside a partial test could change which zero-weight points it visits.
struct LatticeLaw{
	Rational origin, stride, initial, ratio;
	long count;
	uint shape=1;
	bool poisson;

	// Distinct factors of ∏ (1-qz)^(-s) for unequal success rates.
	// Keep a single factor inline for the common geometric/Pascal case.
	private struct Factor{
		Rational q;
		uint s;
	}
	private Factor[] factors;
	package bool multiply(ref LatticeLaw term){
		if(term.poisson!=poisson) return false;
		initial=initial*term.initial;
		if(poisson) ratio=ratio+term.ratio;
		else if(term.ratio.zero) return true; // Constant generating function.
		else if(ratio.zero){ ratio=term.ratio; shape=term.shape; }
		else if(!factors.length&&ratio==term.ratio) shape+=term.shape;
		else{
			if(!factors.length) factors=[Factor(ratio,shape)];
			foreach(ref f;factors) if(f.q==term.ratio){
				f.s+=term.shape;
				return true;
			}
			factors~=Factor(term.ratio,term.shape);
		}
		return true;
	}

	Rational mass() const{
		if(poisson) return initial;
		if(factors.length){
			Rational value=initial;
			foreach(f;factors) value=value/power(Rational(1)-f.q,f.s);
			return value;
		}
		auto weight=initial/power(Rational(1)-ratio,shape);
		return count?weight*(Rational(1)-power(ratio,count)):weight;
	}
	Rational moment() const{
		auto one=Rational(1);
		auto steps=Rational(0);
		if(factors.length){
			foreach(f;factors) steps=steps+Rational(f.s)*f.q/(one-f.q);
		}else steps=poisson?ratio:Rational(shape)*ratio/(one-ratio);
		auto mean=origin+stride*steps;
		// Remove the missing upper tail, which is another shifted ray.
		auto result=mass*mean;
		if(count) result=result-stride*Rational(count)*initial*power(ratio,count)/(one-ratio);
		return result;
	}
	private string displacement(string x) const{
		return origin.zero?x:origin<Rational(0)?x~"+"~(-origin).toString:x~"-"~origin.toString;
	}
	package string index(string x) const{
		auto offset=displacement(x);
		if(stride.one) return offset;
		auto divisor=stride.integral&&stride>Rational(0)?stride.toString:"("~stride.toString~")";
		return (origin.zero?offset:"("~offset~")")~"/"~divisor;
	}
	private string weight(Rational q,string exponent,bool single=false,string coefficient=null) const{
		auto base="("~ratio.toString~")";
		// An explicit coefficient is all that stands before the power.
		auto prefix=coefficient.length?coefficient=="1"?"":coefficient~"·":q.one?"":q.toString~"·";
		bool simple=single||stride.one&&origin.zero;
		auto n=simple?exponent:"("~exponent~")";
		if(poisson){
			if(ratio.integral) base=ratio.toString;
			if(coefficient.length) return prefix~(ratio.one?"1":base~"^"~n)~"/"~n~"!";
			return prefix~"exp(-"~ratio.toString~")"~(ratio.one?"":"·"~base~"^"~n)~"/"~n~"!";
		}
		if(shape>1){
			auto k=to!string(shape-1);
			prefix~=shape==2?"("~exponent~"+1)·":"choose("~exponent~"+"~k~","~exponent~")·";
		}
		if(!coefficient.length&&shape==1&&q==ratio) return base~"^("~exponent~"+1)";
		return prefix~base~"^"~n;
	}
	// At the pole of q, substitute t=1-qz. The principal part is
	// t^(-s) times the first s Taylor coefficients of the remaining
	// factors. Each division by (q-r+r*t)/q uses one forward pass.
	// These are signed coefficients *within a single weight*, never
	// separate probability measures. For CDFs subtract the upper tails.
	private Rational[] principalPart(size_t j,Rational scale) const{
		auto f=factors.length?factors[j]:Factor(ratio,shape);
		auto c=new Rational[f.s];
		c[0]=scale;
		foreach(k,g;factors) if(k!=j){
			foreach(u;0..g.s) foreach(m;0..f.s){
				auto previous=m?c[m-1]:Rational(0);
				c[m]=(c[m]*f.q-previous*g.q)/(f.q-g.q);
			}
		}
		return c;
	}
	private string partialFractions(string i,bool normalize,bool single=false,bool lean=false) const{
		string result;
		auto scale=normalize?initial/mass:initial;
		foreach(j,f;factors){
			auto c=principalPart(j,scale);
			LatticeLaw v;
			v.origin=origin;
			v.stride=stride;
			v.ratio=f.q;
			foreach(m,q;c){
				if(q.zero) continue;
				v.shape=f.s-cast(uint)m;
				if(q<Rational(0)){ result~="-"; q= -q; }
				else if(result.length) result~="+";
				result~=lean?v.leanWeight(q,i):v.weight(q,i,single);
			}
		}
		return "("~result~")";
	}

	// Sum the first n weights by subtracting the tail of each pole.
	// The tail of (1-qz)^(-r) starts at q^n/(1-q)^r times
	// ∑_{j<r} choose(n+j-1,j) (1-q)^j. Accumulate the coefficients
	// from high to low order, sharing the same power for each pole.
	private string partialSum(string floor,bool normalize,bool lean=false,bool scalarSyntax=false) const{
		auto scale=normalize?initial/mass:initial;
		string n=lean?"n":floor~"+1", result=normalize?"1":mass.toString;
		foreach(i;0..(factors.length?factors.length:1)){
			auto f=factors.length?factors[i]:Factor(ratio,shape);
			auto c=principalPart(i,scale);
			auto acc=Rational(0);
			// c is in decreasing pole order. Overwrite each element
			// only after using it to calculate the next tail coefficient.
			foreach(ref x;c){
				acc=(acc+x)/(Rational(1)-f.q);
				x=acc;
			}
			auto neg=c[$-1]<Rational(0);
			string polynomial, rising;
			auto times=lean?" * ":"·";
			// External scalar targets need only arithmetic. Consecutive
			// rising binomials differ by (floor+j)/j. Horner evaluation
			// keeps the expression linear in the order of the pole.
			if(scalarSyntax) foreach(k,v;c){
				auto q=neg?-v:v;
				if(!k) polynomial=q.toString;
				else{
					auto j=to!string(c.length-k);
					auto step="("~floor~"+"~j~")"~(j=="1"?"":"/"~j);
					polynomial=q.toString~"+"~step~"·("~polynomial~")";
				}
			}else foreach(j;0..f.s){
				if(lean && j) rising~=j==1?"(n:ℝ)":" * ((n:ℝ)+"~to!string(j-1)~")/"~to!string(j);
				auto q=c[$-1-j];
				if(q.zero) continue;
				if(neg) q= -q;
				if(q<Rational(0)){ polynomial~="-"; q= -q; }
				else if(polynomial.length) polynomial~="+";
				if(!j||!q.one) polynomial~=q.toString;
				if(!j) continue;
				if(!q.one) polynomial~=times;
				polynomial~=lean?rising:j==1?"("~n~")":
					"choose("~floor~"+"~to!string(j)~","~to!string(j)~")";
			}
			result~=neg?"+":"-";
			if(f.s>1) result~="("~polynomial~")"~times;
			else if(polynomial!="1") result~=polynomial~times;
			result~="("~f.q.toString~")^("~n~")";
		}
		return result;
	}

	/// The sum of the first n weights, for a law of mass one.
	package string leanSums() const{ return partialSum("",true,true); }
	/// There are several rates. Each has coefficients of its own.
	package bool several() const{ return factors.length!=0; }
	/// Order the factors by their rates for the display.
	package void order(){
		import std.algorithm : sort;
		factors.sort!((u,v)=>u.q>v.q);
	}
	package string leanCumulative() const{
		assert(!poisson&&!count&&stride>Rational(0));
		return "Distribution.Counting.lowerRay ("~origin.toString~") ("~stride.toString~") (fun n : ℕ => (("~leanSums~") : ℝ))";
	}

	// Expand the binomial as a polynomial so the geometric recurrence
	// can be checked by ring normalization at an arbitrary index.
	private string leanWeight(Rational q,string i) const{
		auto term="("~q.toString~")";
		foreach(j;1..shape){
			auto k=to!string(j);
			term~=" * (("~i~" : ℝ) + "~k~") / "~k;
		}
		return term~" * ("~ratio.toString~")^"~i;
	}
	package string leanSeriesTerm() const{
		return factors.length?partialFractions("i",false,false,true):leanWeight(initial,"i");
	}
	private string scalarIndex(string axis,out string domain) const{
		// In external scalar expressions divide whole numbers exactly.
		// Expanding (x-a)/k as x*(1/k)-a/k can put an integer point just
		// below its index in floating-point code. The inverse coordinate
		// is only a candidate. The forward equation rejects nonmembers.
		// Clear denominators before taking the directed displacement.
		// In particular, a descending ray still has a natural index.
		import qsym.number : BigInt;
		import std.numeric : lcm;
		auto scale=Rational(lcm(origin.denominator,stride.denominator),BigInt(1));
		auto x=scale.one?axis:scale.toString~"·"~axis;
		auto start=origin*scale;
		bool down=stride<Rational(0);
		auto step=(down?-stride:stride)*scale;
		auto delta=down?(start.zero?"":start.toString)~"-"~x:
			start.zero?x:start<Rational(0)?x~"+"~(-start).toString:x~"-"~start.toString;
		auto n="floorN("~delta~")";
		if(!step.one) n="divN("~n~","~step.toString~")";
		domain=x~"="~(start.zero?"":start.toString)~(down?"-":start.zero?"":"+")~
			(step.one?"":step.toString~"·")~n;
		return n;
	}
	private static string front(string coefficient){ return coefficient.length?coefficient~"·":""; }
	string pmf(string axis,bool normalize=false,bool scalarSyntax=false,string coefficient=null) const{
		auto i=index(axis);
		if(ratio.zero||count==1) return (coefficient.length?coefficient~"·":normalize||initial.one?"":initial.toString~"·")~"["~axis~"="~origin.toString~"]";
		auto n=i, domain=i~"∈ℕ";
		if(scalarSyntax) n=scalarIndex(axis,domain);
		if(count) domain~="∧"~n~"<"~to!string(count);
		auto q=normalize?initial/mass:initial;
		if(scalarSyntax&&!factors.length&&(poisson||shape>1)){
			auto base=ratio.integral?ratio.toString:"("~ratio.toString~")";
			auto factor=poisson?coefficient.length?"":"exp(-"~ratio.toString~")·":"tgamma("~n~"+"~shape.to!string~")/tgamma("~shape.to!string~")·";
			auto prefix=coefficient.length?coefficient=="1"?"":coefficient~"·":q.one?"":q.toString~"·";
			return "["~domain~"]·"~prefix~factor~base~"^"~n~"/tgamma(1+"~n~")";
		}
		return "["~domain~"]·"~(factors.length?front(coefficient)~partialFractions(n,normalize):weight(q,n,false,coefficient));
	}
	string measure(string axis,bool normalize=false,string[] parameters=null,string coefficient=null) const{
		import std.algorithm : canFind;
		string i="i";
		while(i==axis||parameters.canFind(i)) i~="'";
		if(ratio.zero||count==1) return (coefficient.length?coefficient~"·":normalize||initial.one?"":initial.toString~"·")~"δ("~origin.toString~")["~axis~"]";
		auto sign=stride<Rational(0)?"-":origin.zero?"":"+";
		auto step=stride<Rational(0)?-stride:stride;
		auto point=(origin.zero?"":origin.toString)~sign~(step.one?"":step.toString~"·")~i;
		auto guard=count?"["~i~"<"~to!string(count)~"]·":"";
		auto q=normalize?initial/mass:initial;
		auto w=factors.length?front(coefficient)~partialFractions(i,normalize,true):weight(q,i,true,coefficient);
		return "∑("~i~":ℕ). "~guard~w~"·δ("~point~")["~axis~"]";
	}
	string cdf(string axis,bool normalize=false,bool scalarSyntax=false) const{
		auto guard="["~origin.toString~"≤"~axis~"]";
		if(ratio.zero||count==1) return (normalize||initial.one?"":initial.toString~"·")~guard;
		// For a descending ray the first included atom has index ceil(i).
		// Take the upper tail so equality at an atom includes that atom.
		if(stride<Rational(0)){
			auto k="⌈"~index(axis)~"⌉";
			auto full=normalize?"1":mass.toString;
			auto branch="if "~origin.toString~"≤"~axis~" then "~full~" else ";
			if(factors.length) return branch~full~"-("~partialSum(k~"-1",normalize)~")";
			if(poisson||shape>1){
				auto tail=poisson?"(1-gammaQ("~k~","~ratio.toString~"))":
					"betaI("~ratio.toString~","~k~","~to!string(shape)~")";
				return branch~(full=="1"?"":full~"·")~tail;
			}
			if(count) k="min("~k~","~to!string(count)~")";
			auto tail="("~ratio.toString~")^("~k~")";
			if(count) tail="("~tail~"-"~power(ratio,count).toString~")";
			auto total=initial/(Rational(1)-ratio);
			if(normalize) total=total/mass;
			return branch~(total.one?"":total.toString~"·")~tail;
		}
		// The guard excludes thresholds before the first atom. On
		// this branch the lower integer index is a natural number.
		string unused;
		auto floor=scalarSyntax?scalarIndex(axis,unused):"⌊"~index(axis)~"⌋", k=floor~"+1";
		if(factors.length||!poisson&&shape>1)
			return "if "~axis~"<"~origin.toString~" then 0 else "~partialSum(floor,normalize,false,scalarSyntax);
		if(poisson)
			return "if "~axis~"<"~origin.toString~" then 0 else "~(normalize||mass.one?"":mass.toString~"·")~
				"gammaQ("~k~","~ratio.toString~")";
		if(count) k="min("~k~","~to!string(count)~")";
		auto total=initial/(Rational(1)-ratio);
		if(normalize) total=total/mass;
		return (total.one?"":total.toString~"·")~guard~"·(1-("~ratio.toString~")^("~k~"))";
	}
}

package Rational power(Rational q,long n){
	auto result=Rational(1);
	for(;n>0;n>>=1){
		if(n&1) result=result*q;
		if(n>1) q=q*q;
	}
	return result;
}

/// The same progression arises from a shift of a recursively returned
/// point, a tail call advancing the input, or an explicit countable sum.
bool latticeLaw(Arena a,Bindings b,BoundTerm root,out LatticeLaw law,uint wrappers=0,bool realStep=false){
	if(b is null) return false;
	Reader r=Reader(a,b);
	if(!r.read(root.id,law,wrappers,0)) return false;
	if(law.factors.length){
		// Bound both coefficient growth and the size of the printed law.
		size_t words;
		foreach(f;law.factors){
			if(f.q<=Rational(0)||f.q>=Rational(1)) return false;
			words+=f.q.words*f.s;
		}
		if(words>4096||law.count) return false;
		law.order;
	}
	return (realStep?!law.stride.zero:law.stride.integral&&law.stride>Rational(0)&&law.origin.integral)&&
		law.initial>Rational(0)&&law.ratio>=Rational(0)&&(law.poisson||law.ratio<Rational(1))&&
		law.ratio.words<=128&&law.initial.words<=128&&
		law.shape<=4096/law.ratio.words&&
		(!law.count||!law.poisson&&law.shape==1&&law.count<=4096/law.ratio.words);
}

package struct Reader{
	Arena a;
	Bindings b;
	uint budget=1024;
	BoundNode node(uint id){ return b.node(b.at(id)); }
	bool constant(uint id,out Rational value){
		auto n=node(id); Number x;
		if(n.op!=BoundOp.scalar||!b.literalNumber(a.at(n.data),x)||!x.im.zero||x.words>128) return false;
		value=x.re;
		return true;
	}
	bool local(uint id,uint index=0){
		auto n=node(id);
		return n.op==BoundOp.variable&&n.data==index;
	}
	bool natural(uint id){
		return b.typePool.view(b.type(b.at(id))).kind==TypeKind.natural;
	}
	// Verify the strict product expansion, including the bound variable.
	// The recursive function must not capture a different index.
	private bool productBody(uint id,out BoundNode body){
		import qsym.functional : FunctionSyntax;
		if(node(id).op!=BoundOp.apply) return false;
		BoundTerm count,family;
		if(!FunctionSyntax.numericFactors(a,b,b.at(id),count,family)||!local(count.id)) return false;
		auto f=b.node(family);
		if(f.op!=BoundOp.lambda) return false;
		body=node(f.a);
		return true;
	}
	bool factorialProduct(uint id){
		foreach(f;[Builtin.castQR,Builtin.castZQ,Builtin.castNZ]){
			auto c=node(id);
			if(c.op!=BoundOp.primitive) return false;
			auto op=a.view(a.at(c.data));
			if(op.op!=Op.builtin||op.value!=f) return false;
			id=c.a;
		}
		BoundNode body;
		if(!productBody(id,body)) return false;
		if(body.op!=BoundOp.primitive) return false;
		auto op=a.view(a.at(body.data));
		if(op.op!=Op.builtin||op.value!=Builtin.addN) return false;
		Rational v;
		return (local(body.a)&&constant(body.b,v)||local(body.b)&&constant(body.a,v))&&v.one;
	}
	// Read either indexing of a Pascal column. The top argument must
	// be the same running index plus exactly the fixed lower index.
	bool pascalColumn(uint id,out uint shape){
		foreach(f;[Builtin.castQR,Builtin.castZQ,Builtin.castNZ]){
			auto c=node(id);
			if(c.op!=BoundOp.primitive) return false;
			auto op=a.view(a.at(c.data));
			if(op.op!=Op.builtin||op.value!=f) return false;
			id=c.a;
		}
		auto c=node(id);
		Rational offset,slope,k;
		if(c.op==BoundOp.chooseN){
			if(!linear(c.a,offset,slope)||!slope.one||!offset.small||
				offset.integer<0||offset.integer>=4096) return false;
			if(!local(c.b)&&(!constant(c.b,k)||k!=offset)) return false;
		}else{
			// choose(i+1,1) has already reduced to i+1.
			if(!linear(id,offset,slope)||!offset.one||!slope.one) return false;
		}
		shape=cast(uint)offset.integer+1;
		return true;
	}
	// ∏(j<i). (r+j)/(1+j). The test of the entire denominator
	// establishes strict totality before using a Pascal coefficient.
	bool risingProduct(uint id,out Rational shape){
		RisingFactors factors;
		return risingProduct(id,shape,factors)&&!factors.exact;
	}
	// The product itself is real, but its quotient can be formed before
	// the cast. Keep both factors and their order for the row certificate.
	struct RisingFactors {
		uint top, bottom;
		bool exact, swapped;
	}
	bool risingProduct(uint id,out Rational shape,out RisingFactors factors){
		BoundNode body;
		if(!productBody(id,body)||body.op!=BoundOp.primitive) return false;
		bool call(BoundNode n,Builtin code){
			if(n.op!=BoundOp.primitive) return false;
			auto op=a.view(a.at(n.data));
			return op.op==Op.builtin&&op.value==code;
		}
		factors.exact=call(body,Builtin.castQR);
		if(factors.exact){
			body=node(body.a);
			if(!call(body,Builtin.mulQ)) return false;
		}else if(a.view(a.at(body.data)).op!=Op.mul) return false;
		bool inverse(uint i){
			auto n=node(i);
			if(factors.exact) return call(n,Builtin.invQ);
			return n.op==BoundOp.primitive&&a.view(a.at(n.data)).op==Op.inv;
		}
		factors.swapped=inverse(body.a);
		factors.top=factors.swapped?body.b:body.a;
		auto inverseId=factors.swapped?body.a:body.b;
		if(!inverse(inverseId)) return false;
		factors.bottom=node(inverseId).a;
		Affine numerator, divisor;
		if(!affine(factors.bottom,1,divisor,true)||!divisor.offset.one||!divisor.slope[0].one||
			!affine(factors.top,1,numerator,true)||!numerator.slope[0].one||
			numerator.offset<=Rational(0)) return false;
		shape=numerator.offset;
		return true;
	}
	bool pascalProduct(uint id,out uint shape){
		Rational shift;
		if(!risingProduct(id,shift)||!shift.small||shift.integer>4096) return false;
		shape=cast(uint)shift.integer;
		return true;
	}
	alias Affine = AffineForm!8;
	struct AffineForm(size_t dimension){
		Rational offset;
		static if(dimension) Rational[dimension] slope;
		else Rational[] slope;
		bool fixed() const{
			foreach(v;slope) if(!v.zero) return false;
			return true;
		}
	}
	bool affine(size_t size)(uint id,uint dimensions,out AffineForm!size result,bool projections=false,
			uint delegate(uint) @safe coordinate=null){
		static if(size) if(dimensions>size) return false;
		// Postorder on the binding DAG. A long sum and a shared
		// subexpression cost one visit per node, independent of the
		// parenthesization. Callers with a dynamic number of inputs
		// instantiate AffineForm!0 and may supply their own coordinates.
		alias Form=AffineForm!size;
		Form[uint] forms;
		uint[] stack=[id];
		while(stack.length){
			auto i=stack[$-1];
			if(i in forms){ stack.length--; continue; }
			auto n=node(i);
			Form value;
			static if(!size) value.slope=new Rational[dimensions];
			if(n.op==BoundOp.scalar){
				Number x;
				if(!b.literalNumber(a.at(n.data),x)||!x.im.zero) return false;
				value.offset=x.re;
			}else if(projections&&(n.op==BoundOp.get||n.op==BoundOp.first)){
				// Only evaluate projections of fully defined literals.
				bool exact;
				auto t=b.tensorEval(b.at(i),exact);
				if(t==BoundTerm.init||!constant(t.id,value.offset)) return false;
			}else if(n.op!=BoundOp.primitive){
				auto slot=coordinate !is null?coordinate(i):n.op==BoundOp.variable?n.data:uint.max;
				if(slot>=dimensions) return false;
				value.slope[slot]=Rational(1);
			}else{
				auto op=a.view(a.at(n.data));
				auto code=op.op==Op.builtin?cast(Builtin)op.value:Builtin.invalid;
				bool convert=code>=Builtin.castNZ&&code<=Builtin.castQR;
				bool add=op.op==Op.add||code==Builtin.addN||code==Builtin.addZ||code==Builtin.addQ;
				bool mul=op.op==Op.mul||code==Builtin.mulN||code==Builtin.mulZ||code==Builtin.mulQ;
				if(!convert&&!add&&!mul) return false;
				if(n.a !in forms){ stack~=n.a; continue; }
				if(convert) value=forms[n.a];
				else{
					if(n.b !in forms){ stack~=n.b; continue; }
					auto x=n.a in forms,y=n.b in forms;
					if(mul&&!x.fixed&&!y.fixed) return false;
					value.offset=add?x.offset+y.offset:x.offset*y.offset;
					foreach(j;0..dimensions){
						auto u=x.slope[j],v=y.slope[j];
						value.slope[j]=add?(u.zero?v:v.zero?u:u+v):
							u.zero?x.offset*v:y.offset*u;
					}
				}
			}
			forms[i]=value;
			stack.length--;
		}
		result=forms[id];
		return true;
	}
	bool linear(uint id,out Rational offset,out Rational scale){
		Affine value;
		if(!affine(id,1,value)) return false;
		offset=value.offset; scale=value.slope[0];
		return true;
	}
	// Each summation variable is a natural at the point being visited.
	// The corresponding affine definedness checks are therefore total.
	bool total(uint id,uint dimensions){
		auto n=node(id);
		if(n.op==BoundOp.scalar&&a.view(a.at(n.data)).op==Op.boolLit) return true;
		AffineForm!0 value;
		return affine(id,dimensions,value);
	}
	bool certain(uint id,uint dimensions,uint depth=0){
		if(depth>=16||!budget) return false;
		--budget;
		auto n=node(id);
		if(n.op==BoundOp.defined) return total(n.a,dimensions);
		return n.op==BoundOp.primitive&&a.view(a.at(n.data)).op==Op.and_&&
			certain(n.a,dimensions,depth+1)&&certain(n.b,dimensions,depth+1);
	}
	bool point(uint id,uint wrappers,out Rational offset,out Rational scale,uint dimensions=1){
		foreach(i;0..wrappers+1){
			auto n=node(id);
			if(n.op!=BoundOp.distributionDirac) return false;
			id=n.a;
		}
		AffineForm!0 value;
		if(!affine(id,dimensions,value)) return false;
		offset=value.offset; scale=value.slope[0];
		foreach(i;1..dimensions) if(value.slope[i]!=scale) return false;
		return true;
	}
	/// A retry's return value can pass through any number of deterministic
	/// affine maps. Read them outside in, composing the coefficients without
	/// commuting the underlying distribution binds.
	struct ReturnMap {
		Rational start, initial, ratio, offset;
		Rational slope=Rational(1);
	}
	bool weightedOrbit(uint id,out ReturnMap map,out BoundNode point,out BoundNode step) {
		auto row=node(id);
		if(row.op!=BoundOp.distributionAdd) return false;
		auto seed=node(row.a), tail=node(row.b);
		if(seed.op!=BoundOp.distributionScale||tail.op!=BoundOp.distributionScale||
			!constant(seed.a,map.initial)||map.initial<Rational(0)||
			!constant(tail.a,map.ratio)||map.ratio<Rational(0)) return false;
		point=node(seed.b); step=node(tail.b);
		return point.op==BoundOp.distributionDirac;
	}
	bool orbitScalar(uint id) {
		auto k=b.typePool.view(b.type(b.at(id))).kind;
		return k==TypeKind.natural||k==TypeKind.integer||k==TypeKind.real_;
	}
	bool affineReturn(uint id,out ReturnMap map) {
		BoundNode point,step;
		if(!weightedOrbit(id,map,point,step)||!constant(point.a,map.start)||
			!orbitScalar(point.a)||step.op!=BoundOp.distributionBind) return false;
		auto carrier=b.typePool.view(b.type(b.at(point.a))).kind;
		while(step.op==BoundOp.distributionBind) {
			auto fn=node(step.b);
			if(fn.op!=BoundOp.lambda) return false;
			auto arg=b.typePool.view(b.type(b.at(step.b))).fields[0];
			if(b.typePool.view(arg).kind!=carrier) return false;
			Rational c,r;
			if(!this.point(fn.a,0,c,r)) return false;
			map.offset=map.offset+map.slope*c;
			map.slope=map.slope*r;
			if(map.offset.words>128||map.slope.words>128) return false;
			step=node(step.a);
		}
		return step.op==BoundOp.variable&&step.data==0;
	}
	/// A forward step x ↦ t·x+c observed through y = u·x+v
	/// advances the observable itself by y ↦ t·y+u·c+(1-t)·v.
	/// No inverse of the observation is needed.
	bool affineKernel(BoundNode root,out ReturnMap map) {
		if(root.op!=BoundOp.apply||!orbitScalar(root.b)) return false;
		auto kernel=node(root.a);
		if(kernel.op!=BoundOp.distributionKernel) return false;
		auto f=node(kernel.a);
		if(f.op!=BoundOp.lambda||node(f.a).op!=BoundOp.lambda) return false;
		BoundNode seed,step;
		Rational start,u,v,c;
		if(!weightedOrbit(node(f.a).a,map,seed,step)||!orbitScalar(seed.a)||
			step.op!=BoundOp.apply||!local(step.a,1)||!constant(root.b,start)||
			!linear(seed.a,v,u)||!linear(step.b,c,map.slope)) return false;
		map.start=u*start+v;
		map.offset=u*c+(Rational(1)-map.slope)*v;
		return map.start.words<=128&&map.offset.words<=128;
	}
	bool factor(uint id,out Rational weight,out uint body){
		auto n=node(id);
		weight=Rational(1); body=id;
		if(n.op!=BoundOp.distributionScale) return true;
		body=n.b;
		return constant(n.a,weight);
	}
	// Read powers, factorials and Pascal columns in any order. Accept
	// either explicit combinatorics or the equivalent gamma ratios.
	// Verify the exponential normalizer separately, including zero rate.
	bool series(uint id,out LatticeLaw law){
		Rational exponent;
		bool factorial, powerSeen, pascal;
		uint gamma;
		law.initial=Rational(1);
		bool collect(uint term,bool inverse,uint depth){
			if(depth>=24||!budget) return false;
			--budget;
			auto n=node(term);
			Rational c;
			if(constant(term,c)){
				if(c<=Rational(0)) return false;
				law.initial=law.initial*(inverse?c.inverse:c);
				return law.initial.words<=128;
			}
			if(n.op==BoundOp.scalar){
				auto t=a.at(n.data), op=a.view(t); Number v;
				if(op.op!=Op.builtin||op.value!=Builtin.expR||!b.literalNumber(a.viewChild(t,0),v)||
					!v.im.zero||v.words>128) return false;
				exponent=exponent+(inverse?-v.re:v.re);
				return true;
			}
			if(!inverse&&!gamma&&!factorial&&(pascalProduct(term,gamma)||pascalColumn(term,gamma))){
				pascal=factorial=true;
				return true;
			}
			if(n.op!=BoundOp.primitive) return false;
			auto op=a.view(a.at(n.data));
			if(op.op==Op.mul) return collect(n.a,inverse,depth+1)&&collect(n.b,inverse,depth+1);
			if(op.op==Op.inv) return collect(n.a,!inverse,depth+1);
			if(op.op!=Op.builtin) return false;
			Rational shift,slope;
			if(op.value==Builtin.powRN&&!powerSeen&&!inverse&&natural(n.b)){
				// q^(m*n+c) = q^c · (q^m)^n, including the compact
				// weight q^(n+1) printed for a fair waiting time.
				if(!constant(n.a,c)||c<Rational(0)||!linear(n.b,shift,slope)||
					!shift.small||shift.integer<0||shift.integer>128/c.words||
					!slope.small||slope.integer<1||slope.integer>128/c.words) return false;
				powerSeen=true;
				law.initial=law.initial*power(c,shift.integer);
				law.ratio=power(c,slope.integer);
				return law.initial.words<=128&&law.ratio.words<=128;
			}
			if(inverse&&!factorial&&factorialProduct(term)){
				factorial=true;
				return true;
			}
			if(op.value!=Builtin.gammaR||!linear(n.a,shift,slope)||!slope.one||!shift.small||
				shift.integer<1||shift.integer>64) return false;
			if(inverse){
				if(factorial||!shift.one) return false;
				factorial=true;
			}else{
				if(gamma) return false;
				gamma=cast(uint)shift.integer;
			}
			return true;
		}
		if(!collect(id,false,0)||!powerSeen) return false;
		if(factorial&&!gamma){
			law.poisson=true;
			return exponent == -law.ratio;
		}
		if(gamma){
			if(!factorial) return false;
			law.shape=gamma;
			if(!pascal) foreach(k;1..gamma) law.initial=law.initial*Rational(k);
		}
		return exponent.zero&&law.ratio<Rational(1);
	}
	bool draw(uint id,out LatticeLaw component,out uint body){
		auto n=node(id);
		if(n.op!=BoundOp.distributionScale||!series(n.a,component)) return false;
		body=n.b;
		return true;
	}
	// Mass of a successful point is one on its domain. Only strip
	// restrictions proved true for every bound summation index.
	bool decide(uint id,uint dimensions,out bool value,uint depth=0){
		if(depth>=12||!budget) return false;
		--budget;
		auto n=node(id);
		if(n.op!=BoundOp.primitive) return false;
		auto op=a.view(a.at(n.data)).op;
		if(op==Op.not_){
			if(!decide(n.a,dimensions,value,depth+1)) return false;
			value=!value;
			return true;
		}
		if(op!=Op.nonzero) return false;
		uint term=n.a;
		while(node(term).op==BoundOp.guard&&certain(node(term).a,dimensions))
			term=node(term).b;
		Rational x;
		if(!constant(term,x)) return false;
		value=!x.zero;
		return true;
	}
	// Once a tuple of summation indices has been fixed, a deterministic
	// bind can be evaluated at the known point. In particular a checked
	// continuation may unpack a successful outcome and tag its result
	// again. Beta-reduce the actual continuation, including its tests.
	bool leaf(uint id,uint dimensions,out uint atom,uint depth=0){
		if(depth>=16||!budget) return false;
		--budget;
		auto n=node(id);
		if(n.op==BoundOp.guard&&certain(n.a,dimensions))
			return leaf(n.b,dimensions,atom,depth+1);
		bool selected;
		if(n.op==BoundOp.conditional&&decide(n.a,dimensions,selected))
			return leaf(selected?n.b:n.c,dimensions,atom,depth+1);
		if(n.op==BoundOp.distributionDirac){
			atom=id;
			return true;
		}
		if(n.op!=BoundOp.distributionBind||node(n.b).op!=BoundOp.lambda) return false;
		uint input;
		if(!leaf(n.a,dimensions,input,depth+1)) return false;
		auto image=b.beta(b.at(node(n.b).a),b.at(node(input).a));
		auto result=b.normalize(image,512,true);
		return !result.exhausted&&leaf(result.output.id,dimensions,atom,depth+1);
	}
	bool row(uint id,ref LatticeLaw law,uint wrappers){
		uint body;
		if(!draw(id,law,body)) return false;
		// Independent sums multiply the generating functions. Only merge
		// after checking every exponent, and check the final affine map
		// uses every independent coordinate with the very same slope.
		uint dimensions=1;
		auto n=node(body);
		while(n.op==BoundOp.distributionSum){
			if(node(n.a).op!=BoundOp.lambda) return false;
			LatticeLaw term;
			if(!draw(node(n.a).a,term,body)||!law.multiply(term)) return false;
			n=node(body);
			++dimensions;
		}
		id=body;
		if(dimensions==1&&n.op==BoundOp.conditional&&node(n.c).op==BoundOp.distributionZero){
			auto test=node(n.a); Rational upper;
			if(test.op!=BoundOp.primitive||!local(test.a)||!constant(test.b,upper)||!upper.small||
				upper.integer<0||upper.integer>4096) return false;
			auto op=a.view(a.at(test.data));
			if(op.op!=Op.builtin||op.value!=Builtin.leN&&op.value!=Builtin.ltN) return false;
			law.count=upper.integer+(op.value==Builtin.leN);
			if(law.count==0) return false;
			id=n.b;
		}
		uint atom;
		return leaf(id,dimensions,atom)&&point(atom,wrappers,law.origin,law.stride,dimensions);
	}
	// Strip constant scales and empty branches. A Dirac containing
	// the empty law is instead a tagged error and must survive.
	bool evidence(ref uint id,out Rational scale){
		scale=Rational(1);
		while(true){
			auto root=node(id);
			if(root.op==BoundOp.distributionScale){
				Rational q;
				if(!constant(root.a,q)) return false;
				scale=scale*q;
				id=root.b;
			}else if(root.op==BoundOp.distributionAdd){
				Rational weight;
				uint other;
				bool empty(uint side){
					return factor(side,weight,other)&&node(other).op==BoundOp.distributionZero;
				}
				if(empty(root.b)) id=root.a;
				else if(empty(root.a)) id=root.b;
				else return false;
			}else return true;
		}
	}
	bool read(uint id,out LatticeLaw law,uint wrappers,uint depth){
		Rational scale;
		if(!evidence(id,scale)||!readBody(id,law,wrappers,depth)) return false;
		if(!scale.one) law.initial=scale*law.initial;
		return true;
	}
	private bool readBody(uint id,out LatticeLaw law,uint wrappers,uint depth){
		if(depth>24) return false;
		auto root=node(id);
		if(root.op==BoundOp.distributionSum&&node(root.a).op==BoundOp.lambda)
			return row(node(root.a).a,law,wrappers);
		if(root.op==BoundOp.distributionBind&&node(root.b).op==BoundOp.lambda){
			auto f=node(root.b);
			if(local(f.a)) return read(root.a,law,wrappers+1,depth+1);
			Rational c,s;
			if(!point(f.a,wrappers,c,s)||!read(root.a,law,0,depth+1)) return false;
			law.origin=c+s*law.origin; law.stride=s*law.stride;
			return true;
		}
		bool kernel=root.op==BoundOp.apply&&node(root.a).op==BoundOp.distributionKernel;
		if(!kernel&&root.op!=BoundOp.distributionFixed) return false;
		auto fn=node(kernel?node(root.a).a:root.a);
		if(fn.op!=BoundOp.lambda) return false;
		if(kernel){ fn=node(fn.a); if(fn.op!=BoundOp.lambda) return false; }
		auto branches=node(fn.a);
		if(branches.op!=BoundOp.distributionAdd) return false;
		foreach(swap;[false,true]){
			uint emit,advance;
			if(!factor(swap?branches.b:branches.a,law.initial,emit)||
				!factor(swap?branches.a:branches.b,law.ratio,advance)) continue;
			auto step=node(advance);
			if(kernel){
				Rational input,increment,slope,offset,coefficient;
				if(step.op!=BoundOp.apply||!local(step.a,1)||!natural(root.b)||!constant(root.b,input)||
					!linear(step.b,increment,slope)||!slope.one||increment<=Rational(0)||
					!point(emit,wrappers,offset,coefficient)) continue;
				law.origin=offset+input*coefficient;
				law.stride=increment*coefficient;
				return true;
			}
			if(wrappers||step.op!=BoundOp.distributionBind||!local(step.a)||node(step.b).op!=BoundOp.lambda) continue;
			auto seed=node(emit);
			if(seed.op!=BoundOp.distributionDirac||!constant(seed.a,law.origin)) continue;
			Rational slope;
			if(point(node(step.b).a,0,law.stride,slope)&&slope.one) return true;
		}
		return false;
	}
}

unittest{
	import qsym.functional : FunctionSyntax;
	import qsym.ir : Session;
	auto session=Session.open(),a=session.arena;
	FunctionSyntax syntax;
	LatticeLaw law;
	bool read(string body){
		auto source="sumD(λ(i:ℕ).scaleD((1/2:ℝ)^(i+1),sumD(λ(j:ℕ).scaleD((1/3:ℝ)*(2/3:ℝ)^j,δ("~body~")))))";
		auto r=syntax.run(a,source);
		return latticeLaw(a,r.bindings,r.reduction.output,law);
	}
	auto signed=LatticeLaw(Rational(-2),Rational(3),Rational(1),Rational(1)/Rational(2));
	assert(signed.pmf("x",true,true)=="[x=-2+3·divN(floorN(x+2),3)]·(1/2)^(divN(floorN(x+2),3)+1)");
	auto half=Rational(1)/Rational(2);
	auto descending=LatticeLaw(Rational(7),Rational(-3),half,half);
	assert(descending.pmf("x",true,true)=="[x=7-3·divN(floorN(7-x),3)]·(1/2)^(divN(floorN(7-x),3)+1)");
	assert(descending.cdf("x",true)=="if 7≤x then 1 else (1/2)^(⌈(x-7)/(-3)⌉)");
	descending.count=2;
	assert(descending.cdf("x",true)=="if 7≤x then 1 else 4/3·((1/2)^(min(⌈(x-7)/(-3)⌉,2))-1/4)");
	auto shifted=LatticeLaw(-half,half,half,half);
	assert(shifted.pmf("x",true,true)=="[2·x=-1+floorN(2·x+1)]·(1/2)^(floorN(2·x+1)+1)");
	assert(read("i+j"));
	assert(law.mass.one&&law.moment==Rational(3));
	assert(law.pmf("r")=="[r∈ℕ]·((2/3)^(r+1)-(1/2)^(r+1))");
	assert(!read("i+2*j"));
	assert(!read("i*j"));
	auto stride=syntax.run(a,"sumD(λ(i:ℕ).scaleD((1/2:ℝ)^(2*i+1),δ(i)))");
	assert(latticeLaw(a,stride.bindings,stride.reduction.output,law));
	assert(law.mass==Rational(2)/Rational(3)&&law.moment==Rational(2)/Rational(9));
}

/// Present an affine recurrence by applying z ↦ a*z+b
/// n times, then z ↦ c*z+d. If a power is too large to display expanded,
/// preserve its exact factored form instead.
package struct AffineRank {
    import std.string : indexOf;
    private static string paren(string x) { return "(" ~ x ~ ")"; }

    string n;
    bool symbolic;
    Rational count;

    string atom() {
        if (n.indexOf('+') >= 0 || n.indexOf('·') >= 0 || n.indexOf('^') >= 0 ||
            n.indexOf(' ') >= 0 || n.indexOf('-') >= 0) return paren(n);
        return n;
    }

    string orbit(Rational seed, Rational a, Rational b, Rational c, Rational d, out Rational value) {
        Rational k, r;
        string t;
        if (a.one) {
            k = c*b;
            r = c*seed+d;
            t = atom();
            if (!symbolic) {
                value = k*count+r;
                return null;
            }
        } else {
            auto fixed = b/(Rational(1)-a);
            k = c*(seed-fixed);
            r = c*fixed+d;
            if (!symbolic && count.small) {
                auto p = Rational(1), base = a;
                bool expand = true;
                for (auto j=count.integer; j>0; j>>=1) {
                    if (j&1) p = p*base;
                    if (p.words > 2048 || base.words > 2048) { expand = false; break; }
                    if (j > 1) base = base*base;
                }
                if (expand) {
                    value = k*p+r;
                    return null;
                }
            }
            auto base = a.integral && a >= Rational(0) ? a.toString : paren(a.toString);
            if (k == a && a > Rational(0)) {
                k = Rational(1);
                t = base ~ "^" ~ paren(n ~ "+1");
            } else t = base ~ "^" ~ atom();
        }
        if (k.zero) { value = r; return null; }
        auto result = (k.one ? "" : (-k).one ? "-" : k.toString ~ "·") ~ t;
        if (!r.zero) result ~= (r > Rational(0) ? "+" : "") ~ r.toString;
        return result;
    }
}
