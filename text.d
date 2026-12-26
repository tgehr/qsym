module qsym.text;
import qsym.ir;
import qsym.spec:Parser,Pattern,Parameter;
import qsym.field:compare,Mono,monomial,monomialOrder;
import qsym.budget:Budget;
import std.algorithm:sort;
import std.conv:to;
import std.exception:enforce;
@safe:

package string scalarSymbol(Sort sort){
	final switch(sort){
		case Sort.natural:return "ℕ";
		case Sort.integer:return "ℤ";
		case Sort.rational:return "ℚ";
		case Sort.real_:return "ℝ";
		case Sort.complex:return "ℂ";
		case Sort.boolean:return "𝔹";
		case Sort.density,Sort.measure:return sortName(sort);
	}
}

// Symbol indices stay stable across inputs. Arenas can be fresh for each line.
struct Syntax{
	Parameter[] variables;
	void declare(string source){
		auto added=Parser(source).parseParameters(),next=variables.dup;
		foreach(i,v;added){
			enforce(!v.natural&&(numeric(v.sort)||v.sort==Sort.boolean),"expected a scalar expression type");
			foreach(old;added[0..i]) enforce(old.name!=v.name,"duplicate variable: "~v.name);
			bool found;
			foreach(ref old;next) if(old.name==v.name){ old=v; found=true; break; }
			if(!found) next~=v;
		}
		variables=next;
	}
	Term parse(Arena a,string source,Sort expected){ return parse(a,"("~source~":"~sortName(expected)~")"); }
	Term parse(Arena a,string source,bool preserveInputOrder=false){
		auto next=variables.dup;
		auto p=Parser(source).parseExpression(next);
		auto result=build(a,p,next,preserveInputOrder); variables=next; return result;
	}
	static Term build(Arena a,Pattern source,Parameter[] next,bool preserveInputOrder=false){
		Term build_(Pattern p){
			if(p.variable){
				foreach(i,v;next) if(v.name==p.name) return a.variable(v.sort,cast(uint)i);
				assert(0,"missing variable");
			}
			if(p.name=="nat") return a.natural_(p.args[0].number);
			if(p.name=="int") return a.integer(p.args[0].number);
			if(p.name=="rat") return a.rational(p.args[0].number,p.args[1].number);
			if(p.name=="real") return p.args.length==1?a.real_(p.args[0].number):a.real_(Rational(BigInt(p.args[0].number),BigInt(p.args[1].number)));
			if(p.name=="complex") return a.complex(p.args[0].number,p.args[1].number);
			if(p.name=="true"||p.name=="false") return a.boolean(p.name=="true");
			if(p.name=="lebesgue") return a.lebesgue();
			auto f=builtin(p.name);
			if(f!=Builtin.invalid){ Term[] args; foreach(arg;p.args) args~=build_(arg); return a.call(f,args); }
			auto x=build_(p.args[0]);
			if(p.name=="powN"||p.name=="powZ"||p.name=="powQ"||p.name=="powR"||p.name=="powC"){
				ulong exponent(Pattern q){
					if(q.name=="#") return cast(ulong)q.number;
					auto l=exponent(q.args[0]),r=exponent(q.args[1]);
					auto v=q.name=="natAdd"?l+r:l*r;
					enforce(v<=uint.max,"exponent exceeds uint range"); return v;
				}
				return a.pow(x,cast(uint)exponent(p.args[1]));
			}
			Term y; if(p.args.length==2) y=build_(p.args[1]);
			switch(p.name){
				case "addR","addC":return a.add(x,y,preserveInputOrder);
				case "mulR","mulC":return a.mul(x,y,preserveInputOrder);
				case "invR","invC":return a.inv(x);
				case "nonzeroR","nonzeroC":return a.nonzero(x);
				case "maskN","maskZ","maskQ","maskR","maskC":return a.mask(x,y);
				case "absR":return a.abs(x);
				case "conj":return a.conj(x);
				case "not":return a.not_(x);
				case "and":return a.and_(x,y);
				case "or":return a.or_(x,y);
				case "ltR":return a.lt(x,y);
				case "leR":return a.le(x,y);
				case "puncture":return a.puncture(x);
				case "densityAt":return a.densityAt(x,y);
				case "forget":return a.forget(x);
				default:assert(0,"unsupported expression");
			}
		}
		return build_(source);
	}
	// A bracket factor guards the entire product on reparse. Move it
	// outside a strict product only if every factor, predicate and payload
	// is total. The scalar printer also receives opaque placeholders for
	// higher-order expressions, whose variables carry no such guarantee.
	private Term displayMasks(Arena a, Term root, size_t totalVariables){
		auto total=new bool[a.length];
		auto shown=new uint[a.length];
		foreach(id;a.viewPostorder(root)){
			auto t=a.at(id),n=a.view(t);
			bool product=n.op==Op.mul||n.op==Op.builtin&&
				(n.value==Builtin.mulN||n.value==Builtin.mulZ||n.value==Builtin.mulQ);
			bool safe;
			switch(n.op){
				case Op.variable:safe=n.value<totalVariables; break;
				case Op.builtin:safe=builtinInfo(cast(Builtin)n.value).total; break;
				case Op.realLit,Op.complexLit,Op.numberLit,Op.boolLit,Op.add,Op.mul,Op.pow,Op.conj,
					Op.abs,Op.mask,Op.lt,Op.le,Op.nonzero,Op.not_,Op.and_,Op.or_:safe=true; break;
				default:break;
			}
			total[id]=safe&&(!n.arity||total[n.a])&&(n.arity<2||total[n.b]);
			shown[id]=id;
			if(!n.arity) continue;
			auto l=a.at(shown[n.a]),r=n.arity==2?a.at(shown[n.b]):Term.init;
			Term test;
			Term factor(Term x){
				auto v=a.view(x);
				while(v.op==Op.builtin&&v.value>=Builtin.castNZ&&v.value<=Builtin.castRC)
					v=a.view(a.at(v.a));
				if(v.op!=Op.mask) return x;
				auto predicate=a.at(v.a),value=a.at(v.b);
				test=test==Term.init?predicate:a.and_(test,predicate);
				return a.isNumber(value)&&a.number(value).one?Term.init:a.castTo(value,n.sort);
			}
			if(product&&total[id]){
				l=factor(l); r=factor(r);
			}
			if(test==Term.init&&l.id==n.a&&r.id==n.b) continue;
			if(l==Term.init) t=r==Term.init?a.number(Number(1),n.sort):r;
			else if(n.arity==2&&r==Term.init) t=l;
			else t=a.viewRebuild(t,n.arity==1?[l]:[l,r],!a.node(t).region);
			shown[id]=(test==Term.init?t:a.mask(test,t)).id;
		}
		return a.at(shown[root.id]);
	}

	/// Prints without scalar injections. Reparse and simplify to recover the
	/// normal form; the spelling need not retain a redundant original sort.
	string format(Arena a,Term root){ return format(a,root,variables.length); }
	package string format(Arena a,Term root,size_t totalVariables){
		auto order=a.postorder(root);
		foreach(id;order) if(a.node(a.at(id)).op==Op.mask){
			auto shown=displayMasks(a,root,totalVariables);
			if(shown!=root){ root=shown; order=a.postorder(root); }
			break;
		}
		struct Piece{ string text; uint precedence=100; bool negative,iverson; string indicatorConjunct; bool liftedProduct,coefficient,lowerVariable,reciprocal; }
		Piece[] memo=new Piece[a.length];
		bool[] symbolic=new bool[a.length],exactSyntax=new bool[a.length],maskedAddend=new bool[a.length];
		string render(Piece p,uint precedence=0,bool magnitude=false){
			if(p.negative&&!magnitude){
				p.text="-"~(p.precedence<70?"("~p.text~")":p.text);
				if(p.precedence>80) p.precedence=80;
			}
			return p.precedence<precedence?"("~p.text~")":p.text;
		}
		string arg(uint id,uint precedence=0){ return render(memo[id],precedence); }
		Piece rational(Rational q){ return Piece((q<Rational(0)?-q:q).toString,q.integral?100:70,q<Rational(0)); }
		bool conversion(Node n){ return n.op==Op.builtin&&n.value>=Builtin.castNZ&&n.value<=Builtin.castRC; }
		Term uncast(uint id){
			auto t=a.at(id);
			while(conversion(a.view(t))) t=a.at(a.view(t).a);
			return t;
		}
		// Casts disappear in the spelling. Sort a promoted numeric literal as
		// the literal in the surrounding type that spelling will parse back to.
		Term literalKey(Term t){
			if(!conversion(a.view(t))) return t;
			auto lit=uncast(t.id);
			return a.isNumber(lit)?a.number(a.number(lit),a.sort(t)):t;
		}
		// Literal fractions reparse as products with a reciprocal. Preserve
		// their spelling in exponents, including inside partial coefficients.
		Piece exponent(uint id){
			auto n=a.view(uncast(id)); Rational numerator=Rational(1);
			if(n.op==Op.mul||n.op==Op.builtin&&n.value==Builtin.mulQ){
				auto lit=uncast(n.a),other=uncast(n.b);
				if(!a.isNumber(lit)){ lit=uncast(n.b); other=uncast(n.a); }
				if(!a.isNumber(lit)||!a.number(lit).im.zero) return memo[id];
				numerator=a.number(lit).re; n=a.view(other);
			}
			if(n.op!=Op.inv&&!(n.op==Op.builtin&&n.value==Builtin.invQ)) return memo[id];
			auto den=uncast(n.a);
			if(!a.isNumber(den)||!a.number(den).im.zero||a.number(den).re.zero) return memo[id];
			return rational(numerator/a.number(den).re);
		}
		void pair(uint x,uint y,out Piece l,out Piece r){ l=memo[x]; r=memo[y]; }
		Piece sum(Piece l,uint y,bool negate=false){
			auto r=memo[y]; r.negative^=negate;
			auto tail=render(r,r.negative||conversion(a.view(a.at(y)))?61:60,true);
			auto sign=r.negative?"-":tail.length&&tail[0]=='-'?"":"+";
			return Piece(render(l,60)~sign~tail,60);
		}
		Piece comparison(uint x,uint y,string relation){
			Piece l,r; pair(x,y,l,r);
			return Piece(render(l,51)~relation~render(r,51),50);
		}
		bool exactSum(Node n){ return n.op==Op.builtin&&(n.value==Builtin.addN||n.value==Builtin.addZ||n.value==Builtin.addQ); }
		bool exactProduct(Node v){
			return v.op==Op.builtin&&(v.value==Builtin.mulN||v.value==Builtin.mulZ||v.value==Builtin.mulQ);
		}
		// Injections preserve strict multiplication. The pretty syntax elides
		// them, so order these factors independently of the lower-sort groups
		// that the parser happens to build.
		Piece mixedProduct(Node n){
			struct Factor{ uint group; Piece piece; }
			Factor[] factors; uint[] pending=[n.a,n.b]; bool negative; size_t work;
			while(pending.length){
				// Shared products of units can have exponentially many leaves.
				if(++work>4096) return Piece.init;
				auto id=pending[$-1]; --pending.length;
				auto t=uncast(id),v=a.view(t);
				if(exactProduct(v)){ pending~=[v.a,v.b]; continue; }
				auto p=memo[id]; if(p.iverson) return Piece.init;
				negative=negative!=p.negative;
				if(a.isNumber(t)&&(a.number(t).one||(-a.number(t)).one)) continue;
				auto group=a.isNumber(t)?0u:v.op==Op.variable?1u:v.op==Op.builtin&&v.value==Builtin.invQ?2u:3u;
				factors~=Factor(group,p);
				enforce(factors.length<=100_000,"formatted expression has too many repeated operands");
			}
			sort!((x,y)=>x.group==y.group?x.piece.text<y.piece.text:x.group<y.group)(factors);
			import std.array:appender;
			auto out_=appender!string();
			foreach(i,f;factors){
				if(i) out_.put("·");
				out_.put(render(f.piece,i?71:70,true));
				enforce(out_.data.length<=1_000_000,"formatted expression exceeds one million bytes");
			}
			if(!factors.length) return Piece("1",100,negative);
			if(factors.length==1){ auto f=factors[0].piece; f.negative=negative; return f; }
			return Piece(out_.data,70,negative,false,"",true);
		}
		Piece product(Node n){
			// [p]·x denotes a non-strict mask, so a strict product needs an explicit call.
			if(memo[n.a].iverson||memo[n.b].iverson)
				return Piece("mul"~suffix(n.sort)~"("~arg(n.a)~","~arg(n.b)~")");
			// A rational product can reach the printer in either order after
			// a real coercion is pulled through the numerator and denominator.
			// Keep a sum in the numerator before the powered reciprocal.
			if(n.sort==Sort.rational){
				auto power=a.view(uncast(n.a)),numerator=a.view(uncast(n.b));
				if(power.op==Op.pow&&power.value&&exactSum(numerator)){
					auto inverse=a.view(uncast(power.a));
					if(inverse.op==Op.builtin&&inverse.value==Builtin.invQ){
						auto denominator=n.a; n.a=n.b; n.b=denominator;
					}
				}
			}
			auto l=memo[n.a],r=memo[n.b];
			bool coefficient=l.coefficient||r.coefficient,lower=l.lowerVariable||r.lowerVariable;
			// A narrowed product can reassociate several denominators on reparse.
			// Use the existing factor order across both sides of that product.
			bool reciprocal=l.reciprocal||r.reciprocal;
			if(l.liftedProduct||r.liftedProduct||l.reciprocal&&r.reciprocal||coefficient&&lower&&
				(exactProduct(a.view(uncast(n.a)))||exactProduct(a.view(uncast(n.b))))){
				auto canonical=mixedProduct(n);
				if(canonical.text.length){ canonical.coefficient=coefficient; canonical.lowerVariable=lower; canonical.reciprocal=reciprocal; return canonical; }
			}
			bool unit(uint id){ return n.sort!=Sort.natural&&a.isNumber(a.at(id))&&(a.number(a.at(id)).one||(-a.number(a.at(id))).one); }
			if(unit(n.a)){ r.negative=(-a.number(a.at(n.a))).one!=r.negative; return r; }
			if(unit(n.b)){ l.negative=l.negative!=(-a.number(a.at(n.b))).one; return l; }
			pair(n.a,n.b,l,r);
			auto v=a.view(a.at(n.b));
			auto strict=v.op==Op.mul||v.op==Op.builtin&&(v.value==Builtin.mulN||v.value==Builtin.mulZ||v.value==Builtin.mulQ);
			return Piece(render(l,70,true)~"·"~render(r,strict?70:71,true),70,l.negative!=r.negative,false,"",false,coefficient,lower,reciprocal);
		}
		Operand[] ordered(Term t,Op op){
			auto es=a.multisetTerms(a.multiset(t,op));
			if(op==Op.mul) sort!((x,y)=>compare(a,literalKey(x.term),literalKey(y.term))<0)(es);
			else{
				struct Entry{ Operand e; Mono m; }
				Entry[] entries; auto budget=new Budget(size_t.max,size_t.max,100_000);
				foreach(e;es) entries~=Entry(e,monomial(a,literalKey(e.term),budget));
				sort!((x,y){ auto c=monomialOrder(a,x.m,y.m); return c?c>0:compare(a,x.e.term,y.e.term)<0; })(entries);
				foreach(i,e;entries) es[i]=e.e;
			}
			return es;
		}
		struct PrintedAddend{ Piece piece; uint group; }
		Piece sortedSum(PrintedAddend[] terms){
			sort!((x,y){
				if(x.group!=y.group) return x.group<y.group;
				if(x.piece.negative!=y.piece.negative) return !x.piece.negative;
				return x.piece.text<y.piece.text;
			})(terms);
			import std.array:appender;
			auto out_=appender!string();
			foreach(i,t;terms){
				auto p=t.piece;
				if(!i) out_.put(render(p,60));
				else{
					auto tail=render(p,p.negative?61:60,true);
					if(p.negative) out_.put("-");
					else if(!tail.length||tail[0]!='-') out_.put("+");
					out_.put(tail);
				}
				enforce(out_.data.length<=1_000_000,"formatted expression exceeds one million bytes");
			}
			return Piece(out_.data,60);
		}
		// An elided numeric cast can change how exact additions are grouped on
		// reparse. Give a sum with both masked and unmasked terms one spelling.
		Piece promotedMaskedSum(uint id){
			uint[] pending=[id]; PrintedAddend[] terms; bool unmasked;
			while(pending.length){
				auto next=pending[$-1]; --pending.length;
				auto t=uncast(next),v=a.view(t);
				if(exactSum(v)){ pending~=[v.a,v.b]; }
				else{
					auto p=memo[next]; uint group=p.iverson?1:symbolic[next]?0:2;
					unmasked|=group==0;
					terms~=PrintedAddend(p,group);
				}
				if(pending.length+terms.length>4096) return memo[id];
			}
			return unmasked?sortedSum(terms):memo[id];
		}
		// A sum of exact terms can reparse with a single injection around
		// their sum, or with separate injections on its summands. Addition
		// and multiplication here are strict in every numeric sort.
		Piece mixedSum(Operand[] operands){
			size_t lower; bool upper;
			foreach(e;operands){
				// Preserve the existing order of piecewise alternatives.
				if(memo[e.term.id].iverson) return Piece.init;
				if(!exactSyntax[e.term.id]) upper=true;
				else{
					auto t=uncast(e.term.id),n=a.view(t);
					if(!a.isNumber(t)) lower+=exactSum(n)?2:e.count;
				}
				if(upper&&lower>=2) break;
			}
			if(!upper||lower<2) return Piece.init;
			PrintedAddend[] terms; size_t work;
			foreach(e;operands){
				uint[] pending=[e.term.id];
				while(pending.length){
					if(++work>4096) return Piece.init;
					auto id=pending[$-1]; --pending.length;
					auto t=uncast(id),n=a.view(t);
					if(exactSum(n)){
						pending~=[n.a,n.b]; continue;
					}
					if(memo[id].iverson) return Piece.init;
					bool exact=exactSyntax[id];
					if(e.count>4096-terms.length) return Piece.init;
					foreach(i;0..e.count) terms~=PrintedAddend(memo[id],exact?1:0);
				}
			}
			return sortedSum(terms);
		}
		// Use a subtraction for a masked correction to an unmasked term:
		// A + [p]·(-B+C) = A - [p]·(B-C). Both partial operands stay
		// inside the mask. Do not reverse comparisons or reorder summands.
		Piece correction(Term t,Piece original){
			auto guard=a.view(t);
			if(guard.op!=Op.mask||a.view(a.at(guard.b)).op!=Op.add) return original;
			auto parts=ordered(a.at(guard.b),Op.add);
			if(parts.length!=2||parts[0].count!=1||parts[1].count!=1) return original;
			auto x=memo[parts[0].term.id],y=memo[parts[1].term.id];
			if(!x.negative||y.negative||x.iverson||y.iverson||x.precedence<70||y.precedence<70) return original;
			auto p=Piece("["~arg(guard.a)~"]·("~render(x,61,true)~"-"~render(y,61)~")",70,true);
			p.iverson=true;
			return p;
		}
		Piece region(Term t,Op op){
			auto es=ordered(t,op),s=a.sort(t);
			if(op==Op.add&&es.length>=2){
				auto mixed=mixedSum(es);
				if(mixed.text.length) return mixed;
			}
			Piece result; bool first=true;
			foreach(e;es){
				enforce(e.count<=100_000,"formatted expression has too many repeated operands");
				auto p=memo[e.term.id];
				foreach(i;0..e.count){
					if(first){ result=p; first=false; continue; }
					if(op==Op.add){
						if(es.length==2&&!result.iverson&&p.iverson) p=correction(e.term,p);
						auto tail=render(p,p.negative||conversion(a.view(e.term))?61:60,true);
						result=Piece(render(result,60)~(p.negative?"-":tail.length&&tail[0]=='-'?"":"+")~tail,60);
					}else if(result.iverson||p.iverson) result=Piece("mul"~suffix(s)~"("~render(result)~","~render(p)~")");
					else if(a.isNumber(e.term)&&(-a.number(e.term)).one) result.negative=!result.negative;
					else if(result.text=="1"){
						// The operand is repeated for its multiplicity: adjust a copy.
						auto signed=p; signed.negative=p.negative!=result.negative; result=signed;
					}else result=Piece(render(result,70,true)~"·"~render(p,71,true),70,result.negative!=p.negative);
					enforce(result.text.length<=1_000_000,"formatted expression exceeds one million bytes");
				}
			}
			return result;
		}
		bool nonzero(Node n){
			return n.op==Op.nonzero||n.op==Op.builtin&&
				(n.value==Builtin.nonzeroN||n.value==Builtin.nonzeroZ||n.value==Builtin.nonzeroQ);
		}
		Operand[] summands(Term t){
			if(rank(a.sort(t))>=rank(Sort.real_)) return ordered(t,Op.add);
			Operand[] result; Term[] pending=[t];
			while(pending.length){
				auto u=pending[$-1]; --pending.length; auto n=a.view(u);
				if(n.op==Op.builtin&&(n.value==Builtin.addN||n.value==Builtin.addZ||n.value==Builtin.addQ)) pending~=[a.at(n.b),a.at(n.a)];
				else result~=Operand(u,1);
			}
			return result;
		}

		// Eliding casts can move an integer literal inside a longer sum
		// when it is parsed again. Keep leading literals in place and move interior constants
		// past the other summands without reordering them.
		Piece promotedSum(Term t){
			struct Addend{ uint id; bool negate; }
			Addend[] pending=[Addend(t.id)],terms,literals;
			bool symbolicSeen,moved;
			while(pending.length){
				if(pending.length+terms.length+literals.length>4096) return memo[t.id];
				auto entry=pending[$-1]; --pending.length;
				auto id=entry.id,v=a.view(a.at(id));
				if(exactSum(v)){
					pending~=[Addend(v.b,entry.negate),Addend(v.a,entry.negate)]; continue;
				}
				// A promoted difference may reparse as the negation of a
				// single lower-sort sum. Spell both as signed summands.
				if(exactProduct(v)){
					auto left=uncast(v.a),right=uncast(v.b);
					if(!a.isNumber(left)){ auto other=left; left=right; right=other; }
					if(a.isNumber(left)&&(-a.number(left)).one&&exactSum(a.view(right))){
						pending~=Addend(right.id,!entry.negate); moved=true; continue;
					}
				}
				if(a.isNumber(uncast(id))&&symbolicSeen) literals~=entry;
				else{
					symbolicSeen|=symbolic[id];
					moved|=literals.length!=0;
					terms~=entry;
				}
			}
			if(!moved) return memo[t.id];
			auto result=memo[terms[0].id]; result.negative^=terms[0].negate;
			foreach(entry;terms[1..$]) result=sum(result,entry.id,entry.negate);
			foreach(entry;literals) result=sum(result,entry.id,entry.negate);
			return result;
		}

		Piece zeroComparison(Term t,string relation){
			Term[] terms; string left,right; Number constant;
			Term variable; uint variables;
			void append(ref string side,string term){ side~=(side.length?"+":"")~term; }
			foreach(e;summands(t)){
				enforce(e.count<=100_000,"formatted expression has too many repeated operands");
				foreach(i;0..e.count){
					auto u=e.term;
					if(a.isNumber(u)) constant=constant+a.number(u);
					else{
						terms~=u;
						if(symbolic[u.id]){ variable=u; ++variables; }
					}
				}
			}
			Piece termPiece(Term u){ return memo[u.id]; }

			if(variables==1){
				left=render(termPiece(variable),61);
				foreach(u;terms) if(u!=variable){
					auto p=termPiece(u); p.negative=!p.negative;
					if(!right.length) right=render(p,60);
					else right~=(p.negative?"-":"+")~render(p,61,true);
				}
			}else{
				size_t negatives;
				foreach(u;terms) if(termPiece(u).negative) ++negatives;
				foreach(u;terms){
					auto p=termPiece(u);
					// A whole sum can stand alone on one side. Keep inner
					// sums grouped when other terms share that side, so
					// reparsing preserves their numeric promotions.
					if(p.negative) append(right,render(p,negatives==1?60:61,true));
					else append(left,render(p,61));
				}
			}
			if(!left.length&&right.length){ left=right; right=""; constant=-constant; }
			if(!constant.zero){
				auto v=-constant;
				if(v.im.zero){
					auto p=rational(v.re);
					if(right.length) right~=(p.negative?"-":"+")~render(p,61,true);
					else right=render(p);
				}else{
					auto sign=v.im<Rational(0)?"":"+";
					append(right,"("~v.re.toString~sign~v.im.toString~"·ⅈ)");
				}
			}
			return Piece((left.length?left:"0")~relation~(right.length?right:"0"),50);
		}
		foreach(id;order){
			auto t=a.at(id),n=a.view(t); Piece p;
			if(a.node(t).region){
				exactSyntax[id]=true;
				foreach(e;a.operands(t)){
					symbolic[id]|=symbolic[e.term.id];
					exactSyntax[id]&=exactSyntax[e.term.id];
				}
				memo[id]=region(t,n.op); continue;
			}
			exactSyntax[id]=n.sort==Sort.natural||n.sort==Sort.integer||n.sort==Sort.rational||
				a.isNumber(t)&&a.number(t).im.zero||conversion(n)&&exactSyntax[n.a]||
				(n.op==Op.add||n.op==Op.mul)&&exactSyntax[n.a]&&exactSyntax[n.b];
			maskedAddend[id]=n.op==Op.mask||conversion(n)&&maskedAddend[n.a]||
				exactSum(n)&&(maskedAddend[n.a]||maskedAddend[n.b]);
			symbolic[id]=n.op==Op.variable||n.op==Op.densityAt||
				n.arity>=1&&symbolic[n.a]||n.arity==2&&symbolic[n.b];
			final switch(n.op){
				case Op.realLit,Op.complexLit,Op.numberLit:
					auto z=a.number(t);
					if(z.im.zero){ p=rational(z.re); p.coefficient=z.re.integral&&!z.one&&!(-z).one; }
					else{
						auto negative=z.re<Rational(0)||z.re.zero&&z.im<Rational(0); if(negative) z=-z;
						auto im=z.im==Rational(1)?"ⅈ":z.im==Rational(-1)?"-ⅈ":z.im.toString~"·ⅈ";
						p=z.re.zero?Piece(im,z.im==Rational(1)?100:70):Piece(z.re.toString~(z.im<Rational(0)?"":"+")~im,60);
						p.negative=negative;
					}
					break;
				case Op.variable:
					enforce(n.value<variables.length&&variables[cast(size_t)n.value].sort==n.sort,"unknown variable index");
					p.text=variables[cast(size_t)n.value].name; break;
				case Op.boolLit:p.text=n.value?"true":"false"; break;
				case Op.add,Op.mul:p=region(t,n.op); break;
				case Op.inv:p=Piece(arg(n.a,91)~"⁻¹",90); break;
				case Op.pow:p=Piece(arg(n.a,91)~"^"~to!string(n.value),90); break;
				case Op.abs:p.text="abs("~arg(n.a)~")"; break;
				case Op.conj:p.text="conj("~arg(n.a)~")"; break;
				case Op.not_:
					auto inner=a.view(a.at(n.a));
					p=nonzero(inner)?zeroComparison(a.at(inner.a),"="):Piece("¬"~arg(n.a,80),80); break;
				case Op.and_:p=Piece(arg(n.a,40)~"∧"~arg(n.b,41),40); break;
				case Op.or_:p=Piece(arg(n.a,30)~"∨"~arg(n.b,31),30); break;
				case Op.lt,Op.le:p=comparison(n.a,n.b,n.op==Op.lt?"<":"≤"); break;
				case Op.nonzero:p=zeroComparison(a.at(n.a),"≠"); break;
				case Op.mask:
					auto weight=uncast(n.b);
					if(a.isNumber(weight)&&a.number(weight).one){
						p.text="["~arg(n.a)~"]";
						p.indicatorConjunct=arg(n.a,41);
					}else if(memo[n.b].indicatorConjunct.length&&!memo[n.b].negative){
						// Adjacent indicators evaluate their predicates from left to right.
						auto test=arg(n.a,40)~"∧"~memo[n.b].indicatorConjunct;
						p.text="["~test~"]"; p.indicatorConjunct="("~test~")";
					}else p=Piece("["~arg(n.a)~"]·"~arg(n.b,71),70);
					p.iverson=true;
					break;
				case Op.builtin:
					auto f=cast(Builtin)n.value,info=builtinInfo(f),code=info.code;
					if(conversion(n)){
						p=memo[n.a]; auto base=a.view(uncast(n.a));
						if(exactSum(base)&&maskedAddend[n.a]) p=promotedMaskedSum(n.a);
						else if(exactSum(base)) p=promotedSum(uncast(n.a));
						else if(exactProduct(base)){
							// Reparse can promote two scalar operands separately.
							// Use the same variable order as a real product region.
							auto l=uncast(base.a),r=uncast(base.b);
							if(a.view(l).op==Op.variable&&a.view(r).op==Op.variable&&compare(a,l,r)>0){
								auto first=base.a; base.a=base.b; base.b=first;
								p=product(base);
							}
						}
						p.liftedProduct|=exactProduct(base); p.lowerVariable|=base.op==Op.variable;
					}
					else if(code=="pi") p.text="π";
					else if(code=="e") p.text="e";
					else if(f==Builtin.expR&&a.isNumber(a.at(n.a))&&a.number(a.at(n.a)).one) p.text="e";
					else if(code=="addN"||code=="addZ"||code=="addQ") p=sum(memo[n.a],n.b);
					else if(f==Builtin.subN){
						// Only abbreviate a checked subtraction if reading it
						// back selects the very same natural operation.
						auto x=arg(n.a,60),y=arg(n.b,61),names=variables.dup;
						bool natural;
						try{ natural=Parser(x~"-"~y).parseExpression(names).name==code; }catch(Exception){}
						p=natural?Piece(x~"-"~y,60):Piece(x~" sub "~y,59);
					}
					else if(code=="mulN"||code=="mulZ"||code=="mulQ") p=product(n);
					else if(f==Builtin.invQ){ p=Piece(arg(n.a,91)~"⁻¹",90); p.reciprocal=true; }
					else if(code=="nonzeroN"||code=="nonzeroZ"||code=="nonzeroQ") p=zeroComparison(a.at(n.a),"≠");
					else if(code=="ltN"||code=="ltZ"||code=="ltQ") p=comparison(n.a,n.b,"<");
					else if(code=="leN"||code=="leZ"||code=="leQ") p=comparison(n.a,n.b,"≤");
					else if(f==Builtin.eqB) p=Piece(arg(n.a,51)~"="~arg(n.b,51),50);
					else if(code=="powerR"||code=="powerC"||code.length==5&&code[0..3]=="pow"){
						auto base=arg(n.a,91),power=render(exponent(n.b),91);
						bool selects(string expression){
							import std.string : replace;
							auto names=variables.dup;
							// The place of an axis is for the name of a real variable.
							try{ return Parser(expression.replace("@axis@","axis__")).parseExpression(names).name==code; }catch(Exception){ return false; }
						}
						p=Piece(base~"^"~power,90);
						if(!selects(p.text)){
							// A numeric base can hide which integer-power overload
							// the source used. Reparse the ascription before using it.
							auto typed="("~arg(n.a)~":"~scalarSymbol(info.args[0])~")^"~power;
							if(code.length==5&&code[0..3]=="pow"&&selects(typed)) p=Piece(typed,90);
							else p=Piece(info.name~"("~arg(n.a)~","~arg(n.b)~")");
						}
					}
					else p.text=info.name~"("~arg(n.a)~(n.arity==2?","~arg(n.b):"")~")";
					break;
				case Op.lebesgue:p.text="lebesgue()"; break;
				case Op.puncture:p.text="puncture("~arg(n.a)~")"; break;
				case Op.densityAt:p.text="densityAt("~arg(n.a)~","~arg(n.b)~")"; break;
				case Op.forget:p.text="forget("~arg(n.a)~")"; break;
			}
			enforce(p.text.length<=1_000_000,"formatted expression exceeds one million bytes");
			memo[id]=p;
		}
		return arg(root.id);
	}
}

unittest{
	import qsym.simplify;
	import qsym.domain:simplifyDomain;
	import std.exception:assertThrown;
	auto session=Session.open(); auto a=session.arena; Syntax syntax;
	assert(syntax.format(a,simplify(a,syntax.parse(a,"x+x")).output)=="2·x");
	assert(syntax.format(a,simplify(a,syntax.parse(a,"[x≠0]·x⁻¹")).output)=="[x≠0]·x⁻¹");
	syntax.declare("z:ℂ,p:𝔹");
	assert(syntax.format(a,simplify(a,syntax.parse(a,"(1+ⅈ)^2")).output)=="2·ⅈ");
	assert(syntax.format(a,simplify(a,syntax.parse(a,"conj(conj(z))")).output)=="z");
	assert(syntax.format(a,simplify(a,syntax.parse(a,"[p]·x+[¬p]·x")).output)=="x");
	foreach(source;["(x+1)·x⁻¹","¬(x<0)","[p]·(x+1)","(-x)^2","[x<1]·[x≥0]·x"]){
		auto x=syntax.parse(a,source);
		assert(simplify(a,syntax.parse(a,syntax.format(a,x))).output==simplify(a,x).output,source);
	}
	auto count=syntax.variables.length;
	assertThrown(syntax.parse(a,"newvar+true"));
	assert(syntax.variables.length==count);
	assertThrown(syntax.declare("z:ℝ,p:Density"));
	assert(a.sort(syntax.parse(a,"z"))==Sort.complex);
	assertThrown(syntax.parse(a,"unknown(x)"));
	assertThrown(syntax.parse(a,"x junk"));
	assert(a.sort(syntax.parse(a,"x^(4294967295+1)"))==Sort.real_);
	auto deep="x"; foreach(i;0..200) deep~="+x";
	assertThrown(syntax.parse(a,deep));
}

unittest{
	import qsym.simplify;
	import qsym.domain:simplifyDomain;
	auto session=Session.open(); auto a=session.arena; Syntax s; s.declare("z:ℂ,x:ℝ");
	foreach(pair;[["cpow(z,1/2)","z^(1/2)"],["cpow(z,-1/3)","z^(-1/3)"],["cpow(z,x)","z^x"],["clog(cpow(z,1/2))","1/2·clog(z)"],["toℂ(2)*z","2·z"],["z-1/2","z-1/2"]]){
		auto input=pair[0],expected=pair[1];
		auto t=simplify(a,s.parse(a,input)).output,printed=s.format(a,t);
		assert(printed==expected,printed);
		assert(simplify(a,s.parse(a,printed)).output==t,printed~" failed to round-trip");
	}
}

unittest{
	import qsym.simplify;
	import qsym.domain:simplifyDomain;
	auto session=Session.open(); auto a=session.arena; Syntax s;
	s.declare("z:ℂ,x:ℝ,y:ℝ,q:ℚ,k:ℤ,n:ℕ,p:𝔹");
	foreach(pair;[
		["ⅈ*toℂ(sqrt(3))","ⅈ·sqrt(3)"],
		["toℂ(sqrt(3))*ⅈ","ⅈ·sqrt(3)"],
		["z+toℂ(x)","z+x"],
		["z+toℂ(x+y)","z+(x+y)"],
		["toℂ(x+y)+z","z+(x+y)"],
		["toℂ(x+y)*z","z·(x+y)"],
		["z*toℂ(x^y)","z·x^y"],
		["z*toℂ(log(x))","z·log(x)"],
		["z*toℂ(sqrt(-1))","z·sqrt(-1)"],
		["mulR([p],x^2+y)","[p]·(x^2+y)"],
		["mulR([p]·x,y)","[p]·(x·y)"],
		["mulR([x≠0],exp(x))","[x≠0]·exp(x)"],
		["mulN([p],n)","[p]·n"],
		["mulZ([p],k)","[p]·k"],
		["mulQ([p],q)","[p]·q"],
		["mulR([x⁻¹<1],x)","mulR(x,[x⁻¹<1])"],
		["mulR([p]·x⁻¹,y)","mulR(y,[p]·x⁻¹)"],
		["mulN([p],n sub 1)","mulN([p],n sub 1)"],
		["ⅈ*toℂ([p]*x)","[p]·(ⅈ·x)"],
		["toℂ([p]*x)*z","[p]·(z·x)"],
		["mulC(([p]:ℂ),toℂ(x))","[p]·x"],
		["cexp(toℂ(x))","cexp(x)"],
		["csqrt(toℂ(sqrt(x)))","csqrt(sqrt(x))"],
		["conj(toℂ(x))","conj(x)"],
		["carg(toℂ(x))","carg(x)"],
		["cpow(z,toℂ(toℝ(toℚ(toℤ(n)))))","cpow(z,n)"],
		["z*toℂ(powRN(3,n))","z·(3:ℝ)^n"],
		["z*toℂ(powRZ(3,k))","z·(3:ℝ)^k"],
		["cexp(toℂ(toℝ(toℚ(toℤ(n)))))","cexp(n)"],
		["x+toℝ(q)","x+q"],
		["q*toℚ(k)","q·k"],
		["k+toℤ(n)","k+n"],
		["toℝ(q)<x","q<x"],
		["q≤toℚ(k)","q≤k"],
		["toℤ(n)<k","n<k"],
		["toℂ(x)","x"],
		["toℂ(sqrt(3))","sqrt(3)"],
		["toℂ(x)+toℂ(y)","x+y"],
		["z*toℂ((-1)^(2⁻¹))","z·(-1)^(1/2)"],
		["ⅈ*toℂ([p])","[p]·ⅈ"]
	]){
		auto input=s.parse(a,pair[0]),printed=s.format(a,input),output=s.parse(a,printed);
		assert(printed==pair[1],pair[0]~" printed as "~printed);
		assert(promotes(a.sort(simplify(a,output).output),a.sort(input)),printed~" changes type");
		assert(simplifyDomain(a,input).output==simplifyDomain(a,output).output,printed~" changes domains");
		assert(simplify(a,input).output==simplify(a,output).output,printed~" changes meaning");
		assert(s.format(a,output)==printed,printed~" is not stable");
	}
	assert(s.format(a,simplify(a,s.parse(a,"ⅈ*3^(1/2)")).output)=="ⅈ·sqrt(3)");
	// Fixed builtin signatures should recover every omitted embedding, even
	// through several numeric types. Powers must retain their exponent kind.
	foreach(i;0..cast(uint)Builtin.invalid){
		auto f=cast(Builtin)i; if(f==Builtin.eqB||f==Builtin.nonzeroN) continue;
		Term[] args;
		foreach(sort;builtinInfo(f).args) args~=sort==Sort.boolean?s.parse(a,"p"):a.castTo(s.parse(a,"n"),sort);
		auto input=a.call(f,args),printed=s.format(a,input),output=s.parse(a,printed);
		assert(simplify(a,input).output==simplify(a,output).output,builtinInfo(f).code~" changed meaning: "~printed);
		assert(simplifyDomain(a,input).output==simplifyDomain(a,output).output,builtinInfo(f).code~" changed domain: "~printed);
	}
}
