module qsym.engine;
import qsym.ir;
import qsym.derive;
import qsym.budget;
import qsym.field:Field,compare;
import qsym.elementary:Elementary;
import qsym.radical:Radical;
import qsym.embeddings:Embeddings;
import qsym.predicates:Predicates;
import std.algorithm:sort;
import std.bigint:BigInt;
import qsym.generated.rules;
import qsym.table:Table;
import qsym.number:Rational,Number;
import qsym.builtins:Builtin;
@safe:

package final class Engine{
	private Arena a;
	private Derivation d;
	private Budget budget;
	private Field field;
	private Elementary elementary;
	private Radical radical;
	private Embeddings embeddings;
	private Predicates predicates;
	private size_t rewritesLeft;
	private bool distributeLogic;
	private uint depth,epoch,premiseDepth;
	private struct MemoKey{ ulong term; uint revision; }
	private Table!(MemoKey,uint) memo;
	private Table!(MemoKey,bool) failedProofs;
	private Table!(ulong,bool) failedMatches;
	private struct ContextKey{ uint parent,guard,revision; bool value,expand; }
	private Table!(ContextKey,uint) branches;
	private Table!(ulong,uint) truths;
	private uint[] revisions=[0];
	private Proof[] proofs;
	private uint[] roots;
	private Table!(ulong,bool) active,proving;
	// The known facts that gave the premises in progress their missing
	// terms, and how often a fact was passed over because it is among them.
	private Table!(uint,bool) chained;
	private size_t passed;
	private Proof[][] facts=[[]];
	this(Arena a,Derivation d,Budget budget,size_t rewrites,bool expandPowers=false,bool distributeLogic=true){
		this.a=a; this.d=d; this.budget=budget; rewritesLeft=rewrites;
		this.distributeLogic=distributeLogic;
		field=new Field(a,d,budget,&normalize);
		field.expandPowers=expandPowers;
		elementary=new Elementary(a,budget);
		radical=new Radical(a,budget,elementary);
		embeddings=new Embeddings(a,d,budget);
		predicates=new Predicates(a,budget,field,elementary);
	}
	private void remember(K)(ref Table!(K,uint) index,K key,Proof p){
		index.set(key,cast(uint)proofs.length); proofs~=p;
	}
	private void memoize(ulong key,Proof p){
		if(key>uint.max){ remember(memo,MemoKey(key,revision(cast(uint)(key>>35))),p); return; }
		if(key>=roots.length) roots.length=cast(size_t)key+1;
		roots[cast(uint)key]=cast(uint)proofs.length+1; proofs~=p;
	}
	// Whether the floors of polynomials stay, for a term that is to be read back
	// in a lesser sort.
	bool keptFloors;
	// Whether multiples of the inverse of a sum are read as their quotients and
	// the rests over that sum.
	void splitQuotients(){ field.splitQuotients=true; }
	private ulong key(Term t,uint ctx,bool probe=false){ return (cast(ulong)ctx<<35)|(cast(ulong)keptFloors<<34)|(cast(ulong)field.expandPowers<<33)|(cast(ulong)probe<<32)|t.id; }
	private Proof normalize(Term t,uint ctx){ return go(t,ctx); }
	// A completed pass may have skipped a rewrite while its target was active.
	// Revisit its result without those provisional answers, retaining the facts,
	// derivation and shared work/rewrite limits.
	void restart(){
		assert(!depth&&!premiseDepth);
		roots=null; memo=typeof(memo).init; failedProofs=typeof(failedProofs).init;
	}
	private Proof expanded(Term t,uint ctx){
		auto previous=field.expandPowers; field.expandPowers=true;
		scope(exit) field.expandPowers=previous;
		return go(t,ctx,true);
	}
	// The value of a term at a point, where rational arithmetic gives it:
	// rational numbers for the variables, and what the operations of a
	// polynomial, an inverse, a comparison and a truth function make of
	// them, each evaluated from the left as in the model. Not known where
	// the term is missing at the point or has another operation.
	private struct Sample{ bool known; Rational number; bool truth; }
	private Sample sample(Term t,scope Rational delegate(uint,Sort) @safe point,ref Sample[uint] seen){
		if(auto known=t.id in seen) return *known;
		budget.spend();
		Sample r; auto n=a.view(t);
		Sample child(uint i){ return sample(a.viewChild(t,i),point,seen); }
		Sample number(Rational q){ return q.words>64?Sample.init:Sample(true,q); }
		Sample truth(bool b){ return Sample(true,Rational.init,b); }
		if(a.isNumber(t)){ auto v=a.number(t); if(v.im.zero) r=number(v.re); }
		else switch(n.op){
			case Op.boolLit:r=truth(n.value!=0); break;
			case Op.variable:
				if(n.sort==Sort.real_||n.sort==Sort.rational||n.sort==Sort.integer||n.sort==Sort.natural) r=number(point(cast(uint)n.value,n.sort));
				break;
			case Op.add,Op.mul:
				auto x=child(0); if(!x.known) break;
				auto y=child(1); if(!y.known) break;
				r=number(n.op==Op.add?x.number+y.number:x.number*y.number); break;
			case Op.inv:
				auto x=child(0); if(x.known&&!x.number.zero) r=number(x.number.inverse);
				break;
			case Op.pow:
				auto x=child(0); if(!x.known||n.value<0||n.value>64) break;
				auto power=Rational(1),base=x.number; bool whole=true;
				for(auto k=n.value;k;k>>=1){
					if(k&1) power=power*base;
					if(power.words>64||base.words>64){ whole=false; break; }
					if(k>1) base=base*base;
				}
				if(whole) r=number(power);
				break;
			case Op.abs:
				auto x=child(0); if(x.known) r=number(x.number<Rational(0)?-x.number:x.number);
				break;
			case Op.conj:r=child(0); break;
			case Op.nonzero:
				auto x=child(0); if(x.known) r=truth(!x.number.zero);
				break;
			case Op.not_:
				auto x=child(0); if(x.known) r=truth(!x.truth);
				break;
			case Op.and_,Op.or_:
				auto x=child(0); if(!x.known) break;
				r=x.truth==(n.op==Op.or_)?x:child(1); break;
			case Op.lt,Op.le:
				auto x=child(0); if(!x.known) break;
				auto y=child(1); if(!y.known) break;
				r=truth(n.op==Op.lt?x.number<y.number:x.number<=y.number); break;
			case Op.mask:
				auto c=child(0); if(!c.known) break;
				r=c.truth?child(1):number(Rational(0)); break;
			case Op.builtin:
				auto f=cast(Builtin)n.value;
				if(f==Builtin.castNZ||f==Builtin.castZQ||f==Builtin.castQR) r=child(0);
				break;
			default:break;
		}
		seen[t.id]=r; return r;
	}
	// Whether rational arithmetic gives the value of a term at every point
	// where it has one: the term has no other operation than those above.
	private Table!(uint,ubyte) arithmeticTerms,arithmeticContexts;
	private bool arithmetic(Term t){
		if(auto known=arithmeticTerms.get(t.id,0)) return known==1;
		budget.spend();
		auto n=a.view(t); bool r;
		bool child(uint i){ return arithmetic(a.viewChild(t,i)); }
		if(a.isNumber(t)) r=a.number(t).im.zero;
		else switch(n.op){
			case Op.boolLit:r=true; break;
			case Op.variable:r=n.sort==Sort.real_||n.sort==Sort.rational||n.sort==Sort.integer||n.sort==Sort.natural; break;
			case Op.add,Op.mul,Op.and_,Op.or_,Op.lt,Op.le,Op.mask:r=child(0)&&child(1); break;
			case Op.inv,Op.abs,Op.conj,Op.nonzero,Op.not_:r=child(0); break;
			case Op.pow:r=n.value>=0&&n.value<=64&&child(0); break;
			case Op.builtin:
				auto f=cast(Builtin)n.value;
				r=(f==Builtin.castNZ||f==Builtin.castZQ||f==Builtin.castQR)&&child(0); break;
			default:break;
		}
		arithmeticTerms.set(t.id,r?1:2); return r;
	}
	// The same of every fact of a context.
	private bool arithmetic(uint ctx){
		if(!ctx) return true;
		if(auto known=arithmeticContexts.get(ctx,0)) return known==1;
		auto r=arithmetic(d.contexts[ctx].guard)&&arithmetic(d.contexts[ctx].parent);
		arithmeticContexts.set(ctx,r?1:2); return r;
	}
	// A goal has no proof from the facts of a context if there is a point
	// where the facts hold and the goal is false: a counterexample. Then
	// none is searched for. The points tried are few: the numbers of the
	// facts and of the goal, the numbers between them and beside them.
	// None is tried where a fact or the goal has another operation than
	// those of rational arithmetic: what such a fact is at a point is not
	// known.
	private bool falseSomewhere(Term goal,uint ctx){
		struct Variable{ uint index; Sort sort; }
		Variable[] variables; Rational[] numbers; Table!(uint,bool) visited;
		void collect(Term t){
			foreach(id;a.viewPostorder(t)){
				if(visited.get(id,false)) continue;
				visited.set(id,true); budget.spend();
				auto x=a.at(id),n=a.view(x);
				if(n.op==Op.variable){ variables~=Variable(cast(uint)n.value,n.sort); continue; }
				if(a.isNumber(x)){ auto v=a.number(x); if(v.im.zero&&v.re.words<=8) numbers~=v.re; }
			}
		}
		if(a.sort(goal)!=Sort.boolean||!arithmetic(goal)||!arithmetic(ctx)) return false;
		collect(goal);
		for(auto c=ctx;c;c=d.contexts[c].parent) collect(d.contexts[c].guard);
		if(!variables.length||variables.length>8) return false;
		numbers~=[Rational(0),Rational(1)];
		sort!((x,y)=>x<y)(numbers);
		Rational[] candidates=[numbers[0]-Rational(1)];
		foreach(i,q;numbers){
			if(i&&numbers[i-1]==q) continue;
			if(i) candidates~=(numbers[i-1]+q)/Rational(2);
			candidates~=q;
		}
		candidates~=numbers[$-1]+Rational(1);
		if(candidates.length>64) return false;
		Rational[] values=new Rational[variables.length];
		Rational point(uint index,Sort sort){
			foreach(i,v;variables) if(v.index==index&&v.sort==sort) return values[i];
			return Rational(0);
		}
		foreach(attempt;0..24){
			foreach(i,v;variables){
				auto q=candidates[(attempt*(2*i+1)+i*i+attempt/candidates.length)%candidates.length];
				// A whole number for a variable that has only those.
				if(v.sort==Sort.integer||v.sort==Sort.natural){
					if(!q.integral) q=Rational(q.numerator/q.denominator,q.denominator/q.denominator);
					if(v.sort==Sort.natural&&q<Rational(0)) q=-q;
				}
				values[i]=q;
			}
			Sample[uint] seen; bool holds=true;
			for(auto c=ctx;c&&holds;c=d.contexts[c].parent){
				auto f=sample(d.contexts[c].guard,&point,seen);
				holds=f.known&&f.truth==d.contexts[c].value;
			}
			if(!holds) continue;
			auto v=sample(goal,&point,seen);
			if(v.known&&!v.truth) return true;
		}
		return false;
	}
	private Proof expandedEquality(Term t,uint ctx){
		auto test=a.viewChild(t,0),q=expanded(a.viewChild(test,0),ctx);
		if(!a.isNumber(q.after)||!a.number(q.after).zero) return d.refl(t,ctx);
		auto p=d.congr(t,[d.congr(test,[q],ctx)],ctx);
		return d.trans(p,go(p.after,ctx,true),ctx);
	}
	// Whether distributing the products of sums of a term, and small powers
	// of its sums, takes some of its monomials together, as x·(x+1)-x² does,
	// an atom and its inverse cancelling, as exp(x) and exp(-x) do, and
	// reads smaller written out, as
	// far as a count in memory tells: no term is made for it, and none where
	// the monomials are many. The monomials a power of a sum gives are
	// counted taken together already, so that (x+1)²+x is not read as
	// taking any together. The count before any is taken together is given.
	private bool promising(Term t,out size_t distributed){
		static struct Factor{ uint atom; int exponent; }
		static struct Monomial{ Number coefficient; Factor[] factors; }
		static Factor[] merge(const(Factor)[] x,const(Factor)[] y){
			Factor[] r; size_t i,j;
			while(i<x.length||j<y.length){
				if(j>=y.length||i<x.length&&x[i].atom<y[j].atom) r~=x[i++];
				else if(i>=x.length||y[j].atom<x[i].atom) r~=y[j++];
				else{ auto e=x[i].exponent+y[j].exponent; if(e) r~=Factor(x[i].atom,e); ++i; ++j; }
			}
			return r;
		}
		static bool before(const ref Monomial x,const ref Monomial y){
			foreach(i;0..(x.factors.length<y.factors.length?x.factors.length:y.factors.length)){
				if(x.factors[i].atom!=y.factors[i].atom) return x.factors[i].atom<y.factors[i].atom;
				if(x.factors[i].exponent!=y.factors[i].exponent) return x.factors[i].exponent<y.factors[i].exponent;
			}
			return x.factors.length<y.factors.length;
		}
		// Like monomials taken together, those that cancel dropped.
		static Monomial[] collect(Monomial[] all){
			import std.algorithm:sort;
			sort!((x,y)=>before(x,y))(all);
			Monomial[] r;
			foreach(m;all){
				if(r.length&&r[$-1].factors==m.factors) r[$-1].coefficient=r[$-1].coefficient+m.coefficient;
				else r~=m;
			}
			Monomial[] kept; foreach(m;r) if(!m.coefficient.zero) kept~=m;
			return kept;
		}
		enum limit=64,exponential=1u<<31; bool ok=true;
		Monomial[] product(Monomial[] x,Monomial[] y){
			if(x.length*y.length>limit){ ok=false; return null; }
			Monomial[] r;
			foreach(m;x) foreach(n;y) r~=Monomial(m.coefficient*n.coefficient,merge(m.factors,n.factors));
			return r;
		}
		Monomial[] spread(Term u){
			if(!ok) return null;
			budget.spend();
			auto v=a.view(u);
			if(a.isNumber(u)) return [Monomial(a.number(u))];
			if(v.op==Op.add||v.op==Op.mul){
				auto x=spread(a.viewChild(u,0)),y=spread(a.viewChild(u,1));
				if(!ok) return null;
				if(v.op==Op.mul) return product(x,y);
				if(x.length+y.length>limit){ ok=false; return null; }
				return x~y;
			}
			if(v.op==Op.inv) return [Monomial(Number(1),[Factor(a.viewChild(u,0).id,-1)])];
			// The exponential of a negation is the inverse of the exponential.
			if(v.op==Op.builtin&&v.value==Builtin.expR){
				auto x=a.viewChild(u,0),w=a.view(x);
				if(w.op==Op.mul&&a.isNumber(a.viewChild(x,0))&&a.number(a.viewChild(x,0))==Number(-1))
					return [Monomial(Number(1),[Factor(a.viewChild(x,1).id|exponential,-1)])];
				return [Monomial(Number(1),[Factor(x.id|exponential,1)])];
			}
			if(v.op==Op.pow&&v.value>0&&v.value<=64){
				auto x=spread(a.viewChild(u,0));
				if(!ok) return null;
				// A power of a monomial raises its factors.
				if(x.length==1&&(x[0].coefficient.one||v.value<=8)){
					auto m=Monomial(Number(1),x[0].factors.dup);
					foreach(i;0..v.value) m.coefficient=m.coefficient*x[0].coefficient;
					foreach(ref f;m.factors) f.exponent*=cast(int)v.value;
					return [m];
				}
				// A small power of a sum, its own like monomials taken together.
				if(x.length>1&&v.value<=4){
					auto r=x;
					foreach(i;1..v.value){ r=product(r,x); if(!ok) return null; r=collect(r); }
					return r;
				}
			}
			return [Monomial(Number(1),[Factor(u.id,1)])];
		}
		auto all=spread(t);
		if(!ok||all.length<2) return false;
		distributed=all.length;
		auto kept=collect(all);
		if(kept.length>=all.length) return false;
		// The size the taken monomials read in, as the engine writes them:
		// a number other than one, each atom with its power or inverse, the
		// products and the sums between them.
		size_t size(Term u){
			budget.spend(); auto w=a.view(u); size_t k=1;
			foreach(i;0..w.arity) k+=size(a.viewChild(u,i));
			return k;
		}
		size_t estimate=kept.length?kept.length-1:1;
		foreach(m;kept){
			size_t parts=m.factors.length;
			if(!m.coefficient.one||!parts){ ++parts; ++estimate; }
			if(parts>1) estimate+=parts-1;
			foreach(f;m.factors){
				if(f.atom&exponential) estimate+=1+size(a.at(f.atom&~exponential))+(f.exponent<0?2:0);
				else{ estimate+=size(a.at(f.atom)); if(f.exponent<0) ++estimate; }
				if(f.exponent!=1&&f.exponent!=-1) ++estimate;
			}
		}
		return estimate<size(t);
	}
	// The summands of a sum.
	private size_t summands(Term t){
		auto v=a.view(t);
		return v.op==Op.add?summands(a.viewChild(t,0))+summands(a.viewChild(t,1)):1;
	}
	// The size of a term written out, a shared term counted where it occurs.
	private size_t writtenSize(Term t){
		size_t size(Term u){
			budget.spend(); auto v=a.view(u); size_t k=1;
			foreach(i;0..v.arity) k+=size(a.viewChild(u,i));
			return k;
		}
		return size(t);
	}
	// A sum some term of which multiplies a sum or a power of one, as
	// -(x-1)²/2 does, which an expansion distributes.
	private bool productOfSum(Term t){
		bool found;
		void visit(Term u){
			auto v=a.view(u);
			if(v.op==Op.add){ visit(a.viewChild(u,0)); visit(a.viewChild(u,1)); return; }
			bool factor(uint i){ auto op=a.view(a.viewChild(u,i)).op; return op==Op.add||op==Op.mul||op==Op.pow; }
			if(v.op==Op.mul&&(factor(0)||factor(1))){
				foreach(id;a.viewPostorder(u)) if(a.view(a.at(id)).op==Op.add){ found=true; return; }
			}
			if(v.op==Op.pow&&a.view(a.viewChild(u,0)).op==Op.add) found=true;
		}
		visit(t); return found;
	}
	private bool closed(Term t){
		foreach(id;a.viewPostorder(t)){
			budget.spend(); if(a.view(a.at(id)).op==Op.variable) return false;
		}
		return true;
	}
	// Invalidate child caches when inherited facts change during seeding.
	private uint revision(uint ctx){
		uint result;
		while(ctx){
			if(revisions[ctx]>result) result=revisions[ctx];
			ctx=d.contexts[ctx].parent;
		}
		return result;
	}
	private Proof[] known(uint ctx){
		Proof[] result;
		while(ctx){ result~=facts[ctx]; ctx=d.contexts[ctx].parent; }
		return result;
	}
	private uint enter(uint parent,Term guard,bool value){
		budget.spend();
		auto k=ContextKey(parent,guard.id,revision(parent),value,field.expandPowers);
		auto cached=branches.get(k,uint.max);
		if(cached!=uint.max) return cached;
		auto ctx=d.enter(parent,guard,value);
		facts.length=d.contexts.length;
		revisions.length=d.contexts.length;
		// Recursive visits during seeding must share the same assumptions.
		branches.set(k,ctx);
		seed(ctx);
		// A guard that is a truth value assumes nothing. What the facts of
		// the enclosing contexts give has been asked where they were
		// assumed; and where this context is entered for a premise of that
		// question, asking it here again enters the same guard below this
		// one, and so on without end.
		if(a.view(guard).op!=Op.boolLit) resolve(ctx);
		return ctx;
	}
	private void seed(uint ctx){
		auto guard=d.contexts[ctx].guard,value=d.contexts[ctx].value;
		struct Item{ Term term; bool value; uint[] path; }
		Item[] pending=[Item(guard,value)];
		while(pending.length){
			budget.spend(); auto item=pending[$-1]; --pending.length;
			auto p=d.assumption(ctx,item.path,ctx);
			facts[ctx]~=p; remember(truths,key(p.before,ctx),p);
			auto n=a.view(item.term);
			if(n.op==Op.not_) pending~=Item(a.at(n.a),!item.value,item.path~0u);
			else if(n.op==Op.and_&&item.value||n.op==Op.or_&&!item.value)
				pending~=[Item(a.at(n.b),item.value,item.path~1u),Item(a.at(n.a),item.value,item.path~0u)];
		}
		// Normalize strong assumptions and retain their proofs. This matters
		// for a false disjunct, e.g. ¬(x<0) becoming 0≤x.
		auto original=facts[ctx].dup;
		foreach(p;original){
			auto q=go(p.before,ctx,true);
			if(q.after!=p.before) learn(d.transport(p,q,ctx),ctx);
		}
		// Normalization may have memoized terms before learning these equalities.
		revisions[ctx]=++epoch;
	}
	private void learn(Proof p,uint ctx){
		struct Item{ Term term; bool value; uint[] path; }
		Item[] pending=[Item(p.before,true)];
		while(pending.length){
			budget.spend(); auto item=pending[$-1]; --pending.length;
			auto f=item.path.length?d.project(p,item.path,ctx):p;
			auto k=key(f.before,ctx),old=truths.get(k,uint.max);
			if(old==uint.max||!proofs[old].known){ facts[ctx]~=f; remember(truths,k,f); }
			auto n=a.view(item.term);
			if(n.op==Op.not_) pending~=Item(a.at(n.a),!item.value,item.path~0u);
			else if(n.op==Op.and_&&item.value||n.op==Op.or_&&!item.value)
				pending~=[Item(a.at(n.b),item.value,item.path~1u),Item(a.at(n.a),item.value,item.path~0u)];
		}
	}
	private void resolve(uint ctx){
		for(bool changed=true;changed;){
			changed=false;
			foreach(f;known(ctx)){
				budget.spend(); auto n=a.view(f.before);
				if(!f.known||n.op!=Op.or_) continue;
				foreach(law;[Law.bool_or_prune_left,Law.bool_or_prune_right]){
					auto i=instantiate(a,law,[a.at(n.a),a.at(n.b)]); bool found;
					foreach(old;known(ctx)) if(old.known&&old.before==i.result){ found=true; break; }
					if(found) continue;
					Proof p; if(!instanceProof(i,ctx,p)) continue;
					learn(d.transport(f,p,ctx),ctx);
					revisions[ctx]=++epoch; changed=true;
				}
			}
		}
	}
	uint assume(Term[] conditions){
		uint ctx;
		foreach(f;conditions) ctx=d.enter(ctx,f,true);
		facts.length=d.contexts.length;
		revisions.length=d.contexts.length;
		try{ foreach(i;1..ctx+1) seed(i); resolve(ctx); }
		catch(Limit e){ budget.exhausted=true; }
		return ctx;
	}
	private bool instanceProof(Instance i,uint ctx,out Proof result){
		// Reject inadmissible bindings before recursively searching for premises.
		foreach(c;i.conditions){
			budget.spend();
			if(c.literal&&!a.isNumber(c.term)) return false;
			if(c.defined&&!d.domain(i.before,c.term,ctx).found) return false;
		}
		Proof[] premises;
		foreach(c;i.conditions) if(!c.literal&&!c.defined){
			Proof p; if(!prove(c.term,ctx,p)) return false;
			premises~=p;
		}
		if(!rewritesLeft) throw new Limit;
		--rewritesLeft;
		result=d.rule(i,premises,ctx); return true;
	}
	// The terms of a law that its conclusion does not fix are taken from the
	// known facts that match its premises. The remaining premises may ask for
	// the same again, and such a chain need not repeat a goal: from `y≤x` and
	// `x-1≤y`, `1<x` asks for `1<y`, that for `1<x-1`, which is `2<x`, and
	// so on without end. A chain therefore takes a known fact once, and its
	// length is at most the number of known facts.
	//
	// Taking a fact again closes a cycle through the facts. Where the facts
	// are bounds with offsets, a round of the cycle moves the goal by the sum
	// of the offsets, and nothing is lost: if that makes the goal harder,
	// every round asks for more than the one before; if it leaves the goal
	// as it is, the goal repeats, which `prove` excludes; and if it makes
	// the goal easier, the facts of the cycle contradict each other, which
	// shows without a second round, as the negation of one of them follows
	// from the others. Where a bound has a factor, as in `x/2≤y` and `y≤x`,
	// rounds approach what the cycle implies, here `0≤x`, without reaching
	// it; a goal that some number of rounds would bring below another known
	// bound is given up.
	private bool complete(Law law,Term[] bindings,uint ctx,out Proof result,uint nesting=0,uint[] taken=null){
		budget.spend(); if(nesting>=128) return false;
		size_t missing; foreach(b;bindings) if(b.id==uint.max) ++missing;
		if(!missing){
			foreach(f;taken) chained.set(f,true);
			scope(exit) foreach(f;taken) chained.set(f,false);
			return instanceProof(instantiate(a,law,bindings),ctx,result);
		}
		auto available=known(ctx);
		foreach(i;0..conditionCount(law)) foreach(f;available){
			budget.spend(); auto bs=bindings.dup;
			if(!match(a,law,cast(int)i,f.before,bs)) continue;
			size_t rest; foreach(b;bs) if(b.id==uint.max) ++rest;
			if(rest>=missing) continue;
			if(chained.get(f.before.id,false)){ ++passed; continue; }
			if(complete(law,bs,ctx,result,nesting+1,taken~f.before.id)) return true;
		}
		return false;
	}
	private bool attempt(Law law,Term t,uint ctx,out Proof result){
		// Searching for a premise should preserve factored Boolean formulas.
		if((!distributeLogic||premiseDepth)&&(law==Law.bool_and_or||law==Law.bool_or_and)) return false;
		if(!candidate(a,law,t)) return false;
		auto pattern=(cast(ulong)law<<32)|t.id;
		if(failedMatches.get(pattern,false)) return false;
		budget.spend(); Term[] bindings;
		if(!callable(a,law)||!match(a,law,-1,t,bindings)){ failedMatches.set(pattern,true); return false; }
		return complete(law,bindings,ctx,result);
	}
	// `p∨x≠0`: where the second fails `x` is zero, and that may decide the
	// first, `-1≤a∧a≤1∨a≠1`. Such is the condition for a cover by two
	// conjunctions, `-1≤a∧a≤1∨a≠-1∧a≠1`, one conjunct after the other. The
	// other side is simplified there, as the equation is only used so.
	private bool provedAtZero(Term t,uint ctx,out Proof result){
		auto n=a.view(t); if(n.op!=Op.or_) return false;
		bool atZero(Term whole,out Proof p){
			auto v=a.view(whole),first=a.at(v.a); if(a.view(first).op!=Op.nonzero) return false;
			auto q=go(a.at(v.b),enter(ctx,first,false)),truth=a.boolean(true); Proof done;
			if(q.after!=truth||!instanceProof(instantiate(a,Law.bool_or_right_true,[first]),ctx,done)) return false;
			p=d.trans(d.scoped(whole,q,ctx),done,ctx); return true;
		}
		if(atZero(t,result)) return true;
		auto left=a.at(n.a),right=a.at(n.b); Proof swap,p;
		if(a.view(right).op!=Op.nonzero||!instanceProof(instantiate(a,Law.bool_or_swap,[left,right]),ctx,swap)||!atZero(swap.after,p)) return false;
		result=d.trans(swap,p,ctx); return true;
	}
	private bool prove(Term t,uint ctx,out Proof result){
		budget.spend();
		auto k=key(t,ctx);
		if(truths.contains(k)){ result=proofs[truths.get(k,uint.max)]; return true; }
		foreach(f;known(ctx)) if(f.before==t){ result=f; return true; }
		if(t==a.boolean(true)){ result=d.refl(t,ctx); return true; }
		auto failureKey=MemoKey(k,revision(ctx));
		if(failedProofs.get(failureKey,false)) return false;
		auto numeric=field.literal(t,ctx);
		if(numeric.after!=t){
			if(numeric.after!=a.boolean(true)) return false;
			result=numeric; remember(truths,k,result); return true;
		}
		// Goals that grow from one to the next need not come to an end.
		if(proving.get(k,false)||premiseDepth>=128) return false;
		if(falseSomewhere(t,ctx)){ failedProofs.set(failureKey,true); return false; }
		proving.set(k,true); ++premiseDepth;
		scope(exit){ proving.set(k,false); --premiseDepth; }
		auto before=passed;
		// Check a bounded polynomial identity before asking root/guard solvers
		// to reason about its unevaluated factored residual.
		auto goal=a.view(t);
		if(!field.expandPowers&&goal.op==Op.not_&&a.view(a.at(goal.a)).op==Op.nonzero&&field.expandable(t)){
			auto q=expandedEquality(t,ctx);
			if(q.after==a.boolean(true)){ result=q; remember(truths,k,result); return true; }
		}
		foreach(law;inferences(a.view(t))) if(attempt(law,t,ctx,result)){
			remember(truths,k,result); return true;
		}
		if(naturalGrowth(t,ctx,result)||productBound(t,ctx,result)||provedAtZero(t,ctx,result)){ remember(truths,k,result); return true; }
		if(powerBetween(t,ctx,result)&&result.after==a.boolean(true)){ remember(truths,k,result); return true; }
		if(naturalOrder(t,ctx,result)||(knownDiscrete(t,ctx,result)||literalBound(t,ctx,result)||polynomialOrder(t,ctx,result))&&result.after==a.boolean(true)){ remember(truths,k,result); return true; }
		auto p=go(t,ctx,true);
		if(p.after==a.boolean(true)){ result=p; remember(truths,k,result); return true; }
		if(p.after!=t){
			Proof q;
			if(prove(p.after,ctx,q)){ result=d.trans(p,q,ctx); remember(truths,k,result); return true; }
		}
		// Polynomial identities needed by solvers may use a different normal form.
		auto n=a.view(p.after);
		if(!field.expandPowers&&n.op==Op.not_&&a.view(a.at(n.a)).op==Op.nonzero&&field.expandable(p.after)){
			auto q=expandedEquality(p.after,ctx);
			if(q.after==a.boolean(true)){ result=d.trans(p,q,ctx); remember(truths,k,result); return true; }
		}
		// The order that a known bound gives, where the two are not written
		// with the same sides: asked of the goal as it is normalized where
		// that is a comparison still.
		Proof ordered; auto asked=a.view(p.after).op==Op.le||a.view(p.after).op==Op.lt?p.after:t;
		if(knownOrder(asked,ctx,ordered)&&ordered.after==a.boolean(true)){ result=asked==t?ordered:d.trans(p,ordered,ctx); remember(truths,k,result); return true; }
		// A failure that passed over a fact of the chain it is in says nothing
		// about the goal in another place.
		if(passed==before) failedProofs.set(failureKey,true);
		return false;
	}
	// Pure disequalities cannot establish a new zero equation. Avoid a
	// recursive search for one at every factor of a guarded closed form.
	// Equalities (including disjunctions) and order facts retain that search.
	private bool zeroSearchRelevant(uint ctx){
		bool relevant(Term t,bool value){
			auto n=a.view(t);
			if(n.op==Op.boolLit)return false;
			if(n.op==Op.nonzero||n.op==Op.builtin&&(n.value==Builtin.nonzeroN||n.value==Builtin.nonzeroZ||n.value==Builtin.nonzeroQ))return !value;
			if(n.op==Op.not_)return relevant(a.at(n.a),!value);
			if(n.op==Op.and_||n.op==Op.or_)return relevant(a.at(n.a),value)||relevant(a.at(n.b),value);
			return true;
		}
		foreach(f;known(ctx))if(relevant(f.before,f.known))return true;
		return false;
	}
	// A failed expansion must not spend the budget of later rewrites.
	private Proof rootBasis(Term t,uint ctx){
		auto n=a.view(t);
		if(n.sort!=Sort.real_||premiseDepth||(n.op!=Op.add&&n.op!=Op.mul)) return d.refl(t,ctx);
		auto before=budget.remaining,rewrites=rewritesLeft; auto exhausted=budget.exhausted;
		try{
			auto q=radicalTrial(t,ctx);
			if(q.after!=t&&!budget.exhausted) return q;
		}catch(Limit e){}
		budget.remaining=before; rewritesLeft=rewrites; budget.exhausted=exhausted;
		return d.refl(t,ctx);
	}
	// Repack positive radical products inside a sum. For example,
	// sqrt(a)/sqrt(a*b) and sqrt(b)/b have the common root sqrt(1/b).
	// Let the field simplifier cancel factors in each square.
	private Proof radicalTrial(Term t,uint ctx){
		uint fuel=48,roots,inverses;
		bool gather(Term x){
			if(!fuel) return false;
			--fuel;
			auto n=a.view(x);
			if(n.op==Op.mul) return gather(a.at(n.a))&&gather(a.at(n.b));
			if(n.op==Op.inv){ ++inverses; return gather(a.at(n.a)); }
			// Moving another function inside a root (for example exp)
			// can hide a common factor from its own normalization rules.
			if(n.op==Op.builtin&&n.value==Builtin.sqrtR){
				++roots;
				if(a.view(a.at(n.a)).op==Op.inv) ++inverses;
			}else if(n.arity) return false;
			return true;
		}
		uint terms;
		bool scan(Term x){
			if(!fuel) return false;
			auto n=a.view(x);
			if(n.op==Op.add){
				--fuel;
				return scan(a.at(n.a))&&scan(a.at(n.b));
			}
			roots=0;
			if(!gather(x)) return fuel!=0;
			if(roots) ++terms;
			return true;
		}
		if(a.view(t).op==Op.mul){
			// Distribute a reciprocal radical over a sum of radicals only
			// when cancellation makes the entire expression smaller.
			Term sum;
			bool denominator;
			bool match(Term u){
				if(!fuel) return false;
				--fuel;
				auto n=a.view(u);
				if(n.op==Op.mul) return match(a.at(n.a))&&match(a.at(n.b));
				if(n.op==Op.add&&sum==Term.init){ sum=u; return true; }
				if(n.op==Op.inv){
					auto v=a.view(a.at(n.a));
					if(v.op==Op.builtin&&v.value==Builtin.sqrtR){ denominator=true; return true; }
				}
				return a.isNumber(u);
			}
			if(!field.expandPowers&&match(t)&&denominator&&sum!=Term.init&&scan(sum)&&terms>1&&field.expandable(t)){
				auto p=expanded(t,ctx);
				if(a.view(p.after).op==Op.add) p=d.trans(p,radicalTrial(p.after,ctx),ctx);
				if(writtenSize(p.after)<writtenSize(t)) return p;
			}
			return d.refl(t,ctx);
		}
		if(!scan(t)||!terms||!inverses) return d.refl(t,ctx);
		Proof principal(Term x,bool scaled=false){
			auto n=a.view(x);
			auto q=d.refl(x,ctx);
			// A lone reciprocal root has no other radical to collect.
			// Keep the divisor visible to the field and integral rules.
			if(terms==1&&n.op==Op.inv){
				auto u=a.view(a.at(n.a));
				if(u.op==Op.builtin&&u.value==Builtin.sqrtR) return q;
			}
			if(n.op==Op.mul||n.op==Op.inv){
				Proof p;
				if(!instanceProof(instantiate(a,Law.real_principal_root,[x]),ctx,p)) return q;
				auto square=go(a.viewChild(p.after,0),ctx,true);
				auto lowered=d.trans(p,d.congr(p.after,[square],ctx),ctx);
				q=d.trans(lowered,go(lowered.after,ctx,true),ctx);
			}
			if(terms>1) return a.viewPostorder(q.after).length<=a.viewPostorder(x).length?q:d.refl(x,ctx);
			// A lone radical can still simplify by cancellation. Keep a
			// bare root together, but expose the denominator in c/sqrt(x)
			// so that the field pass can combine the coefficient.
			auto v=a.view(q.after);
			if(v.op!=Op.builtin||v.value!=Builtin.sqrtR||a.view(a.at(v.a)).op!=Op.inv) return d.refl(x,ctx);
			if(!scaled) return q;
			auto base=a.viewChild(a.at(v.a),0);
			return d.trans(q,d.rule(instantiate(a,Law.real_sqrt_inverse,[base]),[],ctx),ctx);
		}
		// Keep rational coefficients outside, including their signs.
		Proof pack(Term x){
			auto n=a.view(x);
			if(n.op==Op.add) return d.congr(x,[pack(a.at(n.a)),pack(a.at(n.b))],ctx);
			roots=0; inverses=0; fuel=48;
			if(!gather(x)||!roots||!inverses) return d.refl(x,ctx);
			if(n.op!=Op.mul) return principal(x);
			auto ops=a.multisetTerms(a.multiset(x,Op.mul));
			foreach(i,e;ops) if(e.count==1&&a.isNumber(e.term)){
				auto rest=a.region(Op.mul,Sort.real_,ops[0..i]~ops[i+1..$]);
				auto p=principal(rest,true);
				if(p.after==rest) return d.refl(x,ctx);
				auto grouped=a.mul(e.term,rest,true);
				return d.trans(d.ac(x,grouped,Op.mul,ctx),d.congr(grouped,[d.refl(e.term,ctx),p],ctx),ctx);
			}
			return principal(x);
		}
		// Commit a shared basis only if it actually collects like terms.
		// For one radical, prefer the canonical form on a size tie.
		auto packed=pack(t);
		if(packed.after!=t){
			auto joined=field.run(packed.after,ctx);
			if(terms>1&&summands(joined.after)>=summands(t)) return d.refl(t,ctx);
			auto size=writtenSize(joined.after),old=writtenSize(t);
			if(size<old||(terms==1&&size==old)) return d.trans(packed,joined,ctx);
		}
		return d.refl(t,ctx);
	}
	// Give a sum one error-function basis where two different forms
	// share a phase. Keep an isolated erfc intact: expanding every upper
	// tail to 1-erf(x) lengthens results and obscures positivity.
	private Proof errorBasis(Term t,uint ctx){
		auto root=a.view(t);
		if(root.op!=Op.add||root.sort!=Sort.real_) return d.refl(t,ctx);
		struct Entry { Term term,phase; }
		Entry[] entries;
		uint fuel=80;
		bool gather(Term x){
			if(!fuel) return false;
			--fuel;
			auto n=a.view(x);
			if(n.op==Op.add||n.op==Op.mul) return gather(a.at(n.a))&&gather(a.at(n.b));
			if(n.op==Op.builtin&&(n.value==Builtin.erfR||n.value==Builtin.erfcR)){
				auto u=a.at(n.a),v=a.view(u);
				if(a.isNumber(u)&&a.number(u).re<Rational(0)) u=a.real_(-a.number(u).re);
				else if(v.op==Op.mul){
					if(a.at(v.a)==a.real_(-1)) u=a.at(v.b);
					else if(a.at(v.b)==a.real_(-1)) u=a.at(v.a);
				}
				entries~=Entry(x,u);
			}
			return true;
		}
		if(!gather(t)||entries.length<2) return d.refl(t,ctx);
		Term[uint] rewrite;
		foreach(i,x;entries) foreach(y;entries[0..i]){
			if(x.term==y.term||x.phase!=y.phase) continue;
			rewrite[x.term.id]=x.phase;
			rewrite[y.term.id]=x.phase;
		}
		if(!rewrite.length) return d.refl(t,ctx);
		Proof convert(Term x){
			auto n=a.view(x);
			if(n.op==Op.add||n.op==Op.mul) return d.congr(x,[convert(a.at(n.a)),convert(a.at(n.b))],ctx);
			if(auto phase=x.id in rewrite) return d.errorBasis(x,*phase,ctx);
			return d.refl(x,ctx);
		}
		return convert(t);
	}
	private Proof pairs(Term t,uint ctx){
		auto n=a.view(t);
		if((n.op!=Op.add&&n.op!=Op.mul)||(n.sort!=Sort.real_&&n.sort!=Sort.complex)) return d.refl(t,ctx);
		auto laws=pairRewrites(n.op); if(!laws.length) return d.refl(t,ctx);
		auto operands=d.regions.terms(t,n.op,budget);
		Term[] leaves; foreach(e;operands) leaves~=e.term;
		Term join(Term x,Term y){ return n.op==Op.add?a.add(x,y):a.mul(x,y); }
		Table!(uint,uint) buckets; uint[][] groups;
		uint[] all;
		foreach(i,leaf;leaves){
			auto h=head(a.view(leaf)),b=buckets.get(h,uint.max);
			if(b==uint.max){ b=cast(uint)groups.length; buckets.set(h,b); groups.length=groups.length+1; }
			groups[b]~=cast(uint)i; all~=cast(uint)i;
		}
		uint[] bucket(uint head){
			if(head==uint.max) return all;
			auto b=buckets.get(head,uint.max); return b==uint.max?null:groups[b];
		}
		foreach(rule;laws){
			auto lefts=bucket(rule.left),rights=bucket(rule.right);
			if(!lefts.length||!rights.length) continue;
			Table!(uint,uint) keys; uint[] next=new uint[leaves.length];
			foreach_reverse(j;rights){
				budget.spend(); uint key;
				if(!pairKey(a,rule.law,true,leaves[j],key)) continue;
				next[j]=keys.get(key,uint.max); keys.set(key,j);
			}
			foreach(i;lefts){
				budget.spend(); uint key;
				if(!pairKey(a,rule.law,false,leaves[i],key)) continue;
				for(auto j=keys.get(key,uint.max);j!=uint.max;j=next[j]){
					budget.spend(); if(i==j&&operands[i].count<2) continue;
					auto pair=join(leaves[i],leaves[j]);
					Proof q; if(!attempt(rule.law,pair,ctx,q)||q.after==pair) continue;
					Operand[] rest;
					foreach(k,e;operands){ e.count-=(k==i)+(k==j); if(e.count) rest~=e; }
					if(!rest.length) return d.trans(d.ac(t,pair,n.op,ctx),q,ctx);
					auto r=a.region(n.op,n.sort,rest);
					auto grouped=join(pair,r);
					return d.trans(d.ac(t,grouped,n.op,ctx),d.congr(grouped,[q,d.refl(r,ctx)],ctx),ctx);
				}
			}
		}
		return d.refl(t,ctx);
	}
	private bool orderedSubstitution(Term target,Term value){
		if(value==target) return false;
		foreach(id;a.viewPostorder(value)){
			budget.spend();
			if(a.view(a.at(id)).op==Op.variable&&compare(a,a.at(id),target)<=0) return false;
		}
		return true;
	}
	// Whether a term is zero with one of its terms replaced by a value: in
	// arithmetic modulo a prime, with a number for each variable and for each
	// other operation at the numbers of its operands. That it is not tells that
	// the value does not follow from the term being zero. Where another operation
	// reads the replaced term, it is not known.
	private bool vanishes(Term t,Term from,Term to){
		enum ulong p=2147483647; Table!(uint,ulong) seen; bool unknown; uint fuel=1<<14;
		static ulong mixed(ulong x){ x=(x^(x>>30))*0xbf58476d1ce4e5b9UL; x=(x^(x>>27))*0x94d049bb133111ebUL; return (x^(x>>31))%p; }
		static ulong power(ulong x,ulong k){ ulong r=1; for(;k;k>>=1){ if(k&1) r=r*x%p; x=x*x%p; } return r; }
		ulong value(Term x) @safe{
			if(unknown) return 0; if(x==from) x=to; auto old=seen.get(x.id,ulong.max); if(old!=ulong.max) return old;
			if(!fuel){ unknown=true; return 0; } --fuel; auto n=a.view(x); ulong r;
			ulong child(uint i){ return value(a.viewChild(x,i)); }
			if(a.isNumber(x)&&a.number(x).im.zero){
				static ulong whole(BigInt v){ auto k=(v%BigInt(cast(long)p)).toLong(); return k<0?k+p:k; }
				auto q=a.number(x).re; r=whole(q.numerator)*power(whole(q.denominator),p-2)%p;
			}else{
				auto f=n.op==Op.builtin?cast(Builtin)n.value:Builtin.pi;
				if(n.op==Op.add||n.op==Op.builtin&&(f==Builtin.addN||f==Builtin.addZ||f==Builtin.addQ)) r=(child(0)+child(1))%p;
				else if(n.op==Op.mul||n.op==Op.builtin&&(f==Builtin.mulN||f==Builtin.mulZ||f==Builtin.mulQ)) r=child(0)*child(1)%p;
				else if(n.op==Op.pow&&n.value>=0) r=power(child(0),n.value);
				else if(n.op==Op.inv||n.op==Op.builtin&&f==Builtin.invQ) r=power(child(0),p-2);
				else if(n.op==Op.conj||n.op==Op.builtin&&f>=Builtin.castNZ&&f<=Builtin.castRC) r=child(0);
				else{
					foreach(id;a.viewPostorder(x)) unknown|=id==from.id;
					r=mixed(((cast(ulong)n.op<<40)^(cast(ulong)n.value<<8)^n.arity)+0x9e3779b97f4a7c15UL); if(!n.arity) r=mixed(r^(cast(ulong)x.id<<20)); foreach(i;0..n.arity) r=mixed(r*31+child(i)+1);
				}
			}
			seen.set(x.id,r); return r;
		}
		return value(t)==0||unknown;
	}
	private bool discreteSubstitute(Term t,uint ctx,out Proof result){
		auto s=a.sort(t);
		struct Candidate{ Term value; size_t variables; } Term equation;
		Candidate[] candidates; Table!(uint,bool) seen;
		void add(Term value){
			if(!promotes(a.sort(value),s)) return;
			value=a.castTo(value,s);
			if(value==t||seen.get(value.id,false)) return;
			seen.set(value.id,true); size_t count;
			foreach(id;a.viewPostorder(value)){
				budget.spend(); if(id==t.id) return;
				if(a.view(a.at(id)).op==Op.variable) ++count;
			}
			// Not a value that the term is in, and one that makes the equation hold.
			if(!(a.isNumber(value)&&a.number(value).zero)&&!vanishes(equation,t,value)) return;
			candidates~=Candidate(value,count);
		}
		foreach(f;known(ctx)){
			budget.spend(); auto n=a.view(f.before);
			if(!f.known||n.op!=Op.not_) continue;
			n=a.view(a.at(n.a));
			if(n.op!=Op.builtin||(n.value!=Builtin.nonzeroN&&n.value!=Builtin.nonzeroZ&&n.value!=Builtin.nonzeroQ)) continue;
			equation=a.at(n.a); bool here; foreach(id;a.viewPostorder(equation)) here|=embeddings.source(a.at(id))==t;
			if(!here) continue;
			add(a.number(Number(0),s));
			foreach(id;a.viewPostorder(equation)){
				budget.spend(); auto v=embeddings.source(a.at(id));
				if(!numeric(a.sort(v))) continue;
				add(v);
				if(a.isNumber(v)){
					auto value=-a.number(v);
					if(!value.im.zero||s!=Sort.rational&&!value.re.integral||s==Sort.natural&&value.re<Rational(0)) continue;
					add(a.number(value,s));
				}else if(s!=Sort.natural&&promotes(a.sort(v),s)) add(a.neg(a.castTo(v,s)));
			}
		}
		sort!((x,y)=>x.variables!=y.variables?x.variables<y.variables:compare(a,x.value,y.value)<0)(candidates);
		auto law=s==Sort.natural?Law.natural_substitute:s==Sort.integer?Law.integer_substitute:Law.rational_substitute;
		foreach(c;candidates){
			auto changed=go(c.value,ctx);
			if(!orderedSubstitution(t,changed.after)) continue;
			Proof p; if(!instanceProof(instantiate(a,law,[t,c.value]),ctx,p)) continue;
			result=d.trans(p,changed,ctx); return true;
		}
		return false;
	}
	private bool substitute(Term t,uint ctx,out Proof result){
		auto n=a.view(t);
		if(n.op==Op.builtin&&!n.arity) return false;
		if((n.op==Op.variable||n.op==Op.builtin)&&(n.sort==Sort.natural||n.sort==Sort.integer||n.sort==Sort.rational))
			return discreteSubstitute(t,ctx,result);
		if((n.op!=Op.variable&&n.op!=Op.builtin&&n.op!=Op.abs&&n.op!=Op.conj)||(n.sort!=Sort.real_&&n.sort!=Sort.complex)) return false;
		struct Candidate{ Term coefficient,remainder,value; size_t variables; }
		Candidate[] candidates;
		foreach(f;known(ctx)){
			auto q=a.view(f.before);
			if(!f.known||q.op!=Op.not_) continue;
			q=a.view(a.at(q.a)); if(q.op!=Op.nonzero||a.sort(a.at(q.a))!=n.sort) continue;
			Term coefficient,remainder;
			if(!field.affine(a.at(q.a),t,coefficient,remainder)) continue;
			auto value=a.div(a.neg(remainder),coefficient); size_t count;
			foreach(id;a.viewPostorder(value)) if(a.view(a.at(id)).op==Op.variable) ++count;
			candidates~=Candidate(coefficient,remainder,value,count);
		}
		sort!((x,y)=>x.variables!=y.variables?x.variables<y.variables:compare(a,x.value,y.value)<0)(candidates);
		foreach(c;candidates){
			auto changed=go(c.value,ctx); bool ordered=changed.after!=t;
			foreach(id;a.viewPostorder(changed.after)){
				auto v=a.at(id);
				if(a.view(v).op==Op.variable&&compare(a,v,t)<=0){ ordered=false; break; }
			}
			if(!ordered) continue;
			auto law=n.sort==Sort.real_?Law.real_solve_affine:Law.complex_solve_affine;
			Proof p; if(!instanceProof(instantiate(a,law,[t,c.coefficient,c.remainder]),ctx,p)) continue;
			result=d.trans(p,changed,ctx); return true;
		}
		return false;
	}
	// A strict comparison and the equation of its two sides are joined by
	// the rules where they are neighbours in a disjunction: `l<r∨l=r` is
	// `l≤r`. Where other disjuncts stand between the two, the first of them
	// moves past those to its partner: `p∨(q∨r)` is `q∨(p∨r)` where `q` is
	// defined, and what follows `q` is read under its negation, as ever. So
	// the two join at the place of the second. Nothing moves where no
	// partner follows, or where a disjunct between them may be missing.
	private bool joinAcross(Term t,uint ctx,out Proof result){
		auto n=a.view(t);
		if(n.op!=Op.or_||a.view(a.at(n.b)).op!=Op.or_) return false;
		bool point(Term x){
			auto v=a.view(x);
			if(v.op!=Op.not_) return false;
			v=a.view(a.at(v.a));
			return v.op==Op.nonzero&&a.sort(a.at(v.a))==Sort.real_;
		}
		bool strict(Term x){ auto v=a.view(x); return v.op==Op.lt&&a.sort(a.at(v.a))==Sort.real_; }
		auto first=a.at(n.a),between=a.viewChild(a.at(n.b),0),tail=a.viewChild(a.at(n.b),1);
		bool equation=point(first);
		if(!equation&&!strict(first)) return false;
		bool partner;
		for(auto s=tail;!partner;){
			budget.spend(); auto v=a.view(s);
			auto x=v.op==Op.or_?a.at(v.a):s;
			partner=equation?strict(x):point(x);
			if(v.op!=Op.or_) break;
			s=a.at(v.b);
		}
		if(!partner) return false;
		Proof rotated;
		if(!instanceProof(instantiate(a,Law.bool_or_rotate,[first,between,tail]),ctx,rotated)) return false;
		auto inner=a.viewChild(rotated.after,1);
		auto c=enter(ctx,between,false);
		static immutable Law[8] joins=[Law.real_interval_join,Law.real_interval_join_opposite,Law.real_interval_join_more,
			Law.real_interval_join_opposite_more,Law.real_interval_point_join,Law.real_interval_point_join_opposite,
			Law.real_interval_point_join_more,Law.real_interval_point_join_opposite_more];
		Proof joined; bool found;
		foreach(law;joins) if(attempt(law,inner,c,joined)&&joined.after!=inner){ found=true; break; }
		if(!found&&!joinAcross(inner,c,joined)) return false;
		result=d.trans(rotated,d.scoped(rotated.after,joined,ctx),ctx); return true;
	}
	private bool strictBound(Term t,uint ctx,out Proof result){
		auto n=a.view(t);
		if(n.op!=Op.le||!ctx) return false;
		bool excluded;
		foreach(f;known(ctx)) if(f.known&&a.view(f.before).op==Op.nonzero){ excluded=true; break; }
		if(!excluded) return false;
		auto i=instantiate(a,Law.real_le_strict,[a.at(n.a),a.at(n.b)]);
		// Tighten only from an established exclusion, avoiding cyclic sign search.
		auto p=go(i.conditions[0].term,0,true);
		foreach(f;known(ctx)) if(f.known&&f.before==p.after){
			if(!rewritesLeft) throw new Limit;
			--rewritesLeft; result=d.rule(i,[d.trans(p,f,ctx)],ctx); return true;
		}
		// The exclusion may be known the other way round, `y≠x` for `x≤y`.
		Proof q;
		if(!knownDistinct(p.after,ctx,q)) return false;
		if(!rewritesLeft) throw new Limit;
		--rewritesLeft; result=d.rule(i,[d.trans(p,q,ctx)],ctx); return true;
	}
	// Two terms are distinct where they are known to be distinct the other
	// way round: `x≠y` holds where `y≠x` is known, and where `y-x≠0` is.
	// What is compared is the difference of the two sides as a polynomial,
	// which the known exclusion has with the other sign. Like the tightening
	// of a bound, only from an established fact, without a search. Where one
	// of the two is known to be less than the other, their difference has a
	// sign by the order that a known bound gives, below.
	private bool knownDistinct(Term t,uint ctx,out Proof result){
		auto n=a.view(t);
		if(n.op!=Op.nonzero||!ctx||a.sort(a.at(n.a))!=Sort.real_) return false;
		auto difference=a.at(n.a); Term negative;
		foreach(f;known(ctx)){
			if(!f.known||f.after!=a.boolean(true)) continue;
			auto m=a.view(f.before);
			if(m.op!=Op.nonzero||a.sort(a.at(m.a))!=Sort.real_) continue;
			budget.spend();
			if(negative==Term.init) negative=go(a.neg(difference),0,true).after;
			if(a.at(m.a)!=negative) continue;
			auto i=instantiate(a,Law.real_distinct_reverse,[a.at(m.a),difference]);
			if(i.before!=t||i.conditions[0].term!=f.before) continue;
			bool missing;
			foreach(c;i.conditions) if(c.defined&&!d.domain(i.before,c.term,ctx).found) missing=true;
			if(missing) continue;
			auto equal=go(i.conditions[1].term,0,true);
			if(equal.after!=a.boolean(true)) continue;
			if(!rewritesLeft) throw new Limit;
			--rewritesLeft; result=d.rule(i,[f,equal],ctx); return true;
		}
		return false;
	}
	// Two terms are in the order that a known bound gives, also where the
	// bound is not written with the same two sides: `0≤x-a` holds where
	// `a≤x` is known and `x-a<0` fails there, `0≤2·x-a` holds where `a/2≤x`
	// is known, and where `a<x` is known the strict comparison holds and
	// the opposite one fails. What is compared is the difference of the two
	// sides as a polynomial: that of the comparison is a multiple of that of
	// the known bound by a number, which is positive or negative. Like the
	// terms that a known fact shows to be distinct, only from an established
	// fact, without a search.
	//
	// The difference of a comparison is kept as a number times a polynomial
	// whose first monomial has the coefficient one, read off the two sides
	// once for each comparison without building a term. Two comparisons are
	// related so exactly where they have the same such polynomial, which is
	// the only thing that is looked at for a known bound that does not
	// decide the comparison.
	private struct Difference{ Number content; uint key=uint.max; }
	private Difference[] differences;
	private Table!(uint,uint) differenceOf;
	private uint[string] differenceKeys;
	private Difference difference(Term t){
		auto known=differenceOf.get(t.id,uint.max);
		if(known!=uint.max) return differences[known];
		auto n=a.view(t); Difference result; string key;
		if(field.differenceKey(a.at(n.a),a.at(n.b),result.content,key)&&result.content.im.zero){
			if(auto slot=key in differenceKeys) result.key=*slot;
			else{ result.key=cast(uint)differenceKeys.length; differenceKeys[key]=result.key; }
		}else result=Difference.init;
		differenceOf.set(t.id,cast(uint)differences.length); differences~=result;
		return result;
	}
	private bool knownOrder(Term t,uint ctx,out Proof result){
		auto n=a.view(t);
		if(n.op!=Op.le&&n.op!=Op.lt||!ctx||a.sort(a.at(n.a))!=Sort.real_) return false;
		bool strict=n.op==Op.lt,found; Difference own;
		foreach(f;known(ctx)){
			if(!f.known||f.after!=a.boolean(true)||f.before==t) continue;
			auto m=a.view(f.before);
			if(m.op!=Op.le&&m.op!=Op.lt||a.sort(a.at(m.a))!=Sort.real_) continue;
			if(!found){ budget.spend(); own=difference(t); found=true; if(own.key==uint.max) return false; }
			auto other=difference(f.before);
			if(other.key!=own.key) continue;
			// With a positive factor the comparison holds, a strict one where
			// the known one is strict; with a negative factor it fails, a weak
			// one where the known one is strict.
			auto factor=budget.calc!"/"(own.content,other.content);
			bool sharp=m.op==Op.lt,same=Rational(0)<factor.re; Law law;
			if(same){
				if(strict&&!sharp) continue;
				law=strict?Law.real_lt_from_lt:sharp?Law.real_le_from_lt:Law.real_le_from_le;
			}else{
				if(!strict&&!sharp) continue;
				law=!strict?Law.real_not_le_from_lt:sharp?Law.real_not_lt_from_lt:Law.real_not_lt_from_le;
			}
			auto scale=a.number(Number(same?factor.re:Rational(0)-factor.re),Sort.real_);
			auto i=instantiate(a,law,[a.at(m.a),a.at(m.b),a.at(n.a),a.at(n.b),scale]);
			if(i.before!=t||i.conditions[0].term!=f.before) continue;
			bool missing;
			foreach(c;i.conditions) if(c.defined&&!d.domain(i.before,c.term,ctx).found) missing=true;
			if(missing) continue;
			auto equal=go(i.conditions[1].term,0,true),positive=go(i.conditions[2].term,0,true);
			if(equal.after!=a.boolean(true)||positive.after!=a.boolean(true)) continue;
			if(!rewritesLeft) throw new Limit;
			--rewritesLeft; result=d.rule(i,[f,equal,positive],ctx); return true;
		}
		return false;
	}
	// A comparison of naturals, integers or rationals, or a test whether two of
	// them differ, that one known fact decides: a strict order the weak one, the
	// reverse one and that they differ, and an equality the weak order.
	private bool knownDiscrete(Term t,uint ctx,out Proof result){
		auto n=a.view(t); if(!ctx||n.op!=Op.builtin) return false;
		// Whether d is x-y as it is written, with naturals embedded.
		bool difference(Term d,Term x,Term y){
			auto m=a.view(d); if(m.op!=Op.builtin||m.value!=Builtin.addZ&&m.value!=Builtin.addQ) return false;
			bool natural=a.sort(x)==Sort.natural;
			bool same(Term u,Term v){
				if(!natural) return u==v; auto c=a.view(u); return c.op==Op.builtin&&c.value==Builtin.castNZ&&a.at(c.a)==v;
			}
			foreach(turned;[false,true]){
				auto first=a.at(turned?m.b:m.a),second=a.view(a.at(turned?m.a:m.b));
				if(second.op==Op.builtin&&(second.value==Builtin.mulZ||second.value==Builtin.mulQ)&&a.isNumber(a.at(second.a))&&
					a.number(a.at(second.a)).re==Rational(-1)&&same(first,x)&&same(a.at(second.b),y)) return true;
			}
			return false;
		}
		bool weak=n.value==Builtin.leN||n.value==Builtin.leZ||n.value==Builtin.leQ,strict=n.value==Builtin.ltN||n.value==Builtin.ltZ||n.value==Builtin.ltQ;
		if(!weak&&!strict&&n.value!=Builtin.nonzeroZ&&n.value!=Builtin.nonzeroQ) return false;
		Law of(Sort s,Law natural,Law integer,Law rational){ return s==Sort.natural?natural:s==Sort.integer?integer:rational; }
		foreach(f;known(ctx)){
			if(!f.known||f.after!=a.boolean(true)) continue;
			budget.spend(); auto m=a.view(f.before); Term x,y; Law law; bool found;
			if(m.op==Op.builtin&&(m.value==Builtin.ltN||m.value==Builtin.ltZ||m.value==Builtin.ltQ)){
				auto u=a.at(m.a),v=a.at(m.b),s=a.sort(u);
				if(weak){ x=a.at(n.a); y=a.at(n.b); found=x==u&&y==v; law=of(s,Law.natural_weak_order,Law.integer_weak_order,Law.rational_weak_order); }
				else if(strict){ x=a.at(n.a); y=a.at(n.b); found=x==v&&y==u; law=of(s,Law.natural_order_asymmetric,Law.integer_order_asymmetric,Law.rational_order_asymmetric); }
				else if(difference(a.at(n.a),u,v)){ x=u; y=v; found=true; law=of(s,Law.natural_order_apart,Law.integer_order_apart,Law.rational_order_apart); }
				else if(difference(a.at(n.a),v,u)){ x=v; y=u; found=true; law=of(s,Law.natural_order_apart_reversed,Law.integer_order_apart_reversed,Law.rational_order_apart_reversed); }
			}else if(weak&&m.op==Op.not_){
				auto z=a.view(a.at(m.a)); if(z.op!=Op.builtin||z.value!=Builtin.nonzeroZ&&z.value!=Builtin.nonzeroQ) continue;
				x=a.at(n.a); y=a.at(n.b); auto s=a.sort(x);
				if(difference(a.at(z.a),x,y)){ found=true; law=of(s,Law.natural_equal_order,Law.integer_equal_order,Law.rational_equal_order); }
				else if(difference(a.at(z.a),y,x)){ found=true; law=of(s,Law.natural_equal_order_reversed,Law.integer_equal_order_reversed,Law.rational_equal_order_reversed); }
			}
			if(!found) continue;
			auto i=instantiate(a,law,[x,y]);
			if(i.before==t){ if(instanceProof(i,ctx,result)) return true; continue; }
			// The difference with its summands in the other order.
			if(a.canonical(i.before)==t&&instanceProof(i,ctx,result)){ result=d.trans(d.canonical(i.before,ctx,true),result,ctx); return true; }
		}
		return false;
	}
	// A law with its premises read by the simplifier, its work given back where
	// one does not hold. Also with the embeddings spread, as of 2^n in ℝ.
	// With `plain`, those that hold by algebra alone are read without the facts
	// first, whose terms are long where they are the states of a loop.
	private bool premised(Law law,Term[] bindings,uint ctx,out Proof q,bool plain=false){
		auto i=instantiate(a,law,bindings);
		foreach(c;i.conditions) if(c.defined&&!d.domain(i.before,c.term,ctx).found) return false;
		auto before=budget.remaining,rewrites=rewritesLeft; auto exhausted=budget.exhausted;
		Proof[] premises; bool holds=true;
		foreach(c;i.conditions) if(!c.defined&&!c.literal){
			auto one=plain?algebraic(c.term,ctx):go(c.term,ctx);
			if(plain&&one.after!=a.boolean(true)) one=go(c.term,ctx);
			if(one.after!=a.boolean(true)){ auto wide=embeddings.expand(c.term,ctx); if(wide.after!=c.term) one=d.trans(wide,go(wide.after,ctx),ctx); }
			premises~=one; if(one.after!=a.boolean(true)){ holds=false; break; }
		}
		if(!holds||budget.exhausted&&!exhausted){ budget.remaining=before; rewritesLeft=rewrites; budget.exhausted=exhausted; return false; }
		q=d.rule(i,premises,ctx); return true;
	}
	// An equation read without the facts of the context, also with its
	// embeddings spread; another term as it is.
	private Proof algebraic(Term t,uint ctx){
		auto n=a.view(t); if(n.op==Op.not_) n=a.view(a.at(n.a)); if(n.op!=Op.nonzero) return d.refl(t,ctx);
		auto one=go(t,ctx,true); if(one.after==a.boolean(true)) return one;
		auto wide=embeddings.expand(t,ctx); return wide.after==t?one:d.trans(wide,go(wide.after,ctx,true),ctx);
	}
	// Two terms of a sum under tests that rule each other out and that are one
	// test together, as n≤4 and n=5 or 5≤n, are one term under that test: where
	// they are the same, or where the second test holds at one point only, at
	// which the first has the value of the second.
	private bool joinable(Term t,uint ctx,out Proof result){
		auto n=a.view(t),s=n.sort; if(!numeric(s)) return false;
		auto real_=n.op==Op.add; if(!real_&&(n.op!=Op.builtin||n.value!=Builtin.addN&&n.value!=Builtin.addZ&&n.value!=Builtin.addQ)) return false;
		auto operands=real_?d.regions.terms(t,Op.add,budget):[Operand(a.at(n.a),1),Operand(a.at(n.b),1)]; if(operands.length<2||operands.length>8) return false;
		Law of(Law[5] laws){ return laws[s==Sort.real_?0:s==Sort.complex?1:s==Sort.natural?2:s==Sort.integer?3:4]; }
		// A test by an order or an equation, and a variable of it.
		bool equation(Term p){
			auto v=a.view(p); if(v.op!=Op.not_) return false; v=a.view(a.at(v.a));
			return v.op==Op.nonzero||v.op==Op.builtin&&(v.value==Builtin.nonzeroN||v.value==Builtin.nonzeroZ||v.value==Builtin.nonzeroQ);
		}
		bool ordered(Term p){
			auto v=a.view(p); return v.op==Op.le||v.op==Op.lt||v.op==Op.builtin&&(v.value==Builtin.leN||v.value==Builtin.ltN||v.value==Builtin.leZ||v.value==Builtin.ltZ||v.value==Builtin.leQ||v.value==Builtin.ltQ)||
				v.op==Op.nonzero||v.op==Op.builtin&&(v.value==Builtin.nonzeroN||v.value==Builtin.nonzeroZ||v.value==Builtin.nonzeroQ);
		}
		bool shared_(Term p,Term q){
			Table!(uint,bool) read_; foreach(id;a.viewPostorder(p)){ budget.spend(); if(a.view(a.at(id)).op==Op.variable) read_.set(id,true); }
			foreach(id;a.viewPostorder(q)){ budget.spend(); if(read_.get(id,false)) return true; }
			return false;
		}
		foreach(i,u;operands) foreach(j,v;operands){
			if(i==j||u.count!=1||v.count!=1) continue;
			auto l=a.view(u.term),r=a.view(v.term); if(l.op!=Op.mask||r.op!=Op.mask) continue;
			auto p=a.at(l.a),q=a.at(r.a),x=a.at(l.b),y=a.at(r.b); bool same=x==y;
			if(same&&j<i||!ordered(p)&&!equation(p)||!equation(q)&&(!same||!ordered(q))||!shared_(p,q)) continue;
			// One test together.
			auto before=budget.remaining,rewrites=rewritesLeft; auto either=go(a.or_(p,q),ctx).after;
			if(a.view(either).op!=Op.boolLit&&!ordered(either)&&!equation(either)){ budget.remaining=before; rewritesLeft=rewrites; continue; }
			Proof one; bool found;
			if(same) found=premised(of([Law.real_mask_disjoint,Law.complex_mask_disjoint,Law.natural_mask_disjoint,Law.integer_mask_disjoint,Law.rational_mask_disjoint]),[p,q,x],ctx,one);
			else found=premised(real_||i<j?of([Law.real_mask_extended,Law.complex_mask_extended,Law.natural_mask_extended,Law.integer_mask_extended,Law.rational_mask_extended]):
				of([Law.init,Law.init,Law.natural_mask_extended_reversed,Law.integer_mask_extended_reversed,Law.rational_mask_extended_reversed]),[p,q,x,y],ctx,one);
			if(!found){ budget.remaining=before; rewritesLeft=rewrites; continue; }
			if(!real_){ result=one; return true; }
			Operand[] rest; foreach(k,e;operands) if(k!=i&&k!=j) rest~=e;
			if(!rest.length){ result=d.trans(d.ac(t,one.before,Op.add,ctx),one,ctx); return true; }
			auto region=a.region(Op.add,s,rest),grouped=a.add(one.before,region);
			result=d.trans(d.ac(t,grouped,Op.add,ctx),d.congr(grouped,[one,d.refl(region,ctx)],ctx),ctx); return true;
		}
		return false;
	}
	// What an order, or an equation, of naturals and integers says of a linear
	// form of the terms in it that are no sums: that it is not negative.
	private struct Linear{ long number; uint[] atoms; long[] counts; }
	private struct Sign{ Linear form; Law law; uint[] args; bool holds; }
	private bool addLinear(Term t,long factor,ref Linear r){
		budget.spend(); enum limit=1L<<30; auto n=a.view(t);
		if(factor>limit||factor<-limit||r.atoms.length>16) return false;
		if(a.isNumber(t)){
			auto v=a.number(t); if(!v.im.zero||!v.re.small) return false;
			auto c=v.re.integer; if(c>limit||c<-limit) return false;
			r.number+=factor*c; return r.number<limit*limit&&r.number>-limit*limit;
		}
		if(n.op==Op.builtin) switch(cast(Builtin)n.value){
			case Builtin.castNZ,Builtin.castZQ,Builtin.castQR:return addLinear(a.at(n.a),factor,r);
			case Builtin.addN,Builtin.addZ,Builtin.addQ:return addLinear(a.at(n.a),factor,r)&&addLinear(a.at(n.b),factor,r);
			case Builtin.mulN,Builtin.mulZ,Builtin.mulQ:
				foreach(turned;[false,true]){
					auto c=a.at(turned?n.b:n.a); if(!a.isNumber(c)||!a.number(c).re.small) continue;
					auto m=a.number(c).re.integer; return m<=limit&&m>=-limit&&(factor==0||(m<0?-m:m)<=limit/(factor<0?-factor:factor))&&addLinear(a.at(turned?n.a:n.b),factor*m,r);
				}
				break;
			default:break;
		}
		if(n.op==Op.add&&n.sort==Sort.real_){
			foreach(e;d.regions.terms(t,Op.add,budget)) if(e.count>limit||!addLinear(e.term,factor*cast(long)e.count,r)) return false;
			return true;
		}
		if(n.op==Op.mul&&n.sort==Sort.real_&&n.arity==2&&a.isNumber(a.at(n.a))&&a.number(a.at(n.a)).re.small){
			auto m=a.number(a.at(n.a)).re.integer; return m<=limit&&m>=-limit&&(m<0?-m:m)<=limit/(factor<0?-factor:factor==0?1:factor)&&addLinear(a.at(n.b),factor*m,r);
		}
		foreach(i,x;r.atoms) if(x==t.id){ r.counts[i]+=factor; return true; }
		r.atoms~=t.id; r.counts~=factor; return true;
	}
	// A linear form's terms of one sign as a sum of these.
	private Term signedSide(const Linear form,long sign,Sort s){
		Term r; bool any;
		foreach(i,y;form.atoms) if(form.counts[i]*sign>0){
			auto c=form.counts[i]*sign,x=a.castTo(a.at(y),s),term=c==1?x:a.mul(a.number(Number(c),s),x); r=any?a.add(r,term):term; any=true;
		}
		if(form.number*sign>0||!any){ auto c=a.number(Number(form.number*sign>0?form.number*sign:0),s); r=any?a.add(r,c):c; }
		return r;
	}
	private bool allNaturals(const Linear form){ foreach(i,y;form.atoms) if(form.counts[i]&&a.sort(a.at(y))!=Sort.natural) return false; return true; }
	// An order of integers of which a side has a subtracted term reads that term
	// on the other side, and is one of naturals where all terms are.
	private bool balancedOrder(Term t,uint ctx,out Proof result){
		auto n=a.view(t); if(n.op!=Op.builtin||n.value!=Builtin.leZ&&n.value!=Builtin.ltZ) return false;
		auto l=a.at(n.a),r=a.at(n.b); Linear left,right,form; if(!addLinear(l,1,left)||!addLinear(r,1,right)) return false;
		bool subtracted; foreach(side;[left,right]) foreach(c;side.counts) subtracted|=c<0;
		if(!subtracted||!addLinear(r,1,form)||!addLinear(l,-1,form)) return false;
		bool naturals=allNaturals(form),strict=n.value==Builtin.ltZ; auto s=naturals?Sort.natural:Sort.integer;
		return premised(naturals?strict?Law.balanced_natural_lt:Law.balanced_natural_le:strict?Law.balanced_integer_lt:Law.balanced_integer_le,[l,r,signedSide(form,-1,s),signedSide(form,1,s)],ctx,result,true);
	}
	// Compare a scaled and translated floor with either endpoint of its
	// unit cell. The containing summand suggests a scale only. Check the
	// entire difference, its sign and the domains with the ordinary rules.
	private bool floorOrder(Term t,uint ctx,out Proof result){
		auto n=a.view(t);
		if((n.op!=Op.le&&n.op!=Op.lt)||!a.calls(Builtin.floorR)) return false;
		bool strict=n.op==Op.lt;
		foreach(left;[true,false]){
			auto side=a.at(left?n.a:n.b);
			foreach(s;a.multisetTerms(a.multiset(side,Op.add))){
				budget.spend();
				auto factors=a.multisetTerms(a.multiset(s.term,Op.mul));
				foreach(i,f;factors){
					auto v=a.view(f.term);
					if(v.op!=Op.builtin||v.value!=Builtin.castQR||f.count!=1) continue;
					v=a.view(a.at(v.a)); if(v.op!=Op.builtin||v.value!=Builtin.castZQ) continue;
					v=a.view(a.at(v.a)); if(v.op!=Op.builtin||v.value!=Builtin.floorR) continue;
					auto x=a.at(v.a),scale=a.region(Op.mul,Sort.real_,factors[0..i]~factors[i+1..$]);
					if(s.count!=1) scale=a.mul(a.real_(s.count),scale);
					Proof sign; bool positive=prove(a.lt(a.real_(0),scale),ctx,sign);
					if(!positive){
						scale=go(a.neg(scale),ctx,true).after;
						if(!prove(a.lt(a.real_(0),scale),ctx,sign)) continue;
					}
					foreach(upper;[false,true]){
						bool agrees=upper!=(left==positive);
						if(!upper&&strict==agrees) continue;
						auto edge=instantiate(a,upper?Law.real_floor_strict_upper:Law.real_floor_bound,[x]);
						auto bound=a.view(edge.before);
						auto law=agrees?strict?Law.real_lt_from_lt:upper?Law.real_le_from_lt:Law.real_le_from_le:
							!strict?Law.real_not_le_from_lt:upper?Law.real_not_lt_from_lt:Law.real_not_lt_from_le;
						auto step=instantiate(a,law,[a.at(bound.a),a.at(bound.b),a.at(n.a),a.at(n.b),scale]);
						bool missing;
						foreach(c;step.conditions) if(c.defined&&!d.domain(t,c.term,ctx).found) missing=true;
						if(missing) continue;
						auto equal=algebraic(step.conditions[1].term,ctx);
						if(equal.after!=a.boolean(true)) continue;
						result=d.rule(step,[d.rule(edge,null,ctx),equal,sign],ctx); return true;
					}
				}
			}
		}
		return false;
	}
	// An order or an equation of k+floorN(m-k), the greater of k and m, and m, for
	// sums of integers, by that of k and m.
	private bool flooredRest(Term t,uint ctx,out Proof result){
		auto n=a.view(t); if(n.op!=Op.builtin) return false;
		auto f=cast(Builtin)n.value; if(f!=Builtin.leN&&f!=Builtin.ltN&&f!=Builtin.leZ&&f!=Builtin.ltZ&&f!=Builtin.nonzeroZ) return false;
		bool one=f==Builtin.nonzeroZ,natural=f==Builtin.leN||f==Builtin.ltN,strict=f==Builtin.ltN||f==Builtin.ltZ; auto l=a.at(n.a);
		Linear form; if(!addLinear(l,1,form)||!one&&!addLinear(a.at(n.b),-1,form)) return false;
		foreach(i,id;form.atoms){
			auto c=form.counts[i]; if(c!=1&&c!=-1) continue;
			auto v=a.view(a.at(id)); if(v.op!=Op.builtin||v.value!=Builtin.floorN) continue;
			auto x=a.at(v.a); Linear inner; if(!addLinear(x,1,inner)||inner.number!=-c*form.number) continue;
			bool same=true; foreach(j,y;inner.atoms) same&=a.sort(a.at(y))==Sort.natural||a.sort(a.at(y))==Sort.integer;
			foreach(j,y;form.atoms) if(j!=i){ long other; foreach(k,z;inner.atoms) if(z==y) other=inner.counts[k]; same&=other==-c*form.counts[j]; }
			foreach(j,y;inner.atoms) if(inner.counts[j]){ bool found; foreach(k,z;form.atoms) found|=z==y; same&=found; }
			if(!same) continue;
			auto less=signedSide(inner,-1,Sort.integer),more=signedSide(inner,1,Sort.integer);
			auto law=one?c>0?Law.floored_rest_nonzero:Law.floored_rest_nonzero_negated:
				natural?strict?c>0?Law.floored_rest_natural_below:Law.floored_rest_natural_lt:c>0?Law.floored_rest_natural_le:Law.floored_rest_natural_above:
				strict?c>0?Law.floored_rest_integer_below:Law.floored_rest_integer_lt:c>0?Law.floored_rest_integer_le:Law.floored_rest_integer_above;
			if(premised(law,(one?[l]:[l,a.at(n.b)])~[x,less,more],ctx,result,true)) return true;
		}
		return false;
	}
	// A sum of naturals with k+floorN(m-k) among its terms, where k≤m is known, by m.
	private bool flooredSum(Term t,uint ctx,out Proof result){
		auto n=a.view(t); if(!ctx||n.op!=Op.builtin||n.value!=Builtin.addN) return false;
		Linear form; if(!addLinear(t,1,form)) return false;
		foreach(i,id;form.atoms){
			auto v=a.view(a.at(id)); if(form.counts[i]<1||v.op!=Op.builtin||v.value!=Builtin.floorN) continue;
			auto x=a.at(v.a); Linear inner; if(!addLinear(x,1,inner)||!allNaturals(inner)) continue;
			auto rest=form; rest.counts=form.counts.dup; --rest.counts[i]; bool enough=true;
			if(inner.number<0){ rest.number+=inner.number; enough=rest.number>=0; }
			foreach(j,y;inner.atoms) if(inner.counts[j]<0){ bool found; foreach(k,z;form.atoms) if(z==y){ rest.counts[k]+=inner.counts[j]; found=rest.counts[k]>=0; } enough&=found; }
			if(!enough) continue;
			auto less=signedSide(inner,-1,Sort.natural),more=signedSide(inner,1,Sort.natural);
			if(go(a.call(Builtin.leN,[less,more]),ctx).after==a.boolean(true)&&premised(Law.floored_rest_sum,[t,x,less,more,signedSide(rest,1,Sort.natural)],ctx,result,true)) return true;
		}
		return false;
	}
	// The floor of a difference of naturals in ℕ, of which the lesser is known,
	// is their difference there, as that of n-1 where n is not zero.
	private bool floorDifference(Term t,uint ctx,out Proof result){
		auto n=a.view(t); if(!ctx||n.op!=Op.builtin||n.value!=Builtin.floorN) return false;
		Linear form; auto x=a.at(n.a); if(!addLinear(x,1,form)) return false;
		foreach(i,y;form.atoms) if(form.counts[i]&&a.sort(a.at(y))!=Sort.natural) return false;
		Term side(long sign){
			Term r; bool any;
			foreach(i,y;form.atoms) if(form.counts[i]*sign>0){
				auto c=form.counts[i]*sign,term=c==1?a.at(y):a.call(Builtin.mulN,[a.natural_(c),a.at(y)]);
				r=any?a.call(Builtin.addN,[r,term]):term; any=true;
			}
			if(form.number*sign>0||!any){ auto c=a.natural_(form.number*sign>0?form.number*sign:0); r=any?a.call(Builtin.addN,[r,c]):c; }
			return r;
		}
		auto more=side(1),less=side(-1); if(a.isNumber(less)&&a.number(less).re.zero) return false;
		if(!a.isNumber(more)&&go(a.call(Builtin.leN,[less,more]),ctx).after==a.boolean(true)) return premised(Law.natural_floor_difference,[x,more,less],ctx,result);
		// Where the other is known to be the lesser, the floor is 0.
		return go(a.call(Builtin.leN,[more,less]),ctx).after==a.boolean(true)&&premised(Law.natural_floor_difference_none,[x,more,less],ctx,result);
	}
	// The floor of a polynomial in naturals with whole values, or a quotient of
	// naturals that is one, is that polynomial in ℚ or ℝ: its coefficients in the
	// binomials of one of the naturals are whole, naturals for a floor in ℕ, or
	// polynomials in the others that are so themselves.
	private bool wholeValue(Term t,uint ctx,out Proof result){
		import qsym.polynomial:Arithmetic,Polynomial,Powers;
		auto n=a.view(t); if(n.op!=Op.builtin||n.value!=Builtin.castZQ&&n.value!=Builtin.castQR) return false;
		bool real_=n.value==Builtin.castQR; if(real_){ n=a.view(a.at(n.a)); if(n.op!=Op.builtin||n.value!=Builtin.castZQ) return false; }
		auto u=a.view(a.at(n.a)); bool integer=u.op==Op.builtin&&u.value==Builtin.floorR; if(!integer){ if(u.op!=Op.builtin||u.value!=Builtin.castNZ) return false; u=a.view(a.at(u.a)); }
		if(u.op!=Op.builtin||!integer&&u.value!=Builtin.floorN&&(real_||u.value!=Builtin.divN)) return false;
		bool quotient=u.value==Builtin.divN; auto q=a.at(u.a); auto scale=Rational(1);
		if(quotient){ auto k=a.at(u.b); if(!a.isNumber(k)||a.number(k).re.zero) return false; scale=Rational(1)/a.number(k).re; }
		else{ auto r=a.view(q); if(real_==(r.op==Op.builtin&&r.value==Builtin.castQR)) return false; if(!real_) q=a.at(r.a); }
		auto arithmetic=new Arithmetic(a); enum degree=5; Polynomial whole; try{ if(!arithmetic.parse(q,whole,0,true)) return false; }catch(Limit e) return false;
		if(scale!=Rational(1)) foreach(ref c;whole) c=Number(c.re*scale);
		if(!whole.length||whole.length>32) return false;
		// The ways to map e things onto j.
		static ulong onto(uint e,uint j){ return !e?!j:!j?0:j*(onto(e-1,j)+onto(e-1,j-1)); }
		bool plain(const Polynomial p){ foreach(k,c;p) if(!c.im.zero||!c.re.integral||!integer&&c.re<Rational(0)) return false; return true; }
		// The coefficients of a polynomial in the binomials of a natural.
		bool binomial(const Polynomial p,uint x,out Polynomial[degree+1] r){
			foreach(k,c;p){
				uint e; uint[] rest; for(size_t i;i<k.length;i+=2){ if(k[i]==x) e=k[i+1]; else rest~=k[i..i+2]; } if(e>degree) return false;
				foreach(j;0..e+1){ auto m=onto(e,j); if(m) arithmetic.put(r[j],rest.idup,Number(c.re*Rational(cast(long)m))); }
			}
			return true;
		}
		Term[] delegate(const Polynomial,uint) @safe read;
		// A term in ℕ, or in ℤ, for such a coefficient.
		bool written(const Polynomial p,out Term r,uint depth){
			auto s=integer?Sort.integer:Sort.natural; bool as=plain(p); if(!as&&(depth>=3||!read(p,depth+1).length)) return false;
			auto to=as?s:Sort.rational; Term sum; bool any; auto keys=p.keys; sort!((x,y)=>x<y)(keys);
			foreach(k;keys){
				auto term=a.number(p[k],to); bool first=p[k]==Number(1)&&k.length>0;
				for(size_t i;i<k.length;i+=2){ auto x=a.castTo(a.at(k[i]),to); if(k[i+1]>1) x=a.pow(x,k[i+1]); term=first?x:a.mul(term,x); first=false; }
				sum=any?a.add(sum,term):term; any=true;
			}
			if(!any) sum=a.number(Number(0),to); r=as?sum:a.call(integer?Builtin.floorR:Builtin.floorN,[a.castTo(sum,Sort.real_)]); return true;
		}
		// The natural and the terms of its binomials.
		read=delegate Term[](const Polynomial p,uint depth) @safe{
			uint[] atoms; foreach(k,c;p) for(size_t i;i<k.length;i+=2){ bool old; foreach(x;atoms) old|=x==k[i]; if(!old&&atoms.length<8) atoms~=k[i]; }
			Term[] none; foreach(x;atoms){
				Polynomial[degree+1] r; if(!binomial(p,x,r)) continue; Term[] terms=[a.at(x)];
				foreach(ref c;r){ Term w; if(!written(c,w,depth)) break; terms~=w; } if(terms.length==degree+2) return terms;
			}
			return none;
		};
		Term[] parts; try parts=read(whole,0); catch(Limit e) return false; if(!parts.length) return false;
		auto law=integer?real_?Law.real_whole_integer:Law.rational_whole_integer:quotient?Law.rational_whole_quotient:real_?Law.real_whole_natural:Law.rational_whole_natural;
		return premised(law,(quotient?[q,a.at(u.b)]:[q])~parts,ctx,result);
	}
	// A power of -1 reads the parity of its exponent only: the terms with odd
	// multiples in it, also in differences of naturals, where that is smaller.
	private bool unitPower(Term t,uint ctx,out Proof result){
		auto n=a.view(t); if(n.op!=Op.builtin||n.value!=Builtin.powZN&&n.value!=Builtin.powQN&&n.value!=Builtin.powRN&&n.value!=Builtin.powCN) return false;
		auto base=a.at(n.a); if(!a.isNumber(base)||!a.number(base).im.zero||a.number(base).re!=Rational(-1)) return false;
		Linear form; enum limit=1L<<30;
		bool add(Term e,long factor){
			budget.spend(); auto v=a.view(e);
			if(v.op==Op.builtin&&(v.value==Builtin.addN||v.value==Builtin.subN)) return add(a.at(v.a),factor)&&add(a.at(v.b),v.value==Builtin.subN?-factor:factor);
			if(v.op==Op.builtin&&v.value==Builtin.mulN) foreach(turned;[false,true]){
				auto c=a.at(turned?v.b:v.a); if(!a.isNumber(c)||!a.number(c).re.small) continue;
				auto m=a.number(c).re.integer; return m<=limit&&(factor<0?-factor:factor)<=limit/(m?m:1)&&add(a.at(turned?v.a:v.b),factor*m);
			}
			return addLinear(e,factor,form);
		}
		auto e=a.at(n.b); if(a.isNumber(e)||!add(e,1)) return false;
		Term sum(scope Term[] parts){ if(!parts.length) return a.natural_(0); auto r=parts[0]; foreach(p;parts[1..$]) r=a.call(Builtin.addN,[r,p]); return r; }
		Term times(ulong c,Term x){ return c==1?x:a.call(Builtin.mulN,[a.natural_(c),x]); }
		Term[] odd,more,less;
		foreach(i,x;form.atoms){
			auto c=form.counts[i]; bool one=(c&1)!=0; if(one) odd~=a.at(x);
			auto rest=(c-(one?1:0))/2; if(rest>0) more~=times(rest,a.at(x)); if(rest<0) less~=times(-rest,a.at(x));
		}
		bool one=(form.number&1)!=0; auto rest=(form.number-(one?1:0))/2; if(one) odd~=a.natural_(1); if(rest>0) more~=a.natural_(rest); if(rest<0) less~=a.natural_(-rest);
		auto f=sum(odd); if(a.viewPostorder(f).length>=a.viewPostorder(e).length) return false;
		auto law=n.value==Builtin.powZN?Law.integer_unit_power_parity:n.value==Builtin.powQN?Law.rational_unit_power_parity:n.value==Builtin.powRN?Law.real_unit_power_parity:Law.complex_unit_power_parity;
		auto i=instantiate(a,law,[e,f,sum(less),sum(more)]); if(i.before!=t||i.conditions.length!=4) return false;
		auto asked=i.conditions[0].term,wide=embeddings.expand(asked,ctx),equal=d.trans(wide,go(wide.after,ctx),ctx); if(equal.after!=a.boolean(true)) return false;
		foreach(c;i.conditions[1..$]) if(!d.domain(i.before,c.term,ctx).found) return false;
		if(!rewritesLeft) throw new Limit;
		--rewritesLeft; result=d.rule(i,[equal],ctx); return true;
	}
	// The signs of linear forms by which a test holds, or fails, or that it says
	// where it is known.
	private Table!(uint,uint) signPlace; private Sign[][] signLists;
	private const(Sign)[] signsOf(Term t,bool known_){
		auto k=t.id*2+known_,place=signPlace.get(k,uint.max); if(place!=uint.max) return signLists[place];
		Sign[] list; auto n=a.view(t);
		void add(Law law,Term[] args,Term[2][] parts,long offset,bool holds=true){
			Sign s; s.law=law; foreach(x;args) s.args~=x.id; s.holds=holds; s.form.number=offset;
			foreach(p;parts) if(p[0].id!=uint.max&&!addLinear(p[0],1,s.form)||p[1].id!=uint.max&&!addLinear(p[1],-1,s.form)) return;
			list~=s;
		}
		if(n.op==Op.builtin&&n.arity){
			auto x=a.at(n.a),y=n.arity==2?a.at(n.b):Term.init; bool natural=n.value==Builtin.leN||n.value==Builtin.ltN;
			switch(cast(Builtin)n.value){
				case Builtin.leN,Builtin.leZ:
					if(known_) add(natural?Law.sign_natural_le:Law.sign_integer_le,[x,y],[[y,x]],0);
					else{ add(natural?Law.natural_le_difference:Law.integer_le_difference,[x,y],[[y,x]],0); add(natural?Law.natural_le_difference_fails:Law.integer_le_difference_fails,[x,y],[[x,y]],-1,false); }
					break;
				case Builtin.ltN,Builtin.ltZ:
					if(known_) add(natural?Law.sign_natural_lt:Law.sign_integer_lt,[x,y],[[y,x]],-1);
					else{ add(natural?Law.natural_lt_difference:Law.integer_lt_difference,[x,y],[[y,x]],-1); add(natural?Law.natural_lt_difference_fails:Law.integer_lt_difference_fails,[x,y],[[x,y]],0,false); }
					break;
				case Builtin.nonzeroN:add(known_?Law.sign_natural_nonzero:Law.natural_nonzero_difference,[x],[[x,Term.init]],-1); break;
				case Builtin.nonzeroZ:if(!known_){ add(Law.integer_positive_difference,[x],[[x,Term.init]],-1); add(Law.integer_negative_difference,[x],[[Term.init,x]],-1); } break;
				default:break;
			}
			// So does an order of a natural and a quotient by a number, of the
			// dividend and the multiples of that number, as k<divN(n,2) says that
			// 2·k+2≤n.
			if(natural) foreach(first;[true,false]){
				auto q=a.view(first?x:y),side=first?y:x; if(q.op!=Op.builtin||q.value!=Builtin.divN||!a.isNumber(a.at(q.b))||!a.number(a.at(q.b)).re.small) continue;
				auto m=a.at(q.a),c=a.at(q.b); auto e=a.number(c).re.integer; if(e<1||e>1L<<30) continue;
				bool strict=n.value==Builtin.ltN;
				void quotient(Law law,bool less,long offset,bool holds){
					Sign s; s.law=law; s.args=[side.id,m.id,c.id]; s.holds=holds; s.form.number=offset;
					if(addLinear(m,less?-1:1,s.form)&&addLinear(side,less?e:-e,s.form)) list~=s;
				}
				if(!first){
					quotient(known_?strict?Law.sign_quotient_exceeds:Law.sign_quotient_reaches:strict?Law.quotient_exceeds:Law.quotient_reaches,false,strict?-e:0,true);
					if(!known_) quotient(strict?Law.quotient_exceeds_fails:Law.quotient_reaches_fails,true,strict?e-1:-1,false);
				}else{
					quotient(known_?strict?Law.sign_quotient_below:Law.sign_quotient_upto:strict?Law.quotient_below:Law.quotient_upto,true,strict?-1:e-1,true);
					if(!known_) quotient(strict?Law.quotient_below_fails:Law.quotient_upto_fails,false,strict?0:-e,false);
				}
			}
			if(n.value==Builtin.nonzeroN){
				auto q=a.view(x);
				if(q.op==Op.builtin&&q.value==Builtin.divN&&a.isNumber(a.at(q.b))&&a.number(a.at(q.b)).re.small&&a.number(a.at(q.b)).re.integer>=1&&a.number(a.at(q.b)).re.integer<=1L<<30){
					Sign s; s.law=known_?Law.sign_quotient_exceeds:Law.quotient_nonzero; s.args=known_?[a.natural_(0).id,q.a,q.b]:[q.a,q.b]; s.holds=true; s.form.number=-a.number(a.at(q.b)).re.integer;
					if(addLinear(a.at(q.a),1,s.form)) list~=s;
				}
			}
		}else if(known_&&n.op==Op.not_){
			auto z=a.view(a.at(n.a));
			if(z.op==Op.builtin&&z.value==Builtin.nonzeroZ){ auto x=a.at(z.a); add(Law.sign_integer_zero,[x],[[x,Term.init]],0); add(Law.sign_integer_zero_negated,[x],[[Term.init,x]],0); }
		}
		signPlace.set(k,cast(uint)signLists.length); signLists~=list; return list;
	}
	// A linear form less some others, where what is left is a natural: a number
	// and naturals. It is that natural as a term.
	private bool naturalRest(const Linear form,const(Linear)*[] less,out Term rest){
		long number=form.number; uint[] atoms=form.atoms.dup; long[] counts=form.counts.dup;
		foreach(l;less){
			number-=l.number;
			foreach(i,x;l.atoms){
				bool found; foreach(j,y;atoms) if(x==y){ counts[j]-=l.counts[i]; found=true; break; }
				if(!found){ if(l.counts[i]) atoms~=x; if(l.counts[i]) counts~=-l.counts[i]; }
			}
		}
		if(number<0) return false;
		foreach(i,x;atoms) if(counts[i]<0||counts[i]>0&&a.sort(a.at(x))!=Sort.natural) return false;
		bool any;
		foreach(i,x;atoms) if(counts[i]>0){
			auto term=counts[i]==1?a.at(x):a.call(Builtin.mulN,[a.natural_(counts[i]),a.at(x)]);
			rest=any?a.call(Builtin.addN,[rest,term]):term; any=true;
		}
		if(number>0||!any) rest=any?a.call(Builtin.addN,[rest,a.natural_(number)]):a.natural_(number);
		return true;
	}
	// An order or an inequality of naturals or integers that one known test or
	// two decide by linear arithmetic, as k+1<n decides k<n, k<n decides n≠0
	// and i<j and j<k decide i<k: the linear form that is not negative where it
	// holds, or where it fails, is the sum of theirs and of a natural.
	private bool impliedOrder(Term t,uint ctx,out Proof result){
		auto goals=signsOf(t,false); if(!goals.length) return false;
		const(Sign)[] have; uint[] quotients;
		// A quotient by a number is between two multiples, wherever it is there.
		void quotientsOf(const Linear form){
			foreach(x;form.atoms){
				auto q=a.view(a.at(x)); if(q.op!=Op.builtin||q.value!=Builtin.divN||!a.isNumber(a.at(q.b))||!a.number(a.at(q.b)).re.small) continue;
				auto e=a.number(a.at(q.b)).re.integer; bool met; foreach(y;quotients) met|=x==y; if(met||e<1||e>1L<<30) continue; quotients~=x;
				foreach(law;[Law.sign_quotient_multiple,Law.sign_quotient_remainder]){
					Sign s; s.law=law; s.args=[q.a,q.b]; s.holds=true; bool less=law==Law.sign_quotient_multiple; s.form.number=less?0:e-1;
					if(addLinear(a.at(q.a),less?1:-1,s.form)&&addLinear(a.at(x),less?-e:e,s.form)) have~=s;
				}
			}
		}
		foreach(ref s;goals) quotientsOf(s.form); if(!ctx&&!have.length) return false;
		if(ctx) foreach(f;known(ctx)) if(f.known&&f.after==a.boolean(true)&&f.before!=t&&have.length<16) foreach(ref s;signsOf(f.before,true)) have~=s;
		if(!have.length) return false;
		Term real_(Term x){ return a.castTo(x,Sort.real_); }
		// A sign that a known test and a natural give.
		bool from(Term e,ref const Sign s,Term rest,out Proof q){ Term[] bindings=[e]; foreach(x;s.args) bindings~=a.at(x); return premised(s.law,bindings~rest,ctx,q,true); }
		// The difference of which a known test says it.
		Term difference(ref const Sign s){
			auto x=real_(a.at(s.args[0])),minus=a.real_(-1);
			if(s.law==Law.sign_quotient_multiple||s.law==Law.sign_quotient_remainder){
				auto c=real_(a.at(s.args[1])),k=a.mul(c,real_(a.call(Builtin.divN,[a.at(s.args[0]),a.at(s.args[1])])));
				return s.law==Law.sign_quotient_multiple?a.sub(x,k):a.add(a.sub(a.add(k,c),x),minus);
			}
			if(s.args.length==3){
				auto m=real_(a.at(s.args[1])),c=real_(a.at(s.args[2])),k=a.mul(c,x);
				switch(s.law){
					case Law.sign_quotient_exceeds:return a.sub(a.sub(m,k),c);
					case Law.sign_quotient_reaches:return a.sub(m,k);
					case Law.sign_quotient_below:return a.add(a.sub(k,m),minus);
					default:return a.add(a.sub(a.add(k,c),m),minus);
				}
			}
			if(s.args.length==2){ auto e=a.sub(real_(a.at(s.args[1])),x); return s.law==Law.sign_natural_lt||s.law==Law.sign_integer_lt?a.add(e,minus):e; }
			return s.law==Law.sign_natural_nonzero?a.add(x,minus):s.law==Law.sign_integer_zero?x:a.neg(x);
		}
		foreach(ref goal;goals){
			Term[] sides; foreach(x;goal.args) sides~=a.at(x); auto i=instantiate(a,goal.law,sides); if(i.before!=t||i.conditions.length!=1) continue;
			auto e=a.viewChild(i.conditions[0].term,1); Proof sign; Term rest; bool found;
			foreach(ref s;have) if(naturalRest(goal.form,[&s.form],rest)&&from(e,s,rest,sign)){ found=true; break; }
			if(!found) search:foreach(j,ref s;have) foreach(ref u;have[j+1..$]) if(naturalRest(goal.form,[&s.form,&u.form],rest)){
				auto x=difference(s),y=a.add(difference(u),real_(rest)); Proof p,q,sum; auto k=instantiate(a,Law.sign_sum,[e,x,y]);
				if(!from(x,s,a.natural_(0),p)||!from(y,u,rest,q)) continue;
				bool there=true; foreach(c;k.conditions) if(c.defined&&!d.domain(k.before,c.term,ctx).found) there=false;
				if(!there||p.before!=k.conditions[0].term||q.before!=k.conditions[1].term) continue;
				auto equal=algebraic(k.conditions[2].term,ctx);
				if(equal.after!=a.boolean(true)){ auto wide=embeddings.expand(k.conditions[2].term,ctx); equal=d.trans(wide,go(wide.after,ctx),ctx); }
				if(equal.after!=a.boolean(true)) continue;
				sign=d.rule(k,[p,q,equal],ctx); found=true; break search;
			}
			if(!found||sign.before!=i.conditions[0].term) continue;
			if(!rewritesLeft) throw new Limit;
			--rewritesLeft; result=d.rule(i,[sign],ctx); return true;
		}
		return false;
	}
	// An equation of integers or rationals holds where the difference of its two
	// sides is 0 as a polynomial, as s·n+s-s·(n+1) is.
	private bool vanishing(Term t,uint ctx,out Proof result){
		import qsym.polynomial:Arithmetic,Polynomial;
		auto n=a.view(t); if(n.op!=Op.builtin||n.value!=Builtin.nonzeroZ&&n.value!=Builtin.nonzeroQ) return false;
		auto x=a.at(n.a); bool product; uint fuel=128;
		foreach(k;a.viewPostorder(x)){ if(!fuel--) return false; auto v=a.view(a.at(k)); product|=v.op==Op.pow||v.op==Op.builtin&&(v.value==Builtin.mulN||v.value==Builtin.mulZ||v.value==Builtin.mulQ)&&!a.isNumber(a.at(v.a))&&!a.isNumber(a.at(v.b)); }
		if(!product) return false; bool none;
		foreach(whole;[true,false]) if(!none){ auto arithmetic=new Arithmetic(a); Polynomial p; try none=arithmetic.parse(x,p,0,whole)&&!p.length; catch(Limit) return false; }
		if(!none) return false;
		auto i=instantiate(a,n.value==Builtin.nonzeroZ?Law.integer_vanishing:Law.rational_vanishing,[x]); auto before=budget.remaining,rewrites=rewritesLeft; auto exhausted=budget.exhausted;
		auto wide=embeddings.expand(i.conditions[0].term,ctx); auto same=a.view(wide.after); if(same.op!=Op.not_||a.view(a.at(same.a)).op!=Op.nonzero) return false;
		auto apart=a.at(same.a),sum=a.at(a.view(apart).a); auto shown=d.trans(wide,d.congr(wide.after,[d.congr(apart,[expanded(sum,ctx)],ctx)],ctx),ctx); shown=d.trans(shown,go(shown.after,ctx,true),ctx);
		if(shown.after!=a.boolean(true)||budget.exhausted&&!exhausted){ budget.remaining=before; rewritesLeft=rewrites; budget.exhausted=exhausted; return false; }
		if(!rewritesLeft) throw new Limit;
		--rewritesLeft; result=d.rule(i,[shown],ctx); return true;
	}
	// An order or an equation of naturals or integers that their difference decides
	// by itself: as a polynomial in naturals, or in even powers of integers, that
	// has no negative coefficient, as (x+1)²-x²-1=2·x decides x²<(x+1)².
	private bool polynomialOrder(Term t,uint ctx,out Proof result){
		import qsym.polynomial:Arithmetic,Polynomial;
		auto n=a.view(t); if(n.op!=Op.builtin||n.value!=Builtin.leN&&n.value!=Builtin.ltN&&n.value!=Builtin.leZ&&n.value!=Builtin.ltZ&&n.value!=Builtin.nonzeroZ) return false;
		uint fuel=64;
		bool curved(Term x){
			auto v=a.view(x); if(!fuel||a.isNumber(x)) return false; --fuel;
			if(v.op==Op.pow) return v.value>1; if(v.op!=Op.builtin||!v.arity) return false;
			if(v.value==Builtin.powNN||v.value==Builtin.powZN) return a.isNumber(a.at(v.b));
			if((v.value==Builtin.mulN||v.value==Builtin.mulZ)&&!a.isNumber(a.at(v.a))&&!a.isNumber(a.at(v.b))) return true;
			if(v.value!=Builtin.addN&&v.value!=Builtin.addZ&&v.value!=Builtin.mulN&&v.value!=Builtin.mulZ&&v.value!=Builtin.castNZ) return false;
			return curved(a.at(v.a))||v.arity==2&&curved(a.at(v.b));
		}
		if(!curved(a.at(n.a))&&(n.arity<2||!curved(a.at(n.b)))) return false;
		// Whether a real number is such a polynomial.
		bool upward(Term e){
			auto arithmetic=new Arithmetic(a);
			foreach(whole;[true,false]){
				Polynomial p; try{ if(!arithmetic.parse(e,p,0,whole)) continue; }catch(Limit) return false;
				if(p.length>32) return false; bool fine=true;
				foreach(k,c;p){ fine&=c.im.zero&&c.re>=Rational(0); for(size_t j;j<k.length;j+=2) fine&=whole||a.sort(a.at(k[j]))==Sort.natural||!(k[j+1]&1); }
				if(fine) return true;
			}
			return false;
		}
		foreach(ref goal;signsOf(t,false)){
			Term[] sides; foreach(x;goal.args) sides~=a.at(x); auto i=instantiate(a,goal.law,sides); if(i.before!=t||i.conditions.length!=1) continue;
			auto asked=i.conditions[0].term; if(a.view(asked).op!=Op.le||!upward(a.viewChild(asked,1))) continue;
			auto before=budget.remaining,rewrites=rewritesLeft; auto exhausted=budget.exhausted;
			auto wide=embeddings.expand(asked,ctx),sides_=a.view(wide.after); auto sign=d.trans(wide,d.congr(wide.after,[d.refl(a.at(sides_.a),ctx),expanded(a.at(sides_.b),ctx)],ctx),ctx);
			sign=d.trans(sign,go(sign.after,ctx,true),ctx);
			if(sign.after!=a.boolean(true)||budget.exhausted&&!exhausted){ budget.remaining=before; rewritesLeft=rewrites; budget.exhausted=exhausted; continue; }
			if(!rewritesLeft) throw new Limit;
			--rewritesLeft; result=d.rule(i,[sign],ctx); return true;
		}
		return false;
	}
	// A term under a test that fails at one point, as x≠c, needs no test where
	// it has there the value that the sum has without it: [x≠c]·E+[x=c]·F
	// reads E where E and F agree at c, and [x≠c]·E where E is zero there.
	// The premise is read under the equation of the point, by which the
	// facts replace the variable. A test c≤n on the naturals fails at those
	// below c, a small number, and the premise is read at each. The term beside
	// it may have another test too, as [x=c∧q]·F, which reads [x=c]·([q]·F),
	// and [q∧x≠c]·E reads [q]·E where E is zero at c where q holds.
	private bool removable(Term t,uint ctx,out Proof result){
		auto n=a.view(t),s=n.sort; if(!numeric(s)) return false;
		bool masked(Term u,out Term p,out Term x){
			auto v=a.view(u); if(v.op!=Op.mask) return false; p=a.at(v.a); x=a.at(v.b); return true;
		}
		// Whether the test is c≤n, and the numbers below c.
		bool below(Term p,out Term n,out uint c){
			auto v=a.view(p); if(v.op!=Op.builtin||v.value!=Builtin.leN||a.view(a.at(v.b)).op!=Op.variable) return false;
			n=a.at(v.b); foreach(k;2..9) if(a.at(v.a)==a.natural_(k)){ c=k; return true; }
			return false;
		}
		// Whether the test is x≠c or c≤n, and the masked term reads a variable of it.
		bool point(Term p,Term x){
			Term m; uint c; auto v=a.view(p); if(!below(p,m,c)&&v.op!=Op.nonzero&&!(v.op==Op.builtin&&(v.value==Builtin.nonzeroN||v.value==Builtin.nonzeroZ||v.value==Builtin.nonzeroQ))) return false;
			Table!(uint,bool) tested;
			foreach(id;a.viewPostorder(p)){ budget.spend(); if(a.view(a.at(id)).op==Op.variable) tested.set(id,true); }
			foreach(id;a.viewPostorder(x)){ budget.spend(); if(tested.get(id,false)) return true; }
			return false;
		}
		// A premise c≤n∨r by r where n is each number below c, from the last on.
		// Where the test is another, or r fails at one of them, what is read is
		// no truth value.
		bool descends(Term premise,out Proof result){
			auto v=a.view(premise); Term m; uint c; if(v.op!=Op.or_||!below(a.at(v.a),m,c)) return false;
			auto r=a.at(v.b); result=d.refl(premise,ctx);
			foreach_reverse(k;0..c){
				auto i=instantiate(a,Law.natural_test_descend,[m,a.natural_(k),a.natural_(k+1),r]);
				if(i.before!=result.after) return false;
				Proof[] premises;
				foreach(e;i.conditions) if(!e.defined&&!e.literal){
					auto one=go(e.term,ctx);
					if(one.after!=a.boolean(true)){ auto wide=embeddings.expand(e.term,ctx); if(wide.after!=e.term) one=d.trans(wide,go(wide.after,ctx),ctx); }
					if(one.after!=a.boolean(true)){ result=d.refl(premise,ctx); return true; }
					premises~=one;
				}
				result=d.trans(result,d.rule(i,premises,ctx),ctx);
			}
			result=d.trans(result,go(result.after,ctx),ctx); return true;
		}
		Proof held(Term premise){
			Proof one; if(descends(premise,one)) return one;
			one=go(premise,ctx);
			// Also with the embeddings spread, as of 2^n in ℝ.
			if(one.after!=a.boolean(true)){ auto wide=embeddings.expand(premise,ctx); if(wide.after!=premise) one=d.trans(wide,go(wide.after,ctx),ctx); }
			return one;
		}
		// The premise p∨x=y, its work given back where it does not hold.
		bool agrees(Law law,Term[] bindings,out Proof q){
			auto i=instantiate(a,law,bindings);
			foreach(c;i.conditions) if(c.defined&&!d.domain(i.before,c.term,ctx).found) return false;
			auto before=budget.remaining,rewrites=rewritesLeft; auto exhausted=budget.exhausted;
			Proof[] premises; bool holds=true;
			foreach(c;i.conditions) if(!c.defined&&!c.literal){
				auto one=held(c.term);
				premises~=one; if(one.after!=a.boolean(true)){ holds=false; break; }
			}
			if(!holds||budget.exhausted&&!exhausted){ budget.remaining=before; rewritesLeft=rewrites; budget.exhausted=exhausted; return false; }
			q=d.rule(i,premises,ctx); return true;
		}
		Law of(Law[5] laws){ return laws[s==Sort.real_?0:s==Sort.complex?1:s==Sort.natural?2:s==Sort.integer?3:4]; }
		// The complement of a test c≤n is written n≤c-1, and read as ¬(c≤n).
		bool complement(Term p,Term q){
			Term m; uint c; if(q==a.not_(p)) return true;
			return below(p,m,c)&&q==a.call(Builtin.leN,[m,a.natural_(c-1)]);
		}
		Proof complemented(Term p,Term q,Term y){
			auto t=a.mask(q,y); if(q==a.not_(p)) return d.refl(t,ctx);
			Term m; uint c; if(!below(p,m,c)) return d.refl(t,ctx);
			auto i=instantiate(a,Law.natural_upto_complement,[m,a.natural_(c-1),a.natural_(c)]); Proof[] premises;
			foreach(e;i.conditions) if(!e.defined&&!e.literal) premises~=go(e.term,ctx);
			return d.congr(t,[d.rule(i,premises,ctx),d.refl(y,ctx)],ctx);
		}
		// A term under two tests by the first alone, or by the second, with the other
		// test beneath.
		Proof jointly(Term u,bool right){
			auto same=d.refl(u,ctx),v=a.view(u); if(v.op!=Op.mask) return same;
			auto w=a.view(a.at(v.a)); if(w.op!=Op.and_) return same;
			Law[5] laws=right?[Law.real_mask_joint_right,Law.complex_mask_joint_right,Law.natural_mask_joint_right,Law.integer_mask_joint_right,Law.rational_mask_joint_right]:
				[Law.real_mask_joint,Law.complex_mask_joint,Law.natural_mask_joint,Law.integer_mask_joint,Law.rational_mask_joint];
			auto i=instantiate(a,of(laws),[a.at(w.a),a.at(w.b),a.at(v.b)]); if(i.before!=u) return same;
			foreach(c;i.conditions) if(!c.defined||!d.domain(i.before,c.term,ctx).found) return same;
			return d.rule(i,[],ctx);
		}
		// A term under the test of the complement and another one, by that alone.
		Proof parted(Term p,Term u){
			auto same=d.refl(u,ctx),v=a.view(u); if(v.op!=Op.mask) return same;
			auto w=a.view(a.at(v.a)); if(w.op!=Op.and_) return same;
			foreach(right;0..2) if(complement(p,a.at(right?w.b:w.a))){ auto apart=jointly(u,right!=0); if(apart.after!=u) return apart; }
			return same;
		}
		Term p,x,q,y;
		if(masked(t,p,x)){
			if(point(p,x)&&agrees(of([Law.real_mask_removable,Law.complex_mask_removable,Law.natural_mask_removable,Law.integer_mask_removable,Law.rational_mask_removable]),[p,x],result)) return true;
			// Of two tests one is read where the other holds.
			auto w=a.view(p); if(w.op!=Op.and_) return false;
			foreach(right;0..2) if(point(a.at(right?w.a:w.b),x)){
				auto apart=jointly(t,right!=0); if(apart.after==t) continue;
				Proof inner; if(!removable(a.viewChild(apart.after,1),enter(ctx,a.viewChild(apart.after,0),true),inner)) continue;
				result=d.trans(apart,d.scoped(apart.after,inner,ctx),ctx); return true;
			}
			return false;
		}
		if(n.op==Op.add){
			auto operands=d.regions.terms(t,Op.add,budget); if(operands.length<2) return false;
			foreach(i,u;operands) if(u.count==1&&masked(u.term,p,x)&&point(p,x)) foreach(j,v;operands){
				if(i==j||v.count!=1) continue; auto apart=parted(p,v.term);
				if(!masked(apart.after,q,y)||!complement(p,q)) continue;
				Proof one; if(!agrees(of([Law.real_mask_absorbed,Law.complex_mask_absorbed,Law.init,Law.init,Law.init]),[p,x,y],one)) continue;
				if(q!=a.not_(p)||apart.after!=v.term){ auto pair=a.add(u.term,v.term); one=d.trans(d.congr(pair,[d.refl(u.term,ctx),d.trans(apart,complemented(p,q,y),ctx)],ctx),one,ctx); }
				Operand[] rest; foreach(k,e;operands) if(k!=i&&k!=j) rest~=e;
				if(!rest.length){ result=d.trans(d.ac(t,one.before,Op.add,ctx),one,ctx); return true; }
				auto r=a.region(Op.add,s,rest),grouped=a.add(one.before,r);
				result=d.trans(d.ac(t,grouped,Op.add,ctx),d.congr(grouped,[one,d.refl(r,ctx)],ctx),ctx); return true;
			}
			return false;
		}
		if(n.op!=Op.builtin||n.value!=Builtin.addN&&n.value!=Builtin.addZ&&n.value!=Builtin.addQ||!masked(a.at(n.a),p,x)||!masked(a.at(n.b),q,y)) return false;
		auto one=parted(p,a.at(n.b)),two=parted(q,a.at(n.a));
		if(one.after!=a.at(n.b)){ masked(one.after,q,y); two=d.refl(a.at(n.a),ctx); } else masked(two.after,p,x);
		bool first=complement(p,q)&&point(p,x),second=!first&&complement(q,p)&&point(q,y);
		if(first&&!agrees(of([Law.init,Law.init,Law.natural_mask_absorbed,Law.integer_mask_absorbed,Law.rational_mask_absorbed]),[p,x,y],result)) return false;
		if(second&&!agrees(of([Law.init,Law.init,Law.natural_mask_absorbed_reversed,Law.integer_mask_absorbed_reversed,Law.rational_mask_absorbed_reversed]),[q,y,x],result)) return false;
		if(!first&&!second) return false;
		auto told=first?d.trans(one,complemented(p,q,y),ctx):d.trans(two,complemented(q,p,x),ctx),other=d.refl(a.at(first?n.a:n.b),ctx);
		result=d.trans(d.congr(t,first?[other,told]:[told,other],ctx),result,ctx); return true;
	}
	// The comparison of a power of a literal base, whose exponent is none, with
	// a literal: a bound of the exponent, by the two consecutive powers that the
	// literal is between, or a truth value where it is between none.
	private bool powerBetween(Term t,uint ctx,out Proof result){
		auto n=a.view(t); if(n.op!=Op.builtin) return false;
		bool natural=n.value==Builtin.leN,strict=n.value==Builtin.ltQ; if(!natural&&!strict&&n.value!=Builtin.leQ) return false;
		bool number(Term u,out Rational q){ if(!a.isNumber(u)||!a.number(u).im.zero) return false; q=a.number(u).re; return true; }
		Rational x,c; Term base,exponent,literal; bool left;
		foreach(way;[true,false]){
			auto m=a.view(a.at(way?n.a:n.b)); literal=a.at(way?n.b:n.a);
			if(m.op!=Op.builtin||m.value!=(natural?Builtin.powNN:Builtin.powQN)||!number(a.at(m.a),x)||!number(literal,c)||a.isNumber(a.at(m.b))) continue;
			base=a.at(m.a); exponent=a.at(m.b); left=way; break;
		}
		auto zero=Rational(0),one=Rational(1); if(base==Term.init||x<=zero||x==one) return false;
		bool above=x>one,settled=true,lower=left!=strict; Law law;
		// At c, the nearest powers are x^k≤c<x^(k+1) where `lower`, and else
		// x^k<c≤x^(k+1), or the other way round for a base below one.
		if(natural){
			if(c<one||!left&&c<=one) return false;
			settled=false; law=left?Law.natural_indexed_le_literal:Law.natural_literal_le_indexed;
		}else if(above){
			if(lower?c<one:c<=one) law=left?strict?Law.rational_indexed_lt_small:Law.rational_indexed_le_small:strict?Law.rational_small_lt_indexed:Law.rational_small_le_indexed;
			else{ settled=false; law=left?strict?Law.rational_indexed_lt_literal:Law.rational_indexed_le_literal:strict?Law.rational_literal_lt_indexed:Law.rational_literal_le_indexed; }
		}else if(c<=zero) law=left?strict?Law.rational_indexed_lt_nonpositive:Law.rational_indexed_le_nonpositive:strict?Law.rational_nonpositive_lt_indexed:Law.rational_nonpositive_le_indexed;
		else if(lower?c>=one:c>one) law=left?strict?Law.rational_indexed_lt_large:Law.rational_indexed_le_large:strict?Law.rational_large_lt_indexed:Law.rational_large_le_indexed;
		else{ settled=false; law=left?strict?Law.rational_indexed_lt_literal_below:Law.rational_indexed_le_literal_below:strict?Law.rational_literal_lt_indexed_below:Law.rational_literal_le_indexed_below; }
		Term[] bindings=[base,exponent,literal];
		if(!settled){
			uint k; auto power=one;
			for(;;){
				auto next=power*x; if(above?(lower?next>c:next>=c):(lower?next<=c:next<c)) break;
				if(++k>1024) return false; power=next; budget.spend();
			}
			bindings~=a.real_(Rational(k));
		}
		auto i=instantiate(a,law,bindings); return i.before==t&&instanceProof(i,ctx,result);
	}
	// A test of a natural, an integer or a rational against a literal that a
	// known bound of it by a literal decides: one that is weaker or excluded, or
	// whether it is a literal beyond the bound.
	private bool literalBound(Term t,uint ctx,out Proof result){
		auto n=a.view(t); if(!ctx||n.op!=Op.builtin) return false;
		enum:ubyte{ upper,lower,apart,nonzero,positive } ubyte kind; Term x,literal; Rational c;
		bool number(Term u,out Rational q){ if(!a.isNumber(u)||!a.number(u).im.zero) return false; q=a.number(u).re; return true; }
		// The bound of a term that a comparison states, from above or from below.
		bool bound(Node m,out Term y,out Term b,out Rational q,out bool above){
			if(m.op!=Op.builtin||m.value!=Builtin.leN&&m.value!=Builtin.leZ&&m.value!=Builtin.leQ) return false;
			if(number(a.at(m.b),q)){ y=a.at(m.a); b=a.at(m.b); above=true; return !a.isNumber(y); }
			if(!number(a.at(m.a),q)) return false; y=a.at(m.b); b=a.at(m.a); return true;
		}
		bool above; if(bound(n,x,literal,c,above)) kind=above?upper:lower;
		else if(n.value==Builtin.nonzeroN){ kind=nonzero; x=a.at(n.a); }
		else if(n.value==Builtin.nonzeroZ||n.value==Builtin.nonzeroQ){
			auto m=a.view(a.at(n.a)); kind=apart;
			if(m.op==Op.builtin&&m.value==Builtin.castNZ){ kind=positive; x=a.at(m.a); }
			else if(m.op==Op.builtin&&(m.value==Builtin.addZ||m.value==Builtin.addQ)&&number(a.at(m.b),c)){ x=a.at(m.a); literal=a.at(m.b); c=-c; auto v=a.view(x); if(v.op==Op.builtin&&v.value==Builtin.castNZ) x=a.at(v.a); }
			else return false;
		}else return false;
		auto s=a.sort(x); Law of(Law natural,Law integer,Law rational){ return s==Sort.natural?natural:s==Sort.integer?integer:rational; }
		foreach(f;known(ctx)){
			if(!f.known||f.after!=a.boolean(true)) continue;
			budget.spend(); Term y,b; Rational q; bool up; if(!bound(a.view(f.before),y,b,q,up)||y!=x) continue;
			Law law; Term[] bindings=[x,literal,b];
			if(kind==upper&&up&&q<=c) law=of(Law.natural_capped_weaker,Law.integer_capped_weaker,Law.rational_capped_weaker);
			else if(kind==lower&&up&&q<c) law=of(Law.natural_capped_excludes,Law.integer_capped_excludes,Law.rational_capped_excludes);
			else if(kind==apart&&up&&q<c) law=of(Law.natural_capped_apart,Law.integer_capped_apart,Law.rational_capped_apart);
			else if(kind==lower&&!up&&c<=q) law=of(Law.natural_floored_weaker,Law.integer_floored_weaker,Law.rational_floored_weaker);
			else if(kind==upper&&!up&&c<q) law=of(Law.natural_floored_excludes,Law.integer_floored_excludes,Law.rational_floored_excludes);
			else if(kind==apart&&!up&&c<q) law=of(Law.natural_floored_apart,Law.integer_floored_apart,Law.rational_floored_apart);
			else if((kind==nonzero||kind==positive)&&!up&&q>Rational(0)){ law=kind==nonzero?Law.natural_floored_nonzero:Law.natural_floored_positive; bindings=[x,b]; }
			else continue;
			auto i=instantiate(a,law,bindings); if(i.before==t&&instanceProof(i,ctx,result)) return true;
		}
		return false;
	}
	// A power of a negative integer or rational that is too large to be
	// multiplied out is that of its negation, or the negation of that one.
	private bool negativePower(Term t,uint ctx,out Proof result){
		auto n=a.view(t); if(n.op!=Op.pow||n.sort!=Sort.integer&&n.sort!=Sort.rational||n.value<2||!a.isNumber(a.at(n.a))) return false;
		auto x=a.at(n.a),v=a.number(x).re; if(!(v<Rational(0))||v==Rational(-1)) return false;
		bool odd=(n.value&1)!=0,whole=n.sort==Sort.integer; auto y=a.number(Number(-v),n.sort);
		auto i=instantiate(a,odd?whole?Law.integer_neg_odd_power:Law.rational_neg_odd_power:whole?Law.integer_neg_even_power:Law.rational_neg_even_power,[y,a.real_(cast(uint)n.value/2)]);
		auto turned=d.congr(t,[d.numeric(x,a.viewChild(i.before,0),ctx)],ctx); Proof step;
		if(turned.after!=i.before||!instanceProof(i,ctx,step)) return false;
		result=d.trans(turned,step,ctx); return true;
	}
	/// The variable of Options.splitExponents.
	package uint splitExponents=uint.max;
	/// Options.compact.
	package bool compact;
	// Two summands of a sum as one with fewer summands inside, where that is the
	// smallest reading: with the factors that both have in front, whose
	// coefficients take like terms together, or over the denominator of one. With
	// as many inside where a factor in front is a power with a variable exponent, as
	// in p·3^n+q·3^n.
	private bool compacted(Term t,uint ctx,out Proof result){
		auto n=a.view(t); auto sort=n.sort; if(n.op!=Op.add||sort!=Sort.real_&&sort!=Sort.complex) return false;
		static struct Parts{ Term whole; Term[] factors; Number number=Number(1); }
		Parts[] terms;
		foreach(e;d.regions.terms(t,Op.add,budget)){
			if(e.count!=1||terms.length>=8) return false;
			Parts r; r.whole=e.term;
			foreach(f;d.regions.terms(e.term,Op.mul,budget)) foreach(_;0..e.count==1?f.count:0){ if(a.isNumber(f.term)) r.number=r.number*a.number(f.term); else r.factors~=f.term; }
			terms~=r;
		}
		if(terms.length<2) return false;
		bool growing(Term f){ auto v=a.view(f); if(v.op!=Op.builtin||v.value<Builtin.powQN||v.value>Builtin.powCN) return false; foreach(k;a.viewPostorder(a.at(v.b))) if(a.view(a.at(k)).op==Op.variable) return true; return false; }
		// A product of factors and a number, the number one where there are none.
		Term product(Number c,Term[] fs){ Term r; bool any=!c.one||!fs.length; if(any) r=a.number(c,sort); foreach(f;fs){ r=any?a.mul(r,f):f; any=true; } return r; }
		bool real_=sort==Sort.real_; size_t saved; size_t left_,right_; Law law; Term[] bindings; Term coefficients_,behind_;
		void offer(size_t i,size_t j,Law l,Term[] args,Term coefficients,Term behind,size_t apart){
			auto q=go(coefficients,ctx); if(summands(q.after)>=apart) return;
			auto size=(a.isNumber(q.after)&&a.number(q.after).one?0:writtenSize(q.after)+1)+writtenSize(behind),was=writtenSize(terms[i].whole)+writtenSize(terms[j].whole)+1;
			if(a.isNumber(q.after)&&a.number(q.after).zero) size=0;
			if(size>=was||was-size<=saved) return;
			saved=was-size; left_=i; right_=j; law=l; bindings=args; coefficients_=coefficients; behind_=behind;
		}
		foreach(i,ref x;terms) foreach(j,ref y;terms){
			if(i==j) continue;
			Term[] common,p=x.factors.dup,q; foreach(f;y.factors){ size_t k; while(k<p.length&&p[k]!=f) ++k; if(k<p.length){ common~=f; p=p[0..k]~p[k+1..$]; } else q~=f; }
			if(common.length){
				// Either of the two can be the common factors alone, the second then.
				auto one=y.number.one&&!q.length; if(i>j&&!one||x.number.one&&!p.length) continue;
				auto b=product(Number(1),common),u=product(x.number,p),v=product(y.number,q); size_t apart=summands(u)+summands(v); foreach(f;common) if(growing(f)){ ++apart; break; }
				if(one) offer(i,j,real_?Law.real_collect_one:Law.complex_collect_one,[u,b],a.add(u,v),b,apart);
				else offer(i,j,real_?Law.real_collect:Law.complex_collect,[u,v,b],a.add(u,v),b,apart);
				continue;
			}
			// Over a denominator that is a sum, which the other does not have.
			foreach(k,f;x.factors){
				auto s=a.view(f); if(s.op!=Op.inv||a.view(a.at(s.a)).op!=Op.add) continue;
				auto rest=x.factors[0..k]~x.factors[k+1..$],u=product(x.number,rest),w=a.at(s.a); bool one=x.number.one&&!rest.length;
				offer(i,j,one?real_?Law.real_common_inverse_one:Law.complex_common_inverse_one:real_?Law.real_common_inverse:Law.complex_common_inverse,one?[y.whole,w]:[y.whole,u,w],a.add(u,a.mul(y.whole,w)),f,summands(u)+summands(w));
			}
		}
		if(!saved) return false;
		auto i=instantiate(a,law,bindings); if(a.sort(i.before)!=sort||i.conditions.length||i.before!=a.add(terms[left_].whole,terms[right_].whole)) return false;
		if(!rewritesLeft) throw new Limit;
		--rewritesLeft; auto p=d.rule(i,[],ctx),inside=go(coefficients_,ctx);
		p=d.trans(p,d.congr(p.after,[inside,d.refl(behind_,ctx)],ctx),ctx);
		// The other summands are beside the two.
		bool others; Term beside; foreach(k,ref r;terms) if(k!=left_&&k!=right_){ beside=others?a.add(beside,r.whole):r.whole; others=true; }
		result=others?d.congr(t,[p,d.refl(beside,ctx)],ctx):p; return true;
	}
	// A product with its number in a sum among its factors, where the sum gets
	// smaller by it, as x·(n+1) for 2·x·(n/2+1/2).
	private bool cleared(Term t,uint ctx,out Proof result){
		auto n=a.view(t); if(n.op!=Op.mul||n.sort!=Sort.real_&&n.sort!=Sort.complex) return false;
		auto parts=d.regions.terms(t,Op.mul,budget); auto front=parts.length;
		foreach(i,e;parts) if(a.isNumber(e.term)){ if(front<parts.length||e.count!=1) return false; front=i; }
		if(front==parts.length||parts.length<3) return false; auto number=parts[front].term;
		foreach(i,e;parts){
			if(e.count!=1||a.view(e.term).op!=Op.add) continue;
			auto sum=a.at(e.term.id),inside=go(a.mul(number,sum),ctx); if(a.view(inside.after).op!=Op.add||writtenSize(inside.after)>=writtenSize(sum)) continue;
			if(!rewritesLeft) throw new Limit;
			--rewritesLeft; Term beside; bool any; foreach(k,ref f;parts) if(k!=i&&k!=front){ auto g=a.region(Op.mul,n.sort,[f]); beside=any?a.mul(beside,g):g; any=true; }
			result=d.congr(t,[inside,d.refl(beside,ctx)],ctx); return true;
		}
		return false;
	}
	private bool splitPower(Term t,uint ctx,out Proof result){
		auto n=a.view(t); if(n.op!=Op.builtin||n.value!=Builtin.powQN&&n.value!=Builtin.powRN&&n.value!=Builtin.powCN) return false;
		auto x=a.at(n.a),number=x,e=a.view(a.at(n.b));
		for(auto v=a.view(number);v.op==Op.builtin&&v.value>=Builtin.castNZ&&v.value<=Builtin.castRC;v=a.view(number)) number=a.at(v.a);
		if(!a.isNumber(number)||a.number(number).zero||e.op!=Op.builtin||e.value!=Builtin.subN) return false;
		bool reads; foreach(id;a.viewPostorder(a.at(e.b))){ budget.spend(); auto v=a.view(a.at(id)); if(v.op==Op.variable&&v.value==splitExponents) reads=true; }
		auto law=n.value==Builtin.powQN?Law.rational_power_complement:n.value==Builtin.powRN?Law.real_power_complement:Law.complex_power_complement;
		return reads&&instanceProof(instantiate(a,law,[x,a.at(e.a),a.at(e.b)]),ctx,result);
	}
	private size_t guardCost(Term t){
		size_t cost; Term[] pending=[t];
		while(pending.length){
			budget.spend(); auto u=pending[$-1]; --pending.length; auto n=a.view(u);
			cost+=n.op==Op.le?2:1;
			if(cost>budget.maxTerms) return size_t.max;
			foreach(i;0..n.arity) pending~=a.viewChild(u,i);
		}
		return cost;
	}
	private Proof associative(Term t,uint ctx,bool probe){
		auto n=a.view(t); Proof[] ps;
		foreach(e;d.regions.terms(t,n.op,budget)) ps~=field.repeated(go(e.term,ctx,probe),e.count,n.op,ctx);
		auto p=d.join(ps,n.op,n.sort,ctx);
		return d.trans(d.ac(t,p.before,n.op,ctx),p,ctx);
	}
	private bool powerBound(Term t,uint ctx,out Proof result){
		auto n=a.view(t); if(n.op!=Op.lt&&n.op!=Op.le) return false;
		auto left=a.at(n.a),right=a.at(n.b);
		bool reverse=a.view(right).op==Op.pow&&a.isNumber(left);
		auto power=reverse?right:left,bound=reverse?left:right,p=a.view(power);
		if(p.op!=Op.pow||p.sort!=Sort.real_||p.value<2||!a.isNumber(bound)) return false;
		auto value=a.number(bound).re; bool negative=value<Rational(0);
		if(negative&&!(p.value&1)) return false;
		Rational root;
		if(!elementary.root(negative?-value:value,cast(uint)p.value,root)) return false;
		auto atom=a.at(p.a),constant=a.real_(negative?-root:root),lifted=a.pow(constant,cast(uint)p.value);
		auto q=d.numeric(bound,lifted,ctx),same=d.refl(power,ctx);
		auto congr=d.congr(t,reverse?[q,same]:[same,q],ctx);
		auto odd=cast(bool)(p.value&1);
		auto law=n.op==Op.lt?(odd?Law.real_lt_odd_power:Law.real_lt_even_power):
			(odd?Law.real_le_odd_power:Law.real_le_even_power);
		Proof step;
		if(!instanceProof(instantiate(a,law,[reverse?constant:atom,reverse?atom:constant,a.real_((p.value-(odd?1:2))/2)]),ctx,step)) return false;
		result=d.trans(congr,step,ctx); return true;
	}
	private bool cancelProductComparison(Term t,uint ctx,out Proof result){
		auto n=a.view(t); if(n.op!=Op.lt&&n.op!=Op.le) return false;
		auto left=a.multisetTerms(a.multiset(a.at(n.a),Op.mul));
		auto right=a.multisetTerms(a.multiset(a.at(n.b),Op.mul));
		struct Common{ size_t left,right; uint count; Term factor; }
		Common[] common;
		// Multiset traversal is ordered by term id, so intersection is linear.
		for(size_t i,j;i<left.length&&j<right.length;){
			budget.spend();
			if(left[i].term.id<right[j].term.id){ ++i; continue; }
			if(left[i].term.id>right[j].term.id){ ++j; continue; }
			auto count=left[i].count<right[j].count?left[i].count:right[j].count;
			common~=Common(i,j,count,a.region(Op.mul,Sort.real_,[Operand(left[i].term,count)]));
			++i; ++j;
		}
		// Choose independently of arena allocation order; rebuild only once a
		// sign is proved. The generated law checks that sign again on export.
		sort!((x,y)=>compare(a,x.factor,y.factor)<0)(common);
		foreach(c;common){
			budget.spend(); Proof sign;
			auto positive=prove(a.lt(a.real_(0),c.factor),ctx,sign);
			if(!positive&&!prove(a.lt(c.factor,a.real_(0)),ctx,sign)) continue;
			budget.spend(left.length+right.length);
			left[c.left].count-=c.count; right[c.right].count-=c.count;
			auto x=a.region(Op.mul,Sort.real_,left),y=a.region(Op.mul,Sort.real_,right);
			auto law=n.op==Op.lt?(positive?Law.real_lt_cancel_pos:Law.real_lt_cancel_neg):
				(positive?Law.real_le_cancel_pos:Law.real_le_cancel_neg);
			return instanceProof(instantiate(a,law,[c.factor,x,y]),ctx,result);
		}
		return false;
	}
	// A signed polynomial in natural atoms has the form
	// castNZ(positive) - castNZ(negative). Do not require intermediate
	// differences to be natural. Only the final one needs an order proof.
	// Run outside go, which expands embeddings of partial subtraction.
	Proof narrowDifference(Term t,uint ctx){
		auto root=a.view(t);
		if(root.op!=Op.builtin||root.value!=Builtin.addZ) return d.refl(t,ctx);
		struct Pair{ Term pos,neg; Proof change; }
		Pair[uint] memo;
		bool split(Term v,uint depth,out Pair pair){
			if(auto m=v.id in memo){ pair=*m; return true; }
			budget.spend();
			if(depth>=128) return false;
			auto n=a.view(v),zero=a.natural_(0);
			if(a.isNumber(v)){
				auto w=a.number(v);
				bool negative=w.re<Rational(0);
				auto k=a.number(negative?-w:w,Sort.natural);
				pair.pos=negative?zero:k; pair.neg=negative?k:zero;
				pair.change=d.numeric(v,a.sub(pair.pos,pair.neg),ctx);
			}else if(n.op!=Op.builtin) return false;
			else if(n.value==Builtin.castNZ){
				pair.pos=a.at(n.a); pair.neg=zero;
				pair.change=d.rule(instantiate(a,Law.signed_natural_atom,[pair.pos]),[],ctx);
			}else if(n.value==Builtin.mulZ&&a.at(n.a)==a.integer(-1)){
				Pair child; if(!split(a.at(n.b),depth+1,child)) return false;
				auto p=d.congr(v,[d.refl(a.at(n.a),ctx),child.change],ctx);
				auto q=d.rule(instantiate(a,Law.signed_natural_negate,[child.pos,child.neg]),[],ctx);
				pair=Pair(child.neg,child.pos,d.trans(p,q,ctx));
			}else if(n.value==Builtin.addZ||n.value==Builtin.mulZ){
				Pair x,y;
				if(!split(a.at(n.a),depth+1,x)||!split(a.at(n.b),depth+1,y)) return false;
				auto p=d.congr(v,[x.change,y.change],ctx);
				bool sum=n.value==Builtin.addZ;
				auto law=sum?Law.signed_natural_add:Law.signed_natural_mul;
				auto q=d.rule(instantiate(a,law,[x.pos,x.neg,y.pos,y.neg]),[],ctx);
				auto pos=sum?a.add(x.pos,y.pos):a.add(a.mul(x.pos,y.pos),a.mul(x.neg,y.neg));
				auto neg=sum?a.add(x.neg,y.neg):a.add(a.mul(x.pos,y.neg),a.mul(x.neg,y.pos));
				pair=Pair(pos,neg,d.trans(p,q,ctx));
			}else return false;
			memo[v.id]=pair;
			return true;
		}
		Pair pair;
		if(!split(t,0,pair)) return d.refl(t,ctx);
		auto x=go(pair.pos,ctx),y=go(pair.neg,ctx);
		Proof q;
		if(!instanceProof(instantiate(a,Law.embed_NZ_sub,[x.after,y.after]),ctx,q)) return d.refl(t,ctx);
		auto neg=d.congr(a.neg(pair.neg),[d.refl(a.integer(-1),ctx),embeddings.lift(y,Sort.integer,ctx)],ctx);
		auto both=d.congr(pair.change.after,[embeddings.lift(x,Sort.integer,ctx),neg],ctx);
		return d.trans(d.trans(pair.change,both,ctx),q,ctx);
	}
	// A sufficient test for P(n) a^n ≤ Q(n) b^n. Check a small prefix,
	// then prove that the ratio of the two sides can never increase.
	// Compare coefficients of a P(n+1) Q(n) and b P(n) Q(n+1), so
	// neither side has to be divided by a possibly zero expression.
	private bool naturalGrowth(Term t,uint ctx,out Proof result){
		auto cmp=a.view(t);
		if(cmp.op!=Op.builtin||cmp.value!=Builtin.leN) return false;
		enum maxDegree=8, maxWords=16;
		uint fuel=48;
		Term argument(Term v){
			if(!fuel) return Term.init;
			--fuel;
			auto n=a.view(v);
			if(n.op==Op.pow) return argument(a.at(n.a));
			if(n.op!=Op.builtin) return Term.init;
			if(n.value==Builtin.powNN&&a.isNumber(a.at(n.a))&&!a.isNumber(a.at(n.b))) return a.at(n.b);
			if(n.value!=Builtin.mulN&&n.value!=Builtin.addN) return Term.init;
			auto x=argument(a.at(n.a)); return x==Term.init?argument(a.at(n.b)):x;
		}
		auto index=argument(a.at(cmp.b));
		if(index==Term.init) return false;
		auto one=BigInt(1);
		BigInt[] times(BigInt[] x,BigInt[] y){
			auto z=new BigInt[x.length+y.length-1];
			foreach(i,p;x) foreach(j,q;y) z[i+j]+=p*q;
			return z;
		}
		struct Form{ BigInt base; BigInt[] cs; }
		bool collect(Term v,out Form f){
			if(!fuel) return false;
			--fuel; budget.spend();
			auto n=a.view(v);
			if(v==index) f=Form(one,[BigInt(0),one]);
			else if(a.isNumber(v)) f=Form(one,[a.number(v).re.numerator]);
			else if(n.op==Op.builtin&&n.value==Builtin.powNN&&a.at(n.b)==index&&a.isNumber(a.at(n.a)))
				f=Form(a.number(a.at(n.a)).re.numerator,[one]);
			else if(n.op==Op.builtin&&(n.value==Builtin.addN||n.value==Builtin.mulN)){
				Form x,y; if(!collect(a.at(n.a),x)||!collect(a.at(n.b),y)) return false;
				if(n.value==Builtin.addN){
					if(x.base!=y.base) return false;
					f=x; if(y.cs.length>f.cs.length) f.cs.length=y.cs.length;
					foreach(i,c;y.cs) f.cs[i]+=c;
				}else{
					if(x.cs.length+y.cs.length>maxDegree+2) return false;
					f=Form(x.base*y.base,times(x.cs,y.cs));
				}
			}else if(n.op==Op.pow||n.op==Op.builtin&&n.value==Builtin.powNN&&a.isNumber(a.at(n.b))){
				auto k=n.op==Op.pow?BigInt(n.value):a.number(a.at(n.b)).re.numerator;
				Form x; if(k>maxDegree||!collect(a.at(n.a),x)||k.toLong()*(x.cs.length-1)>maxDegree) return false;
				f=Form(one,[one]);
				foreach(i;0..k.toLong()){ f.base*=x.base; f.cs=times(f.cs,x.cs); }
			}else return false;
			if(f.base.uintLength>maxWords) return false;
			foreach(c;f.cs) if(c.uintLength>maxWords) return false;
			return true;
		}
		Form x,y;
		if(!collect(a.at(cmp.a),x)||!collect(a.at(cmp.b),y)) return false;
		// Horner evaluation at n+1, scaling once for the geometric factor.
		BigInt[] advance(Form f){
			auto z=new BigInt[f.cs.length];
			foreach_reverse(c;f.cs){
				foreach_reverse(j;1..z.length) z[j]+=z[j-1];
				z[0]+=c;
			}
			foreach(ref c;z) c*=f.base;
			return z;
		}
		bool dominates(BigInt[] l,BigInt[] r){
			foreach(i,c;l) if(c>r[i]) return false;
			return true;
		}
		for(uint k=0;k<=maxDegree;++k){
			if(x.cs[0]>y.cs[0]) return false;
			auto p=advance(x),q=advance(y);
			if(y.cs[0]>0&&dominates(times(p,y.cs),times(q,x.cs))){
				result=d.growth(t,index,k,ctx); return true;
			}
			x.cs=p; y.cs=q;
		}
		return false;
	}
	// Combine independent lower bounds by monotonicity. Each proposed
	// factor must itself be proved smaller; even a base of zero is safe.
	private bool productBound(Term t,uint ctx,out Proof result){
		auto cmp=a.view(t);
		if(cmp.op!=Op.builtin||cmp.value!=Builtin.leN) return false;
		auto prod=a.view(a.at(cmp.b));
		if(prod.op!=Op.builtin||prod.value!=Builtin.mulN) return false;
		auto x=a.at(prod.a),y=a.at(prod.b),z=a.at(cmp.a),one=a.natural_(1);
		Term lower(Term factor){
			auto n=a.view(factor);
			if(n.op==Op.builtin&&n.value==Builtin.powNN) return a.add(a.at(n.b),one);
			if(n.op==Op.pow&&n.value>0) return a.at(n.a);
			return factor;
		}
		bool attempt(Term u,Term v){
			if(u==x&&v==y) return false;
			return instanceProof(instantiate(a,Law.natural_product_lower,[x,y,u,v,z]),ctx,result);
		}
		auto u=lower(x),v=lower(y);
		return ((u!=x||v!=y)&&attempt(u,v))||(!a.isNumber(y)&&attempt(x,one))||(!a.isNumber(x)&&attempt(one,y));
	}
	// Compare sums of natural monomials in a ring. Expanding only the
	// residual lets the field normalizer cancel common terms, without
	// expanding the actual answer or assuming that subtraction is total.
	private bool naturalOrder(Term t,uint ctx,out Proof result){
		auto cmp=a.view(t);
		if(cmp.op!=Op.builtin||cmp.value!=Builtin.leN) return false;
		auto x=a.at(cmp.a),y=a.at(cmp.b);
		bool sum(Term v){
			auto n=a.view(v);
			return n.op==Op.builtin&&n.value==Builtin.addN;
		}
		if(!sum(x)&&!sum(y)) return false;
		auto p=d.rule(instantiate(a,Law.natural_order_residual,[x,y]),[],ctx);
		auto wide=embeddings.expand(p.after,ctx);
		auto q=go(wide.after,ctx,true);
		if(q.after!=a.boolean(true)) return false;
		result=d.trans(p,d.trans(wide,q,ctx),ctx);
		return true;
	}
	// Comparing sums of logarithms need not introduce approximations.
	// Transport the predicate through exp, but simplify the operands first:
	// the ordinary comparison rules intentionally undo this transformation.
	// Never keep the expanded form unless it decides the original test.
	private bool logOrder(Term t,uint ctx,out Proof result){
		auto n=a.view(t);
		if(n.op!=Op.nonzero&&n.op!=Op.lt&&n.op!=Op.le) return false;
		uint fuel=32,logs;
		bool candidate(Term x){
			if(!fuel) return false;
			--fuel;
			auto m=a.view(x);
			if(a.isNumber(x)) return a.number(x).zero;
			if(m.op==Op.add) return candidate(a.at(m.a))&&candidate(a.at(m.b));
			if(m.op==Op.mul){
				auto c=a.at(m.a),y=a.at(m.b);
				if(!a.isNumber(c)){ c=y; y=a.at(m.a); }
				if(!a.isNumber(c)) return false;
				auto q=a.number(c).re;
				return q.integral&&q.small&&q.integer>=-64&&q.integer<=64&&candidate(y);
			}
			if(m.op!=Op.builtin||m.value!=Builtin.logR) return false;
			++logs;
			auto arg=a.at(m.a);
			return a.isNumber(arg)&&a.number(arg).re>Rational(0);
		}
		auto x=a.at(n.a);
		if(a.sort(x)!=Sort.real_||!candidate(x)) return false;
		Term[] inputs=[x];
		if(n.op!=Op.nonzero){
			auto y=a.at(n.b);
			if(!candidate(y)) return false;
			inputs~=y;
		}
		if(!logs) return false;
		auto law=n.op==Op.nonzero?Law.real_nonzero_via_exp:n.op==Op.lt?Law.real_lt_via_exp:Law.real_le_via_exp;
		auto bridge=instantiate(a,law,inputs);
		Proof[] operands;
		foreach(i;0..a.view(bridge.result).arity){
			auto q=go(a.viewChild(bridge.result,i),ctx,true);
			if(!a.isNumber(q.after)) return false;
			operands~=q;
		}
		auto image=d.congr(bridge.result,operands,ctx),answer=field.literal(image.after,ctx);
		if(a.view(answer.after).op!=Op.boolLit) return false;
		result=d.trans(d.rule(bridge,[],ctx),d.trans(image,answer,ctx),ctx);
		return true;
	}
	private bool differenceRewrite(Term t,uint ctx,out Proof result){
		auto n=a.view(t);
		if(n.op!=Op.builtin||(n.value!=Builtin.nonzeroZ&&n.value!=Builtin.nonzeroQ)) return false;
		auto residual=a.at(n.a),r=a.view(residual),s=a.sort(residual);
		// Equality is stored as nonzero(x-y). Literal folding turns -y into
		// a number, hiding the subtraction pattern from function rules. Restore
		// that pattern only for matching, with checked arithmetic as its bridge.
		auto left=residual,constant=a.number(Number(0),s); bool swapped;
		if(r.op==Op.builtin&&(r.value==Builtin.addZ||r.value==Builtin.addQ)){
			auto x=a.at(r.a),y=a.at(r.b);
			if(a.isNumber(y)){ left=x; constant=y; }
			else if(a.isNumber(x)){ left=y; constant=x; swapped=true; }
			else return false;
		}
		auto right=a.number(-a.number(constant),s),difference=a.sub(left,right);
		if(difference==residual) return false;
		auto candidate=a.viewRebuild(t,[difference]);
		foreach(law;rewrites(n)){
			Proof q;
			if(!attempt(law,candidate,ctx,q)||q.after==t||q.after==candidate) continue;
			auto bridge=d.refl(residual,ctx);
			if(left==residual){
				auto i=instantiate(a,s==Sort.integer?Law.integer_add_unit:Law.rational_add_unit,[left]);
				auto old=i.before; i.before=i.result; i.result=old; i.reversed=true;
				bridge=d.rule(i,[],ctx);
			}else if(swapped) bridge=d.rule(instantiate(a,s==Sort.integer?Law.integer_add_comm:
				Law.rational_add_comm,[constant,left]),[],ctx);
			bridge=d.trans(bridge,d.congr(bridge.after,[d.refl(left,ctx),d.numeric(constant,a.viewChild(difference,1),ctx)],ctx),ctx);
			result=d.trans(d.congr(t,[bridge],ctx),q,ctx); return true;
		}
		return false;
	}
	Proof go(Term t,uint ctx=0,bool probe=false){
		auto k=key(t,ctx,probe);
		auto cached=k<=uint.max?(t.id<roots.length?roots[t.id]:0):memo.get(MemoKey(k,revision(ctx)),uint.max)+1;
		if(cached) return proofs[cached-1];
		if(active.get(k,false)) return d.refl(t,ctx);
		if(!rewritesLeft){ budget.exhausted=true; return d.refl(t,ctx); }
		try{
			if(depth>=128) throw new Limit;
			++depth; scope(exit) --depth;
			budget.spend(); active.set(k,true); scope(exit) active.set(k,false);
			auto n=a.view(t); Proof[] cs;
			// Literal values and variables without assumptions need no rule or
			// premise search. False under assumptions still needs contextual proof.
			if(a.isNumber(t)||n.op==Op.boolLit&&(!ctx||n.value)||n.op==Op.variable&&!ctx){
				auto p=d.refl(t,ctx); memoize(k,p); return p;
			}
			// Reassociation and factoring can immediately undo a step grouping
			// two literals, e.g. (x+a)+b → x+(a+b). In that case let the
			// ordinary bottom-up pass fold the constants before rewriting again.
			bool literalPair(uint id){
				auto v=a.view(a.at(id));
				return v.op==Op.builtin&&v.arity==2&&a.isNumber(a.at(v.a))&&a.isNumber(a.at(v.b));
			}
			bool foldFirst=n.op==Op.builtin&&
				(n.value==Builtin.addN||n.value==Builtin.addZ||n.value==Builtin.addQ)&&
				(literalPair(n.a)||literalPair(n.b));
			// Preserve enclosing identities before their operands change shape.
			if(!foldFirst) foreach(law;earlyRewrites(n)){
				Proof q;
				if(attempt(law,t,ctx,q)&&q.after!=t&&!active.get(key(q.after,ctx,probe),false)){
					auto p=d.trans(q,go(q.after,ctx,probe),ctx); memoize(k,p); return p;
				}
			}
			Proof difference;
			if(splitExponents!=uint.max&&splitPower(t,ctx,difference)){
				auto p=d.trans(difference,go(difference.after,ctx,probe),ctx); memoize(k,p); return p;
			}
			if(differenceRewrite(t,ctx,difference)){
				auto p=d.trans(difference,go(difference.after,ctx,probe),ctx); memoize(k,p); return p;
			}
			// Normalize operands without expanding the difference used by equality.
			if(n.op==Op.nonzero&&a.view(a.at(n.a)).op==Op.add){
				auto residual=a.at(n.a);
				auto operands=d.congr(residual,[go(a.viewChild(residual,0),ctx,probe),go(a.viewChild(residual,1),ctx,probe)],ctx);
				auto comparison=d.congr(t,[operands],ctx);
				if(comparison.after!=t) foreach(law;rewrites(n)){
					if(conditionCount(law)) continue;
					Proof q;
					if(attempt(law,comparison.after,ctx,q)&&q.after!=comparison.after){
						auto p=d.trans(d.trans(comparison,q,ctx),go(q.after,ctx,probe),ctx); memoize(k,p); return p;
					}
				}
				Proof cleared;
				if(field.clearDenominator(comparison.after,ctx,cleared)){
					auto p=d.trans(d.trans(comparison,cleared,ctx),go(cleared.after,ctx,probe),ctx); memoize(k,p); return p;
				}
			}
			// Bound the call stack for deep DAGs without eagerly expanding ordinary inputs.
			if(depth==64) foreach(id;a.viewPostorder(t)) if(id!=t.id) go(a.at(id),ctx,probe);
			Proof p;
			if((n.op==Op.add||n.op==Op.mul)&&(n.a==n.b||a.view(a.at(n.a)).op==n.op||a.view(a.at(n.b)).op==n.op))
				p=associative(t,ctx,probe);
			else if(!probe&&(n.op==Op.mask||n.op==Op.and_||n.op==Op.or_)){
				// Normalize the body with its guard available from the outset.
				// An unconditional pass first repeats large Boolean proof searches.
				auto left=go(a.at(n.a),ctx),right=a.at(n.b);
				p=d.congr(t,[left,d.refl(right,ctx)],ctx);
				auto guard=a.view(left.after);
				// A test that is true assumes nothing: its body is read under the
				// assumptions there are, where a question that is open is known.
				if(guard.op!=Op.boolLit){
					auto c=enter(ctx,left.after,n.op!=Op.or_);
					p=d.trans(p,d.scoped(p.after,go(right,c),ctx),ctx);
				}else if((guard.value!=0)==(n.op!=Op.or_))
					p=d.trans(p,d.congr(p.after,[d.refl(left.after,ctx),go(right,ctx)],ctx),ctx);
			}else{
				foreach(i;0..n.arity) cs~=go(a.viewChild(t,i),ctx,probe);
				p=d.congr(t,cs,ctx);
			}
			auto current=p.after; n=a.view(current);
			auto numeric=field.literal(current,ctx);
			if(numeric.after!=current){ p=d.trans(p,numeric,ctx); memoize(k,p); return p; }
			// A closed numerical inequality has the same proof under every
			// guard. Keep its enclosure arithmetic out of contextual search.
			if(n.op==Op.lt||n.op==Op.le){
				Instance bound; Proof step;
				if(elementary.piComparison(n,bound)&&instanceProof(bound,0,step)){
					auto truth=go(step.after,0,true);
					p=d.trans(p,d.trans(step,truth,0),ctx); memoize(k,p); return p;
				}
			}
			if(current!=t&&differenceRewrite(current,ctx,difference)){
				p=d.trans(p,difference,ctx); p=d.trans(p,go(p.after,ctx,probe),ctx); memoize(k,p); return p;
			}
			auto retracted=embeddings.run(current,ctx);
			if(retracted.after!=current){
				p=d.trans(p,retracted,ctx); p=d.trans(p,go(p.after,ctx,probe),ctx); memoize(k,p); return p;
			}
			if(ctx&&!probe){
				Proof q;
				if(substitute(current,ctx,q)){ p=d.trans(p,q,ctx); memoize(k,p); return p; }
			}
			if(ctx&&!probe&&n.sort==Sort.real_&&!a.isNumber(current)&&zeroSearchRelevant(ctx)){
				auto i=instantiate(a,Law.real_known_zero,[current]); Proof q;
				if(instanceProof(i,ctx,q)){ p=d.trans(p,q,ctx); memoize(k,p); return p; }
			}
			if(!probe&&n.sort==Sort.boolean){
				Proof q;
				if(prove(current,ctx,q)){ p=d.trans(p,q,ctx); memoize(k,p); return p; }
				if(prove(a.not_(current),ctx,q)){
					auto f=d.rule(instantiate(a,Law.bool_false,[current]),[q],ctx);
					p=d.trans(p,f,ctx); memoize(k,p); return p;
				}
			}
			Proof distinct;
			if(!probe&&knownDistinct(current,ctx,distinct)){ p=d.trans(p,distinct,ctx); memoize(k,p); return p; }
			Proof strict;
			if(!probe&&strictBound(current,ctx,strict)){
				p=d.trans(p,strict,ctx); p=d.trans(p,go(p.after,ctx,probe),ctx); memoize(k,p); return p;
			}
			foreach(law;rewrites(n)){
				Proof q;
				if(attempt(law,current,ctx,q)&&q.after!=current){
					p=d.trans(p,q,ctx); p=d.trans(p,go(p.after,ctx,probe),ctx);
					memoize(k,p); return p;
				}
			}
			// The floor of a sum of rationals has the whole summands beside it that
			// the one of these as real numbers has.
			if(!probe&&n.op==Op.builtin&&(n.value==Builtin.floorN||n.value==Builtin.floorR||n.value==Builtin.ceilR)){
				auto x=a.view(a.at(n.a)); Proof wide,shifted; Instance literal;
				if(x.op==Op.builtin&&x.value==Builtin.castQR) wide=embeddings.expand(current,ctx);
				if(wide!=Proof.init&&wide.after!=current&&a.view(a.at(a.view(wide.after).a)).op==Op.add&&(attempt(n.value==Builtin.floorN?Law.natural_floor_shift:n.value==Builtin.floorR?Law.real_floor_shift:Law.real_ceil_shift,wide.after,ctx,shifted)||
					elementary.propose(wide.after,literal)&&instanceProof(literal,ctx,shifted))&&shifted.after!=wide.after){
					p=d.trans(p,d.trans(wide,shifted,ctx),ctx); p=d.trans(p,go(p.after,ctx,probe),ctx); memoize(k,p); return p;
				}
			}
			Proof signed;
			if(negativePower(current,ctx,signed)){ p=d.trans(p,signed,ctx); p=d.trans(p,go(p.after,ctx,probe),ctx); memoize(k,p); return p; }
			// The greater or the lesser of two terms whose order is decided by more
			// than the search for premises, as that of the embeddings of n-1 and n.
			if(!probe&&n.op==Op.builtin&&(n.value==Builtin.maxR||n.value==Builtin.minR)){
				bool taken; foreach(law;n.value==Builtin.maxR?[Law.real_max_right,Law.real_max_left]:[Law.real_min_left,Law.real_min_right]){
					auto i=instantiate(a,law,[a.at(n.a),a.at(n.b)]); auto asked=i.conditions[0].term; auto order=go(asked,ctx);
					if(order.after!=a.boolean(true)){ auto wide=embeddings.expand(asked,ctx); if(wide.after!=asked) order=d.trans(wide,go(wide.after,ctx),ctx); }
					if(order.after!=a.boolean(true)) continue;
					p=d.trans(p,d.rule(i,[order],ctx),ctx); taken=true; break;
				}
				if(taken){ p=d.trans(p,go(p.after,ctx,probe),ctx); memoize(k,p); return p; }
			}
			Proof across;
			if(unitPower(current,ctx,across)){
				p=d.trans(p,across,ctx); p=d.trans(p,go(p.after,ctx,probe),ctx); memoize(k,p); return p;
			}
			if(!probe&&(floorOrder(current,ctx,across)||flooredRest(current,ctx,across)||flooredSum(current,ctx,across)||balancedOrder(current,ctx,across)||floorDifference(current,ctx,across)||!keptFloors&&wholeValue(current,ctx,across))){
				p=d.trans(p,across,ctx); p=d.trans(p,go(p.after,ctx,probe),ctx); memoize(k,p); return p;
			}
			if(!probe&&joinAcross(current,ctx,across)){
				p=d.trans(p,across,ctx); p=d.trans(p,go(p.after,ctx,probe),ctx); memoize(k,p); return p;
			}
			Instance proposal; Proof proposed;
			if(cancelProductComparison(current,ctx,proposed)){
				p=d.trans(p,proposed,ctx); p=d.trans(p,go(p.after,ctx,probe),ctx); memoize(k,p); return p;
			}
			if(powerBound(current,ctx,proposed)){
				p=d.trans(p,proposed,ctx); p=d.trans(p,go(p.after,ctx,probe),ctx); memoize(k,p); return p;
			}
			if((radical.propose(current,proposal)||elementary.propose(current,proposal))&&instanceProof(proposal,ctx,proposed)&&proposed.after!=current){
				p=d.trans(p,proposed,ctx);
				// Fold an algorithm's new operands before recombining its expansion.
				Proof[] operands;
				foreach(i;0..a.view(p.after).arity) operands~=go(a.viewChild(p.after,i),ctx,probe);
				p=d.trans(p,d.congr(p.after,operands,ctx),ctx);
				p=d.trans(p,go(p.after,ctx,probe),ctx); memoize(k,p); return p;
			}
			if(n.op==Op.nonzero||n.op==Op.lt||n.op==Op.le){
				if(logOrder(current,ctx,proposed)){
					p=d.trans(p,proposed,ctx); memoize(k,p); return p;
				}
				auto residual=n.op==Op.nonzero?a.at(n.a):go(a.sub(a.at(n.a),a.at(n.b)),ctx,true).after;
				auto found=predicates.propose(current,residual,proposal,!premiseDepth);
				if(!found&&!field.expandPowers&&field.expandable(residual))
					found=predicates.propose(current,expanded(residual,ctx).after,proposal,!premiseDepth);
				if(found&&instanceProof(proposal,ctx,proposed)&&proposed.after!=current){
					p=d.trans(p,proposed,ctx); p=d.trans(p,go(p.after,ctx,probe),ctx); memoize(k,p); return p;
				}
			}
			Proof bounded;
			if(powerBetween(current,ctx,bounded)){ p=d.trans(p,bounded,ctx); p=d.trans(p,go(p.after,ctx,probe),ctx); memoize(k,p); return p; }
			// What nothing else decides may follow from a known bound that is
			// written with other sides.
			Proof ordered;
			if(!probe&&(knownOrder(current,ctx,ordered)||knownDiscrete(current,ctx,ordered)||literalBound(current,ctx,ordered)||impliedOrder(current,ctx,ordered)||polynomialOrder(current,ctx,ordered)||vanishing(current,ctx,ordered))){ p=d.trans(p,ordered,ctx); memoize(k,p); return p; }
			// Premise normalization must not start another guarded search.
			if(!probe&&(n.op==Op.mask||n.op==Op.and_||n.op==Op.or_)){
				auto c=enter(ctx,a.at(n.a),n.op!=Op.or_);
				auto q=go(a.at(n.b),c,probe);
				if(q.after!=q.before){
					p=d.trans(p,d.scoped(current,q,ctx),ctx);
					p=d.trans(p,go(p.after,ctx,probe),ctx); memoize(k,p); return p;
				}
			}
			if(!probe&&(n.op==Op.and_||n.op==Op.or_)&&d.domain(current,a.at(n.b),ctx).found){
				auto c=enter(ctx,a.at(n.b),n.op==Op.and_),q=go(a.at(n.a),c,probe);
				// Only commute to make progress; partial guards still require definedness.
				if(q.after!=q.before&&guardCost(q.after)<guardCost(q.before)){
					Proof swap;
					auto law=n.op==Op.and_?Law.bool_and_swap:Law.bool_or_swap;
					if(instanceProof(instantiate(a,law,[a.at(n.a),a.at(n.b)]),ctx,swap)){
						p=d.trans(p,swap,ctx); p=d.trans(p,d.scoped(p.after,q,ctx),ctx);
						// Restore the original guard order when the reduced guard is defined.
						if(instanceProof(instantiate(a,law,[a.viewChild(p.after,0),a.viewChild(p.after,1)]),ctx,swap)) p=d.trans(p,swap,ctx);
						p=d.trans(p,go(p.after,ctx,probe),ctx); memoize(k,p); return p;
					}
				}
			}
			auto q=pairs(current,ctx);
			if(q.after==current&&!probe&&!premiseDepth&&removable(current,ctx,ordered)) q=ordered;
			if(q.after==current&&!probe&&!premiseDepth&&joinable(current,ctx,ordered)) q=ordered;
			if(q.after==current) q=errorBasis(current,ctx);
			if(q.after==current&&!probe) q=rootBasis(current,ctx);
			if(q.after==current) q=field.run(current,ctx);
			p=d.trans(p,q,ctx);
			if(q.after!=current) p=d.trans(p,go(p.after,ctx,probe),ctx);
			// Algebraic constants can shrink under expansion, e.g. a root of unity cubed.
			n=a.view(p.after);
			auto algebraic=!field.expandPowers&&(n.op==Op.pow||n.op==Op.add||n.op==Op.mul)&&radical.expandable(p.after);
			if(!field.expandPowers&&(algebraic||((n.op==Op.pow||n.op==Op.add)&&closed(p.after)&&field.expandable(p.after)))){
				q=expanded(p.after,0);
				if((algebraic&&q.after!=p.after)||a.viewPostorder(q.after).length<a.viewPostorder(p.after).length)
					p=d.trans(p,d.trans(q,go(q.after,ctx,probe),ctx),ctx);
			}
			// So can a sum with a product of a sum among its terms whose
			// expansion takes like monomials together, as x·(x+1)-x²: taken
			// where the expansion has fewer summands than the products
			// distributed and is smaller written out, its shared terms counted
			// as often as they occur, so that a product that only distributes
			// is kept. The trial is made where a count in memory finds such
			// monomials and a smaller reading, and the work it takes is given
			// back where it is not taken.
			else if(!field.expandPowers&&n.op==Op.add&&productOfSum(p.after)){
				auto before=budget.remaining,rewrites=rewritesLeft; auto exhausted=budget.exhausted; bool taken; size_t distributed;
				try{
					if(promising(p.after,distributed)&&field.expandable(p.after)){
						q=expanded(p.after,0);
						if(summands(q.after)<distributed&&writtenSize(q.after)<writtenSize(p.after)){
							taken=true;
							p=d.trans(p,d.trans(q,go(q.after,ctx,probe),ctx),ctx);
						}
					}
				}catch(Limit e){ if(taken) throw e; }
				if(!taken){ budget.remaining=before; rewritesLeft=rewrites; budget.exhausted=exhausted; }
			}
			Proof smaller;
			if(compact&&!probe&&!premiseDepth&&!field.expandPowers&&(compacted(p.after,ctx,smaller)||cleared(p.after,ctx,smaller))){ p=d.trans(p,smaller,ctx); p=d.trans(p,go(p.after,ctx,probe),ctx); }
			memoize(k,p); return p;
		}catch(Limit e){ budget.exhausted=true; return d.refl(t,ctx); }
	}
}
