module qsym.subtypes;
import qsym.ir;
import qsym.derive;
import qsym.budget;
import qsym.engine;
import qsym.embeddings;
@safe:

// Give arithmetic inside fixed-signature functions the same embedded normal
// form as arithmetic parsed directly in its smallest scalar type. All proofs
// remain homogeneous; only the public result drops the outer cast chain.
package final class Subtypes{
	private Arena a;
	private Derivation d;
	private Engine engine;
	private Embeddings embeddings;
	private Budget budget;
	// How a term is taken: as a term of its own; as a part of a sum that
	// is tried as a whole, where the part has to descend; or as a part of
	// a sum that stays in its sort.
	private enum Role{ term,tried,part }
	private Proof[ulong][3] memo;
	private bool[ulong][2] active;
	this(Arena a,Derivation d,Engine engine,Embeddings embeddings,Budget budget){
		this.a=a; this.d=d; this.engine=engine; this.embeddings=embeddings; this.budget=budget;
	}
	Proof run(Term t,uint ctx,uint depth=0){ return run(t,ctx,depth,Role.term); }
	// A sum is seen as two operands, each of which may be a part of the
	// same sum, and a part that descends by itself leaves a group of
	// summands below one embedding. Which summands are together in a part
	// depends on nothing but the order in which they happened to be made.
	// The printer writes such a group in parentheses and no embedding, and
	// it is read back as the group that it is where its summands have a
	// sort of their own. A bracket has none: it is read in the sort that is
	// asked for, and a group with a bracket is read as summands of the sum
	// around it. So a sum with a bracket among its summands descends as a
	// whole or not at all. Where every summand descends, the sum does so,
	// part by part. Where one does not, no part descends, and a summand
	// that is the embedding of a sum of a lesser sort is the sum of the
	// embeddings. A sum without a bracket is taken operand by operand.
	private Proof run(Term t,uint ctx,uint depth,Role role){
		auto key=(cast(ulong)ctx<<32)|t.id; bool part=role==Role.part;
		if(auto p=key in memo[role]) return *p;
		if(active[part].get(key,false)) return d.refl(t,ctx);
		if(depth>=128) throw new Limit;
		budget.spend(); active[part][key]=true; scope(exit) active[part].remove(key);
		auto n=a.view(t);
		// Keep ordinary coefficients in arithmetic and function arguments.
		// Embeddings.narrow introduces literal witnesses only when an entire
		// operation can descend; simplify handles a literal public result.
		if(a.isNumber(t)||!n.arity) return d.refl(t,ctx);
		Proof p;
		if(n.op==Op.add&&role==Role.term&&!bracketed(t,n.sort)) p=pass(t,ctx,depth,false,true);
		else if(n.op!=Op.add||part||!whole(t,ctx,depth,p)) p=role==Role.tried?d.refl(t,ctx):pass(t,ctx,depth,part,false);
		memo[role][key]=p; return p;
	}
	// A bracket among the summands of a sum of the sort `sort`, also among
	// those of a sum of a lesser sort below embeddings: a mask of a number
	// or of a lesser sort, by itself or times numbers.
	private bool bracketed(Term t,Sort sort,uint depth=0){
		if(depth>=64) return false;
		auto n=a.view(t);
		if(Embeddings.conversion(n)) return bracketed(a.viewChild(t,0),sort,depth+1);
		bool builtin(Builtin[] fs...){ if(n.op!=Op.builtin) return false; foreach(f;fs) if(n.value==f) return true; return false; }
		if(n.op==Op.add||builtin(Builtin.addN,Builtin.addZ,Builtin.addQ)){
			foreach(i;0..n.arity) if(bracketed(a.viewChild(t,i),sort,depth+1)) return true;
			return false;
		}
		if(n.op==Op.mul||builtin(Builtin.mulN,Builtin.mulZ,Builtin.mulQ)){
			bool found;
			foreach(i;0..n.arity){
				auto c=a.viewChild(t,i); if(a.isNumber(c)) continue;
				auto v=a.view(c);
				if(v.op==Op.add||v.op==Op.builtin&&(v.value==Builtin.addN||v.value==Builtin.addZ||v.value==Builtin.addQ)||!bracketed(c,sort,depth+1)) return false;
				found=true;
			}
			return found;
		}
		return n.op==Op.mask&&(n.sort!=sort||a.isNumber(a.viewChild(t,1)));
	}
	// The sum in a lesser sort: its operands in turn as terms of their
	// own, each of which has to descend.
	private bool whole(Term t,uint ctx,uint depth,out Proof p){
		auto n=a.view(t); Proof[] children;
		foreach(i;0..n.arity){
			auto child=a.viewChild(t,i),c=a.view(child);
			auto q=run(child,ctx,depth+1,c.op==n.op&&c.sort==n.sort?Role.tried:Role.term);
			if(a.isNumber(q.after)?Embeddings.least(a.number(q.after))==n.sort:!Embeddings.conversion(a.view(q.after))) return false;
			children~=q;
		}
		p=finish(t,children,ctx,depth,false);
		return a.isNumber(p.after)||Embeddings.conversion(a.view(p.after));
	}
	// The operands first and then the term. Of a sum with a bracket that
	// stays in its sort the parts are taken as parts, and no summand keeps
	// a sum below its embeddings. With `plain` every operand is a term of
	// its own.
	private Proof pass(Term t,uint ctx,uint depth,bool part,bool plain){
		auto n=a.view(t); Proof[] children; bool sum=n.op==Op.add&&!plain;
		foreach(i;0..n.arity){
			auto child=a.viewChild(t,i),c=a.view(child);
			auto q=run(child,ctx,depth+1,sum&&c.op==n.op&&c.sort==n.sort?Role.part:Role.term);
			if(sum) q=d.trans(q,embeddings.spread(q.after,ctx),ctx);
			children~=q;
		}
		return finish(t,children,ctx,depth,part);
	}
	private Proof finish(Term t,Proof[] children,uint ctx,uint depth,bool part){
		auto n=a.view(t),p=d.congr(t,children,ctx);
		if(p.after!=t){
			auto q=engine.go(p.after,ctx);
			if(q.after!=p.after&&q.after!=t){
				// What the rewriting leaves of a part is a part only if it is still a sum.
				auto v=a.view(q.after); auto role=part&&v.op==Op.add&&v.sort==n.sort?Role.part:Role.term;
				return d.trans(p,d.trans(q,run(q.after,ctx,depth+1,role),ctx),ctx);
			}
		}
		if(numeric(n.sort)&&!a.isNumber(p.after)&&!part){
			auto q=embeddings.narrow(p.after,ctx),lower=embeddings.source(q.after);
			if(a.sort(lower)!=n.sort){
				auto normalized=engine.go(lower,ctx);
				normalized=d.trans(normalized,run(normalized.after,ctx,depth+1),ctx);
				p=d.trans(p,d.trans(q,embeddings.lift(normalized,n.sort,ctx),ctx),ctx);
			}
		}
		return p;
	}
}
