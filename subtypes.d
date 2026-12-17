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
	// same sum, and a part that descended by itself would leave a group of
	// summands below one embedding. Which summands are together in a part
	// depends on nothing but the order in which they happened to be made:
	// the same sum would be written with a group after one computation and
	// without it after another, and a result with a group is not always
	// read back as it was written. So a sum descends as a whole or not at
	// all. Where every summand descends, the sum does so, part by part.
	// Where one does not, no part descends, and a summand that is the
	// embedding of a sum of a lesser sort, or of a multiple of one by a
	// number, is the sum of the embeddings. A product below ℂ is the same
	// with its factors: one that does not descend keeps the others apart,
	// each the embedding of a factor of a lesser sort.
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
		if(n.op!=Op.add&&!grouped(n)||part||!whole(t,ctx,depth,p)) p=role==Role.tried?d.refl(t,ctx):pass(t,ctx,depth,part);
		memo[role][key]=p; return p;
	}
	// A product below ℂ descends as a sum does. A complex product keeps its
	// real factors together where they meet, so that their radicals combine.
	private static bool grouped(Node n){ return n.op==Op.mul&&n.sort!=Sort.complex; }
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
	// The operands first and then the term. Of a sum or a product that
	// stays in its sort the parts are taken as parts, and no summand keeps a
	// sum below its embeddings, and no factor a product.
	private Proof pass(Term t,uint ctx,uint depth,bool part){
		auto n=a.view(t); Proof[] children; bool sum=n.op==Op.add,product=grouped(n);
		foreach(i;0..n.arity){
			auto child=a.viewChild(t,i),c=a.view(child);
			auto q=run(child,ctx,depth+1,(sum||product)&&c.op==n.op&&c.sort==n.sort?Role.part:Role.term);
			if(sum) q=d.trans(q,embeddings.spread(q.after,ctx),ctx);
			if(product) q=d.trans(q,embeddings.spreadProduct(q.after,ctx),ctx);
			children~=q;
		}
		return finish(t,children,ctx,depth,part);
	}
	private Proof finish(Term t,Proof[] children,uint ctx,uint depth,bool part){
		auto n=a.view(t),p=d.congr(t,children,ctx);
		if(n.op==Op.builtin&&n.value==Builtin.floorN){
			auto arg=a.viewChild(p.after,0),z=embeddings.source(arg);
			if(a.sort(z)==Sort.integer){
				auto q=engine.narrowDifference(z,ctx);
				if(q.after!=z){
					auto lifted=embeddings.lift(q,Sort.real_,ctx);
					p=d.trans(p,d.congr(p.after,[lifted],ctx),ctx);
				}
			}
		}
		if(p.after!=t){
			auto q=engine.go(p.after,ctx);
			if(q.after!=p.after&&q.after!=t){
				// What the rewriting leaves of a part is a part only if it is
				// still a sum, or a product.
				auto v=a.view(q.after); auto role=part&&v.op==n.op&&v.sort==n.sort?Role.part:Role.term;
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
