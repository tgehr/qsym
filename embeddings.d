module qsym.embeddings;
import qsym.ir;
import qsym.derive;
import qsym.budget;
import qsym.generated.rules;
import qsym.field:Field;
@safe:

// Pull exact embeddings out of arithmetic, then compare in the source type.
// Literal witnesses are checked by numeric replay; all other steps use laws.
package final class Embeddings{
	private Arena a;
	private Derivation d;
	private Budget budget;
	private Proof[ulong] narrowed,expanded;
	this(Arena a,Derivation d,Budget budget){ this.a=a; this.d=d; this.budget=budget; }
	static bool conversion(Node n){ return n.op==Op.builtin&&n.value>=Builtin.castNZ&&n.value<=Builtin.castRC; }
	Term source(Term t){ while(conversion(a.view(t))) t=a.viewChild(t,0); return t; }
	/// The least sort that has a number.
	static Sort least(Number v){ return !v.im.zero?Sort.complex:!v.re.integral?Sort.rational:v.re<Rational(0)?Sort.integer:Sort.natural; }
	/// A homogeneous proof whose endpoint embeds the smallest available scalar
	/// expression. This runs outside the rewrite loop: expansion of embeddings
	/// remains useful inside real/complex algebra.
	Proof narrow(Term t,uint ctx,uint depth=0){
		auto key=(cast(ulong)ctx<<32)|t.id;
		if(auto p=key in narrowed) return *p;
		auto p=narrowUncached(t,ctx,depth); narrowed[key]=p; return p;
	}
	private Proof narrowUncached(Term t,uint ctx,uint depth){
		budget.spend();
		auto n=a.view(t);
		if(!numeric(n.sort)||n.sort==Sort.natural) return d.refl(t,ctx);
		if(depth>=128) throw new Limit;
		if(a.isNumber(t)){
			auto v=a.number(t),s=least(v);
			return s==n.sort?d.refl(t,ctx):d.numeric(t,a.castTo(a.number(v,s),n.sort),ctx);
		}
		bool candidate=conversion(n)||n.op==Op.add||n.op==Op.mul||n.op==Op.inv||n.op==Op.pow||n.op==Op.mask;
		if(n.op==Op.builtin) switch(cast(Builtin)n.value){
			case Builtin.addZ,Builtin.addQ,Builtin.mulZ,Builtin.mulQ,
				Builtin.powZN,Builtin.powQN,Builtin.powRN,Builtin.powCN,Builtin.powRZ,Builtin.powCZ:candidate=true; break;
			default:break;
		}
		if(!candidate) return d.refl(t,ctx);
		Proof[] children;
		foreach(i;0..n.arity) children~=narrow(a.viewChild(t,i),ctx,depth+1);
		auto p=d.congr(t,children,ctx);
		if(!conversion(n)) p=d.trans(p,contract(p.after,ctx,true),ctx);
		if(!conversion(a.view(p.after))) return d.refl(t,ctx);
		// Each contraction descends one rank. Continue inside that embedding.
		if(conversion(n)) return p;
		auto lower=narrow(a.viewChild(p.after,0),ctx,depth+1);
		return d.trans(p,d.congr(p.after,[lower],ctx),ctx);
	}
	Proof lift(Proof p,Sort target,uint ctx){
		auto t=a.castTo(p.before,target);
		if(a.sort(p.before)==target) return p;
		return d.congr(t,[lift(p,a.sort(a.viewChild(t,0)),ctx)],ctx);
	}
	private Law law(string op)(Sort target){
		switch(target){
			case Sort.integer:return __traits(getMember,Law,"embed_NZ_"~op);
			case Sort.rational:return __traits(getMember,Law,"embed_ZQ_"~op);
			case Sort.real_:return __traits(getMember,Law,"embed_QR_"~op);
			case Sort.complex:
				static if(op=="lt"||op=="le") assert(0);
				else return __traits(getMember,Law,"embed_RC_"~op);
			default:assert(0);
		}
	}
	// This direction is opt-in and used before polynomial identity checking.
	Proof expand(Term t,uint ctx,uint depth=0){
		if(depth>=128) throw new Limit;
		auto key=(cast(ulong)ctx<<32)|t.id;
		if(auto p=key in expanded) return *p;
		auto p=expandUncached(t,ctx,depth); expanded[key]=p; return p;
	}
	private Proof expandUncached(Term t,uint ctx,uint depth){
		budget.spend(); auto n=a.view(t); Proof[] children;
		foreach(i;0..n.arity) children~=expand(a.viewChild(t,i),ctx,depth+1);
		auto p=d.congr(t,children,ctx),u=a.view(p.after);
		if(u.op==Op.builtin&&(u.value==Builtin.expR||u.value==Builtin.expC||u.value==Builtin.powerR)){
			bool power=u.value==Builtin.powerR;
			// Embed and distribute the exponent before looking for an offset;
			// a successor often arrives as a*(n+1), rather than a*n+a.
			Field field;
			Proof algebra(Term term,uint context){
				auto v=a.view(term); Proof[] cs;
				foreach(i;0..v.arity) cs~=algebra(a.viewChild(term,i),context);
				auto q=d.congr(term,cs,context); return d.trans(q,field.run(q.after,context),context);
			}
			field=new Field(a,d,budget,&algebra); field.expandPowers=true;
			Proof[] exponentProofs;
			if(power) exponentProofs~=d.refl(a.viewChild(p.after,0),ctx);
			exponentProofs~=algebra(a.viewChild(p.after,power?1:0),ctx);
			p=d.trans(p,d.congr(p.after,exponentProofs,ctx),ctx);
			auto exponent=a.viewChild(p.after,power?1:0);
			if(power&&a.isNumber(exponent)){
				auto q=a.number(exponent).re;
				if(!q.integral&&(q>Rational(1)||q<Rational(-1))){
					auto whole=Rational(q.numerator/q.denominator,BigInt(1));
					auto split=a.add(a.real_(whole),a.real_(q-whole),true);
					p=d.trans(p,d.congr(p.after,[d.refl(a.viewChild(p.after,0),ctx),d.numeric(exponent,split,ctx)],ctx),ctx);
					exponent=split;
				}
			}
			if(a.view(exponent).op==Op.add){
				Term[] args; Proof[] facts;
				if(power){
					auto base=a.viewChild(p.after,0);
					// Expansion has a positivity premise. Here it is discharged
					// only by exact numeric replay, never by candidate heuristics.
					if(!a.isNumber(base)||a.number(base).re<=Rational(0)) return p;
					args~=base; facts~=d.numeric(a.lt(a.real_(0),base),a.boolean(true),ctx);
				}
				args~=[a.viewChild(exponent,0),a.viewChild(exponent,1)];
				auto law=power?Law.sum_expand_powerR:u.value==Builtin.expR?Law.sum_expand_expR:Law.sum_expand_expC;
				auto step=d.rule(instantiate(a,law,args),facts,ctx);
				return d.trans(d.trans(p,step,ctx),expand(step.after,ctx,depth+1),ctx);
			}
		}
		if(u.op==Op.builtin&&u.value>=Builtin.powNN&&u.value<=Builtin.powCN){
			auto exponent=a.viewChild(p.after,1),e=a.view(exponent);
			if(e.op==Op.builtin&&(e.value==Builtin.addN||e.value==Builtin.mulN)){
				Law selected;
				static foreach(suffix;["NN","ZN","QN","RN","CN"]) if(u.value==__traits(getMember,Builtin,"pow"~suffix))
					selected=e.value==Builtin.addN?__traits(getMember,Law,"sum_add_power_"~suffix):__traits(getMember,Law,"sum_mul_power_"~suffix);
				auto step=d.rule(instantiate(a,selected,[a.viewChild(p.after,0),a.viewChild(exponent,0),a.viewChild(exponent,1)]),[],ctx);
				return d.trans(d.trans(p,step,ctx),expand(step.after,ctx,depth+1),ctx);
			}
		}
		if(!conversion(u)) return p;
		auto child=a.viewChild(p.after,0),v=a.view(child);
		if(a.isNumber(child)) return d.trans(p,d.numeric(p.after,a.number(a.number(child),u.sort),ctx),ctx);
		// The embedding of a mask is the mask of the embedding, so that the
		// embedding goes on into the masked value, as into the summands of
		// [n≠0]·(n+2·2^(n sub 1)-(n sub 1)-2).
		if(v.op==Op.mask){
			Law masked;
			switch(cast(Builtin)u.value){
				case Builtin.castNZ:masked=Law.natural_cast_mask; break;
				case Builtin.castZQ:masked=Law.integer_cast_mask; break;
				case Builtin.castQR:masked=Law.rational_cast_mask; break;
				case Builtin.castRC:masked=Law.real_cast_mask; break;
				default:return p;
			}
			auto step=d.rule(instantiate(a,masked,[a.viewChild(child,0),a.viewChild(child,1)]),[],ctx);
			if(step.before!=p.after) return p;
			return d.trans(p,d.trans(step,expand(step.after,ctx,depth+1),ctx),ctx);
		}
		string op;
		if(v.op==Op.add||v.op==Op.builtin&&(v.value==Builtin.addN||v.value==Builtin.addZ||v.value==Builtin.addQ)) op="add";
		if(v.op==Op.mul||v.op==Op.builtin&&(v.value==Builtin.mulN||v.value==Builtin.mulZ||v.value==Builtin.mulQ)) op="mul";
		if(v.op==Op.pow) op="pow";
		if(v.op==Op.builtin&&v.value>=Builtin.powNN&&v.value<=Builtin.powRN) op="powN";
		if(v.op==Op.builtin&&v.value==Builtin.invQ&&u.sort==Sort.real_) op="inv";
		if(!op.length) return p;
		Law selected;
		static foreach(pair;["NZ","ZQ","QR","RC"]){
			if(cast(Builtin)u.value==__traits(getMember,Builtin,"cast"~pair)){
				static foreach(kind;["add","mul","pow","powN"])
					if(op==kind) selected=__traits(getMember,Law,"sum_expand_"~pair~"_"~kind);
			}
		}
		if(op=="inv") selected=Law.sum_expand_QR_inv;
		Term[] args=[a.viewChild(child,0)];
		if(op=="pow") args~=a.real_(v.value); else if(v.arity==2) args~=a.viewChild(child,1);
		auto step=d.rule(instantiate(a,selected,args),[],ctx);
		if(step.before!=p.after) return p;
		return d.trans(p,d.trans(step,expand(step.after,ctx,depth+1),ctx),ctx);
	}
	/// The embedding of a sum of a lesser sort as the sum of the embeddings
	/// of its summands, through a chain of embeddings: the reverse of what
	/// `narrow` does for a whole sum, for one that is a summand of a sum that
	/// does not descend as a whole. A multiple of such a sum by a number is
	/// the product of the embeddings, so that the number goes to the
	/// summands where the sum is: `x-(n+m)` is `x-n-m`, as `x-(y+z)` is.
	Proof spread(Term t,uint ctx,uint depth=0){
		if(depth>=128) throw new Limit;
		if(!conversion(a.view(t))) return d.refl(t,ctx);
		budget.spend();
		auto p=d.congr(t,[spread(a.viewChild(t,0),ctx,depth+1)],ctx);
		auto u=a.view(p.after),child=a.viewChild(p.after,0),v=a.view(child);
		bool sum(Node w){ return w.op==Op.add||w.op==Op.builtin&&(w.value==Builtin.addN||w.value==Builtin.addZ||w.value==Builtin.addQ); }
		bool product=v.op==Op.mul||v.op==Op.builtin&&(v.value==Builtin.mulN||v.value==Builtin.mulZ||v.value==Builtin.mulQ);
		if(product){
			// One factor a number, the other a sum, each below embeddings or not.
			auto x=a.viewChild(child,0),y=a.viewChild(child,1);
			bool number(Term w){ return a.isNumber(source(w)); }
			if(number(x)==number(y)||!sum(a.view(source(number(x)?y:x)))) return p;
		}else if(!sum(v)) return p;
		Law selected;
		static foreach(pair;["NZ","ZQ","QR","RC"])
			if(cast(Builtin)u.value==__traits(getMember,Builtin,"cast"~pair))
				selected=product?__traits(getMember,Law,"sum_expand_"~pair~"_mul"):__traits(getMember,Law,"sum_expand_"~pair~"_add");
		auto step=d.rule(instantiate(a,selected,[a.viewChild(child,0),a.viewChild(child,1)]),[],ctx);
		if(step.before!=p.after) return p;
		auto parts=d.congr(step.after,[spread(a.viewChild(step.after,0),ctx,depth+1),spread(a.viewChild(step.after,1),ctx,depth+1)],ctx);
		return d.trans(p,d.trans(step,parts,ctx),ctx);
	}
	/// The embedding of a product of a lesser sort as the product of the
	/// embeddings of its factors, through a chain of embeddings: the reverse
	/// of what `narrow` does for a whole product, for one that is a factor
	/// of a product that does not descend as a whole. A real product in ℂ
	/// stays one, where its radicals combine.
	Proof spreadProduct(Term t,uint ctx,uint depth=0){
		if(depth>=128) throw new Limit;
		auto u=a.view(t);
		if(!conversion(u)||u.value==Builtin.castRC) return d.refl(t,ctx);
		budget.spend();
		auto p=d.congr(t,[spreadProduct(a.viewChild(t,0),ctx,depth+1)],ctx);
		auto w=a.view(p.after),child=a.viewChild(p.after,0),v=a.view(child);
		if(!(v.op==Op.mul||v.op==Op.builtin&&(v.value==Builtin.mulN||v.value==Builtin.mulZ||v.value==Builtin.mulQ))||v.arity!=2) return p;
		Law selected;
		static foreach(pair;["NZ","ZQ","QR"])
			if(cast(Builtin)w.value==__traits(getMember,Builtin,"cast"~pair)) selected=__traits(getMember,Law,"sum_expand_"~pair~"_mul");
		auto step=d.rule(instantiate(a,selected,[a.viewChild(child,0),a.viewChild(child,1)]),[],ctx);
		if(step.before!=p.after) return p;
		auto parts=d.congr(step.after,[spreadProduct(a.viewChild(step.after,0),ctx,depth+1),spreadProduct(a.viewChild(step.after,1),ctx,depth+1)],ctx);
		return d.trans(p,d.trans(step,parts,ctx),ctx);
	}
	Proof run(Term t,uint ctx){
		auto n=a.view(t);
		bool integrality=n.op==Op.builtin&&n.value==Builtin.isIntR;
		auto comparison=n.op==Op.nonzero||n.op==Op.lt||n.op==Op.le;
		if(n.op==Op.builtin) switch(cast(Builtin)n.value){
			case Builtin.nonzeroZ,Builtin.nonzeroQ,Builtin.ltZ,Builtin.ltQ,Builtin.leZ,Builtin.leQ:comparison=true; break;
			default:break;
		}
		if(!comparison&&!integrality) return d.refl(t,ctx);
		// Contract the scalar operands together, and keep the result only when
		// the predicate can move to the source type. Ordinary arithmetic retains
		// its existing normal form, including trig period and radical factors.
		Proof[uint] normalized;
		foreach(id;a.viewPostorder(t)){
			budget.spend(); auto u=a.at(id),v=a.view(u);
			if(id!=t.id&&!numeric(v.sort)){ normalized[id]=d.refl(u,ctx); continue; }
			Proof[] children;
			foreach(i;0..v.arity) children~=normalized[a.viewChild(u,i).id];
			auto p=d.congr(u,children,ctx),q=contract(p.after,ctx);
			if(id==t.id){
				if(q.after!=p.after) return d.trans(p,q,ctx);
				auto operand=a.view(a.viewChild(p.after,0));
				// Integer differences may still be necessary for natural equality;
				// their natural embeddings have no reverse expansion to cycle with.
				if(operand.sort==Sort.integer) return p;
				if(integrality&&operand.op==Op.builtin&&operand.value==Builtin.castQR) return p;
				return d.refl(t,ctx);
			}
			normalized[id]=d.trans(p,q,ctx);
		}
		assert(0);
	}
	private Proof contract(Term t,uint ctx,bool narrowing=false){
		auto n=a.view(t),op=n.op,s=n.sort;
		bool indexedNatural,indexedInteger;
		if(op==Op.builtin){
			switch(cast(Builtin)n.value){
				case Builtin.powZN,Builtin.powQN,Builtin.powRN,Builtin.powCN:
					if(!narrowing) return d.refl(t,ctx);
					indexedNatural=true; op=Op.pow; break;
				case Builtin.powRZ,Builtin.powCZ:
					if(!narrowing) return d.refl(t,ctx);
					indexedInteger=true; op=Op.pow; break;
				case Builtin.addZ,Builtin.addQ:op=Op.add; break;
				case Builtin.mulZ,Builtin.mulQ:op=Op.mul; break;
				case Builtin.nonzeroZ,Builtin.nonzeroQ:op=Op.nonzero; break;
				case Builtin.ltZ,Builtin.ltQ:op=Op.lt; break;
				case Builtin.leZ,Builtin.leQ:op=Op.le; break;
				default:return d.refl(t,ctx);
			}
		}
		if(op==Op.nonzero||op==Op.lt||op==Op.le) s=a.sort(a.at(n.a));
		if(rank(s)<=rank(Sort.natural)) return d.refl(t,ctx);
		auto source=s==Sort.integer?Sort.natural:s==Sort.rational?Sort.integer:s==Sort.real_?Sort.rational:Sort.real_;
		auto castFunction=builtin("cast"~suffix(source)~suffix(s));
		Law selected;
		switch(op){
			case Op.add:selected=law!"add"(s); break;
			case Op.mul:selected=law!"mul"(s); break;
			case Op.pow:selected=law!"pow"(s); break;
			case Op.mask:selected=law!"mask"(s); break;
			case Op.nonzero:selected=law!"nonzero"(s); break;
			case Op.lt:selected=law!"lt"(s); break;
			case Op.le:selected=law!"le"(s); break;
			case Op.inv:
				if(s!=Sort.real_&&s!=Sort.complex) return d.refl(t,ctx);
				selected=s==Sort.real_?Law.embed_QR_inv:Law.embed_RC_inv; break;
			default:return d.refl(t,ctx);
		}
		if(indexedNatural) selected=law!"powN"(s);
		if(indexedInteger) selected=s==Sort.real_?Law.embed_QR_powZ:Law.embed_RC_powZ;
		Proof[] children; Term[] bindings; bool embedded;
		foreach(i;0..n.arity){
			budget.spend(); auto child=a.viewChild(t,i),c=a.view(child);
			if(op==Op.mask&&i==0||(indexedNatural||indexedInteger)&&i==1){ children~=d.refl(child,ctx); bindings~=child; continue; }
			if(c.op==Op.builtin&&c.value==castFunction){
				embedded=true; children~=d.refl(child,ctx); bindings~=a.at(c.a);
			}else if(a.isNumber(child)){
				auto v=a.number(child);
				if(!v.im.zero||rank(source)<rank(Sort.rational)&&!v.re.integral||source==Sort.natural&&v.re<Rational(0)) return d.refl(t,ctx);
				auto lower=a.number(v,source),lifted=a.call(castFunction,[lower]);
				children~=d.numeric(child,lifted,ctx); bindings~=lower;
			}else return d.refl(t,ctx);
		}
		if(!embedded&&!narrowing) return d.refl(t,ctx);
		if(op==Op.pow&&!indexedNatural&&!indexedInteger) bindings~=a.real_(n.value);
		auto p=d.congr(t,children,ctx),q=d.rule(instantiate(a,selected,bindings),[],ctx);
		return d.trans(p,q,ctx);
	}
}
