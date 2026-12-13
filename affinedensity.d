module qsym.affinedensity;

import qsym.ir : Arena, Term, Rational, Sort;
import qsym.binding : Bindings, BoundOp, BoundTerm;
import qsym.orbit : Reader;
@safe:

/// Observe a Lebesgue density followed by a weighted affine map. Each
/// successful branch x ↦ c+s*x contributes its source and branch weights
/// at (y-c)/s, divided by |s|. Keep tests on the branch which owns them.
/// Return each constant image once. Its weight is obtained separately
/// by observing the whole kernel at that point, including shared images.
bool affineDensity(Arena a, Bindings b, BoundTerm root, bool tagged, Term axis,
		out Term density, out Rational[] atoms){
	if(b is null||b.context(root)!=b.empty()||a.sort(axis)!=Sort.real_) return false;
	auto reader=Reader(a,b);
	auto row=reader.node(root.id);
	if(row.op!=BoundOp.distributionBind) return false;
	auto source=reader.node(row.a), continuation=reader.node(row.b);
	if(continuation.op!=BoundOp.lambda||source.op!=BoundOp.distributionWeight||
		reader.node(source.b).op!=BoundOp.distributionLebesgue) return false;
	auto weight=reader.node(source.a);
	if(weight.op!=BoundOp.lambda) return false;

	uint budget=512;
	Term scalar(uint id, Term x, uint depth=0){
		if(depth>=40||!budget) return Term.init;
		--budget;
		auto n=reader.node(id);
		if(n.op==BoundOp.scalar) return a.at(n.data);
		if(n.op==BoundOp.variable&&n.data==0) return x;
		if(n.op!=BoundOp.primitive) return Term.init;
		Term[] args;
		foreach(child;[n.a,n.b]) if(child!=uint.max){
			auto v=scalar(child,x,depth+1);
			if(v==Term.init) return Term.init;
			args~=v;
		}
		return a.viewRebuild(a.at(n.data),args,true);
	}
	// Integrating a failed assertion or a rejection contributes no
	// successful points. The caller observes the error mass separately.
	bool empty(uint id,uint depth=0){
		if(depth>=8) return false;
		auto n=reader.node(id);
		if(n.op==BoundOp.distributionZero) return true;
		if(n.op==BoundOp.distributionBind){
			auto fn=reader.node(n.b);
			return fn.op==BoundOp.lambda&&empty(fn.a,depth+1);
		}
		return tagged&&n.op==BoundOp.distributionDirac&&reader.node(n.a).op==BoundOp.distributionZero;
	}
	struct Factor{ uint id; bool test,negate; }
	bool visit(uint id,Factor[] path,uint depth=0){
		if(depth>=24||!budget) return false;
		--budget;
		if(empty(id)) return true;
		auto n=reader.node(id);
		switch(n.op){
			case BoundOp.distributionScale:
				return visit(n.b,path~Factor(n.a),depth+1);
			case BoundOp.distributionAdd:
				return visit(n.a,path,depth+1)&&visit(n.b,path,depth+1);
			case BoundOp.conditional:
				return visit(n.b,path~Factor(n.a,true),depth+1)&&visit(n.c,path~Factor(n.a,true,true),depth+1);
			case BoundOp.distributionDirac:
				Rational offset,slope;
				if(!reader.point(id,tagged?1:0,offset,slope)) return false;
				if(slope.zero){
					foreach(v;atoms) if(v==offset) return true;
					if(atoms.length>=8) return false;
					atoms~=offset;
					return true;
				}
				auto x=a.div(a.sub(axis,a.real_(offset)),a.real_(slope));
				auto w=a.real_((slope<Rational(0)?-slope:slope).inverse);
				foreach_reverse(f;path){
					auto v=scalar(f.id,x);
					if(v==Term.init) return false;
					w=f.test?a.mask(f.negate?a.not_(v):v,w):a.mul(v,w);
				}
				density=density==Term.init?w:a.add(density,w);
				return true;
			default:return false;
		}
	}
	return visit(continuation.a,[Factor(weight.a)])&&density!=Term.init;
}
