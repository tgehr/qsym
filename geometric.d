module qsym.geometric;
import qsym.types : TypeKind;
import qsym.ir : Arena, Rational, Builtin, Op;
import qsym.binding : Bindings, BoundTerm, BoundOp;
import qsym.finite : WeightedAtom;
import qsym.orbit : Reader, LatticeLaw, power;
import std.algorithm : min, max, swap;

@safe:

// For X,Y independent geometric failure counts, compute
// Pr[a X + b Y ≤ c]. The caller has already bounded a,b,c. For b<0,
// skip the prefix where every Y works. In the remaining half-plane
// the lower bound on Y increases by a every -b steps in X. Sum the
// resulting geometric tails by residue class, without a cutoff.
private Rational below(Rational x,Rational y,long a,long b,long c){
	auto one=Rational(1);
	if(!a&&!b) return Rational(c>=0);
	if(a<=0&&b<=0) return one-below(x,y,-a,-b,-c-1);
	if(a<=0) return below(y,x,b,a,c);
	long start=c<0?0:c/a+1;
	if(!b) return one-power(x,start);
	Rational sum;
	if(b>0){
		auto w=one-x;
		foreach(i;0L..start){
			sum=sum+w*(one-power(y,(c-a*i)/b+1));
			w=w*x;
		}
		return sum;
	}
	auto prefix=power(x,start);
	auto w=(one-x)*prefix;
	foreach(i;start..start-b){
		sum=sum+w*power(y,(a*i-c-b-1)/(-b));
		w=w*x;
	}
	return one-prefix+sum/(one-power(x,-b)*power(y,a));
}

// Intersect a rectangular range with a strip of one arbitrary slope.
// All upper bounds are exclusive. A second independent oblique test
// leaves the original sum untouched.
private struct Region{
	enum inf=long.max;
	long[2] lo,hi=[inf,inf];
	long a,b,lower=-inf,upper=inf;
	bool cut(long u,long v,long c,ref Region[] output){
		if(!u&&!v) { if(c>=0) output~=this; return true; }
		auto copy=this;
		if(!u||!v){
			auto i=u?0:1;
			auto k=u?u:v;
			if(k<0) copy.lo[i]=max(lo[i],c>=0?0:(c+k+1)/k);
			else copy.hi[i]=min(hi[i],c<0?0:c/k+1);
			if(copy.lo[i]<copy.hi[i]) output~=copy;
		}else{
			if(!a){ copy.a=u; copy.b=v; }
			if(u==copy.a&&v==copy.b) copy.upper=min(upper,c+1);
			else if(-u==copy.a&&-v==copy.b) copy.lower=max(lower,-c);
			else return false;
			if(copy.lower<copy.upper) output~=copy;
		}
		return true;
	}
	Rational probability(Rational x,Rational y){
		Rational corner(long i,long j){
			if(i==inf||j==inf) return Rational(0);
			auto shift=a*i+b*j;
			auto top=upper==inf?Rational(1):below(x,y,a,b,upper-1-shift);
			auto bot=lower== -inf?Rational(0):below(x,y,a,b,lower-1-shift);
			return power(x,i)*power(y,j)*(top-bot);
		}
		return corner(lo[0],lo[1])-corner(hi[0],lo[1])-corner(lo[0],hi[1])+corner(hi[0],hi[1]);
	}
}

private struct Decision{
	Reader r;
	uint dimensions;
	uint remaining=256;
	alias Regions=Region[];
	bool total(uint id){
		auto n=r.node(id);
		if(n.op==BoundOp.scalar&&r.a.view(r.a.at(n.data)).op==Op.boolLit) return true;
		Reader.Affine value;
		return r.affine(id,dimensions,value);
	}
	bool certain(uint id,uint depth=0){
		if(depth>=16||!remaining) return false;
		--remaining;
		auto n=r.node(id);
		if(n.op==BoundOp.defined) return total(n.a);
		return n.op==BoundOp.primitive&&r.a.view(r.a.at(n.data)).op==Op.and_&&
			certain(n.a,depth+1)&&certain(n.b,depth+1);
	}
	bool split(uint id,Regions input,out Regions yes,out Regions no,uint depth=0){
		if(depth>=32||!remaining) return false;
		--remaining;
		auto n=r.node(id);
		if(n.op==BoundOp.scalar){
			auto p=r.a.view(r.a.at(n.data));
			if(p.op!=Op.boolLit) return false;
			if(p.value) yes=input; else no=input;
			return true;
		}
		if(n.op!=BoundOp.primitive) return false;
		auto op=r.a.view(r.a.at(n.data));
		if(op.op==Op.not_) return split(n.a,input,no,yes,depth+1);
		if(op.op==Op.and_||op.op==Op.or_){
			Regions left,right,tail;
			if(!split(n.a,input,left,right,depth+1)) return false;
			if(op.op==Op.and_){
				if(!split(n.b,left,yes,tail,depth+1)) return false;
				no=right~tail;
			}else{
				if(!split(n.b,right,tail,no,depth+1)) return false;
				yes=left~tail;
			}
			return yes.length+no.length<=64;
		}
		auto code=op.op==Op.builtin?cast(Builtin)op.value:Builtin.invalid;
		if(op.op==Op.nonzero&&r.node(n.a).op==BoundOp.distributionMass){
			auto d=r.node(r.node(n.a).a);
			if(d.op==BoundOp.distributionZero) no=input;
			else if(d.op==BoundOp.distributionDirac&&total(d.a)) yes=input;
			else return false;
			return true;
		}
		bool ne=code==Builtin.nonzeroZ||op.op==Op.nonzero;
		bool lt=code==Builtin.ltN||code==Builtin.ltZ||op.op==Op.lt;
		if(!ne&&!lt&&code!=Builtin.leN&&code!=Builtin.leZ&&op.op!=Op.le) return false;
		Reader.Affine lhs,rhs;
		if(!r.affine(n.a,dimensions,lhs)||!ne&&!r.affine(n.b,dimensions,rhs)) return false;
		auto a=lhs.slope[0]-rhs.slope[0], b=lhs.slope[1]-rhs.slope[1], c=rhs.offset-lhs.offset;
		bool small(Rational k,long limit){ return k.small&&k.integer>= -limit&&k.integer<=limit; }
		if(!small(a,16)||!small(b,16)||!small(c,128)||input.length>32) return false;
		auto u=a.integer,v=b.integer,k=c.integer-lt;
		foreach(box;input){
			if(ne){
				Regions le;
				if(!box.cut(u,v,k-1,yes)||!box.cut(-u,-v,-k-1,yes)||!box.cut(u,v,k,le)) return false;
				foreach(rest;le) if(!rest.cut(-u,-v,-k,no)) return false;
			}else if(!box.cut(u,v,k,yes)||!box.cut(-u,-v,-k-1,no)) return false;
		}
		return true;
	}
	struct Part{ BoundTerm point; Regions boxes; }
	bool visit(uint id,Regions input,ref Part[] results,uint depth=0){
		if(!input.length) return true;
		if(depth>=24||!remaining||results.length>64) return false;
		--remaining;
		auto n=r.node(id);
		auto b=r.b;
		auto ctx=b.context(b.at(id));
		BoundTerm dirac(BoundTerm x){ return b.distribution(ctx,BoundOp.distributionDirac,[x]); }
		switch(n.op){
			case BoundOp.distributionZero: return true;
			case BoundOp.guard:
				if(!certain(n.a)) return false;
				return visit(n.b,input,results,depth+1);
			case BoundOp.conditional:
				Regions yes,no;
				return split(n.a,input,yes,no)&&visit(n.b,yes,results,depth+1)&&visit(n.c,no,results,depth+1);
			case BoundOp.distributionBind:
				Part[] branches;
				if(r.node(n.b).op!=BoundOp.lambda||!visit(n.a,input,branches,depth+1)) return false;
				foreach(branch;branches){
					// Only substitute a point already proved total throughout
					// its region. The two open indices remain in scope.
					BoundTerm[] values=[branch.point];
					foreach(i;0..dimensions) values~=b.variable(ctx,i);
					auto row=b.substitute(b.at(r.node(n.b).a),ctx,values);
					if(!visit(row.id,branch.boxes,results,depth+1)) return false;
				}
				return true;
			case BoundOp.distributionDirac:
				auto value=r.node(n.a);
				if(value.op==BoundOp.distributionZero){
					results~=Part(b.at(n.a),input);
					return true;
				}
				bool tagged=value.op==BoundOp.distributionDirac;
				if(total(tagged?value.a:n.a)){
					results~=Part(b.at(n.a),input);
					return true;
				}
				Regions yes,no;
				if(!split(tagged?value.a:n.a,input,yes,no)) return false;
				foreach(i,pieces;[no,yes]){
					if(!pieces.length) continue;
					auto x=b.scalar(ctx,r.a.boolean(i!=0));
					results~=Part(tagged?dirac(x):x,pieces);
				}
				return true;
			default:return false;
		}
	}
}

bool geometricEvents(Arena a,Bindings b,BoundTerm root,out WeightedAtom[] support){
	if(!b.integrateDiscrete||b.node(root).op!=BoundOp.distributionSum) return false;
	if(b.context(root)!=b.empty()) return false;
	auto ty=b.typePool.view(b.typePool.view(b.type(root)).fields[0]);
	if(ty.kind==TypeKind.distribution) ty=b.typePool.view(ty.fields[0]);
	if(ty.kind!=TypeKind.boolean) return false;
	Decision d=Decision(Reader(a,b));
	Rational[2] ratios;
	auto weight=Rational(1);
	auto id=root.id;
	while(d.r.node(id).op==BoundOp.distributionSum){
		auto fn=d.r.node(d.r.node(id).a);
		LatticeLaw law;
		if(d.dimensions>=2||fn.op!=BoundOp.lambda||!d.r.draw(fn.a,law,id)||
			law.poisson||law.shape!=1||law.ratio.words>8) return false;
		weight=weight*law.mass;
		ratios[d.dimensions++]=law.ratio;
	}
	if(d.dimensions==2) swap(ratios[0],ratios[1]);
	Decision.Part[] parts;
	if(!d.visit(id,[Region.init],parts)) return false;
	foreach(part;parts){
		BoundTerm point;
		// The only emitted values are Boolean literals, their Diracs,
		// and explicit empty markers. None refers to a summation index.
		auto ctx=b.empty();
		auto n=b.node(part.point);
		if(n.op==BoundOp.distributionZero)
			point=b.distribution(ctx,BoundOp.distributionZero,[],b.typePool.view(b.type(part.point)).fields[0]);
		else{
			auto literal=n.op==BoundOp.distributionDirac?d.r.node(n.a):n;
			if(literal.op!=BoundOp.scalar||a.view(a.at(literal.data)).op!=Op.boolLit) return false;
			point=b.scalar(ctx,a.at(literal.data));
			if(n.op==BoundOp.distributionDirac) point=b.distribution(ctx,BoundOp.distributionDirac,[point]);
		}
		auto atom=b.distribution(ctx,BoundOp.distributionDirac,[point]);
		Rational p;
		foreach(box;part.boxes) p=p+box.probability(ratios[0],ratios[1]);
		if(p.zero) continue;
		size_t i;
		while(i<support.length&&support[i].dirac!=atom) ++i;
		if(i==support.length) support~=WeightedAtom(atom);
		support[i].weight=support[i].weight+p*weight;
	}
	return true;
}
