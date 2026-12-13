module qsym.orbit;

import qsym.binding : Bindings, BoundOp, BoundTerm, BoundNode;
import qsym.ir : Arena, Builtin, Number, Op, Rational;
import qsym.types : TypeKind;
import std.conv : to;
@safe:

/// A final measure giving weight initial * ratio^n to origin + stride*n.
/// A nonempty finite interval has count > 0. Zero denotes the full ray.
/// This is a terminal observer. Replacing an intensional distribution
/// inside a partial test could change which zero-weight points it visits.
struct GeometricOrbit{
	Rational origin, stride, initial, ratio;
	long count;

	Rational mass() const{
		auto weight=initial/(Rational(1)-ratio);
		return count?weight*(Rational(1)-power(ratio,count)):weight;
	}
	Rational moment() const{
		auto one=Rational(1);
		auto mean=origin+stride*ratio/(one-ratio);
		// Remove the missing upper tail, which is another shifted ray.
		auto result=mass*mean;
		if(count) result=result-stride*Rational(count)*initial*power(ratio,count)/(one-ratio);
		return result;
	}
	private string index(string x) const{
		auto offset=origin.zero?x:origin<Rational(0)?x~"+"~(-origin).toString:x~"-"~origin.toString;
		if(stride.one) return offset;
		return (origin.zero?offset:"("~offset~")")~"/"~stride.toString;
	}
	private string weight(Rational q,string exponent,bool single=false) const{
		auto base="("~ratio.toString~")";
		if(q==ratio) return base~"^("~exponent~"+1)";
		return (q.one?"":q.toString~"·")~base~"^"~(single||stride.one&&origin.zero?exponent:"("~exponent~")");
	}
	string pmf(string axis,bool normalize=false) const{
		auto i=index(axis);
		if(ratio.zero||count==1) return (normalize||initial.one?"":initial.toString~"·")~"["~axis~"="~origin.toString~"]";
		auto domain=i~"∈ℕ"~(count?"∧"~i~"<"~to!string(count):"");
		auto q=normalize?initial/mass:initial;
		return "["~domain~"]·"~weight(q,i);
	}
	string measure(string axis,bool normalize=false,string[] parameters=null) const{
		import std.algorithm : canFind;
		string i="i";
		while(i==axis||parameters.canFind(i)) i~="'";
		if(ratio.zero||count==1) return (normalize||initial.one?"":initial.toString~"·")~"δ("~origin.toString~")["~axis~"]";
		auto point=(origin.zero?"":origin.toString~"+")~(stride.one?"":stride.toString~"·")~i;
		auto guard=count?"["~i~"<"~to!string(count)~"]·":"";
		auto q=normalize?initial/mass:initial;
		return "∑("~i~":ℕ). "~guard~weight(q,i,true)~"·δ("~point~")["~axis~"]";
	}
	string cdf(string axis,bool normalize=false) const{
		auto guard="["~origin.toString~"≤"~axis~"]";
		if(ratio.zero||count==1) return (normalize||initial.one?"":initial.toString~"·")~guard;
		auto k="⌊"~index(axis)~"⌋+1";
		if(count) k="min("~k~","~to!string(count)~")";
		auto total=initial/(Rational(1)-ratio);
		if(normalize) total=total/mass;
		return (total.one?"":total.toString~"·")~guard~"·(1-("~ratio.toString~")^("~k~"))";
	}
}

private Rational power(Rational q,long n){
	auto result=Rational(1);
	for(;n>0;n>>=1){
		if(n&1) result=result*q;
		if(n>1) q=q*q;
	}
	return result;
}

/// The same progression arises from a shift of a recursively returned
/// point, a tail call advancing the input, or an explicit countable sum.
bool geometricOrbit(Arena a,Bindings b,BoundTerm root,out GeometricOrbit law,uint wrappers=0){
	if(b is null) return false;
	Reader r=Reader(a,b);
	if(!r.read(root.id,law,wrappers,0)) return false;
	return law.stride.integral&&law.stride>Rational(0)&&law.origin.integral&&
		law.initial>Rational(0)&&law.ratio>=Rational(0)&&law.ratio<Rational(1)&&
		law.ratio.words<=128&&law.initial.words<=128&&
		(!law.count||law.count<=4096/law.ratio.words);
}

private struct Reader{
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
	bool linear(uint id,out Rational offset,out Rational scale,uint depth=0){
		if(depth>=32||!budget) return false;
		--budget;
		if(constant(id,offset)) return true;
		if(local(id)){ scale=Rational(1); return true; }
		auto n=node(id);
		if(n.op!=BoundOp.primitive) return false;
		auto op=a.view(a.at(n.data));
		auto code=op.op==Op.builtin?cast(Builtin)op.value:Builtin.invalid;
		if(code>=Builtin.castNZ&&code<=Builtin.castQR) return linear(n.a,offset,scale,depth+1);
		bool add=op.op==Op.add||code==Builtin.addN||code==Builtin.addZ||code==Builtin.addQ;
		bool mul=op.op==Op.mul||code==Builtin.mulN||code==Builtin.mulZ||code==Builtin.mulQ;
		if(!add&&!mul) return false;
		Rational x,y,s,t;
		if(!linear(n.a,x,s,depth+1)||!linear(n.b,y,t,depth+1)) return false;
		if(add){ offset=x+y; scale=s+t; }
		else if(s.zero||t.zero){ offset=x*y; scale=x*t+y*s; }
		else return false;
		return offset.words<=128&&scale.words<=128;
	}
	bool point(uint id,uint wrappers,out Rational offset,out Rational scale){
		foreach(i;0..wrappers+1){
			auto n=node(id);
			if(n.op!=BoundOp.distributionDirac) return false;
			id=n.a;
		}
		return linear(id,offset,scale);
	}
	bool factor(uint id,out Rational weight,out uint body){
		auto n=node(id);
		weight=Rational(1); body=id;
		if(n.op!=BoundOp.distributionScale) return true;
		body=n.b;
		return constant(n.a,weight);
	}
	bool series(uint id,out Rational p,out Rational q){
		auto n=node(id);
		p=Rational(1);
		if(n.op!=BoundOp.primitive) return false;
		if(a.view(a.at(n.data)).op==Op.mul){
			if(constant(n.a,p)) n=node(n.b);
			else if(constant(n.b,p)) n=node(n.a);
			else return false;
		}
		if(n.op!=BoundOp.primitive) return false;
		auto op=a.view(a.at(n.data));
		return op.op==Op.builtin&&op.value==Builtin.powRN&&local(n.b)&&natural(n.b)&&constant(n.a,q);
	}
	bool row(uint id,ref GeometricOrbit law,uint wrappers){
		auto n=node(id);
		if(n.op!=BoundOp.distributionScale||!series(n.a,law.initial,law.ratio)) return false;
		id=n.b;
		// A successful projection may flatten one layer of point masses.
		n=node(id);
		if(n.op==BoundOp.distributionBind&&node(n.b).op==BoundOp.lambda&&local(node(n.b).a)){
			id=n.a; ++wrappers;
		}
		n=node(id);
		if(n.op==BoundOp.conditional&&node(n.c).op==BoundOp.distributionZero){
			auto test=node(n.a); Rational upper;
			if(test.op!=BoundOp.primitive||!local(test.a)||!constant(test.b,upper)||!upper.small||
				upper.integer<0||upper.integer>4096) return false;
			auto op=a.view(a.at(test.data));
			if(op.op!=Op.builtin||op.value!=Builtin.leN&&op.value!=Builtin.ltN) return false;
			law.count=upper.integer+(op.value==Builtin.leN);
			if(law.count==0) return false;
			id=n.b;
		}
		return point(id,wrappers,law.origin,law.stride);
	}
	bool read(uint id,out GeometricOrbit law,uint wrappers,uint depth){
		if(depth>24) return false;
		auto root=node(id);
		if(root.op==BoundOp.distributionScale){
			Rational weight;
			if(!constant(root.a,weight)||!read(root.b,law,wrappers,depth+1)) return false;
			law.initial=weight*law.initial;
			return true;
		}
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
