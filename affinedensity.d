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
					auto v=scalar(a,reader,budget,f.id,[x]);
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

// A new scalar coordinate must not capture an existing free parameter.
package Term closedCoordinate(Arena a,ref Reader reader,ref uint budget,uint id,Term x){
	return scalar(a,reader,budget,id,[x],0,true);
}

private Term scalar(Arena a,ref Reader reader,ref uint budget,uint id,Term[] coords,uint depth=0,bool literals=false){
	if(depth>=40||!budget) return Term.init;
	--budget;
	auto n=reader.node(id);
	if(n.op==BoundOp.scalar){
		Rational q;
		if(literals&&!reader.constant(id,q)) return Term.init;
		return a.at(n.data);
	}
	if(n.op==BoundOp.variable&&n.data<coords.length) return coords[$-1-n.data];
	if(n.op!=BoundOp.primitive) return Term.init;
	Term[] args;
	foreach(child;[n.a,n.b]) if(child!=uint.max){
		auto v=scalar(a,reader,budget,child,coords,depth+1,literals);
		if(v==Term.init) return Term.init;
		args~=v;
	}
	return a.viewRebuild(a.at(n.data),args,true);
}

/// Solve y=Mx+c while accumulating |det M|. The row operations are
/// rational. Bounds cover both matrix growth and the printed expression.
private bool invert(Arena a,Reader.Affine[] rows,Term[] axes,out Term[] x,out Rational jacobian){
	import std.algorithm : swap;
	auto n=rows.length;
	auto rhs=new Term[n];
	jacobian=Rational(1);
	foreach(i,row;rows) rhs[i]=a.sub(axes[i],a.real_(row.offset));
	foreach(i;0..n){
		auto pivot=i;
		while(pivot<n&&rows[pivot].slope[i].zero) ++pivot;
		if(pivot==n) return false;
		if(pivot!=i){
			swap(rows[i],rows[pivot]);
			swap(rhs[i],rhs[pivot]);
		}
		auto v=rows[i].slope[i];
		jacobian=jacobian*(v<Rational(0)?-v:v);
		if(jacobian.words>128) return false;
		foreach(k;i+1..n) rows[i].slope[k]=rows[i].slope[k]/v;
		rhs[i]=a.div(rhs[i],a.real_(v));
		foreach(j;0..n) if(i!=j){
			auto q=rows[j].slope[i];
			if(q.zero) continue;
			foreach(k;i+1..n){
				rows[j].slope[k]=rows[j].slope[k]-q*rows[i].slope[k];
				if(rows[j].slope[k].words>128) return false;
			}
			rhs[j]=a.sub(rhs[j],a.mul(a.real_(q),rhs[i]));
		}
	}
	x=rhs;
	return true;
}

/// Select a full-rank set of output coordinates. Additional coordinates
/// are Dirac measures on their graph. A later density can depend on an
/// earlier draw. Each sees only its own prefix of x.
bool jointAffineDensity(Arena a,Bindings b,BoundTerm root,bool tagged,Term[] axes,
		out Term density,out Term[] graph){
	if(b is null||b.context(root)!=b.empty()||axes.length<2||axes.length>5) return false;
	foreach(axis;axes) if(a.sort(axis)!=Sort.real_) return false;
	auto reader=Reader(a,b);
	auto m=cast(uint)axes.length;
	uint[] weights;
	auto t=root;
	foreach(step;0..20){
		auto node=b.node(t);
		if(node.op!=BoundOp.distributionBind) break;
		auto fn=reader.node(node.b);
		if(fn.op!=BoundOp.lambda) return false;
		if(reader.node(fn.a).op==BoundOp.distributionDirac&&reader.local(reader.node(fn.a).a)){
			// A return of the entire sample can neither permute fields
			// nor flatten a distribution-valued point.
			t=b.at(node.a);
			continue;
		}
		auto d=reader.node(node.a);
		if(d.op==BoundOp.distributionWeight&&reader.node(d.b).op==BoundOp.distributionLebesgue){
			if(weights.length>=m||reader.node(d.a).op!=BoundOp.lambda) return false;
			weights~=reader.node(d.a).a;
			t=b.at(fn.a);
			continue;
		}
		// The translator can bind an arithmetic intermediate before
		// constructing a tuple. Its definedness follows from the real
		// coordinates and affine operations on them.
		auto count=cast(uint)weights.length;
		uint atom;
		if(!reader.leaf(node.a,count,atom)) return false;
		d=reader.node(atom);
		Reader.Affine known;
		if(!reader.affine(d.a,count,known)) return false;
		auto ctx=b.context(t);
		BoundTerm[] args=[b.at(d.a)];
		foreach(i;0..count) args~=b.variable(ctx,i);
		t=b.substitute(b.at(fn.a),ctx,args);
	}
	auto n=cast(uint)weights.length;
	if(!n) return false;
	uint[] likelihood;
	while(b.node(t).op==BoundOp.distributionScale){
		if(likelihood.length>=16) return false;
		likelihood~=b.node(t).a;
		t=b.at(b.node(t).b);
	}
	foreach(k;0..(tagged?2:1)){
		if(b.node(t).op!=BoundOp.distributionDirac) return false;
		t=b.at(b.node(t).a);
	}
	auto rows=new Reader.Affine[m];
	foreach(i;0..m){
		auto field=b.node(t);
		if(field.op!=BoundOp.vectorCons&&field.op!=BoundOp.pair) return false;
		if(!reader.affine(field.a,n,rows[i])) return false;
		// The innermost variable has de Bruijn index zero.
		import std.algorithm : reverse;
		rows[i].slope[0..n].reverse;
		t=b.at(field.b);
	}
	if(b.node(t).op!=BoundOp.vectorNil&&b.node(t).op!=BoundOp.unit) return false;
	Term[] coords;
	Rational det;
	// At most ten minors for five outputs. Inverting a singular
	// minor is harmless, but no density exists in these coordinates
	// unless some minor spans all source directions.
	uint free;
	foreach(mask;1u..1u<<m){
		import core.bitop : popcnt;
		if(popcnt(mask)!=n) continue;
		Reader.Affine[] chosen;
		Term[] values;
		foreach(i;0..m) if(mask&(1u<<i)){
			chosen~=rows[i];
			values~=axes[i];
		}
		if(invert(a,chosen,values,coords,det)){ free=mask; break; }
	}
	if(!free) return false;
	graph=new Term[m];
	foreach(i;0..m) if(!(free&(1u<<i))){
		auto y=a.real_(rows[i].offset);
		foreach(j,x;coords) if(!rows[i].slope[j].zero)
			y=a.add(y,a.mul(a.real_(rows[i].slope[j]),x));
		graph[i]=y;
	}
	density=a.real_(det.inverse);
	uint budget=512;
	foreach(i,id;weights){
		auto w=scalar(a,reader,budget,id,coords[0..i+1]);
		if(w==Term.init) return false;
		density=a.mul(density,w);
	}
	foreach(id;likelihood){
		auto w=scalar(a,reader,budget,id,coords);
		if(w==Term.init) return false;
		density=a.mul(density,w);
	}
	return true;
}

unittest{
	import qsym.functional : FunctionSyntax;
	import qsym.ir : Session;
	auto session=Session.open(),a=session.arena;
	FunctionSyntax syntax;
	enum unit="weightD(λ(x:ℝ).[0≤x∧x≤1],lebesgueD())";
	auto x=a.variable(Sort.real_,0),y=a.variable(Sort.real_,1);
	Term density;
	Term[] graph;
	bool project(string pair){
		auto result=syntax.run(a,"bindD("~unit~",λ(x:ℝ).bindD("~unit~",λ(y:ℝ).δ("~pair~")))");
		return jointAffineDensity(a,result.bindings,result.reduction.output,false,[x,y],density,graph);
	}
	assert(project("x+y,x-y"));
	assert(graph==[Term.init,Term.init]);
	assert(!project("x+y,2*(x+y)"));
	assert(!project("x*y,y"));
	auto line=syntax.run(a,"bindD("~unit~",λ(x:ℝ).δ((4:ℝ),2*x))");
	assert(jointAffineDensity(a,line.bindings,line.reduction.output,false,[x,y],density,graph));
	assert(graph[0]==a.real_(4)&&graph[1]==Term.init);
	auto mixed=syntax.run(a,"bindD("~unit~",λ(x:ℝ).if x<1/2 then δ(x) else δ((3:ℝ)))");
	Rational[] atoms;
	assert(affineDensity(a,mixed.bindings,mixed.reduction.output,false,x,density,atoms));
	assert(atoms==[Rational(3)]);
}
