module qsym.finite;
import qsym.binding : Bindings, BoundOp, BoundTerm;
import qsym.ir : Arena, Number, Op, Rational;
import qsym.table : Table;
import qsym.types : TypeKind;

@safe:

/// An atom of the final measure. Keep its original, typed Dirac term.
struct WeightedAtom{
	BoundTerm dirac;
	Rational weight;
}

/// Read a finite measure on concrete values. This is a terminal observation,
/// never a rewrite of a distribution embedded in a larger term. A partial
/// test can distinguish zero weight at an atom from absence of the atom.
bool finiteSupport(Arena arena,Bindings b,BoundTerm root,out WeightedAtom[] support){
	// A DAG can describe exponentially many paths. Visit its nodes once,
	// then pass the total incoming weight to each child in reverse postorder.
	Table!(uint,uint) indices;
	uint[] order,atoms;
	enum maxNodes=65536, maxWords=512;
	Table!(uint,bool) values;
	bool concrete(uint id,uint depth){
		if(values.contains(id)) return true;
		values.set(id,true);
		if(depth>256) return false;
		auto n=b.node(b.at(id));
		switch(n.op){
			case BoundOp.scalar:
				auto t=arena.at(n.data); Number v;
				return b.literalNumber(t,v)||arena.view(t).op==Op.boolLit;
			case BoundOp.unit,BoundOp.vectorNil,BoundOp.distributionZero:return true;
			case BoundOp.distributionAdd,BoundOp.distributionScale,BoundOp.pair,BoundOp.vectorCons:
				return concrete(n.a,depth+1)&&concrete(n.b,depth+1);
			case BoundOp.distributionDirac:return concrete(n.a,depth+1);
			default:return false;
		}
	}
	bool read(uint id,uint depth){
		if(indices.contains(id)) return true;
		if(depth>256||order.length>=maxNodes) return false;
		auto n=b.node(b.at(id));
		switch(n.op){
			case BoundOp.distributionZero:break;
			case BoundOp.distributionDirac:
				if(!concrete(n.a,0)) return false;
				atoms~=id;
				break;
			case BoundOp.distributionAdd:
				if(!read(n.a,depth+1)||!read(n.b,depth+1)) return false;
				break;
			case BoundOp.distributionScale:
				auto c=b.node(b.at(n.a)); Number v;
				if(c.op!=BoundOp.scalar||!b.literalNumber(arena.at(c.data),v)) return false;
				if(v.words>maxWords||!read(n.b,depth+1)) return false;
				break;
			default:return false;
		}
		indices.set(id,cast(uint)order.length);
		order~=id;
		return true;
	}
	if(!read(root.id,0)) return false;
	auto incoming=new Rational[](order.length);
	incoming[$-1]=Rational(1);
	void send(uint child,Rational w){
		auto slot=indices.get(child,uint.max);
		incoming[slot]=incoming[slot]+w;
	}
	foreach_reverse(i,id;order){
		auto w=incoming[i];
		if(w.words>maxWords) return false;
		auto n=b.node(b.at(id));
		if(n.op==BoundOp.distributionAdd){
			send(n.a,w);
			send(n.b,w);
		}else if(n.op==BoundOp.distributionScale){
			auto c=b.node(b.at(n.a)); Number v;
			b.literalNumber(arena.at(c.data),v);
			send(n.b,w*v.re);
		}
	}
	foreach(id;atoms){
		auto weight=incoming[indices.get(id,uint.max)];
		if(!weight.zero) support~=WeightedAtom(b.at(id),weight);
	}
	return true;
}

private bool exactMass(Arena arena,Bindings b,BoundTerm root,out Rational weight){
	auto mass=b.distribution(b.empty(),BoundOp.distributionMass,[root]);
	auto result=b.normalize(mass,4096,true);
	auto coefficient=b.node(result.output);
	Number w;
	if(result.exhausted||coefficient.op!=BoundOp.scalar||!b.literalNumber(arena.at(coefficient.data),w)) return false;
	weight=w.re;
	return true;
}

/// Unit and Boolean outputs have a known finite support even if the
/// computation producing them involves continuous or countable draws.
private bool finiteCodomain(Arena arena,Bindings b,BoundTerm root,out WeightedAtom[] support){
	auto ty=b.typePool.view(b.type(root));
	if(ty.kind!=TypeKind.distribution) return false;
	auto field=ty.fields[0],kind=b.typePool.view(field).kind;
	if(kind!=TypeKind.boolean&&kind!=TypeKind.unit) return false;
	auto op=b.node(root).op;
	if(op!=BoundOp.distributionBind&&op!=BoundOp.distributionIntegral&&op!=BoundOp.distributionSum) return false;
	auto ctx=b.empty();
	Rational total;
	if(!exactMass(arena,b,root,total)) return false;
	void emitPoint(BoundTerm point,Rational w){
		if(!w.zero) support~=WeightedAtom(b.distribution(ctx,BoundOp.distributionDirac,[point]),w);
	}
	if(kind==TypeKind.unit){
		emitPoint(b.tuple(ctx,[]),total);
		return true;
	}
	auto inner=b.push(ctx,field);
	auto indicator=b.primitive(arena.mask(arena.boolean(true),arena.real_(1)),
		[b.variable(inner,0),b.scalar(inner,arena.real_(1))]);
	auto weighted=b.distribution(ctx,BoundOp.distributionWeight,[b.lambda(indicator),root]);
	Rational yes;
	if(!exactMass(arena,b,weighted,yes)) return false;
	emitPoint(b.scalar(ctx,arena.boolean(false)),total-yes);
	emitPoint(b.scalar(ctx,arena.boolean(true)),yes);
	return true;
}

/// A constant continuation can survive as an integral or sum, for example
/// when a program returns a moment after drawing the underlying sample.
/// Its only possible atom is known. Ask the ordinary mass solver for the
/// coefficient, including all guards and weights. Never assume unit mass.
bool constantOutcome(Arena arena,Bindings b,BoundTerm root,out WeightedAtom[] support){
	auto current=b.node(root);
	if(current.op!=BoundOp.distributionBind&&current.op!=BoundOp.distributionIntegral&&
		current.op!=BoundOp.distributionSum) return false;
	foreach(i;0..128){
		auto id=current.op==BoundOp.distributionBind?current.b:current.a;
		auto fn=b.node(b.at(id));
		if(fn.op!=BoundOp.lambda) return false;
		current=b.node(b.at(fn.a));
		while(current.op==BoundOp.distributionScale) current=b.node(b.at(current.b));
		if(current.op!=BoundOp.distributionBind&&current.op!=BoundOp.distributionIntegral&&
			current.op!=BoundOp.distributionSum) break;
	}
	uint layers;
	while(current.op==BoundOp.distributionDirac){
		current=b.node(b.at(current.a));
		++layers;
	}
	if(layers==0||current.op!=BoundOp.scalar) return false;
	auto literal=arena.at(current.data);
	Number value;
	if(!b.literalNumber(literal,value)&&arena.view(literal).op!=Op.boolLit) return false;
	auto ctx=b.empty();
	Rational w;
	if(!exactMass(arena,b,root,w)) return false;
	if(!w.zero){
		auto d=b.scalar(ctx,literal);
		foreach(i;0..layers) d=b.distribution(ctx,BoundOp.distributionDirac,[d]);
		support=[WeightedAtom(d,w)];
	}
	return true;
}

/// Resolve a closed terminal observation only when every weight is exact.
bool observedSupport(Arena arena,Bindings b,BoundTerm root,out WeightedAtom[] support){
	return finiteSupport(arena,b,root,support)||constantOutcome(arena,b,root,support)||
		finiteCodomain(arena,b,root,support);
}
