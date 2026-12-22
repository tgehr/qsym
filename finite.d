module qsym.finite;
import qsym.binding : Bindings, BoundOp, BoundTerm, BindingResult;
import qsym.ir : Arena, Number, Op, Rational, Sort;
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
bool finiteSupport(Arena arena,Bindings b,BoundTerm root,out WeightedAtom[] support,
		scope bool delegate(uint) @safe definedScalar = null){
	return collect(arena,b,root,support,false,false,definedScalar);
}

/// As finiteSupport, with function literals accepted as values. A lambda
/// is a value even if applying it outside its domain would be undefined.
/// Keep the original functions and their distinct identities. Clients
/// inspecting a lookup must still establish that each application is defined.
bool functionSupport(Arena arena,Bindings b,BoundTerm root,out WeightedAtom[] support){
	return collect(arena,b,root,support,false,true);
}

// Estimate the number of distinct continuations exposed by a prefix
// of sums over literal intervals. This affects only the work allowance
// for a terminal probe. Every bound is still reduced and certified.
private uint nestedRowBudget(Arena a, Bindings b, BoundTerm series){
	import qsym.ir : Builtin;
	auto node(uint x){ return b.node(b.at(x)); }
	uint width(uint test){
		Rational lo,hi;
		bool lower,upper;
		bool cut(uint x){
			auto c=node(x);
			if(c.op!=BoundOp.primitive) return false;
			auto op=a.view(a.at(c.data));
			if(op.op!=Op.builtin) return false;
			auto f=op.value;
			if(f!=Builtin.ltZ&&f!=Builtin.leZ&&f!=Builtin.ltN&&f!=Builtin.leN) return false;
			bool left=node(c.a).op==BoundOp.variable;
			auto i=node(left?c.a:c.b), v=node(left?c.b:c.a);
			Number n;
			if(i.op!=BoundOp.variable||i.data!=0||v.op!=BoundOp.scalar||
				!b.literalNumber(a.at(v.data),n)||!n.re.small) return false;
			auto strict=Rational(f==Builtin.ltZ||f==Builtin.ltN?1:0);
			if(left){
				hi=n.re-strict; upper=true;
				if(f==Builtin.ltN||f==Builtin.leN) lower=true;
			}else{ lo=n.re+strict; lower=true; }
			return true;
		}
		auto t=node(test);
		if(t.op==BoundOp.primitive&&a.view(a.at(t.data)).op==Op.and_){
			if(!cut(t.a)||!cut(t.b)) return 0;
		}else if(!cut(test)) return 0;
		auto n=hi-lo+Rational(1);
		return lower&&upper&&n.small&&n.integer>0&&n.integer<=512?cast(uint)n.integer:0;
	}
	uint count=1, levels;
	auto n=b.node(series);
	while(n.op==BoundOp.distributionSum&&node(n.a).op==BoundOp.lambda){
		auto row=node(node(n.a).a);
		if(row.op!=BoundOp.conditional||node(row.c).op!=BoundOp.distributionZero) break;
		auto size=width(row.a);
		if(!size||size*count>512) break;
		count*=size; ++levels;
		n=node(row.b);
		while(n.op==BoundOp.distributionScale) n=node(n.b);
	}
	// Reuse the small probe budget for each continuation, with at most
	// four times the usual allowance for a single sum.
	return levels<2||count<=8?4096:count<32?count*512:16384;
}

/// The scalar integral under an arbitrary partial score. Its only free
/// variable is the test, which callers may abstract with a lambda.
package BoundTerm scoreQuery(Bindings b,BoundTerm law){
	auto element=b.typePool.view(b.type(law)).fields[0];
	auto testType=b.typePool.function_(element,b.scalarType(Sort.real_));
	auto inner=b.push(b.empty(),testType),test=b.variable(inner,0);
	auto weighted=b.distribution(inner,BoundOp.distributionWeight,[test,b.rename(law,inner,[])]);
	return b.distribution(inner,BoundOp.distributionMass,[weighted]);
}

// A recursive law may retain its original fixed point even when every
// observation reduces. Give the mass solver a fresh arbitrary test h.
// A linear combination of h applied to concrete points describes the
// entire terminal law. Keep the presentation for all other observers.
package bool linearObservation(Arena arena,Bindings b,BoundTerm law,out WeightedAtom[] points,
		scope bool delegate(uint,uint) @safe concrete, BindingResult* trace=null){
	auto ctx=b.empty(),n=b.node(law);
	if(!b.integrateDiscrete()||b.context(law)!=ctx) return false;
	auto op=n.op;
	if(op==BoundOp.distributionBind) n=b.node(b.at(n.a));
	bool kernel=n.op==BoundOp.distributionRetry||
		n.op==BoundOp.apply&&b.node(b.at(n.a)).op==BoundOp.distributionKernel;
	// The primary normalization has already visited inner fixed points.
	// A second search through their enclosing kernel can multiply the
	// iteration budgets before reaching a single test application.
	// Charge occurrences since each call may see a different input.
	uint remaining=512;
	bool affordable(uint id){
		if(!remaining) return false;
		--remaining;
		auto node=b.node(b.at(id));
		foreach(child;[node.a,node.b,node.c])
			if(child!=uint.max&&!affordable(child)) return false;
		return true;
	}
	if(trace && kernel && n.op==BoundOp.apply && b.containsFixed(b.node(b.at(n.a)).a)
			&& !affordable(n.a)) return false;
	// A small speculative probe can also close a mixture, a countable sum or
	// a pushforward. Failure leaves the presentation untouched.
	if(!kernel && (!trace || (op!=BoundOp.distributionAdd && op!=BoundOp.distributionScale &&
		op!=BoundOp.distributionBind && op!=BoundOp.distributionSum && op!=BoundOp.distributionRange &&
		op!=BoundOp.distributionIntegral))) return false;
	auto element=b.typePool.view(b.type(law)).fields[0];
	auto testType=b.typePool.function_(element,b.scalarType(Sort.real_));
	auto inner=b.push(ctx,testType),test=b.variable(inner,0);
	auto query=scoreQuery(b,law);
	// A finite sum can expose a different continuation at each index.
	// Give its scalar probe the same budget as an ordinary mass query.
	// Keep speculative probes of general mixtures and integrals small.
	auto series=law;
	while(b.node(series).op==BoundOp.distributionScale) series=b.at(b.node(series).b);
	// A bounded sum can capture its index in a recursive kernel. Its
	// observation needs the same search as the kernel at each initial
	// state. Retain the short probe for large nested computations.
	bool rows=b.node(series).op==BoundOp.distributionSum||b.node(series).op==BoundOp.distributionRange;
	bool recursive=rows&&b.containsFixed(series.id);
	if(recursive&&!affordable(series.id)) rows=false;
	// A terminal absorption probe specializes each reachable row, then
	// checks its continuation and score. Keep room for those separate
	// checks without increasing the budget of nested or continuous kernels.
	import qsym.absorption : absorptionLimit;
	bool discrete=trace&&kernel&&n.op==BoundOp.apply&&!b.hasContinuous(n.a)&&
		!b.containsFixed(b.node(b.at(n.a)).a);
	auto budget=trace&&rows&&!recursive?nestedRowBudget(arena,b,series):
		discrete?64*absorptionLimit:kernel||rows?4096:512;
	auto result=b.normalize(trace ? b.lambda(query) : query,budget,true);
	if(result.exhausted) return false;
	auto output=result.output.id;
	if(trace){
		auto f=b.node(result.output);
		if(f.op!=BoundOp.lambda) return false;
		*trace=result;
		output=f.a;
	}
	return linearWeights(arena,b,output,(id,w){
		auto x=b.node(b.at(id));
		if(x.op!=BoundOp.apply||x.a!=test.id||!concrete(x.b,0)) return false;
		// Only a closed literal may leave the scope of the test.
		auto value=b.substitute(b.at(x.b),ctx,[b.bottom(ctx,testType)]);
		auto atom=b.distribution(ctx,BoundOp.distributionDirac,[value]);
		points~=WeightedAtom(atom,w);
		return true;
	});
}

/// Read a linear combination of score applications, possibly represented
/// by real variables after specializing a total terminal score.
package bool linearWeights(Arena arena,Bindings b,uint output,
		scope bool delegate(uint,Rational) @safe application){
	enum maxWords=512;
	uint fuel=4096;
	bool visit(uint id,Rational w,uint depth){
		if(!fuel||depth>128||w.words>maxWords) return false;
		--fuel;
		auto x=b.node(b.at(id));
		if(x.op==BoundOp.scalar) return arena.at(x.data)==arena.real_(0);
		if(x.op!=BoundOp.primitive) return application(id,w);
		auto op=arena.view(arena.at(x.data)).op;
		if(op==Op.add) return visit(x.a,w,depth+1)&&visit(x.b,w,depth+1);
		if(op==Op.mul) foreach(swapped;[false,true]){
			auto c=b.node(b.at(swapped?x.b:x.a)); Number v;
			if(c.op==BoundOp.scalar&&b.literalNumber(arena.at(c.data),v)&&v.words<=maxWords)
				return visit(swapped?x.a:x.b,w*v.re,depth+1);
		}
		return false;
	}
	return visit(output,Rational(1),0);
}

/// A common terminal probe for symbolic observation and sampling. The
/// trace uses an arbitrary score. For a flattened mixture it belongs
/// to the outer law, and the score integrates each returned measure.
package bool probeSupport(Arena a, Bindings b, BoundTerm law, bool markers,
        out WeightedAtom[] atoms, BindingResult* proof, out bool flatten) {
    // Only allow closed data. Substituting a dummy test in a captured
    // expression would not establish independence of that test.
    uint fuel = 8192;
    bool closed(uint id,uint depth) {
        if (!fuel || depth > 128) return false;
        --fuel;
        auto n = b.node(b.at(id));
        switch (n.op) {
            case BoundOp.unit, BoundOp.vectorNil, BoundOp.scalar, BoundOp.distributionZero: return true;
            case BoundOp.distributionDirac: return closed(n.a,depth+1);
            case BoundOp.distributionScale, BoundOp.distributionAdd:
                return flatten && closed(n.a,depth+1) && closed(n.b,depth+1);
            case BoundOp.vectorCons, BoundOp.pair: return closed(n.a,depth+1) && closed(n.b,depth+1);
            default: return false;
        }
    }
    // A reduction to the constant zero function proves an empty law.
    // An undefined test or an unresolved summand still fails the probe.
    if (!linearObservation(a,b,law,atoms,&closed,proof)) {
        // Changing a real bind's chart preserves only total final tests.
        // Probe the distribution of measures instead, where an arbitrary
        // partial score may legitimately integrate each returned measure.
        auto root = b.node(law);
        if (markers || root.op != BoundOp.distributionBind ||
            b.type(law) != b.typePool.distribution(b.scalarType(Sort.real_))) return false;
        auto fn = b.node(b.at(root.b));
        if (fn.op != BoundOp.lambda) return false;
        auto body = b.node(b.at(fn.a));
        if (body.op != BoundOp.variable || body.data != 0) return false;
        flatten = true;
        WeightedAtom[] measures;
        if (!linearObservation(a,b,b.at(root.a),measures,&closed,proof) || measures.length>512)
            return false;
        atoms = null;
        foreach (outer; measures) {
            WeightedAtom[] inner;
            if (outer.weight < Rational(0) ||
                !finiteSupport(a,b,b.at(b.node(outer.dirac).a),inner) ||
                inner.length > 512-atoms.length) return false;
            foreach (atom; inner) {
                auto weight = atom.weight * outer.weight;
                if (weight.words > 512) return false;
                atoms ~= WeightedAtom(atom.dirac,weight);
            }
        }
    }
    if (atoms.length>512) return false;
    return true;
}

private bool collect(Arena arena,Bindings b,BoundTerm root,out WeightedAtom[] support,bool observe,bool functions=false,
		scope bool delegate(uint) @safe definedScalar=null){
	// A DAG can describe exponentially many paths. Visit its nodes once,
	// then pass the total incoming weight to each child in reverse postorder.
	Table!(uint,uint) indices,projections;
	WeightedAtom[][] solved;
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
				return b.literalNumber(t,v)||arena.view(t).op==Op.boolLit||
					(definedScalar !is null && definedScalar(id));
			case BoundOp.unit,BoundOp.vectorNil,BoundOp.distributionZero:return true;
			case BoundOp.lambda:return functions;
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
			case BoundOp.distributionRetry,BoundOp.apply:
			case BoundOp.distributionBind,BoundOp.distributionIntegral,BoundOp.distributionSum,BoundOp.distributionRange:{
				// An exact coefficient on a closed leaf can be combined with
				// the weights of all its incoming paths. Solve a shared leaf once.
				if(!observe||solved.length>=64) return false;
				WeightedAtom[] points;
				if(!constantOutcome(arena,b,b.at(id),points)&&!finiteCodomain(arena,b,b.at(id),points)&&
					!linearObservation(arena,b,b.at(id),points,&concrete)) return false;
				projections.set(id,cast(uint)solved.length);
				solved~=points;
				atoms~=id;
				break;
			}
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
	if(!solved.length){
		foreach(id;atoms){
			auto weight=incoming[indices.get(id,uint.max)];
			if(!weight.zero) support~=WeightedAtom(b.at(id),weight);
		}
		return true;
	}
	Table!(uint,uint) emitted;
	WeightedAtom[] points;
	void emit(BoundTerm dirac,Rational weight){
		if(weight.zero) return;
		auto previous=emitted.get(dirac.id,uint.max);
		if(previous!=uint.max) points[previous].weight=points[previous].weight+weight;
		else{
			emitted.set(dirac.id,cast(uint)points.length);
			points~=WeightedAtom(dirac,weight);
		}
	}
	foreach(id;atoms){
		auto weight=incoming[indices.get(id,uint.max)];
		auto i=projections.get(id,uint.max);
		if(i==uint.max) emit(b.at(id),weight);
		else foreach(atom;solved[i]){
			if(atom.weight.words>maxWords) return false;
			emit(atom.dirac,weight*atom.weight);
		}
	}
	foreach(point;points) if(point.weight.words>maxWords) return false;
	foreach(point;points) if(!point.weight.zero) support~=point;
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
	if(op!=BoundOp.distributionBind&&op!=BoundOp.distributionIntegral&&op!=BoundOp.distributionSum&&op!=BoundOp.distributionRange) return false;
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
	auto ctx=b.empty();
	if(b.context(root)!=ctx) return false;
	auto op=b.node(root).op;
	if(op!=BoundOp.distributionBind&&op!=BoundOp.distributionIntegral&&op!=BoundOp.distributionSum&&op!=BoundOp.distributionRange) return false;
	BoundTerm candidate;
	Table!(ulong,bool) seen;
	uint budget=4096;

	// Inspect possible outputs only. A branch emitting no value contributes
	// no candidate, while δ(zeroD(A)) is a genuine distribution-valued point.
	// A bind with the identity continuation flattens exactly one layer.
	bool inspect(uint id,uint flatten,uint depth){
		if(depth>=128||!budget) return false;
		auto key=(cast(ulong)id<<32)|flatten;
		if(seen.contains(key)) return true;
		seen.set(key,true);
		--budget;
		auto n=b.node(b.at(id));
		switch(n.op){
			case BoundOp.distributionZero:return true;
			case BoundOp.distributionScale,BoundOp.distributionWeight:return inspect(n.b,flatten,depth+1);
			case BoundOp.distributionAdd:return inspect(n.a,flatten,depth+1)&&inspect(n.b,flatten,depth+1);
			case BoundOp.conditional:return inspect(n.b,flatten,depth+1)&&inspect(n.c,flatten,depth+1);
			case BoundOp.distributionBind,BoundOp.distributionIntegral,BoundOp.distributionSum,BoundOp.distributionRange:{
				auto fn=b.node(b.at(n.op==BoundOp.distributionBind||n.op==BoundOp.distributionRange?n.b:n.a));
				if(fn.op!=BoundOp.lambda) return false;
				auto body=b.node(b.at(fn.a));
				if(n.op==BoundOp.distributionBind&&body.op==BoundOp.variable&&body.data==0)
					return inspect(n.a,flatten+1,depth+1);
				return inspect(fn.a,flatten,depth+1);
			}
			case BoundOp.distributionDirac:
				if(flatten) return inspect(n.a,flatten-1,depth+1);
				break;
			default:return false;
		}

		uint layers;
		auto ty=b.type(root);
		while(n.op==BoundOp.distributionDirac){
			if(++layers>=128) return false;
			auto view=b.typePool.view(ty);
			if(view.kind!=TypeKind.distribution) return false;
			ty=view.fields[0];
			n=b.node(b.at(n.a));
		}
		BoundTerm d;
		if(n.op==BoundOp.scalar){
			auto literal=arena.at(n.data);
			Number value;
			if(!b.literalNumber(literal,value)&&arena.view(literal).op!=Op.boolLit) return false;
			d=b.scalar(ctx,literal);
		}else if(n.op==BoundOp.distributionZero){
			auto view=b.typePool.view(ty);
			if(view.kind!=TypeKind.distribution) return false;
			d=b.distribution(ctx,BoundOp.distributionZero,[],view.fields[0]);
		}else if(n.op==BoundOp.unit) d=b.tuple(ctx,[]);
		else return false;
		foreach(i;0..layers) d=b.distribution(ctx,BoundOp.distributionDirac,[d]);
		if(candidate!=BoundTerm.init&&candidate!=d) return false;
		candidate=d;
		return true;
	}
	if(!inspect(root.id,0,0)) return false;
	Rational w;
	if(!exactMass(arena,b,root,w)) return false;
	if(!w.zero){
		if(candidate==BoundTerm.init) return false;
		support=[WeightedAtom(candidate,w)];
	}
	return true;
}

/// Resolve a closed terminal observation only when every weight is exact.
bool observedSupport(Arena arena,Bindings b,BoundTerm root,out WeightedAtom[] support){
	import qsym.geometric : geometricEvents;
	return geometricEvents(arena,b,root,support)||collect(arena,b,root,support,true);
}

unittest{
	import qsym.functional:FunctionSyntax;
	import qsym.ir:Session;
	auto session=Session.open(),a=session.arena;
	FunctionSyntax syntax;
	enum base="weightD(λ(x:ℝ).[0≤x∧x≤2],lebesgueD())";
	enum error="bindD("~base~",λ(x:ℝ).δ(zeroD(ℝ)))";
	auto mixture=syntax.run(a,"addD(scaleD(1/2,"~error~"),scaleD(1/4,δ(δ((3:ℝ)))))");
	WeightedAtom[] atoms;
	auto b=mixture.bindings,t=mixture.reduction.output;
	assert(!finiteSupport(a,b,t,atoms));
	assert(observedSupport(a,b,t,atoms)&&atoms.length==2);
	assert(atoms[0].weight.one&&atoms[1].weight==Rational(1)/Rational(4));
	assert(b.node(b.at(b.node(atoms[0].dirac).a)).op==BoundOp.distributionZero);

	// Closing a terminal observation must not reclassify the fixed point
	// as an explicit literal measure inside a larger program.
	auto retry=syntax.run(a,"μ(d:Distribution(ℕ)). 1/2·δ(1)+1/4·δ(2)+1/4·d");
	auto law=retry.reduction.output;
	assert(!finiteSupport(a,retry.bindings,law,atoms));
	assert(observedSupport(a,retry.bindings,law,atoms)&&atoms.length==2);
	assert(atoms[0].weight==Rational(2)/Rational(3)&&atoms[1].weight==Rational(1)/Rational(3));
	assert(!finiteSupport(a,retry.bindings,law,atoms));

	auto lookup=syntax.run(a,"δ(((2:ℕ),λ(i:ℕ).if i<2 then i else undefined(ℕ)))");
	assert(!finiteSupport(a,lookup.bindings,lookup.reduction.output,atoms));
	assert(!observedSupport(a,lookup.bindings,lookup.reduction.output,atoms));
	assert(functionSupport(a,lookup.bindings,lookup.reduction.output,atoms));
	assert(atoms.length==1&&atoms[0].weight.one&&atoms[0].dirac==lookup.reduction.output);
	auto missing=syntax.run(a,"δ(((2:ℕ),undefined(ℕ→ℕ)))");
	assert(!functionSupport(a,missing.bindings,missing.reduction.output,atoms));

	auto flattened=syntax.run(a,"bindD("~error~",λ(d:Distribution(ℝ)).d)");
	assert(observedSupport(a,flattened.bindings,flattened.reduction.output,atoms)&&!atoms.length);
	foreach(source;[
		"bindD("~base~",λ(x:ℝ).if x<1 then δ((1:ℝ)) else δ((2:ℝ)))",
		"bindD(weightD(λ(x:ℝ).1/0,lebesgueD()),λ(x:ℝ).δ((1:ℝ)))",
		"bindD("~base~",λ(x:ℝ).δ(x))"]){
		auto unresolved=syntax.run(a,source);
		assert(!observedSupport(a,unresolved.bindings,unresolved.reduction.output,atoms));
	}
}
