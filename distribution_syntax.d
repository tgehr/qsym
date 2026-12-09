module qsym.distribution_syntax;
import qsym.spec:Pattern,TypePattern,pattern;
import std.exception:enforce;
@safe:

// Recognize a joint Lebesgue/Dirac graph over two distinct real axes.
private bool graphForm(Pattern p,out Pattern input,out Pattern mapping,out Pattern target,out Pattern mask){
	if(p.name!="$disintegrate"||p.args[0].name!="$mul") return false;
	auto denominator=p.args[1];
	bool measure(Pattern q){ return q.name=="$distributionApply"&&q.args[0].name=="λ"&&!q.args[0].called; }
	if(!measure(denominator)) return false;
	target=denominator.args[1];
	Pattern base,point;
	bool collect(Pattern q) @safe {
		if(q.name=="$mul") return collect(q.args[0])&&collect(q.args[1]);
		if(measure(q)&&base is null){ base=q; return true; }
		// Adjacent brackets nest, so later masks are guarded by earlier ones.
		if(q.name=="$iverson"){ mask=mask is null?q:pattern("$iverson",[pattern("and",[mask.args[0],q.args[0]])]); return true; }
		if(q.name=="$distributionApply"&&point is null){ point=q; return true; }
		return false;
	}
	if(!collect(p.args[0])||base is null||point is null||base.args[1].name==target.name||
		point.args[1].name!=target.name) return false;
	auto atom=point.args[0];
	if((atom.name!="δ"&&atom.name!="dirac")||atom.args.length!=1) return false;
	input=base.args[1]; mapping=atom.args[0]; return true;
}

private bool inverseForm(Pattern p){
	return p.name=="$radiusForm"||p.name=="$inverseCover"||p.name=="$inversePart";
}

// Distribution application is a scoped form, not a scalar density or function
// application. Lower its single output axis before ordinary elaboration.
string distributionOutputAxis(Pattern root){
	string axis;
	void visit(Pattern p,bool inForm) @safe {
		if(p.binder.length||inverseForm(p)) return;
		if(p.name=="$disintegrate"){
			Pattern input,mapping,target,mask;
			if(inForm&&graphForm(p,input,mapping,target,mask)){
				if(!axis.length) axis=input.name;
				enforce(axis==input.name,"multiple free output axes require explicit distribution binders");
			}
			return;
		}
		if(p.name=="$distributionApply"){
			if(!axis.length) axis=p.args[1].name;
			enforce(axis==p.args[1].name,"multiple free output axes require explicit distribution binders"); return;
		}
		if(p.name=="$if"){ visit(p.args[1],inForm); visit(p.args[2],inForm); return; }
		foreach(a;p.args) visit(a,inForm&&(p.name=="$mul"||p.name=="$add"||p.name=="$neg"));
	}
	visit(root,true); return axis;
}

bool distributionOccurs(Pattern p,string name) @safe {
	bool inType(TypePattern t) @safe {
		if(t is null) return false;
		if(t.dimension !is null&&distributionOccurs(t.dimension,name)) return true;
		if(t.binder!=name&&t.predicate !is null&&distributionOccurs(t.predicate,name)) return true;
		foreach(i,a;t.args){
			if(t.name=="pi"&&i==1&&t.binder==name) continue;
			if(inType(a)) return true;
		}
		return false;
	}
	// A binder scopes over its body, not its own parameter annotation.
	if(inType(p.annotation)) return true;
	if(p.binder==name) return false;
	if(!p.called&&!p.args.length&&p.name==name) return true;
	foreach(a;p.args) if(distributionOccurs(a,name)) return true;
	return false;
}

// Whether a pattern calls or reads the function `name`, outside binders of it.
private bool calls(Pattern p,string name) @safe {
	if(p.binder==name) return false;
	if(p.name==name) return true;
	foreach(a;p.args) if(calls(a,name)) return true;
	return false;
}

Pattern distributionSyntax(Pattern root){
	bool form(Pattern p,string axis) @safe {
		if(p.binder==axis||p.name=="$distribution") return false;
		if(inverseForm(p)) return true;
		if(p.name=="$distributionApply"&&p.args[1].name==axis) return true;
		foreach(a;p.args) if(form(a,axis)) return true;
		return false;
	}
	Pattern lambda(string name,TypePattern ty,Pattern body) @safe {
		auto p=pattern("$lambda",[body]); p.binder=name; p.annotation=ty; return p;
	}
	Pattern typed(Pattern p,TypePattern ty) @safe { auto q=pattern("$ascribe",[p]); q.annotation=ty; return q; }
	// The factors of an integrand over `binder`. A form on that axis may be
	// written inside inner integrals over other axes that it does not mention,
	// as in ∫dy ∫dz μ[y]·ν[z]·δ(y+z)[x]; it is then the source of the outer one.
	Pattern[] integrandFactors(Pattern body,string binder,string output=null) @safe {
		Pattern[] factors;
		bool hasForm(Pattern q) @safe {
			if(q.name=="$distributionApply" || inverseForm(q)) return true;
			foreach(a;q.args) if(hasForm(a)) return true;
			return false;
		}
		bool weightedSource(Pattern q) @safe {
			if(q.name=="$distributionApply") return q.args[1].name==binder;
			if(q.name!="$mul") return false;
			return (!hasForm(q.args[0]) && weightedSource(q.args[1])) ||
				(!hasForm(q.args[1]) && weightedSource(q.args[0]));
		}
		void flatten(Pattern q) @safe {
			// A parenthesized scalar times one form on this axis is a weighted
			// source. A product with another axis still needs to split into its
			// factors so the enclosing integral can extract the correct source.
			bool source=output.length && q.groupedProduct && weightedSource(q) && !distributionOccurs(q,output);
			if(q.name=="$mul" && !source){ flatten(q.args[0]); flatten(q.args[1]); }
			else factors~=q;
		}
		flatten(body);
		foreach(f;factors) if(f.name!="$integral"&&form(f,binder)) return factors;
		Pattern[] result;
		foreach(f;factors){
			if(f.name!="$integral"||!form(f,binder)){ result~=f; continue; }
			Pattern[] kept,moved;
			foreach(g;integrandFactors(f.args[0],binder,output)){
				if(g.name!="$integral"&&form(g,binder)&&!distributionOccurs(g,f.binder)) moved~=g; else kept~=g;
			}
			if(!moved.length||!kept.length){ result~=f; continue; }
			Pattern rest; foreach(g;kept) rest=rest is null?g:pattern("$mul",[rest,g]);
			auto inner=pattern("$integral",[rest]); inner.binder=f.binder; inner.annotation=f.annotation;
			result~=moved; result~=inner;
		}
		return result;
	}
	// The integrand over `binder` with the brackets that integrals in it write
	// on neither their own axes nor the output axis lifted to its top: those
	// that read `binder` stay there, the others are tests of the integral over
	// `binder`, added to `tests`. The same pattern where nothing is lifted.
	Pattern liftBrackets(Pattern body,string binder,string axis,ref Pattern[] tests) @safe {
		Pattern[] factors;
		void flatten(Pattern q) @safe { if(q.name=="$mul"){ flatten(q.args[0]); flatten(q.args[1]); }else factors~=q; }
		flatten(body);
		Pattern[] kept,lifted; bool changed;
		foreach(f;factors){
			if(f.name=="$iverson"&&!distributionOccurs(f,axis)&&!distributionOccurs(f,binder)){ lifted~=f; changed=true; continue; }
			if(f.name=="$integral"&&f.binder!=axis&&f.binder!=binder){
				Pattern[] inner; auto b=liftBrackets(f.args[0],f.binder,axis,inner);
				if(b !is f.args[0]||inner.length){
					foreach(t;inner) if(distributionOccurs(t,binder)) kept~=t; else lifted~=t;
					auto g=pattern("$integral",[b]); g.binder=f.binder; g.annotation=f.annotation;
					kept~=g; changed=true; continue;
				}
			}
			kept~=f;
		}
		if(!changed||!kept.length) return body;
		tests~=lifted;
		Pattern result; foreach(f;kept) result=result is null?f:pattern("$mul",[result,f]);
		return result;
	}
	Pattern delegate(Pattern) @safe expand;
	// The recursions whose bodies are being read, innermost last.
	string[] recursions;
	Pattern delegate(Pattern,string,TypePattern) @safe lowerForm;
	// In the body of a recursion, the sum over `binder` of a term whose
	// brackets read the index: the sum of the term without them where they
	// hold and of zero elsewhere, as a draw is written with `if`.
	Pattern testedSum(Pattern body,string binder,TypePattern annotation,string axis,TypePattern ty) @safe {
		if(!recursions.length) return null;
		Pattern[] factors; Pattern test,rest;
		void flatten(Pattern q) @safe { if(q.name=="$mul"){ flatten(q.args[0]); flatten(q.args[1]); }else factors~=q; }
		flatten(body);
		foreach(f;factors){
			if(f.name=="$iverson"&&distributionOccurs(f,binder)&&!distributionOccurs(f,axis)) test=test is null?f.args[0]:pattern("and",[test,f.args[0]]);
			else rest=rest is null?f:pattern("$mul",[rest,f]);
		}
		if(test is null||rest is null) return null;
		auto t=pattern("$type",[]); t.annotation=ty;
		auto summand=pattern("$if",[expand(test),lowerForm(rest,axis,ty),pattern("zeroD",[t])]);
		return pattern("sumD",[lambda(binder,annotation,summand)]);
	}
	TypePattern expandType(TypePattern t) @safe {
		if(t is null||!t.args.length&&t.predicate is null&&t.dimension is null) return t;
		auto result=new TypePattern(t.name);
		result.binder=t.binder;
		foreach(a;t.args) result.args~=expandType(a);
		if(t.predicate !is null) result.predicate=expand(t.predicate);
		if(t.dimension !is null) result.dimension=expand(t.dimension);
		return result;
	}
	Pattern lower(Pattern p,string axis,TypePattern ty) @safe {
		auto dt=new TypePattern("Distribution",[ty]);
		if(p.name=="$inversePart"){
			enforce(!distributionOccurs(p.args[0],axis),"an inverse source predicate cannot depend on its output axis");
			auto cover=lower(p.args[1],axis,ty);
			return pattern("inversePartD",[expand(p.args[0]),cover.args[0]]);
		}
		if(p.name=="$inverseCover"){
			enforce(ty.name=="Real"||ty.name=="ℝ","inverse Lebesgue coordinates require a real axis");
			Pattern[] branches;
			foreach(coordinate;p.args) branches~=lambda(axis,ty,typed(expand(coordinate),ty));
			return pattern("inverseCoverD",[pattern("$tuple",branches)]);
		}
		if(p.name=="$radiusForm"){
			enforce(ty.name=="Real"||ty.name=="ℝ","inverse Lebesgue coordinates require a real axis");
			enforce(!distributionOccurs(p.args[0],axis),"the inverse chart centre must be independent of its output axis");
			return pattern("radiusImageD",[expand(p.args[0]),lambda(axis,ty,expand(p.args[1]))]);
		}
		if(p.name=="$if"){
			auto guard=expand(p.args[0]);
			if(!distributionOccurs(p.args[0],axis))
				return pattern("$if",[guard,lower(p.args[1],axis,ty),lower(p.args[2],axis,ty)]);
			// An output-dependent branch with an empty alternative filters
			// its sampled source point before continuing. A scalar weight of
			// zero would still require the continuation at the rejected point.
			bool empty(Pattern q){ return q.name=="#" && q.number==0; }
			bool rejectYes=empty(p.args[1]),rejectNo=empty(p.args[2]);
			enforce(rejectYes || rejectNo,"an output-dependent distribution branch needs an empty alternative");
			auto source=lower(p.args[rejectYes?2:1],axis,ty);
			auto zero=lower(p.args[rejectYes?1:2],axis,ty);
			auto keep=pattern("dirac",[new Pattern(axis)]);
			auto row=pattern("$if",[guard,rejectYes?zero:keep,rejectYes?keep:zero]);
			return pattern("bindD",[source,lambda(axis,ty,row)]);
		}
		if(p.name=="$bottom") return typed(expand(p),dt);
		if(p.name=="$disintegrate"){
			Pattern input,mapping,target,mask;
			enforce(graphForm(p,input,mapping,target,mask)&&input.name==axis,"graph disintegration requires its retained axis");
			return typed(expand(p),dt);
		}
		if(p.name=="#"&&p.number==0){ auto t=pattern("$type",[]); t.annotation=ty; return pattern("zeroD",[t]); }
		if(p.name=="$integral"){
			enforce(p.binder!=axis,"an integral shadows the distribution output axis");
			// In the body of a recursion, a bracket written inside integrals whose
			// axes it does not read is a test of the integrals around it: the
			// term is zero where it fails, without reading the recursion there.
			bool reads; foreach(f;recursions) reads|=calls(p.args[0],f);
			if(reads){
				Pattern[] tests; auto body=liftBrackets(p.args[0],p.binder,axis,tests);
				if(body !is p.args[0]||tests.length){
					auto inner=pattern("$integral",[body]); inner.binder=p.binder; inner.annotation=p.annotation;
					if(!tests.length) return lower(inner,axis,ty);
					Pattern test; foreach(t;tests) test=test is null?t.args[0]:pattern("and",[test,t.args[0]]);
					auto t=pattern("$type",[]); t.annotation=ty;
					return pattern("$if",[expand(test),lower(inner,axis,ty),pattern("zeroD",[t])]);
				}
			}
			auto param=expandType(p.annotation);
			// The source is the one factor that is a form on the integration axis:
			// d[y], or a weighted form or sum of forms such as a finite mixture.
			auto factors=integrandFactors(p.args[0],p.binder,axis); size_t selected=size_t.max;
			foreach(i,f;factors) if(form(f,p.binder)){
				enforce(selected==size_t.max,"multiple distributions for one integration axis are unsupported"); selected=i;
			}
			if(selected==size_t.max) foreach(i,f;factors){
				if(!inverseForm(f)||distributionOccurs(f,axis)) continue;
				auto coordinates=f.name=="$inverseCover"?f:f.args[1];
				if(!distributionOccurs(coordinates,p.binder)) continue;
				enforce(selected==size_t.max,"ambiguous inverse coordinates for the integration axis");
				selected=i;
			}
			if(selected==size_t.max){
				// With no source on a discrete axis, the integral is against the
				// counting measure there, as the sum of the forms over the axis.
				auto index=p.annotation is null?"":p.annotation.name;
				if(index=="Int"||index=="ℤ"||index=="Nat"||index=="ℕ"){
					auto tested=testedSum(p.args[0],p.binder,param,axis,ty);
					if(tested !is null) return tested;
					return pattern("sumD",[lambda(p.binder,param,lower(p.args[0],axis,ty))]);
				}
				return pattern("integralD",[lambda(p.binder,param,lower(p.args[0],axis,ty))]);
			}
			enforce(!distributionOccurs(factors[selected],axis),"integration source depending on the output axis is unsupported");
			auto measure=lower(factors[selected],p.binder,param); Pattern rest;
			foreach(i,f;factors) if(i!=selected) rest=rest is null?f:pattern("$mul",[rest,f]);
			enforce(rest !is null,"a distribution-valued integral needs an output form");
			// A native restricted graph retains the predicate and map independently,
			// even when evaluating one of them can fail. Adjacent brackets nest, so
			// several source masks are one predicate guarded from left to right.
			auto base=factors[selected].name=="$distributionApply"?factors[selected].args[0]:null;
			if(base !is null&&base.name=="λ"&&!base.called){
				Pattern predicate,atom; bool graph=true;
				foreach(i,f;factors) if(i!=selected){
					if(f.name=="$iverson"&&!distributionOccurs(f,axis)) predicate=predicate is null?f.args[0]:pattern("and",[predicate,f.args[0]]);
					else if(atom is null&&f.name=="$distributionApply"&&f.args[1].name==axis&&
						(f.args[0].name=="δ"||f.args[0].name=="dirac")&&f.args[0].args.length==1&&!distributionOccurs(f.args[0],axis)) atom=f.args[0];
					else graph=false;
				}
				if(graph&&predicate !is null&&atom !is null){
					auto pred=lambda(p.binder,param,expand(predicate));
					auto map=lambda(p.binder,param,typed(expand(atom.args[0]),ty));
					return typed(pattern("pushforwardOnD",[pred,map]),dt);
				}
			}
			return pattern("bindD",[measure,lambda(p.binder,param,lower(rest,axis,ty))]);
		}
		if(p.name=="$distributionApply"){
			enforce(p.args[1].name==axis,"distribution form has an unbound output axis");
			auto d=p.args[0];
			if(d.name=="λ"&&!d.called&&!d.args.length) return typed(new Pattern("lebesgueD"),dt);
			enforce(!distributionOccurs(d,axis),"distribution source must be independent of its output axis");
			return typed(expand(d),dt);
		}
		if(p.name=="$sum"){
			// A sum of forms is the sum of presentations over ℤ or ℕ; ∑_i δ(i)[x] is
			// the counting measure on ℤ. A bound on the index is a bracket in the term.
			enforce(p.binder!=axis,"a sum shadows the distribution output axis");
			auto index=p.annotation is null?"":p.annotation.name;
			enforce(index=="Int"||index=="ℤ"||index=="Nat"||index=="ℕ","a sum of forms ranges over ℕ or ℤ");
			auto tested=testedSum(p.args[0],p.binder,p.annotation,axis,ty);
			if(tested !is null) return tested;
			return pattern("sumD",[lambda(p.binder,p.annotation,lower(p.args[0],axis,ty))]);
		}
		if(p.name=="$add") return pattern("addD",[lower(p.args[0],axis,ty),lower(p.args[1],axis,ty)]);
		if(p.name=="$neg"){ auto one=new Pattern("#"); one.number=1; return pattern("scaleD",[pattern("$neg",[one]),lower(p.args[0],axis,ty)]); }
		if(p.name=="$mul"){
			auto l=form(p.args[0],axis),r=form(p.args[1],axis);
			enforce(l!=r,"a form product must contain exactly one distribution factor for its output axis");
			auto scalar=p.args[l?1:0],d=p.args[l?0:1];
			// A weight independent of the axis is exactly strict scaling on a Dirac,
			// including when the coefficient or atom is undefined.
			if(d.name=="$distributionApply"&&(d.args[0].name=="δ"||d.args[0].name=="dirac")&&!distributionOccurs(scalar,axis))
				return pattern("scaleD",[expand(scalar),lower(d,axis,ty)]);
			// So, in the body of a recursion, is one on a form that reads the
			// recursion, as a call f(n-1)[x] or a composition of one: as the
			// recursions written with scalings, it scales the distribution.
			// Its brackets are tests: where one fails the term is zero, and the
			// form, which may read the recursion where it is not yet defined,
			// is not read, as in a recursion written with `if`.
			bool reads; foreach(f;recursions) reads|=calls(d,f);
			if(reads&&!distributionOccurs(scalar,axis)){
				Pattern[] factors; Pattern test,rest;
				void split(Pattern q) @safe { if(q.name=="$mul"){ split(q.args[0]); split(q.args[1]); }else factors~=q; }
				split(scalar);
				foreach(q;factors){
					if(q.name=="$iverson") test=test is null?q.args[0]:pattern("and",[test,q.args[0]]);
					else rest=rest is null?q:pattern("$mul",[rest,q]);
				}
				auto body=lower(d,axis,ty);
				if(rest !is null) body=pattern("scaleD",[expand(rest),body]);
				if(test is null) return body;
				auto t=pattern("$type",[]); t.annotation=ty;
				return pattern("$if",[expand(test),body,pattern("zeroD",[t])]);
			}
			// Adjacent brackets nest, so a weight made only of brackets on the axis
			// is one mask guarded from left to right; charts are recognized from
			// that form. Brackets on parameters stay separate factors.
			Pattern[] brackets; bool masks=true;
			void collect(Pattern q) @safe { if(q.name=="$mul"){ collect(q.args[0]); collect(q.args[1]); }else{ brackets~=q; masks=masks&&q.name=="$iverson"&&distributionOccurs(q,axis); } }
			collect(scalar);
			if(masks&&brackets.length>1){
				Pattern predicate; foreach(b;brackets) predicate=predicate is null?b.args[0]:pattern("and",[predicate,b.args[0]]);
				scalar=pattern("$iverson",[predicate]);
			}
			return pattern("weightD",[lambda(axis,ty,expand(scalar)),lower(d,axis,ty)]);
		}
		enforce(false,"unsupported distribution form; expected d[x], a weighted form, or a sum");
		return null;
	}
	lowerForm = (Pattern q,string a,TypePattern t) @safe { return lower(q,a,t); };
	expand = (Pattern p) @safe {
		bool fixed=p.name=="$fix"&&p.binder.length;
		if(fixed) recursions~=p.binder;
		scope(exit) if(fixed) recursions=recursions[0..$-1];
		// Accept old printed charts as sugar for the ordinary positive mask.
		if(p.name=="λ₊"||p.name=="positiveLebesgueD"){
			enforce(!p.args.length,"positive Lebesgue takes no arguments");
			auto y=new Pattern("y"),zero=new Pattern("#");
			auto weight=pattern("$iverson",[pattern("$lt",[zero,y])]);
			return pattern("weightD",[lambda(y.name,new TypePattern("Real"),weight),new Pattern("lebesgueD")]);
		}
		if(p.name=="$distribution") return lower(p.args[0],p.binder,expandType(p.annotation));
		if(p.name=="$integral"){
			Pattern body; foreach(f;integrandFactors(p.args[0],p.binder)) body=body is null?f:pattern("$mul",[body,f]);
			return pattern("massD",[lower(body,p.binder,expandType(p.annotation))]);
		}
		if(p.name=="$disintegrate"){
			Pattern input,mapping,target,mask;
			if(graphForm(p,input,mapping,target,mask)){
				enforce(!distributionOccurs(mapping,target.name),"a graph map cannot depend on its output axis");
				auto realType=new TypePattern("Real"),map=lambda(input.name,realType,expand(mapping));
				if(mask is null) return pattern("graphFibreD",[map,target]);
				enforce(!distributionOccurs(mask,target.name),"a source mask cannot depend on the output axis");
				auto kernel=pattern("maskedGraphD",[lambda(input.name,realType,expand(mask.args[0])),map]);
				return pattern("$apply",[kernel,target]);
			}
			auto d=p.args[1];
			enforce(d.name=="$distributionApply"&&d.args[0].name=="λ","only disintegration with respect to λ[x] is supported");
			auto x=d.args[1];
			return pattern("densityAtD",[lower(p.args[0],x.name,new TypePattern("Real")),x]);
		}
		enforce(!inverseForm(p),"inverse Lebesgue coordinates require an output axis from Λ, ∫ or //λ[y]");
		enforce(p.name!="$distributionApply","distribution applications need a Λ or ∫ binder, or //λ[x]");
		auto q=new Pattern(p.name=="δ"?"dirac":p.name);
		q.annotation=expandType(p.annotation); q.binder=p.binder; q.called=p.called; q.groupedProduct=p.groupedProduct;
		q.number=p.number; q.sort=p.sort; q.variable=p.variable; q.natural=p.natural;
		foreach(a;p.args) q.args~=expand(a);
		return q;
	};
	auto axis=distributionOutputAxis(root);
	if(axis.length){
		auto wrapper=pattern("$distribution",[root]); wrapper.binder=axis; wrapper.annotation=new TypePattern("Real"); root=wrapper;
	}
	return expand(root);
}
