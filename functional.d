module qsym.functional;
import qsym.syntax_stack : syntaxDepthLimit, needsSyntaxStack, onSyntaxStack, withSyntaxStack;
import qsym.ir;
import qsym.binding;
import qsym.distribution_syntax:distributionSyntax,distributionOutputAxis,distributionOccurs;
import qsym.types:TypeId,TypeView,TypeKind,TypePool,Dimension;
import qsym.text:Syntax,scalarSymbol;
import qsym.spec:Parser,Pattern,TypePattern,Parameter,parseSort,isConstructor,elaborate,pattern;
import qsym.table:Table;
import qsym.simplify:Result,Options,simplify;
import qsym.domain:simplifyDomain;
import qsym.proof:leanExportHeader,ScalarClaims,exportLean,exportDomainLean;
import std.conv:to;
import std.exception:enforce;
import std.string:replace;
@safe:

/// A bind spine ending in a total tuple that keeps every draw. Each
/// retained field can name the draw in the rest of the kernel. Other
/// fields remain conditional point masses, even if they use a draw twice.
private struct RetainedFields {
	BoundTerm[] draws, fields;
	size_t[] slots;

	bool read(Bindings b, BoundTerm d) {
		auto n=b.node(d);
		while(n.op==BoundOp.distributionBind){
			auto k=b.node(b.at(n.b));
			if(k.op!=BoundOp.lambda) return false;
			draws~=b.at(n.a);
			n=b.node(b.at(k.a));
		}
		if(!draws.length||n.op!=BoundOp.distributionDirac) return false;
		auto point=b.node(b.at(n.a));
		while(point.op==BoundOp.vectorCons||point.op==BoundOp.pair){
			fields~=b.at(point.a);
			point=b.node(b.at(point.b));
		}
		if((point.op!=BoundOp.vectorNil&&point.op!=BoundOp.unit)||fields.length<2||!b.totalCell(b.at(n.a))) return false;
		// Read the coordinates from left to right. Choose the first
		// occurrence of a draw and retain the original order of the binds.
		foreach(i,x;fields){
			auto value=b.node(x);
			auto left=draws.length-slots.length;
			if(left&&value.op==BoundOp.variable&&value.data==left-1) slots~=i;
			else foreach(j;0..left) if(b.depends(x,cast(uint)j)) return false;
		}
		return slots.length==draws.length;
	}

	static string suffix(size_t i){
		immutable string[10] digits=["₀","₁","₂","₃","₄","₅","₆","₇","₈","₉"];
		return (i<10?"":suffix(i/10))~digits[i%10];
	}
}

/// Share a unary call's parentheses with a type ascription or a tuple.
/// Keep nested tuples grouped. Only Dirac can elide an outer Unit.
string unaryCall(string callee,string argument){
	if(argument=="()"&&(callee=="δ"||callee=="dirac")) return callee~"()";
	string field(string s,bool tuple){
		if(s.length<=2||s[0]!='('||s[$-1]!=')') return s;
		size_t depth,start=1;
		bool typed;
		string result;
		foreach(i,c;s){
			if(c=='('||c=='['||c=='{') ++depth;
			if(c==')'||c==']'||c=='}'){
				if(!depth||(--depth==0&&i+1<s.length)) return s;
			}
			if(depth!=1) continue;
			if(c==':') typed=true;
			if(c==','){
				if(!tuple) return s;
				result~=field(s[start..i],false)~",";
				start=i+1;
			}
		}
		if(start>1) return result~field(s[start..$-1],false);
		return typed?s[1..$-1]:s;
	}
	return callee~"("~field(argument,true)~")";
}

struct FunctionVariable{ string name; TypeId type; }
struct FunctionResult{
	Bindings bindings;
	BoundTerm original;
	BindingResult reduction;
	Result scalar;
	Term scalarInput;
	bool scalarOnly,lowered,domainQuery;
	string outputAxis;
	private bool deepSource;
	@property bool exhausted(){ return reduction.exhausted||scalar.exhausted; }
}
struct FunctionAssumption{ FunctionResult origin; Term term; }
struct FunctionSyntax{
	Syntax scalar;
	TypePool pool;
	FunctionVariable[] functions;
	IntegrationLevel integration;
	/// Keep binary sums and products in elaboration order in the certificate
	/// input. This lets a frontend prove a direct interpretation lemma before
	/// applying the ordinary simplifier, even when the arena is shared.
	bool preserveInputOrder;
	/// Leave out the rules of the last stage, which write a normal form shorter
	/// in ways that the observations of laws and of loops do not read.
	bool unfinished;
	private void init(){ if(pool is null) pool=new TypePool; }
	private TypeId scalarType(Sort sort){
		init();
		final switch(sort){
			case Sort.natural:return pool.primitive(TypeKind.natural);
			case Sort.integer:return pool.primitive(TypeKind.integer);
			case Sort.rational:return pool.primitive(TypeKind.rational);
			case Sort.real_:return pool.primitive(TypeKind.real_);
			case Sort.complex:return pool.primitive(TypeKind.complex);
			case Sort.boolean:return pool.primitive(TypeKind.boolean);
			case Sort.density,Sort.measure:throw new Exception("unsupported function scalar type");
		}
	}
	private bool scalarSort(TypeId t,out Sort sort){ init(); return pool.scalarSort(t,sort); }
	private Dimension dimension(Pattern p,string[] locals=[],Parameter[] parameters=null,TypeId[] localTypes=[]){
		if(p.name=="#"){ enforce(p.number>=0,"negative vector dimension"); return Dimension.literal(cast(ulong)p.number); }
		if(p.name=="$add"||p.name=="$mul"||p.name=="$pow")
			return Dimension.binary(p.name=="$add"?"+":p.name=="$mul"?"*":"^",dimension(p.args[0],locals,parameters,localTypes),dimension(p.args[1],locals,parameters,localTypes));
		enforce(!p.called&&!p.args.length,"dimensions require total natural literals, parameters, sums, products, or powers");
		foreach(i,name;locals) if(name==p.name){ enforce(i<localTypes.length&&pool.view(localTypes[i]).kind==TypeKind.natural,"dimension binder must have type ℕ"); return Dimension.bound(cast(uint)i); }
		foreach(i,v;parameters is null?scalar.variables:parameters) if(v.name==p.name){
			enforce(v.sort==Sort.natural,"dimension parameter must have type ℕ: "~p.name); return Dimension.variable(p.name,cast(uint)i);
		}
		throw new Exception("declare dimension parameter as ℕ: "~p.name);
	}
	private TypeId vectorType(TypeId element,Pattern shape,string[] locals=[],Parameter[] parameters=null,TypeId[] localTypes=[]){
		if(shape.name=="$times") return pool.vector(pool.vector(element,dimension(shape.args[1],locals,parameters,localTypes)),dimension(shape.args[0],locals,parameters,localTypes));
		return pool.vector(element,dimension(shape,locals,parameters,localTypes));
	}
	private TypeId type(TypePattern t,string[] locals=[],Parameter[] parameters=null,TypeId[] localTypes=[]){
		init(); enforce(t !is null,"missing type");
		enforce(t.name!="$subset","refinement annotations require a lambda or set binder");
		if(t.name=="pi"){
			enforce(!reserved(t.binder),"reserved binder name: "~t.binder); auto input=type(t.args[0],locals,parameters,localTypes);
			return pool.pi(input,type(t.args[1],[t.binder]~locals,parameters,[input]~localTypes));
		}
		if(t.name=="Type") return pool.primitive(TypeKind.type_);
		if(t.name=="Unit") return pool.primitive(TypeKind.unit);
		if(t.name=="Empty") return pool.primitive(TypeKind.empty);
		if(t.name=="arrow") return pool.function_(type(t.args[0],locals,parameters,localTypes),type(t.args[1],locals,parameters,localTypes));
		if(t.name=="Set") return pool.set(type(t.args[0],locals,parameters,localTypes));
		if(t.name=="Distribution") return pool.distribution(type(t.args[0],locals,parameters,localTypes));
		if(t.name=="vector") return vectorType(type(t.args[0],locals,parameters,localTypes),t.dimension,locals,parameters,localTypes);
		if(t.name=="tuple"){ TypeId[] fields; foreach(part;t.args) fields~=type(part,locals,parameters,localTypes); return pool.tuple(fields); }
		return scalarType(parseSort(t.name));
	}
	string typeName(TypeId t,string[] locals=[]){
		auto v=pool.view(t); Sort sort;
		if(v.kind==TypeKind.pi){
			Table!(string,bool) used; foreach(name;locals) used.set(name,true);
			void collect(TypeId ty){ auto w=pool.view(ty); if(w.dimension !is null) foreach(name;w.dimension.names) used.set(name,true); foreach(f;w.fields) collect(f); }
			collect(t); string name="n"; uint i; while(used.get(name,false)) name="n"~to!string(++i);
			return "Π("~name~":"~typeName(v.fields[0],locals)~"). "~typeName(v.fields[1],[name]~locals);
		}
		if(v.kind==TypeKind.type_) return "Type";
		if(v.kind==TypeKind.unit) return "Unit";
		if(v.kind==TypeKind.empty) return "Empty";
		if(v.kind==TypeKind.tuple){ string s; foreach(f;v.fields){ if(s.length) s~="×"; auto k=pool.view(f).kind; s~=k==TypeKind.function_||k==TypeKind.pi||k==TypeKind.tuple?"("~typeName(f,locals)~")":typeName(f,locals); } return s; }
		if(v.kind==TypeKind.vector){
			auto element=pool.view(v.fields[0]);
			if(element.kind==TypeKind.vector){ auto base=typeName(element.fields[0],locals); auto k=pool.view(element.fields[0]).kind; return (k==TypeKind.function_||k==TypeKind.pi||k==TypeKind.tuple||k==TypeKind.vector?"("~base~")":base)~"^("~v.dimension.format(locals)~"×"~element.dimension.format(locals)~")"; }
			auto base=typeName(v.fields[0],locals); if(element.kind==TypeKind.function_||element.kind==TypeKind.pi||element.kind==TypeKind.tuple) base="("~base~")";
			return base~"^"~v.dimension.format(locals);
		}
		if(scalarSort(t,sort)) return scalarSymbol(sort);
		if(v.kind==TypeKind.set) return "Set("~typeName(v.fields[0],locals)~")";
		if(v.kind==TypeKind.distribution) return "Distribution("~typeName(v.fields[0],locals)~")";
		enforce(v.kind==TypeKind.function_,"unsupported function type");
		auto left=typeName(v.fields[0],locals);
		if(pool.view(v.fields[0]).kind==TypeKind.function_||pool.view(v.fields[0]).kind==TypeKind.pi) left="("~left~")";
		return left~"→"~typeName(v.fields[1],locals);
	}
	private bool reserved(string name){
		return distributionName(name)||typeAlias(name)||isConstructor(name)||name=="λ"||name=="lambda"||name=="μ"||name=="mu"||name=="μ₀"||name=="mu0"||name=="undefined"||name=="if"||name=="then"||name=="else"||
			name=="∑"||name=="sum"||name=="prodN"||name=="popcount"||name=="polylog"||name=="choose"||name=="derivR"||name=="domain"||name=="defined"||name=="holds"||name=="guard"||name=="seq"||name=="Set"||name=="sub"||name=="dot"||name=="get"||name=="Π"||name=="Pi";
	}
	private bool distributionName(string name){
		foreach(n;["Distribution","Dist","Λ","distribution","∫","integral","λ","δ","dirac","lebesgueD","positiveLebesgueD","λ₊","zeroD","addD","scaleD","weightD","bindD","integralD","sumD","rangeD","massD","densityAtD","graphFibreD","maskedGraphD","pushforwardOnD","radiusImageD","inverseCoverD","inversePartD"])
			if(name==n) return true;
		return false;
	}
	private bool typeAlias(string name){
		foreach(n;["Nat","ℕ","Int","ℤ","Rat","ℚ","Real","ℝ","Complex","ℂ","Bool","𝔹","Type","Unit","Empty"]) if(name==n) return true;
		return false;
	}
	void declare(string source){
		init(); auto declarations=Parser(source).parseTypedParameters();
		auto next=functions.dup,scalars=scalar;
		foreach(i,v;declarations){
			enforce(!reserved(v.name),"reserved variable name: "~v.name);
			foreach(old;declarations[0..i]) enforce(old.name!=v.name,"duplicate variable: "~v.name);
			auto ty=type(v.type,[],scalars.variables); Sort sort;
			enforce(pool.alwaysInhabited(ty),"a global requires a carrier inhabited at every declared dimension: "~v.name);
			if(scalarSort(ty,sort)){
				bool usesDimension(TypeId t){
					auto shape=pool.view(t); if(shape.dimension !is null) foreach(name;shape.dimension.names) if(name==v.name) return true;
					foreach(field;shape.fields) if(usesDimension(field)) return true; return false;
				}
				if(sort!=Sort.natural) foreach(f;next) enforce(!usesDimension(f.type),"dimension parameter must remain ℕ: "~v.name);
				foreach(f;next) enforce(f.name!=v.name,"use :reset before changing a function or set to a scalar");
				scalars.declare(v.name~":"~sortName(sort));
			}else{
				foreach(x;scalars.variables) enforce(x.name!=v.name,"use :reset before changing a scalar to a function or set");
				bool found;
				foreach(ref f;next) if(f.name==v.name){ f.type=ty; found=true; break; }
				if(!found) next~=FunctionVariable(v.name,ty);
			}
		}
		functions=next; scalar=scalars;
	}
	private bool special(Pattern p){
		if(p.name=="$type"||p.name=="$arrowtype"||p.name=="$tuple"||p.name=="$matmul"||p.name=="dot"||p.name=="get") return true;
		if(typeAlias(p.name)||p.name=="Set"||distributionName(p.name)||p.name=="$distribution"||p.name=="$integral"||p.name=="$disintegrate"||p.name=="$distributionApply") return true;
		if(p.name=="$sum"||p.name=="$lim"||p.name=="$fix"||p.name=="$fixZero"||p.name=="$bottom"||p.name=="$lambda"||p.name=="$set"||p.name=="$apply"||p.name=="$member"||p.name=="$subset"||
			p.name=="prodN"||p.name=="popcount"||p.name=="polylog"||p.name=="choose"||p.name=="derivR"||p.name=="domain"||p.name=="defined"||p.name=="holds"||p.name=="guard"||p.name=="seq") return true;
		if(p.annotation !is null&&p.annotation.args.length) return true;
		foreach(f;functions) if(f.name==p.name) return true;
		foreach(q;p.args) if(special(q)) return true;
		return false;
	}
	// Evaluate a factor under new binders without capturing its free
	// variables. Keep applications explicit for symbolic products.
	private static BoundTerm productFactor(Bindings b,BoundTerm kernel,BoundTerm index,uint[] shift,bool expand){
		auto inner=b.context(index),fn=b.node(kernel);
		if(expand&&fn.op==BoundOp.lambda&&!b.telescope){
			BoundTerm[] values=[index];
			foreach(i;shift) values~=b.variable(inner,i);
			return b.substitute(b.at(fn.a),inner,values);
		}
		return b.apply(b.rename(kernel,inner,shift),index);
	}
	// P(0) = 1 and P(k+1) = P(k) · kernel(k). A zero length never
	// visits the kernel. Every multiplication in a nonempty product
	// remains strict, including factors after a zero.
	package static BoundTerm numericProduct(Arena a,Bindings b,BoundTerm count,BoundTerm kernel,
			BoundTerm delegate(BoundTerm,BoundTerm,BoundTerm) @safe branch=null){
		auto ctx=b.context(count),nat=b.scalarType(Sort.natural);
		Sort sort;
		enforce(b.typePool.scalarSort(b.typePool.view(b.type(kernel)).fields[1],sort)&&sort!=Sort.boolean,
			"expected numeric or distribution factors");
		auto inner=b.push(b.push(ctx,b.type(kernel)),nat);
		auto k=b.variable(inner,0),one=a.number(Number(1),sort),unit=a.natural_(1);
		auto index=b.primitive(a.call(Builtin.subN,[unit,unit]),[k,b.scalar(inner,unit)]);
		auto prefix=b.apply(b.variable(inner,1),index);
		auto nonempty=b.primitive(a.nonzero(unit),[k]);
		// Expose constant coefficients to the scalar recurrence solver.
		auto fn=b.node(kernel);
		bool constant=branch !is null&&fn.op==BoundOp.lambda&&!b.telescope&&!b.depends(b.at(fn.a),0);
		uint[] shift;
		foreach(i;0..b.depth(ctx)) shift~=i+2;
		auto factor=productFactor(b,kernel,index,shift,constant);
		auto step=b.primitive(a.mul(one,one,true),[prefix,factor]),empty=b.scalar(inner,one);
		auto body=constant?branch(nonempty,step,empty):b.conditional(nonempty,step,empty);
		return b.apply(b.fixed(b.lambda(body)),count);
	}
	// A remaining indexed product is printed as a binder only if its
	// kernel escapes both recursion variables and re-expansion agrees.
	package static bool numericFactors(Arena a,Bindings b,BoundTerm t,out BoundTerm count,out BoundTerm kernel){
		auto app=b.node(t);
		if(app.op!=BoundOp.apply||b.node(b.at(app.a)).op!=BoundOp.fixed) return false;
		auto f=b.at(app.a),body=b.node(b.at(b.node(f).a));
		Sort sort;
		if(b.telescope||body.op!=BoundOp.lambda||b.type(b.at(app.b))!=b.scalarType(Sort.natural)||
			!b.typePool.scalarSort(b.type(t),sort)||sort==Sort.boolean) return false;
		auto branch=b.node(b.at(body.a));
		if(branch.op!=BoundOp.conditional) return false;
		auto step=b.node(b.at(branch.b));
		if(step.op!=BoundOp.primitive||step.b==uint.max) return false;
		auto rhs=b.node(b.at(step.b));
		if(rhs.op!=BoundOp.apply||b.type(b.at(rhs.a))!=b.type(f)) return false;
		auto lifted=b.at(rhs.a);
		if(b.depends(lifted,0)||b.depends(lifted,1)) return false;
		auto ctx=b.context(t);
		BoundTerm[] values=[b.bottom(ctx,b.scalarType(Sort.natural)),b.bottom(ctx,b.type(f))];
		foreach(i;0..b.depth(ctx)) values~=b.variable(ctx,i);
		kernel=b.substitute(lifted,ctx,values);
		count=b.at(app.b);
		return numericProduct(a,b,count,kernel)==t;
	}
	private TypeId commonType(TypeId x,TypeId y){
		if(x==y) return x; auto v=pool.view(x),w=pool.view(y);
		if(v.kind==TypeKind.vector&&w.kind==TypeKind.vector&&v.dimension.key==w.dimension.key){ auto element=commonType(v.fields[0],w.fields[0]); return element==TypeId.init?element:pool.vector(element,v.dimension); }
		if(v.kind==TypeKind.tuple&&w.kind==TypeKind.tuple&&v.fields.length==w.fields.length){
			TypeId[] fields;
			foreach(i,field;v.fields){ auto common=commonType(field,w.fields[i]); if(common==TypeId.init) return common; fields~=common; }
			return pool.tuple(fields);
		}
		Sort xs,ys;
		if(scalarSort(x,xs)&&scalarSort(y,ys)&&xs!=Sort.boolean&&ys!=Sort.boolean){
			foreach(s;[Sort.complex,Sort.real_,Sort.rational,Sort.integer,Sort.natural]) if(xs==s||ys==s) return scalarType(s);
		}
		return TypeId.init;
	}
	private BoundTerm parseBound(Arena a,Bindings b,Pattern raw){
		void collect(Pattern p,string[] bound){
			if(p.name=="$sum"||p.name=="$lim"||p.name=="$fix"||p.name=="$fixZero"||p.name=="$lambda"||p.name=="$set"){
				enforce(!reserved(p.binder),"reserved binder name: "~p.binder);
				for(auto ty=p.annotation;ty.name=="$subset";ty=ty.args[0]){
					enforce(!reserved(ty.binder),"reserved binder name: "~ty.binder); collect(ty.predicate,bound~ty.binder);
				}
				foreach(q;p.args) collect(q,bound~p.binder); return;
			}
			if(!p.args.length&&!p.called&&p.name!="#"&&p.name!="$tuple"&&p.name!="$bottom"&&p.name!="$type"&&!reserved(p.name)){
				foreach(n;bound) if(p.name==n) return;
				foreach(f;functions) if(p.name==f.name) return;
				foreach(v;scalar.variables) if(p.name==v.name) return;
				scalar.variables~=Parameter(p.name,Sort.real_);
			}
			foreach(q;p.args) collect(q,bound);
		}
		collect(raw,[]);
		foreach(i,v;scalar.variables) if(v.sort==Sort.natural) b.dimensionParameter(v.name,cast(uint)i);
		BoundTerm lift(Term root,Scope ctx,BoundTerm[] holes){
			Table!(uint,uint) memo;
			BoundTerm visit(Term t){
				auto old=memo.get(t.id,uint.max); if(old!=uint.max) return b.at(old);
				auto n=a.view(t); BoundTerm r;
				if(n.op==Op.variable&&n.value>=scalar.variables.length){
					auto index=n.value-scalar.variables.length;
					enforce(index<holes.length,"invalid function placeholder"); r=holes[index];
				}else if(!n.arity) r=b.scalar(ctx,t);
				else{
					BoundTerm[] args; bool plain=true;
					foreach(i;0..n.arity){ auto x=visit(a.viewChild(t,i)); args~=x; plain&=b.node(x).op==BoundOp.scalar; }
					if(plain){
						Term[] values; bool changed;
						foreach(i,x;args){ auto value=a.at(b.node(x).data); values~=value; changed|=value!=a.viewChild(t,cast(uint)i); }
						r=b.scalar(ctx,changed?a.viewRebuild(t,values,true):t);
					}else r=b.primitive(t,args);
				}
				memo.set(t.id,r.id); return r;
			}
			return visit(root);
		}
		BoundTerm coerce(BoundTerm t,TypeId expected){
			if(expected==TypeId.init||b.type(t)==expected) return t;
			auto v=pool.view(b.type(t)),w=pool.view(expected),n=b.node(t);
			if(v.kind==TypeKind.vector&&w.kind==TypeKind.vector&&v.dimension.key==w.dimension.key&&(n.op==BoundOp.vectorCons||n.op==BoundOp.vectorNil)){
				BoundTerm[] fields; auto current=t;
				while(b.node(current).op==BoundOp.vectorCons){ auto q=b.node(current); fields~=coerce(b.at(q.a),w.fields[0]); current=b.at(q.b); }
				return b.tuple(b.context(t),fields,expected);
			}
			if(v.kind==TypeKind.tuple&&w.kind==TypeKind.tuple&&v.fields.length==w.fields.length){
				BoundTerm[] fields; auto ctx=b.context(t);
				foreach(i,field;w.fields) fields~=coerce(b.get(t,b.scalar(ctx,a.natural_(i))),field);
				return b.tuple(ctx,fields,expected);
			}
			Sort from,to;
			enforce(scalarSort(b.type(t),from)&&scalarSort(expected,to),"function type mismatch");
			auto placeholder=a.variable(from,cast(uint)scalar.variables.length);
			return lift(a.castTo(placeholder,to),b.context(t),[t]);
		}
		BoundTerm conditional(BoundTerm predicate,BoundTerm yes,BoundTerm no){
			auto ty=b.type(yes),ctx=b.context(yes); Sort sort;
			enforce(b.type(no)==ty,"conditional branch type mismatch");
			auto neg=b.primitive(a.not_(a.boolean(false)),[predicate]);
			if(scalarSort(ty,sort)){
				if(sort==Sort.boolean){
					if(b.node(yes).op==BoundOp.bottom||b.node(no).op==BoundOp.bottom) return b.conditional(predicate,yes,no);
					auto conjunction=a.and_(a.boolean(false),a.boolean(false));
					return b.primitive(a.or_(a.boolean(false),a.boolean(false)),[
						b.primitive(conjunction,[predicate,yes]),b.primitive(conjunction,[neg,no])]);
				}
				auto zero=a.number(Number(0),sort),mask=a.mask(a.boolean(false),zero);
				return b.primitive(a.add(zero,zero,true),[b.primitive(mask,[predicate,yes]),b.primitive(mask,[neg,no])]);
			}
			return b.conditional(predicate,yes,no);
		}
		BoundTerm build(Pattern p,Scope ctx,string[] locals,TypeId expected=TypeId.init,uint depth=0,bool limitBody=false) @safe{
			enforce(depth<syntaxDepthLimit(),"function expression nesting limit exceeded");
			BoundTerm finish(BoundTerm t){ return coerce(t,expected); }
			TypeId[] localTypes; foreach(i;0..locals.length) localTypes~=b.type(b.variable(ctx,cast(uint)i));
			if(p.name=="$type") return finish(b.typeValue(ctx,type(p.annotation,locals,null,localTypes)));
			if(p.name=="$arrowtype") return finish(b.typeValue(ctx,pool.function_(b.typeDenoted(build(p.args[0],ctx,locals)),b.typeDenoted(build(p.args[1],ctx,locals)))));
			if(p.name=="$bottom") return finish(b.bottom(ctx,type(p.annotation,locals,null,localTypes)));
			if(p.name=="$if"){
				auto predicate=build(p.args[0],ctx,locals,scalarType(Sort.boolean),depth+1);
				auto yes=build(p.args[1],ctx,locals,expected,depth+1),no=build(p.args[2],ctx,locals,expected,depth+1);
				auto common=commonType(b.type(yes),b.type(no));
				enforce(common!=TypeId.init,"conditional branch type mismatch");
				// Keep a limit's outer branch available for an eventual decision.
				// The limit promotes both numeric outcomes to its scalar field.
				Sort sort;
				if(limitBody&&scalarSort(common,sort)&&sort!=Sort.boolean){
					auto field=scalarType(sort==Sort.complex?Sort.complex:Sort.real_);
					return finish(b.conditional(predicate,coerce(yes,field),coerce(no,field)));
				}
				return finish(conditional(predicate,coerce(yes,common),coerce(no,common)));
			}
			if(p.name=="Distribution"||p.name=="Dist"){
				enforce(p.args.length==1,"Distribution requires one type");
				return finish(b.typeValue(ctx,pool.distribution(b.typeDenoted(build(p.args[0],ctx,locals)))));
			}
			if(distributionName(p.name)){
				BoundOp op; TypeId element;
				switch(p.name){
					case "dirac":op=BoundOp.distributionDirac; break;
					case "lebesgueD":op=BoundOp.distributionLebesgue; break;
					case "zeroD":
						enforce(p.args.length==1,"zeroD requires an element type");
						element=b.typeDenoted(build(p.args[0],ctx,locals)); return finish(b.distribution(ctx,BoundOp.distributionZero,[],element));
					case "addD":op=BoundOp.distributionAdd; break;
					case "scaleD":op=BoundOp.distributionScale; break;
					case "weightD":op=BoundOp.distributionWeight; break;
					case "bindD":op=BoundOp.distributionBind; break;
					case "integralD":op=BoundOp.distributionIntegral; break;
					case "rangeD":op=BoundOp.distributionRange; break;
					case "sumD":op=BoundOp.distributionSum; break;
					case "massD":op=BoundOp.distributionMass; break;
					case "inversePartD":op=BoundOp.distributionInversePart; break;
					case "inverseCoverD":op=BoundOp.distributionInverseCover; break;
					case "radiusImageD":op=BoundOp.distributionRadiusImage; break;
					case "pushforwardOnD":op=BoundOp.distributionPushforwardOn; break;
					case "maskedGraphD":op=BoundOp.distributionMaskedGraph; break;
					case "graphFibreD":op=BoundOp.distributionGraphFibre; break;
					case "densityAtD":op=BoundOp.distributionDensityAt; break;
					default:throw new Exception("unsupported distribution constructor: "~p.name);
				}
				BoundTerm[] args;
				foreach(i,arg;p.args){
					TypeId want;
					if(op==BoundOp.distributionInversePart&&i==0) want=pool.function_(scalarType(Sort.real_),scalarType(Sort.boolean));
					if((op==BoundOp.distributionInverseCover||op==BoundOp.distributionInversePart&&i==1)&&arg.name=="$tuple"){
						auto realType=scalarType(Sort.real_);
						want=pool.vector(pool.function_(realType,realType),cast(uint)arg.args.length);
					}
					if(op==BoundOp.distributionRadiusImage) want=i==0?scalarType(Sort.real_):pool.function_(scalarType(Sort.real_),scalarType(Sort.real_));
					if(op==BoundOp.distributionMaskedGraph&&i==1) want=pool.function_(scalarType(Sort.real_),scalarType(Sort.real_));
					if((op==BoundOp.distributionPushforwardOn||op==BoundOp.distributionMaskedGraph)&&i==0) want=pool.function_(scalarType(Sort.real_),scalarType(Sort.boolean));
					if(p.name=="graphFibreD") want=i==0?pool.function_(scalarType(Sort.real_),scalarType(Sort.real_)):scalarType(Sort.real_);
					if(p.name=="dirac"&&expected!=TypeId.init&&pool.view(expected).kind==TypeKind.distribution) want=pool.view(expected).fields[0];
					if(expected!=TypeId.init&&pool.view(expected).kind==TypeKind.distribution&&(op==BoundOp.distributionAdd||op==BoundOp.distributionScale&&i==1)) want=expected;
					if(p.name=="rangeD"&&i==0) want=scalarType(Sort.natural);
					if(p.name=="scaleD"&&i==0||p.name=="densityAtD"&&i==1) want=scalarType(Sort.real_);
					if(p.name=="weightD"&&i==0){
						enforce(p.args.length==2,"weightD takes two arguments");
						auto d=build(p.args[1],ctx,locals,TypeId.init,depth+1),v=pool.view(b.type(d));
						enforce(v.kind==TypeKind.distribution,"weightD requires a distribution"); want=pool.function_(v.fields[0],scalarType(Sort.real_));
					}
					args~=build(arg,ctx,locals,want,depth+1);
				}
				if(op==BoundOp.distributionMass&&args.length==1){
					auto graph=b.node(args[0]);
					if(graph.op==BoundOp.distributionGraphFibre)
						return finish(b.distribution(ctx,BoundOp.distributionGraphMass,[b.at(graph.a),b.at(graph.b)]));
				}
				return finish(b.distribution(ctx,op,args));
			}
			if(p.name=="$tuple"){
				BoundTerm[] elements; auto v=expected==TypeId.init?TypeView.init:pool.view(expected);
				foreach(i,q;p.args){
					TypeId element;
					if(v.kind==TypeKind.vector) element=v.fields[0];
					if(v.kind==TypeKind.tuple){ enforce(i<v.fields.length,"tuple arity mismatch"); element=v.fields[i]; }
					elements~=build(q,ctx,locals,element,depth+1);
				}
				if(expected==TypeId.init&&elements.length){
					auto common=b.type(elements[0]); foreach(e;elements[1..$]){ common=commonType(common,b.type(e)); if(common==TypeId.init) break; }
					if(common!=TypeId.init) foreach(ref e;elements) e=coerce(e,common);
				}
				return b.tuple(ctx,elements,expected);
			}
			if(p.name=="get"){
				enforce(p.args.length==2,"get requires a tuple or vector and an index");
				return finish(b.get(build(p.args[0],ctx,locals,TypeId.init,depth+1),build(p.args[1],ctx,locals,scalarType(Sort.natural),depth+1)));
			}
			// Scoped forms have already been lowered. At the value level + and ·
			// construct a sum and a strict real scaling, respectively.
			bool distributionResult=expected!=TypeId.init&&pool.view(expected).kind==TypeKind.distribution;
			if(distributionResult&&(p.name=="$add"||p.name=="$mul")){
				auto scale=p.name=="$mul";
				auto l=build(p.args[0],ctx,locals,scale?scalarType(Sort.real_):expected,depth+1);
				auto r=build(p.args[1],ctx,locals,expected,depth+1);
				return b.distribution(ctx,scale?BoundOp.distributionScale:BoundOp.distributionAdd,[l,r]);
			}
			// Reuse operands inspected for overloading when building a scalar
			// expression. This matters for nested sums and products.
			Pattern builtPattern,rightPattern; BoundTerm built,rightTerm;
			if(p.name=="$mul"||p.name=="$times"||p.name=="$add"||p.name=="$pow"||p.name=="$matmul"||p.name=="dot"){
				enforce(p.args.length==2,"binary operation requires two arguments");
				auto left=build(p.args[0],ctx,locals,TypeId.init,depth+1),v=pool.view(b.type(left));
				builtPattern=p.args[0]; built=left;
				if(p.name=="$add"&&v.kind==TypeKind.distribution){
					auto right=build(p.args[1],ctx,locals,b.type(left),depth+1);
					return finish(b.distribution(ctx,BoundOp.distributionAdd,[left,right]));
				}
				if(p.name=="$mul"&&v.kind<=TypeKind.complex){
					bool mayBeDistribution(Pattern q){
						if(q.name=="$mul"||q.name=="$add") return mayBeDistribution(q.args[q.name=="$mul"?1:0]);
						if(q.name=="$if") return mayBeDistribution(q.args[1])||mayBeDistribution(q.args[2]);
						foreach(i,name;locals) if(name==q.name) return q.called||pool.view(localTypes[i]).kind==TypeKind.distribution;
						return special(q);
					}
					if(mayBeDistribution(p.args[1])){
						rightPattern=p.args[1]; rightTerm=build(rightPattern,ctx,locals,TypeId.init,depth+1);
						if(pool.view(b.type(rightTerm)).kind==TypeKind.distribution){
							auto scale=build(p.args[0],ctx,locals,scalarType(Sort.real_),depth+1);
							return finish(b.distribution(ctx,BoundOp.distributionScale,[scale,rightTerm]));
						}
					}
				}
				if(v.kind==TypeKind.type_){
					if(p.name=="$pow") return finish(b.typeValue(ctx,vectorType(b.typeDenoted(left),p.args[1],locals,null,localTypes)));
					enforce(p.name=="$times"||p.name=="$mul","invalid type operation"); TypeId[] fields;
					void append(Pattern q){
						if(!q.groupedProduct&&(q.name=="$times"||q.name=="$mul")){ append(q.args[0]); append(q.args[1]); }
						else if(q is p.args[0]) fields~=b.typeDenoted(left);
						else fields~=b.typeDenoted(build(q,ctx,locals,TypeId.init,depth+1));
					}
					append(p.args[0]); append(p.args[1]); return finish(b.typeValue(ctx,pool.tuple(fields)));
				}
				if(v.kind==TypeKind.vector){
					auto target=p.name=="$pow"?scalarType(Sort.natural):p.name=="$matmul"?TypeId.init:b.type(left);
					if(p.name=="$matmul"&&p.args[1].name=="$tuple"&&(!p.args[1].args.length||p.args[1].args[0].name!="$tuple")) target=v.fields[0];
					auto right=build(p.args[1],ctx,locals,target,depth+1);
					auto op=p.name=="$pow"?TensorOp.power:p.name=="dot"?TensorOp.dot:p.name=="$add"?TensorOp.add:TensorOp.mul;
					if(p.name=="$matmul"){
						auto w=pool.view(b.type(right)); enforce(w.kind==TypeKind.vector,"matrix multiplication requires a vector or matrix");
						op=pool.view(w.fields[0]).kind==TypeKind.vector?TensorOp.matmul:TensorOp.matvec;
						auto row=pool.view(v.fields[0]); enforce(row.kind==TypeKind.vector,"matrix multiplication requires a matrix on the left");
						auto ty=op==TensorOp.matmul?pool.vector(pool.vector(row.fields[0],pool.view(w.fields[0]).dimension),w.dimension):pool.vector(row.fields[0],w.dimension);
						right=coerce(right,ty);
					}
					return finish(b.tensor(op,left,right));
				}
			}
			if(p.name=="$fix"||p.name=="$fixZero"){
				auto ty=type(p.annotation,locals,null,localTypes),v=pool.view(ty);
				enforce(v.kind==TypeKind.function_||v.kind==TypeKind.distribution||v.kind<=TypeKind.complex||v.kind==TypeKind.tuple||v.kind==TypeKind.vector,
					"a fixed point requires a supported function, distribution, or first-order data type");
				auto inner=b.push(ctx,ty),body=build(p.args[0],inner,[p.binder]~locals,ty,depth+1);
				if(p.name=="$fixZero"){
					if(v.kind==TypeKind.distribution) return finish(b.flatFixed(body,true));
					auto results=v; while(results.kind==TypeKind.function_) results=pool.view(results.fields[1]);
					enforce(v.kind==TypeKind.function_&&results.kind==TypeKind.distribution,
						"a zero-seeded fixed point requires a distribution or a distribution-valued function");
					if(b.node(body).op==BoundOp.variable&&b.node(body).data==0){
						auto arg=b.push(inner,v.fields[0]);
						body=b.lambda(b.apply(b.variable(arg,1),b.variable(arg,0)));
					}
					auto curried=b.curriedFixed(body,p.binder,true,&conditional); if(curried!=BoundTerm.init) return finish(curried);
					return finish(b.hint(b.zeroKernel(body),p.binder));
				}
				if(v.kind==TypeKind.distribution) return finish(b.distributionBinder(b.hint(b.lambda(body),p.binder)));
				if(v.kind!=TypeKind.function_) return finish(b.flatFixed(body));
				if(b.node(body).op==BoundOp.variable&&b.node(body).data==0){
					auto arg=b.push(inner,v.fields[0]); uint[] indices;
					foreach(i;0..b.depth(inner)) indices~=i+1;
					body=b.lambda(b.apply(b.rename(body,arg,indices),b.variable(arg,0)));
				}
				auto curried=b.curriedFixed(body,p.binder,false,&conditional); if(curried!=BoundTerm.init) return finish(curried);
				return finish(b.hint(b.fixed(body),p.binder));
			}
			if(typeAlias(p.name)){
				enforce(!p.called,"a type name is not a function"); return finish(b.typeValue(ctx,type(new TypePattern(p.name))));
			}
			if(p.name=="Set"){
				enforce(p.args.length==1,"Set requires one type");
				return finish(b.typeValue(ctx,pool.set(b.typeDenoted(build(p.args[0],ctx,locals)))));
			}
			bool positive=p.name=="not"&&p.args.length==1&&p.args[0].name=="$different";
			auto comparison=positive?p.args[0]:p;
			if(comparison.name=="$different"){
				auto left=build(comparison.args[0],ctx,locals,TypeId.init,depth+1),kind=pool.view(b.type(left)).kind;
				builtPattern=comparison.args[0]; built=left;
				if(kind==TypeKind.distribution||kind==TypeKind.type_||kind==TypeKind.function_||kind==TypeKind.pi||kind==TypeKind.set||kind==TypeKind.vector||kind==TypeKind.tuple||kind==TypeKind.unit||kind==TypeKind.empty){
					auto right=build(comparison.args[1],ctx,locals,b.type(left),depth+1);
					auto eq=kind==TypeKind.type_?b.typeEq(left,right):b.equal(left,right);
					return finish(positive?eq:b.primitive(a.not_(a.boolean(false)),[eq]));
				}
			}
			if(p.name=="$sum"){
				auto param=type(p.annotation,locals,null,localTypes);
				enforce(param==scalarType(Sort.natural)||param==scalarType(Sort.integer),"summation index must be ℕ or ℤ");
				auto inner=b.push(ctx,param),body=build(p.args[0],inner,[p.binder]~locals,expected,depth+1);
				return finish(b.summation(b.hint(b.lambda(body),p.binder)));
			}
			if(p.name=="$lim"){
				// The variable is real; values are real unless they are complex.
				auto real_=scalarType(Sort.real_),inner=b.push(ctx,real_);
				auto body=build(p.args[0],inner,[p.binder]~locals,TypeId.init,depth+1,true); Sort sort;
				enforce(scalarSort(b.type(body),sort)&&sort!=Sort.boolean,"a limit requires numeric values");
				if(sort!=Sort.complex) body=coerce(body,real_);
				return finish(b.limit(b.hint(b.lambda(body),p.binder),p.number<0));
			}
			if(p.name=="$lambda"||p.name=="$set"){
				auto base=p.annotation; while(base.name=="$subset") base=base.args[0];
				auto param=type(base,locals,null,localTypes),inner=b.push(ctx,param),names=[p.binder]~locals;
				BoundTerm restrict(BoundTerm body){
					for(auto ty=p.annotation;ty.name=="$subset";ty=ty.args[0])
						body=b.guard(build(ty.predicate,inner,[ty.binder]~locals,scalarType(Sort.boolean),depth+1),body);
					return body;
				}
				auto refinement=p.annotation.name=="$subset"?p.annotation.binder:"";
				if(p.name=="$set") return finish(b.hint(b.set(restrict(build(p.args[0],inner,names,scalarType(Sort.boolean),depth+1))),p.binder));
				TypeId resultType;
				if(expected!=TypeId.init){
					auto v=pool.view(expected); enforce((v.kind==TypeKind.function_||v.kind==TypeKind.pi)&&v.fields[0]==param,"lambda parameter type mismatch"); resultType=v.kind==TypeKind.pi?v.fields[1]:pool.shift(v.fields[1],1);
				}
				auto body=build(p.args[$-1],inner,names,resultType,depth+1);
				if(p.args.length==2) body=b.guard(build(p.args[0],inner,names,scalarType(Sort.boolean),depth+1),body);
				return finish(b.hint(b.lambda(restrict(body)),p.binder,refinement));
			}
			if(p.name=="$ascribe"&&p.annotation !is null){
				return finish(build(p.args[0],ctx,locals,type(p.annotation,locals,null,localTypes),depth+1));
			}
			if(p.name=="$apply"){
				auto f=build(p.args[0],ctx,locals,TypeId.init,depth+1),v=pool.view(b.type(f));
				enforce((v.kind==TypeKind.function_||v.kind==TypeKind.pi),"application requires a function");
				return finish(b.apply(f,build(p.args[1],ctx,locals,v.fields[0],depth+1)));
			}
			if(p.name=="$subset"){
				auto left=build(p.args[0],ctx,locals,TypeId.init,depth+1);
				return finish(b.subset(left,build(p.args[1],ctx,locals,b.type(left),depth+1)));
			}
			if(p.name=="$member"){
				auto s=build(p.args[1],ctx,locals,TypeId.init,depth+1);
				if(b.node(s).op==BoundOp.typeValue) s=b.set(b.scalar(b.push(ctx,b.typeDenoted(s)),a.boolean(true)));
				auto v=pool.view(b.type(s));
				enforce(v.kind==TypeKind.set,"membership requires a set");
				return finish(b.member(s,build(p.args[0],ctx,locals,v.fields[0],depth+1)));
			}
			if(p.name=="derivR"||p.name=="domain"||p.name=="defined"||p.name=="holds"){
				enforce(p.args.length==1,"expected one argument to "~p.name);
				auto x=build(p.args[0],ctx,locals,TypeId.init,depth+1);
				return finish(p.name=="derivR"?b.derivative(x):p.name=="domain"?b.domain(x):p.name=="defined"?b.defined(x):b.holds(x));
			}
			if(p.name=="prodN"){
				bool interval=p.args.length==3;
				enforce(interval||p.args.length==2,"prodN requires a length or endpoints, and an indexed family");
				auto nat=scalarType(Sort.natural),indexType=interval?scalarType(Sort.integer):nat;
				auto kernel=build(p.args[$-1],ctx,locals,TypeId.init,depth+1),ty=pool.view(b.type(kernel));
				enforce(ty.kind==TypeKind.function_&&ty.fields[0]==indexType,"product index type mismatch");
				BoundTerm count;
				if(!interval) count=build(p.args[0],ctx,locals,nat,depth+1);
				else{
					// The difference is integral, so floorN also handles a
					// reversed interval by returning zero. Shift the index
					// under a fresh binder to avoid capturing either bound.
					auto lo=build(p.args[0],ctx,locals,indexType,depth+1);
					auto hi=build(p.args[1],ctx,locals,indexType,depth+1);
					auto z=a.integer(0),plus=a.add(z,z);
					auto neg=b.primitive(a.mul(z,z),[b.scalar(ctx,a.integer(-1)),lo]);
					auto width=b.primitive(plus,[hi,neg]);
					count=b.primitive(a.call(Builtin.floorN,[a.real_(0)]),[coerce(width,scalarType(Sort.real_))]);
					auto scope_=b.push(ctx,nat);
					uint[] shift;
					foreach(i;0..b.depth(ctx)) shift~=i+1;
					auto j=coerce(b.variable(scope_,0),indexType);
					auto offset=b.primitive(plus,[b.rename(lo,scope_,shift),j]);
					auto body=productFactor(b,kernel,offset,shift,true);
					kernel=b.hint(b.lambda(body),b.binderHint(kernel).name);
				}
				if(pool.view(ty.fields[1]).kind==TypeKind.distribution){
					import qsym.productterm : distributionProduct;
					return finish(distributionProduct(a,b,count,kernel));
				}
				return finish(numericProduct(a,b,count,kernel,&conditional));
			}
			if(p.name=="polylog"){
				enforce(p.args.length==2,"polylog requires two real arguments");
				auto ty=scalarType(Sort.real_);
				return finish(b.polylog(build(p.args[0],ctx,locals,ty,depth+1),build(p.args[1],ctx,locals,ty,depth+1)));
			}
			if(p.name=="popcount"){
				enforce(p.args.length==1,"popcount requires one natural argument");
				return finish(b.popcount(build(p.args[0],ctx,locals,scalarType(Sort.natural),depth+1)));
			}
			if(p.name=="choose"){
				enforce(p.args.length==2,"choose requires two natural arguments");
				auto nat=scalarType(Sort.natural);
				auto n=build(p.args[0],ctx,locals,nat,depth+1);
				auto k=build(p.args[1],ctx,locals,nat,depth+1);
				return finish(b.chooseN(n,k));
			}
			if(p.name=="guard"||p.name=="seq"){
				enforce(p.args.length==2,"expected two arguments to "~p.name);
				auto x=build(p.args[0],ctx,locals,p.name=="guard"?scalarType(Sort.boolean):TypeId.init,depth+1);
				auto y=build(p.args[1],ctx,locals,expected,depth+1);
				return p.name=="guard"?b.guard(x,y):b.sequence(x,y);
			}
			BoundTerm variable;
			foreach(i,name;locals) if(p.name==name){ variable=b.variable(ctx,cast(uint)i); break; }
			if(variable==BoundTerm.init) foreach(i,f;functions) if(p.name==f.name){ variable=b.global(ctx,f.type,cast(uint)i); break; }
			if(variable!=BoundTerm.init){
				if(!p.called) return finish(variable);
				auto v=pool.view(b.type(variable)); enforce((v.kind==TypeKind.function_||v.kind==TypeKind.pi),"application requires a function");
				auto input=pool.view(v.fields[0]).kind;
				enforce(p.args.length==1||p.args.length>1&&(input==TypeKind.tuple||input==TypeKind.vector),"use f(x)(y) for curried application");
				auto arg=p.args.length==1?p.args[0]:pattern("$tuple",p.args);
				return finish(b.apply(variable,build(arg,ctx,locals,v.fields[0],depth+1)));
			}
			BoundTerm[] holes; auto params=scalar.variables.dup;
			bool hasBracketFactor(Pattern q){
				auto bare=q; while(bare.name=="$ascribe") bare=bare.args[0];
				if(bare.name=="$iverson") return true;
				return q.name=="$mul"&&(hasBracketFactor(q.args[0])||hasBracketFactor(q.args[1]));
			}
			Pattern hoist(Pattern q,bool root=false,bool factor=false){
				bool local;
				foreach(name;locals) if(q.name==name) local=true;
				// A bracket factor guards the other factors in the scalar product.
				// Hoist its predicate so scalar elaboration can still see the bracket.
				if(!root&&(special(q)||local)&&!(factor&&hasBracketFactor(q))){
					auto term=q is builtPattern?built:q is rightPattern?rightTerm:build(q,ctx,locals,TypeId.init,depth+1); Sort sort;
					enforce(scalarSort(b.type(term),sort),"scalar operation received a function or set");
					auto name="$hole"~to!string(holes.length); holes~=term; params~=Parameter(name,sort); return new Pattern(name);
				}
				auto copy=new Pattern(q.name); copy.number=q.number; copy.sort=q.sort; copy.annotation=q.annotation; copy.called=q.called; copy.groupedProduct=q.groupedProduct;
				foreach(arg;q.args) copy.args~=hoist(arg,false,q.name=="$mul"||factor&&q.name=="$ascribe"); return copy;
			}
			auto scalarPattern=hoist(p,true);
			if(expected!=TypeId.init){
				Sort sort; enforce(scalarSort(expected,sort),"expected a function or set expression");
				auto q=pattern("$ascribe",[scalarPattern]); q.sort=sort; scalarPattern=q;
			}
			auto elaborated=elaborate(scalarPattern,params);
			enforce(params.length==scalar.variables.length+holes.length,"unresolved function variable");
			return lift(Syntax.build(a,elaborated,params,preserveInputOrder),ctx,holes);
		}
		return build(raw,b.empty(),[]);
	}
	/// Elaborate a closed expression in an existing binding arena. A
	/// fresh syntax environment keeps construction of auxiliary terms
	/// independent of the names used to display the caller's parameters.
	BoundTerm closedTerm(Arena a,Bindings b,string source){
		enforce(b.typePool is pool,"incompatible type pool");
		if(!onSyntaxStack()&&needsSyntaxStack(source))
			return withSyntaxStack(() => closedTerm(a,b,source));
		FunctionSyntax local;
		local.pool=pool;
		local.preserveInputOrder=preserveInputOrder;
		auto raw=distributionSyntax(Parser(source).parseRawExpression());
		auto term=local.parseBound(a,b,raw);
		enforce(!local.scalar.variables.length&&!local.functions.length,"expected a closed term");
		return term;
	}
	FunctionAssumption analyzeAssumption(Arena a,string source){
		auto origin=run(a,source);
		if(!origin.scalarOnly) enforce(origin.bindings.type(origin.original)==scalarType(Sort.boolean),"assumptions must be Bool");
		enforce(origin.scalarOnly||origin.lowered,"assumption remains symbolic; it cannot yet be used as a scalar fact");
		enforce(a.sort(origin.scalarInput)==Sort.boolean,"assumptions must be Bool");
		return FunctionAssumption(origin,origin.scalarInput);
	}
	Term assumption(Arena a,string source){ return analyzeAssumption(a,source).term; }
	FunctionAssumption[] assumptions(Arena a,string[] sources){
		FunctionAssumption[] result; foreach(source;sources) result~=analyzeAssumption(a,source); return result;
	}
	static Term[] predicates(FunctionAssumption[] facts){
		Term[] result; foreach(f;facts) result~=f.term; return result;
	}
	string inspectType(Arena a,string source){
		if(!onSyntaxStack()&&needsSyntaxStack(source))
			return withSyntaxStack(() => inspectType(a,source));
		init(); auto raw=distributionSyntax(Parser(source).parseRawExpression());
		if(!special(raw)) return typeName(scalarType(a.sort(scalar.parse(a,source,preserveInputOrder))));
		auto b=new Bindings(a,pool); return typeName(b.type(parseBound(a,b,raw)));
	}
	FunctionResult run(Arena a,string source,Term[] facts=[],Options options=Options.init,bool domainQuery=false){
		if(!onSyntaxStack()&&needsSyntaxStack(source)){
			auto result=withSyntaxStack(() => run(a,source,facts,options,domainQuery));
			result.deepSource=true;
			return result;
		}
		init(); auto parsed=Parser(source).parseRawExpression(); FunctionResult result; result.outputAxis=distributionOutputAxis(parsed);
		auto raw=distributionSyntax(parsed); result.domainQuery=domainQuery;
		if(!special(raw)){
			result.scalarOnly=true; result.scalarInput=scalar.parse(a,source,preserveInputOrder);
			result.scalar=domainQuery?simplifyDomain(a,result.scalarInput,facts,options):simplify(a,result.scalarInput,facts,options);
			return result;
		}
		auto b=new Bindings(a,pool,integration); b.unfinished=unfinished; result.bindings=b; result.original=parseBound(a,b,raw);
		auto query=domainQuery?((pool.view(b.type(result.original)).kind==TypeKind.function_||pool.view(b.type(result.original)).kind==TypeKind.pi)?b.domain(result.original):b.defined(result.original)):result.original;
		result.reduction=b.normalizeInput(query);
		if(b.telescope) return result;
		Term lowered;
		try{ lowered=b.lower(result.reduction.output); }catch(Exception){}
		if(lowered!=Term.init){
			result.scalarInput=lowered; result.scalar=simplify(a,lowered,facts,options);
			result.lowered=!b.protectPointwiseDomain(result.reduction,lowered,result.scalar,options);
		}
		if(!domainQuery&&!result.lowered&&!result.exhausted&&b.integrateContinuous()&&b.containsFixed(result.reduction.output.id))
			result.reduction=b.eliminatePaths(result.reduction);
		return result;
	}
	string format(Arena a,FunctionResult result){
		return formatImpl(a,result,false);
	}
	/// Prefer a source-level name for an outer binder. Keep ordinary
	/// capture avoidance, without changing any interned binder hints.
	string formatBinder(Arena a,FunctionResult result,string name){
		return formatImpl(a,result,false,null,null,null,name);
	}
	/// Print the form of a distribution at a coordinate bound by the caller.
	/// The surrounding display supplies its type, even for zero or an integral
	/// whose body alone would not determine the carrier.
	/// For a compound coordinate, reserve the variables that will occur
	/// in it once the caller instantiates its output names.
	string formatAt(Arena a,FunctionResult result,string axis,string[] reserved=null){
		auto b=result.bindings;
		enforce(b !is null&&!result.scalarOnly&&!result.lowered&&
			pool.view(b.type(result.reduction.output)).kind==TypeKind.distribution,"expected a distribution");
		enforce(axis.length,"missing output coordinate");
		result.outputAxis=null;
		return formatImpl(a,result,false,null,axis,reserved);
	}
	/// Render a subterm in a surrounding display binder. Names are in
	/// de Bruijn order, with the innermost variable first.
	string formatScoped(Arena a,FunctionResult result,uint id,string[] names){
		auto b=result.bindings;
		enforce(b !is null && !result.scalarOnly && !result.lowered,"expected a binding result");
		auto term=b.at(id);
		enforce(b.depth(b.context(term))==names.length,"incorrect display scope");
		result.reduction.output=term;
		result.outputAxis=null;
		return formatImpl(a,result,false,names);
	}
	/// Report the finite outcome law when all leaves are concrete and all
	/// coefficients rational. Certificates and further reductions still use
	/// the original intensional presentation.
	string formatOutcomes(Arena a,FunctionResult result){
		return formatImpl(a,result,true);
	}
	/// PSI display only. Keep generic qsym syntax and the proof term unchanged.
	string formatCheckedQuery(Arena a,FunctionResult result) {
		return formatImpl(a,result,false,null,null,null,null,true);
	}
	private string formatImpl(Arena a,FunctionResult result,bool outcomes,string[] names=null,string coordinate=null,string[] reserved=null,string binder=null,bool checkedQuery=false){
		if(result.deepSource&&!onSyntaxStack()) return withSyntaxStack(() => formatImpl(a,result,outcomes,names,coordinate,reserved,binder,checkedQuery));
		if(result.scalarOnly||result.lowered) return scalar.format(a,result.scalar.output);
		auto b=result.bindings;
		Table!(string,bool) free, rowCoordinates;
		Table!(uint,bool) seen;
		void collectFree(BoundTerm t){
			if(seen.get(t.id,false)) return; seen.set(t.id,true); auto n=b.node(t);
			void dimensions(TypeId t){ auto v=pool.view(t); if(v.dimension !is null) foreach(name;v.dimension.names) free.set(name,true); foreach(f;v.fields) dimensions(f); }
			dimensions(b.type(t)); if(n.op==BoundOp.typeValue) dimensions(b.typeDenoted(t));
			if(n.op==BoundOp.global) free.set(functions[n.data].name,true);
			if(n.op==BoundOp.scalar) foreach(id;a.viewPostorder(a.at(n.data))){
				auto v=a.view(a.at(id)); if(v.op==Op.variable&&v.value<scalar.variables.length) free.set(scalar.variables[v.value].name,true);
			}
			if(n.a!=uint.max) collectFree(b.at(n.a)); if(n.b!=uint.max) collectFree(b.at(n.b)); if(n.c!=uint.max) collectFree(b.at(n.c));
		}
		collectFree(result.reduction.output);
		if(coordinate.length){
			enforce(!free.get(coordinate,false),"output coordinate conflicts with a free variable: "~coordinate);
			free.set(coordinate,true);
			foreach(name;reserved) free.set(name,true);
		}
		// The leading lambdas of the output keep the names of the leading lambdas
		// of the input: the output shares its nodes, and their names, with other
		// terms, as the body of a solved recursion whose binder another name
		// named first, and the binders of their refinements the names that the
		// input gives them. A refinement of a binder's type is skipped. A part of
		// the output, in the scope of some of its binders, has none of them.
		Table!(uint,string) leading,leadingRefinement;
		if(!names.length){
			auto i=result.original,o=result.reduction.output;
			while(b.node(i).op==BoundOp.lambda&&b.node(o).op==BoundOp.lambda){
				auto h=b.binderHint(i); if(h.name.length){ leading.set(o.id,h.name); leadingRefinement.set(o.id,h.refinement); }
				i=b.at(b.node(i).a); o=b.at(b.node(o).a);
				if(b.node(o).op==BoundOp.guard) o=b.at(b.node(o).b);
			}
		}
		string fresh(string[] locals,string preferred=""){
			if(!preferred.length) preferred="x";
			string name=preferred; uint index;
			for(;;){
				bool used=free.get(name,false)||rowCoordinates.get(name,false);
				foreach(v;locals) if(v==name) used=true;
				if(!used) return name; name=preferred~to!string(++index);
			}
		}
		// The binder supplies the type of an atom and scaleD requires a real
		// coefficient. Exact integer and fraction literals can omit their cast.
		bool numericLiteral(string s){
			import std.ascii:isDigit;
			size_t i=s.length&&s[0]=='-'?1:0;
			bool digits(){ auto start=i; while(i<s.length&&isDigit(s[i])) ++i; return i>start; }
			if(!digits()) return false;
			if(i==s.length) return true;
			return s[i++]=='/'&&digits()&&i==s.length;
		}
		// In a displayed image the surrounding measure already supplies
		// the scope. Share repeated open subexpressions inside each lambda,
		// without floating a guard out of the scope of its arguments.
		struct Block {
			uint[uint] uses;
			string[uint] keys;
			string[] bindings, labels;
		}
		Block block;
		// Projection names for the pair (time, state) bound by a path.
		struct State { string time, value; bool direct; }
		State[string] pathFields;
		const scoped=names.length>0;
		void count(BoundTerm t){
			if(++block.uses[t.id]>1) return;
			auto v=b.node(t);
			if(v.op==BoundOp.lambda||v.op==BoundOp.set||v.op==BoundOp.fixed) return;
			foreach(i;[v.a,v.b,v.c]) if(i!=uint.max) count(b.at(i));
		}
		string render(BoundTerm t,string[] locals,uint depth=0,TypeId expected=TypeId.init,bool expand=false) @safe{
			enforce(depth<(onSyntaxStack()?512:256),"function formatting depth exceeded");
			auto n=b.node(t);
			if(scoped&&!expand&&n.a!=uint.max&&block.uses.get(t.id,0)>1){
				if(auto key=t.id in block.keys) return *key;
				auto rhs=render(t,locals,depth,expected,true);
				if(rhs.length<8) return rhs;
				auto key=fresh(locals~block.labels,"u"~to!string(block.bindings.length));
				block.keys[t.id]=key;
				block.labels~=key;
				block.bindings~=key~"="~rhs;
				return key;
			}
			string bodyOf(BoundTerm body,string name){
				if(!scoped) return render(body,[name]~locals,depth+1);
				auto outer=block;
				block=Block.init;
				scope(exit) block=outer;
				count(body);
				auto value=render(body,[name]~locals,depth+1);
				if(!block.bindings.length) return value;
				import std.array : join;
				return "(let "~block.bindings.join(", ")~" in "~value~")";
			}
			string child(uint id){ return render(b.at(id),locals,depth+1); }
			if(scoped) switch(n.op){
				case BoundOp.distributionZero:return "zeroD("~typeName(pool.view(b.type(t)).fields[0],locals)~")";
				case BoundOp.distributionMass:return "massD("~child(n.a)~")";
				case BoundOp.distributionBind:return "bindD("~child(n.a)~","~child(n.b)~")";
				case BoundOp.conditional:return "if "~child(n.a)~" then "~child(n.b)~" else "~child(n.c);
				default: break;
			}
			string axisHint(uint id) @safe {
				auto d=b.node(b.at(id));
				if(d.op==BoundOp.distributionWeight) return b.binderHint(b.at(d.a)).name;
				if(d.op==BoundOp.distributionInverseCover||d.op==BoundOp.distributionInversePart){
					auto xs=b.node(b.at(d.op==BoundOp.distributionInversePart?d.b:d.a));
					if(xs.op==BoundOp.vectorCons) return b.binderHint(b.at(xs.a)).name;
				}
				if(d.op==BoundOp.distributionRadiusImage) return b.binderHint(b.at(d.b)).name;
				if(d.op==BoundOp.distributionPushforwardOn){
					auto source=b.binderHint(b.at(d.b)).name;
					if(!source.length||source=="x") return "y";
				}
				if(d.op==BoundOp.distributionAdd||d.op==BoundOp.distributionScale) return axisHint(d.op==BoundOp.distributionScale?d.b:d.a);
				return "x";
			}
			string graphForm(BoundNode q,string axis,string[] names,uint level,bool group){
				string value(uint id){ return render(b.at(id),names,depth+level+1); }
				bool masked=q.op==BoundOp.apply;
				auto kernel=b.node(b.at(q.a)),fn=masked?b.node(b.at(kernel.b)):kernel,point=b.node(b.at(q.b));
				if((!masked||b.node(b.at(kernel.a)).op==BoundOp.lambda)&&fn.op==BoundOp.lambda&&(point.op==BoundOp.variable||point.op==BoundOp.scalar&&a.view(a.at(point.data)).op==Op.variable)){
					auto y=value(q.b),map=render(b.at(fn.a),[axis]~names,depth+level+1);
					auto pred=masked?render(b.at(b.node(b.at(kernel.a)).a),[axis]~names,depth+level+1):"";
					if(y!=axis&&!distributionOccurs(Parser(map).parseRawExpression(),y)&&
						(!masked||!distributionOccurs(Parser(pred).parseRawExpression(),y))){
						auto graph=(masked?"["~pred~"]·":"")~"λ["~axis~"]·"~unaryCall("δ",map)~"["~y~"]//λ["~y~"]";
						return group?"("~graph~")":graph;
					}
				}
				if(masked) return "("~value(q.a)~"("~value(q.b)~"))["~axis~"]";
				return "(graphFibreD("~value(q.a)~","~value(q.b)~"))["~axis~"]";
			}
			bool inverseSource(uint id){
				auto q=b.node(b.at(id));
				if(q.op==BoundOp.distributionAdd) return inverseSource(q.a)||inverseSource(q.b);
				if(q.op==BoundOp.distributionScale||q.op==BoundOp.distributionWeight) return inverseSource(q.b);
				return q.op==BoundOp.distributionRadiusImage||q.op==BoundOp.distributionInverseCover||q.op==BoundOp.distributionInversePart;
			}
			string coefficient(uint id,string[] names,uint level){
				auto text=render(b.at(id),names,depth+level+1,scalarType(Sort.real_));
				if(numericLiteral(text)) return text[0]=='-'?"("~text~")":text;
				// An ordered measure product is display syntax, not a scalar
				// parser input. Preserve the whole coefficient as a factor.
				import std.string : indexOf;
				foreach(name;names)
					if(rowCoordinates.get(name,false)&&text.indexOf(name)>=0) return "("~text~")";
				if(text.indexOf("∏(")>=0) return "("~text~")";
				auto p=Parser(text).parseRawExpression();
				// A product in coefficient position parses on the left. A
				// nested scaling on the right is kept grouped by mixture.
				if(p.name=="$mul"||p.name=="$pow"||p.name=="$ascribe"||p.name=="$iverson"||
					p.name=="$apply"||p.called||!p.args.length) return text;
				return "("~text~")";
			}
			string form(BoundTerm d,string axis,string[] names,uint level=0,bool group=false) @safe {
				enforce(level<128,"distribution formatting depth exceeded"); auto q=b.node(d);
				string value(uint id){ return render(b.at(id),names,depth+level+1); }
				string nested(uint id,bool parentheses=true){ return form(b.at(id),axis,names,level+1,parentheses); }
				string grouped(string body){ return group?"("~body~")":body; }
				switch(q.op){
					case BoundOp.distributionPathUp,BoundOp.distributionPathDown:{
						import qsym.orderedpath : CountedPath;
						CountedPath path;
						enforce(path.readPath(a,b,d.id),"lost ordered transition");
						auto count=path.upward?(path.symbolic?value(path.length):scalar.format(a,path.count)):value(path.bound);
						auto s=fresh([axis]~names,"s"),i=fresh([axis,s]~names,"i");
						auto label=fresh([s,i,axis]~names,"state");
						auto locals=[label,"#path"]~names;
						pathFields[label]=State(path.upward?count:"0",s~"["~count~"]",path.direct);
						auto end=form(b.at(path.stop),axis,locals,level+1,true);
						pathFields[label]=State(path.upward?i:"("~count~") sub "~i,s~"["~i~"]",path.direct);
						auto dest=s~"["~i~"+1]";
						string row;
						if(!path.simple) row=form(b.at(path.row),dest,locals,level+1,true);
						else if(path.direct) row=form(b.at(path.transition),dest,locals,level+1,true);
						else{
							auto z=fresh([s,i,axis]~locals,"z");
							auto draw=b.at(path.transition),type=typeName(pool.view(b.type(draw)).fields[0],locals);
							auto update=render(b.at(path.next),[z]~locals,depth+level+1,b.type(b.at(path.next)));
							row="(∫("~z~":"~type~"). "~unaryCall("δ",update)~"["~dest~"]·"~form(draw,z,locals,level+1,true)~")";
						}
						pathFields.remove(label);
						auto seed=b.at(path.direct?path.initial:path.seed);
						auto start=unaryCall("δ",render(seed,names,depth+level+1,b.type(seed)));
						auto ty=typeName(b.type(seed),names);
						if(!path.direct) ty="("~ty~")";
						return "(∫("~s~":"~ty~"^("~count~"+1)). "~end~"·(∏(0≤"~i~"<"~count~"). "~row~")·"~start~"["~s~"[0]])";
					}
					case BoundOp.distributionZero:return "0";
					case BoundOp.variable,BoundOp.global:return value(d.id)~"["~axis~"]";
					case BoundOp.distributionLebesgue:return "λ["~axis~"]";
					case BoundOp.distributionInversePart,BoundOp.distributionInverseCover:{
						bool part=q.op==BoundOp.distributionInversePart;
						auto vector=part?q.b:q.a,cell=b.node(b.at(vector)); string[] coords;
						while(cell.op==BoundOp.vectorCons){
							auto fn=b.node(b.at(cell.a));
							if(fn.op!=BoundOp.lambda) break;
							coords~=render(b.at(fn.a),[axis]~names,depth+level+1,scalarType(Sort.real_));
							cell=b.node(b.at(cell.b));
						}
						auto pred=part?b.node(b.at(q.a)):BoundNode.init;
						if(cell.op!=BoundOp.vectorNil||!coords.length||part&&pred.op!=BoundOp.lambda)
							return "("~(part?"inversePartD("~value(q.a)~",":"inverseCoverD(")~value(vector)~"))["~axis~"]";
						if(!part&&coords.length==1) return "λ[("~coords[0]~")]";
						import std.string:join;
						string restriction;
						if(part){
							auto x=fresh([axis]~names,b.binderHint(b.at(q.a)).name);
							restriction=" | "~x~". "~render(b.at(pred.a),[x]~names,depth+level+1);
						}
						return "λ["~coords.join(", ")~restriction~"]";
					}
					case BoundOp.distributionRadiusImage:{
						if(!b.printableSquareCover(q))
							return "(radiusImageD("~value(q.a)~","~value(q.b)~"))["~axis~"]";
						auto zero=a.at(b.node(b.at(q.a)).data)==a.real_(0);
						auto centre=render(b.at(q.a),names,depth+level+1,scalarType(Sort.real_));
						auto r=b.printedRadiusBody(b.at(q.b));
						auto radius=render(r,[axis]~names,depth+level+1,scalarType(Sort.real_));
						auto lower=zero?(b.node(r).op==BoundOp.primitive&&a.view(a.at(b.node(r).data)).op==Op.mul?
							"-("~radius~")":"-"~radius):centre~"-"~radius;
						return "λ["~lower~", "~(zero?"":centre~"+")~radius~"]";
					}
					case BoundOp.distributionDirac:return unaryCall("δ",render(b.at(q.a),names,depth+level+1,b.type(b.at(q.a))))~"["~axis~"]";
					case BoundOp.conditional:return grouped("if "~value(q.a)~" then "~nested(q.b,false)~" else "~nested(q.c,false));
					case BoundOp.bottom:return coordinate.length?"("~value(d.id)~")["~axis~"]":value(d.id);
					case BoundOp.apply:
						if(b.node(b.at(q.a)).op!=BoundOp.distributionMaskedGraph)
							return "("~value(d.id)~")["~axis~"]";
						goto case BoundOp.distributionGraphFibre;
					case BoundOp.distributionGraphFibre:return graphForm(q,axis,names,level,group);
					case BoundOp.distributionAdd:
						// Sums parse to the left. A sum on the right needs its
						// parentheses to retain the original presentation.
						return grouped(nested(q.a,b.node(b.at(q.a)).op!=BoundOp.distributionAdd)~"+"~nested(q.b));
					case BoundOp.distributionScale:{
						auto r=b.node(b.at(q.a));
						if(r.op==BoundOp.scalar&&a.isNumber(a.at(r.data))&&a.number(a.at(r.data))==Number(-1)) return "-("~nested(q.b)~")";
						if(b.node(b.at(q.b)).op==BoundOp.distributionDirac)
							return coefficient(q.a,names,level)~"·"~nested(q.b);
						// (r·d)[x] is strict scaling. Writing r·d[x] here
						// would weight d, which can differ for a missing r.
						return "("~value(d.id)~")["~axis~"]";
					}
					case BoundOp.distributionWeight:{
						auto f=b.node(b.at(q.a));
						if(f.op!=BoundOp.lambda) return "(weightD("~value(q.a)~","~value(q.b)~"))["~axis~"]";
						auto weight=render(b.at(f.a),[axis]~names,depth+level+1,scalarType(Sort.real_));
						bool singleBracket(string text){
							if(!text.length||text[0]!='[') return false;
							size_t depth;
							foreach(i,c;text){
								if(c=='[') ++depth;
								else if(c==']'&&--depth==0) return i+1==text.length;
							}
							return false;
						}
						bool atomic=numericLiteral(weight)||(!rowCoordinates.get(axis,false)&&singleBracket(weight));
						return (atomic?weight:"("~weight~")")~"·"~nested(q.b);
					}
					case BoundOp.distributionPushforwardOn:{
						auto pred=b.node(b.at(q.a)),map=b.node(b.at(q.b));
						bool unrestricted=pred.op==BoundOp.lambda&&b.node(b.at(pred.a)).op==BoundOp.scalar&&
							a.at(b.node(b.at(pred.a)).data)==a.boolean(true);
						if(pred.op!=BoundOp.lambda||map.op!=BoundOp.lambda||unrestricted&&!b.bareGraphSyntax(b.at(q.b)))
							return "(pushforwardOnD("~value(q.a)~","~value(q.b)~"))["~axis~"]";
						auto x=fresh([axis]~names,b.binderHint(b.at(q.b)).name),inner=[x]~names;
						auto f=render(b.at(map.a),inner,depth+level+1);
						auto guard=unrestricted?"":"·["~render(b.at(pred.a),inner,depth+level+1)~"]";
						return grouped("∫d"~x~" λ["~x~"]·"~unaryCall("δ",f)~"["~axis~"]"~guard);
					}
					case BoundOp.distributionRange:return "("~value(d.id)~")["~axis~"]";
					case BoundOp.distributionSum:{
						auto fn=b.at(q.a),f=b.node(fn);
						if(f.op!=BoundOp.lambda) return "(sumD("~value(q.a)~"))["~axis~"]";
						auto i=fresh([axis]~names,b.binderHint(fn).name);
						return "(∑("~i~":"~typeName(pool.view(b.type(fn)).fields[0],names)~"). "~form(b.at(f.a),axis,[i]~names,level+1)~")";
					}
					case BoundOp.distributionBind,BoundOp.distributionIntegral:{
						auto fn=b.at(q.op==BoundOp.distributionBind?q.b:q.a),f=b.node(fn);
						// Named coordinates permit a graph presentation of the
						// same bind. No independence of the fields is assumed.
						RetainedFields kept;
						bool available(){
							if(!coordinate.length||q.op!=BoundOp.distributionBind||!kept.read(b,d)) return false;
							foreach(i;0..kept.fields.length){
								auto dest=axis~RetainedFields.suffix(i+1);
								if(free.get(dest,false)) return false;
								foreach(name;names) if(dest==name) return false;
							}
							return true;
						}
						if(available()){
							import std.array : join;
							string[] factors;
							auto scopeNames=names;
							foreach(i;kept.slots)
								scopeNames=[axis~RetainedFields.suffix(i+1)]~scopeNames;
							size_t next;
							foreach(i,x;kept.fields){
								auto dest=axis~RetainedFields.suffix(i+1);
								rowCoordinates.set(dest,true);
								if(next<kept.slots.length&&kept.slots[next]==i){
									auto env=scopeNames[kept.draws.length-next..$];
									factors~=form(kept.draws[next],dest,env,level+1,true);
									++next;
								}else{
									auto valueAt=render(x,scopeNames,depth+level+1,b.type(x));
									factors~=unaryCall("δ",valueAt)~"["~dest~"]";
								}
							}
							return grouped(factors.join("·"));
						}
						if(q.op==BoundOp.distributionBind && f.op==BoundOp.lambda){
							auto row=b.node(b.at(f.a));
							if(row.op==BoundOp.conditional && b.depends(b.at(row.a),0)){
								bool keepsPoint(uint id){
									auto atom=b.node(b.at(id));
									return atom.op==BoundOp.distributionDirac && b.node(b.at(atom.a)).op==BoundOp.variable &&
										b.node(b.at(atom.a)).data==0;
								}
								bool keepYes=keepsPoint(row.b) && b.node(b.at(row.c)).op==BoundOp.distributionZero;
								bool keepNo=keepsPoint(row.c) && b.node(b.at(row.b)).op==BoundOp.distributionZero;
								if(keepYes || keepNo){
									auto test=render(b.at(row.a),[axis]~names,depth+level+1);
									auto source=nested(q.a,false);
									return grouped("if "~test~" then "~(keepYes?source:"0")~" else "~(keepNo?source:"0"));
								}
							}
						}
						// Keep unproved partial rows explicit: a missing coefficient or
						// output need not determine the native chart on the remaining fibres.
						bool maskedBind;
						if(q.op==BoundOp.distributionBind&&b.node(b.at(q.a)).op==BoundOp.distributionLebesgue&&f.op==BoundOp.lambda){
							auto row=b.node(b.at(f.a));
							maskedBind=(row.op==BoundOp.distributionScale||row.op==BoundOp.distributionWeight)&&
								b.node(b.at(row.b)).op==BoundOp.distributionDirac;
						}
						if(f.op!=BoundOp.lambda||maskedBind) return (q.op==BoundOp.distributionBind?"(bindD("~value(q.a)~","~value(q.b)~"))":"(integralD("~value(q.a)~"))")~"["~axis~"]";
						auto y=fresh([axis]~names,b.binderHint(fn).name),param=pool.view(b.type(fn)).fields[0];
						auto body=f.op==BoundOp.lambda?form(b.at(f.a),axis,[y]~names,level+1):"("~render(fn,names,depth+1)~"("~y~"))["~axis~"]";
						string measure;
						if(q.op==BoundOp.distributionBind){
							// An inverse form takes its target from the enclosing binder.
							// Give a nested integration source its own target explicitly.
							measure=inverseSource(q.a)?"·("~value(q.a)~")["~y~"]":"·("~form(b.at(q.a),y,names,level+1)~")";
						}
						return "(∫("~y~":"~typeName(param,names)~"). ("~body~")"~measure~")";
					}
					default:return "("~render(d,names,depth+level+1)~")["~axis~"]";
				}
			}
			if(!depth&&coordinate.length) return form(t,coordinate,locals);
			// A scalar times a Dirac form already reads as strict scaling.
			// For other operands, print the product at the value level.
			bool strictMixture(uint id){
				auto q=b.node(b.at(id));
				if(q.op==BoundOp.distributionAdd) return strictMixture(q.a)||strictMixture(q.b);
				return q.op==BoundOp.distributionScale&&b.node(b.at(q.b)).op!=BoundOp.distributionDirac;
			}
			string mixture(uint id,uint precedence,uint level){
				auto term=b.at(id),q=b.node(term);
				enforce(depth+level<(onSyntaxStack()?512:256),"function formatting depth exceeded");
				if(q.op==BoundOp.distributionAdd){
					auto sum=mixture(q.a,1,level+1)~"+"~mixture(q.b,2,level+1);
					return precedence>1?"("~sum~")":sum;
				}
				if(q.op==BoundOp.distributionScale){
					auto product=coefficient(q.a,locals,level)~"·"~mixture(q.b,3,level+1);
					return precedence>2?"("~product~")":product;
				}
				auto atom=render(term,locals,depth+level+1);
				return q.op==BoundOp.distributionDirac||q.op==BoundOp.variable||q.op==BoundOp.global||
					(q.op==BoundOp.apply&&b.node(b.at(q.a)).op!=BoundOp.distributionMaskedGraph)||
					q.op==BoundOp.guard||q.op==BoundOp.sequence||q.op==BoundOp.get?atom:"("~atom~")";
			}
			string projection(uint base,ulong index){
				while(b.node(b.at(base)).op==BoundOp.rest){ base=b.node(b.at(base)).a; ++index; }
				auto obj=b.node(b.at(base));
				if(obj.op==BoundOp.variable) if(auto state=locals[obj.data] in pathFields){
					if(!index) return state.time;
					if(state.direct) return state.value;
					return "get("~state.value~","~to!string(index-1)~")";
				}
				return "get("~child(base)~","~to!string(index)~")";
			}
			switch(n.op){
				case BoundOp.distributionRadiusImage:
					if(!b.printableSquareCover(n))
						return "radiusImageD("~render(b.at(n.a),locals,depth+1,scalarType(Sort.real_))~","~child(n.b)~")";
					goto case BoundOp.distributionZero;
				case BoundOp.distributionInverseCover,BoundOp.distributionInversePart:goto case BoundOp.distributionZero;
				case BoundOp.distributionKernel,BoundOp.distributionFixed:{
					auto fn=b.at(n.a),name=fresh(locals,scoped?"f":b.binderHint(fn).name);
					string binder=n.op==BoundOp.distributionKernel&&b.needsZeroBinder(t)?"μ₀":"μ";
					return binder~"("~name~":"~typeName(b.type(t),locals)~"). "~bodyOf(b.at(b.node(fn).a),name);
				}
				case BoundOp.distributionRetry:{
					auto h=b.binderHint(t).name,name=fresh(locals,h.length?h:"d");
					auto binder="μ("~name~":"~typeName(b.type(t),locals)~"). ",r=b.node(b.at(n.a));
					if(r.op==BoundOp.scalar&&a.at(r.data)==a.real_(0)) return binder~child(n.b);
					return binder~mixture(n.b,1,0)~"+"~coefficient(n.a,locals,0)~"·"~name;
				}
				case BoundOp.distributionMaskedGraph:return "maskedGraphD("~child(n.a)~","~child(n.b)~")";
				case BoundOp.distributionDirac:{
					auto point=b.at(n.a);
					TypeId inferred;
					if(b.node(point).op==BoundOp.pair){
						// Numeric tuples can promote to a vector. A tuple
						// without a common element type needs no annotation.
						auto fields=pool.view(b.type(point)).fields,common=fields[0];
						foreach(field;fields[1..$]){
							common=commonType(common,field);
							if(common==TypeId.init){ inferred=b.type(point); break; }
						}
					}
					return unaryCall("δ",render(point,locals,depth+1,inferred));
				}
				case BoundOp.distributionMass:{
					if(checkedQuery){
						import qsym.formatquery : callbackMass;
						BoundTerm call;
						if(auto field=callbackMass(a,b,b.at(n.a),call)) return child(call.id)~field;
					}
					auto axis=fresh(locals,axisHint(n.a)),ty=pool.view(b.type(b.at(n.a))).fields[0];
					return (ty==scalarType(Sort.real_)?"∫d"~axis~" ":"∫("~axis~":"~typeName(ty,locals)~"). ")~form(b.at(n.a),axis,locals);
				}
				case BoundOp.distributionGraphMass:{
					auto axis=fresh(locals);
					return "∫d"~axis~" "~graphForm(n,axis,locals,0,false);
				}
				case BoundOp.distributionDensityAt:{
					auto point=b.node(b.at(n.b));
					if(point.op==BoundOp.variable&&!b.depends(b.at(n.a),point.data)){
						auto axis=locals[point.data];
						auto source=b.at(n.a),op=b.node(source).op,body=form(source,axis,locals);
						return (op==BoundOp.variable||op==BoundOp.global?body:"("~body~")")~"//λ["~axis~"]";
					}
					// A partial query cannot be introduced by a new lambda application:
					// reparsing that application also introduces a definedness guard.
					if(point.op!=BoundOp.scalar||!a.isNumber(a.at(point.data))) return "densityAtD("~child(n.a)~","~child(n.b)~")";
					auto axis=fresh(locals,"x"); return "(λ("~axis~":ℝ). ("~form(b.at(n.a),axis,locals)~")//λ["~axis~"])("~child(n.b)~")";
				}
				case BoundOp.conditional:
					if(pool.view(b.type(t)).kind!=TypeKind.distribution) return "(if "~child(n.a)~" then "~child(n.b)~" else "~child(n.c)~")";
					goto case BoundOp.distributionZero;
				case BoundOp.distributionRange:return "rangeD("~child(n.a)~","~child(n.b)~")";
				case BoundOp.distributionPathDown,BoundOp.distributionPathUp,BoundOp.distributionZero,BoundOp.distributionGraphFibre,BoundOp.distributionLebesgue,BoundOp.distributionAdd,BoundOp.distributionScale,BoundOp.distributionWeight,BoundOp.distributionIntegral,BoundOp.distributionSum,BoundOp.distributionPushforwardOn,BoundOp.distributionBind:{
					if((n.op==BoundOp.distributionScale||n.op==BoundOp.distributionAdd)&&strictMixture(t.id))
						return mixture(t.id,0,0);
					auto axis=fresh(locals,t==result.reduction.output&&result.outputAxis.length?result.outputAxis:axisHint(t.id));
					return "Λ("~axis~":"~typeName(pool.view(b.type(t)).fields[0],locals)~"). "~form(t,axis,locals);
				}
				case BoundOp.unit:return "()";
				case BoundOp.vectorNil:return "(():"~typeName(b.type(t),locals)~")";
				case BoundOp.vectorCons,BoundOp.pair:
					string text="("; auto current=t; bool first=true;
					while(b.node(current).op==BoundOp.vectorCons||b.node(current).op==BoundOp.pair){
						auto q=b.node(current); if(!first) text~=","; text~=child(q.a); first=false; current=b.at(q.b);
					}
					if(b.node(current).op!=BoundOp.unit&&b.node(current).op!=BoundOp.vectorNil){
						// Eta reduction can replace a literal suffix by the original
						// vector or tuple. Print its remaining fields in order.
						auto tail=pool.view(b.type(current));
						auto count=tail.kind==TypeKind.vector?tail.length:tail.fields.length;
						foreach(i;0..count) text~=","~projection(current.id,i);
					}else if(b.node(t).b==current.id) text~=",";
					text~=")";
					if(n.op!=BoundOp.pair||expected==b.type(t)) return text;
					return "("~text~":"~typeName(b.type(t),locals)~")";
				case BoundOp.first:return projection(n.a,0);
				case BoundOp.rest:
					auto v=pool.view(b.type(b.at(n.a))); string text="(";
					foreach(i;1..v.fields.length){ if(i!=1) text~=","; text~=projection(n.a,i); }
					if(v.fields.length==2) text~=","; return text~")";
				case BoundOp.get:
					auto index=b.node(b.at(n.b));
					if(index.op==BoundOp.scalar&&a.isNumber(a.at(index.data))&&a.number(a.at(index.data)).re.small)
						return projection(n.a,cast(ulong)a.number(a.at(index.data)).re.integer);
					return "get("~child(n.a)~","~child(n.b)~")";
				case BoundOp.tensor:
					auto op=cast(TensorOp)n.data;
					if(op==TensorOp.dot) return "dot("~child(n.a)~","~child(n.b)~")";
					auto right=child(n.b),exponent=b.node(b.at(n.b));
					if(op==TensorOp.power&&exponent.op!=BoundOp.variable&&exponent.op!=BoundOp.global&&
						!(exponent.op==BoundOp.scalar&&!a.view(a.at(exponent.data)).arity)) right="("~right~")";
					return "("~child(n.a)~(op==TensorOp.add?"+":op==TensorOp.mul?"·":op==TensorOp.power?"^":"@")~right~")";
				case BoundOp.fixed:
					auto name=fresh(locals,b.binderHint(t).name); return "μ("~name~":"~typeName(b.type(t),locals)~"). "~bodyOf(b.at(n.a),name);
				case BoundOp.bottom:return "undefined("~typeName(b.type(t),locals)~")";
				case BoundOp.finiteSum:
					auto fn=b.at(n.a),body=b.node(fn),name=fresh(locals,b.binderHint(fn).name);
					return "∑("~name~":ℕ). ["~name~"<"~child(n.b)~"]·("~render(b.at(body.a),[name]~locals,depth+1)~")";
				case BoundOp.summation:
					auto fn=b.at(n.a),body=b.node(fn),ctx=b.context(b.at(body.a));
					auto name=fresh(locals,b.binderHint(fn).name);
					return "∑("~name~":"~typeName(b.type(b.variable(ctx,0)),locals)~"). "~render(b.at(body.a),[name]~locals,depth+1);
				case BoundOp.limit:
					auto fn=b.at(n.a),name=fresh(locals,b.binderHint(fn).name);
					return "lim["~name~"→"~(n.data?"-∞":"∞")~"] "~render(b.at(b.node(fn).a),[name]~locals,depth+1);
				case BoundOp.lambda,BoundOp.set:
					auto h=b.binderHint(t),kept=n.op==BoundOp.lambda?leading.get(t.id,""):"";
					auto name=fresh(locals,!depth&&binder.length?binder:scoped?"x":kept.length?kept:h.name),param=typeName(pool.view(b.type(t)).fields[0],locals),bodyTerm=b.at(n.a),v=b.node(bodyTerm);
					if(n.op==BoundOp.lambda&&v.op==BoundOp.guard){
						auto refinement=kept.length?leadingRefinement.get(t.id,""):h.refinement;
						auto bound=fresh(locals,refinement.length?refinement:name);
						param="{"~bound~":"~param~" | "~render(b.at(v.a),[bound]~locals,depth+1)~"}"; bodyTerm=b.at(v.b);
					}
					auto body=bodyOf(bodyTerm,name);
					return n.op==BoundOp.lambda?"λ("~name~":"~param~"). "~body:"{"~name~":"~param~" | "~body~"}";
				case BoundOp.global:return functions[n.data].name;
				case BoundOp.typeValue:return typeName(b.typeDenoted(t),locals);
				case BoundOp.typeEq:return "("~child(n.a)~"="~child(n.b)~")";
				case BoundOp.equal:
					string operand(uint id){ auto op=b.node(b.at(id)).op; return op==BoundOp.lambda||op==BoundOp.fixed?"("~child(id)~")":child(id); }
					return "("~operand(n.a)~"="~operand(n.b)~")";
				case BoundOp.apply:
					auto f=b.node(b.at(n.a));
					if(f.op==BoundOp.variable&&locals[f.data]=="#path"){
						import qsym.orderedpath : CountedPath;
						auto next=b.at(CountedPath.nextOf(b,t.id));
						return unaryCall("δ",render(next,locals,depth+1,b.type(next)));
					}
					if(f.op==BoundOp.distributionKernel||f.op==BoundOp.fixed){
						import qsym.productterm : distributionFactors;
						BoundTerm count,kernel;
						if(f.op==BoundOp.fixed?numericFactors(a,b,t,count,kernel):distributionFactors(a,b,t,count,kernel)){
							auto limit=child(count.id),fn=b.node(kernel);
							if(fn.op!=BoundOp.lambda) return "prodN("~limit~","~child(kernel.id)~")";
							auto index=fresh(locals,b.binderHint(kernel).name);
							return "∏("~index~"<"~limit~"). "~render(b.at(fn.a),[index]~locals,depth+1);
						}
					}
					if(f.op==BoundOp.distributionMaskedGraph) goto case BoundOp.distributionGraphFibre;
					auto parameter=pool.view(b.type(b.at(n.a))).fields[0];
					auto callee=child(n.a);
					if(f.op!=BoundOp.variable&&f.op!=BoundOp.global&&(!scoped||n.a !in block.keys))
						callee="("~callee~")";
					return unaryCall(callee,render(b.at(n.b),locals,depth+1,parameter));
				case BoundOp.sequence:return "seq("~child(n.a)~","~child(n.b)~")";
				case BoundOp.subset:return "("~child(n.a)~"⊆"~child(n.b)~")";
				case BoundOp.member:return "("~child(n.b)~"∈"~child(n.a)~")";
				case BoundOp.polylog:return "polylog("~child(n.a)~","~child(n.b)~")";
				case BoundOp.popcount:return "popcount("~child(n.a)~")";
				case BoundOp.chooseN:return "choose("~child(n.a)~","~child(n.b)~")";
				case BoundOp.derivative:return "derivR("~child(n.a)~")";
				case BoundOp.domain:return "domain("~child(n.a)~")";
				case BoundOp.defined:return "defined("~child(n.a)~")";
				case BoundOp.holds:return "holds("~child(n.a)~")";
				case BoundOp.guard:return "guard("~child(n.a)~","~child(n.b)~")";
				case BoundOp.variable:
					if(auto state=locals[n.data] in pathFields)
						return "("~state.time~","~(state.direct?"":"…")~state.value~")";
					Sort sort; if(!scalarSort(b.type(t),sort)) return locals[n.data]; break;
				case BoundOp.scalar,BoundOp.primitive:break;
				default:assert(0);
			}
			auto printer=scalar; printer.variables=printer.variables.dup; Table!(uint,uint) memo;
			// A binder may take the name of a declared scalar that the result
			// does not read: the overload check reads the binder there.
			foreach(ref declared;printer.variables) if(!free.get(declared.name,false)) foreach(local;locals) if(declared.name==local){ declared.name="#"~declared.name; break; }
			// Use identifiers of the known operand types while checking scalar
			// overloads. An application or binder is printed in its own scope.
			Table!(string,string) spelling; uint serial;
			string placeholder(string display){
				string token;
				for(;;){
					token=fresh(locals,"qsymOperand"~to!string(serial++)); bool used;
					foreach(p;printer.variables) if(p.name==token){ used=true; break; }
					if(!used) break;
				}
				spelling.set(token,display); return token;
			}
			string restore(string text){
				if(!serial) return text;
				import qsym.lexer:Lexer,TokenKind;
				import std.array:appender;
				auto lexer=Lexer(text),out_=appender!string(); size_t start;
				for(;;){
					auto token=lexer.next(); if(token.kind==TokenKind.end) break;
					if(token.kind!=TokenKind.identifier) continue;
					auto display=spelling.get(token.text,""); if(!display.length) continue;
					out_.put(text[start..token.offset]); out_.put(display);
					start=token.offset+token.text.length;
				}
				out_.put(text[start..$]); return out_.data;
			}
			// The scalar printer orders variables by their identifiers. Hidden
			// higher-order operands need a stable order across reparsing a sum
			// or product. Range sums keep their own group because they reparse
			// through their masked, unbounded spelling.
			struct PrintedOperand{ uint id; string text; Sort sort; }
			PrintedOperand[] variables,opaque,sums;
			Table!(uint,bool) visited;
			void allocate(BoundTerm x){
				if(visited.get(x.id,false)) return;
				visited.set(x.id,true);
				auto v=b.node(x);
				switch(v.op){
					case BoundOp.scalar: memo.set(x.id,v.data); return;
					case BoundOp.primitive:
						if(scoped&&x!=t&&block.uses.get(x.id,0)>1) break;
						allocate(b.at(v.a)); if(v.b!=uint.max) allocate(b.at(v.b)); return;
					default:break;
				}
				Sort sort; enforce(scalarSort(b.type(x),sort),"non-scalar primitive argument");
				auto name=v.op==BoundOp.variable?locals[v.data]:render(x,locals,depth+1);
				auto atomic=v.op==BoundOp.variable||v.op==BoundOp.apply||v.op==BoundOp.chooseN||v.op==BoundOp.popcount||v.op==BoundOp.polylog;
				if(scoped) atomic=atomic||x.id in block.keys||v.op==BoundOp.holds||v.op==BoundOp.guard||
					v.op==BoundOp.first||v.op==BoundOp.get||v.op==BoundOp.defined||v.op==BoundOp.distributionMass;
				if(!atomic)
					name="("~name~")";
				// Inside a larger scalar expression a product binder needs
				// parentheses so that a trailing operand stays outside it.
				import std.string : startsWith;
				if(v.op==BoundOp.apply&&name.startsWith("∏")) name="("~name~")";
				if(v.op==BoundOp.variable) variables~=PrintedOperand(x.id,name,sort);
				else if(v.op==BoundOp.finiteSum||v.op==BoundOp.summation) sums~=PrintedOperand(x.id,name,sort);
				else opaque~=PrintedOperand(x.id,name,sort);
			}
			allocate(t);
			import std.algorithm:sort;
			// The scalar printer orders factors by variable index. Allocate bound
			// variables in binder order so an equivalent reordering of the tree
			// cannot reverse two printed factors on the next pass.
			sort!((x,y)=>b.node(b.at(x.id)).data>b.node(b.at(y.id)).data)(variables);
			foreach(v;variables){
				memo.set(v.id,a.variable(v.sort,cast(uint)printer.variables.length).id);
				// A compound target such as r[i]₁ is a single bound operand.
				auto token=rowCoordinates.get(v.text,false)?placeholder(v.text):v.text;
				printer.variables~=Parameter(token,v.sort);
			}
			auto totalVariables=printer.variables.length;
			foreach(group;[opaque,sums]){
				sort!((x,y)=>x.text==y.text?x.sort<y.sort:x.text<y.text)(group);
				foreach(s;group){
					memo.set(s.id,a.variable(s.sort,cast(uint)printer.variables.length).id);
					printer.variables~=Parameter(placeholder(s.text),s.sort);
				}
			}
			Term flatten(BoundTerm x){
				auto found=memo.get(x.id,uint.max); if(found!=uint.max) return a.at(found);
				auto v=b.node(x); Term[] args=[flatten(b.at(v.a))]; if(v.b!=uint.max) args~=flatten(b.at(v.b));
				auto r=a.viewRebuild(a.at(v.data),args,true);
				memo.set(x.id,r.id); return r;
			}
			auto flat=flatten(t),typed=printer.format(a,flat,totalVariables);
			if(expected==b.type(t)&&numericLiteral(typed)) return typed;
			bool same;
			try{ auto check=printer; same=a.sort(check.parse(a,typed))==a.sort(flat); }catch(Exception){}
			auto text=restore(typed);
			return same?text:"("~text~":"~typeName(scalarType(a.sort(flat)))~")";
		}
		if(outcomes&&!result.exhausted&&!result.outputAxis.length){
			import qsym.finite : observedSupport,WeightedAtom;
			import std.array : appender;
			// A distribution returned by Marginal is itself one outcome.
			// Collect its atoms without flattening it into the enclosing law.
			string law(BoundTerm root,uint level){
				import qsym.orbit : latticeLaw,LatticeLaw;
				LatticeLaw orbit;
				if(integration==IntegrationLevel.full&&latticeLaw(a,b,root,orbit))
					return "Λ(x:"~typeName(pool.view(b.type(root)).fields[0])~"). "~orbit.measure("x");
				WeightedAtom[] atoms;
				if(level>=128||!observedSupport(a,b,root,atoms)) return null;
				if(!atoms.length) return "Λ(x:"~typeName(pool.view(b.type(root)).fields[0])~"). 0";
				auto text=appender!string;
				foreach(i,atom;atoms){
					if(i) text.put("+");
					if(!atom.weight.one) text.put(atom.weight.toString~"·");
					auto point=b.at(b.node(atom.dirac).a);
					if(pool.view(b.type(point)).kind==TypeKind.distribution){
						auto inner=law(point,level+1);
						if(!inner.length) return null;
						text.put(unaryCall("δ",inner));
					}else text.put(render(atom.dirac,[]));
				}
				return text.data;
			}
			if(auto compact=law(result.reduction.output,0)) return compact;
		}
		if(result.outputAxis.length&&pool.view(b.type(result.reduction.output)).kind==TypeKind.distribution){
			auto closed=render(result.reduction.output,[]);
			// Render the same scoped form without the implicit root abstraction.
			auto prefix="Λ("; if(closed.length>=prefix.length&&closed[0..prefix.length]==prefix){
				import std.string:indexOf;
				auto end=closed.indexOf("). ");
				if(end>=0){
					auto body=closed[cast(size_t)end+3..$];
					if(body.indexOf("∏(")<0&&distributionOutputAxis(Parser(body).parseRawExpression()).length) return body;
					return closed;
				}
			}
			return "("~closed~")["~result.outputAxis~"]";
		}
		return render(result.reduction.output,names);
	}
	private string exportResult(Arena a,FunctionResult result){
		if(result.scalarOnly) return result.domainQuery?exportDomainLean(a,result.scalarInput,result.scalar):exportLean(a,result.scalar);
		auto code=result.bindings.exportLean(result.reduction,result.lowered);
		if(!result.lowered) return code;
		auto part=replace(exportLean(a,result.scalar,ScalarClaims.refinement),leanExportHeader,"");
		part=replace(part,"QSym.Certificate","QSym.FunctionScalar"); code~=part;
		auto r=result.scalar,embedded=a.castTo(r.output,a.sort(r.proofInput));
		string hypotheses,arguments;
		foreach(i,f;r.assumptions){
			auto h="h"~to!string(i); hypotheses~=" ("~h~" : Expr.eval ξ FunctionScalar.n"~to!string(f.id)~" = some true)"; arguments~=" "~h;
		}
		auto dimArg=result.bindings.dependent?" ξ.natural":"";
		auto original="((BindingCertificate.t"~to!string(result.reduction.input.id)~dimArg~" γ).eval ξ ρ)";
		auto output="(FunctionScalar.n"~to!string(embedded.id)~".eval ξ)";
		code~="namespace QSym.FunctionCertificate\n";
		code~="theorem refinement (γ : Binding.Globals) (ξ : Env) (ρ : Binding.Env [])"~hypotheses~" : Value.Refines "~original~" "~output~" :=\n"~
			"  Eq.mpr (congrArg (fun x => Value.Refines x "~output~") (BindingCertificate.lowered γ ξ ρ)) (FunctionScalar.refinement ξ"~arguments~")\n";
		code~="theorem sound (γ : Binding.Globals) (ξ : Env) (ρ : Binding.Env [])"~hypotheses~" (h : Value.Defined "~original~") : "~original~" = "~output~" :=\n"~
			"  (refinement γ ξ ρ"~arguments~").eq_of_defined h\n#qsym_check_axioms refinement\n#qsym_check_axioms sound\n";
		if(result.domainQuery) code~="theorem domain (γ : Binding.Globals) (ξ : Env) (ρ : Binding.Env [])"~hypotheses~" : "~original~" = "~output~" :=\n"~
			"  sound γ ξ ρ"~arguments~" ⟨_, rfl⟩\n#qsym_check_axioms domain\n";
		return code~"end QSym.FunctionCertificate\n";
	}
	string exportCertificate(Arena a,FunctionResult result,FunctionAssumption[] facts=[]){
		if(!onSyntaxStack()){
			bool deep=result.deepSource;
			foreach(f;facts) deep|=f.origin.deepSource;
			if(deep) return withSyntaxStack(() => exportCertificate(a,result,facts));
		}
		auto code=exportResult(a,result); bool expanded;
		foreach(f;facts) expanded|=!f.origin.scalarOnly;
		if(!expanded||!result.scalarOnly&&!result.lowered) return code;
		enforce(facts.length==result.scalar.assumptions.length,"assumption certificate count mismatch");
		auto main=result.scalarOnly?"Certificate":"FunctionScalar";
		string hypotheses,arguments;
		foreach(i,f;facts){
			enforce(f.term==result.scalar.assumptions[i],"assumption certificate changed");
			auto h="h"~to!string(i); string source,proof=h;
			if(f.origin.scalarOnly) source="("~main~".n"~to!string(f.term.id)~".eval ξ)";
			else{
				auto prefix="QSym.Assumption"~to!string(i),r=f.origin.reduction;
				auto part=replace(f.origin.bindings.exportLean(r,true),leanExportHeader,"");
				part=replace(part,"QSym.BindingScalar",prefix~".BindingScalar");
				part=replace(part,"QSym.BindingCertificate",prefix~".BindingCertificate"); code~=part;
				auto binding="Assumption"~to!string(i)~".BindingCertificate";
				source="(("~binding~".t"~to!string(r.input.id)~" γ).eval ξ ρ)";
				proof="(Eq.trans ("~binding~".lowered γ ξ ρ).symm "~h~")";
			}
			hypotheses~=" ("~h~" : "~source~" = some true)"; arguments~=" "~proof;
		}
		code~="namespace QSym.AssumptionCertificate\n";
		auto parameters=" (γ : Binding.Globals) (ξ : Env) (ρ : Binding.Env [])"~hypotheses;
		if(result.scalarOnly&&result.domainQuery){
			auto input="(DomainCertificate.n"~to!string(result.scalarInput.id)~".eval ξ)";
			auto output="(Certificate.n"~to!string(result.scalar.output.id)~".eval ξ)";
			code~="theorem domain"~parameters~" : Domain.Correct "~input~" "~output~" :=\n  DomainCertificate.domain_correct ξ"~arguments~"\n#qsym_check_axioms domain\n";
		}else{
			auto r=result.scalar,embedded=a.castTo(r.output,a.sort(r.proofInput));
			auto input=result.scalarOnly?"(Certificate.n"~to!string(r.proofInput.id)~".eval ξ)":
				"((BindingCertificate.t"~to!string(result.reduction.input.id)~" γ).eval ξ ρ)";
			auto output="("~main~".n"~to!string(embedded.id)~".eval ξ)";
			auto call=result.scalarOnly?"Certificate.refinement ξ":"FunctionCertificate.refinement γ ξ ρ";
			code~="theorem refinement"~parameters~" : Value.Refines "~input~" "~output~" :=\n  "~call~arguments~"\n#qsym_check_axioms refinement\n";
			if(result.domainQuery) code~="theorem domain"~parameters~" : "~input~" = "~output~" :=\n  FunctionCertificate.domain γ ξ ρ"~arguments~"\n#qsym_check_axioms domain\n";
		}
		return code~"end QSym.AssumptionCertificate\n";
	}

}
