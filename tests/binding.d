module binding_tests;
import qsym;
import qsym.binding;
import qsym.types:TypeKind,TypePool,TypeId;
import std.exception:enforce,assertThrown;
import std.file:write,mkdirRecurse;
import std.path:buildPath;
import std.string:indexOf;
@safe:

private struct Artifact{ string name,code; }
private Artifact[] run(){
	auto owner=Session.open(),a=owner.arena;
	auto b=new Bindings(a),s=b.empty(),nat=b.scalarType(Sort.natural),realType=b.scalarType(Sort.real_);
	auto sn=b.push(s,nat),snn=b.push(sn,nat);
	auto plus=a.add(a.variable(Sort.natural,0),a.variable(Sort.natural,1));
	auto x=b.variable(snn,1),y=b.variable(snn,0);
	auto add=b.lambda(b.lambda(b.primitive(plus,[x,y])));
	auto one=b.scalar(s,a.natural_(1)),two=b.scalar(s,a.natural_(2));
	Artifact[] artifacts;
	void check(string name,BoundTerm input,Term expected=Term.init,bool domains=false){
		auto r=b.normalize(input,4096,domains);
		enforce(!r.exhausted,name~" exhausted");
		enforce(b.normalize(r.output,4096,domains).output==r.output,name~" not idempotent");
		enforce(b.type(input)==b.type(r.output)&&b.context(input)==b.context(r.output),name~" changed type or context");
		if(expected!=Term.init) enforce(simplify(a,b.lower(r.output)).output==simplify(a,expected).output,name~" wrong result");
		artifacts~=Artifact(name,b.exportLean(r,expected!=Term.init));
	}
	auto curried=b.apply(b.apply(add,one),two);
	check("Curried",curried,a.natural_(3));
	check("PartialApplication",b.apply(add,one));
	check("Lambda",add);
	enforce(artifacts[$-1].code.indexOf("\ntheorem p")<0&&artifacts[$-1].code.indexOf("Binding.Reduction.refl ")>=0,
		"unchanged nested binders need only reflexivity");
	check("Shadow",b.apply(b.apply(b.lambda(b.lambda(y)),one),two),a.natural_(2));
	check("Capture",b.apply(b.apply(b.lambda(b.lambda(x)),one),two),a.natural_(1));
	auto global=a.variable(Sort.natural,0);
	check("Global",b.apply(b.lambda(b.scalar(sn,global)),two),global);
	auto fty=b.typePool.function_(nat,nat),sf=b.push(s,fty),sfn=b.push(sf,nat);
	auto apply=b.lambda(b.lambda(b.apply(b.variable(sfn,1),b.variable(sfn,0))));
	auto identity=b.lambda(b.variable(sn,0));
	check("IdentityArithmetic",b.apply(identity,b.primitive(plus,[one,two])),a.natural_(3));
	enforce(artifacts[$-1].code.indexOf(" := binaryTerm ")>=0,
		"reified primitive operators should get their indices from the typed operands");
	auto sharedBody=b.variable(sn,0);
	foreach(i;0..8) sharedBody=b.primitive(plus,[sharedBody,sharedBody]);
	check("SharedBody",b.apply(b.lambda(sharedBody),two),a.natural_(512));
	enforce(artifacts[$-1].code.length<50_000,"expanded a shared binding proof");
	// A large closure crosses several binders. Only the innermost term
	// actually needs a shifted copy. Its size must not multiply by the
	// number of scopes crossed when building the transformed DAG.
	{
		auto large=sharedBody;
		foreach(i;0..48) large=b.primitive(plus,[large,large]);
		auto callback=b.lambda(large);
		enum depth=32;
		auto nested=sf;
		foreach(i;0..depth) nested=b.push(nested,nat);
		auto body=b.apply(b.variable(nested,depth),b.variable(nested,0));
		foreach(i;0..depth) body=b.lambda(body);
		auto before=b.scalar(s,a.natural_(71001)).id;
		auto result=b.substitute(body,s,[callback]);
		auto after=b.scalar(s,a.natural_(71002)).id;
		enforce(after-before<256,"captured callback replicated at intermediate scopes");
		auto target=s; foreach(i;0..depth) target=b.push(target,nat);
		auto applied=b.apply(b.rename(callback,target,[]),b.variable(target,0));
		foreach(i;0..depth) applied=b.lambda(applied);
		enforce(result==applied,"captured callback given the wrong scope");
	}
	auto openBody=b.primitive(plus,[x,y]);
	foreach(i;0..8) openBody=b.primitive(plus,[openBody,openBody]);
	check("SharedUnderLambda",b.apply(b.lambda(b.lambda(openBody)),two));
	enforce(artifacts[$-1].code.indexOf("Binding.Substitutes.lam")>=0,
		"large substitutions under a binder should share checked subterms");
	// A captured function keeps the large base case open while a nested
	// recursive call exercises simultaneous substitution of self and argument.
	auto recursiveContext=b.push(b.push(sf,fty),nat);
	auto argument=b.variable(recursiveContext,0),recursive=b.variable(recursiveContext,1);
	auto captured=b.variable(recursiveContext,2),baseCase=argument;
	foreach(i;0..68) baseCase=b.apply(captured,baseCase);
	auto zero=b.scalar(recursiveContext,a.natural_(0));
	auto branch=b.conditional(b.equal(argument,zero),baseCase,b.apply(recursive,b.apply(recursive,argument)));
	auto recursiveFunction=b.fixed(b.lambda(branch));
	auto residual=b.exportLean(b.normalize(recursiveFunction,0));
	enforce(residual.indexOf("theorem fixed")<0 && residual.indexOf("noncomputable def rec")<0,
		"a residual function requires no proof of its fixed-point equation");
	auto applied=b.apply(recursiveFunction,b.scalar(sf,a.natural_(0)));
	auto unrolled=b.normalize(applied,4096,true);
	auto code=b.exportLean(unrolled);
	enforce(!unrolled.exhausted&&code.indexOf("Binding.Substitutes.unroll ")>=0&&
		code.indexOf("private noncomputable def sigma")>=0&&code.indexOf("Binding.Expr.eval_unused_recursion ")>=0,
		"missing checked recursion unfolding");
	artifacts~=Artifact("CapturedRecursion",code);
	// Substitute a large open value beneath two lambdas. The shift of its
	// shared tree should be checked directly, independently of tree size.
	auto combineType=b.typePool.function_(nat,fty),outer=b.push(s,combineType);
	auto inner=b.push(outer,nat),combine=b.variable(inner,1),expanded=b.variable(inner,0);
	foreach(i;0..9) expanded=b.apply(b.apply(combine,expanded),expanded);
	auto param=b.push(outer,fty),bound=b.push(b.push(param,nat),nat);
	auto call=b.apply(b.variable(bound,2),b.variable(bound,1));
	auto nesting=b.lambda(b.lambda(b.lambda(b.sequence(b.variable(bound,0),call))));
	auto shifted=b.normalize(b.apply(nesting,b.lambda(expanded)),1);
	auto shiftCertificate=b.exportLean(shifted);
	enforce(shiftCertificate.indexOf("Binding.Substitutes.variableImage ")>=0,"missing checked capture shift");
	artifacts~=Artifact("ShiftedArgument",shiftCertificate);
	// A short captured function can still cross a long run of binders.
	auto deepContext=b.push(outer,fty);
	foreach(i;0..9) deepContext=b.push(deepContext,nat);
	auto deepCall=b.apply(b.variable(deepContext,9),b.variable(deepContext,0));
	foreach(i;0..10) deepCall=b.lambda(deepCall);
	auto smaller=b.lambda(b.apply(b.apply(combine,b.variable(inner,0)),b.variable(inner,0)));
	auto deepShift=b.exportLean(b.normalize(b.apply(deepCall,smaller),1));
	enforce(deepShift.indexOf("Binding.Substitutes.variableImage ")>=0,
		"a short substitution under many binders needs an explicit variable-image proof");
	artifacts~=Artifact("DeepShift",deepShift);
	check("HigherOrder",b.apply(b.apply(apply,identity),two),a.natural_(2));
	auto self=b.lambda(b.variable(sf,0));
	check("FunctionArgument",b.apply(b.apply(self,identity),one),a.natural_(1));
	// Apply a function-valued atom at a known argument before reducing
	// either branch under its binder. The unused branch exceeds the budget.
	auto arg=b.variable(sn,0),unused=arg;
	foreach(i;0..32) unused=b.sequence(arg,unused);
	auto success=b.scalar(sn,a.natural_(1));
	auto callback=b.lambda(b.conditional(b.equal(arg,success),success,unused));
	// The same staging applies to a function produced by an ordinary
	// application. Keep the argument check even for a constant body.
	auto invoke=b.apply(b.apply(apply,callback),one);
	auto staged=b.normalize(invoke,24,true);
	enforce(!staged.exhausted&&staged.output==one,"evaluated the unused branch of a returned closure");
	artifacts~=Artifact("ReturnedClosure",b.exportLean(staged));
	auto absent=b.apply(b.apply(apply,b.lambda(success)),b.bottom(s,nat));
	enforce(b.normalize(absent,24,true).output==b.bottom(s,nat),"lost the returned closure's argument domain");
	auto sharedFn=b.apply(apply,identity);
	check("SharedClosure",b.tuple(s,[b.apply(sharedFn,one),sharedFn]),Term.init,true);
	auto atom=b.distribution(s,BoundOp.distributionDirac,[callback]);
	auto useAtom=b.apply(b.variable(sf,0),b.scalar(sf,a.natural_(1)));
	auto use=b.lambda(b.distribution(sf,BoundOp.distributionDirac,[useAtom]));
	auto observed=b.distribution(s,BoundOp.distributionBind,[atom,use]);
	auto observedResult=b.normalize(observed,16,true);
	enforce(!observedResult.exhausted&&observedResult.output==b.distribution(s,BoundOp.distributionDirac,[one]),
		"bind evaluated the unused branch of a function-valued atom");
	artifacts~=Artifact("FunctionAtom",b.exportLean(observedResult));
	check("OpenApplication",b.apply(b.lambda(b.variable(snn,1)),b.variable(sn,0)));
	check("OpenFunction",b.apply(b.lambda(b.variable(b.push(sf,nat),1)),b.scalar(sf,a.natural_(0))));
	auto sr=b.push(s,realType),zr=b.scalar(s,a.real_(0)),zeroBody=b.scalar(sr,a.real_(0));
	auto undefined=a.inv(a.real_(0));
	check("IdentityPartial",b.apply(b.lambda(b.variable(sr,0)),b.scalar(s,undefined)),undefined);
	auto strict=b.apply(b.lambda(zeroBody),b.scalar(s,undefined));
	check("StrictUnused",strict);
	auto strictResult=b.normalize(strict).output;
	enforce(b.node(strictResult).op==BoundOp.sequence,"discarded undefined argument");
	assertThrown(b.lower(strictResult));
	auto badBody=b.scalar(sr,undefined);
	check("UndefinedBody",b.lambda(badBody));
	check("UndefinedApplication",b.apply(b.lambda(badBody),zr),undefined);
	auto hidden=a.mask(a.boolean(false),undefined);
	check("MaskedArgument",b.apply(b.lambda(zeroBody),b.scalar(s,hidden)));
	check("MaskedBody",b.apply(b.lambda(b.scalar(sr,hidden)),zr),a.real_(0));
	check("PrimitiveUnary",b.apply(b.lambda(b.primitive(a.inv(a.real_(1)),[b.variable(sr,0)])),b.scalar(s,a.real_(2))),a.inv(a.real_(2)));
	check("PrimitiveMask",b.apply(b.lambda(b.primitive(a.mask(a.boolean(false),a.real_(1)),[b.scalar(sr,a.boolean(false)),b.variable(sr,0)])),b.scalar(s,undefined)));
	// A symbolic mask can imply a nested guard even when both tests have
	// been folded to scalar syntax. Reversing the bounds leaves a hole.
	{
		auto z=a.real_(0),r=a.variable(Sort.real_,2),t=a.real_(1);
		auto positive=a.lt(z,r),weak=a.le(z,r);
		BoundTerm masked(Term outer,Term inner,Term value){
			return b.primitive(a.mask(outer,value),[b.scalar(s,outer),b.guard(b.scalar(s,inner),b.scalar(s,value))]);
		}
		check("MaskImpliesBound",masked(positive,weak,t),a.mask(positive,t),true);
		enforce(artifacts[$-1].code.indexOf("Binding.implied_true")>=0);
		check("MaskImpliesNonzero",masked(positive,a.nonzero(r),t),a.mask(positive,t),true);
		check("MaskKeepsBoundary",masked(weak,positive,t),Term.init,true);
		enforce(artifacts[$-1].code.indexOf("Binding.implied_true")<0);
		check("MaskKeepsMissing",masked(positive,a.lt(z,a.inv(z)),t),Term.init,true);
		enforce(artifacts[$-1].code.indexOf("Binding.implied_true")<0);
	}
	foreach(sort;[Sort.natural,Sort.integer,Sort.rational,Sort.real_,Sort.complex,Sort.boolean]){
		auto ctx=b.push(s,b.scalarType(sort));
		auto v=b.scalar(s,a.variable(sort,7));
		check("Identity"~sortName(sort),b.apply(b.lambda(b.variable(ctx,0)),v),a.variable(sort,7));
	}
	BoundTerm table(uint start,uint count){
		if(count==1) return b.scalar(s,a.natural_(start));
		return b.sequence(table(start,count/2),table(start+count/2,count/2));
	}
	auto grouped=b.exportLean(b.normalize(table(0,512),0));
	enforce(grouped.indexOf("qsym_declarations\n  noncomputable def t")>=0,
		"large binding exports should bound the number of top-level commands");
	artifacts~=Artifact("BatchDeclarations",grouped);
	// Each layer reads just the first two variables. Its arithmetic can be
	// reified once for every unused context suffix at the nested calls.
	BoundTerm layers(Scope ctx,uint count){
		auto value=b.variable(ctx,0),previous=b.variable(ctx,1);
		foreach(i;0..9) value=b.primitive(plus,[value,previous]);
		if(count%2==0) value=b.apply(b.global(ctx,fty,3),value);
		if(count==1) return value;
		return b.apply(b.lambda(layers(b.push(ctx,nat),count-1)),value);
	}
	// The closed first application reduces in one step. Its reduction can
	// drop γ, while congruence for the containing sequence still needs it.
	auto closed=b.apply(b.lambda(b.variable(b.push(snn,nat),0)),b.scalar(snn,a.natural_(1)));
	auto shiftedLayers=b.apply(b.lambda(layers(b.push(snn,nat),52)),b.scalar(snn,a.natural_(2)));
	auto layerProof=b.exportLean(b.normalize(b.sequence(closed,shiftedLayers),4));
	enforce(layerProof.indexOf(" : Binding.Ty := (.arrow bt")>=0,
		"large certificates should share repeated function type annotations");
	enforce(layerProof.indexOf("private theorem preserves")>=0,
		"substitution should reuse a shape's checked preservation law below its local variables");
	enforce(layerProof.indexOf(" (κ : List Binding.Ty)")>=0 && layerProof.indexOf("ctxp")>=0&&
		layerProof.indexOf("(κ : List Binding.Ty) : Binding.Expr")>=0&&layerProof.indexOf(".constant (some (γ ")>=0,
		"large open expressions should share syntax across unused context suffixes");
	import std.string : lineSplitter;
	bool closedStep,openStep,closedSubstitution;
	foreach(line;layerProof.lineSplitter){
		auto claimStart=line.indexOf(" : Binding.Substitution ");
		if(claimStart>=0&&line.indexOf("def sigma")>=0&&line[0..claimStart].indexOf("γ")<0) closedSubstitution=true;
		auto decl=line.indexOf("theorem p"),claim=line.indexOf(" : Binding.Reduction");
		if(decl<0 || claim<decl) continue;
		if(line[decl..claim].indexOf("γ")<0) closedStep=true;
		else openStep=true;
	}
	import std.string : count;
	enforce(layerProof.count("\nabbrev c")<10,
		"polymorphic syntax should eliminate concrete contexts that no live declaration reads");
	enforce(closedSubstitution,"a closed substitution reuses its value without a global environment");
	enforce(closedStep&&openStep,"only reductions with closed statements and proofs can omit the global environment");
	artifacts~=Artifact("ContextSuffixes",layerProof);
	// Each conditional reads the same local slots but returns from another
	// nested function. Transport its reduction under the untouched tail.
	BoundTerm rows(Scope ctx,uint count){
		auto local=b.variable(ctx,0),previous=b.variable(ctx,1);
		auto value=local;
		foreach(i;0..9) value=b.primitive(plus,[value,previous]);
		auto guard=b.scalar(ctx,a.boolean(true));
		auto selected=b.conditional(guard,value,local);
		if(count==1) return selected;
		return b.tuple(ctx,[selected,b.lambda(rows(b.push(ctx,nat),count-1))]);
	}
	auto transported=b.exportLean(b.normalize(rows(snn,36)));
	enforce(transported.indexOf("Binding.Substitutes.reduction ")>=0,"missing shared reduction in an extended context");
	artifacts~=Artifact("ReductionContexts",transported);
	auto budget=b.normalize(curried,0);
	enforce(budget.exhausted&&budget.steps==0&&budget.output==curried,"zero budget changed term");
	artifacts~=Artifact("BudgetZero",b.exportLean(budget));
	budget=b.normalize(curried,1); enforce(budget.exhausted&&budget.steps==1,"one-step budget");
	artifacts~=Artifact("BudgetOne",b.exportLean(budget));
	assertThrown(b.variable(s,0));
	assertThrown(b.variable(sn,1));
	assertThrown(b.lambda(one));
	assertThrown(b.apply(one,two));
	assertThrown(b.apply(identity,zr));
	assertThrown(b.sequence(one,b.variable(sn,0)));
	assertThrown(b.primitive(plus,[one]));
	assertThrown(b.primitive(plus,[one,zr]));
	assertThrown(b.primitive(plus,[one,b.variable(sn,0)]));
	assertThrown(b.rename(b.variable(sn,0),s,[0]));
	assertThrown(b.rename(b.variable(sn,0),sr,[0]));
	assertThrown(b.substitute(b.variable(sn,0),s,[zr]));
	assertThrown(b.substitute(b.variable(sn,0),s,[]));
	assertThrown(b.beta(b.variable(sn,0),zr));
	assertThrown(b.lower(identity));
	auto foreign=new Bindings(a);
	assertThrown(b.type(foreign.scalar(foreign.empty(),a.natural_(1))));
	assertThrown(b.variable(foreign.empty(),0));
	assertThrown(b.push(s,(new TypePool).primitive(TypeKind.natural)));
	assert(b.depth(b.push(s,b.typePool.primitive(TypeKind.unit)))==b.depth(s)+1);
	assertThrown(b.push(s,b.typePool.array(nat)));
	assertThrown(b.scalar(s,a.lebesgue()));
	void missing(string name,Term operation,BoundTerm left,TypeId rightType){
		auto ctx=b.context(left),rhs=b.bottom(ctx,rightType),input=b.primitive(operation,[left,rhs]);
		enforce(b.normalize(input).output==b.bottom(ctx,b.type(input)),name~" kept a strict missing operand");
		check(name,input);
	}
	auto r=b.variable(sr,0),nr=b.variable(sn,0),ri=a.real_(1),ni=a.natural_(1);
	missing("StrictMissingLt",a.lt(ri,ri),r,realType);
	missing("StrictMissingLe",a.le(ri,ri),r,realType);
	missing("StrictMissingMaximum",a.call(Builtin.maxR,[ri,ri]),r,realType);
	missing("StrictMissingNatural",a.call(Builtin.leN,[ni,ni]),nr,nat);
	// A long homogeneous suffix is one vector, even in a mixed tuple.
	{
		auto entries=new BoundTerm[1000]; entries[]=one; entries[$-1]=two;
		auto values=b.tuple(s,entries);
		enforce(values==b.tuple(s,entries,b.typePool.vector(nat,entries.length)));
		auto last=b.scalar(s,a.natural_(entries.length-1));
		auto sample=b.tuple(s,entries[$-12..$]);
		check("VectorTail",b.get(sample,b.scalar(s,a.natural_(11))),a.natural_(2),true);
		enforce(b.normalize(b.get(values,last),4096,true).output==two,"lost vector tail");
		auto prefix=b.scalar(s,a.real_(0));
		auto tuple=b.tuple(s,[prefix]~entries);
		enforce(b.node(tuple).b==values.id,"lost mixed tuple suffix");
		enforce(b.normalize(b.get(tuple,one),16384,true).output==one,"lost mixed tuple projection");
		// No field-count threshold on a completely mixed product either.
		auto mixed=entries[0..300].dup;
		foreach(i,ref field;mixed) if(i%2) field=prefix;
		auto product=b.tuple(s,mixed);
		enforce(b.typePool.view(b.type(product)).fields.length==mixed.length);
		assertThrown!Exception(b.tuple(s,entries,b.typePool.vector(nat,entries.length-1)));
		assertThrown!Exception(b.tuple(s,entries,b.typePool.vector(realType,entries.length)));
	}
	return artifacts;
}

unittest{ run(); }

@system void main(string[] args){
	enforce(args.length==2,"usage: binding-tests DIRECTORY"); mkdirRecurse(args[1]);
	auto artifacts=run();
	foreach(a;artifacts) write(buildPath(args[1],a.name~".lean"),a.code);
	import std.stdio:writeln;
	writeln(artifacts.length," binding certificates");
}
