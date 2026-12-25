module main;
import qsym;
import std.file:write,mkdirRecurse;
import std.path:buildPath;
import std.stdio:writeln,stderr;
import std.conv:to;
import std.datetime.stopwatch:StopWatch,AutoStart;
import std.exception:enforce;
import qsym.tools.repl:repl;
import qsym.tools.machine:machineMain,machineUsage;

private enum observeUsage="qsym observe [--markers [--nested]] [--nonormalize] [--expectation | --error] [--lean FILE] EXPRESSION";

// A mass deficit only counts failures when every emitted value is zeroD
// or a Dirac. A full marked law checks this itself. For statistics alone,
// follow the output of each kernel, never the distribution it samples.
private bool emitsMarkers(FunctionResult result){
	import qsym.binding:BoundOp;
	auto b=result.bindings;
	uint fuel=8192;
	bool visit(uint id,uint depth,uint recursive,bool payload=false){
		if(!fuel||depth>256) return false;
		--fuel;
		auto n=b.node(b.at(id));
		switch(n.op){
			case BoundOp.distributionZero:return true;
			case BoundOp.distributionDirac:return payload||visit(n.a,depth+1,recursive,true);
			case BoundOp.guard,BoundOp.sequence:return visit(n.b,depth+1,recursive,payload);
			case BoundOp.conditional:
				return visit(n.b,depth+1,recursive,payload)&&visit(n.c,depth+1,recursive,payload);
			default:break;
		}
		if(payload) return false;
		auto under=recursive==uint.max?uint.max:recursive+1;
		switch(n.op){
			case BoundOp.distributionAdd:
				return visit(n.a,depth+1,recursive)&&visit(n.b,depth+1,recursive);
			case BoundOp.distributionScale,BoundOp.distributionWeight,BoundOp.distributionRetry:
				return visit(n.b,depth+1,recursive);
			case BoundOp.distributionSum,BoundOp.distributionIntegral,BoundOp.distributionBind:
				auto row=b.node(b.at(n.op==BoundOp.distributionBind?n.b:n.a));
				return row.op==BoundOp.lambda&&visit(row.a,depth+1,under);
			// A direct recursive call can only repeat the checked body.
			case BoundOp.variable:return n.data==recursive;
			case BoundOp.apply:
				auto fn=b.node(b.at(n.a));
				if(fn.op==BoundOp.variable) return fn.data==recursive;
				if(fn.op==BoundOp.lambda) return visit(fn.a,depth+1,under);
				if(fn.op!=BoundOp.distributionKernel) return false;
				auto kernel=b.node(b.at(fn.a));
				if(kernel.op!=BoundOp.lambda) return false;
				auto body=b.node(b.at(kernel.a));
				return body.op==BoundOp.lambda&&visit(body.a,depth+1,1);
			case BoundOp.distributionFixed:
				auto step=b.node(b.at(n.a));
				return step.op==BoundOp.lambda&&visit(step.a,depth+1,0);
			default:return false;
		}
	}
	return visit(result.reduction.output.id,0,uint.max);
}

// A closed kernel can be observed pointwise. Apply it to distinct typed
// environment slots. The observation proof is then universally quantified
// over those slots, and still starts from the application of the input.
// The parameters are returned with their types.
private string[2][] openKernel(Arena a, ref FunctionSyntax syntax, ref FunctionResult result){
	import qsym.binding:BoundOp;
	import qsym.spec:Parameter;
	auto b=result.bindings;
	if(b is null || result.exhausted) return null;
	auto applied=result.original, body=result.reduction.output;
	bool[string] used;
	used["x"]=true; // the observation axis
	string[2][] opened;
	while(syntax.pool.view(b.type(applied)).kind==TypeKind.function_){
		auto ty=syntax.pool.view(b.type(applied)).fields[0];
		Sort s;
		enforce(syntax.pool.scalarSort(ty,s),"observe needs scalar kernel arguments");
		auto node=b.node(body);
		auto hint=node.op==BoundOp.lambda?b.binderHint(body).name:null;
		if(node.op==BoundOp.lambda) body=b.at(node.a);
		if(!hint.length) hint="arg";
		string name=hint;
		for(uint i=1;name in used;++i) name=hint~i.to!string;
		used[name]=true;
		auto variable=a.variable(s,cast(uint)syntax.scalar.variables.length);
		syntax.scalar.variables~=Parameter(name,s);
		applied=b.apply(applied,b.scalar(b.empty(),variable));
		opened~=[name,syntax.typeName(ty)];
	}
	if(opened.length){
		result.original=applied;
		result.reduction=b.normalize(applied,4096,true);
	}
	return opened;
}

private int observe(string[] args){
	import qsym.observationproof:observationCertificate;
	import qsym.report:limitedReport,observeFinite,queryReport;
	import std.string:startsWith,strip;
	bool expectation,markers,nested,raw,errorOnly;
	string path,source;
	for(size_t i=0;i<args.length;++i){
		auto arg=args[i];
		if(arg=="--expectation"){
			enforce(!expectation,"duplicate --expectation");
			expectation=true;
		}else if(arg=="--markers"){
			enforce(!markers,"duplicate --markers");
			markers=true;
		}else if(arg=="--nested"){
			enforce(!nested,"duplicate --nested");
			nested=true;
		}else if(arg=="--nonormalize"){
			enforce(!raw,"duplicate --nonormalize");
			raw=true;
		}else if(arg=="--error"){
			enforce(!errorOnly,"duplicate --error");
			errorOnly=true;
		}else if(arg=="--lean"){
			enforce(!path.length,"duplicate --lean");
			enforce(++i<args.length&&args[i].length&&!args[i].startsWith("-"),"--lean requires a file name");
			path=args[i];
		}else{
			enforce(!arg.startsWith("-"),"unknown observe option: "~arg);
			enforce(!source.length&&arg.strip.length,"usage: "~observeUsage);
			source=arg;
		}
	}
	enforce(source.length,"usage: "~observeUsage);
	auto session=Session.open();
	auto a=session.arena;
	FunctionSyntax syntax; syntax.unfinished=true;
	auto result=syntax.run(a,source,[],Options(DensityMode.preserve,true));
	enforce(!syntax.scalar.variables.length&&!syntax.functions.length,"observe requires a closed expression without free variables");
	auto opened=openKernel(a,syntax,result);
	enforce(result.bindings !is null&&syntax.pool.view(result.bindings.type(result.original)).kind==TypeKind.distribution,
		"observe requires a distribution expression");
	enforce(!result.exhausted,"simplification budget exhausted before observation");
	enforce(!errorOnly||markers&&!expectation,"--error requires --markers and excludes --expectation");
	enforce(!nested||markers,"--nested requires --markers");
	if(markers){
		auto ty=syntax.pool.view(result.bindings.type(result.original));
		enforce(syntax.pool.view(ty.fields[0]).kind==TypeKind.distribution,
			"--markers requires a distribution of success or failure markers");
	}
	// Try the compact law first. As in PSI, keep a finite expansion
	// only if the requested observation succeeds on that trace.
	auto report=observeFinite(result,(ref FunctionResult candidate){
		return queryReport(a,candidate,markers,"x",expectation,errorOnly,!raw,&syntax,nested);
	});
	if(!report.available) report=limitedReport(a,result,markers,!raw,expectation,syntax);
	enforce(report.available,"no supported terminal observation for this distribution");
	enforce(!markers||report.readings is null||emitsMarkers(result),
		"--markers requires every emitted value to be a Dirac or zero marker");
	enforce(!expectation||report.law.mean.length,"no supported expectation for this distribution");
	if(path.length){
		import qsym.observationproof:SourceEmbedding;
		write(path,observationCertificate(a,syntax,result,report,expectation,SourceEmbedding.init,markers,raw));
		stderr.writeln("Wrote ",path,". Check the certificate with Lean before relying on the result.");
	}
	string prefix;
	foreach(i,x;opened){
		// The report can be for some of their values only.
		auto limits=cast(uint)i in report.limits;
		prefix~="λ("~x[0]~":"~(limits is null?x[1]:"{"~x[0]~":"~x[1]~" | "~*limits~"}")~"). ";
	}
	writeln(prefix~(errorOnly?report.law.error:expectation?report.law.mean:report.measure("x")));
	return 0;
}

int main(string[] args){
	try{
		if(args.length==1||args.length==2&&args[1]=="repl") return repl();
		if(args[1]=="observe") return observe(args[2..$]);
		if(args[1]=="automaton") return machineMain(args[2..$]);
		auto session=Session.open();
		auto a=session.arena;
		auto x=a.variable(Sort.real_,0);
		auto masked=a.mask(a.nonzero(x),a.inv(x));
		auto input=a.add(a.mul(masked,a.real_(1)),a.real_(0));
		auto strict=simplify(a,input,Options(DensityMode.preserve,true));
		if(args[1]=="demo"){
			writeln("Guarded reciprocal: ",domain(a,input).must);
			writeln("Simplified IR:\n",dump(a,strict.output));
			auto d=a.puncture(a.lebesgue());
			writeln("Density mode retains puncture: ",simplify(a,d).output==d);
			auto erased=simplify(a,d,Options(DensityMode.distributionOnly));
			writeln("Distribution-only result:\n",dump(a,erased.output));
			writeln("Native results are unchecked until the exported Lean certificate passes.");
			return 0;
		}
		if(args[1]=="export"){
			enforce(args.length==3,"usage: qsym export DIRECTORY");
			mkdirRecurse(args[2]);
			write(buildPath(args[2],"Guarded.lean"),exportLean(a,strict));
			auto d=a.puncture(a.puncture(a.lebesgue()));
			write(buildPath(args[2],"Density.lean"),exportLean(a,
				simplify(a,d,Options(DensityMode.preserve,true))));
			write(buildPath(args[2],"Erasure.lean"),exportLean(a,
				simplify(a,d,Options(DensityMode.distributionOnly,true))));
			write(buildPath(args[2],"Equivalence.lean"),exportEquivalence(a,
				simplify(a,d,Options(DensityMode.distributionOnly,true)),
				simplify(a,a.lebesgue(),Options(DensityMode.distributionOnly,true))));
			auto z=a.variable(Sort.complex,0);
			write(buildPath(args[2],"Complex.lean"),exportLean(a,
				simplify(a,a.add(a.conj(a.conj(z)),a.complex(0)),Options(DensityMode.preserve,true))));
			write(buildPath(args[2],"Undefined.lean"),exportLean(a,
				simplify(a,a.mul(a.real_(0),a.inv(a.real_(0))),Options(DensityMode.preserve,true))));
			write(buildPath(args[2],"Masked.lean"),exportLean(a,
				simplify(a,a.mask(a.boolean(false),a.inv(a.real_(0))),Options(DensityMode.preserve,true))));
			writeln("Wrote seven certificates; run make verify to check them.");
			return 0;
		}
		if(args[1]=="bench"){
			auto count=args.length>2?to!uint(args[2]):50_000;
			enforce(count<=1_000_000,"benchmark node limit is 1,000,000");
			auto t=x;
			foreach(i;0..count) t=a.add(t,a.real_(0));
			auto watch=StopWatch(AutoStart.yes);
			auto r=simplify(a,t,Options(DensityMode.preserve,false,count+1));
			watch.stop(); enforce(r.output==x&&!r.exhausted,"benchmark normalization failed");
			writeln(count," nested additions, ",a.length," interned nodes, ",
				watch.peek.total!"msecs"," ms (synthetic benchmark; no PSI comparison)");
			return 0;
		}
		throw new Exception("usage: qsym [repl | demo | export DIRECTORY | bench [N]]\n       "~observeUsage~"\n       "~machineUsage);
	}catch(Exception e){ stderr.writeln(e.msg); return 1; }
}
