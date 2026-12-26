module rulec;
import qsym.ir;
import qsym.spec;
import qsym.lexer:symbolCode;
import std.file:readText,write;
import std.conv:to;
import std.algorithm:among;
import std.array:join;
import std.string:replace;
import std.stdio:stderr,writeln;
import std.exception:enforce;
@safe:

string dOp(string n){
	if(builtin(n)!=Builtin.invalid) return "builtin";
	switch(n){
		case "nat","int","rat":return "numberLit";
		case "real":return "realLit";
		case "complex":return "complexLit";
		case "true","false":return "boolLit";
		case "addR","addC":return "add";
		case "mulR","mulC":return "mul";
		case "invR","invC":return "inv";
		case "nonzeroR","nonzeroC":return "nonzero";
		case "powN","powZ","powQ","powR","powC":return "pow";
		case "absR":return "abs";
		case "ltR":return "lt";
		case "leR":return "le";
		case "not","and","or":return n~"_";
		case "maskN","maskZ","maskQ","maskR","maskC":return "mask";
		default:return n;
	}
}
string dInteger(long n){ return n==long.min?"long.min":to!string(n)~"L"; }
string rootOp(Pattern p){
	if(p.name=="real"&&p.args.length==2)
		return Rational(BigInt(p.args[0].number),BigInt(p.args[1].number)).small?"realLit":"numberLit";
	return dOp(p.name);
}
bool containsVariable(Pattern p,string name){
	if(p.variable) return p.name==name;
	foreach(arg;p.args) if(containsVariable(arg,name)) return true;
	return false;
}
bool functionPattern(Pattern p){
	if(p.variable||p.natural) return false;
	auto op=rootOp(p);
	if(op=="builtin"||op=="inv"||op=="abs") return true;
	foreach(arg;p.args) if(functionPattern(arg)) return true;
	return false;
}
// The rules that compare a number with the inverse of a term. With the
// inverse alone, a number below it, `y<x⁻¹`, and one above it, `x⁻¹<y`,
// positive or negative; with a product that has the inverse, `z·x⁻¹<y` and
// `y<z·x⁻¹`, for a term that is positive and for one that is negative.
// Literal scale factors use the ordinary order rules.
private bool inverseBound(string name){
	// The rational ones have the same names after their sort.
	if(name.length>9&&name[0..9]=="rational_") name="real_"~name[9..$];
	foreach(order;["lt","le"]){
		foreach(sign;["positive","negative"])
			if(name=="real_"~order~"_inverse_"~sign~"_bound"||name=="real_inverse_"~order~"_"~sign~"_bound") return true;
		foreach(sign;["","negative_"]) foreach(shape;["quotient_"~order,order~"_quotient"])
			if(name=="real_"~sign~shape~"_bound") return true;
	}
	return false;
}

bool earlyRule(Rule r){
	if(!r.automatic) return false;
	// A comparison with an inverse is solved for the term under the inverse
	// once both sides have their normal form. Before that the inverse of a
	// number is not a number yet: `1<2⁻¹` would be read for `2`, as `2<1⁻¹`,
	// and that for `1` again.
	if(inverseBound(r.name)) return false;
	// Let the inner function cancel its inverse before expanding its norm into
	// real components. These expansions remain ordinary bottom-up rewrites.
	if(r.lhs.name=="absC"&&r.lhs.args.length==1){
		auto inner=r.lhs.args[0].name;
		if(inner=="sinC"||inner=="cosC"||inner=="sinhC"||inner=="coshC"||inner=="tanC"||inner=="tanhC") return false;
	}
	// Normalize exact embeddings before expanding the general integrality test.
	if(r.lhs.name=="isIntR"&&r.lhs.args[0].variable) return false;
	auto op=rootOp(r.lhs);
	auto comparison=op=="nonzero"||op=="lt"||op=="le"||
		op=="builtin"&&r.lhs.sort==Sort.boolean;
	if(comparison&&!r.premises.length) return true;
	// Keep constant reductions ahead of identities with overlapping empty domains.
	if(!r.premises.length) foreach(arg;r.lhs.args){
		auto head=rootOp(arg);
		if(head=="realLit"||head=="complexLit"||head=="numberLit"||head=="boolLit"||arg.natural&&arg.name=="#") return true;
		if(head=="pow"||head=="conj") return true;
	}
	// Join guard partitions before simplifying away their complementary shapes.
	if((op=="add"||r.lhs.name=="addN"||r.lhs.name=="addZ"||r.lhs.name=="addQ")&&r.lhs.args.length==2&&rootOp(r.lhs.args[0])=="mask"&&rootOp(r.lhs.args[1])=="mask") return true;
	// Preserve function shapes before normalizing their operands. Algebraic
	// conditions wait until counted sums and products have been collected.
	foreach(arg;r.lhs.args) if(functionPattern(arg)) return true;
	return false;
}
bool pairRule(Rule r){
	auto op=rootOp(r.lhs);
	if(!r.automatic||(op!="add"&&op!="mul")) return false;
	auto x=r.lhs.args[0],y=r.lhs.args[1];
	return !x.variable&&!y.variable||x.variable&&!y.variable&&containsVariable(y,x.name)||
		y.variable&&!x.variable&&containsVariable(x,y.name);
}
string rootTest(Pattern p,string node){
	if(p.variable) return "true";
	auto test=node~".op==Op."~rootOp(p);
	if(builtin(p.name)!=Builtin.invalid) test~="&&"~node~".value==Builtin."~p.name;
	if(p.name=="true"||p.name=="false") test~="&&"~node~".value=="~(p.name=="true"?"1":"0");
	if(p.name=="real"&&p.args.length==1&&!p.args[0].variable) test~="&&"~node~".value=="~dInteger(p.args[0].number);
	if(p.name=="complex") foreach(i,arg;p.args) if(!arg.variable) test~="&&"~node~(i?".imaginary==":".value==")~dInteger(arg.number);
	return test;
}
string headCode(Pattern p){
	if(p.variable) return "uint.max";
	return "(cast(uint)Op."~rootOp(p)~"|(cast(uint)Sort."~to!string(p.sort)~"<<8)"~
		(builtin(p.name)!=Builtin.invalid?"|(cast(uint)Builtin."~p.name~"<<16)":"")~")";
}
string variablePath(Pattern p,string variable,string path){
	if(p.variable) return !p.natural&&p.name==variable?path:"";
	if(p.natural||p.name=="#"||rootOp(p)=="add"||rootOp(p)=="mul") return "";
	if(p.name=="real"||p.name=="complex"||p.name=="nat"||p.name=="int"||p.name=="rat") return "";
	foreach(i,arg;p.args){
		auto result=variablePath(arg,variable,"a.viewChild("~path~","~to!string(i)~")");
		if(result.length) return result;
	}
	return "";
}
string shapeTest(Pattern p,string path,uint depth=2){
	if(p.variable||p.natural||p.name=="#") return "true";
	if(rootOp(p)=="add"||rootOp(p)=="mul") return "a.sort("~path~")==Sort."~to!string(p.sort);
	auto test=rootTest(p,"a.view("~path~")");
	if(depth&&rootOp(p)!="add"&&rootOp(p)!="mul") foreach(i,arg;p.args) if(!arg.variable&&!arg.natural&&arg.name!="#")
		test~="&&"~shapeTest(arg,"a.viewChild("~path~","~to!string(i)~")",depth-1);
	return test;
}
string dPattern(Pattern p){
	if(p.variable) return parameterCode(p.name);
	if(p.name=="real"&&p.args.length==2) return "a.real_(Rational(BigInt("~dInteger(p.args[0].number)~"),BigInt("~dInteger(p.args[1].number)~")))";
	if(p.name=="natAdd"||p.name=="natMul") return "nat(cast(ulong)("~dPattern(p.args[0])~")"~(p.name=="natAdd"?"+":"*")~dPattern(p.args[1])~")";
	if(p.natural&&p.name=="#") return to!string(p.number)~"u";
	if(p.name=="powN"||p.name=="powZ"||p.name=="powQ"||p.name=="powR"||p.name=="powC") return "a.pow("~dPattern(p.args[0])~","~dPattern(p.args[1])~")";
	if(p.name=="#") return "("~dInteger(p.number)~")";
	if(p.name=="true"||p.name=="false") return "a.boolean("~p.name~")";
	string[] args;
	foreach(arg;p.args) args~=dPattern(arg);
	if(builtin(p.name)!=Builtin.invalid) return "a.call(Builtin."~p.name~",["~args.join(",")~"])";
	auto name=p.name=="real"||p.name=="complex"?p.name:p.name=="nat"?"natural_":p.name=="int"?"integer":p.name=="rat"?"rational":dOp(p.name);
	if(name=="real") name="real_";
	return "a."~name~"("~args.join(",")~(name=="add"||name=="mul"?",raw":"")~")";
}
// The functions of a pattern besides arithmetic, embeddings and comparisons,
// which it also matches in literals.
void functionsOf(Pattern p,ref string[] names){
	auto f=builtin(p.name);
	if(f>Builtin.powCZ&&f!=Builtin.invalid&&f!=Builtin.subN&&f!=Builtin.floorN&&f!=Builtin.divN){
		bool found; foreach(n;names) found|=n==p.name; if(!found) names~=p.name;
	}
	foreach(arg;p.args) functionsOf(arg,names);
}
string emitD(Rule[] rules){
	string d="// Generated by rulec; edit rules/core.qs.\nmodule qsym.generated.rules;\nimport qsym.ir;\nimport qsym.matching;\nimport qsym.budget:Limit;\nimport std.exception:enforce;\n@safe:\n"~
		"struct Rewrite{ bool applied; Term result; string rule; Term[] bindings; }\n"~
		"struct Condition{ Term term; bool defined,literal; }\n"~
		"struct Instance{ Term before,result; string rule; Term[] bindings; Condition[] conditions; bool[] naturals; bool equality,reversed; Law law; bool raw; }\n"~
		"private uint nat(ulong n){ if(n>uint.max) throw new Limit; return cast(uint)n; }\n"~
		"uint head(Node n){ return cast(uint)n.op|(cast(uint)n.sort<<8)|(n.op==Op.builtin?cast(uint)n.value<<16:0); }\n"~
		"enum Law{\n";
	foreach(r;rules) d~="\t"~symbolCode(r.name)~",\n";
	d~="}\nInstance instantiate(Arena a,Law law,Term[] bindings,bool raw=false){\n\tswitch(law){\n";
	foreach(r;rules){
		d~="\t\tcase Law."~symbolCode(r.name)~":{\n\t\t\tenforce(bindings.length=="~to!string(r.parameters.length)~",\"rule arity mismatch\");\n";
		string[] naturals;
		foreach(i,v;r.parameters){
			auto at="bindings["~to!string(i)~"]";
			d~="\t\t\tenforce(a.sort("~at~")==Sort."~to!string(v.sort)~",\"rule binding type mismatch\");\n";
			if(v.natural){
				d~="\t\t\tenforce(a.isNumber("~at~")&&a.number("~at~").re.small&&a.number("~at~").re.integer>=0&&a.number("~at~").re.integer<=uint.max,\"natural binding expected\");\n";
				d~="\t\t\tauto "~parameterCode(v.name)~"=cast(uint)a.number("~at~").re.integer;\n";
			}else d~="\t\t\tauto "~parameterCode(v.name)~"="~at~";\n";
			naturals~=v.natural?"true":"false";
		}
		string[] conditions;
		foreach(p;r.premises) conditions~="Condition("~dPattern(p.term)~","~(p.defined?"true":"false")~","~(p.literal?"true":"false")~")";
		d~="\t\t\treturn Instance("~dPattern(r.lhs)~","~dPattern(r.rhs)~",\""~ruleCode(r.name)~"\",bindings,["~conditions.join(",")~"],["~naturals.join(",")~"],"~(r.equality?"true":"false")~",false,law,raw);\n\t\t}\n";
	}
	d~="\t\tdefault:assert(0);\n\t}\n}\n"~
		"Rewrite rewrite(Arena a,Term root,bool trace){\n"~
		"\tforeach(law;rewrites(a.view(root))){\n"~
		"\t\tif(conditionCount(law)) continue;\n"~
		"\t\tTerm[] bindings;\n"~
		"\t\tif(!match(a,law,-1,root,bindings)) continue;\n"~
		"\t\tauto i=instantiate(a,law,bindings);\n"~
		"\t\tif(i.result==root) continue;\n"~
		"\t\treturn Rewrite(true,i.result,i.rule,trace?bindings:null);\n"~
		"\t}\n\treturn Rewrite(false,root);\n}\n";
	// LDC debug builds otherwise reserve stack space for every law's local
	// temporaries in one monolithic matcher, overflowing deep normalization.
	d~="bool match(Arena a,Law law,int part,Term input,ref Term[] bindings){\n\tswitch(law){\n";
	string matchers;
	foreach(r;rules){
		auto name=symbolCode(r.name);
		d~="\t\tcase Law."~name~":return match_"~name~"(a,part,input,bindings);\n";
		matchers~="private bool match_"~name~"(Arena a,int part,Term input,ref Term[] bindings){\n\tauto work=new MatchWork;\n";
		literalParameters=null;
		foreach(p;r.premises) if(p.literal&&p.term.variable) literalParameters~=p.term.name;
		matchers~="\tif(!bindings.length) bindings.length="~to!string(r.parameters.length)~";\n\tenforce(bindings.length=="~to!string(r.parameters.length)~",\"binding count mismatch\");\n\tswitch(part){\n";
		matchers~="\t\tcase -1:\n"~matchCode(r.lhs,"input",r.parameters,"\t\t\t",r.automatic)~"\t\t\treturn true;\n";
		foreach(i,p;r.premises) matchers~="\t\tcase "~to!string(i)~":\n"~matchCode(p.term,"input",r.parameters,"\t\t\t")~"\t\t\treturn true;\n";
		matchers~="\t\tdefault:return false;\n\t}\n}\n";
	}
	d~="\t\tdefault:return false;\n\t}\n}\n"~matchers;
	d~="/// Whether the arena has calls of the functions that the rule is on.\nbool callable(Arena a,Law law){\n\tswitch(law){\n";
	foreach(r;rules){
		string[] names; functionsOf(r.lhs,names); foreach(ref n;names) n="a.calls(Builtin."~n~")";
		if(names.length) d~="\t\tcase Law."~symbolCode(r.name)~":return "~names.join("&&")~";\n";
	}
	d~="\t\tdefault:return true;\n\t}\n}\n";
	d~="bool candidate(Arena a,Law law,Term input){\n\tswitch(law){\n";
	foreach(r;rules) if(r.automatic||r.inference)
		d~="\t\tcase Law."~symbolCode(r.name)~":return "~shapeTest(r.lhs,"input")~";\n";
	d~="\t\tdefault:return false;\n\t}\n}\n";
	foreach(kind;0..3){
		bool selected(Rule r){ return kind==2?earlyRule(r):kind==1?r.inference:r.automatic; }
		auto name=kind==2?"earlyRewrites":kind==1?"inferences":"rewrites";
		string[] heads;
		foreach(r;rules) if(selected(r)){
			auto head=headCode(r.lhs); bool found;
			foreach(old;heads) if(old==head) found=true;
			if(!found) heads~=head;
		}
		d~="const(Law)[] "~name~"(Node n){\n\tswitch(head(n)){\n";
		foreach(head;heads){
			string[] ids;
			foreach(r;rules) if(selected(r)&&headCode(r.lhs)==head) ids~="Law."~symbolCode(r.name);
			d~="\t\tcase "~head~":{ static immutable Law[] laws=["~ids.join(",")~"]; return laws; }\n";
		}
		d~="\t\tdefault:return null;\n\t}\n}\n";
		if(kind==2) continue;
		d~="const(Law)[] "~name~"(Op op){\n\tswitch(op){\n";
		foreach(op;opsFor(rules,kind==1)){
			string[] ids;
			foreach(r;rules) if(selected(r)&&rootOp(r.lhs)==op) ids~="Law."~symbolCode(r.name);
			d~="\t\tcase Op."~op~":{ static immutable Law[] laws=["~ids.join(",")~"]; return laws; }\n";
		}
		d~="\t\tdefault:return null;\n\t}\n}\n";
	}
	d~="struct PairRule{ Law law; uint left,right; }\n";
	d~="const(PairRule)[] pairRewrites(Op op){\n\tswitch(op){\n";
	foreach(op;["add","mul"]){
		string[] ids;
		foreach(r;rules) if(pairRule(r)&&rootOp(r.lhs)==op)
			ids~="PairRule(Law."~symbolCode(r.name)~","~headCode(r.lhs.args[0])~","~headCode(r.lhs.args[1])~")";
		d~="\t\tcase Op."~op~":{ static immutable PairRule[] laws=["~ids.join(",")~"]; return laws; }\n";
	}
	d~="\t\tdefault:return null;\n\t}\n}\n";
	d~="bool pairCandidate(Law law,Node x,Node y){\n\tswitch(law){\n";
	foreach(r;rules) if(pairRule(r))
		d~="\t\tcase Law."~symbolCode(r.name)~":return "~rootTest(r.lhs.args[0],"x")~"&&"~rootTest(r.lhs.args[1],"y")~";\n";
	d~="\t\tdefault:return false;\n\t}\n}\n";
	d~="bool pairKey(Arena a,Law law,bool right,Term input,out uint key){\n\tswitch(law){\n";
	foreach(r;rules) if(pairRule(r)){
		string left,right;
		foreach(v;r.parameters) if(!v.natural){
			left=variablePath(r.lhs.args[0],v.name,"input"); right=variablePath(r.lhs.args[1],v.name,"input");
			if(left.length&&right.length) break;
		}
		d~="\t\tcase Law."~symbolCode(r.name)~":\n";
		foreach(side;[true,false]){
			d~="\t\t\t"~(side?"if(right)":"else")~"{\n";
			d~="\t\t\t\tif(!("~shapeTest(r.lhs.args[side?1:0],"input",128)~")) return false;\n";
			d~="\t\t\t\tkey="~(left.length&&right.length?(side?right:left)~".id":"0")~"; return true;\n\t\t\t}\n";
		}
	}
	d~="\t\tdefault:return false;\n\t}\n}\n";
	d~="size_t conditionCount(Law law){\n\tswitch(law){\n";
	foreach(r;rules) d~="\t\tcase Law."~symbolCode(r.name)~":return "~to!string(r.premises.length)~";\n";
	return d~"\t\tdefault:assert(0);\n\t}\n}\n";
}

string[] opsFor(Rule[] rules,bool inference){
	string[] result;
	foreach(r;rules) if(inference?r.inference:r.automatic){
		auto op=rootOp(r.lhs); bool found;
		foreach(old;result) if(old==op) found=true;
		if(!found) result~=op;
	}
	return result;
}

string matchPayload(Pattern p,string value,Parameter[] parameters,string indent,bool big=false){
	if(!p.variable) return indent~"if("~value~"!="~dInteger(p.number)~") return false;\n";
	return indent~"if("~value~"<0||"~value~">uint.max) return false;\n"~
		matchCode(p,"cast(uint)("~value~")"~(big?".toLong()":""),parameters,indent);
}
private uint nextMatcher;
private string[] literalParameters;
bool naturalLinear(Pattern p,out Pattern variable,out ulong coefficient,out ulong offset){
	if(p.variable){ variable=p; coefficient=1; return true; }
	if(p.name=="#"){ offset=p.number; return offset<=uint.max; }
	if(p.args.length!=2||(p.name!="natAdd"&&p.name!="natMul")) return false;
	Pattern x,y; ulong a,b,c,d;
	if(!naturalLinear(p.args[0],x,a,b)||!naturalLinear(p.args[1],y,c,d)) return false;
	if(x&&y&&x.name!=y.name) return false;
	variable=x?x:y;
	if(p.name=="natAdd"){ coefficient=a+c; offset=b+d; }
	else{
		if(a&&c) return false;
		coefficient=a*d+c*b; offset=b*d;
	}
	return coefficient<=uint.max&&offset<=uint.max;
}
string matchCode(Pattern p,string path,Parameter[] parameters,string indent,bool top=false){
	if(p.name=="real"&&p.args.length==2) return indent~"if("~path~"!="~dPattern(p)~") return false;\n";
	if(p.variable){
		size_t i; while(parameters[i].name!=p.name) ++i;
		auto slot="bindings["~to!string(i)~"]";
		auto value=p.natural?"a.real_("~path~")":path;
		return (p.natural?"":indent~"if(a.sort("~path~")!=Sort."~to!string(p.sort)~") return false;\n")~
			indent~"if("~slot~".id==uint.max) "~slot~"="~value~"; else if("~slot~"!="~value~") return false;\n";
	}
	if(p.natural){
		if(p.name=="#") return indent~"if("~path~"!="~to!string(p.number)~"u) return false;\n";
		Pattern variable; ulong coefficient,offset;
		if(naturalLinear(p,variable,coefficient,offset)&&coefficient){
			auto a=coefficient.to!string~"u",b=offset.to!string~"u",delta="("~path~"-"~b~")";
			return indent~"if("~path~"<"~b~"||"~delta~"%"~a~") return false;\n"~
				matchCode(variable,delta~"/"~a,parameters,indent);
		}
		return indent~"return false;\n";
	}
	if(dOp(p.name)=="add"||dOp(p.name)=="mul"){
		Pattern[] atoms;
		void flatten(Pattern q){ if(!q.variable&&q.name==p.name){ flatten(q.args[0]); flatten(q.args[1]); }else atoms~=q; }
		flatten(p); string[] entries; bool bounded;
		if(top) foreach(q;atoms) if(!q.variable&&q.name!="real"&&q.name!="complex"&&q.name!="nat"&&q.name!="int"&&q.name!="rat") bounded=true;
		foreach(q;atoms){
			if(q.variable){
				size_t i; while(parameters[i].name!=q.name) ++i;
				bool literal; foreach(name;literalParameters) literal|=name==q.name;
				entries~="MatchOperand(null,"~to!string(i)~",uint.max,"~(literal?"true":"false")~","~(bounded?"true":"false")~")";
			}else{
				auto id=to!string(nextMatcher++),term="t"~id,slots="bs"~id;
				auto body=matchCode(q,term,parameters,indent~"\t").replace("bindings",slots);
				auto head=rootOp(q)=="add"||rootOp(q)=="mul"?"uint.max":headCode(q);
				entries~="MatchOperand((Term "~term~",ref Term[] "~slots~"){\n"~body~indent~"\treturn true;\n"~indent~"},-1,"~head~")";
			}
		}
		return indent~"if(a.sort("~path~")!=Sort."~to!string(p.sort)~") return false;\n"~
			indent~"if(!matchRegion(a,"~path~",Op."~dOp(p.name)~",["~entries.join(",")~"],bindings,work)) return false;\n";
	}
	string s=indent~"if(a.view("~path~").op!=Op."~dOp(p.name)~"||a.sort("~path~")!=Sort."~to!string(p.sort)~") return false;\n";
	if(p.name=="real"||p.name=="complex"){
		s~=matchPayload(p.args[0],"a.view("~path~").value",parameters,indent);
		if(p.name=="complex") s~=matchPayload(p.args[1],"a.view("~path~").imaginary",parameters,indent);
	}else if(p.name=="nat"||p.name=="int"||p.name=="rat"){
		bool variables; foreach(arg;p.args) variables|=arg.variable;
		if(!variables) s~=indent~"if("~path~"!="~dPattern(p)~") return false;\n";
		else{
			s~=matchPayload(p.args[0],"a.number("~path~").re.numerator",parameters,indent,true);
			if(p.name=="rat") s~=matchPayload(p.args[1],"a.number("~path~").re.denominator",parameters,indent,true);
		}
	}else if(p.name=="true"||p.name=="false") s~=indent~"if(a.view("~path~").value!="~(p.name=="true"?"1":"0")~") return false;\n";
	else if(p.name=="powN"||p.name=="powZ"||p.name=="powQ"||p.name=="powR"||p.name=="powC")
		s~=matchCode(p.args[0],"a.viewChild("~path~",0)",parameters,indent)~matchCode(p.args[1],"cast(uint)a.view("~path~").value",parameters,indent);
	else{
		if(builtin(p.name)!=Builtin.invalid) s~=indent~"if(a.view("~path~").value!=cast(long)Builtin."~p.name~") return false;\n";
		foreach(i,arg;p.args) s~=matchCode(arg,"a.viewChild("~path~","~to!string(i)~")",parameters,indent);
	}
	return s;
}

string leanValue(Pattern p){
	if(p.variable||p.natural) return leanPattern(p);
	if(p.name=="real"&&p.args.length==2) return "(some ((("~leanPattern(p.args[0])~" : ℚ) / "~leanPattern(p.args[1])~" : ℚ) : ℝ))";
	if(p.name=="nat") return "(some ("~leanPattern(p.args[0])~" : ℕ))";
	if(p.name=="int") return "(some ("~leanPattern(p.args[0])~" : ℤ))";
	if(p.name=="rat") return "(some (("~leanPattern(p.args[0])~" : ℚ) / "~leanPattern(p.args[1])~"))";
	if(p.name=="real") return "(some (("~leanPattern(p.args[0])~" : Int) : ℝ))";
	if(p.name=="complex") return "(some ((("~leanPattern(p.args[0])~" : Int) : ℂ) + (("~leanPattern(p.args[1])~" : Int) : ℂ) * Complex.I))";
	if(p.name=="true"||p.name=="false") return "(some "~p.name~")";
	if(p.name=="lebesgue") return "(some Density.lebesgue)";
	if(p.name=="powN"||p.name=="powZ"||p.name=="powQ"||p.name=="powR"||p.name=="powC") return "("~leanValue(p.args[0])~".map (fun x => x ^ "~leanPattern(p.args[1])~"))";
	if(p.name=="puncture"||p.name=="forget") return "("~leanValue(p.args[0])~".map Density."~p.name~")";
	if(builtin(p.name)!=Builtin.invalid){
		if(!p.args.length) return "(some Functions."~p.name~")";
		string s="(Functions."~p.name~".apply"; foreach(arg;p.args) s~=" "~leanValue(arg); return s~")";
	}
	auto op=dOp(p.name);
	if(op=="not_"||op=="and_"||op=="or_") op=op[0..$-1];
	string s="(Value."~op;
	foreach(arg;p.args) s~=" "~leanValue(arg);
	return s~")";
}

// Match only the three affine identities on each scalar frontend. Their shared
// proofs already cover partial arguments, including an undefined point.
private string affineIdentity(Rule r){
	foreach(scalar;["natural","integer","rational","real","complex"]){
		foreach(law;["add","left","right"]){
			if(r.name!=scalar~"_affine_"~law) continue;
			auto proof="Value.affine_"~law~(scalar=="real"||scalar=="complex"?"":"_total");
			foreach(v;r.parameters) proof~=" "~parameterCode(v.name);
			return proof;
		}
	}
	return null;
}

private string enclosureProof(string name){
	string bound;
	switch(name){
		case "real_pi_enclosure_lower":bound="pi_low"; break;
		case "real_pi_enclosure_upper":bound="pi_high"; break;
		case "real_inv_pi_enclosure_lower":bound="inv_pi_low"; break;
		case "real_inv_pi_enclosure_upper":bound="inv_pi_high"; break;
		case "real_enclosed_affine_lt","real_enclosed_affine_le":
			auto strict=name=="real_enclosed_affine_lt"?"true":"false";
			return "Enclosure.compare_affine "~strict~" v_x v_y v_a v_b v_t v_l v_u hp0 hp1 hp2 hp3 hp4 hp5 hp6 hp7 hp8";
		default:return null;
	}
	return "by simpa [Value.Refines, Value.lt, Value.inv, Functions.pi, Real.pi_ne_zero] using Enclosure."~bound;
}

// The rules on orders of naturals and integers as signs of differences.
private bool orderArithmetic(string name){
	foreach(sort;["natural_","integer_"]) if(name.length>sort.length&&name[0..sort.length]==sort&&
		name[sort.length..$].among("le_difference","lt_difference","le_difference_fails","lt_difference_fails")) return true;
	if(name.length>16&&name[0..16]=="conjugate_power_") return true;
	if(name.length>9&&name[0..9]=="quotient_"||name.length>18&&name[$-18..$]=="_unit_power_parity") return true;
	if(name.length>12&&name[0..12].among("real_max_ne_","real_min_ne_")||name.length>16&&name[0..16].among("natural_maximum_","natural_minimum_")) return true;
	if(name.length>9&&name[0..9]=="balanced_"||name.length>13&&name[0..13]=="floored_rest_") return true;
	if(name.among("natural_floor_shift","natural_floor_shift_literal","natural_floor_le","natural_floor_lt","natural_lt_floor","natural_le_floor","natural_le_floor_known","natural_floor_lt_known","natural_floor_ne","natural_floor_nonzero","natural_floor_difference_none")) return true;
	foreach(end;["_power_truncated","_powers_truncated","_power_beyond","_powers_beyond","_power_distance"]) if(name.length>end.length&&name[$-end.length..$]==end) return true;
	if(name.length>17&&name[0..17].among("real_min_floored_","real_max_floored_")||name.length>12&&name[0..12]=="real_nested_"||name.length>24&&name[0..24].among("natural_floored_minimum_","natural_floored_maximum_","integer_floored_minimum_","integer_floored_maximum_")!=0) return true;
	if(name.length>12&&name[0..12]=="real_choice_"||name.length>15&&name[0..15].among("natural_choice_","integer_choice_")) return true;
	return name.length>5&&name[0..5]=="sign_"&&!name.among("sign_natural","sign_sum")||name.among("rational_whole_natural","rational_whole_quotient","rational_whole_integer","real_whole_natural","real_whole_integer","natural_floor_difference","natural_quotient_below",
		"natural_log_nonzero","natural_log_quotient","natural_log_quotient_power","natural_mask_log")!=0;
}

// The rules on the order of powers with natural exponents, by their names
// without the sort.
private bool powerOrder(string name){
	foreach(sort;["natural_","integer_","rational_","real_"]) if(name.length>sort.length&&name[0..sort.length]==sort){
		foreach(rule;[
			"indexed_nonnegative","indexed_positive","signed_indexed_positive","indexed_at_most_one","indexed_at_least_one","indexed_le_same",
			"indexed_lt_same","indexed_le_same_below","indexed_lt_same_below","indexed_le_literal","literal_le_indexed","indexed_lt_literal",
			"literal_lt_indexed","indexed_le_literal_below","indexed_lt_literal_below","literal_le_indexed_below","literal_lt_indexed_below",
			"indexed_le_small","indexed_lt_small","small_le_indexed","small_lt_indexed","indexed_le_large","indexed_lt_large","large_le_indexed",
			"large_lt_indexed","indexed_le_nonpositive","indexed_lt_nonpositive","nonpositive_le_indexed","nonpositive_lt_indexed","log_indexed_power",
			"log_signed_indexed_power","sqrt_indexed_power"
		]) if(name[sort.length..$]==rule) return true;
	}
	return false;
}

string emitLean(Rule[] rules){
	string lean="-- Generated by rulec; every declaration must pass the Lean kernel.\n"~
		"import QSym.Refinement\nimport QSym.InverseBounds\nimport QSym.InverseBoundsRational\nimport QSym.InverseSum\nimport QSym.MaskJoin\nimport QSym.OrderJoin\nimport QSym.OrderArithmetic\nimport QSym.FlooredExtremes\nimport QSym.FlooredTests\nimport QSym.WholeValues\nimport QSym.BalancedOrders\nimport QSym.FlooredOrders\nimport QSym.ExtremeEquations\nimport QSym.FlooredOffsets\nimport QSym.NestedExtremes\nimport QSym.ConjugatePowers\nimport QSym.TurningCases\nimport QSym.ChoiceExtremes\nimport QSym.NaturalLog\nimport QSym.PowerPredecessor\nimport QSym.PowerLiterals\nimport QSym.PowerDistance\nimport QSym.QuotientNonzero\nimport QSym.QuotientOrder\nimport QSym.UnitPower\nimport QSym.PowerComplement\nimport QSym.PowerOrder\nimport QSym.AxiomCheck\nimport QSym.ProofCache\nnamespace QSym.Generated\n";
	foreach(r;rules){
		lean~="theorem "~ruleCode(r.name);
		foreach(v;r.parameters) lean~=" ("~parameterCode(v.name)~" : "~(v.natural?"Nat":"Option (Ty.denote ."~leanSort(v.sort)~")")~")";
		foreach(i,p;r.premises) if(!p.literal){
			auto e=leanValue(p.term);
			lean~="\n    (hp"~to!string(i)~" : "~(p.defined?"Value.Defined "~e:"Value.Refines "~e~" (some true)")~")";
		}
		lean~=" :\n    "~(r.equality?leanValue(r.lhs)~" = "~leanValue(r.rhs):"Value.Refines "~leanValue(r.lhs)~" "~leanValue(r.rhs))~" := qsym_cached% ";
		auto direct=affineIdentity(r);
		if(!direct.length) direct=enclosureProof(r.name);
		if(direct.length){
			lean~=direct~"\n\n#qsym_check_axioms "~ruleCode(r.name)~"\n\n";
			continue;
		}
		lean~="by\n";
		// Apply these shared lemmas before splitting partial arguments. Splitting
		// first makes elaboration repeatedly unfold the large affine predicate.
		if(r.name=="natural_literal_affine_nonzero"||r.name=="integer_literal_affine_nonzero"){
			lean~="  exact Value.refines_"~r.name~" v_a v_x v_b hp2\n\n#qsym_check_axioms "~ruleCode(r.name)~"\n\n";
			continue;
		}
		// A comparison with the inverse of a term of known sign is a lemma
		// by itself: the search of the rule tactic does not multiply by
		// that term.
		if(inverseBound(r.name)){
			// The lemma asks for the signs among the premises.
			string arguments;
			foreach(v;r.parameters) arguments~=" "~parameterCode(v.name);
			foreach(i,q;r.premises) if(!q.literal&&(q.term.name=="ltR"||q.term.name=="ltQ")) arguments~=" hp"~to!string(i);
			lean~="  exact Value.refines_"~r.name~arguments~"\n\n#qsym_check_axioms "~ruleCode(r.name)~"\n\n";
			continue;
		}
		// The endpoint can be recognized using either sign of the difference.
		if(r.name=="natural_mask_interval_join"||r.name=="natural_mask_interval_join_opposite"){
			auto side=r.name=="natural_mask_interval_join"?"inl":"inr";
			lean~="  exact Value.refines_natural_mask_interval_join v_l v_r v_d v_w (Or."~side~" hp0)\n\n#qsym_check_axioms "~ruleCode(r.name)~"\n\n";
			continue;
		}
		// Masks of a natural below a literal and from its successor on: the
		// rule tactic does not find the case split on the natural.
		if(r.name=="real_mask_natural_le_complement"){
			lean~="  exact Value.refines_"~r.name~" v_x v_a v_b v_v hp0 hp1\n\n#qsym_check_axioms "~ruleCode(r.name)~"\n\n";
			continue;
		}
		// A power of an integer is not one: the cases of the power that is one,
		// which the rule tactic does not find.
		if(r.name=="indexed_ZN_ne_one"){
			lean~="  exact Value.refines_"~r.name~" v_x v_n\n\n#qsym_check_axioms "~ruleCode(r.name)~"\n\n";
			continue;
		}
		// The rule tactic does not find that one plus the product is not zero.
		if(r.name=="real_inverse_of_inverse_sum"||r.name=="rational_inverse_of_inverse_sum_left"||r.name=="rational_inverse_of_inverse_sum_right"){
			lean~="  exact Value.refines_"~r.name~" v_x v_y\n\n#qsym_check_axioms "~ruleCode(r.name)~"\n\n";
			continue;
		}
		// The rule tactic does not split a sum of two masks by the test that
		// holds where both terms have one value.
		if(r.name.among("natural_mask_extended","natural_mask_extended_reversed","integer_mask_extended","integer_mask_extended_reversed","rational_mask_extended","rational_mask_extended_reversed")){
			lean~="  exact Value.refines_"~r.name~" v_p v_q v_x v_y hp0 hp1 hp2\n\n#qsym_check_axioms "~ruleCode(r.name)~"\n\n";
			continue;
		}
		// The rule tactic does not multiply out the differences of rationals.
		if(r.name.among("rational_weak_apart","rational_apart_weak","rational_open_point_join","rational_open_point_join_opposite","rational_point_open_join","rational_point_open_join_opposite")){
			string arguments;
			foreach(v;r.parameters) arguments~=" "~parameterCode(v.name);
			foreach(i,q;r.premises) if(!q.literal) arguments~=" hp"~to!string(i);
			lean~="  exact Value.refines_"~r.name~arguments~"\n\n#qsym_check_axioms "~ruleCode(r.name)~"\n\n";
			continue;
		}
		// The rule tactic does not multiply by the denominator of a quotient.
		if(r.name.among("rational_quotient_nonzero_left","rational_quotient_nonzero_right","rational_quotient_nonzero_before","rational_quotient_nonzero_after","rational_inverse_nonzero_left","rational_inverse_nonzero_right")){
			string arguments;
			foreach(v;r.parameters) arguments~=" "~parameterCode(v.name);
			lean~="  exact Value.refines_"~r.name~arguments~"\n\n#qsym_check_axioms "~ruleCode(r.name)~"\n\n";
			continue;
		}
		// The arithmetic of orders is read by the lemmas on real differences.
		if(orderArithmetic(r.name)){
			string arguments;
			foreach(v;r.parameters) arguments~=" "~parameterCode(v.name);
			foreach(i,q;r.premises) if(!q.literal) arguments~=" hp"~to!string(i);
			lean~="  exact Value.refines_"~r.name~arguments~"\n\n#qsym_check_axioms "~ruleCode(r.name)~"\n\n";
			continue;
		}
		// The order of powers is read by the lemmas on ordered semirings.
		if(powerOrder(r.name)){
			string arguments;
			foreach(v;r.parameters) arguments~=" "~parameterCode(v.name);
			foreach(i,q;r.premises) if(!q.literal) arguments~=" hp"~to!string(i);
			lean~="  exact Value.refines_"~r.name~arguments~"\n\n#qsym_check_axioms "~ruleCode(r.name)~"\n\n";
			continue;
		}
		// A power at a difference is read by the lemma on powers of any field.
		if(r.name=="rational_power_complement"||r.name=="real_power_complement"||r.name=="complex_power_complement"){
			lean~="  exact Value.refines_"~r.name~" v_x v_n v_k hp0\n\n#qsym_check_axioms "~ruleCode(r.name)~"\n\n";
			continue;
		}
		if(r.name=="real_power_product_base"){
			lean~="  exact Value.refines_of_eq (Value.powerR_mul_nonneg v_x v_y v_t hp0 hp1)\n\n#qsym_check_axioms "~ruleCode(r.name)~"\n\n";
			continue;
		}
		string[] cases;
		foreach(v;r.parameters) if(!v.natural) cases~="cases "~parameterCode(v.name);
		if(cases.length) lean~="  "~cases.join(" <;> ")~"\n";
		if(r.equality) lean~="  all_goals apply Value.Refines.antisymm\n";
		// What is left there are differences of naturals.
		lean~=r.name=="natural_sub_sub_self"?"  all_goals (qsym_rule <;> exact (Nat.sub_sub_self (by assumption)).symm)\n\n":"  all_goals qsym_rule\n\n";
		lean~="#qsym_check_axioms "~ruleCode(r.name)~"\n\n";
	}
	return lean~"end QSym.Generated\n";
}

@system int main(string[] args){
	try{
		enforce(args.length==4,"usage: rulec INPUT.qs OUTPUT.d OUTPUT.lean");
		auto rules=Parser(readText(args[1])).parse();
		auto d=emitD(rules),lean=emitLean(rules);
		write(args[2],d); write(args[3],lean);
		writeln("Generated ",rules.length," rules; Lean checking is required before trusting them.");
		return 0;
	}catch(Exception e){ stderr.writeln(e.msg); return 1; }
}
