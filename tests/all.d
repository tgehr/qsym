module all;
import qsym;
import qsym.collected;
import qsym.product;
import qsym.productterm;
import qsym.rowproduct;
import qsym.automaton;
import qsym.rowreport;
import qsym.nested;
import qsym.report;
import qsym.formatquery;
import qsym.factorreport;
import qsym.productmean;
import qsym.geometricreport;
import qsym.gaussianreport;
import qsym.uniformreport;
import qsym.sampling;
import qsym.mixedreport;
import qsym.splinereport;
import qsym.spec;
import qsym.tests.rules;
import qsym.tools.edit;
import qsym.tools.unicode;

@safe unittest{
	import std.exception:assertThrown;
	import std.algorithm:canFind,count;
	auto session=Session.open();
	auto a=session.arena;
	auto x=a.variable(Sort.real_,0),z=a.real_(0);
	auto t=a.add(x,z);
	auto fast=simplify(a,t);
	assertThrown(exportLean(a,fast));
	auto checked=simplify(a,t,Options(DensityMode.preserve,true));
	assert(exportLean(a,checked).canFind("theorem simplification"));
	auto equivalence=exportEquivalence(a,checked,checked);
	assert(equivalence.count("import QSym\n")==1&&equivalence.count("set_option linter.dupNamespace false")==1);
	assertThrown(simplify(a,x,Options(DensityMode.distributionOnly)));
	// Traversal is iterative, even for input deeper than the process stack.
	foreach(i;0..50_000) t=a.add(t,z);
	import core.memory:GC;
	GC.collect();
	assert(simplify(a,t).output==x);
	// Sharing: both arguments point at the same subterm.
	auto sharedTerm=a.add(a.add(x,z),a.add(x,z));
	assert(simplify(a,sharedTerm).output==a.mul(a.real_(2),x));
}

void main(){}
