module qsym.tools.machine;

import qsym.automaton : Automaton, substringAutomaton, machineLaw, exactMachineLength;
import qsym.number : BigInt, Rational;
import std.conv : to;
import std.exception : enforce;
import std.string : startsWith, strip, split;

enum machineUsage="qsym automaton [--length N|n] [--bias p] [--lean FILE]\n"~
	"       (--contains BITS | --table 'D0,D1;...' --accept 'I,...' [--start I])";

private enum maxStates=128;

// Use the same decimal representation in the arithmetic, the qsym result
// and the Lean file. In particular, do not pass unparsed CLI text to Lean.
private string decimal(string text,string option) @safe{
	import std.algorithm : all;
	import std.ascii : isDigit;
	enforce(text.length&&text.length<=64&&text.all!isDigit,option~" expects up to 64 decimal digits");
	while(text.length>1&&text[0]=='0') text=text[1..$];
	return text;
}

private Rational bias(string text) @safe{
	auto parts=text.split("/");
	enforce(parts.length==1||parts.length==2,"--bias expects a probability such as 1/2");
	auto p=BigInt(decimal(parts[0],"--bias"));
	auto d=parts.length==1?BigInt(1):BigInt(decimal(parts[1],"--bias"));
	enforce(d>0&&p<=d,"--bias must be between 0 and 1 with a positive denominator");
	return Rational(p,d);
}

private Automaton table(string rows,string accept,string start) @safe{
	auto lines=rows.split(";");
	enforce(lines.length&&lines.length<=maxStates,"--table expects 1 to "~maxStates.to!string~" states");
	uint index(string text,string option){
		auto i=decimal(text.strip,option).to!uint;
		enforce(i<lines.length,option~" state out of range");
		return i;
	}
	Automaton machine;
	machine.start=index(start,"--start");
	machine.accepting=new bool[](lines.length);
	if(accept.length) foreach(text;accept.split(",")){
		auto i=index(text,"--accept");
		enforce(!machine.accepting[i],"duplicate accepting state");
		machine.accepting[i]=true;
	}
	foreach(line;lines){
		auto row=line.split(",");
		enforce(row.length==2,"each --table row needs two destinations for bits 0 and 1");
		machine.next~=[index(row[0],"--table"),index(row[1],"--table")];
	}
	return machine;
}

private struct Query{
	Automaton machine;
	Rational p;
	string length,pattern,path;
	bool substring;

	string report()const @safe{
		auto law=machineLaw(machine,[Rational(1)-p,p]);
		auto symbolic=length=="n";
		auto count=symbolic?0UL:length.to!ulong;
		auto value=!symbolic&&exactMachineLength(machine.next.length,p,count)
			?law.probability(count).toString:law.formula(length);
		auto label=symbolic?"p[r|n]":"p[r]";
		return label~" = (1-P)·δ(0)[r]+P·δ(1)[r]\nP = "~value;
	}
}

private Query parse(string[] args) @safe{
	string[string] options;
	for(size_t i=0;i<args.length;++i){
		auto flag=args[i];
		switch(flag){
			case "--contains","--table","--accept","--start","--length","--bias","--lean":break;
			default:throw new Exception("unknown automaton option: "~flag);
		}
		enforce(flag !in options,"duplicate "~flag);
		enforce(++i<args.length&&!args[i].startsWith("--"),flag~" requires a value");
		options[flag]=args[i];
	}
	Query q;
	q.substring=("--contains" in options)!is null;
	auto hasTable=("--table" in options)!is null;
	enforce(q.substring!=hasTable,"usage: "~machineUsage);
	if(q.substring){
		enforce("--accept" !in options&&"--start" !in options,"--accept and --start require --table");
		q.pattern=options["--contains"];
		enforce(q.pattern.length<maxStates,"--contains accepts at most "~(maxStates-1).to!string~" bits");
		uint[] word;
		foreach(c;q.pattern){
			enforce(c=='0'||c=='1',"--contains expects a binary word");
			word~=cast(uint)(c-'0');
		}
		q.machine=substringAutomaton(word);
	}else{
		enforce("--accept" in options,"--table requires --accept");
		q.machine=table(options["--table"],options["--accept"],options.get("--start","0"));
	}
	q.p=bias(options.get("--bias","1/2"));
	q.length=options.get("--length","n");
	if(q.length!="n"){
		q.length=decimal(q.length,"--length");
		auto limit=ulong.max.to!string;
		enforce(q.length.length<limit.length||q.length.length==limit.length&&q.length<=limit,
			"--length may not exceed "~limit);
	}
	if("--lean" in options){
		q.path=options["--lean"];
		enforce(q.path.strip.length&&!q.path.startsWith("-"),"--lean requires a file name");
	}
	return q;
}

int machineMain(string[] args){
	import qsym.machineproof : machineProof;
	import std.file : write;
	import std.stdio : stderr, writeln;
	if(args.length==1&&(args[0]=="--help"||args[0]=="-h")){
		writeln("usage: ",machineUsage);
		writeln("Draws are independent with probability p of 1. Defaults are --length n --bias 1/2 --start 0.");
		writeln("States are numbered from 0. Each row lists the destinations on 0 and 1.");
		return 0;
	}
	auto q=parse(args);
	auto report=q.report;
	if(q.path.length){
		write(q.path,machineProof(q.machine,q.p,q.length,q.pattern,q.substring));
		stderr.writeln("Wrote ",q.path,". Check the certificate with Lean before relying on the result.");
	}
	writeln(report);
	return 0;
}
