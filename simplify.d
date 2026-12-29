module qsym.simplify;
import qsym.ir;
import qsym.derive:Derivation,Proof;
import qsym.budget:Budget,Limit;
import qsym.embeddings:Embeddings;
import qsym.subtypes:Subtypes;
import qsym.engine:Engine;
import qsym.generated.rules:instantiate,Law,Instance;
import std.exception:enforce;
@safe:

enum DensityMode{ preserve,distributionOnly }
struct Options{
	DensityMode densityMode=DensityMode.preserve;
	bool trace=false;
	size_t maxRewrites=100_000;
	size_t maxTerms=256;
	size_t maxAlgebraWork=1_000_000;
	size_t maxCoefficientWords=512;
	bool expandPowers=false;
	bool distributeLogic=true;
	// Opt-in field identity checking; retain existing positional options.
	bool expandScalarEmbeddings=false;
	/// The variable that a power of a literal is split at where a difference in
	/// its exponent takes off a term that reads it: x^(n-k) as x^n·(x⁻¹)^k.
	uint splitExponents=uint.max;
	/// Takes two summands of a sum together where they become smaller so:
	/// a·x+b·x as (a+b)·x, and x+y·d⁻¹ as (x·d+y)·d⁻¹. For results: a solver
	/// may read the two apart.
	bool compact;
}
struct Result{
	Term input;
	/// In distributionOnly mode this is forget(input), with type Measure.
	Term proofInput;
	/// May have a numeric subtype of proofInput. The certificate ends at
	/// castTo(output, sort(proofInput)), so no heterogeneous equality is trusted.
	/// Unless exhausted, another simplification pass leaves this term unchanged.
	Term output;
	bool exhausted;
	bool traced;
	Derivation derivation;
	Proof certificate;
	Term[] assumptions;
}

/// Proof search only. Generated Lean certificates are the trust boundary.
/// Results agree with the original wherever the original was defined; the
/// result may have a larger domain and a narrower numeric type. Its certificate
/// embeds the output into the original type. Erasure remains an explicit root operation.
Result simplify(Arena a,Term input,Options options=Options.init){
	return simplify(a,input,[],options);
}

// The results of simplifications in an arena, which the binder normalizer asks
// for again in most of the searches that it tries, up to a number of recorded
// deductions.
private final class Answers{
	struct Question{ uint input; Options options; uint[] facts; }
	private enum size_t limit=1<<18;
	// A large proof can exhaust the deduction budget in one search.
	// Keep untraced trial answers separately, including their options and facts.
	private Result[Question] results, trials;
	private size_t size;
	Result* opIndex(Question q){ return q.options.trace?q in results:q in trials; }
	void keep(Question q,Result r){
		if(!q.options.trace){
			if(trials.length>=limit) trials=null;
			trials[q]=r;
			return;
		}
		size+=1+(r.derivation is null?0:r.derivation.deductions.length);
		if(size>limit){ results=null; size=0; return; }
		results[q]=r;
	}
}

/// Facts are defined, true Boolean expressions. Certificates retain them as hypotheses.
Result simplify(Arena a,Term input,Term[] facts,Options options=Options.init){
	a.check(input);
	foreach(f;facts) enforce(a.sort(f)==Sort.boolean,"simplification facts must be Bool");
	auto answers=cast(Answers)a.answers; if(answers is null) a.answers=answers=new Answers;
	auto question=Answers.Question(input.id,options); foreach(f;facts) question.facts~=f.id;
	if(auto known=answers[question]) return *known;
	auto result=search(a,input,facts,options);
	answers.keep(question,result);
	return result;
}

private Result search(Arena a,Term input,Term[] facts,Options options){
	auto root=input;
	if(options.densityMode==DensityMode.distributionOnly){
		enforce(a.sort(input)==Sort.density,
			"distributionOnly requires a density-valued root; it is not a global congruence flag");
		root=a.forget(input);
	}
	Result result;
	result.input=input; result.proofInput=root; result.traced=options.trace;
	result.assumptions=facts.dup;
	auto d=new Derivation(a,options.trace);
	auto budget=new Budget(options.maxAlgebraWork,options.maxTerms,options.maxCoefficientWords);
	auto engine=new Engine(a,d,budget,options.maxRewrites,options.expandPowers,options.distributeLogic);
	engine.splitExponents=options.splitExponents; engine.compact=options.compact;
	auto context=engine.assume(facts);
	auto initial=d.canonical(root,context);
	if(options.expandScalarEmbeddings) try{
		auto widening=new Embeddings(a,d,budget); initial=d.trans(initial,widening.expand(initial.after,context),context);
	}catch(Limit e){ budget.exhausted=true; }
	result.certificate=initial;
	result.derivation=d; result.output=initial.after;
	bool[uint] seen;
	while(!budget.exhausted){
		auto before=result.output; seen[before.id]=true;
		auto embeddings=new Embeddings(a,d,budget);
		try{
			auto normalized=engine.go(before,context);
			result.certificate=d.trans(result.certificate,embeddings.lift(normalized,a.sort(root),context),context);
			result.output=normalized.after;
			if(budget.exhausted) break;
			if(!options.expandScalarEmbeddings){
				auto subtypes=(new Subtypes(a,d,engine,embeddings,budget)).run(result.output,context);
				result.certificate=d.trans(result.certificate,embeddings.lift(subtypes,a.sort(root),context),context);
				result.output=embeddings.source(subtypes.after);
				while(numeric(a.sort(result.output))){
					auto narrowed=embeddings.narrow(result.output,context),lower=embeddings.source(narrowed.after);
					if(a.sort(lower)==a.sort(result.output)) break;
					auto q=engine.go(lower,context);
					auto step=d.trans(narrowed,embeddings.lift(q,a.sort(result.output),context),context);
					result.certificate=d.trans(result.certificate,embeddings.lift(step,a.sort(root),context),context);
					result.output=q.after;
					if(budget.exhausted) break;
				}
			}
		}catch(Limit e){ budget.exhausted=true; }
		if(budget.exhausted||result.output==before) break;
		// A rewrite cycle is an incomplete search, never a claimed normal form.
		if(result.output.id in seen){ budget.exhausted=true; break; }
		engine.restart();
	}
	// What is read below in ℝ is read back in ℕ or ℤ then, with its floors.
	engine.keptFloors=numeric(a.sort(result.output))&&(a.sort(result.output)==Sort.natural||a.sort(result.output)==Sort.integer);
	// A sum of integers or rationals whose summands the algebra of its sort
	// leaves apart, as x-(x-1) or (n/2+1/2)-(n/2-1/2): read in ℝ, where
	// products by literals spread over sums and summands cancel, and read
	// back in its sort, the embeddings being one to one. Taken where it reads
	// in fewer nodes. So is a real whose normal form is the embedding of a sum
	// with a sum among its operands, read in ℝ as it stands; a product of a
	// sum there keeps its form, but in a result, as (5·(n-1)+5:ℝ). There
	// naturals are read so too, as 2·(n+1)+2.
	// So is a product of rationals with literals on both sides of an embedding,
	// as ½·(2·n) for a natural n, taken where it has fewer factors then.
	bool literals=!options.expandScalarEmbeddings&&!budget.exhausted&&(a.sort(root)==Sort.rational||a.sort(root)==Sort.real_&&a.sort(result.output)==Sort.rational)&&discreteLiterals(a,result.output);
	bool resultSpread(){
		if(!options.compact||a.sort(root)!=Sort.natural&&a.sort(root)!=Sort.real_) return false;
		auto s=a.sort(result.output); if(s!=Sort.natural&&s!=Sort.integer&&s!=Sort.rational) return false;
		return discreteSpread(a,result.output,true)||discreteNested(a,result.output,true);
	}
	if(!options.expandScalarEmbeddings&&!budget.exhausted&&
		((a.sort(root)==Sort.integer||a.sort(root)==Sort.rational)&&(discreteSpread(a,result.output,options.compact)||discreteNested(a,result.output,options.compact))||
			a.sort(root)==Sort.real_&&(a.sort(result.output)==Sort.integer||a.sort(result.output)==Sort.rational)&&discreteNested(a,result.output)||literals||resultSpread())){
		scope(exit) budget.exhausted=false;
		try{
			auto s=a.sort(root);
			auto embeddings=new Embeddings(a,d,budget);
			auto x=a.castTo(result.output,s),start=a.castTo(x,Sort.real_);
			auto wide=embeddings.expand(start,context);
			auto normalized=engine.go(wide.after,context);
			auto step=d.trans(wide,normalized,context),output=normalized.after;
			while(numeric(a.sort(output))){
				auto narrowed=embeddings.narrow(output,context),lower=embeddings.source(narrowed.after);
				if(a.sort(lower)==a.sort(output)) break;
				auto q=engine.go(lower,context);
				auto down=d.trans(narrowed,embeddings.lift(q,a.sort(output),context),context);
				step=d.trans(step,embeddings.lift(down,Sort.real_,context),context);
				output=q.after;
			}
			if(!promotes(a.sort(output),s)) throw new Limit;
			auto y=a.castTo(output,s);
			// Taken where summands cancel, not where the sum is only rebuilt,
			// whose summands then read in the order that the arena met them.
			if(!budget.exhausted&&step.after==a.castTo(y,Sort.real_)&&nodes(a,y)<nodes(a,x)&&(allSummands(a,y)<allSummands(a,x)||
				literals&&allSummands(a,y)==allSummands(a,x)&&allFactors(a,y)<allFactors(a,x))){
				result.certificate=d.trans(result.certificate,s==Sort.real_?step:d.unembed(step,x,y,context),context);
				result.output=output;
			}
		}catch(Limit e){}
	}
	// An embedding of a sum keeps its sum in the normal form, as the
	// embedding of a successor does. Where the summands cancel with others
	// once the embeddings are spread over them, the reading so is smaller:
	// it is taken, and narrowed again.
	// So does an embedding of a power, as of n² in a sum of rationals.
	if(!options.expandScalarEmbeddings) foreach(round;0..4){
		if(budget.exhausted||!embeddedSum(a,result.output)) break;
		// A reading that runs out of budget is not taken, and leaves the
		// normal form as it was.
		scope(exit) budget.exhausted=false;
		try{
			// Spread over the summands in the sort of the root, where its algebra
			// reads them.
			auto embeddings=new Embeddings(a,d,budget);
			auto start=a.castTo(result.output,a.sort(root));
			if(a.sort(start)!=Sort.real_&&a.sort(start)!=Sort.complex) break;
			auto wide=embeddings.expand(start,context);
			if(wide.after==start) break;
			auto normalized=engine.go(wide.after,context);
			auto step=d.trans(wide,normalized,context),output=normalized.after;
			while(numeric(a.sort(output))){
				auto narrowed=embeddings.narrow(output,context),lower=embeddings.source(narrowed.after);
				if(a.sort(lower)==a.sort(output)) break;
				auto q=engine.go(lower,context);
				// Each narrowing is read in the sort of the root, as the normal
				// form reads it, so that one more narrowing composes with it.
				auto down=d.trans(narrowed,embeddings.lift(q,a.sort(output),context),context);
				step=d.trans(step,embeddings.lift(down,a.sort(root),context),context);
				output=q.after;
			}
			// Taken where summands cancel, so that there are fewer of them, at the
			// top or, with as many there, inside the factors, with no more
			// factors, or where factors cancel, as n·n⁻¹ or ½·2 do, with no more
			// summands in all and no more occurrences of variables, so that the
			// reading is smaller, and with no more powers where the product so
			// becomes a sum, unless summands cancel in all: one that only orders them otherwise, or that trades a
			// sum for more factors, a product for a power or a product of a sum
			// for a sum of products, as x·(y+1) for x·y+x, is not taken.
			auto top=summands(a,output),topBefore=summands(a,result.output);
			auto inner=allSummands(a,output),innerBefore=allSummands(a,result.output);
			auto factors=allFactors(a,output),factorsBefore=allFactors(a,result.output);
			// Or where an inverse cancels, as n⁻¹ against the embedding of a
			// product with n, whatever the summands that the product then leaves.
			bool cancelsInverse=inverses(a,output)<inverses(a,result.output);
			// Or where the logarithm or the root of a power goes, as of 2^n, which is
			// the embedding of a power of naturals.
			if(powersRead(a,output)<powersRead(a,result.output)&&bareNodes(a,output)<=bareNodes(a,result.output)+2) cancelsInverse=true;
			bool fewer=top<topBefore||top==topBefore&&inner<innerBefore&&factors<=factorsBefore||
				inner<=innerBefore&&factors<factorsBefore&&nodes(a,output)<nodes(a,result.output)&&
				occurrences(a,output)<=occurrences(a,result.output)&&
				(top<=topBefore||powers(a,output)<=powers(a,result.output)||inner<innerBefore);
			if(budget.exhausted||!cancelsInverse&&!fewer) break;
			result.certificate=d.trans(result.certificate,step,context);
			result.output=output;
		}catch(Limit e){ break; }
	}
	// A power of a literal base at a symbolic exponent beside a sum whose
	// summands carry a power of another literal base at that exponent, as
	// 2^n·((1/2)^n·c+1): spread over the sum, the powers merge, and the
	// reading, c+2^n, is taken where it has fewer such powers and fewer
	// nodes. Likewise, a product may cancel against a power elsewhere
	// in a sum. Also try distribution when every summand contains the
	// denominator. Accept a smaller expression only after cancellation.
	if(!options.expandPowers&&!options.expandScalarEmbeddings&&!budget.exhausted&&
		(mergingPowers(a,result.output)||polynomialCancellation(a,result.output)||
		commonDenominator(a,result.output))){
		scope(exit) budget.exhausted=false;
		try{
			// Without assumptions: the engine that spreads the products holds
			// no context of the facts.
			if(context) throw new Limit;
			// In the sort of the root, where the embeddings of lesser sorts are
			// spread first, so that the algebra of that sort reads the powers.
			auto embeddings=new Embeddings(a,d,budget);
			auto start=a.castTo(result.output,a.sort(root));
			if(a.sort(start)!=Sort.real_&&a.sort(start)!=Sort.complex) throw new Limit;
			auto lifted=embeddings.expand(start,context);
			auto spread=new Engine(a,d,budget,options.maxRewrites,true,options.distributeLogic);
			auto wide=spread.go(lifted.after,context);
			auto normalized=engine.go(wide.after,context);
			auto step=d.trans(d.trans(lifted,wide,context),normalized,context),output=normalized.after;
			while(numeric(a.sort(output))){
				auto narrowed=embeddings.narrow(output,context),lower=embeddings.source(narrowed.after);
				if(a.sort(lower)==a.sort(output)) break;
				auto q=engine.go(lower,context);
				auto down=d.trans(narrowed,embeddings.lift(q,a.sort(output),context),context);
				step=d.trans(step,embeddings.lift(down,a.sort(root),context),context);
				output=q.after;
			}
			if(!budget.exhausted&&nodes(a,output)<nodes(a,result.output)&&
				(inverses(a,output)<inverses(a,result.output)||
				exponentials(a,output)<exponentials(a,result.output)||
				indexedPowers(a,output)<indexedPowers(a,result.output)||
				powers(a,output)<powers(a,result.output)&&allSummands(a,output)<allSummands(a,result.output)&&
				occurrences(a,output)<occurrences(a,result.output))){
				result.certificate=d.trans(result.certificate,step,context);
				result.output=output;
			}
		}catch(Limit e){}
	}
	// Powers of one base whose exponents differ by a literal, as in 3^(n+1)-3^n,
	// and a literal beside a power of a literal base with one in its exponent, as
	// in 2·(1/2)^(n+1): read with these offsets taken out of the exponents, in ℝ or
	// in ℂ, and back in the sort of the term, the embeddings being one to one.
	// Taken where that is smaller, with fewer such powers or offsets.
	if(!options.expandPowers&&!options.expandScalarEmbeddings&&!budget.exhausted&&!context&&numeric(a.sort(root))&&(offsetPowers(a,result.output)||literalPowers(a,result.output))){
		scope(exit) budget.exhausted=false;
		try{
			auto s=a.sort(root),field_=s==Sort.complex?Sort.complex:Sort.real_;
			auto embeddings=new Embeddings(a,d,budget);
			auto x=a.castTo(result.output,s),start=a.castTo(x,field_);
			auto lifted=embeddings.expand(start,context);
			auto spread=new Engine(a,d,budget,options.maxRewrites,true,options.distributeLogic);
			auto wide=spread.go(lifted.after,context);
			auto normalized=engine.go(wide.after,context);
			auto step=d.trans(d.trans(lifted,wide,context),normalized,context),output=normalized.after;
			while(numeric(a.sort(output))){
				auto narrowed=embeddings.narrow(output,context),lower=embeddings.source(narrowed.after);
				if(a.sort(lower)==a.sort(output)) break;
				auto q=engine.go(lower,context);
				auto down=d.trans(narrowed,embeddings.lift(q,a.sort(output),context),context);
				step=d.trans(step,embeddings.lift(down,field_,context),context);
				output=q.after;
			}
			if(!promotes(a.sort(output),s)) throw new Limit;
			auto y=a.castTo(output,s); size_t powers_=indexedPowers(a,y,true),before=indexedPowers(a,x,true);
			if(!budget.exhausted&&step.after==a.castTo(y,field_)&&nodes(a,y)<nodes(a,x)&&(powers_<before||powers_==before&&(offsets(a,y)<offsets(a,x)||offsets(a,y)==offsets(a,x)&&unembedded(a,y)<unembedded(a,x)))){
				result.certificate=d.trans(result.certificate,s==field_?step:d.unembed(step,x,y,context),context);
				result.output=output;
			}
		}catch(Limit e){}
	}
	// A product of an inverse with a sum whose summands it divides, as
	// n⁻¹·(n²-n): spread alone, the inverse cancels, and the product reads
	// n-1. Each such product is read so where its spread has fewer inverses
	// and no more nodes; the term around it is left as it is, so that a
	// measure beside a sum that holds such a product is not spread over that
	// sum. The domain is read apart.
	if(!options.expandPowers&&!options.expandScalarEmbeddings&&!budget.exhausted&&inverseBesideSum(a,result.output)){
		scope(exit) budget.exhausted=false;
		try{
			// Without assumptions: the engine that spreads the products holds
			// no context of the facts.
			if(context) throw new Limit;
			auto embeddings=new Embeddings(a,d,budget);
			auto start=a.castTo(result.output,a.sort(root));
			if(a.sort(start)!=Sort.real_&&a.sort(start)!=Sort.complex) throw new Limit;
			auto spread=new Engine(a,d,budget,options.maxRewrites,true,options.distributeLogic);
			bool changed;
			Proof local(Term t,uint depth){
				if(depth>=128) throw new Limit;
				auto n=a.view(t),s=a.sort(t);
				if((s==Sort.real_||s==Sort.complex)&&inverseProduct(a,embeddings.source(t))){
					try{
						auto lifted=embeddings.expand(t,context);
						auto wide=spread.go(lifted.after,context);
						auto normalized=engine.go(wide.after,context);
						if(!budget.exhausted&&inverses(a,normalized.after)<inverses(a,t)&&nodes(a,normalized.after)<=nodes(a,t)){
							changed=true;
							return d.trans(d.trans(lifted,wide,context),normalized,context);
						}
					}catch(Limit e){}
					budget.exhausted=false;
				}
				if(!arithmetic(n)) return d.refl(t,context);
				Proof[] children; bool any;
				foreach(i;0..n.arity){ auto p=local(a.viewChild(t,i),depth+1); any=any||p.after!=p.before; children~=p; }
				return any?d.congr(t,children,context):d.refl(t,context);
			}
			auto step=local(start,0);
			if(!changed) throw new Limit;
			auto normalized=engine.go(step.after,context);
			step=d.trans(step,normalized,context); auto output=normalized.after;
			while(numeric(a.sort(output))){
				auto narrowed=embeddings.narrow(output,context),lower=embeddings.source(narrowed.after);
				if(a.sort(lower)==a.sort(output)) break;
				auto q=engine.go(lower,context);
				auto down=d.trans(narrowed,embeddings.lift(q,a.sort(output),context),context);
				step=d.trans(step,embeddings.lift(down,a.sort(root),context),context);
				output=q.after;
			}
			if(!budget.exhausted&&inverses(a,output)<inverses(a,result.output)&&nodes(a,output)<=nodes(a,result.output)){
				result.certificate=d.trans(result.certificate,step,context);
				result.output=output;
			}
		}catch(Limit e){}
	}
	// A sum among whose summands is a product with the inverse of a term d
	// that is not a literal, read over that inverse: x+y·d⁻¹ as (x·d+y)·d⁻¹,
	// so that the numerator takes d along, as 1-m·(m+1)⁻¹ reads (m+1)⁻¹,
	// (m+1)⁻¹+m·(m+1)⁻¹ reads 1 and (m+2)·(1-(m+2)⁻¹) reads m+1. The sums
	// are read in ℝ, with the embeddings spread over them; each is tried in
	// turn, the term normalized around it, and the first where summands and
	// occurrences of variables cancel, with no more inverses and nodes, is
	// taken, not one that only factors the inverse out, as (exp(b)-1)·b⁻¹
	// would; in terms of at most 160 nodes, at most six sums, each with little
	// of the work that is left: where summands cancel it takes little, and
	// where they do not, under a mask by an order, the search for the zeros of
	// what comes out could take all of it. The domain is
	// read apart. So with a product of a power of a literal base and a sum
	// some of whose summands carry the power of the inverse base, whose
	// exponent is the same up to a literal, as 2^n·(n-(1/2)^n+1): these are
	// split off, where the powers cancel, and the others stay in the product,
	// 2^n·(n+1)-1, taken where it has fewer such powers and nodes.
	if(!options.expandPowers&&!options.expandScalarEmbeddings&&!budget.exhausted&&(inverses(a,result.output)||inversePowersIn(a,result.output))&&nodes(a,result.output)<=160){
		scope(exit) budget.exhausted=false;
		try{
			if(context) throw new Limit;
			auto embeddings=new Embeddings(a,d,budget);
			auto start=a.castTo(result.output,a.sort(root));
			if(a.sort(start)!=Sort.real_) throw new Limit;
			auto lifted=embeddings.expand(start,context),u=lifted.after;
			struct Candidate{ Term sum; Instance instance; Instance[] rest; }
			Candidate[] candidates;
			Term product(Operand[] factors){
				if(!factors.length) return a.real_(1);
				return factors.length==1&&factors[0].count==1?factors[0].term:a.region(Op.mul,Sort.real_,factors);
			}
			Operand[] factorsOf(Term t){ return a.view(t).op==Op.mul?a.multisetTerms(a.multiset(t,Op.mul)):[Operand(t,1)]; }
			// Whether a summand carries the power inverse to p.
			bool carries(Term t,Term p){
				foreach(g;factorsOf(t)) if(indexedPower(a,g.term)&&inversePowers(a,g.term,p)) return true;
				return false;
			}
			foreach(id;a.viewPostorder(u)){
				if(candidates.length>=6) break;
				auto t=a.at(id),n=a.view(t);
				if(n.op==Op.mul&&a.sort(t)==Sort.real_){
					auto factors=factorsOf(t);
					foreach(p;factors) if(indexedPower(a,p.term)) foreach(j,s;factors) if(a.view(s.term).op==Op.add&&s.count==1&&candidates.length<6){
						Operand[] kept,split; foreach(e;a.multisetTerms(a.multiset(s.term,Op.add))) if(carries(e.term,p.term)) split~=e; else kept~=e;
						if(!kept.length||!split.length) continue;
						auto others=product(factors[0..j]~factors[j+1..$]); Instance[] steps;
						Term sum(Operand[] es){ return es.length==1&&es[0].count==1?es[0].term:a.region(Op.add,Sort.real_,es); }
						foreach_reverse(k,e;split) steps~=instantiate(a,Law.real_distribute,[others,sum(kept~split[0..k]),sum([e])]);
						if(steps[0].before==t) candidates~=Candidate(t,steps[0],steps[1..$]);
					}
					continue;
				}
				if(n.op!=Op.add||a.sort(t)!=Sort.real_) continue;
				auto summands=a.multisetTerms(a.multiset(t,Op.add));
				foreach(k,e;summands){
					if(candidates.length>=6) break;
					auto f=a.view(e.term);
					Operand[] factors=f.op==Op.mul?a.multisetTerms(a.multiset(e.term,Op.mul)):[Operand(e.term,1)];
					foreach(j,g;factors){
						auto v=a.view(g.term); if(v.op!=Op.inv) continue;
						auto denominator=a.viewChild(g.term,0); if(a.isNumber(denominator)) continue;
						auto rest=factors.dup; if(rest[j].count>1) --rest[j].count; else rest=rest[0..j]~rest[j+1..$];
						auto others=summands.dup; if(others[k].count>1) --others[k].count; else others=others[0..k]~others[k+1..$];
						if(!others.length) continue;
						auto x=others.length==1&&others[0].count==1?others[0].term:a.region(Op.add,Sort.real_,others);
						auto instance=instantiate(a,Law.real_common_inverse,[x,product(rest),denominator]);
						if(instance.before!=t) continue;
						candidates~=Candidate(t,instance); break;
					}
				}
			}
			// The term with the sum read so wherever it occurs.
			Proof replaced(Term t,Term target,Proof inner,uint depth){
				if(t==target) return inner;
				auto n=a.view(t);
				if(depth>=128||!arithmetic(n)) return d.refl(t,context);
				bool inside; foreach(id;a.viewPostorder(t)) if(a.at(id)==target){ inside=true; break; }
				if(!inside) return d.refl(t,context);
				Proof[] children; bool any;
				foreach(i;0..n.arity){ auto p=replaced(a.viewChild(t,cast(uint)i),target,inner,depth+1); any=any||p.after!=p.before; children~=p; }
				return any?d.congr(t,children,context):d.refl(t,context);
			}
			foreach(c;candidates){
				enum size_t allowed=1<<14;
				auto remaining=budget.remaining,work=remaining<allowed?remaining:allowed; budget.remaining=work;
				try{
					auto step=replaced(u,c.sum,d.rule(c.instance,[],context),0);
					foreach(more;c.rest) step=d.trans(step,replaced(step.after,more.before,d.rule(more,[],context),0),context);
					bool powers_=c.instance.law==Law.real_distribute;
					auto normalized=engine.go(step.after,context);
					auto proof=d.trans(d.trans(lifted,step,context),normalized,context),output=normalized.after;
					while(numeric(a.sort(output))){
						auto narrowed=embeddings.narrow(output,context),lower=embeddings.source(narrowed.after);
						if(a.sort(lower)==a.sort(output)) break;
						auto q=engine.go(lower,context);
						auto down=d.trans(narrowed,embeddings.lift(q,a.sort(output),context),context);
						proof=d.trans(proof,embeddings.lift(down,a.sort(root),context),context);
						output=q.after;
					}
					if(!budget.exhausted&&inverses(a,output)<=inverses(a,result.output)&&nodes(a,output)<=nodes(a,result.output)&&
						(powers_?nodes(a,output)<nodes(a,result.output)&&indexedPowers(a,output)<indexedPowers(a,result.output):
						allSummands(a,output)<allSummands(a,result.output)&&occurrences(a,output)<occurrences(a,result.output))){
						result.certificate=d.trans(result.certificate,proof,context);
						result.output=output;
						budget.remaining=remaining-(work-budget.remaining);
						break;
					}
				}catch(Limit e){}
				budget.exhausted=false; budget.remaining=remaining;
			}
		}catch(Limit e){}
	}
	// The multiples of the inverse of one sum in several places of a term, as in
	// (s-(n+1)⁻¹)·(2·n+4)+(n+1)⁻¹·(-4·n²-6·n): with the products spread, each is
	// read as its quotient by that sum and the rest over it, so that these cancel
	// where they add up to a multiple of the sum, 2·s·n+4·s-4·n-4. Taken where it
	// has fewer nodes and fewer inverses or summands, in terms of at most 160
	// nodes and with little of the work that is left. The two sides of a test so
	// cancel too. One that it decides as it came, before its sides were taken to a
	// lesser sort, is decided also where the inverse stands once in it, as in the
	// equation n·a+a+1=(n+1)·(a+(n+1)⁻¹).
	foreach(whole;[false,true]) if(!options.expandPowers&&!options.expandScalarEmbeddings&&!budget.exhausted&&!context&&(!whole&&numeric(a.sort(root))||a.sort(root)==Sort.boolean&&a.view(result.output).op!=Op.boolLit)&&
		sharedInverse(a,result.output,whole)&&nodes(a,result.output)<=160){
		auto remaining=budget.remaining; enum size_t allowed=1<<15; auto work=remaining<allowed?remaining:allowed; budget.remaining=work;
		scope(exit){ budget.exhausted=false; budget.remaining=remaining-(work-budget.remaining); }
		try{
			auto s=a.sort(root),field_=s==Sort.complex?Sort.complex:Sort.real_; bool test=s==Sort.boolean;
			auto embeddings=new Embeddings(a,d,budget);
			auto x=test?result.output:a.castTo(result.output,s),start=whole?initial.after:test?x:a.castTo(x,field_);
			auto lifted=embeddings.expand(start,context);
			auto spread=new Engine(a,d,budget,options.maxRewrites,true,options.distributeLogic); spread.splitQuotients;
			auto wide=spread.go(lifted.after,context);
			auto normalized=engine.go(wide.after,context);
			auto step=d.trans(d.trans(lifted,wide,context),normalized,context),output=normalized.after;
			if(whole){
				if(!budget.exhausted&&a.view(output).op==Op.boolLit){ result.certificate=d.trans(initial,step,context); result.output=output; }
				continue;
			}
			while(!test&&numeric(a.sort(output))){
				auto narrowed=embeddings.narrow(output,context),lower=embeddings.source(narrowed.after);
				if(a.sort(lower)==a.sort(output)) break;
				auto q=engine.go(lower,context);
				auto down=d.trans(narrowed,embeddings.lift(q,a.sort(output),context),context);
				step=d.trans(step,embeddings.lift(down,field_,context),context);
				output=q.after;
			}
			if(!test&&!promotes(a.sort(output),s)) throw new Limit;
			auto y=test?output:a.castTo(output,s);
			if(!budget.exhausted&&step.after==(test?y:a.castTo(y,field_))&&nodes(a,y)<nodes(a,x)&&inverses(a,y)<=inverses(a,x)&&occurrences(a,y)<=occurrences(a,x)&&
				(inverses(a,y)<inverses(a,x)||allSummands(a,y)<allSummands(a,x))){
				result.certificate=d.trans(result.certificate,test||s==field_?step:d.unembed(step,x,y,context),context);
				result.output=output;
			}
		}catch(Limit e){}
	}
	// A test that the embedding of a sum keeps open, as a test that a sum
	// of fractions with one denominator is nonzero is, may be decided once
	// the embeddings are spread over the summands: that decision is taken.
	if(!options.expandScalarEmbeddings&&!budget.exhausted&&a.sort(result.output)==Sort.boolean&&
		a.view(result.output).op!=Op.boolLit&&embeddedSum(a,result.output)){
		scope(exit) budget.exhausted=false;
		try{
			// Spread over the summands of the test as it came, where the operands
			// that the narrowing took to lesser sorts are still in the sort whose
			// algebra reads them.
			auto embeddings=new Embeddings(a,d,budget);
			auto wide=embeddings.expand(initial.after,context);
			if(wide.after!=initial.after){
				auto normalized=engine.go(wide.after,context);
				if(!budget.exhausted&&a.view(normalized.after).op==Op.boolLit){
					result.certificate=d.trans(initial,d.trans(wide,normalized,context),context);
					result.output=normalized.after;
				}
			}
		}catch(Limit e){}
	}
	// Sums of naturals, integers or rationals inside of a term, as an exponent,
	// an index or the two sides of an equation are, two of whose summands are
	// still multiples of one term, in a result or in a test: n+1+n reads 2·n+1,
	// and x=n-x reads 2·x=n.
	if(!options.expandScalarEmbeddings&&!budget.exhausted){
		scope(exit) budget.exhausted=false;
		try{
			auto embeddings=new Embeddings(a,d,budget);
			Proof collected(Term t,uint depth,bool within){
				if(depth>=128) throw new Limit;
				auto n=a.view(t),s=a.sort(t);
				if(within&&likeSummands(a,t)){
					auto start=a.castTo(t,Sort.real_),wide=embeddings.expand(start,context),normalized=engine.go(wide.after,context);
					auto step=d.trans(wide,normalized,context),output=normalized.after;
					while(numeric(a.sort(output))){
						auto narrowed=embeddings.narrow(output,context),lower=embeddings.source(narrowed.after);
						if(a.sort(lower)==a.sort(output)) break;
						auto q=engine.go(lower,context);
						auto down=d.trans(narrowed,embeddings.lift(q,a.sort(output),context),context);
						step=d.trans(step,embeddings.lift(down,Sort.real_,context),context);
						output=q.after;
					}
					if(promotes(a.sort(output),s)){
						auto y=a.castTo(output,s);
						if(!budget.exhausted&&step.after==a.castTo(y,Sort.real_)&&allSummands(a,y)<allSummands(a,t)&&occurrences(a,y)<occurrences(a,t)) return d.unembed(step,t,y,context);
					}
				}
				Proof[] children; bool any;
				foreach(i;0..n.arity){ auto p=collected(a.viewChild(t,i),depth+1,within||s==Sort.boolean); any=any||p.after!=p.before; children~=p; }
				return any?d.congr(t,children,context):d.refl(t,context);
			}
			bool apart; foreach(id;a.viewPostorder(result.output)) if(likeSummands(a,a.at(id))) apart=true;
			if(apart){
				auto step=collected(result.output,0,options.compact);
				if(step.after!=step.before){
					auto normalized=engine.go(step.after,context); step=d.trans(step,normalized,context);
					if(!budget.exhausted&&allSummands(a,step.after)<allSummands(a,result.output)&&occurrences(a,step.after)<occurrences(a,result.output)){
						result.certificate=d.trans(result.certificate,embeddings.lift(step,a.sort(root),context),context);
						result.output=step.after;
					}
				}
			}
		}catch(Limit e){}
	}
	// A large power can be a useful intermediate in an exact cancellation
	// or comparison. Retry with the same work limits, taking the proof only
	// if the whole expression reduces to a small literal.
	if(!budget.exhausted && budget.deferredPower && !a.isNumber(result.output) &&
		a.view(result.output).op!=Op.boolLit && a.view(result.output).op!=Op.pow){
		scope(exit) budget.exhausted=false;
		try{
			budget.evaluatePowers=true;
			engine.restart();
			auto folded=engine.go(result.output,context);
			if(!budget.exhausted && (a.view(folded.after).op==Op.boolLit ||
				a.isNumber(folded.after) && a.number(folded.after).words <= Budget.compactPowerBits/32)){
				auto step=(new Embeddings(a,d,budget)).lift(folded,a.sort(root),context);
				result.certificate=d.trans(result.certificate,step,context);
				result.output=folded.after;
			}
		}catch(Limit e){}
	}
	result.exhausted=budget.exhausted;
	return result;
}

enum Equivalence{ agreeOnCommonDomain,unknown }
/// A shared normal form proves agreement where BOTH inputs are defined. It
/// does not prove equality of domains; different forms remain inconclusive.
Equivalence equivalent(Arena a,Term left,Term right,Options options=Options.init){
	return equivalent(a,left,right,[],options);
}
Equivalence equivalent(Arena a,Term left,Term right,Term[] facts,Options options=Options.init){
	enforce(a.sort(left)==a.sort(right),"equivalence requires equal types");
	return simplify(a,left,facts,options).output==simplify(a,right,facts,options).output
		?Equivalence.agreeOnCommonDomain:Equivalence.unknown;
}

unittest{
	auto session=Session.open();
	auto a=session.arena;
	auto x=a.variable(Sort.real_,0);
	auto one=a.real_(1),zero=a.real_(0);
	auto r=simplify(a,a.add(a.mul(x,one),zero),Options(DensityMode.preserve,true));
	assert(r.output==x&&r.traced&&!r.exhausted);
	auto bad=a.mul(zero,a.inv(zero));
	assert(simplify(a,bad).output==a.natural_(0)); // extends the empty original domain
	assert(simplify(a,a.mask(a.boolean(false),a.inv(zero))).output==a.natural_(0));
	auto d=a.puncture(a.lebesgue());
	assert(simplify(a,d).output==d);
	auto erased=simplify(a,d,Options(DensityMode.distributionOnly,true));
	assert(erased.output==a.forget(a.lebesgue()));
	assert(a.sort(erased.output)==Sort.measure);
	assert(equivalent(a,d,a.lebesgue())==Equivalence.unknown);
	assert(equivalent(a,d,a.lebesgue(),Options(DensityMode.distributionOnly))==Equivalence.agreeOnCommonDomain);
	auto limited=simplify(a,a.add(x,zero),Options(DensityMode.preserve,true,0));
	assert(limited.exhausted&&limited.output==a.add(x,zero));
	auto z=a.variable(Sort.complex,0);
	assert(simplify(a,a.conj(a.conj(z))).output==z);
	// Asked again, the same question has the same answer.
	auto positive=a.lt(zero,x),size=a.abs(x),options=Options(DensityMode.preserve,true);
	auto once=simplify(a,size,[positive],options);
	assert(once.output==x&&simplify(a,size,[positive],options).derivation is once.derivation);
	assert(simplify(a,size,options).output==size&&!simplify(a,size,[positive]).traced);
}

unittest{
	auto session=Session.open();
	auto a=session.arena;
	auto two=a.natural_(2);
	Term tower(uint n){
		auto inner=a.call(Builtin.powNN,[two,a.natural_(n)]);
		return a.call(Builtin.powNN,[two,inner]);
	}
	foreach(n;[20,1000]){
		auto r=simplify(a,tower(n),Options(DensityMode.preserve,true));
		assert(!r.exhausted && !a.isNumber(r.output));
		assert(simplify(a,r.output).output==r.output);
	}
	assert(simplify(a,tower(3)).output==a.natural_(256));
	assert(simplify(a,a.pow(a.natural_(1),1000)).output==a.natural_(1));
	auto ratio=a.div(a.pow(two,512),a.pow(two,513));
	assert(simplify(a,ratio).output==a.rational(1,2));
}

// An embedding of a sum, a product or a power of a lesser sort inside a term.
// The summands of a sum, through the embeddings of sums of lesser sorts.
private size_t summands(Arena a,Term t) @safe{
	auto n=a.view(t);
	if(Embeddings.conversion(n)) return summands(a,a.viewChild(t,0));
	if(n.op==Op.add||n.op==Op.builtin&&(n.value==Builtin.addN||n.value==Builtin.addZ||n.value==Builtin.addQ)){
		size_t k; foreach(i;0..n.arity) k+=summands(a,a.viewChild(t,i)); return k;
	}
	return 1;
}
// The factors of all the products inside a term.
private size_t allFactors(Arena a,Term t) @safe{
	size_t k;
	foreach(id;a.viewPostorder(t)){
		auto n=a.view(a.at(id));
		if(n.op==Op.mul||n.op==Op.builtin&&(n.value==Builtin.mulN||n.value==Builtin.mulZ||n.value==Builtin.mulQ)) k+=n.arity;
	}
	return k;
}
// The occurrences of variables in a term, as a tree.
private size_t occurrences(Arena a,Term t) @safe{
	size_t[uint] memo;
	size_t count(Term u){
		if(auto old=u.id in memo) return *old;
		auto n=a.view(u); size_t k=n.op==Op.variable?1:0;
		foreach(i;0..n.arity) k+=count(a.viewChild(u,i));
		memo[u.id]=k; return k;
	}
	return count(t);
}
// Whether the inverse of one sum stands in several places of a term, or in one.
private bool sharedInverse(Arena a,Term t,bool once) @safe{
	size_t[uint] uses; uses[t.id]=1; bool shared_;
	Term inner(Term v){ while(Embeddings.conversion(a.view(v))) v=a.viewChild(v,0); return v; }
	foreach_reverse(id;a.viewPostorder(t)){
		auto n=a.view(a.at(id)); auto k=uses.get(id,0);
		if((k>1||once&&k)&&(n.op==Op.inv||n.op==Op.builtin&&n.value==Builtin.invQ)){
			auto v=a.view(inner(a.viewChild(a.at(id),0))); if(v.op==Op.add||v.op==Op.builtin&&(v.value==Builtin.addN||v.value==Builtin.addZ||v.value==Builtin.addQ)) shared_=true;
		}
		foreach(i;0..n.arity){ auto c=a.viewChild(a.at(id),i).id,now=uses.get(c,0)+k; uses[c]=now<1024?now:1024; }
	}
	return shared_;
}
// The distinct nodes of a term.
private size_t nodes(Arena a,Term t) @safe{
	size_t k; foreach(id;a.viewPostorder(t)) ++k; return k;
}
// The powers inside a term.
private size_t powers(Arena a,Term t) @safe{
	size_t k;
	foreach(id;a.viewPostorder(t)){
		auto n=a.view(a.at(id));
		if(n.op==Op.pow||n.op==Op.builtin&&(n.value==Builtin.powNN||n.value==Builtin.powZN||
			n.value==Builtin.powQN||n.value==Builtin.powQZ)) ++k;
	}
	return k;
}
// The inverses inside a term.
private size_t inverses(Arena a,Term t) @safe{
	size_t k;
	foreach(id;a.viewPostorder(t)){
		auto n=a.view(a.at(id));
		if(n.op==Op.inv||n.op==Op.builtin&&n.value==Builtin.invQ) ++k;
	}
	return k;
}
// A product of integers or rationals with a sum among its factors, through
// embeddings, as a literal or -1 times a sum is.
private bool discreteSpread(Arena a,Term t,bool naturals=false) @safe{
	Term inner(Term v){ while(Embeddings.conversion(a.view(v))) v=a.viewChild(v,0); return v; }
	foreach(id;a.viewPostorder(t)){
		auto u=a.at(id),n=a.view(u);
		if(!(n.op==Op.builtin&&(n.value==Builtin.mulZ||n.value==Builtin.mulQ||naturals&&n.value==Builtin.mulN))) continue;
		foreach(i;0..n.arity){
			auto c=a.view(inner(a.viewChild(u,i)));
			if(c.op==Op.builtin&&(c.value==Builtin.addN||c.value==Builtin.addZ||c.value==Builtin.addQ)) return true;
		}
	}
	return false;
}
// A sum of integers or rationals with a sum among its operands, through
// embeddings, as a/10+(-a/10+1), whose like summands the algebra of its sort
// leaves apart.
private bool discreteNested(Arena a,Term t,bool naturals=false) @safe{
	Term inner(Term v){ while(Embeddings.conversion(a.view(v))) v=a.viewChild(v,0); return v; }
	foreach(id;a.viewPostorder(t)){
		auto u=a.at(id),n=a.view(u);
		if(!(n.op==Op.builtin&&(n.value==Builtin.addZ||n.value==Builtin.addQ||naturals&&n.value==Builtin.addN))) continue;
		foreach(i;0..n.arity){
			auto c=a.view(inner(a.viewChild(u,i)));
			if(c.op==Op.builtin&&(c.value==Builtin.addN||c.value==Builtin.addZ||c.value==Builtin.addQ)) return true;
		}
	}
	return false;
}
// A product of rationals with a literal among its factors, and another among
// those of the embedding of a product of a lesser sort.
private bool discreteLiterals(Arena a,Term t) @safe{
	bool product(Term v){ auto n=a.view(v); return n.op==Op.builtin&&(n.value==Builtin.mulN||n.value==Builtin.mulZ||n.value==Builtin.mulQ); }
	bool literal(Term v,bool embedded){
		while(Embeddings.conversion(a.view(v))){ v=a.viewChild(v,0); embedded=true; if(a.isNumber(v)) return false; }
		if(a.isNumber(v)) return embedded;
		return product(v)&&(literal(a.viewChild(v,0),embedded)||literal(a.viewChild(v,1),embedded));
	}
	foreach(id;a.viewPostorder(t)){
		auto u=a.at(id),n=a.view(u); if(n.op!=Op.builtin||n.value!=Builtin.mulQ) continue;
		foreach(i;0..2) if(a.isNumber(a.viewChild(u,i))&&literal(a.viewChild(u,1-i),false)) return true;
	}
	return false;
}
// A sum of naturals, integers or rationals two of whose summands are multiples
// of one term, through literal factors, the sums among its operands and
// embeddings.
private bool likeSummands(Arena a,Term t) @safe{
	bool add(Node n){ return n.op==Op.builtin&&(n.value==Builtin.addN||n.value==Builtin.addZ||n.value==Builtin.addQ); }
	bool mul(Node n){ return n.op==Op.builtin&&(n.value==Builtin.mulN||n.value==Builtin.mulZ||n.value==Builtin.mulQ); }
	if(!add(a.view(t))) return false;
	bool[uint] met; bool twice;
	void walk(Term u){
		while(Embeddings.conversion(a.view(u))) u=a.viewChild(u,0);
		if(twice||a.isNumber(u)) return;
		auto n=a.view(u);
		if(add(n)){ foreach(i;0..n.arity) walk(a.viewChild(u,i)); return; }
		if(mul(n)) foreach(i;0..2) if(a.isNumber(a.viewChild(u,i))) return walk(a.viewChild(u,1-i));
		if(u.id in met) twice=true;
		met[u.id]=true;
	}
	walk(t); return twice;
}
// The nodes of a term that are no embeddings.
private size_t bareNodes(Arena a,Term t) @safe{
	size_t k; foreach(id;a.viewPostorder(t)) if(!Embeddings.conversion(a.view(a.at(id)))) ++k; return k;
}
// The logarithms and roots of powers at exponents that are not literals, through
// the embeddings of these powers.
private size_t powersRead(Arena a,Term t) @safe{
	size_t k;
	foreach(id;a.viewPostorder(t)){
		auto n=a.view(a.at(id)); if(n.op!=Op.builtin||n.value!=Builtin.logR&&n.value!=Builtin.log2R&&n.value!=Builtin.log10R&&n.value!=Builtin.sqrtR&&n.value!=Builtin.cbrtR) continue;
		auto x=a.viewChild(a.at(id),0); while(Embeddings.conversion(a.view(x))) x=a.viewChild(x,0);
		auto p=a.view(x); if(p.op==Op.builtin&&(p.value==Builtin.powNN||p.value==Builtin.powZN||p.value==Builtin.powQN||p.value==Builtin.powRN)&&!a.isNumber(a.viewChild(x,1))) ++k;
	}
	return k;
}
// The summands of all the sums inside a term, each as often as it occurs.
private size_t allSummands(Arena a,Term t) @safe{
	size_t[uint] memo;
	size_t count(Term u){
		if(auto old=u.id in memo) return *old;
		auto n=a.view(u);
		size_t k;
		foreach(i;0..n.arity) k+=count(a.viewChild(u,i));
		if(n.op==Op.add||n.op==Op.builtin&&(n.value==Builtin.addN||n.value==Builtin.addZ||n.value==Builtin.addQ)) k+=n.arity;
		memo[u.id]=k; return k;
	}
	return count(t);
}
private bool embeddedSum(Arena a,Term t) @safe{
	foreach(id;a.viewPostorder(t)){
		auto n=a.view(a.at(id));
		if(!Embeddings.conversion(n)) continue;
		auto c=a.view(a.viewChild(a.at(id),0));
		if(c.op==Op.add||c.op==Op.mul||c.op==Op.pow||c.op==Op.builtin&&(c.value==Builtin.addN||c.value==Builtin.addZ||c.value==Builtin.addQ||
			c.value==Builtin.mulN||c.value==Builtin.mulZ||c.value==Builtin.mulQ||c.value==Builtin.powNN||c.value==Builtin.powZN||c.value==Builtin.powQN)) return true;
	}
	return false;
}

// The powers of literal bases at exponents that are not literals, each as
// often as it occurs, or of any base.
private size_t indexedPowers(Arena a,Term t,bool any=false) @safe{
	size_t[uint] memo;
	size_t count(Term u){
		if(auto old=u.id in memo) return *old;
		auto n=a.view(u);
		size_t k;
		foreach(i;0..n.arity) k+=count(a.viewChild(u,i));
		if(indexedPower(a,u,any)) ++k;
		memo[u.id]=k; return k;
	}
	return count(t);
}
private bool indexedPower(Arena a,Term u,bool any=false) @safe{
	auto n=a.view(u);
	if(n.op!=Op.builtin||n.value!=Builtin.powNN&&n.value!=Builtin.powZN&&n.value!=Builtin.powQN&&n.value!=Builtin.powRN&&n.value!=Builtin.powCN) return false;
	return (any||a.isNumber(a.viewChild(u,0)))&&!a.isNumber(a.viewChild(u,1));
}
// The exponent of such a power without the literal that it adds or subtracts, if any.
private Term stem(Arena a,Term e,out bool offset) @safe{
	auto v=a.view(e); if(v.op==Op.builtin&&v.value==Builtin.addN) foreach(i;0..2) if(a.isNumber(a.viewChild(e,i))){ offset=true; return a.viewChild(e,1-i); }
	if(truncated(a,e)){
		offset=true; auto n=a.viewChild(e,0),s=a.viewChild(e,1); if(a.isNumber(s)) return n; bool literal;
		return a.call(Builtin.subN,[n,stem(a,s,literal)]);
	}
	return e;
}
// Whether an exponent is a number less a literal, or its distance to another
// one less a literal.
private bool truncated(Arena a,Term e) @safe{
	auto v=a.view(e); if(v.op!=Op.builtin||v.value!=Builtin.subN) return false;
	auto s=a.viewChild(e,1); if(a.isNumber(s)) return true;
	auto w=a.view(s); if(w.op!=Op.builtin||w.value!=Builtin.addN) return false;
	foreach(i;0..2) if(a.isNumber(a.viewChild(s,i))) return true;
	return false;
}
// The size of a term without its embeddings.
private size_t unembedded(Arena a,Term t) @safe{
	size_t k; foreach(id;a.viewPostorder(t)) if(!Embeddings.conversion(a.view(a.at(id)))) ++k; return k;
}
// The distinct ones of these powers whose exponents add a literal.
private size_t offsets(Arena a,Term t) @safe{
	size_t k; foreach(id;a.viewPostorder(t)){ auto u=a.at(id); bool offset; if(indexedPower(a,u,true)) stem(a,a.viewChild(u,1),offset); if(offset) ++k; }
	return k;
}
// Two such powers of one base whose exponents differ by a literal, or a
// product of a literal other than one and -1 with a power of a literal base
// whose exponent adds one, or of a power whose exponent subtracts one with
// its base or a power of it, through embeddings.
private bool offsetPowers(Arena a,Term t) @safe{
	Term inner(Term v){ while(Embeddings.conversion(a.view(v))) v=a.viewChild(v,0); return v; }
	bool product(Node n){ return n.op==Op.mul||n.op==Op.builtin&&(n.value==Builtin.mulN||n.value==Builtin.mulZ||n.value==Builtin.mulQ); }
	Term[2][] seen;
	foreach(id;a.viewPostorder(t)){
		auto u=a.at(id); auto n=a.view(u); bool offset;
		if(indexedPower(a,u,true)){
			Term[2] parts=[inner(a.viewChild(u,0)),stem(a,a.viewChild(u,1),offset)];
			foreach(v;seen) if(v==parts) return true;
			seen~=parts;
		}
		if(!product(n)) continue;
		bool literal,power; uint fuel=32; Term[] bases,beside;
		void factors(Term f){
			f=inner(f); auto v=a.view(f); if(!fuel) return; --fuel;
			if(product(v)) foreach(i;0..v.arity) factors(a.viewChild(f,i));
			else if(a.isNumber(f)){ auto c=a.number(f); literal|=!c.one&&!(c*Number(-1)).one; }
			else if(indexedPower(a,f)&&!truncated(a,a.viewChild(f,1))){ bool adds; stem(a,a.viewChild(f,1),adds); power|=adds; }
			if(indexedPower(a,f,true)){ if(truncated(a,a.viewChild(f,1))) bases~=inner(a.viewChild(f,0)); }
			else beside~=v.op==Op.pow?inner(a.viewChild(f,0)):f;
		}
		factors(u); if(literal&&power) return true;
		foreach(x;bases) foreach(y;beside) if(x==y) return true;
	}
	return false;
}
// A product of powers of distinct literal bases at one exponent, or at such
// that differ by a literal, through embeddings.
private bool literalPowers(Arena a,Term t) @safe{
	Term inner(Term v){ while(Embeddings.conversion(a.view(v))) v=a.viewChild(v,0); return v; }
	bool product(Node n){ return n.op==Op.mul||n.op==Op.builtin&&(n.value==Builtin.mulN||n.value==Builtin.mulZ||n.value==Builtin.mulQ); }
	foreach(id;a.viewPostorder(t)){
		auto u=a.at(id); if(!product(a.view(u))) continue;
		Term[2][] seen; uint fuel=32; bool found;
		void factors(Term f){
			f=inner(f); if(!fuel||found) return; --fuel; auto v=a.view(f);
			if(product(v)){ foreach(i;0..v.arity) factors(a.viewChild(f,i)); return; }
			if(!indexedPower(a,f)) return; bool offset; Term[2] parts=[a.viewChild(f,0),stem(a,a.viewChild(f,1),offset)];
			foreach(s;seen) if(s[1]==parts[1]&&s[0]!=parts[0]) found=true;
			seen~=parts;
		}
		factors(u); if(found) return true;
	}
	return false;
}
// Two such powers of inverse bases whose exponents differ by a literal.
private bool inversePowers(Arena a,Term p,Term q) @safe{
	Term stem(Term e){
		auto v=a.view(e); if(v.op!=Op.builtin||v.value!=Builtin.addN||v.arity!=2) return e;
		foreach(i;0..2) if(a.isNumber(a.viewChild(e,i))) return a.viewChild(e,1-i);
		return e;
	}
	auto x=a.number(a.viewChild(p,0)),y=a.number(a.viewChild(q,0));
	return x.im.zero&&y.im.zero&&(x.re*y.re).one&&stem(a.viewChild(p,1))==stem(a.viewChild(q,1));
}
private bool inversePowersIn(Arena a,Term t) @safe{
	Term[] seen;
	foreach(id;a.viewPostorder(t)){
		auto u=a.at(id); if(!indexedPower(a,u)) continue;
		foreach(v;seen) if(inversePowers(a,u,v)) return true;
		seen~=u;
	}
	return false;
}
// A product with an inverse and a sum among its factors, through embeddings,
// and no measure inside.
private bool inverseProduct(Arena a,Term u) @safe{
	Term inner(Term v){ while(Embeddings.conversion(a.view(v))) v=a.viewChild(v,0); return v; }
	auto n=a.view(u);
	if(n.op!=Op.mul&&!(n.op==Op.builtin&&n.value==Builtin.mulQ)) return false;
	bool inverse,sum;
	foreach(i;0..n.arity){
		auto c=a.view(inner(a.viewChild(u,i)));
		if(c.op==Op.inv||c.op==Op.builtin&&c.value==Builtin.invQ) inverse=true;
		if(c.op==Op.add||c.op==Op.builtin&&(c.value==Builtin.addN||c.value==Builtin.addZ||c.value==Builtin.addQ)) sum=true;
	}
	if(!inverse||!sum) return false;
	foreach(id;a.viewPostorder(u)){
		auto o=a.view(a.at(id)).op;
		if(o==Op.lebesgue||o==Op.puncture||o==Op.densityAt||o==Op.forget) return false;
	}
	return true;
}
private bool inverseBesideSum(Arena a,Term t) @safe{
	foreach(id;a.viewPostorder(t)) if(inverseProduct(a,a.at(id))) return true;
	return false;
}
// The scalar operations that a product read alone may sit under.
private bool arithmetic(Node n) @safe{
	if(n.op==Op.add||n.op==Op.mul||n.op==Op.inv||n.op==Op.mask||n.op==Op.pow||n.op==Op.abs||n.op==Op.conj) return true;
	if(n.op!=Op.builtin) return false;
	if(Embeddings.conversion(n)) return true;
	switch(cast(Builtin)n.value){
		case Builtin.addN,Builtin.addZ,Builtin.addQ,Builtin.mulN,Builtin.mulZ,Builtin.mulQ,Builtin.invQ,
			Builtin.powNN,Builtin.powZN,Builtin.powQN,Builtin.powRN,Builtin.powCN,Builtin.powQZ,Builtin.powRZ,Builtin.powCZ:return true;
		default:return false;
	}
}
// Two powers of distinct literal bases at one exponent that is not a literal.
private bool mergingPowers(Arena a,Term t) @safe{
	uint[uint] base;
	foreach(id;a.viewPostorder(t)){
		auto u=a.at(id);
		if(!indexedPower(a,u)) continue;
		auto b=a.viewChild(u,0).id,e=a.viewChild(u,1).id;
		if(auto old=e in base){ if(*old!=b) return true; }
		else base[e]=b;
	}
	return false;
}
// A sum containing both a power and a product with an additive
// factor may cancel after distribution, e.g. x·(a·x+b)-a·x².
// A two-term difference like (x+h)²-x² can also lose a leading
// power. Keep longer polynomials factored unless the product test
// below already gives a reason to distribute.
private bool polynomialCancellation(Arena a,Term t) @safe{
	bool additive(Term x){
		auto n=a.view(x);
		while(Embeddings.conversion(n)){ x=a.viewChild(x,0); n=a.view(x); }
		return n.op==Op.add||n.op==Op.builtin&&(n.value==Builtin.addN||n.value==Builtin.addZ||n.value==Builtin.addQ);
	}
	if(!additive(t)) return false;
	auto count=powers(a,t);
	if(!count) return false;
	foreach(id;a.viewPostorder(t)){
		auto u=a.at(id),n=a.view(u);
		if(count>1&&n.op==Op.pow&&n.value>=2&&n.value<=4&&
			additive(a.viewChild(u,0))&&summands(a,t)==2) return true;
		if(n.op==Op.mul||n.op==Op.builtin&&(n.value==Builtin.mulN||n.value==Builtin.mulZ||n.value==Builtin.mulQ))
			foreach(i;0..n.arity) if(additive(a.viewChild(u,i))) return true;
	}
	return false;
}

private size_t exponentials(Arena a,Term t) @safe{
	size_t k;
	foreach(id;a.viewPostorder(t)){
		auto v=a.view(a.at(id));
		if(v.op==Op.builtin&&(v.value==Builtin.expR||v.value==Builtin.expC)) ++k;
	}
	return k;
}

// Look for (s·u + s·v + …)·s⁻¹ before requesting distribution.
// The exp rules also represent an inverse as exp(-t).
// This is only a search hint. The usual field and domain proofs still
// apply, and we keep only smaller results.
private bool commonDenominator(Arena a,Term t) @safe{
	if(a.view(t).op!=Op.mul) return false;
	uint fuel=512;
	Term[] sums; uint[] denominators;
	bool exponential(Term u){
		auto n=a.view(u);
		return n.op==Op.builtin&&(n.value==Builtin.expR||n.value==Builtin.expC);
	}
	void factors(Term u,uint depth){
		if(!fuel||depth>64) return;
		--fuel;
		auto v=a.view(u);
		if(v.op==Op.mul){
			foreach(i;0..v.arity) factors(a.viewChild(u,i),depth+1);
		}else if(v.op==Op.add) sums~=u;
		else if(v.op==Op.inv) denominators~=v.a;
		else if(exponential(u)) denominators~=uint.max;
	}
	factors(t,0);
	bool divisible(Term u,uint by,uint depth){
		if(!fuel||depth>64) return false;
		--fuel;
		if(u.id==by||by==uint.max&&exponential(u)) return true;
		auto n=a.view(u);
		if(n.op!=Op.mul&&n.op!=Op.add) return false;
		bool all=n.op==Op.add;
		foreach(i;0..n.arity)
			if(divisible(a.viewChild(u,i),by,depth+1)!=all) return !all;
		return all;
	}
	foreach(sum;sums) foreach(den;denominators)
		if(divisible(sum,den,0)) return true;
	return false;
}
