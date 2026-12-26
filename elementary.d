module qsym.elementary;
import qsym.ir;
import qsym.budget;
import qsym.generated.rules;
@safe:

// Propose exact roots and period reductions; Engine checks each generated law's premises.
package final class Elementary{
	private Arena a;
	private Budget budget;
	this(Arena a,Budget budget){ this.a=a; this.budget=budget; }
	private BigInt power(BigInt x,uint n,BigInt limit){
		auto result=BigInt(1);
		while(n){
			budget.spend(1+x.uintLength+result.uintLength);
			if(n&1){ result*=x; if(result>limit) return limit+1; }
			n>>=1;
			if(n){ x*=x; if(x>limit) x=limit+1; }
		}
		return result;
	}
	private bool root(BigInt x,uint n,out BigInt result){
		if(x<0||!n) return false;
		if(x.uintLength>budget.maxWords) throw new Limit;
		if(x<=1){ result=x; return true; }
		auto bits=x.uintLength*32;
		auto lo=BigInt(0),hi=BigInt(1)<<((bits+n-1)/n);
		while(hi-lo>1){
			auto mid=(lo+hi)/2,p=power(mid,n,x);
			if(p==x){ result=mid; return true; }
			if(p<x) lo=mid; else hi=mid;
		}
		// For nonnegative x the floor is also available when the root is inexact.
		result=lo; return false;
	}
	bool root(Rational x,uint n,out Rational result){
		BigInt numerator,denominator;
		if(!root(x.numerator,n,numerator)||!root(x.denominator,n,denominator)) return false;
		result=Rational(numerator,denominator); return true;
	}
	private void extract(BigInt x,uint degree,out BigInt factor,out BigInt remainder){
		factor=BigInt(1); remainder=BigInt(1);
		auto limit=x; BigInt r;
		if(root(x,degree,r)){ factor=r; return; }
		// A fixed search bound avoids factoring large irreducible inputs.
		// Test perfect-power cofactors after each successful small division.
		for(uint p=2;p<=1024&&BigInt(p)*p<=x;p=p==2?3:p+2){
			budget.spend(1+x.uintLength);
			uint count;
			while(x%p==0){ budget.spend(1+x.uintLength); x/=p; ++count; }
			if(!count) continue;
			factor*=power(BigInt(p),count/degree,limit);
			remainder*=power(BigInt(p),count%degree,limit);
			if(root(x,degree,r)){ factor*=r; x=BigInt(1); break; }
		}
		remainder*=x;
	}
	package bool extract(Rational x,uint degree,out Rational scale,out Rational radicand){
		if(x<=Rational(0)||degree<2) return false;
		BigInt nf,nr,df,dr;
		extract(x.numerator,degree,nf,nr); extract(x.denominator,degree,df,dr);
		scale=Rational(nf,df*dr);
		auto d=Number(Rational(dr,BigInt(1))),r=Number(Rational(nr,BigInt(1)));
		foreach(i;1..degree) r=budget.calc!"*"(r,d);
		radicand=r.re;
		return scale!=Rational(1);
	}
	private bool pi(Term t){ auto n=a.view(t); return n.op==Op.builtin&&n.value==Builtin.pi; }
	// Closed rational affine forms in π or 1/π. A proposal uses rational
	// endpoints only; the ordinary rule path proves each bound and identity.
	private struct PiLine{ Term base; Number slope,offset; }
	private bool splitLiteral(ref Term t,Op op,out Number literal){
		auto n=a.view(t); if(n.op!=op) return false;
		auto left=a.at(n.a),right=a.at(n.b);
		if(a.isNumber(left)){ literal=a.number(left); t=right; return true; }
		if(a.isNumber(right)){ literal=a.number(right); t=left; return true; }
		return false;
	}
	private bool piLine(Term t,out PiLine line){
		if(a.sort(t)!=Sort.real_) return false;
		if(a.isNumber(t)){ line.offset=a.number(t); return true; }
		splitLiteral(t,Op.add,line.offset);
		if(!splitLiteral(t,Op.mul,line.slope)) line.slope=Number(1);
		auto n=a.view(t);
		if(!pi(t)&&!(n.op==Op.inv&&pi(a.at(n.a)))) return false;
		line.base=t; return true;
	}
	private void piBounds(Term base,out Number lower,out Number upper){
		auto lo=Rational(BigInt(3141592),BigInt(1000000)),hi=Rational(BigInt(3141593),BigInt(1000000));
		if(pi(base)){ lower=Number(lo); upper=Number(hi); }
		else{ lower=Number(hi.inverse); upper=Number(lo.inverse); }
	}
	private Number evaluate(PiLine line,Number t){
		return budget.calc!"+"(budget.calc!"*"(line.slope,t),line.offset);
	}
	bool piComparison(Node n,out Instance result){
		auto x=a.at(n.a),y=a.at(n.b); PiLine left,right;
		if(!piLine(x,left)||!piLine(y,right)) return false;
		auto base=left.base==Term.init?right.base:left.base;
		if(base==Term.init||(right.base!=Term.init&&right.base!=base)) return false;
		auto diff=PiLine(base,budget.calc!"-"(right.slope,left.slope),budget.calc!"-"(right.offset,left.offset));
		// The sign of a pure π multiple just uses positivity. Enclosing
		// it numerically during a sign proof adds no information.
		if(diff.offset.zero||diff.slope.zero) return false;
		Number lo,hi; piBounds(base,lo,hi);
		auto first=evaluate(diff,lo).re.numerator,second=evaluate(diff,hi).re.numerator;
		if(first<0&&second>0||first>0&&second<0) return false;
		result=instantiate(a,n.op==Op.lt?Law.real_enclosed_affine_lt:Law.real_enclosed_affine_le,
			[x,y,a.real_(diff.slope.re),a.real_(diff.offset.re),base,a.real_(lo.re),a.real_(hi.re)]);
		return true;
	}
	private BigInt roundInteger(Rational q,bool ceiling){
		budget.spend(q.words);
		auto m=q.numerator/q.denominator,r=q.numerator%q.denominator;
		if(ceiling&&r>0) ++m;
		if(!ceiling&&r<0) --m;
		return m;
	}
	// Round a rational affine function of a square root. After clearing the
	// offset denominator, the remaining irrational part has magnitude √v.
	// Its adjacent integers suffice even when the final bin edge is exact.
	private bool roundSquareRoot(Term x,bool ceiling,out BigInt result){
		Number offset,slope;
		splitLiteral(x,Op.add,offset);
		if(!splitLiteral(x,Op.mul,slope)) slope=Number(1);
		auto n=a.view(x);
		if(n.op!=Op.builtin||n.value!=Builtin.sqrtR||!a.isNumber(a.at(n.a))) return false;
		auto radicand=a.number(a.at(n.a));
		if(radicand.re<Rational(0)) return false;
		auto denominator=offset.re.denominator;
		auto scaled=budget.calc!"*"(slope,Number(Rational(denominator,BigInt(1))));
		auto v=budget.calc!"*"(radicand,budget.calc!"*"(scaled,scaled)).re;
		BigInt magnitude;
		bool perfect=root(roundInteger(v,false),2,magnitude)&&v.integral;
		bool negative=slope.re<Rational(0);
		if(!perfect&&ceiling!=negative) ++magnitude;
		auto numerator=offset.re.numerator+(negative?-magnitude:magnitude);
		result=roundInteger(Rational(numerator,denominator),ceiling);
		return true;
	}
	// Propose a natural quotient after a coefficient has been collected
	// in either scalar field. The law checks the original expression
	// times the denominator, as well as the domain of the replacement.
	private bool quotient(Term x,out Instance result){
		Term uncast(Term v){
			for(;;){
				auto u=a.view(v);
				if(u.op!=Op.builtin || !(u.value==Builtin.castQR || u.value==Builtin.castZQ || u.value==Builtin.castNZ)) return v;
				v=a.at(u.a);
			}
		}
		auto y=uncast(x),u=a.view(y);
		if(u.op!=Op.mul&&!(u.op==Op.builtin&&u.value==Builtin.mulQ)) return false;
		auto c=uncast(a.at(u.a)),z=uncast(a.at(u.b));
		bool inverse(Term t){
			auto v=a.view(t);
			return v.op==Op.inv || (v.op==Op.builtin && v.value==Builtin.invQ);
		}
		if(inverse(z)||(!inverse(c)&&a.isNumber(z))){ auto v=c;c=z;z=v; }
		if(a.sort(z)!=Sort.natural) return false;
		if(inverse(c)){
			auto d=uncast(a.at(a.view(c).a));
			if(a.sort(d)!=Sort.natural) return false;
			result=instantiate(a,Law.natural_floor_ratio,[x,z,d]);
			return true;
		}
		if(!a.isNumber(c)) return false;
		auto q=a.number(c).re;
		if(q<=Rational(0)||q.integral) return false;
		budget.spend(q.words);
		Term lit(BigInt n){return a.number(Number(Rational(n,BigInt(1))),Sort.natural);}
		auto n=q.numerator==1?z:a.mul(lit(q.numerator),z);
		result=instantiate(a,Law.natural_floor_ratio,[x,n,lit(q.denominator)]);
		return true;
	}
	private bool rounding(Builtin f,Term x,out Instance result){
		if(f==Builtin.floorN&&quotient(x,result)) return true;
		bool ceiling=f==Builtin.ceilR;
		BigInt m;
		if(a.isNumber(x)) m=roundInteger(a.number(x).re,ceiling);
		else if(!roundSquareRoot(x,ceiling,m)){
			PiLine line; if(!piLine(x,line)||line.base==Term.init) return false;
			Number lo,hi; piBounds(line.base,lo,hi);
			auto lower=evaluate(line,lo).re,upper=evaluate(line,hi).re;
			if(upper<lower){ auto tmp=lower; lower=upper; upper=tmp; }
			if(f==Builtin.floorN&&upper<=Rational(0)){
				result=instantiate(a,Law.natural_floor_nonpositive,[x]); return true;
			}
			// The actual value lies strictly inside. Equality with the outside
			// edge of the proposed rounding bin is therefore sufficient.
			m=roundInteger(ceiling?upper:lower,ceiling);
			if(ceiling?lower<Rational(m-1,BigInt(1)):upper>Rational(m+1,BigInt(1))) return false;
		}
		if(f==Builtin.floorN&&m<0){ result=instantiate(a,Law.natural_floor_nonpositive,[x]); return true; }
		auto law=f==Builtin.floorN?Law.natural_floor_exact:ceiling?Law.real_ceil_exact:Law.real_floor_exact;
		result=instantiate(a,law,[x,a.number(Number(Rational(m,BigInt(1))),f==Builtin.floorN?Sort.natural:Sort.integer)]);
		return true;
	}
	private bool cartesian(Term t){
		foreach(id;a.postorder(t)){
			budget.spend(); auto u=a.at(id),n=a.view(u);
			if(n.sort!=Sort.complex||a.isNumber(u)) continue;
			switch(n.op){
				case Op.add,Op.mul,Op.inv,Op.pow,Op.conj:break;
				case Op.builtin:if(n.value==Builtin.castRC) break; goto default;
				default:return false;
			}
		}
		return true;
	}
	private Term integerFactor(Term t){
		auto n=a.view(t);
		if(n.op==Op.pow){ auto base=integerFactor(a.at(n.a)); return base==Term.init?base:a.pow(base,cast(uint)n.value); }
		if(n.op==Op.builtin&&n.value==Builtin.castRC) return integerFactor(a.at(n.a));
		if(n.op!=Op.builtin||n.value!=Builtin.castQR) return Term.init;
		auto q=a.view(a.at(n.a));
		return q.op==Op.builtin&&q.value==Builtin.castZQ?a.at(q.a):Term.init;
	}
	private bool periodTerm(Term t,bool imaginary,out Rational scale,out Term index){
		auto factors=a.multisetTerms(a.multiset(t,Op.mul));
		auto coefficient=Number(1); bool foundPi;
		foreach(e;factors){
			budget.spend(); auto u=e.term,n=a.view(u);
			if(a.isNumber(u)){
				foreach(i;0..e.count) coefficient=budget.calc!"*"(coefficient,a.number(u));
				continue;
			}
			if(n.op==Op.builtin&&n.value==Builtin.castRC) u=a.at(n.a);
			if(pi(u)&&e.count==1&&!foundPi){ foundPi=true; continue; }
			auto factor=integerFactor(e.term);
			if(factor==Term.init) return false;
			if(e.count!=1) factor=a.pow(factor,e.count);
			index=index==Term.init?factor:a.mul(index,factor);
		}
		if(!foundPi||!(imaginary?coefficient.re.zero:coefficient.im.zero)) return false;
		scale=imaginary?coefficient.im:coefficient.re;
		return true;
	}
	private Rational angle(Term t,out bool exact,bool imaginary=false){
		exact=true; Term[] pending=[t]; Rational result;
		while(pending.length){
			budget.spend(); auto u=pending[$-1]; --pending.length; auto n=a.view(u);
			if(n.op==Op.add){ pending~=[a.at(n.a),a.at(n.b)]; continue; }
			Rational scale; Term index;
			if(periodTerm(u,imaginary,scale,index)&&index==Term.init) result=result+scale;
			else exact=false;
		}
		return result;
	}
	private bool symbolicPeriod(Term t,uint period,out Term result,bool imaginary=false){
		Term[] pending=[t];
		while(pending.length){
			budget.spend(); auto u=pending[$-1]; --pending.length; auto n=a.view(u);
			if(n.op==Op.add){ pending~=[a.at(n.a),a.at(n.b)]; continue; }
			Rational scale; Term index;
			if(!periodTerm(u,imaginary,scale,index)||index==Term.init) continue;
			scale=budget.calc!"/"(Number(scale),Number(period)).re;
			if(!scale.integral||scale==Rational(0)) continue;
			result=scale==Rational(1)?index:a.mul(a.number(Number(scale),Sort.integer),index); return true;
		}
		return false;
	}
	bool propose(Term t,out Instance result){
		auto n=a.view(t);
		if(n.op!=Op.builtin) return false;
		auto f=cast(Builtin)n.value;
		if(f==Builtin.ltN||f==Builtin.ltZ){
			foreach(right;[false,true]){
				auto x=a.at(right?n.b:n.a),bound=a.at(right?n.a:n.b);
				if(!a.isNumber(bound)||a.isNumber(x)) continue;
				auto v=budget.calc!"+"(a.number(bound),Number(right?1:-1));
				if(f==Builtin.ltN&&v.re<Rational(0)) continue;
				auto law=f==Builtin.ltN?(right?Law.natural_literal_lt_left:Law.natural_literal_lt_right):
					(right?Law.integer_literal_lt_left:Law.integer_literal_lt_right);
				result=instantiate(a,law,[x,bound,a.number(v,a.sort(x))]); return true;
			}
		}
		// Tighten a rational literal bound on an integer without introducing a
		// floor/ceiling expression that the comparison rules would expand again.
		if(f==Builtin.ltQ||f==Builtin.leQ){
			foreach(right;[false,true]){
				auto integral=a.at(right?n.b:n.a),bound=a.at(right?n.a:n.b),v=a.view(integral);
				if(v.op!=Op.builtin||v.value!=Builtin.castZQ||!a.isNumber(bound)) continue;
				auto m=roundInteger(a.number(bound).re,(f==Builtin.ltQ)!=right);
				auto law=right?(f==Builtin.ltQ?Law.integer_rational_bound_lt_right:Law.integer_rational_bound_le_right)
					:(f==Builtin.ltQ?Law.integer_rational_bound_lt:Law.integer_rational_bound_le);
				result=instantiate(a,law,[a.at(v.a),bound,a.number(Number(Rational(m,BigInt(1))),Sort.integer)]);
				return true;
			}
		}
		if(f==Builtin.minR||f==Builtin.maxR){
			foreach(op;[Op.add,Op.mul]){
				auto left=a.multisetTerms(a.multiset(a.at(n.a),op)),right=a.multisetTerms(a.multiset(a.at(n.b),op));
				foreach(i,u;left){
					budget.spend(); if(!a.isNumber(u.term)) continue;
					foreach(j,v;right){
						budget.spend(); if(u.term!=v.term) continue;
						auto value=a.number(u.term).re;
						if(op==Op.mul&&value==Rational(0)) continue;
						--left[i].count; --right[j].count;
						auto law=op==Op.add?(f==Builtin.minR?Law.real_min_translate:Law.real_max_translate)
							:value<Rational(0)?(f==Builtin.minR?Law.real_min_negative_scale:Law.real_max_negative_scale)
							:(f==Builtin.minR?Law.real_min_positive_scale:Law.real_max_positive_scale);
						result=instantiate(a,law,[a.region(op,Sort.real_,left),a.region(op,Sort.real_,right),u.term]);
						return true;
					}
				}
			}
		}
		if(f==Builtin.absC&&cartesian(a.at(n.a))){
			result=instantiate(a,Law.complex_norm_components,[a.at(n.a)]); return true;
		}
		if(f==Builtin.floorR||f==Builtin.ceilR||f==Builtin.floorN){
			auto x=a.at(n.a);
			if(a.view(x).op==Op.add){
				auto operands=a.multisetTerms(a.multiset(x,Op.add));
				foreach(i,e;operands){
					budget.spend(); if(!a.isNumber(e.term)) continue;
					auto value=a.number(e.term); if(!value.re.integral||value.zero||f==Builtin.floorN&&value.re<Rational(0)) continue;
					--operands[i].count;
					result=instantiate(a,f==Builtin.floorR?Law.real_floor_shift_literal:f==Builtin.ceilR?Law.real_ceil_shift_literal:Law.natural_floor_shift_literal,
						[a.region(Op.add,Sort.real_,operands),e.term,a.number(value,f==Builtin.floorN?Sort.natural:Sort.integer)]); return true;
				}
			}
		}
		if(f==Builtin.logR&&a.isNumber(a.at(n.a))){
			auto q=a.number(a.at(n.a)).re;
			if(q>Rational(0)&&!q.integral){
				result=instantiate(a,Law.real_log_rational,[a.at(n.a),
					a.real_(Rational(q.numerator,BigInt(1))),a.real_(Rational(q.denominator,BigInt(1)))]); return true;
			}
			if(q>Rational(1)){
				// Perfect powers suffice; factoring the integer is unnecessary.
				// Repeated extraction also handles composite exponents.
				auto words=q.numerator.uintLength;
				if(words>budget.maxWords) throw new Limit;
				auto bits=(words-1)*32,high=q.numerator.getDigit!uint(words-1); BigInt base;
				while(high){ ++bits; high>>=1; }
				foreach(degree;2..bits){
					budget.spend();
					if(root(q.numerator,cast(uint)degree,base)){
						result=instantiate(a,Law.real_log_exact_power,[a.at(n.a),
							a.real_(Rational(base,BigInt(1))),a.real_(degree-2)]); return true;
					}
				}
			}
		}
		if(f==Builtin.floorN||f==Builtin.floorR||f==Builtin.ceilR) return rounding(f,a.at(n.a),result);
		if((f==Builtin.log2R||f==Builtin.log10R)&&a.isNumber(a.at(n.a))){
			auto q=a.number(a.at(n.a)).re; if(q<=Rational(0)) return false;
			long exponent; auto base=f==Builtin.log2R?2:10;
			foreach(i,v;[q.numerator,q.denominator]){
				while(v!=1){
					budget.spend(1+v.uintLength);
					if(v%base!=0) return false;
					v/=base; exponent+=i?-1:1;
				}
			}
			result=instantiate(a,f==Builtin.log2R?Law.real_log2_exact:Law.real_log10_exact,[a.at(n.a),a.real_(exponent)]); return true;
		}
		// At a rational above one that is not whole, one step down at a time
		// to an offset below one: Γ(5/2) is 3/2·Γ(3/2), and that 3/4·Γ(1/2).
		if(f==Builtin.gammaR&&a.isNumber(a.at(n.a))){
			auto q=a.number(a.at(n.a));
			if(q.im.zero&&!q.re.integral&&q.re>Rational(1)&&q.re<=Rational(cast(long)budget.maxTerms)){
				result=instantiate(a,Law.real_gamma_step,[a.at(n.a),a.real_(q.re-Rational(1))]); return true;
			}
		}
		if((f==Builtin.gammaR||f==Builtin.gammaC)&&a.isNumber(a.at(n.a))){
			auto q=a.number(a.at(n.a));
			if(!q.im.zero||!q.re.integral||q.re<Rational(2)||q.re>Rational(cast(long)budget.maxTerms)) return false;
			result=instantiate(a,f==Builtin.gammaR?Law.real_gamma_next:Law.complex_gamma_next,[a.at(n.a),a.real_(q.re.integer-2)]); return true;
		}
		if((f==Builtin.powQZ||f==Builtin.powRZ||f==Builtin.powCZ||f==Builtin.powerC)&&a.isNumber(a.at(n.b))){
			auto q=a.number(a.at(n.b));
			if(!q.im.zero||!q.re.integral||q.re>=Rational(0)||q.re<Rational(-cast(long)uint.max)) return false;
			auto law=f==Builtin.powQZ?Law.rational_indexed_negative_power:f==Builtin.powRZ?Law.real_indexed_negative_power:
				f==Builtin.powCZ?Law.complex_indexed_negative_power:Law.complex_general_negative_power;
			result=instantiate(a,law,[a.at(n.a),a.at(n.b),a.real_(-q.re.integer-1)]); return true;
		}
		if(f==Builtin.sqrtC&&a.isNumber(a.at(n.a))){
			auto z=a.number(a.at(n.a)); Rational magnitude,re,im;
			auto norm=budget.calc!"+"(budget.calc!"*"(Number(z.re),Number(z.re)),budget.calc!"*"(Number(z.im),Number(z.im)));
			if(!root(norm.re,2,magnitude)) return false;
			auto rr=budget.calc!"/"(budget.calc!"+"(Number(magnitude),Number(z.re)),Number(2));
			auto ii=budget.calc!"/"(budget.calc!"-"(Number(magnitude),Number(z.re)),Number(2));
			if(!root(rr.re,2,re)||!root(ii.re,2,im)) return false;
			if(z.im<Rational(0)) im=-im;
			result=re.zero?instantiate(a,Law.complex_sqrt_imaginary,[a.at(n.a),a.real_(im)]):
				instantiate(a,Law.complex_sqrt_exact,[a.at(n.a),a.complex(re,im)]); return true;
		}
		if(f==Builtin.sqrtR&&a.isNumber(a.at(n.a))){
			auto x=a.number(a.at(n.a)).re; Rational value;
			if(root(x,2,value)){
				result=instantiate(a,Law.real_sqrt_exact,[a.at(n.a),a.real_(value)]); return true;
			}
			Rational scale,radicand;
			if(!extract(x,2,scale,radicand)) return false;
			result=instantiate(a,Law.real_sqrt_scale,[a.at(n.a),a.real_(scale),a.real_(radicand)]); return true;
		}
		// A number in a product under a root leaves its square factor:
		// `sqrt(12·x)` is `2·sqrt(3·x)` wherever it is defined, as `12·x` and
		// `3·x` have one sign.
		if(f==Builtin.sqrtR&&a.view(a.at(n.a)).op==Op.mul){
			auto operands=a.multisetTerms(a.multiset(a.at(n.a),Op.mul));
			foreach(i,e;operands){
				budget.spend(); if(e.count!=1||!a.isNumber(e.term)) continue;
				auto q=a.number(e.term); if(!q.im.zero||q.re.zero) continue;
				bool negative=q.re<Rational(0); Rational scale,radicand;
				if(!extract(negative?-q.re:q.re,2,scale,radicand)) continue;
				--operands[i].count;
				result=instantiate(a,Law.real_sqrt_factor,[e.term,a.region(Op.mul,Sort.real_,operands),a.real_(scale),a.real_(negative?-radicand:radicand)]);
				return true;
			}
		}
		if(f==Builtin.powerR&&a.isNumber(a.at(n.a))&&a.isNumber(a.at(n.b))){
			auto exponent=a.number(a.at(n.b)).re;
			if(exponent.numerator<0||exponent.numerator>uint.max||exponent.denominator>64) return false;
			auto degree=cast(uint)exponent.denominator.toLong();
			auto x=a.number(a.at(n.a)).re; Rational value;
			if(root(x,degree,value)){
				result=instantiate(a,Law.real_power_exact,[a.at(n.a),a.real_(value),a.at(n.b),
					a.real_(exponent.numerator.toLong()),a.real_(degree-1)]); return true;
			}
			Rational scale,radicand;
			if(!extract(x,degree,scale,radicand)) return false;
			result=instantiate(a,Law.real_power_scale,[a.at(n.a),a.real_(scale),a.real_(radicand),a.at(n.b),
				a.real_(exponent.numerator.toLong()),a.real_(degree-2)]); return true;
		}
		if(f==Builtin.sinR||f==Builtin.cosR||f==Builtin.tanR||f==Builtin.cisR){
			auto inner=a.view(a.at(n.a));
			if(inner.op==Op.builtin&&inner.value==Builtin.argC){
				auto law=f==Builtin.sinR?Law.complex_arg_sin:f==Builtin.cosR?Law.complex_arg_cos:
					f==Builtin.tanR?Law.complex_arg_tan:Law.complex_arg_cis;
				result=instantiate(a,law,[a.at(inner.a)]); return true;
			}
			Term turns;
			if(symbolicPeriod(a.at(n.a),f==Builtin.tanR?1:2,turns)){
				auto law=f==Builtin.sinR?Law.real_sin_period:f==Builtin.cosR?Law.real_cos_period:
					f==Builtin.tanR?Law.real_tan_period:Law.complex_phase_period;
				result=instantiate(a,law,[a.at(n.a),turns]); return true;
			}
			if(f!=Builtin.tanR&&symbolicPeriod(a.at(n.a),1,turns)){
				auto law=f==Builtin.sinR?Law.real_sin_integer_half_turn:f==Builtin.cosR?Law.real_cos_integer_half_turn:Law.phase_integer_half_turn;
				result=instantiate(a,law,[a.at(n.a),turns]); return true;
			}
			bool exact;
			auto q=angle(a.at(n.a),exact),den=q.denominator*(f==Builtin.tanR?1:2),k=q.numerator/den;
			if(q.numerator<0&&q.numerator%den!=0) --k;
			if(k!=0){
				auto law=f==Builtin.sinR?Law.real_sin_period:f==Builtin.cosR?Law.real_cos_period:
					f==Builtin.tanR?Law.real_tan_period:Law.complex_phase_period;
				result=instantiate(a,law,[a.at(n.a),a.number(Number(Rational(k,BigInt(1))),Sort.integer)]); return true;
			}
			if(f!=Builtin.tanR&&q>=Rational(BigInt(1),BigInt(2))){
				auto law=f==Builtin.sinR?Law.real_sin_quarter_turn:f==Builtin.cosR?Law.real_cos_quarter_turn:Law.complex_phase_quarter_turn;
				result=instantiate(a,law,[a.at(n.a)]); return true;
			}
			// Expand only phases whose components have exact elementary values.
			// In particular, leave symbolic phases compact and tangent poles alone.
			auto degree=q.denominator;
			if(exact&&(degree==1||degree==3||degree==4||degree==6)){
				if(f==Builtin.cisR){ result=instantiate(a,Law.complex_phase_cartesian,[a.at(n.a)]); return true; }
				if(f==Builtin.tanR){ result=instantiate(a,Law.real_tan_ratio,[a.at(n.a)]); return true; }
			}
		}
		if(f==Builtin.sinC||f==Builtin.cosC||f==Builtin.tanC||f==Builtin.sinhC||f==Builtin.coshC||f==Builtin.tanhC||f==Builtin.expC){
			bool imaginary=f==Builtin.sinhC||f==Builtin.coshC||f==Builtin.tanhC||f==Builtin.expC;
			bool tangent=f==Builtin.tanC||f==Builtin.tanhC;
			auto period=tangent?1:2;
			auto law=f==Builtin.sinC?Law.complex_sin_period:f==Builtin.cosC?Law.complex_cos_period:f==Builtin.tanC?Law.complex_tan_period:
				f==Builtin.sinhC?Law.complex_sinh_imaginary_period:f==Builtin.coshC?Law.complex_cosh_imaginary_period:
				f==Builtin.tanhC?Law.complex_tanh_imaginary_period:Law.complex_exp_imaginary_period;
			Term turns;
			if(symbolicPeriod(a.at(n.a),period,turns,imaginary)){
				result=instantiate(a,law,[a.at(n.a),turns]); return true;
			}
			if(!tangent&&symbolicPeriod(a.at(n.a),1,turns,imaginary)){
				auto half=f==Builtin.sinC?Law.complex_sin_integer_half_turn:f==Builtin.cosC?Law.complex_cos_integer_half_turn:
					f==Builtin.sinhC?Law.complex_sinh_imaginary_half_turn:f==Builtin.coshC?Law.complex_cosh_imaginary_half_turn:Law.complex_exp_imaginary_half_turn;
				result=instantiate(a,half,[a.at(n.a),turns]); return true;
			}
			bool exact; auto q=angle(a.at(n.a),exact,imaginary),den=q.denominator*period,k=q.numerator/den;
			if(q.numerator<0&&q.numerator%den!=0) --k;
			if(!tangent&&f!=Builtin.expC&&q==Rational(BigInt(-1),BigInt(2))){
				auto negative=f==Builtin.sinC?Law.complex_sin_negative_quarter:f==Builtin.cosC?Law.complex_cos_negative_quarter:
					f==Builtin.sinhC?Law.complex_sinh_negative_quarter:Law.complex_cosh_negative_quarter;
				result=instantiate(a,negative,[a.at(n.a)]); return true;
			}
			if(k!=0){ result=instantiate(a,law,[a.at(n.a),a.number(Number(Rational(k,BigInt(1))),Sort.integer)]); return true; }
			if(!tangent&&q>=Rational(BigInt(1),BigInt(2))){
				auto quarter=f==Builtin.sinC?Law.complex_sin_quarter_reduce:f==Builtin.cosC?Law.complex_cos_quarter_reduce:
					f==Builtin.sinhC?Law.complex_sinh_imaginary_quarter_reduce:f==Builtin.coshC?Law.complex_cosh_imaginary_quarter_reduce:Law.complex_exp_imaginary_quarter_reduce;
				result=instantiate(a,quarter,[a.at(n.a)]); return true;
			}
		}
		return false;
	}
}
