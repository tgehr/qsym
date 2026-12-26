// Untrusted primitives of summands that are rational functions of the index
// with rational poles. The caller checks the identity of each.
module qsym.fractionsum;
import qsym.ir;
import qsym.number:Rational;
import qsym.polynomial:Arithmetic,Polynomial,Powers,polynomialAntidifference;
import qsym.budget:Limit;
import std.algorithm:sort;
import std.bigint:BigInt;
@safe:

/// The multiple c/(q*x+p)^k of a power of a reciprocal: 0<p<=q where there are
/// poles a whole number apart, and else its own place.
package struct Reciprocal{ Term coefficient; long slope,offset; uint order; }

private struct Fraction{ Polynomial top; uint[Rational] poles; }
private final class Fractions{
	Arithmetic ring; Term index; enum most=24;
	this(Arena a,Term index){ ring=new Arithmetic(a); this.index=index; }
	Polynomial linear(Rational pole){
		Polynomial p; ring.put(p,[index.id,1].idup,Number(1)); ring.put(p,null,Number(-pole)); return p;
	}
	Polynomial product(const uint[Rational] poles){
		auto p=ring.constant(Number(1)); foreach(r,k;poles) p=ring.mul(p,ring.power(linear(r),k)); return p;
	}
	Fraction add(Fraction x,Fraction y){
		uint[Rational] poles=x.poles.dup,left,right; foreach(r,k;y.poles) if(poles.get(r,0)<k) poles[r]=k;
		foreach(r,k;poles){ if(k>x.poles.get(r,0)) left[r]=k-x.poles.get(r,0); if(k>y.poles.get(r,0)) right[r]=k-y.poles.get(r,0); }
		return Fraction(ring.add(ring.mul(x.top,product(left)),ring.mul(y.top,product(right))),poles);
	}
	Fraction mul(Fraction x,Fraction y){
		auto poles=x.poles.dup; foreach(r,k;y.poles){ if(k>most||poles.get(r,0)>most) throw new Limit; poles[r]=poles.get(r,0)+k; }
		return Fraction(ring.mul(x.top,y.top),poles);
	}
	// The coefficients of a polynomial of the index alone.
	bool coefficients(Polynomial p,out Rational[] cs){
		foreach(key,c;p){
			if(!c.im.zero||key.length&&(key.length!=2||key[0]!=index.id||key[1]>most)) return false;
			auto k=key.length?key[1]:0; if(cs.length<=k) cs.length=k+1; cs[k]=c.re;
		}
		return cs.length>0;
	}
	static Rational value(const Rational[] cs,Rational x){ auto v=Rational(0); foreach_reverse(c;cs) v=v*x+c; return v; }
	static ulong[] divisors(BigInt n){ ulong[] r; if(n<0) n=-n; if(n==0||n>1_000_000) return r; auto m=n.toLong; foreach(d;1..m+1){ if(d*d>m) break; if(m%d==0){ r~=d; if(d*d!=m) r~=m/d; } } return r; }
	// Its rational roots, where these are all that it has.
	bool roots(Rational[] cs,out uint[Rational] found){
		auto common=BigInt(1); foreach(c;cs){ common*=c.denominator; if(common>1_000_000) return false; }
		while(cs.length>1&&cs[0].zero){ found[Rational(0)]=found.get(Rational(0),0)+1; cs=cs[1..$]; }
		while(cs.length>1){
			auto scale=Rational(common,BigInt(1)); bool hit;
			search: foreach(p;divisors((cs[0]*scale).numerator)) foreach(q;divisors((cs[$-1]*scale).numerator)) foreach(s;[1L,-1L]){
				auto r=Rational(BigInt(s)*BigInt(p),BigInt(q)); if(!value(cs,r).zero) continue;
				found[r]=found.get(r,0)+1; hit=true; auto next=new Rational[cs.length-1]; auto carry=Rational(0);
				foreach_reverse(i;1..cs.length){ carry=carry*r+cs[i]; next[i-1]=carry; } cs=next; break search;
			}
			if(!hit) return false;
		}
		return true;
	}
	bool inverse(Fraction x,out Fraction r){
		Rational[] cs; if(!coefficients(x.top,cs)||cs[$-1].zero) return false;
		if(!roots(cs.dup,r.poles)) return false;
		r.top=ring.mul(ring.constant(Number(cs[$-1].inverse)),product(x.poles)); return true;
	}
	bool read(Term t,out Fraction f,uint depth=0){
		ring.budget.spend(); if(depth>128) throw new Limit; if(ring.parse(t,f.top)) return true; f.top=null;
		auto n=ring.arena.view(t); Fraction x,y;
		if(n.op==Op.builtin&&n.value>=Builtin.castNZ&&n.value<=Builtin.castRC) return read(ring.arena.viewChild(t,0),f,depth+1);
		bool add_=n.op==Op.add||n.op==Op.builtin&&(n.value==Builtin.addN||n.value==Builtin.addZ||n.value==Builtin.addQ);
		bool mul_=n.op==Op.mul||n.op==Op.builtin&&(n.value==Builtin.mulN||n.value==Builtin.mulZ||n.value==Builtin.mulQ);
		if(add_||mul_){
			if(!read(ring.arena.viewChild(t,0),x,depth+1)||!read(ring.arena.viewChild(t,1),y,depth+1)) return false;
			f=add_?add(x,y):mul(x,y); return true;
		}
		if(n.op==Op.inv||n.op==Op.builtin&&n.value==Builtin.invQ) return read(ring.arena.viewChild(t,0),x,depth+1)&&inverse(x,f);
		ulong exponent;
		if(n.op==Op.pow) exponent=n.value;
		else if(n.op==Op.builtin&&n.value>=Builtin.powNN&&n.value<=Builtin.powCN){
			auto e=ring.arena.viewChild(t,1); if(!ring.arena.isNumber(e)) return false; auto k=ring.arena.number(e).re; if(!k.small||k.integer<0) return false; exponent=k.integer;
		}else return false;
		if(exponent>most||!read(ring.arena.viewChild(t,0),x,depth+1)) return false;
		f=Fraction(ring.constant(Number(1))); foreach(_;0..exponent) f=mul(f,x); return true;
	}
}

private Rational[] shifted(const Rational[] cs,Rational by){
	auto r=cs.dup; foreach(i;0..r.length) foreach_reverse(j;i..r.length-1) r[j]=r[j]+by*r[j+1]; return r;
}

/// For a rational summand with poles, none of them natural: terms with G(0)=0
/// and summand = G(x+1)-G(x) + the sum of the multiples of reciprocals, with
/// `lowest` at the first place, also where this is no pole.
package bool fractionPrimitive(Arena a,Term input,Term index,out Term primitive,out Reciprocal[] rest,bool lowest=false){
	auto type=a.sort(input); if(type!=Sort.rational&&type!=Sort.real_||a.sort(index)!=Sort.natural) return false;
	try{
		auto fs=new Fractions(a,index); auto ring=fs.ring; Fraction f; if(!fs.read(input,f)||!f.poles.length||!f.top.length) return false;
		foreach(r,k;f.poles) if(k>4||r.integral&&r>=Rational(0)) return false;
		// The numerator by the powers of the parameters in it.
		Rational[][Powers] groups;
		foreach(key,c;f.top){
			uint k; uint[] others; for(size_t j;j<key.length;j+=2){ if(key[j]==index.id) k=key[j+1]; else others~=key[j..j+2]; }
			if(!c.im.zero||k>fs.most) return false; auto g=others.idup,cs=groups.get(g,null); if(cs.length<=k) cs.length=k+1; cs[k]=cs[k]+c.re; groups[g]=cs;
		}
		auto x=a.castTo(index,type),answer=a.number(Number(0),type); Term number(Rational r){ return a.number(Number(r),type); }
		Term monomial(Powers key){ auto t=number(Rational(1)); for(size_t j;j<key.length;j+=2) t=a.mul(t,a.pow(a.castTo(a.at(key[j]),type),key[j+1]),true); return t; }
		Rational[] coefficients(const uint[Rational] poles){ Rational[] cs; fs.coefficients(fs.product(poles),cs); return cs; }
		auto keys=groups.keys; sort!((p,q)=>p<q)(keys); Term[string] kept; Reciprocal[string] forms;
		static Rational first_(Rational s){ auto floor=s.numerator/s.denominator; if(s.numerator<0&&s.numerator%s.denominator!=0) floor-=1; auto base=s-Rational(floor,BigInt(1)); return base.zero?Rational(1):base; }
		uint[Rational] places_; foreach(r,k;f.poles){ auto b=first_(-r); places_[b]=places_.get(b,0)+1; }
		foreach(key;keys){
			auto cs=groups[key],below=coefficients(f.poles),factor=monomial(key); Rational[] whole;
			while(cs.length&&cs[$-1].zero) cs=cs[0..$-1];
			// The whole part.
			while(cs.length>=below.length){
				auto shift=cs.length-below.length; auto q=cs[$-1]/below[$-1]; if(whole.length<=shift) whole.length=shift+1; whole[shift]=q;
				auto next=cs.dup; foreach(i,b;below) next[shift+i]=next[shift+i]-q*b; next=next[0..$-1]; while(next.length&&next[$-1].zero) next=next[0..$-1]; cs=next;
			}
			auto sum=number(Rational(0)); foreach(k,c;whole) if(!c.zero) sum=a.add(sum,a.mul(number(c),a.pow(x,cast(uint)k),true),true);
			if(whole.length){ auto g=polynomialAntidifference(a,sum,index,true); if(g==Term.init) return false; answer=a.add(answer,a.mul(factor,g,true),true); }
			if(!cs.length) continue;
			// The part at each pole.
			Rational[string] parts; Rational[string] places; uint[string] orders;
			void put(Rational s,uint k,Rational c){ auto n=s.toString~"^"~(){ string t; auto m=k; do{ t=cast(char)('0'+m%10)~t; m/=10; }while(m); return t; }(); parts[n]=parts.get(n,Rational(0))+c; places[n]=s; orders[n]=k; }
			foreach(pole,m;f.poles){
				uint[Rational] others=f.poles.dup; others.remove(pole); auto top=shifted(cs,pole),under=shifted(coefficients(others),pole);
				Rational[] series; foreach(i;0..m){ auto c=i<top.length?top[i]:Rational(0); foreach(j;0..i) if(i-j<under.length) c=c-series[j]*under[i-j]; series~=c/under[0]; }
				foreach(i,c;series) if(!c.zero){
					auto k=cast(uint)(m-i),s=-pole; auto base=first_(s); if(!lowest&&places_[base]==1) base=s;
					auto steps=s-base; if(!steps.small||steps.integer>fs.most||steps.integer<-cast(long)fs.most) return false; auto j=steps.integer;
					if(j>0) foreach(l;0..j) put(base+Rational(l),k,c); else foreach(l;1..-j+1) put(base-Rational(l),k,-c);
					auto name=base.toString~"^"~cast(char)('0'+k); auto q=base.denominator.toLong,p=base.numerator.toLong; auto scale=Rational(1); foreach(_;0..k) scale=scale*Rational(q);
					auto t=a.mul(number(c*scale),factor,true); kept[name]=name in kept?a.add(kept[name],t,true):t; forms[name]=Reciprocal(Term.init,q,p,k);
				}
			}
			auto names=parts.keys; sort(names);
			auto first=Rational(0);
			foreach(n;names) if(!parts[n].zero){
				auto c=parts[n]; answer=a.add(answer,a.mul(a.mul(number(c),factor,true),a.pow(a.inv(a.add(x,number(places[n]),true)),orders[n]),true),true);
				foreach(_;0..orders[n]) c=c/places[n]; first=first+c;
			}
			if(!first.zero) answer=a.add(answer,a.mul(number(-first),factor,true),true);
		}
		auto names=kept.keys; sort(names);
		foreach(n;names){ Polynomial p; if(!ring.parse(kept[n],p)) return false; if(!p.length) continue; auto r=forms[n]; r.coefficient=kept[n]; rest~=r; }
		primitive=answer; return true;
	}catch(Limit e){ return false; }
}

/// Whether a term is a multiple of the reciprocal of the index at one place, which
/// is no natural, or of a power of it, and this place.
package bool reciprocalPower(Arena a,Term input,Term index,out Rational place){
	auto type=a.sort(input); if(type!=Sort.rational&&type!=Sort.real_) return false;
	try{
		auto fs=new Fractions(a,index); Fraction f; Rational[] cs; if(!fs.read(input,f)||f.poles.length!=1||!f.top.length||!fs.coefficients(f.top,cs)||cs.length!=1) return false;
		foreach(r,k;f.poles){ if(k>4||r.integral&&r>=Rational(0)) return false; place=r; } return true;
	}catch(Limit e){ return false; }
}
