// Untrusted polynomials x with a(k)*x(k+1)-b(k-1)*x(k)=c(k), for polynomials a,
// b and c of an index k with coefficients in other variables, after Gosper. The
// caller checks the identity.
module qsym.hypergeometric;
import qsym.ir;
import qsym.number:Rational;
import qsym.polynomial:Arithmetic,Polynomial,Powers;
import qsym.budget:Limit;
@safe:

package final class Hypergeometric{
	Arithmetic ring; uint index; enum most=12;
	this(Arena a,Term index){ ring=new Arithmetic(a); this.index=index.id; }
	Polynomial constant(Rational r){ return ring.constant(Number(r)); }
	Polynomial variable(uint id,uint power=1){ Polynomial p; ring.put(p,[id,power].idup,Number(1)); return p; }
	/// The coefficients of the powers of the index, up to the highest one.
	Polynomial[] coefficients(Polynomial p){
		Polynomial[] r;
		foreach(key,c;p){
			uint power; uint[] rest; for(size_t i;i<key.length;i+=2) if(key[i]==index) power=key[i+1]; else rest~=key[i..i+2];
			if(power>4*most) throw new Limit; if(r.length<=power) r.length=power+1; ring.put(r[power],rest.idup,c);
		}
		return r;
	}
	/// The polynomial at k+by.
	Polynomial moved(Polynomial p,long by){
		Polynomial r; auto k=ring.add(variable(index),constant(Rational(by)));
		foreach(i,c;coefficients(p)) if(c.length) r=ring.add(r,ring.mul(c,ring.power(k,cast(uint)i)));
		return r;
	}
	/// A number that the polynomial is, or none.
	static bool number(Polynomial p,out Rational value){
		if(!p.length) return true; if(p.length>1) return false;
		foreach(key,c;p){ if(key.length||!c.im.zero) return false; value=c.re; } return true;
	}
	/// The number r with p=r*q, where there is one.
	static bool multiple(Polynomial p,Polynomial q,out Rational r){
		if(!p.length||p.length!=q.length) return false; bool first=true;
		foreach(key,c;p){
			auto d=key in q; if(!d||!c.im.zero||!d.im.zero) return false; auto by=c.re/d.re;
			if(first){ r=by; first=false; } else if(!(by-r).zero) return false;
		}
		return true;
	}
	/// The polynomial p/q, where that is one.
	bool divided(Polynomial p,Polynomial q,out Polynomial r){
		if(!q.length) return false; Powers lead; bool first=true; bool less(Powers x,Powers y){ return x<y; }
		foreach(key,c;q) if(first||less(lead,key)){ lead=key; first=false; }
		auto by=q[lead];
		foreach(_;0..256){
			if(!p.length) return true; Powers top; first=true; foreach(key,c;p) if(first||less(top,key)){ top=key; first=false; }
			// The quotient of the highest terms, where that is a term.
			uint[] rest; size_t j; for(size_t i;i<top.length;i+=2){
				if(j<lead.length&&lead[j]<top[i]) return false; uint power=top[i+1];
				if(j<lead.length&&lead[j]==top[i]){ if(lead[j+1]>power) return false; power-=lead[j+1]; j+=2; } if(power) rest~=[top[i],power];
			}
			if(j<lead.length) return false; auto value=p[top]; if(!value.im.zero||!by.im.zero) return false;
			Polynomial term; ring.put(term,rest.idup,Number(value.re/by.re)); r=ring.add(r,term); p=ring.add(p,ring.mul(constant(Rational(-1)),ring.mul(term,q)));
		}
		return false;
	}
	/// Polynomials x and d with a(k)*x(k+1)-b(k-1)*x(k)=d*c(k), where d does not read k.
	bool solve(Polynomial a,Polynomial b,Polynomial c,out Polynomial x,out Polynomial d){
		auto back=moved(b,-1); auto high=coefficients(a),low=coefficients(back),given=coefficients(c); if(!high.length||!low.length||!given.length) return false;
		// The degree of x, by the highest terms of both sides.
		long degree; auto top=high.length>low.length?high.length:low.length; Rational same;
		if(high.length!=low.length||high[$-1]!=low[$-1]) degree=cast(long)given.length-cast(long)top;
		else{
			degree=cast(long)given.length-cast(long)top+1; Rational known;
			if(top>1&&multiple(ring.add(low[$-2],ring.mul(constant(Rational(-1)),high[$-2])),high[$-1],known)&&known.denominator==1&&known>Rational(0)&&known<Rational(most+1)){
				auto k=known.numerator.toLong; if(k>degree) degree=k;
			}
		}
		if(degree<0||degree>most) return false;
		// The equations of the coefficients.
		auto count=cast(size_t)degree+1; Polynomial[][] rows; auto next=ring.add(variable(index),constant(Rational(1)));
		foreach(j;0..count){
			auto column=coefficients(ring.add(ring.mul(a,ring.power(next,cast(uint)j)),ring.mul(constant(Rational(-1)),j?ring.mul(back,variable(index,cast(uint)j)):back)));
			if(rows.length<column.length) rows.length=column.length; foreach(ref r;rows) r.length=count+1; foreach(i,p;column) rows[i][j]=p;
		}
		if(rows.length<given.length) rows.length=given.length; foreach(ref r;rows) r.length=count+1; foreach(i,p;given) rows[i][count]=p;
		auto pivots=new size_t[count]; pivots[]=size_t.max; size_t done;
		foreach_reverse(j;0..count){
			size_t at=size_t.max; bool plain;
			foreach(i;done..rows.length) if(rows[i][j].length){ Rational v; auto known=number(rows[i][j],v); if(at==size_t.max||known&&!plain){ at=i; plain=known; } }
			if(at==size_t.max) continue; auto row=rows[at]; rows[at]=rows[done]; rows[done]=row;
			Rational value; if(number(row[j],value)){ auto by=constant(Rational(1)/value); foreach(ref p;row) p=ring.mul(by,p); rows[done]=row; }
			foreach(i,ref r;rows) if(i!=done&&r[j].length){
				auto factor=ring.mul(constant(Rational(-1)),r[j]); foreach(l;0..count+1) if(l!=j) r[l]=ring.add(plain?r[l]:ring.mul(row[j],r[l]),ring.mul(factor,row[l]));
				r[j]=Polynomial.init;
			}
			pivots[j]=done++;
		}
		foreach(i;done..rows.length) if(rows[i][count].length) return false;
		// With one denominator for all coefficients.
		d=constant(Rational(1)); Polynomial unused;
		foreach(j;0..count) if(pivots[j]!=size_t.max&&rows[pivots[j]][count].length){
			auto value=rows[pivots[j]][count],bottom=rows[pivots[j]][j]; Polynomial q; if(divided(value,bottom,q)){ rows[pivots[j]][count]=q; rows[pivots[j]][j]=constant(Rational(1)); continue; }
			q=Polynomial.init; if(divided(d,bottom,q)) continue; q=Polynomial.init; if(divided(bottom,d,q)) d=bottom; else d=ring.mul(d,bottom);
		}
		foreach(j;0..count) if(pivots[j]!=size_t.max&&rows[pivots[j]][count].length){
			Polynomial q; if(!divided(d,rows[pivots[j]][j],q)) return false; auto term=ring.mul(rows[pivots[j]][count],q); x=ring.add(x,j?ring.mul(term,variable(index,cast(uint)j)):term);
		}
		// The denominator with a positive number in front.
		if(d.length){ Powers lead; bool first=true; foreach(key,v;d) if(first||lead<key){ lead=key; first=false; } if(d[lead].re<Rational(0)){ auto minus=constant(Rational(-1)); d=ring.mul(minus,d); x=ring.mul(minus,x); } }
		return x.length>0;
	}
}
