// Untrusted exact checking of masked rational/geometric identities. Every
// accepted identity is independently replayed against the original Expr in Lean.
module qsym.rational_identity;
import qsym.ir;
import qsym.number:Rational;
import qsym.polynomial:Arithmetic,Polynomial,Powers;
import qsym.budget:Limit;
@safe:

package struct Fraction { Polynomial numerator; uint[uint] denominator; }
package struct PowerAtom { Fraction base; Term exponent; uint id; }
package struct BaseFactor { Fraction base; uint exponent; }
// What is known of the powers: that two of them have the product one, or that
// the product of some is the power of what their bases reduce to.
package struct PowerRelation { size_t first,second; bool reduced; Term exponent; }
package class Checker {
 Arena a; Arithmetic ring; Term[] conditions; Polynomial[] predicates,equalities,nonzeros,factors;
 PowerAtom[] atoms; uint branch; Fraction[uint] memo;
 // Whether a polynomial in naturals with a positive constant and no negative
 // coefficient counts as nonzero.
 bool grounds;
 this(Arena arena){a=arena;ring=new Arithmetic(a);}
 bool same(Polynomial p,Polynomial q){
  if(p.length!=q.length)return false;
  foreach(k,c;p){auto d=k in q;if(!d||*d!=c)return false;}return true;
 }
 Powers lead(Polynomial p){
  Powers result;bool first=true;
  foreach(k,c;p)if(first||above(k,result)){result=k;first=false;}
  return result;
 }
 // Whether a monomial is above another one: by its degree, and by the powers
 // of the last variable that differ. Products keep that.
 bool above(Powers x,Powers y){
  size_t p,q;for(size_t j=1;j<x.length;j+=2)p+=x[j];for(size_t j=1;j<y.length;j+=2)q+=y[j];
  if(p!=q)return p>q;
  auto i=x.length,j=y.length;
  for(;i&&j;i-=2,j-=2){
   if(x[i-2]!=y[j-2])return x[i-2]>y[j-2];
   if(x[i-1]!=y[j-1])return x[i-1]>y[j-1];
  }
  return i>0;
 }
 bool divides(Powers x,Powers y,out Powers quotient){
  uint[] q;size_t i;
  for(size_t j;j<y.length;j+=2){
   if(i<x.length&&x[i]<y[j])return false;
   uint e=y[j+1];if(i<x.length&&x[i]==y[j]){if(x[i+1]>e)return false;e-=x[i+1];i+=2;}
   if(e)q~=[y[j],e];
  }
  if(i!=x.length)return false;quotient=q.idup;return true;
 }
 Polynomial scale(Polynomial p,Number c){return ring.mul(p,ring.constant(c));}
 Polynomial monic(Polynomial p){return p.length?scale(p,ring.budget.calc!"/"(Number(1),p[lead(p)])):p;}
 Polynomial reduce(Polynomial p){
  p=p.dup;bool changed=true;
  while(changed){
   changed=false;
   foreach(eq;equalities){
    auto key=lead(eq);if(!key.length)continue;
    Powers hit,quotient;bool found;
    foreach(k,c;p)if(divides(key,k,quotient)){hit=k;found=true;break;}
    if(!found)continue;
    Polynomial term;ring.put(term,quotient,ring.budget.calc!"/"(-p[hit],eq[key]));
    p=ring.add(p,ring.mul(eq,term));changed=true;break;
   }
  }return p;
 }
 // A polynomial with a positive constant and no negative coefficient, in
 // natural variables: not zero at any of their values.
 bool positive(Polynomial p,out uint[] variables){
  bool grounded;
  foreach(k,c;p){
   if(!c.im.zero||c.re<Rational(0))return false;if(!k.length)grounded=true;
   for(size_t j;j<k.length;j+=2){
    if(k[j]>=a.length)return false;auto v=a.view(a.at(k[j]));if(v.op!=Op.variable||v.sort!=Sort.natural)return false;
    bool known;foreach(x;variables)known|=x==k[j];if(!known)variables~=k[j];
   }
  }return grounded;
 }
 bool nonzero(Polynomial p){
  p=reduce(p);if(!p.length)return false;
  if(p.length==1&&p.keys[0].length==0)return true;
  p=monic(p);foreach(q;nonzeros)if(same(p,monic(reduce(q))))return true;
  uint[] variables;return grounds&&positive(p,variables);
 }
 Fraction constant(Number n){return Fraction(ring.constant(n));}
 Fraction clean(Fraction f){f.numerator=reduce(f.numerator);if(!f.numerator.length)f.denominator=null;return f;}
 Polynomial multiplyFactors(Polynomial p,uint[uint] powers){foreach(k,e;powers)p=ring.mul(p,ring.power(factors[k],e));return p;}
 Fraction add(Fraction x,Fraction y){
  auto den=x.denominator.dup;foreach(k,e;y.denominator)if(den.get(k,0)<e)den[k]=e;
  auto left=x.numerator,right=y.numerator;
  foreach(k,e;den){
   auto l=x.denominator.get(k,0),r=y.denominator.get(k,0);
   if(e>l)left=ring.mul(left,ring.power(factors[k],e-l));
   if(e>r)right=ring.mul(right,ring.power(factors[k],e-r));
  }return clean(Fraction(ring.add(left,right),den));
 }
 Fraction mul(Fraction x,Fraction y){
  auto den=x.denominator.dup;
  foreach(k,e;y.denominator){auto old=den.get(k,0);if(e>uint.max-old)throw new Limit;den[k]=old+e;}
  return clean(Fraction(ring.mul(x.numerator,y.numerator),den));
 }
 Fraction power(Fraction x,uint n){
  uint[uint] den;foreach(k,e;x.denominator){if(n&&e>uint.max/n)throw new Limit;if(n)den[k]=e*n;}
  return clean(Fraction(ring.power(x.numerator,n),den));
 }
 bool inverse(Fraction x,out Fraction result){
  x=clean(x);if(!nonzero(x.numerator))return false;
  auto c=x.numerator[lead(x.numerator)],p=scale(x.numerator,ring.budget.calc!"/"(Number(1),c));
  result=Fraction(multiplyFactors(ring.constant(ring.budget.calc!"/"(Number(1),c)),x.denominator));
  if(p.length==1&&p.keys[0].length==0)return true;
  uint id=uint.max;foreach(i,f;factors)if(same(p,f)){id=cast(uint)i;break;}
  if(id==uint.max){id=cast(uint)factors.length;factors~=p;}result.denominator[id]=1;return true;
 }
 // The sums that the bases of the powers are products of, as they are
 // written. A power of a product is the product of the powers: the factors
 // tell that (a^n)^2 and (a^2)^n, or ((1-p)*(1-q))^n and (1-p)^n*(1-q)^n,
 // are the same.
 Polynomial[] sums;
 // The quotient by a polynomial, and what is left of the first one.
 Polynomial divide(Polynomial p,Polynomial d,out Polynomial rest){
  auto t=lead(d);Polynomial q;p=p.dup;
  while(p.length){
   auto l=lead(p);Powers over;
   if(!divides(t,l,over)){ring.put(rest,l,p[l]);p.remove(l);continue;}
   Polynomial term;ring.put(term,over,ring.budget.calc!"/"(p[l],d[t]));
   q=ring.add(q,term);p=ring.add(p,scale(ring.mul(d,term),Number(-1)));
  }return q;
 }
 bool quotient(Polynomial p,Polynomial d,out Polynomial q){Polynomial rest;q=divide(p,d,rest);return !rest.length;}
 // The polynomial with the given one as its power, where the first
 // coefficient is one.
 bool rootOf(Polynomial p,uint k,out Polynomial r){
  auto t=lead(p);uint[] powers;
  for(size_t i;i<t.length;i+=2){if(t[i+1]%k)return false;powers~=[t[i],t[i+1]/k];}
  Powers last=powers.idup;ring.put(r,last,Number(1));auto below=lead(ring.power(r,k-1));
  foreach(step;0..16){
   auto rest=ring.add(p,scale(ring.power(r,k),Number(-1)));if(!rest.length)return true;
   auto l=lead(rest);Powers next;if(!divides(below,l,next)||!above(last,next))return false;
   ring.put(r,next,ring.budget.calc!"/"(rest[l],Number(k)));last=next;
  }return false;
 }
 // A sum without its first coefficient, up to the sign, and without the
 // monomial that divides it.
 Polynomial primitive(Polynomial p,out Number c,out Powers monomial){
  c=p[lead(p)];if(c.im.zero&&c.re<Rational(0))c=-c;
  bool first=true;uint[] common;
  foreach(k,_;p){
   if(first){common=k.dup;first=false;continue;}
   uint[] both;for(size_t i;i<common.length;i+=2)for(size_t j;j<k.length;j+=2)if(k[j]==common[i])both~=[common[i],common[i+1]<k[j+1]?common[i+1]:k[j+1]];
   common=both;
  }
  monomial=common.idup;Polynomial term,result;ring.put(term,monomial,c);
  if(!quotient(p,term,result))throw new Limit;return result;
 }
 BaseFactor[] factorsOf(Fraction f){
  BaseFactor[] result;
  void put(Fraction base,uint k){
   foreach(ref r;result)if(same(r.base.numerator,base.numerator)&&r.base.denominator==base.denominator){r.exponent+=k;return;}
   result~=BaseFactor(base,k);
  }
  if(!f.numerator.length)return [BaseFactor(f,1)];
  import std.bigint:BigInt;import std.algorithm:sort;
  Number c;Powers monomial;auto p=primitive(f.numerator,c,monomial);
  for(size_t i;i<monomial.length;i+=2){Fraction x;ring.put(x.numerator,[monomial[i],1].idup,Number(1));put(x,monomial[i+1]);}
  // The primes of a literal: small ones, and what is left of it.
  if(!c.im.zero)put(constant(c),1);
  else foreach(inverse;0..2){
   auto rest=inverse?c.re.denominator:c.re.numerator;
   void prime(BigInt q){uint k;while(rest%q==0){rest/=q;++k;}if(k)put(constant(Number(inverse?Rational(BigInt(1),q):Rational(q,BigInt(1)))),k);}
   foreach(long q;2..1024){if(rest<BigInt(q*q))break;ring.budget.spend();prime(BigInt(q));}
   if(rest>1)prime(rest);
  }
  foreach(d;sums)while(p.length>1){Polynomial q;if(!quotient(p,d,q))break;p=q;put(Fraction(d),1);}
  if(p.length>1){
   uint k=1;bool again=true,negative=p[lead(p)]==Number(-1);auto r=negative?scale(p,Number(-1)):p;
   while(again){
    again=false;auto t=lead(r);uint common;for(size_t i=1;i<t.length;i+=2){uint x=common,y=t[i];while(y){uint z=x%y;x=y;y=z;}common=x;}
    foreach(j;2..common+1)if(common%j==0){Polynomial next;if(rootOf(r,j,next)){r=next;k*=j;again=true;break;}}
   }
   if(k==1)put(Fraction(p),1);
   else{put(Fraction(r),k);if(negative)put(constant(Number(-1)),1);}
  }else foreach(v;p)if(!v.one)put(constant(v),1);
  auto keys=f.denominator.keys;sort(keys);
  foreach(id;keys){auto x=constant(Number(1));x.denominator[id]=1;put(x,f.denominator[id]);}
  return result;
 }
 bool simple(Fraction f){auto parts=factorsOf(power(f,1));return parts.length==1&&parts[0].exponent==1;}
 // The sums in the bases of the powers of a term, each one without those
 // that divide it.
 void collectSums(Term t){
  Polynomial[] found;
  void walk(Term x,uint depth){
   ring.budget.spend();if(depth>64)return;
   auto n=a.view(x);
   if(n.op==Op.mul||n.op==Op.builtin&&(n.value==Builtin.mulN||n.value==Builtin.mulZ||n.value==Builtin.mulQ)){walk(a.viewChild(x,0),depth+1);walk(a.viewChild(x,1),depth+1);return;}
   if(n.op==Op.pow||n.op==Op.inv||n.op==Op.builtin&&(n.value==Builtin.invQ||n.value>=Builtin.castNZ&&n.value<=Builtin.castRC||n.value>=Builtin.powNN&&n.value<=Builtin.powCN)){walk(a.viewChild(x,0),depth+1);return;}
   Fraction f;if(a.isNumber(x)||n.op==Op.variable||!parse(x,f)||f.denominator.length||f.numerator.length<2)return;
   Number c;Powers monomial;auto p=primitive(f.numerator,c,monomial);if(p.length<2)return;
   foreach(d;found)if(same(d,p)||same(d,scale(p,Number(-1))))return;
   if(found.length<16)found~=p;
  }
  foreach(id;a.viewPostorder(t)){auto n=a.view(a.at(id));if(n.op==Op.builtin&&n.value>=Builtin.powNN&&n.value<=Builtin.powCN)walk(a.viewChild(a.at(id),0),0);}
  size_t degree(Polynomial p){size_t d;auto k=lead(p);for(size_t j=1;j<k.length;j+=2)d+=k[j];return d;}
  import std.algorithm:sort,SwapStrategy;
  sort!((x,y)=>degree(x)<degree(y),SwapStrategy.stable)(found);
  foreach(p;found){
   foreach(d;sums)while(p.length>1){Polynomial q;if(!quotient(p,d,q))break;p=q;}
   if(p.length>1){Number c;Powers monomial;sums~=primitive(p,c,monomial);}
  }
 }
 // The products of factors of the bases that the equalities reduce: a power
 // of such a product is the power of what it reduces to.
 BaseFactor[][] reducible;
 PowerRelation[] relations;
 void reductions(){
  reducible=null;
  foreach(e;equalities){
   void offer(Polynomial m){if(m.length&&!(m.length==1&&!m.keys[0].length))reducible~=factorsOf(Fraction(m));}
   if(e.length==2){Polynomial m;ring.put(m,lead(e),Number(1));offer(m);}
   foreach(d;sums){Polynomial rest;divide(e,d,rest);if(rest.length==1&&!rest.keys[0].length)offer(ring.add(e,scale(rest,Number(-1))));}
  }
 }
 Fraction powerAtom(Fraction base,Term exponent,uint k){
  uint id=uint.max;
  foreach(atom;atoms)if(atom.exponent==exponent&&same(atom.base.numerator,base.numerator)&&atom.base.denominator==base.denominator){id=atom.id;break;}
  if(id==uint.max){id=uint.max-1-cast(uint)atoms.length;if(id<a.length)throw new Limit;atoms~=PowerAtom(base,exponent,id);relate(atoms.length-1);}
  Fraction factor;ring.put(factor.numerator,[id,k].idup,Number(1));return factor;
 }
 void relate(size_t i){
  auto y=atoms[i],one=ring.constant(Number(1));
  foreach(j,x;atoms[0..i+1])if(x.exponent==y.exponent&&same(ring.mul(x.base.numerator,y.base.numerator),ring.mul(multiplyFactors(one,x.base.denominator),multiplyFactors(one,y.base.denominator)))){
   Polynomial p,q;ring.put(p,[x.id,1].idup,Number(1));ring.put(q,[y.id,1].idup,Number(1));
   relations~=PowerRelation(j,i,false,y.exponent);equalities~=ring.add(ring.mul(p,q),ring.constant(Number(-1)));
  }
  foreach(j,parts;reducible){
   bool here,known;foreach(part;parts)if(same(part.base.numerator,y.base.numerator)&&part.base.denominator==y.base.denominator)here=true;
   foreach(r;relations)if(r.reduced&&r.first==j&&r.exponent==y.exponent)known=true;
   if(!here||known)continue;
   relations~=PowerRelation(j,0,true,y.exponent);
   auto left=constant(Number(1));foreach(part;parts)left=mul(left,powerAtom(part.base,y.exponent,part.exponent));
   Fraction right;if(!naturalPower(reducedTo(parts),y.exponent,right,1)||right.denominator.length){relations=relations[0..$-1];continue;}
   auto difference=reduce(ring.add(left.numerator,scale(right.numerator,Number(-1))));if(difference.length)equalities~=difference;
  }
 }
 Fraction reducedTo(BaseFactor[] parts){auto whole=constant(Number(1));foreach(part;parts)whole=mul(whole,power(part.base,part.exponent));return whole;}
 // The powers that the conditions speak of keep their names in every branch.
 size_t namedAtoms,namedFactors;
 void begin(uint bits){
  branch=bits;equalities=null;nonzeros=null;memo=null;relations=null;reducible=null;
  factors=factors[0..namedFactors].dup;atoms=atoms[0..namedAtoms].dup;
  foreach(i,p;predicates)if(bits&(1u<<i))nonzeros~=p;else if(p.length)equalities~=p;
  // Each equality without what the others reduce.
  bool changed=equalities.length>1;
  while(changed){
   changed=false;
   foreach(i;0..equalities.length){
    auto e=equalities[i];equalities=equalities[0..i]~equalities[i+1..$];auto next=reduce(e);
    if(same(next,e)){equalities=equalities[0..i]~e~equalities[i..$];continue;}
    if(next.length)equalities=equalities[0..i]~next~equalities[i..$];
    changed=equalities.length>1;break;
   }
  }
  reductions();
  foreach(i;0..namedAtoms)relate(i);
 }
 bool collect(Term t){
  collectSums(t);
  scope(exit){namedAtoms=atoms.length;namedFactors=factors.length;}
  foreach(id;a.viewPostorder(t)){
   auto v=a.at(id),n=a.view(v);
   if(n.op!=Op.nonzero&&!(n.op==Op.builtin&&(n.value==Builtin.nonzeroN||n.value==Builtin.nonzeroZ||n.value==Builtin.nonzeroQ)))continue;
   auto condition=a.viewChild(v,0);bool found;foreach(c;conditions)if(c==condition)found=true;
   if(found)continue;
   Fraction p;if(conditions.length>=6||!parse(condition,p)||p.denominator.length)return false;
   conditions~=condition;predicates~=p.numerator;
  }return true;
 }
 bool truth(Term t,out bool value){
  auto n=a.view(t);if(n.op==Op.boolLit){value=n.value!=0;return true;}
  if(n.op==Op.not_){if(!truth(a.viewChild(t,0),value))return false;value=!value;return true;}
  if(n.op==Op.nonzero||n.op==Op.builtin&&(n.value==Builtin.nonzeroN||n.value==Builtin.nonzeroZ||n.value==Builtin.nonzeroQ)){
   auto c=a.viewChild(t,0);foreach(i,v;conditions)if(c==v){value=(branch&(1u<<i))!=0;return true;}return false;
  }
  if(n.op==Op.and_||n.op==Op.or_){
   if(!truth(a.viewChild(t,0),value))return false;
   if(n.op==Op.and_&&!value||n.op==Op.or_&&value)return true;
   return truth(a.viewChild(t,1),value);
  }return false;
 }
 bool naturalPower(Fraction base,Term exponent,out Fraction result,uint depth){
  if(depth>128)throw new Limit;ring.budget.spend();
  // Canonical affine natural exponents keep q^(2*n) and (q^2)^n
  // together, including q=0 and the removable q^2=1 branch.
  Polynomial exponents;if(!ring.parse(exponent,exponents))return false;
  result=constant(Number(1));
  foreach(key,c;exponents){
   if(!c.im.zero||!c.re.small||c.re.integer<0||c.re.integer>uint.max)return false;
   auto scaled=power(base,cast(uint)c.re.integer);
   if(!key.length){result=mul(result,scaled);continue;}
   if(key.length!=2||key[1]!=1)return false;
   auto variable=a.at(key[0]);if(a.sort(variable)!=Sort.natural||a.view(variable).op!=Op.variable)return false;
   foreach(part;factorsOf(scaled))result=mul(result,powerAtom(part.base,variable,part.exponent));
  }
  return true;
 }
 // Treat a strictly total scalar function as an opaque field element.
 // Its internal identities are not assumed; partial arguments are rejected.
 // The Gamma function at a natural number plus a positive offset is
 // defined there, and an opaque element as well.
 bool total(Term t,uint depth=0){
  ring.budget.spend();if(depth>128)throw new Limit;
  auto n=a.view(t);if(a.isNumber(t)||n.op==Op.variable||definedAtom(a,t))return true;
  if(n.op!=Op.add&&n.op!=Op.mul&&n.op!=Op.pow&&n.op!=Op.conj&&n.op!=Op.abs&&
     !(n.op==Op.builtin&&builtinInfo(cast(Builtin)n.value).total))return false;
  foreach(i;0..n.arity)if(!total(a.viewChild(t,i),depth+1))return false;
  return true;
 }
 bool parse(Term t,out Fraction result,uint depth=0,bool invert=false){
  ring.budget.spend();if(depth>128)throw new Limit;
  if(!invert)if(auto found=t.id in memo){result=*found;return true;}
  auto n=a.view(t);
  if(n.op==Op.mask){
   bool v;if(!truth(a.viewChild(t,0),v))return false;
   if(!v){result=constant(Number(0));return !invert;}
   return parse(a.viewChild(t,1),result,depth+1,invert);
  }
  if(n.op==Op.builtin&&n.value>=Builtin.castNZ&&n.value<=Builtin.castRC)return parse(a.viewChild(t,0),result,depth+1,invert);
  if(n.op==Op.inv||n.op==Op.builtin&&n.value==Builtin.invQ){
   Fraction x;if(!parse(a.viewChild(t,0),x,depth+1,true))return false;
   if(invert)return inverse(x,result);result=x;return true;
  }
  bool sum=n.op==Op.add||n.op==Op.builtin&&(n.value==Builtin.addN||n.value==Builtin.addZ||n.value==Builtin.addQ);
  bool product=n.op==Op.mul||n.op==Op.builtin&&(n.value==Builtin.mulN||n.value==Builtin.mulZ||n.value==Builtin.mulQ);
  if(sum||product){
   Fraction x,y;if(!parse(a.viewChild(t,0),x,depth+1,invert&&product)||!parse(a.viewChild(t,1),y,depth+1,invert&&product))return false;
   result=sum?add(x,y):mul(x,y);if(invert&&sum)return inverse(result,result);
  }else if(n.op==Op.pow){
   Fraction base;if(!parse(a.viewChild(t,0),base,depth+1,invert))return false;result=power(base,cast(uint)n.value);
  }else if(n.op==Op.builtin&&n.value>=Builtin.powNN&&n.value<=Builtin.powCN){
   Fraction base;if(!parse(a.viewChild(t,0),base,depth+1,invert))return false;
   if(!naturalPower(base,a.viewChild(t,1),result,depth+1))return false;
  }else{
   Polynomial p;if(!ring.parse(t,p)){if(!total(t))return false;ring.put(p,[t.id,1].idup,Number(1));}result=clean(Fraction(p));if(invert)return inverse(result,result);
  }
  if(!invert)memo[t.id]=result;return true;
 }
 bool check(Term t){
  if(!collect(t))return false;
  foreach(bits;0..1u<<conditions.length){
   begin(bits);
   bool impossible;foreach(p;nonzeros)if(!reduce(p).length)impossible=true;
   foreach(p;equalities)if(p.length==1&&p.keys[0].length==0)impossible=true;
   if(impossible)continue;
   Fraction value;if(!parse(t,value)||value.numerator.length)return false;
  }return true;
 }
}

// The Gamma function at a positive rational literal, or at the cast of a
// natural variable plus one, in either order: defined at every value of the
// variable, and nowhere zero.
package bool gammaShiftAtom(Arena a,Term t){
 auto n=a.view(t);if(n.op!=Op.builtin||n.value!=Builtin.gammaR)return false;
 auto x=a.viewChild(t,0);if(a.isNumber(x)){auto v=a.number(x);return v.im.zero&&v.re>Rational(0);}
 if(a.view(x).op!=Op.add)return false;
 bool castNatural(Term u){
  foreach(f;[Builtin.castQR,Builtin.castZQ,Builtin.castNZ]){
   auto q=a.view(u);if(q.op!=Op.builtin||q.value!=f)return false;
   u=a.viewChild(u,0);
  }
  auto v=a.view(u);return v.op==Op.variable&&v.sort==Sort.natural;
 }
 bool positive(Term u){ if(!a.isNumber(u))return false;auto v=a.number(u);return v.im.zero&&v.re>Rational(0); }
 auto l=a.viewChild(x,0),r=a.viewChild(x,1);
 return castNatural(l)&&positive(r)||positive(l)&&castNatural(r);
}
// The square root of a nonnegative literal and the logarithm of a positive
// one: defined, and opaque.
package bool literalRootAtom(Arena a,Term t){
 auto n=a.view(t);if(n.op!=Op.builtin||n.value!=Builtin.sqrtR&&n.value!=Builtin.logR)return false;
 auto x=a.viewChild(t,0);if(!a.isNumber(x))return false;auto v=a.number(x);
 return v.im.zero&&(n.value==Builtin.sqrtR?v.re>=Rational(0):v.re>Rational(0));
}
package bool definedAtom(Arena a,Term t){ return gammaShiftAtom(a,t)||literalRootAtom(a,t); }
// Such an atom that is not zero: a square root of a positive literal, or the
// logarithm of one other than one.
package bool nonzeroRootAtom(Arena a,Term t){
 if(!literalRootAtom(a,t))return false;auto v=a.number(a.viewChild(t,0)).re;
 return v>Rational(0)&&(a.view(t).value==Builtin.sqrtR||v!=Rational(1));
}
bool rationalIdentityZero(Arena a,Term input,out Term[] conditions,bool grounds=false){
 try{auto checker=new Checker(a);checker.grounds=grounds;if(!checker.check(input))return false;conditions=checker.conditions;return true;}
 catch(Limit e){return false;}
}
