module functional_tests;
import qsym;
import qsym.binding;
import std.exception:enforce,assertThrown;
import std.file:write,mkdirRecurse;
import std.path:buildPath;
import std.stdio:writeln;
@safe:

private struct Case{ string name,source,expected,variables; bool domain; }
private Case[] cases(){
	return [
		Case("RebuiltVector","λ(s:ℝ^2).(get(s,0),get(s,1))","λ(s:ℝ^2). s"),
		Case("RebuiltVectorPartial","λ(f:ℕ→ℕ^2).(get(f(1),0),get(f(1),1))","λ(f:ℕ→ℕ^2). f(1)"),
		Case("RebuiltVectorReordered","λ(s:ℝ^2).(get(s,1),get(s,0))","λ(s:ℝ^2). (get(s,1),get(s,0))"),
		Case("RebuiltTuple","λ(s:ℕ×𝔹).(get(s,0),get(s,1))","λ(s:ℕ×𝔹). s"),
		Case("RebuiltTupleThree","λ(s:ℕ×𝔹×ℝ).(get(s,0),get(s,1),get(s,2))","λ(s:ℕ×𝔹×ℝ). s"),
		Case("RebuiltTupleTailThree","λ(s:ℕ×𝔹×ℝ).(get(s,0)+1,get(s,1),get(s,2))","λ(s:ℕ×𝔹×ℝ). (((get(s,0))+1,get(s,1),get(s,2)):ℕ×𝔹×ℝ)"),
		Case("RebuiltTupleRetry","(μ₀(f:ℕ×ℝ→Distribution(ℝ)).λ(s:ℕ×ℝ).1/3·δ(get(s,1))+2/3·bindD(f(get(s,0),get(s,1)),λ(x:ℝ).δ(2·x-x)))(1,7)","δ(7:ℝ)"),
		Case("MixedCarrierRetry","μ(d:Distribution(ℝ)).1/3·δ(2:ℝ)+2/3·bindD(bindD(d,λ(x:ℝ).δ(0<x)),λ(p:𝔹).if p then δ(2:ℝ) else δ(-1:ℝ))","δ(2:ℝ)"),
		Case("VectorCall","λ(f:ℕ^2→ℕ). f((1,2))","λ(f:ℕ^2→ℕ). f(1,2)"),
		Case("SingletonCall","λ(f:ℕ^1→ℕ). f((1,))","λ(f:ℕ^1→ℕ). f(1,)"),
		Case("TupleCall","λ(f:ℕ×𝔹→ℝ). f((1,true))","λ(f:ℕ×𝔹→ℝ). f(1,true)"),
		Case("LambdaTupleCall","(λ(x:ℕ^2). get(x,1))(1,2)","2"),
		Case("Curried","(λ(a:ℕ). λ(b:ℕ). a+b)(1)(2)","3"),
		Case("TotalIndicatorProduct","λ(p:𝔹).λ(x:ℝ).mulR([p],x^2+1)","λ(p:𝔹). λ(x:ℝ). [p]·(x^2+1)"),
		Case("OpaqueIndicatorArgument","λ(h:ℕ→ℝ).λ(x:ℝ).mulR([x≠1],h(0))","λ(h:ℕ→ℝ). λ(x:ℝ). mulR(h(0),[x≠1])"),
		Case("OpaqueIndicatorTest","λ(h:ℕ→𝔹).λ(x:ℝ).mulR([h(0)],x)","λ(h:ℕ→𝔹). λ(x:ℝ). [h(0)]·x"),
		// Guards test success through conjunction. Missing and false still differ in the controls.
		Case("GuardHeldPair","λ(f:ℕ→𝔹).λ(g:ℕ→𝔹).guard(holds(f(1))∧holds(g(2)),(3:ℕ))","λ(f:ℕ→𝔹). λ(g:{g:ℕ→𝔹 | f(1)∧g(2)}). 3"),
		Case("GuardHeldRight","λ(f:ℕ→𝔹).λ(g:ℕ→𝔹).guard(f(1)∧holds(g(2)),(3:ℕ))","λ(f:ℕ→𝔹). λ(g:{g:ℕ→𝔹 | f(1)∧g(2)}). 3"),
		Case("GuardHeldNested","λ(f:ℕ→𝔹).λ(g:ℕ→𝔹).guard(holds(f(1))∧(g(2)∧holds(f(3))),(3:ℕ))","λ(f:ℕ→𝔹). λ(g:{g:ℕ→𝔹 | f(1)∧(g(2)∧f(3))}). 3"),
		Case("GuardHeldOr","λ(f:ℕ→𝔹).λ(g:ℕ→𝔹).guard(holds(f(1))∨holds(g(2)),(3:ℕ))","λ(f:ℕ→𝔹). λ(g:{g:ℕ→𝔹 | (holds(f(1)))∨(holds(g(2)))}). 3"),
		Case("GuardHeldNot","λ(f:ℕ→𝔹).λ(g:ℕ→𝔹).guard(¬holds(f(1))∧holds(g(2)),(3:ℕ))","λ(f:ℕ→𝔹). λ(g:{g:ℕ→𝔹 | ¬(holds(f(1)))∧g(2)}). 3"),
		Case("MaskHeldPair","λ(f:ℕ→𝔹).λ(g:ℕ→𝔹).[holds(f(1))∧holds(g(2))]·(3:ℕ)","λ(f:ℕ→𝔹). λ(g:ℕ→𝔹). ([(holds(f(1)))∧(holds(g(2)))]·3:ℕ)"),
		Case("HoldsMissingTrueArm","λ(p:𝔹).holds(if p then undefined(𝔹) else true)","λ(p:𝔹). ¬p"),
		Case("HoldsMissingFalseArm","λ(p:𝔹).holds(if p then true else undefined(𝔹))","λ(p:𝔹). p"),
		Case("HoldsMissingPartialTest","λ(h:ℕ→𝔹).holds(if h(4) then undefined(𝔹) else true)","λ(h:ℕ→𝔹). holds(¬h(4))"),
		Case("HoldsMissingTest","holds(if undefined(𝔹) then true else undefined(𝔹))","false"),
		Case("DefinedFalseArm","defined(if false then undefined(𝔹) else false)","true"),
		Case("Ascii","(lambda(a:Nat).lambda(b:Nat).a+b)(1)(2)","3"),
		Case("Shadow","(λ(n:ℕ). λ(n:ℕ). n)(1)(2)","2"),
		Case("Capture","(λ(y:ℝ). λ(x:ℝ). y+x)(x)(2)","x+2"),
		Case("StrictRecursiveArgument","λ(f:ℕ→ℕ).(μ(g:ℕ→ℕ).λ(n:ℕ).if n=0 then 1 else f(g(n sub 1)))(2)","λ(f:ℕ→ℕ). f(f(1))"),
		Case("StrictRecursiveCallback","((μ(s:ℕ→(Unit→ℕ)).λ(n:ℕ).if n=0 then (λ(x:Unit).(0:ℕ)) else (λ(prev:Unit→ℕ).λ(x:Unit).prev(x)+1)(s(n sub 1)))(4))(())","4"),
		Case("StrictRecursiveCallee","((μ(s:ℕ→(ℕ→ℕ)).λ(n:ℕ).if n=0 then (λ(x:ℕ).x) else (λ(v:ℕ).λ(x:ℕ).v+x)((s(n sub 1))(1)))(3))(2)","5"),
		Case("HigherOrder","(λ(f:ℕ→ℕ). f(2))(λ(n:ℕ). n+1)","3"),
		Case("ArrowAscription","((λ(n:ℕ). n):ℕ→ℝ)(2)","2"),
		Case("BoolArgument","(λ(p:𝔹). if p then 1 else 2)(false)","2"),
		Case("DecimalBody","(λ(x:ℝ).2.5)(0)","5/2"),
		Case("LeadingDecimal","(λ(x:ℝ). .5)(0)","1/2"),
		Case("AffineReassociate","λ(v:ℕ^3).(get(v,0)+get(v,1))+get(v,2)=get(v,0)+(get(v,1)+get(v,2))","λ(v:ℕ^3). true"),
		Case("AffineDistribute","2*(get(v,0)+get(v,1))=get(v,1)*2+2*get(v,0)","true","v:ℕ^2"),
		Case("AffineStrict","get(v,0)<get(v,1)+get(v,0)+1","true","v:ℕ^2"),
		Case("AffineNonStrict","get(v,0)≤get(v,1)+get(v,0)","true","v:ℕ^2"),
		Case("AffineIntegerCast","toℤ(get(v,0))+j<j-1","false","v:ℕ^2,j:ℤ"),
		Case("AffineDisequality","get(v,0)+get(v,1)+1≠get(v,1)+get(v,0)","true","v:ℕ^2"),
		Case("AffinePartial","λ(h:ℕ→ℕ). h(1)+2<h(1)+1","λ(h:{h:ℕ→ℕ | (1∈domain(h))}). false"),
		Case("AffineUnordered","get(v,0)<get(v,1)+get(v,0)","(get(v,1))≠0","v:ℕ^2"),
		Case("AffineSigned","0≤get(v,0)+get(v,1)","0≤(get(v,0))+(get(v,1))","v:ℤ^2"),
		Case("ProjectPairFirst","λ(n:ℕ).get((n,true),0)","λ(n:ℕ). n"),
		Case("ProjectPairMissingTail","λ(n:ℕ).get((n,undefined(𝔹)),0)","λ(n:ℕ). undefined(ℕ)"),
		Case("ProjectPairMissingHead","λ(p:𝔹).get((undefined(ℕ),p),1)","λ(p:𝔹). undefined(𝔹)"),
		Case("ProjectPairCaptured","λ(h:ℕ→𝔹).get((7,h(2)),0)","λ(h:{h:ℕ→𝔹 | (2∈domain(h))}). 7"),
		Case("ProjectPairSourceDomain","λ(h:ℕ→ℕ×𝔹).defined(get(h(1),0))","λ(h:ℕ→ℕ×𝔹). (1∈domain(h))"),
		Case("PartialApplication","(λ(a:ℕ). λ(b:ℕ). a+b)(1)"),
		Case("RepeatedFactorSign","λ(h:ℕ→ℝ). λ(b:ℝ). -(h(0)·h(0))","λ(h:ℕ→ℝ). λ(b:ℝ). -h(0)^2"),
		Case("RepeatedFactorSignEven","λ(h:ℕ→ℝ). λ(b:ℝ). b-h(0)·h(0)·h(0)·h(0)","λ(h:ℕ→ℝ). λ(b:ℝ). -h(0)^4+b"),
		// The arithmetic of a nested function that reads an outer scalar.
		Case("NestedSquare","λ(a:ℝ). λ(b:ℝ). -(a·a)","λ(a:ℝ). λ(b:ℝ). -a^2"),
		Case("NestedPower","λ(a:ℝ). λ(b:ℝ). b-a·a·a·a","λ(a:ℝ). λ(b:ℝ). -a^4+b"),
		Case("NestedCancel","λ(a:ℝ). λ(b:ℝ). a·b-b·a","λ(a:ℝ). λ(b:ℝ). (0:ℝ)"),
		Case("NestedCollect","λ(a:ℝ). λ(b:ℝ). 2·a-a+b","λ(a:ℝ). λ(b:ℝ). a+b"),
		Case("NestedComplement","λ(a:ℝ). λ(b:ℝ). [a<b]+[¬(a<b)]","λ(a:ℝ). λ(b:ℝ). (1:ℝ)"),
		// Sums up to a bound whose summands are sums that stay together: their
		// parts are not taken apart, so the summand is not gathered again.
		Case("RangeSumReciprocalConstant","λ(n:ℕ). ∑(x:ℕ). [x<n]·(((x+1)⁻¹+1:ℝ))","λ(n:ℕ). (∑(x:ℕ). [x<n]·(((x+1)⁻¹:ℝ)))+n"),
		Case("RangeSumReciprocalLinear","λ(n:ℕ). ∑(x:ℕ). [x<n]·(x+1+(x+1)⁻¹)","λ(n:ℕ). (∑(x:ℕ). [x<n]·((x+1)⁻¹))+(1/2·n+1/2)·n"),
		Case("RangeSumReciprocalDifference","λ(n:ℕ). ∑(x:ℕ). [x<n]·(((x+1)⁻¹-(x+2)⁻¹:ℝ))","λ(n:ℕ). (-(n+1)⁻¹+1:ℝ)"),
		Case("NestedRangeSum","λ(c:ℝ). λ(n:ℕ). ∑(x:ℕ). [x<n]·(c·x)","λ(c:ℝ). λ(n:ℕ). (c·(1/2)·n-c·(1/2))·n"),
		Case("NestedDeep","λ(a:ℝ). λ(b:ℝ). λ(c:ℝ). a·c-c·a+b","λ(a:ℝ). λ(b:ℝ). λ(c:ℝ). b"),
		Case("LimitAscii","lim[x->inf] exp(-x)","0"),
		Case("LimitBinderName","λ(a:ℝ). lim[t→-∞] a·t","λ(a:ℝ). lim[t→-∞] a·t"),
		Case("LimitApplied","(λ(c:ℝ). lim[x→∞] c+exp(-x))(2)","2"),
		Case("LimitScaleDomain","lim[x→∞] exp(-x)/a","a≠0","",true),
		Case("LimitSymbolicFunction","lim[x→∞] f(x)","lim[x→∞] f(x)","f:ℝ→ℝ"),
		Case("LimitInProduct","2·lim[x→∞] sin(x)","2·(lim[x→∞] sin(x))"),
		Case("PartialBooleanAndTrue","λ(h:ℕ→𝔹). h(0)∧true","λ(h:ℕ→𝔹). h(0)"),
		Case("PartialBooleanOrFalse","λ(h:ℕ→𝔹). h(0)∨false","λ(h:ℕ→𝔹). h(0)"),
		Case("PartialBooleanAndFalse","λ(h:ℕ→𝔹). h(0)∧false","λ(h:{h:ℕ→𝔹 | (0∈domain(h))}). false"),
		Case("PartialBooleanOrTrue","λ(h:ℕ→𝔹). h(0)∨true","λ(h:{h:ℕ→𝔹 | (0∈domain(h))}). true"),
		Case("PartialBooleanAndMissing","λ(h:ℕ→𝔹). h(0)∧undefined(𝔹)","λ(h:{h:ℕ→𝔹 | ¬h(0)}). false"),
		Case("PartialBooleanOrMissing","λ(h:ℕ→𝔹). h(0)∨undefined(𝔹)","λ(h:{h:ℕ→𝔹 | h(0)}). true"),
		Case("PartialBooleanLeftMissing","undefined(𝔹)∨true","undefined(𝔹)"),
		Case("PartialBooleanSkippedRight","false∧undefined(𝔹)","false"),
		Case("RestrictedCallSequence","λ(h:ℕ→ℝ).μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then 7 else f(seq(h(n),n))","λ(h:ℕ→ℝ). λ(n:{n:ℕ | n=0}). (7:ℝ)"),
		Case("RestrictedCallNested","λ(h:ℕ→𝔹).μ(f:ℕ→ℝ).λ(n:ℕ).if h(n) then 2 else f(guard(h(0),seq(h(1),guard(h(2),n))))","λ(h:ℕ→𝔹). λ(n:{n:ℕ | h(n)}). (2:ℝ)"),
		Case("RestrictedCallRootCall","μ(f:ℕ→ℝ).λ(n:ℕ).f(guard(n≠0,n))","λ(n:ℕ). undefined(ℝ)"),
		Case("RestrictedCallMissing","μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then 8 else f(undefined(ℕ))","λ(n:{n:ℕ | n=0}). (8:ℝ)"),
		Case("RestrictedCallPairBranch","λ(h:ℕ→𝔹).μ(f:(ℕ×𝔹)→ℝ).λ(t:ℕ×𝔹).if get(t,1) then get(t,0) else f(if h(0) then t else guard(h(1),t))","λ(h:ℕ→𝔹). λ(t:{t:ℕ×𝔹 | get(t,1)}). ((get(t,0)):ℝ)"),
		Case("RestrictedCallStateChanges","(μ(f:ℕ→ℕ).λ(n:ℕ).if n=0 then 7 else f(guard(n≠0,n sub 1)))(2)","7"),
		Case("RestrictedCallOneBranchChanges","(μ(f:ℕ→ℕ).λ(n:ℕ).if n=0 then 7 else f(if n=1 then 0 else n sub 1))(2)","7"),
		Case("RestrictedCallRecursiveTest","(μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then 9 else f(guard(f(n)<4,n)))(0)","9"),
		Case("StrictMissingGuard","λ(h:ℕ→𝔹).guard(h(0),undefined(ℝ))","λ(h:ℕ→𝔹). undefined(ℝ)"),
		Case("StrictMissingSequence","λ(h:ℕ→ℝ).seq(h(0),undefined(ℕ))","λ(h:ℕ→ℝ). undefined(ℕ)"),
		Case("StrictMissingPairLeft","λ(h:ℕ→𝔹).((undefined(ℝ),h(0)):ℝ×𝔹)","λ(h:ℕ→𝔹). undefined(ℝ×𝔹)"),
		Case("StrictMissingPairRight","λ(h:ℕ→ℝ).((h(0),undefined(𝔹)):ℝ×𝔹)","λ(h:ℕ→ℝ). undefined(ℝ×𝔹)"),
		Case("StrictMissingVectorHead","λ(h:ℕ→ℝ).((undefined(ℝ),h(0)):ℝ^2)","λ(h:ℕ→ℝ). undefined(ℝ^2)"),
		Case("StrictMissingVectorTail","λ(h:ℕ→ℝ).((h(0),undefined(ℝ)):ℝ^2)","λ(h:ℕ→ℝ). undefined(ℝ^2)"),
		Case("StrictMissingFirst","get(undefined(ℝ×𝔹),0)","undefined(ℝ)"),
		Case("StrictMissingSecond","get(undefined(ℝ×𝔹),1)","undefined(𝔹)"),
		Case("StrictMissingPresentSibling","λ(h:ℕ→𝔹).defined(((undefined(ℝ),h(0)):ℝ×𝔹))","λ(h:ℕ→𝔹). false"),
		Case("StrictMissingZeroMaskControl","λ(p:𝔹).[false]·guard(p,undefined(ℝ))","λ(p:𝔹). (0:ℝ)"),
		Case("StrictMissingMissingPredicateControl","λ(h:ℕ→𝔹).if h(0) then undefined(ℝ) else 1","λ(h:{h:ℕ→𝔹 | ¬h(0)}). (1:ℝ)"),
		Case("PointwiseFixBoth","μ(f:ℕ→ℝ).λ(n:ℕ).if n<3 then f(n)+f(n) else n","λ(n:{n:ℕ | 3≤n}). (n:ℝ)"),
		Case("PointwiseFixPredicate","μ(f:ℕ→𝔹).λ(n:ℕ). n=0∨f(n)","λ(n:{n:ℕ | n=0}). true"),
		Case("PointwiseFixConjunction","μ(f:ℕ→𝔹).λ(n:ℕ). n≠0∧f(n)","λ(n:{n:ℕ | n=0}). false"),
		Case("PointwiseFixMask","μ(f:ℕ→ℝ).λ(n:ℕ).[n≠0]·f(n)","λ(n:{n:ℕ | n=0}). (0:ℝ)"),
		Case("PointwiseFixGuard","μ(f:ℕ→ℝ).λ(n:ℕ).guard(n≠0,f(n))","λ(n:ℕ). undefined(ℝ)"),
		Case("PointwiseFixPair","μ(f:(ℕ×𝔹)→ℝ).λ(t:ℕ×𝔹).if get(t,1) then get(t,0) else f(t)","λ(t:{t:ℕ×𝔹 | get(t,1)}). ((get(t,0)):ℝ)"),
		Case("PointwiseFixReal","μ(f:ℝ→ℝ).λ(x:ℝ).if x<0 then sin(x) else f(x)","λ(x:{x:ℝ | x<0}). sin(x)"),
		Case("PointwiseFixShiftControl","(μ(f:ℕ→ℕ).λ(n:ℕ).if n=0 then 7 else f(n sub 1))(2)","7"),
		Case("MissingChoiceReal","λ(p:𝔹).λ(y:ℝ).[p]·y+[¬p]·undefined(ℝ)","λ(p:𝔹). λ(y:{y:ℝ | p}). y"),
		Case("MissingChoiceReversed","λ(p:𝔹).λ(y:ℝ).[¬p]·undefined(ℝ)+[p]·y","λ(p:𝔹). λ(y:{y:ℝ | p}). y"),
		Case("MissingChoiceNegative","λ(p:𝔹).λ(y:ℝ).[¬p]·y+[p]·undefined(ℝ)","λ(p:𝔹). λ(y:{y:ℝ | ¬p}). y"),
		Case("MissingChoiceNatural","λ(p:𝔹).λ(y:ℕ).[p]·y+[¬p]·undefined(ℕ)","λ(p:𝔹). λ(y:{y:ℕ | p}). y"),
		Case("MissingChoiceInteger","λ(p:𝔹).λ(y:ℤ).[p]·y+[¬p]·undefined(ℤ)","λ(p:𝔹). λ(y:{y:ℤ | p}). y"),
		Case("MissingChoiceRational","λ(p:𝔹).λ(y:ℚ).[p]·y+[¬p]·undefined(ℚ)","λ(p:𝔹). λ(y:{y:ℚ | p}). y"),
		Case("MissingChoiceComplex","λ(p:𝔹).λ(y:ℂ).[p]·y+[¬p]·undefined(ℂ)","λ(p:𝔹). λ(y:{y:ℂ | p}). y"),
		Case("MissingChoicePartialPredicate","λ(h:ℕ→𝔹).λ(y:ℝ).[h(0)]·y+[¬h(0)]·undefined(ℝ)","λ(h:ℕ→𝔹). λ(y:{y:ℝ | h(0)}). y"),
		Case("MissingChoiceNowhere","λ(h:ℕ→ℝ).(λ(x:ℝ).undefined(ℝ))(h(0))","λ(h:ℕ→ℝ). undefined(ℝ)"),
		Case("MissingChoiceOneSided","λ(p:𝔹).λ(q:𝔹).[p]·1+[q]·undefined(ℝ)","λ(p:𝔹). λ(q:{q:𝔹 | ¬q}). [p]"),
		Case("FlatFixedIdentity","μ(x:ℝ).x","undefined(ℝ)"),
		Case("FlatFixedConstant","μ(x:ℝ).7","7"),
		Case("FlatFixedStrict","μ(x:ℝ).x+1","undefined(ℝ)"),
		Case("FlatFixedInactive","μ(x:ℝ).[false]·x","0"),
		Case("FlatFixedChosen","μ(x:ℝ).if a<0 then 7 else x","guard(a<0,(7:ℝ))"),
		Case("FlatFixedReverse","μ(x:ℝ).if a<0 then x else b","guard(0≤a,b)"),
		Case("FlatFixedPartial","λ(h:ℕ→ℝ).μ(x:ℝ).if a<0 then h(0) else x","λ(h:{h:ℕ→ℝ | a<0}). h(0)"),
		Case("FlatFixedNested","μ(x:ℝ).if a<0 then (μ(y:ℝ).if b<0 then 4 else y) else x","guard(a<0∧b<0,(4:ℝ))"),
		Case("FlatFixedBoolean","μ(p:𝔹). false∧p","false"),
		Case("FlatFixedBooleanStrict","μ(p:𝔹). ¬p","undefined(𝔹)"),
		Case("FlatFixedState","λ(n:ℕ).μ(k:ℕ).if n=0 then 3 else k+1","λ(n:{n:ℕ | n=0}). 3"),
		Case("FlatFixedComplex","μ(z:ℂ).if a<0 then complex(1,2) else conj(z)","guard(a<0,1+2·ⅈ)"),
		Case("FlatFixedTuple","μ(t:ℝ×𝔹).if a<0 then ((1:ℝ),true) else t","guard(a<0,(((1:ℝ),true):ℝ×𝔹))"),
		Case("FlatFixedVector","μ(v:ℝ^2).if a<0 then ((1:ℝ),(2:ℝ)) else v","guard(a<0,((1:ℝ),(2:ℝ)))"),
		Case("FlatFixedPairStrict","μ(t:ℝ×𝔹).((1:ℝ),get(t,1))","undefined(ℝ×𝔹)"),
		Case("FlatFixedUnit","μ(u:Unit).u","undefined(Unit)"),
		Case("FlatFixedUnitInput","(μ(f:Unit→ℝ).λ(u:Unit).if a<0 then 7 else f(u))(())","guard(a<0,(7:ℝ))"),
		Case("FlatFixedAbsentInput","(μ(f:Unit→ℝ).λ(u:Unit).3)(undefined(Unit))","undefined(ℝ)"),
		Case("FunctionBody","λ(x:ℝ). x/x"),
		Case("GlobalBodyDomain","λ(x:ℝ). y/y","","y:ℝ"),
		Case("FunctionValueDefined","defined(λ(x:ℝ). 1/x)","true"),
		Case("LambdaDomain","λ(x:ℝ). 1/x","","",true),
		Case("LambdaDomainZero","0∈domain(λ(x:ℝ). 1/x)","false"),
		Case("LambdaDomainOne","1∈domain(λ(x:ℝ). 1/x)","true"),
		Case("ApplicationDomainRootMissing","(λ(y:ℝ).0*sqrt(y-1))(0)","undefined(ℝ)"),
		Case("ApplicationDomainRootEndpoint","(λ(y:ℝ).0*sqrt(y-1))(1)","0"),
		Case("ApplicationDomainReciprocalMissing","(λ(y:ℝ).0*(1/y))(0)","undefined(ℝ)"),
		Case("ApplicationDomainReciprocalRegular","(λ(y:ℝ).0*(1/y))(2)","0"),
		Case("ApplicationDomainFalseMask","(λ(y:ℝ).[0<y]*(1/y))(0)","0"),
		Case("ApplicationDomainTrueMask","defined((λ(y:ℝ).[0≤y]*(1/y))(0))","false"),
		Case("ApplicationDomainArgumentMissing","(λ(y:ℝ).(0:ℝ))(undefined(ℝ))","undefined(ℝ)"),
		Case("ApplicationDomainRootDefined","defined((λ(y:ℝ).0*sqrt(y-1))(0))","false"),
		Case("ApplicationDomainNestedSum","(1:ℝ)+(λ(y:ℝ).0*(1/y))(0)","undefined(ℝ)"),
		Case("ApplicationDomainTwoApplications","(λ(y:ℝ).0*sqrt(y-1))((λ(y:ℝ).y)(0))","undefined(ℝ)"),
		Case("ApplicationDomainSymbolic","(λ(y:ℝ).0*(1/y))((x:ℝ))","guard(x≠0,(0:ℝ))"),
		Case("ApplicationDomainReapplied","(λ(f:ℝ→ℝ). f(0))((λ(y:ℝ).0*(1/y)))","undefined(ℝ)"),
		Case("ActiveGuardPredicate","λ(p:𝔹).λ(q:𝔹).λ(z:ℝ).[p]·([guard(p,q)]·z+[guard(p,false)]·guard(p,z))","λ(p:𝔹). λ(q:𝔹). λ(z:ℝ). [p∧q]·z"),
		Case("OpenBoundaryZero","λ(h:ℕ→ℝ).[h(0)≤h(1)]·guard(h(0)<h(1),(0:ℝ))","λ(h:{h:ℕ→ℝ | h(0)≠h(1)}). (0:ℝ)"),
		Case("OpenBoundaryRegular","λ(x:ℝ). [x≤1]·guard(x<1,x+2)","λ(x:{x:ℝ | x≠1}). [x<1]·(x+2)"),
		Case("OpenBoundaryZeroReal","λ(x:ℝ). [x≤1]·guard(x<1,(0:ℝ))","λ(x:{x:ℝ | x≠1}). (0:ℝ)"),
		Case("OpenBoundaryPayloadHole","λ(x:ℝ). [x≤1]·guard(x<1,1/x)","λ(x:{x:ℝ | x≠1}). [x<1]·x⁻¹"),
		Case("OpenBoundaryMissingPayload","λ(h:ℕ→ℝ).[h(0)≤h(1)]·guard(h(0)<h(1),undefined(ℝ))","λ(h:{h:ℕ→ℝ | h(1)<h(0)}). (0:ℝ)"),
		Case("OpenBoundaryLowerAt","(λ(x:ℝ). [x≤1]·guard(x<1,1/x))(0)","0⁻¹"),
		Case("OpenBoundaryAt","(λ(x:ℝ). [x≤1]·guard(x<1,1/x))(1)","undefined(ℝ)"),
		Case("OpenBoundaryAbove","(λ(x:ℝ). [x≤1]·guard(x<1,1/x))(2)","0"),
		Case("OpenBoundaryActive","(λ(x:ℝ). [x≤1]·guard(x<1,1/x))(1/2)","2"),
		Case("OpenBoundaryMissingLeft","(λ(h:ℕ→ℝ).[h(0)≤h(1)]·guard(h(0)<h(1),(0:ℝ)))(λ(n:ℕ).undefined(ℝ))","undefined(ℝ)"),
		Case("OpenBoundaryReversed","λ(h:ℕ→ℝ).[h(0)≤h(1)]·guard(h(1)<h(0),h(2))","λ(h:{h:ℕ→ℝ | h(1)<h(0)}). (0:ℝ)"),
		Case("OpenBoundaryDifferent","λ(h:ℕ→ℝ).[h(0)≤h(1)]·guard(h(0)<h(2),h(2))","λ(h:ℕ→ℝ). [h(0)≤h(1)]·(guard(h(0)<h(2),h(2)))"),
		Case("OrderedMaskWeak","λ(h:ℕ→ℝ).[h(0)<h(1)]·guard(h(0)≤h(1),h(2))","λ(h:ℕ→ℝ). [h(0)<h(1)]·h(2)"),
		Case("OrderedMaskLtLeft","λ(h:ℕ→ℝ).[h(0)<h(1)]·guard(defined(h(0)),h(2))","λ(h:ℕ→ℝ). [h(0)<h(1)]·h(2)"),
		Case("OrderedMaskLtRight","λ(h:ℕ→ℝ).[h(0)<h(1)]·guard(defined(h(1)),h(2))","λ(h:ℕ→ℝ). [h(0)<h(1)]·h(2)"),
		Case("OrderedMaskLeLeft","λ(h:ℕ→ℝ).[h(0)≤h(1)]·guard(defined(h(0)),h(2))","λ(h:ℕ→ℝ). [h(0)≤h(1)]·h(2)"),
		Case("OrderedMaskLeRight","λ(h:ℕ→ℝ).[h(0)≤h(1)]·guard(defined(h(1)),h(2))","λ(h:ℕ→ℝ). [h(0)≤h(1)]·h(2)"),
		Case("OrderedMaskConjunction","λ(h:ℕ→ℝ).[h(0)<h(1)∧h(1)<h(2)]·guard(h(1)≤h(2),h(3))","λ(h:ℕ→ℝ). [h(0)<h(1)∧h(1)<h(2)]·h(3)"),
		Case("OrderedMaskSums","λ(h:ℕ→ℝ).[h(0)<h(1)]·(guard(h(0)≤h(1),h(2))+guard(defined(h(1)),h(3)))","λ(h:ℕ→ℝ). [h(0)<h(1)]·(h(2)+h(3))"),
		Case("OrderedMaskConverse","λ(h:ℕ→ℝ).[h(0)≤h(1)]·guard(h(0)<h(1),h(2))","λ(h:{h:ℕ→ℝ | h(0)≠h(1)}). [h(0)<h(1)]·h(2)"),
		Case("OrderedMaskReversed","λ(h:ℕ→ℝ).[h(0)<h(1)]·guard(h(1)≤h(0),h(2))","λ(h:{h:ℕ→ℝ | h(1)≤h(0)}). (0:ℝ)"),
		Case("OrderedMaskUnrelated","λ(h:ℕ→ℝ).[h(0)<h(1)]·guard(defined(h(2)),h(0))","λ(h:ℕ→ℝ). [h(0)<h(1)]·(guard((2∈domain(h)),h(0)))"),
		Case("OrderedMaskDisjunction","λ(h:ℕ→ℝ).[h(0)<h(1)∨h(1)<h(2)]·guard(h(0)≤h(1),h(3))","λ(h:ℕ→ℝ). [h(0)<h(1)∨h(1)<h(2)]·(guard(h(0)≤h(1),h(3)))"),
		Case("OrderedMaskEqualAt","(λ(h:ℕ→ℝ).[h(0)≤h(1)]·guard(h(0)<h(1),h(2)))(λ(n:ℕ).(1:ℝ))","undefined(ℝ)"),
		Case("OrderedMaskMissing","(λ(h:ℕ→ℝ).[h(0)<h(1)]·guard(h(0)≤h(1),h(2)))(λ(n:ℕ).undefined(ℝ))","undefined(ℝ)"),
		Case("ActiveGuardConjLeft","λ(p:𝔹).λ(q:𝔹).λ(z:ℝ).[p∧q]·(guard(p,z)+1)","λ(p:𝔹). λ(q:𝔹). λ(z:ℝ). [p∧q]·(z+1)"),
		Case("ActiveGuardConjRight","λ(p:𝔹).λ(q:𝔹).λ(z:ℝ).[p∧q]·(guard(q,z)+1)","λ(p:𝔹). λ(q:𝔹). λ(z:ℝ). [p∧q]·(z+1)"),
		Case("ActiveGuardRepeated","λ(p:𝔹).λ(q:𝔹).λ(z:ℝ).[p]·(guard(p,z)*guard(p,z)+guard(p,z))","λ(p:𝔹). λ(q:𝔹). λ(z:ℝ). [p]·(z^2+z)"),
		Case("ActiveGuardPartialTest","λ(h:ℕ→𝔹).λ(z:ℝ).[h(0)]·([guard(h(0),h(1))]·z)","λ(h:ℕ→𝔹). λ(z:ℝ). [h(0)]·([h(1)]·z)"),
		Case("ActiveGuardDifferent","λ(p:𝔹).λ(q:𝔹).λ(z:ℝ).[p]·([guard(q,false)]·z)","λ(p:𝔹). λ(q:𝔹). λ(z:{z:ℝ | ¬p∨q}). (0:ℝ)"),
		Case("ActiveGuardDisjunction","λ(p:𝔹).λ(q:𝔹).λ(z:ℝ).[p∨q]·guard(p,z)","λ(p:𝔹). λ(q:𝔹). λ(z:ℝ). [p∨q]·(guard(p,z))"),
		Case("ActiveGuardMaskedMissing","λ(h:ℕ→𝔹).λ(z:ℝ).[h(0)]·([guard(h(0),h(1))]·guard(h(1),z))","λ(h:ℕ→𝔹). λ(z:ℝ). [h(0)]·([h(1)]·z)"),
		// A comparison of naturals that holds makes either side defined, and a
		// guard by a conjunction loses the conjuncts that the mask implies.
		Case("ActiveGuardNaturalBound","λ(n:ℕ).λ(p:ℕ×ℝ).[¬(n≤get(p,0))]·guard(defined(n),get(p,1)+(n sub get(p,0)))","λ(n:ℕ). λ(p:ℕ×ℝ). [(get(p,0))<n]·((get(p,1))+(n sub (get(p,0))))"),
		Case("ActiveGuardConjunct","λ(n:ℕ).λ(p:ℕ×ℝ).[¬(n≤get(p,0))]·guard(defined(n)∧defined(n sub get(p,0)),get(p,1))","λ(n:ℕ). λ(p:ℕ×ℝ). [(get(p,0))<n]·(get(p,1))"),
		Case("ActiveGuardConjunctKept","λ(n:ℕ).λ(p:ℕ×ℝ).[¬(n≤get(p,0))]·guard(defined(n)∧get(p,1)>0,get(p,1))","λ(n:ℕ). λ(p:ℕ×ℝ). [(get(p,0))<n]·(guard(0<(get(p,1)),get(p,1)))"),
		Case("ActiveGuardFalseUndefined","(λ(p:𝔹). [p]·guard(p,undefined(ℝ)))(false)","0"),
		Case("ActiveGuardTrueUndefined","(λ(p:𝔹). [p]·guard(p,undefined(ℝ)))(true)","undefined(ℝ)"),
		Case("ActiveGuardMissingPredicate","(λ(p:𝔹). [p]·guard(p,(3:ℝ)))(undefined(𝔹))","undefined(ℝ)"),
		Case("ActiveGuardDifferentAt","(λ(p:𝔹).λ(q:𝔹).λ(z:ℝ).[p]·([guard(q,false)]·z))(true)(false)(1)","undefined(ℝ)"),
		Case("ActiveGuardOrAt","(λ(p:𝔹).λ(q:𝔹).λ(z:ℝ).[p∨q]·guard(p,z))(false)(true)(1)","undefined(ℝ)"),
		Case("QuotientDomainZero","0∈domain(λ(x:ℝ). x/x)","false"),
		Case("QuotientDomainOne","1∈domain(λ(x:ℝ). x/x)","true"),
		Case("UndefinedArgument","(λ(x:ℝ).0)(1/0)","undefined(ℕ)"),
		Case("UndefinedArgumentDomain","(λ(x:ℝ).0)(1/0)","false","",true),
		Case("MaskedArgument","(λ(x:ℝ).0)([false]*(1/0))","0"),
		Case("NaturalPartiality","(λ(n:ℕ). n sub 1)(0)","false","",true),
		Case("NaturalSubtraction","(λ(n:ℕ). n sub 1)(2)","1"),
		Case("GuardVectorLeft","λ(n:ℕ).(guard(n≠0,1),2)","λ(n:{n:ℕ | n≠0}). (1,2)"),
		Case("GuardVectorRight","λ(n:ℕ).(1,guard(n≠0,2))","λ(n:{n:ℕ | n≠0}). (1,2)"),
		Case("GuardVectorShared","λ(n:ℕ).(guard(n≠0,1),guard(n≠0,2))","λ(n:{n:ℕ | n≠0}). (1,2)"),
		Case("GuardVectorNested","λ(n:ℕ).((guard(n≠0,1),2),(3,4))","λ(n:{n:ℕ | n≠0}). ((1,2),(3,4))"),
		Case("GuardPairLeft","λ(n:ℕ).(guard(n≠0,1),true)","λ(n:{n:ℕ | n≠0}). ((1,true):ℕ×𝔹)"),
		Case("GuardPairRight","λ(n:ℕ).(true,guard(n≠0,1))","λ(n:{n:ℕ | n≠0}). ((true,1):𝔹×ℕ)"),
		Case("GuardPairFirst","λ(n:ℕ).get((guard(n≠0,1),true),0)","λ(n:{n:ℕ | n≠0}). 1"),
		Case("GuardPairRest","λ(n:ℕ).get((true,guard(n≠0,1)),1)","λ(n:{n:ℕ | n≠0}). 1"),
		Case("GuardVectorProjection","λ(n:ℕ).get((1,guard(n≠0,2)),0)","λ(n:{n:ℕ | n≠0}). 1"),
		Case("GuardProjectionIndex","λ(n:ℕ).get((1,2),guard(n≠0,0))","λ(n:{n:ℕ | n≠0}). 1"),
		Case("TupleComponentsDefined","λ(p:ℕ×ℝ).defined((get(p,1))*tgamma(get(p,0)+1))","λ(p:ℕ×ℝ). true"),
		Case("VectorComponentsDefined","λ(p:ℕ×ℕ).defined((get(p,0)+1) sub 1)","λ(p:ℕ^2). true"),
		Case("GuardProjectionConstructor","λ(h:ℕ→ℕ).λ(a:ℝ).get(guard(defined(h(0)),(a,)),0)","λ(h:ℕ→ℕ). λ(a:{a:ℝ | (0∈domain(h))}). a"),
		Case("GuardSelfConjunction","λ(h:ℕ→ℕ).λ(p:ℕ×ℝ).guard(defined(h(0))∧defined(h(0)),get(p,1))","λ(h:ℕ→ℕ). λ(p:{p:ℕ×ℝ | (0∈domain(h))}). get(p,1)"),
		Case("GuardSelfDisjunction","λ(h:ℕ→ℕ).λ(p:ℕ×ℝ).[defined(h(0))∨defined(h(0))]·get(p,1)","λ(h:ℕ→ℕ). λ(p:ℕ×ℝ). [((0∈domain(h)))]·(get(p,1))"),
		// A guard by the definedness of a value that the guarded value is
		// undefined without is redundant, as after a projection of a pair.
		// So is one on a constant beside a value that is undefined without the
		// guarded value, as the start of a loop on an outer state.
		Case("GuardOperandNatural","λ(p:ℕ×ℕ). guard(defined(p),3)+get(p,0)","λ(p:ℕ^2). 3+(get(p,0))"),
		// Also one deeper in an operand, on any value, and by a test that an
		// argument is in the domain of a function, as the first of a pair with
		// a value of a call is: beside the call, the call is defined.
		Case("GuardAbsorbedProduct","λ(g:ℕ→ℝ).λ(n:ℕ).g(n sub 1)*get(((2:ℝ),g(n sub 1)),0)","λ(g:ℕ→ℝ). λ(n:ℕ). 2·g(n sub 1)"),
		Case("GuardAbsorbedSum","λ(g:ℕ→ℝ).λ(n:ℕ).g(n sub 1)*g(n sub 2)+get(((2:ℝ),g(n sub 1)),0)","λ(g:ℕ→ℝ). λ(n:ℕ). g(n sub 1)·g(n sub 2)+2"),
		Case("GuardAbsorbedCrossed","λ(g:ℕ→ℝ).λ(n:ℕ).get(((1:ℝ),g(n sub 2)),0)*g(n sub 1)+1/2*g(n sub 2)*get(((1:ℝ),g(n sub 1)),0)",
			"λ(g:ℕ→ℝ). λ(n:ℕ). g(n sub 1)+g(n sub 2)·(1/2)"),
		Case("GuardAbsorbedNested","λ(g:ℕ→ℝ).λ(n:ℕ).g(n sub 1)*(3+get(((2:ℝ),g(n sub 1)),0))","λ(g:ℕ→ℝ). λ(n:ℕ). 5·g(n sub 1)"),
		Case("GuardAbsorbedNatural","λ(f:ℕ→ℕ).λ(n:ℕ).f(n)+get((5,f(n)),0)","λ(f:ℕ→ℕ). λ(n:ℕ). f(n)+5"),
		// A call of a function at a natural offset by literals is the call at
		// the normal form of the offset: (n-1)-1 is n-2, defined where it is.
		Case("CallOffsetNormal","λ(g:ℕ→ℝ).λ(n:ℕ).g(n+0)+g((n sub 1) sub 1)+g((n+2) sub 1)","λ(g:ℕ→ℝ). λ(n:ℕ). g(n sub 2)+g(n)+g(n+1)"),
		// A guard deeper in the payload of a mask, under operations, that the
		// test of the mask implies as the scalar rules decide.
		Case("MaskGuardPath","λ(g:ℕ→ℝ).λ(n:ℕ).[2≤n]·(g(n sub 1)+(1/2)·guard((n:ℝ)+(-1)≠0,g(n sub 2)))","λ(g:ℕ→ℝ). λ(n:ℕ). [2≤n]·(g(n sub 1)+g(n sub 2)·(1/2))"),
		// Not beside another call, nor beside a branch that need not read it.
		Case("GuardAbsorbedOtherCall","λ(g:ℕ→ℝ).λ(n:ℕ).get(((2:ℝ),g(n sub 1)),0)*g(n sub 2)","λ(g:ℕ→ℝ). λ(n:{n:ℕ | (n sub 1∈domain(g))}). 2·g(n sub 2)"),
		Case("GuardAbsorbedBranch","λ(g:ℕ→ℝ).λ(n:ℕ).(if n=0 then 1 else g(n sub 1))+get(((2:ℝ),g(n sub 1)),0)","λ(g:ℕ→ℝ). λ(n:{n:ℕ | (n sub 1∈domain(g))}). [n≠0]·g(n sub 1)+[n=0]+2"),
		Case("GuardStrictSum","λ(p:ℕ×ℝ).(λ(q:ℕ×ℝ).get(q,1))((0,get(p,1)+(∑(x:ℕ).[x<get(p,0)]·((x+1)⁻¹:ℝ))))","λ(p:ℕ×ℝ). (get(p,1))+(∑(x:ℕ). [x<get(p,0)]·(((x+1)⁻¹:ℝ)))"),
		Case("GuardVectorBoundary","defined((λ(n:ℕ).(guard(n≠0,1),2))(0))","false"),
		Case("GuardPairBoundary","defined((λ(n:ℕ).(true,guard(n≠0,2)))(0))","false"),
		Case("GuardMaskedTuple","λ(n:ℕ).([false]*guard(n≠0,1),2)","λ(n:ℕ). (0,2)"),
		Case("GuardCombinedBoundary","defined((λ(n:ℕ).(guard(n≠0,1),guard(n>1,2)))(1))","false"),
		Case("GuardScalarSimplified","guard(b≠0,1/a-1/a)","guard(b≠0∧a≠0,(0:ℝ))"),
		Case("GuardScalarShared","guard(a≠0,exp(1/a-1/a))","guard(a≠0,(1:ℝ))"),
		Case("GuardScalarKept","guard(b≠0,1/a)","guard(b≠0,a⁻¹)"),
		Case("Subset","{n:ℕ | n<3}"),
		Case("SubsetInside","2∈{n:ℕ | n<3}","true"),
		Case("SubsetOutside","3∈{n:ℕ | n<3}","false"),
		Case("SubsetPartialPredicate","0∈{x:ℝ | 1/x>0}","false"),
		Case("SubsetUndefinedElement","(1/0)∈{x:ℝ | true}","false","",true),
		Case("SubsetArgument","(λ(S:Set(ℕ)).2∈S)({i:ℕ | i<3})","true"),
		Case("SubsetOfFunctions","(λ(n:ℕ).n)∈{f:ℕ→ℕ | f(0)=0}","true"),
		Case("RestrictedInside","(λ(x:ℝ | x>0).log(x))(1)","0"),
		Case("RestrictedOutside","(λ(x:ℝ | x>0).log(x))(-1)","false","",true),
		Case("RestrictedLambda","λ(x:ℝ | x>0).log(x)"),
		Case("CurriedDomain","(λ(a:ℕ).λ(b:ℕ).a sub b)(3)","","",true),
		Case("CurriedDomainInside","2∈domain((λ(a:ℕ).λ(b:ℕ).a sub b)(3))","true"),
		Case("CurriedDomainOutside","4∈domain((λ(a:ℕ).λ(b:ℕ).a sub b)(3))","false"),
		Case("SymbolicFunction","f(1)","","f:ℝ→ℝ"),
		Case("SymbolicDomain","domain(f)","domain(f)","f:ℝ→ℝ"),
		Case("SymbolicApplicationDomain","f(1)","","f:ℝ→ℝ",true),
		Case("SymbolicSubset","1∈S","","S:Set(ℝ)"),
		Case("SymbolicSubsetBeta","0∈{n:ℕ | predicate(n)}","","predicate:ℕ→𝔹"),
		Case("CaptureSubset","(λ(n:ℕ).{m:ℕ | predicate(n)(m)})(1)","","predicate:ℕ→ℕ→𝔹"),
		Case("DefinedFunctionVariable","defined(f)","true","f:ℕ→ℕ"),
		Case("DefinedDomain","defined(domain(f))","true","f:ℕ→ℕ"),
		Case("ComplexDomainZero","0∈domain(λ(z:ℂ).log(z))","false"),
		Case("ComplexDomainOne","1∈domain(λ(z:ℂ).log(z))","true"),
		// The Gamma function has no zeros: a quotient by it needs no more
		// than its own domain.
		Case("GammaQuotient","λ(n:ℕ).tgamma(n+1)*tgamma(n+1)⁻¹","λ(n:ℕ). (1:ℝ)"),
		Case("GammaQuotientReal","λ(x:ℝ).tgamma(x)/tgamma(x)","λ(x:{x:ℝ | 0<x∨x≠floor(x)}). (1:ℝ)"),
		Case("LogGammaDomain","domain(λ(x:ℝ).lgamma(x))","{x:ℝ | 0<x∨x≠floor(x)}"),
		// It steps down along its functional equation to an offset below
		// one, at a rational number and at a natural number plus one.
		Case("GammaStepLiteral","tgamma(5/2)","3/4·tgamma(1/2)"),
		Case("GammaStepQuotient","tgamma(9/2)/tgamma(1/2)","105/16"),
		Case("GammaStepShifted","λ(n:ℕ).tgamma((n:ℝ)+3/2)/tgamma((n:ℝ)+1/2)","λ(n:ℕ). (n+1/2:ℝ)"),
		Case("GammaStepWhole","λ(n:ℕ).tgamma((n:ℝ)+2)/tgamma((n:ℝ)+1)","λ(n:ℕ). (n+1:ℝ)"),
		// A binder may reuse the name of a declared scalar that the result
		// does not read. Its sort decides the casts that the output shows.
		Case("ShadowedReal","λ(x:ℕ). ((x+2)⁻¹:ℝ)","λ(x:ℕ). ((x+2)⁻¹:ℝ)","x:ℝ"),
		Case("ShadowedRational","λ(x:ℕ). (x+2)⁻¹","λ(x:ℕ). (x+2)⁻¹","x:ℝ"),
		Case("ShadowedSummation","μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then 0 else f(n sub 1)+1/n","λ(n:ℕ). ∑(x:ℕ). [x<n]·(((x+1)⁻¹:ℝ))","x:ℝ"),
		// Embeddings of sums and products spread over their summands where
		// these cancel with others; else they keep their sums.
		Case("CastSumCancels","λ(n:ℕ).((n+1):ℝ)-(n:ℝ)","λ(n:ℕ). (1:ℝ)"),
		Case("CastSumScaled","λ(n:ℕ).1/4*((n^2+n):ℝ)-1/4*((n^2):ℝ)","λ(n:ℕ). (1/4·n:ℝ)"),
		Case("CastProductCancels","λ(n:ℕ).((2*n):ℝ)-(n:ℝ)","λ(n:ℕ). (n:ℝ)"),
		Case("CastSumKept","λ(n:ℕ).1/4*((n^2+n):ℝ)","λ(n:ℕ). (1/4·(n^2+n):ℝ)"),
		// Also an embedding of a sum of rationals, as a result narrower than the
		// reals is, and an embedding of a product whose factors cancel.
		Case("CastRationalSumCancels","λ(n:ℕ).(49/4·n^2+35/12·n:ℝ)-(49/4·n^2:ℝ)","λ(n:ℕ). (35/12·n:ℝ)"),
		Case("CastProductInverseCancels","λ(n:ℕ).(n:ℝ)⁻¹·((3·n:ℕ):ℝ)","λ(n:{n:ℕ | n≠0}). (3:ℝ)"),
		Case("CastHalfProductCancels","λ(n:ℕ).(1/2:ℝ)·((2·(n+1):ℕ):ℝ)","λ(n:ℕ). (n+1:ℝ)"),
		Case("CastHalfSumCancels","λ(n:ℕ).(1/2:ℝ)·((4·n+2:ℕ):ℝ)","λ(n:ℕ). (2·n+1:ℝ)"),
		// A product of a sum that leaves no factor to cancel keeps its form.
		Case("CastNaturalProductKept","λ(n:ℕ).((n·(n+1):ℕ):ℝ)","λ(n:ℕ). (n·(n+1):ℝ)"),
		// So do they where the summands cancel inside a factor, with as many
		// summands at the top; a product whose sums do not cancel keeps them
		// where it is not shorter without.
		Case("CastSumInsideFactor","λ(n:ℕ).(((n+1):ℝ)-1)·(n+2:ℝ)⁻¹","λ(n:ℕ). ((n+2)⁻¹·n:ℝ)"),
		Case("CastDifferenceInsideFactor","λ(n:ℕ).(((n+2):ℝ)-(n:ℝ))·(n+3:ℝ)⁻¹","λ(n:ℕ). (2·(n+3)⁻¹:ℝ)"),
		Case("CastProductKept","λ(n:ℕ).((n+1):ℝ)·((n:ℝ)-2)","λ(n:ℕ). ((n+1)·(n-2):ℝ)"),
		Case("CastProductSpread","λ(n:ℕ).((n+1):ℝ)·((n:ℝ)-1)","λ(n:ℕ). (n^2-1:ℝ)"),
		// Masks of a natural up to a literal and from its successor on cover it.
		Case("NaturalMaskSuccessor","λ(x:ℕ). [x≤1]·(1:ℝ)+[2≤x]·(1:ℝ)","λ(x:ℕ). (1:ℝ)"),
		Case("NaturalMaskSuccessorNonzero","λ(x:ℕ). [x≤1]·(1:ℝ)+[¬(x≤1)]·[x≠0]","λ(x:ℕ). (1:ℝ)"),
		Case("NaturalLowerNonzero","λ(x:ℕ). [2≤x∧x≠0]","λ(x:ℕ). [2≤x]"),
		// A finite sum reads its terms only below its bound: guards that hold
		// there are dropped, also on an operand of a term.
		Case("RangeGuardProduct","λ(x:ℕ). ∑(k:ℕ). [k<x]·((x:ℝ)⁻¹·guard(defined(x sub 1 sub k)∧defined(x sub 1),(1:ℝ)))","λ(x:ℕ). [x≠0]"),
		Case("RangeGuardReflected","λ(x:ℕ). ∑(k:ℕ). [k<x]·(guard(defined(x sub 1 sub k)∧defined(x sub 1),((x sub 1 sub k):ℝ)))","λ(x:ℕ). (x·(1/2·x-1/2):ℝ)"),
		// Removing a guard from either operand of a mask must preserve
		// the Boolean predicate and the real-valued weight.
		Case("RangeGuardMaskWeight","λ(h:ℕ→ℝ).λ(n:ℕ). ∑(k:ℕ). [k<n]·([h(k)<0]·guard(defined((n sub 1) sub k),h(k)))","λ(h:ℕ→ℝ). λ(n:ℕ). ∑(k:ℕ). [k<n]·([h(k)<0]·h(k))"),
		Case("RangeGuardMaskTest","λ(h:ℕ→ℝ).λ(n:ℕ). ∑(k:ℕ). [k<n]·([guard(defined((n sub 1) sub k),h(k)<0)]·h(k))","λ(h:ℕ→ℝ). λ(n:ℕ). ∑(k:ℕ). [k<n]·([h(k)<0]·h(k))"),
		// Also where the terms read a function, whose bound reads the variable
		// of a function around the sum.
		Case("RangeGuardCall","λ(h:ℕ→ℝ).λ(n:ℕ). ∑(k:ℕ). [k<n]·(guard(defined((n sub 1) sub k),h((n sub 1) sub k)))","λ(h:ℕ→ℝ). λ(n:ℕ). ∑(k:ℕ). [k<n]·(h(k))"),
		Case("RangeGuardCallScaled","λ(h:ℕ→ℝ).λ(n:ℕ). ∑(k:ℕ). [k<n]·((1/(n:ℝ))·(guard(defined((n sub 1) sub k),h((n sub 1) sub k))))","λ(h:ℕ→ℝ). λ(n:ℕ). ∑(k:ℕ). [k<n]·(h(k)·n⁻¹)"),
		// A sum whose bound or terms read the variable of a function around it
		// beside the index: that variable opened as a parameter, the arithmetic
		// reads in normal form.
		Case("RangeBoundNeutral","λ(x:ℕ).∑(y:ℕ). [y<x+0]·((y+1)⁻¹:ℝ)","λ(x:ℕ). ∑(y:ℕ). [y<x]·(((y+1)⁻¹:ℝ))"),
		Case("RangeTermOffset","λ(x:ℕ).∑(y:ℕ). [y<x]·((x+1 sub 1)+y:ℝ)⁻¹","λ(x:ℕ). ∑(y:ℕ). [y<x]·(((x+y)⁻¹:ℝ))"),
		Case("RangeScaledCallBeside","λ(h:ℕ→ℝ).λ(n:ℕ). h(n sub 1)+∑(k:ℕ). [k<n]·(3·(k:ℝ)·((n:ℝ))⁻¹)","λ(h:ℕ→ℝ). λ(n:ℕ). h(n sub 1)+[n≠0]·(3/2·n-3/2)"),
		Case("RangeScaledCallInside","λ(h:ℕ→ℝ).λ(n:ℕ). ∑(k:ℕ). [k<n]·(h(n sub 1)·((n:ℝ))⁻¹+2·(k:ℝ)·((n:ℝ))⁻¹)","λ(h:ℕ→ℝ). λ(n:ℕ). [n≠0]·h(n sub 1)+[n≠0]·(n-1)"),
		// A sum with a product of a sum among its terms: distributed where like
		// monomials are taken together and the reading is smaller, kept where
		// the product only distributes.
		Case("ExpandedCancel","λ(x:ℝ). x*(x+1)-x^2","λ(x:ℝ). x"),
		Case("ExpandedDifferenceOfSquares","λ(x:ℝ).λ(y:ℝ). (x+y)*(x-y)+y^2","λ(x:ℝ). λ(y:ℝ). x^2"),
		Case("ExpandedConstants","λ(a:ℝ). -(a/4-1/4)*(a/2-1/2)+1/2","λ(a:ℝ). -1/8·a^2+a·(1/4)+3/8"),
		Case("ExpandedKept","λ(x:ℝ).λ(y:ℝ). x*(y+1)+y","λ(x:ℝ). λ(y:ℝ). x·(y+1)+y"),
		// A scalar beside the variable of a nested function that reads as an
		// embedding alone and as a sum there.
		Case("NestedScalarAlone","λ(n:ℕ).λ(a:ℝ).a*(5/3)^n+(5/3)^n*(n-2)+2","λ(n:ℕ). λ(a:ℝ). (a+n-2)·(5/3)^n+2"),
		Case("ExpandedMultipleOfSquare","λ(x:ℝ). -2*x-1/2-1/2*(x-1)^2+1/2*x^2","λ(x:ℝ). -x-1"),
		// A power times a sum some of whose summands carry the inverse power:
		// these leave the product.
		Case("PowerSplitFromSum","λ(n:ℕ).(2:ℝ)^n*(n-(1/2)^n+1)","λ(n:ℕ). (2^n·(n+1)-1:ℝ)"),
		Case("PowerSplitTwice","λ(n:ℕ).(3:ℝ)^n*((1/3)^n*n+2*(1/3)^n+n^2+1)","λ(n:ℕ). (n+3^n·(n^2+1)+2:ℝ)"),
		Case("PowerSplitParameter","λ(n:ℕ).λ(x:ℝ).x*(2:ℝ)^n*(n+3-x*(1/2)^n)","λ(n:ℕ). λ(x:ℝ). x·(n+3)·2^n-x^2"),
		Case("PowerSplitOffset","λ(n:ℕ).(2:ℝ)^(n+1)*(n-(1/2)^n+1)","λ(n:ℕ). (2·2^n·(n+1)-2:ℝ)"),
		Case("PowerSplitInverse","λ(n:ℕ).1/(1+(2:ℝ)^n*(n-(1/2)^n+1))","λ(n:ℕ). ((1/2)^n·(n+1)⁻¹:ℝ)"),
		Case("PowerSplitKept","λ(n:ℕ).(4:ℝ)^n*(n+1-(1/2)^n)","λ(n:ℕ). ((n+1-(1/2)^n)·4^n:ℝ)"),
		Case("ExpandedSquareKept","λ(x:ℝ). (x+1)^2+x","λ(x:ℝ). (x+1)^2+x"),
		// A factor that does not read the index out of a series of shifted powers.
		Case("ShiftedSeriesFactor","λ(m:ℕ→ℝ).λ(x:ℕ). ∑(i:ℕ). ((1/2:ℝ)^(i+1))*m(x)","λ(m:ℕ→ℝ). λ(x:ℕ). m(x)"),
		Case("ShiftedSeriesFactorCall","λ(m:ℕ→ℝ).λ(x:ℕ). ∑(i:ℕ). ((1/2:ℝ)^(i+1))*m(x sub 1)","λ(m:ℕ→ℝ). λ(x:ℕ). m(x sub 1)"),
		// A scalar of the index times a sum of terms with factors that do not read
		// the index: each term is present at every index or at none.
		Case("StrictRowsFactor","λ(E:ℕ→ℝ).λ(x:ℕ).∑(k:ℕ). E(x)*((k:ℝ)*((1/2:ℝ)^(k+1)))","λ(E:ℕ→ℝ). λ(x:ℕ). E(x)"),
		Case("StrictRowsSum","λ(E:ℕ→ℝ).λ(x:ℕ).∑(k:ℕ). ((1/2:ℝ)^(k+1))*(E(x)*(k:ℝ)+(k:ℝ))","λ(E:ℕ→ℝ). λ(x:ℕ). E(x)+1"),
		Case("StrictRowsCall","λ(E:ℕ→ℝ).λ(x:ℕ).∑(k:ℕ). ((k:ℝ)+E(x sub 1))*((1/2:ℝ)^(k+1))","λ(E:ℕ→ℝ). λ(x:ℕ). E(x sub 1)+1"),
		// The test that a product is not zero, with a factor that is not zero by
		// its form beside a call: the test of the call, which its mask drops.
		Case("NonzeroFactorReciprocal","λ(M:ℕ→ℝ).λ(x:ℕ).[M(x)*(1/((x:ℝ)+1))≠0]*M(x)","λ(M:ℕ→ℝ). λ(x:ℕ). M(x)"),
		Case("NonzeroFactorLiteral","λ(M:ℕ→ℝ).λ(x:ℕ).[-2*M(x)≠0]*(3*M(x))","λ(M:ℕ→ℝ). λ(x:ℕ). 3·M(x)"),
		Case("NonzeroFactorSeries","λ(M:ℕ→ℝ).λ(x:ℕ).∑(i:ℕ). (1/((x:ℝ)+1))*((1-1/((x:ℝ)+1))^i*M(x))","λ(M:ℕ→ℝ). λ(x:ℕ). M(x)"),
		Case("NonzeroFactorUnknown","λ(M:ℕ→ℝ).λ(x:ℕ).[M(x)*(x:ℝ)≠0]*M(x)","λ(M:ℕ→ℝ). λ(x:{x:ℕ | (x∈domain(M))}). [x≠0]·M(x)"),
		// The variable of a function of a scalar is there in the functions in
		// its body too.
		// A natural and what a difference took off.
		Case("RestoredMinuend","λ(n:ℕ).λ(m:ℕ).[n≤m]*(n+(m sub n))","λ(n:ℕ). λ(m:ℕ). [n≤m]·m"),
		Case("RestoredBetween","λ(n:ℕ).λ(m:ℕ).λ(k:ℕ).[n≤m]*((m sub n)+(k+n))","λ(n:ℕ). λ(m:ℕ). λ(k:ℕ). [n≤m]·(m+k)"),
		Case("RestoredPart","λ(n:ℕ).λ(m:ℕ).[n+3≤m]*(n+(m sub (n+3)))","λ(n:ℕ). λ(m:ℕ). [n+3≤m]·(m sub 3)"),
		Case("RestoredSubtrahend","λ(n:ℕ).λ(m:ℕ).[n≤m]*(m sub (m sub n))","λ(n:ℕ). λ(m:ℕ). [n≤m]·n"),
		Case("RestoredPartial","λ(n:ℕ).λ(m:ℕ).n+(m sub n)","λ(n:ℕ). λ(m:{m:ℕ | n≤m}). m"),
		Case("RestoredLiterals","λ(n:ℕ).[n≠0]*((n sub 1)+2)","λ(n:ℕ). [n≠0]·(n+1)"),
		Case("RestoredLiteralLess","λ(n:ℕ).[3≤n]*((n sub 3)+1)","λ(n:ℕ). [3≤n]·(n sub 2)"),
		Case("OffsetSum","λ(n:ℕ).(n+2) sub 1","λ(n:ℕ). n+1"),
		Case("OffsetSumBelow","λ(n:ℕ).(n+3) sub 5","λ(n:ℕ). n sub 2"),
		Case("OffsetSumExponent","λ(n:ℕ).(1/2)^((n+2) sub 1)","λ(n:ℕ). (1/2)^(n+1)"),
		Case("OffsetSumTuple","λ(n:ℕ).λ(k:ℕ).(((n+3) sub 1,(k+1) sub 1):ℕ×ℕ)","λ(n:ℕ). λ(k:ℕ). (n+2,k)"),
		Case("OffsetSumCall","λ(g:ℕ×ℕ→ℕ).λ(n:ℕ).λ(k:ℕ).g(((n+1) sub 1,k))","λ(g:ℕ^2→ℕ). λ(n:ℕ). λ(k:ℕ). g(n,k)"),
		Case("NestedTupleArithmetic","λ(n:ℕ).λ(k:ℕ).((n+1-1,k):ℤ×ℤ)","λ(n:ℕ). λ(k:ℕ). ((n:ℤ),(k:ℤ))"),
		Case("NestedTupleReal","λ(n:ℕ).λ(x:ℝ).((x*n-x*n+n,x):ℝ×ℝ)","λ(n:ℕ). λ(x:ℝ). ((n:ℝ),x)"),
		// Negations of negations and of orders of calls.
		Case("NotNotCall","λ(p:ℕ→Bool).¬¬p(0)","λ(p:ℕ→𝔹). p(0)"),
		Case("NotNotDisjunction","λ(p:ℕ→Bool).λ(n:ℕ).¬(¬p(n))∨n=0","λ(p:ℕ→𝔹). λ(n:ℕ). p(n)∨n=0"),
		Case("NotOrderCall","λ(h:ℕ→ℝ).¬(h(0)≤h(1))","λ(h:ℕ→ℝ). h(1)<h(0)"),
		Case("NotOrderNatural","λ(h:ℕ→ℕ).¬(h(0)<h(1))","λ(h:ℕ→ℕ). h(1)≤h(0)"),
		Case("NotOrderInteger","λ(h:ℕ→ℤ).¬(h(0)<0)∧¬(h(1)≤h(0))","λ(h:ℕ→ℤ). 0≤h(0)∧h(0)<h(1)"),
		Case("NotOrderRational","λ(h:ℕ→ℚ).¬(h(0)≤h(1))","λ(h:ℕ→ℚ). h(1)<h(0)"),
		Case("NotOrderChoice","λ(h:ℕ→ℝ).if h(0)≤h(1) then h(2) else h(3)","λ(h:ℕ→ℝ). [h(1)<h(0)]·h(3)+[h(0)≤h(1)]·h(2)"),
		Case("NotOrderGuard","λ(h:ℕ→ℝ).guard(¬(h(0)<0),h(1))","λ(h:{h:ℕ→ℝ | 0≤h(0)}). h(1)"),
		Case("NotOrderVariables","λ(f:ℕ→ℕ).λ(n:ℕ).λ(k:ℕ).if k<n then f(k) else f(n)","λ(f:ℕ→ℕ). λ(n:ℕ). λ(k:ℕ). [k<n]·f(k)+[n≤k]·f(n)"),
		Case("PointSumCall","λ(g:ℕ→ℝ).λ(k:ℕ).∑(x:ℕ).if x+1=k then g(x) else 0","λ(g:ℕ→ℝ). λ(k:ℕ). [k≠0]·g(k sub 1)"),
		Case("PointSumBelow","λ(n:ℕ).λ(k:ℕ).∑(x:ℕ).if x<n then (if x=k then (x:ℝ) else 0) else 0","λ(n:ℕ). λ(k:ℕ). ([k<n]·k:ℝ)"),
		Case("PointSumNested","λ(n:ℕ).∑(x:ℕ).∑(y:ℕ).[x+y=n]","λ(n:ℕ). (n+1:ℝ)"),
		Case("PointSumTwo","λ(q:ℝ).λ(n:ℕ).∑(i:ℕ).([i+1=n]·q^i+[i+2=n]·q^i)","λ(q:ℝ). λ(n:ℕ). [2≤n]·q^(n sub 2)+[n≠0]·q^(n sub 1)"),
		Case("NaturalOrderApart","λ(n:ℕ).λ(k:ℕ).[k<n]*[¬(n=k)]","λ(n:ℕ). λ(k:ℕ). [k<n]"),
		Case("NaturalOrderWeak","λ(n:ℕ).λ(k:ℕ).[k<n∧k≤n]","λ(n:ℕ). λ(k:ℕ). [k<n]"),
		Case("NaturalOrderEqual","λ(n:ℕ).λ(k:ℕ).[n≤k∧k=n]","λ(n:ℕ). λ(k:ℕ). [k=n]"),
		Case("NaturalOrderStrict","λ(n:ℕ).λ(k:ℕ).n≤k∧¬(k=n)","λ(n:ℕ). λ(k:ℕ). n<k"),
		Case("NaturalOrderNested","λ(p:ℝ).λ(n:ℕ).λ(k:ℕ).[k<n]*(([¬(n=k)]*(1-p)+[n=k])*p^k)","λ(p:ℝ). λ(n:ℕ). λ(k:ℕ). [k<n]·((-p+1)·p^k)"),
		Case("NaturalOrderBranch","λ(n:ℕ).λ(k:ℕ).if k<n then (if n=k then 1 else 2) else 3","λ(n:ℕ). λ(k:ℕ). ([k<n]·2+[n≤k]·3:ℕ)"),
		Case("IntegerOrderAsymmetric","λ(i:ℤ).λ(j:ℤ).[i<j]*[j<i]","λ(i:ℤ). λ(j:ℤ). (0:ℝ)"),
		Case("IntegerOrderApart","λ(i:ℤ).λ(j:ℤ).¬(i=j)∧i≤j","λ(i:ℤ). λ(j:ℤ). i<j"),
		Case("GuardedConjunct","λ(n:ℕ).λ(k:ℕ).n≤k∧guard(n≤k,k≤n)","λ(n:ℕ). λ(k:ℕ). k=n"),
		// Guards and masks that a test around them implies.
		Case("GuardWithinDefined","λ(n:ℕ).[n≠0]*(guard(defined(n sub (guard(n≠0,n))),0))","λ(n:ℕ). 0"),
		Case("GuardWithinDisjunction","λ(n:ℕ).λ(p:ℕ→Bool).¬(n≠0)∨guard(n≠0,p(n))","λ(n:ℕ). λ(p:ℕ→𝔹). n=0∨p(n)"),
		Case("GuardWithinGuard","λ(f:ℕ→ℝ).λ(n:ℕ).guard(n≠0,f(guard(n≠0,n)))","λ(f:ℕ→ℝ). λ(n:{n:ℕ | n≠0}). f(n)"),
		Case("GuardWithinGuardMask","λ(f:ℕ→ℝ).λ(n:ℕ).guard(n≠0,[n≠0]*f(n)+1)","λ(f:ℕ→ℝ). λ(n:{n:ℕ | n≠0}). f(n)+1"),
		// Scalars under a test, read where it holds.
		Case("UnderTestMask","λ(w:ℝ).guard(0<w,[0<w∧w≤1]*w)","λ(w:{w:ℝ | 0<w}). [w≤1]·w"),
		Case("UnderTestExcluded","λ(x:ℝ).guard(x≠7,[x=7]*2+x)","λ(x:{x:ℝ | x≠7}). x"),
		Case("UnderTestEqual","λ(c:ℝ).guard(c=0,c^2+1)","λ(c:{c:ℝ | c=0}). (1:ℝ)"),
		Case("UnderTestSign","λ(x:ℝ).guard(0≤x,abs(x)+[x<0]*x)","λ(x:{x:ℝ | 0≤x}). x"),
		Case("UnderTestOrder","λ(x:ℝ).λ(y:ℝ).guard(x<y,min(x,y))","λ(x:ℝ). λ(y:{y:ℝ | x<y}). x"),
		Case("UnderTestLogarithm","λ(x:ℝ).guard(0<x,log(x^2))","λ(x:{x:ℝ | 0<x}). 2·log(x)"),
		Case("UnderTestBoolean","λ(x:ℝ).guard(0<x,x≠0∧x≤9)","λ(x:{x:ℝ | 0<x}). x≤9"),
		Case("UnderTestKept","λ(x:ℝ).guard(0<x,x+1)","λ(x:{x:ℝ | 0<x}). x+1"),
		Case("UnderTestCall","λ(f:ℕ→ℕ).λ(n:ℕ).[n=101]*([n≤100]*f(n)+n)","λ(f:ℕ→ℕ). λ(n:ℕ). ([n=101]·101:ℕ)"),
		Case("UnderTestCallImplied","λ(f:ℕ→ℕ).λ(n:ℕ).[n≤89]*([n≤100]*f(n)+n)","λ(f:ℕ→ℕ). λ(n:ℕ). [n≤89]·(f(n)+n)"),
		Case("UnderTestCallFactor","λ(f:ℕ→ℝ).λ(n:ℕ).[n≠0]*(f(n)*((n sub 1)+2))","λ(f:ℕ→ℝ). λ(n:ℕ). [n≠0]·(f(n)·(n+1))"),
		Case("UnderTestCallSummand","λ(f:ℕ→ℕ).λ(n:ℕ).f(n)+[n≠0]*f((n sub 1)+1)","λ(f:ℕ→ℕ). λ(n:ℕ). f(n)+[n≠0]·f(n)"),
		// Missing terms under masks.
		Case("MissingSummand","λ(n:ℕ).[¬(n=0)]*undefined(ℝ)+1","λ(n:{n:ℕ | n=0}). (1:ℝ)"),
		Case("MissingSummandLast","λ(n:ℕ).λ(x:ℝ).x+[¬(n=0)]*undefined(ℝ)","λ(n:ℕ). λ(x:{x:ℝ | n=0}). x"),
		Case("MissingAlone","λ(x:ℝ).[x=7]*undefined(ℝ)","λ(x:{x:ℝ | x≠7}). (0:ℝ)"),
		Case("MissingNested","λ(a:ℝ).[a<1]*([0≤a]*undefined(ℝ))+[1≤a]*undefined(ℝ)","λ(a:{a:ℝ | a<0}). (0:ℝ)"),
		Case("MissingDefined","λ(n:ℕ).defined([n≠0]*undefined(ℚ))","λ(n:ℕ). n=0"),
		Case("MissingCall","λ(f:ℕ→ℝ).λ(n:ℕ).[n=0]*undefined(ℝ)+f(n)","λ(f:ℕ→ℝ). λ(n:{n:ℕ | n≠0}). f(n)"),
		Case("MissingIntegral","λ(a:ℝ).∫dx [a≤x≤0]*undefined(ℝ)*λ[x]","λ(a:{a:ℝ | 0<a}). (0:ℝ)"),
		Case("ArgumentCancelled","λ(v:ℝ→ℝ).λ(x:ℝ).v(x-x)","λ(v:ℝ→ℝ). λ(x:ℝ). v(0)"),
		Case("ArgumentNested","λ(v:ℝ→ℝ).λ(n:ℕ).λ(x:ℝ).v(x+n-n)","λ(v:ℝ→ℝ). λ(n:ℕ). λ(x:ℝ). v(x)"),
		Case("ArgumentPresentGuard","λ(v:ℕ→ℝ).λ(n:ℕ).λ(a:ℕ).v(a+guard(defined(a),n))","λ(v:ℕ→ℝ). λ(n:ℕ). λ(a:ℕ). v(a+n)"),
		Case("ArgumentPair","λ(v:ℕ×ℕ→ℝ).λ(n:ℕ).λ(a:ℕ).v((a,guard(defined(a),n)))","λ(v:ℕ^2→ℝ). λ(n:ℕ). λ(a:ℕ). v(a,n)"),
		Case("ArgumentAsWritten","λ(v:ℝ→ℝ).λ(x:ℝ).λ(y:ℝ).v(y*x*2)","λ(v:ℝ→ℝ). λ(x:ℝ). λ(y:ℝ). v(2·x·y)"),
		// Values at one point that the term beside it has there.
		Case("RemovableSquare","λ(a:ℝ).[a≠1]·(a^2+1)+[a=1]·2","λ(a:ℝ). a^2+1"),
		Case("RemovableBranch","λ(a:ℝ).if a=1 then 2 else a+1","λ(a:ℝ). a+1"),
		Case("RemovablePower","λ(a:ℝ).λ(b:ℝ).λ(n:ℕ).[a≠b]·(b^n-a^n)","λ(a:ℝ). λ(b:ℝ). λ(n:ℕ). -a^n+b^n"),
		Case("RemovableNatural","λ(n:ℕ).[n≠1]·(2^n)+[n=1]·2","λ(n:ℕ). (2^n:ℝ)"),
		Case("RemovableExponential","λ(a:ℝ).if a=0 then 1 else exp(a)","λ(a:ℝ). exp(a)"),
		Case("RemovableNot","λ(a:ℝ).[a≠1]·(a^2+1)+[a=1]·3","λ(a:ℝ). [a≠1]·(a^2+1)+[a=1]·3"),
		Case("RemovablePartial","λ(a:ℝ).[a≠0]·(1/a)","λ(a:ℝ). [a≠0]·a⁻¹"),
		// Tests against literals under a known bound, and the orders that these give.
		Case("BoundedNaturalWeaker","λ(n:ℕ).[n≤8]*[n≤10]","λ(n:ℕ). [n≤8]"),
		Case("BoundedNaturalExcluded","λ(n:ℕ).[n≤8]*(if 10<n then 1 else 3)","λ(n:ℕ). [n≤8]·3"),
		Case("BoundedNaturalApart","λ(n:ℕ).[4≤n]*(if n=3 then 1 else 3)","λ(n:ℕ). [4≤n]·3"),
		Case("BoundedNaturalPositive","λ(n:ℕ).[4≤n]*(if n=0 then 1 else n)","λ(n:ℕ). [4≤n]·n"),
		Case("BoundedInteger","λ(i:ℤ).[i≤8]*(if i≤10 then i else 0)","λ(i:ℤ). [i≤8]·i"),
		Case("BoundedMaximum","λ(n:ℕ).max(n,n+1)","λ(n:ℕ). (n+1:ℝ)"),
		Case("BoundedMaximumBelow","λ(n:ℕ).[n≠0]*max(n sub 1,n)","λ(n:ℕ). (n:ℝ)"),
		Case("BoundedMinimum","λ(n:ℕ).[n≤5]*min(n,7)","λ(n:ℕ). ([n≤5]·n:ℝ)"),
		Case("BoundedTermOfSum","λ(i:ℤ).λ(j:ℤ).i+j≤i","λ(i:ℤ). λ(j:ℤ). j≤0"),
		Case("BoundedNaturalTermOfSum","λ(n:ℕ).λ(m:ℕ).n+m≤n","λ(n:ℕ). λ(m:ℕ). m=0"),
		Case("InverseOfInverseSum","λ(x:ℝ).(1/x+1)⁻¹","λ(x:{x:ℝ | x≠0∧x≠-1}). x·(x+1)⁻¹"),
		// The order of powers with natural exponents.
		Case("PowerOrderNatural","λ(n:ℕ).2^n≤1000","λ(n:ℕ). n≤9"),
		Case("PowerOrderNaturalLower","λ(n:ℕ).1000<2^n","λ(n:ℕ). 10≤n"),
		Case("PowerOrderOne","λ(n:ℕ).(2:ℝ)^n≤1","λ(n:ℕ). n=0"),
		Case("PowerOrderBelow","λ(n:ℕ).(1/2:ℝ)^n≤1/8","λ(n:ℕ). 3≤n"),
		Case("PowerOrderBelowStrict","λ(n:ℕ).(1/2:ℝ)^n<1/8","λ(n:ℕ). 4≤n"),
		Case("PowerOrderFraction","λ(n:ℕ).10<(3/2)^n","λ(n:ℕ). 6≤n"),
		Case("PowerOrderAlways","λ(n:ℕ).(2/3:ℝ)^n<2","λ(n:ℕ). true"),
		Case("PowerOrderNever","λ(n:ℕ).(2/3:ℝ)^n≤0","λ(n:ℕ). false"),
		Case("PowerOrderSame","λ(n:ℕ).λ(m:ℕ).(2:ℝ)^n<2^m","λ(n:ℕ). λ(m:ℕ). n<m"),
		Case("PowerOrderSameBelow","λ(n:ℕ).λ(m:ℕ).(1/2:ℝ)^n≤(1/2)^m","λ(n:ℕ). λ(m:ℕ). m≤n"),
		Case("PowerOrderDistance","λ(n:ℕ).abs((1/2)^n-1)","λ(n:ℕ). (-(1/2)^n+1:ℝ)"),
		Case("PowerOrderSign","λ(x:ℝ).λ(n:ℕ).0≤(x^2)^n","λ(x:ℝ). λ(n:ℕ). true"),
		Case("PowerOrderSigned","λ(k:ℤ).0<(2:ℝ)^k","λ(k:ℤ). true"),
		Case("PowerOrderLogarithm","λ(n:ℕ).log(2^n)","λ(n:ℕ). n·log(2)"),
		Case("PowerOrderRoot","λ(n:ℕ).sqrt((1/4)^n)","λ(n:ℕ). ((1/2)^n:ℝ)"),
		// Scalar expressions around calls as functions of these.
		Case("CallsCancelled","λ(f:ℝ→ℝ).λ(x:ℝ).x*f(x)-f(x)*x","λ(f:ℝ→ℝ). λ(x:{x:ℝ | (x∈domain(f))}). (0:ℝ)"),
		Case("CallsSquared","λ(f:ℝ→ℝ).λ(x:ℝ).f(x)*f(x)","λ(f:ℝ→ℝ). λ(x:ℝ). f(x)^2"),
		Case("CallsCollected","λ(f:ℝ→ℝ).λ(x:ℝ).(x+1)*f(x)-x*f(x)","λ(f:ℝ→ℝ). λ(x:ℝ). f(x)"),
		Case("CallsNested","λ(f:ℝ→ℝ).λ(x:ℝ).f(f(x))*2+f(f(x))","λ(f:ℝ→ℝ). λ(x:ℝ). 3·f(f(x))"),
		Case("CallsTwo","λ(f:ℝ→ℝ).λ(g:ℝ→ℝ).λ(x:ℝ).(f(x)+g(x))^2-f(x)^2-g(x)^2","λ(f:ℝ→ℝ). λ(g:ℝ→ℝ). λ(x:ℝ). 2·f(x)·g(x)"),
		Case("CallsPair","λ(p:ℝ×ℝ).get(p,0)*get(p,1)-get(p,1)*get(p,0)","λ(p:ℝ^2). (0:ℝ)"),
		Case("CallsRational","λ(f:ℕ→ℚ).λ(n:ℕ).f(n)/2+f(n)/2","λ(f:ℕ→ℚ). λ(n:ℕ). f(n)"),
		Case("CallsNatural","λ(f:ℕ→ℕ).λ(n:ℕ).[f(n)≠0]*[1≤f(n)]","λ(f:ℕ→ℕ). λ(n:ℕ). [f(n)≠0]"),
		Case("CallsEqual","λ(h:ℕ→ℝ).h(0)≤h(1)∧h(1)≤h(0)","λ(h:ℕ→ℝ). h(0)=h(1)"),
		Case("CallsChoice","λ(h:ℕ→ℝ).[h(1)<h(0)]*3+[h(0)≤h(1)]*3","λ(h:{h:ℕ→ℝ | ((0∈domain(h)))∧((1∈domain(h)))}). (3:ℝ)"),
		Case("CallsRoot","λ(f:ℝ→ℝ).λ(x:ℝ).[0≤f(x)]*sqrt(f(x)^2)","λ(f:ℝ→ℝ). λ(x:ℝ). [0≤f(x)]·f(x)"),
		Case("CallsUnderTest","λ(p:𝔹).λ(f:ℕ→ℝ).λ(n:ℕ).[p]*f(n)-[p]*f(n)","λ(p:𝔹). λ(f:ℕ→ℝ). λ(n:{n:ℕ | ¬p∨((n∈domain(f)))}). (0:ℝ)"),
		// Masks by tests that are one test together.
		Case("JoinedMasks","λ(n:ℤ).([5≤n]*7+[n≤4]*7:ℤ)","λ(n:ℤ). (7:ℤ)"),
		Case("JoinedMasksNatural","λ(n:ℕ).([5≤n]*7+[n≤4]*7:ℕ)","λ(n:ℕ). 7"),
		Case("JoinedMasksPoint","λ(x:ℝ).[x=5]*7+[x<5]*7","λ(x:ℝ). [x≤5]·7"),
		Case("JoinedMasksValue","λ(n:ℕ).[n≤4]*(n+2)+[n=5]*7","λ(n:ℕ). [n≤5]·(n+2)"),
		Case("JoinedMasksKept","λ(n:ℕ).[n≤4]*(n+2)+[n=5]*8","λ(n:ℕ). [n≤4]·(n+2)+[n=5]·8"),
		// Half lines with the point at their end, and without it.
		Case("UnionNatural","λ(n:ℕ).λ(m:ℕ).n<m∨n=m","λ(n:ℕ). λ(m:ℕ). n≤m"),
		Case("UnionNaturalSuccessor","λ(n:ℕ).λ(m:ℕ).[n≤m]*7+[n=m+1]*7","λ(n:ℕ). λ(m:ℕ). [n≤m+1]·7"),
		Case("UnionInteger","λ(n:ℤ).λ(m:ℤ).n≤m∨n=m+1","λ(n:ℤ). λ(m:ℤ). n≤m+1"),
		Case("UnionIntegerLiteral","λ(n:ℤ).n=0∨n≤-1","λ(n:ℤ). n≤0"),
		Case("UnionIntegerPoints","λ(n:ℤ).(n=0∨n=1)∨2≤n","λ(n:ℤ). 0≤n"),
		Case("UnionRational","λ(x:ℚ).λ(y:ℚ).x<y∨x=y","λ(x:ℚ). λ(y:ℚ). x≤y"),
		Case("PunctureNatural","λ(n:ℕ).n≤5∧n≠5","λ(n:ℕ). n≤4"),
		Case("PunctureNaturalZero","λ(n:ℕ).n≠0∧n≠1","λ(n:ℕ). 2≤n"),
		Case("PunctureInteger","λ(n:ℤ).0≤n∧n≠0","λ(n:ℤ). 1≤n"),
		Case("ClosedRational","λ(x:ℚ).λ(y:ℚ).x≤y∧y≤x","λ(x:ℚ). λ(y:ℚ). x=y"),
		Case("ApartNatural","λ(n:ℕ).λ(m:ℕ).n<m∨m<n","λ(n:ℕ). λ(m:ℕ). n≠m"),
		// Orders that known ones imply by linear arithmetic.
		Case("ImpliedNatural","λ(k:ℕ).λ(n:ℕ).[k+1<n]*[k<n]","λ(k:ℕ). λ(n:ℕ). [k+1<n]"),
		Case("ImpliedNaturalSuccessor","λ(k:ℕ).λ(n:ℕ).[k<n]*[k≤n+1]","λ(k:ℕ). λ(n:ℕ). [k<n]"),
		Case("ImpliedNaturalNonzero","λ(k:ℕ).λ(n:ℕ).[k<n]*[n≠0]","λ(k:ℕ). λ(n:ℕ). [k<n]"),
		Case("ImpliedNaturalPoint","λ(k:ℕ).λ(n:ℕ).[k<n]*[k+1=n]","λ(k:ℕ). λ(n:ℕ). [(k+1)=n]"),
		Case("ImpliedNaturalTwo","λ(k:ℕ).λ(n:ℕ).λ(m:ℕ).[k<n∧n<m]*[k<m]","λ(k:ℕ). λ(n:ℕ). λ(m:ℕ). [k<n∧n<m]"),
		Case("ImpliedNaturalHalf","λ(n:ℕ).[n≠0]*[divN(n,2)<n]","λ(n:ℕ). [n≠0]"),
		Case("ImpliedInteger","λ(k:ℤ).λ(n:ℤ).[k<n]*[k≤n-1]","λ(k:ℤ). λ(n:ℤ). [k<n]"),
		Case("ImpliedKept","λ(k:ℕ).λ(n:ℕ).[k<n]*[k+1<n]","λ(k:ℕ). λ(n:ℕ). [k+1<n]"),
		Case("FloorDifference","λ(n:ℕ).λ(m:ℕ).[m≤n]*floorN((n:ℝ)-m)","λ(n:ℕ). λ(m:ℕ). [m≤n]·(n sub m)"),
		Case("FloorDifferenceOne","λ(n:ℕ).[2≤n]*floorN((n:ℝ)-1)","λ(n:ℕ). [2≤n]·(n sub 1)"),
		Case("FloorDifferenceKept","λ(n:ℕ).floorN((n:ℝ)-1)","λ(n:ℕ). floorN(n-1)"),
		// Guards of the operands of strict operations.
		Case("GuardOfGuard","λ(p:𝔹).λ(q:𝔹).λ(f:ℕ→ℕ).λ(n:ℕ).guard(guard(p,q),f(n))","λ(p:𝔹). λ(q:𝔹). λ(f:ℕ→ℕ). λ(n:{n:ℕ | p∧q}). f(n)"),
		Case("GuardOfEmbedding","λ(p:𝔹).λ(f:ℕ→ℕ).λ(n:ℕ).(guard(p,f(n)):ℝ)+1/2","λ(p:𝔹). λ(f:ℕ→ℕ). λ(n:{n:ℕ | p}). (f(n)+1/2:ℝ)"),
		Case("GuardOfSum","λ(p:𝔹).λ(q:𝔹).λ(f:ℕ→ℕ).λ(n:ℕ).guard(p,f(n))+guard(q,f(n))","λ(p:𝔹). λ(q:𝔹). λ(f:ℕ→ℕ). λ(n:{n:ℕ | p∧q}). 2·f(n)"),
		Case("GuardOfRoot","λ(f:ℕ→ℝ).λ(x:ℝ).sqrt(guard(0≤x,f(1)))","λ(f:ℕ→ℝ). λ(x:{x:ℝ | 0≤x}). sqrt(f(1))"),
		Case("GuardOfMask","λ(p:𝔹).λ(q:𝔹).λ(f:ℝ→ℝ).λ(x:ℝ).[guard(p,q)]*f(x)","λ(p:𝔹). λ(q:𝔹). λ(f:ℝ→ℝ). λ(x:{x:ℝ | p}). [q]·f(x)"),
		Case("GuardOfMaskKept","λ(p:𝔹).λ(f:ℕ→ℕ).λ(n:ℕ).[n≤2]*guard(p,f(n))+1","λ(p:𝔹). λ(f:ℕ→ℕ). λ(n:ℕ). [n≤2]·(guard(p,f(n)))+1"),
		Case("GuardOfChoice","λ(p:𝔹).λ(q:𝔹).λ(f:ℝ→ℝ).λ(x:ℝ).if guard(p,q) then f(x) else 1","λ(p:𝔹). λ(q:𝔹). λ(f:ℝ→ℝ). λ(x:{x:ℝ | p}). [q]·f(x)+[¬q]"),
		Case("GuardOfConjunction","λ(p:𝔹).λ(q:𝔹).λ(f:ℕ→𝔹).λ(n:ℕ).guard(p,q)∧f(n)","λ(p:𝔹). λ(q:𝔹). λ(f:ℕ→𝔹). λ(n:{n:ℕ | p}). q∧f(n)"),
		Case("GuardOfConjunctionKept","λ(p:𝔹).λ(f:ℕ→𝔹).λ(n:ℕ).f(n)∧guard(p,f(n))","λ(p:𝔹). λ(f:ℕ→𝔹). λ(n:ℕ). f(n)∧(guard(p,f(n)))"),
		Case("GuardOfArgument","λ(p:𝔹).λ(f:ℕ→ℕ).λ(n:ℕ).f(guard(p,f(guard(1≤n,n sub 1))))","λ(p:𝔹). λ(f:ℕ→ℕ). λ(n:{n:ℕ | p∧n≠0}). f(f(n sub 1))"),
		Case("GuardOfCall","λ(f:ℕ→ℕ).λ(g:ℕ→ℝ).λ(n:ℕ).[guard(defined(f(n)),n≤3)]*g(n)","λ(f:ℕ→ℕ). λ(g:ℕ→ℝ). λ(n:{n:ℕ | (n∈domain(f))}). [n≤3]·g(n)"),
		// Scalars under a test inside the functions, sums and tuples below it.
		Case("InnerCount","λ(f:ℕ→ℝ).λ(n:ℕ).[n=3]*(∑(k:ℕ).[k<n]*f(k))","λ(f:ℕ→ℝ). λ(n:ℕ). [n=3]·(f(0)+f(1)+f(2))"),
		Case("InnerCountZero","λ(f:ℕ→ℝ).λ(n:ℕ).[n=0]*(∑(k:ℕ).[k<n]*f(k))","λ(f:ℕ→ℝ). λ(n:ℕ). (0:ℝ)"),
		Case("InnerCountGuard","λ(f:ℕ→ℝ).λ(n:ℕ).guard(n=2,∑(k:ℕ).[k<n]*f(k))","λ(f:ℕ→ℝ). λ(n:{n:ℕ | n=2}). f(0)+f(1)"),
		Case("InnerPair","λ(f:ℕ×ℕ→ℝ).λ(n:ℕ).[n=2]*f((n,n+1))","λ(f:ℕ^2→ℝ). λ(n:ℕ). [n=2]·f(2,3)"),
		Case("InnerVariable","λ(f:ℕ→ℝ).λ(n:ℕ).if n≤0 then f(n) else f(n sub 1)","λ(f:ℕ→ℝ). λ(n:ℕ). [n=0]·f(0)+[n≠0]·f(n sub 1)"),
		Case("InnerFunction","λ(n:ℕ).λ(f:ℕ→ℝ).[n=2]*f(n+1)","λ(n:ℕ). λ(f:ℕ→ℝ). [n=2]·f(3)"),
		Case("InnerFunctionTwo","λ(n:ℕ).λ(k:ℕ).λ(f:ℕ→ℝ).[k<n]*f(floorN((n:ℝ)-k))","λ(n:ℕ). λ(k:ℕ). λ(f:ℕ→ℝ). [k<n]·f(n sub k)"),
		Case("InnerRow","λ(n:ℕ).λ(f:ℕ→ℝ).∑(k:ℕ).[k<n]*f(floorN(min(k,n)))","λ(n:ℕ). λ(f:ℕ→ℝ). ∑(k:ℕ). [k<n]·(f(k))"),
		Case("InnerRowReversed","λ(n:ℕ).λ(f:ℕ→ℝ).∑(k:ℕ).[k<n]*f(floorN((n:ℝ)-1-k))","λ(n:ℕ). λ(f:ℕ→ℝ). ∑(k:ℕ). [k<n]·(f(k))"),
		Case("InnerRowOutside","λ(f:ℕ→ℝ).λ(n:ℕ).[n=2]*(∑(k:ℕ).[k<n+1]*f(n+k))","λ(f:ℕ→ℝ). λ(n:ℕ). [n=2]·(f(2)+f(3)+f(4))"),
		Case("InnerRowClosed","λ(f:ℕ→ℝ).∑(k:ℕ).[k<100]*f(floorN(min(k,120)))","λ(f:ℕ→ℝ). ∑(k:ℕ). [k<100]·(f(k))"),
		Case("InnerChoose","λ(n:ℕ).[n=2]*(∑(k:ℕ).[k<7]*choose(n,k))","λ(n:ℕ). ([n=2]·4:ℕ)"),
		Case("InnerChoice","λ(f:ℕ→ℕ→ℕ).λ(n:ℕ).if n=0 then f(n) else f(n+1)","λ(f:ℕ→ℕ→ℕ). λ(n:ℕ). (if n=0 then f(0) else f(n+1))"),
		Case("InnerKept","λ(f:ℕ→ℝ).λ(n:ℕ).[n≤3]*f(n)","λ(f:ℕ→ℝ). λ(n:ℕ). [n≤3]·f(n)"),
		// Whether masks are there.
		Case("DefinedMask","λ(p:ℕ→𝔹).λ(n:ℕ).defined([p(n)]*3)","λ(p:ℕ→𝔹). λ(n:ℕ). (n∈domain(p))"),
		Case("DefinedMaskKept","λ(p:ℕ→𝔹).λ(f:ℕ→ℝ).λ(n:ℕ).defined([p(n)]*f(n))","λ(p:ℕ→𝔹). λ(f:ℕ→ℝ). λ(n:ℕ). defined([p(n)]·f(n))"),
		Case("DefinedMaskOrder","λ(x:ℝ).λ(y:ℝ).defined([x≤y]*y⁻¹)","λ(x:ℝ). λ(y:ℝ). y<x∨y≠0"),
		Case("DefinedMaskDomain","λ(f:ℕ→ℝ).λ(n:ℕ).[n≤3]*f(n)-[n≤3]*f(n)","λ(f:ℕ→ℝ). λ(n:{n:ℕ | 4≤n∨((n∈domain(f)))}). (0:ℝ)"),
		// Whether a literal is in the domain of a function.
		Case("LiteralMember","λ(h:ℕ→ℝ).defined(h(0))","λ(h:ℕ→ℝ). (0∈domain(h))"),
		Case("LiteralMemberInteger","λ(h:ℤ→ℝ).defined(h(-2))","λ(h:ℤ→ℝ). (-2∈domain(h))"),
		Case("LiteralMemberReal","λ(h:ℝ→ℝ).defined(h(1/2))","λ(h:ℝ→ℝ). ((1/2:ℝ)∈domain(h))"),
		Case("LiteralMemberRational","λ(h:ℚ→ℕ).defined(h(3))","λ(h:ℚ→ℕ). ((3:ℚ)∈domain(h))"),
		Case("LiteralMemberBoth","λ(h:ℕ→ℝ).defined(h(0)+h(1))","λ(h:ℕ→ℝ). ((0∈domain(h)))∧((1∈domain(h)))"),
		Case("LiteralMemberMask","λ(p:𝔹).λ(h:ℕ→ℝ).defined([p]*h(0))","λ(p:𝔹). λ(h:ℕ→ℝ). ¬p∨((0∈domain(h)))"),
		Case("LiteralMemberKept","λ(h:ℕ→ℝ).λ(n:ℕ).defined(h(n))","λ(h:ℕ→ℝ). λ(n:ℕ). (n∈domain(h))"),
		// Orders of a natural and a quotient, by the dividend.
		Case("StrideOrderBelow","λ(n:ℕ).λ(k:ℕ).[k<divN(n,2)]*[2*k+1<n]","λ(n:ℕ). λ(k:ℕ). [k<divN(n,2)]"),
		Case("StrideOrderAbove","λ(n:ℕ).λ(k:ℕ).[divN(n,2)<k]*[n<2*k]","λ(n:ℕ). λ(k:ℕ). [divN(n,2)<k]"),
		Case("StrideOrderReached","λ(n:ℕ).[6≤n]*[2≤divN(n,3)]","λ(n:ℕ). [6≤n]"),
		Case("StrideOrderNonzero","λ(n:ℕ).[divN(n,3)≠0]*[3≤n]","λ(n:ℕ). [divN(n,3)≠0]"),
		Case("StrideOrderEverywhere","λ(n:ℕ).2*divN(n,2)≤n+1","λ(n:ℕ). true"),
		Case("StrideOrderMonotone","λ(n:ℕ).λ(m:ℕ).[n≤m]*[divN(n,2)≤divN(m,2)]","λ(n:ℕ). λ(m:ℕ). [n≤m]"),
		Case("StrideOrderGreater","λ(n:ℕ).max(divN(n,2),n)","λ(n:ℕ). (n:ℝ)"),
		Case("StrideOrderRow","λ(n:ℕ).∑(x:ℕ).[x<divN(n,2)]*([2*x≤n]*2^x)","λ(n:ℕ). (2^divN(n,2)-1:ℝ)"),
		Case("StrideOrderDifference","λ(n:ℕ).∑(x:ℕ).[x<divN(n,2)]*(2^x*((n sub 2*x):ℝ))","λ(n:ℕ). (-n+(n+4-2·divN(n,2))·2^divN(n,2)-4:ℝ)"),
		Case("StrideOrderKept","λ(n:ℕ).n≤3*divN(n,3)","λ(n:ℕ). n≤3·divN(n,3)"),
		// Powers of -1 by the parity of the exponent.
		Case("ParityMultiple","λ(n:ℕ).((-1)^(3*n):ℝ)","λ(n:ℕ). ((-1)^n:ℝ)"),
		Case("ParityEven","λ(n:ℕ).((-1)^(2*n):ℝ)","λ(n:ℕ). (1:ℝ)"),
		Case("ParitySum","λ(n:ℕ).λ(x:ℕ).((-1)^(n+3*x+2):ℚ)","λ(n:ℕ). λ(x:ℕ). ((-1)^(n+x):ℚ)"),
		Case("ParityDifference","λ(n:ℕ).λ(x:ℕ).[3*x≤n]*((-1)^(n sub 3*x):ℤ)","λ(n:ℕ). λ(x:ℕ). ([3·x≤n]·(-1)^(n+x):ℤ)"),
		Case("ParityComplex","λ(z:ℂ).λ(n:ℕ).z*(-1:ℂ)^(2*n+1)","λ(z:ℂ). λ(n:ℕ). -z"),
		Case("ParityKept","λ(n:ℕ).((-1)^(n+1):ℝ)","λ(n:ℕ). ((-1)^(n+1):ℝ)"),
		// Two summands together, where that is smaller.
		Case("SmallerSumLike","λ(x:ℝ).λ(y:ℝ).(x+1)*y+y","λ(x:ℝ). λ(y:ℝ). y·(x+2)"),
		Case("SmallerSumBeside","λ(x:ℝ).λ(y:ℝ).(x+1)*y+y+x^2","λ(x:ℝ). λ(y:ℝ). x^2+y·(x+2)"),
		Case("SmallerSumExponential","λ(x:ℝ).exp(x)*(x+1)+exp(x)","λ(x:ℝ). (x+2)·exp(x)"),
		Case("SmallerSumPartial","λ(x:ℝ).(x+1)*log(x)+log(x)","λ(x:{x:ℝ | 0<x}). (x+2)·log(x)"),
		Case("SmallerSumReciprocals","λ(x:ℝ).1/(x^2+1)-1/(x^2+2)","λ(x:ℝ). (x^2+1)⁻¹·(x^2+2)⁻¹"),
		Case("SmallerSumPoles","λ(x:ℝ).x/(x+1)-x/(x+2)","λ(x:{x:ℝ | x≠-1∧x≠-2}). x·(x+1)⁻¹·(x+2)⁻¹"),
		Case("SmallerSumNatural","λ(n:ℕ).(1/(n+1)-1/(n+2):ℝ)","λ(n:ℕ). ((n+1)⁻¹·(n+2)⁻¹:ℝ)"),
		Case("SmallerSumComplex","λ(z:ℂ).λ(w:ℂ).(z+1)*w+w","λ(z:ℂ). λ(w:ℂ). w·(z+2)"),
		Case("SmallerSumArgument","λ(f:ℝ→ℝ).λ(x:ℝ).f((x+1)*exp(x)+exp(x))","λ(f:ℝ→ℝ). λ(x:ℝ). f((x+2)·exp(x))"),
		Case("SmallerSumTest","λ(x:ℝ).[(x+1)*exp(x)+exp(x)≤2]","λ(x:ℝ). [(x+2)·exp(x)≤2]"),
		Case("SmallerSumKept","λ(x:ℝ).λ(y:ℝ).x*y+y","λ(x:ℝ). λ(y:ℝ). x·y+y"),
		// Sums whose terms read the index and what it leaves of the bound.
		Case("BinomialWeights","λ(n:ℕ).λ(p:ℝ).∑(k:ℕ).if k≤n then choose(n,k)*p^k*(1-p)^(n sub k) else 0","λ(n:ℕ). λ(p:ℝ). (1:ℝ)"),
		Case("BinomialMean","λ(n:ℕ).λ(p:ℝ).∑(k:ℕ).if k≤n then (k:ℝ)*choose(n,k)*p^k*(1-p)^(n sub k) else 0","λ(n:ℕ). λ(p:ℝ). p·n"),
		Case("BinomialTwoVariables","λ(n:ℕ).λ(x:ℝ).λ(y:ℝ).∑(k:ℕ).if k≤n then choose(n,k)*x^k*y^(n sub k) else 0","λ(n:ℕ). λ(x:ℝ). λ(y:ℝ). (x+y)^n"),
		Case("QuotientsBackwards","λ(n:ℕ).λ(x:ℝ).∑(k:ℕ).if k<n then x^k*tgamma(n sub k)⁻¹ else 0","λ(n:ℕ). λ(x:ℝ). ∑(k:ℕ). [k<n]·(tgamma(n sub k)⁻¹·x^k)"),
		// Quotients under a mask by orders, whose sums over one another cancel nothing.
		Case("MaskedQuotients","λ(n:ℕ).λ(q:ℝ).[-1<q∧q<1]·((1-q)⁻¹·q^(n+1)+(q^n-1)·(q-1)⁻¹)","λ(n:ℕ). λ(q:ℝ). [-1<q∧q<1]·(-q^n-(q-1)⁻¹)"),
		Case("MaskedQuotientsFloor","λ(a:ℤ).λ(q:ℝ).[-1<q∧q<1]·((1-q)⁻¹·q^floorN(a+1)+(q^floorN(a)-1)·(q-1)⁻¹)","λ(a:ℤ). λ(q:ℝ). [-1<q∧q<1]·((q^floorN(a)-q^floorN(a+1)-1)·(q-1)⁻¹)"),
		// Logarithms of a quotient by their base.
		Case("LogQuotient","λ(n:ℕ).[2≤n]*(logN(2,divN(n,2))+1)","λ(n:ℕ). logN(2,n)"),
		Case("LogQuotientPower","λ(n:ℕ).[2≤n]*(2*2^logN(2,divN(n,2)))","λ(n:ℕ). [2≤n]·2^logN(2,n)"),
		Case("LogPositive","λ(b:ℕ).λ(n:ℕ).nonzeroN(logN(b,n))","λ(b:ℕ). λ(n:{n:ℕ | 2≤b}). b≤n"),
		Case("LogBelowBase","λ(n:ℕ).[3≤n]*logN(3,n)","λ(n:ℕ). logN(3,n)"),
		// What the branches of a choice share of the calls that they read.
		Case("SharedAcrossChoice","λ(g:ℕ→ℝ).λ(n:ℕ).if n=0 then g(n)+1 else g(n)+n","λ(g:ℕ→ℝ). λ(n:ℕ). g(n)+(n+[n=0])"),
		Case("SharedFactorAcrossChoice","λ(g:ℕ→ℝ).λ(h:ℕ→ℝ).λ(n:ℕ).if n<5 then g(n)*h(n) else g(n)*(h(n)+1)","λ(g:ℕ→ℝ). λ(h:ℕ→ℝ). λ(n:ℕ). g(n)·(h(n)+[5≤n])"),
		Case("SharedNothing","λ(g:ℕ→ℝ).λ(h:ℕ→ℝ).λ(n:ℕ).if n<5 then g(n) else h(n)","λ(g:ℕ→ℝ). λ(h:ℕ→ℝ). λ(n:ℕ). [n≤4]·g(n)+[5≤n]·h(n)"),
		// Sums and products spread out where they read smaller so.
		Case("SpreadPredecessor","λ(n:ℕ).((5*(n-1)+5):ℝ)","λ(n:ℕ). (5·n:ℝ)"),
		Case("SpreadSuccessor","λ(n:ℕ).2*(n+1)+2","λ(n:ℕ). 2·n+4"),
		Case("SpreadNested","λ(n:ℕ).2*(n+1+n)","λ(n:ℕ). 4·n+2"),
		Case("SpreadProducts","λ(n:ℕ).((n-1)*(n-2)-n*(n-3):ℝ)","λ(n:ℕ). (2:ℝ)"),
		// Series of powers over factorials.
		Case("SeriesOfFactorials","∑(k:ℕ).(tgamma(k+1)⁻¹:ℝ)","e"),
		Case("SeriesOfPowersOverFactorials","λ(x:ℝ).∑(k:ℕ).x^k*tgamma(k+1)⁻¹","λ(x:ℝ). exp(x)"),
		Case("SeriesOfSquaresOverFactorials","λ(x:ℝ).∑(k:ℕ).(k:ℝ)^2*x^k*tgamma(k+1)⁻¹","λ(x:ℝ). x·(x+1)·exp(x)"),
		Case("SeriesWithParameter","λ(x:ℝ).∑(k:ℕ).(tgamma(k+1)⁻¹*(x+k)^2)","λ(x:ℝ). x^2·e+2·x·e+2·e"),
		Case("SeriesOfTwoPowers","λ(x:ℝ).∑(k:ℕ).(2:ℝ)^k*x^k*tgamma(k+1)⁻¹","λ(x:ℝ). exp(2·x)"),
		// Sums with binomial weights.
		Case("BinomialRow","λ(n:ℕ).∑(k:ℕ).if k≤n then (choose(n,k):ℝ) else 0","λ(n:ℕ). (2^n:ℝ)"),
		Case("BinomialRowWhole","λ(n:ℕ).∑(k:ℕ).(choose(n,k):ℝ)","λ(n:ℕ). (2^n:ℝ)"),
		Case("BinomialShifted","λ(n:ℕ).λ(a:ℝ).∑(k:ℕ).if k≤n then (a+k)*choose(n,k) else 0","λ(n:ℕ). λ(a:ℝ). a·2^n+[n≠0]·(n·2^(n sub 1))"),
		// Tests that fail at finitely many numbers.
		Case("FiniteTestVanishing","λ(n:ℕ).([2≤n]*n*(n-1):ℝ)","λ(n:ℕ). (n·(n-1):ℝ)"),
		Case("FiniteTestJoined","λ(n:ℕ).if n≤1 then (n:ℝ) else (n^2-n+n:ℝ)","λ(n:ℕ). (n^2:ℝ)"),
		Case("FiniteTestThree","λ(n:ℕ).([3≤n]*n*(n-1)*(n-2):ℝ)","λ(n:ℕ). (n·(n-1)·(n-2):ℝ)"),
		Case("FiniteTestKept","λ(n:ℕ).([2≤n]*(n-1):ℝ)","λ(n:ℕ). ([2≤n]·(n-1):ℝ)"),
		// Exponentials of a multiple of a sum that reads the index.
		Case("SeriesOfExponentials","λ(s:ℝ).λ(x:ℝ).∑(k:ℕ).exp(s*(x+k))*tgamma(k+1)⁻¹","λ(s:ℝ). λ(x:ℝ). exp(s·x+exp(s))"),
		Case("GeometricExponentials","λ(s:ℝ).λ(x:ℝ).∑(k:ℕ).exp(s*(x+k))*(1/2:ℝ)^k","λ(s:ℝ). λ(x:{x:ℝ | exp(s)<2}). (-1/2·exp(s)+1)⁻¹·exp(s·x)"),
		// Powers of one base whose exponents differ by a literal.
		Case("PowerOffsetsCancel","λ(n:ℕ).2*(1/2:ℝ)^(n+1)-(1/2:ℝ)^n","λ(n:ℕ). (0:ℝ)"),
		Case("PowerOffsetsInteger","λ(n:ℕ).(3:ℤ)^(n+1)-3^n","λ(n:ℕ). (2·3^n:ℤ)"),
		Case("PowerOffsetsRational","λ(n:ℕ).(1/2)^(n+1)-(1/2)^n","λ(n:ℕ). -1/2·(1/2)^n"),
		Case("PowerOffsetsNatural","λ(n:ℕ).3*2^(n+1)","λ(n:ℕ). 6·2^n"),
		Case("PowerOffsetsWeighted","λ(n:ℕ).(n+2)*2^(n+1)-n*2^n","λ(n:ℕ). ((n+4)·2^n:ℤ)"),
		Case("PowerOffsetsVariable","λ(x:ℝ).λ(n:ℕ).x^(n+2)-x^2*x^n","λ(x:ℝ). λ(n:ℕ). (0:ℝ)"),
		Case("PowerOffsetsComplex","λ(z:ℂ).λ(n:ℕ).z^(n+1)-z*z^n","λ(z:ℂ). λ(n:ℕ). (0:ℂ)"),
		Case("PowerOffsetsKept","λ(n:ℕ).2^(n+1)-1","λ(n:ℕ). 2^(n+1)-1"),
		// Sums whose coefficients are in several variables.
		Case("SeveralPowers","λ(p:ℝ).λ(q:ℝ).λ(n:ℕ).p*(1/2*3^n)+q*3^n-p*(1/2)","λ(p:ℝ). λ(q:ℝ). λ(n:ℕ). (p·(1/2)+q)·3^n-p·(1/2)"),
		Case("SeveralKept","λ(p:ℝ).λ(q:ℝ).λ(x:ℝ).p*x+q*x","λ(p:ℝ). λ(q:ℝ). λ(x:ℝ). p·x+q·x"),
		// Tests in the terms of a sum that do not bound its index alone.
		Case("SumMaskOutside","λ(p:ℕ→𝔹).λ(x:ℕ).∑(k:ℕ).[p(x)]*(1/2:ℝ)^(k+1)","λ(p:ℕ→𝔹). λ(x:ℕ). [p(x)]"),
		Case("SumBoundBeside","λ(m:ℕ).λ(x:ℕ).∑(k:ℕ).[x+k≤m]*(1/2:ℝ)^(k+1)","λ(m:ℕ). λ(x:ℕ). [x≤m]·(-(1/2)^((m sub x)+1)+1)"),
		Case("SumBoundBetween","λ(m:ℕ).λ(x:ℕ).λ(y:ℕ).∑(k:ℕ).[x+k+y<m]*(1/2:ℝ)^(k+1)","λ(m:ℕ). λ(x:ℕ). λ(y:ℕ). [x+y≤m]·(-(1/2)^(m sub (x+y))+1)"),
		Case("SumBoundBelow","λ(m:ℕ).λ(x:ℕ).∑(k:ℕ).[m≤x+k]*(1/2:ℝ)^(k+1)","λ(m:ℕ). λ(x:ℕ). [m≤x]+[x<m]·(1/2)^(m sub x)"),
		Case("SumBoundAbove","λ(m:ℕ).λ(x:ℕ).∑(k:ℕ).[m<k+x]*(1/2:ℝ)^(k+1)","λ(m:ℕ). λ(x:ℕ). [m<x]+[x≤m]·(1/2·(1/2)^(m sub x))"),
		Case("SumPowerBehind","λ(h:ℕ→ℕ).λ(q:ℝ).∑(k:ℕ).[-1<q∧q<1]*q^(h(0)+k)","λ(h:ℕ→ℕ). λ(q:ℝ). [-1<q]·([q<1]·((-q+1)⁻¹·q^h(0)))"),
		// A term beside a finite sum that is the next at one end of it.
		Case("SumExtendedFirst","λ(x:ℕ→ℝ).λ(n:ℕ).x(0)+(∑(i:ℕ).[i<n]*x(i+1))","λ(x:ℕ→ℝ). λ(n:ℕ). ∑(i:ℕ). [i<n+1]·(x(i))"),
		Case("SumExtendedLast","λ(x:ℕ→ℝ).λ(n:ℕ).2*x(n)+(∑(i:ℕ).[i<n]*(2*x(i)))","λ(x:ℕ→ℝ). λ(n:ℕ). ∑(i:ℕ). [i<n+1]·(2·x(i))"),
		Case("SumExtendedBeside","λ(x:ℕ→ℝ).λ(n:ℕ).x(n)+(∑(i:ℕ).[i<n]*x(i))+1","λ(x:ℕ→ℝ). λ(n:ℕ). (∑(i:ℕ). [i<n+1]·(x(i)))+1"),
		Case("SumExtendedComplex","λ(x:ℕ→ℂ).λ(n:ℕ).2*x(0)+(∑(i:ℕ).[i<n]*(2*x(i+1)))","λ(x:ℕ→ℂ). λ(n:ℕ). ∑(i:ℕ). [i<n+1]·(2·x(i))"),
		Case("SumExtendedTwoReads","λ(x:ℕ→ℝ).λ(n:ℕ).(∑(i:ℕ).[i<n]*(x(i)*x(i+1)))+x(n)*x(n+1)","λ(x:ℕ→ℝ). λ(n:ℕ). ∑(i:ℕ). [i<n+1]·(x(i)·x(i+1))"),
		Case("SumExtendedUnder","λ(x:ℕ→ℝ).λ(n:ℕ).if n=0 then 0 else x(1)+(∑(i:ℕ).[i<n sub 1]*x(i+2))","λ(x:ℕ→ℝ). λ(n:ℕ). ∑(i:ℕ). [i<n]·(x(i+1))"),
		Case("SumNotExtended","λ(x:ℕ→ℝ).λ(n:ℕ).(∑(i:ℕ).[i<n]*(x(i)*(n-i)))+x(n)","λ(x:ℕ→ℝ). λ(n:ℕ). x(n)+(∑(i:ℕ). [i<n]·(x(i)·(n-i)))"),
		Case("SumNotExtendedOther","λ(x:ℕ→ℝ).λ(n:ℕ).x(1)+(∑(i:ℕ).[i<n]*x(i+1))","λ(x:ℕ→ℝ). λ(n:ℕ). x(1)+(∑(i:ℕ). [i<n]·(x(i+1)))"),
		// A power at a number less a smaller one, times its base or a power of it.
		Case("TruncatedPower","λ(m:ℕ).λ(n:ℕ).[n≠0]*(m*m^(n sub 1))","λ(m:ℕ). λ(n:ℕ). [n≠0]·m^n"),
		Case("TruncatedPowerInteger","λ(x:ℤ).λ(n:ℕ).[1≤n]*(x*x^(n sub 1))","λ(x:ℤ). λ(n:ℕ). [n≠0]·x^n"),
		Case("TruncatedPowerRational","λ(x:ℚ).λ(n:ℕ).[2≤n]*(x^3*x^(n sub 2))","λ(x:ℚ). λ(n:ℕ). [2≤n]·x^(n+1)"),
		Case("TruncatedPowerReal","λ(x:ℝ).λ(n:ℕ).[n≠0]*(x^2*x^(n sub 1)-x*x^n)","λ(x:ℝ). λ(n:ℕ). (0:ℝ)"),
		Case("TruncatedPowerComplex","λ(z:ℂ).λ(n:ℕ).[2≤n]*(z*z^(n sub 2))","λ(z:ℂ). λ(n:ℕ). [2≤n]·z^(n sub 1)"),
		Case("TruncatedPowerFactors","λ(m:ℕ).λ(n:ℕ).[n≠0]*(5*m*m^(n sub 1)+n)","λ(m:ℕ). λ(n:ℕ). [n≠0]·(n+5·m^n)"),
		Case("TruncatedPowerFree","λ(m:ℕ).λ(n:ℕ).m*m^(n sub 1)","λ(m:ℕ). λ(n:ℕ). m·m^(n sub 1)"),
		// A term under a test that fails at one point beside one whose test is that of
		// the point and another, and under two tests of which one is not needed.
		Case("JointTestPower","λ(m:ℕ).λ(n:ℕ).[m≠0]*m^n+[m=0]*[n=0]","λ(m:ℕ). λ(n:ℕ). m^n"),
		Case("JointTestReversed","λ(m:ℕ).λ(n:ℕ).[m≠0]*m^n+[n=0]*[m=0]","λ(m:ℕ). λ(n:ℕ). m^n"),
		Case("JointTestInteger","λ(m:ℤ).λ(n:ℕ).[m≠0]*m^n+[m=0]*[n=0]","λ(m:ℤ). λ(n:ℕ). m^n"),
		Case("JointTestReal","λ(x:ℝ).λ(n:ℕ).[x≠0]*x^n+[x=0]*[n=0]+n","λ(x:ℝ). λ(n:ℕ). n+x^n"),
		Case("JointTestBoth","λ(m:ℕ).λ(n:ℕ).[n≠0∧m≠0]*m^n","λ(m:ℕ). λ(n:ℕ). [n≠0]·m^n"),
		Case("JointTestProduct","λ(x:ℝ).λ(y:ℝ).[x≠0∧y≠0]*(x*y)","λ(x:ℝ). λ(y:ℝ). x·y"),
		Case("JointTestKept","λ(m:ℕ).λ(n:ℕ).[m≠0]*(m+n)+[m=0]*[n=0]","λ(m:ℕ). λ(n:ℕ). [m≠0]·(m+n)+[m=0∧n=0]"),
		// The inverse of a sum against any factor that the sum divides.
		Case("DivisionApart","λ(x:ℝ).λ(y:ℝ).[x≠1]*((x^2-1)*(y+1)*(x-1)⁻¹)","λ(x:ℝ). λ(y:ℝ). [x≠1]·((x+1)·(y+1))"),
		Case("DivisionCubic","λ(x:ℝ).λ(y:ℝ).[x≠1]*((x-1)⁻¹*(y+1)*(x^3-1))","λ(x:ℝ). λ(y:ℝ). [x≠1]·((y+1)·(x^2+x+1))"),
		Case("DivisionHalf","λ(m:ℕ).λ(n:ℕ).[m≠1]*(m*(1/2*m-1/2)*((m:ℝ)-1)⁻¹*((m:ℝ)^n-1))","λ(m:ℕ). λ(n:ℕ). (1/2·m·(m^n-1):ℝ)"),
		Case("DivisionTwo","λ(x:ℝ).λ(y:ℝ).[x≠1∧y≠1]*((x-1)⁻¹*(y-1)⁻¹*(2*x-2)*(3*y-3)*(x+y))","λ(x:ℝ). λ(y:ℝ). [x≠1∧y≠1]·(6·x+6·y)"),
		Case("DivisionKept","λ(x:ℝ).λ(y:ℝ).[x≠1]*((x-1)⁻¹*(y+1)*(x^2+1))","λ(x:ℝ). λ(y:ℝ). [x≠1]·((y+1)·(x^2+1)·(x-1)⁻¹)"),
		// Products with embeddings multiplied out where summands cancel, and literals
		// on both sides of an embedding.
		Case("SpreadCastPower","λ(x:ℝ).(x-2*floorN(x))*floorN(x)+floorN(x)*(floorN(x)+1)","λ(x:ℝ). x·floorN(x)+floorN(x)-floorN(x)^2"),
		Case("LiteralCastHalf","λ(n:ℕ).(1/2:ℚ)*((2*n:ℕ):ℚ)","λ(n:ℕ). (n:ℚ)"),
		Case("LiteralCastPower","λ(n:ℕ).λ(m:ℕ).(1/2:ℚ)*((2*n*2^m:ℕ):ℚ)","λ(n:ℕ). λ(m:ℕ). (n·2^m:ℚ)"),
		Case("LiteralCastThird","λ(n:ℕ).(1/3:ℚ)*((2*n:ℕ):ℚ)","λ(n:ℕ). 2/3·n"),
		// Sums whose terms all need a value that does not read the index.
		Case("ValuedSumShifted","λ(m:ℕ).λ(g:ℕ→ℝ).λ(n:ℕ).∑(k:ℕ).[k≤m]*((g(n)+k)*((m:ℝ)+1)⁻¹)","λ(m:ℕ). λ(g:ℕ→ℝ). λ(n:ℕ). g(n)+1/2·m"),
		Case("ValuedSumScaled","λ(m:ℕ).λ(g:ℕ→ℝ).λ(n:ℕ).∑(k:ℕ).[k≤m]*(g(n)*(k:ℝ)*((m:ℝ)+1)⁻¹)","λ(m:ℕ). λ(g:ℕ→ℝ). λ(n:ℕ). g(n)·(1/2)·m"),
		Case("ValuedSumEmpty","λ(m:ℕ).λ(g:ℕ→ℝ).λ(n:ℕ).∑(k:ℕ).[k<m]*((g(n)+k)*(m:ℝ)⁻¹)","λ(m:ℕ). λ(g:ℕ→ℝ). λ(n:ℕ). [m≠0]·(g(n)+1/2·m-1/2)"),
		Case("ValuedSumTwo","λ(m:ℕ).λ(g:ℕ→ℝ).λ(n:ℕ).∑(k:ℕ).[k<m]*(g(n)*g(n+1)+k)","λ(m:ℕ). λ(g:ℕ→ℝ). λ(n:ℕ). [m≠0]·(g(n)·g(n+1)·m)+m·(1/2·m-1/2)"),
		Case("ValuedSumPower","λ(g:ℕ→ℝ).λ(n:ℕ).∑(k:ℕ).[k<n]*((g(n)+k)*(1/2)^k)","λ(g:ℕ→ℝ). λ(n:ℕ). [n≠0]·((-2·g(n)-2·n-2)·(1/2)^n+2·g(n)+2)"),
		Case("ValuedSumKept","λ(p:ℕ→ℝ).λ(g:ℕ→ℝ).λ(n:ℕ).∑(k:ℕ).[k<n]*(p(k)*(g(n)+k))","λ(p:ℕ→ℝ). λ(g:ℕ→ℝ). λ(n:ℕ). ∑(k:ℕ). [k<n]·(p(k)·(g(n)+k))"),
		Case("SumKeptNatural","λ(g:ℕ→ℕ).λ(n:ℕ).∑(k:ℕ).[k<n]*(g(k)+k)","λ(g:ℕ→ℕ). λ(n:ℕ). ∑(k:ℕ). [k<n]·(g(k)+k)"),
		Case("SumKeptInteger","λ(g:ℕ→ℤ).λ(n:ℕ).∑(k:ℕ).[k<n]*(2*g(k)+k)","λ(g:ℕ→ℤ). λ(n:ℕ). ∑(k:ℕ). [k<n]·(2·g(k)+k)"),
		// So are sums of values in ℕ and ℤ that a term beside them continues.
		Case("SumExtendedNatural","λ(x:ℕ→ℕ).λ(n:ℕ).(∑(i:ℕ).[i<n]*x(i))+x(n)","λ(x:ℕ→ℕ). λ(n:ℕ). ∑(i:ℕ). [i<n+1]·(x(i))"),
		Case("SumExtendedInteger","λ(x:ℕ→ℤ).λ(n:ℕ).x(0)+(∑(i:ℕ).[i<n]*x(i+1))","λ(x:ℕ→ℤ). λ(n:ℕ). ∑(i:ℕ). [i<n+1]·(x(i))"),
		// Tests around calls that hold for every value of these and of a variable.
		Case("CallTestsCover","λ(f:ℕ→ℕ).λ(k:ℕ).f(1)≤k∨k<f(1)","λ(f:ℕ→ℕ). λ(k:{k:ℕ | (1∈domain(f))}). true"),
		Case("CallTestsCoverMasks","λ(f:ℕ→ℝ).λ(x:ℝ).[f(1)≤x]+[x<f(1)]","λ(f:ℕ→ℝ). λ(x:{x:ℝ | (1∈domain(f))}). (1:ℝ)"),
		Case("CallTestsDisjoint","λ(f:ℕ→ℝ).λ(x:ℝ).[f(1)≤x]*[x<f(1)]","λ(f:ℕ→ℝ). λ(x:{x:ℝ | (1∈domain(f))}). (0:ℝ)"),
		Case("CallTestsComponent","λ(p:ℕ×ℕ).λ(k:ℕ).¬(k<get(p,0))∨k<get(p,0)+1","λ(p:ℕ^2). λ(k:ℕ). true"),
		Case("CallTestsArgument","λ(f:ℕ→ℕ).λ(k:ℕ).f(k)≤k∨k<f(k)","λ(f:ℕ→ℕ). λ(k:{k:ℕ | (k∈domain(f))}). true"),
		Case("CallTestsKept","λ(f:ℕ→ℕ).λ(k:ℕ).f(1)≤k∨k+1<f(1)","λ(f:ℕ→ℕ). λ(k:ℕ). f(1)≤k∨k+1<f(1)"),
		// The number of a product in a sum among its factors.
		Case("ClearedFactorSum","λ(n:ℕ).λ(x:ℝ).2*x*(1/2*n+1/2)","λ(n:ℕ). λ(x:ℝ). x·(n+1)"),
		Case("ClearedFactorCall","λ(n:ℕ).λ(f:ℝ→ℝ).2*f(n)*(1/2*n+1/2)+n-1","λ(n:ℕ). λ(f:ℝ→ℝ). f(n:ℝ)·(n+1)+n-1"),
		Case("ClearedFactorContent","λ(n:ℕ).λ(x:ℝ).3*x*(1/2*n+1/2)","λ(n:ℕ). λ(x:ℝ). 3·x·(1/2·n+1/2)"),
		Case("ClearedFactorSign","λ(x:ℝ).λ(y:ℝ).-x*(-y+1)","λ(x:ℝ). λ(y:ℝ). x·(y-1)"),
		Case("ClearedFactorKept","λ(x:ℝ).λ(y:ℝ).2*x*(y+1/2)","λ(x:ℝ). λ(y:ℝ). 2·x·(y+1/2)"),
		Case("ClearedFactorComplex","λ(z:ℂ).λ(w:ℂ).2*z*(1/2*w+1/2)","λ(z:ℂ). λ(w:ℂ). z·(w+1)"),
		// Literals inside of products.
		Case("LiteralFactorRational","λ(x:ℚ).λ(y:ℚ).x*(1/2*y)","λ(x:ℚ). λ(y:ℚ). 1/2·x·y"),
		Case("LiteralFactorNatural","λ(m:ℕ).λ(n:ℕ).m*(2*n)*3","λ(m:ℕ). λ(n:ℕ). 6·m·n"),
		Case("LiteralFactorInteger","λ(x:ℤ).λ(y:ℤ).x*(-2*y)","λ(x:ℤ). λ(y:ℤ). -2·x·y"),
		Case("LiteralFactorPower","λ(n:ℕ).floorN(n*(1/2*2^n))","λ(n:ℕ). divN(2^n·n,2)"),
		// Powers of one base at the distance of two numbers.
		Case("PowersBeyondDistance","λ(x:ℝ).λ(k:ℕ).λ(n:ℕ).[k<n]*(x*x^(n sub (k+1)))","λ(x:ℝ). λ(k:ℕ). λ(n:ℕ). [k<n]·x^(n sub k)"),
		Case("PowersAtDistance","λ(x:ℝ).λ(k:ℕ).λ(n:ℕ).[k≤n]*(x^k*x^(n sub k))","λ(x:ℝ). λ(k:ℕ). λ(n:ℕ). [k≤n]·x^n"),
		Case("PowersAtDistanceRational","λ(x:ℚ).λ(k:ℕ).λ(n:ℕ).[k≤n]*(x^k*x^(n sub k))","λ(x:ℚ). λ(k:ℕ). λ(n:ℕ). [k≤n]·x^n"),
		Case("PowersBeyondDistanceNatural","λ(x:ℕ).λ(k:ℕ).λ(n:ℕ).[k<n]*(x*x^(n sub (k+1)))","λ(x:ℕ). λ(k:ℕ). λ(n:ℕ). [k<n]·x^(n sub k)"),
		Case("PowersBeyondDistanceComplex","λ(x:ℂ).λ(k:ℕ).λ(n:ℕ).[k<n]*(x*x^(n sub (k+1)))","λ(x:ℂ). λ(k:ℕ). λ(n:ℕ). [k<n]·x^(n sub k)"),
		Case("PowersBeyondPredecessor","λ(x:ℝ).λ(n:ℕ).[1≤n]*(x*x^(n sub 1))","λ(x:ℝ). λ(n:ℕ). [n≠0]·x^n"),
		// Tests that a number is not 0 before terms that are 0 there.
		Case("EmptySumFunction","λ(x:ℕ→ℝ).λ(n:ℕ).[n≠0]*(∑(i:ℕ).[i<n]*x(i+1))","λ(x:ℕ→ℝ). λ(n:ℕ). ∑(i:ℕ). [i<n]·(x(i+1))"),
		Case("EmptySumHarmonic","λ(n:ℕ).[n≠0]*(∑(i:ℕ).[i<n]*(i+1)⁻¹)","λ(n:ℕ). ∑(i:ℕ). [i<n]·((i+1)⁻¹)"),
		Case("EmptySumProduct","λ(x:ℕ→ℝ).λ(n:ℕ).[n≠0]*((∑(i:ℕ).[i<n]*x(i))*n)","λ(x:ℕ→ℝ). λ(n:ℕ). (∑(i:ℕ). [i<n]·(x(i)))·n"),
		Case("EmptySumNatural","λ(x:ℕ→ℕ).λ(n:ℕ).[n≠0]*(∑(i:ℕ).[i<n]*x(i))","λ(x:ℕ→ℕ). λ(n:ℕ). ∑(i:ℕ). [i<n]·(x(i))"),
		Case("EmptySumRational","λ(x:ℕ→ℚ).λ(n:ℕ).[n≠0]*(∑(i:ℕ).[i<n]*x(i))","λ(x:ℕ→ℚ). λ(n:ℕ). ∑(i:ℕ). [i<n]·(x(i))"),
		Case("EmptySumComplex","λ(x:ℕ→ℂ).λ(n:ℕ).[n≠0]*(∑(i:ℕ).[i<n]*x(i))","λ(x:ℕ→ℂ). λ(n:ℕ). ∑(i:ℕ). [i<n]·(x(i))"),
		Case("EmptySumPositive","λ(x:ℕ→ℤ).λ(n:ℕ).[0<n]*(∑(i:ℕ).[i<n]*x(i))","λ(x:ℕ→ℤ). λ(n:ℕ). ∑(i:ℕ). [i<n]·(x(i))"),
		Case("EmptySumOpaque","λ(f:ℕ→ℝ).λ(n:ℕ).[n≠0]*f(n)","λ(f:ℕ→ℝ). λ(n:ℕ). [n≠0]·f(n)"),
		// Sums and recursions with powers whose bases have factors in common.
		Case("BaseFactorsSquare","λ(a:ℝ).λ(n:ℕ).∑(x:ℕ).[x<n]*(a^x)^2","λ(a:ℝ). λ(n:ℕ). [a≠-1∧a≠1]·(((a^2)^n-1)·(a^2-1)⁻¹)+[a=-1∨a=1]·n"),
		Case("BaseFactorsMaximum","λ(p:ℝ).λ(n:ℕ).∑(x:ℕ).[x<n]*(1-(1-p)^x)^2","λ(p:ℝ). λ(n:ℕ). [p≠0]·(2·p⁻¹·(-p+1)^n-2·p⁻¹)+[p≠0∧p≠2]·((((-p+1)^2)^n-1)·(p^2-2·p)⁻¹)+[p=0]·(-2·n)+n+[p=0∨p=2]·n"),
		// Generating functions of recursions that give distributions.
		Case("ObservedThinningZero","λ(m:ℕ).λ(n:ℕ).massD(weightD(λ(x:ℕ).[x=0],(μ(f:ℕ→Distribution(ℕ)).λ(n:ℕ).if n=0 then δ(m) else bindD(f(n sub 1),λ(x:ℕ).rangeD(x+1,λ(k:ℕ).scaleD(choose(x,k)*(1/2)^x,δ(k)))))(n)))","λ(m:ℕ). λ(n:ℕ). ((-(1/2)^n+1)^m:ℝ)"),
		Case("ObservedThinning","λ(t:ℝ).λ(m:ℕ).λ(n:ℕ).massD(weightD(λ(x:ℕ).t^x,(μ(f:ℕ→Distribution(ℕ)).λ(n:ℕ).if n=0 then δ(m) else bindD(f(n sub 1),λ(x:ℕ).rangeD(x+1,λ(k:ℕ).scaleD(choose(x,k)*(1/2)^x,δ(k)))))(n)))","λ(t:ℝ). λ(m:ℕ). λ(n:ℕ). ((t-1)·(1/2)^n+1)^m"),
		Case("ObservedThinningThird","λ(n:ℕ).massD(weightD(λ(x:ℕ).(1/2)^x,(μ(f:ℕ→Distribution(ℕ)).λ(n:ℕ).if n=0 then δ(3) else bindD(f(n sub 1),λ(x:ℕ).rangeD(x+1,λ(k:ℕ).scaleD(choose(x,k)*(1/3)^k*(2/3)^(x sub k),δ(k)))))(n)))","λ(n:ℕ). ((-1/2·(1/3)^n+1)^3:ℝ)"),
		Case("ObservedAffine","λ(t:ℝ).λ(n:ℕ).massD(weightD(λ(x:ℝ).exp(t*x),(μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n=0 then δ(1:ℝ) else bindD(f(n sub 1),λ(x:ℝ).δ(x/2+1)))(n)))","λ(t:ℝ). λ(n:ℕ). exp(t·(-(1/2)^n+2))"),
		Case("ObservedDoubling","λ(n:ℕ).massD(weightD(λ(x:ℕ).[x=0],(μ(f:ℕ→Distribution(ℕ)).λ(n:ℕ).if n=0 then δ(1) else bindD(f(n sub 1),λ(x:ℕ).scaleD(1/2,δ(0))+scaleD(1/2,δ(2*x))))(n)))","λ(n:ℕ). (-(1/2)^n+1:ℝ)"),
		Case("ObservedPick","λ(t:ℝ).λ(n:ℕ).massD(weightD(λ(x:ℕ).t^x,(μ(f:ℕ→Distribution(ℕ)).λ(n:ℕ).if n=0 then δ(0) else rangeD(n,λ(k:ℕ).scaleD(1/(n:ℝ),bindD(f(k),λ(x:ℕ).δ(x+1)))))(n)))","λ(t:ℝ). λ(n:ℕ). [n≠0]·(t·(∏(x<n sub 1). t·(x+1)⁻¹+1)·n⁻¹)+[n=0]"),
		// Minima and maxima inside of others.
		Case("MinimumNested","λ(n:ℕ).min(floorN(min(n,4)),2)","λ(n:ℕ). min(n,2)"),
		Case("MinimumLiterals","λ(x:ℝ).min(min(x,4),2)","λ(x:ℝ). min(x,2)"),
		Case("MaximumLiterals","λ(x:ℝ).max(max(x,4),2)","λ(x:ℝ). max(x,4)"),
		Case("MinimumOfMaximum","λ(n:ℕ).min(floorN(max(n,2)),5)","λ(n:ℕ). min(max(n,2),5)"),
		Case("MaximumOfMinimum","λ(n:ℕ).λ(k:ℕ).max(floorN(min(n,k)),1)","λ(n:ℕ). λ(k:ℕ). max(min(n,k),1)"),
		Case("MinimumRepeated","λ(n:ℕ).λ(k:ℕ).min(floorN(min(n,k)),k)","λ(n:ℕ). λ(k:ℕ). min(n,k)"),
		Case("MinimumKept","λ(n:ℕ).λ(x:ℝ).min(floorN(min(n,x)),2)","λ(n:ℕ). λ(x:ℝ). min(floorN(min(n,x)),2)"),
		// Tests of minima and maxima of a natural and a literal.
		Case("TestedMinimumNonzero","λ(n:ℕ).[floorN(min(n,4))≠0]*floorN(min(n,2))","λ(n:ℕ). floorN(min(n,2))"),
		Case("TestedMinimumLower","λ(n:ℕ).2≤floorN(min(n,4))","λ(n:ℕ). 2≤n"),
		Case("TestedMinimumUpper","λ(n:ℕ).floorN(min(n,4))≤2","λ(n:ℕ). n≤2"),
		Case("TestedMinimumBeyond","λ(n:ℕ).5≤floorN(min(n,4))","λ(n:ℕ). false"),
		Case("TestedMinimumWithin","λ(n:ℕ).floorN(min(n,9/2))≤4","λ(n:ℕ). true"),
		Case("TestedMaximumNonzero","λ(n:ℕ).[floorN(max(n,4))≠0]*n","λ(n:ℕ). n"),
		Case("TestedMaximumLower","λ(n:ℕ).5≤floorN(max(n,4))","λ(n:ℕ). 5≤n"),
		Case("TestedMaximumUpper","λ(n:ℕ).floorN(max(n,4))≤7","λ(n:ℕ). n≤7"),
		Case("TestedMaximumWithin","λ(n:ℕ).floorN(max(n,4))≤3","λ(n:ℕ). false"),
		Case("TestedMinimumPartial","λ(n:ℕ→ℕ).5≤floorN(min(n(0),4))","λ(n:{n:ℕ→ℕ | (0∈domain(n))}). false"),
		Case("TestedMinimumKept","λ(n:ℕ).λ(k:ℕ).k≤floorN(min(n,4))","λ(n:ℕ). λ(k:ℕ). k≤floorN(min(n,4))"),
		// Counts of a range from a bound with an offset on.
		Case("RangeOffsetBelow","λ(k:ℕ).λ(m:ℕ).∑(x:ℕ).[x<m]*[k<x+2]","λ(k:ℕ). λ(m:ℕ). (floorN(m-floorN(k-1)):ℝ)"),
		Case("RangeOffsetUpTo","λ(k:ℕ).λ(m:ℕ).∑(x:ℕ).[x<m]*[x+2≤k]","λ(k:ℕ). λ(m:ℕ). (floorN(min(m,floorN(k-1))):ℝ)"),
		Case("RangeOffsetWeighted","λ(k:ℕ).λ(m:ℕ).∑(x:ℕ).[x<m]*([k≤x+3]*x)","λ(k:ℕ). λ(m:ℕ). floorN(floorN(m-floorN(k-3))·(1/2·floorN(m-floorN(k-3))-1/2))+[k-3<m]·((m sub floorN(k-3))·floorN(k-3))"),
		Case("RangeOffsetSymbolic","λ(j:ℕ).λ(k:ℕ).λ(m:ℕ).∑(x:ℕ).[x<m]*[x+j<k]","λ(j:ℕ). λ(k:ℕ). λ(m:ℕ). (floorN(min(m,floorN(k-j))):ℝ)"),
		Case("RangeOffsetKept","λ(g:ℕ→ℝ).λ(k:ℕ).λ(m:ℕ).∑(x:ℕ).[x<m]*([k<x+2]*g(x))","λ(g:ℕ→ℝ). λ(k:ℕ). λ(m:ℕ). ∑(x:ℕ). [x<m]·([k<x+2]·g(x))"),
		// Tests of rationals against numbers.
		Case("RationalTestPower","λ(n:ℕ).[2^n≠1/2]","λ(n:ℕ). (1:ℝ)"),
		Case("RationalTestPowerBelow","λ(n:ℕ).[(1/2)^n≠2]","λ(n:ℕ). (1:ℝ)"),
		Case("RationalTestQuotient","λ(n:ℕ).[n≠0]*[(n-1)/n≠2]","λ(n:ℕ). [n≠0]"),
		Case("RationalTestInverse","λ(n:ℕ).[1/(n+1)≠-1]*[1/(n+2)≠1]","λ(n:ℕ). (1:ℝ)"),
		Case("RationalTestTwoQuotients","λ(m:ℕ).λ(n:ℕ).[m≠0∧n≠0]*[(1:ℚ)/m+(1:ℚ)/n≠0]","λ(m:ℕ). λ(n:ℕ). [m≠0∧n≠0]"),
		Case("RationalTestKept","λ(m:ℕ).λ(n:ℕ).[n≠0]*[m/n≠2]","λ(m:ℕ). λ(n:ℕ). [n≠0∧m≠2·n]"),
		// Powers of literals.
		Case("LiteralPowerSquare","λ(n:ℕ).((2:ℝ)^n)^2/(4:ℝ)^n","λ(n:ℕ). (1:ℝ)"),
		Case("LiteralPowerMultiple","λ(n:ℕ).(2:ℝ)^n*(2:ℝ)^(2*n)","λ(n:ℕ). (8^n:ℝ)"),
		Case("LiteralPowerCancel","λ(n:ℕ).((2:ℝ)^n+1)^2-(4:ℝ)^n","λ(n:ℕ). (2·2^n+1:ℝ)"),
		Case("LiteralPowerNatural","λ(n:ℕ).((2:ℕ)^n)^3","λ(n:ℕ). 8^n"),
		Case("LiteralPowerProduct","λ(n:ℕ).(3:ℕ)^n*(2:ℕ)^n","λ(n:ℕ). 6^n"),
		Case("LiteralPowerOffset","λ(n:ℕ).(3/2:ℝ)^(n+1)*(1/3:ℝ)^n","λ(n:ℕ). (3/2·(1/2)^n:ℝ)"),
		Case("LiteralPowerRational","λ(n:ℕ).(1/2:ℚ)^n*(2:ℚ)^(n+1)","λ(n:ℕ). (2:ℚ)"),
		Case("LiteralPowerTruncated","λ(n:ℕ).[2≤n]*(((2:ℝ)^(n sub 1))^2/(2:ℝ)^(n sub 2))","λ(n:ℕ). [2≤n]·(4·2^(n sub 2))"),
		// Choices between point masses.
		Case("ChoiceMassPower","λ(m:ℕ).λ(n:ℕ).if m≠0 then δ((m:ℝ)^n) else δ(([n=0]:ℝ))","λ(m:ℕ). λ(n:ℕ). δ(m^n:ℝ)"),
		Case("ChoiceMassFunction","λ(m:ℕ).if m≠0 then λ(n:ℕ).δ((m:ℝ)^n) else λ(n:ℕ).δ(([n=0]:ℝ))","λ(m:ℕ). λ(n:ℕ). δ(m^n:ℝ)"),
		Case("ChoiceMassKept","λ(x:ℝ).λ(n:ℕ).if n=0 then δ(x) else δ(exp(x)+n)","λ(x:ℝ). λ(n:ℕ). Λ(x1:ℝ). if n=0 then δ(x)[x1] else δ(n+exp(x))[x1]"),
		// Series of binomial coefficients with powers.
		Case("ChooseSeriesLiteral","∑(k:ℕ).choose(3+k,k)*(1/2)^k","16"),
		Case("ChooseSeriesSymbolic","λ(z:ℕ).∑(k:ℕ).choose(z+k,k)*(1/3)^k","λ(z:ℕ). (3/2)^(z+1)"),
		Case("ChooseSeriesMass","λ(z:ℕ).∑(k:ℕ).choose(z+k,z)*(1/2)^(z+k+1)","λ(z:ℕ). (1:ℚ)"),
		Case("ChooseSeriesReal","λ(x:ℝ).λ(z:ℕ).∑(k:ℕ).(choose(k+z,z)*(1/4)^k*x:ℝ)","λ(x:ℝ). λ(z:ℕ). x·(4/3)^(z+1)"),
		Case("ChooseSeriesAlternating","λ(z:ℕ).∑(k:ℕ).choose(z+k,k)*(-1/2)^k","λ(z:ℕ). (2/3)^(z+1)"),
		Case("ChooseSeriesKept","λ(r:ℝ).λ(z:ℕ).∑(k:ℕ).choose(z+k,k)*r^k","λ(r:ℝ). λ(z:ℕ). ∑(k:ℕ). choose(z+k,k)·r^k"),
		// Conjuncts that stand before in a nested conjunction.
		Case("RepeatedConjunct","λ(p:ℕ→𝔹).λ(q:ℕ→𝔹).λ(n:ℕ).(p(n)∧q(n))∧(p(n)∧q(n+1))","λ(p:ℕ→𝔹). λ(q:ℕ→𝔹). λ(n:ℕ). p(n)∧q(n)∧q(n+1)"),
		Case("RepeatedConjunctSecond","λ(p:ℕ→𝔹).λ(a:ℝ).λ(n:ℕ).(0≤a∧p(n))∧(p(n+1)∧0≤a)","λ(p:ℕ→𝔹). λ(a:ℝ). λ(n:ℕ). 0≤a∧p(n)∧p(n+1)"),
		Case("RepeatedConjunctsAll","λ(p:ℕ→𝔹).λ(q:ℕ→𝔹).λ(n:ℕ).((p(n)∧q(n))∧p(n+1))∧(q(n)∧p(n+1))","λ(p:ℕ→𝔹). λ(q:ℕ→𝔹). λ(n:ℕ). p(n)∧q(n)∧p(n+1)"),
		Case("RepeatedConjunctsInner","λ(p:ℕ→𝔹).λ(q:ℕ→𝔹).λ(n:ℕ).(p(n)∧q(n))∧((p(n+1)∧p(n))∧(q(n+1)∧q(n)))","λ(p:ℕ→𝔹). λ(q:ℕ→𝔹). λ(n:ℕ). p(n)∧q(n)∧(p(n+1)∧q(n+1))"),
		Case("RepeatedDisjunct","λ(p:ℕ→𝔹).λ(q:ℕ→𝔹).λ(n:ℕ).(p(n)∨q(n))∧(p(n)∧q(n+1))","λ(p:ℕ→𝔹). λ(q:ℕ→𝔹). λ(n:ℕ). (p(n)∨q(n))∧(p(n)∧q(n+1))"),
		Case("RepeatedConjunctHolds","λ(p:ℕ→𝔹).λ(q:ℕ→𝔹).λ(n:ℕ).(p(n)∧q(n))∧holds(q(n))","λ(p:ℕ→𝔹). λ(q:ℕ→𝔹). λ(n:ℕ). p(n)∧q(n)"),
		// Tests that are defined in any case, or wherever the ones before them hold.
		Case("HeldMember","λ(f:ℕ→ℝ).λ(n:ℕ).defined(f(n))","λ(f:ℕ→ℝ). λ(n:ℕ). (n∈domain(f))"),
		Case("HeldScalar","λ(a:ℝ).λ(b:ℝ).λ(f:ℝ→ℝ).[holds(0≤1/4*a^2+b)]·f(1)","λ(a:ℝ). λ(b:ℝ). λ(f:ℝ→ℝ). [0≤1/4·a^2+b]·f(1)"),
		Case("HeldConjunct","λ(a:ℝ).λ(f:ℝ→ℝ).0≤a∧holds(sqrt(a)∈domain(f))","λ(a:ℝ). λ(f:ℝ→ℝ). 0≤a∧((sqrt(a)∈domain(f)))"),
		Case("HeldConjunctCall","λ(f:ℕ→ℝ).λ(n:ℕ).n∈domain(f)∧holds(f(n)≠0)","λ(f:ℕ→ℝ). λ(n:ℕ). ((n∈domain(f)))∧f(n)≠0"),
		Case("HeldKept","λ(f:ℕ→ℝ).λ(n:ℕ).holds(f(n)≠0)","λ(f:ℕ→ℝ). λ(n:ℕ). holds(f(n)≠0)"),
		// Where partial operations are there, read from their arguments.
		Case("DomainRoot","λ(f:ℕ→ℝ).λ(n:ℕ).defined(sqrt(f(n)))","λ(f:ℕ→ℝ). λ(n:ℕ). holds(0≤f(n))"),
		Case("DomainRootPositive","λ(f:ℕ→ℝ).λ(n:ℕ).defined(sqrt(exp(f(n))))","λ(f:ℕ→ℝ). λ(n:ℕ). (n∈domain(f))"),
		Case("DomainLogarithm","λ(f:ℕ→ℝ).λ(n:ℕ).defined(log2(f(n)))","λ(f:ℕ→ℝ). λ(n:ℕ). holds(0<f(n))"),
		Case("DomainPowerBase","λ(f:ℕ→ℝ).λ(n:ℕ).defined(2^f(n))","λ(f:ℕ→ℝ). λ(n:ℕ). (n∈domain(f))"),
		Case("DomainPowerInteger","λ(g:ℕ→ℤ).λ(n:ℕ).defined((1/2)^g(n))","λ(g:ℕ→ℤ). λ(n:ℕ). (n∈domain(g))"),
		Case("DomainPowerExponent","λ(f:ℕ→ℝ).λ(n:ℕ).defined(f(n)^(3/2))","λ(f:ℕ→ℝ). λ(n:ℕ). holds(0≤f(n))"),
		Case("DomainPowerNegative","λ(f:ℕ→ℝ).λ(n:ℕ).defined(f(n)^(-1/2))","λ(f:ℕ→ℝ). λ(n:ℕ). holds(0<f(n))"),
		Case("DomainPowerOpen","λ(f:ℕ→ℝ).λ(g:ℕ→ℝ).λ(n:ℕ).defined(f(n)^g(n))","λ(f:ℕ→ℝ). λ(g:ℕ→ℝ). λ(n:ℕ). defined(f(n)^g(n))"),
		Case("DomainQuotient","λ(f:ℕ→ℕ).λ(n:ℕ).defined(divN(f(n),n))","λ(f:ℕ→ℕ). λ(n:ℕ). ((n∈domain(f)))∧n≠0"),
		Case("DomainQuotientSuccessor","λ(n:ℕ).λ(k:ℕ).defined(divN(n+k,k+1))","λ(n:ℕ). λ(k:ℕ). true"),
		Case("DomainNaturalLogarithm","λ(f:ℕ→ℕ).λ(n:ℕ).defined(logN(2,f(n)))","λ(f:ℕ→ℕ). λ(n:ℕ). (n∈domain(f))"),
		// Where conjunctions and disjunctions are there.
		Case("ConnectiveVariables","λ(a:𝔹).λ(b:𝔹).defined(a∧b)","λ(a:𝔹). λ(b:𝔹). true"),
		Case("ConnectiveCallFirst","λ(f:ℕ→𝔹).λ(b:𝔹).defined(f(0)∧b)","λ(f:ℕ→𝔹). λ(b:𝔹). (0∈domain(f))"),
		Case("ConnectiveCallSecond","λ(f:ℕ→𝔹).λ(b:𝔹).defined(b∧f(0))","λ(f:ℕ→𝔹). λ(b:𝔹). ¬b∨((0∈domain(f)))"),
		Case("ConnectiveDisjunction","λ(f:ℕ→𝔹).λ(b:𝔹).defined(b∨f(0))","λ(f:ℕ→𝔹). λ(b:𝔹). b∨((0∈domain(f)))"),
		Case("ConnectiveCalls","λ(f:ℕ→𝔹).λ(n:ℕ).defined(f(n)∧f(n+1))","λ(f:ℕ→𝔹). λ(n:ℕ). ((n∈domain(f)))∧(¬f(n)∨((n+1∈domain(f))))"),
		Case("ConnectiveMasses","λ(d:Distribution(𝔹)).massD(bindD(d,λ(a:𝔹).bindD(d,λ(b:𝔹).δ(a∧b))))","λ(d:Distribution(𝔹)). ∫(a:𝔹). (∫(x:𝔹). d[x])·d[a]"),
		// A recursion that draws whether both of two draws hold.
		Case("DrawnBoth","λ(n:ℕ).massD(weightD(λ(b:𝔹).[b],(μ(f:ℕ→Distribution(𝔹)).λ(n:ℕ).if n=0 then addD(scaleD(1/3,δ(true)),scaleD(2/3,δ(false))) else bindD(f(n sub 1),λ(a:𝔹).bindD(f(n sub 1),λ(b:𝔹).δ(a∧b))))(n)))","λ(n:ℕ). ((1/3)^(2^n):ℝ)"),
		// Like summands apart in sums of naturals, integers and rationals.
		Case("LikeSummandsNatural","λ(m:ℕ).λ(n:ℕ).m+n+m","λ(m:ℕ). λ(n:ℕ). n+2·m"),
		Case("LikeSummandsInteger","λ(x:ℤ).λ(n:ℤ).x-(n-x)","λ(x:ℤ). λ(n:ℤ). -n+2·x"),
		Case("LikeSummandsRational","λ(q:ℚ).λ(r:ℚ).q+r+q","λ(q:ℚ). λ(r:ℚ). r+2·q"),
		Case("LikeSummandsEquation","λ(n:ℕ).λ(x:ℕ).λ(k:ℤ).[(x:ℤ)=(n-x)+k]","λ(n:ℕ). λ(x:ℕ). λ(k:ℤ). [2·x=k+n]"),
		Case("LikeSummandsPower","λ(x:ℝ).λ(n:ℕ).x^(n+1+n)","λ(x:ℝ). λ(n:ℕ). x^(2·n+1)"),
		Case("LikeSummandsIndex","λ(f:ℕ→ℝ).λ(n:ℕ).f(n+1+n)-f(2*n+1)","λ(f:ℕ→ℝ). λ(n:{n:ℕ | (2·n+1∈domain(f))}). (0:ℝ)"),
		Case("LikeSummandsBoth","λ(n:ℕ).λ(m:ℕ).[n+m+n=m+3]","λ(n:ℕ). λ(m:ℕ). (0:ℝ)"),
		// The logarithm and the root of a power of a natural beside other terms.
		Case("EmbeddedLogsFactor","λ(x:ℕ).λ(a:ℝ).a*log((2:ℝ)^x)","λ(x:ℕ). λ(a:ℝ). a·x·log(2)"),
		Case("EmbeddedLogsSum","λ(x:ℕ).λ(y:ℕ).log((2:ℝ)^x)+log((3:ℝ)^y)","λ(x:ℕ). λ(y:ℕ). x·log(2)+y·log(3)"),
		Case("EmbeddedLogsRoot","λ(x:ℕ).λ(a:ℝ).a*sqrt((4:ℝ)^x)","λ(x:ℕ). λ(a:ℝ). a·2^x"),
		Case("EmbeddedLogsRational","λ(x:ℕ).λ(a:ℝ).a+log((1/3:ℝ)^x)","λ(x:ℕ). λ(a:ℝ). -x·log(3)+a"),
		// Arguments that are the same polynomial written in two ways.
		Case("SameNumbersOrder","λ(f:ℕ→ℝ).λ(n:ℕ).λ(k:ℕ).f(n+k)-f(k+n)","λ(f:ℕ→ℝ). λ(n:ℕ). λ(k:{k:ℕ | (n+k∈domain(f))}). (0:ℝ)"),
		Case("SameNumbersInteger","λ(f:ℤ→ℝ).λ(n:ℤ).λ(k:ℤ).f(n-k)*f(-k+n)","λ(f:ℤ→ℝ). λ(n:ℤ). λ(k:ℤ). f(n-k)^2"),
		Case("SameNumbersReal","λ(f:ℝ→ℝ).λ(x:ℝ).λ(y:ℝ).f(x*(y+1))-f(x*y+x)","λ(f:ℝ→ℝ). λ(x:ℝ). λ(y:{y:ℝ | (x·(y+1)∈domain(f))}). (0:ℝ)"),
		Case("SameNumbersSquare","λ(f:ℕ→ℝ).λ(n:ℕ).f(n^2+2*n+1)+f((n+1)^2)","λ(f:ℕ→ℝ). λ(n:ℕ). 2·f((n+1)^2)"),
		Case("SameNumbersChoose","λ(n:ℕ).λ(k:ℕ).choose(n+k,n)-choose(k+n,n)","λ(n:ℕ). λ(k:ℕ). (0:ℤ)"),
		Case("SameNumbersPower","λ(x:ℝ).λ(n:ℕ).λ(k:ℕ).x^(n+k)-x^(k+n)","λ(x:ℝ). λ(n:ℕ). λ(k:ℕ). (0:ℝ)"),
		Case("SameNumbersApart","λ(f:ℕ→ℝ).λ(n:ℕ).λ(k:ℕ).f(n+k)-f(n*k)","λ(f:ℕ→ℝ). λ(n:ℕ). λ(k:ℕ). f(n+k)-f(n·k)"),
		// A test among the factors of a real product.
		Case("MaskFactorChoose","λ(n:ℕ).λ(k:ℕ).λ(x:ℕ).(choose(n,x):ℝ)*(λ(y:ℕ).([y=k]:ℝ))(x)","λ(n:ℕ). λ(k:ℕ). λ(x:ℕ). ([x=k]·choose(n,x):ℝ)"),
		Case("MaskFactorBelow","λ(n:ℕ).λ(x:ℕ).(λ(y:ℕ).([2*y≤n]:ℝ))(x)*(choose(n,x)*(1/2)^n)","λ(n:ℕ). λ(x:ℕ). ([2·x≤n]·(choose(n,x)·(1/2)^n):ℝ)"),
		Case("MaskFactorMissing","λ(f:ℕ→ℝ).λ(n:ℕ).λ(k:ℕ).f(n)*(λ(y:ℕ).([y=k]:ℝ))(n)","λ(f:ℕ→ℝ). λ(n:ℕ). λ(k:ℕ). mulR(f(n),[n=k])"),
		// Tests of an argument that change nothing.
		Case("IndexCasesPower","λ(n:ℕ).[n=0]+[n≠0]*(3:ℝ)^(n sub 1)","λ(n:ℕ). [n=0]+[n≠0]·3^(n sub 1)"),
		Case("IndexCasesBelow","λ(n:ℕ).λ(t:ℝ).[n≠0]*((∑(x:ℕ).[x<n]*exp(-t*(1/2)^x))*exp(2*t))+exp(t)","λ(n:ℕ). λ(t:ℝ). (∑(x:ℕ). [x<n]·(exp(-t·(1/2)^x)))·exp(2·t)+exp(t)"),
		Case("IndexCasesOuter","λ(t:ℝ).λ(n:ℕ).[n≠0]*(∑(x:ℕ).[x<n]*exp(-t*(1/2)^x))*exp(2*t)","λ(t:ℝ). λ(n:ℕ). (∑(x:ℕ). [x<n]·(exp(-t·(1/2)^x)))·exp(2·t)"),
		Case("IndexCasesPrior","λ(f:ℕ→ℝ).λ(n:ℕ).[n=0]*f(0)+[n≠0]*(f(n sub 1)+f(n))","λ(f:ℕ→ℝ). λ(n:ℕ). [n=0]·f(0)+[n≠0]·(f(n sub 1)+f(n))"),
		Case("IndexCasesTwo","λ(m:ℕ).λ(n:ℕ).[m≠0]*(∑(x:ℕ).[x<m]*(x+n)⁻¹)+[n≠0]*(∑(x:ℕ).[x<n]*(x+1)⁻¹)","λ(m:ℕ). λ(n:ℕ). (∑(x:ℕ). [x<m]·((x+n)⁻¹))+(∑(x:ℕ). [x<n]·((x+1)⁻¹))"),
		Case("IndexCasesKept","λ(n:ℕ).[n≠0]*(1/2)+[n=0]","λ(n:ℕ). [n≠0]·(1/2)+[n=0]"),
		Case("RangeFactorPoint","λ(n:ℕ).λ(k:ℕ).∑(x:ℕ).[x<n+1]·((choose(n,x):ℝ)*(λ(y:ℕ).([y=k]:ℝ))(x))","λ(n:ℕ). λ(k:ℕ). (choose(n,k):ℝ)"),
		Case("RangeFactorHalf","λ(n:ℕ).∑(x:ℕ).[x<n+1]·((choose(n,x):ℝ)*((λ(y:ℕ).([2*y=n]:ℝ))(x)*(1/2)^n))","λ(n:ℕ). ([2·divN(n,2)=n]·(choose(n,divN(n,2))·(1/2)^n):ℝ)"),
		// An equation of a multiple of the index and an integer.
		Case("LinePointSeries","λ(k:ℤ).∑(x:ℕ).[2*x=k]·((1/2)^x:ℝ)","λ(k:ℤ). [2·divN(floorN(k),2)=k]·(1/2)^divN(floorN(k),2)"),
		Case("LinePointRange","λ(k:ℤ).λ(n:ℕ).∑(x:ℕ).[x<n+1]·([(x:ℤ)=(n-x)+k]·(choose(n,x):ℝ))","λ(k:ℤ). λ(n:ℕ). ([2·divN(floorN(k+n),2)=k+n]·choose(n,divN(floorN(k+n),2)):ℝ)"),
		Case("LinePointOpposite","λ(k:ℤ).λ(f:ℕ→ℝ).∑(x:ℕ).[k-3*x=1]·f(x)","λ(k:ℤ). λ(f:ℕ→ℝ). [k=3·divN(floorN(k-1),3)+1]·f(divN(floorN(k-1),3))"),
		// Seeds that some steps take to 0 along the root 0.
		Case("MatrixStepsPower","λ(n:ℕ).get(((((0:ℝ),(0:ℝ),(0:ℝ)),((1:ℝ),(1/2:ℝ),(1/2:ℝ)),((0:ℝ),(1/2:ℝ),(1/2:ℝ)))^n)@((1:ℝ),(0:ℝ),(0:ℝ)),1)","λ(n:ℕ). [n≠0]·([n=1]·(1/2)+1/2)"),
		Case("MatrixStepsFour","λ(n:ℕ).get(((((0:ℚ),(1:ℚ),(0:ℚ),(0:ℚ)),((0:ℚ),(0:ℚ),(1:ℚ),(0:ℚ)),((0:ℚ),(0:ℚ),(0:ℚ),(1:ℚ)),((0:ℚ),(0:ℚ),(0:ℚ),(2:ℚ)))^n)@((1:ℚ),(2:ℚ),(3:ℚ),(5:ℚ)),0)","λ(n:ℕ). ([n=0]+[n≠0]·([n≤1]·2+[2≤n]·([n=2]·(1/2)+5/2·2^(n sub 2))):ℚ)"),
		// Sums with binomial weights and powers of naturals or integers.
		Case("ChoosePowersReal","λ(n:ℕ).∑(x:ℕ).[x<n+1]·((2:ℝ)^x*(choose(n,x)*(1/2)^n))","λ(n:ℕ). ((3/2)^n:ℝ)"),
		Case("ChoosePowersFactor","λ(n:ℕ).λ(c:ℝ).∑(x:ℕ).[x<n+1]·(c*(x*((2:ℝ)^x*choose(n,x))))","λ(n:ℕ). λ(c:ℝ). [n≠0]·(2·c·n·3^(n sub 1))"),
		Case("ChoosePowersNatural","λ(n:ℕ).∑(x:ℕ).[x<n+1]·((2:ℕ)^x*choose(n,x))","λ(n:ℕ). 3^n"),
		Case("ChoosePowersInteger","λ(n:ℕ).∑(x:ℕ).[x<n+1]·((-1:ℤ)^x*choose(n,x))","λ(n:ℕ). ([n=0]:ℤ)"),
		Case("ChoosePowersRest","λ(n:ℕ).∑(x:ℕ).[x<n+1]·((3:ℕ)^(n sub x)*(2^x*choose(n,x)))","λ(n:ℕ). 5^n"),
		// Walks of two steps that can be taken in any order, by the numbers of these.
		Case("WalkDistance","λ(n:ℕ).massD(weightD(λ(x:ℤ).(abs(x):ℝ),(μ(f:ℕ→Distribution(ℤ)).λ(n:ℕ).if n=0 then δ(0:ℤ) else bindD(f(n sub 1),λ(x:ℤ).addD(scaleD(1/2,δ(x+1)),scaleD(1/2,δ(x-1)))))(n)))","λ(n:ℕ). ∑(x:ℕ). [x<n+1]·(abs(-n+2·x)·(choose(n,x)·(1/2)^n))"),
		Case("WalkReturns","λ(n:ℕ).massD(weightD(λ(x:ℤ).[x=0],(μ(f:ℕ→Distribution(ℤ)).λ(n:ℕ).if n=0 then δ(0:ℤ) else bindD(f(n sub 1),λ(x:ℤ).addD(scaleD(1/2,δ(x+1)),scaleD(1/2,δ(x-1)))))(n)))","λ(n:ℕ). ([2·divN(n,2)=n]·(choose(n,divN(n,2))·(1/2)^n):ℝ)"),
		Case("WalkPoint","λ(k:ℤ).λ(n:ℕ).massD(weightD(λ(x:ℤ).[x=k],(μ(f:ℕ→Distribution(ℤ)).λ(n:ℕ).if n=0 then δ(0:ℤ) else bindD(f(n sub 1),λ(x:ℤ).addD(scaleD(1/2,δ(x+1)),scaleD(1/2,δ(x-1)))))(n)))","λ(k:ℤ). λ(n:ℕ). ([2·divN(floorN(n+k),2)=n+k]·(choose(n,divN(floorN(n+k),2))·(1/2)^n):ℝ)"),
		Case("WalkPositive","λ(p:ℝ).λ(n:ℕ).massD(weightD(λ(x:ℝ).max(x,0),(μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n=0 then δ(0:ℝ) else bindD(f(n sub 1),λ(x:ℝ).addD(scaleD(p,δ(x+1)),scaleD(1-p,δ(x-1)))))(n)))","λ(p:ℝ). λ(n:ℕ). ∑(x:ℕ). [x<n+1]·(choose(n,x)·p^x·(-p+1)^(n sub x)·max(-n+2·x,0))"),
		Case("WalkReciprocal","λ(n:ℕ).massD(weightD(λ(x:ℕ).(1:ℝ)/(x+1),(μ(f:ℕ→Distribution(ℕ)).λ(n:ℕ).if n=0 then δ(0) else bindD(f(n sub 1),λ(x:ℕ).addD(scaleD(1/2,δ(x+1)),scaleD(1/2,δ(x)))))(n)))","λ(n:ℕ). ∑(x:ℕ). [x<n+1]·((choose(n,x)·(1/2)^n·(x+1)⁻¹:ℝ))"),
		// Walks whose steps double, halve or square.
		Case("EqualSidesDoubled","λ(k:ℕ).λ(n:ℕ).massD(weightD(λ(x:ℕ).[x=k],(μ(f:ℕ→Distribution(ℕ)).λ(n:ℕ).if n=0 then δ(1) else bindD(f(n sub 1),λ(x:ℕ).addD(scaleD(1/2,δ(2*x)),scaleD(1/2,δ(x)))))(n)))","λ(k:ℕ). λ(n:ℕ). ∑(x:ℕ). [x<n+1]·(([2^x=k]·(choose(n,x)·(1/2)^n):ℝ))"),
		Case("EqualSidesHalved","λ(n:ℕ).massD(weightD(λ(x:ℝ).log(x),(μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n=0 then δ(1:ℝ) else bindD(f(n sub 1),λ(x:ℝ).addD(scaleD(1/2,δ(2*x)),scaleD(1/2,δ(x/2)))))(n)))","λ(n:ℕ). (0:ℝ)"),
		Case("EqualSidesRoot","λ(n:ℕ).massD(weightD(λ(x:ℝ).sqrt(x),(μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n=0 then δ(1:ℝ) else bindD(f(n sub 1),λ(x:ℝ).addD(scaleD(1/2,δ(4*x)),scaleD(1/2,δ(x)))))(n)))","λ(n:ℕ). ((3/2)^n:ℝ)"),
		// Observations of draws of truth values, which agree at both of these.
		Case("DrawnEither","λ(n:ℕ).massD(weightD(λ(b:𝔹).[b],(μ(f:ℕ→Distribution(𝔹)).λ(n:ℕ).if n=0 then addD(scaleD(1/3,δ(true)),scaleD(2/3,δ(false))) else bindD(f(n sub 1),λ(a:𝔹).bindD(f(n sub 1),λ(b:𝔹).δ(a∨b))))(n)))","λ(n:ℕ). (-(2/3)^(2^n)+1:ℝ)"),
		Case("DrawnApart","λ(p:ℝ).λ(n:ℕ).massD(weightD(λ(b:𝔹).[b],(μ(f:ℕ→Distribution(𝔹)).λ(n:ℕ).if n=0 then addD(scaleD(p,δ(true)),scaleD(1-p,δ(false))) else bindD(f(n sub 1),λ(a:𝔹).bindD(f(n sub 1),λ(b:𝔹).δ(a≠b))))(n)))","λ(p:ℝ). λ(n:ℕ). -1/2·(-2·p+1)^(2^n)+1/2"),
		Case("DrawnMajority","λ(p:ℝ).λ(n:ℕ).massD(weightD(λ(b:𝔹).[b],(μ(f:ℕ→Distribution(𝔹)).λ(n:ℕ).if n=0 then addD(scaleD(p,δ(true)),scaleD(1-p,δ(false))) else bindD(f(n sub 1),λ(a:𝔹).bindD(f(n sub 1),λ(b:𝔹).addD(scaleD(1/2,δ(a∧b)),scaleD(1/2,δ(a∨b))))))(n)))","λ(p:ℝ). λ(n:ℕ). p"),
		Case("DrawnNeither","λ(n:ℕ).massD(weightD(λ(b:𝔹).[b],(μ(f:ℕ→Distribution(𝔹)).λ(n:ℕ).if n=0 then addD(scaleD(1/3,δ(true)),scaleD(2/3,δ(false))) else bindD(f(n sub 1),λ(a:𝔹).bindD(f(n sub 1),λ(b:𝔹).δ(¬(a∨b)))))(n)))","λ(n:ℕ). ∫(b:𝔹). [b]·((μ(f:ℕ→Distribution(𝔹)). λ(n1:ℕ). Λ(x:𝔹). if n1=0 then 1/3·δ(true)[x]+2/3·δ(false)[x] else (∫(a:𝔹). ((∫(b:𝔹). (δ(¬(a∨b))[x])·((f(n1 sub 1))[b])))·((f(n1 sub 1))[a])))(n))[b]"),
		// Recursions that draw one of a few values.
		Case("StatesSign","λ(n:ℕ).massD(weightD(λ(x:ℤ).([x=1]:ℝ),(μ(f:ℕ→Distribution(ℤ)).λ(n:ℕ).if n=0 then δ(1:ℤ) else bindD(f(n sub 1),λ(x:ℤ).addD(scaleD(1/3,δ(-x)),scaleD(2/3,δ(x)))))(n)))","λ(n:ℕ). (1/2·(1/3)^n+1/2:ℝ)"),
		Case("StatesParity","λ(k:ℕ).λ(n:ℕ).massD(weightD(λ(x:ℕ).([x=k]:ℝ),(μ(f:ℕ→Distribution(ℕ)).λ(n:ℕ).if n=0 then δ(0) else bindD(f(n sub 1),λ(x:ℕ).addD(scaleD(1/3,δ(1 sub x)),scaleD(2/3,δ(x)))))(n)))","λ(k:ℕ). λ(n:ℕ). [k=0]·(1/2·(1/3)^n+1/2)+[k=1]·(-1/2·(1/3)^n+1/2)"),
		Case("StatesTruth","λ(b:𝔹).λ(n:ℕ).massD(weightD(λ(x:𝔹).([x=b]:ℝ),(μ(f:ℕ→Distribution(𝔹)).λ(n:ℕ).if n=0 then δ(true) else bindD(f(n sub 1),λ(x:𝔹).addD(scaleD(1/3,δ(¬x)),scaleD(2/3,δ(x)))))(n)))","λ(b:𝔹). λ(n:ℕ). [b]·(1/2·(1/3)^n+1/2)+[¬b]·(-1/2·(1/3)^n+1/2)"),
		Case("StatesMaximum","λ(n:ℕ).massD(weightD(λ(x:ℕ).(x:ℝ),(μ(f:ℕ→Distribution(ℕ)).λ(n:ℕ).if n=0 then δ(0) else bindD(f(n sub 1),λ(m:ℕ).addD(scaleD(1/3,δ(if m≤1 then 1 else m)),addD(scaleD(1/3,δ(if m≤2 then 2 else m)),scaleD(1/3,δ(if m≤3 then 3 else m))))))(n)))","λ(n:ℕ). -((1/3)^n+(2/3)^n)+[n=0]·-1+3"),
		Case("StatesReflected","λ(n:ℕ).massD(weightD(λ(x:ℕ).(x:ℝ),(μ(f:ℕ→Distribution(ℕ)).λ(n:ℕ).if n=0 then δ(0) else bindD(f(n sub 1),λ(x:ℕ).if x=0 then addD(scaleD(1/2,δ(0)),scaleD(1/2,δ(1))) else if x=1 then addD(scaleD(1/2,δ(0)),scaleD(1/2,δ(2))) else addD(scaleD(1/2,δ(1)),scaleD(1/2,δ(2)))))(n)))","λ(n:ℕ). (-(1/2)^n+1:ℝ)"),
		Case("StatesStart","λ(x:ℝ).λ(n:ℕ).massD(weightD(λ(y:ℝ).exp(y),(μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n=0 then δ(x) else bindD(f(n sub 1),λ(y:ℝ).addD(scaleD(1/4,δ(-y)),scaleD(3/4,δ(y)))))(n)))","λ(x:ℝ). λ(n:ℕ). (-1/2·(1/2)^n+1/2)·exp(-x)+(1/2·(1/2)^n+1/2)·exp(x)"),
		Case("StatesAlternating","λ(n:ℕ).massD(weightD(λ(x:ℤ).(abs(x):ℝ),(μ(f:ℕ→Distribution(ℤ)).λ(n:ℕ).if n=0 then δ(2:ℤ) else bindD(f(n sub 1),λ(x:ℤ).if x=2 then δ(-1:ℤ) else addD(scaleD(1/2,δ(2:ℤ)),scaleD(1/2,δ(-1:ℤ)))))(n)))","λ(n:ℕ). (2/3·(-1/2)^n+4/3:ℝ)"),
		// One with values without end.
		Case("StatesKept","λ(n:ℕ).massD(weightD(λ(x:ℝ).[x=1],(μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n=0 then δ(1:ℝ) else bindD(f(n sub 1),λ(x:ℝ).addD(scaleD(1/2,δ(x/2)),scaleD(1/2,δ((x+1)/2)))))(n)))","λ(n:ℕ). ∫dx [x=1]·((μ(f:ℕ→Distribution(ℝ)). λ(n1:ℕ). Λ(x:ℝ). if n1=0 then δ(1)[x] else (∫(x1:ℝ). (1/2·δ(x1·(1/2))[x]+1/2·δ(x1·(1/2)+1/2)[x])·((f(n1 sub 1))[x1])))(n))[x]"),
		// Equations of truth values.
		Case("TruthEqualLeft","λ(b:𝔹).λ(c:𝔹).(true=b)∧(false=c)","λ(b:𝔹). λ(c:𝔹). b∧¬c"),
		Case("TruthEqualNegations","λ(b:𝔹).λ(c:𝔹).(¬b)=(¬c)","λ(b:𝔹). λ(c:𝔹). b=c"),
		Case("TruthEqualOpposite","λ(b:𝔹).(b=¬b)∨((¬b)=b)","λ(b:𝔹). false"),
		Case("ConstantMass","λ(m:ℕ).λ(n:ℕ).massD((μ(f:ℕ→ℕ→Distribution(𝔹)).λ(m:ℕ).λ(n:ℕ).if m=0 then δ(true) else if n=0 then δ(false) else addD(scaleD(1/2,f(m sub 1)(n)),scaleD(1/2,f(m)(n sub 1))))(m)(n))","λ(m:ℕ). λ(n:ℕ). (1:ℝ)"),
		// Solving exponential bounds can expose an interval, also when
		// an exponential in the weight is constant or cancels first.
		// Leave genuine nonlinear compositions for a suitable primitive.
		Case("IntegralExponentialBound","∫dx [0≤x]*[log(exp(x)+1)≤log(exp(1)+1)]*λ[x]","1"),
		Case("IntegralExponentialParameter","∫dx [0≤x]*[exp(x)+1≤3]*log(1+exp(2))*λ[x]","log(2)·log(exp(2)+1)"),
		Case("IntegralExponentialInverse","∫dx [0≤x]*[exp(x)+1≤3]*exp(log(1+exp(x)))*λ[x]","log(2)+1"),
		Case("IntegralExponentialCancellation","∫dx [0≤x]*[exp(x)+1≤3]*(log(1+exp(x))-log(1+exp(x)))*λ[x]","0"),
		Case("IntegralExponentialEqualTerms","∫dx [0≤x]*[exp(x)+1≤3]*log(exp(x)+exp(x))*λ[x]","3/2·log(2)^2"),
		Case("IntegralExponentialEmpty","∫dx [1≤2*x]*[x≤0]*log(exp(x)+1)*λ[x]","0"),
		Case("IntegralExponentialLog","∫dx [0≤x]*[exp(x)+1≤3]*log(1+exp(x))*λ[x]","∫dx ([0≤x∧exp(x)≤2]·log(exp(x)+1))·λ[x]"),
		Case("IntegralExponentialRoot","∫dx [0≤x]*[exp(x)+1≤3]*sqrt(exp(x)+1)*λ[x]","∫dx ([0≤x∧exp(x)≤2]·sqrt(exp(x)+1))·λ[x]"),
		Case("IntegralExponentialReciprocal","∫dx [0≤x]*[exp(x)+1≤3]*(1+exp(x))⁻¹*λ[x]","∫dx ([0≤x∧exp(x)≤2]·(exp(x)+1)⁻¹)·λ[x]"),
		// Integrals of the lesser and the greater of two values.
		Case("ExtremeLesser","∫dy [0≤y]*[y≤2]*min(y,1)*λ[y]","3/2"),
		Case("ExtremeGreater","∫dy ∫dx [0≤y]*[y≤1]*[0≤x]*[x≤1]*max(x,y)*λ[y]*λ[x]","2/3"),
		Case("ExtremeParameter","λ(a:ℝ).∫dy [0≤y]*[y≤1]*max(y,a)*λ[y]","λ(a:ℝ). [0≤a∧a≤1]·(-1/2·a^2+1/2)+[0<a]·([1<a]·a+[a≤1]·a^2)+[a<0]·(1/2)"),
		Case("ExtremeExponential","∫dx [0≤x]*exp(-x)*min(x,1)*λ[x]","-exp(-1)+1"),
		Case("ExtremeGaussian","∫dx exp(-1/2*x^2)*max(x,1)*λ[x]","1/2·sqrt(2·π)·erfc(-1/2·sqrt(2))+exp(-1/2)"),
		Case("ExtremeKept","∫dy [0≤y]*[y≤2]*min(y^2,y)*λ[y]","∫dy ([0≤y∧y≤2]·min(y^2,y))·λ[y]"),
		// Choices between two numbers by their order.
		Case("ChoiceLesser","λ(x:ℝ).λ(y:ℝ).if x≤y then x else y","λ(x:ℝ). λ(y:ℝ). min(y,x)"),
		Case("ChoiceGreater","λ(x:ℝ).λ(y:ℝ).if x<y then y else x","λ(x:ℝ). λ(y:ℝ). max(x,y)"),
		Case("ChoiceNaturals","λ(m:ℕ).λ(n:ℕ).if m≤n then n else m","λ(m:ℕ). λ(n:ℕ). floorN(max(n,m))"),
		Case("ChoiceIntegers","λ(m:ℤ).λ(n:ℤ).if m<n then m else n","λ(m:ℤ). λ(n:ℤ). floor(min(m,n))"),
		Case("ChoiceLiteral","λ(n:ℕ).if n<5 then n else 4","λ(n:ℕ). floorN(min(n,4))"),
		Case("ChoiceTest","λ(m:ℕ).λ(n:ℕ).λ(k:ℕ).(if m<n then n else m)≤k","λ(m:ℕ). λ(n:ℕ). λ(k:ℕ). m≤k∧n≤k"),
		Case("ChoiceKept","λ(x:ℝ).λ(y:ℝ).if x≤y then x else y+1","λ(x:ℝ). λ(y:ℝ). [y<x]·(y+1)+[x≤y]·x"),
		Case("ConjugateParts","λ(n:ℕ).cimag((1-2*ⅈ)^n)+cimag((1+2*ⅈ)^n)","λ(n:ℕ). (0:ℝ)"),
		Case("ConjugateBounded","λ(z:ℂ).λ(n:ℕ).[cimag(z)<0]*(creal(z^n)-creal(conj(z)^n))","λ(z:ℂ). λ(n:ℕ). (0:ℝ)"),
		Case("RotatingCycle","λ(n:ℕ).get(((((2/3:ℝ),(0:ℝ),(1/3:ℝ)),((1/3:ℝ),(2/3:ℝ),(0:ℝ)),((0:ℝ),(1/3:ℝ),(2/3:ℝ)))^n)@((1:ℝ),(0:ℝ),(0:ℝ)),0)","λ(n:ℕ). 2/3·creal((1/6·ⅈ·sqrt(3)+1/2)^n)+1/3"),
		Case("RotatingWalk","λ(n:ℕ).massD(weightD(λ(x:ℕ).[x=0],(μ(f:ℕ→Distribution(ℕ)).λ(n:ℕ).if n=0 then δ(0) else bindD(f(n sub 1),λ(x:ℕ).addD(scaleD(2/3,δ(x)),scaleD(1/3,if x<2 then δ(x+1) else δ(0)))))(n)))","λ(n:ℕ). 2/3·creal((1/6·ⅈ·sqrt(3)+1/2)^n)+1/3"),
		// Sums of the powers of two values with other factors.
		Case("PowersFactor","λ(a:ℝ).λ(b:ℝ).λ(c:ℝ).λ(k:ℕ).∑(x:ℕ).[x<k]·(c·a^x·b^((k sub x) sub 1))","λ(a:ℝ). λ(b:ℝ). λ(c:ℝ). λ(k:ℕ). [k≠0]·(c·([b≠a]·((-a^k+b^k)·(-a+b)⁻¹)+[b=a]·(k·b^(k sub 1))))"),
		Case("PowersNumber","λ(a:ℚ).λ(b:ℚ).λ(k:ℕ).∑(x:ℕ).[x<k]·(7·a^x·b^((k sub x) sub 1))","λ(a:ℚ). λ(b:ℚ). λ(k:ℕ). [k≠0]·(7·([b≠a]·((b^k-a^k)·(b-a)⁻¹)+[b=a]·(k·b^(k sub 1))))"),
		// Components of matrix powers that do not read all states.
		Case("ReachedStates","λ(a:ℝ).λ(b:ℝ).λ(n:ℕ).get(((a,(1:ℝ),(0:ℝ)),((1:ℝ),b,(0:ℝ)),((1:ℝ),(0:ℝ),(1:ℝ)))^n@((1:ℝ),(1:ℝ),(1:ℝ)),0)","λ(a:ℝ). λ(b:ℝ). λ(n:ℕ). get(((((a,(1:ℝ)),((1:ℝ),b))^n)@((1:ℝ),(1:ℝ))),0)"),
		Case("ReachedLast","λ(a:ℝ).λ(n:ℕ).get(((a,(1:ℝ)),((0:ℝ),a^2))^n@((1:ℝ),a),1)","λ(a:ℝ). λ(n:ℕ). a·(a^2)^n"),
		Case("ReachedApart","λ(b:ℚ).λ(n:ℕ).get((((1:ℚ),b,(0:ℚ),(2:ℚ)),((0:ℚ),b,(0:ℚ),(0:ℚ)),((0:ℚ),b,(1:ℚ),(0:ℚ)),((3:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)))^n@((1:ℚ),(0:ℚ),(1:ℚ),(2:ℚ)),2)","λ(b:ℚ). λ(n:ℕ). (1:ℚ)"),
		Case("ReachedKept","λ(f:ℕ→ℝ).λ(n:ℕ).get(((f(0),(0:ℝ)),((1:ℝ),(1:ℝ)))^n@((1:ℝ),(1:ℝ)),0)","λ(f:ℕ→ℝ). λ(n:ℕ). get(((((f(0),(0:ℝ)),((1:ℝ),(1:ℝ)))^n)@((1:ℝ),(1:ℝ))),0)"),
		// Components of powers of triangular matrices with parameters.
		Case("StagesTwo","λ(a:ℝ).λ(b:ℝ).λ(n:ℕ).get(((a,(1:ℝ)),((0:ℝ),b))^n@((1:ℝ),(1:ℝ)),0)","λ(a:ℝ). λ(b:ℝ). λ(n:ℕ). [n≠0]·([b≠a]·((-a^n+b^n)·(-a+b)⁻¹)+[b=a]·(n·b^(n sub 1)))+a^n"),
		Case("StagesSame","λ(a:ℝ).λ(n:ℕ).get(((a,(1:ℝ)),((0:ℝ),a))^n@((0:ℝ),(1:ℝ)),0)","λ(a:ℝ). λ(n:ℕ). [n≠0]·(n·a^(n sub 1))"),
		Case("StagesThree","λ(a:ℚ).λ(n:ℕ).get(((a,(0:ℚ),(1:ℚ)),((1:ℚ),(1:ℚ),(0:ℚ)),((0:ℚ),(0:ℚ),(2:ℚ)))^n@((1:ℚ),(0:ℚ),(1:ℚ)),0)","λ(a:ℚ). λ(n:ℕ). a^n+[a=2]·(1/2·2^n·n)+[a≠2]·(1/2·2^n·(1/2·a-1)⁻¹·((1/2·a)^n-1))"),
		Case("StagesVariance","λ(p:ℝ).λ(n:ℕ).massD(weightD(λ(x:ℕ).(x:ℝ)^2,(μ(f:ℕ→Distribution(ℕ)).λ(n:ℕ).if n=0 then δ(1) else bindD(f(n sub 1),λ(a:ℕ).bindD(f(n sub 1),λ(b:ℕ).addD(scaleD(p,δ(a+b)),scaleD(1-p,δ(0))))))(n)))","λ(p:ℝ). λ(n:ℕ). [n≠0]·(2·p·([p≠0∧p≠1/2]·((-(2·p)^n+(4·p^2)^n)·(4·p^2-2·p)⁻¹)+[p=0∨p=1/2]·(n·(4·p^2)^(n sub 1))))+(2·p)^n"),
		Case("StagesKept","λ(a:ℝ).λ(n:ℕ).get(((a,(1:ℝ)),((1:ℝ),(1:ℝ)))^n@((1:ℝ),(1:ℝ)),0)","λ(a:ℝ). λ(n:ℕ). get(((((a,(1:ℝ)),((1:ℝ),(1:ℝ)))^n)@((1:ℝ),(1:ℝ))),0)"),
		Case("NestedGreatest","λ(x:ℝ).λ(n:ℕ).max(max(x,n),n+1)","λ(x:ℝ). λ(n:ℕ). max(x,n+1)"),
		// Series of the powers of naturals over factorials, as those of Poisson draws.
		Case("EmbeddedMass","massD(Λ(y:ℕ).∑(k:ℕ).exp(-2)*2^k/tgamma(k+1)*δ(k)[y])","1"),
		Case("EmbeddedNaturals","λ(m:ℕ).∑(k:ℕ).(m^k:ℝ)/tgamma(k+1)","λ(m:ℕ). exp(m)"),
		Case("EmbeddedIntegers","λ(z:ℤ).∑(k:ℕ).(z^k:ℝ)*k/tgamma(k+1)","λ(z:ℤ). z·exp(z)"),
		// Polynomials in naturals whose values are whole, and sums of them.
		Case("WholeTriangular","λ(n:ℕ).(floorN(1/2*n*(n+1)):ℝ)","λ(n:ℕ). (1/2·n·(n+1):ℝ)"),
		Case("WholeQuotient","λ(m:ℕ).λ(n:ℕ).(divN(m*n*(n+1),2):ℝ)","λ(m:ℕ). λ(n:ℕ). (1/2·m·n·(n+1):ℝ)"),
		Case("WholeInteger","λ(n:ℕ).(floor(1/2*n*(n-3)):ℝ)","λ(n:ℕ). (1/2·n·(n-3):ℝ)"),
		Case("WholeBoth","λ(m:ℕ).λ(n:ℕ).(floorN(1/4*m*(m+1)*n*(n+1)):ℝ)","λ(m:ℕ). λ(n:ℕ). (1/4·m·n·(m+1)·(n+1):ℝ)"),
		Case("WholeKept","λ(n:ℕ).(floorN(1/3*n*(n+1)):ℝ)","λ(n:ℕ). (floorN(1/3·n·(n+1)):ℝ)"),
		// Orders of differences.
		Case("BalancedDifference","λ(k:ℕ).λ(m:ℕ).[0≤(m:ℤ)-(k:ℤ)]","λ(k:ℕ). λ(m:ℕ). [k≤m]"),
		Case("BalancedStrict","λ(k:ℕ).λ(m:ℕ).[(m:ℤ)-(k:ℤ)<0]","λ(k:ℕ). λ(m:ℕ). [m<k]"),
		Case("BalancedOffset","λ(k:ℕ).λ(m:ℕ).λ(n:ℕ).[(m:ℝ)-(k:ℝ)<(n:ℝ)+1]","λ(k:ℕ). λ(m:ℕ). λ(n:ℕ). [m≤n+k]"),
		Case("BalancedIntegers","λ(k:ℤ).λ(m:ℤ).[2*m-k<3]","λ(k:ℤ). λ(m:ℤ). [2·m<k+3]"),
		Case("BalancedKept","λ(k:ℤ).λ(m:ℤ).[m≤k+2]","λ(k:ℤ). λ(m:ℤ). [m≤k+2]"),
		// Orders and equations with floors in ℕ.
		Case("FlooredRest","λ(k:ℕ).λ(m:ℕ).[k+floorN((m:ℝ)-(k:ℝ))=m]","λ(k:ℕ). λ(m:ℕ). [k≤m]"),
		Case("FlooredRestOffset","λ(k:ℕ).λ(m:ℕ).[m≤2*k+1+floorN((m:ℝ)-2*(k:ℝ)-1)∧k+floorN((m:ℝ)-(k:ℝ))≤m]","λ(k:ℕ). λ(m:ℕ). [k≤m]"),
		Case("FlooredRestInteger","λ(k:ℤ).λ(m:ℕ).[k+(floorN((m:ℝ)-(k:ℝ)):ℤ)=m]","λ(k:ℤ). λ(m:ℕ). [k≤m]"),
		Case("FlooredZero","λ(k:ℕ).λ(m:ℕ).[floorN((m:ℝ)-(k:ℝ))=0]","λ(k:ℕ). λ(m:ℕ). [m≤k]"),
		Case("FlooredNumber","λ(k:ℕ).λ(m:ℕ).[floorN((m:ℝ)-(k:ℝ))=2]","λ(k:ℕ). λ(m:ℕ). [m=k+2]"),
		Case("FlooredBelow","λ(x:ℝ).λ(m:ℕ).[floorN(x)≤m]","λ(x:ℝ). λ(m:ℕ). [x<m+1]"),
		Case("FlooredReaches","λ(x:ℝ).[2≤floorN(x)]","λ(x:ℝ). [2≤x]"),
		Case("FlooredNone","λ(k:ℕ).λ(m:ℕ).[m≤k]*floorN((m:ℝ)-(k:ℝ))","λ(k:ℕ). λ(m:ℕ). 0"),
		Case("FlooredSum","λ(k:ℕ).λ(m:ℕ).[k≤m]*(k+floorN((m:ℝ)-(k:ℝ))+1)","λ(k:ℕ). λ(m:ℕ). [k≤m]·(m+1)"),
		Case("SuccessorInterval","λ(k:ℤ).λ(m:ℤ).[m<k+1∧k≤m]","λ(k:ℤ). λ(m:ℤ). [m=k]"),
		// Natural summands below a floor in ℕ.
		Case("FlooredOffset","λ(a:ℕ).λ(n:ℕ).floorN(a*2+sqrt(n))","λ(a:ℕ). λ(n:ℕ). floorN(sqrt(n))+2·a"),
		Case("FlooredOffsets","λ(a:ℕ).λ(n:ℕ).floorN(a+3+sqrt(5)^n+n)","λ(a:ℕ). λ(n:ℕ). floorN(sqrt(5)^n)+a+3+n"),
		Case("FlooredOffsetFraction","λ(n:ℕ).floorN(n+1/2)","λ(n:ℕ). n"),
		Case("FlooredOffsetTested","λ(a:ℕ).λ(x:ℝ).[0≤x]*floorN(a+x)","λ(a:ℕ). λ(x:ℝ). [0≤x]·(floorN(x)+a)"),
		Case("FlooredOffsetKept","λ(a:ℕ).λ(x:ℝ).floorN(a+x)","λ(a:ℕ). λ(x:ℝ). floorN(x+a)"),
		// Equations with the lesser or the greater of two numbers.
		Case("ExtremeEquation","λ(x:ℝ).λ(y:ℝ).[max(x,y)=x]","λ(x:ℝ). λ(y:ℝ). [y≤x]"),
		Case("ExtremeEquationLess","λ(x:ℝ).λ(y:ℝ).[min(x,y)≠y]","λ(x:ℝ). λ(y:ℝ). [x<y]"),
		Case("ExtremeEquationLiteral","λ(x:ℝ).([max(x,3)=3],[max(x,3)=4],[min(x,3)=4])","λ(x:ℝ). ([x≤3],[x=4],(0:ℝ))"),
		Case("ExtremeEquationNaturals","λ(m:ℕ).λ(n:ℕ).[floorN(max((m:ℝ),(n:ℝ)))=m]","λ(m:ℕ). λ(n:ℕ). [n≤m]"),
		Case("ExtremeSumNaturals","λ(m:ℕ).λ(n:ℕ).floorN(max((m:ℝ),(n:ℝ)))+floorN(min((m:ℝ),(n:ℝ)))","λ(m:ℕ). λ(n:ℕ). m+n"),
		Case("ExtremeEquationKept","λ(x:ℝ).λ(y:ℝ).λ(z:ℝ).[max(x,y)=z]","λ(x:ℝ). λ(y:ℝ). λ(z:ℝ). [max(x,y)=z]"),
		// Sums whose terms test something that does not read the index.
		Case("TruthSumsWithin","λ(a:ℕ).λ(k:ℕ).∑(b:ℕ).[b≤k]*[a≤k]*((1/2)^(b+1):ℝ)","λ(a:ℕ). λ(k:ℕ). [a≤k]·(-(1/2)^(k+1)+1)"),
		Case("TruthSumsEither","λ(a:ℕ).λ(k:ℕ).∑(b:ℕ).[b≤k∨a≤k]*((1/2)^(b+1):ℝ)","λ(a:ℕ). λ(k:ℕ). [a≤k]+[k<a]·(-(1/2)^(k+1)+1)"),
		Case("TruthSumsFinite","λ(a:ℕ).λ(n:ℕ).∑(b:ℕ).[b<n]*[a=2∨b=1]*(b+1:ℝ)","λ(a:ℕ). λ(n:ℕ). ([a=2]·((1/2·n+1/2)·n)+[a≠2∧2≤n]·2:ℝ)"),
		Case("TruthSumsKept","λ(f:ℕ→ℝ).λ(a:ℕ).∑(b:ℕ).[b=a∨a≤2]*f(b)","λ(f:ℕ→ℝ). λ(a:ℕ). ∑(b:ℕ). [b=a∨a≤2]·f(b)"),
		// Sums with powers at the index and more.
		Case("OffsetPowersBinomial","λ(n:ℕ).λ(a:ℕ).∑(x:ℕ).[x<n+1]*(choose(n,x)*2^(a+x))","λ(n:ℕ). λ(a:ℕ). 2^a·3^n"),
		Case("OffsetPowersReal","λ(z:ℝ).λ(p:ℝ).λ(n:ℕ).λ(a:ℕ).∑(x:ℕ).[x<n+1]*(z^(a+x)*choose(n,x)*p^x:ℝ)","λ(z:ℝ). λ(p:ℝ). λ(n:ℕ). λ(a:ℕ). z^a·(z·p+1)^n"),
		Case("OffsetPowersMultiple","λ(n:ℕ).∑(x:ℕ).[x<n+1]*(choose(n,x)*2^(2*x+1):ℝ)","λ(n:ℕ). (2·5^n:ℝ)"),
		Case("OffsetPowersDistance","λ(n:ℕ).λ(a:ℕ).∑(x:ℕ).[x<n+1]*(2^(a+(n sub x))*choose(n,x):ℝ)","λ(n:ℕ). λ(a:ℕ). (2^a·3^n:ℝ)"),
		Case("OffsetPowersKept","λ(f:ℕ→ℝ).λ(n:ℕ).λ(a:ℕ).∑(x:ℕ).[x<n]*(f(x)*2^(a+x))","λ(f:ℕ→ℝ). λ(n:ℕ). λ(a:ℕ). ∑(x:ℕ). [x<n]·(f(x)·(2:ℝ)^(x+a))"),
		// Multiples of a reciprocal that add up to a multiple of its argument.
		Case("CollectedFractionsReal","λ(s:ℝ).λ(n:ℕ).(s-(n+1)⁻¹)*(2*n+4)+(n+1)⁻¹*(-4*n^2-6*n)","λ(s:ℝ). λ(n:ℕ). 2·s·n+4·s-4·n-4"),
		Case("CollectedFractionsEquation","λ(s:ℝ).λ(n:ℕ).(s-(n+1)⁻¹)*(2*n+4)+(n+1)⁻¹*(-4*n^2-6*n)=2*s*n+4*s-4*n-4","λ(s:ℝ). λ(n:ℕ). true"),
		Case("CollectedFractionsRational","λ(s:ℚ).λ(n:ℕ).(s-1/(2*n+3))*(2*n+4)+(4*n^2+8*n+5)/(2*n+3)","λ(s:ℚ). λ(n:ℕ). 2·n+(2·n+3)⁻¹+4·s+2·n·s"),
		Case("CollectedFractionsTwo","λ(s:ℝ).λ(n:ℕ).s*n-(n+2)⁻¹*(n+1)*n+(n+1)⁻¹*(n^2+3*n+2)-(n+2)⁻¹*(n+1)*2","λ(s:ℝ). λ(n:ℕ). s·n+1"),
		Case("CollectedFractionsKept","λ(s:ℝ).λ(n:ℕ).(s-(n+1)⁻¹)*n","λ(s:ℝ). λ(n:ℕ). (s-(n+1)⁻¹)·n"),
		Case("CollectedFractionsOnce","λ(n:ℕ).λ(a:ℕ).((n+1)⁻¹*(n*a+(a+1)):ℝ)=(a+(n+1)⁻¹:ℝ)","λ(n:ℕ). λ(a:ℕ). true"),
		// Orders and equations of naturals and integers that their difference decides.
		Case("PolynomialOrderSquares","λ(x:ℕ).[x^2+1≤(x+1)^2]","λ(x:ℕ). (1:ℝ)"),
		Case("PolynomialOrderEquation","λ(x:ℕ).[(x+1)^2=x]","λ(x:ℕ). (0:ℝ)"),
		Case("PolynomialOrderDomain","λ(x:ℕ).(1/((x+1)^2-x):ℝ)","λ(x:ℕ). ((x+x^2+1)⁻¹:ℝ)"),
		Case("PolynomialOrderProducts","λ(x:ℕ).λ(y:ℕ).[x*y≤(x+1)*(y+1)]","λ(x:ℕ). λ(y:ℕ). (1:ℝ)"),
		Case("PolynomialOrderEqual","λ(x:ℕ).[(x+1)*(x+2)=x*(x+3)]","λ(x:ℕ). (0:ℝ)"),
		Case("PolynomialOrderInteger","λ(x:ℤ).[x^2+1=0]","λ(x:ℤ). (0:ℝ)"),
		Case("PolynomialOrderFails","λ(x:ℕ).λ(y:ℕ).[(x+y)^2+1≤x^2+y^2]","λ(x:ℕ). λ(y:ℕ). (0:ℝ)"),
		Case("PolynomialOrderKept","λ(x:ℕ).[2*x≤x^2]","λ(x:ℕ). [2·x≤x^2]"),
		Case("PolynomialIdentityNaturals","λ(s:ℕ).λ(n:ℕ).[s*n+s=s*(n+1)]","λ(s:ℕ). λ(n:ℕ). (1:ℝ)"),
		Case("PolynomialIdentityRationals","λ(s:ℚ).λ(n:ℚ).[(s+n)^2=s^2+2*s*n+n^2]","λ(s:ℚ). λ(n:ℚ). (1:ℝ)"),
		// Finite sums beside others of the same terms up to a lesser bound.
		Case("LongerSumsNext","λ(f:ℕ→ℝ).λ(n:ℕ).(∑(x:ℕ).[x<n+1]*f(x))-(∑(x:ℕ).[x<n]*f(x))","λ(f:ℕ→ℝ). λ(n:{n:ℕ | defined(∑(x:ℕ). [x<n]·(f(x)))}). f(n)"),
		Case("LongerSumsHarmonic","λ(n:ℕ).(∑(x:ℕ).[x<n+2]*(1/(x+1):ℝ))/2-(∑(x:ℕ).[x<n]*(1/(x+1):ℝ))/2","λ(n:ℕ). (1/2·((n+2)⁻¹+(n+1)⁻¹):ℝ)"),
		Case("LongerSumsIntegers","λ(f:ℕ→ℤ).λ(m:ℤ).λ(n:ℕ).m*(∑(x:ℕ).[x<n+3]*f(x))-m*(∑(x:ℕ).[x<n+1]*f(x))","λ(f:ℕ→ℤ). λ(m:ℤ). λ(n:{n:ℕ | defined(∑(x:ℕ). [x<n+1]·(f(x)))}). m·(f(n+2)+f(n+1))"),
		Case("LongerSumsTogether","λ(f:ℕ→ℚ).λ(n:ℕ).2*(∑(x:ℕ).[x<n+1]*f(x))-(∑(x:ℕ).[x<n]*f(x))","λ(f:ℕ→ℚ). λ(n:ℕ). (∑(x:ℕ). [x<n]·(f(x)))+2·f(n)"),
		Case("LongerSumsKept","λ(f:ℕ→ℝ).λ(n:ℕ).n*(∑(x:ℕ).[x<n+2]*f(x))-(∑(x:ℕ).[x<n]*f(x))/2","λ(f:ℕ→ℝ). λ(n:ℕ). (∑(x:ℕ). [x<n+2]·(f(x)))·n-(∑(x:ℕ). [x<n]·(f(x)))·(1/2)"),
		Case("LongerSumsLess","λ(f:ℕ→ℝ).λ(n:ℕ).(∑(x:ℕ).[x<n+1]*(1/(x+1):ℝ))-1/(n+1)","λ(f:ℕ→ℝ). λ(n:ℕ). ∑(x:ℕ). [x<n]·(((x+1)⁻¹:ℝ))"),
		// Finite sums of rational functions of the index.
		Case("FractionsTelescope","λ(n:ℕ).∑(x:ℕ).[x<n]*(1/((x+1)*(x+2)):ℝ)","λ(n:ℕ). (-(n+1)⁻¹+1:ℝ)"),
		Case("FractionsApart","λ(n:ℕ).∑(x:ℕ).[x<n]*(1/((x+1)*(x+3)):ℝ)","λ(n:ℕ). (-1/2·((n+1)⁻¹+(n+2)⁻¹)+3/4:ℝ)"),
		Case("FractionsHarmonic","λ(n:ℕ).∑(x:ℕ).[x<n]*(2*x/((x+2)*(x+3)):ℝ)","λ(n:ℕ). 2·(∑(x:ℕ). [x<n]·(((x+1)⁻¹:ℝ)))+2·(n+1)⁻¹+6·(n+2)⁻¹-5"),
		Case("FractionsWhole","λ(n:ℕ).∑(x:ℕ).[x<n]*((x+1)/(x+2):ℝ)","λ(n:ℕ). -(∑(x:ℕ). [x<n]·(((x+2)⁻¹:ℝ)))+n"),
		Case("FractionsHalves","λ(n:ℕ).∑(x:ℕ).[x<n]*(1/((2*x+1)*(2*x+3)):ℝ)","λ(n:ℕ). (-1/4·(n+1/2)⁻¹+1/2:ℝ)"),
		Case("FractionsSquares","λ(n:ℕ).∑(x:ℕ).[x<n]*((2*x+3)/((x+1)^2*(x+2)^2):ℝ)","λ(n:ℕ). (-((n+1)^2)⁻¹+1:ℝ)"),
		Case("FractionsKept","λ(n:ℕ).∑(x:ℕ).[x<n]*(1/(x+1):ℝ)","λ(n:ℕ). ∑(x:ℕ). [x<n]·(((x+1)⁻¹:ℝ))"),
		// Guards that bound the index of a finite sum, as those of differences with it.
		Case("IndexGuardDomain","λ(c:ℕ).λ(j:ℕ).∑(y:ℕ).[y<j]*(c sub y)","λ(c:ℕ). λ(j:{j:ℕ | j≤c+1}). floorN(j·(c+1/2-1/2·j))"),
		Case("IndexGuardStrict","λ(c:ℕ).λ(j:ℕ).∑(y:ℕ).[y<j]*(c sub (y+1))","λ(c:ℕ). λ(j:{j:ℕ | j≤c}). floorN(j·(c-1/2-1/2·j))"),
		Case("IndexGuardKept","λ(f:ℕ→ℝ).λ(c:ℕ).λ(j:ℕ).∑(y:ℕ).[y<j]*f(c sub y)","λ(f:ℕ→ℝ). λ(c:ℕ). λ(j:ℕ). ∑(y:ℕ). [y<j]·(f(c sub y))"),
		// Finite sums of floors of polynomials that are whole below the bound.
		Case("WholeBelowNested","λ(c:ℕ).∑(x:ℕ).[x<c]*(∑(y:ℕ).[y<x]*(c sub y))","λ(c:ℕ). floorN(c·(1/3·c^2-1/3))"),
		Case("WholeBelowFloors","λ(c:ℕ).∑(x:ℕ).[x<c]*(floorN(x*(c+1/2-x/2)):ℝ)","λ(c:ℕ). (c·(1/3·c^2-1/3):ℝ)"),
		Case("WholeBelowKept","λ(c:ℕ).∑(x:ℕ).[x<c]*(floorN(x*(c+1/2-x)):ℝ)","λ(c:ℕ). ∑(x:ℕ). [x<c]·((floorN(x·(c+1/2-x)):ℝ))"),
		// What is a multiple of the denominator in a sum with calls reads without it, also in the rows of a recursion.
		Case("QuotientApartNatural","λ(f:ℕ→ℝ).λ(n:ℕ).(f(n)*(n+1)+1)/(n+1)","λ(f:ℕ→ℝ). λ(n:ℕ). f(n)+(n+1)⁻¹"),
		Case("QuotientApartReal","λ(x:ℝ).λ(f:ℕ→ℝ).λ(n:ℕ).(f(n)*(x+n)+x)/(x+n)","λ(x:ℝ). λ(f:ℕ→ℝ). λ(n:ℕ). f(n)+x·(x+n)⁻¹"),
		Case("QuotientApartMasked","λ(t:ℕ).λ(f:ℕ→ℝ).λ(n:ℕ).[n≠0]·((f(n sub 1)·(t+n)+1+t)·((t+n)⁻¹:ℝ))","λ(t:ℕ). λ(f:ℕ→ℝ). λ(n:ℕ). [n≠0]·(f(n sub 1)+(t+1)·(t+n)⁻¹)"),
		// Products over a range that have a closed form.
		Case("ProductFactorial","λ(a:ℝ).λ(n:ℕ).∏(x<n).(a*(x+1))","λ(a:ℝ). λ(n:ℕ). a^n·tgamma(n+1)"),
		Case("ProductTwoFactorials","λ(n:ℕ).∏(x<n).((x+1:ℝ)*(x+2))","λ(n:ℕ). tgamma(n+1)^2·(n+1)"),
		Case("ProductOfPowers","λ(a:ℝ).λ(n:ℕ).∏(x<n).(exp(a*x))","λ(a:ℝ). λ(n:ℕ). exp((a·(1/2)·n-a·(1/2))·n)"),
		Case("ProductOfQuotients","λ(s:ℝ).λ(n:ℕ).∏(x<n).((exp(s)+x)*(exp(s)+x)⁻¹)","λ(s:ℝ). λ(n:ℕ). (1:ℝ)"),
		Case("ProductVanishing","μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then 1 else ((n-2)/(n+1))*f(n sub 1)","λ(n:ℕ). [n≤1]·([n=0]+[n≠0]·(-1/2))"),
		// A condition inside a function that the condition around the function implies.
		Case("GuardInsideWhole","λ(p:{p:ℝ|0<p}).λ(n:ℕ).(-1+p⁻¹)*n","λ(p:{p:ℝ | 0<p}). λ(n:ℕ). (-1+p⁻¹)·n"),
		Case("GuardInsidePart","λ(p:{p:ℝ|0<p}).λ(n:ℕ).λ(m:ℕ).(n+(p*m)⁻¹)*(m-1)","λ(p:{p:ℝ | 0<p}). λ(n:ℕ). λ(m:ℕ). (n+p⁻¹·m⁻¹)·(m-1)"),
		Case("NestedPresentGuard","λ(n:ℕ).λ(a:ℕ).guard(defined(n),a)+n","λ(n:ℕ). λ(a:ℕ). a+n"),
		Case("NestedPresentTwice","λ(x:ℝ).λ(n:ℕ).λ(b:𝔹).if b then guard(defined(x),n) else (λ(y:ℝ).n+1)(x)","λ(x:ℝ). λ(n:ℕ). λ(b:𝔹). [b]·n+[¬b]·(n+1)"),
		Case("NestedPresentCall","λ(n:ℕ).λ(h:ℕ→ℕ).(λ(k:ℕ).h(k)+1)(n)","λ(n:ℕ). λ(h:ℕ→ℕ). h(n)+1")
	];
}
private string[] run(string directory=""){
	import std.algorithm.searching:canFind;
	string[] names;
	foreach(c;cases()){
		enforce(!names.canFind(c.name),"duplicate functional certificate: "~c.name);
		auto session=Session.open(),a=session.arena; FunctionSyntax s;
		if(c.variables.length) s.declare(c.variables);
		auto r=s.run(a,c.source,[],Options(DensityMode.preserve,true),c.domain),output=s.format(a,r);
		enforce(!r.exhausted,c.name~" exhausted");
		if(c.expected.length) enforce(output==c.expected,c.name~": "~output);
		if(!r.scalarOnly){
			auto normalized=r.bindings.normalize(r.reduction.output,4096,true);
			enforce(normalized.output==r.reduction.output,c.name~" not a normal form");
			enforce(r.bindings.type(r.reduction.input)==r.bindings.type(r.reduction.output),c.name~" changed type");
		}
		auto again=s.run(a,output,[],Options(DensityMode.preserve,true));
		enforce(s.format(a,again)==output,c.name~" round trip: "~output~" -> "~s.format(a,again));
		auto code=s.exportCertificate(a,r);
		import std.string:indexOf;
		if(c.name=="ApplicationDomainRootMissing"||c.name=="ApplicationDomainReciprocalMissing"||
				c.name=="ApplicationDomainNestedSum"||c.name=="ApplicationDomainTwoApplications"||c.name=="ApplicationDomainSymbolic")
			enforce(code.indexOf("namespace QSym.FunctionCertificate")<0&&code.indexOf("#qsym_check_axioms sound")>=0,c.name~" conditional equality");
		if(c.name=="OrderedMaskConverse"||c.name=="OpenBoundaryZero"||c.name=="OpenBoundaryRegular"||
				c.name=="OpenBoundaryZeroReal"||c.name=="OpenBoundaryPayloadHole")
			enforce(code.indexOf("Binding.mask_closed_open")>=0,c.name);
		if(c.name=="OrderedMaskWeak"||c.name=="OrderedMaskConjunction"||c.name=="OrderedMaskSums")
			enforce(code.indexOf("Binding.le_of_lt_true ")>=0,c.name);
		if(c.name=="ActiveGuardNaturalBound"||c.name=="ActiveGuardConjunct") enforce(code.indexOf("Ascent.bound_defined")>=0,c.name);
		if(c.name=="ActiveGuardConjunct"||c.name=="ActiveGuardConjunctKept") enforce(code.indexOf("Ascent.guard_and_left")>=0,c.name);
		if(c.name=="GuardSelfConjunction") enforce(code.indexOf("Ascent.and_self")>=0,c.name);
		if(c.name=="GuardSelfDisjunction") enforce(code.indexOf("Ascent.or_self")>=0,c.name);
		if(c.name=="GuardOperandNatural") enforce(code.indexOf("Ascent.guard_operand_left")>=0,c.name);
		if(c.name.indexOf("GuardAbsorbed")==0)
			enforce((code.indexOf("Ascent.absorb_")>=0)==(c.name!="GuardAbsorbedOtherCall"&&c.name!="GuardAbsorbedBranch"),c.name);
		if(c.name.indexOf("NotNot")==0) enforce(code.indexOf("Binding.not_not_value ")>=0,c.name);
		if(c.name.indexOf("NotOrder")==0&&c.name!="NotOrderVariables") enforce(code.indexOf("Binding.not_l")>=0,c.name);
		if(c.name=="GuardWithinDisjunction") enforce(code.indexOf("Binding.or_active ")>=0,c.name);
		if(c.name.indexOf("GuardWithinGuard")==0) enforce(code.indexOf("Binding.guard_active ")>=0,c.name);
		if(c.name.indexOf("UnderTest")==0&&c.name!="UnderTestCallImplied"&&c.name!="UnderTestCallFactor") enforce((code.indexOf("Binding.value_active ")>=0||code.indexOf("Binding.test_active ")>=0)==(c.name!="UnderTestKept"),c.name);
		if(c.name=="MaskGuardPath") enforce(code.indexOf("Binding.implied_at ")>=0,c.name);
		if(c.name=="CallOffsetNormal") enforce(code.indexOf("NaturalArguments.sub_sub ")>=0&&code.indexOf("NaturalArguments.add_sub_le ")>=0,c.name);
		if(c.name=="GuardStrictSum") enforce(code.indexOf("Ascent.guard_and_defined_")>=0||code.indexOf("Ascent.guard_defined")>=0,c.name);
		if(c.name=="OrderedMaskLtLeft"||c.name=="OrderedMaskLtRight"||c.name=="OrderedMaskLeLeft"||
				c.name=="OrderedMaskLeRight"||c.name=="OrderedMaskSums")
			enforce(code.indexOf("Binding.defined_of_")>=0,c.name);
		if(c.name=="ActiveGuardConjLeft"||c.name=="ActiveGuardConjRight"||c.name=="ActiveGuardPredicate"||
				c.name=="ActiveGuardPartialTest"||c.name=="ActiveGuardMaskedMissing")
			enforce(code.indexOf("Binding.guard_of_true ")>=0,c.name);
		if(c.name=="ActiveGuardDifferent"||c.name=="ActiveGuardDisjunction")
			enforce(code.indexOf("Binding.guard_of_true ")<0,c.name);
		if(c.name.indexOf("RestrictedCall")==0){
			auto local=c.name!="RestrictedCallStateChanges"&&c.name!="RestrictedCallOneBranchChanges"&&c.name!="RestrictedCallRecursiveTest";
			enforce((code.indexOf("Pointwise.restricted ")>=0)==local,c.name);
		}
		if(c.name.indexOf("PointwiseFix")==0)
			enforce((code.indexOf("Recursion.fixed_pointwise_first ")>=0)==(c.name!="PointwiseFixShiftControl"),c.name);
		if(c.name.indexOf("MissingChoice")==0&&c.name!="MissingChoiceNowhere")
			enforce((code.indexOf("Binding.mask_choice_missing ")>=0)==(c.name!="MissingChoiceOneSided"),c.name);
		if(c.name=="MissingChoiceNowhere") enforce(code.indexOf(".appNowhere ")>=0,c.name);
		if(c.name.indexOf("Calls")==0) enforce(code.indexOf("Binding.there_or_missing ")>=0,c.name);
		if(c.name.indexOf("JoinedMasks")==0&&c.name!="JoinedMasksKept") enforce(code.indexOf("_mask_disjoint ")>=0||code.indexOf("_mask_extended")>=0,c.name);
		if(c.name.indexOf("FloorDifference")==0) enforce((code.indexOf("natural_floor_difference")>=0)==(c.name!="FloorDifferenceKept"),c.name);
		if(c.name.indexOf("GuardOf")==0) enforce((code.indexOf("Binding.guard_")>=0||code.indexOf("Binding.apply_guarded ")>=0)==(c.name!="GuardOfMaskKept"&&c.name!="GuardOfConjunctionKept"),c.name);
		if(c.name.indexOf("Inner")==0) enforce((code.indexOf("Binding.value_active ")>=0||code.indexOf("Binding.test_active ")>=0)==(c.name!="InnerKept")&&(code.indexOf("Summation.range_active ")>=0)==(c.name=="InnerRow"||c.name=="InnerRowReversed"||c.name=="InnerRowClosed"),c.name);
		if(c.name.indexOf("DefinedMask")==0) enforce((code.indexOf("Binding.defined_mask_parts ")>=0)==(c.name!="DefinedMaskKept"),c.name);
		if(c.name.indexOf("LiteralMember")==0) enforce((code.indexOf("Binding.holds_member_domain ")>=0)==(c.name!="LiteralMemberKept"),c.name);
		if(c.name.indexOf("StrideOrder")==0) enforce((code.indexOf("quotient_")>=0)==(c.name!="StrideOrderKept"),c.name);
		// A literal multiple of the index is read as the power of the base before.
		if(c.name.indexOf("Parity")==0) enforce((code.indexOf("_unit_power_parity")>=0)==(c.name!="ParityKept"&&c.name!="ParityMultiple"&&c.name!="ParityEven"),c.name);
		if(c.name.indexOf("SmallerSum")==0&&c.name!="SmallerSumKept") enforce(code.indexOf("_collect_one")>=0||code.indexOf("_common_inverse")>=0,c.name);
		if(c.name.indexOf("TruncatedPower")==0&&c.name!="TruncatedPowerFree") enforce(code.indexOf("_truncated ")>=0,c.name);
		if(c.name=="LogQuotient"||c.name=="LogQuotientPower") enforce(code.indexOf("natural_log_quotient")>=0,c.name);
		if(c.name=="SharedAcrossChoice"||c.name=="SharedFactorAcrossChoice") enforce(code.indexOf("Binding.ChoiceShared.")>=0,c.name);
		if(c.name.indexOf("SeriesOf")==0||c.name=="SeriesWithParameter") enforce(code.indexOf("GeometricMoments.Newton.factorial_reads")>=0,c.name);
		if(c.name.indexOf("Binomial")==0) enforce(code.indexOf("GeometricMoments.Newton.binomial_")>=0,c.name);
		if(c.name.indexOf("FiniteTest")==0) enforce((code.indexOf("natural_test_descend")>=0)==(c.name!="FiniteTestKept"),c.name);
		if(c.name=="SeveralPowers") enforce(code.indexOf(".lamOpened ")>=0,c.name);
		if(c.name.indexOf("SumMask")==0||c.name.indexOf("SumBound")==0||c.name=="SumPowerBehind") enforce(code.indexOf("SummationOffset.")>=0,c.name);
		if(c.name.indexOf("FlatFixed")==0) enforce(code.indexOf("Recursion.fixed_unit_first")>=0,c.name);
		if(directory.length) write(buildPath(directory,c.name~".lean"),code);
		names~=c.name;
	}
	return names;
}
unittest{
	run(); auto session=Session.open(),a=session.arena; FunctionSyntax s;
	foreach(source;["λ(f:ℕ→ℕ→ℕ).f(1,2)","λ(f:ℕ^2→ℕ).f(1,)","λ(x:ℕ).missing(0)","(λ(x:ℕ).x)(true)","0∈{p:𝔹 | p}","λ(x:ℕ).x(0)","domain(2)",
		"{x:ℕ | x+1}","λ(x:ℕ).(λ(x:ℕ).x)(0,1)","λ(exp:ℝ).exp", "((λ(x:ℕ).x):ℝ→ℝ)"])
		assertThrown(s.run(a,source));
	foreach(source;["μ(n:ℕ).if defined(n) then 0 else 1","μ(p:𝔹).defined(p)","μ(f:Unit→ℝ).λ(u:Unit).if defined(f(u)) then 1 else 2"])
		assertThrown(s.run(a,source),source);
	// A sum whose left operand runs a recursion is read with that operand
	// built once, also where such sums nest: forty levels read at once.
	import std.conv:to;
	string deep="(μ(f:ℕ→ℝ).λ(k:ℕ).f(k+1))(0)";
	foreach(k;1..40) deep="["~to!string(k)~"≤n]·("~deep~")+[n≤"~to!string(k)~"]·"~to!string(k);
	enforce(s.inspectType(a,"λ(n:ℕ). "~deep)=="ℕ→ℝ","nested sums");
	// Generated sequencing can keep well over a hundred values in scope.
	string continuation="δ((0:ℝ))";
	foreach(i;0..150) continuation="bindD(δ((1:ℝ)),λ(v"~to!string(i)~":ℝ)."~continuation~")";
	enforce(s.inspectType(a,continuation)=="Distribution(ℝ)","nested continuations");
	string grouped="(1:ℝ)";
	foreach(i;0..180) grouped="("~grouped~")";
	auto groupedResult=s.run(a,grouped,[],Options(DensityMode.preserve,true));
	enforce(s.format(a,groupedResult)=="1"&&s.exportCertificate(a,groupedResult).length,"grouped real");
	foreach(i;0..400) grouped="("~grouped~")";
	assertThrown(s.inspectType(a,grouped));
	string longBound="1";
	foreach(i;0..600) longBound~="+1";
	assertThrown(s.inspectType(a,"λ(x:{t:ℝ | t<"~longBound~"}).x"));

	enforce(s.inspectType(a,"true")=="𝔹","recover after the nesting guard");

	assertThrown(s.declare("f:ℕ→ℕ,f:ℝ→ℝ"));
	assertThrown(s.declare("domain:ℕ→ℕ"));
	s.declare("f:ℕ→ℕ,S:Set(ℝ)");
	assertThrown(s.declare("f:ℕ"));
}
private void checkIntegration(){
	auto session=Session.open(),a=session.arena;
	FunctionSyntax s;
	enum discrete="massD(bindD(δ(0),λ(n:ℕ).δ(n)))";
	enum continuous="massD(weightD(λ(x:ℝ).[0≤x∧x≤1],lebesgueD()))";
	string read(string source){
		auto r=s.run(a,source,[],Options(DensityMode.preserve,true));
		enforce(!r.exhausted&&s.exportCertificate(a,r).length);
		return s.format(a,r);
	}
	s.integration=IntegrationLevel.none;
	enforce(read(discrete)!="1"&&read(continuous)!="1");
	s.integration=IntegrationLevel.deltas;
	enforce(read(discrete)=="1"&&read(continuous)!="1");
	s.integration=IntegrationLevel.full;
	enforce(read(discrete)=="1"&&read(continuous)=="1");
}
private void checkForms(){
	auto session=Session.open(),a=session.arena;
	FunctionSyntax s;
	s.integration=IntegrationLevel.none;
	auto r=s.run(a,"bindD(lebesgueD(),λ(x:ℝ).δ(x+1))");
	auto original=s.format(a,r);
	enforce(s.formatAt(a,r,"x")=="(∫(x1:ℝ). (δ(x1+1)[x])·(λ[x1]))");
	// Retaining a draw exposes the graph on the named coordinates.
	// A hidden source or a partial field still needs its integral.
	void graph(string body,string expected){
		auto d=s.run(a,"bindD(lebesgueD(),λ(x:ℝ)."~body~")");
		auto before=s.format(a,d);
		enforce(s.formatAt(a,d,"r[i]")==expected);
		enforce(s.format(a,d)==before);
	}
	graph("δ(x,x)","λ[r[i]₁]·δ(r[i]₁)[r[i]₂]");
	graph("δ(x,x+1,x*x)","λ[r[i]₁]·δ(r[i]₁+1)[r[i]₂]·δ(r[i]₁^2)[r[i]₃]");
	graph("δ(x,0<x)","λ[r[i]₁]·δ(0<r[i]₁)[r[i]₂]");
	graph("bindD(lebesgueD(),λ(y:ℝ).δ(x,y,x+y))","λ[r[i]₁]·λ[r[i]₂]·δ(r[i]₁+r[i]₂)[r[i]₃]");
	graph("δ(x,x⁻¹)","(∫(x:ℝ). (δ(x,x⁻¹)[r[i]])·(λ[x]))");
	graph("δ(x+1,x*x)","(∫(x:ℝ). (δ(x+1,x^2)[r[i]])·(λ[x]))");
	enforce(s.format(a,r)==original);
	enforce(s.formatAt(a,s.run(a,"δ(3)"),"r")=="δ(3)[r]");
	enforce(s.formatAt(a,s.run(a,"zeroD(ℝ)"),"r")=="0");
	enforce(s.formatAt(a,s.run(a,"undefined(Distribution(ℝ))"),"r")=="(undefined(Distribution(ℝ)))[r]");
	assertThrown(s.formatAt(a,s.run(a,"δ(x)"),"x"));
	assertThrown(s.formatAt(a,s.run(a,"1"),"r"));
}
private void checkOutcomes(){
	auto session=Session.open(),a=session.arena;
	FunctionSyntax s;
	void check(string source,string expected){
		auto result=s.run(a,source);
		auto original=s.format(a,result);
		auto law=s.formatOutcomes(a,result);
		enforce(law==(expected.length?expected:original),source~" gave "~law);
		enforce(s.format(a,result)==original,"outcome view changed the original term");
	}
	enum coins="addD(scaleD(1/3,δ(0)),addD(scaleD(1/6,δ(0)),scaleD(1/2,δ(1))))";
	check(coins,"1/2·δ(0)+1/2·δ(1)");
	check("δ("~coins~")","δ(1/2·δ(0)+1/2·δ(1))");
	check("addD(scaleD(2,δ(3)),scaleD(-1,δ(3)))","δ(3)");
	check("addD(δ(3),scaleD(-1,δ(3)))","Λ(x:ℕ). 0");
	check("addD(δ(3),δ(undefined(ℕ)))",null);
	check("λ(x:ℝ).addD(δ(x),δ(x))",null);
	enum unitUniform="weightD(λ(x:ℝ).[0≤x∧x≤1],lebesgueD())";
	check("bindD("~unitUniform~",λ(t:ℝ).δ(t≤1/3))","2/3·δ(false)+1/3·δ(true)");
	check("bindD("~unitUniform~",λ(t:ℝ).δ(()))","δ()");
	enum geometric="sumD(λ(k:ℕ).scaleD((1/2:ℝ)^(k+1),δ(3)))";
	check(geometric,"δ(3)");
	check("sumD(λ(k:ℕ).scaleD((1/2:ℝ)^k,δ(3)))","2·δ(3)");
	check("sumD(λ(k:ℕ).scaleD((1/2:ℝ)^k,δ(k)))","Λ(x:ℕ). ∑(i:ℕ). (1/2)^i·δ(i)[x]");
	// A fresh test function can expose several exits of a fixed point.
	// Do not assume unit mass or a convergent retry, or drop a symbolic exit.
	check("μ(d:Distribution(ℕ)). δ(1)+δ(2)+1/2·d","2·δ(1)+2·δ(2)");
	check("μ(d:Distribution(ℕ)). δ(1)+δ(2)+d",null);
	check("μ(d:Distribution(ℝ)). δ(1:ℝ)+δ(x)+1/2·d",null);
	enum callbacks="(μ₀(f:ℝ→Distribution(ℝ→Distribution(ℝ))). λ(i:ℝ). "~
		"if i=0 then δ(λ(x:ℝ). δ(x+1)) else if i=3 then δ(λ(x:ℝ). δ(x+5)) "~
		"else 1/2·f(i-1)+1/2·f(i+1))(1)";
	check("bindD("~callbacks~",λ(t:ℝ→Distribution(ℝ)).t(3))","2/3·δ(4:ℝ)+1/3·δ(8:ℝ)");
	enum shifted="μ(d:Distribution(ℕ)).addD(scaleD(2/3,bindD(d,λ(n:ℕ).δ(n+2))),scaleD(1/3,δ(4)))";
	check(shifted,"Λ(x:ℕ). ∑(i:ℕ). 1/3·(2/3)^i·δ(4+2·i)[x]");
	check("sumD(λ(k:ℕ).scaleD((2:ℝ)^k,δ(k)))",null);
	check("sumD(λ(k:ℕ).scaleD((-1/2:ℝ)^k,δ(k)))",null);
	check("sumD(λ(k:ℕ).scaleD((1/2:ℝ)^k,δ(k*k)))",null);
	check("μ(d:Distribution(ℕ)).addD(scaleD(1/3,δ(4)),scaleD(2,bindD(d,λ(n:ℕ).δ(n+2))))",null);
	enum count="sumD(λ(i:ℕ).scaleD(exp(-2)*(2:ℝ)^i/tgamma(1+i),δ(i)))";
	check(count,"Λ(x:ℕ). ∑(i:ℕ). exp(-2)·2^i/i!·δ(i)[x]");
	check("sumD(λ(i:ℕ).scaleD(exp(-3)*(2:ℝ)^i/tgamma(1+i),δ(i)))",null);
	check("sumD(λ(i:ℕ).scaleD(exp(-2)*(2:ℝ)^i/tgamma(2+i),δ(i)))",null);
	enum two="sumD(λ(i:ℕ).scaleD((1/2:ℝ)^i,sumD(λ(j:ℕ).scaleD((1/2:ℝ)^j,δ(";
	check(two~"i+j)))))","Λ(x:ℕ). ∑(i:ℕ). (i+1)·(1/2)^i·δ(i)[x]");
	check(two~"i+2*j)))))",null);
	check(two~"i*j)))))",null);
	enum pair="sumD(λ(i:ℕ).scaleD(1/2*(1/2:ℝ)^i,sumD(λ(j:ℕ).scaleD(1/3*(2/3:ℝ)^j,δ(";
	check(pair~"i=j)))))","3/4·δ(false)+1/4·δ(true)");
	check(pair~"i<j)))))","1/2·δ(false)+1/2·δ(true)");
	check(pair~"i*j<2)))))",null);
	s.integration=IntegrationLevel.none;
	check("bindD("~callbacks~",λ(t:ℝ→Distribution(ℝ)).t(3))",null);
	check(shifted,null);
	check(pair~"i=j)))))",null);
}
int main(string[] args){
	checkIntegration();
	checkForms();
	checkOutcomes();
	auto directory=args.length>1?args[1]:"build/functional"; mkdirRecurse(directory);
	writeln(run(directory).length," functional certificates"); return 0;
}
