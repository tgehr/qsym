module recurrence_solver_tests;
import qsym;
import std.exception:enforce;
import std.file:write,mkdirRecurse;
import std.path:buildPath;
import std.stdio:writeln;
import std.string:indexOf;
import std.conv:to;
import std.algorithm:canFind;
@safe:

private struct Case{ string name,source,expected; bool stable=true; }
private Case[] cases(){
	// The symbolic matrix-power solution factors both coefficients.
	// Reparsing it distributes their constant factors. Check both forms.
	enum seeded="λ(u:ℕ). λ(w:ℕ). λ(n:ℕ). floorN((-(-sqrt(5)+1)·(1/10)·u+1/5·w)·(1/2·sqrt(5)+1/2)^n·sqrt(5)+((sqrt(5)+1)·(1/10)·u-1/5·w)·(-1/2·sqrt(5)+1/2)^n·sqrt(5))";
	return [
		Case("Add","μ(f:ℕ→ℕ).λ(n:ℕ).if n=0 then 3 else f(n sub 1)+2","λ(n:ℕ). 2·n+3"),
		Case("AddLeft","μ(f:ℕ→ℕ).λ(n:ℕ).if n=0 then 3 else 2+f(n sub 1)","λ(n:ℕ). 2·n+3"),
		Case("AddZeroBase","μ(f:ℕ→ℕ).λ(n:ℕ).if n=0 then 0 else f(n sub 1)+2","λ(n:ℕ). 2·n"),
		Case("ExactPower","μ(f:ℕ→ℕ).λ(n:ℕ).if n=0 then 0 else 2*f(n sub 1)+1","λ(n:ℕ). 2^n-1"),
		Case("ExactPowerThree","μ(f:ℕ→ℕ).λ(n:ℕ).if n=0 then 0 else 3*f(n sub 1)+2","λ(n:ℕ). 3^n-1"),
		Case("ExactPowerCost","μ(f:ℕ→ℕ).λ(n:ℕ).if n=0 then 0 else 2*f(n sub 1)+n","λ(n:ℕ). 2·2^n sub (n+2)"),
		Case("GrowthPowers","μ(f:ℕ→ℕ).λ(n:ℕ).if n=0 then 0 else 2*f(n sub 1)+3^(n sub 1)","λ(n:ℕ). 3^n sub 2^n"),
		Case("GrowthQuadratic","μ(f:ℕ→ℕ).λ(n:ℕ).if n=0 then 0 else 2*f(n sub 1)+n*n","λ(n:ℕ). 6·2^n sub (n^2+4·n+6)"),
		Case("GrowthCubic","μ(f:ℕ→ℕ).λ(n:ℕ).if n=0 then 0 else 2*f(n sub 1)+n*n*n","λ(n:ℕ). 26·2^n sub (18·n+6·n^2+n^3+26)"),
		Case("AddZeroStep","μ(f:ℕ→ℕ).λ(n:ℕ).if n=0 then 3 else f(n sub 1)+0","λ(n:ℕ). 3"),
		Case("AddAtZero","(μ(f:ℕ→ℕ).λ(n:ℕ).if n=0 then 3 else f(n sub 1)+2)(0)","3"),
		Case("AddAtOne","(μ(f:ℕ→ℕ).λ(n:ℕ).if n=0 then 3 else f(n sub 1)+2)(1)","5"),
		Case("AddLarge","(μ(f:ℕ→ℕ).λ(n:ℕ).if n=0 then 3 else f(n sub 1)+2)(10000)","20003"),
		Case("AddSymbolic","(μ(f:ℕ→ℕ).λ(n:ℕ).if n=0 then 3 else f(n sub 1)+2)(n)","2·n+3"),
		Case("AddParameters","μ(f:ℕ→ℕ).λ(n:ℕ).if n=0 then a else f(n sub 1)+d","λ(n:ℕ). a+n·d"),
		Case("AddParameterCall","(μ(f:ℕ→ℕ).λ(n:ℕ).if n=0 then a else f(n sub 1)+d)(n)","a+n·d"),
		Case("AddDomain","domain(μ(f:ℕ→ℕ).λ(n:ℕ).if n=0 then 3 else f(n sub 1)+2)","{n:ℕ | true}"),
		Case("AddDefined","defined(μ(f:ℕ→ℕ).λ(n:ℕ).if n=0 then 3 else f(n sub 1)+2)","true"),
		Case("AddMembership","n∈domain(μ(f:ℕ→ℕ).λ(n:ℕ).if n=0 then 3 else f(n sub 1)+2)","true"),
		Case("Mul","μ(f:ℕ→ℕ).λ(n:ℕ).if n=0 then 3 else f(n sub 1)*2","λ(n:ℕ). 3·2^n"),
		Case("MulLeft","μ(f:ℕ→ℕ).λ(n:ℕ).if n=0 then 3 else 2*f(n sub 1)","λ(n:ℕ). 3·2^n"),
		Case("MulZeroBase","μ(f:ℕ→ℕ).λ(n:ℕ).if n=0 then 0 else f(n sub 1)*2","λ(n:ℕ). 0"),
		Case("MulOneRatio","μ(f:ℕ→ℕ).λ(n:ℕ).if n=0 then 3 else f(n sub 1)*1","λ(n:ℕ). 3"),
		Case("MulZeroRatio","μ(f:ℕ→ℕ).λ(n:ℕ).if n=0 then 3 else f(n sub 1)*0","λ(n:ℕ). ([n=0]·3:ℕ)"),
		Case("MulAtZero","(μ(f:ℕ→ℕ).λ(n:ℕ).if n=0 then 3 else f(n sub 1)*2)(0)","3"),
		Case("MulAtOne","(μ(f:ℕ→ℕ).λ(n:ℕ).if n=0 then 3 else f(n sub 1)*2)(1)","6"),
		Case("MulLarge","(μ(f:ℕ→ℕ).λ(n:ℕ).if n=0 then 3 else f(n sub 1)*2)(100)","3802951800684688204490109616128"),
		Case("MulSymbolic","(μ(f:ℕ→ℕ).λ(n:ℕ).if n=0 then 3 else f(n sub 1)*2)(n)","3·2^n"),
		Case("MulParameters","μ(f:ℕ→ℕ).λ(n:ℕ).if n=0 then a else f(n sub 1)*d","λ(n:ℕ). a·d^n"),
		Case("MulParameterCall","(μ(f:ℕ→ℕ).λ(n:ℕ).if n=0 then a else f(n sub 1)*d)(n)","a·d^n"),
		Case("MulDomain","domain(μ(f:ℕ→ℕ).λ(n:ℕ).if n=0 then 3 else f(n sub 1)*2)","{n:ℕ | true}"),
		Case("UndefinedInput","defined((μ(f:ℕ→ℕ).λ(n:ℕ).if n=0 then 3 else f(n sub 1)+2)(0 sub 1))","false"),
		Case("GuardedInput","(λ(k:{k:ℕ|k<4}).(μ(f:ℕ→ℕ).λ(n:ℕ).if n=0 then 3 else f(n sub 1)+2)(k))","λ(k:{k:ℕ | k≤3}). 2·k+3"),
		Case("InactiveGuard","[false]*(μ(f:ℕ→ℕ).λ(n:ℕ).if n=0 then 3 else f(n sub 1)*2)(0 sub 1)","0"),
		Case("NestedUnrelated","λ(k:ℕ).μ(f:ℕ→ℕ).λ(n:ℕ).if n=0 then 3 else f(n sub 1)+2","λ(k:ℕ). λ(n:ℕ). 2·n+3"),
		// A base case at c≥1 leaves the inputs below it undefined: the recursion
		// is its shift down to zero, read back through `n sub c`.
		Case("ShiftedAdd","μ(f:ℕ→ℕ).λ(n:ℕ).if n=1 then 3 else f(n sub 1)+2","λ(n:{n:ℕ | n≠0}). 2·(n sub 1)+3"),
		Case("ShiftedMul","μ(f:ℕ→ℕ).λ(n:ℕ).if n=2 then 3 else f(n sub 1)*2","λ(n:{n:ℕ | 2≤n}). 3·2^(n sub 2)"),
		Case("ShiftedAtFive","(μ(f:ℕ→ℕ).λ(n:ℕ).if n=1 then 3 else f(n sub 1)+2)(5)","11"),
		Case("ShiftedSuccessor","λ(k:ℕ).(μ(f:ℕ→ℕ).λ(n:ℕ).if n=1 then 3 else f(n sub 1)+2)(k+1)","λ(k:ℕ). 2·k+3"),
		Case("ShiftedSum","μ(f:ℕ→ℚ).λ(n:ℕ).if n=1 then 1 else f(n sub 1)+n","λ(n:{n:ℕ | n≠0}). 1/2·(n+n^2)"),
		Case("ShiftedParameters","μ(f:ℕ→ℕ).λ(n:ℕ).if n=3 then a else f(n sub 1)+d","λ(n:{n:ℕ | 3≤n}). a+(n sub 3)·d"),
		Case("ShiftedBelowBase","defined((μ(f:ℕ→ℕ).λ(n:ℕ).if n=1 then 3 else f(n sub 1)+2)(0))","false"),
		Case("ShiftedDomain","domain(μ(f:ℕ→ℕ).λ(n:ℕ).if n=1 then 3 else f(n sub 1)+2)","{n:ℕ | n≠0}"),
		// A base case written `if n>0 then … else …` is read under `n = 0`.
		Case("PositiveSum","μ(f:ℕ→ℕ).λ(n:ℕ).if n>0 then f(n sub 1)+n else 0","λ(n:ℕ). floorN(n·(1/2·n+1/2))"),
		Case("PositiveSquares","μ(f:ℕ→ℕ).λ(n:ℕ).if n≠0 then f(n sub 1)+n*n else 0","λ(n:ℕ). floorN(n·(n·(1/3·n+1/2)+1/6))"),
		Case("PositiveFromOne","μ(f:ℕ→ℕ).λ(n:ℕ).if 1≤n then f(n sub 1)+n else 1","λ(n:ℕ). floorN(n·(1/2·n+1/2))+1"),
		Case("PositiveSwapped","μ(f:ℕ→ℕ).λ(n:ℕ).[¬(n>0)]·0+[n>0]·(f(n sub 1)+n)","λ(n:ℕ). floorN(n·(1/2·n+1/2))"),
		// So is one written `if n<1 then … else …` or `if n≤0 then … else …`.
		Case("BelowOneSum","μ(f:ℕ→ℕ).λ(n:ℕ).if n<1 then 0 else f(n sub 1)+n","λ(n:ℕ). floorN(n·(1/2·n+1/2))"),
		Case("BelowOneAtMostZero","μ(f:ℕ→ℕ).λ(n:ℕ).if n≤0 then 1 else f(n sub 1)+n","λ(n:ℕ). floorN(n·(1/2·n+1/2))+1"),
		Case("BelowOneReal","μ(f:ℕ→ℝ).λ(n:ℕ).if n≤0 then 1 else f(n sub 1)/2+n","λ(n:ℕ). (3·(1/2)^n+2·n-2:ℝ)"),
		Case("BelowOneDouble","μ(f:ℕ→ℚ).λ(n:ℕ).if n<1 then 3 else 2*f(n sub 1)+1","λ(n:ℕ). (4·2^n-1:ℚ)"),
		Case("BelowOneFactored","μ(f:ℕ→ℝ).λ(n:ℕ).if n<1 then 1 else (if n≤5 then 3*f(n sub 1) else 2*f(n sub 1))","λ(n:ℕ). (3^floorN(min(n,5))·2^floorN(n-5):ℝ)"),
		Case("BelowOneSwapped","μ(f:ℕ→ℕ).λ(n:ℕ).[¬(n<1)]·(f(n sub 1)+n)+[n<1]·0","λ(n:ℕ). floorN(n·(1/2·n+1/2))"),
		// Rows that come step first under the base test come base first.
		Case("FlippedZero","μ(f:ℕ→ℕ).λ(n:ℕ).[¬(n=0)]·(if n=3 then f(n sub 1) else f(n sub 1)+2)+[n=0]·1","λ(n:ℕ). 2·(floorN(n-3)+floorN(min(n,2)))+1"),
		Case("FlippedSecond","μ(f:ℕ→ℕ).λ(n:ℕ).[¬(n<2)]·(f(n sub 1)+f(n sub 2))+[n<2]·1","λ(n:ℕ). floorN((-1/10·sqrt(5)+1/2)·(-1/2·sqrt(5)+1/2)^n+(1/10·sqrt(5)+1/2)·(1/2·sqrt(5)+1/2)^n)"),
		// Two seeds before a first-order step are a simple root 0 of the
		// matrix power: it closes with a correction at n=0, where the seeds do
		// not follow the step. Read back, the scalar rules factor the half out
		// of the printed sum.
		Case("DelayedPositive","μ(f:ℕ→ℕ).λ(n:ℕ).if n>1 then f(n sub 1)+n else 1","λ(n:ℕ). floorN(1/2·n+1/2·n^2+[n=0])",false),
		Case("PositiveHarmonic","μ(f:ℕ→ℚ).λ(n:ℕ).if n>0 then f(n sub 1)+1/(n+1) else 0","λ(n:ℕ). ∑(x:ℕ). [x<n]·((x+2)⁻¹)"),
		// A base value that reads the argument reads it at zero under `n = 0`.
		Case("ZeroBaseSum","μ(f:ℕ→ℕ).λ(n:ℕ).if n=0 then n+1 else f(n sub 1)+(n+1)","λ(n:ℕ). floorN(n·(1/2·n+3/2))+1"),
		Case("ZeroBaseDouble","μ(f:ℕ→ℕ).λ(n:ℕ).if n=0 then n+1 else 2*f(n sub 1)+(n+1)","λ(n:ℕ). 4·2^n sub (n+3)"),
		Case("ZeroBaseReal","μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then exp(n)+n else f(n sub 1)/2+n","λ(n:ℕ). (3·(1/2)^n+2·n-2:ℝ)"),
		// So is a base value that is not a scalar, as a call of another
		// recursion.
		Case("FoldedBaseBeta","μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then (λ(x:ℝ).x+1)(2) else 2*f(n sub 1)","λ(n:ℕ). (3·2^n:ℝ)"),
		Case("FoldedBaseRecursion","μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then (μ(g:ℕ→ℝ).λ(k:ℕ).if k=0 then 1 else 3*g(k sub 1))(4) else 2*f(n sub 1)","λ(n:ℕ). (81·2^n:ℝ)"),
		Case("FoldedBaseParameter","μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then (μ(g:ℕ→ℝ).λ(k:ℕ).if k=0 then 1 else 3*g(k sub 1))(a) else 2*f(n sub 1)","λ(n:ℕ). (3^a·2^n:ℝ)"),
		Case("ZeroBaseShifted","μ(f:ℕ→ℕ).λ(n:ℕ).if n=1 then n+2 else f(n sub 1)+n","λ(n:{n:ℕ | n≠0}). floorN((n-1)·(1/2·(n-1)+3/2))+3"),
		Case("DelayedZeroBase","μ(f:ℕ→ℕ).λ(n:ℕ).if n<2 then n else f(n sub 1)+n","λ(n:ℕ). divN(n^2+n,2)"),
		Case("DelayedZeroBaseDouble","μ(f:ℕ→ℕ).λ(n:ℕ).if n<2 then n else 2*f(n sub 1)+n","λ(n:ℕ). 2·2^n sub (n+2)"),
		// A forcing that changes with the index sums piece by piece.
		Case("PiecewiseForcing","μ(f:ℕ→ℕ).λ(n:ℕ).if n=0 then 0 else f(n sub 1)+(if n<3 then 1 else 2)","λ(n:ℕ). floorN(min(n,2))+2·floorN(n-2)"),
		// Tests of zero and of nonzero bound the index of the sum too.
		Case("PiecewiseZeroForcing","μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then 2 else f(n sub 1)+(if n=1 then 3 else 4)","λ(n:ℕ). ([n≠0]·(4·(n sub 1)+3)+2:ℝ)"),
		Case("PiecewiseZeroBelow","μ(f:ℕ→ℝ).λ(n:ℕ).if n≤0 then 2 else f(n sub 1)+(if n≤1 then 3 else 4)","λ(n:ℕ). ([n≠0]·(4·(n sub 1)+3)+2:ℝ)"),
		Case("PiecewiseInclusive","μ(f:ℕ→ℕ).λ(n:ℕ).if n=0 then 0 else f(n sub 1)+(if n≤2 then 3 else 1)","λ(n:ℕ). 3·floorN(min(n,2))+floorN(n-2)"),
		// A prefix sum from zero is the sum alone.
		Case("PrefixFromZero","μ(f:ℕ→ℚ).λ(n:ℕ).if n=0 then 0 else f(n sub 1)+1/(n+1)","λ(n:ℕ). ∑(x:ℕ). [x<n]·((x+2)⁻¹)"),
		// In ℂ, the literal zero at the start is dropped beside the sum too.
		Case("PrefixComplex","μ(f:ℕ→ℂ).λ(n:ℕ).if n=0 then 0 else f(n sub 1)+ⅈ/n","λ(n:ℕ). ∑(x:ℕ). [x<n]·(ⅈ·(x+1)⁻¹)"),
		// Two terms added after the call are summed together: the sum is
		// associative, and commutative where a term stands before the call.
		Case("PrefixRegrouped","μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then 0 else f(n sub 1)+log(n+1)-log(n)","λ(n:ℕ). ∑(x:ℕ). [x<n]·(-log(x+1)+log(x+2))"),
		Case("PrefixRegroupedLeft","μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then 0 else 1/n+f(n sub 1)+1","λ(n:ℕ). (∑(x:ℕ). [x<n]·(((x+1)⁻¹:ℝ)))+n"),
		Case("PrefixRegroupedComplex","μ(f:ℕ→ℂ).λ(n:ℕ).if n=0 then 0 else f(n sub 1)+1/n+ⅈ","λ(n:ℕ). ∑(x:ℕ). [x<n]·((x+1)⁻¹+ⅈ)"),
		Case("PrefixRegroupedRational","μ(f:ℕ→ℚ).λ(n:ℕ).if n=0 then 0 else f(n sub 1)+1/n+1/(n+1)","λ(n:ℕ). 2·(∑(x:ℕ). [x<n]·((x+1)⁻¹))+(n+1)⁻¹-1"),
		Case("PrefixRegroupedPolynomial","μ(f:ℕ→ℕ).λ(n:ℕ).if n=0 then 0 else f(n sub 1)+n+n*n","λ(n:ℕ). floorN(n·(n·(1/3·n+1)+2/3))"),
		Case("PrefixRegroupedInteger","μ(f:ℕ→ℤ).λ(n:ℕ).if n=0 then 0 else f(n sub 1)+n-2*n*n","λ(n:ℕ). floor(n·(n·(-2/3·n-1/2)+1/6))"),
		// More summands around the call, bracketed otherwise, as a+(f(n-1)+b)
		// is read, are summed in order after it.
		Case("PrefixAround","μ(f:ℕ→ℚ).λ(n:ℕ).if n=0 then 1 else (n+(f(n sub 1)+1/2))+n*n","λ(n:ℕ). ((1/3·n+1)·n+7/6)·n+1"),
		Case("PrefixAroundNested","μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then 2 else ((1+n)+(f(n sub 1)+3))+(n*n+2)","λ(n:ℕ). (n·(n·(1/3·n+1)+20/3)+2:ℝ)"),
		Case("PrefixAroundLast","μ(f:ℕ→ℂ).λ(n:ℕ).if n=0 then 0 else ⅈ+(1/n+f(n sub 1))","λ(n:ℕ). ∑(x:ℕ). [x<n]·((x+1)⁻¹+ⅈ)"),
		Case("PrefixAroundInteger","μ(f:ℕ→ℤ).λ(n:ℕ).if n=0 then 0 else (n+(n*n+f(n sub 1)))-1","λ(n:ℕ). floor(n·(n·(1/3·n+1)-1/3))"),
		Case("PrefixAroundChoice","μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then 3 else (if n≤4 then f(n sub 1)+n else f(n sub 1)+n*n)+3","λ(n:ℕ). (3·n+floorN(min(n,4))·(1/2·floorN(min(n,4))+1/2)+floorN(n-4)·(floorN(n-4)·(1/3·floorN(n-4)+9/2)+121/6)+3:ℝ)"),
		// The square root of a nonnegative literal and the logarithm of a
		// positive one are constants of a recurrence, and so is the inverse of
		// one that is not zero.
		Case("RootRatio","μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then 1 else sqrt(2)*f(n sub 1)","λ(n:ℕ). sqrt(2)^n"),
		Case("RootRatioScaled","λ(k:ℕ).(μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then 3 else sqrt(2)*f(n sub 1))(k)","λ(k:ℕ). 3·sqrt(2)^k"),
		Case("RootRatioInverse","μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then 1 else f(n sub 1)/sqrt(2)","λ(n:ℕ). (1/2·sqrt(2))^n"),
		Case("RootAffine","μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then 1 else f(n sub 1)/sqrt(2)+1","λ(n:ℕ). (-sqrt(2)-1)·(1/2·sqrt(2))^n+sqrt(2)+2"),
		Case("LogRatio","μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then 1 else log(2)*f(n sub 1)","λ(n:ℕ). log(2)^n"),
		Case("LogRatioInverse","μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then 1 else f(n sub 1)/log(2)","λ(n:ℕ). (log(2)⁻¹)^n"),
		Case("LogRatioRational","μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then 1 else f(n sub 1)/log(3/2)","λ(n:ℕ). ((-log(2)+log(3))⁻¹)^n"),
		// So is the inverse of a constant that is positive by its form, as the
		// embedding of a natural parameter plus one, or p^2+1: the certificate
		// proves it positive along that form.
		Case("ParameterRatioInverse","λ(m:ℕ).λ(n:ℕ).(μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then 1 else f(n sub 1)/((m:ℝ)+1))(n)","λ(m:ℕ). λ(n:ℕ). (((m+1)⁻¹)^n:ℝ)"),
		Case("SquareRatioInverse","λ(p:ℝ).λ(n:ℕ).(μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then 1 else f(n sub 1)/(p*p+1))(n)","λ(p:ℝ). λ(n:ℕ). ((p^2+1)⁻¹)^n"),
		// In a product with a factor in n, they are opaque in the identities
		// of fractions that check its step.
		Case("RootFactorial","μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then 1 else sqrt(2)*n*f(n sub 1)","λ(n:ℕ). sqrt(2)^n·tgamma(n+1)"),
		Case("LogFactorial","μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then 1 else f(n sub 1)/log(3)*n","λ(n:ℕ). (log(3)⁻¹)^n·tgamma(n+1)"),
		Case("LogFactorialRational","μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then 1 else log(3/2)*n*f(n sub 1)","λ(n:ℕ). (-log(2)+log(3))^n·tgamma(n+1)"),
		// A forcing whose sum no rule closes stays a sum, also where the sum
		// exposes its summand through the complex exponential in vain.
		Case("PrefixCosineSquare","μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then 0 else f(n sub 1)+cos(n)^2","λ(n:ℕ). ∑(x:ℕ). [x<n]·(creal(cis(1)^(x+1))^2)"),
		// A step that scales the previous value by a product that is known and
		// nowhere zero, and adds a forcing whose sum stays open: the recursion
		// of the value over the product adds the forcing over the product.
		// A beta-reduced guard in a point-valued kernel tests the natural
		// directly. Solve both orientations through the scalar prefix sum.
		Case("KernelZeroNatural","(μ₀(k:ℕ→Distribution(ℕ)).λ(n:ℕ).(λ(p:𝔹).if p then δ(0) else bindD(k(n sub 1),λ(x:ℕ).δ(x+n*n)))(n=0))(1000)","δ(333833500)"),
		Case("KernelPositiveNatural","(μ₀(k:ℕ→Distribution(ℕ)).λ(n:ℕ).(λ(p:𝔹).if p then bindD(k(n sub 1),λ(x:ℕ).δ(x+n*n)) else δ(0))(n>0))(1000)","δ(333833500)"),
		// Polynomial particular solutions both above and below the
		// fraction bar, and after lifting a natural recursion.
		Case("ParticularQuadratic","μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then 1 else n*f(n sub 1)+n^3-3*n*n+n","λ(n:ℕ). -n^2+tgamma(n+1)"),
		Case("ParticularReciprocal","μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then 1 else f(n sub 1)/n+n-1+1/n","λ(n:ℕ). n+tgamma(n+1)⁻¹"),
		Case("ParticularNatural","μ(f:ℕ→ℕ).λ(n:ℕ).if n=0 then 1 else (n+2)*f(n sub 1)+n*n+2*n","λ(n:ℕ). floorN(3/2·(n+1)·(n+2)·tgamma(n+1)-n-2)"),
		Case("LinearFactorialSum","μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then 0 else n*f(n sub 1)+1","λ(n:ℕ). (∑(x:ℕ). [x<n]·(tgamma(x+2)⁻¹))·tgamma(n+1)"),
		Case("LinearDerangements","μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then 1 else n*f(n sub 1)+(-1)^n","λ(n:ℕ). (∑(x:ℕ). [x<n+1]·(tgamma(x+1)⁻¹·(-1)^x))·tgamma(n+1)"),
		Case("LinearCallFirst","μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then 1 else f(n sub 1)*n+1/n","λ(n:ℕ). ((∑(x:ℕ). [x<n]·(tgamma(x+2)⁻¹·(x+1)⁻¹))+1)·tgamma(n+1)"),
		Case("LinearForcingFirst","μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then 1 else 1/n+n*f(n sub 1)","λ(n:ℕ). ((∑(x:ℕ). [x<n]·(tgamma(x+2)⁻¹·(x+1)⁻¹))+1)·tgamma(n+1)"),
		Case("LinearGeometric","μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then 0 else 2*f(n sub 1)+1/n","λ(n:ℕ). (∑(x:ℕ). [x<n]·(((x+1)⁻¹·(1/2)^(x+1):ℝ)))·2^n"),
		Case("LinearRational","μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then 0 else n/(n+1)*f(n sub 1)+1/n","λ(n:ℕ). ((∑(x:ℕ). [x<n]·(((x+1)⁻¹:ℝ)))+n)·(n+1)⁻¹"),
		Case("LinearExponential","μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then 2 else (n+2)*f(n sub 1)+exp(n)","λ(n:ℕ). ((∑(x:ℕ). [x<n]·(tgamma(x+2)⁻¹·(x+3)⁻¹·(1/2·(x+1)+1/2)⁻¹·e^(x+1)))+2)·(1/2)·(n+1)·(n+2)·tgamma(n+1)"),
		Case("LinearComplex","μ(f:ℕ→ℂ).λ(n:ℕ).if n=0 then 0 else ⅈ*f(n sub 1)+1/n","λ(n:ℕ). (∑(x:ℕ). [x<n]·((x+1)⁻¹·(-ⅈ)^(x+1)))·ⅈ^n"),
		// In ℚ as well, where the product is a rational function times a
		// power, without Gamma factors.
		Case("RationalLinearGeometric","μ(f:ℕ→ℚ).λ(n:ℕ).if n=0 then 0 else 2*f(n sub 1)+1/n","λ(n:ℕ). 2^n·(∑(x:ℕ). [x<n]·((x+1)⁻¹·(1/2)^(x+1)))"),
		Case("RationalLinearFraction","μ(f:ℕ→ℚ).λ(n:ℕ).if n=0 then 0 else n/(n+1)*f(n sub 1)+1/n","λ(n:ℕ). (n+1)⁻¹·((∑(x:ℕ). [x<n]·((x+1)⁻¹))+n)"),
		Case("RationalLinearCallFirst","μ(f:ℕ→ℚ).λ(n:ℕ).if n=0 then 1 else f(n sub 1)*(1/2)+1/(n*n)","λ(n:ℕ). (1/2)^n·(1+(∑(x:ℕ). [x<n]·(((x+1)^2)⁻¹·2^(x+1))))"),
		Case("RationalLinearForcingFirst","μ(f:ℕ→ℚ).λ(n:ℕ).if n=0 then 3 else n/(n+5)+(2/3)*f(n sub 1)","λ(n:ℕ). (2/3)^n·(3+(∑(x:ℕ). [x<n]·((x+1)·(x+6)⁻¹·(3/2)^(x+1))))"),
		Case("RationalLinearParameter","λ(c:ℚ).μ(f:ℕ→ℚ).λ(n:ℕ).if n=0 then c else 2*f(n sub 1)+c/n","λ(c:ℚ). λ(n:ℕ). 2^n·(c+(∑(x:ℕ). [x<n]·(c·(x+1)⁻¹·(1/2)^(x+1))))"),
		Case("RationalLinearTriangular","μ(f:ℕ→ℚ).λ(n:ℕ).if n=0 then 0 else ((n+2)/n)*f(n sub 1)+n","λ(n:ℕ). 1/2·(n+2)·(n+1)·(2·(∑(x:ℕ). [x<n]·((x+1)⁻¹))+2·(n+1)⁻¹+4·(n+2)⁻¹-4)",false),
		// A step that reads the call through several products, with casts of
		// natural sums in their scales: the scales collected.
		Case("RealLinearCollected","μ(m:ℕ→ℝ).λ(n:ℕ). if n=0 then 0 else m(n sub 1)*((n:ℝ)/((n+1):ℝ)) + m(n sub 1)*(1/((n+1):ℝ)) + 1/((n+1):ℝ)","λ(n:ℕ). ∑(x:ℕ). [x<n]·(((x+2)⁻¹:ℝ))"),
		Case("RealLinearCollectedRows","μ(m:ℕ→ℝ).λ(n:ℕ). if n=0 then 0 else (1-m(n sub 1))*(1/((n+1):ℝ)) + m(n sub 1)*(((n+2):ℝ)/((n+1):ℝ))","λ(n:ℕ). ∑(x:ℕ). [x<n]·(((x+2)⁻¹:ℝ))"),
		Case("RealLinearCollectedDouble","μ(m:ℕ→ℝ).λ(n:ℕ). if n=0 then 0 else m(n sub 1) + 1/((n+1):ℝ) + m(n sub 1)","λ(n:ℕ). (∑(x:ℕ). [x<n]·(((x+2)⁻¹·(1/2)^(x+1):ℝ)))·2^n"),
		// Rates read through several products, collected: a forcing whose sum
		// stays open, and a rate that grows with the index.
		Case("RealLinearCollectedHarmonic","μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then 1 else ((n+1)/n)*f(n sub 1)+1","λ(n:ℕ). (∑(x:ℕ). [x<n+1]·(((x+1)⁻¹:ℝ)))·(n+1)"),
		// A product of several linear factors, which the open sum divides by.
		Case("RealLinearTriangular","μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then 0 else ((n+2)/n)*f(n sub 1)+n","λ(n:ℕ). (∑(x:ℕ). [x<n]·(((x+1)⁻¹:ℝ)))·((n+2)·(n+1))-2·n^2-3·n",false),
		// A forcing that is not a closed scalar, a call of another function or
		// a sum that stays open, is read as written: its sum over the product
		// stays open.
		Case("OpenForcingFunction","λ(g:ℕ→ℝ).μ(f:ℕ→ℝ).λ(n:ℕ). if n=0 then 0 else 2*f(n sub 1)+g(n)","λ(g:ℕ→ℝ). λ(n:ℕ). (∑(x:ℕ). [x<n]·(g(x+1)·(1/2)^(x+1)))·2^n"),
		Case("OpenForcingRatio","λ(g:ℕ→ℝ).μ(f:ℕ→ℝ).λ(n:ℕ). if n=0 then 0 else ((n+1)/n)*f(n sub 1)+g(n)","λ(g:ℕ→ℝ). λ(n:ℕ). (∑(x:ℕ). [x<n]·(g(x+1)·(x+2)⁻¹))·(n+1)"),
		Case("OpenForcingSum","μ(f:ℕ→ℝ).λ(n:ℕ). if n=0 then 0 else 2*f(n sub 1)+(∑(x:ℕ). [x<n]·(1/((x:ℝ)+1)))","λ(n:ℕ). (∑(x:ℕ). [x<n]·((∑(x1:ℕ). [x1<x+1]·(((x1+1)⁻¹:ℝ)))·(1/2)^(x+1)))·2^n"),
		Case("OpenForcingHarmonic","μ(f:ℕ→ℝ).λ(n:ℕ). if n=0 then 0 else ((n+1)/n)*f(n sub 1)+(∑(x:ℕ). [x<n]·(1/((x:ℝ)+1)))","λ(n:ℕ). (∑(x:ℕ). [x<n]·((∑(x1:ℕ). [x1<x+1]·(((x1+1)⁻¹:ℝ)))·(x+2)⁻¹))·(n+1)"),
		Case("OpenForcingCollected","μ(f:ℕ→ℝ).λ(n:ℕ). if n=0 then 0 else f(n sub 1)*(n+1)/n-f(n sub 1)/n+(∑(x:ℕ). [x<n]·(1/((x:ℝ)+1)))","λ(n:ℕ). ∑(x:ℕ). [x<n]·(∑(x1:ℕ). [x1<x+1]·(((x1+1)⁻¹:ℝ)))"),
		Case("NaturalLinearCollected","μ(f:ℕ→ℕ).λ(n:ℕ).if n=0 then 0 else 2*f(n sub 1)+(n*f(n sub 1)+n*n)","λ(n:ℕ). floorN((∑(x:ℕ). [x<n]·(tgamma(x+1)⁻¹·(x+1)·(x+3)⁻¹·(1/2·x+1)⁻¹))·(1/2)·(n+1)·(n+2)·tgamma(n+1))"),
		Case("RationalLinearPartial","λ(x:ℚ).μ(f:ℕ→ℚ).λ(n:ℕ).if n=0 then 1 else 2*f(n sub 1)+1/x","λ(x:ℚ). λ(n:ℕ). 2^n·(1+[n≠0]·(guard(x≠0,x⁻¹·(-(1/2)^n+1))))"),
		Case("RationalLinearAtThree","(μ(f:ℕ→ℚ).λ(n:ℕ).if n=0 then 0 else 2*f(n sub 1)+1/n)(3)","16/3"),
		// A tail recursion on a counter and an accumulator is the base row at
		// the accumulator that the recursion on one index reaches from the
		// start in as many steps as the counter.
		// Neither a natural countdown nor an affine scalar recurrence.
		// The absolute size of the integer tuple decreases on each call.
		Case("IntegerPath","(μ(f:ℤ×ℤ→ℤ).λ(p:ℤ×ℤ).if get(p,0)=0 then get(p,1) else f((get(p,0)+1,get(p,1)))+1)((-65,3))","68"),
		// Rows that apply a function to a call or around one, as let x=f(n-1) in
		// x+x is written: the application reduced.
		Case("LetDouble","μ(f:ℕ→ℕ).λ(n:ℕ).if n=0 then 1 else (λ(x:ℕ).x+x)(f(n sub 1))","λ(n:ℕ). 2^n"),
		Case("LetHalves","μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then 1 else (λ(x:ℝ).x+x/2)(f(n sub 1))","λ(n:ℕ). ((3/2)^n:ℝ)"),
		Case("LetFibonacci","μ(f:ℕ→ℕ).λ(n:ℕ).if n≤1 then n else (λ(x:ℕ).(λ(y:ℕ).x+y)(f(n sub 2)))(f(n sub 1))","λ(n:ℕ). floorN(-1/5·(-1/2·sqrt(5)+1/2)^n·sqrt(5)+1/5·(1/2·sqrt(5)+1/2)^n·sqrt(5))"),
		Case("LetArgument","μ(f:ℕ→ℕ).λ(n:ℕ).if n=0 then 1 else (λ(m:ℕ).2*f(m))(n sub 1)","λ(n:ℕ). 2^n"),
		Case("LetRecursion","μ(f:ℕ→ℕ).λ(n:ℕ).if n=0 then 0 else (λ(g:ℕ→ℕ).g(n sub 1)+1)(f)","λ(n:ℕ). n"),
		Case("LetPair","μ(f:ℕ→ℕ×ℕ).λ(n:ℕ).if n=0 then (0,1) else (λ(p:ℕ×ℕ).(get(p,1),get(p,0)+get(p,1)))(f(n sub 1))","λ(n:ℕ). (floorN(-1/5·(-1/2·sqrt(5)+1/2)^n·sqrt(5)+1/5·(1/2·sqrt(5)+1/2)^n·sqrt(5)),floorN((-1/10·sqrt(5)+1/2)·(-1/2·sqrt(5)+1/2)^n+(1/10·sqrt(5)+1/2)·(1/2·sqrt(5)+1/2)^n))"),
		// The argument is not read below zero, where it is not defined.
		Case("LetUnread","μ(f:ℕ→ℕ).λ(n:ℕ).(λ(m:ℕ).if n=0 then 1 else 2*f(m))(n sub 1)","λ(n:ℕ). undefined(ℕ)"),
		// Functions of several arguments, each bound by a λ: the recursions on
		// the tuples of their arguments, applied to them.
		Case("CurriedCount","μ(f:ℕ→ℕ→ℕ).λ(n:ℕ).λ(a:ℕ).if n=0 then a else f(n sub 1)(a+1)","λ(n:ℕ). λ(a:ℕ). a+n"),
		Case("CurriedDoubling","μ(f:ℕ→ℝ→ℝ).λ(n:ℕ).λ(a:ℝ).if n=0 then a else f(n sub 1)(2*a+1)","λ(n:ℕ). λ(a:ℝ). (a+1)·2^n-1"),
		Case("CurriedSum","μ(f:ℕ→ℕ→ℕ).λ(n:ℕ).λ(a:ℕ).if n=0 then a else f(n sub 1)(a+n)","λ(n:ℕ). λ(a:ℕ). a+floorN(n·(1/2·n+1/2))"),
		Case("CurriedThree","λ(m:ℕ).(μ(f:ℕ→ℝ→ℝ→ℝ).λ(n:ℕ).λ(a:ℝ).λ(b:ℝ).if n=0 then a else f(n sub 1)(b)(a+b))(m)(0)(1)","λ(m:ℕ). -1/5·(-1/2·sqrt(5)+1/2)^m·sqrt(5)+1/5·(1/2·sqrt(5)+1/2)^m·sqrt(5)"),
		Case("CurriedAtPoint","(μ(f:ℕ→ℕ→ℕ).λ(n:ℕ).λ(a:ℕ).if n=0 then a else f(n sub 1)(a+n))(10)(0)","55"),
		// The later functions under a test that reads the arguments before them.
		Case("CurriedBranches","μ(f:ℕ→ℕ→ℕ).λ(n:ℕ).if n=0 then (λ(a:ℕ).a) else (λ(a:ℕ).f(n sub 1)(a+3))","λ(n:ℕ). λ(a:ℕ). a+3·n"),
		Case("CurriedRestricted","(μ(f:ℕ→ℕ→ℕ).λ(n:{n:ℕ | n<9}).λ(a:ℕ).if n=0 then a else f(n sub 1)(a+1))(5)(2)","7"),
		// A call with some of the arguments is a function of the others.
		Case("CurriedPartial","(μ(f:ℕ→ℕ→ℕ→ℕ).λ(n:ℕ).λ(a:ℕ).if n=0 then (λ(b:ℕ).a+b) else f(n sub 1)(a+1))(4)(2)(1)","7"),
		// Calls that keep components of the state: the recursion on the others,
		// with those as parameters.
		Case("KeptSum","μ(f:ℕ×ℕ→ℕ).λ(p:ℕ×ℕ).if get(p,0)=0 then get(p,1) else f((get(p,0) sub 1,get(p,1)))+1","λ(p:ℕ^2). (get(p,0))+(get(p,1))"),
		Case("KeptProduct","μ(f:ℕ×ℝ→ℝ).λ(p:ℕ×ℝ).if get(p,0)=0 then (0:ℝ) else f((get(p,0) sub 1,get(p,1)))+get(p,1)","λ(p:ℕ×ℝ). (get(p,1))·(get(p,0))"),
		Case("KeptPower","μ(f:ℕ×ℝ→ℝ).λ(p:ℕ×ℝ).if get(p,0)=0 then (1:ℝ) else f((get(p,0) sub 1,get(p,1)))*get(p,1)","λ(p:ℕ×ℝ). (get(p,1))^(get(p,0))"),
		Case("KeptFibonacci","μ(f:ℕ×ℝ→ℝ).λ(p:ℕ×ℝ).if get(p,0)≤1 then get(p,1) else f((get(p,0) sub 1,get(p,1)))+f((get(p,0) sub 2,get(p,1)))","λ(p:ℕ×ℝ). ((get(p,1))·(1/10)·sqrt(5)-(get(p,1))·(1/10))·(-1/2·sqrt(5)+1/2)^(get(p,0))·sqrt(5)+((get(p,1))·(1/10)·sqrt(5)+(get(p,1))·(1/10))·(1/2·sqrt(5)+1/2)^(get(p,0))·sqrt(5)",false),
		Case("KeptAddition","μ(f:ℕ→ℕ→ℕ).λ(m:ℕ).λ(n:ℕ).if m=0 then n else f(m sub 1)(n)+1","λ(m:ℕ). λ(n:ℕ). m+n"),
		// The counter is the later argument, or the last of three.
		Case("KeptMultiplication","μ(f:ℕ→ℕ→ℕ).λ(m:ℕ).λ(n:ℕ).if n=0 then 0 else f(m)(n sub 1)+m","λ(m:ℕ). λ(n:ℕ). m·n"),
		Case("KeptPowers","μ(f:ℝ→ℕ→ℝ).λ(x:ℝ).λ(n:ℕ).if n=0 then (1:ℝ) else x*f(x)(n sub 1)","λ(x:ℝ). λ(n:ℕ). x^n"),
		Case("KeptTwo","μ(f:ℝ→ℝ→ℕ→ℝ).λ(x:ℝ).λ(y:ℝ).λ(n:ℕ).if n=0 then y else f(x)(y)(n sub 1)*x","λ(x:ℝ). λ(y:ℝ). λ(n:ℕ). y·x^n"),
		// A function that every call keeps.
		Case("KeptFunction","μ(f:ℕ→(ℕ→ℝ)→ℝ).λ(n:ℕ).λ(g:ℕ→ℝ).if n=0 then (0:ℝ) else f(n sub 1)(g)+g(n)","λ(n:ℕ). λ(g:ℕ→ℝ). ∑(x:ℕ). [x<n]·(g(x+1))"),
		// The counter first where another component changes with it.
		Case("KeptReordered","μ(f:ℕ×ℕ→ℕ).λ(p:ℕ×ℕ).if get(p,1)=0 then get(p,0) else f((get(p,0)+get(p,1),get(p,1) sub 1))","λ(p:ℕ^2). floorN((get(p,1))·(1/2·(get(p,1))+1/2))+(get(p,0))"),
		// Several calls at different accumulators, or calls inside arithmetic: a
		// polynomial in the accumulator, with its coefficients as recursions on
		// the counter.
		// Two choices on one test, whose summands are not regrouped back and
		// forth: the value at zero and the step past it.
		Case("ScatteredZeroTest","μ(f:ℕ→ℝ).λ(n:ℕ).(if n=0 then 1 else 0)+(if n≠0 then f(n sub 1)/2 else 0)","λ(n:ℕ). ((1/2)^n:ℝ)"),
		Case("ScatteredFirstTest","μ(f:ℕ→ℝ).λ(n:ℕ).(if n=0 then 1 else 0)+(if 1≤n then f(n sub 1)/2 else 0)","λ(n:ℕ). ((1/2)^n:ℝ)"),
		// The first values of a recursion of the second order, as masks.
		Case("ScatteredSecondOrder","μ(f:ℕ→ℝ).λ(n:ℕ).(if n=0 then 1 else 0)+(if 2≤n then f(n sub 1)/2+f(n sub 2)/2 else 0)","λ(n:ℕ). (2/3·(-1/2)^n+1/3:ℝ)"),
		Case("ScatteredSecondValue","μ(f:ℕ→ℝ).λ(n:ℕ).(if n≤1 then (n:ℝ) else 0)+(if 2≤n then f(n sub 1)/2+f(n sub 2)/2 else 0)","λ(n:ℕ). (-2/3·(-1/2)^n+2/3:ℝ)"),
		// A factor of the call that vanishes once: the values up to there.
		Case("VanishingFactorMean","μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then 0 else f(n sub 1)*(1-1/(n:ℝ))+1","λ(n:ℕ). ([n≠0]·(1/2·n+1/2):ℝ)"),
		Case("VanishingFactorProduct","μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then 1 else f(n sub 1)*(1-1/(n:ℝ))","λ(n:ℕ). [n=0]"),
		Case("VanishingFactorSecond","μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then 1 else f(n sub 1)*(1-2/(n:ℝ))+1","λ(n:ℕ). ([n=0]+[2≤n]·(1/3·n+1/3):ℝ)"),
		Case("VanishingFactorThird","μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then 1 else f(n sub 1)*(3-(n:ℝ))","λ(n:ℕ). [n≤2]·([n=0]+[n≠0]·2)"),
		Case("VanishingFactorRational","μ(f:ℕ→ℚ).λ(n:ℕ).if n=0 then 1 else f(n sub 1)*(1-1/(n:ℚ))+1","λ(n:ℕ). [n=0]+[n≠0]·(1/2·n+1/2)"),
		Case("AccumulateScaledCall","μ(f:ℕ×ℝ→ℝ).λ(p:ℕ×ℝ).if get(p,0)=0 then get(p,1) else 2*f((get(p,0) sub 1,get(p,1)+1))+1","λ(p:ℕ×ℝ). ((get(p,1))+(get(p,0))+1)·2^(get(p,0))-1"),
		Case("AccumulateTwoCalls","μ(f:ℕ→ℝ→ℝ).λ(n:ℕ).λ(a:ℝ).if n=0 then a else f(n sub 1)(a)+f(n sub 1)(a+1)","λ(n:ℕ). λ(a:ℝ). (a+1/2·n)·2^n"),
		Case("AccumulateNaturalCalls","μ(f:ℕ→ℕ→ℕ).λ(n:ℕ).λ(a:ℕ).if n=0 then a else f(n sub 1)(a)+f(n sub 1)(a+1)","λ(n:ℕ). λ(a:ℕ). divN(2^n·n,2)+a·2^n"),
		Case("AccumulateIntegerCalls","μ(f:ℕ→ℤ→ℤ).λ(n:ℕ).λ(a:ℤ).if n=0 then a else f(n sub 1)(a)-2*f(n sub 1)(a+1)","λ(n:ℕ). λ(a:ℤ). 2·n·(-1)^n+a·(-1)^n",false),
		Case("AccumulateCounted","μ(f:ℕ→ℝ→ℝ).λ(n:ℕ).λ(a:ℝ).if n=0 then a else f(n sub 1)(a+n)+a","λ(n:ℕ). λ(a:ℝ). a·(n+1)+n·(n·(1/3·n+1/2)+1/6)"),
		// The means of the values and the squares of a walk by one either way.
		Case("AccumulateMeanOfCalls","μ(f:ℕ→ℕ→ℝ).λ(n:ℕ).λ(a:ℕ).if n=0 then (a:ℝ) else f(n sub 1)(a)/2+f(n sub 1)(a+1)/2","λ(n:ℕ). λ(a:ℕ). (a+1/2·n:ℝ)"),
		Case("PolynomialSquareWalk","μ(f:ℕ→ℝ→ℝ).λ(n:ℕ).λ(a:ℝ).if n=0 then a^2 else f(n sub 1)(a-1)/2+f(n sub 1)(a+1)/2","λ(n:ℕ). λ(a:ℝ). a^2+n"),
		Case("PolynomialCube","μ(f:ℕ→ℝ→ℝ).λ(n:ℕ).λ(a:ℝ).if n=0 then a^3 else f(n sub 1)(a)/2+f(n sub 1)(a+1)/2","λ(n:ℕ). λ(a:ℝ). a^3+3/2·a^2·n+a·n·(3/4·n+3/4)+n^2·(1/8·n+3/8)"),
		// One that does not depend on its accumulator.
		Case("PolynomialConstant","μ(f:ℕ→ℕ→ℝ).λ(n:ℕ).λ(a:ℕ).if n=0 then 1 else f(n sub 1)(a)/2+f(n sub 1)(a+1)/2","λ(n:ℕ). λ(a:ℕ). (1:ℝ)"),
		// One that each step preserves, wherever the accumulator goes.
		Case("PolynomialPreserved","μ(f:ℕ→ℝ→ℝ).λ(n:ℕ).λ(a:ℝ).if n=0 then a^2 else if a≤0 then f(n sub 1)(-a) else f(n sub 1)(a)/2+f(n sub 1)(-a)/2","λ(n:ℕ). λ(a:ℝ). a^2"),
		// Tuples whose components choose on one test each: the pairs of Fibonacci
		// numbers at n and n+1, a chain on two states and a count up to two.
		Case("TupleChoiceFibonacci","μ(f:ℕ→ℕ×ℕ).λ(n:ℕ).(if n=0 then 0 else get(f(n sub 1),1),if n=0 then 1 else get(f(n sub 1),0)+get(f(n sub 1),1))","λ(n:ℕ). (floorN(-1/5·(-1/2·sqrt(5)+1/2)^n·sqrt(5)+1/5·(1/2·sqrt(5)+1/2)^n·sqrt(5)),floorN((-1/10·sqrt(5)+1/2)·(-1/2·sqrt(5)+1/2)^n+(1/10·sqrt(5)+1/2)·(1/2·sqrt(5)+1/2)^n))"),
		Case("TupleChoiceChain","μ(v:ℕ→ℝ×ℝ).λ(n:ℕ).(if n=0 then 1 else get(v(n sub 1),0)/2+get(v(n sub 1),1)/3,if n=0 then 0 else get(v(n sub 1),0)/2+get(v(n sub 1),1)*2/3)","λ(n:ℕ). ((3/5·(1/6)^n+2/5:ℝ),(-3/5·(1/6)^n+3/5:ℝ))"),
		Case("TupleChoiceMasks","μ(v:ℕ→ℝ×ℝ×ℝ).λ(n:ℕ).([n=0]+[¬(n=0)]·(get(v(n sub 1),0)/2),[¬(n=0)]·(get(v(n sub 1),0)/2+get(v(n sub 1),1)/2),[¬(n=0)]·(get(v(n sub 1),1)/2+get(v(n sub 1),2)))","λ(n:ℕ). (((1/2)^n:ℝ),(n·(1/2)^n:ℝ),((1/2)^n·(-n-1)+1:ℝ))"),
		// Whether a recursion whose values are tuples is there everywhere.
		Case("TupleTotalPair","λ(n:ℕ).defined((μ(f:ℕ→ℕ×ℕ).λ(n:ℕ).if n≤1 then (n,n) else (get(f(n sub 1),0)*get(f(n sub 2),0)+1,get(f(n sub 1),1)))(n))","λ(n:ℕ). true"),
		Case("TupleTotalMixed","λ(n:ℕ).defined((μ(f:ℕ→ℕ×ℝ).λ(n:ℕ).if n=0 then ((1,0):ℕ×ℝ) else ((2*get(f(n sub 1),0),get(f(n sub 1),1)/((n:ℝ)+1)):ℕ×ℝ))(n))","λ(n:ℕ). true"),
		Case("TupleTotalWhole","λ(n:ℕ).defined((μ(f:ℕ→ℕ×ℕ).λ(n:ℕ).if n=0 then (0,1) else f(n sub 1))(n))","λ(n:ℕ). true"),
		// Tuples whose components read each other in one direction only, one after
		// another or in groups.
		// Tuples with a component that calls a function or divides: not
		// everywhere there, as far as their rows tell, they stay.
		Case("TupleUnknownFactor","λ(g:ℕ→ℝ).μ(f:ℕ→ℝ×ℝ).λ(n:ℕ).if n=0 then (1,1) else (get(f(n sub 1),0)*g(n),get(f(n sub 1),1)*2)","λ(g:ℕ→ℝ). λ(n:ℕ). (∏(x<n). g(x+1),(2^n:ℝ))"),
		Case("TupleUnknownSummand","λ(g:ℕ→ℕ).μ(f:ℕ→ℕ×ℕ).λ(n:ℕ).if n=0 then (1,1) else (get(f(n sub 1),0)+g(n),get(f(n sub 1),1)*2)","λ(g:ℕ→ℕ). λ(n:ℕ). (1+(∑(x:ℕ). [x<n]·(g(x+1))),2^n)"),
		Case("TuplePartialFactor","μ(f:ℕ→ℝ×ℝ).λ(n:ℕ).if n=0 then (1,1) else (get(f(n sub 1),0)/(n-3),get(f(n sub 1),1)*2)","λ(n:ℕ). (∏(x<n). ((x-2)⁻¹:ℝ),(2^n:ℝ))"),
		Case("ComponentFibonacci","μ(f:ℕ→ℕ×ℕ).λ(n:ℕ).if n≤1 then (n,n) else (get(f(n sub 1),0)+get(f(n sub 2),0),get(f(n sub 1),1))","λ(n:ℕ). (floorN(-1/5·(-1/2·sqrt(5)+1/2)^n·sqrt(5)+1/5·(1/2·sqrt(5)+1/2)^n·sqrt(5)),([n≠0]:ℕ))"),
		Case("ComponentHalves","μ(f:ℕ→ℝ×ℝ).λ(n:ℕ).if n=0 then (1,0) else (get(f(n sub 1),0)/2,get(f(n sub 1),0)*n+get(f(n sub 1),1))","λ(n:ℕ). (((1/2)^n:ℝ),((-2·n-4)·(1/2)^n+4:ℝ))"),
		Case("ComponentMixed","μ(f:ℕ→ℕ×ℝ).λ(n:ℕ).if n=0 then ((1,0):ℕ×ℝ) else ((2*get(f(n sub 1),0),get(f(n sub 1),1)+get(f(n sub 1),0)):ℕ×ℝ)","λ(n:ℕ). ((2^n,(2^n-1:ℝ)):ℕ×ℝ)"),
		Case("ComponentToggle","μ(f:ℕ→ℕ×𝔹).λ(n:ℕ).if n=0 then ((0,true):ℕ×𝔹) else ((get(f(n sub 1),0)+n,¬get(f(n sub 1),1)):ℕ×𝔹)","λ(n:ℕ). ((floorN(n·(1/2·n+1/2)),n=0∨denominator(1/2·n)=1):ℕ×𝔹)"),
		Case("ComponentGroups","μ(f:ℕ→ℝ×ℝ×ℝ).λ(n:ℕ).if n=0 then (1,0,0) else (get(f(n sub 1),0)/2+get(f(n sub 1),1)/2,get(f(n sub 1),0)/2+get(f(n sub 1),1)/2,get(f(n sub 1),2)+get(f(n sub 1),0)*n)","λ(n:ℕ). ([n=0]·(1/2)+1/2,[n=0]·(-1/2)+1/2,([n≠0]·(1/4·(n^2+n)+1/2):ℝ))"),
		// Factors that read the argument less one, which is where it is not zero.
		Case("PredecessorProduct","μ(g:ℕ→ℝ).λ(n:ℕ).if n=0 then 1 else g(n sub 1)*((n sub 1:ℝ)+1)","λ(n:ℕ). tgamma(n+1)"),
		Case("PredecessorNatural","μ(g:ℕ→ℕ).λ(n:ℕ).if n=0 then 1 else g(n sub 1)*((n sub 1)+1)","λ(n:ℕ). floorN(tgamma(n+1))"),
		Case("PredecessorOdd","μ(g:ℕ→ℝ).λ(n:ℕ).if n=0 then 1 else g(n sub 1)*(2*(n sub 1:ℝ)+1)","λ(n:ℕ). tgamma(1/2)⁻¹·2^n·tgamma(n+1/2)"),
		Case("PredecessorPair","μ(f:ℕ→ℕ×ℕ).λ(n:ℕ).if n=0 then (0,1) else (get(f(n sub 1),0)+1,get(f(n sub 1),1)*(get(f(n sub 1),0)+1))","λ(n:ℕ). (n,floorN(tgamma(n+1)))"),
		// One that tests its own values.
		Case("ValueTestFlag","λ(n:ℕ).defined((μ(f:ℕ→𝔹×ℕ).λ(n:ℕ).if n=0 then ((true,0):𝔹×ℕ) else if get(f(n sub 1),0) then ((false,get(f(n sub 1),1)+1):𝔹×ℕ) else ((true,get(f(n sub 1),1)*2):𝔹×ℕ))(n))","λ(n:ℕ). true"),
		Case("ValueTestNumber","λ(n:ℕ).defined((μ(f:ℕ→ℕ).λ(n:ℕ).if n=0 then 7 else if f(n sub 1)≤5 then f(n sub 1)*3+1 else f(n sub 1)+2)(n))","λ(n:ℕ). true"),
		// Rows that read the recursion through sums and products of tuples and
		// matrices.
		Case("TensorShift","μ(f:ℕ→ℕ×ℕ).λ(n:ℕ).if n=0 then (0,1) else f(n sub 1)+(n,1)","λ(n:ℕ). (floorN(n·(1/2·n+1/2)),n+1)"),
		Case("TensorDouble","μ(f:ℕ→ℕ×ℕ).λ(n:ℕ).if n=0 then (0,1) else f(n sub 1)+f(n sub 1)","λ(n:ℕ). (0,2^n)"),
		Case("TensorMatrix","μ(f:ℕ→ℕ×ℕ).λ(n:ℕ).if n=0 then (0,1) else ((0,1),(1,1))@f(n sub 1)","λ(n:ℕ). (floorN(-1/5·(-1/2·sqrt(5)+1/2)^n·sqrt(5)+1/5·(1/2·sqrt(5)+1/2)^n·sqrt(5)),floorN((-1/10·sqrt(5)+1/2)·(-1/2·sqrt(5)+1/2)^n+(1/10·sqrt(5)+1/2)·(1/2·sqrt(5)+1/2)^n))"),
		Case("TensorDot","μ(f:ℕ→ℕ×ℕ).λ(n:ℕ).if n=0 then (0,1) else (get(f(n sub 1),1),dot(f(n sub 1),(1,1)))","λ(n:ℕ). (floorN(-1/5·(-1/2·sqrt(5)+1/2)^n·sqrt(5)+1/5·(1/2·sqrt(5)+1/2)^n·sqrt(5)),floorN((-1/10·sqrt(5)+1/2)·(-1/2·sqrt(5)+1/2)^n+(1/10·sqrt(5)+1/2)·(1/2·sqrt(5)+1/2)^n))"),
		Case("TensorChain","μ(f:ℕ→ℝ^2).λ(n:ℕ).if n=0 then ((1,0):ℝ^2) else (((1/2,1/3),(1/2,2/3)):(ℝ^2)^2)@f(n sub 1)","λ(n:ℕ). ((3/5·(1/6)^n+2/5:ℝ),(-3/5·(1/6)^n+3/5:ℝ))"),
		// Rows of Pascal's triangle, with a factor for each of the two calls.
		Case("PascalTriangle","μ(f:ℕ→ℕ→ℕ).λ(n:ℕ).λ(k:ℕ).if k=0 then 1 else if n=0 then 0 else f(n sub 1)(k sub 1)+f(n sub 1)(k)","λ(n:ℕ). λ(k:ℕ). choose(n,k)"),
		Case("PascalPairs","μ(f:ℕ×ℕ→ℕ).λ(p:ℕ×ℕ).if get(p,1)=0 then 1 else if get(p,0)=0 then 0 else f((get(p,0) sub 1,get(p,1) sub 1))+f((get(p,0) sub 1,get(p,1)))","λ(p:ℕ^2). choose(get(p,0),get(p,1))"),
		Case("PascalTurned","μ(f:ℕ→ℕ→ℕ).λ(k:ℕ).λ(n:ℕ).if k=0 then 1 else if n=0 then 0 else f(k sub 1)(n sub 1)+f(k)(n sub 1)","λ(k:ℕ). λ(n:ℕ). choose(n,k)"),
		Case("PascalHalves","μ(f:ℕ→ℕ→ℝ).λ(n:ℕ).λ(k:ℕ).if n=0 then (if k=0 then 1 else 0) else if k=0 then f(n sub 1)(0)/2 else f(n sub 1)(k sub 1)/2+f(n sub 1)(k)/2","λ(n:ℕ). λ(k:ℕ). (choose(n,k)·(1/2)^n:ℝ)"),
		Case("PascalThirds","μ(f:ℕ→ℕ→ℝ).λ(n:ℕ).λ(k:ℕ).if n=0 then (if k=0 then 1 else 0) else if k=0 then (2/3)*f(n sub 1)(0) else (1/3)*f(n sub 1)(k sub 1)+(2/3)*f(n sub 1)(k)","λ(n:ℕ). λ(k:ℕ). (choose(n,k)·((1/2)^k·(2/3)^n):ℝ)",false),
		Case("PascalSigned","μ(f:ℕ→ℕ→ℤ).λ(n:ℕ).λ(k:ℕ).if n=0 then (if k=0 then 1 else 0) else if k=0 then f(n sub 1)(0) else f(n sub 1)(k)-f(n sub 1)(k sub 1)","λ(n:ℕ). λ(k:ℕ). choose(n,k)·(-1)^k"),
		Case("PascalStart","μ(f:ℕ→ℕ→ℕ).λ(n:ℕ).λ(k:ℕ).if n=0 then (if k=0 then 5 else 0) else (if k=0 then 0 else f(n sub 1)(k sub 1))+2*f(n sub 1)(k)","λ(n:ℕ). λ(k:ℕ). [k≤n]·(5·choose(n,k)·2^(n sub k))"),
		Case("PascalParameter","λ(p:ℝ).μ(f:ℕ→ℕ→ℝ).λ(n:ℕ).λ(k:ℕ).if n=0 then (if k=0 then 1 else 0) else if k=0 then (1-p)*f(n sub 1)(0) else p*f(n sub 1)(k sub 1)+(1-p)*f(n sub 1)(k)","λ(p:ℝ). λ(n:ℕ). λ(k:ℕ). [k≤n]·(choose(n,k)·p^k·(-p+1)^(n sub k))"),
		// Two counters that fall together, for any difference of these.
		Case("DiagonalMinimum","μ(g:ℕ→ℕ→ℕ).λ(n:ℕ).λ(k:ℕ).if n=0∨k=0 then 0 else g(n sub 1)(k sub 1)+1","λ(n:ℕ). λ(k:ℕ). floorN(min(k,n))"),
		Case("DiagonalDifference","μ(g:ℕ→ℕ→ℕ).λ(n:ℕ).λ(k:ℕ).if k=0 then n else if n=0 then 0 else g(n sub 1)(k sub 1)","λ(n:ℕ). λ(k:ℕ). [k<n]·(n sub k)"),
		Case("DiagonalEqual","μ(g:ℕ→ℕ→ℕ).λ(n:ℕ).λ(k:ℕ).if n=0 then (if k=0 then 1 else 0) else if k=0 then 0 else g(n sub 1)(k sub 1)","λ(n:ℕ). λ(k:ℕ). ([k=n]:ℕ)"),
		Case("DiagonalEqualTest","μ(g:ℕ→ℕ→Bool).λ(n:ℕ).λ(k:ℕ).if n=0 then k=0 else if k=0 then false else g(n sub 1)(k sub 1)","λ(n:ℕ). λ(k:ℕ). k=n"),
		Case("DiagonalDistance","μ(g:ℕ×ℕ→ℕ).λ(p:ℕ×ℕ).if get(p,0)=0∨get(p,1)=0 then get(p,0)+get(p,1) else g((get(p,0) sub 1,get(p,1) sub 1))","λ(p:ℕ^2). [(get(p,0))≤(get(p,1))]·((get(p,1)) sub (get(p,0)))+[(get(p,1))<(get(p,0))]·((get(p,0)) sub (get(p,1)))"),
		Case("DiagonalOffsets","μ(g:ℕ→ℕ→ℕ).λ(n:ℕ).λ(k:ℕ).if n=0 then k else if k=0 then n else g(n sub 1)(k sub 1)+2","λ(n:ℕ). λ(k:ℕ). [n≤k]·((k sub n)+2·n)+[k<n]·((n sub k)+2·k)"),
		Case("DiagonalParameter","λ(p:ℝ).μ(g:ℕ→ℕ→ℝ).λ(n:ℕ).λ(k:ℕ).if n=0 then (if k=0 then 1 else 0) else if k=0 then 1-p else p*g(n sub 1)(k sub 1)","λ(p:ℝ). λ(n:ℕ). λ(k:ℕ). [k=n]·p^n+[k<n]·((-p+1)·p^k)"),
		// Outer values that may be missing: those of unknown functions, quotients
		// and differences.
		Case("GivenConstant","λ(a:ℕ→ℕ).μ(g:ℕ→ℕ).λ(n:ℕ).if n=0 then a(0) else g(n sub 1)","λ(a:ℕ→ℕ). λ(n:ℕ). a(0)"),
		Case("GivenStart","λ(b:ℕ→ℝ).λ(k:ℕ).μ(g:ℕ→ℝ).λ(n:ℕ).if n=0 then b(k) else 2*g(n sub 1)","λ(b:ℕ→ℝ). λ(k:ℕ). λ(n:ℕ). b(k)·2^n"),
		Case("GivenStep","λ(b:ℕ→ℝ).λ(k:ℕ).μ(g:ℕ→ℝ).λ(n:ℕ).if n=0 then b(k) else 2*g(n sub 1)+b(k)","λ(b:ℕ→ℝ). λ(k:ℕ). λ(n:ℕ). 2·b(k)·2^n-b(k)"),
		Case("GivenQuotient","λ(x:ℝ).μ(g:ℕ→ℝ).λ(n:ℕ).if n=0 then 1/x else g(n sub 1)/2","λ(x:ℝ). λ(n:ℕ). x⁻¹·(1/2)^n"),
		Case("GivenRatio","λ(x:ℝ).μ(g:ℕ→ℝ).λ(n:ℕ).if n=0 then 1 else g(n sub 1)/x","λ(x:ℝ). λ(n:{n:ℕ | n=0∨x≠0}). [n≠0]·(x⁻¹)^n+[n=0]"),
		Case("GivenDifference","λ(p:ℝ).λ(m:ℕ).λ(k:ℕ).μ(g:ℕ→ℝ).λ(n:ℕ).if n=0 then (k sub m:ℝ) else p*g(n sub 1)","λ(p:ℝ). λ(m:ℕ). λ(k:ℕ). λ(n:{n:ℕ | m≤k}). (k-m)·p^n"),
		Case("GivenKept","λ(v:ℕ→ℝ).μ(g:ℕ→ℕ→ℝ).λ(n:ℕ).λ(a:ℕ).if n=0 then v(a) else 2*g(n sub 1)(a)","λ(v:ℕ→ℝ). λ(n:ℕ). λ(a:ℕ). v(a)·2^n"),
		// Affine steps with a parameter as their factor.
		Case("AffineComplement","λ(p:ℝ).μ(g:ℕ→ℝ).λ(n:ℕ).if n=0 then 0 else p*g(n sub 1)+(1-p)","λ(p:ℝ). λ(n:ℕ). -p^n+1"),
		Case("AffineGeometric","λ(q:ℝ).μ(g:ℕ→ℝ).λ(n:ℕ).if n=0 then 0 else q*g(n sub 1)+1","λ(q:ℝ). λ(n:ℕ). [q≠1]·((q^n-1)·(q-1)⁻¹)+[q=1]·n"),
		Case("AffineForcing","λ(p:ℝ).μ(g:ℕ→ℝ).λ(n:ℕ).if n=0 then 1 else (1-p)*g(n sub 1)+p*2^n","λ(p:ℝ). λ(n:ℕ). p·([p≠-1]·((-2·2^n+2·(-p+1)^n)·(-p-1)⁻¹)+[p=-1]·(2^n·n))+(-p+1)^n"),
		Case("AffineIndexed","λ(p:ℝ).μ(g:ℕ→ℝ).λ(n:ℕ).if n=0 then 0 else p*g(n sub 1)+n","λ(p:ℝ). λ(n:ℕ). [p≠1]·((p·p^n-(p-1)·n-p)·((p-1)^2)⁻¹)+[p=1]·(n·(1/2·n+1/2))"),
		Case("AffineUnknown","λ(a:ℝ).λ(v:ℕ→ℝ).μ(g:ℕ→ℝ).λ(n:ℕ).if n=0 then 0 else a*g(n sub 1)+v(n)","λ(a:ℝ). λ(v:ℕ→ℝ). λ(n:ℕ). ∑(x:ℕ). [x<n]·(v(n sub x)·a^x)"),
		// Guessed values, proved by induction on a measure that the calls lower.
		Case("VerifiedMcCarthy","μ(f:ℕ→ℕ).λ(n:ℕ).if 100<n then n sub 10 else f(f(n+11))","λ(n:ℕ). [n≤100]·91+[101≤n]·(n sub 10)"),
		Case("VerifiedNestedZero","μ(f:ℕ→ℕ).λ(n:ℕ).if n=0 then 0 else f(f(n sub 1))","λ(n:ℕ). 0"),
		Case("VerifiedNestedIdentity","μ(f:ℕ→ℕ).λ(n:ℕ).if n=0 then 0 else f(f(n sub 1))+1","λ(n:ℕ). n"),
		Case("VerifiedMaximum","μ(f:ℕ→ℕ).λ(n:ℕ).if n=0 then 0 else floorN(max(f(n sub 1),n))","λ(n:ℕ). n"),
		Case("VerifiedMinimum","μ(f:ℕ→ℕ).λ(n:ℕ).if n=0 then 0 else floorN(min(f(n sub 1)+1,5))","λ(n:ℕ). floorN(min(n,5))"),
		Case("VerifiedDecay","μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then 10 else max(f(n sub 1)-1,0)","λ(n:ℕ). ([n≤9]·(-n+10):ℝ)"),
		Case("VerifiedReciprocal","μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then 1 else f(n sub 1)/(1+f(n sub 1))","λ(n:ℕ). ((n+1)⁻¹:ℝ)"),
		Case("VerifiedRoot","μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then 0 else sqrt(f(n sub 1)^2+1)","λ(n:ℕ). sqrt(n)"),
		Case("VerifiedLogarithm","μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then 0 else log(exp(f(n sub 1))+1)","λ(n:ℕ). log(n+1)"),
		// Recursions that step past their only base are missing there.
		Case("CompletedConstant","μ(f:ℕ→ℕ).λ(n:ℕ).if n=5 then 7 else f(n+1)","λ(n:{n:ℕ | n≤5}). 7"),
		Case("CompletedPast","(μ(f:ℕ→ℕ).λ(n:ℕ).if n=5 then 7 else f(n+1))(6)","undefined(ℕ)"),
		Case("CompletedSum","μ(f:ℕ→ℕ).λ(n:ℕ).if n=5 then 7 else f(n+1)+n","λ(n:{n:ℕ | n≤5}). floorN([5≤n]·7+[n≤4]·(1/2·n-1/2·n^2+17))"),
		Case("CompletedEven","μ(f:ℕ→ℕ).λ(n:ℕ).if n=0 then 3 else f(n sub 2)+2","λ(n:{n:ℕ | n=2·divN(n,2)}). 2·divN(n,2)+3"),
		Case("CompletedOdd","μ(f:ℕ→ℕ).λ(n:ℕ).if n=1 then 4 else f(n sub 2)+2","λ(n:{n:ℕ | n=2·divN(n,2)+1}). 2·divN(n,2)+4"),
		Case("CompletedInteger","μ(f:ℤ→ℤ).λ(n:ℤ).if n=5 then 7 else f(n+1)","λ(n:{n:ℤ | n≤5}). (7:ℤ)"),
		Case("CompletedDescending","μ(f:ℤ→ℤ).λ(n:ℤ).if n=0 then 7 else f(n-1)+n","λ(n:{n:ℤ | 0≤n}). [n≤0]·7+[1≤n]·(floor(floorN(n)·(1/2·floorN(n)+1/2))+7)"),
		Case("CompletedAffine","μ(f:ℤ→ℝ).λ(n:ℤ).if n=0 then 1 else 2*f(n-1)","λ(n:{n:ℤ | 0≤n}). [n≤0]+[1≤n]·2^floorN(n)"),
		// Values below the argument read through any operation.
		Case("PriorCatalan","(μ(f:ℕ→ℕ).λ(n:ℕ).if n=0 then 1 else ∑(k:ℕ).[k<n]*(f(k)*f(n sub 1 sub k)))(5)","42"),
		Case("PriorSquares","(μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then 1 else ∑(k:ℕ).[k<n]*f(k)^2)(5)","1806"),
		Case("PriorBell","(μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then 1 else ∑(k:ℕ).[k<n]*(choose(n sub 1,k)*f(k)))(5)","52"),
		Case("PriorQuotient","(μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then 1 else ∑(k:ℕ).if k<n then f(k)/(n+k) else 0)(3)","3/4"),
		Case("PriorBetween","(μ(f:ℕ→ℝ).λ(n:ℕ).if n≤1 then 1 else ∑(k:ℕ).[1≤k∧k<n]*(f(k)*f(n sub k)))(6)","42"),
		Case("PriorWeighted","(μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then 1 else ∑(k:ℕ).[k<n]*f(n sub 1 sub k)*(1/2)^k)(4)","27/8"),
		Case("PriorIntegral","(μ(f:ℕ→ℝ→ℝ).λ(n:ℕ).λ(x:ℝ).if n=0 then 1 else ∫dt [0≤t≤x]*f(n sub 1)(t)*λ[t])(3)","λ(x:ℝ). [0≤x]·(1/6·x^3)"),
		Case("PriorMean","μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then 0 else ∑(k:ℕ).[k<n]*(f(n sub 1)*(1/n)+k*(1/n))","λ(n:ℕ). (n·(1/4·n-1/4):ℝ)"),
		Case("PriorFirst","μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then 1 else ∑(k:ℕ).[k<n]*[k=0]*f(k)","λ(n:ℕ). (1:ℝ)"),
		// Recursions whose value is a factor times the one before.
		Case("ProductShifted","λ(t:ℝ).μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then 1 else f(n sub 1)*(t+n)","λ(t:ℝ). λ(n:ℕ). ∏(x<n). t+x+1"),
		Case("ProductRatio","λ(t:ℝ).μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then 1 else f(n sub 1)*(t+n-1)/n","λ(t:ℝ). λ(n:ℕ). ∏(x<n). (t+x)·(x+1)⁻¹"),
		Case("ProductSquares","μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then 1 else f(n sub 1)*(n^2+1)","λ(n:ℕ). ∏(x<n). ((x+1)^2+1:ℝ)"),
		Case("ProductBase","μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then 2 else f(n sub 1)*sin(n)","λ(n:ℕ). 2·(∏(x<n). sin(x+1))"),
		Case("ProductPowers","μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then 1 else f(n sub 1)*(1+2^n)","λ(n:ℕ). ∏(x<n). (2^(x+1)+1:ℝ)"),
		Case("ProductPartial","λ(t:ℝ).μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then 1 else f(n sub 1)/(t+n)","λ(t:ℝ). λ(n:ℕ). ∏(x<n). (t+x+1)⁻¹"),
		Case("ProductCalls","λ(g:ℕ→ℝ).μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then 1 else f(n sub 1)*g(n)","λ(g:ℕ→ℝ). λ(n:ℕ). ∏(x<n). g(x+1)"),
		Case("ProductNatural","λ(g:ℕ→ℕ).μ(f:ℕ→ℕ).λ(n:ℕ).if n=0 then 3 else f(n sub 1)*g(n)","λ(g:ℕ→ℕ). λ(n:ℕ). 3·(∏(x<n). g(x+1))"),
		Case("ProductInteger","λ(g:ℕ→ℤ).μ(f:ℕ→ℤ).λ(n:ℕ).if n=0 then 3 else f(n sub 1)*g(n)","λ(g:ℕ→ℤ). λ(n:ℕ). 3·(∏(x<n). g(x+1))"),
		Case("ProductRational","λ(g:ℕ→ℚ).μ(f:ℕ→ℚ).λ(n:ℕ).if n=0 then 3 else f(n sub 1)*g(n)","λ(g:ℕ→ℚ). λ(n:ℕ). 3·(∏(x<n). g(x+1))"),
		Case("ProductComplex","λ(g:ℕ→ℂ).λ(c:ℂ).μ(f:ℕ→ℂ).λ(n:ℕ).if n=0 then c else g(n sub 1)*f(n sub 1)","λ(g:ℕ→ℂ). λ(c:ℂ). λ(n:ℕ). c·(∏(x<n). g(x))"),
		Case("ProductLater","λ(g:ℕ→ℝ).μ(f:ℕ→ℝ).λ(n:ℕ).if n<2 then 1 else f(n sub 1)*g(n)","λ(g:ℕ→ℝ). λ(n:ℕ). [n≠0]·(∏(x<n sub 1). g(x+2))+[n=0]"),
		Case("ProductAtThree","λ(g:ℕ→ℝ).(μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then 1 else f(n sub 1)*g(n))(3)","λ(g:ℕ→ℝ). g(1)·g(2)·g(3)"),
		Case("ProductAffineKept","λ(g:ℕ→ℝ).μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then 1 else f(n sub 1)*g(n)+1","λ(g:ℕ→ℝ). μ(f:ℕ→ℝ). λ(n:ℕ). [n≠0]·(f(n sub 1)·g(n)+1)+[n=0]"),
		// Orders of a natural and a quotient, by the dividend.
		Case("SkippedForced","μ(f:ℕ→ℝ).λ(n:ℕ).if n<2 then 1 else 2*f(n sub 2)+n","λ(n:ℕ). (-n+2^divN(n,2)·(n-2·divN(n,2)+5)-4:ℝ)"),
		// Powers of -1 by the parity of the exponent.
		Case("SkippedSigns","μ(f:ℕ→ℤ).λ(n:ℕ).if n<4 then 1 else f(n sub 4)+(-1)^n","λ(n:ℕ). divN(n,4)·(-1)^n+1"),
		// The scalars in the rows of recursions that stay.
		Case("UnsolvedRowsTest","μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then 1 else f(n sub 1)^2+n+n","μ(f:ℕ→ℝ). λ(n:ℕ). [n≠0]·(f(n sub 1)^2+2·n)+[n=0]"),
		Case("UnsolvedRowsTwo","μ(f:ℕ→ℕ).λ(n:ℕ).if n<2 then 1 else f(n sub 1)*f(n sub 2)+1","μ(f:ℕ→ℕ). λ(n:ℕ). [n≤1]+[2≤n]·(f(n sub 1)·f(n sub 2)+1)"),
		Case("UnsolvedRowsParameter","λ(p:ℝ).μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then 1 else f(n sub 1)^2*(p+p-p)+1","λ(p:ℝ). μ(f:ℕ→ℝ). λ(n:ℕ). [n≠0]·(p·f(n sub 1)^2+1)+[n=0]"),
		Case("UnsolvedRowsRepeated","μ(f:ℕ→ℕ).λ(n:ℕ).if n=0∨n=0 then 1 else f(n sub 1)^2+1","μ(f:ℕ→ℕ). λ(n:ℕ). [n=0]+[n≠0]·(f(n sub 1)^2+1)"),
		Case("UnsolvedRowsProduct","λ(n:ℕ).∏(x<n).(x+x+1:ℝ)","λ(n:ℕ). ∏(x<n). (2·x+1:ℝ)"),
		// A component that the state does not have.
		Case("OutOfRangeComponent","μ(f:ℕ×ℕ→ℕ).λ(p:ℕ×ℕ).if get(p,2)=0 then get(p,1) else f((get(p,0) sub 1,get(p,1)))","μ(f:ℕ^2→ℕ). λ(p:ℕ^2). [(get(p,2))=0]·(get(p,1))+[(get(p,2))≠0]·f((get(p,0)) sub 1,get(p,1))"),
		Case("OutOfRangeComponentAt","(μ(f:ℕ×ℕ→ℕ).λ(p:ℕ×ℕ).if get(p,0)=0 then get(p,1) else get(p,9)*f((get(p,0) sub 1,get(p,1))))((3,4))","undefined(ℕ)"),
		// The domain of a finite product.
		Case("DomainOfProduct","domain(λ(n:ℕ).∏(k<n).((k^2+1:ℝ)))","{n:ℕ | true}"),
		Case("DomainOfProductMissing","domain(μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then 1 else f(n sub 1)*(n^2-4)⁻¹)","{n:ℕ | n≤1}"),
		// Recursions whose rows return a value or call them at another argument.
		Case("ReturnedHalving","λ(g:ℕ→ℕ).μ(f:ℕ→ℕ).λ(n:ℕ).if n≤1 then g(n) else f(divN(n,2))","λ(g:ℕ→ℕ). λ(n:ℕ). g(divN(n,2^logN(2,n)))"),
		Case("ReturnedCountdown","λ(d:ℕ→ℕ).μ(f:ℕ→ℕ).λ(n:ℕ).if n=0 then d(n) else f(n sub 1)","λ(d:ℕ→ℕ). λ(n:ℕ). d(0)"),
		Case("ReturnedUp","λ(d:ℕ→ℕ).λ(m:ℕ).μ(f:ℕ→ℕ).λ(n:ℕ).if m≤n then d(n) else f(n+1)","λ(d:ℕ→ℕ). λ(m:ℕ). λ(n:ℕ). [m≤n]·d(n)+[n<m]·d(m)"),
		Case("ReturnedInteger","λ(d:ℤ→ℤ).μ(f:ℤ→ℤ).λ(n:ℤ).if n≤0 then d(n) else f(n-1)","λ(d:ℤ→ℤ). λ(n:ℤ). [n≤0]·d(n)+[1≤n]·d(0)"),
		Case("ReturnedReciprocal","λ(d:ℝ→ℝ).μ(f:ℝ→ℝ).λ(x:ℝ).if x≤1 then d(x) else f(1/x)","λ(d:ℝ→ℝ). λ(x:ℝ). d([1<x]·x⁻¹+[x≤1]·x)"),
		Case("ReturnedThree","μ(f:ℕ→ℕ).λ(n:ℕ).if n≤1 then n+7 else if n≤5 then f(1) else f(n sub 2)","λ(n:ℕ). ([n=0]·7+[n≠0]·8:ℕ)"),
		Case("ReturnedBoolean","λ(p:ℕ→𝔹).μ(f:ℕ→𝔹).λ(n:ℕ).if n≤1 then p(n) else f(divN(n,2))","λ(p:ℕ→𝔹). λ(n:ℕ). p(divN(n,2^logN(2,n)))"),
		Case("ReturnedPair","λ(d:ℕ→ℕ×ℝ).μ(f:ℕ→ℕ×ℝ).λ(n:ℕ).if n≤1 then d(n) else f(divN(n,2))","λ(d:ℕ→ℕ×ℝ). λ(n:ℕ). d(divN(n,2^logN(2,n)))"),
		Case("ReturnedKept","λ(g:ℕ→ℕ).μ(f:ℕ→ℕ).λ(n:ℕ).if n≤1 then g(n) else if n=2*divN(n,2) then f(divN(n,2)) else f(3*n+1)","λ(g:ℕ→ℕ). μ(f:ℕ→ℕ). λ(n:ℕ). [n≤1]·g(n)+[1<n]·([n=2·divN(n,2)]·f(divN(n,2))+[n≠2·divN(n,2)]·f(3·n+1))"),
		// Recursions that call themselves at an argument moved by a number.
		Case("SteppedReal","μ(f:ℝ→ℝ).λ(x:ℝ).if x≤1 then x else 2*f(x-1)","λ(x:ℝ). (x-floorN(ceil(x)-1))·2^floorN(ceil(x)-1)"),
		Case("SteppedHalf","μ(f:ℝ→ℝ).λ(x:ℝ).if x<0 then x else f(x-1/2)+x","λ(x:ℝ). x+x·floorN(2·x+1)-1/4·floorN(2·x+1)-1/4·floorN(2·x+1)^2"),
		Case("SteppedUp","μ(f:ℝ→ℝ).λ(x:ℝ).if 3≤x then x else f(x+1/3)","λ(x:ℝ). x+1/3·floorN(ceil(-3·x)+9)"),
		Case("SteppedCount","μ(f:ℝ→ℕ).λ(x:ℝ).if x≤1 then 0 else f(x-1)+1","λ(x:ℝ). floorN(ceil(x)-1)"),
		Case("SteppedGiven","λ(g:ℝ→ℝ).μ(f:ℝ→ℝ).λ(x:ℝ).if x≤1 then g(x) else f(x-1)","λ(g:ℝ→ℝ). λ(x:ℝ). g(x-floorN(ceil(x)-1))"),
		Case("SteppedReciprocal","μ(f:ℝ→ℝ).λ(x:ℝ).if x≤1 then x⁻¹ else f(x-1)","λ(x:{x:ℝ | x≠floorN(ceil(x)-1)}). (x-floorN(ceil(x)-1))⁻¹"),
		Case("SteppedBound","λ(c:ℝ).μ(f:ℝ→ℝ).λ(x:ℝ).if x≤c then 1 else 2*f(x-1/3)","λ(c:ℝ). λ(x:ℝ). (2^floorN(ceil(-3·c+3·x)):ℝ)"),
		Case("SteppedPair","μ(f:ℝ→ℝ×ℝ).λ(x:ℝ).if x≤0 then (x,1) else (get(f(x-1),0)+1,2*get(f(x-1),1))","λ(x:ℝ). (x,(2^floorN(ceil(x)):ℝ))"),
		Case("SteppedProduct","μ(f:ℝ→ℝ).λ(x:ℝ).if x≤1 then 1 else f(x-1)*x","λ(x:ℝ). ∏(x1<floorN(ceil(x)-1)). x+1+x1-floorN(ceil(x)-1)"),
		Case("SteppedAt","(μ(f:ℝ→ℝ).λ(x:ℝ).if x≤1 then x else 2*f(x-1))(7/2)","4"),
		Case("SteppedTest","μ(f:ℝ→𝔹).λ(x:ℝ).if x≤0 then x=0 else f(x-1)","λ(x:ℝ). x=floorN(ceil(x))"),
		Case("SteppedRational","μ(f:ℚ→ℚ).λ(x:ℚ).if x≤1 then x else f(x-1)","λ(x:ℚ). x-floorN(ceil(x)-1)"),
		Case("SteppedRationalBelow","μ(f:ℚ→ℚ).λ(x:ℚ).if x<1 then x else 3*f(x-2)","λ(x:ℚ). 3^floorN(1/2·x+1/2)·(x-2·floorN(1/2·x+1/2))"),
		Case("SteppedNatural","μ(f:ℕ→ℕ).λ(n:ℕ).if 100<n then n else f(n+7)","λ(n:ℕ). n+[n≤100]·(7·divN(107 sub n,7))"),
		Case("SteppedNaturalCount","μ(f:ℕ→ℕ).λ(n:ℕ).if 10≤n then 0 else f(n+2)+1","λ(n:ℕ). [n≤9]·divN(11 sub n,2)"),
		Case("SteppedModulus","λ(m:ℕ).μ(f:ℕ→ℕ).λ(n:ℕ).if n<m then n else f(n sub m)","λ(m:ℕ). λ(n:{n:ℕ | m≠0}). n sub m·divN(n,m)"),
		Case("SteppedQuotient","λ(m:ℕ).μ(f:ℕ→ℕ).λ(n:ℕ).if n<m then 0 else f(n sub m)+1","λ(m:ℕ). λ(n:{n:ℕ | m≠0}). divN(n,m)"),
		Case("SteppedDown","λ(d:ℕ→ℕ).λ(m:ℕ).μ(f:ℕ→ℕ).λ(n:ℕ).if n≤m then d(n) else f(n sub 1)","λ(d:ℕ→ℕ). λ(m:ℕ). λ(n:ℕ). [n≤m]·d(n)+[m<n]·d(m)"),
		Case("SteppedDownPower","λ(m:ℕ).μ(f:ℕ→ℕ).λ(n:ℕ).if n≤m then n else 2*f(n sub 1)","λ(m:ℕ). λ(n:ℕ). [n≤m]·n+[m<n]·(m·2^(n sub m))"),
		Case("SteppedDownSum","λ(m:ℕ).λ(x:ℕ→ℝ).μ(f:ℕ→ℝ).λ(n:ℕ).if n≤m then x(n) else f(n sub 1)+x(n)","λ(m:ℕ). λ(x:ℕ→ℝ). λ(n:ℕ). x(n)+[m<n]·(∑(x1:ℕ). [x1<n sub m]·(x(m+x1)))"),
		Case("SteppedStride","λ(d:ℕ→ℕ).μ(f:ℕ→ℕ).λ(n:ℕ).if n<3 then d(n) else f(n sub 3)+1","λ(d:ℕ→ℕ). λ(n:ℕ). d(n sub 3·divN(n,3))+divN(n,3)"),
		Case("SteppedKept","μ(f:ℝ→ℝ).λ(x:ℝ).if x≤1 then x else f(x-1)+f(x-2)","μ(f:ℝ→ℝ). λ(x:ℝ). [1<x]·(f(x-1)+f(x-2))+[x≤1]·x"),
		// Recursions with an affine step and a parameter beside the call.
		Case("ParameterBeside","λ(y:ℝ).μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then 0 else 2*f(n sub 1)+(y+n)","λ(y:ℝ). λ(n:ℕ). (y+2)·2^n-y-n-2"),
		Case("ParameterBesideSquare","λ(y:ℝ).μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then y else 3*f(n sub 1)+(y+n)^2","λ(y:ℝ). λ(n:ℕ). -1/2·y^2+(-y-3/2)·n+(1/2·y^2+y·(5/2)+3/2)·3^n-y·(3/2)-1/2·n^2-3/2"),
		// Finite products whose factors are sums of multiples of the value before.
		Case("ProductOfSums","λ(h:ℕ→ℝ).μ(p:ℕ→ℝ).λ(n:ℕ).if n=0 then 1 else p(n sub 1)+h(n)*p(n sub 1)","λ(h:ℕ→ℝ). λ(n:ℕ). ∏(x<n). h(x+1)+1"),
		Case("ProductOfNaturalSums","λ(h:ℕ→ℕ).μ(p:ℕ→ℕ).λ(n:ℕ).if n=0 then 1 else p(n sub 1)+h(n)*p(n sub 1)","λ(h:ℕ→ℕ). λ(n:ℕ). ∏(x<n). 1+h(x+1)"),
		Case("ProductOfIntegerSums","λ(h:ℕ→ℤ).μ(p:ℕ→ℤ).λ(n:ℕ).if n=0 then 1 else p(n sub 1)*h(n)-p(n sub 1)","λ(h:ℕ→ℤ). λ(n:ℕ). ∏(x<n). h(x+1)-1"),
		// Recursions that read the sum of their values.
		Case("SumRecursionThrice","μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then 1 else ∑(k:ℕ).if k<n then 3*f(k) else 0","λ(n:ℕ). [n=0]+[n≠0]·(3·4^(n sub 1))"),
		Case("SumRecursionScaled","λ(t:ℝ).μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then 1 else ∑(k:ℕ).if k<n then t*f(k) else 0","λ(t:ℝ). λ(n:ℕ). [n≠0]·(t·(t+1)^(n sub 1))+[n=0]"),
		Case("SumRecursionProduct","λ(t:ℝ).μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then 1 else ∑(k:ℕ).if k<n then (1/n:ℝ)*t*f(k) else 0","λ(t:ℝ). λ(n:ℕ). [n≠0]·(t·(∏(x<n sub 1). t·(x+1)⁻¹+1)·n⁻¹)+[n=0]"),
		// Sums whose coefficients are in several variables.
		Case("SeveralScaledSteps","λ(p:ℝ).λ(q:ℝ).λ(r:ℝ).μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then p else 2*f(n sub 1)+(q-r)","λ(p:ℝ). λ(q:ℝ). λ(r:ℝ). λ(n:ℕ). (p+q-r)·2^n-q+r"),
		Case("HarmonicFromOne","μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then 1 else f(n sub 1)+(n+1)⁻¹","λ(n:ℕ). ∑(x:ℕ). [x<n+1]·(((x+1)⁻¹:ℝ))"),
		Case("RunningSumFromFirst","λ(x:ℕ→ℝ).μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then x(0) else f(n sub 1)+x(n)","λ(x:ℕ→ℝ). λ(n:ℕ). ∑(x1:ℕ). [x1<n+1]·(x(x1))"),
		// Random recursions whose rows choose among finitely many calls with
		// rangeD, also as a draw written with it that is composed with them.
		Case("RangeChoiceQuicksortMean","λ(n:ℕ).massD(weightD(λ(x:ℕ).(x:ℝ),(μ(f:ℕ→Distribution(ℕ)).λ(n:ℕ).if n=0 then δ(0) else rangeD(n,λ(k:ℕ).scaleD(1/(n:ℝ),bindD(f(k),λ(a:ℕ).bindD(f(n sub 1 sub k),λ(b:ℕ).δ(a+b+(n sub 1)))))))(n)))","λ(n:ℕ). (∑(x:ℕ). [x<n]·(((x+1)⁻¹:ℝ)))·(2·n+2)-4·n",false),
		Case("RangeChoiceQuicksortDrawn","λ(n:ℕ).massD(weightD(λ(x:ℕ).(x:ℝ),(μ(f:ℕ→Distribution(ℕ)).λ(n:ℕ).if n=0 then δ(0) else bindD(rangeD(n,λ(k:ℕ).scaleD(1/(n:ℝ),δ(k))),λ(k:ℕ).bindD(f(k),λ(a:ℕ).bindD(f(n sub 1 sub k),λ(b:ℕ).δ(a+b+(n sub 1))))))(n)))","λ(n:ℕ). (∑(x:ℕ). [x<n]·(((x+1)⁻¹:ℝ)))·(2·n+2)-4·n",false),
		Case("RangeChoiceBelowMass","λ(n:ℕ).massD((μ(f:ℕ→Distribution(ℕ)).λ(n:ℕ).if n=0 then δ(0) else rangeD(n,λ(k:ℕ).scaleD(1/(n:ℝ),bindD(f(k),λ(a:ℕ).δ(a+1)))))(n))","λ(n:ℕ). (1:ℝ)"),
		Case("RangeChoiceBelowMean","λ(n:ℕ).massD(weightD(λ(x:ℕ).(x:ℝ),(μ(f:ℕ→Distribution(ℕ)).λ(n:ℕ).if n=0 then δ(0) else rangeD(n,λ(k:ℕ).scaleD(1/(n:ℝ),bindD(f(k),λ(a:ℕ).δ(a+1)))))(n)))","λ(n:ℕ). ∑(x:ℕ). [x<n]·(((x+1)⁻¹:ℝ))"),
		Case("RangeChoiceBelowDrawn","λ(n:ℕ).massD(weightD(λ(x:ℕ).(x:ℝ),(μ(f:ℕ→Distribution(ℕ)).λ(n:ℕ).if n=0 then δ(0) else bindD(rangeD(n,λ(k:ℕ).scaleD(1/(n:ℝ),δ(k))),λ(k:ℕ).bindD(f(k),λ(a:ℕ).δ(a+1))))(n)))","λ(n:ℕ). ∑(x:ℕ). [x<n]·(((x+1)⁻¹:ℝ))"),
		Case("RangeChoiceBeforeMass","λ(n:ℕ).massD((μ(f:ℕ→Distribution(ℕ)).λ(n:ℕ).if n≤1 then δ(0) else rangeD(n sub 1,λ(k:ℕ).scaleD(1/((n:ℝ)-1),bindD(f(k),λ(a:ℕ).δ(a+1)))))(n))","λ(n:ℕ). (1:ℝ)"),
		Case("RangeChoiceLiteralMean","λ(n:ℕ).massD(weightD(λ(x:ℕ).(x:ℝ),(μ(f:ℕ→Distribution(ℕ)).λ(n:ℕ).if n=0 then δ(0) else rangeD(3,λ(k:ℕ).scaleD(1/3,bindD(f(n sub 1),λ(a:ℕ).δ(a+k)))))(n)))","λ(n:ℕ). (n:ℝ)"),
		Case("RangeChoiceLiteralDrawn","λ(n:ℕ).massD(weightD(λ(x:ℕ).(x:ℝ),(μ(f:ℕ→Distribution(ℕ)).λ(n:ℕ).if n=0 then δ(0) else bindD(rangeD(3,λ(k:ℕ).scaleD(1/3,δ(k))),λ(k:ℕ).bindD(f(n sub 1),λ(a:ℕ).δ(a+k))))(n)))","λ(n:ℕ). (n:ℝ)"),
		Case("RangeChoiceParameterMass","λ(m:ℕ).λ(n:ℕ).massD((μ(f:ℕ→Distribution(ℕ)).λ(n:ℕ).if n=0 then δ(0) else rangeD(m+1,λ(k:ℕ).scaleD(1/((m:ℝ)+1),bindD(f(n sub 1),λ(a:ℕ).δ(a+k)))))(n))","λ(m:ℕ). λ(n:ℕ). (1:ℝ)"),
		Case("RangeChoiceRealMass","λ(n:ℕ).massD((μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n=0 then δ(1:ℝ) else rangeD(n,λ(k:ℕ).scaleD(1/(n:ℝ),bindD(f(k),λ(a:ℝ).δ(a/2)))))(n))","λ(n:ℕ). (1:ℝ)"),
		Case("RangeChoiceRealMean","λ(n:ℕ).massD(weightD(λ(x:ℝ).x,(μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n=0 then δ(1:ℝ) else rangeD(n,λ(k:ℕ).scaleD(1/(n:ℝ),bindD(f(k),λ(a:ℝ).δ(a/2)))))(n)))","λ(n:ℕ). [n≠0]·(tgamma(1/2)⁻¹·tgamma(n)⁻¹·(n-1/2)·n⁻¹·tgamma(n-1/2))+[n=0]",false),
		// Recursions that are solved past a threshold, up to which they have
		// values of any form: at the last zero of the factor of the call.
		Case("RunningMean","λ(x:ℕ→ℝ).μ(m:ℕ→ℝ).λ(n:ℕ).if n=0 then 0 else (1-n⁻¹)*m(n sub 1)+x(n)*n⁻¹","λ(x:ℕ→ℝ). λ(n:ℕ). [n≠0]·((∑(x1:ℕ). [x1<n]·(x(x1+1)))·n⁻¹)"),
		Case("RunningMeanUpdate","λ(x:ℕ→ℝ).μ(m:ℕ→ℝ).λ(n:ℕ).if n=0 then 0 else m(n sub 1)+(x(n)-m(n sub 1))*n⁻¹","λ(x:ℕ→ℝ). λ(n:ℕ). [n≠0]·((∑(x1:ℕ). [x1<n]·(x(x1+1)))·n⁻¹)"),
		Case("RunningMeanBefore","λ(x:ℕ→ℝ).μ(m:ℕ→ℝ).λ(n:ℕ).if n=0 then 0 else m(n sub 1)+(x(n sub 1)-m(n sub 1))*n⁻¹","λ(x:ℕ→ℝ). λ(n:ℕ). [n≠0]·((∑(x1:ℕ). [x1<n]·(x(x1)))·n⁻¹)"),
		Case("RunningMeanSquare","λ(x:ℕ→ℝ).μ(m:ℕ→ℝ).λ(n:ℕ).if n=0 then 0 else m(n sub 1)+(x(n)^2-m(n sub 1))*n⁻¹","λ(x:ℕ→ℝ). λ(n:ℕ). [n≠0]·((∑(x1:ℕ). [x1<n]·(x(x1+1)^2))·n⁻¹)"),
		Case("VanishingFactorValues","λ(x:ℕ→ℝ).μ(m:ℕ→ℝ).λ(n:ℕ).if n=0 then 7 else (n-2)*m(n sub 1)+x(n)","λ(x:ℕ→ℝ). λ(n:ℕ). [n≤1]·([n≠0]·(x(1)-7)+[n=0]·7)+[2≤n]·(guard((1∈domain(x)),(∑(x1:ℕ). [x1<n sub 1]·(x(x1+2)·tgamma(x1+1)⁻¹))·tgamma(n-1)))"),
		Case("SpreadCastSteps","μ(f:ℝ→ℝ).λ(x:ℝ).if x<1 then 0 else f(x-2)+x","λ(x:ℝ). x·floorN(x·(1/2)+1/2)+floorN(x·(1/2)+1/2)-floorN(x·(1/2)+1/2)^2"),
		Case("ValuedSumMean","λ(m:ℕ).μ(E:ℕ→ℝ).λ(n:ℕ).if n=0 then 0 else ∑(k:ℕ).[k<m+1]*((E(n sub 1)+k)/((m:ℝ)+1))","λ(m:ℕ). λ(n:ℕ). (1/2·m·n:ℝ)"),
		// Recursions whose rows sum one call over another index.
		Case("ValuedRowsPower","λ(m:ℕ).μ(E:ℕ→ℝ).λ(n:ℕ).if n=0 then 1 else ∑(k:ℕ).[k<m]*E(n sub 1)","λ(m:ℕ). λ(n:ℕ). (m^n:ℝ)"),
		Case("ValuedRowsGuard","λ(m:ℕ).μ(E:ℕ→ℝ).λ(n:ℕ).if n=0 then 1 else [m≠0]*(m*E(n sub 1))","λ(m:ℕ). λ(n:ℕ). (m^n:ℝ)"),
		Case("ValuedRowsSquare","λ(m:ℕ).μ(E:ℕ→ℝ).λ(n:ℕ).if n=0 then 1 else ∑(k:ℕ).[k<m^2]*E(n sub 1)","λ(m:ℕ). λ(n:ℕ). ((m^2)^n:ℝ)"),
		// Solutions that the rows at them agree with, though not in their normal form.
		Case("RowDifferenceMean","λ(m:ℕ).μ(E:ℕ→ℝ).λ(n:ℕ).if n=0 then 0 else ∑(k:ℕ).[k<m]*(E(n sub 1)+k)","λ(m:ℕ). λ(n:ℕ). (-1/2·m+1/2·m·m^n:ℝ)"),
		Case("RowDifferenceSymbolicOutcomes","λ(m:ℕ).λ(n:ℕ).massD(weightD(λ(x:ℕ).(x:ℝ),(μ(f:ℕ→Distribution(ℕ)).λ(n:ℕ).if n=0 then δ(0) else rangeD(m+1,λ(k:ℕ).scaleD(1/((m:ℝ)+1),bindD(f(n sub 1),λ(a:ℕ).δ(a+k)))))(n)))","λ(m:ℕ). λ(n:ℕ). (1/2·m·n:ℝ)"),
		// Recursions on tuples that read a parameter.
		Case("OpenedTuplePower","λ(y:ℕ).μ(g:ℕ→ℕ×ℕ).λ(n:ℕ).if n=0 then (y,1) else (2*get(g(n sub 1),0),get(g(n sub 1),1)+1)","λ(y:ℕ). λ(n:ℕ). (y·2^n,n+1)"),
		Case("OpenedTupleCoupled","λ(y:ℝ).μ(g:ℕ→ℝ×ℝ).λ(n:ℕ).if n=0 then (y,1) else (get(g(n sub 1),0)+get(g(n sub 1),1),2*get(g(n sub 1),1))","λ(y:ℝ). λ(n:ℕ). (y+2^n-1,(2^n:ℝ))"),
		Case("OpenedTupleComponent","λ(y:ℕ).λ(n:ℕ).get((μ(g:ℕ→ℕ×ℕ).λ(n:ℕ).if n=0 then (y,1) else (2*get(g(n sub 1),0),get(g(n sub 1),1)+1))(n),0)","λ(y:ℕ). λ(n:ℕ). y·2^n"),
		// Recursions on tuples whose terms may be missing.
		Case("TuplePartsSequence","λ(x:ℕ→ℝ).μ(g:ℕ→ℝ×ℝ).λ(n:ℕ).if n=0 then (0,1) else (get(g(n sub 1),0)+x(n sub 1),get(g(n sub 1),1)*2)","λ(x:ℕ→ℝ). λ(n:ℕ). (∑(x1:ℕ). [x1<n]·(x(x1)),(2^n:ℝ))"),
		Case("TuplePartsMoments","λ(x:ℕ→ℝ).μ(g:ℕ→ℝ×ℝ).λ(n:ℕ).if n=0 then (0,1) else (get(g(n sub 1),0)+x(n),get(g(n sub 1),1)+x(n)^2)","λ(x:ℕ→ℝ). λ(n:ℕ). (∑(x1:ℕ). [x1<n]·(x(x1+1)),(∑(x1:ℕ). [x1<n]·(x(x1+1)^2))+1)"),
		Case("TuplePartsProduct","λ(x:ℕ→ℝ).μ(g:ℕ→ℝ×ℝ).λ(n:ℕ).if n=0 then (0,1) else (get(g(n sub 1),0)+x(n sub 1),get(g(n sub 1),1)*x(n sub 1))","λ(x:ℕ→ℝ). λ(n:ℕ). (∑(x1:ℕ). [x1<n]·(x(x1)),∏(x1<n). x(x1))"),
		Case("TuplePartsCounted","λ(x:ℕ→ℝ).μ(g:ℕ→ℕ×ℝ).λ(n:ℕ).if n=0 then (0,1) else (get(g(n sub 1),0)+1,get(g(n sub 1),1)*x(n))","λ(x:ℕ→ℝ). λ(n:ℕ). ((n,∏(x1<n). x(x1+1)):ℕ×ℝ)"),
		// A choice between two functions by a test of the scalars around it.
		Case("FunctionChoicePower","λ(m:ℕ).if m≠0 then λ(n:ℕ).(m:ℝ)^n else λ(n:ℕ).([n=0]:ℝ)","λ(m:ℕ). λ(n:ℕ). (m^n:ℝ)"),
		Case("FunctionChoiceRecursion","λ(m:ℕ).μ(E:ℕ→ℝ).λ(n:ℕ).if n=0 then 0 else [m≠0]*(m*E(n sub 1))+m*((m:ℝ)-1)/2","λ(m:ℕ). λ(n:ℕ). (-1/2·m+1/2·m·m^n:ℝ)"),
		// Calls at the values below from the other end, however these are written.
		Case("ArgumentOrderSum","μ(E:ℕ→ℝ).λ(n:ℕ).if n=0 then 0 else (∑(k:ℕ).[k<n]*(E(k)+E((n sub k) sub 1)+1))/(n:ℝ)","λ(n:ℕ). (n:ℝ)"),
		Case("ArgumentOrderSuccessor","μ(E:ℕ→ℝ).λ(n:ℕ).if n=0 then 0 else (∑(k:ℕ).[k<n]*(E(k)+E(n sub (k+1))+1))/(n:ℝ)","λ(n:ℕ). (n:ℝ)"),
		Case("ArgumentOrderQuicksort","λ(n:ℕ).massD(weightD(λ(x:ℕ).(x:ℝ),(μ(f:ℕ→Distribution(ℕ)).λ(n:ℕ).if n=0 then δ(0) else rangeD(n,λ(k:ℕ).scaleD(1/(n:ℝ),bindD(f(k),λ(a:ℕ).bindD(f((n sub k) sub 1),λ(b:ℕ).δ(a+b+(n sub 1)))))))(n)))","λ(n:ℕ). (∑(x:ℕ). [x<n]·(((x+1)⁻¹:ℝ)))·(2·n+2)-4·n"),
		Case("ArgumentOrderNodes","λ(n:ℕ).massD(weightD(λ(x:ℕ).(x:ℝ),(μ(f:ℕ→Distribution(ℕ)).λ(n:ℕ).if n=0 then δ(0) else rangeD(n,λ(k:ℕ).scaleD(1/(n:ℝ),bindD(f(k),λ(a:ℕ).bindD(f(n sub (k+1)),λ(b:ℕ).δ(a+b+1))))))(n)))","λ(n:ℕ). (n:ℝ)"),
		// Rows that are zero unless a test holds, and sums with parts beside the ones
		// that the test masks.
		Case("BranchesZeroBase","μ(f:ℕ→ℝ).λ(n:ℕ).[n≠0]*(2*f(n sub 1)+n)","λ(n:ℕ). (2·2^n-n-2:ℝ)"),
		Case("BranchesUnmasked","μ(f:ℕ→ℝ).λ(n:ℕ).n+[n≠0]*(2*f(n sub 1))","λ(n:ℕ). (2·2^n-n-2:ℝ)"),
		Case("BranchesNatural","μ(f:ℕ→ℕ).λ(n:ℕ).[n≠0]*(2*f(n sub 1)+n)","λ(n:ℕ). 2·2^n sub (n+2)"),
		Case("BranchesThreeParts","μ(f:ℕ→ℝ).λ(n:ℕ).[n=0]*1+[n≠0]*(2*f(n sub 1))+[n≠0]*n","λ(n:ℕ). (-n+3·2^n-2:ℝ)"),
		Case("BranchesTwoBack","μ(f:ℕ→ℝ).λ(n:ℕ).[n≥2]*(f(n sub 1)+f(n sub 2)+1)","λ(n:ℕ). (-1/10·sqrt(5)+1/2)·(-1/2·sqrt(5)+1/2)^n+(1/10·sqrt(5)+1/2)·(1/2·sqrt(5)+1/2)^n-1"),
		Case("BranchesHalving","μ(f:ℕ→ℝ).λ(n:ℕ).[n≠0]*(f(divN(n,2))+1)","λ(n:ℕ). (logN(2,n)+[n≠0]:ℝ)"),
		Case("BranchesInteger","μ(f:ℕ→ℤ).λ(n:ℕ).[n≠0]*(2*f(n sub 1)-1)","λ(n:ℕ). -2^n+1"),
		Case("BranchesRational","μ(f:ℕ→ℚ).λ(n:ℕ).[n≠0]*(1/2*f(n sub 1)+1)","λ(n:ℕ). -2·(1/2)^n+2"),
		Case("BranchesComplex","μ(f:ℕ→ℂ).λ(n:ℕ).[n≠0]*(2*f(n sub 1)+1)","λ(n:ℕ). (2^n-1:ℂ)"),
		// Recursions in ℕ and ℤ by their values in ℝ, and sums of values kept there.
		Case("EmbeddedSumNatural","μ(f:ℕ→ℕ).λ(n:ℕ).if n=0 then 1 else ∑(k:ℕ).[k<n]*(f(k)+k)","λ(n:ℕ). floorN([n=0]+[n≠0]·(3·2^(n sub 1)-n-1))"),
		Case("EmbeddedSumDoubled","μ(f:ℕ→ℕ).λ(n:ℕ).if n=0 then 1 else ∑(k:ℕ).[k<n]*(2*f(k))","λ(n:ℕ). ([n=0]+[n≠0]·(2·3^(n sub 1)):ℕ)"),
		Case("EmbeddedSumBases","μ(f:ℕ→ℤ).λ(n:ℕ).if n<3 then n+1 else ∑(k:ℕ).[k<n]*(f(k)+k)","λ(n:ℕ). [n≤2]·(n+1)+[3≤n]·(13·2^(n sub 3)-n-1)"),
		Case("EmbeddedSumParameter","λ(y:ℕ).μ(f:ℕ→ℕ).λ(n:ℕ).if n<2 then y else ∑(k:ℕ).[k<n]*(f(k)+k)","λ(y:ℕ). λ(n:ℕ). floorN([n≤1]·y+[2≤n]·((2·y+4)·2^(n sub 2)-n-1))"),
		Case("EmbeddedSumUpTo","μ(f:ℕ→ℕ).λ(n:ℕ).if n=0 then 1 else ∑(k:ℕ).[k≤n sub 1]*(3*f(k))","λ(n:ℕ). ([n=0]+[n≠0]·(3·4^(n sub 1)):ℕ)"),
		// Calls below the argument by the ranges and tests around them, beside weights
		// whose normal form depends on what is known there.
		Case("CallsBelowGeometricWeights","μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then 1 else ∑(k:ℕ).[k<n]*(f(k)*(1/2)^(n sub k))","λ(n:ℕ). [n≠0]·(1/2)+[n=0]"),
		Case("CallsBelowPowerWeights","μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then 1 else ∑(k:ℕ).[k<n]*(f(k)*2^(n sub 1 sub k))","λ(n:ℕ). [n=0]+[n≠0]·3^(n sub 1)"),
		Case("CallsBelowExponentialWeights","μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then 1 else ∑(k:ℕ).[k<n]*(f(k)*exp(-k))","λ(n:ℕ). [n≠0]·(∏(x<n sub 1). exp(-(x+1))+1)+[n=0]"),
		Case("CallsBelowBinomialConvolution","μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then 1 else ∑(k:ℕ).[k<n]*(choose(n sub 1,k)*f(k)*f(n sub 1 sub k))","μ(f:ℕ→ℝ). λ(n:ℕ). [n≠0]·(∑(k:ℕ). [k<n]·(f((n sub 1) sub k)·f(k)·choose(n sub 1,k)))+[n=0]"),
		Case("CallsBelowNested","μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then 1 else ∑(k:ℕ).[k<n]*(∑(j:ℕ).[j≤k]*(f(j)*f(k sub j)))","μ(f:ℕ→ℝ). λ(n:ℕ). [n≠0]·(∑(k:ℕ). [k<n]·(∑(j:ℕ). [j≤k]·(f(j)·f(k sub j))))+[n=0]"),
		Case("CallsBelowTestedCall","μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then 1 else ∑(k:ℕ).[k<n]*(if k=0 then 1 else f(k)/k)","λ(n:ℕ). (n+[n=0]:ℝ)"),
		Case("CallsBelowNaturalConvolution","μ(f:ℕ→ℕ).λ(n:ℕ).if n=0 then 1 else ∑(k:ℕ).[k<n]*(f(k)*f(n sub 1 sub k))","λ(n:ℕ). divN(choose(2·n,n),n+1)"),
		Case("CallsBelowRenewal","μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then 0 else 1+(∑(j:ℕ).[1≤j∧j≤n]*(f(n sub j)*(1/2)^j))","λ(n:ℕ). ([n≠0]·(1/2·n+1/2):ℝ)"),
		Case("CallsBelowInnerWeight","μ(f:ℕ→ℝ).λ(n:ℕ).if n≤1 then 0 else ∑(k:ℕ).[k<n sub 1]*((f(k)+1)/((n sub 1:ℕ):ℝ))","μ(f:ℕ→ℝ). λ(n:ℕ). [1<n]·(∑(k:ℕ). [k<n sub 1]·((f(k)+1)·(n sub 1)⁻¹))"),
		Case("CallsBelowUnknownWeights","λ(a:ℕ→ℝ).μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then 1 else ∑(k:ℕ).[k<n]*(f(k)*a(n sub k))","λ(a:ℕ→ℝ). μ(f:ℕ→ℝ). λ(n:ℕ). [n≠0]·(∑(k:ℕ). [k<n]·(a(n sub k)·f(k)))+[n=0]"),
		// At literals, by these proofs.
		Case("CallsBelowNestedAt","(μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then 1 else ∑(k:ℕ).[k<n]*(∑(j:ℕ).[j≤k]*(f(j)*f(k sub j))))(2)","3"),
		Case("CallsBelowRenewalAt","(μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then 0 else 1+(∑(j:ℕ).[1≤j∧j≤n]*(f(n sub j)*(1/2)^j)))(3)","2"),
		Case("CallsBelowPairsAt","(μ(f:ℕ×ℕ→ℝ).λ(p:ℕ×ℕ).if get(p,0)=0 then get(p,1) else ∑(k:ℕ).[k<get(p,0)]*(f((k,get(p,1)+1))*exp(k)))((2,5))","7·e+6"),
		Case("CallsBelowTestedAt","(μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then 1 else ∑(k:ℕ).[k<n]*(if k=0 then 1 else f(k)/k))(3)","3"),
		Case("CallsBelowComponentsAt","(μ(f:ℕ→ℝ×ℝ).λ(n:ℕ).if n=0 then (1,2) else ((∑(k:ℕ).[k<n]*get(f(k),0)),(∑(k:ℕ).[k<n]*(get(f(k),1)*k))))(2)","((2:ℝ),(0:ℝ))"),
		// At pairs and functions.
		Case("CallsBelowPairs","μ(f:ℕ×ℕ→ℝ).λ(p:ℕ×ℕ).if get(p,0)=0 then get(p,1) else ∑(k:ℕ).[k<get(p,0)]*f((k,get(p,1)))","λ(p:ℕ^2). ([(get(p,0))=0]·(get(p,1))+[(get(p,0))≠0]·((get(p,1))·2^((get(p,0)) sub 1)):ℝ)"),
		Case("CallsBelowPairsWeighted","μ(f:ℕ×ℕ→ℝ).λ(p:ℕ×ℕ).if get(p,0)=0 then get(p,1) else ∑(k:ℕ).[k<get(p,0)]*(f((k,get(p,1)+1))*exp(k))","μ(f:ℕ^2→ℝ). λ(p:ℕ^2). [(get(p,0))=0]·(get(p,1))+[(get(p,0))≠0]·(∑(k:ℕ). [k<(get(p,0))]·(f(k,(get(p,1))+1)·exp(k)))",false),
		Case("CallsBelowFunctions","μ(f:ℕ→ℕ→ℝ).λ(n:ℕ).λ(x:ℕ).if n=0 then x else ∑(k:ℕ).[k<n]*f(k)(x)","λ(n:ℕ). λ(x:ℕ). ([n=0]·x+[n≠0]·(x·2^(n sub 1)):ℝ)"),
		Case("CallsBelowTestedValue","μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then 1 else ∑(k:ℕ).[k<n∧f(k)<3]*(k+1)","μ(f:ℕ→ℝ). λ(n:ℕ). [n≠0]·(∑(k:ℕ). ([k<n∧f(k)<3]·(k+1):ℝ))+[n=0]"),
		// Values up to a threshold that are 0 or 1 in another sort.
		Case("LiteralBasesFibonacci","μ(s:ℕ→ℝ).λ(m:ℕ).[m≠0]*(s(m sub 1)+[m=1]+[2≤m]*s(m sub 2))","λ(m:ℕ). -1/5·(-1/2·sqrt(5)+1/2)^m·sqrt(5)+1/5·(1/2·sqrt(5)+1/2)^m·sqrt(5)"),
		Case("LiteralBasesThreshold","μ(s:ℕ→ℝ).λ(m:ℕ).[m≠0]*(s(m sub 1)+[m≤2]+[3≤m]*s(m sub 2))","λ(m:ℕ). (-1/10·sqrt(5)+1/2)·(-1/2·sqrt(5)+1/2)^m+(1/10·sqrt(5)+1/2)·(1/2·sqrt(5)+1/2)^m+[m=0]·-1"),
		// Recursions that read sums of all their values below, also weighted by powers
		// of the distance.
		Case("TotalsPlain","μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then 1 else ∑(j:ℕ).[1≤j∧j≤n]*f(n sub j)","λ(n:ℕ). [n≠0]·2^(n sub 1)+[n=0]"),
		Case("TotalsGeometric","μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then 1 else ∑(k:ℕ).[k<n]*(f(k)*(1/2)^(n sub k))","λ(n:ℕ). [n≠0]·(1/2)+[n=0]"),
		Case("TotalsDoubling","μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then 1 else ∑(k:ℕ).[k<n]*(f(k)*2^(n sub 1 sub k))","λ(n:ℕ). [n=0]+[n≠0]·3^(n sub 1)"),
		Case("TotalsParameter","λ(x:ℝ).μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then 1 else ∑(k:ℕ).[k<n]*(f(k)*x^(n sub k))","λ(x:ℝ). λ(n:ℕ). [n≠0]·(x·(2·x)^(n sub 1))+[n=0]"),
		Case("TotalsWeighted","μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then 1 else (∑(k:ℕ).[k<n]*(f(k)*(k+1)))/(n*(n+1)/2)","λ(n:ℕ). (1:ℝ)"),
		Case("TotalsSkippedFirst","μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then 1 else ∑(k:ℕ).[k<n]*(if k=0 then 1 else f(k)/k)","λ(n:ℕ). (n+[n=0]:ℝ)"),
		Case("TotalsFromTheOtherEnd","μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then 1 else ∑(j:ℕ).[j<n]*(f(n sub 1 sub j)*(1/2)^j)","λ(n:ℕ). [n=0]+[n≠0]·(3/2)^(n sub 1)"),
		Case("TotalsRenewal","λ(p:ℝ).μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then 0 else 1+(∑(j:ℕ).[1≤j∧j≤n]*(f(n sub j)*(p*(1-p)^(j sub 1))))","λ(p:ℝ). λ(n:ℕ). [n≠0]·(p·(n-1)+1)"),
		Case("TotalsRenewalHalf","μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then 0 else 1+(∑(j:ℕ).[1≤j∧j≤n]*(f(n sub j)*(1/2)^j))","λ(n:ℕ). ([n≠0]·(1/2·n+1/2):ℝ)"),
		Case("TotalsNatural","μ(f:ℕ→ℕ).λ(n:ℕ).if n=0 then 1 else ∑(k:ℕ).[k<n]*(f(k)*2^(n sub k))","λ(n:ℕ). ([n=0]+[n≠0]·(2·4^(n sub 1)):ℕ)"),
		// Values that are asked for before what reads them.
		Case("ValuedSequencePower","λ(m:ℕ).μ(E:ℕ→Distribution(ℝ)).λ(n:ℕ).if n=0 then δ(1:ℝ) else bindD(E(n sub 1),λ(x:ℝ).δ(∑(k:ℕ).[k<m]*x))","λ(m:ℕ). λ(n:ℕ). δ(m^n:ℝ)"),
		Case("ValuedSequenceAffine","λ(m:ℕ).μ(E:ℕ→Distribution(ℝ)).λ(n:ℕ).if n=0 then δ(1:ℝ) else bindD(E(n sub 1),λ(x:ℝ).δ(1+∑(k:ℕ).[k<m]*(x+k)))","λ(m:ℕ). λ(n:ℕ). δ(m^n+[m=1]·n+[m≠1]·((m·(1/2·m-1/2)+1)·(m-1)⁻¹·(m^n-1)):ℝ)"),
		Case("ValuedSequenceRows","λ(m:ℕ).μ(E:ℕ→ℝ).λ(n:ℕ).if n=0 then 1 else seq(E(n sub 1),∑(k:ℕ).[k<m]*E(n sub 1))","λ(m:ℕ). λ(n:ℕ). (m^n:ℝ)"),
		// Recursions on a counter and a value that moves with it: with a factor, with
		// another term, with both, and without a base.
		Case("MovingExponential","μ(g:ℕ→ℝ→ℝ).λ(n:ℕ).λ(t:ℝ).if n=0 then t else exp(t)*g(n sub 1)(t/2)","λ(n:ℕ). λ(t:ℝ). t·(1/2)^n·exp(t·(-2·(1/2)^n+2))"),
		Case("MovingGaussian","λ(b:ℝ).μ(g:ℕ→ℝ→ℝ).λ(n:ℕ).λ(t:ℝ).if n=0 then exp(b*t) else exp(t^2/2)*g(n sub 1)(t/2)","λ(b:ℝ). λ(n:ℕ). λ(t:ℝ). exp(b·t·(1/2)^n-2/3·t^2·(1/4)^n+2/3·t^2)"),
		Case("MovingProduct","μ(g:ℕ→ℝ→ℝ).λ(n:ℕ).λ(t:ℝ).if n=0 then t else (1+t)*g(n sub 1)(t/2)","λ(n:ℕ). λ(t:ℝ). t·(∏(x<n). t·(1/2)^x+1)·(1/2)^n",false),
		Case("MovingSum","μ(g:ℕ→ℝ→ℝ).λ(n:ℕ).λ(t:ℝ).if n=0 then t else exp(t)+g(n sub 1)(t+1)","λ(n:ℕ). λ(t:ℝ). t+n+(exp(n)-1)·(e-1)⁻¹·exp(t)"),
		Case("MovingBoth","μ(g:ℕ→ℝ→ℝ).λ(n:ℕ).λ(t:ℝ).if n=0 then 1 else exp(t)*g(n sub 1)(t/2)+exp(t)","λ(n:ℕ). λ(t:ℝ). (∑(x:ℕ). [x<n]·(exp(-t·(1/2)^x)))·exp(2·t)+exp(t·(-2·(1/2)^n+2))",false),
		Case("MovingCounted","μ(g:ℕ→ℝ→ℝ).λ(n:ℕ).λ(t:ℝ).if n=0 then t else n*g(n sub 1)(t+1)","λ(n:ℕ). λ(t:ℝ). t·tgamma(n+1)+n·tgamma(n+1)"),
		Case("MovingShift","μ(g:ℕ→ℝ→ℝ).λ(n:ℕ).λ(t:ℝ).if n=0 then t else exp(t)*g(n sub 1)(t+1)","λ(n:ℕ). λ(t:ℝ). (t+n)·exp(t·n+n·(1/2·n-1/2))"),
		Case("MovingParameter","λ(a:ℝ).μ(g:ℕ→ℝ→ℝ).λ(n:ℕ).λ(t:ℝ).if n=0 then t else 2*g(n sub 1)(t+a)","λ(a:ℝ). λ(n:ℕ). λ(t:ℝ). (a·n+t)·2^n"),
		Case("MovingNatural","μ(g:ℕ→ℕ→ℕ).λ(n:ℕ).λ(t:ℕ).if n=0 then 1 else t*g(n sub 1)(t+1)","λ(n:ℕ). λ(t:ℕ). ∏(x<n). t+x"),
		Case("MovingZeroBase","μ(f:ℕ×ℕ→ℕ).λ(p:ℕ×ℕ).[get(p,0)≠0]*(f(get(p,0) sub 1,get(p,1)+1)+get(p,1))","λ(x:ℕ^2). [(get(x,0))≠0]·((get(x,0))·(get(x,1)))+floorN((get(x,0))·(1/2·(get(x,0))-1/2))"),
		Case("BaseFactorsForcing","λ(a:ℝ).μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then 0 else f(n sub 1)+(a^n)^2","λ(a:ℝ). λ(n:ℕ). [a≠-1∧a≠1]·((a^2·(a^2)^n-a^2)·(a^2-1)⁻¹)+[a=-1∨a=1]·(a^2·n)"),
		Case("RangeOffsetSteps","λ(k:ℕ).μ(g:ℕ→ℝ).λ(n:ℕ).if n=0 then 0 else g(n sub 1)+[k<n+2]","λ(k:ℕ). λ(n:ℕ). (floorN(n-floorN(k-2)):ℝ)"),
		// Fractions of linear functions of the call.
		Case("FractionHarmonic","μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then 0 else 1/(2-f(n sub 1))","λ(n:ℕ). (n·(n+1)⁻¹:ℝ)"),
		Case("FractionInverse","μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then 1 else f(n sub 1)/(1+f(n sub 1))","λ(n:ℕ). ((n+1)⁻¹:ℝ)"),
		Case("FractionPower","μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then 1 else f(n sub 1)/(2+f(n sub 1))","λ(n:ℕ). ((2·2^n-1)⁻¹:ℝ)"),
		Case("FractionLogistic","μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then 1/2 else 2*f(n sub 1)/(1+f(n sub 1))","λ(n:ℕ). (2^n·(2^n+1)⁻¹:ℝ)"),
		Case("FractionRational","μ(f:ℕ→ℚ).λ(n:ℕ).if n=0 then (0:ℚ) else (1:ℚ)/((2:ℚ)-f(n sub 1))","λ(n:ℕ). n·(n+1)⁻¹"),
		Case("FractionShifted","μ(f:ℕ→ℝ).λ(n:ℕ).if n≤1 then 0 else 1/(2-f(n sub 1))","λ(n:ℕ). ([n≠0]·((n-1)·n⁻¹):ℝ)"),
		Case("FractionDirac","μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n=0 then δ(0:ℝ) else bindD(f(n sub 1),λ(x:ℝ).δ(1/(2-x)))","λ(n:ℕ). δ(n·(n+1)⁻¹:ℝ)"),
		// By the eigenvectors of their matrix.
		Case("FractionGolden","μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then 1 else 1/(1+f(n sub 1))","λ(n:ℕ). ((-1/10·sqrt(5)+1/2)·(-1/2·sqrt(5)+1/2)^n+(1/10·sqrt(5)+1/2)·(1/2·sqrt(5)+1/2)^n)·((-3/10·sqrt(5)+1/2)·(-1/2·sqrt(5)+1/2)^n+(3/10·sqrt(5)+1/2)·(1/2·sqrt(5)+1/2)^n)⁻¹",false),
		Case("FractionRootTwo","μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then 1 else (f(n sub 1)+2)/(f(n sub 1)+1)","λ(n:ℕ). ((-1/2·sqrt(2)+1/2)·(-sqrt(2)+1)^n+(1/2·sqrt(2)+1/2)·(sqrt(2)+1)^n)·((-1/4·sqrt(2)+1/2)·(-sqrt(2)+1)^n+(1/4·sqrt(2)+1/2)·(sqrt(2)+1)^n)⁻¹",false),
		Case("FractionTwoPowers","μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then 0 else 1/(3-2*f(n sub 1))","λ(n:ℕ). ((2^n-1)·(2·2^n-1)⁻¹:ℝ)"),
		Case("FractionAttracted","μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then 3 else (3*f(n sub 1)+1)/(f(n sub 1)+3)","λ(n:ℕ). ((2·2^n+1)·(2·2^n-1)⁻¹:ℝ)"),
		Case("FractionHalf","μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then 1/2 else 1/(2+f(n sub 1))","λ(n:ℕ). ((-1/8·sqrt(2)+1/4)·(-sqrt(2)+1)^n+(1/8·sqrt(2)+1/4)·(sqrt(2)+1)^n)·((-3/8·sqrt(2)+1/2)·(-sqrt(2)+1)^n+(3/8·sqrt(2)+1/2)·(sqrt(2)+1)^n)⁻¹",false),
		Case("FractionKept","μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then 0 else 1/(1-f(n sub 1))","μ(f:ℕ→ℝ). λ(n:ℕ). [n≠0]·(-f(n sub 1)+1)⁻¹"),
		// Recursions with a test of a parameter, applied below its binder.
		Case("InnerCasesApplied","λ(m:ℕ).λ(n:ℕ).(μ(E:ℕ→ℝ).λ(n:ℕ).if n=0 then 1 else [m≠0]*E(n sub 1))(n)","λ(m:ℕ). λ(n:ℕ). [m≠0∨n=0]"),
		Case("InnerCasesTerm","λ(m:ℕ).λ(n:ℕ).2*(μ(E:ℕ→ℝ).λ(n:ℕ).if n=0 then 1 else [m≠0]*(2*E(n sub 1)))(n)+1","λ(m:ℕ). λ(n:ℕ). [m≠0]·(2·2^n+1)+[m=0]·([n=0]·2+1)"),
		Case("InnerCasesDirac","λ(m:ℕ).μ(E:ℕ→Distribution(ℝ)).λ(n:ℕ).if n=0 then δ(1:ℝ) else bindD(E(n sub 1),λ(x:ℝ).δ([m≠0]*x))","λ(m:ℕ). λ(n:ℕ). δ([m≠0∨n=0])"),
		Case("InnerCasesReal","λ(x:ℝ).λ(n:ℕ).(μ(E:ℕ→ℝ).λ(n:ℕ).if n=0 then 1 else [x<1]*E(n sub 1)+1)(n)","λ(x:ℝ). (if x<1 then λ(n:ℕ). (n+1:ℝ) else λ(n:ℕ). (1:ℝ))"),
		Case("ChoiceMassRecursion","λ(m:ℕ).μ(E:ℕ→Distribution(ℝ)).λ(n:ℕ).if n=0 then δ(1:ℝ) else bindD(E(n sub 1),λ(x:ℝ).δ([m≠0]*(m*x)))","λ(m:ℕ). λ(n:ℕ). δ(m^n:ℝ)"),
		// Tests of greater arguments below the test of zero.
		Case("NestedThresholdOpaque","λ(a:ℕ→ℝ).μ(s:ℕ→ℝ).λ(n:ℕ).if n=0 then 0 else if n=1 then 1 else a(n)*s(n sub 1)","λ(a:ℕ→ℝ). λ(n:ℕ). [n≠0]·(∏(x<n sub 1). a(x+2))"),
		Case("NestedThresholdMasks","λ(a:ℕ→ℝ).μ(s:ℕ→ℝ).λ(n:ℕ).if n=0 then 1 else [n≠1]*(a(n)*s(n sub 1))+[n=1]*5","λ(a:ℕ→ℝ). λ(n:ℕ). [n≠0]·(5·(∏(x<n sub 1). a(x+2)))+[n=0]"),
		Case("NestedThresholdPowers","λ(x:ℝ).μ(s:ℕ→ℝ).λ(n:ℕ).if n=0 then 0 else if n=1 then 1 else (1+x^(n sub 1))*s(n sub 1)","λ(x:ℝ). λ(n:ℕ). [n≠0]·(∏(x1<n sub 1). x^(x1+1)+1)"),
		Case("NestedThresholdTotals","λ(x:ℝ).μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then 1 else ∑(k:ℕ).[k<n]*(f(k)*x^k)","λ(x:ℝ). λ(n:ℕ). [n≠0]·(∏(x1<n sub 1). x^(x1+1)+1)+[n=0]"),
		// Powers guessed from the first values.
		Case("PowerGuessMaximum","μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then 1 else max(2*f(n sub 1),f(n sub 1)+1)","λ(n:ℕ). (2^n:ℝ)"),
		Case("PowerGuessAbsolute","μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then 2 else abs(1-2*f(n sub 1))","λ(n:ℕ). (2^n+1:ℝ)"),
		Case("PowerGuessCapped","μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then 1 else min(2*f(n sub 1),100)","λ(n:ℕ). [n≤6]·2^n+[7≤n]·100"),
		Case("PowerGuessThird","μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then 1 else min(f(n sub 1)/3,1/2)","λ(n:ℕ). ((1/3)^n:ℝ)"),
		Case("PowerGuessDirac","μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n=0 then δ(1:ℝ) else bindD(f(n sub 1),λ(x:ℝ).δ(max(2*x,x+1)))","λ(n:ℕ). δ(2^n:ℝ)"),
		// Sums of the products of two values.
		Case("ConvolutionTrees","μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then 1 else ∑(k:ℕ).[k<n]*(f(k)*f(n sub 1 sub k))","λ(n:ℕ). (choose(2·n,n)·(n+1)⁻¹:ℝ)"),
		Case("ConvolutionHalf","μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then 1/2 else 1/2*(∑(k:ℕ).[k<n]*(f(k)*f((n sub 1) sub k)))","λ(n:ℕ). (choose(2·n,n)·(1/2·(1/4)^n)·(n+1)⁻¹:ℝ)",false),
		Case("ConvolutionParameters","λ(a:ℝ).λ(c:ℝ).μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then a else c*(∑(k:ℕ).[k<n]*(f(n sub 1 sub k)*f(k)))","λ(a:ℝ). λ(c:ℝ). λ(n:ℕ). a·choose(2·n,n)·(n+1)⁻¹·(a·c)^n"),
		Case("ConvolutionNatural","μ(f:ℕ→ℕ).λ(n:ℕ).if n=0 then 1 else ∑(k:ℕ).[k<n]*(f(k)*f(n sub 1 sub k))","λ(n:ℕ). divN(choose(2·n,n),n+1)"),
		Case("ConvolutionKept","μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then 1 else 1+∑(k:ℕ).[k<n]*(f(k)*f(n sub 1 sub k))","μ(f:ℕ→ℝ). λ(n:ℕ). [n≠0]·((∑(k:ℕ). [k<n]·(f((n sub 1) sub k)·f(k)))+1)+[n=0]"),
		// Recursions of second order with factors that vary.
		Case("ReducedDerangements","μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then 1 else if n=1 then 0 else (n-1)*(f(n sub 1)+f(n sub 2))","λ(n:ℕ). (∑(x:ℕ). [x<n+1]·(tgamma(x+1)⁻¹·(-1)^x))·tgamma(n+1)"),
		Case("ReducedHarmonic","μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then 0 else if n=1 then 1 else (2*n-1)*f(n sub 1)-(n-1)^2*f(n sub 2)","λ(n:ℕ). (∑(x:ℕ). [x<n]·(((x+1)⁻¹:ℝ)))·tgamma(n+1)"),
		Case("ReducedParameter","λ(b:ℝ).μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then 1 else if n=1 then b else (n+1)*f(n sub 1)-(n-1)*f(n sub 2)","λ(b:ℝ). λ(n:ℕ). ((∑(x:ℕ). [x<n]·((b-1)·tgamma(x+2)⁻¹))+1)·tgamma(n+1)"),
		Case("ReducedKept","μ(f:ℕ→ℝ).λ(n:ℕ).if n≤1 then 1 else f(n sub 1)+(n-1)*f(n sub 2)","μ(f:ℕ→ℝ). λ(n:ℕ). [1<n]·(f(n sub 2)·(n-1)+f(n sub 1))+[n≤1]"),
		Case("MatrixStepsPairs","λ(n:ℕ).get((μ(f:ℕ→ℝ^3).λ(n:ℕ).if n=0 then (1,0,0) else (0,get(f(n sub 1),0)+1/2*get(f(n sub 1),1)+1/2*get(f(n sub 1),2),1/2*get(f(n sub 1),1)+1/2*get(f(n sub 1),2)))(n),2)","λ(n:ℕ). [n≠0]·([n=1]·(-1/2)+1/2)"),
		// Rows that are a quadratic function of the call.
		Case("SquaresComplement","λ(p:ℝ).μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then p else 2*f(n sub 1)-f(n sub 1)^2","λ(p:ℝ). λ(n:ℕ). -(-p+1)^(2^n)+1"),
		Case("SquaresLogistic","λ(p:ℝ).μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then p else 2*f(n sub 1)*(1-f(n sub 1))","λ(p:ℝ). λ(n:ℕ). -1/2·(-2·p+1)^(2^n)+1/2"),
		Case("SquaresScaled","λ(p:ℝ).μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then p else 3*f(n sub 1)^2","λ(p:ℝ). λ(n:ℕ). 1/3·(3·p)^(2^n)"),
		Case("SquaresLucas","μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then 3 else f(n sub 1)^2-2","λ(n:ℕ). (-1/2·sqrt(5)+3/2)^(2^n)+(1/2·sqrt(5)+3/2)^(2^n)"),
		Case("SquaresLehmer","μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then 2 else 2*f(n sub 1)^2-1","λ(n:ℕ). 1/2·(-sqrt(3)+2)^(2^n)+1/2·(sqrt(3)+2)^(2^n)"),
		Case("SquaresAngle","μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then 1/3 else 4*f(n sub 1)*(1-f(n sub 1))","λ(n:ℕ). -1/2·cos(2^n·acos(1/3))+1/2"),
		Case("SquaresLater","μ(f:ℕ→ℝ).λ(n:ℕ).if n≤1 then 1/3 else 2*f(n sub 1)-f(n sub 1)^2","λ(n:ℕ). [n≠0]·(-(2/3)^(2^(n sub 1))+1)+[n=0]·(1/3)"),
		Case("SquaresKept","μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then 1/3 else f(n sub 1)^2+f(n sub 1)","μ(f:ℕ→ℝ). λ(n:ℕ). [n≠0]·(f(n sub 1)^2+f(n sub 1))+[n=0]·(1/3)"),
		// Powers of values in ℕ or ℤ.
		Case("EmbeddedSquares","λ(p:ℕ).μ(f:ℕ→ℕ).λ(n:ℕ).if n=0 then p else f(n sub 1)^2+2*f(n sub 1)","λ(p:ℕ). λ(n:ℕ). (p+1)^(2^n)-1"),
		Case("EmbeddedSquare","μ(f:ℕ→ℕ).λ(n:ℕ).if n=0 then 2 else f(n sub 1)^2","λ(n:ℕ). 2^(2^n)"),
		Case("EmbeddedLucas","μ(f:ℕ→ℤ).λ(n:ℕ).if n=0 then 3 else f(n sub 1)^2-2","λ(n:ℕ). floor((-1/2·sqrt(5)+3/2)^(2^n)+(1/2·sqrt(5)+3/2)^(2^n))"),
		// Recursions whose values come back.
		Case("CycleGiven","λ(p:𝔹).μ(f:ℕ→𝔹).λ(n:ℕ).if n=0 then true else p∧f(n sub 1)","λ(p:𝔹). λ(n:ℕ). p∨n=0"),
		Case("CycleTwo","λ(p:𝔹).μ(f:ℕ→𝔹).λ(n:ℕ).if n=0 then true else ¬(p∧f(n sub 1))","λ(p:𝔹). λ(n:ℕ). ¬p∨n=2·divN(n,2)"),
		Case("CycleFromThree","μ(f:ℕ→𝔹).λ(n:ℕ).if n=0 then false else f(n sub 1)∨n=3","λ(n:ℕ). 3≤n"),
		Case("CycleUpToSeven","μ(f:ℕ→𝔹).λ(n:ℕ).if n=0 then true else n≤7∧f(n sub 1)","λ(n:ℕ). n≤7"),
		Case("CycleBroken","μ(f:ℕ→𝔹).λ(n:ℕ).if n=0 then false else (f(n sub 1)≠(n≤5))","λ(n:ℕ). n=1∨3≤n∧n≠4"),
		Case("CycleExchanged","μ(f:ℕ→𝔹×𝔹).λ(n:ℕ).if n=0 then (true,false) else (get(f(n sub 1),1),get(f(n sub 1),0))","λ(n:ℕ). (if n=2·divN(n,2) then (true,false) else (false,true))"),
		Case("CycleTwoBefore","λ(a:𝔹).λ(b:𝔹).μ(f:ℕ→𝔹).λ(n:ℕ).if n=0 then a else if n=1 then b else f(n sub 1)∧f(n sub 2)","λ(a:𝔹). λ(b:𝔹). λ(n:ℕ). a∧b∨(a∧n=0∨b∧n=1)"),
		Case("CycleRemainder","μ(f:ℕ→ℕ).λ(n:ℕ).if n=0 then 1 else (3*f(n sub 1)+1) sub 5*divN(3*f(n sub 1)+1,5)","λ(n:ℕ). ([n=4·divN(n,4)]+[n≠4·divN(n,4)]·([n≤4·divN(n,4)+1]·4+[4·divN(n,4)+1<n∧n≤4·divN(n,4)+2]·3):ℕ)"),
		Case("CycleCounter","μ(f:ℕ→ℕ).λ(n:ℕ).if n=0 then 0 else if f(n sub 1)=2 then 0 else f(n sub 1)+1","λ(n:ℕ). ([n≠3·divN(n,3)]·([n≤3·divN(n,3)+1]+[3·divN(n,3)+1<n]·2):ℕ)"),
		Case("CycleDefined","μ(f:ℕ→ℕ).λ(n:ℕ).if n=0 then 7 else if f(n sub 1)=1 then 1 else divN(f(n sub 1),2)","λ(n:ℕ). ([n=0]·7+[n≠0]·([n≤1]·3+[2≤n]):ℕ)"),
		// One whose values grow.
		Case("CycleKept","μ(f:ℕ→ℕ).λ(n:ℕ).if n=0 then 3 else f(n sub 1)*f(n sub 1)+1","μ(f:ℕ→ℕ). λ(n:ℕ). [n=0]·3+[n≠0]·(f(n sub 1)^2+1)"),
		// The first values of a recursion are read for one that comes back while they stay small.
		Case("GrowingValues","λ(p:ℝ).μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then p else f(n sub 1)^2+p","λ(p:ℝ). μ(f:ℕ→ℝ). λ(n:ℕ). [n=0]·p+[n≠0]·(f(n sub 1)^2+p)"),
		// Recursions on tuples that a constant satisfies.
		Case("ConstantStates","λ(p:ℝ).μ(f:ℕ→ℕ→ℝ).λ(m:ℕ).λ(n:ℕ).if m=0 then 1 else if n=0 then 1 else p*f(m sub 1)(n)+(1-p)*f(m)(n sub 1)","λ(p:ℝ). λ(m:ℕ). λ(n:ℕ). (1:ℝ)"),
		Case("ConstantThree","μ(f:ℕ→ℕ→ℕ→ℚ).λ(k:ℕ).λ(m:ℕ).λ(n:ℕ).if k=0 then 2 else if m=0 then 2 else if n=0 then 2 else f(k sub 1)(m)(n)/3+f(k)(m sub 1)(n)/3+f(k)(m)(n sub 1)/3","λ(k:ℕ). λ(m:ℕ). λ(n:ℕ). (2:ℚ)"),
		Case("ConstantProduct","μ(f:ℕ→ℕ→ℕ).λ(m:ℕ).λ(n:ℕ).if m=0 then 1 else if n=0 then 1 else f(m sub 1)(n)*f(m)(n sub 1)","λ(m:ℕ). λ(n:ℕ). 1"),
		Case("ChoiceRecursion","λ(x:ℝ).μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then x else if f(n sub 1)<2 then 2 else f(n sub 1)","λ(x:ℝ). λ(n:ℕ). [n=0]·x+[n≠0]·max(x,2)"),
		// Sums of the lesser and the greater of two values, and of absolute values.
		Case("TurningGreater","λ(n:ℕ).∑(x:ℕ).[x<n]*max(x,3)","λ(n:ℕ). (3·floorN(min(n,4))+floorN(n-4)·(1/2·floorN(n-4)+7/2):ℝ)"),
		Case("TurningSeries","∑(x:ℕ).(1/2)^x*min(x,4)","15/8"),
		Case("TurningAbsolute","λ(n:ℕ).∑(x:ℕ).[x<n]*abs((x:ℝ)-3)","λ(n:ℕ). (floorN(n-3)·(1/2·floorN(n-3)-1/2)+floorN(min(n,3))·(-1/2·floorN(min(n,3))+7/2):ℝ)"),
		// Sums of products with a difference of naturals.
		Case("SpreadProduct","λ(n:ℕ).∑(x:ℕ).[x<n]*((n sub x)*x:ℝ)","λ(n:ℕ). (n·(1/6·n^2-1/6):ℝ)"),
		Case("SpreadGreater","λ(n:ℕ).∑(x:ℕ).∑(y:ℕ).[x<n]*[y<n]*max(x,y)","λ(n:ℕ). (-1/2·n^2+2/3·n^3-1/6·n:ℝ)"),
		// Ways through a lattice.
		Case("LatticeWays","μ(f:ℕ→ℕ→ℕ).λ(m:ℕ).λ(n:ℕ).if m=0 then 1 else if n=0 then 1 else f(m sub 1)(n)+f(m)(n sub 1)","λ(m:ℕ). λ(n:ℕ). choose(m+n,n)"),
		Case("LatticePairs","μ(f:ℕ×ℕ→ℕ).λ(p:ℕ×ℕ).if get(p,0)=0 then 1 else if get(p,1)=0 then 1 else f((get(p,0) sub 1,get(p,1)))+f((get(p,0),get(p,1) sub 1))","λ(p:ℕ^2). choose((get(p,0))+(get(p,1)),get(p,1))"),
		Case("LatticeWeights","λ(a:ℝ).λ(b:ℝ).μ(f:ℕ→ℕ→ℝ).λ(m:ℕ).λ(n:ℕ).if m=0 then b^n else if n=0 then a^m else a*f(m sub 1)(n)+b*f(m)(n sub 1)","λ(a:ℝ). λ(b:ℝ). λ(m:ℕ). λ(n:ℕ). choose(m+n,n)·a^m·b^n"),
		Case("LatticeEdges","μ(f:ℕ→ℕ→ℚ).λ(m:ℕ).λ(n:ℕ).if m=0 then (if n=0 then 3 else f(0)(n sub 1)/2) else if n=0 then f(m sub 1)(0)/3 else f(m sub 1)(n)/3+f(m)(n sub 1)/2","λ(m:ℕ). λ(n:ℕ). 3·choose(m+n,n)·(1/2)^n·(1/3)^m"),
		Case("LatticeSigned","μ(f:ℕ→ℕ→ℤ).λ(m:ℕ).λ(n:ℕ).if m=0 then 1 else if n=0 then (-1)^m else f(m)(n sub 1)-f(m sub 1)(n)","λ(m:ℕ). λ(n:ℕ). choose(m+n,n)·(-1)^m"),
		// The first of two sides to win a number of rounds, and other sums over the ways to an edge.
		Case("EdgesFirst","λ(p:ℝ).μ(f:ℕ→ℕ→ℝ).λ(m:ℕ).λ(n:ℕ).if m=0 then 1 else if n=0 then 0 else p*f(m sub 1)(n)+(1-p)*f(m)(n sub 1)","λ(p:ℝ). λ(m:ℕ). λ(n:ℕ). [m≠0]·(∑(x:ℕ). [x<n]·(choose((m sub 1)+x,x)·p^m·(-p+1)^x))+[m=0]"),
		Case("EdgesKept","μ(f:ℕ→ℕ→ℕ).λ(m:ℕ).λ(n:ℕ).if m=0 then 1 else if n=0 then 2 else f(m sub 1)(n)+f(m)(n sub 1)","λ(m:ℕ). λ(n:ℕ). [m=0]+[m≠0]·([n=0]·2+[n≠0]·(floorN(n·choose((m sub 1)+n,n)·m⁻¹)+floorN(choose((m sub 1)+n,m)·(2·m)·n⁻¹)))",false),
		Case("EdgesValues","μ(f:ℕ→ℕ→ℚ).λ(m:ℕ).λ(n:ℕ).if n=0 then m else if m=0 then 0 else f(m sub 1)(n)/2+f(m)(n sub 1)/2","λ(m:ℕ). λ(n:ℕ). [n=0]·m+[n≠0]·(∑(x:ℕ). [x<m]·((1/2)^n·(1/2)^x·choose((n sub 1)+x,x)·(m-x)))"),
		Case("EdgesDraws","λ(m:ℕ).λ(n:ℕ).massD(weightD(λ(b:𝔹).[b],(μ(f:ℕ→ℕ→Distribution(𝔹)).λ(m:ℕ).λ(n:ℕ).if m=0 then δ(true) else if n=0 then δ(false) else addD(scaleD(1/2,f(m sub 1)(n)),scaleD(1/2,f(m)(n sub 1))))(m)(n)))","λ(m:ℕ). λ(n:ℕ). [m≠0]·(∑(x:ℕ). [x<n]·((choose((m sub 1)+x,x)·(1/2)^m·(1/2)^x:ℝ)))+[m=0]"),
		// Recursions with two complex roots.
		Case("ConjugateRoots","μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then 0 else if n=1 then 1 else 2*f(n sub 1)-2*f(n sub 2)","λ(n:ℕ). cimag((1+ⅈ)^n)"),
		Case("ConjugateUnits","μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then 1 else if n=1 then 0 else -f(n sub 2)","λ(n:ℕ). creal(ⅈ^n)"),
		Case("ConjugateRadicals","μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then 1 else if n=1 then 1 else f(n sub 1)-f(n sub 2)","λ(n:ℕ). 1/3·sqrt(3)·cimag((1/2·ⅈ·sqrt(3)+1/2)^n)+creal((1/2·ⅈ·sqrt(3)+1/2)^n)"),
		// Systems of three states and more whose matrix has a pair of complex roots.
		Case("RotatingOffset","μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then 0 else if n=1 then 1 else 2*f(n sub 1)-2*f(n sub 2)+1","λ(n:ℕ). -creal((1+ⅈ)^n)+cimag((1+ⅈ)^n)+1"),
		Case("RotatingThird","μ(f:ℕ→ℝ).λ(n:ℕ).if n<3 then n else 4*f(n sub 1)-6*f(n sub 2)+4*f(n sub 3)","λ(n:ℕ). cimag((1+ⅈ)^n)"),
		Case("RotatingRepeated","μ(f:ℕ→ℝ).λ(n:ℕ).if n<4 then n else 2*f(n sub 1)-2*f(n sub 2)+2*f(n sub 3)-f(n sub 4)","λ(n:ℕ). (n:ℝ)"),
		Case("RotatingRoots","μ(f:ℕ→ℝ).λ(n:ℕ).if n<4 then n else 5*f(n sub 1)-10*f(n sub 2)+10*f(n sub 3)-4*f(n sub 4)","λ(n:ℕ). 1/2·2^n+1/2·creal((1+ⅈ)^n)+1/2·cimag((1+ⅈ)^n)-1"),
		Case("RotatingNaturals","μ(f:ℕ→ℕ).λ(n:ℕ).if n<3 then 1 else f(n sub 1)+f(n sub 2)+2*f(n sub 3)","λ(n:ℕ). floorN(2/7·sqrt(3)·cimag((1/2·ⅈ·sqrt(3)-1/2)^n)+3/7·2^n+4/7·creal((1/2·ⅈ·sqrt(3)-1/2)^n))"),
		// Linear recursions with an offset that reads parameters.
		Case("OffsetFibonacci","λ(c:ℝ).μ(f:ℕ→ℝ).λ(n:ℕ).if n<2 then n else f(n sub 1)+f(n sub 2)+c","λ(c:ℝ). λ(n:ℕ). (c·(1/2)·sqrt(5)+c·(1/2)+1)·(1/5)·(1/2·sqrt(5)+1/2)^n·sqrt(5)+(c·(1/10)·sqrt(5)-c·(1/10)-1/5)·(-1/2·sqrt(5)+1/2)^n·sqrt(5)-c"),
		Case("OffsetNaturals","λ(c:ℕ).μ(f:ℕ→ℕ).λ(n:ℕ).if n<2 then n else 3*f(n sub 1)+c","λ(c:ℕ). λ(n:ℕ). floorN(-1/2·c+(1/6·c+1/3)·3^n)"),
		Case("OffsetCalls","λ(c:ℕ).μ(f:ℕ→ℕ).λ(n:ℕ).if n<2 then c else f(n sub 1)+2*f(n sub 2)+c","λ(c:ℕ). λ(n:ℕ). floorN(-1/2·c+c·2^n+1/2·c·(-1)^n)"),
		Case("OffsetSum","λ(c:ℝ).λ(d:ℝ).μ(f:ℕ→ℝ).λ(n:ℕ).if n<2 then c else 3*f(n sub 1)-2*f(n sub 2)+d+1","λ(c:ℝ). λ(d:ℝ). λ(n:ℕ). (-d-1)·n+(d+1)·2^n+c-d-1"),
		Case("OffsetRotating","λ(a:ℝ).μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then a else if n=1 then 1 else f(n sub 1)-f(n sub 2)+a","λ(a:ℝ). λ(n:ℕ). (-a+1)·(2/3)·sqrt(3)·cimag((1/2·ⅈ·sqrt(3)+1/2)^n)+a"),
		Case("ForcingFactor","λ(a:ℝ).λ(b:ℝ).λ(c:ℝ).μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then 1 else a*f(n sub 1)+c*b^(n sub 1)","λ(a:ℝ). λ(b:ℝ). λ(c:ℝ). λ(n:ℕ). [n≠0]·(c·([b≠a]·((-a^n+b^n)·(-a+b)⁻¹)+[b=a]·(n·b^(n sub 1))))+a^n"),
		Case("ForcingSquare","λ(p:ℝ).μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then 1 else 2*p*f(n sub 1)+2*p*(4*p^2)^(n sub 1)","λ(p:ℝ). λ(n:ℕ). [n≠0]·(2·p·([p≠0∧p≠1/2]·((-(2·p)^n+(4·p^2)^n)·(4·p^2-2·p)⁻¹)+[p=0∨p=1/2]·(n·(4·p^2)^(n sub 1))))+(2·p)^n"),
		Case("ReachedRecursion","λ(a:ℝ).λ(b:ℝ).λ(c:ℝ).μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then c else if n=1 then b else a*f(n sub 1)+f(n sub 2)","λ(a:ℝ). λ(b:ℝ). λ(c:ℝ). λ(n:ℕ). get((((((0:ℝ),(1:ℝ)),((1:ℝ),a))^n)@(c,b)),0)"),
		Case("StagesRecursion","λ(a:ℝ).λ(b:ℝ).μ(f:ℕ→ℝ^2).λ(n:ℕ).if n=0 then ((1:ℝ),(1:ℝ)) else (a*get(f(n sub 1),0)+get(f(n sub 1),1),b*get(f(n sub 1),1))","λ(a:ℝ). λ(b:ℝ). λ(n:ℕ). ([n≠0]·([b≠a]·((-a^n+b^n)·(-a+b)⁻¹)+[b=a]·(n·b^(n sub 1)))+a^n,b^n)"),
		// Rows that are products of powers of the values before.
		Case("MonomialCube","λ(x:ℝ).μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then x else 2*f(n sub 1)^3","λ(x:ℝ). λ(n:ℕ). 2^floorN(1/2·3^n-1/2)·x^(3^n)"),
		Case("MonomialFibonacci","λ(x:ℝ).λ(y:ℝ).μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then x else if n=1 then y else f(n sub 1)*f(n sub 2)","λ(x:ℝ). λ(y:ℝ). λ(n:ℕ). x^floorN((-1/10·sqrt(5)+1/2)·(1/2·sqrt(5)+1/2)^n+(1/10·sqrt(5)+1/2)·(-1/2·sqrt(5)+1/2)^n)·y^floorN(-1/5·(-1/2·sqrt(5)+1/2)^n·sqrt(5)+1/5·(1/2·sqrt(5)+1/2)^n·sqrt(5))"),
		Case("MonomialNumbers","μ(f:ℕ→ℚ).λ(n:ℕ).if n=0 then 1/3 else if n=1 then 1/2 else f(n sub 1)*f(n sub 2)","λ(n:ℕ). (1/3)^floorN((-1/10·sqrt(5)+1/2)·(1/2·sqrt(5)+1/2)^n+(1/10·sqrt(5)+1/2)·(-1/2·sqrt(5)+1/2)^n)·(1/2)^floorN(-1/5·(-1/2·sqrt(5)+1/2)^n·sqrt(5)+1/5·(1/2·sqrt(5)+1/2)^n·sqrt(5))"),
		Case("MonomialNaturals","μ(f:ℕ→ℕ).λ(n:ℕ).if n<2 then 2 else 3*f(n sub 1)*f(n sub 2)^2","λ(n:ℕ). 3^floorN(1/3·2^n+1/6·(-1)^n-1/2)·2^floorN(1/3·2^n+2/3·(-1)^n)·2^floorN(1/3·2^n-1/3·(-1)^n)"),
		Case("MonomialSquareBefore","λ(x:ℝ).μ(f:ℕ→ℝ).λ(n:ℕ).if n<2 then x else f(n sub 1)^2*f(n sub 2)^3","λ(x:ℝ). λ(n:ℕ). x^floorN(1/4·3^n-1/4·(-1)^n)·x^floorN(1/4·3^n+3/4·(-1)^n)"),
		Case("MonomialParameter","λ(p:ℝ).μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then 1 else f(n sub 1)^2*(p+p-p)","λ(p:ℝ). λ(n:ℕ). p^(2^n-1)"),
		Case("MonomialKept","λ(x:ℝ).μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then x else n*f(n sub 1)^3","λ(x:ℝ). μ(f:ℕ→ℝ). λ(n:ℕ). [n=0]·x+[n≠0]·(f(n sub 1)^3·n)"),
		// The greatest and the least of numbers that grow or fall along a recursion.
		Case("RunningGreatest","λ(x:ℝ).μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then x else max(f(n sub 1),n)","λ(x:ℝ). λ(n:ℕ). [n=0]·x+[n≠0]·max(x,n)"),
		Case("RunningLeast","λ(x:ℝ).μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then x else min(5-2*n,f(n sub 1))","λ(x:ℝ). λ(n:ℕ). [n=0]·x+[n≠0]·min(-2·n+5,x)"),
		Case("RunningFirst","λ(x:ℝ).μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then x else max(f(n sub 1),1/(n+1))","λ(x:ℝ). λ(n:ℕ). [n=0]·x+[n≠0]·max(x,1/2)"),
		Case("RunningNaturals","λ(k:ℕ).μ(f:ℕ→ℕ).λ(n:ℕ).if n=0 then k else if f(n sub 1)<n then n else f(n sub 1)","λ(k:ℕ). λ(n:ℕ). floorN(max(k,n))"),
		Case("RunningKept","λ(g:ℕ→ℝ).μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then g(0) else max(f(n sub 1),g(n))","λ(g:ℕ→ℝ). μ(f:ℕ→ℝ). λ(n:ℕ). [n=0]·g(0)+[n≠0]·max(f(n sub 1),g(n))"),
		Case("PoissonMean","λ(n:ℕ).massD(weightD(λ(x:ℕ).(x:ℝ),(μ(f:ℕ→Distribution(ℕ)).λ(n:ℕ).if n=0 then δ(0) else bindD(f(n sub 1),λ(x:ℕ).Λ(y:ℕ).∑(k:ℕ).exp(-2)*2^k/tgamma(k+1)*δ(x+k)[y]))(n)))","λ(n:ℕ). (2·n:ℝ)"),
		Case("PoissonSquare","λ(m:ℝ).λ(n:ℕ).massD(weightD(λ(x:ℕ).(x:ℝ)^2,(μ(f:ℕ→Distribution(ℕ)).λ(n:ℕ).if n=0 then δ(0) else bindD(f(n sub 1),λ(x:ℕ).Λ(y:ℕ).∑(k:ℕ).exp(-m)*m^k/tgamma(k+1)*δ(x+k)[y]))(n)))","λ(m:ℝ). λ(n:ℕ). (m^2·n+m)·n"),
		Case("WholeSums","μ(g:ℕ→ℕ).λ(n:ℕ).if n=0 then 0 else g(n sub 1)+(μ(f:ℕ→ℕ).λ(n:ℕ).if n=0 then 0 else f(n sub 1)+n)(n)","λ(n:ℕ). floorN(n·(n·(1/6·n+1/2)+1/3))"),
		Case("WholeStates","μ(f:ℕ→ℕ×ℕ).λ(n:ℕ).if n=0 then (0,0) else (get(f(n sub 1),0)+n,get(f(n sub 1),1)+get(f(n sub 1),0))","λ(n:ℕ). (floorN(n·(1/2·n+1/2)),floorN(n·(1/6·n^2-1/6)))"),
		Case("WholeDraws","μ(f:ℕ→Distribution(ℕ×ℕ)).λ(n:ℕ).if n=0 then δ((0,0)) else bindD(f(n sub 1),λ(p:ℕ×ℕ).δ((get(p,0)+n,get(p,1)+get(p,0))))","λ(n:ℕ). δ(floorN(n·(1/2·n+1/2)),floorN(n·(1/6·n^2-1/6)))"),
		Case("WholeProduct","λ(k:ℕ).λ(n:ℕ).∑(x:ℕ).[x<n]*(k*x*divN(x*(x+1),2))","λ(k:ℕ). λ(n:ℕ). floorN(n·(((1/8·k·n-1/12·k)·n-1/8·k)·n+1/12·k))"),
		Case("TruthSumsMaximum","λ(n:ℕ).λ(k:ℕ).massD(weightD(λ(x:ℕ).[x≤k],(μ(f:ℕ→Distribution(ℕ)).λ(n:ℕ).if n=0 then δ(0) else bindD(f(n sub 1),λ(x:ℕ).Λ(y:ℕ).∑(k:ℕ).(1/2)^(k+1)*δ(if x≤k then k else x)[y]))(n)))","λ(n:ℕ). λ(k:ℕ). ((-(1/2)^(k+1)+1)^n:ℝ)"),
		// Summands that multiply the same sum.
		Case("SharedSum","λ(n:ℕ).2*n*(∑(x:ℕ).[x<n]*(1/(x+1):ℝ))-4*n+2*(∑(x:ℕ).[x<n]*(1/(x+1):ℝ))","λ(n:ℕ). (∑(x:ℕ). [x<n]·(((x+1)⁻¹:ℝ)))·(2·n+2)-4·n"),
		Case("SharedSeries","λ(s:ℝ).λ(f:ℕ→ℝ).s*(∑(x:ℕ).f(x)*(1/2)^x)+(∑(x:ℕ).f(x)*(1/2)^x)*s^2","λ(s:ℝ). λ(f:ℕ→ℝ). (∑(x:ℕ). f(x)·(1/2)^x)·(s^2+s)"),
		Case("SharedSumNaturals","λ(f:ℕ→ℕ).λ(n:ℕ).(∑(x:ℕ).[x<n]*f(x))*n+(∑(x:ℕ).[x<n]*f(x))","λ(f:ℕ→ℕ). λ(n:ℕ). (∑(x:ℕ). [x<n]·(f(x)))·(n+1)"),
		Case("SharedKept","λ(f:ℕ→ℝ).λ(n:ℕ).f(n)*n+f(n)","λ(f:ℕ→ℝ). λ(n:ℕ). f(n)·n+f(n)"),
		Case("FractionsRecursion","μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then 0 else f(n sub 1)*(n+1)/n+2","λ(n:ℕ). 2·(∑(x:ℕ). [x<n]·(((x+2)⁻¹:ℝ)))·(n+1)"),
		Case("FractionsQuicksort","μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then 0 else (n sub 1)+2/n*∑(k:ℕ).[k<n]*f(k)","λ(n:ℕ). 2·(∑(x:ℕ). [x<n]·(((x+1)⁻¹:ℝ)))·(n+1)-4·n"),
		// Recursions on a counter and several accumulators, as the iterative Fibonacci numbers.
		Case("IteratedFibonacci","μ(f:ℕ→ℕ→ℕ→ℕ).λ(n:ℕ).λ(a:ℕ).λ(b:ℕ).if n=0 then a else f(n sub 1)(b)(a+b)","λ(n:ℕ). λ(a:ℕ). λ(b:ℕ). floorN((-1/10·sqrt(5)+1/2)·(1/2·sqrt(5)+1/2)^n+(1/10·sqrt(5)+1/2)·(-1/2·sqrt(5)+1/2)^n)·a+floorN(-1/5·(-1/2·sqrt(5)+1/2)^n·sqrt(5)+1/5·(1/2·sqrt(5)+1/2)^n·sqrt(5))·b"),
		Case("IteratedStart","λ(n:ℕ).(μ(f:ℕ→ℕ→ℕ→ℕ).λ(n:ℕ).λ(a:ℕ).λ(b:ℕ).if n=0 then a else f(n sub 1)(b)(a+b))(n)(0)(1)","λ(n:ℕ). floorN(-1/5·(-1/2·sqrt(5)+1/2)^n·sqrt(5)+1/5·(1/2·sqrt(5)+1/2)^n·sqrt(5))"),
		Case("IteratedSum","μ(f:ℕ→ℕ→ℕ→ℕ).λ(n:ℕ).λ(a:ℕ).λ(b:ℕ).if n=0 then b else f(n sub 1)(a+1)(b+a)","λ(n:ℕ). λ(a:ℕ). λ(b:ℕ). b+n·a+floorN(1/2·n^2-1/2·n)"),
		Case("IteratedReals","μ(f:ℕ→ℝ→ℝ→ℝ).λ(n:ℕ).λ(a:ℝ).λ(b:ℝ).if n=0 then b else f(n sub 1)(2*a)(b+a)","λ(n:ℕ). λ(a:ℝ). λ(b:ℝ). a·(2^n-1)+b"),
		Case("IteratedMixed","μ(f:ℕ→ℝ→ℕ→ℝ).λ(n:ℕ).λ(x:ℝ).λ(k:ℕ).if n=0 then x*k else f(n sub 1)(x/2+k)(k+1)","λ(n:ℕ). λ(x:ℝ). λ(k:ℕ). ((x-2·n+4)·(1/2)^n+4·n-4)·k+(x+4)·(n·(1/2)^n)+(-2·(1/2)^n+2)·k^2+2·n^2-4·n"),
		Case("IteratedDraws","μ(f:ℕ→ℕ→ℕ→Distribution(ℕ)).λ(n:ℕ).λ(a:ℕ).λ(b:ℕ).if n=0 then δ(b) else f(n sub 1)(a+1)(b+a)","λ(n:ℕ). λ(a:ℕ). λ(b:ℕ). δ(b+n·a+floorN(1/2·n^2-1/2·n))"),
		Case("IteratedKept","μ(f:ℕ→ℕ→ℕ→ℕ).λ(n:ℕ).λ(a:ℕ).λ(b:ℕ).if n=0 then b else f(n sub 1)(a+n)(b*a)","λ(n:ℕ). λ(a:ℕ). λ(b:ℕ). (μ(f:ℕ^3→ℕ). λ(p:ℕ^3). [(get(p,0))=0]·(get(p,2))+[(get(p,0))≠0]·f((get(p,0)) sub 1,(get(p,1))+(get(p,0)),(get(p,2))·(get(p,1))))(n,a,b)"),
		// Recursions on a counter and numbers whose rows are polynomials of these and of the values one below.
		Case("FamilyFibonacci","μ(f:ℕ→ℕ→ℕ→ℕ).λ(n:ℕ).λ(a:ℕ).λ(b:ℕ).if n=0 then a else f(n sub 1)(b)(a+b)","λ(n:ℕ). λ(a:ℕ). λ(b:ℕ). floorN((-1/10·sqrt(5)+1/2)·(1/2·sqrt(5)+1/2)^n+(1/10·sqrt(5)+1/2)·(-1/2·sqrt(5)+1/2)^n)·a+floorN(-1/5·(-1/2·sqrt(5)+1/2)^n·sqrt(5)+1/5·(1/2·sqrt(5)+1/2)^n·sqrt(5))·b"),
		Case("FamilyCounter","μ(f:ℕ→ℕ→ℕ→ℕ).λ(n:ℕ).λ(a:ℕ).λ(b:ℕ).if n=0 then b else f(n sub 1)(a+n)(b+a)","λ(n:ℕ). λ(a:ℕ). λ(b:ℕ). b+n·a+floorN(n·(1/3·n^2-1/3))"),
		Case("FamilyProducts","μ(f:ℕ→ℝ→ℝ→ℝ).λ(n:ℕ).λ(a:ℝ).λ(b:ℝ).if n=0 then a*b else f(n sub 1)(a+1)(b+2)","λ(n:ℕ). λ(a:ℝ). λ(b:ℝ). a·b+2·a·n+b·n+2·n^2"),
		Case("FamilyTwoCalls","μ(f:ℕ→ℝ→ℝ→ℝ).λ(n:ℕ).λ(a:ℝ).λ(b:ℝ).if n=0 then b else f(n sub 1)(a+1)(b+a)/2+f(n sub 1)(a)(b)/2","λ(n:ℕ). λ(a:ℝ). λ(b:ℝ). a·(1/2)·n+b+1/8·n^2-1/8·n"),
		Case("FamilyKept","μ(f:ℕ→ℕ→ℕ→ℕ).λ(n:ℕ).λ(a:ℕ).λ(b:ℕ).if n=0 then b else f(n sub 1)(a+n)(b*a)","λ(n:ℕ). λ(a:ℕ). λ(b:ℕ). (μ(f:ℕ^3→ℕ). λ(p:ℕ^3). [(get(p,0))=0]·(get(p,2))+[(get(p,0))≠0]·f((get(p,0)) sub 1,(get(p,1))+(get(p,0)),(get(p,2))·(get(p,1))))(n,a,b)"),
		Case("WholeBelowCountdown","λ(c:ℕ).λ(a:ℕ).λ(b:ℕ).(μ(X:ℕ→ℕ^2).λ(j:ℕ).if j=0 then (a,b) else (get(X(j sub 1),0)+(c sub j)+1,get(X(j sub 1),1)+get(X(j sub 1),0)))(c)","λ(c:ℕ). λ(a:ℕ). λ(b:ℕ). (divN(c+c^2,2)+a,floorN(b+c·(1/3·c^2-1/3)+c·a))",false),
		// Observations of random loops with several accumulators.
		Case("LoopStatesMean","λ(n:ℕ).massD(weightD(λ(x:ℝ).x,(μ(f:ℕ→ℝ→ℝ→Distribution(ℝ)).λ(n:ℕ).λ(a:ℝ).λ(b:ℝ).if n=0 then δ(b) else addD(scaleD(1/2,f(n sub 1)(a+1)(b+a)),scaleD(1/2,f(n sub 1)(a)(b))))(n)(0)(0)))","λ(n:ℕ). (1/8·n^2-1/8·n:ℝ)"),
		Case("LoopStatesMass","λ(p:ℝ).λ(n:ℕ).λ(a:ℕ).λ(b:ℕ).massD((μ(f:ℕ→ℕ→ℕ→Distribution(ℕ)).λ(n:ℕ).λ(a:ℕ).λ(b:ℕ).if n=0 then δ(b) else addD(scaleD(p,f(n sub 1)(a+1)(b+a)),scaleD(1-p,f(n sub 1)(a)(b+1))))(n)(a)(b))","λ(p:ℝ). λ(n:ℕ). λ(a:ℕ). λ(b:ℕ). (1:ℝ)"),
		Case("LoopStatesNaturals","λ(n:ℕ).λ(a:ℕ).λ(b:ℕ).massD(weightD(λ(x:ℕ).x,(μ(f:ℕ→ℕ→ℕ→Distribution(ℕ)).λ(n:ℕ).λ(a:ℕ).λ(b:ℕ).if n=0 then δ(b) else addD(scaleD(1/3,f(n sub 1)(a+1)(b+a)),scaleD(2/3,f(n sub 1)(a)(b+1))))(n)(a)(b)))","λ(n:ℕ). λ(a:ℕ). λ(b:ℕ). (1/3·a·n+b+1/18·n^2+11/18·n:ℝ)"),
		Case("LoopStatesUniform","λ(n:ℕ).massD(weightD(λ(x:ℝ).x,(μ(f:ℕ→ℝ→ℝ→Distribution(ℝ)).λ(n:ℕ).λ(a:ℝ).λ(b:ℝ).if n=0 then δ(b) else bindD(weightD(λ(u:ℝ).[0≤u∧u≤1],lebesgueD()),λ(u:ℝ).f(n sub 1)(a+u)(b+a)))(n)(0)(0)))","λ(n:ℕ). (n·(1/4·n-1/4):ℝ)"),
		// Recursions on tuples that start at a given tuple.
		Case("TupleStartPair","λ(x:ℕ^2).μ(F:ℕ→ℕ^2).λ(k:ℕ).if k=0 then x else (get(F(k sub 1),0)+1,get(F(k sub 1),1))","λ(x:ℕ^2). λ(k:ℕ). (k+(get(x,0)),get(x,1))"),
		Case("TupleStartCoupled","λ(x:ℝ^2).μ(F:ℕ→ℝ^2).λ(k:ℕ).if k=0 then x else (get(F(k sub 1),1),get(F(k sub 1),0)+get(F(k sub 1),1))","λ(x:ℝ^2). λ(k:ℕ). (((get(x,0))·(1/2·sqrt(5)-1/2)+(get(x,1)))·(1/5)·(1/2·sqrt(5)+1/2)^k·sqrt(5)+((get(x,0))·(1/2·sqrt(5)+1/2)-(get(x,1)))·(1/5)·(-1/2·sqrt(5)+1/2)^k·sqrt(5),((get(x,1))·(1/2)·sqrt(5)+(get(x,0))+(get(x,1))·(1/2))·(1/5)·(1/2·sqrt(5)+1/2)^k·sqrt(5)+((get(x,1))·(1/2)·sqrt(5)-(get(x,0))-(get(x,1))·(1/2))·(1/5)·(-1/2·sqrt(5)+1/2)^k·sqrt(5))",false),
		Case("TupleStartMixed","λ(x:ℝ×ℕ).μ(F:ℕ→ℝ×ℕ).λ(k:ℕ).if k=0 then x else (get(F(k sub 1),0)+get(F(k sub 1),1),get(F(k sub 1),1)+1)","λ(x:ℝ×ℕ). λ(k:ℕ). (((get(x,0))+k·(1/2·k-1/2)+k·(get(x,1)),(get(x,1))+k):ℝ×ℕ)"),
		Case("TupleStartValue","λ(g:ℕ→ℝ^2).λ(m:ℕ).μ(F:ℕ→ℝ^2).λ(k:ℕ).if k=0 then g(m) else (get(F(k sub 1),0)+1,get(F(k sub 1),1))","λ(g:ℕ→ℝ^2). λ(m:ℕ). λ(k:ℕ). ((get(g(m),0))+k,get(g(m),1))"),
		Case("TupleStartSum","λ(x:ℝ^2).λ(y:ℝ^2).μ(F:ℕ→ℝ^2).λ(k:ℕ).if k=0 then x else F(k sub 1)+y","λ(x:ℝ^2). λ(y:ℝ^2). λ(k:ℕ). ((get(x,0))+[k≠0]·((get(y,0))·k),(get(x,1))+[k≠0]·((get(y,1))·k))"),
		Case("TupleStartKept","λ(x:ℝ^2).μ(F:ℕ→ℝ^2).λ(k:ℕ).if k=0 then x else (get(F(k sub 1),0)*get(F(k sub 1),1)+1,get(F(k sub 1),0))","λ(x:ℝ^2). μ(F:ℕ→ℝ^2). λ(k:ℕ). (if k=0 then x else ((get(F(k sub 1),0))·(get(F(k sub 1),1))+1,get(F(k sub 1),0)))"),
		// Recursions on a counter and more that call themselves at two changes of the rest.
		Case("BothCallsPower","μ(f:ℕ→ℕ→ℝ).λ(n:ℕ).λ(a:ℕ).if n=0 then 2^a else f(n sub 1)(a+1)/2+f(n sub 1)(a)/2","λ(n:ℕ). λ(a:ℕ). (2^a·(3/2)^n:ℝ)"),
		Case("BothCallsFunction","λ(g:ℕ→ℝ).λ(p:ℝ).μ(f:ℕ→ℕ→ℝ).λ(n:ℕ).λ(a:ℕ).if n=0 then g(a) else p*f(n sub 1)(a+1)+(1-p)*f(n sub 1)(a)","λ(g:ℕ→ℝ). λ(p:ℝ). λ(n:ℕ). λ(a:ℕ). ∑(x:ℕ). [x<n+1]·(g(a+x)·choose(n,x)·p^x·(-p+1)^(n sub x))"),
		Case("BothCallsScale","μ(f:ℕ→ℝ→ℝ).λ(n:ℕ).λ(a:ℝ).if n=0 then exp(a) else f(n sub 1)(2*a)+f(n sub 1)(3*a)","λ(n:ℕ). λ(a:ℝ). ∑(x:ℕ). [x<n+1]·(choose(n,x)·exp(a)^(2^x·3^(n sub x)))"),
		Case("BothCallsStates","λ(g:ℕ→ℕ→ℝ).μ(f:ℕ→ℕ→ℕ→ℝ).λ(n:ℕ).λ(a:ℕ).λ(b:ℕ).if n=0 then g(a)(b) else f(n sub 1)(a+1)(b)+f(n sub 1)(a)(b+1)","λ(g:ℕ→ℕ→ℝ). λ(n:ℕ). λ(a:ℕ). λ(b:ℕ). ∑(x:ℕ). [x<n+1]·((g(x+a))((n sub x)+b)·choose(n,x))"),
		Case("BothCallsNaturals","μ(f:ℕ→ℕ→ℕ).λ(n:ℕ).λ(a:ℕ).if n=0 then 2^a else f(n sub 1)(a+1)+f(n sub 1)(a)","λ(n:ℕ). λ(a:ℕ). 2^a·3^n"),
		Case("BothCallsDraws","λ(n:ℕ).λ(a:ℕ).λ(k:ℕ).massD(weightD(λ(x:ℕ).[x=k],(μ(f:ℕ→ℕ→Distribution(ℕ)).λ(n:ℕ).λ(a:ℕ).if n=0 then δ(a) else addD(scaleD(1/2,f(n sub 1)(a+1)),scaleD(1/2,f(n sub 1)(a))))(n)(a)))","λ(n:ℕ). λ(a:ℕ). λ(k:ℕ). ([a≤k]·([k≤a+n]·(choose(n,k sub a)·(1/2)^n)):ℝ)"),
		Case("BothCallsMoment","λ(n:ℕ).λ(a:ℕ).massD(weightD(λ(x:ℕ).2^x,(μ(f:ℕ→ℕ→Distribution(ℕ)).λ(n:ℕ).λ(a:ℕ).if n=0 then δ(a) else addD(scaleD(1/2,f(n sub 1)(a+1)),scaleD(1/2,f(n sub 1)(a))))(n)(a)))","λ(n:ℕ). λ(a:ℕ). (2^a·(3/2)^n:ℝ)"),
		Case("BothCallsKept","λ(g:ℕ→ℝ).μ(f:ℕ→ℕ→ℝ).λ(n:ℕ).λ(a:ℕ).if n=0 then g(a) else f(n sub 1)(a+1)+f(n sub 1)(2*a)","λ(g:ℕ→ℝ). λ(n:ℕ). λ(a:ℕ). (μ(f:ℕ^2→ℝ). λ(p:ℕ^2). [(get(p,0))=0]·g(get(p,1))+[(get(p,0))≠0]·(f((get(p,0)) sub 1,(get(p,1))+1)+f((get(p,0)) sub 1,2·(get(p,1)))))(n,a)"),
		// Masses of recursions under powers of literal numbers and at 0.
		Case("LiteralWeightsNone","λ(m:ℕ).λ(p:ℝ).λ(n:ℕ).massD(weightD(λ(x:ℕ).[x=0],(μ(f:ℕ→Distribution(ℕ)).λ(n:ℕ).if n=0 then δ(m) else bindD(f(n sub 1),λ(z:ℕ).sumD(λ(k:ℕ).if k≤z then scaleD(choose(z,k)*p^k*(1-p)^(z sub k),δ(k)) else zeroD(ℕ))))(n)))","λ(m:ℕ). λ(p:ℝ). λ(n:ℕ). (-p^n+1)^m"),
		Case("LiteralWeightsHalf","λ(m:ℕ).λ(p:ℝ).λ(n:ℕ).massD(weightD(λ(x:ℕ).(1/2:ℝ)^x,(μ(f:ℕ→Distribution(ℕ)).λ(n:ℕ).if n=0 then δ(m) else bindD(f(n sub 1),λ(z:ℕ).sumD(λ(k:ℕ).if k≤z then scaleD(choose(z,k)*p^k*(1-p)^(z sub k),δ(k)) else zeroD(ℕ))))(n)))","λ(m:ℕ). λ(p:ℝ). λ(n:ℕ). (-1/2·p^n+1)^m"),
		Case("LiteralWeightsThree","λ(p:ℝ).λ(n:ℕ).massD(weightD(λ(x:ℕ).(3:ℝ)^x,(μ(f:ℕ→Distribution(ℕ)).λ(n:ℕ).if n=0 then δ(2) else bindD(f(n sub 1),λ(z:ℕ).sumD(λ(k:ℕ).if k≤z then scaleD(choose(z,k)*p^k*(1-p)^(z sub k),δ(k)) else zeroD(ℕ))))(n)))","λ(p:ℝ). λ(n:ℕ). (2·p^n+1)^2"),
		// The probability that n people have different birthdays in a year of m+1 days, where the parameter is embedded in the weights.
		Case("DifferentBirthdays","λ(m:ℕ).λ(n:ℕ).massD(weightD(λ(x:𝔹).[x],(μ(f:ℕ→Distribution(𝔹)).λ(n:ℕ).if n=0 then δ(true) else bindD(f(n sub 1),λ(b:𝔹).addD(scaleD((n sub 1)/(m+1),δ(false)),scaleD(1-(n sub 1)/(m+1),δ(b)))))(n)))","λ(m:ℕ). λ(n:ℕ). ∏(x<n). (-(m+1)⁻¹·x+1:ℝ)"),
		Case("DifferentBirthdaysNext","λ(m:ℕ).λ(n:ℕ).massD(weightD(λ(x:𝔹).[x],(μ(f:ℕ→Distribution(𝔹)).λ(n:ℕ).if n=0 then δ(true) else bindD(f(n sub 1),λ(b:𝔹).addD(scaleD(n/(m+1),δ(false)),scaleD(1-n/(m+1),δ(b)))))(n)))","λ(m:ℕ). λ(n:ℕ). ∏(x<n). (-(m+1)⁻¹·(x+1)+1:ℝ)"),
		Case("EmbeddedWeights","λ(m:ℕ).λ(n:ℕ).massD(weightD(λ(x:𝔹).[x],(μ(f:ℕ→Distribution(𝔹)).λ(n:ℕ).if n=0 then δ(true) else bindD(f(n sub 1),λ(b:𝔹).scaleD(n/(m+1),δ(b))))(n)))","λ(m:ℕ). λ(n:ℕ). ∏(x<n). ((m+1)⁻¹·(x+1):ℝ)"),
		// Moments through the weights that the kernels take one into: of a counter that counts with probability 2^-x, of walks in the plane, and of a player who doubles the stake.
		Case("ApproximateCounter","λ(n:ℕ).massD(weightD(λ(x:ℕ).(2:ℝ)^x,(μ(f:ℕ→Distribution(ℕ)).λ(n:ℕ).if n=0 then δ(0) else bindD(f(n sub 1),λ(c:ℕ).addD(scaleD((1/2)^c,δ(c+1)),scaleD(1-(1/2)^c,δ(c)))))(n)))","λ(n:ℕ). (n+1:ℝ)"),
		Case("ApproximateCounterSquare","λ(n:ℕ).massD(weightD(λ(x:ℕ).(4:ℝ)^x,(μ(f:ℕ→Distribution(ℕ)).λ(n:ℕ).if n=0 then δ(0) else bindD(f(n sub 1),λ(c:ℕ).addD(scaleD((1/2)^c,δ(c+1)),scaleD(1-(1/2)^c,δ(c)))))(n)))","λ(n:ℕ). (3/2·(n^2+n)+1:ℝ)"),
		Case("ApproximateCounterFiner","λ(n:ℕ).massD(weightD(λ(x:ℕ).4*((5/4:ℝ)^x-1),(μ(f:ℕ→Distribution(ℕ)).λ(n:ℕ).if n=0 then δ(0) else bindD(f(n sub 1),λ(c:ℕ).addD(scaleD((4/5)^c,δ(c+1)),scaleD(1-(4/5)^c,δ(c)))))(n)))","λ(n:ℕ). (n:ℝ)"),
		Case("PlanarWalkDistance","λ(n:ℕ).massD(weightD(λ(s:ℤ×ℤ).(get(s,0):ℝ)^2+(get(s,1):ℝ)^2,(μ(f:ℕ→Distribution(ℤ×ℤ)).λ(n:ℕ).if n=0 then δ((0,0)) else bindD(f(n sub 1),λ(s:ℤ×ℤ).addD(addD(scaleD(1/4,δ((get(s,0)+1,get(s,1)))),scaleD(1/4,δ((get(s,0)-1,get(s,1))))),addD(scaleD(1/4,δ((get(s,0),get(s,1)+1))),scaleD(1/4,δ((get(s,0),get(s,1)-1)))))))(n)))","λ(n:ℕ). (n:ℝ)"),
		Case("PlanarWalkProduct","λ(n:ℕ).massD(weightD(λ(s:ℤ×ℤ).(get(s,0)*get(s,1):ℝ),(μ(f:ℕ→Distribution(ℤ×ℤ)).λ(n:ℕ).if n=0 then δ((1,2)) else bindD(f(n sub 1),λ(s:ℤ×ℤ).addD(addD(scaleD(1/4,δ((get(s,0)+1,get(s,1)))),scaleD(1/4,δ((get(s,0)-1,get(s,1))))),addD(scaleD(1/4,δ((get(s,0),get(s,1)+1))),scaleD(1/4,δ((get(s,0),get(s,1)-1)))))))(n)))","λ(n:ℕ). (2:ℝ)"),
		Case("MartingaleSquare","λ(n:ℕ).massD(weightD(λ(s:ℤ×ℤ).(get(s,0):ℝ)^2,(μ(f:ℕ→Distribution(ℤ×ℤ)).λ(n:ℕ).if n=0 then δ((0,1)) else bindD(f(n sub 1),λ(s:ℤ×ℤ).addD(scaleD(1/3,δ((get(s,0)+get(s,1),1))),scaleD(2/3,δ((get(s,0)-get(s,1),2*get(s,1)))))))(n)))","λ(n:ℕ). (-8·(4/3)^n+6/5·(8/3)^n+1/9·n^2+14/9·n+34/5:ℝ)"),
		// Masses of recursions whose kernels multiply the weight by a number whose sign is not known.
		Case("WeighedRounds","λ(q:ℝ).λ(n:ℕ).massD((μ(f:ℕ→Distribution(𝔹)).λ(n:ℕ).if n=0 then δ(true) else bindD(f(n sub 1),λ(b:𝔹).scaleD(1-q,δ(b))))(n))","λ(q:ℝ). λ(n:ℕ). (-q+1)^n"),
		Case("WeighedRoundsIndexed","λ(q:ℝ).λ(n:ℕ).massD((μ(f:ℕ→Distribution(𝔹)).λ(n:ℕ).if n=0 then δ(true) else bindD(f(n sub 1),λ(b:𝔹).scaleD(1-n*q,δ(b))))(n))","λ(q:ℝ). λ(n:ℕ). ∏(x<n). -q·(x+1)+1"),
		Case("WeighedRoundsNatural","λ(m:ℕ).λ(n:ℕ).massD((μ(f:ℕ→Distribution(ℕ)).λ(n:ℕ).if n=0 then δ(0) else bindD(f(n sub 1),λ(b:ℕ).scaleD(n*m,δ(b))))(n))","λ(m:ℕ). λ(n:ℕ). m^n·tgamma(n+1)"),
		// Observations of recursions whose weights may be missing, as 1/m.
		Case("PartialWeightTrials","λ(m:ℝ).λ(n:ℕ).massD(weightD(λ(x:ℕ).(x:ℝ),(μ(f:ℕ→Distribution(ℕ)).λ(n:ℕ).if n=0 then δ(0) else bindD(f(n sub 1),λ(r:ℕ).addD(scaleD(1/m,δ(r+1)),scaleD(1-1/m,δ(r)))))(n)))","λ(m:ℝ). λ(n:{n:ℕ | m≠0∨n=0}). [n≠0]·(m⁻¹·n)"),
		Case("PartialWeightGiven","λ(m:ℝ).λ(n:ℕ).if 0<m then massD(weightD(λ(x:ℕ).(x:ℝ),(μ(f:ℕ→Distribution(ℕ)).λ(n:ℕ).if n=0 then δ(0) else bindD(f(n sub 1),λ(r:ℕ).addD(scaleD(1/m,δ(r+1)),scaleD(1-1/m,δ(r)))))(n))) else 0","λ(m:ℝ). λ(n:ℕ). [0<m]·(m⁻¹·n)"),
		Case("PartialWeightBirthdays","λ(m:ℕ).λ(n:ℕ).massD(weightD(λ(x:𝔹).[x],(μ(f:ℕ→Distribution(𝔹)).λ(n:ℕ).if n=0 then δ(true) else bindD(f(n sub 1),λ(b:𝔹).addD(scaleD((n sub 1)/m,δ(false)),scaleD(1-(n sub 1)/m,δ(b)))))(n)))","λ(m:ℕ). λ(n:ℕ). ∏(x<n). (-m⁻¹·x+1:ℝ)"),
		Case("PartialWeightMass","λ(m:ℝ).λ(n:ℕ).massD((μ(f:ℕ→Distribution(𝔹)).λ(n:ℕ).if n=0 then δ(true) else bindD(f(n sub 1),λ(b:𝔹).scaleD(1/m,δ(b))))(n))","λ(m:ℝ). λ(n:ℕ). [n≠0]·(guard(m≠0,(m⁻¹)^n))+[n=0]"),
		// The number of balls of a colour in an urn that a ball of the colour drawn is added to, from one of each colour and from one and two, and the rank of the first of the numbers seen.
		Case("UrnFromOneEach","λ(n:ℕ).λ(k:ℕ).massD(weightD(λ(x:ℕ).[x=k],(μ(f:ℕ→Distribution(ℕ)).λ(n:ℕ).if n=0 then δ(1) else bindD(f(n sub 1),λ(r:ℕ).addD(scaleD(r/(n+1),δ(r+1)),scaleD(1-r/(n+1),δ(r)))))(n)))","λ(n:ℕ). λ(k:ℕ). ([k≠0∧k≤n+1]·(n+1)⁻¹:ℝ)"),
		Case("UrnFromOneAndTwo","λ(n:ℕ).λ(k:ℕ).massD(weightD(λ(x:ℕ).[x=k],(μ(f:ℕ→Distribution(ℕ)).λ(n:ℕ).if n=0 then δ(1) else bindD(f(n sub 1),λ(r:ℕ).addD(scaleD(r/(n+2),δ(r+1)),scaleD(1-r/(n+2),δ(r)))))(n)))","λ(n:ℕ). λ(k:ℕ). ([k≠0∧k≤n+1]·(2·(n+1)⁻¹·(n+2)⁻¹·((n+1 sub k)+1)):ℝ)"),
		Case("RankAmongSeen","λ(n:ℕ).λ(k:ℕ).massD(weightD(λ(x:ℕ).[x=k],(μ(f:ℕ→Distribution(ℕ)).λ(n:ℕ).if n=0 then δ(0) else bindD(f(n sub 1),λ(r:ℕ).addD(scaleD((r+1)/(n+1),δ(r+1)),scaleD(1-(r+1)/(n+1),δ(r)))))(n)))","λ(n:ℕ). λ(k:ℕ). ([k≤n]·(n+1)⁻¹:ℝ)"),
		// And as a recursion on the probabilities.
		Case("WeightedTriangle","μ(f:ℕ×ℕ→ℝ).λ(s:ℕ×ℕ).if get(s,0)=0 then [get(s,1)=1] else (if get(s,1)=0 then 0 else (get(s,1)-1)/(get(s,0)+1)*f((get(s,0) sub 1,get(s,1) sub 1)))+(1-get(s,1)/(get(s,0)+1))*f((get(s,0) sub 1,get(s,1)))","λ(s:ℕ^2). ([(get(s,1))≠0∧(get(s,1))≤(get(s,0))+1]·((get(s,0))+1)⁻¹:ℝ)"),
		// Sums and recursions whose terms are polynomials times factorials, binomial coefficients, powers and inverses of these, by Gosper's polynomial.
		Case("SumFactorialMultiple","λ(n:ℕ).∑(k:ℕ).[k<n]*(k*tgamma(k+1))","λ(n:ℕ). tgamma(n+1)-1"),
		Case("RecursionFactorialMultiple","μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then 0 else f(n sub 1)+n*tgamma(n+1)","λ(n:ℕ). tgamma(n+2)-1"),
		Case("SumInverseFactorial","λ(n:ℕ).∑(k:ℕ).[k<n]*(k/tgamma(k+2))","λ(n:ℕ). 1-tgamma(n+1)⁻¹"),
		Case("SumCentralBinomial","λ(n:ℕ).∑(k:ℕ).[k<n]*(choose(2*k,k)/(4:ℝ)^k)","λ(n:ℕ). (choose(2·n,n)·(2·n)·(1/4)^n:ℝ)",false),
		Case("SumIndexTimesBinomial","λ(m:ℕ).λ(n:ℕ).∑(k:ℕ).[k<n]*(k*choose(k,m):ℝ)","λ(m:ℕ). λ(n:ℕ). (choose(n,m)·(m+m·n^2+n^2-n·m-n-m^2·n)·(m^2+3·m+2)⁻¹:ℝ)",false),
		Case("SumAlternatingRow","λ(m:ℕ).λ(n:ℕ).∑(k:ℕ).[k<n]*((-1:ℝ)^k*choose(m+1,k))","λ(m:ℕ). λ(n:ℕ). (-choose(m+1,n)·n·(-1)^n·(m+1)⁻¹:ℝ)",false),
		Case("SumPowerOverProduct","λ(n:ℕ).∑(k:ℕ).[k<n]*(k*(2:ℝ)^k/((k+1)*(k+2)))","λ(n:ℕ). (2^n·(n+1)⁻¹-1:ℝ)"),
		// And down a column of Pascal's triangle.
		Case("SumColumn","λ(n:ℕ).λ(k:ℕ).∑(j:ℕ).[j≤k]*choose(j,n)","λ(n:ℕ). λ(k:ℕ). choose(k+1,n+1)"),
		Case("SumDiagonal","λ(n:ℕ).λ(k:ℕ).∑(j:ℕ).[j≤k]*choose(n+j,j)","λ(n:ℕ). λ(k:ℕ). choose(k+1+n,n+1)"),
		Case("RecursionColumn","λ(m:ℕ).μ(f:ℕ→ℕ).λ(n:ℕ).if n=0 then 0 else f(n sub 1)+choose(n,m+1)","λ(m:ℕ). λ(n:ℕ). choose(n+1,m+2)"),
		// Sums over the pairs of naturals, whose bounds and terms read the components.
		Case("SumPairPoint","λ(m:ℕ). λ(s:ℕ^2). ∑(j:ℕ). [j<(get(s,1))]·([m=j]·(j+1)⁻¹:ℝ)","λ(m:ℕ). λ(s:ℕ^2). ([m<(get(s,1))]·(m+1)⁻¹:ℝ)"),
		Case("SumPairBoth","λ(s:ℕ^2). ∑(j:ℕ). [j<(get(s,1))+1]·([j=(get(s,0))]·(j+1)⁻¹:ℝ)","λ(s:ℕ^2). ([(get(s,0))≤(get(s,1))]·((get(s,0))+1)⁻¹:ℝ)"),
		Case("SumPairNested","λ(s:ℕ^2). λ(m:ℕ). ∑(j:ℕ). [j<(get(s,1))+1]·([j=m]·(j+1)⁻¹:ℝ)","λ(s:ℕ^2). λ(m:ℕ). ([m≤(get(s,1))]·(m+1)⁻¹:ℝ)"),
		Case("SumPairDiagonal","λ(s:ℕ^2). ∑(j:ℕ). [j<(get(s,1))+1]·choose(j+(get(s,0)),j)","λ(s:ℕ^2). choose((get(s,1))+1+(get(s,0)),(get(s,0))+1)"),
		// The probabilities of the points of random walks with geometric or Poisson steps.
		Case("StepsGeometric","λ(n:ℕ).λ(k:ℕ).massD(weightD(λ(x:ℕ).[x=k],(μ(f:ℕ→Distribution(ℕ)).λ(n:ℕ).if n=0 then δ(0) else bindD(f(n sub 1),λ(x:ℕ).sumD(λ(j:ℕ).scaleD((1/2)^(j+1),δ(x+j)))))(n)))","λ(n:ℕ). λ(k:ℕ). ([n≠0]·(choose(k+(n sub 1),k)·(1/2)^n·(1/2)^k)+[n=0∧k=0]:ℝ)"),
		Case("StepsPoisson","λ(n:ℕ).λ(k:ℕ).massD(weightD(λ(x:ℕ).[x=k],(μ(f:ℕ→Distribution(ℕ)).λ(n:ℕ).if n=0 then δ(0) else bindD(f(n sub 1),λ(x:ℕ).sumD(λ(j:ℕ).scaleD(exp(-1)/tgamma(j+1),δ(x+j)))))(n)))","λ(n:ℕ). λ(k:ℕ). tgamma(k+1)⁻¹·n^k·exp(-n)"),
		Case("StepsGeometricRate","λ(p:ℝ).λ(n:ℕ).λ(k:ℕ).massD(weightD(λ(x:ℕ).[x=k],(μ(f:ℕ→Distribution(ℕ)).λ(n:ℕ).if n=0 then δ(0) else bindD(f(n sub 1),λ(x:ℕ).sumD(λ(j:ℕ).scaleD(p*(1-p)^j,δ(x+j)))))(n)))","λ(p:ℝ). λ(n:ℕ). λ(k:ℕ). [n≠0]·(choose(k+(n sub 1),k)·p^n·(-p+1)^k)+[n=0∧k=0]"),
		Case("StepsPoissonRate","λ(l:ℝ).λ(n:ℕ).λ(k:ℕ).massD(weightD(λ(x:ℕ).[x=k],(μ(f:ℕ→Distribution(ℕ)).λ(n:ℕ).if n=0 then δ(0) else bindD(f(n sub 1),λ(x:ℕ).sumD(λ(j:ℕ).scaleD(exp(-l)*l^j/tgamma(j+1),δ(x+j)))))(n)))","λ(l:ℝ). λ(n:ℕ). λ(k:ℕ). tgamma(k+1)⁻¹·(l·n)^k·exp(-l·n)"),
		Case("StepsAboveZero","λ(n:ℕ).λ(k:ℕ).massD(weightD(λ(x:ℕ).[x=k],(μ(f:ℕ→Distribution(ℕ)).λ(n:ℕ).if n=0 then δ(0) else bindD(f(n sub 1),λ(x:ℕ).sumD(λ(j:ℕ).scaleD((1/2)^(j+1),δ(x+j+1)))))(n)))","λ(n:ℕ). λ(k:ℕ). ([n≠0]·([n≤k]·(choose((k sub n)+(n sub 1),k sub n)·(1/2)^k))+[n=0∧k=0]:ℝ)"),
		Case("StepsFromStart","λ(m:ℕ).λ(n:ℕ).λ(k:ℕ).massD(weightD(λ(x:ℕ).[x=k],(μ(f:ℕ→Distribution(ℕ)).λ(n:ℕ).if n=0 then δ(m) else bindD(f(n sub 1),λ(x:ℕ).sumD(λ(j:ℕ).scaleD((1/2)^(j+1),δ(x+j)))))(n)))","λ(m:ℕ). λ(n:ℕ). λ(k:ℕ). ([n≠0]·([m≤k]·(choose((k sub m)+(n sub 1),k sub m)·(1/2)^n·(1/2)^(k sub m)))+[n=0∧m=k]:ℝ)"),
		// Sums over the last step of such walks.
		Case("StepsSum","μ(f:ℕ→ℕ→ℝ).λ(n:ℕ).λ(k:ℕ).if n=0 then ([k=0]:ℝ) else ∑(j:ℕ).[j<k+1]*(f(n sub 1)(j)*(1/2)^(k sub j+1))","λ(n:ℕ). λ(k:ℕ). ([n≠0]·(choose(k+(n sub 1),k)·(1/2)^n·(1/2)^k)+[n=0∧k=0]:ℝ)"),
		Case("StepsSumTurned","λ(k:ℕ).λ(n:ℕ).(μ(q:(ℕ×ℕ)→ℝ).λ(s:ℕ×ℕ).if get(s,1)=0 then ([get(s,0)=0]:ℝ) else ∑(j:ℕ).[j<get(s,0)+1]*(q((j,get(s,1) sub 1))*(1/2)^(get(s,0) sub j+1)))((k,n))","λ(k:ℕ). λ(n:ℕ). ([n≠0]·(choose(k+(n sub 1),k)·(1/2)^k·(1/2)^n)+[n=0∧k=0]:ℝ)"),
		Case("StepsSumPoisson","λ(l:ℝ).μ(f:ℕ→ℕ→ℝ).λ(n:ℕ).λ(k:ℕ).if n=0 then ([k=0]:ℝ) else ∑(j:ℕ).[j<k+1]*(f(n sub 1)(j)*l^(k sub j)/tgamma(k sub j+1))","λ(l:ℝ). λ(n:ℕ). λ(k:ℕ). tgamma(k+1)⁻¹·(l·n)^k"),
		Case("StepsSumAnyStart","λ(g:ℕ→ℝ).μ(f:ℕ→ℕ→ℝ).λ(n:ℕ).λ(k:ℕ).if n=0 then g(k) else ∑(j:ℕ).[j<k+1]*(f(n sub 1)(j)*(1/2)^(k sub j+1))","λ(g:ℕ→ℝ). λ(n:ℕ). λ(k:ℕ). [n=0]·g(k)+[n≠0]·(∑(x:ℕ). [x<k+1]·(g(x)·choose((k sub x)+(n sub 1),k sub x)·(1/2)^n·(1/2)^(k sub x)))",false),
		Case("StepsSumStates","λ(g:ℕ→ℝ).(μ(q:(ℕ×ℕ)→ℝ).λ(s:ℕ×ℕ).if get(s,0)=0 then g(get(s,1)) else ∑(j:ℕ).[j<get(s,1)+1]*(q((get(s,0) sub 1,j))*(1/2)^(get(s,1) sub j+1)))","λ(g:ℕ→ℝ). λ(s:ℕ^2). [(get(s,0))=0]·g(get(s,1))+[(get(s,0))≠0]·(∑(x:ℕ). [x<(get(s,1))+1]·(g(x)·choose(((get(s,1)) sub x)+((get(s,0)) sub 1),(get(s,1)) sub x)·(1/2:ℝ)^(get(s,0))·(1/2:ℝ)^((get(s,1)) sub x)))"),
		// Finite sums up to one bound of multiples of the same terms.
		Case("AlikeSums","λ(f:ℕ→ℝ). λ(n:ℕ). (∑(x:ℕ). [x<n]·(-1*f(x)))+∑(x:ℕ). [x<n]·(f(x)*2)","λ(f:ℕ→ℝ). λ(n:ℕ). ∑(x:ℕ). [x<n]·(f(x))"),
		Case("AlikeSumsBeside","λ(f:ℕ→ℝ). λ(n:ℕ). n+((∑(x:ℕ). [x<n]·(-1*f(x)))+∑(x:ℕ). [x<n]·(f(x)*2))","λ(f:ℕ→ℝ). λ(n:ℕ). (∑(x:ℕ). [x<n]·(f(x)))+n"),
		Case("AlikeSumsProducts","λ(f:ℕ→ℝ). λ(g:ℕ→ℝ). λ(n:ℕ). (∑(x:ℕ). [x<n]·(f(x)*g(x)))+∑(x:ℕ). [x<n]·(3*g(x)*f(x))","λ(f:ℕ→ℝ). λ(g:ℕ→ℝ). λ(n:ℕ). 4·(∑(x:ℕ). [x<n]·(f(x)·g(x)))"),
		Case("AlikeSumsParameter","λ(f:ℕ→ℝ). λ(n:ℕ). λ(c:ℝ). (∑(x:ℕ). [x<n]·(c*f(x)))-c*∑(x:ℕ). [x<n]·f(x)","λ(f:ℕ→ℝ). λ(n:ℕ). λ(c:{c:ℝ | defined(∑(x:ℕ). [x<n]·(f(x)))}). (0:ℝ)"),
		Case("AlikeSumsCancel","λ(f:ℕ→ℝ). λ(n:ℕ). (∑(x:ℕ). [x<n]·(2*f(x)))-2*∑(x:ℕ). [x<n]·f(x)","λ(f:ℕ→ℝ). λ(n:{n:ℕ | defined(∑(x:ℕ). [x<n]·(f(x)))}). (0:ℝ)"),
		Case("AlikeSumsNaturals","λ(f:ℕ→ℕ). λ(n:ℕ). (∑(x:ℕ). [x<n]·(2*f(x)))+3*∑(x:ℕ). [x<n]·f(x)","λ(f:ℕ→ℕ). λ(n:ℕ). (∑(x:ℕ). [x<n]·(f(x)))·5"),
		Case("AlikeSumsParts","λ(f:ℕ→ℝ). λ(n:ℕ). (∑(x:ℕ). [x<n]·(f(x)+1))+∑(x:ℕ). [x<n]·(1-f(x))","λ(f:ℕ→ℝ). λ(n:{n:ℕ | defined(∑(x:ℕ). [x<n]·(f(x)))}). (2·n:ℝ)"),
		Case("AlikeSumsFactors","λ(f:ℕ→ℝ). λ(n:ℕ). λ(a:ℝ). λ(b:ℝ). (∑(x:ℕ). [x<n]·(a*f(x)))+∑(x:ℕ). [x<n]·(b*f(x))","λ(f:ℕ→ℝ). λ(n:ℕ). λ(a:ℝ). λ(b:ℝ). (∑(x:ℕ). [x<n]·(f(x)))·(a+b)"),
		Case("AlikeSumsRationals","λ(f:ℕ→ℚ). λ(n:ℕ). (∑(x:ℕ). [x<n]·(2*f(x)))-∑(x:ℕ). [x<n]·(f(x)/2)","λ(f:ℕ→ℚ). λ(n:ℕ). (∑(x:ℕ). [x<n]·(f(x)))·(3/2)"),
		Case("AlikeSumsIntegers","λ(f:ℕ→ℤ). λ(n:ℕ). (∑(x:ℕ). [x<n]·(2*f(x)))-3*∑(x:ℕ). [x<n]·f(x)","λ(f:ℕ→ℤ). λ(n:ℕ). -(∑(x:ℕ). [x<n]·(f(x)))"),
		Case("AlikeSumsIndex","λ(f:ℕ→ℝ). λ(n:ℕ). (∑(x:ℕ). [x<n]·(x*f(x)))+∑(x:ℕ). [x<n]·(2*x*f(x))","λ(f:ℕ→ℝ). λ(n:ℕ). 3·(∑(x:ℕ). [x<n]·(f(x)·x))"),
		// Uniform draws written as a number times a finite sum.
		Case("ScaledDrawMean","λ(n:ℕ).massD(weightD(λ(x:ℕ).(x:ℝ),(μ(f:ℕ→Distribution(ℕ)).λ(n:ℕ).if n=0 then δ(0) else bindD(scaleD((n:ℝ)⁻¹,rangeD(n,λ(i:ℕ).δ(i))),λ(i:ℕ).bindD(f(i),λ(a:ℕ).δ(a+1))))(n)))","λ(n:ℕ). ∑(x:ℕ). [x<n]·(((x+1)⁻¹:ℝ))"),
		Case("ScaledDrawFraction","λ(n:ℕ).massD(weightD(λ(x:ℕ).(x:ℝ),(μ(f:ℕ→Distribution(ℕ)).λ(n:ℕ).if n=0 then δ(0) else bindD(scaleD(1/(n:ℝ),rangeD(n,λ(i:ℕ).δ(i))),λ(i:ℕ).bindD(f(i),λ(a:ℕ).δ(a+1))))(n)))","λ(n:ℕ). ∑(x:ℕ). [x<n]·(((x+1)⁻¹:ℝ))"),
		Case("ScaledDrawSum","λ(n:ℕ).massD(weightD(λ(x:ℕ).(x:ℝ),(μ(f:ℕ→Distribution(ℕ)).λ(n:ℕ).if n=0 then δ(0) else bindD(scaleD(1/(n:ℝ),sumD(λ(k:ℕ).if k<n then δ(k) else zeroD(ℕ))),λ(i:ℕ).bindD(f(i),λ(a:ℕ).δ(a+1))))(n)))","λ(n:ℕ). ∑(x:ℕ). [x<n]·(((x+1)⁻¹:ℝ))"),
		Case("ScaledDrawAround","λ(n:ℕ).massD(weightD(λ(x:ℕ).(x:ℝ),(μ(f:ℕ→Distribution(ℕ)).λ(n:ℕ).if n=0 then δ(0) else scaleD((n:ℝ)⁻¹,rangeD(n,λ(i:ℕ).bindD(f(i),λ(a:ℕ).δ(a+1)))))(n)))","λ(n:ℕ). ∑(x:ℕ). [x<n]·(((x+1)⁻¹:ℝ))"),
		Case("ScaledDrawMass","λ(n:ℕ).massD((μ(f:ℕ→Distribution(ℕ)).λ(n:ℕ).if n=0 then δ(0) else bindD(scaleD((n:ℝ)⁻¹,rangeD(n,λ(i:ℕ).δ(i))),λ(i:ℕ).bindD(f(i),λ(a:ℕ).δ(a+1))))(n))","λ(n:ℕ). (1:ℝ)"),
		Case("ScaledDrawZero","λ(n:ℕ).massD(weightD(λ(x:ℕ).[x=0],(μ(f:ℕ→Distribution(ℕ)).λ(n:ℕ).if n=0 then δ(0) else bindD(scaleD(1/(n:ℝ),rangeD(n,λ(i:ℕ).δ(i))),λ(i:ℕ).f(i)))(n)))","λ(n:ℕ). (1:ℝ)"),
		Case("ScaledDrawTotal","λ(n:ℕ).massD(weightD(λ(x:ℕ).(x:ℝ),(μ(f:ℕ→Distribution(ℕ)).λ(n:ℕ).if n=0 then δ(0) else bindD(f(n sub 1),λ(a:ℕ).bindD(scaleD(1/(n:ℝ),rangeD(n,λ(i:ℕ).δ(i))),λ(i:ℕ).δ(a+i))))(n)))","λ(n:ℕ). (1/4·n^2-1/4·n:ℝ)"),
		// Sums that read a natural less one where that natural is not zero.
		Case("SuccessorDiagonal","λ(n:ℕ). λ(k:ℕ). [n≠0]·∑(x:ℕ). [x<k+1]·(choose(x+(n sub 1),x):ℝ)","λ(n:ℕ). λ(k:ℕ). ([n≠0]·choose(n+k,n):ℝ)"),
		Case("SuccessorTotals","μ(f:ℕ→ℕ→ℝ).λ(n:ℕ).λ(k:ℕ).if n=0 then (1:ℝ) else ∑(j:ℕ).[j<k+1]*f(n sub 1)(j)","λ(n:ℕ). λ(k:ℕ). (choose(n+k,n):ℝ)"),
		Case("SuccessorTotalsNaturals","μ(f:ℕ→ℕ→ℕ).λ(n:ℕ).λ(k:ℕ).if n=0 then 1 else ∑(j:ℕ).[j<k+1]*f(n sub 1)(j)","λ(n:ℕ). λ(k:ℕ). choose(n+k,n)"),
		Case("SuccessorTotalsIntegers","μ(f:ℕ→ℕ→ℤ).λ(n:ℕ).λ(k:ℕ).if n=0 then 1 else ∑(j:ℕ).[j<k+1]*f(n sub 1)(j)","λ(n:ℕ). λ(k:ℕ). (choose(n+k,n):ℤ)"),
		// Numbers under several tests.
		Case("SeveralTests","λ(n:ℕ). λ(k:ℕ). [n≠0]·([n≤k]·(choose((k sub n)+1+(n sub 1),(n sub 1)+1):ℝ))","λ(n:ℕ). λ(k:ℕ). ([n≠0]·choose(k,n):ℝ)"),
		Case("SeveralTestsTurned","λ(n:ℕ). λ(k:ℕ). [n≤k]·([n≠0]·(choose((k sub n)+1+(n sub 1),(n sub 1)+1):ℝ))","λ(n:ℕ). λ(k:ℕ). ([n≤k]·([n≠0]·choose(k,n)):ℝ)"),
		Case("SeveralTestsBelow","μ(f:ℕ→ℕ→ℕ).λ(n:ℕ).λ(k:ℕ).if n=0 then 1 else ∑(j:ℕ).[j<k]*f(n sub 1)(j)","λ(n:ℕ). λ(k:ℕ). choose(k,n)",false),
		// Tests that a binomial coefficient beside them makes.
		Case("ChosenTest","λ(n:ℕ). λ(k:ℕ). [k≤n]·choose(n,k)","λ(n:ℕ). λ(k:ℕ). choose(n,k)"),
		Case("ChosenTestFactor","λ(n:ℕ). λ(k:ℕ). [k≤n]·(choose(n,k)·(1/2)^n:ℝ)","λ(n:ℕ). λ(k:ℕ). (choose(n,k)·(1/2)^n:ℝ)"),
		Case("ChosenTestStrict","λ(n:ℕ). λ(k:ℕ). [k<n]·(choose(n,k+1):ℝ)","λ(n:ℕ). λ(k:ℕ). (choose(n,k+1):ℝ)"),
		Case("ChosenTestKept","λ(n:ℕ). λ(k:ℕ). [k≤n]·(choose(n,k)·(1/3)^(n sub k):ℝ)","λ(n:ℕ). λ(k:ℕ). ([k≤n]·(choose(n,k)·(1/3)^(n sub k)):ℝ)"),
		Case("ChosenTestParameter","λ(p:ℝ). λ(n:ℕ). λ(k:ℕ). [k≤n]·(p*(choose(n,k):ℝ))","λ(p:ℝ). λ(n:ℕ). λ(k:ℕ). p·choose(n,k)"),
		Case("ChosenTestPower","λ(p:ℝ). λ(n:ℕ). λ(k:ℕ). [k≤n]·((choose(n,k):ℝ)*p^k)","λ(p:ℝ). λ(n:ℕ). λ(k:ℕ). choose(n,k)·p^k"),
		Case("ChosenTestBelow","λ(m:ℕ). λ(n:ℕ). λ(k:ℕ). [k≤n]·(m*choose(n,k))","λ(m:ℕ). λ(n:ℕ). λ(k:ℕ). m·choose(n,k)"),
		// Series of polynomials of the index with parameters in their coefficients times a power.
		Case("SeriesParts","λ(k:ℕ). λ(b:ℕ). ∑(i:ℕ). (k+1)⁻¹*(1-(k+1)⁻¹)^i*(b+i:ℝ)","λ(k:ℕ). λ(b:ℕ). (k+b:ℝ)"),
		Case("SeriesPartsReal","λ(k:ℕ). λ(b:ℝ). ∑(i:ℕ). (k+1)⁻¹*(1-(k+1)⁻¹)^i*(b+i)","λ(k:ℕ). λ(b:ℝ). b+k"),
		Case("SeriesPartsFactor","λ(k:ℕ). λ(b:ℕ). ∑(i:ℕ). (k+1)⁻¹*(1-(k+1)⁻¹)^i*(b*i:ℝ)","λ(k:ℕ). λ(b:ℕ). (k·b:ℝ)"),
		Case("SeriesPartsRate","λ(k:ℕ). λ(b:ℕ). ∑(i:ℕ). (k/(k+1))^i*(b+i:ℝ)","λ(k:ℕ). λ(b:ℕ). ((k+b)·(k+1):ℝ)"),
		Case("SeriesPartsSquare","λ(k:ℕ). λ(b:ℕ). ∑(i:ℕ). (1-(k+1)⁻¹)^i*(b+i:ℝ)^2","λ(k:ℕ). λ(b:ℕ). (k+3·k^2+2·k^3+b^2+k·b^2+2·b·(k^2+k):ℝ)"),
		Case("SeriesPartsConverge","λ(r:ℝ). λ(b:ℝ). ∑(i:ℕ). r^i*(b+i)","λ(r:ℝ). λ(b:{b:ℝ | -1<r∧r<1}). (b+r·(-r+1)⁻¹)·(-r+1)⁻¹"),
		Case("SeriesPartsPoisson","λ(l:ℝ). λ(b:ℕ). ∑(i:ℕ). exp(-l)*l^i/tgamma(i+1)*(b+i:ℝ)","λ(l:ℝ). λ(b:ℕ). l+b"),
		// The mean of loops that start at a parameter, and of n of these one after the other.
		Case("SeriesPartsLoop","λ(p:ℝ). λ(b:ℕ). massD(weightD(λ(x:ℕ).(x:ℝ),μ(d:Distribution(ℕ)).addD(scaleD(p,δ(b)),scaleD(1-p,bindD(d,λ(a:ℕ).δ(a+1))))))","λ(p:ℝ). λ(b:{b:ℕ | 0≤p∧p≤1}). [p≠0]·(b+(-p+1)·p⁻¹)"),
		Case("SeriesPartsLoops","λ(k:ℕ).massD(weightD(λ(x:ℕ).(x:ℝ),(μ(f:ℕ→Distribution(ℕ)).λ(k:ℕ).if k=0 then δ(0) else bindD(f(k sub 1),λ(b:ℕ).(μ(d:Distribution(ℕ)).addD(scaleD((k+1)⁻¹,δ(b+1)),scaleD(1-((k+1)⁻¹:ℝ),bindD(d,λ(a:ℕ).δ(a+1)))))))(k)))","λ(k:ℕ). (1/2·k^2+3/2·k:ℝ)"),
		// A loop whose step runs an inner loop, with a point mass as its result.
		Case("NestedAscendingDrawn","λ(n:ℕ).(μ(f:ℕ×ℝ→Distribution(ℝ)).λ(p:ℕ×ℝ).if get(p,0)≥n then δ(get(p,1)) else f((get(p,0)+1,get(p,1)+(μ(g:ℕ×ℝ→ℝ).λ(q:ℕ×ℝ).if get(q,0)≥get(p,0) then get(q,1) else g((get(q,0)+1,get(q,1)+1)))((0,0)))))((0,0))","λ(n:ℕ). δ(n·(1/2·n-1/2):ℝ)"),
		// Walks on the naturals that go down by one at most, until they are at zero.
		Case("WalkFair","μ(f:ℕ→Distribution(ℕ)).λ(n:ℕ).if n=0 then δ(0) else addD(scaleD(1/2,f(n sub 1)),scaleD(1/2,f(n+1)))","λ(n:ℕ). δ(0)"),
		Case("WalkUp","μ(f:ℕ→Distribution(ℕ)).λ(n:ℕ).if n=0 then δ(0) else addD(scaleD(1/3,f(n sub 1)),scaleD(2/3,f(n+1)))","λ(n:ℕ). Λ(x:ℕ). if n=0 then δ(0)[x] else (1/2:ℝ)^n·δ(0)[x]"),
		Case("WalkDown","μ(f:ℕ→Distribution(ℕ)).λ(n:ℕ).if n=0 then δ(0) else addD(scaleD(1/3,f(n+1)),scaleD(2/3,f(n sub 1)))","λ(n:ℕ). δ(0)"),
		Case("WalkLazy","μ(f:ℕ→Distribution(ℕ)).λ(n:ℕ).if n=0 then δ(0) else addD(scaleD(1/5,f(n sub 1)),addD(scaleD(2/5,f(n)),scaleD(2/5,f(n+1))))","λ(n:ℕ). Λ(x:ℕ). if n=0 then δ(0)[x] else (1/2:ℝ)^n·δ(0)[x]"),
		Case("WalkByTwo","μ(f:ℕ→Distribution(ℕ)).λ(n:ℕ).if n=0 then δ(0) else addD(scaleD(1/2,f(n sub 1)),scaleD(1/2,f(n+2)))","λ(n:ℕ). Λ(x:ℕ). if n=0 then δ(0)[x] else (1/2·sqrt(5)-1/2)^n·δ(0)[x]"),
		Case("WalkKilled","μ(f:ℕ→Distribution(ℕ)).λ(n:ℕ).if n=0 then δ(7) else addD(scaleD(1/4,f(n sub 1)),scaleD(1/2,f(n+1)))","λ(n:ℕ). Λ(x:ℕ). if n=0 then δ(7)[x] else (-1/2·sqrt(2)+1)^n·δ(7)[x]"),
		Case("WalkDrawn","μ(f:ℕ→Distribution(ℕ)).λ(n:ℕ).if n=0 then δ(0) else bindD(addD(scaleD(1/3,δ(0)),scaleD(2/3,δ(2))),λ(d:ℕ).f((n sub 1)+d))","λ(n:ℕ). Λ(x:ℕ). if n=0 then δ(0)[x] else (1/2:ℝ)^n·δ(0)[x]"),
		Case("WalkTrue","μ(f:ℕ→Distribution(Bool)).λ(n:ℕ).if n=0 then δ(true) else addD(scaleD(2/5,f(n sub 1)),scaleD(3/5,f(n+1)))","λ(n:ℕ). Λ(x:𝔹). if n=0 then δ(true)[x] else (2/3:ℝ)^n·δ(true)[x]"),
		Case("WalkReal","λ(x:ℝ).μ(f:ℕ→Distribution(ℝ)).λ(n:ℕ).if n=0 then δ(log(x)) else addD(scaleD(1/4,f(n sub 1)),scaleD(3/4,f(n+1)))","λ(x:ℝ). λ(n:ℕ). Λ(x1:ℝ). if n=0 then δ(log(x))[x1] else (1/3:ℝ)^n·δ(log(x))[x1]"),
		Case("WalkChance","λ(k:ℕ).massD((μ(f:ℕ→Distribution(ℕ)).λ(n:ℕ).if n=0 then δ(0) else addD(scaleD(1/3,f(n sub 1)),scaleD(2/3,f(n+1))))(k))","λ(k:ℕ). ((1/2)^k:ℝ)"),
		Case("WalkCoin","λ(p:ℝ).μ(f:ℕ→Distribution(ℕ)).λ(n:ℕ).if n=0 then δ(0) else addD(scaleD(1-p,f(n sub 1)),scaleD(p,f(n+1)))","λ(p:ℝ). λ(n:ℕ). Λ(x:ℕ). if n=0 then δ(0)[x] else (guard(p≤1∧0≤p,Λ(x:ℕ). if p≤1/2 then δ(0)[x] else ((-p+1)·p⁻¹)^n·δ(0)[x]))[x]"),
		Case("WalkCoinChance","λ(p:{p:ℝ|0≤p∧p≤1}).λ(k:ℕ).massD((μ(f:ℕ→Distribution(ℕ)).λ(n:ℕ).if n=0 then δ(0) else addD(scaleD(p,f(n+1)),scaleD(1-p,f(n sub 1))))(k))","λ(p:{p:ℝ | 0≤p∧p≤1}). λ(k:ℕ). [k≠0]·([1/2<p]·((-p+1)·p⁻¹)^k+[p≤1/2])+[k=0]"),
		// Those that are over at any number and below, also on the integers.
		Case("WalkBarrier","μ(f:ℕ→Distribution(ℕ)).λ(n:ℕ).if n≤3 then δ(n) else addD(scaleD(1/3,f(n sub 1)),scaleD(2/3,f(n+1)))","λ(n:ℕ). Λ(x:ℕ). if n≤3 then δ(n)[x] else (1/2:ℝ)^(n sub 3)·δ(3)[x]"),
		Case("WalkInteger","μ(f:ℤ→Distribution(ℤ)).λ(n:ℤ).if n≤0 then δ(n) else addD(scaleD(1/2,f(n-1)),scaleD(1/2,f(n+1)))","λ(n:ℤ). δ([n≤0]·n)"),
		Case("WalkIntegerBarrier","μ(f:ℤ→Distribution(ℤ)).λ(n:ℤ).if n≤-3 then δ(n) else addD(scaleD(1/4,f(n-1)),scaleD(3/4,f(n+1)))","λ(n:ℤ). Λ(x:ℤ). if n≤-3 then δ(n)[x] else (1/3:ℝ)^floorN(n+3)·δ(-3)[x]"),
		Case("WalkIntegerTurned","μ(f:ℤ→Distribution(ℤ)).λ(n:ℤ).if 4≤n then addD(scaleD(1/4,f(n-1)),scaleD(3/4,f(n+1))) else δ(2*n)","λ(n:ℤ). Λ(x:ℤ). if n≤3 then δ(2·n)[x] else (1/3:ℝ)^floorN(n-3)·δ(6)[x]"),
		Case("WalkIntegerCoin","λ(p:ℝ).μ(f:ℤ→Distribution(ℤ)).λ(n:ℤ).if n≤0 then δ(n) else addD(scaleD(1-p,f(n-1)),scaleD(p,f(n+1)))","λ(p:ℝ). λ(n:ℤ). Λ(x:ℤ). if n≤0 then δ(n)[x] else (guard(p≤1∧0≤p,Λ(x:ℤ). if p≤1/2 then δ(0)[x] else ((-p+1)·p⁻¹)^floorN(n)·δ(0)[x]))[x]"),
		Case("RowsApart","λ(t:ℕ).μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then 0 else (f(n sub 1)*(t+n)+t)/(t+n)","λ(t:ℕ). λ(n:ℕ). ∑(x:ℕ). [x<n]·((t·(t+x+1)⁻¹:ℝ))"),
		Case("RowsApartSum","λ(t:ℕ).μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then 0 else (t+1)*(t+n)⁻¹+(n sub 1)*(t+n)⁻¹*f(n sub 1)+(t+1)*(t+n)⁻¹*f(n sub 1)","λ(t:ℕ). λ(n:ℕ). ∑(x:ℕ). [x<n]·(((t+1)·(t+x+1)⁻¹:ℝ))"),
		Case("RowsApartTuple","λ(t:ℕ).μ(f:ℕ→ℝ^2).λ(n:ℕ).if n=0 then (1,0) else (get(f(n sub 1),0),(t+n)⁻¹*((t+1)*get(f(n sub 1),0)+(t+n)*get(f(n sub 1),1)))","λ(t:ℕ). λ(n:ℕ). ((1:ℝ),∑(x:ℕ). [x<n]·(((t+1)·(t+x+1)⁻¹:ℝ)))"),
		// The mean number of tables of n guests, each of whom takes a new one with a chance (t+1)/(t+k) for the k-th.
		Case("RestaurantTables","λ(t:ℕ).λ(n:ℕ).massD(weightD(λ(x:ℕ).(x:ℝ),(μ(f:ℕ→Distribution(ℕ)).λ(n:ℕ).if n=0 then δ(0) else bindD(f(n sub 1),λ(a:ℕ).addD(scaleD((t+1)/(t+1+(n sub 1)),δ(a+1)),scaleD((n sub 1)/(t+1+(n sub 1)),δ(a)))))(n)))","λ(t:ℕ). λ(n:ℕ). ∑(x:ℕ). [x<n]·(((t+1)·(x+t+1)⁻¹:ℝ))"),
		// The mean of (1/3)^x for a sum of n numbers, each 1 more than a drawn one that has the weights (1/2)^j.
		Case("DrawnStepPower","λ(n:ℕ).massD(weightD(λ(x:ℕ).(1/3)^x,(μ(f:ℕ→Distribution(ℕ)).λ(n:ℕ).if n=0 then δ(0) else bindD(sumD(λ(j:ℕ).scaleD((1/2)^j,δ(j))),λ(j:ℕ).scaleD(1/2,bindD(f(n sub 1),λ(a:ℕ).δ(a+1+j)))))(n)))","λ(n:ℕ). ((1/5)^n:ℝ)"),
		// Sums of n waiting times with a chance p, for p in an interval, and guests of a restaurant with a positive rate.
		Case("WaitingSumMass","λ(p:{p:ℝ|0<p∧p≤1}).λ(n:ℕ).massD((μ(f:ℕ→Distribution(ℕ)).λ(n:ℕ).if n=0 then δ(0) else bindD(f(n sub 1),λ(b:ℕ).μ(d:Distribution(ℕ)).addD(scaleD(p,δ(b)),scaleD(1-p,bindD(d,λ(a:ℕ).δ(a+1))))))(n))","λ(p:{p:ℝ | 0<p∧p≤1}). λ(n:ℕ). (1:ℝ)"),
		Case("WaitingSumMean","λ(p:{p:ℝ|0<p∧p≤1}).λ(n:ℕ).massD(weightD(λ(x:ℕ).(x:ℝ),(μ(f:ℕ→Distribution(ℕ)).λ(n:ℕ).if n=0 then δ(0) else bindD(f(n sub 1),λ(b:ℕ).μ(d:Distribution(ℕ)).addD(scaleD(p,δ(b)),scaleD(1-p,bindD(d,λ(a:ℕ).δ(a+1))))))(n)))","λ(p:{p:ℝ | 0<p∧p≤1}). λ(n:ℕ). (-1+p⁻¹)·n"),
		Case("WaitingSumUpper","λ(p:{p:ℝ|0≤p∧p<1}).λ(n:ℕ).massD((μ(f:ℕ→Distribution(ℕ)).λ(n:ℕ).if n=0 then δ(0) else bindD(f(n sub 1),λ(b:ℕ).μ(d:Distribution(ℕ)).addD(scaleD(1-p,δ(b)),scaleD(p,bindD(d,λ(a:ℕ).δ(a+1))))))(n))","λ(p:{p:ℝ | 0≤p∧p<1}). λ(n:ℕ). (1:ℝ)"),
		Case("WaitingSumClosed","λ(p:{p:ℝ|0≤p∧p≤1}).λ(n:ℕ).massD((μ(f:ℕ→Distribution(ℕ)).λ(n:ℕ).if n=0 then δ(0) else bindD(f(n sub 1),λ(b:ℕ).μ(d:Distribution(ℕ)).addD(scaleD((1+p)/2,δ(b)),scaleD((1-p)/2,bindD(d,λ(a:ℕ).δ(a+1))))))(n))","λ(p:{p:ℝ | 0≤p∧p≤1}). λ(n:ℕ). (1:ℝ)"),
		Case("RestaurantMass","λ(t:{t:ℝ|0<t}).λ(n:ℕ).massD((μ(f:ℕ→Distribution(ℕ)).λ(n:ℕ).if n=0 then δ(0) else bindD(f(n sub 1),λ(a:ℕ).addD(scaleD(t/(t+(n sub 1)),δ(a+1)),scaleD((n sub 1)/(t+(n sub 1)),δ(a)))))(n))","λ(t:{t:ℝ | 0<t}). λ(n:ℕ). (1:ℝ)"),
		// Walks between 0 and a number at which they are over too: the chance to end at each.
		Case("RuinFair","λ(n:ℕ).massD(weightD(λ(x:Bool).[x],(μ(f:ℕ→Distribution(Bool)).λ(n:ℕ).if n=0 then δ(false) else if n=5 then δ(true) else addD(scaleD(1/2,f(n sub 1)),scaleD(1/2,f(n+1))))(n)))","λ(n:ℕ). ([5≤n]+[n≤4]·(1/5·n):ℝ)"),
		Case("RuinStart","massD(weightD(λ(x:Bool).[x],(μ(f:ℕ→Distribution(Bool)).λ(n:ℕ).if n=0 then δ(false) else if n=5 then δ(true) else addD(scaleD(1/2,f(n sub 1)),scaleD(1/2,f(n+1))))(3)))","3/5"),
		Case("RuinUp","λ(n:ℕ).massD(weightD(λ(x:Bool).[x],(μ(f:ℕ→Distribution(Bool)).λ(n:ℕ).if n=0 then δ(false) else if n=5 then δ(true) else addD(scaleD(1/3,f(n sub 1)),scaleD(2/3,f(n+1))))(n)))","λ(n:ℕ). [n≤4]·(-32/31·(1/2)^n+32/31)+[5≤n]·(1/2)^(n sub 5)"),
		Case("RuinDown","λ(n:ℕ).massD(weightD(λ(x:Bool).[x],(μ(f:ℕ→Distribution(Bool)).λ(n:ℕ).if n=0 then δ(false) else if n=5 then δ(true) else addD(scaleD(2/3,f(n sub 1)),scaleD(1/3,f(n+1))))(n)))","λ(n:ℕ). [5≤n]+[n≤4]·(1/31·2^n-1/31)"),
		Case("RuinLazy","λ(n:ℕ).massD(weightD(λ(x:Bool).[x],(μ(f:ℕ→Distribution(Bool)).λ(n:ℕ).if n=0 then δ(false) else if n=5 then δ(true) else addD(scaleD(1/4,f(n)),addD(scaleD(1/4,f(n sub 1)),scaleD(1/2,f(n+1)))))(n)))","λ(n:ℕ). [n≤4]·(-32/31·(1/2)^n+32/31)+[5≤n]·(1/2)^(n sub 5)"),
		Case("RuinBound","λ(N:ℕ).λ(n:ℕ).massD(weightD(λ(x:Bool).[x],(μ(f:ℕ→Distribution(Bool)).λ(n:ℕ).if n=0 then δ(false) else if N<n then δ(true) else addD(scaleD(1/2,f(n sub 1)),scaleD(1/2,f(n+1))))(n)))","λ(N:ℕ). λ(n:ℕ). ([n≤N]·(n·(N+1)⁻¹)+[N<n]:ℝ)"),
		Case("RuinValue","λ(n:ℕ).massD(weightD(λ(x:ℕ).(x:ℝ),(μ(f:ℕ→Distribution(ℕ)).λ(n:ℕ).if n=0 then δ(n) else if n=10 then δ(n) else addD(scaleD(1/2,f(n sub 1)),scaleD(1/2,f(n+1))))(n)))","λ(n:ℕ). min(n,10)"),
		Case("RuinStake","λ(n:ℕ).massD(weightD(λ(x:ℕ).(x:ℝ),(μ(f:ℕ→Distribution(ℕ)).λ(n:ℕ).if n=0∨10≤n then δ(n) else addD(scaleD(1/2,f(n sub 1)),scaleD(1/2,f(n+1))))(n)))","λ(n:ℕ). (n:ℝ)"),
		Case("RuinMass","λ(n:ℕ).massD((μ(f:ℕ→Distribution(Bool)).λ(n:ℕ).if n=0 then δ(false) else if n=5 then δ(true) else addD(scaleD(1/2,f(n sub 1)),scaleD(1/2,f(n+1))))(n))","λ(n:ℕ). (1:ℝ)"),
		Case("RuinCoin","λ(p:ℝ).λ(n:ℕ).massD(weightD(λ(x:Bool).[x],(μ(f:ℕ→Distribution(Bool)).λ(n:ℕ).if n=0 then δ(false) else if n=5 then δ(true) else addD(scaleD(1-p,f(n sub 1)),scaleD(p,f(n+1))))(n)))","λ(p:ℝ). λ(n:ℕ). [n≠0]·([n≤4]·(guard(p≤1∧0≤p,[p≠0]·([p≠1/2]·((-((-p+1)·p⁻¹)^n+1)·(1-(p^5)⁻¹·(-p+1)^5)⁻¹)+[p=1/2]·(1/5·n))))+[5≤n]·([6≤n]·(guard(p≤1∧0≤p,[1/2<p]·((-p+1)·p⁻¹)^(n sub 5)+[p≤1/2]))+[n≤5]))"),
		Case("RuinChance","λ(p:{p:ℝ|0<p∧p<1}).massD(weightD(λ(x:Bool).[x],(μ(f:ℕ→Distribution(Bool)).λ(n:ℕ).if n=0 then δ(false) else if n=3 then δ(true) else addD(scaleD(1-p,f(n sub 1)),scaleD(p,f(n+1))))(1)))","λ(p:{p:ℝ | 0<p∧p<1}). [p≠0]·([p≠1/2]·((2-p⁻¹)·(1-(p^3)⁻¹·(-p+1)^3)⁻¹)+[p=1/2]·(1/3))"),
		Case("AccumulatorAffine","μ(f:ℕ×ℝ→ℝ).λ(p:ℕ×ℝ).if get(p,0)=0 then get(p,1) else f((get(p,0) sub 1,2*get(p,1)+1))","λ(p:ℕ×ℝ). ((get(p,1))+1)·2^(get(p,0))-1"),
		Case("AccumulatorNatural","μ(f:ℕ×ℕ→ℕ).λ(p:ℕ×ℕ).if get(p,0)=0 then get(p,1) else f((get(p,0) sub 1,get(p,1)+2))","λ(p:ℕ^2). (get(p,1))+2·(get(p,0))"),
		Case("AccumulatorInteger","μ(f:ℕ×ℤ→ℤ).λ(p:ℕ×ℤ).if get(p,0)=0 then get(p,1) else f((get(p,0) sub 1,get(p,1)-3))","λ(p:ℕ×ℤ). (get(p,1))-3·(get(p,0))"),
		Case("AccumulatorRational","μ(f:ℕ×ℚ→ℚ).λ(p:ℕ×ℚ).if get(p,0)=0 then get(p,1) else f((get(p,0) sub 1,get(p,1)/3))","λ(p:ℕ×ℚ). (1/3)^(get(p,0))·(get(p,1))"),
		Case("AccumulatorComplex","μ(f:ℕ×ℂ→ℂ).λ(p:ℕ×ℂ).if get(p,0)=0 then get(p,1) else f((get(p,0) sub 1,ⅈ*get(p,1)))","λ(p:ℕ×ℂ). (get(p,1))·ⅈ^(get(p,0))"),
		Case("AccumulatorParameter","λ(c:ℝ).μ(f:ℕ×ℝ→ℝ).λ(p:ℕ×ℝ).if get(p,0)=0 then get(p,1) else f((get(p,0) sub 1,c*get(p,1)))","λ(c:ℝ). λ(p:ℕ×ℝ). (get(p,1))·c^(get(p,0))"),
		Case("AccumulatorBaseRow","μ(f:ℕ×ℝ→ℝ).λ(p:ℕ×ℝ).if get(p,0)=0 then get(p,1)+get(p,0) else f((get(p,0) sub 1,3*get(p,1)))","λ(p:ℕ×ℝ). (get(p,1))·3^(get(p,0))"),
		Case("AccumulatorConstantBase","μ(f:ℕ×ℝ→ℝ).λ(p:ℕ×ℝ).if get(p,0)=0 then 5 else f((get(p,0) sub 1,get(p,1)))","λ(p:ℕ×ℝ). (5:ℝ)"),
		Case("AccumulatorStepTest","μ(f:ℕ×ℝ→ℝ).λ(p:ℕ×ℝ).if get(p,0)≠0 then f((get(p,0) sub 1,get(p,1)+1)) else get(p,1)","λ(p:ℕ×ℝ). (get(p,1))+(get(p,0))"),
		Case("AccumulatorAtPoint","(μ(f:ℕ×ℝ→ℝ).λ(p:ℕ×ℝ).if get(p,0)=0 then get(p,1) else f((get(p,0) sub 1,2*get(p,1)+1)))((3,1))","15"),
		// A tail recursion on a counter and several accumulators at literal
		// accumulators is the base row at the values that the linear recursion
		// on vectors reaches from them, which the application reads.
		Case("AccumulatorsFibonacci","λ(m:ℕ).(μ(f:ℕ×ℝ×ℝ→ℝ).λ(p:ℕ×ℝ×ℝ).if get(p,0)=0 then get(p,1) else f((get(p,0) sub 1,get(p,2),get(p,1)+get(p,2))))((m,0,1))","λ(m:ℕ). -1/5·(-1/2·sqrt(5)+1/2)^m·sqrt(5)+1/5·(1/2·sqrt(5)+1/2)^m·sqrt(5)"),
		Case("AccumulatorsInteger","λ(m:ℕ).(μ(f:ℕ×ℤ×ℤ→ℤ).λ(p:ℕ×ℤ×ℤ).if get(p,0)=0 then get(p,1) else f((get(p,0) sub 1,get(p,2),get(p,1)+get(p,2))))((m,0,1))","λ(m:ℕ). floor(-1/5·(-1/2·sqrt(5)+1/2)^m·sqrt(5)+1/5·(1/2·sqrt(5)+1/2)^m·sqrt(5))"),
		Case("AccumulatorsSumCount","λ(m:ℕ).(μ(f:ℕ×ℝ×ℝ→ℝ).λ(p:ℕ×ℝ×ℝ).if get(p,0)=0 then get(p,1) else f((get(p,0) sub 1,get(p,1)+get(p,2),get(p,2)+1)))((m,0,0))","λ(m:ℕ). (1/2·m^2-1/2·m:ℝ)"),
		Case("AccumulatorsThree","λ(m:ℕ).(μ(f:ℕ×ℝ×ℝ×ℝ→ℝ).λ(p:ℕ×ℝ×ℝ×ℝ).if get(p,0)=0 then get(p,1) else f((get(p,0) sub 1,get(p,2),get(p,3),get(p,1)+get(p,2)+get(p,3))))((m,0,0,1))","λ(m:ℕ). get((((((0:ℝ),(0:ℝ),(1:ℝ)),((1:ℝ),(0:ℝ),(1:ℝ)),((0:ℝ),(1:ℝ),(1:ℝ)))^m)@((1:ℝ),(0:ℝ),(0:ℝ))),2)"),
		Case("AccumulatorsStepTest","λ(m:ℕ).(μ(f:ℕ×ℝ×ℝ→ℝ).λ(p:ℕ×ℝ×ℝ).if get(p,0)≠0 then f((get(p,0) sub 1,get(p,2),2*get(p,1)+get(p,2))) else get(p,2))((m,1,1))","λ(m:ℕ). (4/3·2^m-1/3·(-1)^m:ℝ)"),
		Case("AccumulatorsAtPoint","(μ(f:ℕ×ℝ×ℝ→ℝ).λ(p:ℕ×ℝ×ℝ).if get(p,0)=0 then get(p,1) else f((get(p,0) sub 1,get(p,2),get(p,1)+get(p,2))))((10,0,1))","55"),
		// A tail recursion that climbs its counter up to a bound is the base
		// row from the bound on, and below it the base row at the bound and the
		// accumulator that the recursion on one index reaches from the state
		// in as many steps as the counter is short of the bound. The update
		// may read the counter.
		Case("AscendingLiteral","μ(f:ℕ×ℝ→ℝ).λ(p:ℕ×ℝ).if get(p,0)≥5 then get(p,1) else f((get(p,0)+1,get(p,1)+get(p,0)))","λ(p:ℕ×ℝ). [(get(p,0))<5]·((get(p,1))+(5 sub (get(p,0)))·(1/2·(5 sub (get(p,0)))-1/2)+(get(p,0))·(5 sub (get(p,0))))+[5≤(get(p,0))]·(get(p,1))"),
		Case("AscendingSum","λ(m:ℕ).(μ(f:ℕ×ℝ→ℝ).λ(p:ℕ×ℝ).if get(p,0)≥m then get(p,1) else f((get(p,0)+1,get(p,1)+get(p,0))))((0,0))","λ(m:ℕ). (m·(1/2·m-1/2):ℝ)"),
		Case("AscendingSquares","λ(m:ℕ).(μ(f:ℕ×ℝ→ℝ).λ(p:ℕ×ℝ).if get(p,0)≥m then get(p,1) else f((get(p,0)+1,get(p,1)+get(p,0)*get(p,0))))((0,0))","λ(m:ℕ). (m·(m·(1/3·m-1/2)+1/6):ℝ)"),
		Case("AscendingBelow","λ(m:ℕ).(μ(f:ℕ×ℝ→ℝ).λ(p:ℕ×ℝ).if get(p,0)<m then f((get(p,0)+1,get(p,1)*2)) else get(p,1))((0,1))","λ(m:ℕ). (2^m:ℝ)"),
		Case("AscendingNatural","λ(m:ℕ).(μ(f:ℕ×ℕ→ℕ).λ(p:ℕ×ℕ).if get(p,0)≥m then get(p,1) else f((get(p,0)+1,get(p,1)+get(p,0))))((0,0))","λ(m:ℕ). floorN(m·(1/2·m-1/2))"),
		Case("AscendingNaturalBelow","λ(m:ℕ).(μ(f:ℕ×ℕ→ℕ).λ(p:ℕ×ℕ).if get(p,0)<m then f((get(p,0)+1,2*get(p,1)+1)) else get(p,1))((0,0))","λ(m:ℕ). 2^m-1"),
		Case("AscendingInteger","λ(m:ℕ).(μ(f:ℕ×ℤ→ℤ).λ(p:ℕ×ℤ).if get(p,0)≥m then get(p,1) else f((get(p,0)+1,get(p,1)-get(p,0))))((0,0))","λ(m:ℕ). floor(m·(-1/2·m+1/2))"),
		Case("AscendingRational","λ(m:ℕ).(μ(f:ℕ×ℚ→ℚ).λ(p:ℕ×ℚ).if get(p,0)≥m then get(p,1) else f((get(p,0)+1,get(p,1)/2)))((0,1))","λ(m:ℕ). (1/2)^m"),
		Case("AscendingComplex","λ(m:ℕ).(μ(f:ℕ×ℂ→ℂ).λ(p:ℕ×ℂ).if get(p,0)≥m then get(p,1) else f((get(p,0)+1,ⅈ*get(p,1))))((0,1))","λ(m:ℕ). ⅈ^m"),
		Case("AscendingBaseRow","λ(m:ℕ).(μ(f:ℕ×ℝ→ℝ).λ(p:ℕ×ℝ).if get(p,0)≥m then get(p,1)+get(p,0) else f((get(p,0)+1,get(p,1)+1)))((0,0))","λ(m:ℕ). (2·m:ℝ)"),
		Case("AscendingStart","λ(m:ℕ).(μ(f:ℕ×ℝ→ℝ).λ(p:ℕ×ℝ).if get(p,0)≥m then get(p,1) else f((get(p,0)+1,get(p,1)+get(p,0))))((2,0))","λ(m:ℕ). ([3≤m]·((m-2)·(1/2·m+1/2)):ℝ)"),
		Case("AscendingOffset","λ(m:ℕ).(μ(f:ℕ×ℝ→ℝ).λ(p:ℕ×ℝ).if get(p,0)≥m+1 then get(p,1) else f((get(p,0)+1,get(p,1)+1)))((0,0))","λ(m:ℕ). (m+1:ℝ)"),
		Case("AscendingOpen","λ(m:ℕ).μ(f:ℕ×ℝ→ℝ).λ(p:ℕ×ℝ).if get(p,0)≥m then get(p,1) else f((get(p,0)+1,get(p,1)+1))","λ(m:ℕ). λ(p:ℕ×ℝ). [(get(p,0))<m]·((get(p,1))+(m sub (get(p,0))))+[m≤(get(p,0))]·(get(p,1))"),
		Case("AscendingFree","μ(f:ℕ×ℝ→ℝ).λ(p:ℕ×ℝ).if get(p,0)≥n then get(p,1) else f((get(p,0)+1,get(p,1)*3))","λ(p:ℕ×ℝ). [(get(p,0))<n]·((get(p,1))·3^(n sub (get(p,0))))+[n≤(get(p,0))]·(get(p,1))"),
		Case("AscendingParameter","λ(m:ℕ).λ(c:ℝ).(μ(f:ℕ×ℝ→ℝ).λ(p:ℕ×ℝ).if get(p,0)≥m then get(p,1) else f((get(p,0)+1,c*get(p,1))))((0,1))","λ(m:ℕ). λ(c:ℝ). c^m"),
		Case("AscendingFactorial","λ(m:ℕ).(μ(f:ℕ×ℝ→ℝ).λ(p:ℕ×ℝ).if get(p,0)≥m then get(p,1) else f((get(p,0)+1,get(p,1)*(get(p,0)+1))))((0,1))","λ(m:ℕ). tgamma(m+1)"),
		Case("AscendingFactorialNatural","λ(m:ℕ).(μ(f:ℕ×ℕ→ℕ).λ(p:ℕ×ℕ).if get(p,0)≥m then get(p,1) else f((get(p,0)+1,get(p,1)*(get(p,0)+1))))((0,1))","λ(m:ℕ). floorN(tgamma(m+1))"),
		Case("NestedAscending","λ(n:ℕ).(μ(f:ℕ×ℝ→ℝ).λ(p:ℕ×ℝ).if get(p,0)≥n then get(p,1) else f((get(p,0)+1,get(p,1)+(μ(g:ℕ×ℝ→ℝ).λ(q:ℕ×ℝ).if get(q,0)≥get(p,0) then get(q,1) else g((get(q,0)+1,get(q,1)+1)))((0,0)))))((0,0))","λ(n:ℕ). (n·(1/2·n-1/2):ℝ)"),
		Case("NestedDescending","λ(n:ℕ).(μ(f:ℕ×ℝ→ℝ).λ(p:ℕ×ℝ).if get(p,0)=0 then get(p,1) else f((get(p,0) sub 1,get(p,1)+(μ(g:ℕ×ℝ→ℝ).λ(q:ℕ×ℝ).if get(q,0)=0 then get(q,1) else g((get(q,0) sub 1,get(q,1)+1)))((get(p,0),0)))))((n,0))","λ(n:ℕ). (n·(1/2·n+1/2):ℝ)"),
		Case("ThresholdFactorial","λ(m:ℕ).(μ(f:ℕ×ℝ→ℝ).λ(p:ℕ×ℝ).if get(p,0)≤1 then get(p,1) else f((get(p,0) sub 1,get(p,1)*get(p,0))))((m,1))","λ(m:ℕ). [2≤m]·(m·tgamma(m))+[m≤1]"),
		Case("ThresholdBelowTwo","λ(m:ℕ).(μ(f:ℕ×ℝ→ℝ).λ(p:ℕ×ℝ).if get(p,0)<2 then get(p,1) else f((get(p,0) sub 1,get(p,1)*get(p,0))))((m,1))","λ(m:ℕ). [2≤m]·(m·tgamma(m))+[m≤1]"),
		Case("ThresholdAboveOne","λ(m:ℕ).(μ(f:ℕ×ℝ→ℝ).λ(p:ℕ×ℝ).if get(p,0)>1 then f((get(p,0) sub 1,get(p,1)*get(p,0))) else get(p,1))((m,1))","λ(m:ℕ). [2≤m]·(m·tgamma(m))+[m≤1]"),
		Case("ThresholdFromTwo","λ(m:ℕ).(μ(f:ℕ×ℝ→ℝ).λ(p:ℕ×ℝ).if 2≤get(p,0) then f((get(p,0) sub 1,get(p,1)*get(p,0))) else get(p,1))((m,1))","λ(m:ℕ). [2≤m]·(m·tgamma(m))+[m≤1]"),
		Case("ThresholdSum","μ(f:ℕ×ℝ→ℝ).λ(p:ℕ×ℝ).if get(p,0)≤1 then get(p,1) else f((get(p,0) sub 1,get(p,1)+get(p,0)))","λ(p:ℕ×ℝ). [1<(get(p,0))]·((get(p,1))+((get(p,0)) sub 1)·(1/2·((get(p,0)) sub 1)+3/2))+[(get(p,0))≤1]·(get(p,1))"),
		Case("ThresholdBaseRow","μ(f:ℕ×ℝ→ℝ).λ(p:ℕ×ℝ).if get(p,0)≤2 then get(p,1)+get(p,0) else f((get(p,0) sub 1,2*get(p,1)))","λ(p:ℕ×ℝ). [2<(get(p,0))]·((get(p,1))·2^((get(p,0)) sub 2)+2)+[(get(p,0))≤2]·((get(p,1))+(get(p,0)))"),
		Case("ThresholdNatural","λ(m:ℕ).(μ(f:ℕ×ℕ→ℕ).λ(p:ℕ×ℕ).if get(p,0)≤1 then get(p,1) else f((get(p,0) sub 1,get(p,1)*get(p,0))))((m,1))","λ(m:ℕ). [m≤1]+[2≤m]·floorN(m·tgamma(m))"),
		Case("ThresholdInteger","μ(f:ℕ×ℤ→ℤ).λ(p:ℕ×ℤ).if get(p,0)≤3 then get(p,1) else f((get(p,0) sub 1,get(p,1)-get(p,0)))","λ(p:ℕ×ℤ). [(get(p,0))≤3]·(get(p,1))+[3<(get(p,0))]·((get(p,1))+floor(((get(p,0)) sub 3)·(-1/2·((get(p,0)) sub 3)-7/2)))"),
		Case("ThresholdAtPoint","(μ(f:ℕ×ℝ→ℝ).λ(p:ℕ×ℝ).if get(p,0)≤1 then get(p,1) else f((get(p,0) sub 1,get(p,1)*get(p,0))))((5,1))","120"),
		Case("AscendingAtPoint","(μ(f:ℕ×ℝ→ℝ).λ(p:ℕ×ℝ).if get(p,0)≥4 then get(p,1) else f((get(p,0)+1,get(p,1)*2+get(p,0))))((0,1))","27"),
		// A countdown whose update reads the counter and is affine in the
		// accumulator, U = α(c)·a+β(c), is the base row at counter zero and the
		// accumulator A(c)·a+D(c), for the product A(n) = A(n-1)·α(n) and the
		// sum D(n) = D(n-1)+A(n-1)·β(n), recursions on one index.
		Case("DescendingFactorial","μ(f:ℕ×ℝ→ℝ).λ(p:ℕ×ℝ).if get(p,0)=0 then get(p,1) else f((get(p,0) sub 1,get(p,1)*get(p,0)))","λ(p:ℕ×ℝ). (get(p,1))·tgamma((get(p,0))+1)"),
		Case("DescendingSum","μ(f:ℕ×ℝ→ℝ).λ(p:ℕ×ℝ).if get(p,0)=0 then get(p,1) else f((get(p,0) sub 1,get(p,1)+get(p,0)))","λ(p:ℕ×ℝ). (get(p,1))+(get(p,0))·(1/2·(get(p,0))+1/2)"),
		Case("DescendingSquares","μ(f:ℕ×ℝ→ℝ).λ(p:ℕ×ℝ).if get(p,0)=0 then get(p,1) else f((get(p,0) sub 1,get(p,1)+get(p,0)*get(p,0)))","λ(p:ℕ×ℝ). (get(p,1))+(get(p,0))·((get(p,0))·(1/3·(get(p,0))+1/2)+1/6)"),
		Case("DescendingPowers","μ(f:ℕ×ℝ→ℝ).λ(p:ℕ×ℝ).if get(p,0)=0 then get(p,1) else f((get(p,0) sub 1,get(p,1)+2^get(p,0)))","λ(p:ℕ×ℝ). (get(p,1))+2·2^(get(p,0))-2"),
		Case("DescendingShifted","μ(f:ℕ×ℝ→ℝ).λ(p:ℕ×ℝ).if get(p,0)=0 then get(p,1) else f((get(p,0) sub 1,get(p,1)*(get(p,0)+1)))","λ(p:ℕ×ℝ). (get(p,1))·((get(p,0))+1)·tgamma((get(p,0))+1)"),
		Case("DescendingAffine","μ(f:ℕ×ℝ→ℝ).λ(p:ℕ×ℝ).if get(p,0)=0 then get(p,1) else f((get(p,0) sub 1,2*get(p,1)+get(p,0)))","λ(p:ℕ×ℝ). ((get(p,1))+(get(p,0))-1)·2^(get(p,0))+1"),
		Case("DescendingNatural","μ(f:ℕ×ℕ→ℕ).λ(p:ℕ×ℕ).if get(p,0)=0 then get(p,1) else f((get(p,0) sub 1,get(p,1)*get(p,0)))","λ(p:ℕ^2). floorN(tgamma((get(p,0))+1))·(get(p,1))"),
		Case("DescendingInteger","μ(f:ℕ×ℤ→ℤ).λ(p:ℕ×ℤ).if get(p,0)=0 then get(p,1) else f((get(p,0) sub 1,get(p,1)-get(p,0)))","λ(p:ℕ×ℤ). (get(p,1))+floor((get(p,0))·(-1/2·(get(p,0))-1/2))"),
		Case("DescendingRational","μ(f:ℕ×ℚ→ℚ).λ(p:ℕ×ℚ).if get(p,0)=0 then get(p,1) else f((get(p,0) sub 1,get(p,1)+get(p,0)))","λ(p:ℕ×ℚ). (get(p,1))+(1/2·(get(p,0))+1/2)·(get(p,0))"),
		Case("DescendingComplex","μ(f:ℕ×ℂ→ℂ).λ(p:ℕ×ℂ).if get(p,0)=0 then get(p,1) else f((get(p,0) sub 1,ⅈ*get(p,1)+get(p,0)))","λ(p:ℕ×ℂ). ((get(p,1))-(1/2+1/2·ⅈ)·(get(p,0))-1/2·ⅈ)·ⅈ^(get(p,0))+1/2·ⅈ"),
		Case("DescendingStepTest","μ(f:ℕ×ℝ→ℝ).λ(p:ℕ×ℝ).if get(p,0)≠0 then f((get(p,0) sub 1,get(p,1)+get(p,0))) else get(p,1)","λ(p:ℕ×ℝ). (get(p,1))+(get(p,0))·(1/2·(get(p,0))+1/2)"),
		Case("DescendingBaseRow","μ(f:ℕ×ℝ→ℝ).λ(p:ℕ×ℝ).if get(p,0)=0 then 2*get(p,1)+1 else f((get(p,0) sub 1,get(p,1)*get(p,0)))","λ(p:ℕ×ℝ). 2·(get(p,1))·tgamma((get(p,0))+1)+1"),
		Case("DescendingParameter","λ(x:ℝ).μ(f:ℕ×ℝ→ℝ).λ(p:ℕ×ℝ).if get(p,0)=0 then get(p,1) else f((get(p,0) sub 1,x*get(p,1)+get(p,0)))","λ(x:ℝ). λ(p:ℕ×ℝ). (get(p,1))·x^(get(p,0))+[x≠1]·((((get(p,0))-(x-1)⁻¹)·x^(get(p,0))+(x-1)⁻¹)·(x-1)⁻¹)+[x=1]·((get(p,0))·(1/2·(get(p,0))+1/2))"),
		Case("DescendingMaskForce","μ(f:ℕ×ℝ→ℝ).λ(p:ℕ×ℝ).if get(p,0)=0 then get(p,1) else f((get(p,0) sub 1,2*get(p,1)+(if get(p,0)>2 then 1 else 0)))","λ(p:ℕ×ℝ). (get(p,1))·2^(get(p,0))+4·2^floorN((get(p,0))-2)-4"),
		Case("DescendingHarmonic","μ(f:ℕ×ℝ→ℝ).λ(p:ℕ×ℝ).if get(p,0)=0 then get(p,1) else f((get(p,0) sub 1,get(p,1)+1/get(p,0)))","λ(p:ℕ×ℝ). (get(p,1))+(∑(x:ℕ). [x<get(p,0)]·(((x+1)⁻¹:ℝ)))"),
		Case("DescendingApplied","λ(n:ℕ).(μ(f:ℕ×ℝ→ℝ).λ(p:ℕ×ℝ).if get(p,0)=0 then get(p,1) else f((get(p,0) sub 1,get(p,1)*get(p,0))))((n,1))","λ(n:ℕ). tgamma(n+1)"),
		Case("DescendingAtPoint","(μ(f:ℕ×ℝ→ℝ).λ(p:ℕ×ℝ).if get(p,0)=0 then get(p,1) else f((get(p,0) sub 1,get(p,1)*get(p,0))))((5,1))","120"),
		Case("AccumulatorPositive","λ(m:ℕ).(μ(f:ℕ×ℝ→ℝ).λ(p:ℕ×ℝ).if get(p,0)>0 then f((get(p,0) sub 1,2*get(p,1))) else get(p,1))((m,3))","λ(m:ℕ). (3·2^m:ℝ)"),
		Case("DescendingBelowOne","μ(f:ℕ×ℝ→ℝ).λ(p:ℕ×ℝ).if get(p,0)<1 then get(p,1) else f((get(p,0) sub 1,get(p,1)+get(p,0)))","λ(p:ℕ×ℝ). (get(p,1))+(get(p,0))·(1/2·(get(p,0))+1/2)"),
		Case("DescendingAtMostZero","μ(f:ℕ×ℕ→ℕ).λ(p:ℕ×ℕ).if get(p,0)≤0 then get(p,1) else f((get(p,0) sub 1,get(p,1)*get(p,0)))","λ(p:ℕ^2). floorN(tgamma((get(p,0))+1))·(get(p,1))"),
		Case("DescendingAtLeastOne","μ(f:ℕ×ℚ→ℚ).λ(p:ℕ×ℚ).if 1≤get(p,0) then f((get(p,0) sub 1,get(p,1)+get(p,0))) else get(p,1)","λ(p:ℕ×ℚ). (get(p,1))+(1/2·(get(p,0))+1/2)·(get(p,0))"),
		Case("AccumulatorsPositive","λ(m:ℕ).(μ(f:ℕ×ℝ×ℝ→ℝ).λ(p:ℕ×ℝ×ℝ).if get(p,0)>0 then f((get(p,0) sub 1,get(p,2),get(p,1)+get(p,2))) else get(p,1))((m,0,1))","λ(m:ℕ). -1/5·(-1/2·sqrt(5)+1/2)^m·sqrt(5)+1/5·(1/2·sqrt(5)+1/2)^m·sqrt(5)"),
		// A parameter that the forcing reads is opened as a scalar: the sum
		// that the solved recursion leaves reads it in turn.
		Case("LinearParameterForcing","λ(c:ℝ).μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then 0 else n*f(n sub 1)+c","λ(c:ℝ). λ(n:ℕ). (∑(x:ℕ). [x<n]·(c·tgamma(x+2)⁻¹))·tgamma(n+1)"),
		Case("LinearParameterStart","λ(c:ℝ).μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then c else n*f(n sub 1)+c","λ(c:ℝ). λ(n:ℕ). (∑(x:ℕ). [x<n+1]·(c·tgamma(x+1)⁻¹))·tgamma(n+1)"),
		// A forcing that may be missing leaves the value missing from the
		// first step on, as the sum does.
		Case("LinearPartialForcing","μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then 1 else 2*f(n sub 1)+1/x","λ(n:ℕ). ([n≠0]·(x⁻¹·(-(1/2)^n+1))+1)·2^n",false),
		// A recursion in ℕ or ℤ of sums, products and masks is the floor of
		// the same recursion in ℝ, which the cast of its values follows.
		Case("LiftedFactorial","μ(f:ℕ→ℕ).λ(n:ℕ).if n=0 then 1 else n*f(n sub 1)","λ(n:ℕ). floorN(tgamma(n+1))"),
		Case("LiftedFactorialRefined","μ(f:ℕ→ℕ).λ(n:ℕ|n<5).if n=0 then 3 else n*f(n sub 1)","λ(n:{n:ℕ | n≤4}). floorN(3·tgamma(n+1))"),
		Case("LiftedFactorialSum","μ(f:ℕ→ℕ).λ(n:ℕ).if n=0 then 1 else n*f(n sub 1)+1","λ(n:ℕ). floorN((∑(x:ℕ). [x<n+1]·(tgamma(x+1)⁻¹))·tgamma(n+1))"),
		Case("LiftedDerangements","μ(f:ℕ→ℤ).λ(n:ℕ).if n=0 then 1 else n*f(n sub 1)+(-1)^n","λ(n:ℕ). floor((∑(x:ℕ). [x<n+1]·(tgamma(x+1)⁻¹·(-1)^x))·tgamma(n+1))"),
		Case("LiftedNegative","μ(f:ℕ→ℤ).λ(n:ℕ).if n=0 then -1 else n*f(n sub 1)","λ(n:ℕ). -ceil(tgamma(n+1))"),
		Case("LiftedParameter","λ(c:ℕ).μ(f:ℕ→ℕ).λ(n:ℕ).if n=0 then c else n*f(n sub 1)","λ(c:ℕ). λ(n:ℕ). floorN(c·tgamma(n+1))"),
		// A recursion on ℤ that counts down by one to a threshold c is its base
		// row up to c, and above c the recursion on ℕ with the same rows read
		// at n-c.
		Case("CountdownCount","μ(f:ℤ→ℝ).λ(n:ℤ).if n≤0 then 0 else f(n-1)+1","λ(n:ℤ). ([1≤n]·floorN(n):ℝ)"),
		Case("CountdownDouble","μ(f:ℤ→ℤ).λ(n:ℤ).if n≤0 then 1 else 2*f(n-1)","λ(n:ℤ). ([n≤0]+[1≤n]·2^floorN(n):ℤ)"),
		Case("CountdownStrict","μ(f:ℤ→ℝ).λ(n:ℤ).if n<1 then 0 else f(n-1)+n","λ(n:ℤ). ([1≤n]·(floorN(n)·(1/2·floorN(n)+1/2)):ℝ)"),
		Case("CountdownAbove","μ(f:ℤ→ℝ).λ(n:ℤ).if 0<n then f(n-1)*2 else 1","λ(n:ℤ). [1≤n]·2^floorN(n)+[n≤0]"),
		Case("CountdownNegative","μ(f:ℤ→ℤ).λ(n:ℤ).if n≥-2 then f(n-1)+n else n","λ(n:ℤ). [-2≤n]·(floor(floorN(n+3)·(1/2·floorN(n+3)-5/2))-3)+[n≤-3]·n"),
		Case("CountdownBase","μ(f:ℤ→ℝ).λ(n:ℤ).if n≤3 then n^2 else 2*f(n-1)+1","λ(n:ℤ). ([n≤3]·n^2+[4≤n]·(10·2^floorN(n-3)-1):ℝ)"),
		Case("CountdownRational","μ(f:ℤ→ℚ).λ(n:ℤ).if n≤0 then 1 else f(n-1)/2","λ(n:ℤ). ([n≤0]+[1≤n]·(1/2)^floorN(n):ℚ)"),
		Case("CountdownNatural","μ(f:ℤ→ℕ).λ(n:ℤ).if n≤0 then 0 else f(n-1)+2","λ(n:ℤ). [1≤n]·(2·floorN(n))"),
		Case("CountdownComplex","μ(f:ℤ→ℂ).λ(n:ℤ).if n≤0 then 1 else f(n-1)*(1+i)","λ(n:ℤ). ([1≤n]·(i+1)^floorN(n)+[n≤0]:ℂ)"),
		Case("CountdownPartialBase","μ(f:ℤ→ℝ).λ(n:ℤ).if n≤0 then 1/(n-1) else f(n-1)*2","λ(n:ℤ). ([n≤0]·(n-1)⁻¹+[1≤n]·-2^floorN(n):ℝ)"),
		Case("CountdownParameter","λ(c:ℝ).μ(f:ℤ→ℝ).λ(n:ℤ).if n≤0 then c else f(n-1)*c","λ(c:ℝ). λ(n:ℤ). [n≤0]·c+[1≤n]·(c·c^floorN(n))"),
		Case("CountdownAtFive","(μ(f:ℤ→ℝ).λ(n:ℤ).if n≤0 then 0 else f(n-1)+1)(5)","5"),
		Case("CountdownFactored","μ(f:ℤ→ℝ).λ(n:ℤ).if n≤0 then 0 else (if n=3 then f(n-1) else f(n-1)+1)","λ(n:ℤ). ([1≤n]·(floorN(min(floorN(n),2))+floorN(floorN(n)-3)):ℝ)"),
		// A step that chooses its row by a threshold of the index on ℤ: the
		// phases of the recursion on ℕ.
		Case("CountdownPhaseAffine","μ(f:ℤ→ℝ).λ(n:ℤ).if n≤0 then 1 else (if n≤5 then 2*f(n-1)+1 else 3*f(n-1))","λ(n:ℤ). [n≤0]+[1≤n]·([5≤n]·(63·3^(floorN(n) sub 5))+[n≤4]·(2·2^floorN(n)-1))"),
		Case("CountdownPhaseStrict","μ(f:ℤ→ℝ).λ(n:ℤ).if n≤-2 then 1 else (if n<3 then f(n-1)+1 else 2*f(n-1))","λ(n:ℤ). ([n≤-2]+[-1≤n]·([2≤n]·(5·2^(floorN(n) sub 2))+[n≤1]·(floorN(n+2)+1)):ℝ)"),
		Case("CountdownPhaseLower","μ(f:ℤ→ℝ).λ(n:ℤ).if n≤0 then 1 else (if 3≤n then 2*f(n-1) else f(n-1)+n)","λ(n:ℤ). ([n≤0]+[1≤n]·([2≤n]·(4·2^(floorN(n) sub 2))+[n≤1]·(floorN(n)·(1/2·floorN(n)+1/2)+1)):ℝ)"),
		Case("CountdownPhaseLowerStrict","μ(f:ℤ→ℝ).λ(n:ℤ).if n≤0 then 1 else (if 3<n then 2*f(n-1) else f(n-1)+n)","λ(n:ℤ). ([n≤0]+[1≤n]·([3≤n]·(7·2^(floorN(n) sub 3))+[n≤2]·(floorN(n)·(1/2·floorN(n)+1/2)+1)):ℝ)"),
		Case("CountdownFoldedBase","μ(f:ℤ→ℝ).λ(n:ℤ).if n≤0 then (λ(x:ℝ).x+1)(2) else 2*f(n-1)","λ(n:ℤ). [n≤0]·3+[1≤n]·(3·2^floorN(n))"),
		Case("CountdownSum","μ(f:ℤ→ℝ).λ(n:ℤ).if n≤0 then 0 else f(n-1)+(∑(k:ℕ). [k<3]·(k+n))","λ(n:ℤ). ([1≤n]·(floorN(n)·(3/2·floorN(n)+9/2)):ℝ)"),
		// A threshold tested step first leaves the recursion on ℕ with its rows
		// step first: they come base first, as the solvers take them.
		Case("CountdownFlippedSum","μ(f:ℤ→ℤ).λ(n:ℤ).if 1≤n then (if n=4 then f(n-1) else f(n-1)+2) else 2","λ(n:ℤ). ([1≤n]·(2·(floorN(floorN(n)-4)+floorN(min(floorN(n),3)))+2)+[n≤0]·2:ℤ)"),
		Case("CountdownFlippedPowers","μ(f:ℤ→ℚ).λ(n:ℤ).if 2<n then f(n-1)*(if n≤4 then 2 else 3) else 1","λ(n:ℤ). ([3≤n]·(2^floorN(min(floorN(n-2),2))·3^floorN(floorN(n-2)-2))+[n≤2]:ℚ)"),
		// Down by up to K steps, from s = c-K+1 the recursion on ℕ whose first K
		// values are base rows.
		Case("LaggedStride","μ(f:ℤ→ℝ).λ(n:ℤ).if n≤0 then 1 else f(n-2)+1","λ(n:ℤ). ([n≤0]+[1≤n]·(divN(floorN(n)+1,2)+1):ℝ)"),
		Case("LaggedFibonacci","μ(f:ℤ→ℝ).λ(n:ℤ).if n≤1 then 1 else f(n-1)+f(n-2)","λ(n:ℤ). [2≤n]·((-1/10·sqrt(5)+1/2)·(-1/2·sqrt(5)+1/2)^floorN(n)+(1/10·sqrt(5)+1/2)·(1/2·sqrt(5)+1/2)^floorN(n))+[n≤1]"),
		Case("LaggedFibonacciInteger","μ(f:ℤ→ℤ).λ(n:ℤ).if n≤1 then n else f(n-1)+f(n-2)","λ(n:ℤ). [n≤1]·n+[2≤n]·floor(-1/5·(-1/2·sqrt(5)+1/2)^floorN(n)·sqrt(5)+1/5·(1/2·sqrt(5)+1/2)^floorN(n)·sqrt(5))"),
		Case("LaggedThird","μ(f:ℤ→ℝ).λ(n:ℤ).if n<3 then n^2 else f(n-1)+2*f(n-3)","λ(n:ℤ). [3≤n]·(get((((((0:ℝ),(1:ℝ),(0:ℝ)),((0:ℝ),(0:ℝ),(1:ℝ)),((2:ℝ),(0:ℝ),(1:ℝ)))^(floorN(n)))@((0:ℝ),(1:ℝ),(4:ℝ))),0))+[n≤2]·n^2"),
		Case("LaggedFlippedFibonacci","μ(f:ℤ→ℤ).λ(n:ℤ).if 0<n then f(n-1)+f(n-2) else 1","λ(n:ℤ). [1≤n]·floor((-1/10·sqrt(5)+1/2)·(-1/2·sqrt(5)+1/2)^(floorN(n)+1)+(1/10·sqrt(5)+1/2)·(1/2·sqrt(5)+1/2)^(floorN(n)+1))+[n≤0]"),
		Case("LaggedPhase","μ(f:ℤ→ℝ).λ(n:ℤ).if n<2 then 1 else (if n≤5 then f(n-1)+f(n-2) else 2*f(n-1))","λ(n:ℤ). [2≤n]·([n≤4]·((-1/10·sqrt(5)+1/2)·(-1/2·sqrt(5)+1/2)^floorN(n)+(1/10·sqrt(5)+1/2)·(1/2·sqrt(5)+1/2)^floorN(n))+[5≤n]·(8·2^(floorN(n) sub 5)))+[n≤1]"),
		Case("LaggedAbove","μ(f:ℤ→ℝ).λ(n:ℤ).if 0<n then 2*f(n-2) else 1","λ(n:ℤ). [1≤n]·2^divN(floorN(n)+1,2)+[n≤0]"),
		Case("LaggedRational","μ(f:ℤ→ℚ).λ(n:ℤ).if n≤-1 then 1 else f(n-2)/2+f(n-1)","λ(n:ℤ). [n≤-1]+[0≤n]·(get((((((0:ℚ),(1:ℚ)),(1/2,(1:ℚ)))^(floorN(n+2)))@((1:ℚ),(1:ℚ))),0))"),
		// Up by up to K steps to a ceiling c, from s = c+K-1 down.
		Case("LaggedClimbStride","μ(f:ℤ→ℝ).λ(n:ℤ).if 5≤n then 1 else f(n+2)+1","λ(n:ℤ). ([5≤n]+[n≤4]·(divN(floorN(-n+6),2)+1):ℝ)"),
		Case("LaggedClimbFibonacci","μ(f:ℤ→ℝ).λ(n:ℤ).if n≥3 then 1 else f(n+1)+f(n+2)","λ(n:ℤ). [n≤2]·((-1/10·sqrt(5)+1/2)·(-1/2·sqrt(5)+1/2)^floorN(-n+4)+(1/10·sqrt(5)+1/2)·(1/2·sqrt(5)+1/2)^floorN(-n+4))+[3≤n]"),
		Case("LaggedClimbLess","μ(f:ℤ→ℝ).λ(n:ℤ).if n<0 then f(n+2)*2 else n","λ(n:ℤ). ([0≤n]·n+[n≤-1]·(2^divN(floorN(-n)+1,2)·(2·divN(floorN(-n)+1,2)-floorN(-n))):ℝ)"),
		Case("LaggedClimbAbove","μ(f:ℤ→ℚ).λ(n:ℤ).if 2<n then 1 else f(n+1)/2+f(n+3)","λ(n:ℤ). [3≤n]+[n≤2]·(get((((((0:ℚ),(1:ℚ),(0:ℚ)),((0:ℚ),(0:ℚ),(1:ℚ)),((1:ℚ),(0:ℚ),1/2))^(floorN(-n+5)))@((1:ℚ),(1:ℚ),(1:ℚ))),0))"),
		Case("LaggedClimbInteger","μ(f:ℤ→ℤ).λ(n:ℤ).if n≤-1 then f(n+1)+f(n+2) else n+1","λ(n:ℤ). [n≤-1]·floor((-1/2·sqrt(5)+1/2)^(floorN(-n)+1)+(1/2·sqrt(5)+1/2)^(floorN(-n)+1))+[0≤n]·(n+1)"),
		// A recursion on ℤ that climbs by one to a ceiling c is its base row from
		// c up, and below c the recursion on ℕ with the same rows read at c-n.
		Case("ClimbCount","μ(f:ℤ→ℝ).λ(n:ℤ).if 5≤n then 1 else f(n+1)+1","λ(n:ℤ). ([5≤n]+[n≤4]·(floorN(-n+5)+1):ℝ)"),
		Case("ClimbDouble","μ(f:ℤ→ℤ).λ(n:ℤ).if n≥10 then 0 else 2*f(n+1)+1","λ(n:ℤ). ([n≤9]·(2^floorN(-n+10)-1):ℤ)"),
		Case("ClimbStrict","μ(f:ℤ→ℝ).λ(n:ℤ).if 0<n then n else f(n+1)*2","λ(n:ℤ). ([1≤n]·n+[n≤0]·2^(floorN(-n)+1):ℝ)"),
		Case("ClimbBelow","μ(f:ℤ→ℝ).λ(n:ℤ).if n<3 then f(n+1)+n else 0","λ(n:ℤ). ([n≤2]·(floorN(-n+3)·(-1/2·floorN(-n+3)+5/2)):ℝ)"),
		Case("ClimbWeak","μ(f:ℤ→ℚ).λ(n:ℤ).if n≤-2 then f(n+1)/2 else 1","λ(n:ℤ). ([n≤-2]·(1/2)^floorN(-n-1)+[-1≤n]:ℚ)"),
		Case("ClimbParameter","λ(c:ℝ).μ(f:ℤ→ℝ).λ(n:ℤ).if 0≤n then c else c*f(n+1)","λ(c:ℝ). λ(n:ℤ). [n≤-1]·(c·c^floorN(-n))+[0≤n]·c"),
		Case("ClimbFactored","μ(f:ℤ→ℝ).λ(n:ℤ).if n≥5 then 0 else (if n=2 then f(n+1) else f(n+1)+1)","λ(n:ℤ). ([n≤4]·(floorN(min(floorN(-n+5),2))+floorN(floorN(-n+5)-3)):ℝ)"),
		Case("ClimbFlippedSum","μ(f:ℤ→ℤ).λ(n:ℤ).if n<5 then (if n=2 then f(n+1) else f(n+1)+3) else 1","λ(n:ℤ). ([n≤4]·(3·(floorN(floorN(-n+5)-3)+floorN(min(floorN(-n+5),2)))+1)+[5≤n]:ℤ)"),
		Case("ClimbPhaseAffine","μ(f:ℤ→ℝ).λ(n:ℤ).if n≥10 then 1 else (if n≥5 then 2*f(n+1)+1 else 3*f(n+1))","λ(n:ℤ). [10≤n]+[n≤9]·([n≤5]·(63·3^(floorN(-n+10) sub 5))+[6≤n]·(2·2^floorN(-n+10)-1))"),
		Case("ClimbPhaseStrict","μ(f:ℤ→ℝ).λ(n:ℤ).if n≥10 then 1 else (if 5<n then 2*f(n+1)+1 else 3*f(n+1))","λ(n:ℤ). [10≤n]+[n≤9]·([n≤6]·(31·3^(floorN(-n+10) sub 4))+[7≤n]·(2·2^floorN(-n+10)-1))"),
		Case("ClimbPhaseBelow","μ(f:ℤ→ℝ).λ(n:ℤ).if 10≤n then 1 else (if n<5 then f(n+1)+n else 2*f(n+1))","λ(n:ℤ). ([10≤n]+[n≤9]·([6≤n]·2^floorN(-n+10)+[n≤5]·(19/2·floorN(-n+10)-1/2·floorN(-n+10)^2-3)):ℝ)"),
		Case("ClimbPhaseAtMost","μ(f:ℤ→ℝ).λ(n:ℤ).if 10≤n then 1 else (if n≤5 then f(n+1)+n else 2*f(n+1))","λ(n:ℤ). ([10≤n]+[n≤9]·([7≤n]·2^floorN(-n+10)+[n≤6]·(19/2·floorN(-n+10)-1/2·floorN(-n+10)^2-14)):ℝ)"),
		// A threshold of the index that every index of the step passes or fails
		// takes its row there, in countdowns and in climbs: the low phase is
		// empty.
		Case("CountdownDecidedBelow","μ(f:ℤ→ℤ).λ(n:ℤ).if n<2 then -1 else (if n<2 then f(n-1)+n else 4*f(n-1))","λ(n:ℤ). ([n≤1]·-1+[2≤n]·-4^floorN(n-1):ℤ)"),
		Case("CountdownDecidedAbove","μ(f:ℤ→ℝ).λ(n:ℤ).if n≤0 then 1 else (if 1≤n then f(n-1)+3 else 2*f(n-1))","λ(n:ℤ). ([n≤0]+[1≤n]·(3·floorN(n)+1):ℝ)"),
		Case("CountdownDecidedStrict","μ(f:ℤ→ℝ).λ(n:ℤ).if n≤0 then 1 else (if -5<n then f(n-1)+n else 2*f(n-1))","λ(n:ℤ). ([n≤0]+[1≤n]·(floorN(n)·(1/2·floorN(n)+1/2)+1):ℝ)"),
		Case("CountdownDecidedAtMost","μ(f:ℤ→ℚ).λ(n:ℤ).if n≤-3 then 1/2 else (if n≤-3 then f(n-1)+1 else f(n-1)*2)","λ(n:ℤ). ([n≤-3]·(1/2)+[-2≤n]·(1/2·2^floorN(n+3)):ℚ)"),
		Case("ClimbDecidedBelow","μ(f:ℤ→ℝ).λ(n:ℤ).if n≥10 then 1 else (if n<12 then f(n+1)+3 else 2*f(n+1))","λ(n:ℤ). ([10≤n]+[n≤9]·(3·floorN(-n+10)+1):ℝ)"),
		Case("ClimbDecidedAbove","μ(f:ℤ→ℝ).λ(n:ℤ).if n≥10 then 1 else (if 15≤n then f(n+1)+3 else 2*f(n+1))","λ(n:ℤ). [10≤n]+[n≤9]·2^floorN(-n+10)"),
		Case("ClimbDecidedStrict","μ(f:ℤ→ℤ).λ(n:ℤ).if n≥2 then 1 else (if 1<n then f(n+1)+0 else 1*f(n+1)+1)","λ(n:ℤ). ([2≤n]+[n≤1]·(floorN(-n+2)+1):ℤ)"),
		Case("ClimbDecidedAtMost","μ(f:ℤ→ℝ).λ(n:ℤ).if n≥10 then 1 else (if n≤11 then 3*f(n+1) else f(n+1)+1)","λ(n:ℤ). [10≤n]+[n≤9]·3^floorN(-n+10)"),
		// A step whose branches add the same call is the call plus the choice
		// of the other summands.
		Case("FactoredForcing","μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then 0 else (if n≤5 then f(n sub 1)+1 else f(n sub 1)+2)","λ(n:ℕ). (floorN(min(n,5))+2·floorN(n-5):ℝ)"),
		Case("FactoredSkip","μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then 0 else (if n=5 then f(n sub 1) else f(n sub 1)+1)","λ(n:ℕ). (floorN(min(n,4))+floorN(n-5):ℝ)"),
		Case("FactoredRight","μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then 0 else (if n≤3 then 1+f(n sub 1) else f(n sub 1)+n)","λ(n:ℕ). (floorN(min(n,3))+floorN(n-3)·(1/2·floorN(n-3)+7/2):ℝ)"),
		Case("FactoredInteger","μ(f:ℕ→ℤ).λ(n:ℕ).if n=0 then 0 else (if n≤3 then f(n sub 1)+2 else f(n sub 1)-1)","λ(n:ℕ). 2·floorN(min(n,3))-floorN(n-3)"),
		Case("FactoredNested","μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then 0 else (if n≤2 then f(n sub 1)+1 else (if n≤4 then f(n sub 1)+2 else f(n sub 1)+3))","λ(n:ℕ). (floorN(min(n,2))+2·floorN(min(n-2,2))+3·floorN(n-4):ℝ)"),
		Case("FactoredLast","μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then 1 else (if n≤4 then f(n sub 1)+n else f(n sub 1))","λ(n:ℕ). (floorN(min(n,4))·(1/2·floorN(min(n,4))+1/2)+1:ℝ)"),
		// Both branches multiply the call by a factor, or one is the call alone:
		// the call times the choice of the factors.
		Case("FactoredProduct","λ(b:𝔹).μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then 1 else (if b then 2*f(n sub 1) else 3*f(n sub 1))","λ(b:𝔹). λ(n:ℕ). [b]·2^n+[¬b]·3^n"),
		Case("FactoredProductBare","λ(b:𝔹).μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then 1 else (if b then f(n sub 1) else f(n sub 1)*3)","λ(b:𝔹). (if b then λ(n:ℕ). (1:ℝ) else λ(n:ℕ). (3^n:ℝ))"),
		Case("FactoredProductNatural","λ(b:𝔹).μ(f:ℕ→ℕ).λ(n:ℕ).if n=0 then 1 else (if b then 2*f(n sub 1) else f(n sub 1)*3)","λ(b:𝔹). (if b then λ(n:ℕ). 2^n else λ(n:ℕ). 3^n)"),
		Case("FactoredProductInteger","λ(b:𝔹).μ(f:ℕ→ℤ).λ(n:ℕ).if n=0 then 1 else (if b then f(n sub 1) else -2*f(n sub 1))","λ(b:𝔹). (if b then λ(n:ℕ). (1:ℤ) else λ(n:ℕ). (-2)^n)"),
		Case("FactoredProductRational","λ(b:𝔹).μ(f:ℕ→ℚ).λ(n:ℕ).if n=0 then 1 else (if b then f(n sub 1)/2 else f(n sub 1))","λ(b:𝔹). (if b then λ(n:ℕ). (1/2)^n else λ(n:ℕ). (1:ℚ))"),
		Case("FactoredProductComplex","λ(b:𝔹).μ(f:ℕ→ℂ).λ(n:ℕ).if n=0 then 1 else (if b then ⅈ*f(n sub 1) else f(n sub 1))","λ(b:𝔹). (if b then λ(n:ℕ). ⅈ^n else λ(n:ℕ). (1:ℂ))"),
		// The call times a choice of literal factors by a test of the index is
		// the call times their powers at the indicators of the tests.
		Case("FactoredPowers","μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then 1 else (if n≤5 then 2*f(n sub 1) else 3*f(n sub 1))","λ(n:ℕ). (2^floorN(min(n,5))·3^floorN(n-5):ℝ)"),
		Case("FactoredPowersSkip","μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then 1 else (if n=3 then f(n sub 1) else 2*f(n sub 1))","λ(n:ℕ). (2^(floorN(n-3)+floorN(min(n,2))):ℝ)"),
		Case("FactoredPowersStrict","μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then 1 else (if 2<n then 2*f(n sub 1) else 3*f(n sub 1))","λ(n:ℕ). (2^floorN(n-2)·3^floorN(min(n,2)):ℝ)"),
		Case("FactoredPowersRight","μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then 1 else f(n sub 1)*(if n≤5 then 2 else 3)","λ(n:ℕ). (2^floorN(min(n,5))·3^floorN(n-5):ℝ)"),
		Case("FactoredPowersLeft","μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then 3 else (if n≤5 then 2 else 3)*f(n sub 1)","λ(n:ℕ). (3·2^floorN(min(n,5))·3^floorN(n-5):ℝ)"),
		Case("FactoredPowersNatural","μ(f:ℕ→ℕ).λ(n:ℕ).if n=0 then 1 else (if n≤3 then 2*f(n sub 1) else f(n sub 1))","λ(n:ℕ). 2^floorN(min(n,3))"),
		Case("FactoredPowersInteger","μ(f:ℕ→ℤ).λ(n:ℕ).if n=0 then 1 else (if n≤2 then -1*f(n sub 1) else 2*f(n sub 1))","λ(n:ℕ). (-1)^floorN(min(n,2))·2^floorN(n-2)"),
		Case("FactoredPowersRational","μ(f:ℕ→ℚ).λ(n:ℕ).if n=0 then 1 else (if n≤4 then (1/2)*f(n sub 1) else 3*f(n sub 1))","λ(n:ℕ). (1/2)^floorN(min(n,4))·3^floorN(n-4)"),
		Case("FactoredPowersComplex","μ(f:ℕ→ℂ).λ(n:ℕ).if n=0 then 1 else (if n≤2 then ⅈ*f(n sub 1) else f(n sub 1))","λ(n:ℕ). ⅈ^floorN(min(n,2))"),
		Case("FactoredPowersInverse","μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then 1 else (if n≤4 then f(n sub 1)/2 else 3*f(n sub 1))","λ(n:ℕ). ((1/2)^floorN(min(n,4))·3^floorN(n-4):ℝ)"),
		Case("FactoredPowersInverseBoth","μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then 1 else (if n≤4 then f(n sub 1)/2 else f(n sub 1)/3)","λ(n:ℕ). ((1/2)^floorN(min(n,4))·(1/3)^floorN(n-4):ℝ)"),
		Case("FactoredPowersInverseRational","μ(f:ℕ→ℚ).λ(n:ℕ).if n=0 then 1 else (if n≤4 then f(n sub 1)/2 else 3*f(n sub 1))","λ(n:ℕ). (1/2)^floorN(min(n,4))·3^floorN(n-4)"),
		Case("FactoredPowersInverseSkip","μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then 8 else (if n=2 then f(n sub 1) else f(n sub 1)/2)","λ(n:ℕ). (8·(1/2:ℚ)^(floorN(n-2)+[n≠0]):ℝ)"),
		Case("FactoredPowersInverseFraction","μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then 1 else (if 2<n then f(n sub 1)/(3/2) else 2*f(n sub 1))","λ(n:ℕ). ((2/3)^floorN(n-2)·2^floorN(min(n,2)):ℝ)"),
		// A choice of choices of literal factors: the product of the powers of
		// the factors at the conjunctions of the tests that choose them.
		Case("FactoredPowersNested","μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then 1 else (if n≤2 then 2*f(n sub 1) else (if n≤4 then 3*f(n sub 1) else 5*f(n sub 1)))","λ(n:ℕ). (3^floorN(min(n-2,2))·5^floorN(n-4)·2^floorN(min(n,2)):ℝ)"),
		Case("FactoredPowersNestedFactor","μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then 1 else f(n sub 1)*(if n≤2 then 2 else if n≤4 then 3 else 5)","λ(n:ℕ). (3^floorN(min(n-2,2))·5^floorN(n-4)·2^floorN(min(n,2)):ℝ)"),
		Case("FactoredPowersNestedInner","μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then 1 else (if n≤4 then (if n≤2 then 2 else 3) else 5)*f(n sub 1)","λ(n:ℕ). (2^floorN(min(n,2))·3^floorN(floorN(min(n,4))-2)·5^floorN(n-4):ℝ)"),
		Case("FactoredPowersNestedInverse","μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then 1 else (if n≤2 then f(n sub 1)/2 else if n≤4 then 3*f(n sub 1) else f(n sub 1))","λ(n:ℕ). (3^floorN(min(n-2,2))·(1/2)^floorN(min(n,2)):ℝ)"),
		Case("FactoredPowersNestedNatural","μ(f:ℕ→ℕ).λ(n:ℕ).if n=0 then 1 else (if n≤1 then 2*f(n sub 1) else if n≤3 then 3*f(n sub 1) else f(n sub 1))","λ(n:ℕ). 3^floorN(min(n-1,2))·powNN(2,[n≠0])"),
		// A choice that the sum splits around another summand is regrouped.
		Case("FactoredSplitChoice","μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then 1 else (if n≤1 then 2*f(n sub 1) else 3*f(n sub 1))+1","λ(n:ℕ). [n≠0]·(7/2·3^(n sub 1)-1/2)+[n=0]"),
		Case("FactoredSplitSum","μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then 3 else (if n≤2 then f(n sub 1)+n else f(n sub 1)+n*n)+1","λ(n:ℕ). (floorN(min(n,2))·(1/2·floorN(min(n,2))+1/2)+floorN(n-2)·(floorN(n-2)·(1/3·floorN(n-2)+5/2)+37/6)+(n+3):ℝ)"),
		Case("FactoredSplitBoth","μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then 1 else (if n≤1 then 2*f(n sub 1) else 3*f(n sub 1))+n+1","λ(n:ℕ). ([n=0]+[n≠0]·(-1/2·n+23/4·3^(n sub 1)-5/4):ℝ)"),
		// A choice in the step that its test decides above zero takes its row.
		Case("DecidedFromOne","μ(f:ℕ→ℝ).λ(n:ℕ).if n<1 then 1 else (if 1≤n then f(n sub 1)/4 else f(n sub 1)+n)","λ(n:ℕ). ((1/4)^n:ℝ)"),
		Case("DecidedPositive","μ(f:ℕ→ℤ).λ(n:ℕ).if n=0 then 3 else 2*(if 0<n then f(n sub 1)+0 else 2*f(n sub 1))","λ(n:ℕ). (3·2^n:ℤ)"),
		Case("DecidedNegative","μ(f:ℕ→ℚ).λ(n:ℕ).if n≠0 then (if n<0 then f(n sub 1)+n else f(n sub 1)*3) else 1","λ(n:ℕ). (3^n:ℚ)"),
		Case("DecidedNonnegative","μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then 1 else (if 0≤n then f(n sub 1)/2 else f(n sub 1)+n)","λ(n:ℕ). ((1/2)^n:ℝ)"),
		Case("DecidedAtMostZero","μ(f:ℕ→ℚ).λ(n:ℕ).if n=0 then 1 else (if n≤0 then 4*f(n sub 1)+2 else 4*f(n sub 1))","λ(n:ℕ). (4^n:ℚ)"),
		Case("DecidedZero","μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then 1 else (if n=0 then f(n sub 1)+3 else 2*f(n sub 1))","λ(n:ℕ). (2^n:ℝ)"),
		Case("DecidedNested","μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then 1 else (if n<1 then f(n sub 1)+4 else (if n<2 then 3*f(n sub 1) else f(n sub 1)))","λ(n:ℕ). (powNN(3,[n≠0]):ℝ)"),
		Case("DecidedLeafRow","μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then 1 else f(n sub 1)+(if n=0 then 1 else f(n sub 1))","λ(n:ℕ). (2^n:ℝ)"),
		Case("DecidedLeafActive","μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then 1 else f(n sub 1)+(if 1≤n then 3 else f(n sub 1))","λ(n:ℕ). (3·n+1:ℝ)"),
		Case("DecidedLeafElse","μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then 1 else f(n sub 1)+(if n<1 then f(n sub 1) else 2)","λ(n:ℕ). (2·n+1:ℝ)"),
		Case("DecidedLeafScaled","μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then 1 else (if n<1 then 5 else f(n sub 1))*2","λ(n:ℕ). (2^n:ℝ)"),
		// A step that chooses its row by a threshold of the index: up to it the
		// recursion with the low row, above it the recursion with the high row
		// from the value at the threshold.
		Case("PhaseAffine","μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then 1 else (if n≤5 then 2*f(n sub 1)+1 else 3*f(n sub 1))","λ(n:ℕ). [5≤n]·(63·3^(n sub 5))+[n≤4]·(2·2^n-1)"),
		Case("PhaseMixed","μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then 1 else (if n≤5 then f(n sub 1)+1 else 2*f(n sub 1))","λ(n:ℕ). ([5≤n]·(6·2^(n sub 5))+[n≤4]·(n+1):ℝ)"),
		Case("PhaseIndex","μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then 0 else (if n≤4 then f(n sub 1)+n else 2*f(n sub 1))","λ(n:ℕ). ([4≤n]·(10·2^(n sub 4))+[n≤3]·(n·(1/2·n+1/2)):ℝ)"),
		Case("PhaseStrict","μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then 1 else (if n<5 then f(n sub 1)+2 else f(n sub 1)/2)","λ(n:ℕ). ([4≤n]·(9·(1/2)^(n sub 4))+[n≤3]·(2·n+1):ℝ)"),
		Case("PhaseLower","μ(f:ℕ→ℕ).λ(n:ℕ).if n=0 then 1 else (if 3<n then 2*f(n sub 1) else f(n sub 1)+2)","λ(n:ℕ). [3≤n]·(7·2^(n sub 3))+[n≤2]·(2·n+1)"),
		Case("PhaseLowerWeak","μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then 2 else (if 5≤n then f(n sub 1)-1 else 2*f(n sub 1))","λ(n:ℕ). ([4≤n]·(-n+36)+[n≤3]·(2·2^n):ℝ)"),
		Case("PhaseInner","μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then 1 else (if n≤3 then 2*f(n sub 1) else 3*f(n sub 1)+n)+1","λ(n:ℕ). ([n≤2]·(2·2^n-1)+[3≤n]·(-1/2·n+71/4·3^(n sub 3)-5/4):ℝ)"),
		Case("PhaseNested","μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then 1 else (if n≤3 then 2*f(n sub 1)+1 else (if n≤6 then 3*f(n sub 1) else f(n sub 1)+5))","λ(n:ℕ). ([3≤n]·([6≤n]·(5·(n sub 6)+405)+[n≤5]·(15·3^(n sub 3)))+[n≤2]·(2·2^n-1):ℝ)"),
		Case("PhaseRational","μ(f:ℕ→ℚ).λ(n:ℕ).if n=0 then 1 else (if n≤2 then f(n sub 1)/2 else f(n sub 1)+1/3)","λ(n:ℕ). [n≤1]·(1/2)^n+[2≤n]·(1/3·n-5/12)"),
		Case("PhaseInteger","μ(f:ℕ→ℤ).λ(n:ℕ).if n=0 then -1 else (if n≤2 then 2*f(n sub 1) else f(n sub 1)-3)","λ(n:ℕ). [n≤1]·-2^n+[2≤n]·(-3·n+2)"),
		Case("PhaseParameters","μ(f:ℕ→ℕ).λ(n:ℕ).if n=0 then a else (if n≤3 then f(n sub 1)+d else 2*f(n sub 1))","λ(n:ℕ). [3≤n]·(2^(n sub 3)·(a+3·d))+[n≤2]·(a+n·d)"),
		// Of order K under the base test n<K, the phases read the K values
		// before: above the threshold the recursion that reads the values below
		// it reads the last K of them.
		Case("PhaseOrderTwo","μ(f:ℕ→ℝ).λ(n:ℕ).if n<2 then 1 else (if n≤5 then f(n sub 1)+f(n sub 2) else 2*f(n sub 1))","λ(n:ℕ). [n≤4]·((-1/10·sqrt(5)+1/2)·(-1/2·sqrt(5)+1/2)^n+(1/10·sqrt(5)+1/2)·(1/2·sqrt(5)+1/2)^n)+[5≤n]·(8·2^(n sub 5))"),
		Case("PhaseOrderTwoAtMost","μ(f:ℕ→ℝ).λ(n:ℕ).if n≤1 then 1 else (if n≤5 then f(n sub 1)+f(n sub 2) else 2*f(n sub 1))","λ(n:ℕ). [n≤4]·((-1/10·sqrt(5)+1/2)·(-1/2·sqrt(5)+1/2)^n+(1/10·sqrt(5)+1/2)·(1/2·sqrt(5)+1/2)^n)+[5≤n]·(8·2^(n sub 5))"),
		Case("PhaseOrderTwoAbove","μ(f:ℕ→ℝ).λ(n:ℕ).if n<2 then n else (if n<6 then 2*f(n sub 1) else f(n sub 1)+f(n sub 2))","λ(n:ℕ). [4≤n]·((-12/5·sqrt(5)+4)·(-1/2·sqrt(5)+1/2)^(n sub 4)+(12/5·sqrt(5)+4)·(1/2·sqrt(5)+1/2)^(n sub 4))+[n≤3]·(1/2·2^n+[n=0]·(-1/2))"),
		Case("PhaseOrderTwoBoth","μ(f:ℕ→ℝ).λ(n:ℕ).if n<2 then 1 else (if n≤5 then f(n sub 1)+f(n sub 2) else 2*f(n sub 1)+f(n sub 2))","λ(n:ℕ). [n≤3]·((-1/10·sqrt(5)+1/2)·(-1/2·sqrt(5)+1/2)^n+(1/10·sqrt(5)+1/2)·(1/2·sqrt(5)+1/2)^n)+[4≤n]·((-3/4·sqrt(2)+5/2)·(-sqrt(2)+1)^(n sub 4)+(3/4·sqrt(2)+5/2)·(sqrt(2)+1)^(n sub 4))"),
		Case("PhaseOrderTwoDecided","μ(f:ℕ→ℝ).λ(n:ℕ).if n<2 then 1 else (if n≤1 then f(n sub 1) else 3*f(n sub 2))","λ(n:ℕ). (3^divN(n,2):ℝ)"),
		// A recursion that reads the values of a solved function put in for a
		// parameter, applied in its body, reads them as they are.
		Case("SolvedValues","(λ(Q:ℕ→ℝ).μ(f:ℕ→ℝ).λ(n:ℕ).if n<2 then Q(n) else f(n sub 1)+f(n sub 2))(λ(n:ℕ).1/2*2^n)","λ(n:ℕ). (-3/20·sqrt(5)+1/4)·(-1/2·sqrt(5)+1/2)^n+(3/20·sqrt(5)+1/4)·(1/2·sqrt(5)+1/2)^n"),
		Case("SolvedValuesWide","(λ(Q:ℕ→ℝ).μ(f:ℕ→ℝ).λ(n:ℕ).if n≤5 then Q(n) else f(n sub 1)+f(n sub 2))(λ(n:ℕ).1/2*2^n)","λ(n:ℕ). [4≤n]·((-12/5·sqrt(5)+4)·(-1/2·sqrt(5)+1/2)^(n sub 4)+(12/5·sqrt(5)+4)·(1/2·sqrt(5)+1/2)^(n sub 4))+[n≤3]·(1/2·2^n)"),
		// A step that multiplies a rest by an exponential is the recursion with
		// the rest alone as its step times the exponential of the prefix sums,
		// in whichever grouping the three factors come.
		Case("SplitIndex","μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then 1 else n*2^n*f(n sub 1)","λ(n:ℕ). 2^floorN(n·(1/2·n+1/2))·tgamma(n+1)"),
		Case("SplitConstant","μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then 1 else 3*2^n*f(n sub 1)","λ(n:ℕ). (3^n·2^floorN(n·(1/2·n+1/2)):ℝ)"),
		Case("SplitExp","μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then 1 else n*exp(n)*f(n sub 1)","λ(n:ℕ). exp(n·(1/2·n+1/2))·tgamma(n+1)"),
		Case("SplitInverse","μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then 2 else (n+1)*f(n sub 1)/2^n","λ(n:ℕ). 2·(n+1)·(1/2)^floorN(n·(1/2·n+1/2))·tgamma(n+1)"),
		Case("SplitRational","μ(f:ℕ→ℚ).λ(n:ℕ).if n=0 then 1 else 3*2^n*f(n sub 1)","λ(n:ℕ). (3^n·2^floorN(n·(1/2·n+1/2)):ℚ)"),
		Case("SplitInteger","μ(f:ℕ→ℤ).λ(n:ℕ).if n=0 then 1 else 3*2^n*f(n sub 1)","λ(n:ℕ). (3^n·2^floorN(n·(1/2·n+1/2)):ℤ)"),
		Case("SplitCallFirst","μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then 1 else f(n sub 1)*n*2^n","λ(n:ℕ). 2^floorN(n·(1/2·n+1/2))·tgamma(n+1)"),
		Case("SplitGrouped","μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then 1 else 2^n*(n*f(n sub 1))","λ(n:ℕ). 2^floorN(n·(1/2·n+1/2))·tgamma(n+1)"),
		Case("SplitRight","μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then 1 else f(n sub 1)*(n*2^n)","λ(n:ℕ). 2^floorN(n·(1/2·n+1/2))·tgamma(n+1)"),
		Case("SplitScaleRight","μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then 1 else (2^n*f(n sub 1))*n","λ(n:ℕ). 2^floorN(n·(1/2·n+1/2))·tgamma(n+1)"),
		Case("SplitParameter","λ(c:ℝ).μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then 1 else c*2^n*f(n sub 1)","λ(c:ℝ). λ(n:ℕ). 2^floorN(n·(1/2·n+1/2))·c^n"),
		// A step that multiplies by an exponential adds up its arguments: the
		// exponential takes sums to products.
		Case("ExponentialProduct","μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then 1 else f(n sub 1)*exp(n)","λ(n:ℕ). exp(n·(1/2·n+1/2))"),
		Case("ExponentialProductLeft","μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then 2 else exp(1/n)*f(n sub 1)","λ(n:ℕ). 2·exp((∑(x:ℕ). [x<n]·(((x+1)⁻¹:ℝ))))"),
		Case("ExponentialProductHalf","μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then 1 else f(n sub 1)*exp(-n/2)","λ(n:ℕ). exp(n·(-1/4·n-1/4))"),
		Case("ExponentialProductParameter","λ(c:ℝ).μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then c else f(n sub 1)*exp(n*c)","λ(c:ℝ). λ(n:ℕ). c·exp((c·(1/2)·n+c·(1/2))·n)"),
		Case("ExponentialProductComplex","μ(f:ℕ→ℂ).λ(n:ℕ).if n=0 then 1 else f(n sub 1)*cexp(ⅈ*n)","λ(n:ℕ). cis(n·(1/2·n+1/2))"),
		// So does one that multiplies by a power of a literal, at natural
		// exponents.
		Case("PowerProduct","μ(f:ℕ→ℕ).λ(n:ℕ).if n=0 then 1 else f(n sub 1)*2^n","λ(n:ℕ). 2^floorN(n·(1/2·n+1/2))"),
		Case("PowerProductGraphs","μ(f:ℕ→ℕ).λ(n:ℕ).if n=0 then 1 else f(n sub 1)*2^(n sub 1)","λ(n:ℕ). 2^floorN(n·(1/2·n-1/2))"),
		Case("PowerProductReal","μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then 1 else 2^n*f(n sub 1)","λ(n:ℕ). (2^floorN(n·(1/2·n+1/2)):ℝ)"),
		Case("PowerProductRational","μ(f:ℕ→ℚ).λ(n:ℕ).if n=0 then 3 else f(n sub 1)*(1/2)^n","λ(n:ℕ). 3·(1/2)^floorN(n·(1/2·n+1/2))"),
		Case("PowerProductInteger","μ(f:ℕ→ℤ).λ(n:ℕ).if n=0 then 1 else f(n sub 1)*(-2)^n","λ(n:ℕ). (-2)^floorN(n·(1/2·n+1/2))"),
		Case("PowerProductComplex","μ(f:ℕ→ℂ).λ(n:ℕ).if n=0 then 1 else f(n sub 1)*ⅈ^n","λ(n:ℕ). ⅈ^floorN(n·(1/2·n+1/2))"),
		Case("PowerProductEven","μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then 1 else f(n sub 1)*3^(2*n)","λ(n:ℕ). (3^(n·(n+1)):ℝ)"),
		// And by the inverse of such a power of a nonzero literal.
		Case("PowerProductInverse","μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then 1 else f(n sub 1)/2^n","λ(n:ℕ). ((1/2)^floorN(n·(1/2·n+1/2)):ℝ)"),
		Case("PowerProductInverseRational","μ(f:ℕ→ℚ).λ(n:ℕ).if n=0 then 1 else f(n sub 1)/2^n","λ(n:ℕ). (1/2)^floorN(n·(1/2·n+1/2))"),
		Case("PowerProductInverseFraction","μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then 3 else f(n sub 1)/(3/2)^(n sub 1)","λ(n:ℕ). (3·(2/3)^floorN(n·(1/2·n-1/2)):ℝ)"),
		// Base cases `n<c` that cover more inputs than the countdowns reach
		// back, k steps, leave the recursion from c-k on as its shift.
		Case("DelayedDouble","μ(f:ℕ→ℕ).λ(n:ℕ).if n<2 then 1 else 2*f(n sub 1)+n","λ(n:ℕ). floorN(2·2^n-n+[n=0]-2)"),
		Case("DelayedSum","μ(f:ℕ→ℕ).λ(n:ℕ).if n≤1 then 1 else f(n sub 1)+n","λ(n:ℕ). floorN(1/2·n+1/2·n^2+[n=0])",false),
		Case("DelayedReal","μ(f:ℕ→ℝ).λ(n:ℕ).if n≤1 then 1 else f(n sub 1)/2+n","λ(n:ℕ). (2·(1/2)^n+2·n+[n=0]-2:ℝ)"),
		// Where the solvers already close the recursion with the base cases
		// as seeds, it stays as it is.
		Case("UnpeeledDouble","μ(f:ℕ→ℕ).λ(n:ℕ).if n<2 then 1 else 2*f(n sub 1)","λ(n:ℕ). floorN(1/2·2^n+[n=0]·(1/2))"),
		Case("PeeledBase","μ(f:ℕ→ℕ).λ(n:ℕ).if n<3 then 1 else f(n sub 1)+2","λ(n:ℕ). [2≤n]·(2·(n sub 2)+1)+[n≤1]"),
		Case("PeeledIndex","μ(f:ℕ→ℕ).λ(n:ℕ).if n<3 then n else f(n sub 1)+2","λ(n:ℕ). [2≤n]·(2·(n sub 2)+2)+[n≤1]·n"),
		Case("DelayedPair","μ(f:ℕ→ℕ).λ(n:ℕ).if n<4 then n else f(n sub 1)+f(n sub 2)","λ(n:ℕ). floorN((-1/10·sqrt(5)+1/2)·(-1/2·sqrt(5)+1/2)^n+(1/10·sqrt(5)+1/2)·(1/2·sqrt(5)+1/2)^n+[n=0]·-1)"),
		Case("PeeledReversed","μ(f:ℕ→ℕ).λ(n:ℕ).if 3≤n then f(n sub 1)+2 else 1","λ(n:ℕ). [2≤n]·(2·(n sub 2)+1)+[n≤1]"),
		Case("PeeledAbove","μ(f:ℕ→ℝ).λ(n:ℕ).if n>2 then f(n sub 1)/3 else n","λ(n:ℕ). ([2≤n]·(2·(1/3)^(n sub 2))+[n≤1]·n:ℝ)"),
		// Base values that call other functions, at the shifted argument.
		Case("PeeledCallBeta","μ(f:ℕ→ℝ).λ(n:ℕ).if n<2 then (λ(x:ℝ).x)(5) else f(n sub 1)+1","λ(n:ℕ). ([n≠0]·(n+4)+[n=0]·5:ℝ)"),
		Case("PeeledCallRecursion","μ(f:ℕ→ℝ).λ(n:ℕ).if n<3 then (μ(g:ℕ→ℝ).λ(k:ℕ).if k=0 then 1 else 3*g(k sub 1))(n) else 2*f(n sub 1)","λ(n:ℕ). [2≤n]·(9·2^(n sub 2))+[n≤1]·3^n"),
		Case("PeeledCallArgument","μ(f:ℕ→ℝ).λ(n:ℕ).if n≤2 then (λ(x:ℕ).x*x)(n) else f(n sub 1)+n","λ(n:ℕ). ([n≤1]·n^2+[2≤n]·(1/2·(n+n^2)+1):ℝ)"),
		Case("PeeledAtFive","(μ(f:ℕ→ℕ).λ(n:ℕ).if n<3 then 1 else f(n sub 1)+2)(5)","7"),
		// A guard that the countdowns preserve leaves the recursion below it
		// as it is: the recursion is solved without the guard, under the guard.
		Case("RefinedBound","μ(f:ℕ→ℕ).λ(n:ℕ|n<5).if n=0 then 3 else f(n sub 1)+2","λ(n:{n:ℕ | n≤4}). 2·n+3"),
		Case("RefinedInclusive","μ(f:ℕ→ℕ).λ(n:ℕ|n≤7).if n=0 then 3 else f(n sub 1)*2","λ(n:{n:ℕ | n≤7}). 3·2^n"),
		Case("RefinedAtThree","(μ(f:ℕ→ℕ).λ(n:ℕ|n<5).if n=0 then 3 else f(n sub 1)+2)(3)","9"),
		Case("RefinedOutside","defined((μ(f:ℕ→ℕ).λ(n:ℕ|n<5).if n=0 then 3 else f(n sub 1)+2)(7))","false"),
		Case("RefinedParameter","λ(k:ℕ).μ(f:ℕ→ℕ).λ(n:ℕ|n<k).if n=0 then 3 else f(n sub 1)+2","λ(k:ℕ). λ(n:{n:ℕ | n<k}). 2·n+3"),
		Case("RefinedPair","μ(f:ℕ→ℕ).λ(n:ℕ|n<10).if n<2 then n else f(n sub 1)+f(n sub 2)","λ(n:{n:ℕ | n≤9}). floorN(-1/5·(-1/2·sqrt(5)+1/2)^n·sqrt(5)+1/5·(1/2·sqrt(5)+1/2)^n·sqrt(5))"),
		// A parameter bound by an enclosing function is a constant of the
		// recurrence: the function is solved with it opened as a variable.
		Case("BoundBase","λ(u:ℕ).μ(f:ℕ→ℕ).λ(n:ℕ).if n=0 then u else 2*f(n sub 1)","λ(u:ℕ). λ(n:ℕ). u·2^n"),
		Case("BoundRatio","λ(q:ℝ).λ(k:ℕ).(μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then 1 else q*f(n sub 1))(k)","λ(q:ℝ). λ(k:ℕ). q^k"),
		Case("BoundAtFive","λ(q:ℝ).(μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then 1 else q*f(n sub 1))(5)","λ(q:ℝ). q^5"),
		Case("BoundAffine","λ(q:ℝ).μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then 0 else q*f(n sub 1)+1","λ(q:ℝ). λ(n:ℕ). [q≠1]·((q^n-1)·(q-1)⁻¹)+[q=1]·n"),
		// The components of a vector parameter are opened the same way.
		Case("BoundComponents","λ(p:ℕ^2).μ(f:ℕ→ℕ).λ(n:ℕ).if n=0 then get(p,1) else get(p,0)*f(n sub 1)","λ(p:ℕ^2). λ(n:ℕ). (get(p,1))·(get(p,0))^n"),
		Case("BoundComponentRatio","λ(p:ℝ^2).λ(k:ℕ).(μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then 1 else get(p,0)*f(n sub 1))(k)","λ(p:ℝ^2). λ(k:ℕ). (get(p,0))^k"),
		Case("BoundSeeds","λ(u:ℕ).λ(w:ℕ).μ(f:ℕ→ℕ).λ(n:ℕ).if n<2 then (if n=0 then u else w) else f(n sub 1)+f(n sub 2)",seeded,false),
		Case("BinetCanonical",seeded,"λ(u:ℕ). λ(w:ℕ). λ(n:ℕ). floorN(((1/10·sqrt(5)-1/10)·u+1/5·w)·(1/2·sqrt(5)+1/2)^n·sqrt(5)+((1/10·sqrt(5)+1/10)·u-1/5·w)·(-1/2·sqrt(5)+1/2)^n·sqrt(5))"),
		// Opened, a parameter that a coefficient computes with leaves a
		// primitive over scalars in the body, and so does an argument put in
		// for it: each is the scalar that it computes.
		Case("BoundCompound","λ(c:ℝ).μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then 0 else (c+1)*f(n sub 1)+1","λ(c:ℝ). λ(n:ℕ). [c≠0]·(c⁻¹·(c+1)^n-c⁻¹)+[c=0]·n"),
		Case("BoundComplement","λ(c:ℝ).μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then 0 else c+(1-c)*f(n sub 1)","λ(c:ℝ). λ(n:ℕ). -(-c+1)^n+1"),
		Case("BoundScaled","λ(c:ℝ).μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then 0 else (2*c)*f(n sub 1)+1","λ(c:ℝ). λ(n:ℕ). [c≠1/2]·(((2·c)^n-1)·(2·c-1)⁻¹)+[c=1/2]·n"),
		Case("BoundForcing","λ(p:ℝ).μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then 1 else (1-p)*f(n sub 1)+p*2^n","λ(p:ℝ). λ(n:ℕ). p·([p≠-1]·((-2·2^n+2·(-p+1)^n)·(-p-1)⁻¹)+[p=-1]·(2^n·n))+(-p+1)^n"),
		Case("BoundIndexed","λ(p:ℝ).μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then 0 else p*f(n sub 1)+(1-p)*n","λ(p:ℝ). λ(n:ℕ). [p≠1]·((-p·p^n+(p-1)·n+p)·(p-1)⁻¹)"),
		// Parameters in the arithmetic around the call and at the start.
		Case("BoundDrift","λ(p:ℝ).μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then 0 else f(n sub 1)+2*p-p","λ(p:ℝ). λ(n:ℕ). p·n"),
		Case("BoundStart","λ(p:ℝ).μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then p else f(n sub 1)+p","λ(p:ℝ). λ(n:ℕ). p·n+p"),
		// A forcing that reads the parameter at a literal rate: the matrix of
		// the recursion is triangular, with the parameter off its diagonal,
		// and its roots are its diagonal entries still.
		Case("BoundForcingCollected","λ(p:ℝ).μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then 0 else (p+(1-p))*f(n sub 1)+p","λ(p:ℝ). λ(n:ℕ). p·n"),
		Case("BoundForcingSplit","λ(p:ℝ).μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then 0 else (1/3)*f(n sub 1)+(2/3)*f(n sub 1)+p","λ(p:ℝ). λ(n:ℕ). p·n"),
		Case("BoundForcingDoubling","λ(p:ℝ).μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then 0 else 2*f(n sub 1)+p","λ(p:ℝ). λ(n:ℕ). p·2^n-p"),
		Case("BoundForcingHalving","λ(p:ℝ).μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then 1 else (1/2)*f(n sub 1)+p","λ(p:ℝ). λ(n:ℕ). (-2·p+1)·(1/2)^n+2·p"),
		Case("BoundForcingStart","λ(p:ℝ).λ(q:ℝ).μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then q else 3*f(n sub 1)+p","λ(p:ℝ). λ(q:ℝ). λ(n:ℕ). (p·(1/2)+q)·3^n-p·(1/2)"),
		Case("BoundForcingRational","λ(p:ℚ).μ(f:ℕ→ℚ).λ(n:ℕ).if n=0 then 0 else 2*f(n sub 1)+p","λ(p:ℚ). λ(n:ℕ). p·(2^n-1)"),
		Case("ForcingParameterAtFive","λ(p:ℝ).(μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then 0 else 2*f(n sub 1)+p)(5)","λ(p:ℝ). 31·p"),
		// Seeds that read parameters: the seed splits as the sum of its
		// entries times the parts of the unit seeds along the roots.
		Case("BoundSeedsReal","λ(u:ℝ).λ(w:ℝ).μ(f:ℕ→ℝ).λ(n:ℕ).if n<2 then (if n=0 then u else w) else f(n sub 1)+2*f(n sub 2)","λ(u:ℝ). λ(w:ℝ). λ(n:ℕ). (u·(1/3)+w·(1/3))·2^n+(u·(2/3)-w·(1/3))·(-1)^n"),
		Case("BoundSeedsFibonacci","λ(p:ℝ).μ(f:ℕ→ℝ).λ(n:ℕ).if n<2 then p else f(n sub 1)+f(n sub 2)","λ(p:ℝ). λ(n:ℕ). (p·(1/10)·sqrt(5)-p·(1/10))·(-1/2·sqrt(5)+1/2)^n·sqrt(5)+(p·(1/10)·sqrt(5)+p·(1/10))·(1/2·sqrt(5)+1/2)^n·sqrt(5)"),
		Case("BoundSeedsCubic","λ(p:ℝ).μ(f:ℕ→ℝ).λ(n:ℕ).if n<3 then p*n else f(n sub 1)+f(n sub 2)-f(n sub 3)","λ(p:ℝ). λ(n:ℕ). p·n"),
		// The previous value raised to a power, read once or as a product.
		Case("Squaring","μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then 3 else f(n sub 1)^2","λ(n:ℕ). (3^(2^n):ℝ)"),
		Case("SquaringProduct","μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then 3 else f(n sub 1)*f(n sub 1)","λ(n:ℕ). (3^(2^n):ℝ)"),
		Case("SquaringRational","μ(f:ℕ→ℚ).λ(n:ℕ).if n=0 then 1/2 else f(n sub 1)^2","λ(n:ℕ). (1/2)^(2^n)"),
		Case("BoundCubing","λ(c:ℝ).μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then c else f(n sub 1)^3","λ(c:ℝ). λ(n:ℕ). c^(3^n)"),
		// A forcing that reads the parameter: the partial sums are sums over
		// a range whose summands read it.
		Case("BoundLinearForcing","λ(c:ℝ).μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then 0 else f(n sub 1)+n*c","λ(c:ℝ). λ(n:ℕ). (c·(1/2)·n+c·(1/2))·n"),
		Case("BoundGeometricForcing","λ(c:ℝ).μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then 1 else f(n sub 1)+c^n","λ(c:ℝ). λ(n:ℕ). [c≠1]·((c·c^n-c)·(c-1)⁻¹)+[c=1]·n+1"),
		Case("BoundLateStart","λ(c:ℝ).μ(f:ℕ→ℝ).λ(n:ℕ).if n<3 then c else f(n sub 1)+1","λ(c:ℝ). λ(n:ℕ). [n≤1]·c+[2≤n]·(c+n-2)"),
		Case("BoundTwoParameters","λ(a:ℝ).λ(b:ℝ).μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then a else f(n sub 1)+b","λ(a:ℝ). λ(b:ℝ). λ(n:ℕ). b·n+a"),
		// Constants that choose by Boolean parameters.
		Case("BoundChoiceStart","λ(b:𝔹).μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then (if b then 1 else 2) else 2*f(n sub 1)","λ(b:𝔹). λ(n:ℕ). [b]·2^n+[¬b]·(2·2^n)"),
		Case("BoundChoiceRatio","λ(b:𝔹).μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then 1 else (if b then 2 else 3)*f(n sub 1)","λ(b:𝔹). λ(n:ℕ). [b]·2^n+[¬b]·3^n"),
		Case("ChoiceNatural","λ(b:𝔹).μ(f:ℕ→ℕ).λ(n:ℕ).if n=0 then (if b then 1 else 2) else f(n sub 1)+3","λ(b:𝔹). λ(n:ℕ). [b]+[¬b]·2+3·n"),
		Case("BoundChoiceConjunction","λ(b:𝔹).λ(c:𝔹).μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then (if b∧c then 1 else 0) else f(n sub 1)+1","λ(b:𝔹). λ(c:𝔹). λ(n:ℕ). (n+[b∧c]:ℝ)"),
		// Constants that choose by order tests of real parameters.
		Case("BoundOrderRatio","λ(c:ℝ).μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then 1 else (if c>0 then 2 else 3)*f(n sub 1)","λ(c:ℝ). (if 0<c then λ(n:ℕ). (2^n:ℝ) else λ(n:ℕ). (3^n:ℝ))"),
		Case("BoundOrderChoice","λ(c:ℝ).μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then 1 else (if c>0 then 2*f(n sub 1) else 3*f(n sub 1))","λ(c:ℝ). (if 0<c then λ(n:ℕ). (2^n:ℝ) else λ(n:ℕ). (3^n:ℝ))"),
		Case("BoundOrderStart","λ(c:ℝ).μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then (if c≤1 then 1 else 2) else 2*f(n sub 1)","λ(c:ℝ). λ(n:ℕ). [1<c]·(2·2^n)+[c≤1]·2^n"),
		Case("BoundOrderAffine","λ(c:ℝ).μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then 1 else (if c>0 then 2 else 3)*f(n sub 1)+1","λ(c:ℝ). (if 0<c then λ(n:ℕ). (2·2^n-1:ℝ) else λ(n:ℕ). (3/2·3^n-1/2:ℝ))"),
		Case("BoundOrderLinear","λ(c:ℝ).μ(f:ℕ→ℝ).λ(n:ℕ).if n<2 then 1 else f(n sub 1)+(if c>0 then 2 else 1)*f(n sub 2)","λ(c:ℝ). (if 0<c then λ(n:ℕ). (2/3·2^n+1/3·(-1)^n:ℝ) else λ(n:ℕ). (-1/10·sqrt(5)+1/2)·(-1/2·sqrt(5)+1/2)^n+(1/10·sqrt(5)+1/2)·(1/2·sqrt(5)+1/2)^n)"),
		Case("AppliedCompound","(λ(c:ℝ).μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then 0 else (c+1)*f(n sub 1)+1)(3)","λ(n:ℕ). (1/3·4^n-1/3:ℝ)"),
		Case("AppliedTerm","λ(u:ℝ).(λ(c:ℝ).μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then 0 else (c+1)*f(n sub 1)+1)(2*u)","λ(u:ℝ). λ(n:ℕ). [u≠0]·(u⁻¹·(1/2)·(2·u+1)^n-u⁻¹·(1/2))+[u=0]·n"),
		// A recursion that reads its values only through their sum below the
		// argument, through the recursion on those sums, read at the
		// predecessor or up to the argument.
		Case("HistoryDoubling","μ(f:ℕ→ℝ).λ(n:ℕ).1+∑(k:ℕ). [k<n]·(f(k))","λ(n:ℕ). (2^n:ℝ)"),
		Case("HistoryBase","μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then 1 else ∑(k:ℕ). [k<n]·(f(k))","λ(n:ℕ). [n=0]+[n≠0]·2^(n sub 1)"),
		Case("HistoryAverage","μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then 0 else 1+1/(n:ℝ)*∑(k:ℕ). [k<n]·(f(k))","λ(n:ℕ). ∑(x:ℕ). [x<n]·(((x+1)⁻¹:ℝ))"),
		Case("HistoryNatural","μ(f:ℕ→ℕ).λ(n:ℕ).1+∑(k:ℕ). [k<n]·(f(k))","λ(n:ℕ). 2^n"),
		Case("HistoryRational","μ(f:ℕ→ℚ).λ(n:ℕ).2+3*∑(k:ℕ). [k<n]·(f(k))","λ(n:ℕ). (2·4^n:ℚ)"),
		Case("HistoryInteger","μ(f:ℕ→ℤ).λ(n:ℕ).if n=0 then 1 else 2*∑(k:ℕ). [k<n]·(f(k))","λ(n:ℕ). ([n=0]+[n≠0]·(2·3^(n sub 1)):ℤ)"),
		Case("HistoryLinear","μ(f:ℕ→ℝ).λ(n:ℕ).n+∑(k:ℕ). [k<n]·(f(k))","λ(n:ℕ). (2^n-1:ℝ)"),
		Case("HistoryParameter","λ(c:ℝ).μ(f:ℕ→ℝ).λ(n:ℕ).c+∑(k:ℕ). [k<n]·(f(k))","λ(c:ℝ). λ(n:ℕ). c·2^n"),
		Case("HistoryHalved","μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then 1 else (∑(k:ℕ). [k<n]·(f(k)))/2","λ(n:ℕ). [n=0]+[n≠0]·(1/2·(3/2)^(n sub 1))"),
		// The comparisons of quicksort on average, whose sums up to the
		// argument scale by (m+2)/m.
		Case("HistoryQuicksort","μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then 0 else n-1+2/(n:ℝ)*∑(k:ℕ). [k<n]·(f(k))","λ(n:ℕ). (∑(x:ℕ). [x<n]·(((x+1)⁻¹:ℝ)))·(2·n+2)-4·n",false),
		// Sums that weigh the values below the argument, by weights that do not
		// read the index, with a rest that does not read the recursion, and with
		// the values also read in the reverse order: the rows at the plain sum,
		// weighed.
		Case("HistoryWeightedScaled","μ(f:ℕ→ℝ).λ(n:ℕ). 1+∑(k:ℕ). [k<n]·(2*f(k))","λ(n:ℕ). (3^n:ℝ)",false),
		Case("HistoryWeightedRest","μ(f:ℕ→ℝ).λ(n:ℕ). 1+∑(k:ℕ). [k<n]·(f(k)+k)","λ(n:ℕ). (2·2^n-n-1:ℝ)"),
		// A rest beside the calls under a base case: the rows at the plain sum
		// read the definedness of the argument, which their rest is strict in.
		Case("HistoryWeightedRestBase","μ(f:ℕ→ℝ).λ(n:ℕ). if n=0 then 0 else ∑(k:ℕ). [k<n]·(f(k)+1)","λ(n:ℕ). (2^n-1:ℝ)"),
		Case("HistoryWeightedRestShifted","μ(f:ℕ→ℝ).λ(n:ℕ). if n=0 then 1 else ∑(k:ℕ). [k<n]·(f(k)+2)","λ(n:ℕ). [n=0]+[n≠0]·(5·2^(n sub 1)-2)"),
		Case("HistoryWeightedRestIndexBase","μ(f:ℕ→ℝ).λ(n:ℕ). if n=0 then 0 else ∑(k:ℕ). [k<n]·(f(k)+k)","λ(n:ℕ). (2^n-n-1:ℝ)"),
		Case("HistoryWeightedRestScaled","μ(f:ℕ→ℝ).λ(n:ℕ). if n=0 then 0 else ∑(k:ℕ). [k<n]·(2*f(k)+1)","λ(n:ℕ). (1/2·3^n-1/2:ℝ)"),
		Case("HistoryWeightedRestReflected","μ(f:ℕ→ℝ).λ(n:ℕ). if n=0 then 1 else ∑(k:ℕ). [k<n]·(f(k)+f(n sub 1 sub k)+1)","λ(n:ℕ). [n=0]+[n≠0]·(7/2·3^(n sub 1)-1/2)"),
		// With the weight outside the sum, as the cost of quicksort inside it.
		Case("HistoryWeightedRestAverage","μ(f:ℕ→ℝ).λ(n:ℕ). if n=0 then 0 else (1/(n:ℝ))*∑(k:ℕ). [k<n]·(f(k)+1)","λ(n:ℕ). ∑(x:ℕ). [x<n]·(((x+1)⁻¹:ℝ))"),
		Case("HistoryWeightedRestQuicksort","μ(f:ℕ→ℝ).λ(n:ℕ). if n=0 then 0 else (1/(n:ℝ))*∑(k:ℕ). [k<n]·(f(k)+f(n sub 1 sub k)+n-1)","λ(n:ℕ). (∑(x:ℕ). [x<n]·(((x+1)⁻¹:ℝ)))·(2·n+2)-4·n",false),
		Case("HistoryWeightedReflected","μ(f:ℕ→ℝ).λ(n:ℕ). 1+∑(k:ℕ). [k<n]·(f(k)+f(n sub 1 sub k))","λ(n:ℕ). (3^n:ℝ)",false),
		Case("HistoryWeightedAverage","μ(f:ℕ→ℝ).λ(n:ℕ). if n=0 then 0 else 1+∑(k:ℕ). [k<n]·(f(k)/n)","λ(n:ℕ). ∑(x:ℕ). [x<n]·(((x+1)⁻¹:ℝ))"),
		// Base cases n≤c whose step reads the argument less a literal, as a
		// coefficient: peeled, that reads as the shifted index plus a literal.
		Case("PeeledCountdownScale","μ(f:ℕ→ℝ).λ(n:ℕ). if n≤2 then 0 else f(n sub 1)*(n:ℝ)/((n sub 1):ℝ)+1","λ(n:ℕ). [2≤n]·((∑(x:ℕ). [x<n sub 2]·(((1/2·x+3/2)⁻¹:ℝ)))·(1/2·n))",false),
		Case("PeeledCountdownSum","μ(f:ℕ→ℝ).λ(n:ℕ). if n≤2 then 0 else f(n sub 1)+1+f(n sub 1)/((n sub 1):ℝ)","λ(n:ℕ). [2≤n]·((∑(x:ℕ). [x<n sub 2]·(((1/2·x+3/2)⁻¹:ℝ)))·(1/2·n))",false),
		Case("PeeledCountdownRational","μ(f:ℕ→ℚ).λ(n:ℕ). if n≤1 then 0 else f(n sub 1)+1/((n sub 1):ℚ)","λ(n:ℕ). [n≠0]·(∑(x:ℕ). [x<n sub 1]·((x+1)⁻¹))",false),
		Case("PeeledCountdownInteger","μ(f:ℕ→ℤ).λ(n:ℕ). if n≤3 then 1 else f(n sub 1)+((n sub 2):ℤ)","λ(n:ℕ). [n≤2]+[3≤n]·(floor(1/2·n·(n-3))+1)",false),
		// Tests of the argument decided past a threshold: the values up to it,
		// read at the literals, and the body past it with its tests decided,
		// which the peel shifts down. So a base value inside the step, and the
		// sums of a recursion whose base cases n≤1 its step does not give, also
		// the mean of random descent so, written with distributions.
		Case("KnownInnerBase","μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then 0 else (if n≤2 then 1 else f(n sub 1)+1)","λ(n:ℕ). ([2≤n]·(n-1)+[n=1]:ℝ)",false),
		Case("KnownInnerQuadratic","μ(f:ℕ→ℝ).λ(n:ℕ).if n=0 then 0 else (if n≤2 then 1 else f(n sub 1)+(n:ℝ))","λ(n:ℕ). ([n=1]+[2≤n]·(1/2·(n+n^2)-2):ℝ)",false),
		Case("KnownInnerNatural","μ(f:ℕ→ℕ).λ(n:ℕ).if n=0 then 0 else (if n≤2 then 1 else f(n sub 1)+n)","λ(n:ℕ). [n≠0]·(floorN((n-2)·(1/2·(n-2)+5/2))+1)",false),
		Case("KnownSumsBelow","μ(P:ℕ→ℝ).λ(m:ℕ). if m=0 then 0 else P(m sub 1)+(if (m sub 1)≤1 then 0 else (1/((m sub 1):ℝ))*P(m sub 1)+1)","λ(m:ℕ). [2≤m]·((∑(x:ℕ). [x<m sub 2]·(((1/2·x+3/2)⁻¹:ℝ)))·(1/2·m))",false),
		Case("KnownDescentBaseOne","μ(h:ℕ→ℝ).λ(n:ℕ). if n≤1 then 0 else 1+∑(k:ℕ). [k<n]·((1/(n:ℝ))·h(k))","λ(n:ℕ). [2≤n]·((∑(x:ℕ). [x<n sub 2]·(((1/2·x+3/2)⁻¹:ℝ)))·(1/2)+1)"),
		Case("KnownDescentMean","λ(n:ℕ).massD(weightD(λ(x:ℕ).(x:ℝ),(μ(f:ℕ→Distribution(ℕ)).λ(n:ℕ).if n≤1 then δ(0) else bindD(sumD(λ(k:ℕ). if k<n then scaleD(1/(n:ℝ),δ(k)) else zeroD(ℕ)),λ(k:ℕ).bindD(f(k),λ(v:ℕ).δ(v+1))))(n)))","λ(n:ℕ). [2≤n]·((∑(x:ℕ). [x<n sub 2]·(((1/2·x+3/2)⁻¹:ℝ)))·(1/2)+1)"),
		// The values read in the reverse order alone, f(n-1-k), are the values
		// below the argument as well: the rows at the plain sum, weighed.
		Case("HistoryReversedOnly","μ(f:ℕ→ℝ).λ(n:ℕ). 1+∑(k:ℕ). [k<n]·f(n sub 1 sub k)","λ(n:ℕ). (2^n:ℝ)"),
		Case("HistoryReversedBase","μ(f:ℕ→ℝ).λ(n:ℕ). if n=0 then 1 else ∑(k:ℕ). [k<n]·f(n sub 1 sub k)","λ(n:ℕ). [n=0]+[n≠0]·2^(n sub 1)"),
		Case("HistoryReversedAverage","μ(f:ℕ→ℝ).λ(n:ℕ). if n=0 then 0 else 1+(1/(n:ℝ))*∑(k:ℕ). [k<n]·f(n sub 1 sub k)","λ(n:ℕ). ∑(x:ℕ). [x<n]·(((x+1)⁻¹:ℝ))",false),
		Case("HistoryReversedRest","μ(f:ℕ→ℝ).λ(n:ℕ). if n=0 then 0 else ∑(k:ℕ). [k<n]·((1/(n:ℝ))·(f(n sub 1 sub k)+1))","λ(n:ℕ). ∑(x:ℕ). [x<n]·(((x+1)⁻¹:ℝ))",false),
		Case("HistoryReversedMass","μ(f:ℕ→ℝ).λ(n:ℕ). if n=0 then 1 else ∑(k:ℕ). [k<n]·((1/(n:ℝ))·f(n sub 1 sub k))","λ(n:ℕ). (1:ℝ)"),
		// Quicksort as written, its pivot at k and the calls on both sides.
		Case("HistoryWeightedQuicksort","μ(f:ℕ→ℝ).λ(n:ℕ). if n=0 then 0 else n-1+(1/(n:ℝ))*∑(k:ℕ). [k<n]·(f(k)+f(n sub 1 sub k))","λ(n:ℕ). (∑(x:ℕ). [x<n]·(((x+1)⁻¹:ℝ)))·(2·n+2)-4·n",false),
		// With the base cases n≤1, as quicksort is written, which its step gives
		// at one from zero: the recursion with the base case at zero alone.
		Case("HistoryWeightedQuicksortBase","μ(f:ℕ→ℝ).λ(n:ℕ). if n≤1 then 0 else n-1+(1/(n:ℝ))*∑(k:ℕ). [k<n]·(f(k)+f(n sub 1 sub k))","λ(n:ℕ). (∑(x:ℕ). [x<n]·(((x+1)⁻¹:ℝ)))·(2·n+2)-4·n",false),
		Case("HistoryWeightedQuicksortBelow","μ(f:ℕ→ℝ).λ(n:ℕ). if n<2 then 0 else n-1+(1/(n:ℝ))*∑(k:ℕ). [k<n]·(f(k)+f(n sub 1 sub k))","λ(n:ℕ). (∑(x:ℕ). [x<n]·(((x+1)⁻¹:ℝ)))·(2·n+2)-4·n",false),
		// Quicksort with a pivot drawn uniformly: its mean number of comparisons,
		// with the guards of the sums of its rows on means dropped where they
		// hold below their bounds, and with the base cases n≤1 as written.
		Case("RandomQuicksortMean","λ(n:ℕ).massD(weightD(λ(x:ℕ).(x:ℝ),(μ(f:ℕ→Distribution(ℕ)).λ(n:ℕ).if n=0 then δ(0) else bindD(sumD(λ(k:ℕ). if k<n then scaleD(1/(n:ℝ),δ(k)) else zeroD(ℕ)),λ(k:ℕ).bindD(f(k),λ(a:ℕ).bindD(f(n sub 1 sub k),λ(b:ℕ).δ(a+b+(n sub 1))))))(n)))","λ(n:ℕ). (∑(x:ℕ). [x<n]·(((x+1)⁻¹:ℝ)))·(2·n+2)-4·n",false),
		Case("RandomQuicksortMeanBase","λ(n:ℕ).massD(weightD(λ(x:ℕ).(x:ℝ),(μ(f:ℕ→Distribution(ℕ)).λ(n:ℕ).if n≤1 then δ(0) else bindD(sumD(λ(k:ℕ). if k<n then scaleD(1/(n:ℝ),δ(k)) else zeroD(ℕ)),λ(k:ℕ).bindD(f(k),λ(a:ℕ).bindD(f(n sub 1 sub k),λ(b:ℕ).δ(a+b+(n sub 1))))))(n)))","λ(n:ℕ). (∑(x:ℕ). [x<n]·(((x+1)⁻¹:ℝ)))·(2·n+2)-4·n",false),
		// Random descent that pays a cost reading the argument at each step, as
		// quickselect for the minimum does: its masses one, its mean.
		Case("RandomDescentCostMass","λ(n:ℕ).massD((μ(f:ℕ→Distribution(ℕ)).λ(n:ℕ).if n=0 then δ(0) else bindD(sumD(λ(k:ℕ). if k<n then scaleD(1/(n:ℝ),δ(k)) else zeroD(ℕ)),λ(k:ℕ).bindD(f(k),λ(v:ℕ).δ(v+n))))(n))","λ(n:ℕ). (1:ℝ)"),
		Case("RandomDescentCostMean","λ(n:ℕ).massD(weightD(λ(x:ℕ).(x:ℝ),(μ(f:ℕ→Distribution(ℕ)).λ(n:ℕ).if n=0 then δ(0) else bindD(sumD(λ(k:ℕ). if k<n then scaleD(1/(n:ℝ),δ(k)) else zeroD(ℕ)),λ(k:ℕ).bindD(f(k),λ(v:ℕ).δ(v+(n sub 1)))))(n)))","λ(n:ℕ). -2·(∑(x:ℕ). [x<n]·(((x+1)⁻¹:ℝ)))+2·n",false),
	];
}
private void run(string directory=""){
	foreach(c;cases()){
		auto owner=Session.open(),a=owner.arena; FunctionSyntax s; s.declare("a:ℕ,d:ℕ,n:ℕ");
		auto r=s.run(a,c.source,[],Options(DensityMode.preserve,true)),output=s.format(a,r); enforce(!r.exhausted,c.name~" exhausted");
		enforce(output==c.expected,c.name~": "~output);
		auto again=s.run(a,output); enforce(s.format(a,again)==output||!c.stable,c.name~" round trip");
		if(!r.scalarOnly) enforce(r.bindings.normalize(r.reduction.output,4096,true).output==r.reduction.output,c.name~" not normalized");
		auto proof=s.exportCertificate(a,r);
		if(c.name.indexOf("Growth")==0) enforce(proof.indexOf("NaturalGrowth.bound")>=0,c.name~" missing order proof");
		if(c.name=="LoopStatesUniform") enforce(proof.indexOf("((fun (k : ")>=0,c.name~" states without their type");
		if(c.name=="IntegerPath"){
			auto limited=r.bindings.normalize(r.reduction.input,64,true);
			enforce(limited.exhausted&&limited.steps<=64,"tuple descent exceeded an explicit budget");
		}
		if(c.name.indexOf("Shifted")==0&&c.name!="ShiftedBelowBase"&&c.name!="ShiftedDomain") enforce(proof.indexOf("Recursion.fixed_shift")>=0,c.name~" missing shift proof");
		if(c.name.indexOf("Peeled")==0||c.name.indexOf("ZeroBasePeeled")==0) enforce(proof.indexOf("Recursion.fixed_peel")>=0,c.name~" missing peel proof");
		if(c.name.indexOf("ZeroBase")==0) enforce(proof.indexOf("Recursion.mask_zero_base")>=0,c.name~" missing base value proof");
		if(c.name.indexOf("Positive")==0) enforce(proof.indexOf("Recursion.zero_test_canon")>=0,c.name~" missing zero test");
		if(c.name.indexOf("BelowOne")==0) enforce(proof.indexOf("Recursion.zero_test_base")>=0,c.name~" missing zero base test");
		if(c.name.indexOf("Phase")==0||c.name.indexOf("CountdownPhase")==0||c.name.indexOf("ClimbPhase")==0||c.name.indexOf("LaggedPhase")==0) enforce(proof.indexOf("Phase.solve")>=0,c.name~" missing phase proof");
		if(c.name.indexOf("PhaseOrderTwo")==0||c.name.indexOf("LaggedPhase")==0) enforce(proof.indexOf("Phase.lt_off")>=0||proof.indexOf("Phase.le_off")>=0,c.name~" missing base test of order two");
		if(c.name.indexOf("TupleChoice")==0) enforce(proof.indexOf("Recursion.choice_conditional ")>=0,c.name~" missing choice of tuples");
		if(c.name.indexOf("TupleTotal")==0) enforce(proof.indexOf("SetFixed.defined_choice ")>=0,c.name~" missing domain of a choice of tuples");
		// A parameter beside the call alone needs none.
		if(c.name.indexOf("Given")==0) enforce((proof.indexOf("Recursion.given ")>=0)==(c.name!="GivenStep"),c.name~" missing solution for a given value");
		if(c.name.indexOf("Diagonal")==0) enforce(proof.indexOf("Recursion.fixed_diagonal ")>=0,c.name~" missing recursions along the differences");
		if(c.name.indexOf("Affine")==0) enforce(proof.indexOf("Recursion.affine_value ")>=0,c.name~" missing power of the factor");
		if(c.name.indexOf("Verified")==0) enforce(proof.indexOf("Recursion.verified_value ")>=0,c.name~" missing induction on a measure");
		if(c.name.indexOf("Completed")==0) enforce(proof.indexOf("Recursion.fixed_completed ")>=0,c.name~" missing values beyond the base");
		if(c.name.indexOf("Prior")==0&&c.name!="PriorFirst"&&c.name!="PriorMean"&&c.name!="PriorCatalan") enforce(proof.indexOf("Recursion.history_unfold ")>=0,c.name~" missing values below the argument");
		if(c.name.indexOf("Product")==0&&c.name!="ProductAffineKept") enforce(proof.indexOf("Recursion.product_value ")>=0,c.name~" missing product of the factors");
		if(c.name.indexOf("DomainOfProduct")==0) enforce(proof.indexOf(c.name=="DomainOfProduct"?"Recursion.product_domain ":"Recursion.product_domain_below ")>=0,c.name~" missing domain of the product");
		if(c.name.indexOf("Returned")==0&&c.name!="ReturnedKept"&&c.name!="ReturnedThree") enforce(proof.indexOf("Recursion.fixed_exit ")>=0,c.name~" missing end of the calls");
		if(c.name.indexOf("Stepped")==0&&c.name!="SteppedKept") enforce(proof.indexOf(c.name.indexOf("SteppedDown")==0?"Recursion.fixed_orbit_down ":"Recursion.fixed_orbit ")>=0,c.name~" missing number of the calls");
		if(c.name.indexOf("ProductOf")==0&&c.name.indexOf("Sums")>0) enforce(proof.indexOf("Recursion.join_same (")>=0&&proof.indexOf(" = Value.add)")>=0,c.name~" missing sum of two multiples");
		if(c.name.indexOf("RangeChoice")==0) enforce(proof.indexOf(".range ")>=0&&proof.indexOf(".eval_range")>=0,c.name~" missing program of a bounded choice");
		if(c.name.indexOf("CallsBelow")==0&&c.name.indexOf("At")==c.name.length-2) enforce(proof.indexOf("Recursion.history_unfold ")>=0&&proof.indexOf("Recursion.Below.")>=0,c.name~" missing calls below");
		if(c.name.indexOf("Pascal")==0) enforce(proof.indexOf("Recursion.PascalRows ")>=0,c.name~" missing rows of the triangle");
		if(c.name.indexOf("Component")==0) enforce(proof.indexOf("Recursion.value_known ")>=0,c.name~" missing recursions on the components");
		if(c.name=="PredecessorProduct") enforce(proof.indexOf(" ξ ρ).symm)")>=0,c.name~" missing normal rows");
		if(c.name.indexOf("ValueTest")==0) enforce(proof.indexOf("SetFixed.domain_univ_within ")>=0,c.name~" missing domain of a recursion that tests its values");
		if(c.name.indexOf("Tensor")==0) enforce(proof.indexOf("Recursion.tensor_cases ")>=0,c.name~" missing components of an operation");
		if(c.name.indexOf("Accumulate")==0&&c.name.indexOf("Accumulator")!=0||c.name.indexOf("Polynomial")==0&&c.name!="PolynomialConstant") enforce(proof.indexOf("Accumulate.value_of_rows ")>=0,c.name~" missing recursions on the coefficients");
		if(c.name.indexOf("Kept")==0) enforce(proof.indexOf(c.name=="KeptSum"||c.name=="KeptAddition"?"Accumulate.solved_at ":"Recursion.fixed_kept ")>=0,c.name~" missing recursion on some components of the state");
		if(c.name.indexOf("Let")==0) enforce(proof.indexOf(".beta ")>=0,c.name~" missing reduced application");
		if(c.name=="LetDouble"||c.name=="LetFibonacci") enforce(proof.indexOf("Ascent.guard_defined ")>=0,c.name~" missing strict test of the argument");
		if(c.name=="PolynomialConstant"||c.name=="AccumulatorConstantBase"||c.name=="ConstantStates"||c.name=="ConstantThree"||c.name=="ConstantProduct") enforce(proof.indexOf("Recursion.verified_value")>=0,c.name~" missing constant");
		if(c.name.indexOf("Accumulator")==0&&c.name!="AccumulatorConstantBase"||c.name=="CurriedCount"||c.name=="CurriedDoubling"||c.name=="CurriedBranches") enforce(proof.indexOf("Accumulate.solve")>=0||proof.indexOf("Recursion.Iterated.solution")>=0||proof.indexOf("Recursion.Family.solution")>=0,c.name~" missing accumulator proof");
		if(c.name.indexOf("Accumulators")==0) enforce(proof.indexOf("Accumulate.call_prod")>=0||proof.indexOf("Recursion.Iterated.solution")>=0||proof.indexOf("Recursion.Family.solution")>=0,c.name~" missing applied accumulators");
		if(c.name.indexOf("Ascending")==0&&c.name!="AscendingAtPoint") enforce(proof.indexOf("Accumulate.climb")>=0,c.name~" missing climb proof");
		if(c.name.indexOf("Threshold")==0) enforce(proof.indexOf("Accumulate.threshold ")>=0,c.name~" missing threshold proof");
		if(c.name.indexOf("Descending")==0&&c.name!="DescendingAtPoint") enforce(proof.indexOf("Accumulate.countdown")>=0,c.name~" missing countdown proof");
		if(c.name.indexOf("Particular")==0) enforce(proof.indexOf("ProductRecurrence.solve_tail")>=0,c.name~" missing checked recurrence solution");
		if(c.name.indexOf("RationalLinear")==0) enforce(proof.indexOf("Summation.solve_linear")>=0&&proof.indexOf("AffineRecurrence.oneQ")>=0,c.name~" missing rational linear solution");
		if(c.name.indexOf("OpenForcing")==0) enforce(proof.indexOf("Summation.solve_linear")>=0,c.name~" missing open sum over the product");
		if(c.name=="OpenForcingCollected") enforce(proof.indexOf("StrictPolynomial.agree")>=0,c.name~" missing collected scales");
		// The factors n/(n+1)+1/(n+1) are 1 with their quotients apart.
		if(c.name.indexOf("RealLinearCollected")==0) enforce(proof.indexOf("StrictPolynomial.agree")>=0&&(c.name=="RealLinearCollected"||c.name=="RealLinearCollectedRows"?proof.indexOf("QuotientsApart.real")>=0&&proof.indexOf("Summation.solve_prefix")>=0:proof.indexOf("Summation.solve_linear")>=0),c.name~" missing collected linear solution");
		if(c.name.indexOf("SolvedValues")==0) enforce(proof.indexOf(":= .beta")>=0&&(proof.indexOf("lamPointwiseDirect")>=0||c.name=="SolvedValuesWide"),c.name~" missing applied values");
		if(c.name.indexOf("Decided")==0) enforce(proof.indexOf("Phase.step_rows")>=0,c.name~" missing decided choice");
		if(c.name.indexOf("Known")==0) enforce(proof.indexOf("Recursion.fixed_known ")>=0,c.name~" missing values up to the threshold");
		// The sums below the argument where the solvers close them, else the sums
		// up to it.
		if(c.name.indexOf("History")==0) enforce(proof.indexOf("Binding.fixed_prefix_expr")>=0||proof.indexOf("Binding.fixed_prefix_upto_expr")>=0||
			proof.indexOf("Binding.fixed_prefix_body_expr")>=0||proof.indexOf("Binding.fixed_prefix_upto_body_expr")>=0,c.name~" missing sums below the argument");
		if(c.name.indexOf("HistoryWeighted")==0) enforce(proof.indexOf("Binding.weighted_body")>=0,c.name~" missing weighed rows");
		if(c.name.indexOf("HistoryWeightedRest")==0&&c.name!="HistoryWeightedRest") enforce(proof.indexOf("Ascent.guard_defined ")>=0,c.name~" missing strict guards of the argument");
		if(c.name=="HistoryWeightedRestQuicksort") enforce(proof.indexOf("SummationAlgebra.range_add ")>=0,c.name~" missing sums of the parts of their terms");
		if(c.name=="HistoryWeightedReflected"||c.name=="HistoryWeightedQuicksort") enforce(proof.indexOf("Binding.reflected_")>=0,c.name~" missing reverse order");
		if(c.name.indexOf("RandomQuicksortMean")==0) enforce(proof.indexOf("Recursion.fixed_pick_moment ")>=0,c.name~" missing moments of a draw below the argument");
		if(c.name=="RandomQuicksortMean") enforce(proof.indexOf("Summation.range_guard ")>=0,c.name~" missing guards of the sums dropped");
		if(c.name=="RandomQuicksortMeanBase"||c.name.indexOf("HistoryWeightedQuicksortB")==0) enforce(proof.indexOf("Binding.fixed_lower_base_expr ")>=0,c.name~" missing lowered base cases");
		if(c.name=="RandomDescentCostMass") enforce(proof.indexOf("Recursion.fixed_pick_mass")>=0,c.name~" missing masses of a draw below the argument");
		if(c.name=="RandomDescentCostMean") enforce(proof.indexOf("Recursion.fixed_pick_moment ")>=0,c.name~" missing moments of a draw below the argument");
		if(["HistoryDoubling","HistoryNatural","HistoryRational","HistoryLinear","HistoryParameter"].canFind(c.name)) enforce(proof.indexOf("Binding.fixed_prefix_expr")>=0,c.name~" missing sums read at the predecessor");
		if(c.name.indexOf("CountdownDecided")==0||c.name.indexOf("ClimbDecided")==0) enforce(proof.indexOf("Phase.step_rows")>=0&&proof.indexOf("_above (sv := ")>=0,c.name~" missing decided threshold");
		if(c.name.indexOf("FactoredSplit")==0) enforce(proof.indexOf("StepFactor.assoc")>=0,c.name~" missing regrouped choice");
		if(c.name.indexOf("PrefixAround")==0) enforce(proof.indexOf("Summation.solve_prefix")>=0&&proof.indexOf("StepFactor.left_comm")>=0,c.name~" missing regrouped summands");
		if(c.name=="PiecewiseZeroForcing") enforce(proof.indexOf("SummationAlgebra.range_mask_zero")>=0&&proof.indexOf("SummationAlgebra.range_mask_nonzero")>=0,c.name~" missing zero test bounds");
		if(c.name.indexOf("Swapped")>=0) enforce(proof.indexOf("_swap _")>=0,c.name~" missing swapped zero test");
		if(c.name.indexOf("Flipped")>=0) enforce(proof.indexOf("Recursion.zero_test_base_swap _ ")>=0&&proof.indexOf(" _ _ rfl _ _)")>=0,c.name~" missing flipped rows");
		if(c.name.indexOf("Refined")==0&&c.name!="RefinedOutside") enforce(proof.indexOf("Recursion.fixed_guard")>=0,c.name~" missing guard proof");
		if(c.name.indexOf("Bound")==0&&c.name!="BoundAtFive"){
			// A test on the parameter can move outside the recursion. Check
			// the two solutions separately when that happens.
			if(c.name.indexOf("BoundOrder")==0||c.name=="BoundChoiceStart"||c.name=="BoundChoiceRatio"){
				import std.string:count;
				auto solver=c.name=="BoundOrderLinear"?"LinearRecurrence.solve_matrix ":"AffineRecurrence.solve_matrix ";
				enforce(proof.indexOf(".lamPointwise ")>=0&&proof.indexOf("Recursion.mask_branch ")>=0&&
					proof.count(solver)==2,c.name~" missing solutions of the two branches");
			}else enforce(proof.indexOf(".lamOpened")>=0,c.name~" missing opened parameter");
		}
		if(c.name.indexOf("Squaring")==0||c.name=="BoundCubing") enforce(proof.indexOf("ProductRecurrence.solve_tail")>=0,c.name~" missing power proof");
		if(c.name.indexOf("Countdown")==0&&c.name!="CountdownAtFive") enforce(proof.indexOf("IntegerCountdown.solve")>=0,c.name~" missing countdown proof");
		if(c.name.indexOf("Climb")==0) enforce(proof.indexOf("IntegerClimb.solve")>=0,c.name~" missing climb proof");
		if(c.name.indexOf("Lagged")==0) enforce(proof.indexOf("IntegerOrder.solve")>=0,c.name~" missing lagged countdown proof");
		if(c.name.indexOf("Factored")==0) enforce(proof.indexOf("StepFactor.same")>=0,c.name~" missing factored proof");
		if(c.name.indexOf("FactoredProduct")==0) enforce(proof.indexOf("StepFactor.mfactor")>=0,c.name~" missing factored product proof");
		if(c.name.indexOf("FactoredPowers")==0) enforce(proof.indexOf("StepFactor.powers")>=0||proof.indexOf("StepFactor.choice")>=0||proof.indexOf("StepFactor.Chooses.top")>=0,c.name~" missing powers proof");
		if(c.name.indexOf("FactoredPowersNested")==0) enforce(proof.indexOf("StepFactor.Chooses.top")>=0,c.name~" missing nested powers proof");
		if(c.name.indexOf("FactoredPowersInverse")==0) enforce(proof.indexOf("StepFactor.Selects.inverse")>=0,c.name~" missing inverse power proof");
		if(c.name.indexOf("Split")==0) enforce(proof.indexOf("Summation.solve_exp_split")>=0,c.name~" missing split proof");
		if(directory.length) write(buildPath(directory,c.name~".lean"),proof);
	}
	auto owner=Session.open(); FunctionSyntax s; auto r=s.run(owner.arena,cases()[0].source);
	auto limited=r.bindings.normalize(r.reduction.input,0,true),code=r.bindings.exportLean(limited);
	enforce(limited.exhausted&&limited.output==limited.input&&code.indexOf("solve_nat_step")<0,"recurrence solver ignored its budget");
	if(directory.length) write(buildPath(directory,"Budget.lean"),code);
}
unittest{
	run();
	// A recursion on ℕ that steps by two from a single base value, and one on
	// ℤ whose recursion on ℕ stays open, keep their fixed points.
	foreach(source;[
		"μ(f:ℕ→ℕ).λ(n:ℕ).if n=0 then 3 else f(n sub 2)+2",
		"μ(f:ℤ→ℝ).λ(n:ℤ).if n≤0 then 1 else f(n-1)^2+1",
		"μ(f:ℕ→ℝ).λ(n:ℕ).1+(∑(k:ℕ). [k<n]·(f(k)))*(∑(k:ℕ). [k<n]·(f(k)))"]){
		auto owner=Session.open(); FunctionSyntax s; auto r=s.run(owner.arena,source);
		enforce(!r.exhausted&&s.format(owner.arena,r).indexOf("μ(")>=0,"unsupported recurrence was replaced");
	}
	// A call at the same input, a call that leaves the base cases behind, and
	// a call through an undefined subtraction never complete beyond the base.
	foreach(source;["μ(f:ℕ→ℕ).λ(n:ℕ).if n=0 then 3 else f(n)+2","μ(f:ℕ→ℕ).λ(n:ℕ).if n=0 then 3 else f(n+1)+2",
		"μ(f:ℕ→ℕ).λ(n:ℕ).if n=0 then 3 else f(n sub 1)+f(n sub 2)"]){
		auto owner=Session.open(); FunctionSyntax s; auto r=s.run(owner.arena,source);
		enforce(!r.exhausted&&s.format(owner.arena,r)=="λ(n:{n:ℕ | n=0}). 3","base-only recurrence: "~source);
	}
	// The peeled and rewritten closed forms agree with the recursions on their
	// first inputs.
	foreach(c;cases()) if((c.name.indexOf("Peeled")==0||c.name.indexOf("Positive")==0||c.name.indexOf("BelowOne")==0||c.name.indexOf("Flipped")==0||c.name.indexOf("FoldedBase")==0&&c.name!="FoldedBaseParameter"||c.name.indexOf("Phase")==0&&c.name!="PhaseParameters"&&c.name!="PhaseNested"&&c.name!="PhaseInner"||c.name.indexOf("Decided")==0||c.name.indexOf("History")==0||c.name.indexOf("PrefixAround")==0||c.name.indexOf("SolvedValues")==0||c.name.indexOf("ZeroBase")==0||c.name.indexOf("Piecewise")==0||c.name.indexOf("Delayed")==0||
		c.name.indexOf("Lifted")==0&&c.name!="LiftedParameter"||c.name.indexOf("Factored")==0&&c.name.indexOf("FactoredProduct")<0||c.name.indexOf("Split")==0&&c.name!="SplitParameter")&&c.name!="PeeledAtFive"&&c.name!="LiftedFactorialRefined") foreach(n;0..9){
		auto owner=Session.open(); FunctionSyntax s;
		auto direct=s.format(owner.arena,s.run(owner.arena,"("~c.source~")("~to!string(n)~")"));
		auto closed=s.format(owner.arena,s.run(owner.arena,"("~c.expected~")("~to!string(n)~")"));
		enforce(direct==closed,c.name~" at "~to!string(n)~": "~direct~" vs "~closed);
	}
	// On both sides of the tests of the parameter.
	foreach(c;cases()) if(c.name.indexOf("BoundOrder")==0) foreach(x;["-1","0","1/2","1","2"]) foreach(n;0..8){
		auto owner=Session.open(); FunctionSyntax s;
		auto direct=s.format(owner.arena,s.run(owner.arena,"("~c.source~")("~x~")("~to!string(n)~")"));
		auto closed=s.format(owner.arena,s.run(owner.arena,"("~c.expected~")("~x~")("~to!string(n)~")"));
		enforce(direct==closed,c.name~" at "~x~", "~to!string(n)~": "~direct~" vs "~closed);
	}
	// At both values of the parameter.
	foreach(c;cases()) if(c.name.indexOf("FactoredProduct")==0) foreach(b;["true","false"]) foreach(n;0..9){
		auto owner=Session.open(); FunctionSyntax s;
		auto direct=s.format(owner.arena,s.run(owner.arena,"("~c.source~")("~b~")("~to!string(n)~")"));
		auto closed=s.format(owner.arena,s.run(owner.arena,"("~c.expected~")("~b~")("~to!string(n)~")"));
		enforce(direct==closed,c.name~" at "~b~", "~to!string(n)~": "~direct~" vs "~closed);
	}
	// On ℤ, below the threshold and above it.
	foreach(c;cases()) if((c.name.indexOf("Countdown")==0||c.name.indexOf("Climb")==0||c.name.indexOf("Lagged")==0)&&c.name!="CountdownParameter"&&c.name!="CountdownAtFive"&&c.name!="ClimbParameter"&&(c.name.indexOf("CountdownPhase")<0||c.name=="CountdownPhaseStrict")&&(c.name.indexOf("ClimbPhase")<0||c.name=="ClimbPhaseStrict")) foreach(n;-4..12){
		auto owner=Session.open(); FunctionSyntax s;
		auto direct=s.format(owner.arena,s.run(owner.arena,"("~c.source~")("~to!string(n)~")"));
		auto closed=s.format(owner.arena,s.run(owner.arena,"("~c.expected~")("~to!string(n)~")"));
		enforce(direct==closed,c.name~" at "~to!string(n)~": "~direct~" vs "~closed);
	}
	foreach(seed;[0,1,3]) foreach(delta;[0,1,2,5]) foreach(n;0..8) foreach(op;["+","*"]){
		auto owner=Session.open(); FunctionSyntax s;
		auto definition="μ(f:ℕ→ℕ).λ(k:ℕ).if k=0 then "~to!string(seed)~" else f(k sub 1)"~op~to!string(delta);
		auto r=s.run(owner.arena,"("~definition~")("~to!string(n)~")");
		ulong expected=seed; foreach(i;0..n) expected=op=="+"?expected+delta:expected*delta;
		enforce(!r.exhausted&&s.format(owner.arena,r)==to!string(expected),"recurrence evaluation mismatch");
	}
}
int main(string[] args){
	auto directory=args.length>1?args[1]:"build/recurrences"; mkdirRecurse(directory); run(directory);
	writeln(cases().length+1," recurrence-solver certificates"); return 0;
}
