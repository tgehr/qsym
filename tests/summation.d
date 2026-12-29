module summation_tests;
import qsym;
import std.exception:enforce;
import std.file:write,mkdirRecurse;
import std.path:buildPath;
import std.stdio:writeln;
import std.string:indexOf;
import std.conv:to;
@safe:
private struct Case { string name,input,expected,proof; }
private Case[] cases(){ return [
 // Absolute summability excludes the alternating harmonic series, even after a finite cut.
 Case("ReciprocalAlternatingExact","∑(i:ℕ). (-1:ℝ)^i/(i+1)","undefined(ℝ)","GeometricReciprocal.series"),
 Case("RealIndexZ","λ(x:ℝ). ∑(i:ℤ). [x=(i:ℝ)]·(1/(i+1))","λ(x:ℝ). [x=(floor(x):ℝ)]·(1/(floor(x)+1))","Summation.select_real_Z"),
 Case("RealIndexN","λ(x:ℝ). ∑(i:ℕ). [(i:ℝ)=x]·(i:ℝ)","λ(x:ℝ). [x=(floorN(x):ℝ)]·(floorN(x):ℝ)","Summation.select_real_N"),
 Case("RealIndexNatWeight","λ(x:ℝ). ∑(n:ℕ). [x=(n:ℝ)]·n","λ(x:ℝ). [x=(floorN(x):ℝ)]·floorN(x)","Summation.select_real_N"),
 Case("RealIndexComplex","λ(x:ℝ). ∑(i:ℤ). [x=(i:ℝ)]·cis(i)","λ(x:ℝ). [x=(floor(x):ℝ)]·cis(floor(x))","Summation.select_real_Z"),
 Case("RealIndexPartialWeight","λ(x:ℝ). ∑(i:ℤ). [x=(i:ℝ)]·undefined(ℝ)","λ(x:ℝ). [x=(floor(x):ℝ)]·undefined(ℝ)","Summation.select_real_Z"),
 Case("RealIndexGap","∑(i:ℤ). [(i:ℝ)=(1/2:ℝ)]·undefined(ℝ)","(0:ℝ)"),
 Case("RealIndexOutside","∑(i:ℕ). [(i:ℝ)=(-1:ℝ)]·undefined(ℝ)","(0:ℝ)"),
 Case("RealIndexMissingWeight","∑(i:ℤ). [(i:ℝ)=(-1:ℝ)]·undefined(ℝ)","undefined(ℝ)"),
 Case("RealIndexMissingQuery","∑(i:ℕ). [(i:ℝ)=undefined(ℝ)]·(0:ℝ)","undefined(ℝ)","Summation.select_real_N"),
 Case("PowerProductNegative","∑(i:ℕ).(-1:ℤ)^i*(1/2:ℝ)^i","(2/3:ℝ)","SummationElementary.PowerAt.product"),
 Case("PowerProductGrowingFactor","∑(i:ℕ).(2:ℝ)^i*(1/4:ℝ)^i","(2:ℝ)","SummationElementary.PowerAt.product"),
 Case("PowerProductDiverges","∑(i:ℕ).(-2:ℝ)^i*(1/2:ℝ)^i","undefined(ℝ)","SummationElementary.PowerAt.product"),
 // An upper bound may move over total factors. The pole at the
 // excluded index still matters for a factor outside the mask.
 Case("BoundedProductPole","∑(i:ℕ).mulR([i<4]·(2:ℝ),((i:ℝ)-4)⁻¹)","undefined(ℝ)"),
 Case("BoundedProductSafe","∑(i:ℕ).mulR((i+1:ℝ),[i≤3]·((i:ℝ)-4)⁻¹)","(-77/12:ℝ)","Binding.mul_mask_within"),
 Case("BoundedProductNested","∑(i:ℕ).mulR(mulR((i+2:ℝ),[i<4]·(2:ℝ)),(i+1:ℝ))","(80:ℝ)","Binding.mul_mask_within"),
 Case("BoundedProductShared","λ(h:ℕ→ℕ).∑(i:ℕ).mulR([i<h(0)]·(2:ℝ),(h(0):ℝ))","λ(h:ℕ→ℕ). (2·h(0)^2:ℝ)","Binding.mul_mask_within"),
 Case("PowerProductFinite","∑(i:ℕ).[i<4]·((-2:ℝ)^i*(1/2:ℝ)^i)","(0:ℝ)"),
 Case("PowerProductOffset","∑(i:ℕ).(-1:ℝ)^(i+1)*(1/2:ℝ)^(i+1)","(-1/3:ℝ)","SummationElementary.PowerAt.product"),
 Case("PowerProductImaginary","∑(i:ℕ).ⅈ^i*(1/2:ℝ)^i","1/(1-ⅈ/2)","SummationElementary.PowerAt.product"),
 Case("PowerProductMissing","∑(i:ℕ).undefined(ℝ)^i*(1/2:ℝ)^i","undefined(ℝ)"),
 Case("GuardHoleZ","∑(i:ℤ).guard(i≠-3,(0:ℝ))","undefined(ℝ)","SummationLinearity.missing_guard"),
 Case("GuardHoleTail","∑(i:ℕ).guard(i≤7,(0:ℝ))","undefined(ℝ)","SummationLinearity.missing_guard"),
 Case("GuardHoleAffine","∑(i:ℕ).guard(3*i+1≠13,(0:ℝ))","undefined(ℝ)","SummationLinearity.missing_guard"),
 Case("GuardHoleFunction","λ(f:ℕ→ℝ).∑(i:ℕ).guard(i≠20,f(i))","λ(f:ℕ→ℝ).undefined(ℝ)","SummationLinearity.missing_guard"),
 Case("GuardHoleDisjunction","∑(i:ℤ).guard(2*i+1≤ -20∨1≤i,(0:ℝ))","undefined(ℝ)","SummationLinearity.missing_guard"),
 Case("GuardHoleRange","∑(i:ℕ).[i<100]·guard(i≠80,((1/2:ℝ)^i))","undefined(ℝ)","SummationLinearity.range_missing_guard"),
 Case("GuardHoleUpperEndpoint","∑(i:ℕ).[i<2]·guard(i≠2,(1:ℝ))","2"),
 Case("GuardHoleEmpty","∑(i:ℕ).[i<0]·guard(i≠0,undefined(ℝ))","(0:ℝ)"),
 Case("GuardHoleNonIntegral","∑(i:ℕ).guard(2*i≠7,(0:ℝ))","(0:ℝ)"),
 Case("GuardHoleMasked","∑(i:ℕ).[i≠2]·((1/2:ℝ)^i)","7/4"),
 Case("ZeroSelectorN","∑(i:ℕ). [i=0]","1","SummationMasks.deltaN_zero"),
 Case("ZeroSelectorZ","∑(i:ℤ). [i=0]·sin(i+1)","sin(1)","SummationMasks.deltaZ_zero"),
 Case("ZeroSelectorPole","defined(∑(i:ℕ). [i=0]·1/i)","false"),
 Case("ZeroSelectorMaskedPole","∑(i:ℕ). [i=0]·1/(i-1)","-1"),
 Case("SeparateMasks","∑(i:ℕ). [i<2]·i+[i<4]·i","7","SummationMasks.bounded_add"),
 Case("SeparateInclusiveMasks","∑(i:ℕ). [i≤2]·i+[i<4]·i","9"),
 Case("SeparateMasksPole","defined(∑(i:ℕ). [i<2]·i+[i≤4]·1/(i-3))","false"),
 Case("SeparateEmptyMasks","∑(i:ℕ). [i<0]·(1/0)+[i<3]·i","3"),
 Case("SeparateSymbolicMasks","∑(i:ℕ). [i<n]·(i:ℝ)+[i<m]·i","n*(n-1)/2+m*(m-1)/2"),
 Case("SeparateMasksLambda","λ(k:ℕ). ∑(i:ℕ). [i<k]·(i:ℝ)+[i<2]·i","λ(k:ℕ). (k*(1/2*k-1/2)+1:ℝ)"),
 Case("ExcludedGeometric","∑(i:ℕ). [i≠2]·(1/2)^i","7/4","SummationPrefix.exclude_offset"),
 Case("ExcludedNegativeIndex","∑(i:ℕ). [i≠ -2]·(1/2)^i","2"),
 Case("ExcludedWeightedTail","∑(i:ℕ). [i≠2]·(i:ℝ)*(1/2)^i","3/2"),
 Case("ExcludedDivergentTail","defined(∑(i:ℕ). [i≠2]·(2:ℝ)^i)","false"),
 Case("ExcludedUndefinedOffset","defined(∑(i:ℕ). [i≠(0 sub 1)]·(1/2)^i)","false"),
 Case("ExcludedZero","∑(i:ℕ). [i≠0]·(1/2)^i","1","SummationMasks.exclude_zero"),
 Case("IntegerUpperShift","∑(i:ℤ). [i< -2]·2^i","1/4","SummationPowers.negative"),
 Case("IntegerUpperReal","∑(i:ℤ). [i<0]·(2:ℝ)^i","1"),
 Case("ChoiceZeroReal","λ(f:ℕ→ℝ). ∑(i:ℕ). if i<2 then f(i) else 0","λ(f:ℕ→ℝ). f(0)+f(1)","Recursion.mask_choice_zero"),
 Case("ChoiceZeroComplex","λ(f:ℕ→ℂ). ∑(i:ℕ). if i<2 then f(i) else 0","λ(f:ℕ→ℂ). f(0)+f(1)","Recursion.mask_choice_zero"),
 Case("FiniteZeroBase","λ(h:ℕ→ℝ).massD(weightD(h,sumD(λ(n:ℕ).if n≤2 then scaleD((0:ℝ)^(2 sub n),δ(n)) else zeroD(ℕ))))","λ(h:{h:ℕ→ℝ | ((0∈domain(h)))∧((1∈domain(h)))}). h(2)"),
 Case("CoercedLowerTail","(∑(x:ℤ). [0≤x]·(1/2)^x:ℝ)","2","SummationMasks.castQR_mask"),
 Case("CoercedUpperTail","(∑(x:ℤ). [x<0]·2^x:ℝ)","1"),
 Case("CoercedNestedMasks","(∑(x:ℤ). [0≤x]·[x≤3]·x:ℝ)","6"),
 Case("CoercedAfterBeta","∑(i:ℤ). (λ(j:ℤ). [0≤j∧j≤3]·(1/4:ℝ))(i)","1"),
 Case("CoercedUnmasked","(∑(x:ℤ). (1/2)^x:ℝ)","∑(x:ℤ). ((1/2)^x:ℝ)"),
 Case("IntegerUpperComplex","∑(i:ℤ). [i<0]·(2:ℂ)^i","(1:ℂ)"),
 Case("IntegerUpperZero","defined(∑(i:ℤ). [i<0]·(0:ℝ)^i)","false"),
 Case("IntegerLowerZero","∑(i:ℤ). [0≤i]·(0:ℝ)^i","1"),
 Case("IntegerUpperDivergent","defined(∑(i:ℤ). [i<0]·(1/2)^i)","false"),
 Case("FreshAffineCount","∑(i:ℕ). [2*i+1<n]","floorN(ceil((n-1)/2))","SummationAffine.affineN"),
 Case("FreshAffineLinear","∑(i:ℕ). [2*i+1<n]·i","floorN(floorN(ceil((n-1)/2))*(1/2*floorN(ceil((n-1)/2))-1/2))"),
 Case("AffineNaturalBound","∑(i:ℕ). [2*i+1<n]·(i:ℝ)","floorN(ceil((n-1)/2))*(floorN(ceil((n-1)/2))-1)/2"),
 Case("AffineInclusive","∑(i:ℕ). [2*i+1≤9]·i","10"),
 Case("AffineLowerTail","∑(i:ℕ). [5≤2*i+1]·(1/2)^i","1/2"),
 Case("AffineStrictLower","∑(i:ℕ). [5<2*i+1]·(1/2)^i","1/4"),
 Case("AffineUndefinedOffset","defined(∑(i:ℕ). [2*i+(0 sub 1)<5]·i)","false"),
 Case("RationalSmallCount","∑(i:ℕ). [i<0.1]","1","SummationBounds.rational_lt"),
 Case("RationalCount","∑(i:ℕ). [i<1.1]","2","SummationBounds.rational_lt"),
 Case("RationalInclusiveCount","∑(i:ℕ). [i≤1.1]","2","SummationBounds.rational_le"),
 Case("FreshCount","∑(i:ℕ). [i<n]","floorN(ceil(n))","SummationBounds.roundN_lt"),
 Case("FreshLinear","∑(i:ℕ). [i<n]·i","floorN(floorN(ceil(n))*(1/2*floorN(ceil(n))-1/2))","SummationBounds.roundN_lt"),
 Case("FreshInclusive","∑(i:ℕ). [i≤n]·i","floorN(floorN(floor(n)+1)*(1/2*floorN(floor(n)+1)-1/2))","SummationBounds.roundN_le"),
 Case("RealNaturalInterval","∑(i:ℕ). [1.2≤i∧i<4.1]·i","9"),
 Case("RealIntegerInterval","∑(i:ℤ). [-2.5≤i∧i<3.2]·i","3"),
 Case("NegativeRealBound","∑(i:ℕ). [i< -0.2]·(1/0)","0"),
 Case("RealOpenClosed","∑(i:ℤ). [-2.5<i∧i≤3.2]·i","3"),
 Case("NaturalLiteralSelector","∑(i:ℕ). [i=2]·sin(i)","sin(2)","Summation.shifted_point"),
 Case("NaturalAffineSelector","∑(i:ℕ). [2*i=4]·sin(i)","sin(2)"),
 Case("EmptySelector","∑(i:ℕ). [i+2=0]·(1/0)","0"),
 Case("FiniteExcludedIndex","∑(i:ℕ). [i<10]·[i≠2]·(i:ℝ)","43","SummationAlgebra.range_add"),
 Case("ExcludedPole","∑(i:ℕ). [i<5]·[i≠2]·1/(i-2)","0"),
 Case("IntersectedBounds","∑(i:ℕ). [i<n]·[i<m]·i","[n≠0]·floorN(floorN(min(n,m))*(1/2*floorN(min(n,m))-1/2))","SummationAlgebra.range_mask_lt"),
 Case("ShiftedRange","∑(i:ℕ). [i<n]·[3≤i]·i","[n≠0]·floorN(floorN(n-3)*(1/2*floorN(n-3)+5/2))","SummationAlgebra.range_mask_ge"),
 Case("InclusiveBound","∑(i:ℕ). [i<n]·[i≤2]·i","[n≠0]·floorN(floorN(min(n,3))*(1/2*floorN(min(n,3))-1/2))","SummationAlgebra.range_mask_le"),
 Case("StrictLowerBound","∑(i:ℕ). [i<n]·[2<i]·i","[n≠0]·floorN(floorN(n-3)*(1/2*floorN(n-3)+5/2))","SummationAlgebra.range_mask_gt"),
 Case("ZeroTestBound","∑(i:ℕ). [i<n]·[i=0]·(i+5)","[n≠0]·5","Summation.shifted_point"),
 Case("NonzeroTestBound","∑(i:ℕ). [i<n]·[i≠0]·i","[n≠0]·floorN(floorN(n-1)*(1/2*floorN(n-1)+1/2))","SummationAlgebra.range_mask_nonzero"),
 Case("ZeroTestNatural","∑(i:ℕ). [i<n]·[i+1≤1]·3","[n≠0]·3","SummationAlgebra.offset_le"),
 Case("NonzeroTestNatural","∑(i:ℕ). [i<n]·[2≤i+1]·4","[n≠0]·(4*floorN(n-1))","SummationAlgebra.offset_ge"),
 Case("AffineExponent","∑(i:ℕ). (1/2)^(2*i+3)","1/6","Summation.tail_solution"),
 Case("ShiftedTail","∑(i:ℕ). [3≤i]·(1/2)^i","1/4","Summation.tailN_value"),
 Case("LowerIntegerReindex","∑(i:ℤ). [0≤i]·(1/2)^i","2","SummationTails.lowerZ"),
 Case("UpperIntegerReindex","∑(i:ℤ). [i<0]·2^i","1","SummationTails.upperZ"),
 Case("Example","∑(i:ℕ). [i<n]·i","floorN(n*(1/2*n-1/2))","Summation.range_solution_partial"),
 Case("Ascii","sum(i:ℕ). [i<5]*i","10"),
 Case("FiniteInclusive","∑(i:ℕ). [i≤5]·i","15"),
 Case("Empty","∑(i:ℕ). [i<0]·(1/0)","0"),
 Case("Singleton","∑(i:ℕ). [i<1]·(i+7)","7"),
 Case("LargeFinite","∑(i:ℕ). [i<100]·i","4950"),
 Case("Squares","∑(i:ℕ). [i<n]·(i:ℝ)^2","n*(n-1)*(2*n-1)/6"),
 Case("Cubes","∑(i:ℕ). [i<n]·(i:ℝ)^3","n^2*(n-1)^2/4"),
 Case("PolynomialGeometric","∑(i:ℕ). [i<n]·(i:ℝ)*(1/2)^i","2-(2*n+2)*(1/2)^n"),
 Case("FiniteGeometric","∑(i:ℕ). [i<n]·(2:ℝ)^i","2^n-1"),
 Case("SymbolicFinite","∑(i:ℕ). [i<n]·q^i","[q≠1]·(q^n/(q-1)-1/(q-1))+[q=1]·n","Summation.range_solution_partial"),
 Case("FiniteRatioOne","∑(i:ℕ). [i<n]·(1:ℝ)^i","(n:ℝ)"),
 Case("FiniteRatioZero","∑(i:ℕ). [i<n]·(0:ℝ)^i","[0<n]·(1:ℝ)"),
 Case("NaturalInterval","∑(i:ℕ). [2≤i∧i<5]·i","9","Summation.interval_convertN"),
 Case("IntegerInterval","∑(i:ℤ). [-2≤i∧i<4]·i","3","Summation.interval_convertZ"),
 Case("StrictInterval","∑(i:ℤ). [-2<i∧i<4]·i","5","Summation.boundsZ"),
 Case("ClosedInterval","∑(i:ℤ). [-2≤i∧i≤4]·i","7"),
 Case("OpenClosedInterval","∑(i:ℕ). [2<i∧i≤5]·i","12","Summation.boundsN"),
 Case("ReversedInterval","∑(i:ℤ). [4≤i∧i<2]·(1/0)","0"),
 Case("NaturalDelta","∑(i:ℕ). [i=n]·i","n","Summation.deltaN"),
 Case("IntegerDelta","∑(i:ℤ). [i=-2]·i","-2","Summation.deltaZ_offset"),
 Case("PointShifted","∑(i:ℕ). [i+1=n]·q^i","[n≠0]·q^(n sub 1)","Summation.shifted_point"),
 Case("PointShiftedBoth","∑(i:ℕ). [i+m=n]·q^i","[m≤n]·q^(n sub m)","Summation.shifted_point"),
 Case("PointShiftedReversed","∑(i:ℕ). [5=i+n]·q^i","[n≤5]·q^(5 sub n)","Summation.shifted_point"),
 Case("PointShiftedBelow","∑(i:ℕ). [i<m]·([i+1=n]·q^i)","[n≠0∧n≤m]·q^(n sub 1)","Summation.shifted_point"),
 Case("PointMultiple","∑(i:ℕ). [2·i=n]·q^i","[2·divN(n,2)=n]·q^divN(n,2)","Summation.multiple_point"),
 Case("PointInteger","∑(i:ℤ). [i+1=a]·(1/2)^abs(i)","(1/2)^abs(a-1)","Summation.integer_point"),
 Case("PointIntegerOpposite","∑(i:ℤ). [a-i=3]·(1/3)^abs(i)","(1/3)^abs(a-3)","Summation.integer_point"),
 Case("PointNaturalInteger","∑(i:ℕ). [(i:ℤ)=a]·q^i","[0≤a]·q^floorN(a)","Summation.natural_point"),
 Case("PointMissing","defined(∑(i:ℕ). [i+1=n]·(1/(i+1-n)))","n=0"),
 Case("DeltaPartial","defined(∑(i:ℕ). [i=n]·(1/(i-n)))","false"),
 Case("ZeroN","∑(i:ℕ). 0","0"),
 Case("ZeroZ","∑(i:ℤ). (0:ℤ)","0"),
 Case("ZeroQ","∑(i:ℕ). (0:ℚ)","0"),
 Case("ZeroR","∑(i:ℕ). (0:ℝ)","0"),
 Case("ZeroC","∑(i:ℤ). (0:ℂ)","(0:ℂ)"),
 Case("ConstantDiverges","defined(∑(i:ℕ). 1)","false"),
 Case("IntegerConstantDiverges","defined(∑(i:ℤ). (2:ℤ))","false"),
 Case("RationalConstantDiverges","defined(∑(i:ℕ). (1:ℚ))","false"),
 Case("RealConstantDiverges","defined(∑(i:ℕ). (1:ℝ))","false"),
 Case("ComplexConstantDiverges","defined(∑(i:ℕ). (1:ℂ))","false"),
 Case("Geometric","∑(i:ℕ). (1/2)^i","2","Summation.geometric"),
 Case("GeometricQ","∑(i:ℕ). (1/2:ℚ)^i","(2:ℚ)","Summation.geometricQ_literals"),
 Case("GeometricC","∑(i:ℕ). (1/2:ℂ)^i","(2:ℂ)","Summation.geometricC_literals"),
 Case("WeightedPowerShift","∑(i:ℕ). (1/2:ℝ)*(i+3)*(1/2:ℝ)^(i+3)","1/2"),
 Case("WeightedPowerStride","∑(i:ℕ). (3:ℝ)*(i+1)*(1/2:ℝ)^(3+2*i)","2/3","Generated.r_sum_add_power_RN"),
 Case("WeightedPowerOffset","λ(k:ℕ). ∑(i:ℕ). (1/2:ℝ)*(i+3)*(1/2:ℝ)^(i+k)","λ(k:ℕ). 4*(1/2:ℝ)^k"),
 Case("WeightedPowerZero","∑(i:ℕ). (0:ℝ)*(i+1)*(2:ℝ)^(i+1)","(0:ℝ)"),
 Case("WeightedPowerMissing","∑(i:ℕ). (0:ℝ)*(i+1)*undefined(ℝ)^(i+1)","undefined(ℝ)"),
 Case("WeightedPowerProduct","∑(i:ℕ). ((i+1)*(2:ℝ)^i)*((1/4:ℝ)^i*(3:ℝ))","(12:ℝ)","SummationElementary.PowerAt.product"),
 Case("WeightedPowerComplex","∑(i:ℕ). (3:ℂ)*(1/2:ℂ)^(2+i)","(3/2:ℂ)"),
 Case("NegativeRatio","∑(i:ℕ). (-1/2)^i","2/3"),
 Case("GeometricDiverges","defined(∑(i:ℕ). (2:ℝ)^i)","false"),
 Case("AlternatingDiverges","defined(∑(i:ℕ). (-1:ℝ)^i)","false"),
 Case("SymbolicGeometric","∑(i:ℕ). q^i","guard(-1<q∧q<1,1/(1-q))"),
 Case("LinearGeometric","∑(i:ℕ). (i:ℝ)*(1/2)^i","2","SummationLinearity.first_geometricR"),
 Case("SquareGeometric","∑(i:ℕ). (i:ℝ)^2*(1/2)^i","6"),
 Case("CubicGeometric","∑(i:ℕ). (i:ℝ)^3*(1/2)^i","26"),
 Case("WeightedQ","∑(i:ℕ). (i:ℚ)*(1/2:ℚ)^i","(2:ℚ)"),
 Case("WeightedC","∑(i:ℕ). (i:ℂ)*(1/2:ℂ)^i","(2:ℂ)"),
 Case("TwoRatios","∑(i:ℕ). (i:ℝ)*(1/2)^i+(1/3)^i","7/2"),
 Case("PoleSelected","defined(∑(i:ℕ). [i<5]·(1/(i-2)))","false"),
 Case("PoleMasked","∑(i:ℕ). [i<2]·(1/(i-2))","-3/2"),
 Case("UndefinedBound","defined(∑(i:ℕ). [i<(0 sub 1)]·i)","false"),
 Case("UndefinedGeometric","defined(∑(i:ℕ). (1/0)^i)","false"),
 Case("UndefinedEmptyRatio","∑(i:ℕ). [i<0]·(1/0)^i","0"),
 Case("Lambda","λ(k:ℕ). ∑(i:ℕ). [i<k]·i","λ(k:ℕ). floorN(k*(1/2*k-1/2))"),
 Case("Shadowing","(λ(i:ℕ). ∑(i:ℕ). [i<3]·i)(20)","3"),
 Case("NestedFinite","∑(i:ℕ). [i<3]·(∑(j:ℕ). [j<i]·j)","1"),
 Case("AdditiveRecurrence","μ(f:ℕ→ℕ).λ(k:ℕ).if k=0 then 3 else f(k sub 1)+k","λ(k:ℕ). floorN(k*(1/2*k+1/2))+3","Summation.solve_prefix"),
 Case("HarmonicRecurrence","(μ(f:ℕ→ℝ).λ(k:ℕ).if k=0 then 3 else 1/k+f(k sub 1))(3)","29/6","Summation.solve_prefix"),
 Case("PartialRecurrenceBase","(μ(f:ℕ→ℝ).λ(k:ℕ).if k=0 then 3 else f(k sub 1)+1/(k-2))(0)","3"),
 Case("ComplementLiterals","λ(n:ℕ).∑(k:ℕ).[k≤n]*(2^k*3^(n sub k))","λ(n:ℕ). (3^(n+1)-2^(n+1):ℝ)"),
 Case("ComplementBelow","λ(n:ℕ).∑(k:ℕ).[k<n]*(2^k*3^(n sub 1 sub k))","λ(n:ℕ). (3^n-2^n:ℝ)"),
 Case("ComplementFraction","λ(n:ℕ).∑(k:ℕ).[k<n]*((1/2:ℝ)^(n sub k))","λ(n:ℕ). (-(1/2)^n+1:ℝ)"),
 Case("ComplementPowers","λ(a:ℝ).λ(b:ℝ).λ(n:ℕ).∑(k:ℕ).[k<n]*(a^k*b^(n sub 1 sub k))","λ(a:ℝ). λ(b:ℝ). λ(n:ℕ). [n≠0]·([a≠b]·((a^n-b^n)·(a-b)⁻¹)+[a=b]·(n·b^(n sub 1)))","Summation.range_powers"),
 Case("ComplementReversed","λ(v:ℕ→ℝ).λ(n:ℕ).∑(k:ℕ).[k<n]*v(n sub k)","λ(v:ℕ→ℝ). λ(n:ℕ). ∑(k:ℕ). [k<n]·(v(k+1))","Summation.range_reversed"),
 Case("ComplementTelescopes","λ(n:ℕ).∑(k:ℕ).[k<n]*((n sub k)*(1:ℝ))","λ(n:ℕ). ((1/2·n+1/2)·n:ℝ)","Summation.range_reversed"),
 Case("PartialRecurrenceStep","defined((μ(f:ℕ→ℝ).λ(k:ℕ).if k=0 then 3 else f(k sub 1)+1/(k-2))(3))","false")
 ]; }
int main(string[] args){
 enforce(args.length==2); mkdirRecurse(args[1]);
 uint failed;
 foreach(c;cases()) try{
  auto session=Session.open(),a=session.arena; FunctionSyntax s; if(c.name.indexOf("Fresh")!=0) s.declare("n:ℕ,m:ℕ,q:ℝ,a:ℤ,b:ℤ");
  auto r=s.run(a,c.input,[],Options(DensityMode.preserve,true)),expected=s.run(a,c.expected);
  auto text=s.format(a,r),want=s.format(a,expected);
  bool equivalent(FunctionResult x,FunctionResult y){
   if(s.format(a,x)==s.format(a,y)) return true;
   if(!(x.scalarOnly||x.lowered)||!(y.scalarOnly||y.lowered)) return false;
   auto tx=x.scalar.output,ty=y.scalar.output;
   if(a.sort(tx)==Sort.boolean||a.sort(ty)==Sort.boolean) return false;
   auto target=a.sort(tx)==Sort.complex||a.sort(ty)==Sort.complex?Sort.complex:Sort.real_;
   auto opts=Options(DensityMode.preserve,true); opts.expandPowers=true;opts.expandScalarEmbeddings=true;
   auto check=simplify(a,a.equal(a.castTo(tx,target),a.castTo(ty,target)),[],opts);
   return !check.exhausted&&check.output==a.boolean(true);
  }
  enforce(!r.exhausted&&!expected.exhausted,c.name~" exhausted");
  enforce(equivalent(r,expected),c.name~": "~text~"; expected "~want);
  auto fast=s.run(a,c.input); enforce(!fast.exhausted&&s.format(a,fast)==text,c.name~" trace differs");
  auto roundtrip=s.run(a,text); enforce(!roundtrip.exhausted&&equivalent(r,roundtrip),c.name~" round trip: "~s.format(a,roundtrip));
  auto code=s.exportCertificate(a,r); if(c.proof.length) enforce(code.indexOf(c.proof)>=0,c.name~" missing proof");
  write(buildPath(args[1],c.name~".lean"),code);
  writeln(c.name,": ",text);
 } catch(Exception e){++failed;writeln("FAILED ",c.name,": ",e.msg);}
 enforce(failed==0,to!string(failed)~" summation cases failed");
 foreach(source;["∑(i:ℝ). i","∑(i:ℕ). true","∑(i:ℕ). λ(j:ℕ).j"]){
  bool rejected;try{auto session=Session.open();FunctionSyntax s;s.run(session.arena,source);}catch(Exception){rejected=true;}
  enforce(rejected,"invalid summation accepted: "~source);
 }
 // A step at the argument itself, or above it, never returns: the recursion
 // is its base alone. A step that multiplies by the argument is a factorial,
 // and one that passes the base at some arguments is there at the others.
 foreach(c;[
  ["μ(f:ℕ→ℕ).λ(n:ℕ).if n=0 then 3 else f(n)+n","λ(n:{n:ℕ | n=0}). 3"],
  ["μ(f:ℕ→ℕ).λ(n:ℕ).if n=0 then 3 else f(n+1)+n","λ(n:{n:ℕ | n=0}). 3"],
  ["μ(f:ℕ→ℕ).λ(n:ℕ).if n=0 then 3 else f(n sub 1)*n","λ(n:ℕ). floorN(3·tgamma(n+1))"],
  ["μ(f:ℕ→ℕ).λ(n:ℕ).if n=0 then 3 else f(n sub 2)+n","λ(n:{n:ℕ | n=2·divN(n,2)}). divN(divN(n,2)·(n+(n sub 2·divN(n,2))+2),2)+3"]]){
  auto session=Session.open();FunctionSyntax s;auto r=s.run(session.arena,c[0]);
  enforce(!r.exhausted&&s.format(session.arena,r)==c[1],"recurrence read otherwise: "~s.format(session.arena,r));
 }
 foreach(source;["μ(f:ℕ→ℕ).λ(n:ℕ).if n=0 then 3 else f(n sub 1)*f(n sub 1)+n"]){
  auto session=Session.open();FunctionSyntax s;auto r=s.run(session.arena,source);
  enforce(!r.exhausted&&s.format(session.arena,r).indexOf("μ(")>=0,"unsupported recurrence rewritten");
 }
 foreach(source;["∑(i:ℕ). 1/(i+1)","∑(i:ℕ). (-1:ℝ)^i/(2*i+1)"]){
  auto session=Session.open();FunctionSyntax s;auto r=s.run(session.arena,source);
  enforce(!r.exhausted&&s.format(session.arena,r).indexOf("∑(")>=0,"unknown series given an unchecked value");
 }
 foreach(ratio;[Rational(-1)/Rational(2),Rational(0),Rational(1)/Rational(2),Rational(1),Rational(2)]) foreach(degree;0..4){
  auto session=Session.open(),a=session.arena;FunctionSyntax s;
  auto source="λ(n:ℕ). ∑(i:ℕ). [i<n]·(i:ℝ)^"~to!string(degree)~"*("~to!string(ratio)~")^i";
  auto closed=s.run(a,source);auto formula=s.format(a,closed);
  enforce(!closed.exhausted&&formula.indexOf("∑(")<0,"polynomial-geometric formula missing: "~formula);
  foreach(count;[0,1,2,5,20]){
   Rational expected=Rational(0),power=Rational(1);
   foreach(i;0..count){ auto coefficient=Rational(1);foreach(j;0..degree) coefficient=coefficient*Rational(i);expected=expected+coefficient*power;power=power*ratio; }
   auto actual=s.run(a,"("~formula~")("~to!string(count)~")");
   enforce(!actual.exhausted&&(actual.scalarOnly||actual.lowered)&&a.isNumber(actual.scalar.output)&&a.number(actual.scalar.output)==Number(expected),"finite sum disagrees with independent iteration: "~source);
  }
 }
 struct RealBound {string input;uint strict,inclusive;}
 foreach(bound;[RealBound("-2.1",0,0),RealBound("-0.1",0,0),RealBound("0",0,1),RealBound("0.1",1,1),RealBound("1",1,2),RealBound("1.1",2,2),RealBound("2",2,3),RealBound("2.9",3,3),RealBound("3",3,4)]) foreach(inclusive;0..2) foreach(linear;0..2){
  auto owner=Session.open();FunctionSyntax s;auto a=owner.arena;
  auto source="∑(i:ℕ). [i"~(inclusive?"≤":"<")~bound.input~"]"~(linear?"·i":"");
  auto r=s.run(a,source),count=inclusive?bound.inclusive:bound.strict;
  auto expected=linear?count*(count?count-1:0)/2:count;
  enforce(!r.exhausted&&(r.scalarOnly||r.lowered)&&a.isNumber(r.scalar.output)&&a.number(r.scalar.output)==Number(expected),"rounded count disagrees with enumeration: "~source);
 }
 foreach(source;["λ(n:ℕ). ∑(i:ℕ). [i<n]·[i≠2]·i","λ(n:ℕ). ∑(i:ℕ). [i<n]·[i≠2]·(i:ℝ)"]){
  auto session=Session.open();FunctionSyntax s;auto a=session.arena;
  auto closed=s.run(a,source),formula=s.format(a,closed);
  enforce(!closed.exhausted&&formula.indexOf("∑(")<0,"excluded-index formula missing");
  foreach(count;0..13){
   uint expected;foreach(i;0..count)if(i!=2)expected+=i;
   auto r=s.run(a,"("~formula~")("~to!string(count)~")");
   enforce(!r.exhausted&&(r.scalarOnly||r.lowered)&&a.isNumber(r.scalar.output)&&a.number(r.scalar.output)==Number(expected),"excluded-index formula disagrees with iteration");
  }
 }
 foreach(coefficient;[1,2,3,5]) foreach(offset;[0,1,3]) foreach(bound;[-1,0,1,2,3,8]) foreach(inclusive;0..2) foreach(linear;0..2){
  auto owner=Session.open();FunctionSyntax s;auto a=owner.arena;
  auto source="∑(i:ℕ). ["~to!string(coefficient)~"*i+"~to!string(offset)~(inclusive?"≤":"<")~"("~to!string(bound)~":ℝ)]"~(linear?"·i":"");
  uint expected;foreach(i;0..32)if(inclusive?coefficient*i+offset<=bound:coefficient*i+offset<bound)expected+=linear?i:1;
  auto r=s.run(a,source);
  enforce(!r.exhausted&&(r.scalarOnly||r.lowered)&&a.isNumber(r.scalar.output)&&a.number(r.scalar.output)==Number(expected),"affine bound disagrees with enumeration: "~source~" => "~s.format(a,r));
 }
 foreach(ratio;[Rational(-1)/Rational(2),Rational(0),Rational(1)/Rational(2)]) foreach(index;0..6) foreach(weighted;0..2){
  auto owner=Session.open();FunctionSyntax s;auto a=owner.arena;
  auto source="∑(i:ℕ). [i≠"~to!string(index)~"]·"~(weighted?"(i:ℝ)*":"")~"("~to!string(ratio)~")^i";
  Rational power=Rational(1);foreach(i;0..index)power=power*ratio;
  auto expected=weighted?ratio/((Rational(1)-ratio)*(Rational(1)-ratio))-Rational(index)*power:Rational(1)/(Rational(1)-ratio)-power;
  auto r=s.run(a,source);
  enforce(!r.exhausted&&(r.scalarOnly||r.lowered)&&a.isNumber(r.scalar.output)&&a.number(r.scalar.output)==Number(expected),"excluded geometric value disagrees with identity: "~source~" => "~s.format(a,r));
 }
 auto session=Session.open();FunctionSyntax s;auto r=s.run(session.arena,"∑(i:ℕ). [i<5]·i",[],Options(DensityMode.preserve,true));
 auto limited=r.bindings.normalize(r.reduction.input,0,true);
 enforce(limited.exhausted&&limited.output==limited.input,"sum budget ignored");
 write(buildPath(args[1],"Budget.lean"),r.bindings.exportLean(limited));
 writeln(cases().length+1," summation certificates; 511 independent numeric checks; 3 invalid binders rejected");return 0;
}
