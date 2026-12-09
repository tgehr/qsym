import QSym.DistributionAtomicIdentity
import QSym.DistributionAtomicPointCharge
import QSym.DistributionSum

/-! For a chart-free real distribution, the density is zero where the
singleton charge is both defined and zero. Absolute summability in the
countable case is part of both observer definitions. -/
noncomputable section
namespace QSym.Distribution.Atomic
open scoped Classical

private def chargeRow (s : RealDensityFibre) (q : Option ℝ) : Prop :=
  (s.regular = some 0 ∧ q = some s.charge) ∨ (s.regular = none ∧ q = none)

private theorem charge_sum (f : ℤ → RealDensityFibre) (q : ℤ → Option ℝ)
    (h : ∀ i, chargeRow (f i) (q i)) :
    chargeRow ⟨∑' i, (f i).charge,
      if Summable (fun i => |(f i).charge|) then partialSum (fun i => (f i).regular) else none⟩
      (partialSum q) := by
  classical
  by_cases all : ∀ i, (f i).regular = some 0
  · have qs : q = fun i => some (f i).charge := by
      funext i; rcases h i with ⟨_,h⟩ | ⟨bad,_⟩
      · exact h
      · simp [all i] at bad
    have rs : (fun i => (f i).regular) = fun _ => some 0 := funext all
    rw [qs,rs]
    by_cases summ : Summable (fun i => |(f i).charge|)
    · left; simp [summ, partialSum,Real.norm_eq_abs,summ.of_abs,summable_zero]
    · right; simp [summ,partialSum,Real.norm_eq_abs]
  · obtain ⟨i,hi⟩ := Classical.not_forall.mp all
    obtain ⟨bad,bq⟩ := (h i).resolve_left (fun h => hi h.1)
    have failed (g : ℤ → Option ℝ) (h : g i = none) : partialSum g = none := by
      rw [partialSum_eq_value]; exact Summation.undefined_term norm g i h
    right; exact ⟨by simp [failed (fun i => (f i).regular) bad],failed q bq⟩

private theorem represented_charge {d : D ℝ} (h : AtomicShape d) (x : ℝ) :
    chargeRow (realFibre d x) (integrate d (singletonTest (some x))) := by
  induction h with
  | zero => exact Or.inl ⟨rfl,rfl⟩
  | dirac a =>
    left; constructor
    · rfl
    · by_cases eq : x = a <;>
        simp [integrate, singletonTest, awayFromAtom, Value.mask, Value.not, Value.nonzero, Value.mul, Value.add,
          ← sub_eq_add_neg, sub_eq_zero, realFibre, eq, Ne.symm]
  | add _ _ ia ib =>
    rcases ia with ⟨ra,qa⟩ | ⟨ra,qa⟩ <;> rcases ib with ⟨rb,qb⟩ | ⟨rb,qb⟩ <;>
      simp [chargeRow, integrate, realFibre, RealDensityFibre.add, Value.add,ra,rb,qa,qb]
  | scale r _ ia =>
    rcases ia with ⟨ra,qa⟩ | ⟨ra,qa⟩ <;>
      simp [chargeRow, integrate, realFibre, RealDensityFibre.scale, Value.mul,ra,qa]
  | series f _ ih =>
    apply charge_sum (fun i => realFibre (f i) x)
    intro i; by_cases bad : f i = .invalid
    · rw [bad]; exact Or.inr ⟨rfl,rfl⟩
    · exact ih i bad

theorem ReturnsAtoms.density {d : Option (D ℝ)} (h : ReturnsAtoms d) (x : Option ℝ) :
    densityAtValue d x = x.bind (fun _ => Binding.guardValue
      (Value.not (Value.nonzero (massValue (weightValue (some (singletonTest x)) d)))) (some ((0:ℤ):ℝ))) := by
  rcases x with _ | x
  · cases d <;> rfl
  · cases d with
    | none => rfl
    | some d =>
      rw [mass_weight_test]
      change (realFibre d x).density = Binding.guardValue (Value.not (Value.nonzero
        (integrate d (singletonTest (some x))))) (some ((0:ℤ):ℝ))
      rcases represented_charge (h _ rfl) x with ⟨hr,hq⟩ | ⟨hr,hq⟩
      · by_cases z : (realFibre d x).charge = 0 <;> simp [RealDensityFibre.density,z,hr,hq, Value.not,Value.nonzero,Binding.guardValue]
      · simp [RealDensityFibre.density,hr,hq,Value.not,Value.nonzero,Binding.guardValue]

end QSym.Distribution.Atomic
