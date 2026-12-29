import QSym.IntegratedKernel
import QSym.PassageSeries
import QSym.RawObservation

/-! A terminal observation of first passage. Reindexing the atoms preserves
the domain of every total test, even when the corresponding series diverges.
The exit value may have an arbitrary type. Only the additional first moment
requires an affine score in the number of draws. -/
noncomputable section
namespace QSym.Distribution.UniformExit
open Atomic

def atoms {α : Type} (off : ℕ) (weight : ℕ → ℝ) (emit : ℕ → α) : Option (D α) :=
  sumNatValue (some fun i => scaleValue (some (weight i)) (some (.dirac (emit (off+i)))))

structure Report {α : Type} (a : Option (D α)) (off : ℕ) (weight : ℕ → ℝ)
    (avg : ℝ) (emit : ℕ → α) : Prop where
  law : TotalEq a (atoms off weight emit)
  mass : massValue a = some 1
  normalized : Normalized a (atoms off weight emit)
  moment : ∀ (f : α → ℝ) (c d : ℝ), (∀ i : ℕ, f (emit i) = c + d * i) →
    (a.bind fun p => integrate p (fun x => some (f x))) = some (c + d * avg)

/-- When every exit emits the same value, there is just one atom,
regardless of how many visits the program needs to reach it. -/
theorem Report.point {α : Type} {a : Option (D α)} {off : ℕ}
    {weight : ℕ → ℝ} {avg : ℝ} {emit : ℕ → α} (r : Report a off weight avg emit)
    (y : α) (e : ∀ i, emit i = y) : TotalEq a (some (.dirac y)) := by
  intro f
  have h := r.moment f (f y) 0 (fun i => by rw [e i, zero_mul, add_zero])
  rw [zero_mul, add_zero] at h
  exact h

#qsym_check_axioms Report.point

theorem Report.expectation {α : Type} {a : Option (D α)} {off : ℕ}
    {weight : ℕ → ℝ} {avg : ℝ} {emit : ℕ → α} (r : Report a off weight avg emit)
    (f : α → ℝ) (c d : ℝ) (h : ∀ i : ℕ, f (emit i) = c + d * i) :
    ConditionalMean a f (c + d * avg) :=
  ⟨1, one_pos, r.mass, by rw [one_mul]; exact r.moment f c d h⟩

theorem report {α σ : Type} {body : (σ → Option (D α)) → σ → Option (D α)}
    {s : σ} {gap : σ → ℝ} {emit : σ → ℕ → α} {K off : ℕ}
    {weight : ℕ → ℝ} {avg : ℝ}
    (display : Display (gap s) K off weight avg) (prior : Integrated.prior body s = none)
    (h : ∀ f : α → ℝ, Follows body gap (fun y i => f (emit y i)) (fun y => some (f y))) :
    Report (Integrated.value body s) off weight avg (emit s) := by
  rw [Integrated.of_increasing prior (Integrated.passage (emit := emit) K display.bound h)]
  let a := incrementSeries (Integrated.stages body s)
  have law : TotalEq a (atoms off weight (emit s)) := by
    intro f
    let t := fun y => some (f y)
    change probe a t = probe (atoms off weight (emit s)) t
    rw [atoms, probe_nat_sum]
    exact ((h f).stages s K display.bound).series.trans (display.shift (fun i => f (emit s i)))
  have mass : massValue a = some 1 := by
    simpa only [zero_mul, add_zero] using
      (h (fun _ => 1)).affine s K display.bound 1 0 (by simp)
  refine ⟨law, mass, law.normalized_of_mass_one (law.mass.symm.trans mass), ?_⟩
  intro f c d hf
  rw [← display.mean_eq]
  exact (h f).affine s K display.bound c d hf

#qsym_check_axioms Report.expectation
#qsym_check_axioms report
end QSym.Distribution.UniformExit
