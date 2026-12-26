import QSym.RowChance
import QSym.RowEvidence

/-! Computed sizes occur in the fuel, loop test, empty buffer and the
callback itself. Substitute once throughout, after proving definedness. -/
noncomputable section
namespace QSym.Distribution.IndependentProduct.StagedRow
open Functions

variable {α : Type}

def computed (size : Option ℕ) (write : Write α) (f : ℕ → Option (D (D α))) :=
  bindValue (runAt (addN.apply size (some 1)) size write
    (fun i k => bindValue (f i) (some fun m => check m k)) Presentation.dirac)
    (some fun m => check m (fun x => some (.dirac (.dirac x))))

theorem computedEvidence {size : Option ℕ} {n : ℕ} (hs : size = some n)
    {write : Write α} (hw : Extends write) (f : Option ℕ → ℕ → Option (D (D α)))
    {d : ℕ → D α} (hf : MarkedFactors n (f (some n)) d) :
    Evidence (computed size write (f size)) (withFailure (independent n d view) 0)
      (bindValue (computed size write (f size)) (some some)) (independent n d view) := by
  subst size
  exact markedEvidence hw (successor n) hf

section Size
variable {x y : Option ℕ} {a b : ℕ}

theorem knownSize (m : ℕ) : (some m : Option ℕ) = some m := rfl

theorem addSize (hx : x = some a) (hy : y = some b) :
    addN.apply x y = some (a + b) := by simp [hx,hy,addN,Function2.apply]

theorem mulSize (hx : x = some a) (hy : y = some b) :
    mulN.apply x y = some (a * b) := by simp [hx,hy,mulN,Function2.apply]

theorem powSize (hx : x = some a) (hy : y = some b) :
    powNN.apply x y = some (a ^ b) := by simp [hx,hy,powNN,Function2.apply]

theorem divide (hx : x = some a) (d : ℕ) (hd : d ≠ 0) :
    divN.apply x (some d) = some (a / d) := by
  simp [hx,divN,Function2.apply,hd]
  rfl
end Size

def Index.atSize (s : Option ℕ) (i : ℕ) : Index → Option ℕ
  | .position => some i
  | .size => s
  | .constant k => some k
  | .plus a b => addN.apply (a.atSize s i) (b.atSize s i)
  | .minus a b => subN.apply (a.atSize s i) (b.atSize s i)
  | .left k a => mulN.apply (some k) (a.atSize s i)
  | .right a k => mulN.apply (a.atSize s i) (some k)

theorem Index.atKnown (a : Index) (n i : ℕ) : a.atSize (some n) i = a.read n i := by
  induction a <;> simp_all [atSize, read]

def ratioAt (p : Ratio) (s : Option ℕ) (i : ℕ) :=
  let q := fun a : Index => castZQ.apply (castNZ.apply (a.atSize s i))
  let r := mulQ.apply (q p.a) (invQ.apply (q p.b))
  let v := if p.flip then addQ.apply (mulQ.apply (some (-1)) r) (some 1) else r
  bindValue (Binding.conditionalValue (nonzeroN.apply s)
    (diracValue (diracValue v)) (some (.dirac .zero))) (some fun m => check m flipQ)

theorem sizeFactors (n : ℕ) (p : Ratio) (ok : p.valid = true) :
    MarkedFactors n (ratioAt p (some n)) (coins (p.real n)) := by
  have hf := ratioFactors n (.assert (.nonzero .size) .done) p (Bool.and_eq_true_iff.mpr ⟨rfl,ok⟩)
  refine ⟨fun i hi => ?_,hf.unit⟩
  rw [←hf.read i hi]
  simp only [ratioAt, Index.atKnown]
  rfl

#qsym_check_axioms computedEvidence
#qsym_check_axioms divide
#qsym_check_axioms sizeFactors
end QSym.Distribution.IndependentProduct.StagedRow
