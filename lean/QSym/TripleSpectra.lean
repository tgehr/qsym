import QSym.JordanSpectra
import QSym.AxiomCheck

namespace QSym.TripleSpectra
variable {K : Type} [Field K]

/-- A chain of length three of a root `s ≠ 0`, from the seed `c 0` through
`c 1` to twice `c 2`, which `a` scales by `s`. -/
theorem decomposition (a : Matrix (Fin 3) (Fin 3) K) (s : K) (c : Fin 3 → Fin 3 → K) (hs : s≠0)
    (h0 : a.mulVec (c 0)=s • c 0+c 1)
    (h1 : a.mulVec (c 1)=s • c 1+(c 2+c 2))
    (h2 : a.mulVec (c 2)=s • c 2) (n : ℕ) :
    (a^n).mulVec (c 0) = fun i => s^n*(c 0 i+(n : K)*(s⁻¹*c 1 i)+
      ((n : K)*(n : K)+(-1)*(n : K))*(s⁻¹*(s⁻¹*c 2 i))) := by
  have ht : s*s⁻¹=1 := mul_inv_cancel₀ hs
  induction n with
  | zero => ext i; simp
  | succ n ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec]
    have hv : (a^n).mulVec (c 0) = (s^n) • (c 0+((n : K)*s⁻¹) • c 1+
        (((n : K)*(n : K)+(-1)*(n : K))*(s⁻¹*s⁻¹)) • c 2) := by
      rw [ih]; ext i; simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]; ring
    rw [hv, Matrix.mulVec_smul, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul,
      Matrix.mulVec_smul, h0, h1, h2]
    ext i
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    push_cast
    linear_combination (-(s^n)*(c 1 i+2*(n : K)*s⁻¹*c 2 i))*ht

def value (add mul : Option K → Option K → Option K) (inv : Option K → Option K)
    (pow : Option K → Option ℕ → Option K) (cast : Option ℕ → Option K)
    (r m : Option K) (c : Fin 3 → Fin 3 → Option K) (n : Option ℕ) (i : Fin 3) :=
  mul (pow r n) (add (add (c 0 i) (mul (cast n) (mul (inv r) (c 1 i))))
    (mul (add (mul (cast n) (cast n)) (mul m (cast n))) (mul (inv r) (mul (inv r) (c 2 i)))))

theorem three_value (add mul : Option K → Option K → Option K) (inv : Option K → Option K)
    (pow : Option K → Option ℕ → Option K) (cast : Option ℕ → Option K)
    (hadd : add=Value.add) (hmul : mul=Value.mul) (hinv : inv=Value.inv)
    (hpow : pow=Spectral.power) (hcast : cast=RepeatedSpectra.natCast)
    (zero one : K) (hzero : zero=0) (hone : one=1)
    (a : Matrix (Fin 3) (Fin 3) K) (v : Fin 3 → K) (r : K) (c : Fin 3 → Fin 3 → K)
    (ar : Fin 3 → Fin 3 → Option K) (vr : Fin 3 → Option K) (rr m : Option K)
    (cr : Fin 3 → Fin 3 → Option K)
    (ha : ∀ i j, ar i j=some (a i j)) (hv : ∀ i, vr i=some (v i))
    (hr : rr=some r) (hm : m=some (-1)) (hc : ∀ i j, cr i j=some (c i j))
    (hs : ∀ i, cr 0 i=vr i)
    (he : ∀ j i, CubeZeroSpectra.step add mul ar (cr j) i=
      if j=0 then add (mul rr (cr 0 i)) (cr 1 i)
      else if j=1 then add (mul rr (cr 1 i)) (add (cr 2 i) (cr 2 i))
      else mul rr (cr 2 i))
    (hsep : Domain.Correct (inv rr) (some true))
    (mt : Option (Matrix (Fin 3) (Fin 3) K)) (w : Option (Fin 3 → K))
    (hmat : mt=some a) (hvec : w=some v) (n : Option ℕ) :
    Tensor.matvecValue add mul zero 3 3 (Tensor.matrixPowerValue add mul zero one 3 mt n) w =
      Tensor.consValue (value add mul inv pow cast rr m cr n 0)
        (Tensor.consValue (value add mul inv pow cast rr m cr n 1)
          (Tensor.consValue (value add mul inv pow cast rr m cr n 2) Tensor.nilValue)) := by
  subst add; subst mul; subst inv; subst pow; subst cast; subst zero; subst one
  have har : ar=fun i j => some (a i j) := funext (fun i => funext (ha i))
  have hvr : vr=fun i => some (v i) := funext hv
  have hcr : cr=fun i j => some (c i j) := funext (fun i => funext (hc i))
  rw [har, hcr, hr] at he
  rw [hcr, hvr] at hs
  rw [hr] at hsep
  have hr' : r≠0 := RepeatedSpectra.nonzero r hsep
  have hs' : c 0=v := funext (fun i => Option.some.inj (hs i))
  have h0 : a.mulVec (c 0)=r • c 0+c 1 := by
    ext i
    exact Option.some.inj ((CubeZeroSpectra.step_some a (c 0) i).symm.trans (he 0 i))
  have h1 : a.mulVec (c 1)=r • c 1+(c 2+c 2) := by
    ext i
    exact Option.some.inj ((CubeZeroSpectra.step_some a (c 1) i).symm.trans (he 1 i))
  have h2 : a.mulVec (c 2)=r • c 2 := by
    ext i
    exact Option.some.inj ((CubeZeroSpectra.step_some a (c 2) i).symm.trans (he 2 i))
  rw [hmat, hvec, hr, hm, hcr]
  cases n with
  | none => rfl
  | some n =>
    rw [AffineRecurrence.power_some, Tensor.matvecValue_some Value.add Value.mul (fun _ _ => rfl) (fun _ _ => rfl)]
    change some ((a^n).mulVec v) = _
    rw [← hs', decomposition a r c hr' h0 h1 h2]
    simp only [value, Spectral.power, RepeatedSpectra.natCast, Value.inv, if_neg hr',
      Value.add, Value.mul, Tensor.consValue, Tensor.nilValue, Option.some_bind, Option.map_some]
    congr 1
    ext i
    fin_cases i <;> rfl

#qsym_check_axioms three_value

end QSym.TripleSpectra
