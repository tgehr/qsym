import QSym.TripleSpectra
import QSym.AxiomCheck

namespace QSym.ChainSpectra
variable {K : Type} [Field K]

/-- The left fold `((f 0 + f 1) + …) + f m` of partial values. -/
def total (add : Option K → Option K → Option K) : {m : ℕ} → (Fin (m+1) → Option K) → Option K
  | 0, f => f 0
  | _+1, f => add (total add (fun i => f i.castSucc)) (f (Fin.last _))

theorem total_some {m : ℕ} (f : Fin (m+1) → K) :
    total Value.add (fun i => some (f i)) = some (∑ i, f i) := by
  induction m with
  | zero => simp [total]
  | succ m ih =>
    simp only [total]
    rw [ih (fun i => f i.castSucc), Fin.sum_univ_castSucc (f := f)]
    rfl

theorem total_none {m : ℕ} (f : Fin (m+1) → Option K) (h : ∀ i, f i=none) :
    total Value.add f = none := by
  induction m with
  | zero => simp [total, h]
  | succ m ih =>
    simp only [total]
    rw [ih (fun i => f i.castSucc) (fun i => h _)]
    rfl

/-- Row `i` of `a` applied to `v`, as a left fold over the columns. -/
def step (add mul : Option K → Option K → Option K) {d : ℕ}
    (a : Fin (d+1) → Fin (d+1) → Option K) (v : Fin (d+1) → Option K) (i : Fin (d+1)) : Option K :=
  total add (fun j => mul (a i j) (v j))

theorem step_some {d : ℕ} (a : Matrix (Fin (d+1)) (Fin (d+1)) K) (v : Fin (d+1) → K) (i : Fin (d+1)) :
    step Value.add Value.mul (fun i j => some (a i j)) (fun i => some (v i)) i =
      some (a.mulVec v i) := by
  simp only [step, Value.mul, Option.some_bind, Option.map_some]
  rw [total_some]
  rfl

/-- A chain of a root `s ≠ 0` of length at most three: `a` maps `x` to
`s x + y`, `y` to `s y + 2 z` and `z` to `s z`. -/
theorem chain {d : ℕ} (a : Matrix (Fin d) (Fin d) K) (s : K) (x y z : Fin d → K) (hs : s≠0)
    (h0 : a.mulVec x=s • x+y) (h1 : a.mulVec y=s • y+(z+z)) (h2 : a.mulVec z=s • z) (n : ℕ) :
    (a^n).mulVec x = fun i => s^n*(x i+(n : K)*(s⁻¹*y i)+
      ((n : K)*(n : K)+(-1)*(n : K))*(s⁻¹*(s⁻¹*z i))) := by
  have ht : s*s⁻¹=1 := mul_inv_cancel₀ hs
  induction n with
  | zero => ext i; simp
  | succ n ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec]
    have hv : (a^n).mulVec x = (s^n) • (x+((n : K)*s⁻¹) • y+
        (((n : K)*(n : K)+(-1)*(n : K))*(s⁻¹*s⁻¹)) • z) := by
      rw [ih]; ext i; simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]; ring
    rw [hv, Matrix.mulVec_smul, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul,
      Matrix.mulVec_smul, h0, h1, h2]
    ext i
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    push_cast
    linear_combination (-(s^n)*(y i+2*(n : K)*s⁻¹*z i))*ht

/-- The closed form of a part: `s^n x` for a simple root, and the chain
formula otherwise. -/
def field (kind : Bool) (s x y z : K) (n : ℕ) : K :=
  if kind then s^n*(x+(n : K)*(s⁻¹*y)+((n : K)*(n : K)+(-1)*(n : K))*(s⁻¹*(s⁻¹*z))) else s^n*x

def part (add mul : Option K → Option K → Option K) (inv : Option K → Option K)
    (pow : Option K → Option ℕ → Option K) (cast : Option ℕ → Option K)
    (kind : Bool) (r m x y z : Option K) (n : Option ℕ) : Option K :=
  if kind then mul (pow r n) (add (add x (mul (cast n) (mul (inv r) y)))
      (mul (add (mul (cast n) (cast n)) (mul m (cast n))) (mul (inv r) (mul (inv r) z))))
  else mul (pow r n) x

theorem part_some (kind : Bool) (s x y z : K) (hs : kind=true → s≠0) (n : ℕ) :
    part Value.add Value.mul Value.inv Spectral.power RepeatedSpectra.natCast kind
      (some s) (some (-1)) (some x) (some y) (some z) (some n) = some (field kind s x y z n) := by
  cases kind with
  | false => simp [part, field, Spectral.power, Value.mul]
  | true =>
    have h := hs rfl
    simp [part, field, Spectral.power, RepeatedSpectra.natCast, Value.inv, h, Value.add, Value.mul]

theorem part_none (add mul : Option K → Option K → Option K) (inv : Option K → Option K)
    (hadd : add=Value.add) (hmul : mul=Value.mul) (cast : Option ℕ → Option K)
    (kind : Bool) (r m x y z : Option K) :
    part add mul inv Spectral.power cast kind r m x y z none = none := by
  subst add; subst mul
  have hp : Spectral.power r none = none := by cases r <;> rfl
  cases kind <;> simp [part, hp, Value.mul]

/-- `a^n v` for a seed `v` split into parts along simple roots and chains of
nonzero roots of `a`, each part certified by its links. -/
theorem value {d m : ℕ} (add mul : Option K → Option K → Option K) (inv : Option K → Option K)
    (pow : Option K → Option ℕ → Option K) (cast : Option ℕ → Option K)
    (hadd : add=Value.add) (hmul : mul=Value.mul) (hinv : inv=Value.inv)
    (hpow : pow=Spectral.power) (hcast : cast=RepeatedSpectra.natCast)
    (zero one : K) (hzero : zero=0) (hone : one=1)
    (a : Matrix (Fin (d+1)) (Fin (d+1)) K) (v : Fin (d+1) → K)
    (kind : Fin (m+1) → Bool) (r : Fin (m+1) → K) (c : Fin (m+1) → Fin 3 → Fin (d+1) → K)
    (ar : Fin (d+1) → Fin (d+1) → Option K) (vr : Fin (d+1) → Option K)
    (rr : Fin (m+1) → Option K) (neg : Option K) (cr : Fin (m+1) → Fin 3 → Fin (d+1) → Option K)
    (ha : ∀ i j, ar i j=some (a i j)) (hv : ∀ i, vr i=some (v i))
    (hr : ∀ j, rr j=some (r j)) (hn : neg=some (-1)) (hc : ∀ j k i, cr j k i=some (c j k i))
    (hs : ∀ i, total add (fun j => cr j 0 i)=vr i)
    (h0 : ∀ j i, step add mul ar (cr j 0) i=
      if kind j then add (mul (rr j) (cr j 0 i)) (cr j 1 i) else mul (rr j) (cr j 0 i))
    (h1 : ∀ j, kind j=true → ∀ i, step add mul ar (cr j 1) i=add (mul (rr j) (cr j 1 i)) (add (cr j 2 i) (cr j 2 i)))
    (h2 : ∀ j, kind j=true → ∀ i, step add mul ar (cr j 2) i=mul (rr j) (cr j 2 i))
    (hsep : ∀ j, kind j=true → Domain.Correct (inv (rr j)) (some true))
    (mt : Option (Matrix (Fin (d+1)) (Fin (d+1)) K)) (w : Option (Fin (d+1) → K))
    (hmat : mt=some a) (hvec : w=some v) (n : Option ℕ) :
    Tensor.matvecValue add mul zero (d+1) (d+1) (Tensor.matrixPowerValue add mul zero one (d+1) mt n) w =
      Tensor.tabulateValue (d+1) (fun i => total add (fun j =>
        part add mul inv pow cast (kind j) (rr j) neg (cr j 0 i) (cr j 1 i) (cr j 2 i) n)) := by
  subst add; subst mul; subst inv; subst pow; subst cast; subst zero; subst one
  have har : ar=fun i j => some (a i j) := funext (fun i => funext (ha i))
  have hvr : vr=fun i => some (v i) := funext hv
  have hrr : rr=fun j => some (r j) := funext hr
  have hcr : cr=fun j k i => some (c j k i) := funext (fun j => funext (fun k => funext (hc j k)))
  subst har hvr hrr hcr hn hmat hvec
  have hv' : v=∑ j, c j 0 := by
    funext i
    have h := hs i
    rw [total_some] at h
    rw [Finset.sum_apply]
    exact (Option.some.inj h).symm
  have hnz : ∀ j, kind j=true → r j≠0 := fun j hj => RepeatedSpectra.nonzero (r j) (hsep j hj)
  have hpart : ∀ j (n : ℕ), (a^n).mulVec (c j 0) = fun i => field (kind j) (r j) (c j 0 i) (c j 1 i) (c j 2 i) n := by
    intro j n
    cases hk : kind j with
    | false =>
      have he : a.mulVec (c j 0)=r j • c j 0 := by
        ext i
        have h := h0 j i
        rw [hk, step_some] at h
        exact Option.some.inj h
      rw [Spectral.eigen_power a (c j 0) (r j) he n]
      ext i
      simp [field]
    | true =>
      have e0 : a.mulVec (c j 0)=r j • c j 0+c j 1 := by
        ext i
        have h := h0 j i
        rw [hk, step_some] at h
        exact Option.some.inj h
      have e1 : a.mulVec (c j 1)=r j • c j 1+(c j 2+c j 2) := by
        ext i
        have h := h1 j hk i
        rw [step_some] at h
        exact Option.some.inj h
      have e2 : a.mulVec (c j 2)=r j • c j 2 := by
        ext i
        have h := h2 j hk i
        rw [step_some] at h
        exact Option.some.inj h
      rw [chain a (r j) (c j 0) (c j 1) (c j 2) (hnz j hk) e0 e1 e2 n]
      ext i
      simp [field]
  cases n with
  | none =>
    have hz : ∀ i, total Value.add (fun j => part Value.add Value.mul Value.inv Spectral.power
        RepeatedSpectra.natCast (kind j) (some (r j)) (some (-1)) (some (c j 0 i)) (some (c j 1 i))
        (some (c j 2 i)) none)=none :=
      fun i => total_none _ (fun j => part_none _ _ _ rfl rfl _ _ _ _ _ _ _)
    simp only [hz]
    rfl
  | some n =>
    rw [AffineRecurrence.power_some, Tensor.matvecValue_some Value.add Value.mul (fun _ _ => rfl) (fun _ _ => rfl)]
    simp only [fun j i => part_some (kind j) (r j) (c j 0 i) (c j 1 i) (c j 2 i) (hnz j) n, total_some,
      Tensor.tabulateValue_some]
    congr 1
    funext i
    change (a^n).mulVec v i = _
    have hsum : (a^n).mulVec (∑ j, c j 0)=∑ j, (a^n).mulVec (c j 0) := by
      exact map_sum (a^n).mulVecLin (fun j => c j 0) Finset.univ
    rw [hv', hsum, Finset.sum_apply]
    exact Finset.sum_congr rfl (fun j _ => congrFun (hpart j n) i)

#qsym_check_axioms value

/-- A part on which `a` satisfies λ²-tλ+p with distinct roots r, s: from
`a u = w` and `a w = t w - p u`, `a^n u` is the interpolation of the two
roots, whatever they are. -/
theorem pair_power {d : ℕ} (a : Matrix (Fin d) (Fin d) K) (u w : Fin d → K) (r s : K) (hrs : r≠s)
    (h0 : a.mulVec u = w) (h1 : a.mulVec w = (r+s) • w - (r*s) • u) (n : ℕ) :
    (a^n).mulVec u = fun i => Spectral.formula (u i) (w i) r s n := by
  have hd : r-s≠0 := sub_ne_zero.mpr hrs
  have hx : a.mulVec ((r-s)⁻¹ • (w - s • u)) = r • ((r-s)⁻¹ • (w - s • u)) := by
    rw [Matrix.mulVec_smul, Matrix.mulVec_sub, Matrix.mulVec_smul, h0, h1]
    ext i; simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
  have hy : a.mulVec ((r-s)⁻¹ • (r • u - w)) = s • ((r-s)⁻¹ • (r • u - w)) := by
    rw [Matrix.mulVec_smul, Matrix.mulVec_sub, Matrix.mulVec_smul, h0, h1]
    ext i; simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
  have hu : u = (r-s)⁻¹ • (w - s • u) + (r-s)⁻¹ • (r • u - w) := by
    ext i; simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; field_simp; ring
  conv_lhs => rw [hu]
  rw [Matrix.mulVec_add, Spectral.eigen_power a _ r hx, Spectral.eigen_power a _ s hy]
  ext i
  simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Spectral.formula, div_eq_mul_inv]
  ring

theorem total_add_none {m : ℕ} (f : Fin (m+1) → Option K) : Value.add (total Value.add f) none = none := by
  cases total Value.add f <;> rfl

/-- As `value`, beside a part along an irreducible quadratic factor: the
roots enter the closed form, while its links are checked over the
coefficients of the factor. -/
theorem value_pair {d m : ℕ} (add mul : Option K → Option K → Option K) (inv : Option K → Option K)
    (pow : Option K → Option ℕ → Option K) (cast : Option ℕ → Option K)
    (hadd : add=Value.add) (hmul : mul=Value.mul) (hinv : inv=Value.inv)
    (hpow : pow=Spectral.power) (hcast : cast=RepeatedSpectra.natCast)
    (zero one : K) (hzero : zero=0) (hone : one=1)
    (a : Matrix (Fin (d+1)) (Fin (d+1)) K) (v : Fin (d+1) → K)
    (kind : Fin (m+1) → Bool) (r : Fin (m+1) → K) (c : Fin (m+1) → Fin 3 → Fin (d+1) → K)
    (u w : Fin (d+1) → K) (rp sp tp pp : K)
    (ar : Fin (d+1) → Fin (d+1) → Option K) (vr : Fin (d+1) → Option K)
    (rr : Fin (m+1) → Option K) (neg : Option K) (cr : Fin (m+1) → Fin 3 → Fin (d+1) → Option K)
    (ur wr : Fin (d+1) → Option K) (rpr spr tpr ppr : Option K)
    (ha : ∀ i j, ar i j=some (a i j)) (hv : ∀ i, vr i=some (v i))
    (hr : ∀ j, rr j=some (r j)) (hn : neg=some (-1)) (hc : ∀ j k i, cr j k i=some (c j k i))
    (hu : ∀ i, ur i=some (u i)) (hw : ∀ i, wr i=some (w i))
    (hrp : rpr=some rp) (hsp : spr=some sp) (htp : tpr=some tp) (hpp : ppr=some pp)
    (hs : ∀ i, add (total add (fun j => cr j 0 i)) (ur i)=vr i)
    (h0 : ∀ j i, step add mul ar (cr j 0) i=
      if kind j then add (mul (rr j) (cr j 0 i)) (cr j 1 i) else mul (rr j) (cr j 0 i))
    (h1 : ∀ j, kind j=true → ∀ i, step add mul ar (cr j 1) i=add (mul (rr j) (cr j 1 i)) (add (cr j 2 i) (cr j 2 i)))
    (h2 : ∀ j, kind j=true → ∀ i, step add mul ar (cr j 2) i=mul (rr j) (cr j 2 i))
    (hsep : ∀ j, kind j=true → Domain.Correct (inv (rr j)) (some true))
    (hl0 : ∀ i, step add mul ar ur i=wr i)
    (hl1 : ∀ i, step add mul ar wr i=add (mul tpr (wr i)) (mul neg (mul ppr (ur i))))
    (hsum : add rpr spr=tpr) (hprod : mul rpr spr=ppr)
    (hpair : Domain.Correct (inv (add rpr (mul neg spr))) (some true))
    (mt : Option (Matrix (Fin (d+1)) (Fin (d+1)) K)) (x : Option (Fin (d+1) → K))
    (hmat : mt=some a) (hvec : x=some v) (n : Option ℕ) :
    Tensor.matvecValue add mul zero (d+1) (d+1) (Tensor.matrixPowerValue add mul zero one (d+1) mt n) x =
      Tensor.tabulateValue (d+1) (fun i => add (total add (fun j =>
        part add mul inv pow cast (kind j) (rr j) neg (cr j 0 i) (cr j 1 i) (cr j 2 i) n))
        (Spectral.value add mul inv pow neg (ur i) (wr i) rpr spr n)) := by
  subst add; subst mul; subst inv; subst pow; subst cast; subst zero; subst one
  have har : ar=fun i j => some (a i j) := funext (fun i => funext (ha i))
  have hvr : vr=fun i => some (v i) := funext hv
  have hrr : rr=fun j => some (r j) := funext hr
  have hcr : cr=fun j k i => some (c j k i) := funext (fun j => funext (fun k => funext (hc j k)))
  have hur : ur=fun i => some (u i) := funext hu
  have hwr : wr=fun i => some (w i) := funext hw
  subst har hvr hrr hcr hur hwr hn hmat hvec hrp hsp htp hpp
  have hv' : v=(∑ j, c j 0)+u := by
    funext i
    have h := hs i
    rw [total_some] at h
    rw [Pi.add_apply, Finset.sum_apply]
    simpa [Value.add] using h.symm
  have hnz : ∀ j, kind j=true → r j≠0 := fun j hj => RepeatedSpectra.nonzero (r j) (hsep j hj)
  have hpart : ∀ j (n : ℕ), (a^n).mulVec (c j 0) = fun i => field (kind j) (r j) (c j 0 i) (c j 1 i) (c j 2 i) n := by
    intro j n
    cases hk : kind j with
    | false =>
      have he : a.mulVec (c j 0)=r j • c j 0 := by
        ext i
        have h := h0 j i
        rw [hk, step_some] at h
        exact Option.some.inj h
      rw [Spectral.eigen_power a (c j 0) (r j) he n]
      ext i
      simp [field]
    | true =>
      have e0 : a.mulVec (c j 0)=r j • c j 0+c j 1 := by
        ext i
        have h := h0 j i
        rw [hk, step_some] at h
        exact Option.some.inj h
      have e1 : a.mulVec (c j 1)=r j • c j 1+(c j 2+c j 2) := by
        ext i
        have h := h1 j hk i
        rw [step_some] at h
        exact Option.some.inj h
      have e2 : a.mulVec (c j 2)=r j • c j 2 := by
        ext i
        have h := h2 j hk i
        rw [step_some] at h
        exact Option.some.inj h
      rw [chain a (r j) (c j 0) (c j 1) (c j 2) (hnz j hk) e0 e1 e2 n]
      ext i
      simp [field]
  have hrs : rp≠sp := Spectral.separated rp sp hpair
  have ht : rp+sp=tp := Option.some.inj hsum
  have hp : rp*sp=pp := Option.some.inj hprod
  have l0 : a.mulVec u=w := by
    ext i
    have h := hl0 i
    rw [step_some] at h
    exact Option.some.inj h
  have l1 : a.mulVec w=(rp+sp) • w-(rp*sp) • u := by
    ext i
    have h := hl1 i
    rw [step_some] at h
    have h' := Option.some.inj h
    rw [h', ht, hp]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  cases n with
  | none =>
    have hz : ∀ i, Value.add (total Value.add (fun j => part Value.add Value.mul Value.inv Spectral.power
        RepeatedSpectra.natCast (kind j) (some (r j)) (some (-1)) (some (c j 0 i)) (some (c j 1 i))
        (some (c j 2 i)) none)) (Spectral.value Value.add Value.mul Value.inv Spectral.power (some (-1))
        (some (u i)) (some (w i)) (some rp) (some sp) none)=none := by
      intro i
      rw [total_none _ (fun j => part_none _ _ _ rfl rfl _ _ _ _ _ _ _)]
      rfl
    simp only [hz]
    rfl
  | some n =>
    rw [AffineRecurrence.power_some, Tensor.matvecValue_some Value.add Value.mul (fun _ _ => rfl) (fun _ _ => rfl)]
    simp only [fun j i => part_some (kind j) (r j) (c j 0 i) (c j 1 i) (c j 2 i) (hnz j) n, total_some,
      Spectral.value_some _ _ _ _ hrs, Value.add, Option.some_bind, Option.map_some, Tensor.tabulateValue_some]
    congr 1
    funext i
    change (a^n).mulVec v i = _
    have hsum' : (a^n).mulVec (∑ j, c j 0)=∑ j, (a^n).mulVec (c j 0) := by
      exact map_sum (a^n).mulVecLin (fun j => c j 0) Finset.univ
    rw [hv', Matrix.mulVec_add, hsum', Pi.add_apply, Finset.sum_apply, pair_power a u w rp sp hrs l0 l1 n]
    exact congrArg (· + _) (Finset.sum_congr rfl (fun j _ => congrFun (hpart j n) i))

#qsym_check_axioms value_pair

end QSym.ChainSpectra
