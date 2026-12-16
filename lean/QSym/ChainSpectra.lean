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

/-- Translation of the monomial basis by one. -/
def pascal (k : ℕ) : Matrix (Fin (k+1)) (Fin (k+1)) K :=
  fun i j => (i.val.choose j.val : K)

theorem pascal_shift (k n : ℕ) :
    (pascal k : Matrix _ _ K).mulVec (fun i => (n:K)^i.val) =
      fun i => ((n+1:ℕ):K)^i.val := by
  funext i
  let term := fun j => (i.val.choose j : K) * (n:K)^j
  change (∑ j : Fin (k+1), term j.val) = ((n+1:ℕ):K)^i.val
  rw [Fin.sum_univ_eq_sum_range term, Nat.cast_add, Nat.cast_one, add_pow]
  symm
  calc
    _ = ∑ j ∈ Finset.range (i.val+1), term j := by
      apply Finset.sum_congr rfl
      intro j _
      simp only [term, one_pow, mul_one, mul_comm]
    _ = _ := by
      apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_of_lt i.isLt))
      intro j _ hj
      have h : i.val < j := Nat.le_of_not_lt (by simpa using hj)
      simp [term, Nat.choose_eq_zero_of_lt h]

/-- A single matrix identity certifies a polynomial times an exponential.
The columns of c are coefficients in ascending order of degree. -/
theorem polynomial_power {d k : ℕ} (a : Matrix (Fin d) (Fin d) K) (r : K)
    (c : Matrix (Fin d) (Fin (k+1)) K) (h : a*c = r • (c*pascal k)) (n : ℕ) :
    (a^n).mulVec (fun i => c i 0) = (r^n) • c.mulVec (fun j => (n:K)^j.val) := by
  induction n with
  | zero =>
    rw [pow_zero, Matrix.one_mulVec, pow_zero, one_smul]
    funext i
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  | succ n ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, Matrix.mulVec_mulVec, h,
      Matrix.smul_mulVec_assoc, ← Matrix.mulVec_mulVec, pascal_shift, smul_smul, pow_succ]

#qsym_check_axioms polynomial_power

def shifted (add mul : Option K → Option K → Option K) (cast : Option ℕ → Option K)
    {k : ℕ} (c : Fin (k+1) → Option K) (j : Fin (k+1)) : Option K :=
  total add (fun i => mul (c i) (cast (some (i.val.choose j.val))))

def polynomial (add mul : Option K → Option K → Option K)
    (pow : Option K → Option ℕ → Option K) (cast : Option ℕ → Option K)
    {k : ℕ} (r : Option K) (c : Fin (k+1) → Option K) (n : Option ℕ) : Option K :=
  mul (pow r n) (total add (fun i => mul (c i) (pow (cast n) (some i.val))))

theorem polynomial_some {k : ℕ} (r : K) (c : Fin (k+1) → K) (n : ℕ) :
    polynomial Value.add Value.mul Spectral.power RepeatedSpectra.natCast (some r)
      (fun j => some (c j)) (some n) = some (r^n * ∑ j, c j * (n:K)^j.val) := by
  change Value.mul (some (r^n)) (total Value.add (fun j => some (c j * (n:K)^j.val))) = _
  rw [total_some]
  rfl

theorem shifted_some {k : ℕ} (c : Fin (k+1) → K) (j : Fin (k+1)) :
    shifted Value.add Value.mul RepeatedSpectra.natCast (fun i => some (c i)) j =
      some (∑ i, c i * (i.val.choose j.val : K)) := by
  exact total_some (fun i => c i * (i.val.choose j.val : K))

private theorem polynomial_sum {d m k : ℕ}
    (a : Matrix (Fin (d+1)) (Fin (d+1)) K) (r : Fin (m+1) → K)
    (c : Fin (m+1) → Fin (k+1) → Fin (d+1) → K)
    (he : ∀ j l i, step Value.add Value.mul (fun p q => some (a p q)) (fun p => some (c j l p)) i =
      Value.mul (some (r j)) (shifted Value.add Value.mul RepeatedSpectra.natCast
        (fun t => some (c j t i)) l)) (n : ℕ) (i : Fin (d+1)) :
    (a^n).mulVec (∑ j, c j 0) i = ∑ j, (r j)^n * ∑ l, c j l i * (n:K)^l.val := by
  have hpart : ∀ j (n : ℕ) i, (a^n).mulVec (c j 0) i =
      (r j)^n * ∑ l, c j l i * (n:K)^l.val := by
    intro j n i
    let b : Matrix (Fin (d+1)) (Fin (k+1)) K := fun p l => c j l p
    have link : a*b = (r j) • (b*pascal k) := by
      ext p l
      have h := he j l p
      rw [step_some, shifted_some] at h
      exact Option.some.inj h
    exact congrFun (polynomial_power a (r j) b link n) i
  have hsum : (a^n).mulVec (∑ j, c j 0)=∑ j, (a^n).mulVec (c j 0) := by
    exact map_sum (a^n).mulVecLin (fun j => c j 0) Finset.univ
  rw [hsum, Finset.sum_apply]
  exact Finset.sum_congr rfl (fun j _ => hpart j n i)

/-- A family of polynomial-exponential solutions. The certificate consists
of the constant coefficient sum and one intertwining equation per root. -/
theorem value_polynomial {d m k : ℕ}
    (add mul : Option K → Option K → Option K)
    (pow : Option K → Option ℕ → Option K) (cast : Option ℕ → Option K)
    (hadd : add=Value.add) (hmul : mul=Value.mul)
    (hpow : pow=Spectral.power) (hcast : cast=RepeatedSpectra.natCast)
    (zero one : K) (hzero : zero=0) (hone : one=1)
    (a : Matrix (Fin (d+1)) (Fin (d+1)) K) (v : Fin (d+1) → K)
    (r : Fin (m+1) → K) (c : Fin (m+1) → Fin (k+1) → Fin (d+1) → K)
    (ar : Fin (d+1) → Fin (d+1) → Option K) (vr : Fin (d+1) → Option K)
    (rr : Fin (m+1) → Option K) (cr : Fin (m+1) → Fin (k+1) → Fin (d+1) → Option K)
    (ha : ∀ i j, ar i j=some (a i j)) (hv : ∀ i, vr i=some (v i))
    (hr : ∀ j, rr j=some (r j)) (hc : ∀ j l i, cr j l i=some (c j l i))
    (hs : ∀ i, total add (fun j => cr j 0 i)=vr i)
    (he : ∀ j l i, step add mul ar (cr j l) i =
      mul (rr j) (shifted add mul cast (fun t => cr j t i) l))
    (mt : Option (Matrix (Fin (d+1)) (Fin (d+1)) K)) (w : Option (Fin (d+1) → K))
    (hmat : mt=some a) (hvec : w=some v) (n : Option ℕ) :
    Tensor.matvecValue add mul zero (d+1) (d+1) (Tensor.matrixPowerValue add mul zero one (d+1) mt n) w =
      Tensor.tabulateValue (d+1) (fun i => total add (fun j =>
        polynomial add mul pow cast (rr j) (fun t => cr j t i) n)) := by
  subst add; subst mul; subst pow; subst cast; subst zero; subst one
  have har : ar=fun i j => some (a i j) := funext (fun i => funext (ha i))
  have hvr : vr=fun i => some (v i) := funext hv
  have hrr : rr=fun j => some (r j) := funext hr
  have hcr : cr=fun j l i => some (c j l i) := funext (fun j => funext (fun l => funext (hc j l)))
  subst har hvr hrr hcr hmat hvec
  have hv' : v=∑ j, c j 0 := by
    funext i
    have h := hs i
    rw [total_some] at h
    rw [Finset.sum_apply]
    exact (Option.some.inj h).symm
  cases n with
  | none =>
    have hz : ∀ i, total Value.add (fun j =>
        polynomial Value.add Value.mul Spectral.power RepeatedSpectra.natCast
          (some (r j)) (fun t => some (c j t i)) none)=none :=
      fun _ => total_none _ (fun _ => rfl)
    simp only [hz]
    rfl
  | some n =>
    rw [AffineRecurrence.power_some, Tensor.matvecValue_some Value.add Value.mul (fun _ _ => rfl) (fun _ _ => rfl)]
    simp only [fun j i => polynomial_some (r j) (fun l => c j l i) n, total_some,
      Tensor.tabulateValue_some]
    congr 1
    funext i
    change (a^n).mulVec v i = _
    rw [hv']
    exact polynomial_sum a r c he n i

#qsym_check_axioms value_polynomial

/-- An irreducible quadratic contributes an additional two-dimensional
orbit independent of the polynomial terms. -/
theorem value_polynomial_pair {d m k : ℕ} (add mul : Option K → Option K → Option K) (inv : Option K → Option K)
    (pow : Option K → Option ℕ → Option K) (cast : Option ℕ → Option K)
    (hadd : add=Value.add) (hmul : mul=Value.mul) (hinv : inv=Value.inv)
    (hpow : pow=Spectral.power) (hcast : cast=RepeatedSpectra.natCast)
    (zero one : K) (hzero : zero=0) (hone : one=1)
    (a : Matrix (Fin (d+1)) (Fin (d+1)) K) (v : Fin (d+1) → K)
    (r : Fin (m+1) → K) (c : Fin (m+1) → Fin (k+1) → Fin (d+1) → K)
    (u w : Fin (d+1) → K) (rp sp tp pp : K)
    (ar : Fin (d+1) → Fin (d+1) → Option K) (vr : Fin (d+1) → Option K)
    (rr : Fin (m+1) → Option K) (neg : Option K) (cr : Fin (m+1) → Fin (k+1) → Fin (d+1) → Option K)
    (ur wr : Fin (d+1) → Option K) (rpr spr tpr ppr : Option K)
    (ha : ∀ i j, ar i j=some (a i j)) (hv : ∀ i, vr i=some (v i))
    (hr : ∀ j, rr j=some (r j)) (hn : neg=some (-1)) (hc : ∀ j k i, cr j k i=some (c j k i))
    (hu : ∀ i, ur i=some (u i)) (hw : ∀ i, wr i=some (w i))
    (hrp : rpr=some rp) (hsp : spr=some sp) (htp : tpr=some tp) (hpp : ppr=some pp)
    (hs : ∀ i, add (total add (fun j => cr j 0 i)) (ur i)=vr i)
    (he : ∀ j l i, step add mul ar (cr j l) i =
      mul (rr j) (shifted add mul cast (fun t => cr j t i) l))
    (hl0 : ∀ i, step add mul ar ur i=wr i)
    (hl1 : ∀ i, step add mul ar wr i=add (mul tpr (wr i)) (mul neg (mul ppr (ur i))))
    (hsum : add rpr spr=tpr) (hprod : mul rpr spr=ppr)
    (hpair : Domain.Correct (inv (add rpr (mul neg spr))) (some true))
    (mt : Option (Matrix (Fin (d+1)) (Fin (d+1)) K)) (x : Option (Fin (d+1) → K))
    (hmat : mt=some a) (hvec : x=some v) (n : Option ℕ) :
    Tensor.matvecValue add mul zero (d+1) (d+1) (Tensor.matrixPowerValue add mul zero one (d+1) mt n) x =
      Tensor.tabulateValue (d+1) (fun i => add (total add (fun j =>
        polynomial add mul pow cast (rr j) (fun t => cr j t i) n))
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
    have hz : ∀ i, total Value.add (fun j =>
        polynomial Value.add Value.mul Spectral.power RepeatedSpectra.natCast
          (some (r j)) (fun t => some (c j t i)) none)=none :=
      fun _ => total_none _ (fun _ => rfl)
    simp only [hz]
    rfl
  | some n =>
    rw [AffineRecurrence.power_some, Tensor.matvecValue_some Value.add Value.mul (fun _ _ => rfl) (fun _ _ => rfl)]
    simp only [fun j i => polynomial_some (r j) (fun l => c j l i) n, total_some,
      Spectral.value_some _ _ _ _ hrs, Value.add, Option.some_bind, Option.map_some, Tensor.tabulateValue_some]
    congr 1
    funext i
    change (a^n).mulVec v i = _
    rw [hv', Matrix.mulVec_add, Pi.add_apply, pair_power a u w rp sp hrs l0 l1 n]
    exact congrArg (· + _) (polynomial_sum a r c he n i)

#qsym_check_axioms value_polynomial_pair

end QSym.ChainSpectra
