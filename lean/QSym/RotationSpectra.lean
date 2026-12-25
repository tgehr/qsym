import QSym.ChainSpectra
import QSym.AxiomCheck

namespace QSym.RotationSpectra

/-- Two parts of a real matrix that turn into each other: from `a u = w` and
`a w = 2 p w - (p² + q²) u` with `q ≠ 0`, `aⁿ u` is read off the powers of `p + q i`. -/
theorem turned {d : ℕ} (a : Matrix (Fin d) (Fin d) ℝ) (u w : Fin d → ℝ) (p q : ℝ) (hq : q≠0)
    (h0 : a.mulVec u = w) (h1 : a.mulVec w = (p+p) • w - (p*p+q*q) • u) (n : ℕ) :
    (a^n).mulVec u = fun i => u i*((((p : ℂ)+(q : ℂ)*Complex.I)^n).re)+
      ((w i+(-1)*(p*u i))*q⁻¹)*((((p : ℂ)+(q : ℂ)*Complex.I)^n).im) := by
  induction n with
  | zero => ext i; simp
  | succ n ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih]
    generalize hz : ((p : ℂ)+(q : ℂ)*Complex.I)^n = z
    have hv : (fun i => u i*z.re+((w i+(-1)*(p*u i))*q⁻¹)*z.im) =
        (z.re-p*q⁻¹*z.im) • u+(q⁻¹*z.im) • w := by
      ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [hv, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, h0, h1, pow_succ', hz]
    ext i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Complex.mul_re, Complex.mul_im,
      Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    field_simp
    ring

/-- The number `p + q i` where both parts are there. -/
noncomputable def number (p q : Option ℝ) : Option ℂ :=
  Value.add (Functions.castRC.apply p) (Value.mul (Functions.castRC.apply q) (some (((0 : ℤ) : ℂ) + ((1 : ℤ) : ℂ) * Complex.I)))

theorem number_some (p q : ℝ) : number (some p) (some q) = some ((p : ℂ)+(q : ℂ)*Complex.I) := by
  simp [number, Functions.castRC, Function1.apply, Value.add, Value.mul]

noncomputable def value (add mul : Option ℝ → Option ℝ → Option ℝ) (neg x y p q : Option ℝ) (n : Option ℕ) : Option ℝ :=
  add (mul x (Functions.reC.apply (Functions.powCN.apply (number p q) n)))
    (mul (mul (add y (mul neg (mul p x))) (Value.inv q))
      (Functions.imC.apply (Functions.powCN.apply (number p q) n)))

theorem value_some (x y p q : ℝ) (hq : q≠0) (n : ℕ) :
    value Value.add Value.mul (some (-1)) (some x) (some y) (some p) (some q) (some n) =
      some (x*((((p : ℂ)+(q : ℂ)*Complex.I)^n).re)+
        ((y+(-1)*(p*x))*q⁻¹)*((((p : ℂ)+(q : ℂ)*Complex.I)^n).im)) := by
  simp [value, number_some, Value.add, Value.mul, Value.inv, hq, Functions.reC, Functions.imC, Functions.powCN,
    Function1.apply, Function2.apply]

theorem value_none (x y p q : ℝ) :
    value Value.add Value.mul (some (-1)) (some x) (some y) (some p) (some q) none = none := by
  simp [value, number_some, Value.add, Value.mul, Functions.reC, Functions.imC, Functions.powCN,
    Function1.apply, Function2.apply]

theorem tabulated {α : Type} : (n : ℕ) → (f : Fin n → Option α) → (g : Fin n → α) →
    Tensor.tabulateValue n f = some g → ∀ i, f i = some (g i)
  | 0, _, _, _, i => Fin.elim0 i
  | n+1, f, g, h, i => by
    simp only [Tensor.tabulateValue, Tensor.consValue] at h
    cases h0 : f 0 with
    | none => simp [h0] at h
    | some x =>
      cases h1 : Tensor.tabulateValue n (fun i => f i.succ) with
      | none => simp [h0, h1] at h
      | some y =>
        rw [h0, h1] at h
        have hg := Option.some.inj h
        subst hg
        cases i using Fin.cases with
        | zero => simpa using h0
        | succ i => simpa using tabulated n (fun i => f i.succ) y h1 i

/-- The power applied to a sum of two parts, where one of them is read as `f` and
the other one as `e`. -/
theorem beside {d : ℕ} (a : Matrix (Fin (d+1)) (Fin (d+1)) ℝ) (v u : Fin (d+1) → ℝ)
    (f e : Fin (d+1) → Option ℕ → Option ℝ)
    (hf : ∀ n, Tensor.matvecValue Value.add Value.mul 0 (d+1) (d+1)
      (Tensor.matrixPowerValue Value.add Value.mul 0 1 (d+1) (some a) n) (some v) =
        Tensor.tabulateValue (d+1) (fun i => f i n))
    (he : ∀ i (n : ℕ), e i (some n) = some ((a^n).mulVec u i)) (hn : ∀ i, e i none = none) (n : Option ℕ) :
    Tensor.matvecValue Value.add Value.mul 0 (d+1) (d+1)
      (Tensor.matrixPowerValue Value.add Value.mul 0 1 (d+1) (some a) n) (some (v+u)) =
        Tensor.tabulateValue (d+1) (fun i => Value.add (f i n) (e i n)) := by
  cases n with
  | none =>
    have hz : ∀ i, Value.add (f i none) (e i none) = none := by intro i; rw [hn]; cases f i none <;> rfl
    simp only [hz]
    rfl
  | some n =>
    have h := hf (some n)
    rw [AffineRecurrence.power_some, Tensor.matvecValue_some Value.add Value.mul (fun _ _ => rfl) (fun _ _ => rfl)] at h ⊢
    have hi := tabulated (d+1) _ _ h.symm
    simp only [hi, he, Value.add, Option.some_bind, Option.map_some, Tensor.tabulateValue_some]
    congr 1
    funext i
    exact congrFun (Matrix.mulVec_add (a^n) v u) i

/-- The links of a turning part read as the powers of `p + q i`. -/
theorem links {d : ℕ} (a : Matrix (Fin (d+1)) (Fin (d+1)) ℝ) (u w : Fin (d+1) → ℝ) (p q t c : ℝ)
    (hl0 : ∀ i, ChainSpectra.step Value.add Value.mul (fun i j => some (a i j)) (fun i => some (u i)) i=some (w i))
    (hl1 : ∀ i, ChainSpectra.step Value.add Value.mul (fun i j => some (a i j)) (fun i => some (w i)) i=
      Value.add (Value.mul (some t) (some (w i))) (Value.mul (some (-1)) (Value.mul (some c) (some (u i)))))
    (hsum : Value.add (some p) (some p)=some t)
    (hprod : Value.add (Value.mul (some p) (some p)) (Value.mul (some q) (some q))=some c)
    (hq : Domain.Correct (Value.inv (some q)) (some true)) (i : Fin (d+1)) (n : ℕ) :
    value Value.add Value.mul (some (-1)) (some (u i)) (some (w i)) (some p) (some q) (some n) =
      some ((a^n).mulVec u i) := by
  have nz : q≠0 := RepeatedSpectra.nonzero q hq
  have ht : p+p=t := Option.some.inj hsum
  have hc : p*p+q*q=c := Option.some.inj hprod
  have l0 : a.mulVec u=w := by
    ext i
    have h := hl0 i
    rw [ChainSpectra.step_some] at h
    exact Option.some.inj h
  have l1 : a.mulVec w=(p+p) • w-(p*p+q*q) • u := by
    ext i
    have h := hl1 i
    rw [ChainSpectra.step_some] at h
    have h' := Option.some.inj h
    rw [h', ht, hc]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [value_some _ _ _ _ nz, turned a u w p q nz l0 l1 n]

/-- As `ChainSpectra.value`, beside a part along a quadratic factor without a real root. -/
theorem value_turned {d m : ℕ} (add mul : Option ℝ → Option ℝ → Option ℝ) (inv : Option ℝ → Option ℝ)
    (pow : Option ℝ → Option ℕ → Option ℝ) (cast : Option ℕ → Option ℝ)
    (hadd : add=Value.add) (hmul : mul=Value.mul) (hinv : inv=Value.inv)
    (hpow : pow=Spectral.power) (hcast : cast=RepeatedSpectra.natCast)
    (zero one : ℝ) (hzero : zero=0) (hone : one=1)
    (a : Matrix (Fin (d+1)) (Fin (d+1)) ℝ) (v : Fin (d+1) → ℝ)
    (kind : Fin (m+1) → Bool) (r : Fin (m+1) → ℝ) (c : Fin (m+1) → Fin 3 → Fin (d+1) → ℝ)
    (u w : Fin (d+1) → ℝ) (rp sp tp pp : ℝ)
    (ar : Fin (d+1) → Fin (d+1) → Option ℝ) (vr : Fin (d+1) → Option ℝ)
    (rr : Fin (m+1) → Option ℝ) (neg : Option ℝ) (cr : Fin (m+1) → Fin 3 → Fin (d+1) → Option ℝ)
    (ur wr : Fin (d+1) → Option ℝ) (rpr spr tpr ppr : Option ℝ)
    (ha : ∀ i j, ar i j=some (a i j)) (hv : ∀ i, vr i=some (v i))
    (hr : ∀ j, rr j=some (r j)) (hn : neg=some (-1)) (hc : ∀ j k i, cr j k i=some (c j k i))
    (hu : ∀ i, ur i=some (u i)) (hw : ∀ i, wr i=some (w i))
    (hrp : rpr=some rp) (hsp : spr=some sp) (htp : tpr=some tp) (hpp : ppr=some pp)
    (hs : ∀ i, add (ChainSpectra.total add (fun j => cr j 0 i)) (ur i)=vr i)
    (h0 : ∀ j i, ChainSpectra.step add mul ar (cr j 0) i=
      if kind j then add (mul (rr j) (cr j 0 i)) (cr j 1 i) else mul (rr j) (cr j 0 i))
    (h1 : ∀ j, kind j=true → ∀ i, ChainSpectra.step add mul ar (cr j 1) i=add (mul (rr j) (cr j 1 i)) (add (cr j 2 i) (cr j 2 i)))
    (h2 : ∀ j, kind j=true → ∀ i, ChainSpectra.step add mul ar (cr j 2) i=mul (rr j) (cr j 2 i))
    (hsep : ∀ j, kind j=true → Domain.Correct (inv (rr j)) (some true))
    (hl0 : ∀ i, ChainSpectra.step add mul ar ur i=wr i)
    (hl1 : ∀ i, ChainSpectra.step add mul ar wr i=add (mul tpr (wr i)) (mul neg (mul ppr (ur i))))
    (hsum : add rpr rpr=tpr) (hprod : add (mul rpr rpr) (mul spr spr)=ppr)
    (hpair : Domain.Correct (inv spr) (some true))
    (mt : Option (Matrix (Fin (d+1)) (Fin (d+1)) ℝ)) (x : Option (Fin (d+1) → ℝ))
    (hmat : mt=some a) (hvec : x=some v) (n : Option ℕ) :
    Tensor.matvecValue add mul zero (d+1) (d+1) (Tensor.matrixPowerValue add mul zero one (d+1) mt n) x =
      Tensor.tabulateValue (d+1) (fun i => add (ChainSpectra.total add (fun j =>
        ChainSpectra.part add mul inv pow cast (kind j) (rr j) neg (cr j 0 i) (cr j 1 i) (cr j 2 i) n))
        (value add mul neg (ur i) (wr i) rpr spr n)) := by
  subst add; subst mul; subst inv; subst pow; subst cast; subst zero; subst one
  have har : ar=fun i j => some (a i j) := funext (fun i => funext (ha i))
  have hvr : vr=fun i => some (v i) := funext hv
  have hrr : rr=fun j => some (r j) := funext hr
  have hcr : cr=fun j k i => some (c j k i) := funext (fun j => funext (fun k => funext (hc j k)))
  have hur : ur=fun i => some (u i) := funext hu
  have hwr : wr=fun i => some (w i) := funext hw
  subst har hvr hrr hcr hur hwr hn hmat hvec hrp hsp htp hpp
  have hv' : v=(fun i => ∑ j, c j 0 i)+u := by
    funext i
    have h := hs i
    rw [ChainSpectra.total_some] at h
    rw [Pi.add_apply]
    simpa [Value.add] using h.symm
  rw [hv']
  refine beside a _ u _ _ (fun n => ChainSpectra.value _ _ _ _ _ rfl rfl rfl rfl rfl _ _ rfl rfl a
    (fun i => ∑ j, c j 0 i) kind r c _ _ _ _ _ (fun _ _ => rfl) (fun i => (ChainSpectra.total_some (fun j => c j 0 i)))
    (fun _ => rfl) rfl (fun _ _ _ => rfl) (fun _ => rfl) h0 h1 h2 hsep _ _ rfl rfl n) ?_ ?_ n
  · exact fun i n => links a u w rp sp tp pp hl0 hl1 hsum hprod hpair i n
  · exact fun i => value_none _ _ _ _

#qsym_check_axioms value_turned

/-- As `ChainSpectra.value_polynomial`, beside such a part. -/
theorem polynomial_turned {d m k : ℕ} (add mul : Option ℝ → Option ℝ → Option ℝ) (inv : Option ℝ → Option ℝ)
    (pow : Option ℝ → Option ℕ → Option ℝ) (cast : Option ℕ → Option ℝ)
    (hadd : add=Value.add) (hmul : mul=Value.mul) (hinv : inv=Value.inv)
    (hpow : pow=Spectral.power) (hcast : cast=RepeatedSpectra.natCast)
    (zero one : ℝ) (hzero : zero=0) (hone : one=1)
    (a : Matrix (Fin (d+1)) (Fin (d+1)) ℝ) (v : Fin (d+1) → ℝ)
    (r : Fin (m+1) → ℝ) (c : Fin (m+1) → Fin (k+1) → Fin (d+1) → ℝ)
    (u w : Fin (d+1) → ℝ) (rp sp tp pp : ℝ)
    (ar : Fin (d+1) → Fin (d+1) → Option ℝ) (vr : Fin (d+1) → Option ℝ)
    (rr : Fin (m+1) → Option ℝ) (neg : Option ℝ) (cr : Fin (m+1) → Fin (k+1) → Fin (d+1) → Option ℝ)
    (ur wr : Fin (d+1) → Option ℝ) (rpr spr tpr ppr : Option ℝ)
    (ha : ∀ i j, ar i j=some (a i j)) (hv : ∀ i, vr i=some (v i))
    (hr : ∀ j, rr j=some (r j)) (hn : neg=some (-1)) (hc : ∀ j k i, cr j k i=some (c j k i))
    (hu : ∀ i, ur i=some (u i)) (hw : ∀ i, wr i=some (w i))
    (hrp : rpr=some rp) (hsp : spr=some sp) (htp : tpr=some tp) (hpp : ppr=some pp)
    (hs : ∀ i, add (ChainSpectra.total add (fun j => cr j 0 i)) (ur i)=vr i)
    (he : ∀ j l i, ChainSpectra.step add mul ar (cr j l) i =
      mul (rr j) (ChainSpectra.shifted add mul cast (fun t => cr j t i) l))
    (hl0 : ∀ i, ChainSpectra.step add mul ar ur i=wr i)
    (hl1 : ∀ i, ChainSpectra.step add mul ar wr i=add (mul tpr (wr i)) (mul neg (mul ppr (ur i))))
    (hsum : add rpr rpr=tpr) (hprod : add (mul rpr rpr) (mul spr spr)=ppr)
    (hpair : Domain.Correct (inv spr) (some true))
    (mt : Option (Matrix (Fin (d+1)) (Fin (d+1)) ℝ)) (x : Option (Fin (d+1) → ℝ))
    (hmat : mt=some a) (hvec : x=some v) (n : Option ℕ) :
    Tensor.matvecValue add mul zero (d+1) (d+1) (Tensor.matrixPowerValue add mul zero one (d+1) mt n) x =
      Tensor.tabulateValue (d+1) (fun i => add (ChainSpectra.total add (fun j =>
        ChainSpectra.polynomial add mul pow cast (rr j) (fun t => cr j t i) n))
        (value add mul neg (ur i) (wr i) rpr spr n)) := by
  subst add; subst mul; subst inv; subst pow; subst cast; subst zero; subst one
  have har : ar=fun i j => some (a i j) := funext (fun i => funext (ha i))
  have hvr : vr=fun i => some (v i) := funext hv
  have hrr : rr=fun j => some (r j) := funext hr
  have hcr : cr=fun j k i => some (c j k i) := funext (fun j => funext (fun k => funext (hc j k)))
  have hur : ur=fun i => some (u i) := funext hu
  have hwr : wr=fun i => some (w i) := funext hw
  subst har hvr hrr hcr hur hwr hn hmat hvec hrp hsp htp hpp
  have hv' : v=(fun i => ∑ j, c j 0 i)+u := by
    funext i
    have h := hs i
    rw [ChainSpectra.total_some] at h
    rw [Pi.add_apply]
    simpa [Value.add] using h.symm
  rw [hv']
  refine beside a _ u _ _ (fun n => ChainSpectra.value_polynomial _ _ _ _ rfl rfl rfl rfl _ _ rfl rfl a
    (fun i => ∑ j, c j 0 i) r c _ _ _ _ (fun _ _ => rfl) (fun i => (ChainSpectra.total_some (fun j => c j 0 i)))
    (fun _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) he _ _ rfl rfl n) ?_ ?_ n
  · exact fun i n => links a u w rp sp tp pp hl0 hl1 hsum hprod hpair i n
  · exact fun i => value_none _ _ _ _

#qsym_check_axioms polynomial_turned

end QSym.RotationSpectra
