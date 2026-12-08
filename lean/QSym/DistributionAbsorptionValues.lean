import QSym.DistributionAbsorptionSingleton

/-! Integrate over the outputs of a finite kernel when each exit carries an
arbitrary expression in the caller's environment. Missing exits and missing
test values are both strict, including at a zero-weight reachable exit. -/
noncomputable section
namespace QSym.Distribution.Atomic

private theorem foldProbe_map (out : Fin n → Option α) (p : Fin n → ℚ) (t : α → Option ℝ) :
    foldProbe out p t = foldProbe (fun j => (out j).map t) p id := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [foldProbe]
    cases h : out 0 <;> simp [ih (fun j : Fin n => out j.succ) (fun j => p j.succ)]

private theorem foldProbe_missing (out : Fin n → Option (Option ℝ)) (p : Fin n → ℚ) (j : Fin n)
    (h : out j = some none) : foldProbe out p id = none := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) j h
    · intro bad
      simp [foldProbe, bad, Value.mul, Value.add]
    · intro bad
      have tail := ih (fun j : Fin n => out j.succ) (fun j => p j.succ) j bad
      simp only [foldProbe, tail]
      cases out 0 with
      | none => rfl
      | some v => cases h : Value.mul (some (p 0 : ℝ)) v <;> simp [h, Value.add]

/-- The outer option marks graph exits. The inner option retains the domain
of each exit expression and of the test applied to it. -/
def terminalValues (rows : Fin n → AbsorptionRow n Unit) (points : Fin n → Option α)
    (p : Fin n → ℚ) (t : α → Option ℝ) : Option ℝ :=
  foldProbe (fun j => (rows j).output.map (fun _ => (points j).bind t)) p id

private theorem columns_fill (rows : Fin n → AbsorptionRow n Unit) (fill : Fin n → α) (start : Fin n)
    (columns : Fin n → Fin n → ℚ) (w : Fin n → ℚ) (c : ℚ) :
    absorptionColumnsCheck (fun j => (rows j).fill (fill j)) start columns w c =
      absorptionColumnsCheck rows start columns w c := by
  simp only [absorptionColumnsCheck, absorptionCovers_fill, absorptionCheckFor_fill]

theorem functionValue_absorption_valued_atoms {ι α : Type}
    (f : (ι → Option (D α)) → Option (ι → Option (D α))) (states : Fin n → ι)
    (rows : Fin n → AbsorptionRow n Unit) (start anchor : Fin n) (points : Fin n → Option α)
    (columns : Fin n → Fin n → ℚ) (w : Fin n → ℚ) (c : ℚ)
    (valid : absorptionColumnsCheck rows start columns w c = true) (stop : rows anchor = .stop ())
    (source : ∀ k j, (f k).bind (· (states j)) = (rows j).runPoint (points j) (fun i => k (states i)))
    : Admissible ((functionValue (some f)).bind (· (states start))) ∧ ∀ t, probe ((functionValue (some f)).bind (· (states start))) t =
      terminalValues rows points (fun j => columns j start) t := by
  classical
  by_cases missing : ∃ j, rows j = .stop () ∧ points j = none
  · obtain ⟨j,hj,bad⟩ := missing
    have both := valid
    simp only [absorptionColumnsCheck, Bool.and_eq_true] at both
    have cover := both.1
    rw [functionValue_missing_output f states rows start j cover hj points bad source]
    exact ⟨admissible_none, fun _ => (foldProbe_missing _ _ j (by simp [hj, bad, AbsorptionRow.output])).symm⟩
  · have present j (h : rows j = .stop ()) : ∃ a, points j = some a := by
      cases e : points j with
      | none => exact (missing ⟨j,h,e⟩).elim
      | some a => exact ⟨a,rfl⟩
    obtain ⟨a,_⟩ := present anchor stop
    let value := fun j => (points j).getD a
    have hit j (h : rows j = .stop ()) : points j = some (value j) := by
      obtain ⟨b,e⟩ := present j h
      simp [value,e]
    let concrete := fun j => (rows j).fill (value j)
    have step k j : (f k).bind (· (states j)) = (concrete j).run (fun i => k (states i)) := by
      rw [source]; unfold concrete
      cases e : rows j with
      | stop u => cases u; rw [hit j e]; rfl
      | reject | advance | fork => rfl
    have solved := functionValue_absorption_atoms f states concrete start columns w c
      ((columns_fill rows value start columns w c).trans valid) step
    refine ⟨solved.1, fun t => ?_⟩
    rw [solved.2 t, terminalProbe, foldProbe_map]
    congr 1
    funext j
    unfold concrete
    cases e : rows j with
    | stop u => cases u; rw [hit j e]; rfl
    | reject | advance | fork => rfl

theorem functionValue_absorption_values {ι α : Type}
    (f : (ι → Option (D α)) → Option (ι → Option (D α))) (states : Fin n → ι)
    (rows : Fin n → AbsorptionRow n Unit) (start anchor : Fin n) (points : Fin n → Option α)
    (columns : Fin n → Fin n → ℚ) (w : Fin n → ℚ) (c : ℚ)
    (valid : absorptionColumnsCheck rows start columns w c = true) (stop : rows anchor = .stop ())
    (source : ∀ k j, (f k).bind (· (states j)) = (rows j).runPoint (points j) (fun i => k (states i)))
    (t : α → Option ℝ) : probe ((functionValue (some f)).bind (· (states start))) t =
      terminalValues rows points (fun j => columns j start) t :=
  (functionValue_absorption_valued_atoms f states rows start anchor points columns w c valid stop source).2 t

theorem reduce_absorption_points_probe {i o : Binding.Ty}
    (src : Binding.Expr (.arrow i (.distribution o) :: Γ) (.arrow i (.distribution o)))
    (test : Binding.Expr (o :: Γ) (.scalar .real))
    (arg : Binding.Expr Γ i) (ans : Binding.Expr Γ (.scalar .real))
    (states : Fin n → i.denote) (rows : Fin n → AbsorptionRow n Unit) (start anchor : Fin n)
    (points : Fin n → Binding.Expr Γ o)
    (columns : Fin n → Fin n → ℚ) (w : Fin n → ℚ) (c : ℚ)
    (valid : absorptionColumnsCheck rows start columns w c = true) (stop : rows anchor = .stop ())
    (atArg : ∀ ξ (ρ : Binding.Env Γ), arg.eval ξ ρ = some (states start))
    (source : ∀ ξ (ρ : Binding.Env Γ) k j,
      (src.eval ξ (ρ.cons (some k))).bind (· (states j)) = (rows j).runPoint ((points j).eval ξ ρ) (fun i => k (states i)))
    (atAns : ∀ ξ (ρ : Binding.Env Γ), ans.eval ξ ρ = terminalValues rows (fun j => (points j).eval ξ ρ)
      (fun j => columns j start) (fun a => test.eval ξ (ρ.cons (some a)))) :
    Binding.Reduction (.unary (a := .distribution o) massValue
      (.binary (a := .arrow o (.scalar .real)) (b := .distribution o) weightValue (.lam test)
        (.app (.unary (a := .arrow (.arrow i (.distribution o)) (.arrow i (.distribution o)))
          (b := .arrow i (.distribution o)) functionValue (.lam src)) arg))) ans :=
  .ofEq (fun ξ ρ => by
    simp only [Binding.Expr.eval, atArg, Option.some_bind, atAns, mass_weight_test]
    exact functionValue_absorption_values (fun k => src.eval ξ (ρ.cons (some k))) states rows start anchor
      (fun j => (points j).eval ξ ρ) columns w c valid stop (source ξ ρ) _)

theorem terminal_mass_at (point : Binding.Expr Γ o) (one : Binding.Expr Γ (.scalar .real))
    (ξ : QSym.Env) (ρ : Binding.Env Γ) (h : one.eval ξ ρ = some 1) :
    (Binding.Expr.seq point one).eval ξ ρ = (point.eval ξ ρ).bind (fun _ => some (1 : ℝ)) := by
  simp only [Binding.Expr.eval, h]

theorem reduce_absorption_points_mass {i o : Binding.Ty}
    (src : Binding.Expr (.arrow i (.distribution o) :: Γ) (.arrow i (.distribution o)))
    (arg : Binding.Expr Γ i) (ans : Binding.Expr Γ (.scalar .real))
    (states : Fin n → i.denote) (rows : Fin n → AbsorptionRow n Unit) (start anchor : Fin n)
    (points : Fin n → Binding.Expr Γ o)
    (columns : Fin n → Fin n → ℚ) (w : Fin n → ℚ) (c : ℚ)
    (valid : absorptionColumnsCheck rows start columns w c = true) (stop : rows anchor = .stop ())
    (atArg : ∀ ξ (ρ : Binding.Env Γ), arg.eval ξ ρ = some (states start))
    (source : ∀ ξ (ρ : Binding.Env Γ) k j,
      (src.eval ξ (ρ.cons (some k))).bind (· (states j)) = (rows j).runPoint ((points j).eval ξ ρ) (fun i => k (states i)))
    (atAns : ∀ ξ (ρ : Binding.Env Γ), ans.eval ξ ρ = terminalValues rows (fun j => (points j).eval ξ ρ)
      (fun j => columns j start) (fun _ => some 1)) :
    Binding.Reduction (.unary (a := .distribution o) massValue
      (.app (.unary (a := .arrow (.arrow i (.distribution o)) (.arrow i (.distribution o)))
          (b := .arrow i (.distribution o)) functionValue (.lam src)) arg)) ans :=
  .ofEq (fun ξ ρ => by
    simp only [Binding.Expr.eval, atArg, Option.some_bind, atAns]
    exact functionValue_absorption_values (fun k => src.eval ξ (ρ.cons (some k))) states rows start anchor
      (fun j => (points j).eval ξ ρ) columns w c valid stop (source ξ ρ) _)

end QSym.Distribution.Atomic
