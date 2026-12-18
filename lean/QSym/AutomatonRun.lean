import QSym.AutomatonSearch

/-! A loop reading one bit at a time can be checked against a finite
transition table by verifying just the initial state, one step and the
exit. Terminating early in a state that absorbs both transitions gives
the same result as running over the remaining suffix. -/
noncomputable section
namespace QSym.Distribution.Automaton
open IndependentProduct

variable {S ι : Type}

/-- State `s` at position `i` is represented by `encode i s` in the
kernel. Only active states need to correspond to actual loop inputs.
This allows a transition to return immediately, including when the
last symbol of a pattern is encountered. -/
theorem scan_eq {α : Type} (xs : List Bool) (step : S → Bool → S) (accept : S → α) (stop : S → Bool)
    (start : S) (encode : ℕ → S → ι) {F : BinaryWalk.Body ι (D α)}
    (initial : stop start = false)
    (sink : ∀ s b, stop s = true → step s b = s)
    (exit : ∀ g s, stop s = false →
      (F g).bind (· (encode xs.length s)) = some (.dirac (.dirac (accept s))))
    (advance : ∀ g (i : ℕ) b s, stop s = false → i < xs.length → xs[i]? = some b →
      (F g).bind (· (encode i s)) =
        if stop (step s b) then some (.dirac (.dirac (accept (step s b))))
        else g (encode (i+1) (step s b))) :
    ((Atomic.functionValue (some F)).bind fun f => f (encode 0 start)) =
      some (.dirac (.dirac (accept (xs.foldl step start)))) := by
  have done (s : S) (h : stop s = true) (ys : List Bool) : ys.foldl step s = s := by
    induction ys with
    | nil => rfl
    | cons b _ ih => rw [List.foldl_cons, sink _ b h, ih]
  have loop (j i : ℕ) (s : S) (active : stop s = false)
      (hi : i ≤ xs.length) (hj : xs.length - i < j) :
      Recursion.iterate F j (encode i s) =
        some (.dirac (.dirac (accept ((xs.drop i).foldl step s)))) := by
    induction j generalizing i s with
    | zero => omega
    | succ j ih =>
      simp only [Recursion.iterate]
      by_cases h : i = xs.length
      · subst i
        rw [List.drop_length, List.foldl_nil]
        exact exit _ s active
      · have lt : i < xs.length := by omega
        rw [advance _ i xs[i] s active lt (List.getElem?_eq_getElem lt),
          List.drop_eq_getElem_cons lt, List.foldl_cons]
        split
        · next hs => rw [done _ hs]
        · next hs => exact ih (i+1) _ (by simpa using hs) lt (by omega)
  change (Recursion.settle (fun j => Recursion.iterate F j (encode 0 start))).orElse
    (fun _ => Atomic.kernelValueAt (fun k y => (F k).bind (· y)) (encode 0 start)) = _
  rw [Recursion.settle_eq_some (xs.length+1)
    (fun j hj => loop j 0 start initial (by omega) (by omega))]
  rfl

#qsym_check_axioms scan_eq

abbrev Marked {α : Type} (e : ℝ) (d : Option (D (D α))) (law : Option (D α)) :=
  BinaryWalk.Marked e d law

/-- At the end of a total scan, projecting the success marker gives
exactly the product pushforward. This also certifies expectations. -/
theorem report_marked {α : Type} {n : ℕ} {q p : ℝ} {v : List Bool → α}
    {d : Option (D (D α))} {law : Option (D α)}
    (result : TotalEq (product n q p false true v) law) (sum : q+p=1)
    (draw : d = sampled n q p v) : Marked 0 d law := by
  rw [draw]
  have mass : massValue (sampled n q p v) = some 1 := tree_mass q p false true _ sum n []
  have project : bindValue (sampled n q p v) (some some) = product n q p false true v := by
    rw [product_eq]
    exact tree_bind n q p false true (fun xs => .dirac (v xs)) v some (by intros; rfl)
      n [] (by simp)
  refine ⟨report result (BinaryWalk.normalize (mark_eq n q p false true v) mass), ?_, ?_⟩
  · rw [project]; exact result
  · rw [project, product_eq]
    exact ⟨1, 1, mass, tree_mass q p false true _ sum n [], one_pos.le, le_rfl, by norm_num⟩

#qsym_check_axioms report_marked

theorem projectedMean {d : Option (D (D Bool))} {e q p : ℝ}
    (h : Marked e d (some (two q p false true))) (he : e = 0) :
    ConditionalMean (bindValue d (some some)) (fun x : Bool => if x then 1 else 0) p := by
  have unit := h.1.mass_one
  unfold withFailure at unit
  rw [mass_addValue, mass_bind_test, mass_weight_test, he] at unit
  have total : massValue (some (two q p false true)) = some 1 := by
    simpa [massValue, integrate, Value.mul, Value.add_zero_right] using unit
  refine ⟨1, one_pos, h.2.1.mass.trans total, ?_⟩
  rw [one_mul, h.2.1 _]
  change some (q * 0 + p * 1) = some p
  simp

#qsym_check_axioms projectedMean

def scanState {k : ℕ} {α : Type} (codes : Fin k → α) (i : ℕ) (s : Fin k) : ℤ × (Fin 1 → α) :=
  (i, Fin.cases (motive := fun _ : Fin 1 => α) (codes s) Fin.elim0)

/-- Homogeneous loop state packs both the index and the register into
the same integer vector. -/
def scanIntState {k : ℕ} (codes : Fin k → ℤ) (i : ℕ) (s : Fin k) : Fin 2 → ℤ :=
  ![i, codes s]

theorem ltNatScan (i j : ℕ) (h : i<j) : Functions.ltN.apply (some i) (some j) = some true := by
  simp [Function2.apply, Functions.ltN, h]

/-- Certify a state variable using its value in each
reachable machine state. Computations are checked for every state and
both symbols. No conditions on the length beyond the row size enter
the finite transition proof. -/
macro "qsym_verify_scan_using " next:term:max accepts:term:max stop:term:max init:term:max state:term:max : tactic =>
  `(tactic| (
    intro xs h
    simp [row, Tensor.getValue, consSome, Tensor.pairValue, Tensor.nilValue, massValue,
      integrate, Binding.conditionalValue, Value.nonzero, Value.not, BinaryWalk.point_bind]
    refine scan_eq xs $next $accepts $stop $init $state (by decide) (by decide) ?_ ?_
    · intro g s hs
      dsimp only [Option.some_bind, scanState, scanIntState, Matrix.cons_val_zero, Matrix.cons_val_one]
      conv_lhs =>
        arg 1
        simp (disch := omega) only [mulLength, castInt, addLength, false_ltZ, false_leZ]
      fin_cases s <;> first
      | rfl
      | contradiction
      | (norm_num [Functions.leN, Functions.ltN, Functions.castNZ, Functions.addZ,
           Functions.nonzeroN, Functions.nonzeroZ, Functions.eqB, Functions.mulZ,
           Function1.apply, Function2.apply] <;> rfl)
    · intro g i b s hs hi hb
      dsimp only [Option.some_bind, scanState, scanIntState, Matrix.cons_val_zero, Matrix.cons_val_one]
      simp (disch := omega) only [true_ltZ, true_leZ, castInt, addLength, mulLength, ltNatScan,
        indexNumber, indexDomain xs i hi, addInt, consSome, hb, if_true, Option.some_bind]
      cases b <;> simp [Option.map, integrate, BinaryWalk.point_bind, Functions.addN,
        Functions.leN, Functions.ltN, Functions.mulN, Functions.castNZ, Functions.addZ,
        Functions.leZ, Functions.ltZ, Functions.nonzeroN, Functions.nonzeroZ,
        Functions.mulZ, Functions.subN, Functions.eqB, Function1.apply, Function2.apply]
      all_goals fin_cases s <;> first
      | rfl
      | contradiction
      | (norm_num [integrate, BinaryWalk.point_bind] <;> rfl)
  ))

macro "qsym_verify_scan_with " next:term:max accepts:term:max stop:term:max init:term:max codes:term:max : tactic =>
  `(tactic| qsym_verify_scan_using $next $accepts $stop $init (scanState $codes))

macro "qsym_verify_scan_int " next:term:max accepts:term:max stop:term:max init:term:max codes:term:max : tactic =>
  `(tactic| qsym_verify_scan_using $next $accepts $stop $init (scanIntState $codes))

end QSym.Distribution.Automaton
