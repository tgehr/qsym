import QSym.AutomatonSplit

noncomputable section
namespace QSym.Distribution.Automaton
open IndependentProduct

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

/-- Certify a state variable using its value in each
reachable machine state. Computations are checked for every state and
both symbols. No conditions on the length beyond the row size enter
the finite transition proof. -/
macro "qsym_verify_scan_using " next:term:max accepts:term:max stop:term:max init:term:max
    state:term:max current:term:max : tactic =>
  `(tactic| (
    intro xs h
    qsym_loop_open
    qsym_verify_loop xs $next $accepts $stop $init $state $current (by decide) (by decide)
    · intro g s hs
      qsym_loop_exit xs
      all_goals fin_cases s <;> first
      | rfl
      | contradiction
      | (norm_num [Functions.leN, Functions.ltN, Functions.castNZ, Functions.addZ,
           Functions.nonzeroN, Functions.nonzeroZ, Functions.eqB, Functions.mulZ,
           Function1.apply, Function2.apply] <;> rfl)
    · intro g i b s hs hi hb
      qsym_loop_advance xs i b hi hb
      cases b <;> simp [Value.mask, Option.map, integrate, BinaryWalk.point_bind, Functions.addN,
        Functions.leN, Functions.ltN, Functions.mulN, Functions.castNZ, Functions.addZ,
        Functions.leZ, Functions.ltZ, Functions.nonzeroN, Functions.nonzeroZ,
        Functions.mulZ, Functions.subN, Functions.eqB, Function1.apply, Function2.apply]
      all_goals fin_cases s <;> first
      | rfl
      | contradiction
      | (norm_num [integrate, BinaryWalk.point_bind] <;> rfl)
  ))

macro "qsym_verify_scan_with " next:term:max accepts:term:max stop:term:max init:term:max codes:term:max : tactic =>
  `(tactic| qsym_verify_scan_using $next $accepts $stop $init (scanState $codes) (fun _ s => $codes s))

macro "qsym_verify_scan_int " next:term:max accepts:term:max stop:term:max init:term:max codes:term:max : tactic =>
  `(tactic| qsym_verify_scan_using $next $accepts $stop $init (scanIntState $codes) (fun _ s => ($codes : Fin _ → ℤ) s))

end QSym.Distribution.Automaton
