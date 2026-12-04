import QSym.Recursion
import QSym.Distribution

/-! Observations of recursions. An observation that commutes with the unfolding
of a program, on the functions that an invariant of the unfolding holds of,
takes its fixed point to the fixed point of the observed unfolding: the
approximations of a program keep a value once they have one, so that the
observations of the approximations settle on the observation of the value. -/

namespace QSym.Recursion

variable {α β γ : Type}

/-- A sequence of approximations that keeps a value once it has one. -/
def Keeps (s : ℕ → Option β) : Prop := ∀ n m v, n ≤ m → s n = some v → s m = some v

/-- An observation of such a sequence settles on the observation of its value. -/
theorem settle_observe (O : Option β → Option γ) (hO : O none = none) (s : ℕ → Option β)
    (hs : Keeps s) : settle (fun n => O (s n)) = O (settle s) := by
  classical
  by_cases e : ∃ n v, s n = some v
  · obtain ⟨N, v, hv⟩ := e
    have hN : ∀ n, N ≤ n → s n = some v := fun n hn => hs N n v hn hv
    rw [settle_eq_some N hN]
    cases hw : O (some v) with
    | none =>
      apply settle_eq_none
      rintro ⟨w, M, hM⟩
      have h2 : O (s (max N M)) = some w := hM (max N M) (le_max_right _ _)
      rw [hN _ (le_max_left _ _), hw] at h2
      exact Option.noConfusion h2
    | some w =>
      exact settle_eq_some N (fun n hn => by
        show O (s n) = some w
        rw [hN n hn, hw])
  · have hnone : ∀ n, s n = none := by
      intro n
      cases h : s n with
      | none => rfl
      | some v => exact (e ⟨n, v, h⟩).elim
    have h1 : settle s = none := settle_eq_none (by
      rintro ⟨v, M, hM⟩
      have h2 : s M = some v := hM M le_rfl
      rw [hnone] at h2
      exact Option.noConfusion h2)
    rw [h1, hO]
    apply settle_eq_none
    rintro ⟨w, M, hM⟩
    have h2 : O (s M) = some w := hM M le_rfl
    rw [hnone, hO] at h2
    exact Option.noConfusion h2

/-- The approximations of a program keep their values. -/
theorem program_keeps (p : Program α β β) (F : (α → Option β) → Option (α → Option β))
    (hF : ∀ g, F g = some (fun x => p.eval g x)) (x : α) :
    Keeps (fun n => iterate F n x) := by
  classical
  intro n m v hnm hv
  have e := iterate_program p F hF
  have hv' : (FixedPoint.approx p.functional n x).toOption = some v := by
    simpa only [e] using hv
  show iterate F m x = some v
  rw [e]
  exact Part.mem_toOption.mpr (approx_keeps p hnm x (Part.mem_toOption.mp hv'))

/-- An observation that commutes with the unfolding of a program, on the
functions that an invariant of the unfolding holds of, takes its fixed point
to the fixed point of the observed unfolding. -/
theorem fixed_observe (p : Program α β β) (F : (α → Option β) → Option (α → Option β))
    (hF : ∀ g, F g = some (fun x => p.eval g x))
    (O : Option β → Option γ) (hO : O none = none)
    (G : (α → Option γ) → Option (α → Option γ))
    (I : (α → Option β) → Prop) (h0 : I (fun _ => none))
    (hI : ∀ g, I g → I (fun x => p.eval g x))
    (hG : ∀ g, I g → G (fun y => O (g y)) = some (fun x => O (p.eval g x))) :
    fixedValue (some G) = (fixedValue (some F)).map (fun H x => O (H x)) := by
  have hstep : ∀ n, iterate F (n+1) = fun x => p.eval (iterate F n) x := by
    intro n; funext x
    show (F (iterate F n)).bind (fun k => k x) = _
    rw [hF]; rfl
  have hiter : ∀ n, I (iterate F n) ∧ iterate G n = fun x => O (iterate F n x) := by
    intro n
    induction n with
    | zero => exact ⟨h0, funext fun _ => hO.symm⟩
    | succ n ih =>
      obtain ⟨hi, he⟩ := ih
      refine ⟨(hstep n).symm ▸ hI _ hi, ?_⟩
      funext x
      show (G (iterate G n)).bind (fun k => k x) = O (iterate F (n+1) x)
      rw [he, hG _ hi, hstep n]
      rfl
  show some (fun x => settle (fun n => iterate G n x)) = some (fun x => O (settle (fun n => iterate F n x)))
  refine congrArg some (funext fun x => ?_)
  have h : (fun n => iterate G n x) = fun n => O (iterate F n x) := funext fun n => congrFun (hiter n).2 x
  rw [h]
  exact settle_observe O hO _ (program_keeps p F hF x)

open Distribution in
/-- The masses of a recursion whose results are distributions, as a program,
are the recursion on masses whose body is the mass of its unfolding at the
point masses at one value, scaled by masses: where the mass of the unfolding
depends on the results of the calls through their masses only, as the
unfolding at the results of the calls and at those point masses agree. -/
theorem fixed_mass_at (p : Program α (D β) (D β)) (F : (α → Option (D β)) → Option (α → Option (D β)))
    (hF : ∀ g, F g = some (fun x => p.eval g x)) (c : Option β)
    (E : (α → Option ℝ) → α → Option ℝ)
    (hE : (some fun m => some fun x => massValue ((F (fun y => scaleValue (m y) (diracValue c))).bind (fun k => k x)) :
        Option ((α → Option ℝ) → Option (α → Option ℝ))) = some fun m => some fun x => E m x)
    (hL : (some fun g => some fun x => massValue ((F g).bind (fun k => k x)) :
        Option ((α → Option (D β)) → Option (α → Option ℝ))) =
      some fun g => some fun x => massValue ((F (fun y => scaleValue (massValue (g y)) (diracValue c))).bind (fun k => k x)))
    (a : Option α) :
    massValue ((fixedValue (some F)).bind (fun H => a.bind H)) =
      (fixedValue (some fun m => some (E m))).bind (fun H => a.bind H) := by
  have hobs := fixed_observe p F hF massValue rfl (fun m => some (E m)) (fun _ => True) trivial
    (fun _ _ => trivial) (by
      intro g _
      have h2 : (some fun x => massValue ((F g).bind (fun k => k x)) : Option (α → Option ℝ)) =
          some fun x => massValue ((F (fun y => scaleValue (massValue (g y)) (diracValue c))).bind (fun k => k x)) :=
        congrFun (Option.some.inj hL) g
      have h1 : (some fun x => massValue ((F (fun y => scaleValue (massValue (g y)) (diracValue c))).bind (fun k => k x)) :
          Option (α → Option ℝ)) = some fun x => E (fun y => massValue (g y)) x :=
        congrFun (Option.some.inj hE) (fun y => massValue (g y))
      have h3 := h2.trans h1
      rw [hF g] at h3
      exact h3.symm)
  rw [hobs]
  cases fixedValue (some F) with
  | none => rfl
  | some H => cases a <;> rfl

end QSym.Recursion
