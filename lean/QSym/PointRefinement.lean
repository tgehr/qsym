import QSym.Recursion
import QSym.Binding
import QSym.DistributionAtomicKernel

namespace QSym.Recursion
open QSym.Distribution

/-- If each successful value unfolding is simulated by a kernel unfolding,
a settled value gives the kernel's exact presentation at that input. Other
inputs may signal an error or use the kernel limit. -/
theorem function_refines_at {α β γ : Type} (lift : β → D γ)
    (F : (α → Option (D γ)) → Option (α → Option (D γ)))
    (E : (α → Option β) → α → Option β)
    (h : ∀ (k : α → Option β) (next : α → Option (D γ)),
      (∀ x y, k x = some y → next x = some (lift y)) →
      ∀ x y, E k x = some y → (F next).bind (fun f => f x) = some (lift y))
    (x : Option α)
    (hd : Binding.definedValue ((fixedValue (some fun k => some (E k))).bind fun H => x.bind H) = some true) :
    (Distribution.Atomic.functionValue (some F)).bind (fun K => x.bind K) =
      ((fixedValue (some fun k => some (E k))).bind fun H => x.bind H).map lift := by
  let G := fun k => some (E k)
  have step (n : ℕ) : ∀ a b, iterate G n a = some b → iterate F n a = some (lift b) := by
    induction n with
    | zero => intro a b hab; exact Option.noConfusion (show none = some b from hab)
    | succ n ih => exact h (iterate G n) (iterate F n) ih
  cases x with
  | none => exact absurd (Option.some.inj (show some false = some true from hd)) Bool.false_ne_true
  | some a =>
    change some (settle (fun n => iterate G n a)).isSome = some true at hd
    obtain ⟨b, N, hN⟩ : ∃ b, ∃ N, ∀ n, N ≤ n → iterate G n a = some b := by
      by_contra hn
      rw [settle_eq_none hn] at hd
      exact absurd (Option.some.inj hd) Bool.false_ne_true
    have hF := settle_eq_some (s := fun n => iterate F n a) N (fun n hn => step n a b (hN n hn))
    have hG := settle_eq_some (s := fun n => iterate G n a) N hN
    simp only [Distribution.Atomic.functionValue, fixedValue, Option.some_bind, Option.map_some', hF]
    rw [hG]
    rfl

variable {α β : Type}

/-- A successful unmarked result must be a point and agree with the marked
result. Where the unmarked computation is undefined there is no constraint. -/
def PureSim (u : Option (D α)) (c : Option (D (D α))) : Prop :=
  u = none ∨ ∃ x, u = some (.dirac x) ∧ c = some (.dirac (.dirac x))

theorem PureSim.point (v : Option α) :
    PureSim (diracValue v) (diracValue (diracValue v)) := by
  cases v with
  | none => exact .inl rfl
  | some x => exact .inr ⟨x, rfl, rfl⟩

theorem PureSim.call (k : α → Option β) (next : α → Option (D (D β)))
    (h : ∀ x y, k x = some y → next x = some (.dirac (.dirac y))) (arg : Option α) :
    PureSim (arg.bind fun i => diracValue (k i)) (arg.bind next) := by
  cases arg with
  | none => exact .inl rfl
  | some x =>
    simp only [Option.some_bind]
    cases hx : k x with
    | none => exact .inl rfl
    | some y => exact .inr ⟨y, rfl, h x y hx⟩

theorem PureSim.branch (p : Option Bool) (u v : Option (D α)) (c d : Option (D (D α)))
    (ht : PureSim u c) (hf : PureSim v d) :
    PureSim (Binding.conditionalValue p u v) (Binding.conditionalValue p c d) := by
  cases p with
  | none => exact .inl rfl
  | some b =>
    cases b
    · exact hf
    · exact ht

theorem PureSim.bind (u : Option (D α)) (c : Option (D (D α)))
    (f : α → Option (D β)) (g : α → Option (D (D β)))
    (sim : PureSim u c) (step : ∀ x, PureSim (f x) (g x)) :
    PureSim (bindValue u (some f)) (bindValue c (some fun m =>
      Binding.conditionalValue (Value.not (Value.nonzero (massValue (some m))))
        (diracValue zeroValue) (bindValue (some m) (some g)))) := by
  rcases sim with rfl | ⟨a, rfl, rfl⟩
  · exact .inl rfl
  · change PureSim (f a) (Binding.conditionalValue (Value.not (Value.nonzero (some (1 : ℝ))))
      (diracValue zeroValue) (g a))
    simpa [Value.not, Value.nonzero, Binding.conditionalValue] using step a

theorem PureSim.sub (x y : Option ℕ) :
    PureSim (diracValue (Functions.subN.apply x y))
      (Binding.conditionalValue (Functions.leN.apply y x)
        (diracValue (diracValue (Functions.subN.apply x y))) (diracValue zeroValue)) := by
  by_cases hd : Value.Defined (Functions.subN.apply x y)
  · obtain ⟨a, b, rfl, rfl, h⟩ := (Functions.subN.defined x y).mp hd
    change b ≤ a at h
    have hp : Functions.leN.apply (some b) (some a) = some true := by
      simp [Functions.leN, Function2.apply, h]
    rw [hp]
    exact PureSim.point _
  · left
    cases he : Functions.subN.apply x y with
    | none => rfl
    | some v => exact (hd ⟨v, he⟩).elim

/-- Transfer a proof about a point-valued recursive kernel through a checked
implementation, at any input where the value recursion succeeds. -/
theorem function_checked_at
    (F : (α → Option (D (D β))) → Option (α → Option (D (D β))))
    (U : (α → Option (D β)) → Option (α → Option (D β)))
    (E : (α → Option β) → α → Option β)
    (hu : (some fun k => U (fun m => diracValue (k m)) : Option ((α → Option β) → Option (α → Option (D β)))) =
      some fun k => some fun x => diracValue (E k x))
    (h : ∀ (k : α → Option β) (next : α → Option (D (D β))),
      (∀ x y, k x = some y → next x = some (.dirac (.dirac y))) →
      ∀ x, PureSim ((U (fun i => diracValue (k i))).bind (fun f => f x)) ((F next).bind (fun f => f x)))
    (x : Option α)
    (hd : Binding.definedValue ((fixedValue (some fun k => some (E k))).bind fun H => x.bind H) = some true) :
    (Distribution.Atomic.functionValue (some F)).bind (fun K => x.bind K) =
      diracValue (diracValue ((fixedValue (some fun k => some (E k))).bind fun H => x.bind H)) := by
  simp only [diracValue, Option.map_map, Function.comp_def]
  refine function_refines_at (fun y => .dirac (.dirac y)) F E ?_ x hd
  intro k next ih a b hab
  have hs := h k next ih a
  have hk : U (fun m => diracValue (k m)) = some (fun i => diracValue (E k i)) :=
    congrFun (Option.some.inj hu) k
  simp only [hk, Option.some_bind, hab] at hs
  rcases hs with hn | ⟨v, hv, hc⟩
  · exact Option.noConfusion (show some (Presentation.dirac b) = none from hn)
  · have hb := Presentation.dirac.inj (Option.some.inj (show some (Presentation.dirac b) = some (.dirac v) from hv))
    exact hb.symm ▸ hc

end QSym.Recursion
