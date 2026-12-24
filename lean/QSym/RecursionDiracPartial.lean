import QSym.RecursionDirac

/-! A recursive kernel whose results are point masses wherever its calls are, as a
deterministic loop, where its recursion on values is not defined everywhere: where that is,
the kernel is the point mass at its value, and elsewhere it is zero where its rows are, for
all kernels that vanish there, as in a loop that never ends there, or missing where its rows
are, as outside of the numbers that it is defined for. -/
namespace QSym.Recursion
open QSym.Distribution

variable {α β : Type}

theorem function_dirac_partial (F : (α → Option (D β)) → Option (α → Option (D β)))
    (E : (α → Option β) → α → Option β)
    (h : (some fun k => F (fun m => diracValue (k m)) : Option ((α → Option β) → Option (α → Option (D β)))) =
      some fun k => some fun x => diracValue (E k x))
    (T : α → Option Bool)
    (hd : ((fixedValue (some fun k => some (E k))).bind fun H => some fun x => Binding.definedValue (H x)) = some T)
    (hz : (some fun K => some fun x => Binding.conditionalValue (T x) zeroValue
        ((F (fun y => Binding.conditionalValue (T y) (K y) zeroValue)).bind fun k => k x) :
        Option ((α → Option (D β)) → Option (α → Option (D β)))) = some fun _ => some fun _ => zeroValue) :
    Distribution.Atomic.functionValue (some F) =
      (fixedValue (some fun k => some (E k))).bind
        (fun H => some fun x => Binding.conditionalValue (T x) (diracValue (H x)) zeroValue) := by
  have hk : ∀ k : α → Option β, F (fun x => (k x).map Presentation.dirac) =
      (some (E k)).map (fun H x => (H x).map Presentation.dirac) :=
    fun k => congrFun (Option.some.inj h) k
  have hF := fixed_map Presentation.dirac (fun _ _ e => Presentation.dirac.inj e) F _ hk
  obtain ⟨Hg, hG⟩ : ∃ Hg, fixedValue (some fun k => some (E k)) = some Hg := ⟨_, rfl⟩
  rw [hG] at hd hF ⊢
  have there (x : α) : T x = some (Hg x).isSome := (congrFun (Option.some.inj hd) x).symm
  -- The stages of the kernel vanish where the recursion on values is not defined.
  have stages (n : ℕ) : ∀ x, Hg x = none →
      Distribution.Atomic.iterateKernel (fun k x => (F k).bind (· x)) n x = zeroValue := by
    induction n with
    | zero => intro x _; rfl
    | succ n ih =>
      intro x hx
      have e : Distribution.Atomic.iterateKernel (fun k x => (F k).bind (· x)) n = fun y =>
          Binding.conditionalValue (T y) (Distribution.Atomic.iterateKernel (fun k x => (F k).bind (· x)) n y) zeroValue := by
        funext y
        rw [there y]
        cases hy : Hg y with
        | none => rw [ih y hy]; rfl
        | some v => rfl
      have r := congrFun (Option.some.inj (congrFun (Option.some.inj hz) (Distribution.Atomic.iterateKernel (fun k x => (F k).bind (· x)) n))) x
      rw [← e, there x, hx] at r
      exact r
  simp only [Distribution.Atomic.functionValue, Option.some_bind, hF, Option.map_some']
  refine congrArg some (funext fun x => ?_)
  rw [there x]
  cases hx : Hg x with
  | some v => rfl
  | none =>
    show Distribution.Atomic.limitValue (fun n => Distribution.Atomic.iterateKernel (fun k x => (F k).bind (· x)) n x) = zeroValue
    rw [show (fun n => Distribution.Atomic.iterateKernel (fun k x => (F k).bind (· x)) n x) = fun _ => zeroValue from funext fun n => stages n x hx]
    exact Distribution.Atomic.limitValue_zero

theorem function_dirac_missing (F : (α → Option (D β)) → Option (α → Option (D β)))
    (E : (α → Option β) → α → Option β)
    (h : (some fun k => F (fun m => diracValue (k m)) : Option ((α → Option β) → Option (α → Option (D β)))) =
      some fun k => some fun x => diracValue (E k x))
    (T : α → Option Bool)
    (hd : ((fixedValue (some fun k => some (E k))).bind fun H => some fun x => Binding.definedValue (H x)) = some T)
    (hz : (some fun K => some fun x => Binding.conditionalValue (T x) none ((F K).bind fun k => k x) :
        Option ((α → Option (D β)) → Option (α → Option (D β)))) = some fun _ => some fun _ => none) :
    Distribution.Atomic.functionValue (some F) =
      (fixedValue (some fun k => some (E k))).bind (fun H => some fun x => diracValue (H x)) := by
  have hk : ∀ k : α → Option β, F (fun x => (k x).map Presentation.dirac) =
      (some (E k)).map (fun H x => (H x).map Presentation.dirac) :=
    fun k => congrFun (Option.some.inj h) k
  have hF := fixed_map Presentation.dirac (fun _ _ e => Presentation.dirac.inj e) F _ hk
  obtain ⟨Hg, hG⟩ : ∃ Hg, fixedValue (some fun k => some (E k)) = some Hg := ⟨_, rfl⟩
  rw [hG] at hd hF ⊢
  have there (x : α) : T x = some (Hg x).isSome := (congrFun (Option.some.inj hd) x).symm
  simp only [Distribution.Atomic.functionValue, Option.some_bind, hF, Option.map_some']
  refine congrArg some (funext fun x => ?_)
  cases hx : Hg x with
  | some v => rfl
  | none =>
    refine Distribution.Atomic.limitValue_missing (n := 1) ?_
    have r := congrFun (Option.some.inj (congrFun (Option.some.inj hz) (fun _ => some .zero))) x
    rw [there x, hx] at r
    exact r

/-- A recursive distribution whose body is zero at zero emits nothing. -/
theorem fixed_vanishes (f : D α → Option (D α)) (h : (zeroValue : Option (D α)).bind f = zeroValue) :
    Distribution.Atomic.fixedValue (some f) = zeroValue := by
  have stages (n : ℕ) : Distribution.Atomic.iterateBody f n = zeroValue := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Distribution.Atomic.iterateBody, ih]; exact h
  show Distribution.Atomic.limitValue (Distribution.Atomic.iterateBody f) = zeroValue
  rw [show Distribution.Atomic.iterateBody f = fun _ => zeroValue from funext stages]
  exact Distribution.Atomic.limitValue_zero

end QSym.Recursion
