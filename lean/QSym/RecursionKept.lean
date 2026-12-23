import QSym.Recursion
import QSym.DistributionAtomicKernel

/-! A recursion whose calls keep a part of their argument is, at each argument,
the recursion on the other part, with the kept one as it is there. -/

namespace QSym.Recursion
variable {α β ι : Type}

/-- A vector is the one of its components: of none, and of the first and the
others. -/
theorem no_components (x y : Fin 0 → α) : x = y := funext fun i => i.elim0

theorem first_component {n : ℕ} {x : Fin (n+1) → α} {rest : Fin n → α} (h : rest = fun i => x i.succ) :
    (Fin.cases (motive := fun _ => α) (x 0) rest : Fin (n+1) → α) = x := by
  subst h
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> rfl

/-- The approximants at the arguments `put x i`, whose kept part is that of `x`,
are those of the recursion on the other part. -/
theorem iterate_kept (f : (α → Option β) → Option (α → Option β)) (F : (ι → Option β) → Option (ι → Option β))
    (put : ι → α) (h : ∀ i k g, (∀ j, k (put j) = g j) → (f k).bind (fun v => v (put i)) = (F g).bind (fun v => v i))
    (n : ℕ) (i : ι) : iterate f n (put i) = iterate F n i := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => exact h i _ _ ih

/-- `e` reads the part of an argument that the calls change, and `put x` is the
argument with that part and the rest of `x`. -/
theorem fixed_kept (f : (α → Option β) → Option (α → Option β)) (F : α → (ι → Option β) → Option (ι → Option β))
    (e : α → ι) (put : α → ι → α) (hself : ∀ x, put x (e x) = x)
    (h : ∀ x i k g, (∀ j, k (put x j) = g j) → (f k).bind (fun v => v (put x i)) = (F x g).bind (fun v => v i)) :
    fixedValue (some f) = some (fun x => (fixedValue (some (F x))).bind (fun v => v (e x))) := by
  refine congrArg some (funext fun x => ?_)
  show settle (fun n => iterate f n x) = settle (fun n => iterate (F x) n (e x))
  refine congrArg settle (funext fun n => ?_)
  rw [← iterate_kept f (F x) (put x) (h x), hself]

end QSym.Recursion

namespace QSym.Distribution.Atomic
variable {α ι κ : Type}

theorem iterateKernel_kept (f : (ι → Option (D α)) → ι → Option (D α)) (F : (κ → Option (D α)) → κ → Option (D α))
    (put : κ → ι) (h : ∀ i k g, (∀ j, k (put j) = g j) → f k (put i) = F g i) (n : ℕ) (i : κ) :
    iterateKernel f n (put i) = iterateKernel F n i := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => exact h i _ _ ih

/-- The same for the recursive kernels, whose approximants start at zero. -/
theorem functionValue_kept (f : (ι → Option (D α)) → Option (ι → Option (D α)))
    (F : ι → (κ → Option (D α)) → Option (κ → Option (D α)))
    (e : ι → κ) (put : ι → κ → ι) (hself : ∀ x, put x (e x) = x)
    (h : ∀ x i k g, (∀ j, k (put x j) = g j) → (f k).bind (fun v => v (put x i)) = (F x g).bind (fun v => v i)) :
    functionValue (some f) = some (fun x => (functionValue (some (F x))).bind (fun v => v (e x))) := by
  refine congrArg some (funext fun x => ?_)
  show (Recursion.settle (fun n => Recursion.iterate f n x)).orElse (fun _ => limitValue (fun n => iterateKernel (fun k y => (f k).bind (· y)) n x)) =
    (Recursion.settle (fun n => Recursion.iterate (F x) n (e x))).orElse (fun _ => limitValue (fun n => iterateKernel (fun k y => (F x k).bind (· y)) n (e x)))
  have hi (n : ℕ) : Recursion.iterate f n x = Recursion.iterate (F x) n (e x) := by
    rw [← Recursion.iterate_kept f (F x) (put x) (h x), hself]
  have hk (n : ℕ) : iterateKernel (fun k y => (f k).bind (· y)) n x = iterateKernel (fun k y => (F x k).bind (· y)) n (e x) := by
    rw [← iterateKernel_kept (fun k y => (f k).bind (· y)) (fun k y => (F x k).bind (· y)) (put x) (h x), hself]
  simp only [hi, hk]

end QSym.Distribution.Atomic
