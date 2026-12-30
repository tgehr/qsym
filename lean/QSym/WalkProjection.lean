import QSym.GeometricScope

/-! Transport a solution of a projected transition back to the original
state. The discarded part need not have a symbolic solution. -/
namespace QSym.GeometricScope
variable {σ τ : Type}

def orbit (f : σ → σ) (x : σ) (i : ℕ) : σ := f^[i] x

theorem Path.extend (f : σ → σ) (x : σ) (p : σ → τ) (put : τ → σ → σ)
    {g : τ → τ} {u : ℕ → τ} (solved : Path g (p x) u)
    (map : ∀ y, p (f y) = g (p y)) (rebuild : ∀ y, put (p y) y = y) :
    Path f x (fun i => put (u i) (orbit f x i)) := by
  have project (i : ℕ) : p (orbit f x i) = u i := by
    induction i with
    | zero => exact solved.init.symm
    | succ i ih =>
      rw [show orbit f x (i+1) = f (orbit f x i) from Function.iterate_succ_apply' _ _ _]
      rw [map, ih, solved.next]
  have eq (i : ℕ) : put (u i) (orbit f x i) = orbit f x i := by
    rw [← project, rebuild]
  exact ⟨(eq 0).trans rfl, fun i => by rw [eq, eq]; exact (Function.iterate_succ_apply' _ _ _).symm⟩

end QSym.GeometricScope

namespace QSym.GeometricScope

/-- A difference affine in the common iteration count. Its intercept
and slope may themselves depend on all preceding iterations or draws. -/
def Ramp (f : ℕ → ℕ) (a b : ℕ) : Prop := ∀ i, f i = a+i*b

variable {f g : ℕ → ℕ} {a b c d : ℕ}

theorem Ramp.fixed (a : ℕ) : Ramp (fun _ => a) a 0 := fun _ => by simp
theorem Ramp.line (a b : ℕ) : Ramp (fun i => a+i*b) a b := fun _ => rfl
theorem Ramp.add (h : Ramp f a b) (k : Ramp g c d) :
    Ramp (fun i => f i + g i) (a+c) (b+d) :=
  fun i => by dsimp only; rw [h, k]; ring
theorem Ramp.left (n : ℕ) (h : Ramp f a b) : Ramp (fun i => n*f i) (n*a) (n*b) :=
  fun i => by dsimp only; rw [h]; ring
theorem Ramp.right (h : Ramp f a b) (n : ℕ) : Ramp (fun i => f i*n) (a*n) (b*n) :=
  fun i => by dsimp only; rw [h]; ring

theorem lineInit (x d : ℕ) : x + 0*d = x := by simp
theorem lineNext (x d i : ℕ) : x + i*d + d = x + (i+1)*d := by rw [Nat.succ_mul, Nat.add_assoc]
theorem rampInit (x a b : ℕ) : x + 0*a + Nat.choose 0 2*b = x := by simp
theorem rampNext (x : ℕ) (h : Ramp f a b) (i : ℕ) :
    x + i*a + i.choose 2*b + f i = x + (i+1)*a + (i+1).choose 2*b := by
  rw [h, Nat.choose_succ_succ, Nat.choose_one_right]
  ring

theorem trajectory {σ : Type} (f : σ → σ) (x : σ) (u : ℕ → σ)
    (h : u 0 = x) (k : ∀ i, f (u i) = u (i+1)) : Path f x u := ⟨h,k⟩

end QSym.GeometricScope
