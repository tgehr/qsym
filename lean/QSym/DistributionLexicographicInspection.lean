import QSym.DistributionWellFoundedInspection

/-! Two natural measures can rank recursive calls even when decreasing the
first measure resets the second. The remaining arguments can be arbitrary,
including functions and distributions. -/
noncomputable section
namespace QSym.Distribution.Atomic.Lexicographic

variable {ι β : Type} (major minor : ι → ℕ)

def Before (y x : ι) : Prop :=
  major y < major x ∨ major y = major x ∧ minor y < minor x

theorem wf : WellFounded (Before major minor) := by
  constructor
  intro x
  suffices acc : ∀ i j y, major y = i → minor y = j → Acc (Before major minor) y from
    acc (major x) (minor x) x rfl rfl
  intro i
  induction i using Nat.strong_induction_on with
  | h i hi =>
    intro j
    induction j using Nat.strong_induction_on with
    | h j hj =>
      intro y hy hz
      constructor
      rintro z (hm | ⟨he,hn⟩)
      · exact hi _ (hy ▸ hm) _ _ rfl rfl
      · exact hj _ (hz ▸ hn) _ (he.trans hy) rfl

variable (step : (ι → Option β) → ι → Option β) (seed : ι → Option β)

private def dispatch (i : ℕ) (outer inner : ι → Option β) (x : ι) : Option β :=
  if major x < i then outer x else inner x

def row (outer : ι → Option β) (x : ι) : Option β :=
  (fun inner => step (dispatch major (major x) outer inner))^[minor x + 1] seed x

def value (x : ι) : Option β := (row major minor step seed)^[major x + 1] seed x

variable {major minor step}
variable (h : ReadsPredecessors (Before major minor) step)

include h in
private theorem row_agrees {f : ι → Option β} (hf : step f = f) (outer : ι → Option β)
    (i : ℕ) (earlier : ∀ y, major y < i → outer y = f y) (n : ℕ) :
    ∀ x, major x = i → minor x < n →
      (fun inner => step (dispatch major i outer inner))^[n] seed x = f x := by
  induction n with
  | zero => intro x _ hx; exact (Nat.not_lt_zero _ hx).elim
  | succ n ih =>
    intro x hx small
    rw [Function.iterate_succ_apply', ← congrFun hf x]
    apply h
    rintro y (lt | ⟨eq,lt⟩)
    · have hy : major y < i := hx ▸ lt
      simpa [dispatch,hy] using earlier y hy
    · have hy := eq.trans hx
      simpa [dispatch, hy] using ih y hy (by omega)

include h in
theorem value_eq {f : ι → Option β} (hf : step f = f) : value major minor step seed = f := by
  have stable (n : ℕ) : ∀ x, major x < n → (row major minor step seed)^[n] seed x = f x := by
    induction n with
    | zero => intro x hx; exact (Nat.not_lt_zero _ hx).elim
    | succ n ih =>
      intro x small
      rw [Function.iterate_succ_apply']
      exact row_agrees seed h hf _ (major x) (fun y hy => ih y (by omega)) _ x rfl (Nat.lt_succ_self _)
  funext x
  exact stable _ x (Nat.lt_succ_self _)

include h in
theorem exact : value major minor step seed = wellFoundedValue (wf major minor) step :=
  value_eq seed h (funext fun x => (wellFoundedValue_unfold _ step h x).symm)

end QSym.Distribution.Atomic.Lexicographic
end
