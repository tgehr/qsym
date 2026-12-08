import QSym.DistributionRankedInspection

/-! A query at a loop visit inspects the joint of the paths reaching that
visit. Earlier visits can use their own answers in computing the next joint.
The state may also carry error mass, correlations and pointwise charts. -/
namespace QSym.Distribution.Atomic
namespace LoopQuery

variable {σ β : Type}

/-- Run a prefix using the supplied answers at its successive visits. -/
def runPrefix (start : σ) (advance : ℕ → Option β → σ → σ) (answers : ℕ → Option β) : ℕ → σ
  | 0 => start
  | n+1 => advance n (answers n) (runPrefix start advance answers n)

private theorem prefix_congr (start : σ) (advance : ℕ → Option β → σ → σ)
    (f g : ℕ → Option β) (n : ℕ) (h : ∀ i, i < n → f i = g i) :
    runPrefix start advance f n = runPrefix start advance g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [runPrefix, h n (Nat.lt_succ_self _), ih (fun i hi => h i (Nat.lt_succ_of_lt hi))]

/-- The inspection itself may take a normalized expectation or test exact zero. -/
def body (start : σ) (advance : ℕ → Option β → σ → σ) (inspect : ℕ → σ → Option β)
    (answers : ℕ → Option β) (n : ℕ) := inspect n (runPrefix start advance answers n)

theorem readsLower (start : σ) (advance : ℕ → Option β → σ → σ) (inspect : ℕ → σ → Option β) :
    ReadsLower id (body start advance inspect) := fun n f g h =>
  congrArg (inspect n) (prefix_congr _ _ f g n h)

/-- Forward execution computes each visit's answer on the joint before using
it to construct the following joint. No answer from a later visit is read. -/
def forward (start : σ) (advance : ℕ → Option β → σ → σ) (inspect : ℕ → σ → Option β) : ℕ → σ
  | 0 => start
  | n+1 => let s := forward start advance inspect n; advance n (inspect n s) s

theorem ranked_eq_forward (start : σ) (advance : ℕ → Option β → σ → σ) (inspect : ℕ → σ → Option β) :
    rankedValue id (body start advance inspect) = fun n => inspect n (forward start advance inspect n) := by
  symm
  apply rankedValue_unique (readsLower start advance inspect)
  funext n
  apply congrArg (inspect n)
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (advance n _) ih

end LoopQuery
end QSym.Distribution.Atomic
