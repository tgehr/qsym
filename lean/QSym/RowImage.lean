import QSym.RowConcat

noncomputable section
namespace QSym.Distribution.IndependentProduct

/-- Push a row through a closure that captures the successful observation
and the sampled value. No assumption about calls to the returned function
is required, including definedness or the result type of each call. -/
def capture {α β : Type}
    (f : Option (D Row → Option (Row → Option (α → Option β))))
    (xs : List Bool) (arg : α) : Option β :=
  f.bind fun outer => (outer (.dirac (row xs))).bind fun inner =>
    (inner (row xs)).bind fun body => body arg

macro "qsym_rows_image " n:term:max q:term:max p:term:max : tactic => `(tactic| (
  qsym_rows_steps $n $q $p _
  intro xs _
  rw [checked_point]
  rfl
))

end QSym.Distribution.IndependentProduct
