import QSym.BatchPath

/-! Certify agreement of two effects on a finite block of fresh bits.
The effects may close over the current loop state and earlier draws. -/
namespace QSym.Fuse
open Batch

def Rows : (ps : List ℚ) → (Bits ps → ℕ) → (Bits ps → ℕ) → Prop
  | [], f, g => f () = g ()
  | _::ps, f, g =>
    Rows ps (fun b => f (false,b)) (fun b => g (false,b)) ∧
    Rows ps (fun b => f (true,b)) (fun b => g (true,b))

theorem agree (ps : List ℚ) (f g : Bits ps → ℕ) (h : Rows ps f g) (b : Bits ps) :
    f b = g b := by
  induction ps with
  | nil => exact h
  | cons p ps ih =>
    obtain ⟨a,b⟩ := b
    cases a
    · exact ih _ _ h.1 b
    · exact ih _ _ h.2 b

#qsym_check_axioms agree
end QSym.Fuse
