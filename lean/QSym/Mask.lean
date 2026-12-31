import QSym.Fuse

/-! Guarded Bernoulli schedules and independent event counts. -/
noncomputable section
namespace QSym.Mask
open Distribution GeometricBind Batch Fuse

variable {σ τ α : Type}

/-- Guarded source draws need match only the projected transition. A
recoding can merge correlated effects without exposing unused choices. -/
theorem lift (q : ℚ) (ps qs : List ℚ) (hq : 0 ≤ q ∧ q < 1) (hp : Good ps) (hqs : Good qs)
    (code : Bits ps → Bits qs) (hc : Codes ps qs code) (plan : Plan ps)
    (f : Bits ps → σ → σ) (x : σ) (pr : σ → τ) (put : τ → σ → σ)
    {step : Bits qs → τ → τ} {w : ℕ → Counts qs → τ}
    (p : BatchPath.Path qs step (pr x) w) (map : ∀ b y, pr (f (force ps plan b) y) = step (code b) (pr y))
    (rebuild : ∀ y, put (pr y) y = y) (k : σ → C α)
    (g : ℕ → Counts qs → C α) (out : ℕ → C α)
    (h : ∀ n j y, Same (k (put (w n j) y)) (g n j))
    (shrink : ∀ n, Same (row qs n (g n)) (out n)) :
    Same (bindValue (Mask.loop q ps plan f x) (some k)) (draw q out) :=
  ((masked q ps hq hp plan f x).bind (fun y => Same.refl (k y))).trans
    (Fuse.lift q ps qs hq hp hqs code hc (fun b => f (force ps plan b)) x pr put p map rebuild
      k g out h shrink)

#qsym_check_axioms lift
end QSym.Mask
