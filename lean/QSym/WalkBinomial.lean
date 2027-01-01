import QSym.VisitTree
import QSym.WalkCount

/-! Counted loops with fresh random choices. The source samples a row of
bits per visit. The observation can use a different collection of counts,
with either a common trial count or a tree of conditional trial counts.
The stopping count and the continuation may depend on prior draws. -/
namespace QSym.WalkBinomial
open Distribution Distribution.Atomic GeometricBind Batch

variable {σ τ α P : Type}

/-- The trajectory need only agree with the continuation at the specified
exit time. The step is checked on reachable counters, including assignments
to slots that are not observable in the result. -/
private theorem project {J E : Type} (ps : List ℚ)
    (sample : (E → Option ℝ) → Option ℝ)
    (weights : ℕ → (J → Option ℝ) → Option ℝ)
    (init : J) (bump : J → E → J) (fits : ℕ → J → Prop)
    (zero : ∀ g, weights 0 g = g init)
    (succ : ∀ n g, weights (n+1) g = weights n (fun j => sample (fun b => g (bump j b))))
    (start : fits 0 init)
    (next : ∀ i j b, fits i j → fits (i+1) (bump j b))
    (code : Bits ps → E)
    (hc : ∀ g, eval ps (fun b => g (code b)) = sample g)
    (f : Bits ps → σ → σ) (x : σ) (pr : σ → τ) (put : τ → σ → σ)
    (step : E → τ → τ) (w : ℕ → J → τ) (hi : w 0 init = pr x)
    (hs : ∀ b i j, fits i j → step b (w i j) = w (i+1) (bump j b))
    (map : ∀ b y, pr (f b y) = step (code b) (pr y))
    (rebuild : ∀ y, put (pr y) y = y)
    (n : ℕ) (test : σ → Option ℝ) (g : J → Option ℝ)
    (tail : ∀ j y, fits n j → pr y = w n j → test (put (w n j) y) = g j) :
    layer ps f test n x = weights n g := by
  induction n generalizing test g with
  | zero =>
    rw [zero, layer]
    simpa only [hi, rebuild] using tail init x start hi.symm
  | succ n ih =>
    rw [layer_last, succ]
    apply ih
    intro j y hj hy
    rw [← hc, ← hy, rebuild]
    apply congrArg (eval ps)
    funext b
    have e := (map b y).trans ((congrArg (step (code b)) hy).trans (hs (code b) n j hj))
    simpa only [← e, rebuild] using tail _ _ (next n j (code b) hj) e

section
variable (run : P → C σ) (exit : σ → P) (he : ∀ s, run (exit s) = some (.dirac s))
    (loop : ℕ → (σ → (σ → P) → P) → σ → (σ → P) → P) (hl : WalkCount.Implements loop)
    (n n' : ℕ) (hn : n = n') (body : σ → (σ → P) → P) (ps : List ℚ)
include he hl

/-- Read through the program wrapper once per visit. The count stays
abstract while comparing the source to the finite layer. -/
private theorem read (plan : Mask.Plan ps) (f : Bits ps → σ → σ) (x : σ)
    (hb : ∀ y next, run (body y next) =
      Mask.sample ps plan (fun b => run (next (f b y)))) (t : σ → Option ℝ) :
    probe (run (loop n body x exit)) t =
      layer ps (fun b => f (Mask.force ps plan b)) t n x := by
  induction n generalizing x with
  | zero =>
    rw [hl]
    change probe (run (exit x)) t = t x
    rw [he]
    rfl
  | succ n ih =>
    have e : loop (n+1) body x exit = body x (fun y => loop n body y exit) := by
      unfold WalkCount.Implements at hl
      simp only [hl]
    rw [e, hb, probe_sample, layer]
    exact congrArg (eval ps) (funext fun _ => ih _)

theorem drop (plan : Mask.Plan ps) (f : Bits ps → σ → σ) (x : σ)
    (hb : ∀ y next, run (body y next) =
      Mask.sample ps plan (fun b => run (next (f b y)))) (z : C α) :
    Same (bindValue (run (loop n body x exit)) (some fun _ => z)) z := by
  intro t
  rw [probe_bind, read run exit he loop hl n body ps plan f x hb]
  have fixed (qs : List ℚ) : eval qs (fun _ => probe z t) = probe z t := by
    induction qs with
    | nil => rfl
    | cons p qs ih => rw [eval, ih, avg_diag]
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp only [layer, ih, fixed]

include hn
section
variable (qs : List ℚ) (code : Bits ps → Bits qs) (hc : Fuse.Codes ps qs code)
    (plan : Mask.Plan ps) (f : Bits ps → σ → σ) (x : σ) (pr : σ → τ) (put : τ → σ → σ)
    {step : Bits qs → τ → τ} {w : ℕ → Counts qs → τ}
    (path : BatchPath.Path qs step (pr x) w)
    (map : ∀ b y, pr (f (Mask.force ps plan b) y) = step (code b) (pr y))
    (rebuild : ∀ y, put (pr y) y = y)
    (hb : ∀ y next, run (body y next) =
      Mask.sample ps plan (fun b => run (next (f b y))))
include hc path map rebuild hb

theorem lift (k : σ → C α) (g : Counts qs → C α) (out : C α)
    (h : ∀ j y, Same (k (put (w n j) y)) (g j))
    (shrink : Same (row qs n' g) out) :
    Same (bindValue (run (loop n body x exit)) (some k)) out := by
  subst n'
  refine Same.trans ?_ shrink
  intro t
  rw [probe_bind, read run exit he loop hl n body ps plan f x hb, probe_row]
  exact project ps (eval qs) (counts qs) (zero qs) (inc qs) (Fits qs)
    (counts_zero qs) (counts_succ qs) (fit_zero qs) (fit_inc qs) code hc
    (fun b => f (Mask.force ps plan b)) x pr put step w path.init path.next map rebuild
    n _ _ (fun j y _ _ => h j y t)

theorem specialize (k : σ → C α) (g : Counts qs → C α) (out : C α)
    (h : ∀ m, m = n → ∀ j y, Same (k (put (w m j) y)) (g j))
    (shrink : Same (row qs n' g) out) :
    Same (bindValue (run (loop n body x exit)) (some k)) out :=
  lift run exit he loop hl n n' hn body ps qs code hc plan f x pr put path map rebuild hb
    k g out (h n rfl) shrink

end
section
open VisitTree (Tree Event Keys)
variable (shape : Tree) (code : Bits ps → Event shape) (hc : VisitTree.Codes ps shape code)
    (plan : Mask.Plan ps) (f : Bits ps → σ → σ) (x : σ) (pr : σ → τ) (put : τ → σ → σ)
    (step : Event shape → τ → τ) (w : ℕ → Keys shape → τ)
    (hi : w 0 (VisitTree.zero shape) = pr x)
    (hs : ∀ b i j, VisitTree.Fits shape i j → step b (w i j) = w (i+1) (VisitTree.inc shape j b))
    (map : ∀ b y, pr (f (Mask.force ps plan b) y) = step (code b) (pr y))
    (rebuild : ∀ y, put (pr y) y = y)
    (hb : ∀ y next, run (body y next) =
      Mask.sample ps plan (fun b => run (next (f b y))))
include hc hi hs map rebuild hb

theorem tree (k : σ → C α) (g : Keys shape → C α)
    (h : ∀ j y, Same (k (put (w n j) y)) (g j)) :
    Same (bindValue (run (loop n body x exit)) (some k)) (VisitTree.row shape n' g) := by
  subst n'
  intro t
  rw [probe_bind, read run exit he loop hl n body ps plan f x hb, VisitTree.probe_row]
  exact project ps (VisitTree.eval shape) (VisitTree.counts shape)
    (VisitTree.zero shape) (VisitTree.inc shape) (VisitTree.Fits shape)
    (VisitTree.counts_zero shape) (VisitTree.counts_succ shape) (VisitTree.fit_zero shape)
    (VisitTree.fit_inc shape) code hc (fun b => f (Mask.force ps plan b))
    x pr put step w hi hs map rebuild n _ _ (fun j y _ _ => h j y t)

theorem treeSpecialize (k : σ → C α) (g : Keys shape → C α)
    (h : ∀ m, m = n → ∀ j y, Same (k (put (w m j) y)) (g j)) :
    Same (bindValue (run (loop n body x exit)) (some k)) (VisitTree.row shape n' g) :=
  WalkBinomial.tree run exit he loop hl n n' hn body ps shape code hc plan f x pr put step w
    hi hs map rebuild hb k g (h n rfl)

end
end
#qsym_check_axioms lift
#qsym_check_axioms specialize
#qsym_check_axioms tree
#qsym_check_axioms treeSpecialize
#qsym_check_axioms drop
end QSym.WalkBinomial
