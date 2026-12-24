import QSym.RecursionPickVariance
import QSym.RecursionPickClosedMass
import QSym.RecursionPickClosedLinear
import QSym.RecursionPickClosedSecond
import QSym.DistributionRange

/-! A bounded choice in the rows of a recursion that reads itself below its
argument, as rangeD(n, λ k. …) with calls at k, as a program: the bound, a point
mass, composed with the sums of the programs at the naturals below it. These
are read under a test of the bound, so that their calls are asked for below it
only. -/

namespace QSym.Recursion
open Distribution

variable {β γ δ : Type}

/-- The rows of a bounded choice read their distributions below its bound. -/
theorem rangeRows_congr {k k' : ℕ → Option (D γ)} : ∀ m, (∀ i, i < m → k i = k' i) → rangeRows k m = rangeRows k' m
  | 0, _ => rfl
  | 1, h => h 0 Nat.one_pos
  | m+2, h => by
    show addValue (scaleValue _ (rangeRows k (m+1))) (k (m+1)) = addValue (scaleValue _ (rangeRows k' (m+1))) (k' (m+1))
    rw [rangeRows_congr (m+1) fun i hi => h i (Nat.lt_succ_of_lt hi), h (m+1) (Nat.lt_succ_self _)]

/-! ## Programs that draw naturals below the argument -/

def Pick.steps (k : ℕ → Pick β γ) : ℕ → Pick β γ
  | 0 => .zero
  | 1 => k 0
  | m+2 => .add (.scale (fun _ => some ((1 : ℤ) : ℝ)) (Pick.steps k (m+1))) (k (m+1))

def Pick.range (n : ℕ → Option ℕ) (k : ℕ → Pick β γ) : Pick β γ :=
  .bind (.dirac n) (Pick.steps fun i => .branch (fun x => (n x).map fun b => decide (i < b)) (k i) .fail)

theorem Pick.eval_steps (g : ℕ → Option (D β)) (x : ℕ) (k : ℕ → Pick β γ) :
    ∀ m, (Pick.steps k m).eval g x = rangeRows (fun i => (k i).eval g x) m
  | 0 => rfl
  | 1 => rfl
  | m+2 => by
    show addValue (scaleValue _ ((Pick.steps k (m+1)).eval g x)) _ = addValue (scaleValue _ (rangeRows _ (m+1))) _
    rw [Pick.eval_steps g x k (m+1)]

/-- Such a program is the bounded choice. -/
theorem Pick.eval_range (g : ℕ → Option (D β)) (x : ℕ) (n : ℕ → Option ℕ) (k : ℕ → Pick β γ) :
    (Pick.range n k).eval g x = rangeValue (n x) (some fun i => (k i).eval g x) := by
  show bindValue (diracValue (n x)) (some fun m => (Pick.steps _ m).eval g x) = (n x).bind (rangeRows fun i => (k i).eval g x)
  rw [bind_diracValue]
  cases hn : n x with
  | none => rfl
  | some b =>
    show (Pick.steps _ b).eval g x = rangeRows (fun i => (k i).eval g x) b
    rw [Pick.eval_steps]
    refine rangeRows_congr b fun i hi => ?_
    show ((n x).map fun b => decide (i < b)).bind (fun c => if c then (k i).eval g x else none) = _
    rw [hn]
    show (if decide (i < b) = true then (k i).eval g x else none) = _
    rw [if_pos (decide_eq_true hi)]

/-- A draw of a natural below a bound, written as a bounded choice, composed with
programs at the naturals. -/
theorem Pick.eval_range_draw (g : ℕ → Option (D β)) (x : ℕ) (n : ℕ → Option ℕ) (r : ℕ → ℕ → Option ℝ) (k : ℕ → Pick β γ) :
    (Pick.range n fun i => .scale (r i) (k i)).eval g x =
      bindValue (rangeValue (n x) (some fun i => scaleValue (r i x) (diracValue (some i)))) (some fun i => (k i).eval g x) := by
  rw [Pick.eval_range, bind_rangeValue _ _ _ (fun _ => some fun i => (k i).eval g x) (fun _ => rfl), Option.some_bind]
  refine congrArg (fun K => rangeValue (n x) (some K)) (funext fun i => ?_)
  show scaleValue (r i x) ((k i).eval g x) = bindValue (scaleValue (r i x) (diracValue (some i))) (some fun i => (k i).eval g x)
  cases r i x <;> rfl

theorem Pick.eval_range_point (g : ℕ → Option (D β)) (x : ℕ) (n : ℕ → Option ℕ) (k : ℕ → Pick β γ) :
    (Pick.range n k).eval g x = bindValue (rangeValue (n x) (some fun i => diracValue (some i))) (some fun i => (k i).eval g x) := by
  rw [Pick.eval_range, bind_rangeValue _ _ _ (fun _ => some fun i => (k i).eval g x) (fun _ => rfl), Option.some_bind]
  rfl

/-! The same equations with the bound, the weights and the programs as the rows
have them, up to the terms that evaluate to them. -/

theorem Pick.eval_range_of {g : ℕ → Option (D β)} {x : ℕ} {n : ℕ → Option ℕ} {k : ℕ → Pick β γ} {c : Option ℕ} {F : ℕ → Option (D γ)}
    (hn : c = n x) (h : ∀ i, F i = (k i).eval g x) : rangeValue c (some F) = (Pick.range n k).eval g x := by
  rw [Pick.eval_range, ← hn, show F = fun i => (k i).eval g x from funext h]

theorem Pick.eval_range_draw_of {g : ℕ → Option (D β)} {x : ℕ} {n : ℕ → Option ℕ} {r : ℕ → ℕ → Option ℝ} {k : ℕ → Pick β γ} {c : Option ℕ}
    {R : ℕ → Option ℝ} {F : ℕ → Option (D γ)} (hn : c = n x) (hr : ∀ i, R i = r i x) (h : ∀ i, F i = (k i).eval g x) :
    bindValue (rangeValue c (some fun i => scaleValue (R i) (diracValue (some i)))) (some F) = (Pick.range n fun i => .scale (r i) (k i)).eval g x := by
  rw [Pick.eval_range_draw, ← hn, show R = fun i => r i x from funext hr, show F = fun i => (k i).eval g x from funext h]

theorem Pick.eval_range_point_of {g : ℕ → Option (D β)} {x : ℕ} {n : ℕ → Option ℕ} {k : ℕ → Pick β γ} {c : Option ℕ} {F : ℕ → Option (D γ)}
    (hn : c = n x) (h : ∀ i, F i = (k i).eval g x) : bindValue (rangeValue c (some fun i => diracValue (some i))) (some F) = (Pick.range n k).eval g x := by
  rw [Pick.eval_range_point, ← hn, show F = fun i => (k i).eval g x from funext h]

theorem Pick.below_steps {x : ℕ} {k : ℕ → Pick β γ} (h : ∀ i, (k i).Below x) : ∀ m, (Pick.steps k m).Below x
  | 0 => trivial
  | 1 => h 0
  | m+2 => ⟨Pick.below_steps h (m+1), h (m+1)⟩

/-- It reads the recursion below the argument where its programs do at the
naturals below its bound. -/
theorem Pick.below_range {x : ℕ} {n : ℕ → Option ℕ} {k : ℕ → Pick β γ} (h : ∀ b, n x = some b → ∀ i, i < b → (k i).Below x) :
    (Pick.range n k).Below x :=
  ⟨trivial, Pick.below_steps fun i => ⟨fun c => by
    change ((n x).map fun b => decide (i < b)) = some true at c
    cases hn : n x with
    | none => rw [hn] at c; exact Option.noConfusion c
    | some b => rw [hn] at c; exact h b hn i (of_decide_eq_true (Option.some.inj c)), fun _ => trivial⟩⟩

theorem Pick.uniform_steps {c : β} {k : ℕ → Pick β γ} (h : ∀ i, (k i).Uniform c) : ∀ m, (Pick.steps k m).Uniform c
  | 0 => trivial
  | 1 => h 0
  | m+2 => ⟨Pick.uniform_steps h (m+1), h (m+1)⟩

theorem Pick.uniform_range {c : β} {n : ℕ → Option ℕ} {k : ℕ → Pick β γ} (h : ∀ i, (k i).Uniform c) : (Pick.range n k).Uniform c :=
  ⟨trivial, Pick.uniform_steps fun i => ⟨h i, trivial⟩, .inl fun _ _ _ => rfl⟩

theorem Pick.affine_steps {w : β → Option ℝ} {p0 p1 : β} {u : γ → Option ℝ} {k : ℕ → Pick β γ} (h : ∀ i, (k i).Affine w p0 p1 u) :
    ∀ m, (Pick.steps k m).Affine w p0 p1 u
  | 0 => trivial
  | 1 => h 0
  | m+2 => ⟨Pick.affine_steps h (m+1), h (m+1)⟩

theorem Pick.affine_range {w : β → Option ℝ} {p0 p1 : β} {u : γ → Option ℝ} {n : ℕ → Option ℕ} {k : ℕ → Pick β γ}
    (h : ∀ i, (k i).Affine w p0 p1 u) : (Pick.range n k).Affine w p0 p1 u :=
  ⟨Pick.affine_steps fun i => ⟨h i, trivial⟩, .inl fun _ _ _ => rfl⟩

theorem Pick.quadratic_steps {w : β → Option ℝ} {p0 p1 p2 : β} {h : Option ℝ} {u : γ → Option ℝ} {k : ℕ → Pick β γ}
    (hk : ∀ i, (k i).Quadratic w p0 p1 p2 h u) : ∀ m, (Pick.steps k m).Quadratic w p0 p1 p2 h u
  | 0 => trivial
  | 1 => hk 0
  | m+2 => ⟨Pick.quadratic_steps hk (m+1), hk (m+1)⟩

theorem Pick.quadratic_range {w : β → Option ℝ} {p0 p1 p2 : β} {h : Option ℝ} {u : γ → Option ℝ} {n : ℕ → Option ℕ} {k : ℕ → Pick β γ}
    (hk : ∀ i, (k i).Quadratic w p0 p1 p2 h u) : (Pick.range n k).Quadratic w p0 p1 p2 h u :=
  ⟨Pick.quadratic_steps fun i => ⟨hk i, trivial⟩, .inl fun _ _ _ => rfl⟩

/-! ## Programs with closed draws -/

def PickC.steps (k : ℕ → PickC β γ) : ℕ → PickC β γ
  | 0 => .zero
  | 1 => k 0
  | m+2 => .add (.scale (fun _ => some ((1 : ℤ) : ℝ)) (PickC.steps k (m+1))) (k (m+1))

def PickC.range (n : ℕ → Option ℕ) (k : ℕ → PickC β γ) : PickC β γ :=
  .bind (.dirac n) (PickC.steps fun i => .branch (fun x => (n x).map fun b => decide (i < b)) (k i) .fail)

theorem PickC.eval_steps (g : ℕ → Option (D β)) (x : ℕ) (k : ℕ → PickC β γ) :
    ∀ m, (PickC.steps k m).eval g x = rangeRows (fun i => (k i).eval g x) m
  | 0 => rfl
  | 1 => rfl
  | m+2 => by
    show addValue (scaleValue _ ((PickC.steps k (m+1)).eval g x)) _ = addValue (scaleValue _ (rangeRows _ (m+1))) _
    rw [PickC.eval_steps g x k (m+1)]

/-- Such a program is the bounded choice. -/
theorem PickC.eval_range (g : ℕ → Option (D β)) (x : ℕ) (n : ℕ → Option ℕ) (k : ℕ → PickC β γ) :
    (PickC.range n k).eval g x = rangeValue (n x) (some fun i => (k i).eval g x) := by
  show bindValue (diracValue (n x)) (some fun m => (PickC.steps _ m).eval g x) = (n x).bind (rangeRows fun i => (k i).eval g x)
  rw [bind_diracValue]
  cases hn : n x with
  | none => rfl
  | some b =>
    show (PickC.steps _ b).eval g x = rangeRows (fun i => (k i).eval g x) b
    rw [PickC.eval_steps]
    refine rangeRows_congr b fun i hi => ?_
    show ((n x).map fun b => decide (i < b)).bind (fun c => if c then (k i).eval g x else none) = _
    rw [hn]
    show (if decide (i < b) = true then (k i).eval g x else none) = _
    rw [if_pos (decide_eq_true hi)]

/-- A draw of a natural below a bound, written as a bounded choice, composed with
programs at the naturals. -/
theorem PickC.eval_range_draw (g : ℕ → Option (D β)) (x : ℕ) (n : ℕ → Option ℕ) (r : ℕ → ℕ → Option ℝ) (k : ℕ → PickC β γ) :
    (PickC.range n fun i => .scale (r i) (k i)).eval g x =
      bindValue (rangeValue (n x) (some fun i => scaleValue (r i x) (diracValue (some i)))) (some fun i => (k i).eval g x) := by
  rw [PickC.eval_range, bind_rangeValue _ _ _ (fun _ => some fun i => (k i).eval g x) (fun _ => rfl), Option.some_bind]
  refine congrArg (fun K => rangeValue (n x) (some K)) (funext fun i => ?_)
  show scaleValue (r i x) ((k i).eval g x) = bindValue (scaleValue (r i x) (diracValue (some i))) (some fun i => (k i).eval g x)
  cases r i x <;> rfl

theorem PickC.eval_range_point (g : ℕ → Option (D β)) (x : ℕ) (n : ℕ → Option ℕ) (k : ℕ → PickC β γ) :
    (PickC.range n k).eval g x = bindValue (rangeValue (n x) (some fun i => diracValue (some i))) (some fun i => (k i).eval g x) := by
  rw [PickC.eval_range, bind_rangeValue _ _ _ (fun _ => some fun i => (k i).eval g x) (fun _ => rfl), Option.some_bind]
  rfl

theorem PickC.eval_range_rdraw (g : ℕ → Option (D β)) (x : ℕ) (n : ℕ → Option ℕ) (r : ℕ → ℕ → Option ℝ) (k : ℕ → PickC β ℝ) :
    (PickC.range n fun i => .scale (r i) (k i)).eval g x =
      GraphFibre.realBindValue (rangeValue (n x) (some fun i => scaleValue (r i x) (diracValue (some i)))) (some fun i => (k i).eval g x) := by
  rw [PickC.eval_range, GraphFibre.realBind_rangeValue _ _ _ (fun _ => some fun i => (k i).eval g x) (fun _ => rfl), Option.some_bind]
  refine congrArg (fun K => rangeValue (n x) (some K)) (funext fun i => ?_)
  show scaleValue (r i x) ((k i).eval g x) = GraphFibre.realBindValue (scaleValue (r i x) (diracValue (some i))) (some fun i => (k i).eval g x)
  cases r i x <;> rfl

theorem PickC.eval_range_rpoint (g : ℕ → Option (D β)) (x : ℕ) (n : ℕ → Option ℕ) (k : ℕ → PickC β ℝ) :
    (PickC.range n k).eval g x = GraphFibre.realBindValue (rangeValue (n x) (some fun i => diracValue (some i))) (some fun i => (k i).eval g x) := by
  rw [PickC.eval_range, GraphFibre.realBind_rangeValue _ _ _ (fun _ => some fun i => (k i).eval g x) (fun _ => rfl), Option.some_bind]
  rfl

/-! The same equations with the bound, the weights and the programs as the rows
have them, up to the terms that evaluate to them. -/

theorem PickC.eval_range_of {g : ℕ → Option (D β)} {x : ℕ} {n : ℕ → Option ℕ} {k : ℕ → PickC β γ} {c : Option ℕ} {F : ℕ → Option (D γ)}
    (hn : c = n x) (h : ∀ i, F i = (k i).eval g x) : rangeValue c (some F) = (PickC.range n k).eval g x := by
  rw [PickC.eval_range, ← hn, show F = fun i => (k i).eval g x from funext h]

theorem PickC.eval_range_draw_of {g : ℕ → Option (D β)} {x : ℕ} {n : ℕ → Option ℕ} {r : ℕ → ℕ → Option ℝ} {k : ℕ → PickC β γ} {c : Option ℕ}
    {R : ℕ → Option ℝ} {F : ℕ → Option (D γ)} (hn : c = n x) (hr : ∀ i, R i = r i x) (h : ∀ i, F i = (k i).eval g x) :
    bindValue (rangeValue c (some fun i => scaleValue (R i) (diracValue (some i)))) (some F) = (PickC.range n fun i => .scale (r i) (k i)).eval g x := by
  rw [PickC.eval_range_draw, ← hn, show R = fun i => r i x from funext hr, show F = fun i => (k i).eval g x from funext h]

theorem PickC.eval_range_point_of {g : ℕ → Option (D β)} {x : ℕ} {n : ℕ → Option ℕ} {k : ℕ → PickC β γ} {c : Option ℕ} {F : ℕ → Option (D γ)}
    (hn : c = n x) (h : ∀ i, F i = (k i).eval g x) : bindValue (rangeValue c (some fun i => diracValue (some i))) (some F) = (PickC.range n k).eval g x := by
  rw [PickC.eval_range_point, ← hn, show F = fun i => (k i).eval g x from funext h]

theorem PickC.eval_range_rdraw_of {g : ℕ → Option (D β)} {x : ℕ} {n : ℕ → Option ℕ} {r : ℕ → ℕ → Option ℝ} {k : ℕ → PickC β ℝ} {c : Option ℕ}
    {R : ℕ → Option ℝ} {F : ℕ → Option (D ℝ)} (hn : c = n x) (hr : ∀ i, R i = r i x) (h : ∀ i, F i = (k i).eval g x) :
    GraphFibre.realBindValue (rangeValue c (some fun i => scaleValue (R i) (diracValue (some i)))) (some F) = (PickC.range n fun i => .scale (r i) (k i)).eval g x := by
  rw [PickC.eval_range_rdraw, ← hn, show R = fun i => r i x from funext hr, show F = fun i => (k i).eval g x from funext h]

theorem PickC.eval_range_rpoint_of {g : ℕ → Option (D β)} {x : ℕ} {n : ℕ → Option ℕ} {k : ℕ → PickC β ℝ} {c : Option ℕ} {F : ℕ → Option (D ℝ)}
    (hn : c = n x) (h : ∀ i, F i = (k i).eval g x) : GraphFibre.realBindValue (rangeValue c (some fun i => diracValue (some i))) (some F) = (PickC.range n k).eval g x := by
  rw [PickC.eval_range_rpoint, ← hn, show F = fun i => (k i).eval g x from funext h]

theorem PickC.reads_steps {x : ℕ} {k : ℕ → PickC β γ} (h : ∀ i, (k i).Reads x) : ∀ m, (PickC.steps k m).Reads x
  | 0 => trivial
  | 1 => h 0
  | m+2 => ⟨PickC.reads_steps h (m+1), h (m+1)⟩

/-- It reads the recursion below the argument where its programs do at the
naturals below its bound. -/
theorem PickC.reads_range {x : ℕ} {n : ℕ → Option ℕ} {k : ℕ → PickC β γ} (h : ∀ b, n x = some b → ∀ i, i < b → (k i).Reads x) :
    (PickC.range n k).Reads x :=
  ⟨trivial, PickC.reads_steps fun i => ⟨fun c => by
    change ((n x).map fun b => decide (i < b)) = some true at c
    cases hn : n x with
    | none => rw [hn] at c; exact Option.noConfusion c
    | some b => rw [hn] at c; exact h b hn i (of_decide_eq_true (Option.some.inj c)), fun _ => trivial⟩⟩

theorem PickC.uniform_steps {c : β} {k : ℕ → PickC β γ} (h : ∀ i, (k i).Uniform c) : ∀ m, (PickC.steps k m).Uniform c
  | 0 => trivial
  | 1 => h 0
  | m+2 => ⟨PickC.uniform_steps h (m+1), h (m+1)⟩

theorem PickC.uniform_range {c : β} {n : ℕ → Option ℕ} {k : ℕ → PickC β γ} (h : ∀ i, (k i).Uniform c) : (PickC.range n k).Uniform c :=
  ⟨trivial, PickC.uniform_steps fun i => ⟨h i, trivial⟩, .inl fun _ _ _ => rfl⟩

theorem PickC.affine_steps {w : β → Option ℝ} {p0 p1 : β} {u : γ → Option ℝ} {k : ℕ → PickC β γ} (h : ∀ i, (k i).Affine w p0 p1 u) :
    ∀ m, (PickC.steps k m).Affine w p0 p1 u
  | 0 => trivial
  | 1 => h 0
  | m+2 => ⟨PickC.affine_steps h (m+1), h (m+1)⟩

theorem PickC.affine_range {w : β → Option ℝ} {p0 p1 : β} {u : γ → Option ℝ} {n : ℕ → Option ℕ} {k : ℕ → PickC β γ}
    (h : ∀ i, (k i).Affine w p0 p1 u) : (PickC.range n k).Affine w p0 p1 u :=
  ⟨PickC.affine_steps fun i => ⟨h i, trivial⟩, .inl fun _ _ _ => rfl⟩

theorem PickC.quadratic_steps {w : β → Option ℝ} {p0 p1 p2 : β} {h : Option ℝ} {u : γ → Option ℝ} {k : ℕ → PickC β γ}
    (hk : ∀ i, (k i).Quadratic w p0 p1 p2 h u) : ∀ m, (PickC.steps k m).Quadratic w p0 p1 p2 h u
  | 0 => trivial
  | 1 => hk 0
  | m+2 => ⟨PickC.quadratic_steps hk (m+1), hk (m+1)⟩

theorem PickC.quadratic_range {w : β → Option ℝ} {p0 p1 p2 : β} {h : Option ℝ} {u : γ → Option ℝ} {n : ℕ → Option ℕ} {k : ℕ → PickC β γ}
    (hk : ∀ i, (k i).Quadratic w p0 p1 p2 h u) : (PickC.range n k).Quadratic w p0 p1 p2 h u :=
  ⟨PickC.quadratic_steps fun i => ⟨hk i, trivial⟩, .inl fun _ _ _ => rfl⟩

theorem PickC.linear_steps {w : β → Option ℝ} {c : β} {u : γ → Option ℝ} {k : ℕ → PickC β γ} (h : ∀ i, (k i).Linear w c u) :
    ∀ m, (PickC.steps k m).Linear w c u
  | 0 => trivial
  | 1 => h 0
  | m+2 => ⟨PickC.linear_steps h (m+1), h (m+1)⟩

theorem PickC.linear_range {w : β → Option ℝ} {c : β} {u : γ → Option ℝ} {n : ℕ → Option ℕ} {k : ℕ → PickC β γ}
    (h : ∀ i, (k i).Linear w c u) : (PickC.range n k).Linear w c u :=
  ⟨PickC.linear_steps fun i => ⟨h i, trivial⟩, .inl fun _ _ _ => rfl⟩

/-- The bound of the choice is the argument, or below it. -/
theorem range_bound {x b : ℕ} {n : Option ℕ} (hn : n = some x) (h : n = some b) : b ≤ x :=
  Nat.le_of_eq (Option.some.inj (h.symm.trans hn))
theorem range_bound_less {x b : ℕ} {c n : Option ℕ} (hn : n = Functions.subN.apply (some x) c) (h : n = some b) : b ≤ x := by
  rw [hn] at h
  cases c with
  | none => exact Option.noConfusion h
  | some c =>
    by_cases l : c ≤ x
    · simp [Functions.subN, Function2.apply, l] at h; omega
    · simp [Functions.subN, Function2.apply, l] at h

/-! What the masses and moments of the programs after a call are, from those of
the terms that they evaluate to. -/
section
variable {η : Type} {F K : η → ℕ → β → Option (D δ)}

theorem masses_as (e : ∀ P x a, F P x a = K P x a) (h : ∀ P x a b, massValue (F P x a) = massValue (F P x b)) :
    ∀ P x a b, massValue (K P x a) = massValue (K P x b) := by
  intro P x a b; rw [← e, ← e]; exact h P x a b

theorem moments_as {w : β → Option ℝ} {u : δ → Option ℝ} {p0 p1 : β} (e : ∀ P x a, F P x a = K P x a)
    (h : ∀ P x a, momentValue u (F P x a) = Value.add (momentValue u (F P x p0))
      (Value.mul (w a) (Value.add (momentValue u (F P x p1)) (Value.mul (some ((-1 : ℤ) : ℝ)) (momentValue u (F P x p0)))))) :
    ∀ P x a, momentValue u (K P x a) = Value.add (momentValue u (K P x p0))
      (Value.mul (w a) (Value.add (momentValue u (K P x p1)) (Value.mul (some ((-1 : ℤ) : ℝ)) (momentValue u (K P x p0))))) := by
  intro P x a; rw [← e, ← e, ← e]; exact h P x a

theorem seconds_as {w : β → Option ℝ} {c : Option ℝ} {u : δ → Option ℝ} {p0 p1 p2 : β} (e : ∀ P x a, F P x a = K P x a)
    (h : ∀ P x a, momentValue u (F P x a) = Value.add (momentValue u (F P x p0))
      (Value.add (Value.mul (w a) (Value.add (momentValue u (F P x p1)) (Value.mul (some ((-1 : ℤ) : ℝ)) (momentValue u (F P x p0)))))
        (Value.mul (Value.mul c (Value.mul (w a) (Value.add (w a) (some ((-1 : ℤ) : ℝ)))))
          (Value.add (momentValue u (F P x p2)) (Value.add (Value.mul (some ((-2 : ℤ) : ℝ)) (momentValue u (F P x p1))) (momentValue u (F P x p0))))))) :
    ∀ P x a, momentValue u (K P x a) = Value.add (momentValue u (K P x p0))
      (Value.add (Value.mul (w a) (Value.add (momentValue u (K P x p1)) (Value.mul (some ((-1 : ℤ) : ℝ)) (momentValue u (K P x p0)))))
        (Value.mul (Value.mul c (Value.mul (w a) (Value.add (w a) (some ((-1 : ℤ) : ℝ)))))
          (Value.add (momentValue u (K P x p2)) (Value.add (Value.mul (some ((-2 : ℤ) : ℝ)) (momentValue u (K P x p1))) (momentValue u (K P x p0)))))) := by
  intro P x a; rw [← e, ← e, ← e, ← e]; exact h P x a

theorem multiples_as {w : β → Option ℝ} {u : δ → Option ℝ} {c : β} (e : ∀ P x a, F P x a = K P x a)
    (h : ∀ P x a, momentValue u (F P x a) = Value.mul (w a) (momentValue u (F P x c))) :
    ∀ P x a, momentValue u (K P x a) = Value.mul (w a) (momentValue u (K P x c)) := by
  intro P x a; rw [← e, ← e]; exact h P x a

end

end QSym.Recursion
