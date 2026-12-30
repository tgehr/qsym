import QSym.GeometricBind
import QSym.Collected

/-! Composing state trajectories, marginalizing count variables and pushing
partial observations through independent draws. The proof of a trajectory
mentions neither the guard probability nor the type of the result. -/
noncomputable section
namespace QSym.GeometricScope
open Distribution Distribution.Atomic GeometricBind

variable {α β σ : Type}

def rate (a b : ℕ) : ℚ := (a : ℚ) / (a+b : ℕ)

theorem valid (a b : ℕ) (hb : 0 < b) : 0 ≤ rate a b ∧ rate a b < 1 := by
  have d : 0 < ((a+b:ℕ) : ℚ) := by exact_mod_cast Nat.add_pos_right a hb
  exact ⟨div_nonneg (Nat.cast_nonneg _) d.le, (div_lt_iff₀ d).mpr (by simp [hb])⟩

theorem admissible (a b : ℕ) (hb : 0 < b) : 0 ≤ rate a b ∧ rate a b ≤ 1 :=
  ⟨(valid a b hb).1, (valid a b hb).2.le⟩

structure Path (step : σ → σ) (seed : σ) (atTime : ℕ → σ) : Prop where
  init : atTime 0 = seed
  next : ∀ i, step (atTime i) = atTime (i+1)

def Drift (step : ℕ → ℕ) (d : ℕ) := ∀ x, step x = x + d
theorem Drift.here : Drift (fun x => x) 0 := fun _ => rfl
theorem Drift.after {f : ℕ → ℕ} {d : ℕ} (h : Drift f d) (b : ℕ) :
    Drift (fun x => f x + b) (d+b) := fun x => by dsimp only; rw [h, Nat.add_assoc]
theorem Drift.before {f : ℕ → ℕ} {d : ℕ} (h : Drift f d) (b : ℕ) :
    Drift (fun x => b + f x) (d+b) := fun x => by dsimp only; rw [Nat.add_comm b, h, Nat.add_assoc]

theorem Path.add {f : ℕ → ℕ} {d : ℕ} (h : Drift f d) (x : ℕ) :
    Path f x (fun i => x + i*d) := by
  constructor
  · simp
  · intro i; rw [h, Nat.succ_mul, Nat.add_assoc]

theorem Path.pair {f : α → α} {g : β → β} {x y} {u v}
    (a : Path f x u) (b : Path g y v) :
    Path (fun z : α × β => (f z.1, g z.2)) (x,y) (fun i => (u i,v i)) :=
  ⟨Prod.ext a.init b.init, fun i => Prod.ext (a.next i) (b.next i)⟩

theorem Path.unit : Path (fun _ : Unit => ()) () (fun _ => ()) := ⟨rfl, fun _ => rfl⟩

theorem Path.change {f : σ → σ} {x} {u} (h : Path f x u)
    (v : ℕ → σ) (he : ∀ i, u i = v i) : Path f x v := (funext he : u = v) ▸ h

theorem point {x y : α} (h : x = y) : Same (some (.dirac x)) (some (.dirac y)) :=
  Same.congr _ _ (congrArg (fun z => some (Presentation.dirac z)) h)

theorem lift (a b : ℕ) (hb : 0 < b) {f : σ → σ} {x u} (h : Path f x u)
    (k : σ → C α) (g : ℕ → C α) (hk : ∀ i, Same (k (u i)) (g i)) :
    Same (bindValue (loop (rate a b) f x) (some k)) (draw (rate a b) g) :=
  compose _ (valid a b hb) f x u h.init h.next k g hk

theorem discard (a b : ℕ) (hb : 0 < b) {f : σ → σ} {x u} (h : Path f x u)
    (k : σ → C α) (d : C α) (hk : ∀ i, Same (k (u i)) d) :
    Same (bindValue (loop (rate a b) f x) (some k)) d :=
  (lift a b hb h k (fun _ => d) hk).trans (draw_const _ (valid a b hb) d)

/-- Unit mass and first moments use the same elimination rule. The continuation
may contain arbitrary further draws. Only its probe must be affine in this index. -/
def Line (m : ℝ) (f : ℕ → ℝ) (y : ℝ) : Prop :=
  ∃ c d : ℝ, (∀ i, f i = c + i*d) ∧ y = c + m*d

variable {m y z : ℝ} {f g : ℕ → ℝ}

theorem Line.fixed (m c : ℝ) : Line m (fun _ => c) c := ⟨c, 0, by simp⟩
theorem Line.index (m : ℝ) : Line m (fun i => (i:ℝ)) m := ⟨0, 1, by simp⟩
theorem Line.add (h : Line m f y) (k : Line m g z) :
    Line m (fun i => f i + g i) (y+z) := by
  obtain ⟨a,b,h,rfl⟩ := h
  obtain ⟨c,d,k,rfl⟩ := k
  exact ⟨a+c,b+d,fun i => by dsimp only; rw [h,k]; ring, by ring⟩

theorem Line.left (c : ℝ) (h : Line m f y) : Line m (fun i => c * f i) (c*y) := by
  obtain ⟨a,b,h,rfl⟩ := h
  exact ⟨c*a,c*b,fun i => by dsimp only; rw [h]; ring, by ring⟩

theorem Line.right (h : Line m f y) (c : ℝ) : Line m (fun i => f i * c) (y*c) := by
  simpa only [mul_comm c] using h.left c

def Reads (d : C α) (t : α → Option ℝ) (x : ℝ) := probe d t = some x

theorem reads (a b : ℕ) (hb : 0 < b) (d : ℕ → C α) (t : α → Option ℝ)
    (h : Line ((a : ℝ) / b) f y) (hd : ∀ i, Reads (d i) t (f i)) :
    Reads (draw (rate a b) d) t y := by
  obtain ⟨c,r,h,rfl⟩ := h
  let q : ℝ := rate a b
  have ok : 0 ≤ q ∧ q < 1 := by unfold q; exact_mod_cast valid a b hb
  have small : ‖q‖ < 1 := by rw [Real.norm_eq_abs, abs_of_nonneg ok.1]; exact ok.2
  have ne := (sub_pos.mpr ok.2).ne'
  have mean : q / (1-q) = (a:ℝ) / b := by
    have pos : 0 < (b:ℝ) := by exact_mod_cast hb
    simp only [q, rate, Rat.cast_div, Rat.cast_natCast, Nat.cast_add]
    field_simp
  have s := ((hasSum_geometric_of_norm_lt_one small).mul_left ((1-q)*c)).add
    ((hasSum_coe_mul_geometric_of_norm_lt_one small).mul_left ((1-q)*r))
  have he : HasSum (fun i : ℕ => (1-q)*q^i*(f i)) (c + (a:ℝ)/b*r) := by
    convert s using 1
    · funext i; rw [h]; ring
    · rw [← mean]; field_simp; ring
  unfold Reads at *
  rw [draw_probe]
  apply Summation.of_hasSum _ _ _ _ _ he.summable.norm he
  intro i
  rw [hd]
  rfl

theorem unit (a b : ℕ) (hb : 0 < b) (d : ℕ → C α)
    (hd : ∀ i, massValue (d i) = some 1) :
    massValue (draw (rate a b) d) = some 1 :=
  reads a b hb d (fun _ => some 1) (Line.fixed _ 1) hd

theorem normalized {d e : C α} (same : Same d e) (he : massValue e = some 1) :
    Normalized d e := by
  refine ⟨1, one_pos, (same (fun _ => some 1)).trans he, ?_⟩
  intro t
  change probe (scaleValue _ d) _ = probe e _
  rw [probe_scale, same]
  cases probe e _ <;> simp [Value.mul]

theorem expected {d e : C α} (same : Same d e) (he : massValue e = some 1)
    (t : α → Option ℝ) {v w : ℝ} (h : Reads e t v) (eq : v = w) :
    Value.mul (probe d t) (Value.inv (massValue d)) = some w := by
  have hd : massValue d = some 1 := (same (fun _ => some 1)).trans he
  rw [same, hd, show probe e t = some v from h, eq]
  simp [Value.mul, Value.inv]

end QSym.GeometricScope
