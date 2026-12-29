import QSym.GaussianConvolution

/-! Weighted, finitely supported translations. Combining a table with
another uses only the support already collected. Equality below is for
real-valued tests. In particular we never discard an undefined branch
by merging its coefficient with one from another branch. -/
noncomputable section
namespace QSym.Distribution.Shift
abbrev Entry := ℚ × ℚ
abbrev Table := List Entry

def eval (f : ℝ → ℝ) : Table → ℝ
  | [] => 0
  | (p,x) :: t => p * f x + eval f t

def push (a : Entry) : Table → Table
  | [] => [a]
  | (p,x) :: t => if a.2 = x then (p+a.1,x) :: t else if a.2 < x then a :: (p,x) :: t else (p,x) :: push a t

def place (a : Entry) : Table → Table → Table
  | [], r => r
  | (p,x) :: t, r => push (a.1*p,a.2+x) (place a t r)

def combine : Table → Table → Table
  | [], _ => []
  | a :: t, q => place a q (combine t q)

theorem push_eval (a : Entry) (t : Table) (f : ℝ → ℝ) :
    eval f (push a t) = a.1 * f a.2 + eval f t := by
  induction t with
  | nil => simp [push, eval]
  | cons b t ih =>
    rcases b with ⟨p,x⟩
    rw [push]
    split
    · rename_i h
      simp only [eval, h, Rat.cast_add]
      ring
    · split
      · rcases a with ⟨w,y⟩; rfl
      · rw [eval, ih, eval]
        ring

theorem place_eval (a : Entry) (t r : Table) (f : ℝ → ℝ) :
    eval f (place a t r) = a.1 * eval (fun y => f (a.2+y)) t + eval f r := by
  induction t with
  | nil => simp [place, eval]
  | cons b t ih =>
    rcases b with ⟨p,x⟩
    rw [place, push_eval, ih, eval]
    simp only [Rat.cast_mul, Rat.cast_add]
    ring

theorem combine_eval (s t : Table) (f : ℝ → ℝ) :
    eval f (combine s t) = eval (fun x => eval (fun y => f (x+y)) t) s := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    rcases a with ⟨p,x⟩
    rw [combine, place_eval, ih, eval]

theorem eval_append (p q : Table) (g : ℝ → ℝ) :
    eval g (p ++ q) = eval g p + eval g q := by
  induction p with
  | nil => simp [eval]
  | cons a p ih =>
    rcases a with ⟨w,x⟩
    simp only [List.cons_append, eval, ih, add_assoc]

def scale (k : ℚ) (s : Table) : Table := s.map fun a => (k*a.1,a.2)

theorem eval_scale (k : ℚ) (p : Table) (g : ℝ → ℝ) :
    eval g (scale k p) = k * eval g p := by
  induction p with
  | nil => simp [scale, eval]
  | cons a p ih =>
    rcases a with ⟨w,x⟩
    change eval g ((k*w,x) :: scale k p) = _
    rw [eval, ih, eval, Rat.cast_mul]
    ring

def mass : Table → ℚ
  | [] => 0
  | (w,_) :: p => w + mass p

def moment : Table → ℚ
  | [] => 0
  | (w,x) :: p => w*x + moment p

theorem eval_const (p : Table) : eval (fun _ => 1) p = mass p := by
  induction p with
  | nil => simp [eval,mass]
  | cons a p ih =>
    rcases a with ⟨w,x⟩
    simp [eval,mass,ih]

theorem eval_id (p : Table) (c : ℝ) :
    eval (fun x => c+x) p = mass p * c + moment p := by
  induction p with
  | nil => simp [eval,mass,moment]
  | cons a p ih =>
    rcases a with ⟨w,x⟩
    simp only [eval, mass, moment, ih, Rat.cast_add, Rat.cast_mul]
    ring

#qsym_check_axioms combine_eval
end QSym.Distribution.Shift
