import QSym.GeometricScope

/-! Arithmetic witnesses for geometric observations. Reducing a rational
mean to its printed fraction needs only a check on natural numbers. -/
noncomputable section
namespace QSym.GeometricScope
open Distribution Distribution.Atomic GeometricBind

variable {a b c d : ℕ} {r s : ℝ} {α : Type}

theorem castSum (h : (a:ℝ) = r) (k : (b:ℝ) = s) : ((a+b:ℕ) : ℝ) = r+s := by
  rw [Nat.cast_add, h, k]

theorem castProduct (h : (a:ℝ) = r) (k : (b:ℝ) = s) : ((a*b:ℕ) : ℝ) = r*s := by
  rw [Nat.cast_mul, h, k]

def ratio (a b : ℕ) : ℝ := a / (b:ℝ)

def Fraction (r : ℝ) (a b : ℕ) : Prop := 0 < b ∧ r = ratio a b

theorem Fraction.rat (a b : ℕ) (hb : 0 < b) : Fraction (ratio a b) a b := ⟨hb,rfl⟩
theorem Fraction.nat (a : ℕ) : Fraction (a:ℝ) a 1 := ⟨one_pos, by simp [ratio]⟩
theorem Fraction.add (h : Fraction r a b) (k : Fraction s c d) :
    Fraction (r+s) (a*d+b*c) (b*d) := by
  have hb : (0:ℝ) < b := by exact_mod_cast h.1
  have hd : (0:ℝ) < d := by exact_mod_cast k.1
  refine ⟨Nat.mul_pos h.1 k.1, ?_⟩
  rw [h.2,k.2]
  simp only [ratio, Nat.cast_mul, Nat.cast_add]
  field_simp
  exact mul_comm _ _
theorem Fraction.mul (h : Fraction r a b) (k : Fraction s c d) :
    Fraction (r*s) (a*c) (b*d) := by
  refine ⟨Nat.mul_pos h.1 k.1, ?_⟩
  rw [h.2,k.2]
  simp [ratio,div_mul_div_comm]
theorem Fraction.showAs (h : Fraction r a b) (c d : ℕ) (hd : 0 < d)
    (same : a*d = c*b) : r = ratio c d := by
  have hb : (0:ℝ) < b := by exact_mod_cast h.1
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  rw [h.2]
  exact (div_eq_div_iff hb.ne' hd'.ne').mpr (by exact_mod_cast same)

theorem plusLeft (d : ℕ) : Drift (fun x => d+x) d := fun _ => Nat.add_comm _ _
theorem plusRight (d : ℕ) : Drift (fun x => x+d) d := fun _ => rfl

theorem atPoint (x : α) (t : α → Option ℝ) {v w : ℝ}
    (h : t x = some v) (hw : v = w) : Reads (some (.dirac x)) t w := h.trans (congrArg some hw)

theorem castInt (a : ℕ) : (((a:ℤ):ℝ)) = (a:ℝ) := by simp
theorem castRat (a : ℕ) : (((a:ℚ):ℝ)) = (a:ℝ) := by simp

/-- Exact probability of encountering a fault in a total program lifted
to successful markers. The indicator is identically zero. -/
theorem noFault (d : C α) (e : C α) (same : Same d e)
    (zero : Reads e (fun _ => some 0) 0) :
    massValue (weightValue (some fun m : D α =>
      Value.mask (Value.not (Value.nonzero (massValue (some m)))) (some ((1:ℤ):ℝ)))
        (bindValue d (some fun x => some (.dirac (.dirac x))))) = some 0 := by
  rw [mass_weight_test]
  let t := fun m : D α => Value.mask (Value.not (Value.nonzero (massValue (some m)))) (some ((1:ℤ):ℝ))
  change probe (bindValue d (some fun x => some (.dirac (.dirac x)))) t = _
  rw [probe_bind, same]
  have ht : (fun x : α => probe (some (.dirac (.dirac x))) t) = (fun _ => some 0) := by
    funext x
    change t (.dirac x) = _
    simp [t, Value.mask, Value.not, Value.nonzero, massValue, integrate]
  rw [ht]
  exact zero

theorem successful {d e : C α} (h : Same d e) :
    Same (bindValue (bindValue d (some fun x => some (.dirac (.dirac x)))) (some some)) e := by
  intro t
  rw [probe_bind, probe_bind]
  exact h t

theorem parallel {α β : Type} {x y : α} {z w : β} (h : x = y) (k : z = w) :
    (x,z) = (y,w) := Prod.ext h k

def cons {n : ℕ} (x : α) (xs : Fin n → α) : Fin (n+1) → α := Fin.cases x xs
def nil (α : Type) : Fin 0 → α := Fin.elim0
theorem consEq {n : ℕ} {x y : α} {xs ys : Fin n → α} (a : x = y) (b : xs = ys) :
    cons x xs = cons y ys := congrArg₂ cons a b

end QSym.GeometricScope
