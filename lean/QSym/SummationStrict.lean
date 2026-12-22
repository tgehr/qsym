import QSym.SummationLinearity
import QSym.Binding

/-! Series whose terms are present at every index or at none.

A series of a scalar of the index times a sum of terms, each a scalar of the
index times a factor that does not read the index, is the sum of the factors
times the series of the scalars where each of those is known to converge
absolutely: each term of the sum is then missing at every index, as its factor
is, or present at every index with an absolutely convergent series. So are the
rows of the moments of a recursion with closed draws, which read the moments of
its calls as such factors. A guard that does not read the index comes out of
the series. -/

namespace QSym.SummationStrict
open Summation

theorem value_all_none {ι : Type} [Nonempty ι] {f : ι → Option ℝ} (h : ∀ k, f k = none) :
    value norm (some f) = none := by
  classical
  simp only [value, Option.some_bind]
  split
  · rename_i hh
    obtain ⟨k⟩ := ‹Nonempty ι›
    have := hh.1 k
    rw [h k] at this
    exact absurd this (by simp)
  · rfl

/-- The terms of a series that is defined are defined. -/
theorem value_defined_terms {ι : Type} {F : ι → Option ℝ}
    (h : Value.Defined (value norm (some F))) : ∀ i, Value.Defined (F i) := by
  classical
  obtain ⟨v, hv⟩ := h
  simp only [value, Option.some_bind] at hv
  split at hv
  · rename_i hh
    intro i
    exact Option.isSome_iff_exists.mp (hh.1 i)
  · exact absurd hv (by simp)

/-- Series of terms that agree wherever the second ones are defined agree, or
the second series is missing. -/
theorem value_either {ι : Type} (F F' : ι → Option ℝ) (h : ∀ i, F i = F' i ∨ F' i = none) :
    value norm (some F) = value norm (some F') ∨ value norm (some F') = none := by
  classical
  by_cases hd : ∀ i, (F' i).isSome
  · left
    have he : F = F' := funext fun i => by
      rcases h i with e | e
      · exact e
      · have := hd i
        rw [e] at this
        exact absurd this (by simp)
    rw [he]
  · right
    simp only [value, Option.some_bind]
    split
    · rename_i hh
      exact absurd hh.1 hd
    · rfl

/-- A scaled series, where the series is defined. -/
theorem value_scale_defined {ι : Type} (s : ℝ) (F : ι → Option ℝ)
    (hF : Value.Defined (value norm (some F))) :
    value norm (some fun i => Value.mul (some s) (F i)) = Value.mul (some s) (value norm (some F)) := by
  classical
  obtain ⟨v, hv⟩ := hF
  have hv' := hv
  simp only [value, Option.some_bind] at hv'
  split at hv'
  · rename_i hh
    obtain ⟨hd, hn, hs⟩ := hh
    have hget : ∀ i, (Value.mul (some s) (F i)).getD 0 = s * (F i).getD 0 := fun i => by
      obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp (hd i)
      simp [ha, Value.mul]
    have hcond : (∀ i, (Value.mul (some s) (F i)).isSome) ∧
        Summable (fun i => ‖(Value.mul (some s) (F i)).getD 0‖) ∧
        Summable (fun i => (Value.mul (some s) (F i)).getD 0) := by
      refine ⟨fun i => ?_, ?_, ?_⟩
      · obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp (hd i)
        simp [ha, Value.mul]
      · simp only [hget, norm_mul]
        exact hn.mul_left ‖s‖
      · simp only [hget]
        exact hs.mul_left s
    rw [hv, ← Option.some.inj hv']
    simp only [value, Option.some_bind]
    rw [if_pos hcond]
    simp only [hget, tsum_mul_left]
    rfl
  · exact absurd hv' (by simp)

/-- A sum of two series, where both are defined. -/
theorem value_add_defined {ι : Type} (F G : ι → Option ℝ)
    (hF : Value.Defined (value norm (some F))) (hG : Value.Defined (value norm (some G))) :
    value norm (some fun i => Value.add (F i) (G i)) =
      Value.add (value norm (some F)) (value norm (some G)) := by
  classical
  obtain ⟨v, hv⟩ := hF
  obtain ⟨u, hu⟩ := hG
  have hv' := hv
  have hu' := hu
  simp only [value, Option.some_bind] at hv' hu'
  split at hv'
  · split at hu'
    · rename_i hhF hhG
      obtain ⟨hdF, hnF, hsF⟩ := hhF
      obtain ⟨hdG, hnG, hsG⟩ := hhG
      have hget : ∀ i, (Value.add (F i) (G i)).getD 0 = (F i).getD 0 + (G i).getD 0 := fun i => by
        obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp (hdF i)
        obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (hdG i)
        simp [ha, hb, Value.add]
      have hcond : (∀ i, (Value.add (F i) (G i)).isSome) ∧
          Summable (fun i => ‖(Value.add (F i) (G i)).getD 0‖) ∧
          Summable (fun i => (Value.add (F i) (G i)).getD 0) := by
        refine ⟨fun i => ?_, ?_, ?_⟩
        · obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp (hdF i)
          obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (hdG i)
          simp [ha, hb, Value.add]
        · simp only [hget]
          exact Summable.of_nonneg_of_le (fun i => norm_nonneg _) (fun i => norm_add_le _ _) (hnF.add hnG)
        · simp only [hget]
          exact hsF.add hsG
      rw [hv, hu, ← Option.some.inj hv', ← Option.some.inj hu']
      simp only [value, Option.some_bind]
      rw [if_pos hcond]
      simp only [hget, hsF.tsum_add hsG]
      rfl
    · exact absurd hu' (by simp)
  · exact absurd hv' (by simp)

/-! ## Terms present at every index or at none -/

/-- The terms of a series are all missing, or the series is defined. -/
def AllOrNone (f : ℕ → Option ℝ) : Prop := (∀ k, f k = none) ∨ (value norm (some f)).isSome

/-- `S` is linear against `C`: the series of `C·S` is `v`, and its terms are
present at every index or at none. -/
def Linear (C S : ℕ → Option ℝ) (v : Option ℝ) : Prop :=
  value norm (some fun k => Value.mul (C k) (S k)) = v ∧ AllOrNone (fun k => Value.mul (C k) (S k))

/-- A factor that does not read the index times a series known to converge
absolutely. -/
theorem scaled (a : Option ℝ) (F : ℕ → Option ℝ) (hk : (value norm (some F)).isSome) :
    value norm (some fun k => Value.mul a (F k)) = Value.mul a (value norm (some F)) ∧
      AllOrNone (fun k => Value.mul a (F k)) := by
  cases a with
  | none =>
    have h : ∀ k, Value.mul none (F k) = none := fun k => rfl
    exact ⟨value_all_none h, .inl h⟩
  | some c =>
    have hd : Value.Defined (value norm (some F)) := Option.isSome_iff_exists.mp hk
    have e := value_scale_defined c F hd
    refine ⟨e, .inr ?_⟩
    rw [e]
    obtain ⟨v, hv⟩ := hd
    rw [hv]
    rfl

theorem mul_left_comm' (x y z : Option ℝ) : Value.mul x (Value.mul y z) = Value.mul y (Value.mul x z) := by
  cases x <;> cases y <;> cases z <;> simp [Value.mul, mul_left_comm]

theorem mul_comm' (x y : Option ℝ) : Value.mul x y = Value.mul y x := by
  cases x <;> cases y <;> simp [Value.mul, mul_comm]

theorem mul_add' (x y z : Option ℝ) :
    Value.mul x (Value.add y z) = Value.add (Value.mul x y) (Value.mul x z) := by
  cases x <;> cases y <;> cases z <;> simp [Value.mul, Value.add, mul_add]

/-- A scalar of the index whose series against `C` is known to converge. -/
theorem Linear.plain (C p : ℕ → Option ℝ) (hk : (value norm (some fun k => Value.mul (C k) (p k))).isSome) :
    Linear C p (value norm (some fun k => Value.mul (C k) (p k))) := ⟨rfl, .inr hk⟩

/-- A factor that does not read the index times a scalar of the index. -/
theorem Linear.left (C p : ℕ → Option ℝ) (a : Option ℝ)
    (hk : (value norm (some fun k => Value.mul (C k) (p k))).isSome) :
    Linear C (fun k => Value.mul a (p k)) (Value.mul a (value norm (some fun k => Value.mul (C k) (p k)))) := by
  have e : (fun k => Value.mul (C k) (Value.mul a (p k))) = fun k => Value.mul a (Value.mul (C k) (p k)) :=
    funext fun k => mul_left_comm' _ _ _
  show value norm (some fun k => Value.mul (C k) (Value.mul a (p k))) = _ ∧
    AllOrNone fun k => Value.mul (C k) (Value.mul a (p k))
  rw [e]
  exact scaled a _ hk

/-- A scalar of the index times a factor that does not read the index. -/
theorem Linear.right (C p : ℕ → Option ℝ) (a : Option ℝ)
    (hk : (value norm (some fun k => Value.mul (C k) (p k))).isSome) :
    Linear C (fun k => Value.mul (p k) a) (Value.mul (value norm (some fun k => Value.mul (C k) (p k))) a) := by
  have e : (fun k => Value.mul (C k) (Value.mul (p k) a)) = fun k => Value.mul a (Value.mul (C k) (p k)) :=
    funext fun k => by rw [mul_comm' (p k) a, mul_left_comm']
  obtain ⟨h1, h2⟩ := scaled a _ hk
  show value norm (some fun k => Value.mul (C k) (Value.mul (p k) a)) = _ ∧
    AllOrNone fun k => Value.mul (C k) (Value.mul (p k) a)
  rw [e, mul_comm' _ a]
  exact ⟨h1, h2⟩

/-- A factor that does not read the index, against a series known to converge. -/
theorem Linear.const (C : ℕ → Option ℝ) (a : Option ℝ) (hk : (value norm (some C)).isSome) :
    Linear C (fun _ => a) (Value.mul a (value norm (some C))) := by
  have e : (fun k => Value.mul (C k) a) = fun k => Value.mul a (C k) := funext fun k => mul_comm' _ _
  show value norm (some fun k => Value.mul (C k) a) = _ ∧ AllOrNone fun k => Value.mul (C k) a
  rw [e]
  exact scaled a C hk

/-- A sum of two parts linear against `C`. -/
theorem Linear.add {C L R : ℕ → Option ℝ} {vl vr : Option ℝ} (hl : Linear C L vl) (hr : Linear C R vr) :
    Linear C (fun k => Value.add (L k) (R k)) (Value.add vl vr) := by
  obtain ⟨el, al⟩ := hl
  obtain ⟨er, ar⟩ := hr
  have e : (fun k => Value.mul (C k) (Value.add (L k) (R k))) =
      fun k => Value.add (Value.mul (C k) (L k)) (Value.mul (C k) (R k)) := funext fun k => mul_add' _ _ _
  show value norm (some fun k => Value.mul (C k) (Value.add (L k) (R k))) = Value.add vl vr ∧
    AllOrNone fun k => Value.mul (C k) (Value.add (L k) (R k))
  rw [e]
  rcases al with hn | hs
  · have h : ∀ k, Value.add (Value.mul (C k) (L k)) (Value.mul (C k) (R k)) = none := fun k => by
      rw [show Value.mul (C k) (L k) = none from hn k]
      rfl
    refine ⟨?_, .inl h⟩
    rw [value_all_none h, ← el, value_all_none hn]
    rfl
  · rcases ar with hn' | hs'
    · have h : ∀ k, Value.add (Value.mul (C k) (L k)) (Value.mul (C k) (R k)) = none := fun k => by
        rw [show Value.mul (C k) (R k) = none from hn' k]
        cases Value.mul (C k) (L k) <;> rfl
      refine ⟨?_, .inl h⟩
      rw [value_all_none h, ← er, value_all_none hn']
      cases vl <;> rfl
    · have ha := SummationLinearity.add_known Value.add (fun a b => by cases a <;> cases b <;> rfl)
        (fun k => Value.mul (C k) (L k)) (fun k => Value.mul (C k) (R k)) hs
      refine ⟨?_, .inr ?_⟩
      · rw [ha, el, er]
      · rw [ha]
        obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hs
        obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp hs'
        rw [hx, hy]
        rfl

/-- A factor beside a product of a scalar and rows, taken into the scalar. -/
theorem regroup (outerFirst first : Bool) (o c t : Option ℝ) :
    (if outerFirst then Value.mul o (if first then Value.mul c t else Value.mul t c)
      else Value.mul (if first then Value.mul c t else Value.mul t c) o) = Value.mul (Value.mul o c) t := by
  cases outerFirst <;> cases first <;> cases o <;> cases c <;> cases t <;> simp [Value.mul] <;> ring

/-- The series of a scalar of the index times a sum linear against it. -/
theorem plain_rows (left : Bool) (C S : ℕ → Option ℝ) (v : Option ℝ) (h : Linear C S v) :
    value norm (some fun k => if left then Value.mul (C k) (S k) else Value.mul (S k) (C k)) = v := by
  have e : (fun k => if left then Value.mul (C k) (S k) else Value.mul (S k) (C k)) =
      fun k => Value.mul (C k) (S k) := funext fun k => by
    cases left
    · exact mul_comm' _ _
    · rfl
  rw [e]
  exact h.1

/-- The series of a scalar of the index times a sum linear against it inside a
guard that does not read the index: the guard of the sum of the parts. -/
theorem guarded (left : Bool) (G : Option Bool) (C S : ℕ → Option ℝ) (v : Option ℝ) (h : Linear C S v) :
    value norm (some fun k => if left then Value.mul (C k) (Binding.guardValue G (S k))
      else Value.mul (Binding.guardValue G (S k)) (C k)) = Binding.guardValue G v := by
  have e : (fun k => if left then Value.mul (C k) (Binding.guardValue G (S k))
      else Value.mul (Binding.guardValue G (S k)) (C k)) =
      fun k => Value.mul (C k) (Binding.guardValue G (S k)) := funext fun k => by
    cases left
    · exact mul_comm' _ _
    · rfl
  rw [e]
  rcases G with _ | b
  · have hn : ∀ k, Value.mul (C k) (Binding.guardValue none (S k)) = none := fun k => by
      simp [Binding.guardValue, Value.mul]
    rw [value_all_none hn]
    simp [Binding.guardValue]
  · cases b with
    | false =>
      have hn : ∀ k, Value.mul (C k) (Binding.guardValue (some false) (S k)) = none := fun k => by
        simp [Binding.guardValue, Value.mul]
      rw [value_all_none hn]
      simp [Binding.guardValue]
    | true =>
      have hg : ∀ x : Option ℝ, Binding.guardValue (some true) x = x := fun x => by simp [Binding.guardValue]
      simp only [hg]
      exact h.1

end QSym.SummationStrict
