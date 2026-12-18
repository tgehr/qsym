import QSym.DistributionMaskedGraph
import QSym.AxiomCheck

/-! Moving a translation of a graph to its observation level. Both terms
of the sum may be partial, and the predicate still sees the source point. -/
noncomputable section
namespace QSym.Distribution.GraphFibre

private theorem maskedAtoms_translate (p : ℝ → Option Bool) (f : ℝ → ℝ) (b y : ℝ) :
    maskedAtoms p (fun x => f x + b) y = maskedAtoms p f (y - b) := by
  have same : maskedAtom p (fun x => f x + b) = maskedAtom p f := by
    funext x
    have h : (HasStrictDerivAt (fun t => f t + b) (deriv (fun t => f t + b) x) x ∧
        deriv (fun t => f t + b) x ≠ 0) ↔ (HasStrictDerivAt f (deriv f x) x ∧ deriv f x ≠ 0) := by
      rw [deriv_add_const, hasStrictDerivAt_add_const_iff]
    unfold maskedAtom
    by_cases hc : HasStrictDerivAt f (deriv f x) x ∧ deriv f x ≠ 0
    · simp only [if_pos (h.mpr hc), if_pos hc, deriv_add_const]
    · simp only [if_neg (mt h.mp hc), if_neg hc]
  by_cases hex : ∃ xs : List ℝ, xs.Sorted (· < ·) ∧ ∀ x, x ∈ xs ↔ f x + b = y
  · obtain ⟨xs, hs, h⟩ := hex
    rw [maskedAtoms_of_roots p hs h, maskedAtoms_of_roots p hs
      (show ∀ x, x ∈ xs ↔ f x = y - b from fun x => (h x).trans eq_sub_iff_add_eq.symm), same]
  · have he : ¬ ∃ xs : List ℝ, xs.Sorted (· < ·) ∧ ∀ x, x ∈ xs ↔ f x = y - b := by
      simpa only [eq_sub_iff_add_eq] using hex
    rw [maskedAtoms, dif_neg hex, maskedAtoms, dif_neg he]

def translated (f : ℝ → Option ℝ) (b : Option ℝ) (left : Bool) (x : ℝ) : Option ℝ :=
  if left then Value.add b (f x) else Value.add (f x) b

def shifted (y b : Option ℝ) := Value.add y (Value.mul (some ((-1 : ℤ) : ℝ)) b)

private theorem translated_value (f : ℝ → Option ℝ) (b : ℝ) (left : Bool) (x : ℝ) :
    translated f (some b) left x = (f x).map (· + b) := by
  cases left <;> cases h : f x <;> simp [translated, h, Value.add, add_comm]

open Classical in
private theorem translate_rule {α : Type} (F : (ℝ → ℝ) → ℝ → Option α)
    (hF : ∀ f b y, F (fun x => f x + b) y = F f (y-b))
    (f : ℝ → Option ℝ) (b y : Option ℝ) (left : Bool) :
    let observe := fun (g : ℝ → Option ℝ) (t : Option ℝ) => t.bind fun z =>
      if (∀ x, Value.Defined (g x)) ∧ Measurable (fun x => (g x).getD 0)
      then F (fun x => (g x).getD 0) z else none
    observe (translated f b left) y = observe f (shifted y b) := by
  dsimp only
  rcases y with _ | y
  · rfl
  rcases b with _ | b
  · have h : translated f none left = fun _ => none := by
      funext x
      cases left <;> cases h : f x <;> simp [translated, h, Value.add]
    simp [h, Value.Defined, shifted, Value.add, Value.mul]
  have hd : (∀ x, Value.Defined (translated f (some b) left x)) ↔ ∀ x, Value.Defined (f x) := by
    apply forall_congr'
    intro x
    rw [translated_value]
    cases f x <;> simp [Value.Defined]
  by_cases hf : ∀ x, Value.Defined (f x)
  · choose g hg using hf
    have hm : Measurable (fun x => g x + b) ↔ Measurable g :=
      ⟨fun h => by simpa using h.sub_const b, fun h => h.add_const b⟩
    simp only [Option.some_bind, Value.Defined, true_and, translated_value, hg, Option.map_some,
      Option.getD_some, shifted, Value.add, Value.mul, hm, hF]
    norm_num [sub_eq_add_neg, hm, hF]
  · simp [hd, hf, shifted, Value.add, Value.mul]

theorem masked_translate (p : Option (ℝ → Option Bool)) (f : ℝ → Option ℝ) (b y : Option ℝ) (left : Bool) :
    (maskedKernel p (some (translated f b left))).bind (fun k => y.bind k) =
      (maskedKernel p (some f)).bind (fun k => (shifted y b).bind k) := by
  rcases p with _ | p
  · rfl
  exact translate_rule (fun g z => (maskedAtoms p g z).map presentation)
    (fun g c z => by dsimp only; rw [maskedAtoms_translate]) f b y left

theorem atoms_translate (f : ℝ → Option ℝ) (b y : Option ℝ) (left : Bool) :
    atomsValue (some (translated f b left)) y = atomsValue (some f) (shifted y b) :=
  translate_rule fibre fibre_translate f b y left

theorem value_translate (f : ℝ → Option ℝ) (b y : Option ℝ) (left : Bool) :
    value (some (translated f b left)) y = value (some f) (shifted y b) := by
  rw [value, atoms_translate, value]

theorem marginal_translate (f : ℝ → Option ℝ) (b y : Option ℝ) (left : Bool) :
    marginal (some (translated f b left)) y = marginal (some f) (shifted y b) := by
  rw [marginal, atoms_translate, marginal]

#qsym_check_axioms masked_translate
#qsym_check_axioms value_translate
#qsym_check_axioms marginal_translate
end QSym.Distribution.GraphFibre
