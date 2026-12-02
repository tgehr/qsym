import QSym.IntegerCountdown

/-! Recursions on ℤ that count down to a threshold c by steps of up to K,
K ≥ 2: their base row up to c, and above it the recursion on ℕ with the same
rows read at s+m, s = c-K+1, whose first K values are base rows and whose
step reads the K values before. -/
namespace QSym.IntegerOrder
open QSym

variable {β : Type}

/-- From the start s on, the recursion on ℤ is the recursion on ℕ: the first
K values read the base row on both sides, and each later one reads the K
values before it. -/
theorem shift (p : Recursion.Program ℤ β β) (q : Recursion.Program ℕ β β) (s : ℤ) (K : ℕ)
    (h0 : ∀ (g : ℤ → Option β) (g' : ℕ → Option β) (j : ℕ), j < K → p.eval g (s + (j : ℤ)) = q.eval g' j)
    (hs : ∀ (g : ℤ → Option β) (g' : ℕ → Option β) (m : ℕ), (∀ j, j < m + K → g (s + (j : ℤ)) = g' j) →
      p.eval g (s + ((m + K : ℕ) : ℤ)) = q.eval g' (m + K)) (m : ℕ) :
    FixedPoint.value p.functional (s + (m : ℤ)) = FixedPoint.value q.functional m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rw [← p.unfold, ← q.unfold]
    by_cases h : m < K
    · exact h0 _ _ m h
    · obtain ⟨m', rfl⟩ : ∃ m', m = m' + K := ⟨m - K, by omega⟩
      exact hs _ _ m' (fun j hj => ih j hj)

/-- The recursion on ℤ is the base row up to s+K-1, and the recursion on ℕ
above it. -/
theorem solve (p : Recursion.Program ℤ β β) (q : Recursion.Program ℕ β β) (s : ℤ) (K : ℕ) (k : ℤ → Option β)
    (h0 : ∀ (g : ℤ → Option β) (g' : ℕ → Option β) (j : ℕ), j < K → p.eval g (s + (j : ℤ)) = q.eval g' j)
    (hs : ∀ (g : ℤ → Option β) (g' : ℕ → Option β) (m : ℕ), (∀ j, j < m + K → g (s + (j : ℤ)) = g' j) →
      p.eval g (s + ((m + K : ℕ) : ℤ)) = q.eval g' (m + K))
    (low : ∀ (g : ℤ → Option β) (x : ℤ), x < s + (K : ℤ) → p.eval g x = k x)
    (high : ∀ m : ℕ, k (s + ((m + K : ℕ) : ℤ)) = FixedPoint.value q.functional (m + K)) :
    FixedPoint.value p.functional = k := by
  funext x
  by_cases h : x < s + (K : ℤ)
  · rw [← p.unfold x]; exact low _ x h
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, x = s + ((m + K : ℕ) : ℤ) := ⟨(x - s - K).toNat, by omega⟩
    rw [shift p q s K h0 hs (m + K), high]

/-- A call at n-d from s+(m+K), d ≤ K: the recursion on ℕ at m+K-d. -/
theorem previous (s : ℤ) (m K d : ℕ) (hd : d ≤ K) {u : Option ℤ} (hu : u = some (-(d : ℤ))) :
    Functions.addZ.apply (some (s + ((m + K : ℕ) : ℤ))) u = some (s + ((m + K - d : ℕ) : ℤ)) := by
  subst hu
  simp only [Function2.apply, Functions.addZ, Option.some_bind, if_pos trivial]
  congr 1; omega

theorem previous_rev (s : ℤ) (m K d : ℕ) (hd : d ≤ K) {u : Option ℤ} (hu : u = some (-(d : ℤ))) :
    Functions.addZ.apply u (some (s + ((m + K : ℕ) : ℤ))) = some (s + ((m + K - d : ℕ) : ℤ)) := by
  subst hu
  simp only [Function2.apply, Functions.addZ, Option.some_bind, if_pos trivial]
  congr 1; omega

theorem pred (m K d : ℕ) (hd : d ≤ K) {u : Option ℕ} (hu : u = some d) :
    Functions.subN.apply (some (m + K)) u = some (m + K - d) := by
  subst hu
  simp [Function2.apply, Functions.subN]; omega

/-- The recursion at n-d, d ≥ 1, reads the values before m+K. -/
theorem below (m K d : ℕ) (hd : 1 ≤ d) (hK : d ≤ K) : m + K - d < m + K := by omega

/-- The amount n-d as the parser writes it. -/
theorem minus (d : ℕ) : Functions.mulZ.apply (some (-1)) (some (d : ℤ)) = some (-(d : ℤ)) := by
  simp [Function2.apply, Functions.mulZ]

/-! The threshold tests read at s+j against the test j<K of the recursion
on ℕ, with the threshold c = s+K-1, for every j. -/

section
variable {k : Option ℤ} {kK : Option ℕ} {s c : ℤ} {K : ℕ}

theorem le_base (hk : k = some c) (hK : kK = some K) (hc : c + 1 = s + (K : ℤ)) (j : ℕ) :
    Functions.leZ.apply (some (s + (j : ℤ))) k = Functions.ltN.apply (some j) kK := by
  subst hk hK; simp [Function2.apply, Functions.leZ, Functions.ltN]; omega
theorem lt_base (hk : k = some (c + 1)) (hK : kK = some K) (hc : c + 1 = s + (K : ℤ)) (j : ℕ) :
    Functions.ltZ.apply (some (s + (j : ℤ))) k = Functions.ltN.apply (some j) kK := by
  subst hk hK; simp [Function2.apply, Functions.ltZ, Functions.ltN]; omega
theorem ge_base (hk : k = some (c + 1)) (hK : kK = some K) (hc : c + 1 = s + (K : ℤ)) (j : ℕ) :
    Value.not (Functions.leZ.apply k (some (s + (j : ℤ)))) = Functions.ltN.apply (some j) kK := by
  subst hk hK; simp [Function2.apply, Functions.leZ, Functions.ltN, Value.not]
  by_cases h : j < K
  · have : ¬ (c + 1 ≤ s + (j : ℤ)) := by omega
    simp [h, this]
  · have : c + 1 ≤ s + (j : ℤ) := by omega
    simp [h, this]
theorem gt_base (hk : k = some c) (hK : kK = some K) (hc : c + 1 = s + (K : ℤ)) (j : ℕ) :
    Value.not (Functions.ltZ.apply k (some (s + (j : ℤ)))) = Functions.ltN.apply (some j) kK := by
  subst hk hK; simp [Function2.apply, Functions.ltZ, Functions.ltN, Value.not]
  by_cases h : j < K
  · have : ¬ (c < s + (j : ℤ)) := by omega
    simp [h, this]
  · have : c < s + (j : ℤ) := by omega
    simp [h, this]
theorem le_step (hk : k = some c) (hK : kK = some K) (hc : c + 1 = s + (K : ℤ)) (j : ℕ) :
    Value.not (Functions.leZ.apply (some (s + (j : ℤ))) k) = Value.not (Functions.ltN.apply (some j) kK) := by
  rw [le_base hk hK hc j]
theorem lt_step (hk : k = some (c + 1)) (hK : kK = some K) (hc : c + 1 = s + (K : ℤ)) (j : ℕ) :
    Value.not (Functions.ltZ.apply (some (s + (j : ℤ))) k) = Value.not (Functions.ltN.apply (some j) kK) := by
  rw [lt_base hk hK hc j]
theorem ge_step (hk : k = some (c + 1)) (hK : kK = some K) (hc : c + 1 = s + (K : ℤ)) (j : ℕ) :
    Functions.leZ.apply k (some (s + (j : ℤ))) = Value.not (Functions.ltN.apply (some j) kK) := by
  rw [← ge_base hk hK hc j]
  subst hk; simp [Function2.apply, Functions.leZ, Value.not]
theorem gt_step (hk : k = some c) (hK : kK = some K) (hc : c + 1 = s + (K : ℤ)) (j : ℕ) :
    Functions.ltZ.apply k (some (s + (j : ℤ))) = Value.not (Functions.ltN.apply (some j) kK) := by
  rw [← gt_base hk hK hc j]
  subst hk; simp [Function2.apply, Functions.ltZ, Value.not]

/-- Up to s+K-1 the step row is off: the test of the base row holds there,
and fails above. -/
theorem le_low (hk : k = some c) (hc : c + 1 = s + (K : ℤ)) {x : ℤ} (hx : x < s + (K : ℤ)) :
    Value.not (Functions.leZ.apply (some x) k) = some false := by
  subst hk; simp [Function2.apply, Functions.leZ, Value.not]; omega
theorem lt_low (hk : k = some (c + 1)) (hc : c + 1 = s + (K : ℤ)) {x : ℤ} (hx : x < s + (K : ℤ)) :
    Value.not (Functions.ltZ.apply (some x) k) = some false := by
  subst hk; simp [Function2.apply, Functions.ltZ, Value.not]; omega
theorem ge_low (hk : k = some (c + 1)) (hc : c + 1 = s + (K : ℤ)) {x : ℤ} (hx : x < s + (K : ℤ)) :
    Functions.leZ.apply k (some x) = some false := by
  subst hk; simp [Function2.apply, Functions.leZ]; omega
theorem gt_low (hk : k = some c) (hc : c + 1 = s + (K : ℤ)) {x : ℤ} (hx : x < s + (K : ℤ)) :
    Functions.ltZ.apply k (some x) = some false := by
  subst hk; simp [Function2.apply, Functions.ltZ]; omega
/-- From s+K on, the test of the base row fails and that of the step row
holds. -/
theorem le_high (hk : k = some c) (hc : c + 1 = s + (K : ℤ)) {x : ℤ} (hx : s + (K : ℤ) ≤ x) :
    Functions.leZ.apply (some x) k = some false := by
  subst hk; simp [Function2.apply, Functions.leZ]; omega
theorem le_high_not (hk : k = some c) (hc : c + 1 = s + (K : ℤ)) {x : ℤ} (hx : s + (K : ℤ) ≤ x) :
    Value.not (Functions.leZ.apply (some x) k) = some true := by
  rw [le_high hk hc hx]; rfl
theorem lt_high (hk : k = some (c + 1)) (hc : c + 1 = s + (K : ℤ)) {x : ℤ} (hx : s + (K : ℤ) ≤ x) :
    Functions.ltZ.apply (some x) k = some false := by
  subst hk; simp [Function2.apply, Functions.ltZ]; omega
theorem lt_high_not (hk : k = some (c + 1)) (hc : c + 1 = s + (K : ℤ)) {x : ℤ} (hx : s + (K : ℤ) ≤ x) :
    Value.not (Functions.ltZ.apply (some x) k) = some true := by
  rw [lt_high hk hc hx]; rfl
theorem ge_high (hk : k = some (c + 1)) (hc : c + 1 = s + (K : ℤ)) {x : ℤ} (hx : s + (K : ℤ) ≤ x) :
    Functions.leZ.apply k (some x) = some true := by
  subst hk; simp [Function2.apply, Functions.leZ]; omega
theorem ge_high_not (hk : k = some (c + 1)) (hc : c + 1 = s + (K : ℤ)) {x : ℤ} (hx : s + (K : ℤ) ≤ x) :
    Value.not (Functions.leZ.apply k (some x)) = some false := by
  rw [ge_high hk hc hx]; rfl
theorem gt_high (hk : k = some c) (hc : c + 1 = s + (K : ℤ)) {x : ℤ} (hx : s + (K : ℤ) ≤ x) :
    Functions.ltZ.apply k (some x) = some true := by
  subst hk; simp [Function2.apply, Functions.ltZ]; omega
theorem gt_high_not (hk : k = some c) (hc : c + 1 = s + (K : ℤ)) {x : ℤ} (hx : s + (K : ℤ) ≤ x) :
    Value.not (Functions.ltZ.apply k (some x)) = some false := by
  rw [gt_high hk hc hx]; rfl
end

theorem high_le (s : ℤ) (m K : ℕ) : s + (K : ℤ) ≤ s + ((m + K : ℕ) : ℤ) := by omega

/-- Up to s+K-1 the base row is read. -/
theorem base_lt (s : ℤ) (j K : ℕ) (hj : j < K) : s + (j : ℤ) < s + (K : ℤ) := by omega

/-- The index of the recursion on ℕ above s+K-1. -/
theorem offset (s : ℤ) (m K : ℕ) {k : Option ℤ} (hk : k = some (-s)) :
    Functions.floorN.apply (Functions.castQR.apply (Functions.castZQ.apply
      (Functions.addZ.apply (some (s + ((m + K : ℕ) : ℤ))) k))) = some (m + K) := by
  subst hk
  have h : s + ((m + K : ℕ) : ℤ) + -s = ((m + K : ℕ) : ℤ) := by omega
  simp only [Function1.apply, Function2.apply, Functions.addZ, Functions.castZQ, Functions.castQR,
    Functions.floorN, Option.some_bind, if_pos trivial, h]
  rw [Int.cast_natCast, Rat.cast_natCast, Nat.floor_natCast]

#qsym_check_axioms shift
#qsym_check_axioms solve
#qsym_check_axioms previous
#qsym_check_axioms previous_rev
#qsym_check_axioms pred
#qsym_check_axioms below
#qsym_check_axioms minus
#qsym_check_axioms le_base
#qsym_check_axioms lt_base
#qsym_check_axioms ge_base
#qsym_check_axioms gt_base
#qsym_check_axioms le_step
#qsym_check_axioms lt_step
#qsym_check_axioms ge_step
#qsym_check_axioms gt_step
#qsym_check_axioms le_low
#qsym_check_axioms lt_low
#qsym_check_axioms ge_low
#qsym_check_axioms gt_low
#qsym_check_axioms le_high
#qsym_check_axioms le_high_not
#qsym_check_axioms lt_high
#qsym_check_axioms lt_high_not
#qsym_check_axioms ge_high
#qsym_check_axioms ge_high_not
#qsym_check_axioms gt_high
#qsym_check_axioms gt_high_not
#qsym_check_axioms high_le
#qsym_check_axioms base_lt
#qsym_check_axioms offset

end QSym.IntegerOrder
