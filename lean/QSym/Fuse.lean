import QSym.BatchPath

/-! Recoding the finite choices in one loop visit. Equalities hold for
partial probes, so ignoring a bit cannot conceal an undefined branch. -/
noncomputable section
namespace QSym.Fuse
open Distribution GeometricBind GeometricScope Batch

def Codes (ps qs : List ℚ) (code : Bits ps → Bits qs) : Prop :=
  ∀ t : Bits qs → Option ℝ, eval ps (fun bs => t (code bs)) = eval qs t

theorem Codes.id (ps : List ℚ) : Codes ps ps (fun b => b) := fun _ => rfl

theorem Codes.trans {ps qs rs : List ℚ} {c : Bits ps → Bits qs} {d : Bits qs → Bits rs}
    (h : Codes ps qs c) (k : Codes qs rs d) :
    Codes ps rs (fun b => d (c b)) :=
  fun t => (h (fun b => t (d b))).trans (k t)

theorem Codes.keep (p : ℚ) {ps qs : List ℚ} {c : Bits ps → Bits qs}
    (h : Codes ps qs c) :
    Codes (p::ps) (p::qs) (fun b => (b.1,c b.2)) :=
  fun t => congrArg₂ (avg p) (h (fun b => t (false,b))) (h (fun b => t (true,b)))

theorem Codes.drop (p : ℚ) (ps : List ℚ) :
    Codes (p::ps) ps (fun b => b.2) := by
  intro t
  change avg p (eval ps t) (eval ps t) = _
  cases eval ps t <;> simp [avg,Value.add,Value.mul]
  ring

theorem Codes.swap (p q : ℚ) (ps : List ℚ) :
    Codes (p::q::ps) (q::p::ps) (fun b => (b.2.1,b.1,b.2.2)) :=
  fun t => Batch.swap p q (eval ps fun b => t (false,false,b)) (eval ps fun b => t (true,false,b))
    (eval ps fun b => t (false,true,b)) (eval ps fun b => t (true,true,b))

def rates : List (ℕ × ℕ) → List ℚ
  | [] => []
  | (a,b)::xs => rate a b :: rates xs

def take : (ps qs : List ℚ) → Bits (ps ++ qs) → Bits ps
  | [], _, _ => ()
  | _::ps, qs, b => (b.1,take ps qs b.2)

def dropBits : (ps qs : List ℚ) → Bits (ps ++ qs) → Bits qs
  | [], _, b => b
  | _::ps, qs, b => dropBits ps qs b.2

private theorem split (ps qs : List ℚ) (t : Bits ps → Bits qs → Option ℝ) :
    eval (ps ++ qs) (fun b => t (take ps qs b) (dropBits ps qs b)) =
      eval ps (fun u => eval qs (t u)) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    exact congrArg₂ (avg p) (ih (fun a => t (false,a))) (ih (fun a => t (true,a)))

/-- Compute the exact weight of an arbitrary Boolean statistic, without
normalization at individual nodes. -/
def hits : (xs : List (ℕ × ℕ)) → (Bits (rates xs) → Bool) → ℕ
  | [], g => (g ()).toNat
  | (a,b)::xs, g => b * hits xs (fun t => g (false,t)) + a * hits xs (fun t => g (true,t))

def total : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (a,b)::xs => (a+b)*total xs

/-- Both outcomes must occur, even for strict probes. Check the proposed
output probability by an integer equality, allowing reduced fractions. -/
def GoodPack (xs : List (ℕ × ℕ)) (e f : ℕ) (g : Bits (rates xs) → Bool) : Bool :=
  let n := hits xs g
  decide (0 < n ∧ n < total xs ∧ 0 < e+f ∧ n*(e+f) = e*total xs)

private theorem hits_const (xs : List (ℕ × ℕ)) (b : Bool) :
    hits xs (fun _ => b) = total xs * b.toNat := by
  induction xs with
  | nil => simp [hits,total]
  | cons x xs ih => cases x; simp only [hits,total,ih]; ring

private theorem covers {xs : List (ℕ × ℕ)} {g : Bits (rates xs) → Bool}
    (h : 0 < hits xs g) (k : hits xs g < total xs) (b : Bool) :
    ∃ t, g t = b := by
  by_contra! hn
  have e : g = fun _ => !b := by
    funext u
    specialize hn u
    cases b <;> cases hg : g u <;> simp_all
  rw [e,hits_const] at h k
  cases b <;> simp_all

private theorem missing (ps : List ℚ) (t : Bits ps → Option ℝ) (b : Bits ps)
    (h : t b = none) : eval ps t = none := by
  induction ps with
  | nil => exact h
  | cons p ps ih =>
    obtain ⟨b,bs⟩ := b
    cases b
    · rw [eval,ih (fun u => t (false,u)) bs h]; rfl
    · rw [eval,ih (fun u => t (true,u)) bs h]
      cases eval ps (fun u => t (false,u)) <;> rfl

private theorem complete (xs : List (ℕ × ℕ)) (g : Bits (rates xs) → Bool)
    (ht : 0 < total xs) (u v : ℝ) :
    eval (rates xs) (fun b => if g b then some v else some u) =
      avg ((hits xs g : ℝ)/total xs) (some u) (some v) := by
  induction xs with
  | nil =>
    simp only [rates,eval,hits,total]
    cases g () <;> simp [avg,Value.add,Value.mul]
  | cons x xs ih =>
    obtain ⟨a,b⟩ := x
    rw [total] at ht
    have hab := Nat.pos_of_mul_pos_right ht
    have ht' := Nat.pos_of_mul_pos_left ht
    have hp : (0 : ℝ) < a+b := by exact_mod_cast hab
    have hw : (0 : ℝ) < total xs := by exact_mod_cast ht'
    simp only [rates,eval]
    rw [ih (fun t => g (false,t)) ht',ih (fun t => g (true,t)) ht']
    simp only [hits,total,avg,Value.mul,Value.add,rate,Rat.cast_div,Rat.cast_natCast,
      Nat.cast_mul,Nat.cast_add,Option.some.injEq]
    field_simp
    ring

private theorem average (xs : List (ℕ × ℕ)) (e f : ℕ) (g : Bits (rates xs) → Bool)
    (hc : GoodPack xs e f g = true) (t : Bool → Option ℝ) :
    eval (rates xs) (fun b => t (g b)) = avg (rate e f) (t false) (t true) := by
  obtain ⟨h,k,hp,he⟩ := of_decide_eq_true hc
  have ht := h.trans k
  cases hl : t false with
  | none =>
    obtain ⟨b,hb⟩ := covers h k false
    rw [missing _ _ b (by simp [hb,hl])]
    rfl
  | some u =>
    cases hr : t true with
    | none =>
      obtain ⟨b,hb⟩ := covers h k true
      rw [missing _ _ b (by simp [hb,hr])]
      rfl
    | some v =>
      have pr : (rate e f : ℝ) = (hits xs g : ℝ) / total xs := by
        rw [rate, Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast]
        apply (div_eq_div_iff (by exact_mod_cast hp.ne') (by exact_mod_cast ht.ne')).mpr
        exact_mod_cast he.symm
      have et : t = fun x => if x then some v else some u := by
        funext x
        cases x <;> assumption
      rw [pr,et]
      exact complete xs g ht u v

theorem Codes.pack (xs : List (ℕ × ℕ)) (e f : ℕ) (rest : List ℚ)
    (g : Bits (rates xs) → Bool) (hc : GoodPack xs e f g = true) :
    Codes (rates xs ++ rest) (rate e f :: rest)
      (fun s => (g (take (rates xs) rest s),dropBits (rates xs) rest s)) := by
  intro t
  exact (split (rates xs) rest (fun b r => t (g b,r))).trans
    (average xs e f g hc (fun u => eval rest fun b => t (u,b)))

variable {σ τ α : Type}

/-- The event code acts only on the visible transition. Hidden state can
still read the raw bits, in any order and with any dependencies. -/
theorem lift (q : ℚ) (ps qs : List ℚ) (hq : 0 ≤ q ∧ q < 1) (hp : Good ps) (_hqs : Good qs)
    (code : Bits ps → Bits qs) (hc : Codes ps qs code)
    (f : Bits ps → σ → σ) (x : σ) (pr : σ → τ) (put : τ → σ → σ)
    {step : Bits qs → τ → τ} {w : ℕ → Counts qs → τ}
    (p : BatchPath.Path qs step (pr x) w) (map : ∀ b y, pr (f b y) = step (code b) (pr y))
    (rebuild : ∀ y, put (pr y) y = y) (k : σ → C α)
    (g : ℕ → Counts qs → C α) (out : ℕ → C α)
    (h : ∀ n j y, Same (k (put (w n j) y)) (g n j))
    (shrink : ∀ n, Same (row qs n (g n)) (out n)) :
    Same (bindValue (Batch.loop q ps f x) (some k)) (draw q out) := by
  refine (projectMap q ps qs code hc hq hp f x pr step map k w p.init p.next g ?_).trans
    (draw_congr _ _ _ shrink)
  intro n j y hy
  simpa only [← hy,rebuild] using h n j y

#qsym_check_axioms lift
#qsym_check_axioms Codes.pack
#qsym_check_axioms Codes.keep
#qsym_check_axioms Codes.drop
#qsym_check_axioms Codes.swap
#qsym_check_axioms Codes.trans
#qsym_check_axioms Codes.id
end QSym.Fuse
