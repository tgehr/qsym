import QSym.TrialPath
import QSym.WalkProjection

/-! A deterministic increment affine in the number of completed visits
can share a step with a fresh Boolean increment. The resulting trajectory
uses the visit count, its triangular sum, and the two branch counts. -/
namespace QSym.TrialPath
open GeometricScope

structure Linear (z : Bool → ℕ → ℕ) (a b c d : ℕ) : Prop where
  miss : ∀ n, z false n = a+n*b+d
  hit : ∀ n, z true n = a+n*b+c

variable {a b c d e f g h : ℕ} {z w : Bool → ℕ → ℕ}

theorem Linear.ramp {z : ℕ → ℕ} (p : Ramp z a b) :
    Linear (fun _ n => z n) a b 0 0 :=
  ⟨p,p⟩

theorem Linear.coin {z : Bool → ℕ} (p : Slope z a c d) :
    Linear (fun bit _ => z bit) a 0 c d :=
  ⟨fun _ => by simpa using p.miss, fun _ => by simpa using p.hit⟩

theorem Linear.add (p : Linear z a b c d) (q : Linear w e f g h) :
    Linear (fun bit n => z bit n + w bit n) (a+e) (b+f) (c+g) (d+h) :=
  ⟨fun n => by rw [p.miss, q.miss]; ring, fun n => by rw [p.hit, q.hit]; ring⟩

theorem Linear.left (x : ℕ) (p : Linear z a b c d) :
    Linear (fun bit n => x * z bit n) (x*a) (x*b) (x*c) (x*d) :=
  ⟨fun n => by rw [p.miss]; ring, fun n => by rw [p.hit]; ring⟩

theorem Linear.right (p : Linear z a b c d) (x : ℕ) :
    Linear (fun bit n => z bit n * x) (a*x) (b*x) (c*x) (d*x) :=
  ⟨fun n => by rw [p.miss]; ring, fun n => by rw [p.hit]; ring⟩

theorem start (x a b c d : ℕ) :
    x + 0*a + Nat.choose 0 2*b + 0*c + (0-0)*d = x := by simp

theorem advance (x : ℕ) (p : Linear z a b c d) (bit : Bool) (n k : ℕ) (hk : k ≤ n) :
    (x + n*a + Nat.choose n 2*b + k*c + (n-k)*d) + z bit n =
      x + (n+1)*a + Nat.choose (n+1) 2*b + (k+bit.toNat)*c + (n+1-(k+bit.toNat))*d := by
  rw [Nat.choose_succ_succ, Nat.choose_one_right]
  cases bit with
  | false =>
    rw [p.miss, Bool.toNat_false, Nat.add_zero k, show n+1-k = n-k+1 from Nat.succ_sub hk]
    ring
  | true =>
    rw [p.hit, Bool.toNat_true, Nat.add_sub_add_right]
    ring

theorem trajectory {σ : Type} (f : Bool → σ → σ) (x : σ) (u : ℕ → ℕ → σ)
    (hi : u 0 0 = x) (hs : ∀ (bit : Bool) (n k : ℕ), k ≤ n →
      f bit (u n k) = u (n+1) (k+bit.toNat)) : TrialPath.Path f x u :=
  ⟨hi, hs false, hs true⟩

#qsym_check_axioms Linear.ramp
#qsym_check_axioms Linear.coin
#qsym_check_axioms Linear.add
#qsym_check_axioms Linear.left
#qsym_check_axioms Linear.right
#qsym_check_axioms start
#qsym_check_axioms advance
#qsym_check_axioms trajectory

end QSym.TrialPath
