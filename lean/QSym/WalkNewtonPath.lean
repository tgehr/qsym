import QSym.WalkNewton
import QSym.BatchPath
import QSym.VisitPath

/-! Separate the drift on the global iteration clock from the two possible
increments of a fresh trial. The same accumulated drift applies to a single
trial, an independent batch, and a conditional visit tree. -/
namespace QSym.WalkNewton
open TrialPath (select)

def Mixed (z : Bool → ℕ → ℕ) (c : List ℕ) (y o : ℕ) : Prop :=
  ∃ f, Poly f c ∧ (∀ n, z false n = f n + o) ∧ (∀ n, z true n = f n + y)

variable {z w : Bool → ℕ → ℕ} {c d : List ℕ} {y o y' o' : ℕ}

theorem Mixed.poly {f : ℕ → ℕ} (h : Poly f c) :
    Mixed (fun _ => f) c 0 0 :=
  ⟨f, h, fun _ => rfl, fun _ => rfl⟩

theorem Mixed.coin {u : Bool → ℕ} {a : ℕ} (h : TrialPath.Slope u a y o) :
    Mixed (fun bit _ => u bit) [a] y o :=
  ⟨fun _ => a, Poly.fixed a, fun _ => h.miss, fun _ => h.hit⟩

theorem Mixed.add (h : Mixed z c y o) (p : Mixed w d y' o') :
    Mixed (fun b n => z b n + w b n) (WalkNewton.add c d) (y+y') (o+o') := by
  obtain ⟨f,hf,m,u⟩ := h
  obtain ⟨g,hg,m',u'⟩ := p
  exact ⟨_, hf.add hg, fun n => by dsimp only; rw [m,m']; ring,
    fun n => by dsimp only; rw [u,u']; ring⟩

theorem Mixed.left (x : ℕ) (h : Mixed z c y o) :
    Mixed (fun b n => x * z b n) (c.map (x * ·)) (x*y) (x*o) := by
  obtain ⟨f,hf,m,u⟩ := h
  exact ⟨_, hf.left x, fun n => by dsimp only; rw [m,Nat.mul_add],
    fun n => by dsimp only; rw [u,Nat.mul_add]⟩

theorem Mixed.right (h : Mixed z c y o) (x : ℕ) :
    Mixed (fun b n => z b n * x) (c.map (· * x)) (y*x) (o*x) := by
  obtain ⟨f,hf,m,u⟩ := h
  exact ⟨_, hf.right x, fun n => by dsimp only; rw [m,Nat.add_mul],
    fun n => by dsimp only; rw [u,Nat.add_mul]⟩

theorem Mixed.cond (i : ℕ) (h : Mixed z c y o) (p : Mixed w d y' o') :
    Mixed (fun b n => select i (z b n) (w b n))
      (branch i c d) (select i y y') (select i o o') := by
  obtain ⟨f,hf,m,u⟩ := h
  obtain ⟨g,hg,m',u'⟩ := p
  refine ⟨_, Poly.cond i hf hg, ?_, ?_⟩
  · intro n
    by_cases hi : i = 0 <;> simp [select,hi,m,m']
  · intro n
    by_cases hi : i = 0 <;> simp [select,hi,u,u']

theorem Mixed.start (x : ℕ) (h : Mixed z c y o) :
    x + (integral c 0 + 0*y + (0-0)*o) = x := by
  obtain ⟨_,hf,_⟩ := h
  simp [WalkNewton.zero hf]

theorem Mixed.advance (x : ℕ) (h : Mixed z c y o) (bit : Bool) (n k : ℕ) (hk : k ≤ n) :
    (x + (integral c n + k*y + (n-k)*o)) + z bit n =
      x + (integral c (n+1) + (k+bit.toNat)*y + (n+1-(k+bit.toNat))*o) := by
  obtain ⟨f,hf,m,u⟩ := h
  rw [← WalkNewton.next hf n]
  cases bit with
  | false =>
    rw [m, Bool.toNat_false, Nat.add_zero k, show n+1-k = n-k+1 from Nat.succ_sub hk]
    ring
  | true =>
    rw [u, Bool.toNat_true, Nat.add_sub_add_right]
    ring

theorem Mixed.head (p : ℚ) (rest : List ℚ) (h : Mixed z c y o) :
    BatchPath.Flow (p::rest) (fun bs n => z bs.1 n)
      (fun n k => integral c n + k.1*y + (n-k.1)*o) := by
  constructor
  · simpa only [Nat.zero_add] using Mixed.start 0 h
  · intro bs n k hk
    simpa only [Nat.zero_add] using Mixed.advance 0 h bs.1 n k.1 hk.1

theorem visit (t : VisitTree.Tree) {f : ℕ → ℕ} (h : Poly f c) :
    VisitPath.Path t (fun _ => f) (fun n _ => integral c n) :=
  ⟨WalkNewton.zero h, fun _ n _ _ => WalkNewton.next h n⟩

#qsym_check_axioms Mixed.poly
#qsym_check_axioms Mixed.coin
#qsym_check_axioms Mixed.add
#qsym_check_axioms Mixed.left
#qsym_check_axioms Mixed.right
#qsym_check_axioms Mixed.cond
#qsym_check_axioms Mixed.start
#qsym_check_axioms Mixed.advance
#qsym_check_axioms Mixed.head
#qsym_check_axioms visit
end QSym.WalkNewton
