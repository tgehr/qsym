import QSym.BinaryWalk

/-! Ranked recursion with a partial exit kernel. The live indices may describe
just the states visited from a given input. Neither unreachable states nor
the shape of the initial approximation affect the result at these indices. -/
noncomputable section
namespace QSym.Distribution

/-- A local equation on smaller live calls suffices to compute the operational
fixed point. The candidate may fail. In that case both the ordinary unfolding
and the zero-initialized atomic fallback must fail. -/
theorem ranked_kernel {S I β : Type} (F : BinaryWalk.Body S β) (σ : I → S)
    (rank : I → ℕ) (live : I → Prop) (value : I → Option (D β))
    (step : ∀ (g : S → Option (D β)) i, live i →
      (∀ j, live j → rank j < rank i → g (σ j) = value j) →
      (F g).bind (· (σ i)) = value i) (s : I) (hs : live s) :
    ((Atomic.functionValue (some F)).bind (fun f => (some (σ s)).bind f)) = value s := by
  have stable (u : ℕ → S → Option (D β))
      (next : ∀ n x, u (n+1) x = (F (u n)).bind (· x)) (n : ℕ) :
      ∀ i, live i → rank i < n → u n (σ i) = value i := by
    induction n with
    | zero => exact fun _ _ h => (Nat.not_lt_zero _ h).elim
    | succ n ih =>
      intro i hi hn
      rw [next]
      exact step (u n) i hi (fun j hj hji => ih j hj (by omega))
  have after (n : ℕ) (hn : rank s + 1 ≤ n) :
      Recursion.iterate F n (σ s) = value s :=
    stable (Recursion.iterate F) (fun _ _ => rfl) n s hs hn
  change (Recursion.settle (fun n => Recursion.iterate F n (σ s))).orElse
    (fun _ => Atomic.kernelValueAt (fun k y => (F k).bind (· y)) (σ s)) = _
  cases h : value s with
  | some d =>
    rw [Recursion.settle_eq_some (rank s + 1) (fun n hn => (after n hn).trans h)]
    rfl
  | none =>
    rw [Recursion.settle_eq_none]
    · let u := Atomic.iterateKernel (fun k y => (F k).bind (· y))
      exact Atomic.limitValue_missing (v := fun n => u n (σ s))
        ((stable u (fun _ _ => rfl) (rank s + 1) s hs (Nat.lt_succ_self _)).trans h)
    · rintro ⟨d, N, hd⟩
      have e := (hd (max N (rank s + 1)) (le_max_left _ _)).symm.trans
        ((after _ (le_max_right _ _)).trans h)
      contradiction

/-- Factor an arbitrary partial continuation out of a ranked loop. Locality
makes the original body G independent of calls outside the smaller live
states. The factor law checks a single unfolded step and can use the
continuation hypothesis only on those states. -/
theorem ranked_exit {S I α β : Type} (F : BinaryWalk.Body S β) (G : BinaryWalk.Body S α)
    (k : α → Option (D β)) (σ : I → S) (rank : I → ℕ) (live : I → Prop)
    (locality : ∀ (g h : S → Option (D α)) i, live i →
      (∀ j, live j → rank j < rank i → g (σ j) = h (σ j)) →
      (G g).bind (· (σ i)) = (G h).bind (· (σ i)))
    (factor : ∀ (f : S → Option (D β)) (g : S → Option (D α)) i, live i →
      (∀ j, live j → rank j < rank i → f (σ j) = bindValue (g (σ j)) (some k)) →
      (F f).bind (· (σ i)) = bindValue ((G g).bind (· (σ i))) (some k))
    (s : I) (hs : live s) :
    ((Atomic.functionValue (some F)).bind (fun f => (some (σ s)).bind f)) =
      bindValue ((Atomic.functionValue (some G)).bind (fun g => (some (σ s)).bind g)) (some k) := by
  let value (i : I) := Recursion.iterate G (rank i + 1) (σ i)
  have stable (n : ℕ) : ∀ i, live i → rank i < n →
      Recursion.iterate G n (σ i) = value i := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro i hi hn
      cases n with
      | zero => exact (Nat.not_lt_zero _ hn).elim
      | succ m =>
        exact locality (Recursion.iterate G m) (Recursion.iterate G (rank i)) i hi
          (fun j hj hji => (ih m (Nat.lt_succ_self _) j hj (by omega)).trans
            (ih (rank i) hn j hj hji).symm)
  have step (g : S → Option (D α)) (i : I) (hi : live i)
      (h : ∀ j, live j → rank j < rank i → g (σ j) = value j) :
      (G g).bind (· (σ i)) = value i :=
    locality g (Recursion.iterate G (rank i)) i hi
      (fun j hj hji => (h j hj hji).trans (stable (rank i) j hj hji).symm)
  let g (x : S) := (Atomic.functionValue (some G)).bind (fun f => (some x).bind f)
  have hg (i : I) (hi : live i) : g (σ i) = value i :=
    ranked_kernel G σ rank live value step i hi
  refine ranked_kernel F σ rank live (fun i => bindValue (g (σ i)) (some k)) ?_ s hs
  intro f i hi h
  rw [factor f g i hi h, step g i hi (fun j hj _ => hg j hj), ← hg i hi]

#qsym_check_axioms ranked_kernel
#qsym_check_axioms ranked_exit

end QSym.Distribution
