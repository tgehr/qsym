import QSym.WalkCount

/-! Permuting the indices of a counted walk. The random draws keep their
original order. Only the deterministic labels supplied to the updates move. -/
namespace QSym.WalkReverse

variable {σ E P : Type}

private def schedule (draw : (E → P) → P) (step : Nat → E → σ → σ) (exit : σ → P) :
    List Nat → σ → P
  | [], x => exit x
  | i :: is, x => draw fun e => schedule draw step exit is (step i e x)

/-- Extract the sequence of indices from the state using the counter invariant. -/
private theorem extract (loop : ℕ → (σ → (σ → P) → P) → σ → (σ → P) → P)
    (hl : WalkCount.Implements loop) (n : Nat) (a : Nat → Nat)
    (idx : σ → Nat) (draw : (E → P) → P) (step : Nat → E → σ → σ)
    (adv : ∀ i e x, idx (step i e x) = idx x + 1) (x : σ) (exit : σ → P) :
    loop n (fun s next => draw (fun e => next (step (a (idx s)) e s))) x exit =
      schedule draw step exit ((List.range' (idx x) n).map a) x := by
  rw [hl]
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [List.range'_succ, List.map_cons, schedule]
    apply congrArg draw
    funext e
    rw [ih, adv]

/-- An adjacent swap changes neither the first nor the second draw. The
commutation hypothesis identifies the states fed to the remaining steps. -/
private theorem permute (draw : (E → P) → P) (step : Nat → E → σ → σ)
    (comm : ∀ i j e f x, step i e (step j f x) = step j e (step i f x))
    (exit : σ → P) {a b : List Nat} (p : a.Perm b) (x : σ) :
    schedule draw step exit a x = schedule draw step exit b x := by
  induction p generalizing x with
  | nil => rfl
  | cons i p ih =>
    rw [schedule, schedule]
    exact congrArg draw (funext fun e => ih (step i e x))
  | swap i j is =>
    simp only [schedule]
    apply congrArg draw
    funext e
    apply congrArg draw
    funext f
    rw [comm i j f e x]
  | trans _ _ ih₁ ih₂ => exact (ih₁ x).trans (ih₂ x)

private theorem reflectLabels (n : Nat) (a b : Nat → Nat)
    (hab : ∀ t, t < n → a t = b (n-1-t)) :
    (List.range n).map a = ((List.range n).map b).reverse := by
  apply List.ext_getElem (by simp)
  intro t ht _
  rw [List.getElem_map, List.getElem_range, List.getElem_reverse,
      List.getElem_map, List.getElem_range, List.length_map, List.length_range]
  exact hab t (by simpa using ht)

theorem reverse (loop : ℕ → (σ → (σ → P) → P) → σ → (σ → P) → P)
    (hl : WalkCount.Implements loop) (n : Nat) (a b : Nat → Nat)
    (hab : ∀ t, t < n → a t = b (n-1-t)) (idx : σ → Nat)
    (draw : (E → P) → P) (step : Nat → E → σ → σ)
    (adv : ∀ i e x, idx (step i e x) = idx x + 1)
    (comm : ∀ i j e f x, step i e (step j f x) = step j e (step i f x))
    (x : σ) (hx : idx x = 0) (exit : σ → P) :
    loop n (fun s next => draw (fun e => next (step (a (idx s)) e s))) x exit =
    loop n (fun s next => draw (fun e => next (step (b (idx s)) e s))) x exit := by
  rw [extract loop hl n a idx draw step adv, extract loop hl n b idx draw step adv,
      hx, ← List.range_eq_range', reflectLabels n a b hab]
  exact permute draw step comm exit (List.reverse_perm _) x

#qsym_check_axioms reverse

open Distribution GeometricBind in
theorem transfer {α : Type} (run : P → C σ) (k : σ → C α) (d : C α) {p q : P}
    (eq : p = q) (h : Same (bindValue (run q) (some k)) d) :
    Same (bindValue (run p) (some k)) d :=
  eq.symm ▸ h

#qsym_check_axioms transfer

open Distribution Distribution.Atomic GeometricBind

/-- A continuation may observe the original fields but not the auxiliary
state used to compose the updates. Retain equality on all partial tests
with that property. -/
def Related {V : Type} (run : P → C σ) (read : σ → V) (embed : V → σ) (p q : P) : Prop :=
  ∀ t : σ → Option ℝ, (∀ s, t s = t (embed (read s))) → probe (run p) t = probe (run q) t

theorem orderedTransfer {α V : Type} (run : P → C σ) (k : σ → C α) (d : C α)
    {p q : P} {read : σ → V} {embed : V → σ} (rel : Related run read embed p q)
    (hk : ∀ s, k s = k (embed (read s))) (h : Same (bindValue (run q) (some k)) d) :
    Same (bindValue (run p) (some k)) d := by
  intro t
  refine Eq.trans ?_ (h t)
  rw [probe_bind, probe_bind]
  exact rel _ (fun s => congrArg (fun v => probe v t) (hk s))

#qsym_check_axioms orderedTransfer

/-- Probe congruence for one conditional draw. The guard may depend on
earlier draws in the same batch, without duplicating the proof tree. -/
theorem branch (t : σ → Option ℝ) (b : Bool) (d : C Bool) (l r : Bool → C σ)
    (h : ∀ e, probe (l e) t = probe (r e) t) :
    probe (if b then bindValue d (some l) else l false) t =
    probe (if b then bindValue d (some r) else r false) t := by
  cases b
  · exact h false
  · simp only [↓reduceIte, probe_bind]
    exact congrArg (probe d) (funext h)

theorem guarded {V : Type} (run : P → C σ) (wrap : C σ → P)
    (hw : ∀ d, run (wrap d) = d) (b : Bool) (z : C σ)
    {p q : P} {read : σ → V} {embed : V → σ} (h : Related run read embed p q) :
    Related run read embed (wrap (if b then run p else z)) (wrap (if b then run q else z)) := by
  intro t ht
  rw [hw, hw]
  cases b
  · rfl
  · exact h t ht

#qsym_check_axioms branch
#qsym_check_axioms guarded

private def along (step : Nat → E → σ → σ) (is : List Nat) (es : List E) (s : σ) : σ :=
  (List.zipWith step is es).foldl (fun x g => g x) s

/-- Use exactly the same draw at each depth of both recursion trees.
This compares the continuations even on zero-weight outcomes. -/
private theorem sameTrace {V : Type} (draw : (E → P) → P)
    (step next : Nat → E → σ → σ) (exit : σ → P) (run : P → C σ)
    (hex : ∀ s, run (exit s) = some (.dirac s))
    (hdraw : ∀ (t : σ → Option ℝ) (g h : E → P),
      (∀ e, probe (run (g e)) t = probe (run (h e)) t) →
      probe (run (draw g)) t = probe (run (draw h)) t)
    (read : σ → V) (embed : V → σ) (a b : List Nat) (hlen : a.length = b.length)
    (x y : σ) (agree : ∀ es : List E, a.length = es.length →
      read (along step a es x) = read (along next b es y)) :
    Related run read embed (schedule draw step exit a x) (schedule draw next exit b y) := by
  induction a generalizing b x y with
  | nil =>
    cases b with
    | nil =>
      intro t ht
      rw [schedule, schedule, hex, hex]
      have h : read x = read y := agree [] rfl
      change t x = t y
      exact (ht x).trans ((congrArg (fun v => t (embed v)) h).trans (ht y).symm)
    | cons => simp at hlen
  | cons i is ih =>
    cases b with
    | nil => simp at hlen
    | cons j js =>
      intro t ht
      rw [schedule, schedule]
      apply hdraw
      intro e
      exact ih js (Nat.succ.inj hlen) (step i e x) (next j e y)
        (fun es he => agree (e :: es) (congrArg Nat.succ he)) t ht

/-- The source iterates the displacement updates from left to right. -/
private theorem forwards {V : Type} (step : Nat → E → σ → σ)
    (read : σ → V) (seed : V → V) (f : Nat → E → V → V)
    (hs : ∀ i e s d, read s = seed d → read (step i e s) = seed (f i e d))
    (is : List Nat) (es : List E) (s : σ) (d : V) (h : read s = seed d) :
    read (along step is es s) = seed (along f is es d) := by
  induction is generalizing es s d with
  | nil => exact h
  | cons i is ih =>
    cases es with
    | nil => exact h
    | cons e es => exact ih es _ _ (hs i e s d h)

/-- Each step in the transformed loop composes one more update on the
right. The decoded result is therefore a right fold. -/
private theorem backwards {V : Type} (next : Nat → E → σ → σ)
    (f : Nat → E → V → V) (decode : σ → V → V)
    (comp : ∀ i e s d, decode (next i e s) d = decode s (f i e d))
    (is : List Nat) (es : List E) (s : σ) (d : V) :
    decode (along next is es s) d =
      decode s ((List.zipWith f is es).foldr (fun g x => g x) d) := by
  induction is generalizing es s with
  | nil => rfl
  | cons i is ih =>
    cases es with
    | nil => rfl
    | cons e es =>
      exact (ih es (next i e s)).trans (comp i e s _)

/-- Reversing a fold reverses the list of draws as well as the labels.
Swap draws at adjacent positions while leaving the labels fixed. -/
private theorem exchange {V : Type} (f : Nat → E → V → V)
    (comm : ∀ i j e g d, f i e (f j g d) = f i g (f j e d))
    {es fs : List E} (perm : es.Perm fs) (is : List Nat) (hlen : is.length = es.length) (d : V) :
    along f is es d = along f is fs d := by
  induction perm generalizing is d with
  | nil => rfl
  | cons e _ ih =>
    cases is with
    | nil => simp at hlen
    | cons i is => exact ih is (Nat.succ.inj hlen) (f i e d)
  | swap e g es =>
    cases is with
    | nil => simp at hlen
    | cons j js =>
      cases js with
      | nil => simp at hlen
      | cons i is => exact congrArg (along f is es) (comm i j e g d)
  | trans p _ ih₁ ih₂ =>
    exact (ih₁ is hlen d).trans (ih₂ is (hlen.trans p.length_eq) d)

private theorem orderedFold {V : Type} (step next : Nat → E → σ → σ) (x : σ)
    (read : σ → V) (zero : V) (seed : V → V)
    (f : Nat → E → V → V) (decode : σ → V → V)
    (init : read x = seed zero)
    (hs : ∀ i e s d, read s = seed d → read (step i e s) = seed (f i e d))
    (hd : ∀ d, decode x d = seed d)
    (hp : ∀ s, decode s zero = read s)
    (comp : ∀ i e s d, decode (next i e s) d = decode s (f i e d))
    (comm : ∀ i j e g d, f i e (f j g d) = f i g (f j e d))
    (is : List Nat) (es : List E) (hlen : is.reverse.length = es.length) :
    read (along step is.reverse es x) = read (along next is es x) := by
  rw [forwards step read seed f hs _ _ x zero init, ← hp,
      backwards next f decode comp, hd, List.foldr_eq_foldl_reverse,
      List.reverse_zipWith (by simpa using hlen)]
  exact congrArg seed (exchange f comm (List.reverse_perm es).symm _ hlen zero)

/-- A descending walk can be computed by composing its updates while
traversing the ascending labels. The labels themselves need not commute. -/
theorem ordered {σ E P V : Type}
    (loop : ℕ → (σ → (σ → P) → P) → σ → (σ → P) → P)
    (hl : WalkCount.Implements loop) (n : Nat) (a b : Nat → Nat)
    (hab : ∀ t, t < n → a t = b (n-1-t)) (idx : σ → Nat)
    (draw : (E → P) → P) (step next : Nat → E → σ → σ)
    (adv : ∀ i e x, idx (step i e x) = idx x + 1)
    (adv' : ∀ i e x, idx (next i e x) = idx x + 1)
    (x : σ) (hx : idx x = 0) (exit : σ → P)
    (run : P → C σ) (hex : ∀ s, run (exit s) = some (.dirac s))
    (hdraw : ∀ (t : σ → Option ℝ) (g h : E → P),
      (∀ e, probe (run (g e)) t = probe (run (h e)) t) →
      probe (run (draw g)) t = probe (run (draw h)) t)
    (read : σ → V) (embed : V → σ) (zero : V) (seed : V → V)
    (f : Nat → E → V → V) (decode : σ → V → V)
    (init : read x = seed zero)
    (hs : ∀ i e s d, read s = seed d → read (step i e s) = seed (f i e d))
    (hd : ∀ d, decode x d = seed d)
    (hp : ∀ s, decode s zero = read s)
    (comp : ∀ i e s d, decode (next i e s) d = decode s (f i e d))
    (comm : ∀ i j e g d, f i e (f j g d) = f i g (f j e d)) :
    Related run read embed
      (loop n (fun s k => draw (fun e => k (step (a (idx s)) e s))) x exit)
      (loop n (fun s k => draw (fun e => k (next (b (idx s)) e s))) x exit) := by
  rw [extract loop hl n a idx draw step adv, extract loop hl n b idx draw next adv',
      hx, ← List.range_eq_range', reflectLabels n a b hab]
  apply sameTrace draw step next exit run hex hdraw read embed _ _ (by simp)
  intro es hlen
  exact orderedFold step next x read zero seed f decode init hs hd hp comp comm _ es hlen

#qsym_check_axioms ordered

/-- A second part of the state may follow the source in its original order.
It receives the same draw as the composed part on each visit. -/
private theorem simulate (a b : Nat → Nat) (idx : σ → Nat)
    (step next : Nat → E → σ → σ) (adv' : ∀ i e x, idx (next i e x) = idx x + 1)
    (shadow : σ → σ)
    (sim : ∀ s e, shadow (next (b (idx s)) e s) = step (a (idx s)) e (shadow s))
    (n : Nat) (es : List E) (x : σ) :
    along step ((List.range' (idx x) n).map a) es (shadow x) =
      shadow (along next ((List.range' (idx x) n).map b) es x) := by
  induction n generalizing es x with
  | zero => rfl
  | succ n ih =>
    rw [List.range'_succ, List.map_cons, List.map_cons]
    cases es with
    | nil => rfl
    | cons e es =>
      have h := ih es (next (b (idx x)) e x)
      rw [adv', sim] at h
      exact h

/-- Combine ordered composition on a projection with ordinary forward
updates on the remaining registers. The continuation can use both parts,
even if the forward registers have no closed form. -/
theorem orderedWith {σ E P V W : Type}
    (loop : ℕ → (σ → (σ → P) → P) → σ → (σ → P) → P)
    (hl : WalkCount.Implements loop) (n : Nat) (a b : Nat → Nat)
    (hab : ∀ t, t < n → a t = b (n-1-t)) (idx : σ → Nat)
    (draw : (E → P) → P) (step next : Nat → E → σ → σ)
    (adv : ∀ i e x, idx (step i e x) = idx x + 1)
    (adv' : ∀ i e x, idx (next i e x) = idx x + 1)
    (x : σ) (hx : idx x = 0) (exit : σ → P)
    (run : P → C σ) (hex : ∀ s, run (exit s) = some (.dirac s))
    (hdraw : ∀ (t : σ → Option ℝ) (g h : E → P),
      (∀ e, probe (run (g e)) t = probe (run (h e)) t) →
      probe (run (draw g)) t = probe (run (draw h)) t)
    (read : σ → V) (zero : V) (seed : V → V)
    (f : Nat → E → V → V) (decode : σ → V → V)
    (init : read x = seed zero)
    (hs : ∀ i e s d, read s = seed d → read (step i e s) = seed (f i e d))
    (hd : ∀ d, decode x d = seed d)
    (hp : ∀ s, decode s zero = read s)
    (comp : ∀ i e s d, decode (next i e s) d = decode s (f i e d))
    (comm : ∀ i j e g d, f i e (f j g d) = f i g (f j e d))
    (shadow : σ → σ) (out : σ → W) (put : W → σ)
    (start : shadow x = x)
    (sim : ∀ s e, shadow (next (b (idx s)) e s) = step (a (idx s)) e (shadow s))
    (finish : ∀ s, read (shadow s) = read s → out (shadow s) = out s) :
    Related run out put
      (loop n (fun s k => draw (fun e => k (step (a (idx s)) e s))) x exit)
      (loop n (fun s k => draw (fun e => k (next (b (idx s)) e s))) x exit) := by
  rw [extract loop hl n a idx draw step adv, extract loop hl n b idx draw next adv',
      hx, ← List.range_eq_range']
  apply sameTrace draw step next exit run hex hdraw out put _ _ (by simp)
  intro es hlen
  have h := simulate a b idx step next adv' shadow sim n es x
  rw [hx, ← List.range_eq_range', start] at h
  rw [h]
  apply finish
  rw [← h, reflectLabels n a b hab]
  exact orderedFold step next x read zero seed f decode init hs hd hp comp comm _ es
    (by simpa using hlen)

#qsym_check_axioms orderedWith
end QSym.WalkReverse
