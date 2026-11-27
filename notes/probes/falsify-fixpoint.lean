/-
  The STAGE-4 falsifier (PLAN.md §6 stage 4 / §8), written BEFORE the stage-4
  construction runs.

  ABSTRACT GRAIN on purpose: the claims below are about the SHAPE of the
  guarded and unguarded equations, not about ℚ(i). Core `Rat`'s operations are
  `@[irreducible]`, so the kernel cannot evaluate a concrete rational
  (MEASURED, stage 1); the numbers that need rational arithmetic live in the
  Python half of this falsifier (`falsify-fixpoint.py`), and what is left here
  is stated over an arbitrary step `f : S → S` with `Bool` the only concrete
  carrier.

  What it FALSIFIES — each theorem below asserts that a WRONG stage-4 candidate
  really fails, so the construction cannot quietly assume the right answer:

  - `probe_unguarded_not_unique`: the unguarded self-reference `X = X` has two
    distinct fixed points, so its solution is NOT unique — the limit depends on
    the guess (the pathology the guarded equation must not have).
  - `probe_anti_guarded_head_reads_ahead`: the anti-guarded (future-reading)
    functional's head is a function of the guess one tick AHEAD, and
    `probe_anti_guarded_head_not_determined_by_prefix` strengthens it: after k
    unfolds the head still depends on the guess's entry k, so NO finite prefix
    determines it — the functional is not productive at all.
  - `probe_constant_family_not_presheaf`: the candidate restriction family
    `res n m = tick` for ALL `n m` (including the diagonal) fails the identity
    law — the trap of forgetting `res n n = id`.
  - `probe_stream_not_a_state`: the guarded solution over a non-collapsing tick
    is not any single state — the W3 error ("take the fixpoint as an object of
    CPM itself") refuted on concrete data, not by a comment.

  Positive controls (the things that must NOT be refused): the guarded
  functional's prefixes stabilize one entry per unfold, and its solution is a
  fixed point and is unique.

  Run by `scripts/cpm-check.sh` rule 7 (`lake env lean`).
-/

/-! ## The guarded functional and its iteration -/

/-- The guarded functional: the head is the seed, the tail applies `f` to the
input one tick back. It READS the guess — that is what "guarded" buys. -/
def gStep {S : Type} (f : S → S) (σ : S) (X : Nat → S) : Nat → S
  | 0 => σ
  | t + 1 => f (X t)

/-- `k` unfolds of the guarded functional, from `guess`. -/
def gIter {S : Type} (f : S → S) (σ : S) : Nat → (Nat → S) → Nat → S
  | 0, guess => guess
  | k + 1, guess => gStep f σ (gIter f σ k guess)

/-- The direct (productive) solution: `f` applied `t` times to the seed. -/
def gDirect {S : Type} (f : S → S) (σ : S) : Nat → S
  | 0 => σ
  | t + 1 => f (gDirect f σ t)

/-- The anti-guarded (future-reading) functional: entry `t` reads the input one
tick AHEAD. -/
def futStep {S : Type} (f : S → S) (X : Nat → S) : Nat → S :=
  fun t => f (X (t + 1))

/-- `k` unfolds of the anti-guarded functional. -/
def futIter {S : Type} (f : S → S) : Nat → (Nat → S) → Nat → S
  | 0, guess => guess
  | k + 1, guess => futStep f (futIter f k guess)

/-- `k`-fold iteration of a step, for the anti-guarded head formula. -/
def it {S : Type} (f : S → S) : Nat → S → S
  | 0, x => x
  | k + 1, x => f (it f k x)

/-! ## Positive controls: the guarded functional is productive and unique -/

/-- **Prefix stabilization**: after `k` unfolds, the first `k` entries are the
direct solution's — one entry finalized per unfold, whatever the guess was. -/
theorem probe_prefix_stabilizes {S : Type} (f : S → S) (σ : S) :
    ∀ (k : Nat) (guess : Nat → S) (t : Nat), t < k → gIter f σ k guess t = gDirect f σ t := by
  intro k
  induction k with
  | zero => intro guess t h; exact absurd h (Nat.not_lt_zero t)
  | succ m ih =>
    intro guess t h
    cases t with
    | zero => rfl
    | succ u =>
      have hu : u < m := Nat.lt_of_succ_lt_succ h
      simp only [gIter, gStep, gDirect]
      rw [ih guess u hu]

/-- **Guess-independence**: every entry of the direct solution is reached after
finitely many unfolds from ANY guess. -/
theorem probe_guess_independent {S : Type} (f : S → S) (σ : S) :
    ∀ (guess : Nat → S) (t : Nat), ∃ k, gIter f σ k guess t = gDirect f σ t :=
  fun guess t => ⟨t + 1, probe_prefix_stabilizes f σ (t + 1) guess t (Nat.lt_succ_self t)⟩

/-- **The direct solution IS a fixed point** of the guarded functional. -/
theorem probe_fixpoint {S : Type} (f : S → S) (σ : S) :
    gStep f σ (gDirect f σ) = gDirect f σ := by
  funext t
  cases t with
  | zero => rfl
  | succ u => rfl

/-- **Uniqueness**: any fixed point of the guarded functional IS the direct
solution — the productive solution is unique, not merely one of many. -/
theorem probe_unique {S : Type} (f : S → S) (σ : S) :
    ∀ X : Nat → S, gStep f σ X = X → X = gDirect f σ := by
  intro X hX
  funext t
  induction t with
  | zero =>
    have h0 : gStep f σ X 0 = X 0 := congrFun hX 0
    exact h0.symm
  | succ u ih =>
    have h1 : gStep f σ X (u + 1) = X (u + 1) := congrFun hX (u + 1)
    rw [← h1]
    show f (X u) = f (gDirect f σ u)
    rw [ih]

/-! ## The unguarded equation is REFUTED (non-uniqueness) -/

/-- **The unguarded self-reference `X = X` has two distinct fixed points**: the
identity functional fixes everything, so the "solution" is the guess. -/
theorem probe_unguarded_not_unique :
    ∃ X Y : Nat → Bool, X ≠ Y ∧ (fun Z : Nat → Bool => Z) X = X
      ∧ (fun Z : Nat → Bool => Z) Y = Y := by
  refine ⟨fun _ => true, fun _ => false, ?_, rfl, rfl⟩
  intro h
  have h0 : (true : Bool) = false := congrFun h 0
  exact absurd h0 (by decide)

/-! ## The anti-guarded (future-reading) equation is REFUTED (not productive) -/

/-- **The head reads one tick ahead**: two guesses that agree everywhere except
entry 1 get different first-unfold heads. -/
theorem probe_anti_guarded_head_reads_ahead :
    futStep not (fun _ => true) 0 ≠ futStep not (fun _ => false) 0 := by
  intro h
  exact absurd h (by decide)

/-- The head after `k` unfolds: `f^k` applied to the guess's entry `k`. -/
theorem futIter_entry {S : Type} (f : S → S) (g : Nat → S) :
    ∀ (k t : Nat), futIter f k g t = it f k (g (t + k)) := by
  intro k
  induction k with
  | zero => intro t; rfl
  | succ m ih =>
    intro t
    show f (futIter f m g (t + 1)) = it f (m + 1) (g (t + (m + 1)))
    rw [ih (t + 1)]
    have h : t + 1 + m = t + (m + 1) := by omega
    rw [h]
    rfl

/-- A guess that is `true` exactly at entry `k`. -/
def zguess (k : Nat) : Nat → Bool := fun i => if i = k then true else false

/-- The two iterates of `not` differ at every depth: `not^k true ≠ not^k false`. -/
theorem it_not_ne : ∀ k : Nat, it not k true ≠ it not k false := by
  intro k
  induction k with
  | zero => decide
  | succ m ih =>
    intro h
    have h' : not (it not m true) = not (it not m false) := h
    have h'' : it not m true = it not m false := by
      have := congrArg not h'
      simpa [Bool.not_not] using this
    exact ih h''

/-- **No finite prefix determines the anti-guarded head**: for every `k`, two
guesses agreeing on entries `0..k-1` produce different heads after `k` unfolds
(they differ at entry `k`). So the functional never stabilizes a prefix. -/
theorem probe_anti_guarded_head_not_determined_by_prefix :
    ∀ k : Nat, ∃ g₁ g₂ : Nat → Bool,
      (∀ i, i < k → g₁ i = g₂ i) ∧ futIter not k g₁ 0 ≠ futIter not k g₂ 0 := by
  intro k
  refine ⟨zguess k, fun _ => false, ?_, ?_⟩
  · intro i hi
    have hik : ¬ i = k := by omega
    simp [zguess, hik]
  · rw [futIter_entry, futIter_entry]
    simp only [Nat.zero_add]
    have hk : zguess k k = true := by simp [zguess]
    rw [hk]
    exact it_not_ne k

/-! ## A wrong restriction family is REFUTED (identity law) -/

/-- **`res n m = tick` for ALL `n m` is not a presheaf**: at `n = m` the law
demands the identity, and a tick that moves anything breaks it. -/
theorem probe_constant_family_not_presheaf :
    ∃ x : Bool, (fun _ _ : Nat => not) 0 0 x ≠ (fun x => x) x :=
  ⟨true, by decide⟩

/-! ## The W3 error is REFUTED: the guarded solution is not a state -/

/-- **No single state is the guarded solution** for a non-collapsing tick: the
swap-like `not` gives a stream whose entries 0 and 1 differ, so no `M` equals
it at every tick. Taking the fixpoint as an object of CPM itself (the W3 error)
is therefore refuted on concrete data. -/
theorem probe_stream_not_a_state :
    ¬ ∃ M : Bool, ∀ t : Nat, gDirect not false t = M := by
  intro ⟨M, hM⟩
  have h0 : gDirect not false 0 = M := hM 0
  have h1 : gDirect not false 1 = M := hM 1
  have hbad : (false : Bool) = true := h0.trans h1.symm
  exact absurd hbad (by decide)

/-! ## The probe's own audit

Same net as `Audit.lean`, so a falsifier that started leaning on `sorryAx`
would fail rule 7 instead of quietly becoming evidence. -/
#print axioms probe_prefix_stabilizes
#print axioms probe_guess_independent
#print axioms probe_fixpoint
#print axioms probe_unique
#print axioms probe_unguarded_not_unique
#print axioms probe_anti_guarded_head_reads_ahead
#print axioms futIter_entry
#print axioms it_not_ne
#print axioms probe_anti_guarded_head_not_determined_by_prefix
#print axioms probe_constant_family_not_presheaf
#print axioms probe_stream_not_a_state
