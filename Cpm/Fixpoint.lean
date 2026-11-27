/-
  Cpm/Fixpoint.lean — STAGE 4: the guarded fixpoint via ω-chain colimits, in
  the PRESHEAF category.

  THE FENCE (PLAN.md §7, paper.md:209-210, W2/W3). CPM(FdHilb) is
  finite-dimensional by fiat, so the colimit of `⊥ → f(⊥) → f²(⊥) → …` does
  NOT live in CPM itself — taking it there is the W3 error. It lives in
  `[ωᵒᵖ, CPM]`, and what this file builds is exactly that: the colimit of a
  chain is the PRESHEAF whose level `n` is the `n`-th approximant and whose
  restrictions are the chain's maps. Nothing below ever claims a CPM object is
  the colimit; the falsifier (`notes/probes/falsify-fixpoint.{py,lean}`) refutes
  that claim on concrete data before this file was written.

  WHAT IS BUILT, and how far the universal property goes:

  1. `Chain` — the data of a chain of approximants: a FIXED space (the spaces
     of CPM(FdHilb) cannot grow a stream; that is the W3 observation), one tick
     channel at a fixed Kraus index, and a presentation of the identity at the
     same index. `chainRes` is the restriction family the chain generates: the
     identity on the diagonal, the tick off it. `omega_chain_colimit` says that
     family is a PRESHEAF (functoriality), that the ONE-TICK restriction IS the
     tick (the cone the guarded equation reads), and that level `n` is the
     `n`-th approximant.
     HONEST NARROWING: the general colimit machinery is NOT built (PLAN.md §8's
     scope-creep risk). What is stated is (i) existence as an explicit presheaf,
     (ii) the cone property stage 4 uses — the one-tick restriction is the tick
     — and (iii) UNIQUENESS (`colim_unique`): functoriality plus the one-tick
     data FORCE the whole restriction family. That is the universal property in
     the form the guarded fixpoint needs, and no more.

  2. `guardStep` / `stream` — the guarded stream functional of
     `channel-sim/exp_guarded.py` (the W3 shape banked at toy grain, ledger
     #1232), compiled over this lane's own `Mat A A` and `chanApply`: the head
     is the seed, the tail applies the tick to the input one tick back. That is
     the DELAY reading of `▷` (the one that makes the iteration productive), not
     the future reading the falsifier refutes and not stage 3's
     successor-precomposition `shiftP` on presheaves.
     `guarded_fixpoint_unique` is the headline: the guarded equation
     `X = f(▷X)` has the UNIQUE productive solution — guess-independent
     (`guard_guess_independent`), prefix-stabilizing one entry per unfold
     (`guard_prefix_stabilizes`), and forced as a presheaf restriction family
     (`colim_unique`).

  3. `serialization_semantic` — the categorical form of
     `Dcare.chain_tick_buys_one` (`dcare/lean/Dcare/Phase.lean:304`, read-only):
     exactly ONE channel per tick. One unfold applies the tick once; the
     one-tick restriction is one channel; and every longer arrow is one channel
     too, because the tick is idempotent — never zero channels, never two. The
     seed contributes ZERO applications, exactly as dcare's base fixpoint
     contributes zero emissions.

  4. ANTI-FIAT: `dephaseChain` — the concrete chain over `Bool` built from
     stage 3's dephasing/discard family, with its colimit computed
     (`dephase_colim`), the colimit shown to BE the stage-3 tower presheaf
     (`dephase_colim_agrees_tower`), and the fixpoint exhibited level-wise
     (`dephase_stream_stabilizes`: the stream reaches its fixed state after one
     tick, because the tick is idempotent) and proved unique
     (`dephase_fixpoint_unique`).

  The two unguarded pathologies are REFUTED in the falsifier, not here: the
  unguarded self-reference has as many fixed points as guesses, and the
  anti-guarded (future-reading) functional never stabilizes a prefix.
-/
import Cpm.Shift
import Cpm.Tower

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-! ## 1. The chain of approximants and the colimit presheaf -/

/-- **The data of a chain `⊥ → f(⊥) → f²(⊥) → …`** in CPM(FdHilb), presented
for the colimit: a fixed space `A` (the levels do not grow — W3), one tick
channel `step` at Kraus index `κ`, and a presentation `idStep` of the identity
at the SAME index (any Kraus list for the identity will do; the chain carries
its own so no `DecidableEq κ` or non-emptiness of `κs` is needed). -/
structure Chain where
  /-- The space every level lives in. -/
  A : Type
  /-- The basis enumeration. -/
  basis : List A
  /-- Decidable equality, for `matId`. -/
  decEq : DecidableEq A
  /-- The Kraus index of the tick. -/
  κ : Type
  /-- The Kraus list of the tick. -/
  κs : List κ
  /-- The one-tick channel `A → A`. -/
  step : κ → Mat A A
  /-- The tick is a channel. -/
  step_tp : @IsTP κ A A basis κs step decEq
  /-- The identity channel at the tick's index. -/
  idStep : κ → Mat A A
  /-- The identity presentation is a channel. -/
  idStep_tp : @IsTP κ A A basis κs idStep decEq
  /-- ... and it acts as the identity. -/
  idStep_apply : ∀ ρ : Mat A A, chanApply basis κs idStep ρ = ρ

/-- The restriction family the chain generates: the identity on the diagonal,
the tick off it. This is the colimit's restriction system. -/
def chainRes (C : Chain) (n m : Nat) : C.κ → Mat C.A C.A :=
  if n = m then C.idStep else C.step

/-- Every restriction is a channel: the colimit is CPM-valued. -/
theorem chainRes_tp (C : Chain) (n m : Nat) :
    @IsTP C.κ C.A C.A C.basis C.κs (chainRes C n m) C.decEq := by
  unfold chainRes
  by_cases h : n = m
  · rw [ite_eq_left h]; exact C.idStep_tp
  · rw [ite_eq_right h]; exact C.step_tp

/-- The diagonal restriction is the identity presentation. -/
theorem chainRes_self (C : Chain) (n : Nat) : chainRes C n n = C.idStep := by
  unfold chainRes
  rw [ite_eq_left rfl]

/-- An off-diagonal restriction is the tick. -/
theorem chainRes_off (C : Chain) {n m : Nat} (h : ¬ n = m) : chainRes C n m = C.step := by
  unfold chainRes
  rw [ite_eq_right h]

/-- The identity presentation composed before anything changes nothing. -/
theorem idStep_comp (C : Chain) (K : C.κ → Mat C.A C.A) (ρ : Mat C.A C.A) :
    chanApply C.basis C.κs C.idStep (chanApply C.basis C.κs K ρ)
      = chanApply C.basis C.κs K ρ :=
  C.idStep_apply (chanApply C.basis C.κs K ρ)

/-- **The presheaf law of the colimit's restriction family**: four cases, the
`tick/tick` one being the tick's IDEMPOTENCE — which is why `hidem` is a
hypothesis and not a convenience. -/
theorem chainRes_comp (C : Chain)
    (hidem : ∀ ρ : Mat C.A C.A,
      chanApply C.basis C.κs C.step (chanApply C.basis C.κs C.step ρ)
        = chanApply C.basis C.κs C.step ρ)
    (n m k : Nat) (h1 : n ≤ m) (h2 : m ≤ k) (ρ : Mat C.A C.A) :
    chanApply C.basis C.κs (chainRes C n k) ρ
      = chanApply C.basis C.κs (chainRes C n m)
          (chanApply C.basis C.κs (chainRes C m k) ρ) := by
  by_cases hnm : n = m
  · subst m
    by_cases hnk : n = k
    · subst k
      rw [chainRes_self C n]
      exact (idStep_comp C C.idStep ρ).symm
    · rw [chainRes_off C hnk, chainRes_self C n]
      exact (idStep_comp C C.step ρ).symm
  · by_cases hmk : m = k
    · subst k
      rw [chainRes_off C hnm, chainRes_self C m, C.idStep_apply]
    · rw [chainRes_off C (by omega : ¬ n = k), chainRes_off C hnm, chainRes_off C hmk]
      exact (hidem ρ).symm

/-- **The colimit presheaf**: level `n` is the `n`-th approximant, the
restrictions are the chain's maps. -/
def chainP (C : Chain) : Presheaf where
  obj _ := C.A
  basis _ := C.basis
  decEq _ := C.decEq
  κ := C.κ
  κs := C.κs
  res := chainRes C
  res_tp := chainRes_tp C

/-- **`omega_chain_colimit`** — the colimit of the chain, built concretely as an
explicit presheaf (no general colimit machinery):

(a) the restriction family IS a presheaf (functoriality, `chainRes_comp`);
(b) the ONE-TICK restriction IS the chain's tick — the cone property the
    guarded equation reads (`X`'s one-tick read is `f`);
(c) level `n` is the `n`-th approximant, `A` itself.

The universal property goes no further than this plus `colim_unique` below;
that narrowing is stated in the header rather than papered over. -/
theorem omega_chain_colimit (C : Chain)
    (hidem : ∀ ρ : Mat C.A C.A,
      chanApply C.basis C.κs C.step (chanApply C.basis C.κs C.step ρ)
        = chanApply C.basis C.κs C.step ρ) :
    IsPresheaf (chainP C)
      ∧ (∀ n : Nat, (chainP C).res n (n + 1) = C.step)
      ∧ (∀ n : Nat, (chainP C).obj n = C.A) :=
  ⟨⟨fun n ρ => by
      show chanApply C.basis C.κs (chainRes C n n) ρ = ρ
      rw [chainRes_self C n]
      exact C.idStep_apply ρ,
    fun n m k h1 h2 ρ => chainRes_comp C hidem n m k h1 h2 ρ⟩,
   fun n => chainRes_off C (by omega),
   fun n => rfl⟩

/-! ## The presheaf law as a predicate on a fixed space, and UNIQUENESS

The law below is the same statement as `IsPresheaf (chainP C)`, written for a
restriction FAMILY over the fixed space `A` so that uniqueness can quantify over
families without dependent casts. `chainP_isPresheaf` is it, transported. -/

/-- The presheaf law for a restriction family over a fixed space. -/
def IsResLaw (A : Type) (basis : List A) (κ : Type) (κs : List κ)
    (r : (n m : Nat) → κ → Mat A A) : Prop :=
  (∀ (n : Nat) (ρ : Mat A A), chanApply basis κs (r n n) ρ = ρ)
    ∧ (∀ (n m k : Nat), n ≤ m → m ≤ k → ∀ ρ : Mat A A,
        chanApply basis κs (r n k) ρ
          = chanApply basis κs (r n m) (chanApply basis κs (r m k) ρ))

/-- The colimit's restriction family satisfies the law. -/
theorem chainRes_law (C : Chain)
    (hidem : ∀ ρ : Mat C.A C.A,
      chanApply C.basis C.κs C.step (chanApply C.basis C.κs C.step ρ)
        = chanApply C.basis C.κs C.step ρ) :
    IsResLaw C.A C.basis C.κ C.κs (chainRes C) :=
  ⟨fun n ρ => by rw [chainRes_self C n]; exact C.idStep_apply ρ,
   fun n m k h1 h2 ρ => chainRes_comp C hidem n m k h1 h2 ρ⟩

/-- `chainP` is a presheaf — `omega_chain_colimit`'s first conjunct, read as the
fixed-space law (they are the same statement). -/
theorem chainP_isPresheaf (C : Chain)
    (hidem : ∀ ρ : Mat C.A C.A,
      chanApply C.basis C.κs C.step (chanApply C.basis C.κs C.step ρ)
        = chanApply C.basis C.κs C.step ρ) :
    IsPresheaf (chainP C) :=
  chainRes_law C hidem

/-- **The family is FORCED**: by induction on the gap, functoriality plus the
one-tick data determine `r n (n + k)` completely — the colimit has no freedom
left once its tick is fixed. -/
theorem colim_unique_gap (C : Chain)
    (hidem : ∀ ρ : Mat C.A C.A,
      chanApply C.basis C.κs C.step (chanApply C.basis C.κs C.step ρ)
        = chanApply C.basis C.κs C.step ρ)
    (r : (n m : Nat) → C.κ → Mat C.A C.A)
    (hlaw : IsResLaw C.A C.basis C.κ C.κs r)
    (hone : ∀ n : Nat, r n (n + 1) = C.step) :
    ∀ (n k : Nat) (ρ : Mat C.A C.A),
      chanApply C.basis C.κs (r n (n + k)) ρ
        = chanApply C.basis C.κs (chainRes C n (n + k)) ρ := by
  intro n k
  induction k with
  | zero =>
    intro ρ
    have h := hlaw.1 n ρ
    show chanApply C.basis C.κs (r n n) ρ = chanApply C.basis C.κs (chainRes C n n) ρ
    rw [chainRes_self C n, C.idStep_apply]
    exact h
  | succ k ih =>
    intro ρ
    rw [show n + (k + 1) = (n + k) + 1 from rfl]
    rw [hlaw.2 n (n + k) ((n + k) + 1) (Nat.le_add_right n k) (Nat.le_succ (n + k)) ρ]
    rw [hone (n + k)]
    rw [ih (chanApply C.basis C.κs C.step ρ)]
    rw [chainRes_off C (by omega : ¬ n = (n + k) + 1)]
    by_cases hnk : n = n + k
    · rw [← hnk, chainRes_self C n, C.idStep_apply]
    · rw [chainRes_off C hnk]
      exact hidem ρ

/-- **`colim_unique`** — the universal property in the form stage 4 uses: any
law-abiding restriction family with the colimit's one-tick maps IS the colimit's
family, at every arrow. Stated as a `ChanEq` (action equality), because a Kraus
list is not a canonical presentation of its map — the discipline
`Cpm/Presheaf.lean`'s `ChanEq` names. -/
theorem colim_unique (C : Chain)
    (hidem : ∀ ρ : Mat C.A C.A,
      chanApply C.basis C.κs C.step (chanApply C.basis C.κs C.step ρ)
        = chanApply C.basis C.κs C.step ρ)
    (r : (n m : Nat) → C.κ → Mat C.A C.A)
    (hlaw : IsResLaw C.A C.basis C.κ C.κs r)
    (hone : ∀ n : Nat, r n (n + 1) = C.step) :
    ∀ (n m : Nat), n ≤ m → ChanEq C.basis C.κs (r n m) C.κs (chainRes C n m) := by
  intro n m hle
  obtain ⟨k, hk⟩ := Nat.le.dest hle
  rw [← hk]
  exact colim_unique_gap C hidem r hlaw hone n k

/-! ## 2. The guarded stream functional and its unique productive solution -/

/-- **The guarded stream functional** — the equation `X = ⟨σ, f(▷X)⟩`: the head
is the seed, and the tail applies the tick to the input ONE TICK BACK, i.e. with
`▷` the DELAY (`exp_guarded.py`'s `shift`: `(▷X) (t+1) = X t`). It READS the
guess — that is what "guarded" buys, and what makes the solution unique.

WHICH `▷`: the delay, not the future reading. The FUTURE reading
`(▷X) t = X (t+1)` is the anti-guarded pathology the falsifier refutes (its head
is never determined by a finite prefix). Stage 3's `shiftP`/`LevelFam.shift` is
precomposition with the successor on PRESHEAVES — a different object; the
guarded fixpoint needs the delay, and the two must not be confused. -/
def guardStep (C : Chain) (σ : Mat C.A C.A) (X : Nat → Mat C.A C.A) : Nat → Mat C.A C.A
  | 0 => σ
  | t + 1 => chanApply C.basis C.κs C.step (X t)

/-- `k` unfolds of the guarded functional, from `guess`. -/
def guardIter (C : Chain) (σ : Mat C.A C.A) : Nat → (Nat → Mat C.A C.A) → Nat → Mat C.A C.A
  | 0, guess => guess
  | k + 1, guess => guardStep C σ (guardIter C σ k guess)

/-- The productive solution: the tick applied `t` times to the seed. -/
def stream (C : Chain) (σ : Mat C.A C.A) : Nat → Mat C.A C.A
  | 0 => σ
  | t + 1 => chanApply C.basis C.κs C.step (stream C σ t)

/-- **Prefix stabilization**: after `k` unfolds, the first `k` entries are the
productive solution's — ONE entry finalized per unfold, whatever the guess was. -/
theorem guard_prefix_stabilizes (C : Chain) (σ : Mat C.A C.A) :
    ∀ (k : Nat) (guess : Nat → Mat C.A C.A) (t : Nat), t < k →
      guardIter C σ k guess t = stream C σ t := by
  intro k
  induction k with
  | zero => intro guess t h; exact absurd h (Nat.not_lt_zero t)
  | succ m ih =>
    intro guess t h
    cases t with
    | zero => rfl
    | succ u =>
      have hu : u < m := Nat.lt_of_succ_lt_succ h
      simp only [guardIter, guardStep, stream]
      rw [ih guess u hu]

/-- **Guess-independence**: every entry of the solution is reached after
finitely many unfolds from ANY guess. -/
theorem guard_guess_independent (C : Chain) (σ : Mat C.A C.A) :
    ∀ (guess : Nat → Mat C.A C.A) (t : Nat),
      ∃ k, guardIter C σ k guess t = stream C σ t :=
  fun guess t => ⟨t + 1, guard_prefix_stabilizes C σ (t + 1) guess t (Nat.lt_succ_self t)⟩

/-- **The productive solution IS a fixed point** of the guarded functional. -/
theorem guard_fixpoint (C : Chain) (σ : Mat C.A C.A) :
    guardStep C σ (stream C σ) = stream C σ := by
  funext t
  cases t with
  | zero => rfl
  | succ u => rfl

/-- **Uniqueness of the fixed point**: any fixed point of the guarded functional
IS the productive solution. -/
theorem guard_fixpoint_unique (C : Chain) (σ : Mat C.A C.A) :
    ∀ X : Nat → Mat C.A C.A, guardStep C σ X = X → X = stream C σ := by
  intro X hX
  funext t
  induction t with
  | zero =>
    have h0 : guardStep C σ X 0 = X 0 := congrFun hX 0
    exact h0.symm
  | succ u ih =>
    have h1 : guardStep C σ X (u + 1) = X (u + 1) := congrFun hX (u + 1)
    rw [← h1]
    show chanApply C.basis C.κs C.step (X u)
      = chanApply C.basis C.κs C.step (stream C σ u)
    rw [ih]

/-- **The stream stabilizes after one tick**: with an idempotent tick, the
`j`-fold composite is the tick, so the productive solution's tail is constant —
the level-wise computation the colimit is supposed to make possible. This is the
general form of `serialization_semantic`'s "never two channels per tick". -/
theorem stream_stabilizes (C : Chain)
    (hidem : ∀ ρ : Mat C.A C.A,
      chanApply C.basis C.κs C.step (chanApply C.basis C.κs C.step ρ)
        = chanApply C.basis C.κs C.step ρ)
    (σ : Mat C.A C.A) (t : Nat) :
    stream C σ (t + 1) = chanApply C.basis C.κs C.step σ := by
  induction t with
  | zero => rfl
  | succ m ih =>
    show chanApply C.basis C.κs C.step (stream C σ (m + 1))
      = chanApply C.basis C.κs C.step σ
    rw [ih, hidem σ]

/-- **`guarded_fixpoint_unique`** — THE W3 SHAPE, as a compiled theorem: the
guarded equation `X = f(▷X)` has the unique productive solution.

(a) any fixed point of the guarded functional is the productive solution
    (`guard_fixpoint_unique` — the equation reads the stream one tick later, so
    the recursion is well founded and the guess is eliminated);
(b) that solution is guess-INDEPENDENT (`guard_guess_independent`);
(c) it is PREFIX-STABILIZING, one entry per unfold (`guard_prefix_stabilizes`);
(d) at the presheaf level, the one-tick restriction is the tick
    (`omega_chain_colimit`) and the whole restriction family is FORCED by the
    law plus that data (`colim_unique`).

The unguarded self-reference and the anti-guarded (future-reading) functional
are the two pathologies this shape must NOT have, and both are refuted on
concrete data in `notes/probes/falsify-fixpoint.{py,lean}`. -/
theorem guarded_fixpoint_unique (C : Chain)
    (hidem : ∀ ρ : Mat C.A C.A,
      chanApply C.basis C.κs C.step (chanApply C.basis C.κs C.step ρ)
        = chanApply C.basis C.κs C.step ρ) :
    (∀ (σ : Mat C.A C.A) (X : Nat → Mat C.A C.A),
        guardStep C σ X = X → X = stream C σ)
      ∧ (∀ (σ : Mat C.A C.A) (guess : Nat → Mat C.A C.A) (t : Nat),
          ∃ k, guardIter C σ k guess t = stream C σ t)
      ∧ (∀ (σ : Mat C.A C.A) (k : Nat) (guess : Nat → Mat C.A C.A) (t : Nat),
          t < k → guardIter C σ k guess t = stream C σ t)
      ∧ (∀ n : Nat, (chainP C).res n (n + 1) = C.step)
      ∧ (∀ (r : (n m : Nat) → C.κ → Mat C.A C.A),
          IsResLaw C.A C.basis C.κ C.κs r →
          (∀ n : Nat, r n (n + 1) = C.step) →
          ∀ (n m : Nat), n ≤ m → ChanEq C.basis C.κs (r n m) C.κs (chainRes C n m)) :=
  ⟨fun σ X hX => guard_fixpoint_unique C σ X hX,
   fun σ guess t => guard_guess_independent C σ guess t,
   fun σ k guess t h => guard_prefix_stabilizes C σ k guess t h,
   fun n => chainRes_off C (by omega),
   fun r hlaw hone n m hle => colim_unique C hidem r hlaw hone n m hle⟩

/-! ## 3. Serialization: exactly one channel per tick -/

/-- **`serialization_semantic`** — the categorical form of
`Dcare.chain_tick_buys_one` (`dcare/lean/Dcare/Phase.lean:304`, read-only): the
denotation applies exactly ONE channel per tick.

(a) the one-tick restriction is the tick — one channel, not a composite;
(b) every longer arrow is ONE channel too, because the tick is idempotent: the
    `j`-fold composite is presented by the same tick (`stream_stabilizes` is the
    same fact on the iteration), so the count never becomes `j` channels at one
    arrow (without idempotence it would have to be a `j`-factor Kraus list — the
    falsifier's F5 measures exactly that);
(c) one unfold applies the tick exactly once (the recursion step);
(d) the seed is the head, contributing ZERO applications — dcare's base
    fixpoint contributes zero emissions for the same reason.

The count is therefore ticks == applications at every scale, never zero and
never two. -/
theorem serialization_semantic (C : Chain)
    (hidem : ∀ ρ : Mat C.A C.A,
      chanApply C.basis C.κs C.step (chanApply C.basis C.κs C.step ρ)
        = chanApply C.basis C.κs C.step ρ) :
    (∀ n : Nat, (chainP C).res n (n + 1) = C.step)
      ∧ (∀ (n m : Nat), n < m → (chainP C).res n m = C.step)
      ∧ (∀ (σ : Mat C.A C.A) (t : Nat),
          stream C σ (t + 1) = chanApply C.basis C.κs C.step (stream C σ t))
      ∧ (∀ n : Nat, (chainP C).obj n = C.A)
      ∧ (∀ (σ : Mat C.A C.A) (t : Nat),
          stream C σ (t + 1) = chanApply C.basis C.κs C.step σ) :=
  ⟨fun n => chainRes_off C (by omega),
   fun n m h => chainRes_off C (by omega),
   fun σ t => rfl,
   fun n => rfl,
   fun σ t => stream_stabilizes C hidem σ t⟩

/-! ## 4. ANTI-FIAT: the concrete chain over `Bool`, its colimit and its fixpoint

The chain is stage 3's tower family (`Cpm/Tower.lean`): the dephasing/readout
tick `ρ ↦ diag ρ` at every level, the identity presented at the same Kraus
index (`idBitOps`). Its colimit is therefore a presheaf this lane can compute,
and — the cross-check — it IS the stage-3 tower presheaf. -/

/-- The concrete chain: the dephasing tick, over the two-element basis. -/
def dephaseChain : Chain where
  A := Bool
  basis := bitAs
  decEq := inferInstance
  κ := Bool
  κs := bitAs
  step := dephaseOps
  step_tp := dephase_tp
  idStep := idBitOps
  idStep_tp := idBitOps_tp
  idStep_apply := chanApply_idBitOps

/-- The tick is idempotent — the hypothesis the colimit law needs, reused from
stage 3 rather than re-proved. -/
theorem dephaseChain_idem (ρ : Mat Bool Bool) :
    chanApply bitAs bitAs dephaseOps (chanApply bitAs bitAs dephaseOps ρ)
      = chanApply bitAs bitAs dephaseOps ρ :=
  dephase_idem ρ

/-- **The colimit is computed**: the dephase chain's restriction family is a
presheaf on ω. -/
theorem dephase_colim : IsPresheaf (chainP dephaseChain) :=
  (omega_chain_colimit dephaseChain dephase_idem).1

/-- **... and it IS the stage-3 tower presheaf**: the colimit of the chain is
the same restriction family `Cpm/Tower.lean` built directly — the two
constructions agree at every arrow. -/
theorem dephase_colim_agrees_tower (n m : Nat) (ρ : Mat Bool Bool) :
    chanApply bitAs bitAs (chainRes dephaseChain n m) ρ
      = chanApply bitAs bitAs (towerRes n m) ρ :=
  rfl

/-- **The W3 fence, at the instance**: every level of the colimit is the SAME
finite space. Nothing grows a space, so the colimit is a presheaf on ω and never
an object of CPM — the error this stage exists to avoid. -/
theorem dephase_colim_levels_constant (n : Nat) : (chainP dephaseChain).obj n = Bool :=
  rfl

/-- The concrete seed `|0⟩⟨0|`. -/
def seedBits : Mat Bool Bool :=
  fun a a' => if a = true then (if a' = true then C.one else C.zero) else C.zero

/-- **The fixpoint is exhibited level-wise**: the dephase stream reaches its
fixed state after ONE tick and stays there — `stream (t+1) = tick(seed)` for
every `t`. This is the concrete computation the colimit is supposed to make, not
a promise that it can be made. -/
theorem dephase_stream_stabilizes (t : Nat) :
    stream dephaseChain seedBits (t + 1)
      = chanApply bitAs bitAs dephaseOps seedBits :=
  stream_stabilizes dephaseChain dephase_idem seedBits t

/-- The exhibited stream is a fixed point of the concrete guarded functional. -/
theorem dephase_fixpoint_is_fixpoint :
    guardStep dephaseChain seedBits (stream dephaseChain seedBits)
      = stream dephaseChain seedBits :=
  guard_fixpoint dephaseChain seedBits

/-- ... and it is the UNIQUE one: every fixed point of the concrete guarded
functional is that stream. -/
theorem dephase_fixpoint_unique :
    ∀ X : Nat → Mat Bool Bool,
      guardStep dephaseChain seedBits X = X → X = stream dephaseChain seedBits :=
  fun X hX => guard_fixpoint_unique dephaseChain seedBits X hX
