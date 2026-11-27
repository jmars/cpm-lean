/-
  cpm-lean/Bridge.lean — THE Dcare BRIDGE: the serialization count, both sides.

  WHAT THIS FILE IS. The one file in this lane that IMPORTS the calculus
  (`Dcare.Stream`, `Dcare.Phase`). The precedent is `geometry-lean/Geo/Bridge.lean`,
  which imports `Dcare.Phase` + `Dcare.Stream` and reads the calculus through its
  PREBUILT oleans (`LEAN_PATH=/workspace/dcare/lean/.lake/build/lib/lean`, both
  toolchains v4.35.0, `geo-check.sh:18-28`). The calculus is read, never
  modified; `scripts/cpm-check.sh` rule 6 re-verifies `dcare/lean` byte-for-byte.

  WHY IT IS STANDALONE, NOT IN THE LAKE LIBRARY. Gate rule 2 requires the lake
  build to be OFFLINE with ZERO requires — the lane is pure core Lean (no
  mathlib, PLAN.md §2). A lake `require` on dcare would make the library
  path- and network-dependent, so this file sits OUTSIDE the `Cpm` library and
  the gate compiles it standalone (rule 7) with the extended LEAN_PATH, the
  split geometry-lean uses. BECAUSE it is outside the library, rule 5's
  completeness check over `Cpm/*.lean` does NOT cover this file, and rule 4's
  `Audit.lean` is compiled WITHOUT the dcare path so it cannot reference these
  names — that is why this file carries its OWN `#print axioms` block (§4), and
  the gate applies rule 4's allowlist {propext, Quot.sound, Classical.choice} to
  that output. (MEASURED: the imported dcare theorems audit [propext,
  Quot.sound] or fewer, so importing them violates nothing; this file's own
  theorems carry Classical.choice exactly as every other Cpm theorem does,
  through core `Rat`.)

  WHAT IS PROVED, AND WHAT IS NOT (the fence). The two systems are NOT
  identified. `stream` is a Nat-indexed family of matrices in CPM; `chainTyped n`
  is a typed term of the guarded calculus. Nothing here is a functor between
  them, and the paper's fence is explicit that the finitary bridge of §3.5 has
  NO home for `▷`, `fix` or stream (`physical-iso/paper.md` §3.5, "The guarded
  half"), §3.6 naming the missing construction (`quantum guarded domain
  theory`) and its three walls. What IS proved here is that the two INDEPENDENT
  counts meet at the same index `n`:

    * the calculus counts — `Dcare.Serialization.chain_tick_buys_one`
      (`dcare/lean/Dcare/Phase.lean:304`, IMPORTED, not re-proved): over `n`
      unfoldings of the guarded cycle `emissions = laterDepth = n`, the base
      fixpoint contributing ZERO;
    * the denotation counts — this lane's `Cpm/Fixpoint.lean`: the tower's
      `n`-step composite IS the `n`-fold tick application
      (`tower_composite_is_stream`), every arrow is ONE channel, the tick itself
      and never a composite (`one_channel_per_arrow`, from
      `serialization_semantic`), and the seed contributes ZERO applications
      (`cpm_seed_zero`).

  The identification of the tower's levels with the calculus's unfold stages —
  reading `serialization_meets` as a denotation — is [INTERPRETATION] and
  DEFERRED: it is §3.6's open problem itself (W1 higher order, W2 streams +
  dagger, W3 ω-limit structure), and this file asserts nothing about it. A named
  gap is the result; a smoothed claim would not be.

  Labels: [MEASURED] = both halves are theorems and the bridge is the equality
  of their counts; [IMPORTED, not re-proved] = the calculus's own theorem,
  re-exported so this file's reader sees it; [INTERPRETATION] = a reading,
  deferred.
-/
import Dcare.Stream
import Dcare.Phase
import Cpm.Fixpoint

namespace CpmBridge

/-! ## 1. The calculus's side — IMPORTED, not re-proved -/

/-- `[IMPORTED, not re-proved]` The calculus's serialization theorem, CITED BY
NAME: over `n` unfoldings of the guarded cycle, the emissions are exactly the
`▷`-consumptions (`dcare/lean/Dcare/Phase.lean:304`; the proof is dcare's, and
dcare audits it in `dcare/lean/Audit.lean:589`). -/
theorem dcare_serialization (n : Nat) :
    Dcare.Serialization.emissions (Dcare.Serialization.chainTyped n)
      = Dcare.Serialization.laterDepth (Dcare.Serialization.chainTyped n) :=
  Dcare.Serialization.chain_tick_buys_one n

/-- `[IMPORTED, not re-proved]` … and the base fixpoint contributes ZERO: the
count starts at 0, not at 1, because the base's body is suspended behind the
guard (`chain_emissions`, `Phase.lean:289`). -/
theorem dcare_seed_zero :
    Dcare.Serialization.emissions (Dcare.Serialization.chainTyped 0) = 0 :=
  Dcare.Serialization.chain_emissions 0

/-- `[IMPORTED, not re-proved]` The calculus's stream is not empty: a live
knower sustains one (`Dcare.Stream.knower_sustains_stream`, `Stream.lean:91`;
the paper's canonical infinite object, `paper.md` §4.1) — the anti-vacuity
control for the calculus side, as `dephaseChain` is for ours. -/
theorem dcare_stream_inhabited :
    ∃ t, Nonempty (Dcare.Typed [Dcare.Ty.knower] t Dcare.Ty.stream) :=
  Dcare.knower_sustains_stream

/-! ## 2. The denotation's side — this lane's own theorems -/

/-- `[MEASURED]` The seed contributes ZERO applications: the productive
solution's head IS the seed (`Cpm/Fixpoint.lean:294`). -/
theorem cpm_seed_zero (C : Chain) (σ : Mat C.A C.A) : stream C σ 0 = σ := rfl

/-- `[MEASURED]` Every arrow of the tower is ONE channel — the tick itself,
not a composite — however many levels it spans: `serialization_semantic`'s
second clause (`Cpm/Fixpoint.lean:418`), which is this lane's categorical form
of `Dcare.chain_tick_buys_one`. The `n < m` side condition is load-bearing and
is not decoration: on the diagonal the restriction is the identity presentation,
not the tick (the falsifier's `probe_diagonal_is_not_the_tick`). -/
theorem one_channel_per_arrow (C : Chain)
    (hidem : ∀ ρ : Mat C.A C.A,
      chanApply C.basis C.κs C.step (chanApply C.basis C.κs C.step ρ)
        = chanApply C.basis C.κs C.step ρ)
    (n m : Nat) (h : n < m) : (chainP C).res n m = C.step :=
  (serialization_semantic C hidem).2.1 n m h

/-- `[MEASURED]` THE DENOTATION'S COUNT: the tower's `n`-step composite is the
`n`-fold tick application — `n` levels, `n` applications, on the dot. Proved by
induction over the tower with the presheaf law `chainRes_comp` as the step (the
same law the colimit's functoriality uses), so the count is not a definition
read twice: the composite is peeled one level at a time and each level is the
tick. -/
theorem tower_composite_is_stream (C : Chain)
    (hidem : ∀ ρ : Mat C.A C.A,
      chanApply C.basis C.κs C.step (chanApply C.basis C.κs C.step ρ)
        = chanApply C.basis C.κs C.step ρ)
    (σ : Mat C.A C.A) : ∀ (n s : Nat),
    chanApply C.basis C.κs (chainRes C s (s + n)) σ = stream C σ n := by
  intro n
  induction n with
  | zero =>
    intro s
    show chanApply C.basis C.κs (chainRes C s s) σ = σ
    rw [chainRes_self C s]
    exact C.idStep_apply σ
  | succ m ih =>
    intro s
    rw [show s + (m + 1) = s + 1 + m by omega]
    rw [chainRes_comp C hidem s (s + 1) (s + 1 + m) (by omega) (by omega) σ]
    rw [chainRes_off C (by omega : ¬ s = s + 1)]
    show chanApply C.basis C.κs C.step
        (chanApply C.basis C.κs (chainRes C (s + 1) (s + 1 + m)) σ)
      = chanApply C.basis C.κs C.step (stream C σ m)
    rw [ih]

/-! ## 3. The meeting -/

/-- `[MEASURED: an agreement between two proofs]` THE BRIDGE: at the same index
`n`, the denotation's `n`-step composite is the `n`-fold tick application (this
lane's induction over the tower), and the calculus's `n`-unfold chain fires `n`
emissions over `n` `▷` (dcare's induction over the typed chain). Two independent
inductions, one count — the sharp form of "one channel per tick": never zero
(the seed emits nothing, both sides), never two.

WHAT THIS IS NOT. It is not a functor and not a denotation: the INDEX is shared,
the OBJECTS are not. Reading this equality as "the tower denotes the calculus's
stream" is [INTERPRETATION] — §3.6's open problem — and is deferred here. -/
theorem serialization_meets (C : Chain)
    (hidem : ∀ ρ : Mat C.A C.A,
      chanApply C.basis C.κs C.step (chanApply C.basis C.κs C.step ρ)
        = chanApply C.basis C.κs C.step ρ)
    (σ : Mat C.A C.A) (n : Nat) :
    chanApply C.basis C.κs (chainRes C 0 n) σ = stream C σ n
      ∧ Dcare.Serialization.emissions (Dcare.Serialization.chainTyped n) = n
      ∧ Dcare.Serialization.laterDepth (Dcare.Serialization.chainTyped n) = n :=
  ⟨by simpa using tower_composite_is_stream C hidem σ n 0,
   Dcare.Serialization.chain_emissions n,
   Dcare.Serialization.chain_ticks n⟩

/-- `[MEASURED]` ANTI-VACUITY: the bridge instantiates at this lane's CONCRETE
chain — the dephasing tick over `Bool` (`dephaseChain`, `Cpm/Fixpoint.lean:443`),
the same chain whose colimit stage 3 computes. So the meeting is not a statement
about an empty class. -/
theorem serialization_meets_dephase (σ : Mat Bool Bool) (n : Nat) :
    chanApply bitAs bitAs (chainRes dephaseChain 0 n) σ = stream dephaseChain σ n
      ∧ Dcare.Serialization.emissions (Dcare.Serialization.chainTyped n) = n
      ∧ Dcare.Serialization.laterDepth (Dcare.Serialization.chainTyped n) = n :=
  serialization_meets dephaseChain dephaseChain_idem σ n

/-! ## 4. This file's own axiom audit

The gate (`scripts/cpm-check.sh` rule 7) applies rule 4's allowlist to THIS
output: the bridge is outside the lake library, so neither `Audit.lean` (which
compiles without the dcare path) nor rule 5's completeness check over
`Cpm/*.lean` can see these theorems. The imported names are printed too, so the
calculus side's axioms are in the record rather than assumed. -/
#print axioms dcare_serialization
#print axioms dcare_seed_zero
#print axioms dcare_stream_inhabited
#print axioms cpm_seed_zero
#print axioms one_channel_per_arrow
#print axioms tower_composite_is_stream
#print axioms serialization_meets
#print axioms serialization_meets_dephase

end CpmBridge
