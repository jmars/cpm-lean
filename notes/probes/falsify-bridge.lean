/-
  The BRIDGE falsifier (`cpm-lean/Bridge.lean`) — the red arm.

  Written to go RED, and run by `scripts/cpm-check.sh` rule 7 WITH dcare's
  oleans on LEAN_PATH (this is the one probe that may see dcare; every other
  probe under `notes/probes/` is compiled dcare-free, and the gate keeps that
  split). Each theorem below asserts that a WRONG count or orientation — a
  near-miss of the bridge statement `CpmBridge.serialization_meets` — really
  FAILS, so the bridge cannot quietly be read as one of them:

  - `probe_seed_does_not_emit`: the base fixpoint contributes ZERO, not one
    (the mutation `emissions (chainTyped 0) = 1`);
  - `probe_count_is_not_plus_one`: `n` unfolds fire `n`, not `n+1`;
  - `probe_orientation_is_not_swapped`: `laterDepth = emissions + 1` is false —
    the count is not off by one in the other orientation;
  - `probe_off_by_one_tick`: `emissions n = laterDepth (n+1)` is false — the two
    measures are read at the SAME index, which is the bridge's whole point;
  - `probe_diagonal_is_not_the_tick`: the tower's family is NOT `res n m = tick`
    for every pair — on the diagonal it is the identity presentation, so
    `one_channel_per_arrow`'s `n < m` side condition is load-bearing;
  - `probe_seed_is_not_a_tick`: the solution's head is the seed, not one tick
    application, so the count starts at zero on the denotation side too.

  MEASURED mutation tests (in /tmp, recorded in the result node): flipping
  `n+1` to `n` in `probe_count_is_not_plus_one`, or `chainRes C 0 0` to
  `chainRes C 0 1` in `probe_diagonal_is_not_the_tick`, makes the file RED — so
  these are refutations of specific near-misses, not vacuous negations.
-/
import Dcare.Stream
import Dcare.Phase
import Cpm.Fixpoint

/-! ## The calculus side: the count is `n`, and it starts at zero -/

/-- `[MEASURED refutation]` The base fixpoint emits NOTHING: the mutation
"one emission at the base" is false. -/
theorem probe_seed_does_not_emit :
    ¬ (Dcare.Serialization.emissions (Dcare.Serialization.chainTyped 0) = 1) := by
  intro h
  rw [Dcare.Serialization.chain_emissions] at h
  omega

/-- `[MEASURED refutation]` The count is `n`, not `n + 1` — refuted at `n = 0`,
so the wrong count cannot be patched by an offset that only shows up late. -/
theorem probe_count_is_not_plus_one :
    ¬ (∀ n : Nat,
        Dcare.Serialization.emissions (Dcare.Serialization.chainTyped n) = n + 1) := by
  intro h
  have h0 := h 0
  rw [Dcare.Serialization.chain_emissions] at h0
  omega

/-- `[MEASURED refutation]` The orientation is not swapped: `laterDepth` is not
`emissions + 1`. (It is not a general inequality either — dcare's own
`not_emissions_le_laterDepth` shows the converse fails for `extract`, which is
why the equality is a fact about the UNFOLDING and not about firing.) -/
theorem probe_orientation_is_not_swapped :
    ¬ (∀ n : Nat,
        Dcare.Serialization.laterDepth (Dcare.Serialization.chainTyped n)
          = Dcare.Serialization.emissions (Dcare.Serialization.chainTyped n) + 1) := by
  intro h
  have h0 := h 0
  rw [Dcare.Serialization.chain_ticks, Dcare.Serialization.chain_emissions] at h0
  omega

/-- `[MEASURED refutation]` The two measures are read at the SAME index: reading
`laterDepth` one tick ahead breaks the count. -/
theorem probe_off_by_one_tick :
    ¬ (∀ n : Nat,
        Dcare.Serialization.emissions (Dcare.Serialization.chainTyped n)
          = Dcare.Serialization.laterDepth (Dcare.Serialization.chainTyped (n + 1))) := by
  intro h
  have h0 := h 0
  rw [Dcare.Serialization.chain_emissions, Dcare.Serialization.chain_ticks] at h0
  omega

/-! ## The denotation side: one channel per arrow, and the seed is not a tick -/

/-- `[MEASURED refutation]` The near-miss family `res n m = tick` for EVERY
pair — the trap of dropping the diagonal — is not this chain's: on the diagonal
the restriction is the identity presentation (`chainRes_self`), so on any chain
whose identity presentation is not its tick the near-miss family fails. This is
what makes `one_channel_per_arrow`'s `n < m` side condition load-bearing. -/
theorem probe_diagonal_is_not_the_tick (C : Chain) (h : C.idStep ≠ C.step) :
    chainRes C 0 0 ≠ C.step := by
  intro hc
  exact h (by rw [← chainRes_self C 0]; exact hc)

/-- `[MEASURED refutation]` The solution's head is the SEED, not one tick
application: the near-miss "the seed buys one" is false for any seed the tick
moves. -/
theorem probe_seed_is_not_a_tick (C : Chain) (σ : Mat C.A C.A)
    (h : chanApply C.basis C.κs C.step σ ≠ σ) :
    ¬ (stream C σ 0 = chanApply C.basis C.κs C.step σ) := by
  intro hc
  rw [show stream C σ 0 = σ from rfl] at hc
  exact h hc.symm
