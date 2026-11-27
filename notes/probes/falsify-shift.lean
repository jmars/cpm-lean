/-
  The STAGE-3 falsifier (PLAN.md §8: "the shift/dagger orientation is the named
  risk"), committed BEFORE the stage-3 construction runs.

  Every claim below is a COMPUTATION over the literal two-element enumeration
  `[true, false]` of `Bool`, on 0/1 entries only: core `Rat`'s operations are
  `@[irreducible]`, so the kernel cannot evaluate a concrete rational (MEASURED,
  stage 1), and the numbers that need rational arithmetic live in the Python
  half of this falsifier (`falsify-presheaf.py`).

  What it FALSIFIES — each theorem below asserts that a WRONG stage-3 candidate
  really fails on concrete data:

  - `probe_swap_tick_not_idempotent`: the swap is not idempotent, so a
    "Hadamard tick at every step" restriction family is NOT a presheaf (the
    trap: `res n m = tick if n ≠ m else id` is functorial only for an
    IDEMPOTENT tick). This is the mistake this stage could have made.
  - `probe_noncommuting_candidate_refused`: a candidate natural transformation
    that does not commute with the tick fails the naturality square — so
    naturality is not vacuous.
  - `probe_daggered_discard_tp_sum`: the daggered discard tower's TP sum is
    `2|0⟩⟨0|`, not the identity: NO daggered level is a channel, which is the
    measured contravariance (ledger #1088/#1226) in its compiled form. The
    FORWARD guardedness square for the daggered family therefore is not a
    square of channels at all.
  - `probe_forward_orientation_false`: the forward orientation of the dagger
    law `(AB)† = B†A†` is FALSE at an entry where the transposed one holds —
    the orientation fence of PLAN.md §7, re-checked at the stage-3 objects.

  Positive controls (the things that must NOT be refused): the dephasing tick
  is idempotent, and the discard tower is a TP channel.

  Run by `scripts/cpm-check.sh` rule 7 (`lake env lean`), from /tmp only.
-/
import Cpm

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-- The literal two-element enumeration (not `List.finRange`, see the header). -/
def pAs : List Bool := [true, false]

/-- The dephasing / `readout` channel `|c⟩⟨c|`: TP, unital and IDEMPOTENT. -/
def pDephase : Bool → Mat Bool Bool :=
  fun c a a' => C.mul (if a = c then C.one else C.zero) (if a' = c then C.one else C.zero)

/-- The all-ones matrix — dephasing sends it to the identity. -/
def pAll : Mat Bool Bool := fun _ _ => C.one

/-- `|0⟩⟨0|` — a matrix a non-idempotent tick moves. -/
def pDiag0 : Mat Bool Bool :=
  fun a a' => if a = true then (if a' = true then C.one else C.zero) else C.zero

/-- `|0⟩⟨1|` — the coherence dephasing kills. -/
def pCoh : Mat Bool Bool :=
  fun a a' => if a = true then (if a' = false then C.one else C.zero) else C.zero

/-- `[[1,1],[0,0]]`: a CP map that does not commute with the dephasing tick. -/
def pK : Mat Bool Bool :=
  fun a a' => if a = true then C.one else C.zero

macro "psimp" : tactic =>
  `(tactic| simp [pAs, pDephase, pAll, pDiag0, pCoh, pK, bitSwapOps, mcomp, dagger,
      matId, chanApply, msuml, kSandwich, sumL, tpSum, traceOutOps, chanDaggerOps,
      kronElems, List.map_cons, List.map_nil, sumL_cons, sumL_nil, conj_delta, mul_delta,
      List.flatMap_cons, List.flatMap_nil,
      C.conj_one, C.conj_zero, C.mul_one, C.one_mul, C.mul_zero, C.zero_mul,
      C.add_zero, C.zero_add])

/-! ## The tick must be idempotent to be a presheaf restriction -/

/-- **Positive control**: the dephasing tick IS idempotent — `Φ∘Φ = Φ` — which
is exactly the property `res n m = tick if n ≠ m else id` needs. -/
theorem probe_dephasing_tick_idempotent :
    chanApply pAs pAs pDephase (chanApply pAs pAs pDephase pAll)
      = chanApply pAs pAs pDephase pAll := by
  funext a a'
  cases a <;> cases a' <;> psimp

/-- **The trap, refuted**: the swap tick is NOT idempotent, so the same
restriction family built on it fails the presheaf law at `(n,m,k) = (0,1,2)`:
`res 0 2 = swap` but `res 0 1 ∘ res 1 2 = swap ∘ swap = id`. -/
theorem probe_swap_tick_not_idempotent :
    chanApply pAs [()] bitSwapOps (chanApply pAs [()] bitSwapOps pDiag0) true true
      ≠ chanApply pAs [()] bitSwapOps pDiag0 true true := by
  psimp
  decide

/-! ## Naturality refuses a non-commuting candidate -/

/-- **A non-commuting candidate is refused for naturality**: `pK` does not
commute with the dephasing tick, so no constant `pK` family is a natural
transformation — the square fails at `|0⟩⟨1|`, entry `(true,true)`. -/
theorem probe_noncommuting_candidate_refused :
    chanApply pAs pAs pDephase (chanApply pAs [()] (fun _ => pK) pCoh) true true
      ≠ chanApply pAs [()] (fun _ => pK) (chanApply pAs pAs pDephase pCoh) true true := by
  psimp
  decide

/-! ## The measured contravariance, in its compiled form -/

/-- **No daggered level of the discard tower is a channel**: its TP sum entry
`(true,true)` is `1+1`, not `1`. The dagger of a TP channel is unital, and the
discard tower is not unital (`chan_dagger_tp_iff_unital`), so the forward
guardedness square for the daggered family is not a square of channels. -/
theorem probe_daggered_discard_tp_sum :
    tpSum (kronElems pAs pAs) pAs (chanDaggerOps (traceOutOps Bool Bool)) true true
      = C.add C.one C.one := by
  psimp

/-- ... and that entry is not the identity's, so the failure is real and not a
presentation artefact. -/
theorem probe_daggered_discard_not_tp :
    tpSum (kronElems pAs pAs) pAs (chanDaggerOps (traceOutOps Bool Bool)) true true
      ≠ matId Bool true true := by
  psimp
  exact one_add_one_ne_one

/-- **Positive control**: the tower's own levels ARE channels (the discard
tower is TP at every level) — the asymmetry is the dagger's, not the tower's. -/
theorem probe_discard_tower_tp :
    IsTP pAs pAs (traceOutOps Bool Bool) :=
  bit_trace_out_tp

/-! ## The orientation fence, re-checked at the stage-3 objects -/

/-- The dagger law holds in the TRANSPOSED orientation at an entry. -/
theorem probe_contravariant_orientation :
    dagger (mcomp pAs (bitSwapOps ()) pK) true false
      = mcomp pAs (dagger pK) (dagger (bitSwapOps ())) true false := by
  psimp

/-- ... and the FORWARD orientation `(AB)† = A†B†` is FALSE at that same entry:
PLAN.md §7's fence, re-measured rather than smoothed. -/
theorem probe_forward_orientation_false :
    dagger (mcomp pAs (bitSwapOps ()) pK) true false
      ≠ mcomp pAs (dagger (bitSwapOps ())) (dagger pK) true false := by
  psimp
  decide

/-! ## The probe's own audit

Same net as `Audit.lean`, so a falsifier that started leaning on `sorryAx`
would fail rule 7 instead of quietly becoming evidence. -/
#print axioms probe_dephasing_tick_idempotent
#print axioms probe_swap_tick_not_idempotent
#print axioms probe_noncommuting_candidate_refused
#print axioms probe_daggered_discard_tp_sum
#print axioms probe_daggered_discard_not_tp
#print axioms probe_discard_tower_tp
#print axioms probe_contravariant_orientation
#print axioms probe_forward_orientation_false
