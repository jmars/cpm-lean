# cpm-lean — the CPM(FdHilb) lane plan

stage=plan (w280, 2026-11-27). Implements `handoff-cpm-lane-ctx`. Unit: plan-only —
the only file this unit commits is `cpm-lean/PLAN.md` (gate: `git diff --stat main..HEAD`
shows only that file). No library Lean code is written here; all Lean evidence below
comes from spikes run in `/tmp` only (Lean 4.35.0 installed via elan in the planning
container, commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`, identical to
`dcare/lean/lean-toolchain:1` and `geometry-lean/lean-toolchain:1`).

Label discipline: **MEASURED** = ran or read on this tree/session; **INTERPRETATION** =
reading of code; **PROJECTION** = prediction nothing here exercises.

## 1. Goal and unit

Design the new `cpm-lean` lane: a runnable CPM(FdHilb) in Lean 4.35 that attacks QGDT
walls W1 (higher order) / W2 (streams + dagger) and makes Q1–Q3 poseable, ending the
spin-by-fiat refusal (`handoff-qgdt-plan` §1: an abstract QGDT-0 interface with no
runnable instance is a definition that cannot fail). QGDT target per
`physical-iso/paper.md:200-212` (§3.6): presheaves on the ordered naturals valued in
CPM(FdHilb), ▷ the shift functor, the guarded fixpoint as unique productive solution;
walls at `paper.md:206-210` (W1 not cartesian closed, W2 no infinite streams in
finite-dim CPM + dagger contravariance, W3 ω-limit structure not standard on the
quantum side). Sharpened by the landed probes (ledger #1232/#1233): W2 = variance,
mode-invariant; Q1's pin = a coherent joint observable plus the ω-limit, absent in
every channel-sim mode (degeneracy d_sol=[9,54,243,1008] grows, limit leaves more
freedom 4077>1008). Human scope decision (ledger #1234): the lane is NOT bound to the
published physical-iso paper; a paper slot is designed, not written.

## 2. The central design question: pure core vs mathlib — verdict and evidence

**Verdict: PURE CORE (zero-dependency), with a documented mathlib-companion option
decided at the stage-2 review.** The lane stays on the dcare/geometry-lean pattern: a
lake project with **no requires** (like `dcare/lean/lakefile.toml:1-6`, whose
`lake-manifest.json:3` is `"packages": []`), so `lake build` needs no network.

### 2a. Pure-core scout — MEASURED (spikes in /tmp/cpm-scout/core, Lean 4.35.0)

- Core Lean 4.35.0 has **no `Complex`, no `Finset`, no `Real`, no `star`/`StarRing`,
  no `∑` notation, and no `ring`/`ac_rfl`/`norm_num`/`field_simp`/`linear_combination`;
  `CommRing` does not exist in core.** Bare files and `import Init` both lack them
  (spike1/spike2: `Unknown identifier Complex/Finset/star`; `Init.olean` contains zero
  occurrences of `Finset`/`Complex`/`StarRing`). Core gives: `Rat` (with 128 lemmas in
  `Init/Data/Rat/Lemmas.lean`, incl. `mul_comm add_mul mul_add neg_mul mul_neg
  add_neg_cancel`, and an order), `Float`, `Fin`, `List`/`Array` with `.sum`, `Quot`,
  `Classical.choice` (available but avoidable), `omega`, `simp`, `decide`.
  **Correction to the brief's premise**: the brief assumed core gives `Complex/conj`;
  it does not — the pure-core route must hand-roll ℂ itself.
- The stage-1 skeleton compiles in pure core (spike10): `structure C := {re im : Rat}`,
  `Mat m n := Fin m → Fin n → C`, `dagger` (conjugate transpose), `mcomp`, `id`,
  `trace` and `kron` via a hand-rolled `sumFin`, plus `IsHermitian`/`IsPSD` by hand.
  `dagger_dagger`, `dagger_kron` proved. **Cost MEASURED**: every algebraic identity is
  a manual `simp` over `Rat.*` lemmas (no `ring`); `C.conj_mul` needed an explicit
  lemma proved by `cases` + `simp [C.conj, C.mul, Rat.neg_mul, Rat.mul_neg,
  Rat.neg_add]`. Tractable for finite-dimensional matrices, but each stage-1/2 theorem
  is a hand proof, not a tactic call.
- **Axiom leak MEASURED**: `funext; simp` proofs print `[propext, Classical.choice,
  Quot.sound]` — tactic-level classical reasoning leaks `Classical.choice` even in pure
  core (spike10 `#print axioms`). The zero-choice policy therefore needs dcare-style
  proof discipline, and the gate must ban `Classical.choice` mechanically (see §4).
  Cross-check MEASURED: the prebuilt dcare oleans answer `#print axioms` with
  `[propext, Quot.sound]` or fewer (`Dcare.sound` = `[propext]`, `T3_main` =
  `[Quot.sound]`, `T1_semantic` = no axioms), so zero-choice is real and attainable.

### 2b. Mathlib route — priced MEASURED (network + source at tag, /tmp only)

- mathlib4 has an official tag **`v4.35.0`** = commit `56a005855ea17e0b0958f73ec801ae140b0a1679`
  (2026-10-13; GitHub API), matching the repo toolchain exactly; master is at
  `v4.37.0-rc1` (2026-11-19), so the lane must PIN the tag, not track master.
- Source fetch is cheap: codeload tarball of tag v4.35.0 = **24 MB in 3.7 s** MEASURED.
  Lake's `lake update` would instead do a git clone of mathlib4 (.git ≈ **497 MB** per
  GitHub API repo size) plus the 8 dep repos in mathlib's `lake-manifest.json`
  (batteries, aesop, ProofWidgets4, Qq, plausible, LeanSearchClient, import-graph,
  lean4-cli) — minutes on this link, not hours. **Could not run lake's clone in this
  shell MEASURED: shell `git` is refused by design in this container** (every git
  entrypoint prints the refusal; the `git` tool works only inside the repo), so the
  clone cost is priced from API sizes, marked PROJECTION for the wall-clock.
- Olean cache: `cache.mathlib.org` is live (Cloudflare → R2) with a **per-file-hash**
  layout (`f/<repo>/<sha>/<fileHash>`, `Cache/Infra.lean:63,129`), so a pinned tag reuses
  master-cached oleans and `lake exe cache get` avoids a from-source build (mathlib
  ≈ thousands of modules — hours single-threaded; PROJECTION, not measured here).
- What mathlib would buy, MEASURED by source grep at tag v4.35.0: `Matrix.PosSemidef`
  (`Mathlib/LinearAlgebra/Matrix/PosDef.lean:62`), full `CategoryTheory` incl.
  `Limits/Shapes` (Countable, Grothendieck, functor-category limits), CP maps for
  C*-algebras (`Mathlib/Analysis/CStarAlgebra/CompletelyPositiveMap.lean`, 2025).
  What it does **not** have (grep empty): any FdHilb or CPM(FdHilb) category, any
  Kraus/Choi theorem — confirming `handoff-qgdt-plan` §1. So the lane's actual content
  (CPM category, Choi/Kraus, presheaves-valued-in-CPM, ω-colimits) is built by hand
  on either route; mathlib would only supply generic category/matrix plumbing.
- Axiom price: mathlib's house policy is the standard three axioms and its proofs use
  `Classical.choice` pervasively, so a mathlib-based lane must DECLARE
  `Classical.choice` in its own axiom policy — the dcare zero-choice allowlist cannot
  carry over (INTERPRETATION, source-level: `Classical.propDecidable` instances in
  mathlib; not compile-measured here because the olean cache could not be fetched
  without git).

### 2c. Why pure core wins for this lane

1. The mathlib-only assets (PosSemidef, CategoryTheory) do not cover CPM(FdHilb)'s
   morphisms or the Choi/Kraus equivalence — the lane's real work is hand-built either
   way (MEASURED grep above).
2. Pure core keeps the axiom policy at **zero sorryAx** and inside a three-axiom
   allowlist; the plan originally claimed {propext, Quot.sound} with zero
   `Classical.choice`, which stage 1 MEASURED to be unattainable over core `Rat` (§5:
   27/27 `Rat` lemmas carry choice), so the shipped allowlist is the standard three.
   Still zero-dependency and still sorry-free. A mathlib route would not improve the
   axiom story (brief's own warning, §2b).
3. Zero-dependency means `lake build` is offline and deterministic, and the gate
   cannot trip on network or a moved upstream (the v4.35.0 pin problem disappears).
4. The runnable-instance requirement (anti-spin-by-fiat) is met by concrete
   `Fin n` matrices over hand-rolled ℂ — spike10 MEASURED the skeleton compile.
The mathlib option is **not** discarded, and it is no longer a decision pending a review: it is
**DECIDED and landed** as the sibling lane `cpm-lean-mathlib/` (P6 below records the paper side).
The companion reads this lane as a path require and this lane never imports it — the public
manifest hashes every file under `cpm-lean/`, so a companion file *inside* the lane would force a
public re-hash on every companion edit (the `restricted/`-style isolation dcare uses, one directory
out). Route, MEASURED 2026-11-28: lake's git is refused in this container and mathlib's olean cache
needs git to hash, so mathlib and its eight dependencies arrive as codeload tarballs at pinned
commits, declared as path requires (the committed manifest is all-path); the import closure is then
built from source once — 3049 targets, 788 s on 32 cores, 3.4 GB, `.lake/` never committed. Its own
gate is eight rules (the public seven plus namespace hygiene `namespace Companion`, the
no-cross-import fence, and the public tree re-verified read-only on every run), and its totals are
**31 theorems, standard three axioms**. Its two payoffs are the two-way Choi–Kraus theorem over ℂ
(`choi_psd_iff_kraus_ℂ`, beside the public lane's ℚ(i) obstruction rather than replacing it) and the
ind-object `growInd` with `growInd_universal` and `growInd_colimit`; non-representability is named
and not proved. The paper's §2.5 carries both.

## 3. Lane layout

```
cpm-lean/
  PLAN.md                  (this file — the only file of the plan unit)
  lean-toolchain           leanprover/lean4:v4.35.0   (copy of dcare/lean/lean-toolchain:1)
  lakefile.toml            name = "Cpm"; [[lean_lib]] name = "Cpm"; NO requires
                           (model: dcare/lean/lakefile.toml:1-6; lake-manifest "packages": [])
  Cpm.lean                 root import
  Cpm/*.lean               stage files, dependency order listed in the gate
  Audit.lean               #print axioms of every public theorem (model: dcare/lean/Audit.lean:1-37)
  scripts/cpm-check.sh     the lane gate (one command), modeled on
                           dcare/scripts/lean-check.sh AND geometry-lean/scripts/geo-check.sh
  scripts/cpm-lean.manifest  content manifest of cpm-lean/ itself (see §4.6)
  paper/                   THE PAPER SLOT — LIVE since P1 (§12): paper.md,
                           citations.md, and its two gates in scripts/
```

File-level pattern follows dcare (lake build + `lake env lean Audit.lean`), NOT
geometry-lean's per-file `lean -o`: a lake project with no requires keeps the door open
for a later `[[require]] name = "Dcare" path = "../../dcare/lean"` (the exact pattern
MEASURED at `aion/lean/lakefile.toml:10-12`, manifest entry `"type": "path"` in
`aion/lean/lake-manifest.json`) when the bridge to `Dcare.chain_tick_buys_one` lands —
without restructuring. Build artifacts stay under `cpm-lean/.lake/` (gitignored like
`dcare/lean/.lake`, cf. `dcare/lean/.gitignore`).

## 4. The gate: scripts/cpm-check.sh design

Modeled line-by-line on the two existing gates. GREEN requires ALL of (each FAIL has a
named symptom):

1. **Token ban** — `rg -n '\b(sorry|admit)\b' Cpm/ Audit.lean` fails the gate
   (geo-check.sh:20-23).
2. **Offline build** — `lake build` in `cpm-lean/`; no requires, so no network
   (dcare lakefile has none; MEASURED `"packages": []`). Any build error fails
   (lean-check.sh:10).
3. **No live sorry** — `rg "declaration uses 'sorry'"` on the build log fails
   (geo-check.sh:37-40).
4. **Axiom audit** — `lake env lean Audit.lean` (lean-check.sh:12); then MECHANICAL bans
   on the audit output: `sorryAx` (geo-check.sh:49-52), `Lean.ofReduceBool` and
   `Lean.trustCompiler` (no native_decide; aion/scripts/check-lean-guard.sh:2 pattern).
   Every axiom printed must be in the allowlist **{propext, Classical.choice,
   Quot.sound}**, checked mechanically (cpm-check.sh:68-74), and the gate prints the
   choice-free count (11 of 78 at stage 1). The allowlist is the standard three, NOT the
   zero-choice pair this plan first asked for: MEASURED, every core Lean 4.35 `Rat`
   algebra lemma carries `Classical.choice` (27/27 — `Rat.add_assoc`, `Rat.mul_comm`,
   `Rat.mul_add`, `Rat.le_total`, `Rat.mul_nonneg`, … all print `[propext,
   Classical.choice, Quot.sound]`), because their `simp` proofs are where the choice
   comes from; every theorem about ℚ[i] therefore inherits it. See §5 and ledger #1238.
5. **Audit completeness** — every `theorem NAME` declared in `Cpm/*.lean` must appear
   as `#print axioms Cpm.NAME` in Audit.lean (geo-check.sh:54-63; a theorem missing from
   the audit escapes the sorryAx net).
6. **Own-tree content manifest** — `find cpm-lean -name .lake -prune -o -type f -print |
   sort | xargs sha256sum`, hashed, compared against the hash of
   `scripts/cpm-lean.manifest` (geo-check.sh:70-80 mechanism, scoped to cpm-lean).
   **How cpm-lean avoids tripping the EXISTING manifest** (verified mechanism,
   MEASURED): `geometry-lean/scripts/dcare-lean.manifest` (32 sha256 lines) covers
   ONLY `dcare/lean` — geo-check.sh:71-79 recomputes that list and compares to the
   hash of the manifest file itself. cpm-lean never touches `dcare/lean`, so that gate
   cannot trip; cpm-check.sh additionally re-verifies dcare/lean against
   `../geometry-lean/scripts/dcare-lean.manifest` (read-only reference) so the new lane
   fails loudly if it ever dirties the calculus. That manifest is STALE ON MAIN (ledger
   #1239: 5 files added, 2 changed — pre-existing, not this lane's to repair), so the
   gate exempts exactly that divergence and **pins the exemption to the recorded
   (path, sha256) pairs** rather than to paths: a fresh hash on any exempted path is an
   unrecorded line and FAILS. No top-level gate enumerates lanes
   (MEASURED: the lane gates are channel-sim/check.sh, aion/check.sh,
   dcare/scripts/lean-check.sh, geometry-lean/scripts/geo-check.sh,
   physical-iso paper-check/sync-check — each reads only its own tree plus
   dcare/lean), so adding `cpm-lean/` breaks nothing.
7. **Probe discipline** — any spike cited by a future paper slot compiles standalone
   via `lake env lean` (lean-check.sh:38-47 pattern).

## 5. Axiom policy (as SHIPPED, and the measurement that changed it)

**Allowlist {propext, Classical.choice, Quot.sound}; HARD bans on `sorryAx`,
`Lean.ofReduceBool` and `Lean.trustCompiler`; the allowlist check is mechanical (gate
rule 4) and the choice-free count is printed on every run.** Human ratification of this
policy: **RATIFIED 2026-11-27** (ledger #1246, closing chat #405); this section describes
what the lane ships.

Why the policy this plan originally chose — allowlist {propext, Quot.sound}, zero
`Classical.choice` — is not what shipped, MEASURED on Lean 4.35.0 in this container:
**27/27 core `Rat` algebra lemmas carry `Classical.choice`** (`Rat.add_assoc`,
`add_comm`, `mul_assoc`, `mul_comm`, `mul_add`, `add_mul`, `neg_mul`, `mul_neg`,
`neg_add`, `zero_add`, `add_zero`, `one_mul`, `mul_one`, `zero_mul`, `mul_zero`,
`neg_neg`, `add_neg_cancel`, `sub_self`, `mul_nonneg`, `add_nonneg`, `le_total`,
`le_refl`, `le_trans`, `add_le_add_left`, `neg_le_neg_iff`, `mul_le_mul_of_nonneg_left`,
`abs_nonneg` — each prints `[propext, Classical.choice, Quot.sound]`). The choice is in
their `simp` proofs, not in `Rat`'s definition, and ℚ[i] is `Rat`-valued, so **no theorem
about ℚ[i] can be zero-choice while stating its algebra with core `Rat` lemmas**. The
measured consequence: 11 of 78 stage-1 theorems are choice-free (`C.ext`, `C.neg_zero`,
`C.conj_zero`, `C.conj_one`, `dagger_id`, `fin2_nodup`, `fin2_complete`, `hadamard_00`,
`hadamard_11`, `swap_00`, `swap_01`).

**The zero-choice alternative, measured and NOT taken: a ℤ[i] lane.** `Int`, `Nat` and
`List` lemmas are choice-free (MEASURED: `Int.add_assoc` prints `[propext]`,
`Nat.add_assoc` prints nothing at all), so scalars over ℤ[i] would keep the original
allowlist — but it changes the mathematics (the lane is CPM(FdHilb) over ℚ(i), not over a
ring without division), and stage 2's `IsPSD`/Choi content needs the order and the
`|z|²` division that ℤ[i] lacks. Recorded as the priced alternative, not as the lane.

What the policy keeps from the original: `sorryAx` and the two `Lean` trust axioms are
HARD bans (rule 4, not a count), the allowlist is checked mechanically instead of by eye,
and the choice-free count is printed every run so drift toward choice is visible in the
gate output. The proof-style guidance stands too — `rfl`/`rw`/`cases` first, `simp` where
it is the only way — and a genuinely needed axiom outside the allowlist is a ledger
exception raised with the human, never a silent widening of the list.

## 6. Stage breakdown (each stage: files, exact theorems, poseability, anti-fiat check)

### Stage 1 — MatHilb matrix skeleton (`Cpm/C.lean`, `Cpm/Mat.lean`, `Cpm/Dagger.lean`)
Objects: `Hilb := Fin n` (a structure wrapping n). Morphisms A→B: `Mat A B` (all linear
maps; finite-dim so no completeness question). Dagger category + tensor:
- `C` (ℂ over Rat), `Mat`, `sumFin`, `dagger`, `mcomp`, `matId`, `trace`, `kron`,
  `IsHermitian`, `inner`, `IsPSD`.
- Theorems (names): `C.conj_conj`, `C.conj_mul`, `dagger_dagger`, `dagger_id`,
  `dagger_comp` (contravariance: (AB)† = B†A†), `comp_assoc`, `id_left`, `id_right`,
  `dagger_kron`, `kron_assoc`, `trace_kron` (Tr(A⊗B)=Tr A · Tr B), `trace_dagger`
  (Tr(A†)=conj(Tr A)), `hermitian_dagger`, `psd_kron`, `psd_trace_nonneg`.
- **Anti-fiat check**: the skeleton itself IS the runnable instance — concrete
  `Fin n` matrices with compiled dagger laws (spike10 MEASURED the shape compiles in
  pure core). No abstract interface is landed.
- Poseable: nothing yet (Q1–Q3 need channels).

#### Stage 1 note — `IsPSD` over ℚ(i) is STRICTLY STRONGER than quadratic-form non-negativity

`Cpm/Dagger.lean:21-28` defines `IsPSD αs A := ∃ B, A = mcomp αs (dagger B) B`, i.e.
`A = B†B` — a sum of Hermitian squares. Over ℂ the two readings coincide (a Hermitian
matrix whose quadratic form is non-negative is `B†B`); over **ℚ(i), where the lane lives,
they do not**, and the difference decides stage 2's primary definition, so it is recorded
here instead of living only in a source comment.

**Witness: `J = [[3]]`, the 1×1 matrix with entry 3, over ℚ(i).**
- *Weak reading (quadratic form).* For `v = (z)`, `v† J v = 3·|z|²`, and
  `|z|² = re² + im² ≥ 0` in ℚ (`C.normSq`), so `J` is non-negative on every `v`.
- *Strong reading (`IsPSD`).* On 1×1, `B†B = conj(b)·b = |b|² = x² + y²` with
  `x, y ∈ ℚ`, so `∃B, J = B†B` asks for `3 = x² + y²` in ℚ. Multiply out by a common
  denominator `n`: `3n² = a² + b²` in ℤ. The sum-of-two-squares theorem (a positive
  integer is a sum of two squares iff every prime `≡ 3 (mod 4)` has even exponent) rules
  it out: `3` divides `3n²` to the exponent `1 + 2·v₃(n)`, which is odd. So no such `b`
  exists and **`J` is not `IsPSD`** — the strict gap is real, not a definitional quibble.
  (MEASURED: `3` is not a sum of two rational squares. INTERPRETATION: that this is the
  witness the stage-2 falsifier should carry.)

**Consequence for stage 2 — this overrides the original recommendation of §10.2.** The
naive **"Choi PSD ⟺ Kraus" is FALSE over ℚ(i)** with PSD read as quadratic-form
non-negativity: `choi_psd_iff_kraus` (§6 stage 2) would be false as stated, `J=[[3]]`
refuting it in the ⟸ direction. Stage 2 must therefore take **Kraus /
sum-of-Hermitian-squares as the PRIMARY definition** of a channel
(`∃ Kᵢ, Σ Kᵢ†Kᵢ = I`), derive the Choi matrix and its PSD property from it, and state
quadratic-form non-negativity only as the **one-way consequence** (`IsPSD A → v† A v` is
a sum of `|…|²` hence non-negative) — never as the definition. `J=[[3]]` is the witness
that must appear in stage 2's falsify-first artefact (PLAN §8): a stage-2 file that
states the equivalence in both directions is refuted by a 1×1 matrix.

### Stage 2 — CPM(FdHilb) via Choi-PSD / Kraus (`Cpm/Choi.lean`, `Cpm/Kraus.lean`, `Cpm/CPM.lean`)
A channel A→B = CP TP map, represented two ways and proved equivalent:
- Choi: `J : Mat (A⊗B)`, `IsPSD J ∧ partialTrace_B J = matId` (TP). Kraus: a list
  `Kᵢ : Mat A B` with `Σ Kᵢ†Kᵢ = I`.
- Theorems: `choi_psd_iff_kraus` (THE stage-2 content: Choi PSD ⟺ Kraus form) —
  **SUPERSEDED, not proved**: over ℚ(i) the ⟸ direction is FALSE (witness `J = [[3]]`,
  §6 stage-1 note), so stage 2 landed the ONE-WAY `kraus_choi_form` instead
  (`Cpm/Choi.lean:35`) and deliberately ships no `choi_psd_iff_kraus`; the refutation
  lives in `notes/probes/falsify-choi.py`. Read the rest of this bullet with that
  substitution (the same applies to §7's first bullet).
  `cpm_comp` (composition via Kraus product / Choi trace-out formula), `comp_assoc`,
  `id_channel`, `dagger_dagger` on channels, `tp_comp` (TP closed under composition),
  `partial_trace`, `trace_preserving_iff`, and **the delicate clause as a named
  theorem**: `trace_out_dagger_eq_prepare_unit` (trace_out† = prepare(I), unital but
  NOT trace-preserving) — the exact clause the kernel bans and wall 2 measured
  (paper.md:209, ledger #1232). Category `CPM`: objects `Fin n`, morphisms CP TP maps.
- **Anti-fiat check**: land one concrete channel from channel-sim's dictionary as a
  compiled Choi matrix over `Fin 2` (e.g. the readout/trace pair), so CPM is inhabited
  by a runnable instance, not an interface.
- Poseable: Q1's *joint observable* becomes stateable — an effect on `A⊗B`
  (`Mat (A⊗B) (Fin 1)`, PSD ≤ I); the measured pin (coherent joint observable absent
  in every channel-sim mode) is posed as: which effects on the tensor product are
  writable — the Lean statement the probes could not express.

### Stage 3 — presheaves on ω valued in CPM + the shift functor (`Cpm/Omega.lean`, `Cpm/Presheaf.lean`, `Cpm/Shift.lean`)
- ω as a category (ordered naturals); a presheaf = functor `ωᵒᵖ → CPM`, concretely a
  family `F n` of objects + restriction maps, naturality; the shift `▷` = precomposition
  truncating `(▷F) n = F (n+1)`. Functor category exists for any target — what needs
  limits is noted per-construction (products over ω's arrows are countable; state which
  limits each construction actually uses).
- Theorems: `shift_functor`, `shift_naturality`, and **wall 2 as a Lean theorem pair**:
  `dagger_shift_commutes` (pointwise (▷F)† = ▷(F†) — measured to hold 8/8 in
  exp_dagger_tower) vs `guarded_dagger_contravariant` (the forward square ill-typed;
  only the transposed orientation holds — the measured contravariance, paper.md:209).
  Guardedness = commutation with the shift.
- **Anti-fiat check**: land the concrete tower family from exp_dagger_tower as a
  compiled presheaf.
- Poseable: Q2 (locality) — tick-locality is the presheaf restriction; the
  global-factorisation question becomes a statement about the limit.

#### Stage 3 note — what landed (w288) and where it diverges from the brief

Landed, all inside `cpm-lean/`: `Cpm/Omega.lean` (ω: objects `Nat`, morphisms `≤`,
the category laws all `rfl`, the successor shift on indices with
`omega_shift_functor`, the one-step tick), `Cpm/Presheaf.lean` (`Presheaf` data with
restriction CHANNELS + the `IsPresheaf` predicate, `ChanEq`, `NatTrans`, `IsNatural`,
`idNT`, `compNT`, `chanApply_idOps`), `Cpm/Shift.lean` (`shiftP`/`shiftNT`,
`shift_functor`, `shift_naturality`, `LevelFam` with `shift`/`dagger`,
`dagger_shift_commutes`, `GuardedForward`, `GuardedTransposed`,
`guarded_dagger_contravariant`), `Cpm/Tower.lean` (the concrete presheaf
`towerP` + `towerP_isPresheaf`, the inhabited non-identity natural transformation
`towerNT` with `towerNT_natural` and its shifted form `towerNT_shift_natural`, the
discard tower `discardFam` with `discardFam_tp`/`discardFam_guarded`/
`discardFam_transposed`/`discardFam_dagger_not_tp`, and `wall2_tower`). `Audit.lean`
audits every one of them. Divergences, each deliberate and measured:

1. **`Cpm/Tower.lean` is a FOURTH file.** The brief named three. The concrete
   instance is split out so that the DATA (`towerP`, `towerNT`) and the LAWS
   (`towerP_isPresheaf`, `towerNT_natural`) are separable claims the audit can see,
   and so `Cpm/Shift.lean` stays the abstract shift/wall-2 file.
2. **The tick is the dephasing/`readout` channel, not the Hadamard.** The probe's
   tick is the normalised Hadamard, which does not exist over ℚ(i): `1/√2 ∉ ℚ`
   (MEASURED, `notes/probes/falsify-presheaf.py` F5) and the UNNORMALISED Hadamard is
   not a channel (`H†H = 2I ≠ I`, same probe). More decisively, the restriction family
   `res n m = tick if n ≠ m else id` is functorial **iff the tick is IDEMPOTENT** —
   the falsifier refutes the swap/Hadamard tick at `(n,m,k) = (0,1,2)` (F1), because
   `swap∘swap = id ≠ swap`. A non-idempotent tick would have needed tick POWERS, which
   is a different and weaker story. The dephasing channel `ρ ↦ diag ρ` (Kraus ops
   `|c⟩⟨c|`) is TP, unital, self-adjoint and idempotent — the ℚ(i)-representable
   idempotent tick, and the dictionary's own `readout` clause.
3. **The tower family is the DISCARD (`trace_out`) family, constant in `n`.** That is
   deliberate and load-bearing: `trace_out` is TP and NOT unital, so its dagger is not
   TP (`prepare_not_tp`), which is what makes the forward guardedness square for the
   daggered family *not a square of channels* rather than merely unproved. The price is
   that the probe's n-dependent guard (`Φ_{n+1} = G ∘ Φ_n`, one clause per tick) is
   compiled only in its constant form: what `wall2_tower` states is the VARIANCE
   content (every level TP, the pointwise commutation, the transposed square, no
   daggered level TP), not an n-dependent construction. Recorded as a narrowing.
4. **Guardedness is stated on KRAUS OPS, and the two ticks share a Kraus index type.**
   `IsPresheaf` and `IsNatural` are ACTION equalities (`ChanEq` — the stage-2 review's
   "map equality, not syntax" discipline). The wall-2 pair is ops-level because the
   dagger step is then a computable involution (`dagger_comp`), which is exactly the
   contravariance; the action-level square would instead need the Hilbert–Schmidt
   adjunction's uniqueness (a non-degeneracy argument over ℚ(i)) to conclude
   `apply (Φ†) = apply (Ψ†)` from `apply Φ = apply Ψ`. The shared tick index `κT` is
   stated in the definition's docstring: the two composites are indexed by `κT × κ`
   and `κ × κT`, so an ops-level square needs one way to name the same pair.
5. **The presheaf law is a PREDICATE (`IsPresheaf`), not a structure field.** A field
   would have made "is this a presheaf?" a matter of what typechecked at construction;
   as a predicate the concrete instance's claim is a theorem the gate audits.
6. **Restriction maps take NO proof argument.** `res : (n m : Nat) → κ → …` is total
   and the arrow `n ≤ m` is a hypothesis of the law. With a proof argument every
   naturality square would need a `proof_irrel`/`HEq` rewrite, and `▷` would be about
   proof terms instead of channels.
7. **`dagger_shift_commutes` is `rfl`, and that is the honest statement.** The probe
   measured 8/8 and said the substance is trivial (the dagger acts on the channel, the
   shift on the index); the compiled theorem says the same, and the CONTENT of the
   stage is the pair's other half.
8. **The daggered tower's non-TP is stage 2's `prepare_not_tp`, reused.** The delicate
   clause (`trace_out_dagger_eq_prepare_unit`) is what makes the contravariance a
   TYPED statement: the daggered family is not a family of channels, so the forward
   square has no type — `guarded_dagger_contravariant`'s docstring and
   `discardFam_dagger_not_tp` are the two compiled halves of that sentence.
9. **Falsify-first WAS honoured this time** (w287's nice-to-have 2):
   `notes/probes/falsify-presheaf.py` and `notes/probes/falsify-shift.lean` were
   committed BEFORE the construction (commit `df0f44a`, before `602f18a`), and rule 7
   re-runs both on every gate pass.

**Q2 (locality) is now POSEABLE, and only poseable.** Tick-locality IS the presheaf
restriction: "the state one tick later, restricted to what a lower level can see" is
`res n m`, and `IsPresheaf` is the statement that the restriction is coherent across
arrows. The GLOBAL-FACTORISATION question (does a joint observable on the whole ω-tower
factorise through the levelwise ones?) is a statement about the LIMIT of the tower —
and the limit is deliberately NOT built here: CPM(FdHilb) is finite-dimensional by
fiat, so that limit lives in the presheaf category and is stage 4's
(`omega_chain_colimit`, §6 stage 4). Stage 3 supplies the index category, the
restrictions and the shift that statement is made against; it does not answer it.

### Stage 4 — guarded fixpoint via ω-chain colimits (`Cpm/Fixpoint.lean`) — where W3 lives
PRICED: CPM(FdHilb) is finite-dimensional by fiat, so the ω-chain colimit does NOT
exist in CPM itself (paper.md:209-210, W2/W3); the fixpoint must be taken in the
presheaf category [ωᵒᵖ, CPM] (or an ind-completion), where the colimit of the chain
`⊥ → f(⊥) → f²(⊥) → …` is constructed explicitly. Theorems: `omega_chain_colimit`
(existence in the presheaf category, built concretely), `guarded_fixpoint_unique`
(unique productive solution, guess-independent, prefix-stabilizing — the W3 shape
banked green at toy grain, ledger #1232, now categorical), `serialization_semantic`
(the denotation applies exactly one channel per tick — the target form of
`Dcare.chain_tick_buys_one`, paper.md:204).
- **Anti-fiat check**: a concrete ω-chain over `Fin 2` channels with the colimit
  computed and the fixpoint exhibited.
- Poseable: Q1 (uniqueness) needs stage 2's joint observable + stage 4's ω-limit —
  both now stateable; Q3 (the continuous rung) stays with the SO(3) geometry-lean lane
  (ledger #1234: deferred, disjoint dirs).

#### Stage 4 note — what landed (w292) and where it diverges from the brief

Landed, all inside `cpm-lean/`: `Cpm/Fixpoint.lean` (`Chain`, `chainRes`/`chainP`
with the colimit law `chainRes_comp`, `omega_chain_colimit`, `IsResLaw` +
`colim_unique`/`colim_unique_gap` for uniqueness, the guarded stream functional
`guardStep`/`guardIter`/`stream` with `guard_prefix_stabilizes` /
`guard_guess_independent` / `guard_fixpoint` / `guard_fixpoint_unique` / `stream_stabilizes`
and the headline `guarded_fixpoint_unique`, `serialization_semantic`, and the concrete
`dephaseChain` with `dephase_colim`, `dephase_colim_agrees_tower`,
`dephase_stream_stabilizes`, `dephase_fixpoint_unique`). `Cpm.lean` imports it;
`Audit.lean` audits all 24 new theorems (207 total). The two falsifier probes
were written and green BEFORE the construction: `notes/probes/falsify-fixpoint.py`
(6 families, 26 checks: guarded productivity/guess-independence as controls;
unguarded non-uniqueness; the W3 "fixpoint as a CPM state" refuted; the
`res n m = tick`-everywhere candidate; the anti-guarded head; the derived family's
functoriality and forcing; the tick count, compared against the j-fold DIRECT
iteration and its one-channel presentation against the non-idempotent control)
and `notes/probes/falsify-fixpoint.lean`
(abstract grain: prefix stabilization, uniqueness, unguarded non-uniqueness,
anti-guarded head dependence, the wrong family, and the W3 non-collapse).
Divergences and narrowings, each deliberate:

1. **The colimit is built for the ONE chain stage 4 needs, and the universal
   property only as far as the guarded fixpoint reads it** (PLAN §8's scope-creep
   fence). What `omega_chain_colimit` states is: (i) the restriction family is a
   presheaf; (ii) the ONE-TICK restriction IS the tick (the cone); (iii) level
   `n` is the `n`-th approximant. The mediating-arrow property of a general
   colimit is NOT built. What stands in its place is `colim_unique`, which is
   the universal property in the form used: functoriality plus the one-tick data
   FORCE the whole restriction family (induction on the gap). No general
   category-theory machinery is introduced.
2. **The chain's space is constant in `n`.** A `Presheaf` carries ONE Kraus index,
   and the composite of `j` steps has a `j`-fold index unless the tick is
   idempotent; so the chain is presented with an idempotent tick, and the
   `j`-fold composite is the tick again. That is exactly the finite-dimensional
   situation W3 describes (the levels cannot grow a stream), and
   `dephase_colim_levels_constant` states it at the instance. A growing-space
   chain would need dependent Kraus indices, which the stage-3 `Presheaf`
   structure deliberately does not have.
3. **`Chain` carries its own identity presentation** (`idStep`, `idStep_tp`,
   `idStep_apply`) rather than deriving one from `κs`. Deriving it would need
   `DecidableEq κ` and a non-empty `κs`; carrying it is honest (any Kraus list
   for the identity works, and `Cpm/Tower.lean`'s `idBitOps` is one) and keeps
   the colimit law from depending on a presentation accident.
4. **The guarded equation is stated at two grains, and the link is explicit.**
   The STREAM grain (`guardStep`/`stream`) is `exp_guarded.py`'s functional
   compiled over this lane's own `Mat A A`/`chanApply`; the PRESHEAF grain is
   the restriction family. The `▷` in `X = ⟨σ, f(▷X)⟩` is the DELAY reading
   (the toy's `shift`), which is what makes the iteration productive — the
   future reading is the anti-guarded pathology, refuted in the falsifier, and
   it is NOT stage 3's successor-precomposition `shiftP` (a different object:
   presheaves vs streams). `guarded_fixpoint_unique` is the conjunction: unique
   fixed point, guess-independence, prefix stabilization, the one-tick cone, and
   `colim_unique`'s forcing. Nothing is claimed about a general endofunctor `f`:
   the tick IS `f`, and that is the one chain needed.
5. **`serialization_semantic` is stated as four compiled facts** (one-tick arrow
   is one channel; every longer arrow is one channel too, by idempotence; one
   unfold applies the tick once; the seed contributes zero) rather than as a
   count over a syntax tree — the categorical form of
   `Dcare.chain_tick_buys_one` (`dcare/lean/Dcare/Phase.lean:304`, read-only).
   The "never two" half is load-bearing: without idempotence the `j`-fold
   composite would be a `j`-factor Kraus list, which the falsifier's F5 measures.
6. **Fold-in (a), `ChanEq` (`Cpm/Presheaf.lean:37`).** It is now USED in a
   statement (`colim_unique` is a `ChanEq`) and its docstring records why the two
   laws inline the same shape instead of routing through it (the identity
   clause's right side is `ρ`, not `chanApply id ρ`).
7. **Fold-in (b), the `discardFam_dagger_not_tp` quantifier
   (`Cpm/Tower.lean:265`).** The docstring now says the compiled statement is
   level 0 only, that it is sound for every level because the ops are constant in
   `n`, and that an `n`-dependent tower would need the quantifier widened;
   `wall2_tower`'s docstring says the same about its conjunct (d).
8. **Falsify-first ordering.** The two probes exist and are green before
   `Fixpoint.lean` was written, and gate rule 7 re-runs them. They are NOT
   committed separately by the worker — this unit's branch is committed by the
   orchestrator — so the ordering is a file-order fact recorded here, weaker
   than stage 3's `df0f44a`-before-`602f18a` commit record.

**Q1 (uniqueness) is now POSEABLE IN-TREE, and only poseable.** Its two halves
exist: stage 2's joint observable (`IsEffect`/`effect_tensor`, `Cpm/Choi.lean`)
and stage 4's ω-limit (`omega_chain_colimit` + `guarded_fixpoint_unique`). The
question — whether the joint observable is unique at the ω-limit — is now a
statement this tree can make; it is not answered here. **Q3 (the continuous
rung) stays with geometry-lean's SO(3) lane** (ledger #1234: deferred, disjoint
directories).

## 7. Correctness-critical surface (named)
- **The Choi–Kraus equivalence** (`choi_psd_iff_kraus`, stage 2): if the two
  representations are proved equivalent with a wrong TP condition, every downstream
  theorem inherits it. **This theorem was SUPERSEDED, not proved**: the two-way iff is
  FALSE over ℚ(i) (`J = [[3]]`; §6 stage-1 note, `notes/probes/falsify-choi.py`), and
  stage 2 ships the one-way `kraus_choi_form` (`Cpm/Choi.lean:35`). The risk this bullet
  names is now carried by `kraus_choi_form` + the TP condition's two readings
  (`trace_preserving_iff`). The delicate clause `trace_out† = prepare(I)` (unital-not-TP)
  must be stated exactly, not smoothed.
- **The shift/dagger orientation** (stage 3): the probes MEASURED the contravariance;
  a plan that "fixes" it by fiat (declaring the forward square) is spin-by-fiat. The
  transposed-orientation theorem must be the one proved.
- **The ω-colimit's home** (stage 4): taking the colimit in CPM(FdHilb) itself would
  be the W3 error; the colimit lives in the presheaf category. The gate's audit +
  instance checks are what catch a stage that lands the interface without the instance.

## 8. Risk list (mechanism → symptom)
- Hand-rolled ℂ/Rat algebra (no `ring`): identities proved by manual simp can silently
  miss a sign — symptom: a stage theorem whose `#print axioms` is clean but whose
  statement is wrong; caught by the per-stage falsifier (commit a counterexample/README
  falsifier before the probe, channel-sim's fa44c2d discipline) and by the audit.
- `simp` leaking `Classical.choice` (MEASURED spike10): the plan's zero-choice gate would
  have gone red on the first stage — MEASURED unattainable over `Rat` (§5), so the shipped
  allowlist carries the standard three and the count is printed; the symptom of real
  drift is that count falling, and an axiom outside the three is still a hard FAIL.
- Mathlib drift: if the stage-2 review reopens the mathlib option, the pin must be tag
  `v4.35.0` (master is at v4.37.0-rc1) — symptom: build breaks after an upstream move;
  the pure-core verdict avoids this by construction.
- ω-colimit scope creep (stage 4): building general colimit machinery instead of the
  one chain needed — symptom: stage 4 never lands; the anti-fiat check (concrete
  Fin-2 chain) is the bound.
- Gate coupling: editing `geometry-lean/scripts/dcare-lean.manifest` by accident —
  symptom: geo-check goes red on an untouched dcare; prevented by cpm-lean having its
  OWN manifest and by gate rule 6's dcare re-check.

## 9. What this plan does NOT do
- Writes no library Lean code (stage-1 coder's unit) and no spike files in any lane dir
  (all spikes stayed in /tmp).
- Touches nothing outside `cpm-lean/PLAN.md`: dcare/, geometry-lean/, physical-iso/,
  channel-sim/, aion/ are read-only here (gate: `git diff --stat main..HEAD`).
- Writes no paper: the `cpm-lean/paper/` slot (paper.md/citations.md/gates) is designed
  in §3 but created only by a later unit if the human approves (ledger #1234).
- Does not decide the stage-3+ mathlib-companion question (deferred to the stage-2
  review with fresh measurements, §2c).
- Does not touch Q3's SO(3) rung (geometry-lean, disjoint, ledger #1234) and does not
  re-open the channel-sim probes (landed, ledger #1233).
- Does not modify any existing gate script or manifest.

## 10. Open questions (each with recommendation)
1. Zero-choice vs declared-choice for stage 3–4 if the mathlib companion is ever added —
   recommend keeping the public lane zero-choice and isolating any mathlib companion
   like dcare's `restricted/` (compiled separately, never imported publicly).
2. Whether stage 2 represents channels by Choi or Kraus as the PRIMARY definition —
   **answered by stage 1, against this section's original recommendation: Kraus /
   sum-of-Hermitian-squares.** Choi-PSD primary was recommended because the TP condition
   is one equation, but over ℚ(i) that definition is too weak: quadratic-form
   non-negativity is STRICTLY weaker than `∃B, A = B†B` (witness `J=[[3]]` — 3 is not a
   sum of two rational squares, §6 stage-1 note), so "Choi PSD ⟺ Kraus" fails in the ⟸
   direction and the equivalence `choi_psd_iff_kraus` would be false as originally
   worded. Stage 2 states `∃ Kᵢ, Σ Kᵢ†Kᵢ = I` as primary, derives Choi-PSD from it, and
   keeps quadratic-form non-negativity as the one-way consequence.
3. Paper slot go/no-go after stage 2 — human's call (ledger #1234); recommendation:
   decide only with a landed runnable instance and a falsifier on record.

#### Stage 2 note — what landed (w285) and where it diverges from the brief

Landed, all inside `cpm-lean/`: `Cpm/Kraus.lean` (sum machinery, `IsSumSq`,
`tpSum`/`IsTP`/`IsUnital`, the sandwich lemmas, `compOps`, `chanApply`,
`cpm_comp`, `chan_comp_assoc`, `comp_id_left`/`comp_id_right`, `id_channel`,
`tp_comp`), `Cpm/Choi.lean` (`choi`, `kraus_choi_form`, `conjMat`, `ptrace1`/
`ptrace2`, `partial_trace`, `trace_preserving_iff`, `IsEffect`,
`effect_tensor`), `Cpm/CPM.lean` (`chanDaggerOps` + the channel dagger laws,
`traceOutOps`/`prepareOps`, `trace_out_tp`, `prepare_unital`,
`trace_out_dagger_eq_prepare_unit`, the concrete `bit_swap_tp` /
`bit_trace_out_tp` instance). `Audit.lean` audits every one of them (138
theorems total, 18 choice-free). Divergences, each deliberate and measured:

1. **Type convention.** `Mat α β` has rows `α`, so a linear map `V_α → V_β` is
   `Mat β α`. A channel `α → β` therefore has Kraus ops typed `Mat β α` (rows
   target) where the brief wrote `Mat α β`. Same objects, transposed spelling;
   the TP condition is exactly the briefed `ΣᵢKᵢ†Kᵢ = matId` on the SOURCE.
2. **`comp_assoc` is `chan_comp_assoc`.** Stage 1 already owns the name
   `comp_assoc` for matrix associativity (`Cpm/Mat.lean:197`), so the channel
   law is named `chan_comp_assoc` and is stated up to the canonical Kraus-index
   reassociation `((i,j),k) ↦ (i,(j,k))`, exactly as `kron_assoc` is stated
   pointwise up to its index reassociation.
3. **`IsSumSq` (new) is the rectangular sum-of-Hermitian-squares predicate**;
   stage 1's `IsPSD αs A = ∃B, A = B†B` is its square case and is not
   re-defined. The general row index is not cosmetic: a Choi matrix's
   factorisation has rank at most the KRAUS COUNT, not the matrix size, and
   over ℚ(i) the two cannot be traded (§6 stage-1 note).
4. **`kraus_choi_form` is one-way**, as directed, and there is deliberately NO
   `choi_psd_iff_kraus`; `notes/probes/falsify-choi.py` carries the `J = [[3]]`
   refutation of the missing direction.
5. **`cpm_comp` is the ACTION formula** — `chanApply` of the composite equals
   the two applications in sequence — not merely the definition of the ops. The
   ops are `compOps` by definition, so the action equation is the content.
6. **`id_channel` is the identity's TP condition**; the two unit laws are
   separate theorems (`comp_id_left`, `comp_id_right`).
7. **The delicate clause is split, and stated exactly.**
   `trace_out_dagger_eq_prepare_unit` is the conjunction: (a) the adjoint of
   `trace_out` IS `prepare(I)` (general), (b) `prepare(I)` is unital (general,
   from `trace_out_tp` + `chan_dagger_tp_iff_unital`), (c) it is NOT TP — proved
   at `d = 2`, where the TP sum entry is `1 + 1` and `1 + 1 ≠ 1` in ℚ
   (`one_add_one_ne_one`). The general non-TP statement would need `|γs| ≠ 1`
   arithmetic, which the lane states only for `d = 2`; that is a narrowing, not
   a smoothing: the clause's asymmetry is present and compiled.
8. **The concrete instance is over `Bool`, not `Fin 2`.** MEASURED (stage-1
   report, re-measured here): core `Rat`'s operations are `@[irreducible]`, so
   a `Fin 2` proof by evaluation needs `fin_cases`/`decide`, which core does not
   give; `Bool` with the explicit enumeration `[true, false]` is the smallest
   2-element index type core can `cases` on. The channels landed are the
   dictionary's `swap` (`bit_swap_tp`, a permutation unitary, TP proved) and
   `trace_out` at `d = 2` (`bit_trace_out_tp`, the general theorem run).
9. **Q1's effect form.** `IsEffect` carries TWO witness indices (one for the
   effect, one for its complement in the identity) because over ℚ(i) neither
   factorisation is canonical; `effect_tensor` exhibits the complement of
   `E ⊗ F` as `(I−E)⊗I + E⊗(I−F)` via `msub_matId_kron` and merges the two row
   indices with `isSumSq_add`.
10. **Falsify-first ordering was NOT honoured.** `notes/probes/falsify-choi.py`
    (18 checks: the `J = [[3]]` ℚ(i) gap, four wrong-TP refutations, the
    composition/partial-trace controls) was committed AFTER the construction in
    this unit, not before it; the Lean-side refutations are the compiled
    theorems `prepare_not_tp`, `bit_swap_tp` and their audits. Recorded here
    because the plan's §8 discipline asked for the probe first.

## 11. Colimits in `[ωᵒᵖ, CPM]`: the ω-chain universal property and finite coproducts (U1+U2, w305)

The unit after the Dcare bridge, human-approved 2026-11-27. It closes the
FACTORING direction stage 4 left open and lands the pointwise coproducts that
make "levelwise colimits in CPM" honest. `Cpm/Colimit.lean` (import
`Cpm.Fixpoint`); the falsifier `notes/probes/falsify-colimit.lean` was written
and committed FIRST (8b0001f, before the construction), and `cpm-check.sh` was
not edited — rules 5/6/7 glob the new files automatically.

**What U1 claims, in the wording it can defend.** The constructed ω-chain
colimit in `[ωᵒᵖ, CPM]` satisfies the universal property: every cocone over the
chain (`Cocone`: legs `φₙ : A → Q.obj n`, each a channel, with the one-step
square `φₙ ∘ step = Q.res n (n+1) ∘ φₙ₊₁` — the chain map INSIDE the leg)
factors through it as a natural transformation (`cocone_factors`), and the
mediating arrow is unique (`cocone_unique`, stated between two DIFFERENT natural
transformations, never an arrow against itself). The headline is
`omega_chain_colimit_up`.

**The caveat, stated rather than smoothed.** The chain space is CONSTANT
(`chainP C`'s level `n` is `C.A` for every `n`) and the colimit's own legs are
the identity presentation, so `u ∘ ιₙ = φₙ` pins `u`'s level-`n` action to be
the leg's — uniqueness is leg-forced and nearly immediate. This is the
universal property of the colimit of a chain of a FIXED space (the form the
guarded fixpoint needs), NOT a general colimit universal property. Growing-space
chains are deferred (see below).

**What U2 claims.** CPM has finite coproducts: the direct sum of two channels is
the block Kraus list over the `Sum` index (`blockOps`, `blockOps_tp` in general),
the injections `injL`/`injR` are channels, and the two-channel universal property
holds — the mediating block map `[f g]` is a channel (`copair_tp`, over the
DISJOINT UNION index `κ ⊕ μ`: over the product index the cross terms `fᵢ†gⱼ`
enter the TP sum and it fails) and it composes back to the pair
(`copair_comp_injL`, `copair_comp_injR`). Run at concrete grain on
`Bool ⊕ Bool` (`block_dephase_tp`, `copair_dephase_comp_injL`). The NEGATIVE
half is stated beside the positive one: `proj_not_tp` — the projection
`π₁ : Bool ⊕ Bool → Bool` is NOT a channel, so CPM has finite coproducts and NOT
products; the mechanism is the second block of the TP sum being `0` where the
identity has `1` (not `1 + 1 ≠ 1`, which is `prepare_not_tp`'s). One compiled
statement carries the whole claim: `cpm_coproducts_not_products`.

**Named-not-built** (so a later slot cannot read more into the file than it
says): growing-space (`GradedPresheaf`) chains — deferred as its own unit, they
are where W2's growing stream lives and they deserve their own falsifier;
products in CPM (refuted, not built); coequalizers; arbitrary-diagram colimits;
the Grothendieck construction / ind-completion. `kron` (`Cpm/Mat.lean:151`) is
the TENSOR, not the direct sum.

**Falsifiers** (`notes/probes/falsify-colimit.lean`, each mutation-tested in
/tmp before it was relied on): a nonzero off-diagonal block is not TP (the
zero-off-diagonal mutation makes that theorem RED); the diagonal-only cocone
square does not force naturality (the reset presheaf with dephasing legs — the
dephasing-off-diagonal mutation makes it RED); and two DIFFERENT natural
transformations that agree at level 0 and differ at level 1, so the uniqueness
arm needs every level (the agreeing-level-1 mutation makes it RED).
`falsify-fixpoint.py` F5 (the non-idempotent swap tick) is cited, not rebuilt.
Against the real file: weakening `step_ok` to `n = m` makes `cocone_factors`
RED, and putting the chain map OUTSIDE the leg does not typecheck — both
MEASURED in /tmp on copies.

**Gate.** `cd cpm-lean && ulimit -n 16384 && bash scripts/cpm-check.sh` -> exit
0, ALL 7 RULES PASS (328 theorems audited, 65 choice-free; every new axiom
inside `{propext, Quot.sound, Classical.choice}`).

### U3 — growing-space chains (`Cpm/Graded.lean`, w307)

The named-not-built part of the section above, built 2026-11-27 (human-approved
U3). Three things are worth recording beyond the file itself.

**The priced unknown was over-priced, MEASURED.** The plan priced the
`finRange`/`.val` induction at 150-400 lines and called it THE unknown. It is
~25 lines: `sumL_map_ite` (`Cpm/Mat.lean:158`) already IS that induction, so
the embed-is-a-channel proof (`growRes_tp`) is one collapse lemma (`grow_delta`,
which reads `a.val = b.val` as an equality of `Fin`s) plus one `rw`. The whole
file — both graded shapes, the concrete chain, the law, the dimension growth and
the honest prose — is ~400 lines and compiles in under a second. The lesson for
the next pricing: read the lane's existing `sumL_*` list before pricing a sum
induction.

**The graded shape had to be split in two, and that is measured, not a
preference.** `GradedPresheaf` (`res : (n m) → κ n m → Mat (obj n) (obj m)`,
`res_tp` TOTAL in `n m`) is the shape the planner measured typechecking, and it
is kept exactly as measured at statement level. But a growing EMBEDDING family
cannot inhabit it: read in the presheaf direction at `m > n` the embed is the
projection that keeps the first coordinates, and `growContra_not_tp` PROVES it
is not a channel (the TP sum is `0` at the top source coordinate where the
identity has `1`). So the concrete chain is stated in the covariant mirror
`GradedChain` (`step n m : Mat (obj m) (obj n)`, trace preservation required on
the arrow region `n ≤ m` only), which `growChain` inhabits with
`growChain_isLaw` proved. A later slot that wants a contravariant growing
presheaf must first say which TP big-to-small map it means — the reset family of
`notes/probes/falsify-colimit.lean` is one.

**What the colimit is at this grain, and what it is not.** PROVED
(`grow_chain_colimit_grain`): the levels `Fin (n+1)` with `List.finRange` bases;
the embed tick is a channel (`growTick_tp`); the restriction family is
functorial at the matrix level (`growRes_comp`) and satisfies the graded law at
the action level (`growRes_action`, `growRes_self_action`, bundled as
`growChain_isLaw`); and the dimensions grow strictly (`grow_dim_strict`,
`grow_unbounded`). NOT CLAIMED: any universal property. U1's ω-chain UP is
LEG-FORCED because the chain space there is constant and the colimit's legs are
the identity presentation; over a growing chain the legs are embeddings and
force nothing, so no cocone structure is built here and `cocone_factors` is not
transported. The union is not finite-dimensional (`grow_unbounded`), so the
colimit object is not an object of CPM(FdHilb) — the W3 fence at the graded
grain.

**Named-not-built**: the ind-completion / Grothendieck construction (the
category in which the union IS an object), arbitrary-diagram colimits,
coequalizers, and a growing chain whose tick is a general channel rather than an
isometry — there the `j`-fold Kraus index genuinely does not collapse, which is
what `GradedPresheaf`'s dependent `κ` is for; this unit does not instantiate it.

**Falsifier** (`notes/probes/falsify-graded.lean`, written and committed first,
8ea6c03): the off-by-one embed (`a.val = b.val + 1`) is STILL TP — a basis shift
is an isometry — but it fails the identity law at level 1 (it carries `|0⟩⟨0|`
to `|1⟩⟨1|`); and the contravariant read is not TP. Mutation-tested in /tmp: the
arm with the true family in place of the shifted one leaves `False` (so it is
not vacuous), the wrong-direction TP claim leaves unsolved goals, and putting
the off-by-one into the embed's own definition breaks the delta collapse.

**Gate.** `cd cpm-lean && ulimit -n 16384 && bash scripts/cpm-check.sh` -> exit
0, ALL 7 RULES PASS (347 theorems audited; every new axiom inside
`{propext, Quot.sound, Classical.choice}`).

### U4 — the levelwise colimit of a growing chain (`Cpm/GrowColim.lean`, w318)

U3 named the universal property as its residue: over a growing chain the legs are
embeddings and force nothing, so no cocone structure was built. U4 builds it, and
the answer is narrower than the brief's wording in a way that is measured rather
than smoothed.

**The growing chain is not a chain of `Presheaf`s, and that is a theorem.**
`Cpm/Presheaf.lean`'s `Presheaf` is contravariant (`res n m : obj m → obj n` is a
channel `obj m → obj n` for `n ≤ m`), so its restriction goes from the big level
to the small one. A growing family's restriction in that direction is the
keep-first-coordinates projection, and `growColim_not_contra` proves it is not a
channel for EVERY `n < m` (U3's `growContra_not_tp` was the `(0,1)` instance).
So the stages of the growing chain could not even be presheaves: the levelwise
colimit lives in the COVARIANT home, U3's `GradedChain` (a functor `ω → CPM`).
"Colimits of ω-chains of presheaves with levelwise-stabilizing restrictions"
therefore means colimits of `GradedChain`s, and the unit's brief's phrase
`[ωᵒᵖ, CPM]` is the wrong category for the object it asks about — recorded here,
not worked around.

**The stabilization lemma is cheap, MEASURED.** Stage `k` is the growing chain
truncated at `k`: level `n` is `growObj (min n k)`. The lemma is
`min n (k+1) = min n k` for `k ≥ n` (`stgIdx_stab`), with its space form
`stgObj_stab : stgObj k n = growObj n`. Every proof in the file is one
instantiation of U3's `growRes_tp`/`growRes_action` (`sumL_map_ite`,
`Cpm/Mat.lean:158`) plus `omega` on `min` — no new `Fin` induction, no
transport, no quotient. The whole file is ~440 lines including the header.

**The colimit and its universal property.** `growColimChain` has level `n` = the
stabilized finite stage and the embed as its step; `growColim_isLaw` is its
graded law; `growColim_dim` gives dimension `n+1` at level `n` (no
infinite-dimensional object per level) and `growColim_obj` proves the space is
`growObj n`. The level-`n` object is written at its OWN stage (`stgObj n n`) so
that the colimit's own leg at stage `n` is the identity presentation
(`growColimLeg_self`) — that, plus the legs being constant from the level on
(`growCoconeLeg_stab`, stabilization used as a theorem), is what makes the
mediating arrow of an ARBITRARY cocone exist (`growCocone_factors`) and be
forced (`growCocone_unique`, stated between two DIFFERENT transformations — the
w293 F6 lesson).

**What it closes / what stays open.** CLOSES: W3's growing-stream part inside the
covariant presheaf world — the solution object of a growing stream exists as a
levelwise colimit with finite levels, with its factoring direction and its
uniqueness, and with the negative that the contravariant `Presheaf` cannot host
it. STAYS OPEN, named: Q1's uniqueness AT the ω-limit (this file's uniqueness is
the colimit's, not the guarded fixpoint's); the denotation bridge (the object
still denotes nothing); the ind-completion as a CATEGORY (where the union is an
object); arbitrary-diagram colimits; coequalizers; and a growing chain whose tick
is a general channel rather than an isometry (U3's dependent `κ` is for that, and
it is not instantiated here).

**Falsifier** (`notes/probes/falsify-growcolim.lean`, written and committed
first, 6cf26e4): the constant-presheaf chain does NOT stabilize
(`probe_const_not_stable`) so the hypothesis is not free; the off-by-one
truncation `min (n+1) k` fails the law at stage `n`
(`probe_offbyone_not_stable`); the contravariant read is not TP
(`probe_contra_not_tp`); and two DIFFERENT level-1 channels agree at level 0 and
differ at level 1 (`probe_level0_agrees`/`probe_level0_insufficient`), which is
why uniqueness must use every level. Mutation-tested in /tmp: replacing either
wrong family with the true one leaves an unsolved goal (`sorryAx`), so neither
arm is vacuous; mutating the development to `max` instead of `min` makes the
stabilization lemmas RED, and the off-by-one transition makes the cone RED.

**Gate.** `cd cpm-lean && ulimit -n 16384 && bash scripts/cpm-check.sh` -> exit
0, ALL 7 RULES PASS (365 theorems audited / 75 choice-free; every new axiom
inside `{propext, Quot.sound, Classical.choice}`).

## 11b. W1 leg A (w335): the linear arrow as the Choi hom-object — LANDED

The scoped closure's linear-arrow leg (memory node `handoff-cpm-w1-plan`, leg A) is
built in `Cpm/Exponential.lean`, and its falsifier was committed FIRST
(`notes/probes/falsify-exponential.lean`, 6e8d333) under gate rule 7.

**The claim the file carries, exactly.** The object of channels `A → B` EXISTS: the
Choi carrier `β × α` (`homCarrier`), every channel a point on it (`homPoint`), whose
image is a sum of Hermitian squares by the lane's `kraus_choi_form` — cited, not
re-proved (`homPoint_isSumSq`). This is an OBJECT of the lane's category, not an
internal hom: a channel is a Kraus LIST here, so CP-ness is by construction and
CP-currying is a set-level bijection of CP maps (the two-way Choi correspondence
over ℂ is the companion's, not this lane's). What the object does NOT carry is a
channel-level evaluation:

- `eval_computes` — `ev(choi id ⊗ ρ) = ρ` entrywise for an ARBITRARY `ρ`, at the
  `Bool` witness: the evaluation is the RIGHT map, so the negative below cannot be
  answered with "your evaluation was wrong".
- `eval_not_tp` — its TP matrix is the projector on the `a1 = a2` subspace: at
  `((true,true),false)` it is `C.zero` where `matId` is `C.one`. `ev : (B⊗A)⊗A → B`
  is therefore CP and NOT a channel, and there is no β at the channel grain.
- `currying_tp_matrix` — the curried map's TP matrix is the partial trace of the
  original's over the output factor (`partial_trace` read through the reshuffle);
  `currying_not_tp` — for the TP channel `idK : ⊤⊗Bool → Bool` that matrix is
  `1 + 1 = d_β` on `⊤`, not the identity, closed with the lane's own
  `one_add_one_ne_one`. The failure is the `d_β` NORMALISATION, not a refusal of the
  discard, so no kernel relaxation removes it: currying carries the TP class out of
  itself and `CPM_TP` is not monoidal closed.

Cartesian closure remains separately FALSE and is unchanged
(`cpm_coproducts_not_products`, `Cpm/Colimit.lean`). So W1 closes for the linear
arrow as **objects, not a monoidal-closed category**: the arrow TYPE denotes the
Choi carrier, and trace-preservation is a property of the TERM, not of the type.
Nothing here interprets a derivation — this is an object and two refutations, not a
semantics, and the object-level denotation bridge stays OPEN.

**Falsifier** (`notes/probes/falsify-exponential.lean`, 8 Lean probes now): the two
negatives are the PRIMARY arms (`probe_eval_not_tp`, `probe_currying_not_tp`), with
positive controls on `Bool` (`probe_eval_computes` for arbitrary `ρ`, and
`probe_choi_point_psd` — the Kraus → Choi image is PSD) and a mutation arm
(`probe_idRow_tp` + `probe_idRow_not_computes`): an identity-shaped candidate IS
trace-preserving and computes `2` where `ρ` has `1`, so the TP arm alone cannot
certify an evaluation and the computation arm alone cannot certify a channel. The
probe's shapes are copied from the plan's /tmp spikes rather than imported, because
the probe is committed before the file it falsifies.

**Gate.** `cd cpm-lean && ulimit -n 16384 && bash scripts/cpm-check.sh` -> exit 0,
ALL 7 RULES PASS (374 theorems audited / 76 choice-free; every new axiom inside
`{propext, Quot.sound, Classical.choice}`).

## 12. The paper slot (P1, w310) — LIVE

The slot §3 designed and ledger #1234 held open is now wired: `paper/paper.md` (the
opening — abstract, §1 introduction, §2 the lane and its gate, §3 scope and limits,
§4 references; 3891 words), `paper/citations.md` (seven rows, no-row-no-reference),
and two gates modeled line-by-line on physical-iso's:

- `scripts/paper-check.sh` — required sections; the fences as LITERAL strings (`rg -qF`,
  so a rewrite of the punctuation cannot slip past the fence it enforces); the label
  legend plus >=3 label markers in each of §1–§3; eleven forbidden register overclaims;
  the superseded `choi_psd_iff_kraus` name banned outright; no line-number citations;
  citation discipline (every References key has a `citations.md` row AND appears in the
  body); word budget 800–11000.
- `scripts/sync-check.sh` — every backticked `Cpm.*` / `CpmBridge.*` name must be a
  top-level declaration in `Cpm/*.lean` + `Bridge.lean` (namespaced cites normalized to
  the last component, the physical-iso convention); every `Dcare.*` name a declaration
  anywhere under `dcare/lean` — or a MODULE when `Dcare/<Name>.lean` exists, which is how
  the bridge's own imports (`Dcare.Stream`, `Dcare.Phase`) pass without pretending to be
  theorems. At least one `CpmBridge.*` cite is required, so the bridge paragraph cannot
  lose its voucher.

**Why the fences are literal strings.** A paper is the one artifact nobody re-runs. The
gate's job is to make the dishonest edit the failing one: "No denotation is proved",
"ℚ(i), not ℂ", "There are no products in CPM", "No universal property is claimed at the
graded grain", "SO(3) is not built", "The bridge is a count-level comparison", "A named
gap is the result", "There is no mathlib", "347 theorems audited", "one channel per tick"
— each is a required substring, so paraphrasing a fence away fails the gate instead of
passing review. The forbidden patterns are chosen so that no fence trips them: `is
cartesian closed` is forbidden while the wall-1 fence says "is **not** cartesian closed",
and `SO(3) is built` while the fence says "SO(3) is **not** built".

**Falsified, not assumed** (each mutation run on a /tmp copy, MEASURED this unit):
appending "and the category is cartesian closed" fails paper-check on the forbidden
pattern; replacing "No denotation is proved" fails on the missing fence; a References key
with no `citations.md` row fails; a `.lean:304` citation fails; a fabricated
`Cpm.trace_out_dagger_eq_prepare_unitX` fails sync-check; a fabricated
`Dcare.Serialization.chain_tick_buys_two` fails sync-check; dropping every `CpmBridge.`
cite fails the bridge-vouched rule. Shipped green, red when mutated.

**Gate** (one line, all three must exit 0):

```
cd cpm-lean && bash scripts/paper-check.sh && bash scripts/sync-check.sh \
  && ulimit -n 16384 && bash scripts/cpm-check.sh
```

-> PAPER-CHECK ALL GREEN; SYNC-CHECK ALL GREEN (31 lane names + 3 calculus names pinned
to declarations); cpm-check ALL 7 RULES PASS (347 theorems audited, 72 choice-free, 36
lane files — 40 under the manifest, which also counts the paper slot's four — the dcare
bridge green). `cpm-check.sh` was not edited: its rules glob
`Cpm/*.lean`, `Audit.lean`, `notes/probes/*.lean`, so `paper/` is outside rules 1–5 and 7
and enters only rule 6's manifest, which was regenerated through the gate's own pipeline.

**What P1 does not write** (later units, each with both paper gates green): the per-stage
sections (the theorem tables and the falsifier probes of §6 stages 1–4), the compiled-walls
section, a conclusion, LaTeX, and whatever rows those sections cite. The blueprint's
ceiling is 11000 words and P1 uses 3891, so the growth is budgeted rather than open. The
row set is seven and grows only when a section cites something new — a reference with no
row is a gate failure, not a footnote.

### P2 — the constructions (w312)

A new **§3 "The constructions"** is inserted before Scope, which renumbers Scope to §4 and
References to §5. §3.1 MatHilb skeleton: the hand-rolled ℚ(i) scalars (`Cpm.C`, with the
`rat_ring` tactic standing in for the `ring` core lacks), `Cpm.Mat α β = α → β → C`, the
fifteen stage-1 names rule 5 pins, the two falsifiers (`falsify-scalars.py` independent in
Python `Fraction`; `falsify-orientation.lean` on literal 0/1/−1 entries because core `Rat`
is irreducible), and the two scalar lessons — `rat_ring` cannot reorder a sum (the `Int`
coefficient cast in the SO(3) rung), and the ℤ(i) lane priced and not taken. §3.2 CPM
Kraus-primary: `IsTP`/`chanApply`, `cpm_comp` + `chan_comp_assoc` + `tp_comp`,
`kraus_choi_form` one-way with the `J = [[3]]` witness, `chan_dagger_tp_iff_unital`, the
delicate clause `trace_out_dagger_eq_prepare_unit` with its d=2 narrowing stated as a
narrowing, the `Bool` anti-fiat channels, and `IsEffect`/`effect_tensor` as Q1's joint
observable made stateable. §3.3 the Dcare bridge: the standalone require-free file and its
rule-7 wiring, the imported calculus count, this lane's own count
(`tower_composite_is_stream`), the meeting (`serialization_meets` + the dephase instance),
and the no-denotation fence carried verbatim. Word count 3891 → 6625 (ceiling 11000).

The paper gate grew the same way it was falsified. Four required-section strings were
added — `The constructions`, `MatHilb skeleton`, `Kraus-primary`, `The Dcare bridge` — and
removing each on a /tmp copy turns the gate RED (MEASURED). Rule 7 now runs BOTH
directions: a body citation with no References entry fails (mutation: `[Nak00]` beside a
`[Sel07]` cite → RED), the mirror of the no-row-no-reference rule. Non-citation bracket
groups are skipped by kind rather than by a list — an attribute or a double-bracket
construct (`@[irreducible]`, `[[require]]`, `[[3]]`) is code, a numeric list (`[0, 1]`) is
mathematics, and the label vocabulary is a label — so the paper's own Lean attributes and
index lists need no maintained exception list. `citations.md` gains the
`verified (physical-iso ledger: …)` status form its four literature rows already carried,
and its "used in" columns follow the renumbering. The "36 files" quotes (paper.md abstract and §2.3, and the P1 record
above) now say 36 lane files / 40 under the manifest.

### P3 — the remaining constructions (w314)

**§3.4, §3.5, §3.6** are appended to "The constructions", and the §3 intro is rewritten
because it had become false: it said the presheaf tower, the shift and the guarded fixpoint
"appear in this paper at headline grain (§2.3's table) and at fence grain (§4)", with "their
per-stage tables … a later unit". They now have their own subsections, so the intro counts
five constructions and a bridge and says where the neighbour lanes' names are *not* pinned.
Scope stays §4 and References §5; nothing is renumbered.

§3.4 (stages 3–4): ω with proofs-as-morphisms and why the restriction maps carry no proof
argument; `Presheaf`/`IsPresheaf`/`ChanEq`; `shiftP`/`shiftNT`/`shift_functor`/
`shift_naturality`; **the wall-2 pair** (`dagger_shift_commutes` is `rfl` and says so;
`guarded_dagger_contravariant` is the transposed square, the forward one not a statement)
and its concrete four-way form `wall2_tower`; **the tick's ℚ(i) refutation** (the normalised
Hadamard needs `1/√2 ∉ ℚ(i)`, the unnormalised one is not a channel, and the restriction
family is functorial iff the tick is idempotent — so the tick is the dephasing channel);
the compiled tower (`towerP`, `towerNT`); the fixpoint (`Chain`, `chainRes`,
`omega_chain_colimit`, `colim_unique`, `guardStep`, `stream`, `guarded_fixpoint_unique`,
`serialization_semantic`, and the dephase anti-fiat chain); the three honest narrowings
(constant-in-`n` chain, no general colimit machinery, the pathologies refuted in the
falsifier rather than the file).

§3.5: U1's factoring direction (`Cocone`, `cocone_gap`, `cocone_factors`, `cocone_unique`,
`omega_chain_colimit_up`) with the leg-forced caveat carried; U2 (`blockOps`/`blockOps_tp`,
`injLOps`/`injROps`, `copairOps` over the disjoint-union index, `proj_not_tp`, and
`cpm_coproducts_not_products` as the pair); U3 (`GradedPresheaf` statement-level, the
covariant `GradedChain` mirror, `growContra_not_tp`, `grow_chain_colimit_grain`, the
unbounded growth) with no universal property claimed at the graded grain and the
named-not-built list pointing at §4.

§3.6: `sl2(ℚ(i))` as three matrices with their commutators, `SymL l` of dimension `2l+1`,
the coefficient action and `sl2_rep_comm_*`; `sl2_irred` for every `l` with the proof shape
written out (distinct `H`-weights, the kill step's Lagrange kernel, `|c|² ∈ ℚ`, the
truncation instead of a re-indexed sum); `sl2_irred_7`/`so2_lines_7` kept named; the
falsifier pair `so2_lines`/`so2_line_not_sl2`; why the coefficients are `Int`; the
finite-door contrast at ℓ = 3 cited from `geometry-lean` (Phase Y, Phase Z-b, the
`split_book`/`split_disjoint` split 7 = 3′ + 4) through a new `[GL]` ledger row — cited,
never imported; and the fence "irreducible under `sl2(ℚ(i))`, the Lie algebra of SO(3)"
with that link labelled [INTERPRETATION].

**The gates grew, and each growth was falsified before it was trusted** (mutations on /tmp
copies, MEASURED). `sync-check.sh` now pins `C.*` as well as `Cpm.*`/`CpmBridge.*`/
`Dcare.*` — the w313 review's should-fix, because §3's intro promised every backticked lane
name resolves while `C.IsNonneg`/`C.conj_conj`/`C.conj_mul` were pinned by nothing:
`C.IsNonneg` → `C.IsNonnegg` now gives exit 1 ("no such declaration"), and the same copy
was ALL GREEN before the widening. A backticked span containing `/` is dropped before the
name scan, so the path `Cpm/C.lean` cannot be misread as the name `C.lean` (mutation:
inserting it leaves the gate green). `paper-check.sh` rule 1 gained the three new
subsection strings — deleting any one gives exit 1 "FAIL section missing" — and rule 7b now
skips a bracket group by its FIRST word rather than by exact match, so a label written with
an ASCII hyphen is a label and not a spurious citation (w313's nice-to-have: the ASCII-hyphen
mutation used to fail, now it is green, while a body-only `[Nak00]` still fails). The
`citations.md` "used in" cells for `CCS` and `CCS-sim` no longer claim §4 (which cites only
`[PS]`), and the new `GL` row says the neighbour lane is read-only and not pinned here. The
geometry names in §3.6 ARE backticked — `split_book` and `split_disjoint` in paper.md:360,
`Geo/Ladder.lean` beside them — and are deliberately unpinned: `sync-check.sh` scans only
`Cpm.*`, `CpmBridge.*`, `C.*` and `Dcare.*`, so a neighbour lane's declarations are cited,
never resolved here, and no gate of this lane pretends otherwise.

Word count 6625 → 9672 (ceiling 11000; the P3 budget was ~3.5k and the three subsections
spend it). `cpm-check.sh` is untouched: its rules glob the Lean sources, so `paper/` enters
only rule 6's manifest, regenerated through the gate's own pipeline.

### P4 — submission readiness (w316)

**The four literature rows were re-fetched**, as P3's note said they must be: `Sel07`,
`SV06`, `Bir12` and `AM13` now carry `verified (network: Crossref, 2026-11-27)` with DOIs,
replacing the `verified (physical-iso ledger: …)` form. Two rows were corrected against the
fetch: `Bir12`'s title gains its subtitle (*step-indexing in the topos of trees*) in both
`citations.md` and the paper's References, and `AM13` gains its pages (197–208). `Sel07`
(ENTCS 170, 139–163) and `SV06` (MSCS 16(3), 527–552) matched the transcribed metadata
exactly.

**The `§3.6` pointers were disambiguated.** P3 gave this paper a §3.6 of its own, which
turned seven bare `§3.6` references to the *sibling* paper's section into pointers that
would land on the `sl2` rung. They now read `§3.6 of [PS]`; the two that were already
unambiguous ("the sibling paper's §3.6", and "In *Conservation as Grammar* [PS], §3.6")
were left alone.

**A `Reproducibility` note in §2.2** states the whole gate as one command line and that it
runs offline (no `[[require]]`, empty package list). Word count 9672 → 9760 (ceiling 11000).

### P5 — the QGDT frame, the experiments, and the stale fences (w320)

**The frame.** The human set the paper's frame on 2026-11-27: *this is as far as we can
get with proofs; here are the experiments that would prove it physically*. P5 writes that
frame into the paper rather than around it. The title is now *Quantum guarded domain theory,
mechanized as far as proofs go: a runnable CPM(FdHilb) presheaf semantics and the experiments
that would settle the rest*. Alternatives recorded for the human, not taken: (a) *As far as
proofs go: a CPM(FdHilb) presheaf semantics, its fences, and the experiments that would
settle the rest* (drops "quantum guarded domain theory" from the title); (b) the P1–P4 title,
*A runnable CPM(FdHilb) in pure-core Lean: presheaves, the shift, and the guarded fixpoint*
(the construction's title, not the frame's); (c) *The quantum guarded domain theory question
at finite grain: what a proof assistant settles, and what only an experiment can* (the
blueprint's second candidate, sharpened to the frame). Each is a one-line change to
`paper/paper.md` and to nothing else; the fences do not name the title.

**The stale fences repaired (U4's review, should-fix), paper and gate together.** The counts
are the gate's own, re-measured on this tree: `paper.md` said 347/72/36 lane files at three
places (abstract, §2.3 twice) and the fence literal said "347 theorems audited"; the tree
measures **365 theorems audited, 75 choice-free, 38 lane files — 42 under the manifest,
which also counts the paper slot's four**, and that is what the paper now says at :13, :225,
:250 and :428. The graded-grain claim was worse than stale, it was false: the paper said "No
universal property is claimed at the graded grain" in a table row and in a Scope bullet,
while `grow_chain_colimit` now states one. Both now carry the U4 truth — the levelwise
colimit, its stabilization lemma, its finite levels, its factoring and its uniqueness, in
the covariance home `GradedChain`, with `growColim_not_contra` proving that the contravariant
read is not a channel for every `n < m` so that the lane's `Presheaf` cannot host it. §3.5
gains a U4 paragraph, §2.3's table row is `grow_chain_colimit`, and the §4 bullet is the
fence in its new form.

**The gate's fences changed with the paper, and each change was falsified.** Rule 2's literal
strings: "347 theorems audited" → "365 theorems audited"; "No universal property is claimed
at the graded grain" → "The growing chain's universal property is claimed in a covariant
home"; and one NEW fence, "No experiment can settle the denotation", which is what stops §5
from being read as evidence. Rule 1 gains one required section ("The experiments that would
settle the rest"). Four mutations on a /tmp copy of paper.md + citations.md, each RED on its
own line (MEASURED): the old count restored → `FAIL scope sentence missing: '365 theorems
audited'`; the old graded-grain fence restored → `FAIL scope sentence missing: 'The growing
chain's universal property is claimed in a covariant home'`; the new §5 fence replaced by its
negation → `FAIL scope sentence missing: 'No experiment can settle the denotation'`; the
section retitled away → `FAIL section missing: The experiments that would settle the rest`.
The U4 review's falsifier is therefore closed in the honest direction: `cpm-check` prints
365/75 and `paper.md:13` prints 365/75.

**The new §5, in the public phenomenology register only.** "The experiments that would settle
the rest" states three programmes and one refusal, all [PROJECTION]s: E1 the stroboscopic
serialization test (one control operation per period, the one-period map reconstructed by
quantum process tomography, the `n`-period map compared against the `n`-fold composite — the
physical reading of one channel per tick); E2 the joint-observable test on tensor streams (an
effect spanning several ticks, and whether the joint statistics are determined by the
single-tick map — the Q1 pin the probes measured absent, and the falsifier that reads as
"uniqueness does not live at any finite grain"); E3 the count test (an emission record with
mass at two in a tick or at a silent tick as the alternatives). Then what no experiment can
settle: the denotation bridge (an identification of two formal systems, not a process), wall
1 (a fact about a type), Q1 at the limit (a question about a category) — and the statement
that a test requiring the sibling program's private experimental setting is withheld rather
than sketched. The Charlie rule (ledger #735) is held: no working-geometry or cosmology
content, no board, nothing private, and nothing here names one. References go to §6;
`CN97`, `BDP15` and `CDP09` are three new rows, each fetched from Crossref on 2026-11-28
(DOI, container, volume, pages/article number, issue date from the fetch; `CDP09` carries an
article number because that is how Crossref holds it). Word count 9760 → 10910 (ceiling
11000; the §5 prose and the U4 paragraph spend it, and three long-standing paragraphs were
compressed rather than the fences).

**What stays open, restated in the frame.** Q1's uniqueness at the limit (posed, unanswered);
the denotation bridge (count-level only, [INTERPRETATION] and deferred); `Ind(CPM)` as a
category; arbitrary-diagram colimits and coequalizers; the higher-order wall (untouched); and
a growing chain whose tick is a general channel. The paper says each in §4 and says which of
them §5 can and cannot reach.

**Gate.** One command line, all exit 0:

```
cd cpm-lean && bash scripts/paper-check.sh && bash scripts/sync-check.sh \
  && ulimit -n 16384 && bash scripts/cpm-check.sh
```

#### W1 — leg B (the duplicable sector) — ADOPTED from cnc/wt/w336, integrated over leg A

**What landed (unit B1, w336; adopted here on top of A1).** `Cpm/Classical.lean`
(+ import in `Cpm.lean`, 11 `#print axioms` lines, manifest regen,
`notes/probes/falsify-classical.lean` committed FIRST on w336). The falsifier was
committed before the file it falsifies and restates every object under its own
name, so a wrong proof in `Classical.lean` cannot make it green. Leg B ran
PARALLEL to leg A, so the four shared files (`Cpm.lean`, `Audit.lean`, PLAN.md,
manifest) are re-applied here on top of A1's versions rather than merged, and the
review's wording fixes (w338 F1–F4) are folded in: the header no longer claims
"finite products", the paper cite is `physical-iso/paper.md:175,182`, each
theorem is cited for the index it actually drops, and `2 · matId` is corrected to
`2 · ones`.

**The theorem set, and what each answers.**

| name | statement | verdict |
| --- | --- | --- |
| `copy_tp` | the basis copy `K_c[p,a] = δ_{p.1 c}δ_{p.2 c}δ_{a c}` is TP at `Bool` | MEASURED: `Σ_c |c⟩⟨c| = I` |
| `copy_no_measure_not_tp` | the same list with the INPUT index dropped is not TP | MEASURED: `2 · ones`, via `one_add_one_ne_one` |
| `discard_is_trace_out` | the classical discard IS the lane's `trace_out` (`α = Unit`) | MEASURED: an APPLICATION of `trace_out_tp`, not a re-proof |
| `discard_one_kraus_not_tp` | a discard written as ONE Kraus (the covector `Σ_c ⟨c|`) is not TP | MEASURED: rank one, entry `(true,false)` = `1` where `matId` has `0` |
| `marginal1_tp` | the Kronecker pair's `Tr₂` (`π₁`) is TP | MEASURED: `trace_out_tp` at `Bool` |
| `marginal2_tp` | the Kronecker pair's `Tr₁` (`π₂`) is TP | MEASURED by computation on the product basis |
| `classical_pair_has_tp_projections` | both marginals TP **and** `¬ IsTP … (projOps Bool Bool)` | MEASURED: the direct-sum refusal is CITED (`proj_not_tp`, §11) |
| `copy_ne_tensor_square` | `Δ(|+⟩⟨+|) ≠ |+⟩⟨+| ⊗ |+⟩⟨+|` | MEASURED at `((true,false),(true,false))`: `0` vs `1` |
| `copy_counit_up_to_dephase_left/right` | `Tr₂ ∘ Δ = dephase` and `Tr₁ ∘ Δ = dephase` | MEASURED at `Bool` |
| `counit_fails_off_classical` | on `|0⟩⟨1|` the same composite is not the identity | MEASURED |

**The finding that changed the plan's wording, and it is the honest one.** Leg B
item 8 of the plan expected the comonoid laws "cheap by concrete-entry csimp".
Attempting `Tr₂ ∘ Δ = id` FAILED, and the failure is structural, not a proof
obstacle: on an arbitrary state `Δ` measure-and-prepares and the marginal leaves
`diag ρ`, so the co-cunit law holds only up to DE-PHASING. The file therefore
states `Tr₂ ∘ Δ = dephase` / `Tr₁ ∘ Δ = dephase` and, as a refutation,
`counit_fails_off_classical`. That is exactly the plan's leg-B falsifier (ii)
MEASURED rather than assumed: the triangle/counit laws fail for the morphisms of
ALL of CPM, so the classical sector must be restricted to the
dephasing-invariant channels (`IsClassical` closure is B2). No claim of a
comonoid law on the whole category is made anywhere; no Frobenius structure is
claimed; coassociativity is NOT proved.

**The honest claim, as the file's header carries it.** Over CLASSICAL objects the
Kronecker pair's two projections ARE TP channels (`marginal1_tp` /
`marginal2_tp`) — the classical-structure reading of the duplicable knower. That
is the whole of the product claim: the product's UNIVERSAL PROPERTY on the
classical subsector (the triangle laws, `pair_tp`, `tpSum_kron`, the `IsClassical`
closure) is B2 and is NOT claimed here. Over QUANTUM objects the sector has none,
in two independent measured sentences: the tensor diagonal is not the copy
(`copy_ne_tensor_square`) and the direct sum's "projection" is not a channel
(`proj_not_tp`, §11). "CPM is cartesian" and "CPM has finite products" remain
FALSE and are not claimed. W1 closes for the DUPLICABLE sector at this grain.

**Grain, stated so the row is not over-read.** The definitions are for an
arbitrary index type with decidable equality; the CHANNEL verdicts are computed
at `Bool` with `bitAs = [true, false]` (anti-fiat: core `Rat` is irreducible, so
only a case-splittable index type is evaluable). The arbitrary-basis lift is
B3 and is NOT claimed. `tpSum_kron`, `pair_tp`, the product's two triangle laws
and the `IsClassical` closure are B2 and are NOT in this unit: `Classical.lean`
proves the two marginals ARE the projections, not that they form a product's
universal property. Nor does TP alone single out measure-and-prepare: the
single-Kraus isometry `Σ_c |c,c⟩⟨c|` is TP as well, and what the copy adds is the
MEASUREMENT — the index `copy_no_measure_not_tp` shows to be load-bearing. The
BASIS index is load-bearing for the DISCARD (`discard_one_kraus_not_tp`).

**Gate.** One command line, all exit 0:

```
cd cpm-lean && ulimit -n 16384 && bash scripts/cpm-check.sh \
  && bash scripts/paper-check.sh && bash scripts/sync-check.sh
```

MEASURED: `ALL 7 RULES PASS`, `385 theorems audited / 76 choice-free` (374/76 at
leg A alone, 376/75 at leg B alone — the integrated tree is leg A's 374 plus this
leg's 11) and `falsify-classical` compiling standalone under rule 7;
`paper-check` and `sync-check` stay green because the paper is untouched. NOTE
for the paper unit: `paper/paper.md` still prints 365/75, so its count is now
STALE by both legs (385/76 in the tree). That is a paper unit's edit (the fence is
content-pinned and `paper/` is out of this unit's scope), not a green-gate
excuse: `paper-check.sh` pins the LITERAL sentence and does not recompute.

#### W1 — units B2 + C1 (w340): the product's universal property at the classical grain, and the data-only record

**What landed.** Two units, one branch (`cnc/wt/w340`, cut from `7a296b1` —
legs A+B landed), the falsifier FIRST.

1. `Cpm/Classical.lean` §6 — 14 theorems, the product's universal property on the
   dephasing-invariant sector. `tpSum_kron` is the crux the plan priced at 80–150
   lines and it is **~25**: one entry-level AC step (`conj_mul_entry`) plus two
   applications of the stage-1 factorization `sumL_map_kronElems` (MEASURED in
   `/tmp` before it was written; the price was wrong in the plan's favour, and
   this is the second leg-B item whose estimate was high by 4–6×). Then
   `matId_kron`, `pair_tp` (`f ⊗ g` of two TP channels IS TP, general index
   types), `pair_coproduct_not_tp` (pair the copy with the DIRECT SUM's `projOps`
   and the Kronecker list is NOT TP — the "non-classical object" arm, and the
   reason `pair_tp` is about `A ⊗ B` and not about "products" in general),
   `dephase_fixes_diagonal` + `pair_triangle_left`/`pair_triangle_right` (the two
   TRIANGLE LAWS, `π₁ ∘ Δ = id` and `π₂ ∘ Δ = id`, composed from the landed
   `copy_counit_up_to_dephase_*`), `triangles_hold_only_on_classical_grain` (both
   with the off-diagonal refutation in ONE conjunction), `IsClassical` with
   `isClassical_dephase`/`id`/`comp` (the sector is a subcategory, by `cpm_comp`),
   and `pairDephase_tp`/`pairCopy_tp` (the classical structure closed under `⊗`,
   each by `pair_tp` applied to itself).
2. `Cpm/Denote.lean` — 15 theorems, the type→object table as DATA. `inductive Typ`
   = `unit | content | knower | prod | hom` (the object formers only; `▷`/`fix`
   are the presheaf side, so they are not formers and the guarded stream is the
   record's `guarded` field, the lane's `growChain`). `obj` is
   `Unit / Bool / Bool / obj T × obj U / obj U × obj T` — the arrow's object is
   the Choi carrier's INDEX (`homCarrier α β = Mat (β×α)(β×α)`), so
   `denote_arrow` is `rfl`. `structure Denote` has fields
   `obj/basis/decEq/classical/guarded` and **no soundness field**; the citations
   are theorems (`denote_knower_copy` = `copy_tp`, `denote_prod_copy_tp` =
   `pairCopy_tp`, `denote_guarded_stream` = `growChain_isLaw`), and
   `denote_sound` is their conjunction — the honest statement that every field is
   an inhabitant of the lane.
3. `notes/probes/falsify-denote.lean` — 10 arms, committed FIRST (`8b4fd68`)
   before the B2 section and before `Cpm/Denote.lean` existed, with §3 appended
   in the commit that landed the record (the record arms can only be measured
   against the real structure). Arms: the pairing is TP for two identities and
   NOT TP with `projOps`; both triangles hold on a dephasing-invariant state and
   each fails for a mutated copy (the measurement index dropped: `1 + 1` where
   `matId` has `1`); the off-classical refutation cited; the record is data
   (`probe_denote_is_data`) with the missing-field arm MEASURED as a compile
   error, not a theorem.

**The finding that is NOT a claim, and the brief's locator correction.** The
GENERAL universal property — `π₁ ∘ ⟨f,g⟩ = f` for arbitrary classical `f, g` — is
NOT in §6, and the reason is measured rather than stylistic: its one missing step
is the marginal's naturality `Tr₂ ∘ (f ⊗ g) = f ∘ Tr₂`, which needs the partner
factor to be **UNITAL** (`Σ_c L(c,c₁)·conj(L(c,c₁')) = δ`), not merely TP. The
basis copy is TP and NOT unital (`Σ_c |c,c⟩⟨c,c|` is rank-deficient on the pair),
so the general triangle would have a hypothesis the sector's own copy fails. The
provable triangle is the DIAGONAL one, on dephasing-invariant states. §6's header,
the probe's header and this record all say so rather than banking the stronger
sentence.

The brief cites "the paper's §3.6 fence" for the open bridge. MEASURED:
`paper/paper.md`'s own §3.6 is "the sl2 rung" (`paper.md:374`) and fences no such
thing; the bridge is fenced at `paper.md:340` ("Nothing in the file is a functor
between the two systems") and `paper.md:24` ("the denotation bridge compares counts
and nothing more"), and §3.6 of the SIBLING paper [PS] is the open problem
(`paper.md:74–79`). `Cpm/Denote.lean`'s header cites the two real fences and says
so.

**The table, and what it does NOT buy.** Every type former now denotes an object
with the right structure, and every structural operation the calculus uses at
those types (tensor, copy at the knower, discard at the weak sort, marginal
projections) is a CHANNEL. What does not exist: any denotation of DERIVATIONS —
no functor from terms to channels, no soundness theorem identifying a term with a
channel. The object-level denotation bridge STAYS OPEN; the count-level bridge
(`Bridge.lean`'s `serialization_meets`) shares an INDEX and not objects.

**Gate.** One command line, all exit 0:

```
cd cpm-lean && ulimit -n 16384 && bash scripts/cpm-check.sh \
  && bash scripts/paper-check.sh && bash scripts/sync-check.sh
```

MEASURED: `ALL 7 RULES PASS`, `414 theorems audited / 81 of them choice-free`
(385/76 before this unit: +14 B2, +15 C1; the five `basis_*` citations are
axiom-free `rfl`s, which is the whole of the +5 choice-free), 48 manifest files,
`10 Lean probe(s) compile standalone` (9 before — `falsify-denote` is the 10th),
`PAPER-CHECK: ALL GREEN` and `SYNC-CHECK: ALL GREEN` because `paper/` is untouched.
NOTE for the paper unit: `paper/paper.md` printed `365 theorems audited` at this
point, STALE by legs A, B, B2 and C1 (414 in the tree), because `paper-check.sh`
pins the LITERAL sentence and does not recompute. **Closed by P6**, which rewrote
the fence and every count in the same commit.

### P6 — the forced W1 amendment, the companion section, and the count repair (w342)

**Why the paper had to move.** W1's hedge ("untouched, and fenced") was written
before legs A, B, B2 and C1 existed. It is now false as a hedge and true only in a
sharper form, so §1.2's wall-1 bullet is rewritten to the measured statement:
cartesian closure refuted in-tree (`Cpm.cpm_coproducts_not_products`,
`Cpm.proj_not_tp`); monoidal closure refuted too — the Choi hom-object exists and
carries its points (`Cpm.homPoint_isSumSq`), but the evaluation is not a channel
(`Cpm.eval_not_tp`) and currying breaks trace preservation by the `d_β`
normalisation (`Cpm.currying_not_tp`), which is a normalisation and not the
discard refusal the toy probe blamed; the duplicable sector closes (`Cpm.copy_tp`,
`Cpm.marginal1_tp`/`Cpm.marginal2_tp`, `Cpm.pair_tp`, the two triangle laws on the
dephasing-invariant grain, `Cpm.isClassical_comp`) with the co-counit law failing
off-sector (`Cpm.counit_fails_off_classical`); and the type-object table closes as
DATA (`Cpm/Denote.lean`, `Cpm.record_is_data_only` measuring that a wrong record
typechecks). Every name is pinned by `scripts/sync-check.sh`.

**The companion section (§2.5, new).** `cpm-lean-mathlib/` as a sibling lane, its
tarball-at-pinned-SHA route with zero git, its one-time 3049-target closure build,
its eight-rule gate (namespace hygiene, no cross-import, the public tree
re-verified read-only), and its two payoffs: `choi_psd_iff_kraus_ℂ` two-way over ℂ
with the ℚ(i) `J = [[3]]` witness standing beside it (the gap is the content), and
`growInd` with `growInd_universal`/`growInd_colimit` and non-representability
named-not-proved. Companion totals 31 theorems, standard three axioms.

**Count repair, paper and gate together.** The pinned fence literal
`365 theorems audited` → `414 theorems audited`, and every `paper.md` occurrence
(abstract, §2.3 twice, §4's axiom bullet) now 414 audited / 81 choice-free /
44 lane files / 48 under the manifest; the companion's 31 lives in §2.5 only.
Rule 5's dead-name ban gained the one exclusion its own comment now states: the
bare `choi_psd_iff_kraus` is still a failure, while the companion's `_ℂ` theorem is
a different statement in a different namespace. Mutations on /tmp copies of
`paper.md` + `citations.md` (MEASURED): old literal restored → `FAIL scope sentence
missing: '414 theorems audited'`; new literal negated → the same FAIL; the `_ℂ`
name replaced by the bare dead name → `FAIL the superseded name`; companion section
retitled away → `FAIL reference CML has no citations.md row` once the row is
removed. §4's cannot-reach list drops the two items now closed (the one-way
Choi–Kraus narrowing, `Ind(CPM)`) and keeps cartesian closure, the denotation
bridge, Q1 at the limit, growing-chain non-representability and arbitrary-diagram
colimits. Word count 10910 → 10995 (ceiling 11000): the amendments spend it and §5
plus §3's longest paragraphs were compressed rather than the fences.

### The completeness batch (w345): five queued items

**Item 1 — `copy_not_unital` (§6).** The §6 header called the basis copy "TP and
NOT unital" and called that measured, with no theorem in tree. Landed:
`¬ Cpm.IsUnital bitAs bitAs (copyOps (α := Bool))` at the pair entry
`((true,false),(true,false))` (the copy's `KK†` sum is `C.zero`, `matId` has
`C.one`), audited, and cited from the §6 header. Closes the w340 review's
nice-to-have 1.

**Item 2 — the arbitrary-basis lift (B3).** `eval_not_tp_general` lifts the
`Bool` verdict to ANY index types and enumeration: a source point `p` with
`p.1.2 ≠ p.2` has TP entry `C.zero` where `matId` has `C.one`. The other two A1
witnesses did NOT land: `eval_computes`' general form is a nested
`kronElems`/`sumL` reshape (a long proof, not attempted to a guess) and
`currying_not_tp`'s general form is a `d_β` non-negativity argument (needs
`1 + 1 + rest ≠ 1` over `C.IsNonneg`). Both are named in the theorem's docstring;
the boundary is real, not a silence.

**Item 3 — `pairing_tp` and the marginal-naturality wall.** `pairing_tp`: the
composite `⟨f,g⟩ = (f ⊗ g) ∘ Δ` is a channel for any TP `f, g` (`tp_comp` of
`copy_tp` + `pair_tp`). The marginal's naturality `Tr₂ ∘ (f ⊗ g) = f ∘ Tr₂` did
NOT land as a theorem (the same nested-sum reshape as item 2). MEASURED by the
new probe `notes/probes/marginal.py` (a `Fraction` model that FIRST reproduces
the landed `copy_counit_up_to_dephase_left`, so a disagreement is the claim's):
the identity HOLDS for a partner that is TP and NOT unital — the copy's own
profile — and FAILS for a partner that is unital and NOT TP. **TP, not
unitality, is the load-bearing hypothesis.** §6's header's mechanism sentence was
therefore corrected to say so; the restriction that stands is the dephasing one
(the copy's co-counit law is `Tr₂ ∘ Δ = dephase`). The general triangle is still
unstated, but as SCOPE, not as an unattainability claim.

**Item 4 — the growInd non-representability spike (companion).** MEASURED that
the dimension-only route does NOT prove non-representability: representability
would supply a CHANNEL from each level into a fixed `X`, and channels exist from
any dimension into a fixed one (the trace into `⟨1⟩` is a legitimate cocone leg),
so no inequality on `X.dim` follows. The honest half landed:
`Companion.growFun_dims_unbounded : ¬ ∃ d, ∀ n, (growFun.obj n).dim ≤ d` (the
32nd audited companion theorem), with the boundary in `Companion/Ind.lean`'s
header: the residue is `Cpm`'s channel-rank invariant (plan Q4), not a `dim`
argument.

**Item 5 — the four companion-gate rule-5 holes.** (a) the forward scan's
attribute group `?` → `*` (defensive: MEASURED Lean 4.35 rejects stacked
`@[a] @[b]`, so no reachable source escapes today); (b) names are interpolated
as LITERALS (`rg -x -F`), so a `?` in a theorem name no longer masks a missing
audit; (c) the comment-blanking pre-pass tracks `"…"` strings and `--` line
comments (byte-identical on all 6 real files, MEASURED); (d) the scan corpus is
`mktemp -d` with an EXIT trap. Each hole was falsified before (old bytes: PASS)
and after (new bytes: FAIL / clean).

**Counts and gate.** cpm-lean: 417 theorems audited (414 + `copy_not_unital` +
`eval_not_tp_general` + `pairing_tp`), 10 Lean probes + 6 python probes under
`notes/probes`; companion: 32 audited (31 + `growFun_dims_unbounded`). `paper/`
untouched — `paper.md` still prints 414, so the paper unit owes a count bump.
