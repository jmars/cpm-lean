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
2. Pure core keeps the axiom policy at **{propext, Quot.sound}, zero Classical.choice,
   zero sorryAx** — consistent with dcare/geometry-lean (MEASURED audits), and the
   lane's theorems stay usable inside dcare-style gates. Mathlib forces declaring
   choice (brief's own warning, §2b).
3. Zero-dependency means `lake build` is offline and deterministic, and the gate
   cannot trip on network or a moved upstream (the v4.35.0 pin problem disappears).
4. The runnable-instance requirement (anti-spin-by-fiat) is met by concrete
   `Fin n` matrices over hand-rolled ℂ — spike10 MEASURED the skeleton compile.
The mathlib option is **not** discarded: stage 3–4 (functor categories, ω-chain
colimits) is where mathlib's CategoryTheory would pay, so the lane reserves a
`cpm-lean-mathlib/` companion pattern (mirroring dcare's `restricted/` isolation:
compiled separately, never imported by the public build) to be decided at the stage-2
review with fresh measurements. That decision is recorded here, not built now.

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
  paper/                   THE PAPER SLOT — designed, not written (ledger #1234):
                           paper.md / citations.md / gates added here later WITHOUT
                           restructuring the lane; nothing in this unit creates it.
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
   on the audit output: `sorryAx` (geo-check.sh:49-52), **`Classical.choice`** (this
   lane's stricter rule — pure-core zero-choice; spike10 MEASURED that `simp` leaks it,
   so the ban is what enforces the policy), and `Lean.ofReduceBool` (no native_decide;
   aion/scripts/check-lean-guard.sh:2 pattern). Every axiom printed must be in
   {propext, Quot.sound}.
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
   fails loudly if it ever dirties the calculus. No top-level gate enumerates lanes
   (MEASURED: the lane gates are channel-sim/check.sh, aion/check.sh,
   dcare/scripts/lean-check.sh, geometry-lean/scripts/geo-check.sh,
   physical-iso paper-check/sync-check — each reads only its own tree plus
   dcare/lean), so adding `cpm-lean/` breaks nothing.
7. **Probe discipline** — any spike cited by a future paper slot compiles standalone
   via `lake env lean` (lean-check.sh:38-47 pattern).

## 5. Axiom policy (chosen and justified)

**Allowlist {propext, Quot.sound}; zero Classical.choice; zero sorryAx; mechanically
enforced by gate rules 4-5.** Justification: (a) consistency with the dcare/geometry
lanes whose audits MEASURE zero choice, keeping this lane's theorems importable into
dcare-style zero-choice gates; (b) the brief's warning that the dcare zero-choice
allowlist cannot carry a mathlib route is exactly why the lane is pure core; (c)
MEASURED caveat recorded for the coders: `simp`/`by_cases` can leak
`Classical.choice` in pure core (spike10), so the proof-style rule is rfl/rw/cases
first, and if a genuinely needed proof requires choice, that is a policy exception to
raise with the human (ledger row), never a silent carry.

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

### Stage 2 — CPM(FdHilb) via Choi-PSD / Kraus (`Cpm/Choi.lean`, `Cpm/Kraus.lean`, `Cpm/CPM.lean`)
A channel A→B = CP TP map, represented two ways and proved equivalent:
- Choi: `J : Mat (A⊗B)`, `IsPSD J ∧ partialTrace_B J = matId` (TP). Kraus: a list
  `Kᵢ : Mat A B` with `Σ Kᵢ†Kᵢ = I`.
- Theorems: `choi_psd_iff_kraus` (THE stage-2 content: Choi PSD ⟺ Kraus form),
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

## 7. Correctness-critical surface (named)
- **The Choi–Kraus equivalence** (`choi_psd_iff_kraus`, stage 2): if the two
  representations are proved equivalent with a wrong TP condition, every downstream
  theorem inherits it. The delicate clause `trace_out† = prepare(I)` (unital-not-TP)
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
- `simp` leaking `Classical.choice` (MEASURED spike10): a zero-choice gate would go red
  mid-stage — symptom: gate rule 4 FAIL on an otherwise green build; remedy is
  proof-style (rfl/rw/cases), and a genuine need is a ledger exception, not a bypass.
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
   recommend Choi-PSD primary (the TP condition is one equation `Tr_B J = I` and PSD
   is the order predicate), Kraus derived via `choi_psd_iff_kraus`.
3. Paper slot go/no-go after stage 2 — human's call (ledger #1234); recommendation:
   decide only with a landed runnable instance and a falsifier on record.
