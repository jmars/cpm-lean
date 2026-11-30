# Quantum guarded domain theory, mechanized as far as proofs go: a runnable CPM(FdHilb) presheaf semantics and the experiments that would settle the rest

*derivation-of-care research program — cpm-lean artifact*

**Abstract.** In *Conservation as Grammar* [PS], §3.6 names an open problem and stops: a
*quantum guarded domain theory* — presheaves on the ordered naturals valued in
$\mathbf{CPM}(\mathbf{FdHilb})$, the shift functor $\triangleright$ as the later modality,
the guarded fixpoint as the unique productive solution [AM13, Bir12], and the calculus's
serialization theorem `Dcare.Serialization.chain_tick_buys_one` becoming a semantic
statement. This paper mechanizes the ingredients **as far as proofs go**, and says in the same
voice where they stop and what would settle the rest. The mechanized half is a runnable finite-grain instance in Lean
v4.35.0 with no dependencies at all: a CPM(FdHilb) over ℚ(i) built from core `Rat`,
presheaves on ω with channel-valued restrictions, the shift as a functor, the guarded
fixpoint as an ω-chain colimit *in the presheaf category*, finite coproducts with products
refuted, the levelwise colimit of a growing chain with its universal property, and the
`sl2` rung for every ℓ — 414 audited theorems, 81 of them choice-free, across 44 lane files
(48 under the gate's manifest, which also counts this paper's four), behind one gate that
refuses `sorry`, refuses dependencies, audits every axiom and re-verifies the tree it
reads. The three walls §3.6 of [PS] prices are not dissolved. Wall 1 is measured: cartesian
closure is refuted in-tree, monoidal closure too — the hom-object exists and its evaluation
is not a channel — the duplicable sector closes, and the type-object table is built as data.
Wall 2 is compiled as a theorem pair: the forward guardedness square of a daggered
family is not well-typed, and the transposed one is — a variance, not an oversight. Wall 3's
solvability is a theorem in the presheaf category and explicitly not in CPM. A sibling lane
that does carry a library contributes the two-way Choi–Kraus correspondence over ℂ, the
ind-object this lane cannot reach, and the denotation this lane's table does not carry (§4).
The other half is the boundary, drawn where the proofs put it: Q1's uniqueness at the
ω-limit is posed and unanswered, the denotation bridge compares counts and nothing more, the
ind-object's non-representability is named and not proved, and the full calculus has no
denotation — its app-free fragment's is the companion's (§4). Those are fences, not
failures, and §5 states the physical experiments that would speak to the empirical reading
of the open claims — and the ones no experiment can reach. The claim is the construction's
existence and its audit trail, never a denotation for the whole sigil.

**Keywords:** completely positive maps; dagger compact categories; presheaves; guarded
recursion; quantum guarded domain theory; mechanized mathematics; Lean 4.

## Labels

Every load-bearing claim in this paper carries one of four labels, following the convention
of the sibling artifact [PS].

- **[MEASURED]** — the claim is machine-checked in the lane `cpm-lean` (Lean v4.35.0), and
  the voucher is a named theorem that the lane's gate audits. The label means exactly: a
  proof assistant vouches for the statement, the statement is about the construction, and
  the axiom the proof used is inside the ratified allowlist (§2.3). A **[MEASURED]** claim
  whose name does not resolve in the tree is a gate failure, not a typographical slip:
  `scripts/sync-check.sh` pins every cited name to a declaration.
- **[COMPANION]** — machine-checked in the sibling lane `cpm-lean-mathlib` [CML] and cited,
  not re-run: its gate is the voucher, and neither its counts nor its names are pinned here
  (§2.5 says which of its claims rest on it).
- **[INTERPRETATION]** — a reading: a mapping between the construction and the language of
  the sibling paper's dictionary. Interpretations are this paper's contribution where they
  occur, they are not theorems, and each one says so where it carries weight. The
  identification of the lane's tower levels with the calculus's unfold stages is the
  largest of them, and it is deferred, not assumed (§2.4).
- **[PROJECTION]** — a statement about what a *later* construction could exhibit. A
  projection is not evidence, constrains nothing, and is used here only to say what the
  lane does not do.

The reader should hold one distinction fixed, as the sibling paper asks. A theorem about a
formal system is a statement about what the system's own rules admit. Nothing here says
anything about the world; the lane is mathematics about a dictionary, and the one row that
would leave mathematics — the reading of a physical tick — stays in [PS] and is cited,
never re-derived.

## 1. Introduction

### 1.1 The target, restated

The sibling paper's §3.6 ends its semantic bridge at the tick [PS]. Its two halves exist in
the literature — the guarded side [AM13, Bir12] and the channel side [Sel07] — and their
composition, to that paper's knowledge, does not. The target it names is a
**quantum guarded domain theory**: presheaves on the ordered naturals valued in
$\mathbf{CPM}(\mathbf{FdHilb})$, with $\triangleright$ the shift functor, the guarded
fixpoint denoting the unique productive solution, $\triangleright A$ reading as "$A$ one
tick later", and the calculus's serialization theorem becoming semantic — the denotation
applying exactly one channel per tick.

Three walls stand between the ingredients and the composition, and §3.6 of [PS] prices them:
higher order (CPM(FdHilb) is not cartesian closed, the obstruction the quantum
λ-calculus's denotational program left open [SV06]); the stream objects (no infinite stream
lives in a finite-dimensional category, so the presheaf tower must supply them, and the
guard's gate meets the dagger's adjoints there); and solvability (a guarded fixpoint needs
solution objects with ω-limit structure, and on the quantum side no such enrichment is
standard). §3.6 of [PS] summarizes the stakes in the sentence this paper must not inflate: *"We
state the target, the ingredients, and the walls. The construction is open."*

This paper reports what happened when the target's ingredients were built at finite grain in
a proof assistant, and what each wall looks like once it is a statement rather than a slogan.
It is not a solution to the open problem, but the first runnable instance of the ingredients
in one tree, with the walls where they actually are.

### 1.2 The three walls, priced

**Wall 1, higher order: measured in both directions, and the frontier drawn.**
$\mathbf{CPM}(\mathbf{FdHilb})$ is not cartesian closed [SV06], and the lane now refutes
closure twice rather than leaving it a hedge. Cartesian: the projection out of a direct sum
is not a channel (`Cpm.proj_not_tp`), and one statement carries the pair
(`Cpm.cpm_coproducts_not_products`). Monoidal: the hom-object *exists* — the Choi carrier,
on which every channel is a point (`Cpm.homPoint_isSumSq`, by the one-way
`Cpm.kraus_choi_form`) — but its evaluation is not a channel (`Cpm.eval_not_tp`: the
`a1 = a2` projector where the identity has `1`), and currying does not carry trace
preservation to trace preservation (`Cpm.currying_not_tp`: the curried map of a TP channel
has TP matrix `1 + 1 = d_β` on the unit domain, the domain dimension exactly). That
negative is a normalisation, not the discard refusal the toy probe blamed [CCS-sim]: no
relaxation of the calculus removes it. What closes is the **duplicable
sector**: the basis copy is a channel (`Cpm.copy_tp`), the Kronecker pair's marginals are
channels (`Cpm.marginal1_tp`, `Cpm.marginal2_tp`), the pair map is (`Cpm.pair_tp`), the two
triangle laws hold on the dephasing-invariant states (`Cpm.pair_triangle_left`,
`Cpm.pair_triangle_right`), and `Cpm.IsClassical` is closed under composition
(`Cpm.isClassical_comp`) — while the co-counit law fails off that sector
(`Cpm.counit_fails_off_classical`), which is the measured reason the sector is restricted to
the dephasing-invariant grain. The **type-object story closes** with it: every type former
has an object of the lane's CPM, with the arrow on the Choi carrier's index
(`Cpm.denote_arrow`), the tensor on the Kronecker pair (`Cpm.denote_tensor`), the knower on
the duplicable sort (`Cpm.denote_knower_copy`), the guarded stream as the growing chain
recorded but not an object (`Cpm.denote_guarded_stream`), and the table *is data* — a record
with the wrong marking typechecks (`Cpm.record_is_data_only`), so the record is not the
evidence and `Cpm.denote_sound`'s citations are. Every name above is [MEASURED]. What none
of it buys is a channel-level exponential; the derivation denotation is the companion's (§4),
not this table's.
The reading that follows — wall 1 *located* rather than moved, a refutation on the quantum
side and a proved comonoid on the classical one — is [INTERPRETATION], and it is the reading
this paper insists on.

**Wall 2, streams and the dagger: compiled as a theorem pair.** The wall is not an
inconvenience to be smoothed; it is a variance, and the lane states it twice. It was first
measured at toy grain in the companion simulator [CCS-sim], and the Lean pair is that
measurement promoted to a theorem. In the abstract, `Cpm.dagger_shift_commutes` proves that
the dagger commutes with the shift as an equality of Kraus operators, while
`Cpm.guarded_dagger_contravariant` proves that a forward guardedness square for a daggered
family yields only the *transposed* square — the forward one is not well-typed, and the
theorem's hypothesis is the forward square it cannot keep.
At concrete grain the same pair appears as `Cpm.wall2_tower` and
`Cpm.discardFam_dagger_not_tp`. Both are [MEASURED]. The delicate clause §3.6 of [PS] names
— the partial trace's adjoint, unital but not trace-preserving — is a theorem here and not a
remark: `Cpm.trace_out_dagger_eq_prepare_unit` proves that the dagger of the trace is
`prepare(I)`, that `prepare(I)` is unital, and that it is **not** trace-preserving. That
clause is the one the care calculus's kernel bans [CCS], which is why it is worth a name.

**Wall 3, solvability: a theorem in the presheaf category, and only there.** The guarded
fixpoint exists as an ω-chain colimit in $[\omega^{\mathrm{op}}, \mathbf{CPM}]$, not in
CPM. `Cpm.guarded_fixpoint_unique` states the whole conjunction: any solution of the
guarded step equation is the canonical stream, any guess converges to it, convergence
stabilizes on a prefix, the chain's one-step restriction *is* the tick, and the restriction
family is unique among those satisfying the resolution law. `Cpm.serialization_semantic`
is the semantic form of `Dcare.Serialization.chain_tick_buys_one`: one channel per tick, at
every scale, never zero and never two. Both are [MEASURED]. Neither is a statement about
CPM(FdHilb) — that would be the W3 error §3.6 of [PS] warns about, and §4 fences it.

### 1.3 What "runnable" means here

The lane's contribution is not a new theorem of category theory. It is that the
construction *runs*: one command builds it offline, audits it, and refuses it if any part of
the audit fails. Three disciplines make the word honest.

**Every claim has a name, and every name is audited.** A theorem is [MEASURED] only if it
is declared in the lane's sources, printed by the lane's axiom audit, and its axiom set
inside the ratified allowlist. The gate checks completeness in *both* directions: a theorem
declared but not audited is a failure, and so is a name the plan promised that the tree
lacks (§2.2, rule 5).

**Every falsifier is committed before the construction it refutes.** The lane's probes under
`notes/probes/` are written and committed first; the gate compiles each standalone (§2.2,
rule 7). A probe that could only run beside the construction would not be an independent
control, so the probes are dependency-free by rule.

**A named gap is the result.** When a shape does not work, the lane ships the theorem that it
does not work rather than the prose that it might. `Cpm.growContra_not_tp` is the clearest
case: read in the presheaf direction, the growing embedding family is provably **not**
trace-preserving, so the graded shape was split in two and the negative half is a theorem
(§4). `Cpm.proj_not_tp` is the second: the projection out of a direct sum is not a channel,
which is how the lane knows CPM has coproducts and no products — [MEASURED] in both cases.

### 1.4 What this paper claims, what proofs cannot reach, and what would settle it

It claims: the target's ingredients exist in one runnable, audited tree at finite grain —
the scalars, the channels, the presheaf tower, the shift, the guarded fixpoint, the
colimits at the fixed and at the growing grain, and the `sl2` rung — with the wall-2
obstruction compiled as a theorem pair and the wall-3 constructions located in the
presheaf and graded-chain categories rather than in CPM [MEASURED throughout §2.3's table].

It does not claim, and the fences of §4 carry each one: that a denotation exists for the
whole calculus's sigil (the app-free fragment's is the companion's, §4; `app` is not, and
§2.4's bridge still compares counts); that Q1's uniqueness holds at the ω-limit (the question is
posed in-tree and unanswered); that *this* lane's ind-completion exists (the growing union is
not an object here — the companion builds the ind-object with its universal property, §2.5,
and non-representability is named there and not proved); that the higher-order wall is
dissolved (closure is refuted in both directions and the duplicable sector closes, §1.2, but
nothing here interprets a higher-order term); that the continuous symmetry group is
constructed (it is not — the lane has the Lie algebra $\mathfrak{sl}_2(\mathbb{Q}(i))$ and
says so); that the target category is ℂ-valued (it is ℚ(i)-valued here, the difference is a
theorem rather than a footnote, and the companion's ℂ theorem is filed as a theorem about
another field, never as this lane's proof); or that any of this is physics.

The frame's third clause is §5's. Three open claims have an empirical reading — one channel
per tick, a joint observable on a tensor-product stream, an emission count never zero and
never two — and §5 states the experiments that would speak to them, as [PROJECTION]s and not
predictions. The denotation bridge is not one of them: it is a mathematical identification,
not a statement about a process.

## 2. The lane and its gate

### 2.1 Pure core: ℚ(i), no dependencies

The lane is a Lean v4.35.0 project whose `lakefile.toml` declares no `[[require]]` and
whose `lake-manifest.json` records `"packages": []`. There is no mathlib, no battery, no
path dependency: `lake build` runs offline and has nothing to fetch. A construction offered as
the answer to "the ingredients exist but their composition is open" must be checkable by a
reader who has a Lean toolchain and nothing else; a lane needing a thousand-file library to
state its objects would move the question rather than answer it.

What replaces a library is a small amount of hand-rolled algebra. The scalars are ℚ(i),
represented as a structure of two core `Rat`s with the ring operations, conjugation and the
squared norm proved by hand. Matrices are functions, `Cpm.Mat A B` being `A → B → C`, with
composition, the identity, the Kronecker product and the trace; the dagger is conjugate
transpose. Positivity is *not* quadratic-form non-negativity: `Cpm.IsPSD` is the strictly
stronger condition that the matrix *is* a Hermitian square, `A = B†B`, from which a
non-negative trace follows (`Cpm.psd_trace_nonneg`); and channels are
Kraus-primary — a family $K$ with $\sum_i K_i^\dagger K_i = I$ — rather than Choi-primary.
The reason is measured: over ℚ(i) the two are not equivalent, and the two-way Choi–Kraus
statement is false, with $J = [[3]]$ a witness
(3 is not a sum of two rational squares) [MEASURED]. The lane therefore ships the one-way
direction `Cpm.kraus_choi_form` and states the other direction's failure in §4. Omitting the
converse is not a defect of the statement: over ℂ it holds, §2.5's companion proves it, and
the gap between the two fields is the content. The target category
is the completely positive maps of Selinger's construction [Sel07], at finite dimension,
over ℚ(i).

### 2.2 The seven rules as the epistemic instrument

The lane's gate is one shell script, `scripts/cpm-check.sh`, and it is the reason a
[MEASURED] label in this paper means something. Green requires all seven of:

1. **No `sorry` or `admit` token** anywhere in the Lean sources. A proof that does not
   exist cannot be spelled.
2. **An offline build with zero requirements.** Any `[[require]]` in the lakefile fails the
   rule, and so does any build error — this is what keeps the lane pure core.
3. **No live `sorry` in the build log.** A build reports an admitted declaration as a warning;
   only this rule turns that warning into a failure.
4. **The axiom audit.** Every public theorem is printed with the axioms it depends on;
   `sorryAx`, `Lean.ofReduceBool` and `Lean.trustCompiler` are hard bans, every printed
   axiom must lie in the allowlist, and the gate prints the choice-free count on every run
   (§2.3).
5. **Audit completeness in both directions.** Every theorem declared in the lane's sources
   appears in the audit, and every theorem name the plan promised is declared *and*
   audited. A theorem that escaped the audit would escape rule 4's net.
6. **The lane's own content manifest, and the read-only neighbour.** The tree's file hashes
   must match the recorded manifest, so a file cannot change without the manifest changing;
   and `dcare/lean` is re-verified against `geometry-lean`'s recorded manifest, so the lane
   fails loudly if it ever dirties the calculus beside it.
7. **Probe discipline, and the bridge.** Every probe under `notes/probes/` compiles
   standalone with no admitted axiom, and the bridge file compiles against the calculus's
   prebuilt oleans with its own axiom block inside rule 4's allowlist.

Rules 1–4 are the standard spine of a mechanized-artifact gate; rules 5–7 answer failure
modes the lane met in practice — a theorem outside the audit, a neighbour dirtied by a
convenient edit, a probe that only runs beside the thing it tests.

**Reproducibility.** The whole gate is one command line: `cd cpm-lean && bash
scripts/paper-check.sh && bash scripts/sync-check.sh && ulimit -n 16384 && bash
scripts/cpm-check.sh`. It is offline — no `[[require]]`, an empty package list, so `lake
build` fetches nothing — so a reader with a
Lean v4.35.0 toolchain and a copy of the tree re-runs every [MEASURED] claim in this paper
without a network.

### 2.3 Running totals, and one pricing lesson

The lane as it stands: **414 theorems audited, 81 of them choice-free, across 44 lane
files — 48 under the manifest, which also counts the paper slot's four — zero dependencies,
ALL 7 RULES PASS** [MEASURED — the gate's own output]. Nine of those
theorems carry this paper's argument:

| headline | what it states | label |
|---|---|---|
| `Cpm.chan_dagger_tp_iff_unital` | the dagger of a channel is trace-preserving exactly when the channel is unital — the dagger exchanges the two conditions | [MEASURED] |
| `Cpm.trace_out_dagger_eq_prepare_unit` | the partial trace's adjoint is `prepare(I)`: unital, and provably not trace-preserving | [MEASURED] |
| `Cpm.guarded_dagger_contravariant` | a forward guardedness square for a daggered family yields only the transposed square | [MEASURED] |
| `Cpm.guarded_fixpoint_unique` | the guarded fixpoint's unique productive solution, guess-independent, prefix-stabilizing, with the restriction family unique | [MEASURED] |
| `Cpm.serialization_semantic` | exactly one channel per tick, at every scale, never zero and never two | [MEASURED] |
| `Cpm.omega_chain_colimit_up` | the ω-chain universal property in $[\omega^{\mathrm{op}}, \mathbf{CPM}]$, with its constant-space caveat stated rather than smoothed | [MEASURED] |
| `Cpm.cpm_coproducts_not_products` | finite coproducts exist in CPM, and products do not | [MEASURED] |
| `Cpm.grow_chain_colimit` | the growing chain's levelwise colimit: stabilization, finite levels, every cocone factoring through it uniquely — in the covariant home, the contravariant read proved not a channel | [MEASURED] |
| `Cpm.sl2_irred` | the truncation closure is irreducible for every ℓ, with the ℓ = 3 instances kept as named theorems | [MEASURED] |

**The axiom policy, and why it is not the one the plan first asked for.** The allowlist is
the standard three — `propext`, `Quot.sound`, `Classical.choice` — with `sorryAx` and the
two `Lean` trust axioms banned outright. The plan originally asked for the zero-choice pair,
and the lane measured that this is unattainable *here*: every core `Rat` algebra lemma the
lane needs carries `Classical.choice`, and ℚ(i) is `Rat`-valued, so no theorem about ℚ(i)
can be zero-choice while stating its algebra with core `Rat` lemmas [MEASURED at stage 1,
27 of 27 lemmas]. The policy was ratified on that measurement rather than widened silently,
and the gate prints the choice-free count on every run, so drift toward choice is visible in
the output rather than hidden in a proof. 81 of 414 theorems are choice-free; the
other 333 depend on `Classical.choice` and nothing else outside the allowlist.

**One pricing lesson, recorded because it is a result.** The plan priced the `finRange`/`.val`
induction a growing-space embedding needs at 150–400 lines; it is roughly twenty-five, because
the induction already existed as `Cpm.sumL_map_ite` and the channel proof `Cpm.growRes_tp` is
one collapse lemma plus a rewrite [MEASURED]. A price quoted without a search of the existing
sum-induction lemmas is a guess, and §4's estimates should be read with that in mind.

### 2.4 The bridge, in one fenced paragraph

`Bridge.lean` is the lane's one file that reads the calculus [CCS]. It imports
`Dcare.Stream` and `Dcare.Phase` through the calculus's prebuilt oleans and sits *outside*
the lake library, so that the library stays dependency-free (rule 2) while the bridge is
still compiled and audited (rule 7). What it proves is that two independent counts meet at
the same index: the calculus counts unfoldings — `CpmBridge.dcare_serialization`, which is
`Dcare.Serialization.chain_tick_buys_one` imported and re-exported, not re-proved — and the
lane counts tick applications — `CpmBridge.tower_composite_is_stream` (the tower's `n`-step
composite is the `n`-fold tick), `CpmBridge.one_channel_per_arrow` (every arrow is one
channel, from `Cpm.serialization_semantic`), and `CpmBridge.cpm_seed_zero` (the seed
contributes zero). `CpmBridge.serialization_meets` states the meeting, and
`CpmBridge.serialization_meets_dephase` instantiates it on the dephasing tick.

**The bridge is a count-level comparison.** The two systems are *not* identified: the lane's
`stream` is a ℕ-indexed family of matrices, the calculus's `chainTyped n` a typed term of a
guarded calculus, and nothing here is a functor between them. Reading the
meeting as a denotation is [INTERPRETATION] and **DEFERRED** — the walls of the problem §3.6
of [PS] names remain, and the bridge asserts nothing about it. A named gap is the result.

### 2.5 The companion lane, and what a library buys

The lane's field is why two statements are one-way, so their two-way forms live in
a **sibling** lane, `cpm-lean-mathlib/` [CML] — not a subdirectory, because this lane's manifest
hashes every file under `cpm-lean/`, so a companion file inside it would force a public
re-hash on every edit. The fence runs one way: the companion reads this lane as a
path require, this lane never imports the companion, and the library lives in a tree the
public gate never reads.

**The route is a measurement** [COMPANION]. `lake`'s git is refused in this container and
mathlib's olean cache needs git to hash, so mathlib and its eight dependencies arrive as
code-load tarballs at pinned commits, declared as path requires, the committed manifest
all-path; the import closure is built from source once (3049 targets, 788 s on 32 cores),
after which every compile is seconds, and byte sentinels re-verify the pins on every run.

**Its gate is eight rules**: the seven above plus the one-way fence — namespace hygiene (every
declaration inside `namespace Companion`, so the public lane's clash class cannot recur), no
cross-import, and the public tree re-verified against its manifest. Its totals:
**31 theorems, standard-three axioms** [COMPANION].

**Payoff 1: Choi–Kraus, two-way over ℂ.** `Companion.choi_psd_iff_kraus_ℂ` states both
directions through a scalar bridge `Cpm.C → ℂ`: a matrix on `β × α` is the Choi matrix of a
TP Kraus family exactly when it is positive semidefinite with identity output-partial
trace. This lane's $J = [[3]]$ witness is not contradicted: the witness is the ℚ(i) obstruction,
the theorem is over ℂ.

**Payoff 2: the ind-object.** The growing chain becomes a functor whose arrows *are* that
chain, with no re-proof (`map_id` is the landed `growRes_self_action`, `map_comp` is
`growRes_action`); `Companion.growInd_universal` states the universal property — any cocone
has exactly one factor — `Companion.growInd_colimit` is the isomorphism making the object the
colimit of the chain's Yoneda image, with `Companion.growInd_canonical` the non-vacuity
check. Non-representability is named and not proved (§4).

## 3. The constructions

The lane's floor is five constructions and a bridge: the scalar field and its matrices (the plan's MatHilb); the category of channels, defined Kraus-primary; the bridge that reads the calculus and compares counts; the presheaf tower with its shift and the guarded fixpoint; and the colimits at the fixed and the growing grain, with the `sl2` rung that shares the lane's scalars. Each subsection names its files, the theorems that carry its claims, and the falsifier that runs beside it. Every backticked name of this lane (`Cpm.*`, `CpmBridge.*`, `C.*`) and of the calculus (`Dcare.*`) is pinned by `scripts/sync-check.sh`, so a name that does not resolve is a gate failure; the neighbour lanes' names (`geometry-lean`, `channel-sim`) are cited, not pinned.

### 3.1 The MatHilb skeleton

**What a library would have supplied.** Core Lean v4.35.0 has no `Complex`, no `Finset`, no `Real`, no `star`, no `∑` notation, and none of the tactics `ring`, `ac_rfl`, `norm_num`, `field_simp`, `linear_combination`; `CommRing` does not exist in core [MEASURED — the pure-core scout recorded in PLAN §2a]. The lane's scalars are therefore a structure of two core `Rat`s, `Cpm.C`, with `add`, `mul`, `neg`, `sub`, `conj`, `zero`, `one`, `ii`, `ofRat`, a squared norm `normSq` and a non-negativity predicate `C.IsNonneg`. Every ring identity is a manual proof over `Rat`'s own lemmas — `C.conj_mul` is one of the fifteen names the gate refuses to lose — and the scalar laws close under a hand-written tactic `rat_ring` that unfolds the operations, distributes products over sums and reorders. That is the price of zero dependencies, and it is paid once.

Two lessons recur: `rat_ring` cannot reorder a *sum*, so the SO(3) rung's coefficients are cast through `Int` to keep the sign of a weight `2ℓ−2k` [MEASURED — the `Cpm/SO3.lean` header]; and a ℤ(i) lane was priced and not taken, because ℤ(i) has no division and no `|z|²` order [MEASURED — PLAN §5].

**Matrices are functions.** `Cpm.Mat α β` is `α → β → C` — every linear map between the spaces spanned by two finite index types, with the plan's `Fin m → Fin n → C` as the instance [MEASURED — the declaration]. Composition is `Cpm.mcomp`, the identity `Cpm.matId`, the trace `Cpm.trace`, the tensor `Cpm.kron`, and the dagger `Cpm.dagger` is the conjugate transpose. Two choices are forced by the core. Sums run over an explicit enumeration list rather than a `Finset`, which core lacks, so an enumeration meant to be a basis must be duplicate-free and complete — `Cpm.id_left` and `Cpm.id_right` take exactly that as a hypothesis, which is why the falsifier's third arm can show the identity law false without it. And the tensor's index is the product `α × γ` rather than a flattened `Fin (m · p)`, because core has no `Fin.divNat`/`Fin.modNat` and the flattened form would make `Cpm.trace_kron` depend on division and modulus reindexing.

**Positivity is a square, not a sign.** `Cpm.IsPSD αs A` is `∃ B, A = B†B` — the matrix *is* a sum of Hermitian squares — not the weaker statement that its quadratic form is non-negative [MEASURED — the declaration]. Over ℂ the two readings coincide; over ℚ(i), where the lane lives, they do not, and the difference decides stage 2's primary definition (§3.2). The strong reading pays for itself immediately: `Cpm.psd_trace_nonneg` derives a non-negative trace from the square, so the lane never needs the weak reading as a definition and never has to prove the two equivalent.

**The fifteen names.** The gate's rule 5 audits completeness in both directions, and the second direction is a fixed list: the fifteen stage-1 theorems the plan promised must be declared *and* audited, or the gate fails. They are `C.conj_conj`, `C.conj_mul`, `Cpm.dagger_dagger`, `Cpm.dagger_id`, `Cpm.dagger_comp` (the contravariance `(AB)† = B†A†`), `Cpm.comp_assoc`, `Cpm.id_left`, `Cpm.id_right`, `Cpm.dagger_kron`, `Cpm.kron_assoc`, `Cpm.trace_kron`, `Cpm.trace_dagger`, `Cpm.hermitian_dagger`, `Cpm.psd_kron` and `Cpm.psd_trace_nonneg` [MEASURED — `scripts/cpm-check.sh` rule 5 prints "all 15 stage-1 names present"]. The list is the skeleton's claim: a dagger category with a tensor, and the trace's two laws.

**The falsifiers.** Two probes run beside the skeleton, and both falsify rather than confirm. `notes/probes/falsify-scalars.py` is an independent implementation — Python `Fraction`, no Lean — of exactly the three files' definitions, every `*_bad` variant a deliberately wrong sign or orientation, exiting non-zero unless each wrong variant really disagrees with the right one on concrete data. `notes/probes/falsify-orientation.lean` is the Lean half, and it exists because the Lean side cannot do the numbers: core `Rat`'s operations are `@[irreducible]`, so the kernel cannot evaluate a concrete rational [MEASURED — both probe headers]. It stays on 0, 1 and −1 entries over the literal enumeration `[0, 1]` of `Fin 2` and asserts three things: the two matrices do not commute, so the orientation question is not vacuous; the contravariant law holds at the entry where the forward orientation fails; and the identity law is false without a complete enumeration. The first two are [MEASURED] — the probe compiles under gate rule 7 — and the reading that they are the stage's independent controls is [INTERPRETATION]: a probe is evidence about the definitions, not about the construction's adequacy.

### 3.2 CPM(FdHilb), Kraus-primary

**The definition, and why it is the definition.** A channel from `α` to `β` is a Kraus list: an index type `κ`, a family `K : κ → Mat β α`, and `Cpm.IsTP` — the sum `Σᵢ Kᵢ†Kᵢ`, written entrywise as `Cpm.tpSum`, equals the identity on the source. Its action is `Cpm.chanApply`, `ρ ↦ Σᵢ Kᵢ ρ Kᵢ†`, and the map is completely positive *by being* a Kraus list rather than by an assumption layered on top [MEASURED — `Cpm/Kraus.lean`]. The choice of Kraus-primary over Choi-primary is the stage-1 note's consequence: over ℚ(i) the two-way Choi–Kraus correspondence is false (§2.1, and below), so a definition that presumed it would be a definition that a 1×1 matrix refutes. The unitality condition `Cpm.IsUnital` is the same sum read on the target, `Σᵢ KᵢKᵢ† = I`, and the fact that the two conditions are independent is not a defect of the presentation: it is wall 2.

**Composition is associativity, twice.** `Cpm.compOps` pairs the Kraus indices, and `Cpm.cpm_comp` states the substantive half — applying the composite is applying the two channels in turn — as an equality of *actions*, because the operation itself is `compOps` by definition. The index-level statement is `Cpm.chan_comp_assoc`, associativity up to the canonical reassociation `((i, j), k) ↦ (i, (j, k))`; it is named for the index because stage 1's `Cpm.comp_assoc` is already the matrix associativity. Together they are the associativity chain the category needs. And `Cpm.tp_comp` — trace preservation is closed under composition — is the theorem that makes the Kraus representation a category of channels rather than a set of lists [MEASURED].

**The Choi matrix, one way.** `Cpm.choi` is `Σᵢ vec(Kᵢ)vec(Kᵢ)†` on the index `β × α`, written out rather than through `kron`, because a vectorised operator's row and column index is `β × α` on both sides while `kron Kᵢ (Kᵢ†)` carries `(β × α) × (α × β)`. `Cpm.kraus_choi_form` proves the direction that holds: the Choi matrix of a Kraus list is a sum of Hermitian squares, `Cpm.IsSumSq`, with the factorisation's row index free because a Choi matrix's rank is bounded by the number of Kraus maps rather than by its own size [MEASURED — the `IsSumSq` docstring]. The converse fails, and the witness is small enough to read: `J = [[3]]` has a non-negative quadratic form — `v†Jv = 3|z|²` — and is not `B†B`, because `3 = x² + y²` has no rational solution: over a common denominator that is `3n² = a² + b²` in ℤ, where 3 divides the left to the odd exponent `1 + 2·v₃(n)` and a sum of two squares carries every prime `≡ 3 (mod 4)` to an even one [MEASURED — `notes/probes/falsify-choi.py`]. That is why the lane ships a one-way statement and a fence, and why the gate bans the superseded name outright (§2.2); the companion's ℂ theorem stands beside it without repairing it (§2.5). What *is* two-way is the partial trace: `Cpm.partial_trace` and `Cpm.trace_preserving_iff` say the partial trace over the output factor is the conjugate of the TP matrix, and conjugation is a bijection over ℚ(i) [MEASURED — the file header records the asymmetry].

**The dagger exchanges the two conditions.** `Cpm.chanDaggerOps` daggers each Kraus map, and `Cpm.chan_dagger_tp_iff_unital` proves that the adjoint is trace-preserving exactly when the original is unital — the general form of the delicate clause, and the reason the channel fragment is not dagger-stable [MEASURED].

**The delicate clause, at concrete grain, and its narrowing.** The clause wall 2 measured is one theorem, `Cpm.trace_out_dagger_eq_prepare_unit`, a three-way conjunction: the adjoint of tracing a factor out is the maximally mixed preparation, that preparation is unital, and it is *not* trace-preserving. The parts are separately named: `Cpm.trace_out_tp` (tracing out *is* a channel), `Cpm.trace_out_dagger_eq_prepare` (the adjoint *is* the preparation), `Cpm.prepare_unital`, and `Cpm.prepare_not_tp`, which refutes trace preservation by arithmetic — the TP sum's entry is `1 + 1`, and `1 + 1 ≠ 1` in ℚ (`Cpm.one_add_one_ne_one`). The narrowing is why the theorem is not stated in general: it is stated at `Bool`/`Bool`, with the traced factor of dimension two [INTERPRETATION: the mechanism is dimension-generic; PROJECTION: that the general form would compile as stated]. A reader who wants the clause for arbitrary `d` has to add it.

**Anti-fiat: the category is inhabited.** A lane that defined a channel and never exhibited one would be the spin-by-fiat refusal in another costume. Four concrete channels carry TP proofs: `Cpm.bit_swap_tp` (the swap), `Cpm.bit_trace_out_tp` (tracing a factor out), `Cpm.dephase_tp` and `Cpm.idBitOps_tp` (the dephasing tick and the identity of the concrete tower). The index type is `Bool` rather than `Fin 2` for a measured reason: core `Rat`'s operations are irreducible, so a proof by evaluation needs an index type the kernel can `cases` on, and `Fin 2` is not one without a library [MEASURED — `Cpm/CPM.lean`'s header, and the stage-1 probes' literal enumerations]. The stage-1 instances over `Fin 2` (`Cpm.hadamard`, `Cpm.swap`, `Cpm.identity_isPSD`) stay at the law level, where no rational arithmetic is needed.

**Q1's joint observable, stateable.** The companion simulator measured that Q1's missing pin is a coherent joint observable — an effect on a tensor product — that no mode of the dictionary could write [CCS-sim]. At this grain it can be written. `Cpm.IsEffect κs μs E` is a PSD element whose complement in the identity is PSD too, both halves carrying their own row index because over ℚ(i) the witnessing factorisation is not unique and its rank is not the matrix size. `Cpm.effect_tensor` proves that effects are closed under tensor: if `E ≤ I_A` and `F ≤ I_B`, then `E ⊗ F ≤ I_{A⊗B}`, with the complement exhibited as `(I−E) ⊗ I + E ⊗ (I−F)` [MEASURED]. That is the Lean statement the simulator could not express, and it is what makes Q1 *poseable* here rather than merely hoped for. [INTERPRETATION: that posing Q1 at this grain is progress on it; the pin itself — a coherent joint observable that survives the ω-limit — is not built, and §4's named-not-built list is where that stays.]

### 3.3 The Dcare bridge

**A file outside the library, and why.** `Bridge.lean` is the lane's one file that reads the calculus [CCS]. It imports `Dcare.Stream` and `Dcare.Phase` through the calculus's prebuilt oleans and sits *outside* the lake library, because rule 2 requires the library to build offline with zero requirements: a `require` on dcare would make it path-dependent. The split is the sibling lane's — a bridge compiled against the neighbour's oleans, both toolchains v4.35.0 — and rule 7 compiles it standalone. Its own `#print axioms` block is not decoration: being outside the library, the file is invisible to `Audit.lean` and to rule 5's completeness check, so it prints its own axioms and the gate reads them [MEASURED — `Bridge.lean`'s header and rule 7].

**Two counts, two inductions.** The calculus's side is imported, not re-proved. `CpmBridge.dcare_serialization` re-exports `Dcare.Serialization.chain_tick_buys_one` — over `n` unfoldings of the guarded cycle, the emissions are exactly the `▷`-consumptions — and `CpmBridge.dcare_seed_zero` records that the base fixpoint contributes zero. `CpmBridge.dcare_stream_inhabited` is the anti-vacuity control on that side: a live knower sustains a stream. The lane's side is proved: `CpmBridge.cpm_seed_zero` (the productive solution's head *is* the seed), `CpmBridge.one_channel_per_arrow` (every arrow is one channel, not a composite, with an `n < m` side condition that is load-bearing rather than decorative — on the diagonal the restriction is the identity presentation), and `CpmBridge.tower_composite_is_stream` (the `n`-step composite is the `n`-fold tick, by induction with the presheaf law `Cpm.chainRes_comp` as the step, so the count is not a definition read twice) [MEASURED].

**The meeting.** `CpmBridge.serialization_meets` states the three-way conjunction: at the same index `n`, the lane's `n`-step composite is the `n`-fold tick application, and the calculus's `emissions` and `laterDepth` both equal `n`. Two independent inductions, one count — the sharp form of "one channel per tick": never zero, because the seed emits nothing on either side, and never two. `CpmBridge.serialization_meets_dephase` instantiates it on the dephasing tick over `Bool` (`Cpm.dephaseChain`), which is the same concrete chain the fixpoint stage computes, so the meeting is not a statement about an empty class [MEASURED].

**The fence.** The bridge is a count-level comparison, and the file says so in the sentence this paper repeats: *the identification of the tower's levels with the calculus's unfold stages — reading `serialization_meets` as a denotation — is [INTERPRETATION] and DEFERRED*. Nothing in the file is a functor between the two systems: the index is shared, the objects are not, and the equality of counts is an agreement between two proofs rather than a preservation theorem. Reading it as a denotation is the fence §4 narrows. [INTERPRETATION: that the meeting is evidence the calculus's serialization discipline is *carried* by the lane's tower at this grain — the reading this paper most wants to be true, stated as a reading.]

### 3.4 The presheaf, the shift, and the guarded fixpoint

**The index category, and why a morphism is a proof.** The stage-3 index is ω, the ordered naturals read as a category: the objects are `Nat`, a morphism is a proof of `n ≤ m`, and composition is transitivity (`Cpm.omega_comp`). Every category law is `rfl` [MEASURED — `Cpm/Omega.lean`], and that is why the restriction maps below carry no proof arguments: `res` is total in its two indices, and the arrow is a hypothesis of the law. With a proof argument every naturality square would need a proof-irrelevance rewrite, and the shift would be about proof terms instead of channels.

**A presheaf of channels.** `Cpm.Presheaf` is the data: an object family, a basis enumeration at each level, a restriction `res` for every pair of indices, and a `res_tp` field, the proof that every restriction *is* a channel — valuing in CPM is what makes them channels rather than arbitrary matrices. Functoriality is not a structure field: `Cpm.IsPresheaf` is a predicate and the concrete instance's proof is a theorem (`Cpm.towerP_isPresheaf`), so "is this a presheaf?" is a compiled claim rather than a matter of what typechecked at construction [MEASURED]. A natural transformation is a level family of channels commuting with the restrictions, its square an equality of *actions* (`Cpm.ChanEq`), because a Kraus list is not a canonical presentation of its map.

**The shift.** `Cpm.shiftP` precomposes with the successor, `(▷F) n = F (n+1)`; `Cpm.shiftNT` shifts a natural transformation levelwise; `Cpm.shift_functor` collects the three halves — the shift preserves the presheaf law, identities and composition — and `Cpm.shift_naturality` says it carries natural transformations to natural transformations [MEASURED]. The index-level half is `Cpm.omega_shift_functor`.

**Wall 2 as a theorem pair.** The stage's centre is two theorems that must not be confused, and §1.2 prices the pair. `Cpm.dagger_shift_commutes` proves `(▷Φ)† = ▷(Φ†)` pointwise, and its substance is trivial and says so: the dagger acts on the channel and the shift on the index, so the levels are independent — the theorem is `rfl`. The content is the other half. `Cpm.guarded_dagger_contravariant` proves that the dagger of a forward-guarded family is guarded in the *transposed* orientation, with the tick pair travelling daggered, and `Cpm.dagger_comp` is what reverses the composition. The forward orientation for a daggered family is not a missing theorem but not a statement at all, because the dagger of a level has the opposite variance — both orientations are defined explicitly (`Cpm.GuardedForward`, `Cpm.GuardedTransposed`), so the variance is typed rather than a hidden convention [MEASURED]. At concrete grain the pair is `Cpm.wall2_tower`, a four-way conjunction: every level of the discard tower is a channel; the dagger commutes with the shift; the daggered family is guarded transposed; and **no daggered level is a channel** (`Cpm.discardFam_dagger_not_tp`, compiled at level 0 and sound at every level because the family is constant in `n`). "Fixing" the variance by fiat is refuted by compiled data [MEASURED].

**Which tick, and the ℚ(i) refutation.** The probe's tick is the normalised Hadamard `(1/√2)[[1,1],[1,-1]]`, and that channel does not exist over ℚ(i): `1/√2` is not a pair of rationals, and the unnormalised Hadamard is not a channel at all (`H†H = 2I ≠ I`) [MEASURED — `notes/probes/falsify-presheaf.py`, arm F5]. The refutation is not a scruple: the restriction family that is the tick off the diagonal and the identity on it is functorial **iff the tick is idempotent**, and the probe refutes the swap tick at `(0,1,2)`, the first triple where it can fail. A non-idempotent tick would need tick *powers*, a different and weaker story. The tick is therefore the dictionary's dephasing/`readout` channel `ρ ↦ diag ρ`, Kraus ops the projectors: trace-preserving, unital, self-adjoint, idempotent [MEASURED — `Cpm.dephase_tp`, `Cpm.dephase_idem`; INTERPRETATION: that this is the dictionary's `readout` clause, a reading of the simulator's clause name and not a theorem].

**The compiled tower, and the fixpoint.** Anti-fiat for stage 3 is a compiled instance: `Cpm.towerP` is a presheaf on ω with the constant two-element object family, `Cpm.towerNT` inhabits the natural transformations with a non-identity family, and `Cpm.towerNT_natural` proves its naturality, with `Cpm.towerNT_shift_natural` for its shift [MEASURED]. Stage 4 is the colimit. A `Cpm.Chain` is a fixed space, one tick channel at one Kraus index, and a presentation of the identity at the same index; `Cpm.chainRes` is the restriction family the chain generates — identity on the diagonal, tick off it — and `Cpm.omega_chain_colimit` proves that family is a presheaf, that the *one-tick restriction is the tick* (the cone property the guarded equation reads), and that level `n` is the `n`-th approximant. `Cpm.colim_unique` is the universal property in the form the fixpoint needs: functoriality plus the one-tick data **force** the whole restriction family, at every arrow, as an action equality [MEASURED].

The guarded functional is `Cpm.guardStep`, and the shift's reading is the *delay* — the tail applies the tick one tick back — because the future reading's head is never determined by a finite prefix, which is the anti-guarded pathology the falsifier refutes. `Cpm.stream` is the productive solution, the tick applied `t` times to the seed, and `Cpm.guarded_fixpoint_unique` states the conjunction: any fixed point *is* the productive solution; every entry is reached after finitely many unfolds from any guess (`Cpm.guard_guess_independent`); the solution is prefix-stabilizing, one entry finalized per unfold (`Cpm.guard_prefix_stabilizes`); and the restriction family is unique among law-abiding families with that data [MEASURED]. `Cpm.serialization_semantic` is the count at every scale: the one-tick restriction is one channel and every longer arrow is one channel too, one unfold applies the tick exactly once, and the seed contributes **zero** — never zero per tick and never two, the categorical form of `Dcare.Serialization.chain_tick_buys_one` [CCS] [MEASURED]. Anti-fiat at stage 4: `Cpm.dephaseChain` is the concrete chain over `Bool`, `Cpm.dephase_colim` computes its colimit, `Cpm.dephase_colim_agrees_tower` shows the colimit **is** the stage-3 tower presheaf, `Cpm.dephase_stream_stabilizes` exhibits the stream reaching its fixed state after one tick, and `Cpm.dephase_fixpoint_unique` proves the fixpoint unique [MEASURED].

**The honest narrowings.** Three, each a sentence the files carry rather than a footnote. The chain space is **constant in `n`**: the spaces of CPM(FdHilb) cannot grow a stream, which is the W3 observation rather than a simplification. No general colimit machinery is built — what is stated is existence as an explicit presheaf, the cone property, and uniqueness. And the two unguarded pathologies — the unguarded self-reference, which has as many fixed points as guesses, and the future-reading functional, which never stabilizes a prefix — are refuted in the falsifier `notes/probes/falsify-fixpoint.{py,lean}`, not in the file, so the paper cites them as probes and not as theorems [MEASURED — gate rule 7]. [INTERPRETATION: that this is the guarded fixpoint the target names rather than a finite-grain analogue; the identification is deferred, as §2.4's fence says. PROJECTION: that a colimit of a growing chain would need the ind-completion before it is an object at all.]

### 3.5 Colimits: the universal property, coproducts, and the graded grain

**U1, the factoring direction.** Stage 4 built the colimit presheaf and proved that its restriction family is forced; what it did not build is the *factoring* direction — that every cocone over the chain factors through the colimit. `Cpm/Colimit.lean` adds it. A `Cpm.Cocone` over the chain with vertex a presheaf is a level family of channels from the chain's space to the vertex's level, each a channel, with the one-step square `φₙ ∘ step = Q.res n (n+1) ∘ φₙ₊₁` — the chain map travels *inside* the leg, and the other orientation does not typecheck against the goal. `Cpm.coconeNT` presents the cocone as a natural transformation, `Cpm.cocone_gap` proves the square at every gap by induction, `Cpm.cocone_factors` proves the mediating arrow is natural, and `Cpm.cocone_unique` compares two *different* mediating arrows rather than an arrow with itself. The headline is `Cpm.omega_chain_colimit_up`: the presheaf, every cocone factoring, and the mediating arrow unique [MEASURED].

**The caveat, carried rather than smoothed.** The chain space is constant — the colimit presheaf's level `n` is the chain's space for every `n` — and the colimit's own legs are the identity presentation, so the triangle `u ∘ ιₙ = φₙ` with `ιₙ` the identity pins `u`'s level-`n` action to be the leg's, and uniqueness is leg-forced and nearly immediate. This is the universal property of the colimit of a chain of a **fixed** space — the form the guarded fixpoint needs — and not a general colimit universal property [MEASURED — the statement; INTERPRETATION: that "the ω-chain universal property" is the right name for the fixed-space form, which the statement supports at that grain and no further].

**U2, coproducts and not products.** The coproduct of two spaces is their direct sum `α ⊕ β`, and the coproduct of two channels is the block Kraus list: `Cpm.blockOps` keeps the given list on the left block, the other on the right, and zero off the diagonal, and `Cpm.blockOps_tp` proves trace preservation in general, from the zero off-diagonal blocks rather than by evaluation [MEASURED]. The injections `Cpm.injLOps` and `Cpm.injROps` are channels (`Cpm.injL_tp`, `Cpm.injR_tp`), and the two-channel universal property holds: the mediating block map is `Cpm.copairOps`, and it is trace-preserving (`Cpm.copair_tp`) precisely because its Kraus index is the **disjoint union** `κ ⊕ μ` — over the product index the cross terms `fᵢ†gⱼ` enter the trace-preservation sum and it fails, which the falsifier's off-diagonal arm measures. The copairing composes back to the given pair (`Cpm.copair_comp_injL`, `Cpm.copair_comp_injR`). The negative half sits beside the positive one: the projection `π₁ : Bool ⊕ Bool → Bool` keeps the first block and drops the second, and `Cpm.proj_not_tp` proves it is **not** a channel — the second block of the trace-preservation sum is `0` where the identity has `1`, which is a plainer mechanism than the `1 + 1 ≠ 1` of the delicate clause. One compiled statement carries the pair, `Cpm.cpm_coproducts_not_products`: finite coproducts exist in CPM, and the product does not [MEASURED].

**U3, the growing grain.** A growing chain is where a stream of growing dimension would live, and what the lane can claim is narrower than "the colimit of a growing chain". Two graded shapes are stated: `Cpm.GradedPresheaf` gives every arrow its *own* Kraus index, so that a composite's index can genuinely be a product, with `Cpm.IsGradedLaw` its functoriality at the action level; `Cpm.GradedChain` is the covariant mirror, trace-preserving on the arrow region only. The split is measured, not stylistic: `GradedPresheaf`'s trace-preservation field is total in both indices, and a growing embedding family cannot inhabit it — read in the presheaf direction it is the projection that keeps the first coordinates, and `Cpm.growContra_not_tp` **proves** that projection is not a channel [MEASURED]. The concrete chain is therefore the mirror: `obj n = Fin (n+1)` with `List.finRange` bases, `Cpm.growRes` the basis embedding, `Cpm.growTick` the embed tick, inhabited as `Cpm.growChain` with the law proved (`Cpm.growChain_isLaw`). `Cpm.grow_chain_colimit_grain` is the whole claim: the levels' bases are bases, every tick is a channel, the family is functorial at the matrix level (`Cpm.growRes_comp`) and satisfies the graded law at the action level, and the dimensions grow strictly (`Cpm.grow_dim_strict`) and without bound (`Cpm.grow_unbounded`) [MEASURED]. That conjunction carries **no** universal property, deliberately: over a growing chain the legs are embeddings and force nothing, and supplying that half is U4's. [INTERPRETATION: that the direct system's colimit object is the union, which no statement in the file asserts.]

**U4, the growing chain's levelwise colimit.** `Cpm/GrowColim.lean` supplies the factoring direction U3 left open, and its shape is narrower than the phrase "the colimit of a growing chain". The home is not the lane's `Presheaf`: read contravariantly, the growing family's restriction is the keep-first-coordinates projection, and `Cpm.growColim_not_contra` proves it is not a channel for every `n < m` (U3's `growContra_not_tp` was the `(0,1)` instance) [MEASURED], so the chain's stages cannot be presheaves at all and the colimit lives in the covariant `GradedChain` home. There the answer is exact. The stabilization lemma is `Cpm.stgIdx_stab` and `Cpm.stgObj_stab`: at fixed level `n` the stage family stops growing at stage `n`, so every level of the colimit is a finite stage — `n+1`-dimensional by `Cpm.growColim_dim`, with its space pinned by `Cpm.growColim_obj`. `Cpm.growColimCocone` is the colimit's own cocone, proved rather than assumed; `Cpm.growCocone_factors` gives the mediating arrow of an arbitrary cocone; `Cpm.growCocone_unique` forces it between two *different* candidates rather than an arrow against itself; and `Cpm.grow_chain_colimit` is the nine-way conjunction [MEASURED]. The wording is the claim: a levelwise colimit of stabilizing ω-chains of graded shapes with finite levels — not an ind-completion, not a colimit of arbitrary diagrams, and not the guarded fixpoint's uniqueness. Q1's uniqueness at the ω-limit stays open, and it is the fixpoint's question, not this colimit's.

**Named, not built.** §4's residue bullet is the same fence; here it is
enough to say which shapes the files deliberately do not build: arbitrary-diagram colimits;
coequalizers; and a growing chain whose tick is a general channel rather than an isometry —
the last is where the graded shape's per-arrow Kraus index would genuinely be exercised, and
this lane does not instantiate it. The ind-completion, in which the growing union *is* an
object, is built in the companion instead (§2.5), with its universal property and without its
non-representability. Each is a named gap; none is a claim.

### 3.6 The sl2 rung

**What is built.** `Cpm/SO3.lean` builds the rung algebraically, and nothing in it is a Lie group, a manifold or a topology. `sl2` over the lane's scalars is three matrices — `Cpm.sl2E`, `Cpm.sl2F`, `Cpm.sl2H` — with their commutators proved entrywise: `E F − F E = H`, `H E − E H = 2E`, `H F − F H = −2F` (`Cpm.sl2_comm_ef`, `Cpm.sl2_comm_he`, `Cpm.sl2_comm_hf`) [MEASURED]. The carrier is `Cpm.SymL l`, the monomials `x^(2l−k) y^k` of the degree-`2l` polynomials, of dimension `2l+1` (`Cpm.symL_dim`) — so `l = 3` is the rung of dimension seven. The action is the coefficient form `E·m_k = k·m_{k−1}`, `F·m_k = (2l−k)·m_{k+1}`, `H·m_k = (2l−2k)·m_k` (`Cpm.sl2E_act`, `Cpm.sl2F_act`, `Cpm.sl2H_act`), and the representation property is `Cpm.sl2_rep_comm_ef` with its two siblings: the action's commutators are the basis commutators' action, entrywise, the key scalar identity being `(2l−k)(k+1) − k(2l−k+1) = 2l−2k` [MEASURED].

**Irreducibility, for every ℓ.** `Cpm.sl2_irred` states the headline: for every `l`, every subspace of `SymL l` closed under the three actions — and under addition and scalar multiplication, and holding a nonzero vector — is everything [MEASURED]. The proof is `l`-uniform rather than an induction over the rung. `H`'s eigenbasis is the monomials with the **distinct** weights `2l−2k`; the kill step `Cpm.hkill`, which is `H` minus one weight, lowers the support bound by one, its kernel being the corresponding line by the Lagrange product that vanishes off that line and is a nonzero rational on it; when the kill step annihilates the vector, the vector is an eigenvector, and conjugating its scalar turns it into `|c|² ∈ ℚ`, which is inverted in `ℚ` — so no division in a complex field is needed anywhere. `E` and `F` then carry one monomial line to all `2l+1`, and the last step is the truncation `Cpm.trunc` rather than a `2l+1`-fold sum, because core Lean has no `Finset`, and a sum re-indexed at every `l` is exactly the term that does not generalize.

**The ℓ = 3 instances, and the falsifier.** The landed names are kept as named theorems: `Cpm.sl2_irred_7` is `sl2_irred` at `l = 3`, and `Cpm.so2_lines_7` is the falsifier at `l = 3` [MEASURED]. The falsifier is the half that makes the irreducibility mean something. `Cpm.so2_lines` proves, for every `l ≥ 1`, that under the Cartan generated by `H` alone each coordinate line is a nonzero proper subspace on which `H` acts by the scalar `2l−2k` — the rung **splits** into its `2l+1` weight lines — and `Cpm.so2_line_not_sl2` is the sharp edge: `F` carries that line out of itself whenever the weight is not the last one [MEASURED]. The irreducibility is therefore a fact about the full `sl2` and not about a one-axis subalgebra, and the pair is a compiled statement of the difference.

**Why the coefficients are `Int`.** The weight `2l−2k` is negative for `k > l`, so a `Nat` form truncates and the action stops being a representation — measured on the `H E − E H = 2E` identity, where `Nat` subtraction silently drops the sign — and over `Int` every coefficient is exact. `rat_ring` cannot reorder a sum, so it cannot cancel the terms a general-`l` proof needs; the `Int` route is the one that closes [MEASURED — the `Cpm/SO3.lean` header and `notes/probes/falsify-so3.{py,lean}`]. That is §3.1's first lesson met a second time, and it is why the rung's coefficients are `Int` cast into the lane's scalars.

**The ℓ = 3 contrast at the finite door, cited.** The sibling lane `geometry-lean` builds the same dimension by a different route and reaches a different answer at `l = 3`. Its Phase Y exhibits the finite rotation groups' odd multiplets, and its Phase Z — the harmonic ladder — exhibits the fourth rung **splitting**: seven is three-prime plus four under `A5`, both pieces invariant over all sixty rotations (`split_book`, `split_disjoint` in `Geo/Ladder.lean`) [GL]. So the finite door carries the dimension-seven rung as a sum of two irreducible pieces while the continuous door's Lie algebra carries it as one — different objects, which is why the fence below matters. Nothing in this lane depends on it: cited, not imported, and the geometry lane is read-only here.

**The fence.** The rung is irreducible under `sl2(ℚ(i))`, the Lie algebra of SO(3) — and that last identification is [INTERPRETATION]: reading three explicitly written matrices and their commutators as the Lie algebra of a continuous group is a reading, not a theorem, and the lane builds no group, no manifold and no topology (§4). What is [MEASURED] is irreducibility under those three matrices; a reader who needs SO(3) has to add SO(3).

## 4. Scope and limits

- **No denotation is proved for the full calculus; the app-free fragment's is.** The bridge
  of §2.4 compares counts and nothing else, and this lane's own table is data. The denotation
  is the companion's [COMPANION]: `Companion.objOf` is a functor from `Dcare.Ty` into
  $[\omega^{\mathrm{op}}, \mathbf{CPM}]$, total over the ten formers, with contexts as
  iterated tensors (`Companion.objOfCtx`, the empty context the unit) and the associator,
  braid and unitors natural; the elaborator `denote?` recurses on the
  calculus's own `Dcare.Typed` judgment and is `Option`-valued because the total function is
  impossible — `app` is the fence (`Cpm.eval_not_tp`), and `next`/`lam` at a non-empty
  context and `fix` are proved `none`. The first end-to-end computation is a derivation:
  `pair (var 0) (var 0)` at the two-content context denotes the identity on the
  four-dimensional cell. `lam` is two-way through `Companion.choi_psd_iff_kraus_ℂ` over ℂ
  while the arrow itself stays rational, so the lane's ℚ(i) is not replaced.

- **The tick cone, and the fixpoint's uniqueness refuted.** `Companion.tickOf_natural`
  proves the tick a natural transformation of endofunctors, `tickFunctor ⟶ 𝟭`, with the
  delay direction fixed by the lane's own reading. The general fixpoint with a unique value
  is **refuted**: with the canonical tick the delay equation is a tautology, every global
  point solves it, uniqueness holds exactly when the carrier has at most one global point
  (`Companion.delaySolution_unique_iff`), and the two-dimensional constant carrier has two
  (`Companion.no_fix_of_constTwo`). Carrying the solution as model data is the repair, not a
  retreat, and Q1 at the limit is poseable with this semantics — not answered.

- **The denotation's residuals, named.** The trace denotes as the constant tower at a named
  bound of the growing family (`Companion.traceFun`, `Companion.traceBound_eq`), because the
  growing restriction is not a channel (`Cpm.growContra_not_tp`) — a non-identity tick there
  would be a second model choice. Substitution is a law at the row grain
  (`Companion.substGen_identity`), while the term-grain bridge is **refuted**, not missing:
  `Dcare.Bridge.split_aliases_indices` types `app (var 0) (var 0)` with two hypotheses at one
  index. `lete`'s two coherence routes agree at the empty tail
  (`Companion.leteCoherence_eq_invAssocRoute_nil`); above it the equality is the
  symmetric-monoidal hexagon, unproved here and not false. Serialization is a corollary at the
  guard spine (`Companion.serialization_corollary`), the chain's own term being app-headed
  (`Companion.chainTerm_app_headed`) — the distance, named. And the model's channels and Q1
  effect are fields of `Companion.Model`, not chosen channels: the calculus has constants
  where this lane has none, and that choice is Q1's content, printed.

- **No ℝ, no topology, and the continuous group is not built.** The lane has no real
  numbers, no topological space and no continuous symmetry group. What it has is
  $\mathfrak{sl}_2(\mathbb{Q}(i))$ acting on the truncation closure: `Cpm.sl2_irred` proves
  irreducibility for every ℓ, `Cpm.sl2_irred_7` keeps the ℓ = 3 instance named, and
  `Cpm.so2_lines_7` is the falsifier that shows the same module splitting into weight lines
  under the one-axis element [MEASURED]. SO(3) is not built, and neither is any Lie group:
  the reading that the ℓ = 3 module is "the 7 of SO(3)" is [INTERPRETATION], an algebraic
  shadow of a continuous object that this lane does not construct. A reader who needs the
  group has to add the group.

- **ℚ(i), not ℂ — and the difference is a theorem.** The target category is over the
  Gaussian rationals, so the Choi–Kraus correspondence is one-way here: every Kraus family
  yields a sum of Hermitian squares (`Cpm.kraus_choi_form`), and the converse fails, with
  $J = [[3]]$ a witness because 3 is not a sum of two rational squares [MEASURED]. The
  companion proves the two-way statement over ℂ (`Companion.choi_psd_iff_kraus_ℂ`, §2.5,
  [COMPANION]), and the two theorems sit beside each other rather than one repairing the other: the witness
  is a fact about ℚ(i) and the theorem is a fact about ℂ, and the gap is the content. This is
  a fence, not a defect to be fixed *here*: a lane that replaced ℚ(i) with ℂ in this tree
  would have to import a library, and the point of the lane is that it imports nothing — the
  ℂ end lives where the import already is, in the companion, and is filed as a theorem about
  another field. Anything
  in this paper that depends on the field is flagged where it occurs, and the honest
  summary is that CPM(FdHilb) over ℚ(i) is a *model* of the target's ingredient, not the
  ingredient over ℂ.

- **There are no products in CPM.** The lane builds finite coproducts — block direct sums
  over a disjoint-union Kraus index, with the copairing `Cpm.copair_tp` trace-preserving
  precisely because the index is a disjoint union and not a product — and it refutes the
  product: the projection out of a direct sum is not a channel (`Cpm.proj_not_tp`), one
  compiled statement carries the pair (`Cpm.cpm_coproducts_not_products`), and the
  mechanism is a block of the trace-preservation sum being `0` where the identity has `1`
  [MEASURED]. So "levelwise colimits in CPM" is honest for coproducts and empty for
  products, and the paper says which. Nor is there an exponential: the hom-object exists and
  its evaluation is not a channel (`Cpm.eval_not_tp`), and currying breaks trace preservation
  by the `d_β` normalisation (`Cpm.currying_not_tp`) — the arrow denotes an object, trace
  preservation is a property of the term, and §1.2's duplicable sector is the one place the
  product's property is proved.

- **The growing chain's universal property is claimed in a covariant home, and not in the
  presheaf category.** The levelwise colimit of §3.5 exists at finite levels, with every
  cocone factoring through it and the mediating arrow forced (`Cpm.grow_chain_colimit`), and
  its home is the covariant `GradedChain` rather than $[\omega^{\mathrm{op}},
  \mathbf{CPM}]$: read in the presheaf direction the growing restriction is provably not a
  channel for every `n < m` (`Cpm.growColim_not_contra`; `Cpm.growContra_not_tp` is the
  `(0,1)` instance), so the chain's stages cannot be presheaves. Two fences ride on that
  sentence. The uniqueness is the colimit's and not the guarded fixpoint's — Q1's uniqueness
  at the ω-limit is posed and unanswered. And because the dimensions grow without bound
  (`Cpm.grow_unbounded`), the union is not finite-dimensional — the colimit object is not
  an object of CPM(FdHilb), which is exactly the W3 fence at graded grain [MEASURED].

- **Named, not built here.** The residue, stated so a later reader cannot read more into the
  tree than it says: arbitrary-diagram colimits, coequalizers, and a growing chain whose tick
  is a general channel rather than an isometry — the last is where the graded shape's
  dependent Kraus index would genuinely be exercised, and this lane does not instantiate it.
  The ind-completion has left this list: the companion's `growInd` is an
  ind-object of CPM with the universal property (`Companion.growInd_universal`, §2.5), and
  what stays open there is smaller and named — non-representability is **named and not
  proved**, because the proof needs a dimension invariant for channels, which needs a rank
  theory over ℚ(i) that this lane does not build. Each is a named gap; none is a claim.

- **Axiom policy, printed.** The allowlist is `propext`, `Quot.sound`, `Classical.choice`,
  ratified on measurement (ledger #1246) and checked mechanically on every gate run, with
  `sorryAx` and the two `Lean` trust axioms banned. The choice-free count is 81 of 414
  [MEASURED]. A genuinely needed axiom outside the allowlist would be an exception raised
  with the human, never a silent widening of the list.

- **No physics is claimed.** The horizon reading of the shift, the scale-freeness of the
  tick, and every empirical statement belong to [PS] and stay there. This lane is mathematics
  about the dictionary's target, and the dictionary itself is [INTERPRETATION] throughout.
  §5's experiments are [PROJECTION]s — programmes, not results: none was run for this paper,
  and none is evidence for any theorem in it.

## 5. The experiments that would settle the rest

The mechanized half ends at a boundary worth drawing precisely: the theorems say what the
construction is, and no theorem says that a physical process is that construction. Three
claims above have an empirical reading, each testable in the ordinary register of
discrete-time open quantum systems — a system driven once per tick, its state read out
between ticks. What follows is a programme, not a result: none of these experiments has been
run for this paper, and none can promote a fence of §4 into a theorem [PROJECTION].

**E1, the stroboscopic serialization test.** Drive a system with a periodic control
sequence, one operation per period, and reconstruct the one-period map by quantum process
tomography at the period boundaries [CN97]; the stroboscopic description of a periodically
driven system is exactly that picture [BDP15]. The claim under test is §3.4's
`Cpm.serialization_semantic` read physically: the reconstructed `n`-period map should equal
the `n`-fold composite, at several `n`. The falsifier is the more informative outcome —
an `n`-period map that is not the `n`-fold composite, because two operations act per period
or because the period boundary is not where the state is re-prepared. It can fail without
any theorem here being wrong, and agree without any theorem here being confirmed
[PROJECTION].

**E2, the joint-observable test on tensor streams.** A stream is one system per tick, so a
measurement spanning several ticks is an effect on a tensor product rather than a product of
single-tick effects, as in the quantum-network setting [CDP09]. The companion simulator
measured that Q1's missing pin is exactly such a coherent joint observable [CCS-sim], and the
limit census that the freedom between candidate solutions persists at finite grain. The experiment asks whether several
ticks' joint statistics are determined by the single-tick map; its falsifier — joint
statistics no composition of single-tick channels reproduces — reads as the physical shadow
of uniqueness not living at any finite grain [PROJECTION; INTERPRETATION: that a laboratory
stream is the object whose statistics the census enumerates].

**E3, the count test.** The cheapest of the three, and the only one whose stated alternative
is a small number. A per-tick emission record — photon counting or any equivalent — with two
tails under test: the seed emits nothing, and each tick emits exactly one, set against mass
at two emissions in a tick or at a silent tick. That is the distribution
`Cpm.serialization_semantic` and `CpmBridge.serialization_meets` give the count
[PROJECTION].

**What no experiment can settle.** The denotation bridge (§2.4) is not an empirical claim:
an experiment compares a model to a process, and "the tower's levels are the calculus's
unfold stages" identifies two formal systems, which only a proof or a refutation could
settle [INTERPRETATION]. Wall 1 is in the same class — closure is refuted twice in-tree
(§1.2), but a refuted exponential is a fact about a type, not a measurement of a process.
Q1's uniqueness is a question about a category, which an experiment can make more or less
physically interesting but not true. And nothing here needs, or is allowed to use, the
private experimental setting of the sibling program's author: a prospective test that would
require it is withheld rather than sketched. No experiment can settle the denotation.

## 6. References

- [PS] *Conservation as Grammar: No-Cloning and Unitarity as Structural Theorems of a
  Guarded Linear Calculus, with a Holographic Resolution Bound.* The sibling paper
  (physical-iso artifact, in-tree). Program artifact.
- [CCS] *The Care Calculus: A Mechanized Linear Type Theory for Safe Agents.* Companion
  mechanization and paper (dcare artifact, in-tree). Program artifact.
- [CCS-sim] *channel-sim* — the companion simulator: the clause dictionary, executable, with
  its probe corpora. Program artifact (in-tree).
- [GL] *geometry-lean* — the finite-door lane: the polyhedral door (Phase Y, `Geo/Harmonic.lean`)
  and the harmonic ladder (Phase Z, `Geo/Ladder.lean`), whose fourth rung splits seven as
  three-prime plus four under A5. Program artifact (in-tree, cited read-only).
- [CML] *cpm-lean-mathlib* — the companion lane: mathlib and its eight dependencies as path
  requires at pinned tarball commits (no git, no cache), the two-way Choi–Kraus theorem over ℂ,
  and the ind-object `growInd` with its universal property. Program artifact (in-tree, cited
  read-only from here; its gate is its own).
- [Sel07] Selinger, P. (2007). Dagger compact closed categories and completely positive
  maps. *Electronic Notes in Theoretical Computer Science* 170, 139–163.
- [SV06] Selinger, P., & Valiron, B. (2006). A lambda calculus for quantum computation with
  classical control. *Mathematical Structures in Computer Science* 16(3), 527–552.
- [Bir12] Birkedal, L., Møgelberg, K. E., Schwinghammer, J., & Støvring, K. (2012). First
  steps in synthetic guarded domain theory: step-indexing in the topos of trees. *Logical
  Methods in Computer Science* 8(4).
- [AM13] Atkey, R., & McBride, C. (2013). Productive coprogramming with guarded recursion.
  *Proc. ICFP 2013*, pp. 197–208.
- [CN97] Chuang, I. L., & Nielsen, M. A. (1997). Prescription for experimental determination
  of the dynamics of a quantum black box. *Journal of Modern Optics* 44, 2455–2467.
- [BDP15] Bukov, M., D'Alessio, L., & Polkovnikov, A. (2015). Universal high-frequency
  behavior of periodically driven systems: from dynamical stabilization to Floquet
  engineering. *Advances in Physics* 64, 139–226.
- [CDP09] Chiribella, G., D'Ariano, G. M., & Perinotti, P. (2009). Theoretical framework for
  quantum networks. *Physical Review A* 80, 022339.
