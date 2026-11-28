# A runnable CPM(FdHilb) in pure-core Lean: presheaves, the shift, and the guarded fixpoint

*derivation-of-care research program — cpm-lean artifact*

**Abstract.** In *Conservation as Grammar* [PS], §3.6 names an open problem and stops: a
*quantum guarded domain theory* — presheaves on the ordered naturals valued in
$\mathbf{CPM}(\mathbf{FdHilb})$, the shift functor $\triangleright$ as the later modality,
the guarded fixpoint as the unique productive solution [AM13, Bir12], and the calculus's
serialization theorem `Dcare.Serialization.chain_tick_buys_one` becoming a semantic
statement. This paper reports a runnable finite-grain instance of those ingredients,
mechanized in Lean v4.35.0 with no dependencies at all: a CPM(FdHilb) over ℚ(i) built from
core `Rat`, presheaves on ω with channel-valued restrictions, the shift as a functor, and
the guarded fixpoint as an ω-chain colimit *in the presheaf category* — 347 audited
theorems, 72 of them choice-free, across 36 lane files (40 under the gate's manifest, which
also counts this paper's four), behind one gate that refuses `sorry`,
refuses dependencies, audits every axiom and re-verifies the tree it reads. The three walls
§3.6 prices are not dissolved. Wall 1 is untouched and fenced. Wall 2 is compiled as a
theorem pair: the forward guardedness square of a daggered family is not well-typed, and the
transposed one is — a variance, not an oversight. Wall 3's solvability is a theorem in the
presheaf category and explicitly not in CPM. The claim is the construction's existence and
its audit trail, not a denotation for the sigil.

**Keywords:** completely positive maps; dagger compact categories; presheaves; guarded
recursion; quantum guarded domain theory; mechanized mathematics; Lean 4.

## Labels

Every load-bearing claim in this paper carries one of three labels, following the convention
of the sibling artifact [PS].

- **[MEASURED]** — the claim is machine-checked in the lane `cpm-lean` (Lean v4.35.0), and
  the voucher is a named theorem that the lane's gate audits. The label means exactly: a
  proof assistant vouches for the statement, the statement is about the construction, and
  the axiom the proof used is inside the ratified allowlist (§2.3). A **[MEASURED]** claim
  whose name does not resolve in the tree is a gate failure, not a typographical slip:
  `scripts/sync-check.sh` pins every cited name to a declaration.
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

The sibling paper's §3.6 ends its semantic bridge at the tick [PS]. Its two halves each
exist in the literature — the guarded side [AM13, Bir12] and the channel side [Sel07] — and
their composition, to that paper's knowledge, does not. The target it names is a
**quantum guarded domain theory**: presheaves on the ordered naturals valued in
$\mathbf{CPM}(\mathbf{FdHilb})$, with $\triangleright$ the shift functor, the guarded
fixpoint denoting the unique productive solution, $\triangleright A$ reading as "$A$ one
tick later", and the calculus's serialization theorem becoming semantic — the denotation
applying exactly one channel per tick.

Three walls stand between the ingredients and the composition, and §3.6 prices them:
higher order (CPM(FdHilb) is not cartesian closed, the obstruction the quantum
λ-calculus's denotational program left open [SV06]); the stream objects (no infinite stream
lives in a finite-dimensional category, so the presheaf tower must supply them, and the
guard's gate meets the dagger's adjoints there); and solvability (a guarded fixpoint needs
solution objects with ω-limit structure, and on the quantum side no such enrichment is
standard). §3.6's own summary of the stakes is worth quoting, because it is the claim this
paper must not inflate: *"We state the target, the ingredients, and the walls. The
construction is open."*

This paper reports what happened when the target's ingredients were built at finite grain
in a proof assistant, and what each wall looks like once it is a statement rather than a
slogan. It is not a solution to the open problem. It is the first runnable instance of the
ingredients in one tree, with the walls where they actually are.

### 1.2 The three walls, priced

**Wall 1, higher order: untouched, and fenced.** $\mathbf{CPM}(\mathbf{FdHilb})$ is not
cartesian closed [SV06]. This lane does not build exponentials and does not need one: every
object is a finite index type, every morphism is a matrix, and the lane's one application
operation, `Cpm.chanApply`, takes a matrix and returns a matrix — a channel applied to a
state, never to a channel. That is a fact about a type, and it is [MEASURED] by the
declaration. The reading that follows — that the lane therefore never *touches* wall 1
rather than moving it — is [INTERPRETATION], and it is the reading this paper insists on:
the construction is first-order, and a first-order construction says nothing about the
higher-order wall. A reader who wants wall 1 addressed will not find it here.

**Wall 2, streams and the dagger: compiled as a theorem pair.** The wall is not an
inconvenience to be smoothed; it is a variance, and the lane states it twice. It was first
measured at toy grain in the companion simulator [CCS-sim], and the Lean pair is that
measurement promoted to a theorem. In the abstract, `Cpm.dagger_shift_commutes` proves that
the dagger commutes with the shift as an equality of Kraus operators, while
`Cpm.guarded_dagger_contravariant` proves that a forward guardedness square for a daggered
family yields only the *transposed* square — the forward one is not well-typed, and the
theorem's hypothesis is the forward square it cannot keep.
At concrete grain the same pair appears as `Cpm.wall2_tower` and
`Cpm.discardFam_dagger_not_tp`. Both are [MEASURED]. The delicate clause of §3.6 — the
partial trace's adjoint, unital but not trace-preserving — is a theorem here and not a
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
CPM(FdHilb) — that would be the W3 error §3.6 warns about, and §4 fences it.

### 1.3 What "runnable" means here

The lane's contribution is not a new theorem of category theory. It is that the
construction *runs*: one command builds it offline, audits it, and refuses it if any part of
the audit fails. Three disciplines make the word honest.

**Every claim has a name, and every name is audited.** A theorem is [MEASURED] only if it
is declared in the lane's sources, printed by the lane's axiom audit, and its axiom set
inside the ratified allowlist. The gate checks completeness in *both* directions: a theorem
declared but not audited is a failure, and so is a name the plan promised that the tree
lacks (§2.2, rule 5).

**Every falsifier is committed before the construction it refutes.** The lane's probes
under `notes/probes/` are written first and committed first; the gate compiles each one
standalone (§2.2, rule 7). A probe that could only run beside the construction would not be
an independent control, so the probes are dependency-free by rule.

**A named gap is the result.** When a shape does not work, the lane ships the theorem that
it does not work rather than the prose that it might. `Cpm.growContra_not_tp` is the
clearest case: the growing embedding family, read in the presheaf direction, is provably
**not** trace-preserving, so the graded shape had to be split in two and the negative half
is a theorem (§4). `Cpm.proj_not_tp` is the second: the projection out of a direct sum is
not a channel, which is how the lane knows CPM has coproducts and no products. A named gap
is the result — [MEASURED] in both cases, and the reason this paper can say what it does not
have.

### 1.4 What this paper does and does not claim

It claims: the target's ingredients exist in one runnable, audited tree at finite grain,
with the wall-2 obstruction compiled as a theorem pair and the wall-3 construction located
in the presheaf category rather than in CPM [MEASURED throughout §2.3's table].

It does not claim: that a denotation exists for the calculus's sigil (it does not —
§2.4's bridge compares counts); that the higher-order wall is addressed (it is not);
that the continuous symmetry group is constructed (it is not — the lane has the Lie algebra
$\mathfrak{sl}_2(\mathbb{Q}(i))$ and says so); that the lane's target category is ℂ-valued
(it is ℚ(i)-valued, and the difference is a theorem, not a footnote); that the graded grain
has a universal property (it does not); or that any of this is physics. §4 collects these
as fences, each with the name that carries it.

## 2. The lane and its gate

### 2.1 Pure core: ℚ(i), no dependencies

The lane is a Lean v4.35.0 project whose `lakefile.toml` declares no `[[require]]` and
whose `lake-manifest.json` records `"packages": []`. There is no mathlib, no battery, no
path dependency: `lake build` runs offline and has nothing to fetch. That is a design
decision with a reason. A construction offered as the answer to "the ingredients exist but
their composition is open" must be checkable by a reader who has a Lean toolchain and
nothing else; a lane that needed a thousand-file library to state its objects would move the
question rather than answer it.

What replaces a library is a small amount of hand-rolled algebra. The scalars are ℚ(i),
represented as a structure of two core `Rat`s with the ring operations, conjugation and the
squared norm proved by hand. Matrices are functions, `Cpm.Mat A B` being `A → B → C`, with
composition, the identity, the Kronecker product and the trace; the dagger is conjugate
transpose. Positivity is *not* quadratic-form non-negativity: `Cpm.IsPSD` is the strictly
stronger condition that the matrix *is* a Hermitian square, `A = B†B`, from which a
non-negative trace follows (`Cpm.psd_trace_nonneg`); and channels are
Kraus-primary — a family $K$ with $\sum_i K_i^\dagger K_i = I$ — rather than Choi-primary.
The reason is a measured one and it is a theorem's worth of honesty: over ℚ(i) the two are
not equivalent, and the two-way Choi–Kraus statement is false, with $J = [[3]]$ a witness
(3 is not a sum of two rational squares). The lane therefore ships the one-way direction
`Cpm.kraus_choi_form` and states the other direction's failure in §4. The target category
is the completely positive maps of Selinger's construction [Sel07], at finite dimension,
over ℚ(i).

### 2.2 The seven rules as the epistemic instrument

The lane's gate is one shell script, `scripts/cpm-check.sh`, and it is the reason a
[MEASURED] label in this paper means something. Green requires all seven of:

1. **No `sorry` or `admit` token** anywhere in the Lean sources. A proof that does not
   exist cannot be spelled.
2. **An offline build with zero requirements.** Any `[[require]]` in the lakefile fails the
   rule, and so does any build error. This is what keeps the lane pure core.
3. **No live `sorry` in the build log.** A build reports an admitted declaration as a
   *warning*; only this rule turns that warning into a failure.
4. **The axiom audit.** Every public theorem is printed with the axioms it depends on;
   `sorryAx`, `Lean.ofReduceBool` and `Lean.trustCompiler` are hard bans, every printed
   axiom must lie in the allowlist, and the gate prints the choice-free count on every run
   (§2.3).
5. **Audit completeness in both directions.** Every theorem declared in the lane's sources
   appears in the audit, and every theorem name the plan promised is declared *and*
   audited. A theorem that escaped the audit would escape rule 4's net.
6. **The lane's own content manifest, and the read-only neighbour.** The tree's file hashes
   must match the recorded manifest, so a file cannot change without the manifest changing;
   and `dcare/lean` — the calculus the bridge reads — is re-verified against
   `geometry-lean`'s recorded manifest, so this lane fails loudly if it ever dirties the
   calculus it sits beside.
7. **Probe discipline, and the bridge.** Every probe under `notes/probes/` compiles
   standalone with no admitted axiom, and the bridge file compiles against the calculus's
   prebuilt oleans with its own axiom block inside rule 4's allowlist.

Rules 1–4 are the standard spine of a mechanized-artifact gate. Rules 5–7 answer failure
modes the lane met in practice: a theorem outside the audit, a neighbour dirtied by a
convenient edit, a probe that only runs in the presence of the thing it is meant to test.
The gate is not a formality around the mathematics; it is the part of the paper a reader
can re-run.

### 2.3 Running totals, and one pricing lesson

The lane as it stands: **347 theorems audited, 72 of them choice-free, across 36 lane
files — 40 under the manifest, which also counts the paper slot's four — zero dependencies,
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
| `Cpm.grow_chain_colimit_grain` | the growing chain's per-level approximants, its graded law and its strict dimension growth — and no universal property | [MEASURED] |
| `Cpm.sl2_irred` | the truncation closure is irreducible for every ℓ, with the ℓ = 3 instances kept as named theorems | [MEASURED] |

**The axiom policy, and why it is not the one the plan first asked for.** The allowlist is
the standard three — `propext`, `Quot.sound`, `Classical.choice` — with `sorryAx` and the
two `Lean` trust axioms banned outright. The plan originally asked for the zero-choice pair,
and the lane measured that this is unattainable *here*: every core `Rat` algebra lemma the
lane needs carries `Classical.choice`, and ℚ(i) is `Rat`-valued, so no theorem about ℚ(i)
can be zero-choice while stating its algebra with core `Rat` lemmas [MEASURED at stage 1,
27 of 27 lemmas]. The policy was ratified on that measurement rather than widened silently,
and the gate prints the choice-free count on every run so that drift toward choice is
visible in the output instead of hidden in a proof. 72 of 347 theorems are choice-free; the
other 275 depend on `Classical.choice` and nothing else outside the allowlist.

**One pricing lesson, recorded because it is a result.** The lane's plan priced the
`finRange`/`.val` induction that a growing-space embedding needs at 150–400 lines and called
it the unit's unknown. It is roughly twenty-five lines: the induction the plan was pricing
already existed in the lane as `Cpm.sumL_map_ite`, so the embedding-is-a-channel proof
`Cpm.growRes_tp` is one collapse lemma plus one rewrite [MEASURED]. The lesson is not about
this lane's cleverness; it is that a price quoted without a search of the existing
sum-induction lemmas is a guess, and this paper's estimates of what remains (§4) should be
read with that in mind.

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

**The bridge is a count-level comparison.** The two systems are *not* identified: the
lane's `stream` is a ℕ-indexed family of matrices in CPM, the calculus's `chainTyped n` is
a typed term of a guarded calculus, and nothing here is a functor between them. Reading the
meeting as a denotation is [INTERPRETATION] and **DEFERRED** — it is §3.6's open problem
itself, walls and all, and the bridge asserts nothing about it. A named gap is the result.

## 3. The constructions

The floor of the lane is two constructions and a bridge. The first is the scalar field and the matrices over it — the stage the plan called MatHilb; the second is the category of channels, defined Kraus-primary; the third is the file that reads the calculus and compares counts. Each subsection names its files, the theorems that carry its claims, and the falsifier that runs beside it. The presheaf tower, the shift and the guarded fixpoint appear in this paper at headline grain (§2.3's table) and at fence grain (§4); their per-stage tables are a later unit of the same artifact, and nothing below leans on them. Every backticked name in what follows is pinned to a declaration by `scripts/sync-check.sh`, so a name that does not resolve is a gate failure rather than a typographical slip.

### 3.1 The MatHilb skeleton

**What a library would have supplied.** Core Lean v4.35.0 has no `Complex`, no `Finset`, no `Real`, no `star`, no `∑` notation, and none of the tactics `ring`, `ac_rfl`, `norm_num`, `field_simp`, `linear_combination`; `CommRing` does not exist in core [MEASURED — the pure-core scout recorded in PLAN §2a]. The lane's scalars are therefore a structure of two core `Rat`s, `Cpm.C`, with `add`, `mul`, `neg`, `sub`, `conj`, `zero`, `one`, `ii`, `ofRat`, a squared norm `normSq` and a non-negativity predicate `C.IsNonneg`. Every ring identity is a manual proof over `Rat`'s own lemmas — `C.conj_mul`, that conjugation is a ring homomorphism, is one of the fifteen names the gate refuses to lose — and the scalar laws are closed by a hand-written tactic `rat_ring` that unfolds the operations, distributes products over sums and reorders with the commutative and associative laws. That is the price of zero dependencies, and it is paid once.

Two lessons from paying it are worth recording, because they recur. The first is the limit of `rat_ring`: it cannot reorder a *sum*, and the lane met that limit again in the truncation closure of its SO(3) rung, where the coefficients had to be cast through `Int` so that the sign of a weight `2ℓ−2k` survives — a `Nat` form truncates and the action stops being a representation [MEASURED — the `Cpm/SO3.lean` header records both the `Nat`-subtraction failure and the `rat_ring` limit]. The second is the field itself: a ℤ(i) lane was priced and not taken, because `Int` and `Nat` lemmas are choice-free while `Rat`'s are not, but ℤ(i) has no division and no `|z|²` order, and stage 2's positivity content needs both [MEASURED — PLAN §5]. The zero-choice alternative was a real option; it was not the lane.

**Matrices are functions.** `Cpm.Mat α β` is `α → β → C` — every linear map between the spaces spanned by two finite index types, with the plan's `Fin m → Fin n → C` as the instance [MEASURED — the declaration]. Composition is `Cpm.mcomp`, the identity `Cpm.matId`, the trace `Cpm.trace`, the tensor `Cpm.kron`, and the dagger `Cpm.dagger` is the conjugate transpose. Three choices in that list are forced by the core, and each is stated in the file that makes it. Sums run over an explicit enumeration list rather than a `Finset`, which core lacks, so an enumeration that is meant to be a basis must be duplicate-free and complete — and `Cpm.id_left` and `Cpm.id_right` take exactly that as a hypothesis, which is why the falsifier's third arm can show the identity law false without it. The tensor's index type is the product `α × γ` rather than a flattened `Fin (m · p)`, because core has no `Fin.divNat`/`Fin.modNat` and the flattened form would make `Cpm.trace_kron` and `Cpm.kron_assoc` depend on division and modulus reindexing.

**Positivity is a square, not a sign.** `Cpm.IsPSD αs A` is `∃ B, A = B†B` — the matrix *is* a sum of Hermitian squares — not the weaker statement that its quadratic form is non-negative [MEASURED — the declaration]. Over ℂ the two readings coincide; over ℚ(i), where the lane lives, they do not, and the difference decides stage 2's primary definition (§3.2). The strong reading pays for itself immediately: `Cpm.psd_trace_nonneg` derives a non-negative trace from the square, so the lane never needs the weak reading as a definition and never has to prove the two equivalent.

**The fifteen names.** The gate's rule 5 audits completeness in both directions, and the second direction is a fixed list: the fifteen stage-1 theorems the plan promised must be declared *and* audited, or the gate fails. They are `C.conj_conj`, `C.conj_mul`, `Cpm.dagger_dagger`, `Cpm.dagger_id`, `Cpm.dagger_comp` (the contravariance `(AB)† = B†A†`), `Cpm.comp_assoc`, `Cpm.id_left`, `Cpm.id_right`, `Cpm.dagger_kron`, `Cpm.kron_assoc`, `Cpm.trace_kron`, `Cpm.trace_dagger`, `Cpm.hermitian_dagger`, `Cpm.psd_kron` and `Cpm.psd_trace_nonneg` [MEASURED — `scripts/cpm-check.sh` rule 5 prints "all 15 stage-1 names present"]. The list is the skeleton's claim: a dagger category with a tensor, and the trace's two laws.

**The falsifiers.** Two probes run beside the skeleton, and both falsify rather than confirm. `notes/probes/falsify-scalars.py` is an independent implementation — Python `Fraction`, no Lean — of exactly the definitions in the three files: scalars as pairs of rationals, matrices as maps, sums over an explicit list, the tensor on the product index. Every `*_bad` variant is a deliberately wrong sign or orientation, and the probe exits non-zero unless every wrong variant really disagrees with the right one on concrete data. `notes/probes/falsify-orientation.lean` is the Lean half, and it exists because the Lean side cannot do the numbers: core `Rat`'s operations are `@[irreducible]`, so the kernel cannot evaluate a concrete rational, and `List.finRange` reduces through `List.ofFn` [MEASURED — recorded in both probe headers]. It therefore stays on 0, 1 and −1 entries over the literal enumeration `[0, 1]` of `Fin 2`, where every product is discharged by `mul_one` or `zero_mul`, and it asserts three things: the two matrices do not commute, so the orientation question is not vacuous; the contravariant law holds at the entry where the forward orientation fails; and the identity law is false without a complete enumeration. The first two are [MEASURED] — the probe compiles under the gate's rule 7 — and the reading that they are the stage's independent controls is [INTERPRETATION], since a probe is evidence about the definitions, not about the construction's adequacy.

### 3.2 CPM(FdHilb), Kraus-primary

**The definition, and why it is the definition.** A channel from `α` to `β` is a Kraus list: an index type `κ`, a family `K : κ → Mat β α`, and `Cpm.IsTP` — the sum `Σᵢ Kᵢ†Kᵢ`, written entrywise as `Cpm.tpSum`, equals the identity on the source. Its action is `Cpm.chanApply`, `ρ ↦ Σᵢ Kᵢ ρ Kᵢ†`, and the map is completely positive *by being* a Kraus list rather than by an assumption layered on top [MEASURED — `Cpm/Kraus.lean`]. The choice of Kraus-primary over Choi-primary is the stage-1 note's consequence: over ℚ(i) the two-way Choi–Kraus correspondence is false (§2.1, and below), so a definition that presumed it would be a definition that a 1×1 matrix refutes. The unitality condition `Cpm.IsUnital` is the same sum read on the target, `Σᵢ KᵢKᵢ† = I`, and the fact that the two conditions are independent is not a defect of the presentation: it is wall 2.

**Composition is associativity, twice.** `Cpm.compOps` pairs the Kraus indices, and `Cpm.cpm_comp` states the substantive half — applying the composite is applying the two channels in turn — as an equality of *actions*, because the operation itself is `compOps` by definition. The index-level statement is `Cpm.chan_comp_assoc`, associativity up to the canonical reassociation `((i, j), k) ↦ (i, (j, k))`; it is named for the index because stage 1's `Cpm.comp_assoc` is already the matrix associativity. Together they are the associativity chain the category needs. And `Cpm.tp_comp` — trace preservation is closed under composition — is the theorem that makes the Kraus representation a category of channels rather than a set of lists [MEASURED].

**The Choi matrix, one way.** `Cpm.choi` is `Σᵢ vec(Kᵢ)vec(Kᵢ)†` on the index `β × α`, written out rather than through `kron`, because the row and column index of a vectorised operator is `β × α` on both sides while `kron Kᵢ (Kᵢ†)` carries `(β × α) × (α × β)`. `Cpm.kraus_choi_form` proves the direction that holds: the Choi matrix of a Kraus list is a sum of Hermitian squares, `Cpm.IsSumSq`, with the row index of the factorisation left free because a Choi matrix's rank is bounded by the number of Kraus maps rather than by its own size [MEASURED — the `IsSumSq` docstring]. The converse fails, and the witness is small enough to be read: `J = [[3]]`, the 1×1 matrix with entry 3, has a non-negative quadratic form — `v†Jv = 3|z|²` — and is not `B†B`, because `3 = x² + y²` has no rational solution. Multiplying out by a common denominator `n` gives `3n² = a² + b²` in ℤ, where 3 divides the left-hand side to the odd exponent `1 + 2·v₃(n)`, and a sum of two squares carries every prime `≡ 3 (mod 4)` to an even exponent [MEASURED — `notes/probes/falsify-choi.py` carries the arithmetic and asserts the gap]. This is why the lane ships a one-way statement and a fence rather than a two-way theorem, and why the paper's own gate bans the superseded name outright (§2.2). What *is* two-way is the partial trace: `Cpm.partial_trace` and `Cpm.trace_preserving_iff` say that the partial trace of the Choi matrix over the output factor is the conjugate of the TP matrix, and over ℚ(i) conjugation is a bijection — so "trace-preserving" has both readings even though the Choi–Kraus correspondence does not [MEASURED — the file header records the asymmetry].

**The dagger exchanges the two conditions.** `Cpm.chanDaggerOps` daggers each Kraus map, and `Cpm.chan_dagger_tp_iff_unital` proves that the adjoint is trace-preserving exactly when the original is unital — the general form of the delicate clause, and the reason the channel fragment is not dagger-stable [MEASURED].

**The delicate clause, at concrete grain, and its narrowing.** The clause wall 2 measured is stated as a single theorem, `Cpm.trace_out_dagger_eq_prepare_unit`, a three-way conjunction: the adjoint of tracing a factor out is the maximally mixed preparation, that preparation is unital, and it is *not* trace-preserving. Its parts are separately named, and each is worth its name. `Cpm.trace_out_tp` proves that tracing a factor out *is* a channel. `Cpm.trace_out_dagger_eq_prepare` proves the identity of the adjoint with the preparation. `Cpm.prepare_unital` proves the unitality. `Cpm.prepare_not_tp` refutes trace preservation by arithmetic: the TP sum's entry is `1 + 1`, and `1 + 1 ≠ 1` in ℚ (`Cpm.one_add_one_ne_one`). The narrowing is honest and it is why the theorem is not stated in general: it is stated at `Bool`/`Bool`, that is, with the traced factor of dimension two, and the lane does not claim the general-`d` form. [INTERPRETATION: the mechanism — a TP sum of `d·I` against an identity of `1` — is dimension-generic, and the general form would be the same proof with a different arithmetic lemma. PROJECTION: that the general form would compile as stated; nothing here exercises it.] A reader who wants the clause for arbitrary `d` has to add it.

**Anti-fiat: the category is inhabited.** A lane that defined a channel and never exhibited one would be the spin-by-fiat refusal in another costume. Four concrete channels carry TP proofs: `Cpm.bit_swap_tp` (the swap), `Cpm.bit_trace_out_tp` (tracing a factor out), `Cpm.dephase_tp` and `Cpm.idBitOps_tp` (the dephasing tick and the identity of the concrete tower). The index type is `Bool` rather than `Fin 2` for a measured reason: core `Rat`'s operations are irreducible, so a proof by evaluation needs an index type the kernel can `cases` on, and `Fin 2` is not one without a library [MEASURED — `Cpm/CPM.lean`'s header, and the stage-1 probes' literal enumerations]. The stage-1 instances over `Fin 2` (`Cpm.hadamard`, `Cpm.swap`, `Cpm.identity_isPSD`) stay at the law level, where no rational arithmetic is needed.

**Q1's joint observable, stateable.** The companion simulator measured that Q1's missing pin is a coherent joint observable — an effect on a tensor product — that no mode of the dictionary could write [CCS-sim]. At this grain it can be written. `Cpm.IsEffect κs μs E` is a PSD element whose complement in the identity is PSD too, both halves carrying their own row index because over ℚ(i) the witnessing factorisation is not unique and its rank is not the matrix size. `Cpm.effect_tensor` proves that effects are closed under tensor: if `E ≤ I_A` and `F ≤ I_B`, then `E ⊗ F ≤ I_{A⊗B}`, with the complement exhibited as `(I−E) ⊗ I + E ⊗ (I−F)` [MEASURED]. That is the Lean statement the simulator could not express, and it is what makes Q1 *poseable* here rather than merely hoped for. [INTERPRETATION: that posing Q1 at this grain is progress on it; the pin itself — a coherent joint observable that survives the ω-limit — is not built, and §4's named-not-built list is where that stays.]

### 3.3 The Dcare bridge

**A file outside the library, and why.** `Bridge.lean` is the lane's one file that reads the calculus [CCS]. It imports `Dcare.Stream` and `Dcare.Phase` through the calculus's prebuilt oleans, and it sits *outside* the lake library, because gate rule 2 requires the library to build offline with zero requirements: a `require` on dcare would make the library path-dependent and rule 2 would fail. The split is the one the sibling lane uses — a bridge file compiled against the neighbour's oleans, both toolchains v4.35.0 — and it is wired into rule 7, which compiles the file standalone and applies rule 4's axiom allowlist to its own `#print axioms` block. That block is not decoration: because the file is outside the library, `Audit.lean` is compiled without the calculus's path and rule 5's completeness check over `Cpm/*.lean` cannot see these theorems, so the file prints its own axioms and the gate reads them [MEASURED — `Bridge.lean`'s header and rule 7].

**Two counts, two inductions.** The calculus's side is imported, not re-proved. `CpmBridge.dcare_serialization` re-exports `Dcare.Serialization.chain_tick_buys_one` — over `n` unfoldings of the guarded cycle, the emissions are exactly the `▷`-consumptions — and `CpmBridge.dcare_seed_zero` records that the base fixpoint contributes zero, because the count starts at 0 and not at 1. `CpmBridge.dcare_stream_inhabited` is the anti-vacuity control on that side: a live knower sustains a stream, so the calculus's stream type is not empty. The lane's side is proved, not imported. `CpmBridge.cpm_seed_zero` says the productive solution's head *is* the seed. `CpmBridge.one_channel_per_arrow` says every arrow of the tower is one channel — the tick itself, not a composite — however many levels it spans, and its `n < m` side condition is load-bearing rather than decorative: on the diagonal the restriction is the identity presentation, not the tick. `CpmBridge.tower_composite_is_stream` is the denotation's count: the tower's `n`-step composite is the `n`-fold tick application, by induction over the tower with the presheaf law `Cpm.chainRes_comp` as the step, so the count is not a definition read twice — the composite is peeled one level at a time and each level is the tick [MEASURED].

**The meeting.** `CpmBridge.serialization_meets` states the three-way conjunction: at the same index `n`, the lane's `n`-step composite is the `n`-fold tick application, and the calculus's `emissions` and `laterDepth` both equal `n`. Two independent inductions, one count — the sharp form of "one channel per tick": never zero, because the seed emits nothing on either side, and never two. `CpmBridge.serialization_meets_dephase` instantiates it on the dephasing tick over `Bool` (`Cpm.dephaseChain`), which is the same concrete chain the fixpoint stage computes, so the meeting is not a statement about an empty class [MEASURED].

**The fence.** The bridge is a count-level comparison, and the file says so in the sentence this paper repeats: *the identification of the tower's levels with the calculus's unfold stages — reading `serialization_meets` as a denotation — is [INTERPRETATION] and DEFERRED*. Nothing in the file is a functor between the two systems: the index is shared, the objects are not, and the equality of counts is an agreement between two proofs rather than a preservation theorem. Reading it as a denotation would be §3.6's open problem itself, walls and all, and the bridge asserts nothing about it. §2.4 carries the same fence in the paper's own voice; this subsection is the construction behind it, and the fence is not weakened by being stated twice. [INTERPRETATION: that the meeting is evidence the calculus's serialization discipline is *carried* by the lane's tower at this grain — a reading, deferred, and the one this paper most wants to be true.]

## 4. Scope and limits

- **No denotation is proved.** The bridge of §2.4 compares counts and nothing else. There
  is no functor from the calculus into the lane's presheaf category, no preservation
  theorem, and no claim that the tower's levels *are* the calculus's unfold stages; that
  identification is [INTERPRETATION] and deferred. The lane's serialization theorem and the
  calculus's are independent theorems that happen to count the same way at the same index,
  which is a real result and a much smaller one than a denotation would be.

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
  $J = [[3]]$ a witness because 3 is not a sum of two rational squares [MEASURED]. This is
  a fence, not a defect to be fixed by assuming ℂ: a lane that replaced ℚ(i) with ℂ would
  have to import a library, and the point of the lane is that it imports nothing. Anything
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
  products, and the paper says which.

- **No universal property is claimed at the graded grain.** The growing-space chains have
  per-level approximants, a graded law and strict dimension growth
  (`Cpm.grow_chain_colimit_grain`), and nothing more. The ω-chain universal property of
  `Cpm.omega_chain_colimit_up` is leg-forced by a *constant* chain space and is not
  transported; over a growing chain the legs are embeddings and force nothing. The
  negative half is a theorem too: read in the presheaf direction the embedding family is
  provably not trace-preserving (`Cpm.growContra_not_tp`), which is why the concrete chain
  is stated in a covariant mirror at all. And because the dimensions grow without bound
  (`Cpm.grow_unbounded`), the union is not finite-dimensional — the colimit object is not
  an object of CPM(FdHilb), which is exactly the W3 fence at graded grain [MEASURED].

- **Named, not built.** The residue, stated so a later reader cannot read more into the
  tree than it says: the ind-completion (the category in which the growing union *is* an
  object), arbitrary-diagram colimits, coequalizers, and a growing chain whose tick is a
  general channel rather than an isometry — the last is where the graded shape's dependent
  Kraus index would genuinely be exercised, and this lane does not instantiate it. Each is
  a named gap; none is a claim.

- **Axiom policy, printed.** The allowlist is `propext`, `Quot.sound`, `Classical.choice`,
  ratified on measurement (ledger #1246) and checked mechanically on every gate run, with
  `sorryAx` and the two `Lean` trust axioms banned. The choice-free count is 72 of 347
  [MEASURED]. A genuinely needed axiom outside the allowlist would be an exception raised
  with the human, never a silent widening of the list.

- **No physics.** The horizon reading of the shift, the scale-freeness of the tick, and
  every empirical statement belong to [PS] and stay there. This lane is mathematics about
  the dictionary's target, and the dictionary itself is [INTERPRETATION] throughout. A
  [PROJECTION] would be a statement about what a physical instantiation could exhibit; this
  paper makes none, and the label appears in this section only to mark its absence.

## 5. References

- [PS] *Conservation as Grammar: No-Cloning and Unitarity as Structural Theorems of a
  Guarded Linear Calculus, with a Holographic Resolution Bound.* The sibling paper
  (physical-iso artifact, in-tree). Program artifact.
- [CCS] *The Care Calculus: A Mechanized Linear Type Theory for Safe Agents.* Companion
  mechanization and paper (dcare artifact, in-tree). Program artifact.
- [CCS-sim] *channel-sim* — the companion simulator: the clause dictionary, executable, with
  its probe corpora. Program artifact (in-tree).
- [Sel07] Selinger, P. (2007). Dagger compact closed categories and completely positive
  maps. *Electronic Notes in Theoretical Computer Science* 170, 139–163.
- [SV06] Selinger, P., & Valiron, B. (2006). A lambda calculus for quantum computation with
  classical control. *Mathematical Structures in Computer Science* 16(3), 527–552.
- [Bir12] Birkedal, L., Møgelberg, K. E., Schwinghammer, J., & Støvring, K. (2012). First
  steps in synthetic guarded domain theory. *Logical Methods in Computer Science* 8(4).
- [AM13] Atkey, R., & McBride, C. (2013). Productive coprogramming with guarded recursion.
  *Proc. ICFP 2013*.
