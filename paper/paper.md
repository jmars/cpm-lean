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
theorems, 72 of them choice-free, across 36 files, behind one gate that refuses `sorry`,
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
CPM(FdHilb) — that would be the W3 error §3.6 warns about, and §3 fences it.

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
is a theorem (§3). `Cpm.proj_not_tp` is the second: the projection out of a direct sum is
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
has a universal property (it does not); or that any of this is physics. §3 collects these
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
`Cpm.kraus_choi_form` and states the other direction's failure in §3. The target category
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

The lane as it stands: **347 theorems audited, 72 of them choice-free, across 36 files,
zero dependencies, ALL 7 RULES PASS** [MEASURED — the gate's own output]. Nine of those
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
sum-induction lemmas is a guess, and this paper's estimates of what remains (§3) should be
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

## 3. Scope and limits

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

## 4. References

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
