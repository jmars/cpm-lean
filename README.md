# cpm-lean — a runnable CPM(FdHilb) presheaf semantics, mechanized as far as proofs go

A finite-grain instance of a **quantum guarded domain theory**, in Lean 4 with **no
dependencies at all**: presheaves on the ordered naturals ω valued in
**CPM(FdHilb)**, the shift functor `▷` as the later modality, and the guarded fixpoint as an
ω-chain colimit *in the presheaf category*. The scalars are ℚ(i), hand-rolled from core
`Rat` (core Lean 4.35.0 has no `Complex` and no `ring`/`norm_num`), so `lake build` needs no
network and no mathlib.

From the companion paper (`paper/paper.md`):

> In *Conservation as Grammar*, §3.6 names an open problem and stops: a quantum guarded
> domain theory — presheaves on the ordered naturals valued in CPM(FdHilb), the shift functor
> ▷ as the later modality, the guarded fixpoint as the unique productive solution, and the
> calculus's serialization theorem becoming a semantic statement. This paper mechanizes the
> ingredients **as far as proofs go**, and says in the same voice where they stop and what
> would settle the rest.

The claim is the construction's existence and its **audit trail** — every public theorem's
axioms printed by a gate that refuses `sorry`, refuses dependencies, and re-hashes the tree it
reads. It is never a denotation for the whole calculus.

417 audited theorems, 81 of them choice-free, over the 49 published files, `ALL 7 RULES PASS`
(MEASURED — the gate's own output; re-run it and it prints its own totals). The gate hashes
every file in the tree and compares against `scripts/cpm-lean.manifest`, so the count is also
the check.

## The three walls, and where this lane leaves them

§3.6 of *Conservation as Grammar* prices three walls. None is dissolved; each is given a
verdict and a named voucher.

| wall | what it is | verdict here | voucher |
|---|---|---|---|
| **W1** higher order | CPM(FdHilb) is not cartesian closed | **refuted twice in-tree**: cartesian closure by a projection that is not a channel, monoidal closure by a hom-object whose evaluation is not a channel. The duplicable sector closes; the type→object table is built as data. | `Cpm.cpm_coproducts_not_products`, `Cpm.eval_not_tp`, `Cpm.currying_not_tp`, `Cpm.copy_tp`, `Cpm.denote_sound` |
| **W2** streams + dagger | no infinite streams in finite-dim CPM, and the dagger is contravariant | **compiled as a theorem pair**: the dagger commutes with the shift on Kraus operators, while a forward guardedness square for a daggered family yields only the *transposed* one. A variance, not an oversight. | `Cpm.dagger_shift_commutes`, `Cpm.guarded_dagger_contravariant`, `Cpm.trace_out_dagger_eq_prepare_unit`, `Cpm.wall2_tower` |
| **W3** ω-limit structure | the ω-limit is not standard on the quantum side | **solvable in the presheaf category and explicitly not in CPM** — the fence is stated, not smoothed | `Cpm.guarded_fixpoint_unique`, `Cpm.serialization_semantic`, `Cpm.grow_chain_colimit` |

The §3.6 clause worth a name — *the partial trace's adjoint is `prepare(I)`: unital and
provably not trace-preserving* — is a theorem here (`Cpm.trace_out_dagger_eq_prepare_unit`),
not a remark. That is the clause the care calculus's kernel bans, which is why it is the one
that carries a name.

## What the construction actually is

A **quantum guarded domain theory** wants a universe where recursive quantum processes have
unique solutions. §3.6's recipe: take domain theory's shape — an index category, a "later"
modality, a fixpoint taken as a limit of approximants — and value it in the *quantum* world
instead of `ω`-sets. Concretely:

**The universe is a presheaf category.** An object is a chain of finite-dimensional Hilbert
spaces indexed by time, connected by *channels* (completely positive trace-preserving maps),
not bare linear maps. `ω`'s arrows are proofs of `≤`, so every law of the index category is
`rfl` (`Cpm/Omega.lean`), and the restriction maps being channels is what makes the universe
itself quantum (`Cpm/Presheaf.lean`):

```mermaid
flowchart LR
  X0["X 0"] -- "restriction: a channel" --> X1["X 1"]
  X1 -- "restriction: a channel" --> X2["X 2"]
  X2 -- "..." --> Xn["X n"]
  Xn -- "..." --> Xw["⋯"]
  subgraph CPM["each X k lives in CPM(FdHilb) over ℚ(i)"]
    H["Fin-dim Hilbert space<br/>channels = Kraus families<br/>with Σ Kᵢ†Kᵢ = I"]
  end
  Xn -.-> H
```

**`▷` is time's own arrow.** The shift functor forgets the present stage: `(▷ P) k = P (k+1)`,
and on channels it commutes with the dagger (`Cpm.dagger_shift_commutes`). That commutation is
half of W2; the other half is the variance failure below.

**The guarded fixpoint is a colimit, taken where colimits exist.** In finite-dimensional CPM
there are no infinite streams — that is W2's other face — so the solution of a guarded
recursion `X ≅ F (▷ X)` is assembled stage by stage in the presheaf category: embeddings build
an ω-chain, and the fixpoint is its colimit with a universal property (`Cpm/Fixpoint.lean`,
`Cpm/Colimit.lean`), unique up to the uniqueness that colimits carry (`Cpm.guarded_fixpoint_unique`).
Growing spaces — the chain where stage `k` is `Fin (k+1)` — get their own graded treatment and a
levelwise colimit (`Cpm/Graded.lean`, `Cpm/GrowColim.lean`):

```mermaid
flowchart LR
  A0["A 0"] -- "embed" --> A1["A 1"]
  A1 -- "embed" --> A2["A 2"]
  A2 -- "..." --> An["A n"]
  An -- "..." --> Aw
  Aw["A ω = colimit<br/>the guarded fixpoint"]
  F["F (▷ –)<br/>the recursion"] -. "n-th approximant" .-> An
```

**W2 is a variance, drawn as a square.** Given a guarded family, daggering every leg does not
preserve the guard's direction: what you get is the *transposed* square, provably not the
forward one (`Cpm.guarded_dagger_contravariant`). The fine print of the same wall — the partial
trace's adjoint is `prepare(I)`, unital and provably not trace-preserving — is
`Cpm.trace_out_dagger_eq_prepare_unit`, the clause the care calculus's kernel bans:

```mermaid
flowchart TB
  subgraph fwd["the guarded family (forward)"]
    direction LR
    a0["A 0"] -- "f 0" --> a1["A 1"]
    b0["B 0"] -- "g 0" --> b1["B 1"]
    a0 -- "restrict" --> b0
    a1 -- "restrict" --> b1
  end
  subgraph dag["after †: the square comes out TRANSPOSED"]
    direction LR
    c0["A 0†"] <-- "f 0†" -- c1["A 1†"]
    d0["B 0†"] <-- "g 0†" -- d1["B 1†"]
    c0 -- "restrict†" --> d0
    c1 -- "restrict†" --> d1
  end
  fwd -- "† (contravariant)" --> dag
```

What is **not** here is as deliberate as what is: no cartesian or monoidal closure (both
refuted in-tree — W1), no fixpoint inside CPM itself (W3 solvable only in the presheaf
category), and no denotation for the whole calculus — the type→object table (`Cpm/Denote.lean`)
is built as data, and `Bridge.lean` is the one file that reads the care calculus.

`paper/paper.md` is the long form, with a label on every load-bearing claim
(`[MEASURED]` / `[COMPANION]` / `[INTERPRETATION]` / `[PROJECTION]`). Two further gates keep it
honest: `scripts/sync-check.sh` (every `Cpm.*` name the paper cites must be a real top-level
declaration) and `scripts/paper-check.sh` (structure, labels, fences as literal strings, word
budget).

## Repository layout

```
cpm-lean/
  Cpm/            the library — 19 modules, see the map below
  Cpm.lean        the library root (imports every module)
  Audit.lean      the axiom audit — every public theorem's `#print axioms`, run by the gate
  Bridge.lean     the Dcare bridge — the ONE file that reads the calculus; outside the library
  lakefile.toml   one lean_lib, ZERO requires
  lean-toolchain  leanprover/lean4:v4.35.0
  scripts/        the gates and the content manifest
  notes/probes/   the falsifiers — 17 independent probes, compiled or run by the gate
  paper/          paper.md + citations.md (the paper slot this lane frames)
  PLAN.md         stage=plan work-log — NOT part of the published tree (scrubbed on export)
```

| path | what it is |
|---|---|
| `Cpm/Mat.lean` | matrices over ℚ(i) — sums, composition, tensor, trace; a matrix is *all* the linear maps indexed by bases |
| `Cpm/C.lean` | the scalar field: ℂ as a pair of `Rat`s, every identity a manual proof (no `ring`) |
| `Cpm/Dagger.lean` | conjugate transpose, `IsHermitian`/`IsPSD`, the dagger-category laws |
| `Cpm/CPM.lean` | the channel dagger, `trace_out`/`prepare(I)`, concrete TP channels — W2's delicate clause |
| `Cpm/Kraus.lean` | channels in **Kraus-primary** form: a channel is a Kraus list with `Σ Kᵢ†Kᵢ = I` |
| `Cpm/Choi.lean` | the Choi matrix, partial trace, and the ONE-WAY Kraus→Choi relation over ℚ(i) |
| `Cpm/Classical.lean` | the duplicable (classical) sector: basis-chosen copy, discard, the Kronecker pair's TP marginals |
| `Cpm/Instance.lean` | a concrete inhabitant: `Fin 2`, Hadamard, swap, the stage-1 laws applied to real matrices |
| `Cpm/Omega.lean` | ω, the index category: objects `Nat`, arrows proofs of `≤`, every law `rfl` |
| `Cpm/Presheaf.lean` | presheaves on ω valued in CPM — restrictions are **channels**, not linear maps |
| `Cpm/Shift.lean` | `▷` on presheaves and on natural transformations; W2 as a theorem pair |
| `Cpm/Tower.lean` | a concrete presheaf, an inhabited natural transformation, W2's tower at concrete grain |
| `Cpm/Exponential.lean` | the Choi **hom-object** and the two measured negatives that keep CPM from being monoidal closed |
| `Cpm/Fixpoint.lean` | the guarded fixpoint as an ω-chain colimit — in `[ωᵒᵖ, CPM]`, never in CPM |
| `Cpm/Colimit.lean` | the ω-chain universal property (factoring) and finite coproducts, with products refuted |
| `Cpm/Graded.lean` | growing-space chains: the graded shapes and one concrete `Fin (n+1)` chain with the embed tick |
| `Cpm/GrowColim.lean` | the levelwise colimit of a growing ω-chain, in its covariant home |
| `Cpm/Denote.lean` | the type→object table **as data** — every type former has an object of this CPM |
| `Cpm/SO3.lean` | the `sl2` rung, irreducible for every ℓ (the ℓ = 3 instances kept as named theorems) |

### Dependency and layering

```mermaid
flowchart LR
  subgraph ext["outside this repo"]
    D["Dcare<br/>the care calculus"]
  end
  subgraph cpm["Cpm — this lane, zero requires"]
    L["Cpm/<br/>19 modules"]
  end
  subgraph comp["Companion<br/>cpm-lean-mathlib"]
    M["mathlib + Companion/"]
  end
  D -- "Bridge.lean<br/>(prebuilt oleans, standalone)" --> L
  L -- "path require ../cpm-lean" --> M
  D -- "path require ../dcare/lean" --> M
  M -. "reads, never modifies" .-> L
```

The fence runs one way: nothing in `Cpm/` may import `Dcare` or mathlib — gate rule 2 refuses
any `[[require]]` in `lakefile.toml`, and `Bridge.lean` sits **outside** the library so the
library stays pure core.

```mermaid
flowchart TB
  subgraph la["linear algebra"]
    direction LR
    Mat --> C
    Mat --> Dagger
    Dagger --> Kraus
    Kraus --> Choi
    Kraus --> CPM
    CPM --> Classical
    Mat --> Instance
  end
  subgraph sem["semantics — presheaves on ω"]
    direction LR
    Omega --> Presheaf
    Presheaf --> Shift
    Presheaf --> Tower
    Shift --> Exponential
    Shift --> Fixpoint
    Fixpoint --> Colimit
    Colimit --> Graded
    Graded --> GrowColim
  end
  subgraph den["denotation + rung"]
    direction LR
    Denote --> SO3
  end
  la --> sem
  sem --> den
```

## Quickstart

Requires [elan](https://github.com/leanprover/elan); the toolchain is pinned, so `elan` fetches
Lean 4.35.0 on first use and nothing else is downloaded.

```sh
git clone https://github.com/jmars/cpm-lean.git
cd cpm-lean
lake build                       # no requires, no network
LC_ALL=C bash scripts/cpm-check.sh
```

`LC_ALL=C` is not cosmetic: the gate's manifest sort is byte-ordered, and a plain `sort` under
another collation orders the manifest differently, so **the gate needs the locale pinned to be
deterministic across hosts**. The script pins it internally for the sort it computes; pinning
it on the invocation keeps the regeneration command and the gate in agreement.

The gate prints its own verdict, `ALL 7 RULES PASS` or a `FAIL:` line naming the symptom. Its
seven rules: no `sorry`/`admit` token; offline `lake build` with zero requires; no live
`declaration uses 'sorry'` in the build log; an axiom audit whose allowlist is
`{propext, Quot.sound, Classical.choice}` with `sorryAx` and the two `Lean` trust axioms banned;
audit completeness in both directions plus the 15 stage-1 theorem names; the content manifest;
and probe discipline — every falsifier compiles (or runs) standalone.

### The sibling layout, and which gates need what

Two of the three lanes are separate repositories that live **beside** each other, and one of
them (`dcare`) is a third repository:

```mermaid
flowchart LR
  R["a directory you own"]
  R --> A["cpm-lean/<br/>(this repo)"]
  R --> B["cpm-lean-mathlib/"]
  R --> C["dcare/lean/"]
  A -. "rule 7: Bridge.lean<br/>needs ../dcare/lean oleans" .-> C
  B -. "path requires<br/>../cpm-lean and ../dcare/lean" .-> A
  B -. "path requires" .-> C
```

```sh
mkdir cpm && cd cpm
git clone https://github.com/jmars/cpm-lean.git
git clone https://github.com/jmars/cpm-lean-mathlib.git
git clone https://github.com/jmars/dcare.git dcare
```

`jmars/dcare` is the **`lean/` subtree** of the calculus's distribution, so the clone lands at
`dcare/lean/`-sibling depth only if you clone it to `dcare` as above; its `lakefile.toml` makes
it a self-contained Lake project.

What each gate actually needs, stated plainly:

| gate | needs | works on a bare clone? |
|---|---|---|
| `cpm-lean` rules 1–6 (own-tree half) | this repo only | **yes** |
| `cpm-lean` rule 6 (dcare read-only half) | `../dcare/lean` **and** a manifest `../geometry-lean/scripts/dcare-lean.manifest` from a lane that is **not published** | **no** — this half hard-fails on a bare clone |
| `cpm-lean` rule 7 | `../dcare/lean` built once (`cd dcare/lean && lake build`); its `Phase.olean` must exist | **no** — fails closed with a message saying to build dcare first |
| `cpm-lean-mathlib` | `../cpm-lean` and `../dcare/lean` as path requires, plus `scripts/companion-fetch.sh` run once | **no** — fails closed with the fetch command |

Rule 6's dcare half re-verifies that this lane has not dirtied the calculus beside it, by
comparing `../dcare/lean` against a manifest recorded in `geometry-lean/`, a private lane of the
distributing project. **An outside clone of these three repositories cannot satisfy that
comparison** — the file it wants is not shipped. Read rule 6 as half an assertion you can run
(the own-tree manifest, which is the half that guards this repo) and half a distribution
invariant of the upstream project. It is documented here rather than softened, because a gate
that silently skipped a missing manifest would be the failure it exists to catch.

## Notes on what is deliberately odd

- **`Classical.choice` is allowed.** The plan asked for `{propext, Quot.sound}` only; the lane
  MEASURED that this is unattainable over ℚ(i), because every core `Rat` algebra lemma
  (`Rat.add_assoc`, `Rat.mul_comm`, `Rat.le_total`, …) carries `Classical.choice` itself. The
  policy was ratified on that measurement rather than widened silently, and the gate prints the
  choice-free count on every run so drift is visible in the output.
- **`notes/probes/` is load-bearing, not scratch.** Every probe is an independent falsifier —
  a `falsify-*.lean` that must compile with no `sorryAx`, or a `falsify-*.py` re-implementation
  that must exit 0 — and the gate compiles or runs them (rule 7). They are what makes the
  negative results claims rather than hedges: the Choi-converse witness `J = [[3]]` lives in
  `falsify-choi.py`.
- **`Mat` is indexed by bases, not by numbers**, and an enumeration meant to be a basis must be
  duplicate-free and complete — the two theorems that need it take it as an explicit hypothesis.
- **No `decide` on rational arithmetic.** Core `Rat`'s operations are `@[irreducible]` and
  `List.finRange` reduces through `List.ofFn`, so the kernel cannot compute a concrete entry;
  the concrete numbers in `Cpm/Instance.lean` were checked by an independent probe instead.

## Licence and provenance

Research artifact of the derivation-of-care program, published for reading and re-running. The
Lean sources are the evidence; `paper/paper.md` is the reading. If a claim in the paper does not
resolve to a name in the tree, `scripts/sync-check.sh` is the gate that says so — a paper is the
one place nobody re-runs the proof.
