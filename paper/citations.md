# citations.md — the cpm-lean paper's citation ledger

Rule (inherited from the sibling lanes): **no reference ships without a row.** A row is
created BEFORE the reference is used, and `scripts/paper-check.sh` rule 7 fails the paper
on a References key that has no row here or that never appears in the body. Status is one
of (vocabulary copied from `physical-iso/citations.md`):

- `verified` — checked against an in-tree verified source (the sibling paper's ledger, or
  the dcare paper's References);
- `verified (network: …)` — bibliographic metadata fetched from the named network source
  by a literature scout; this unit fetched nothing, so no row here carries that status;
- `verified (physical-iso ledger: …)` — transcribed from the sibling paper's citation ledger
  (`physical-iso/citations.md`), with that ledger's own verification source and date in the
  parenthetical; the fetch is the sibling ledger's, not this unit's, and the row says which.
  The four literature rows below carry this form;
- `needs-human` — best offline knowledge; verify before submission;
- `program-artifact` — an artifact of this research program, titled from the tree.

This lane's rows are deliberately few. Eight rows carry the whole paper: three sibling
program artifacts (the paper whose §3.6 is the target, the calculus whose serialization
theorem the bridge cites, and the executable companion), one read-only neighbour lane
cited for its finite-door contrast at ℓ = 3, and the four literature anchors the target's
own statement names. The row set grows only when a later section cites something new —
a reference with no row is a gate failure, not a footnote.

**Verification note, this unit.** No network fetch was made. `PS`, `CCS` and `GL` are
in-tree artifacts, read directly (`GL` read-only: its gate is geometry-lean's, not this
lane's, and no declaration of it is pinned by this lane's sync-check). `Sel07`, `SV06`,
`Bir12` and `AM13` are transcribed from the sibling paper's ledger
(`physical-iso/citations.md`), which records them as verified on 2026-11-16 against
Crossref, arXiv and the isomorphism-paper ledger respectively; the metadata here is that
ledger's, and the claims the rows carry are this paper's readings of the works, not
quotations. Before submission, re-fetch those four.

| key | used in | claim it carries | full citation | status |
|---|---|---|---|---|
| PS | abstract, §1, §4 | The sibling paper whose §3.6 names the open problem this artifact addresses: a quantum guarded domain theory, and the three walls between the ingredients and the composition | *Conservation as Grammar: No-Cloning and Unitarity as Structural Theorems of a Guarded Linear Calculus, with a Holographic Resolution Bound* — the physical-iso paper (in-tree, `physical-iso/paper.md`) | program-artifact |
| CCS | §1, §2.4, §3.3, §3.4 | The Care Calculus: the mechanized sorted guarded linear calculus whose serialization theorem (`chain_tick_buys_one`) the bridge cites by name, and whose kernel bans the discard that makes the delicate clause delicate | *The Care Calculus: A Mechanized Linear Type Theory for Safe Agents* — the dcare paper (in-tree, `dcare/paper/paper.md`; Lean sources under `dcare/lean`) | program-artifact |
| CCS-sim | §1, §3.2 | The companion channel simulator: the executable probe layer in which the shift/dagger meeting and the limit census were first measured at toy grain, before either was stated in Lean | *channel-sim* — the Tier B simulator (in-tree, `channel-sim`; gate: ALL DEMOS PASS, entries `exp_dagger_tower`, `exp_transposed_tower`, `exp_limit_census`) | program-artifact |
| GL | §3.6 | The finite door's answer at the fourth rung: the polyhedral door's odd multiplets and the harmonic ladder, where seven splits as three-prime plus four under `A5` — the contrast this paper cites beside its own irreducible rung, and never imports | *geometry-lean* — the polyhedral and ladder phases (in-tree, `geometry-lean/Geo/Harmonic.lean` and `geometry-lean/Geo/Ladder.lean`; read-only here, its gate is its own) | program-artifact |
| Sel07 | §1, §2.1 | The CPM construction: the dagger compact category of completely positive maps — the target category this lane builds at finite dimension over ℚ(i) | Selinger, P. (2007). *Dagger compact closed categories and completely positive maps.* Electronic Notes in Theoretical Computer Science 170, 139–163 | verified (physical-iso ledger: network Crossref, 2026-11-16; not re-fetched by this unit) |
| SV06 | §1 | The quantum λ-calculus's denotational program and the higher-order obstruction it left open: CPM(FdHilb) is not cartesian closed — the reading of wall 1 that this paper keeps as a fence rather than a result | Selinger, P., & Valiron, B. (2006). *A lambda calculus for quantum computation with classical control.* Mathematical Structures in Computer Science 16(3), 527–552 | verified (physical-iso ledger: network Crossref + arXiv source, 2026-11-16; not re-fetched by this unit) |
| Bir12 | abstract, §1 | Synthetic guarded domain theory: the later modality's topos-of-trees semantics, and the ω-limit structure a guarded fixpoint needs — the ingredient the presheaf category supplies here | Birkedal, L., Møgelberg, K. E., Schwinghammer, J., & Støvring, K. (2012). *First steps in synthetic guarded domain theory.* Logical Methods in Computer Science 8(4) | verified (physical-iso ledger: isomorphism-paper ledger; not re-fetched by this unit) |
| AM13 | abstract, §1 | Guarded recursion as productive coprogramming: the guarded fixpoint as the unique productive solution — the theorem shape `guarded_fixpoint_unique` states in this lane's category | Atkey, R., & McBride, C. (2013). *Productive coprogramming with guarded recursion.* Proc. ICFP 2013 | verified (physical-iso ledger: isomorphism-paper ledger; not re-fetched by this unit) |

## Keys deliberately absent

`Nak00` (the modality itself) and `Gir87`/`Wal04` (the substructural discipline) are cited
in the sibling paper and are *not* cited here: this paper is about the construction the
sibling paper's §3.6 named, not about the calculus that motivates it, and every row it
does not use is a row a reviewer has to check for nothing. If a later section needs them,
they arrive with a row.
