# citations.md — the cpm-lean paper's citation ledger

Rule (inherited from the sibling lanes): **no reference ships without a row.** A row is
created BEFORE the reference is used, and `scripts/paper-check.sh` rule 7 fails the paper
on a References key that has no row here or that never appears in the body. Status is one
of (vocabulary copied from `physical-iso/citations.md`):

- `verified` — checked against an in-tree verified source (the sibling paper's ledger, or
  the dcare paper's References);
- `verified (network: …)` — bibliographic metadata fetched from the named network source
  by this unit, with the fetch date; the four literature rows carry
  `verified (network: Crossref, 2026-11-27)`;
- `verified (physical-iso ledger: …)` — transcribed from the sibling paper's citation ledger
  (`physical-iso/citations.md`), with that ledger's own verification source and date in the
  parenthetical; the fetch is the sibling ledger's, not this unit's, and the row says which.
  No row carries this form now: the four literature rows were re-fetched (above);
- `needs-human` — best offline knowledge; verify before submission;
- `program-artifact` — an artifact of this research program, titled from the tree.

This lane's rows are deliberately few. Twelve rows carry the whole paper: five sibling
program artifacts (the paper whose §3.6 is the target, the calculus whose serialization
theorem the bridge cites, the executable companion, the read-only neighbour lane cited
for its finite-door contrast at ℓ = 3, and the mathlib companion lane of §2.5) and the seven literature anchors — the four the
target's own statement names, and the three the experiments section of §5 anchors its
protocols to. The row set grows only when a later section cites something new — a reference
with no row is a gate failure, not a footnote.

**Verification note, P5.** The three rows `CN97`, `BDP15` and `CDP09` were added by the P5
unit for §5's experiments, and each was fetched from Crossref on 2026-11-28
(`api.crossref.org`, bibliographic query, `select` fields as written) — the DOI, container,
volume, pages and issue date below are the fetch's, not memory's. `CDP09`'s locator is an
article number (`022339`), which is how Crossref carries it; no page range is claimed.

**Verification note, P4.** `PS`, `CCS` and `GL` are in-tree artifacts, read
directly (`GL` read-only: its gate is geometry-lean's, not this lane's, and no declaration
of it is pinned by this lane's sync-check). `Sel07`, `SV06`, `Bir12` and `AM13` were
re-fetched on 2026-11-27 against Crossref (`api.crossref.org`, by DOI where one was known
and by bibliographic query otherwise); the four rows below carry the fetch and its DOIs.
Two rows were corrected against it: `Bir12`'s title gains its subtitle (*step-indexing in
the topos of trees*), and `AM13`'s pages (197–208) were added. `Sel07` and `SV06` matched
the transcribed metadata exactly (ENTCS 170, 139–163, 2007; MSCS 16(3), 527–552, 2006). The
claims the rows carry are this paper's readings of the works, not quotations.

| key | used in | claim it carries | full citation | status |
|---|---|---|---|---|
| PS | abstract, §1, §4 | The sibling paper whose §3.6 names the open problem this artifact addresses: a quantum guarded domain theory, and the three walls between the ingredients and the composition | *Conservation as Grammar: No-Cloning and Unitarity as Structural Theorems of a Guarded Linear Calculus, with a Holographic Resolution Bound* — the physical-iso paper (in-tree, `physical-iso/paper.md`) | program-artifact |
| CCS | §1, §2.4, §3.3, §3.4 | The Care Calculus: the mechanized sorted guarded linear calculus whose serialization theorem (`chain_tick_buys_one`) the bridge cites by name, and whose kernel bans the discard that makes the delicate clause delicate | *The Care Calculus: A Mechanized Linear Type Theory for Safe Agents* — the dcare paper (in-tree, `dcare/paper/paper.md`; Lean sources under `dcare/lean`) | program-artifact |
| CCS-sim | §1, §3.2 | The companion channel simulator: the executable probe layer in which the shift/dagger meeting and the limit census were first measured at toy grain, before either was stated in Lean | *channel-sim* — the Tier B simulator (in-tree, `channel-sim`; gate: ALL DEMOS PASS, entries `exp_dagger_tower`, `exp_transposed_tower`, `exp_limit_census`) | program-artifact |
| CML | §2.5, §4 | The companion lane's two-way Choi–Kraus theorem over ℂ, set beside this lane's ℚ(i) obstruction, and its ind-object `growInd` — the two items this lane's field and its missing ind-completion leave open | *cpm-lean-mathlib* — the mathlib companion lane (in-tree, `cpm-lean-mathlib/`; mathlib and eight dependencies as path requires at pinned tarball commits, no git and no olean cache; gate: its own eight rules, 31 theorems, standard three axioms; read-only here) | program-artifact |
| GL | §3.6 | The finite door's answer at the fourth rung: the polyhedral door's odd multiplets and the harmonic ladder, where seven splits as three-prime plus four under `A5` — the contrast this paper cites beside its own irreducible rung, and never imports | *geometry-lean* — the polyhedral and ladder phases (in-tree, `geometry-lean/Geo/Harmonic.lean` and `geometry-lean/Geo/Ladder.lean`; read-only here, its gate is its own) | program-artifact |
| Sel07 | §1, §2.1 | The CPM construction: the dagger compact category of completely positive maps — the target category this lane builds at finite dimension over ℚ(i) | Selinger, P. (2007). *Dagger compact closed categories and completely positive maps.* Electronic Notes in Theoretical Computer Science 170, 139–163. doi:10.1016/j.entcs.2006.12.018 | verified (network: Crossref, 2026-11-27) |
| SV06 | §1 | The quantum λ-calculus's denotational program and the higher-order obstruction it left open: CPM(FdHilb) is not cartesian closed — the reading of wall 1 that this paper keeps as a fence rather than a result | Selinger, P., & Valiron, B. (2006). *A lambda calculus for quantum computation with classical control.* Mathematical Structures in Computer Science 16(3), 527–552. doi:10.1017/S0960129506005238 | verified (network: Crossref, 2026-11-27) |
| Bir12 | abstract, §1 | Synthetic guarded domain theory: the later modality's topos-of-trees semantics, and the ω-limit structure a guarded fixpoint needs — the ingredient the presheaf category supplies here | Birkedal, L., Møgelberg, K. E., Schwinghammer, J., & Støvring, K. (2012). *First steps in synthetic guarded domain theory: step-indexing in the topos of trees.* Logical Methods in Computer Science 8(4). doi:10.2168/LMCS-8(4:1)2012 | verified (network: Crossref, 2026-11-27) |
| AM13 | abstract, §1 | Guarded recursion as productive coprogramming: the guarded fixpoint as the unique productive solution — the theorem shape `guarded_fixpoint_unique` states in this lane's category | Atkey, R., & McBride, C. (2013). *Productive coprogramming with guarded recursion.* Proc. ICFP 2013, pp. 197–208. doi:10.1145/2500365.2500597 | verified (network: Crossref, 2026-11-27) |
| CN97 | §5 | Quantum process tomography at the period boundaries: the reconstruction the stroboscopic one-map-per-period test of E1 rests on | Chuang, I. L., & Nielsen, M. A. (1997). *Prescription for experimental determination of the dynamics of a quantum black box.* Journal of Modern Optics 44, 2455–2467. doi:10.1080/09500349708231894 | verified (network: Crossref, 2026-11-28) |
| BDP15 | §5 | Stroboscopic (Floquet) description of a periodically driven system as exactly one map per period — the picture E1's protocol is written in | Bukov, M., D'Alessio, L., & Polkovnikov, A. (2015). *Universal high-frequency behavior of periodically driven systems: from dynamical stabilization to Floquet engineering.* Advances in Physics 64, 139–226. doi:10.1080/00018732.2015.1055918 | verified (network: Crossref, 2026-11-28) |
| CDP09 | §5 | The quantum-network setting, where an effect spanning several ticks is an effect on a tensor product rather than a product of single-tick effects — the observable E2 asks for | Chiribella, G., D'Ariano, G. M., & Perinotti, P. (2009). *Theoretical framework for quantum networks.* Physical Review A 80, 022339. doi:10.1103/PhysRevA.80.022339 | verified (network: Crossref, 2026-11-28) |

## Keys deliberately absent

`Nak00` (the modality itself) and `Gir87`/`Wal04` (the substructural discipline) are cited
in the sibling paper and are *not* cited here: this paper is about the construction the
sibling paper's §3.6 named, not about the calculus that motivates it, and every row it
does not use is a row a reviewer has to check for nothing. If a later section needs them,
they arrive with a row.
