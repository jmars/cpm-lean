"""Falsify-first probe for the MARGINAL-NATURALITY wall of W1 §6 (PLAN.md W1).

§6's header says the product's general triangle `π₁ ∘ ⟨f,g⟩ = f` is out of reach
because the marginal's naturality `Tr₂ ∘ (f ⊗ g) = f ∘ Tr₂` "needs the partner
factor to be UNITAL ..., not merely TP", and the basis copy is TP and NOT
unital. This probe is an INDEPENDENT re-implementation (Python `Fraction`, no
Lean) of the lane's own definitions, and it measures that claim in both
directions:

* CONTROL — the model reproduces a LANDED theorem,
  `copy_counit_up_to_dephase_left` (`Tr₂ ∘ Δ = dephase`), so a disagreement
  below is the claim's and not the model's.
* the naturality `Tr₂((f⊗g)ρ) = f(Tr₂ ρ)` HOLDS for a partner that is TP and
  NOT unital (`prepare |0⟩`: `Σ|0⟩⟨0|`-normalised), which is the copy's own
  profile;
* the naturality FAILS for a partner that is UNITAL and NOT TP, so TP — not
  unitality — is the load-bearing hypothesis;
* the copy itself is TP and NOT unital, MEASURED here as well as in
  `Cpm.copy_not_unital`.

Nothing here is a Lean theorem: it is the probe a later unit cites before it
spends the proof. Run by `scripts/cpm-check.sh` rule 7; exit 0 = every
assertion held.
"""
from fractions import Fraction as F
from itertools import product

B = [True, False]
B2 = list(product(B, B))


def mat(rows, cols, f):
    return {(r, c): f(r, c) for r in rows for c in cols}


def ident(t):
    return {(a, b): (F(1) if a == b else F(0)) for a in t for b in t}


def dag(A):
    return {(b, a): A[(a, b)] for (a, b) in A}


def mcomp(A, Bm):
    """`Cpm.Mat.mcomp`: row index of A, column index of Bm."""
    rows = sorted({a for a, _ in A}, key=str)
    mids = sorted({b for _, b in A}, key=str)
    cols = sorted({c for _, c in Bm}, key=str)
    return {(a, c): sum((A[(a, b)] * Bm[(b, c)] for b in mids), F(0))
            for a in rows for c in cols}


def kron(A, Bm):
    ra = sorted({a for a, _ in A}, key=str)
    ca = sorted({b for _, b in A}, key=str)
    rb = sorted({a for a, _ in Bm}, key=str)
    cb = sorted({b for _, b in Bm}, key=str)
    return {((a, c), (b, d)): A[(a, b)] * Bm[(c, d)]
            for a in ra for b in ca for c in rb for d in cb}


def chanApply(ks, K, alist, rho):
    acc = None
    for i in ks:
        t = mcomp(mcomp(K[i], rho), dag(K[i]))
        acc = t if acc is None else {k: acc[k] + t[k] for k in acc}
    return acc


def tpSum(ks, K):
    anyK = K[ks[0]]
    src = sorted({b for _, b in anyK}, key=str)
    tgt = sorted({a for a, _ in anyK}, key=str)
    return {(a, a2): sum((K[i][(b, a)] * K[i][(b, a2)]
                          for i in ks for b in tgt), F(0))
            for a in src for a2 in src}


def unitalSum(ks, K):
    acc = None
    for i in ks:
        t = mcomp(K[i], dag(K[i]))
        acc = t if acc is None else {k: acc[k] + t[k] for k in acc}
    return acc


def isTP(ks, K, src):
    return tpSum(ks, K) == ident(src)


def isUnital(ks, K, tgt):
    return unitalSum(ks, K) == ident(tgt)


# ---- the lane's objects ----------------------------------------------------

def copyOps(c, p, a):
    return F((1 if p[0] == c else 0) * (1 if p[1] == c else 0) * (1 if a == c else 0))


copy = {c: {(p, a): copyOps(c, p, a) for p in B2 for a in B} for c in B}


def traceOutOps(c, a, p):
    return F((1 if p[0] == a else 0) * (1 if p[1] == c else 0))


tOut = {c: {(a, p): traceOutOps(c, a, p) for a in B for p in B2} for c in B}


def dephaseOps(c, a, b):
    return F(1 if a == c and b == c else 0)


deph = {c: {(a, b): dephaseOps(c, a, b) for a in B for b in B} for c in B}

idK = {(): {(a, b): F(1 if a == b else 0) for a in B for b in B}}

# TP and NOT unital: discard-then-prepare |0><0|, Kraus indexed by the source
# (`Cpm.prepare_not_tp`/`prepare_unital` are the lane-side pair of this shape).
prep = {a: {(b, c): F((1 if b == True else 0) * (1 if a == c else 0))
            for b in B for c in B} for a in B}

# UNITAL and NOT TP: K0 keeps |0><0|, K1 keeps |1><0|.
gNu = {0: {(b, a): F(1 if b == True and a == True else 0) for b in B for a in B},
       1: {(b, a): F(1 if b == False and a == True else 0) for b in B for a in B}}


def states():
    # deterministic small states on the pair, so the probe does not need RNG
    for v in [(1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1),
              (1, 1, 0, 0), (0, 1, 1, 0), (1, 0, 1, 0), (0, 0, 1, 1),
              (1, -1, 0, 1)]:
        yield {(p, q): F(v[i] if p == q else 0) for i, p in enumerate(B2) for q in B2}
    # ONE OFF-DIAGONAL state: every state above is diagonal (`p == q`), so a
    # model bug confined to the coherences would pass the arm unseen. This is
    # `(|00> + |11>)(<00| + <11|)`, rank one and PSD, carrying both coherences.
    hi, lo = (True, True), (False, False)
    yield {(p, q): F(1 if p in (hi, lo) and q in (hi, lo) else 0)
           for p in B2 for q in B2}


def statesB():
    # deterministic small states on the single factor
    for a in [(1, 0), (0, 1), (1, 1), (1, -1), (2, 3)]:
        yield {(p, q): F(a[i] if p == q else 0) for i, p in enumerate(B) for q in B}


def naturality(ks_f, f, ks_g, g, rho):
    """The two sides of `Tr₂((f⊗g)ρ) = f(Tr₂ ρ)`."""
    pair = {(i, j): kron(f[i], g[j]) for i in ks_f for j in ks_g}
    lhs = chanApply(B, tOut, B2, chanApply(pair.keys(), pair, B2, rho))
    rhs = chanApply(ks_f, f, B, chanApply(B, tOut, B2, rho))
    return lhs, rhs


def main():
    # ---- CONTROL: the model reproduces a landed theorem -------------------
    # `copy_counit_up_to_dephase_left`: Tr₂ ∘ Δ = dephase, on every state.
    for rho in statesB():
        if chanApply(B, tOut, B2, chanApply(B, copy, B, rho)) != chanApply(B, deph, B, rho):
            raise SystemExit('FAIL control: Tr2 . copy != dephase')
    print('OK  control: the model reproduces copy_counit_up_to_dephase_left')

    # ---- the copy's own profile -------------------------------------------
    assert isTP(B, copy, B), 'the copy is not TP'
    assert not isUnital(B, copy, B2), 'the copy is unital'
    print('OK  the copy is TP and NOT unital (Cpm.copy_not_unital)')

    # ---- TP and NOT unital partner: the naturality HOLDS ------------------
    assert isTP(B, prep, B) and not isUnital(B, prep, B), \
        'the prepare partner is not TP-and-not-unital'
    for rho in states():
        lhs, rhs = naturality([()], idK, B, prep, rho)
        if lhs != rhs:
            raise SystemExit('FAIL: naturality broke for a TP-not-unital partner')
    print('OK  Tr2 . (f (x) g) = f . Tr2 HOLDS for a TP and NOT unital partner')

    # ---- UNITAL and NOT TP partner: the naturality FAILS ------------------
    assert isUnital([0, 1], gNu, B) and not isTP([0, 1], gNu, B), \
        'the gNu partner is not unital-and-not-TP'
    witness = {(p, q): F(1 if (p, q) == ((True, False), (True, False)) else 0)
               for p in B2 for q in B2}
    lhs, rhs = naturality([()], idK, [0, 1], gNu, witness)
    if lhs == rhs:
        raise SystemExit('FAIL: naturality held for a UNITAL and NOT TP partner')
    print('OK  Tr2 . (f (x) g) != f . Tr2 for a UNITAL and NOT TP partner')

    print('MARGINAL-NATURALITY PROBE: TP is the load-bearing hypothesis, not unitality')


if __name__ == '__main__':
    main()
