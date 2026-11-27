"""Falsify-first probe for cpm-lean STAGE 2 (PLAN.md §8, §6 stage-1 note).

An INDEPENDENT implementation (Python `Fraction`, no Lean) of the stage-2
definitions, used to FALSIFY the claims the Lean library makes — and, more
importantly, the claims it deliberately does NOT make.

Three jobs:

1. **The ℚ(i) Choi gap.** `kraus_choi_form` is stated ONE-WAY. The missing
   direction is refuted here: `J = [[3]]` (the 1×1 matrix with entry 3) has a
   non-negative quadratic form — `v†Jv = 3|z|² ≥ 0` — but is NOT `B†B`, because
   `3 = x² + y²` has no rational solution (3n² = a² + b² forces the prime 3 to
   an odd exponent in a sum of two squares). A stage-2 library that stated
   `choi_psd_iff_kraus` would be refuted by a 1×1 matrix.

2. **A wrong-TP refutation.** The TP condition is not decoration: the
   unnormalised Hadamard pair (`[[1,1],[1,-1]]`, the dictionary's `iso` clause
   at d=2) is CP but Σ K†K = 2·I, not I — so it is not a channel, and the
   probe asserts the LEAN side would be wrong to accept it. The same holds for
   the delicate clause: `trace_out†` = `prepare(I)` has TP sum `d·I`, so it is
   unital and NOT trace-preserving (d = 2 here — the arithmetic is `1+1 ≠ 1`).

3. **Positive controls at d = 2**: swap and trace_out ARE TP, composition
   preserves TP (`tp_comp`), and the Choi matrix of a TP channel has
   partial-trace-over-the-output equal to `conj(ΣK†K)` (`partial_trace`).

Run by `scripts/cpm-check.sh` rule 7. Exit code 0 = every wrong variant really
disagrees with the right one.
"""
from fractions import Fraction as F

# ---- scalars: ℂ over ℚ, exactly as Cpm/C.lean -----------------------------

C0, C1 = (F(0), F(0)), (F(1), F(0))

def cadd(z, w): return (z[0] + w[0], z[1] + w[1])
def cmul(z, w): return (z[0]*w[0] - z[1]*w[1], z[0]*w[1] + z[1]*w[0])
def cconj(z): return (z[0], -z[1])
def cneg(z): return (-z[0], -z[1])
def sumL(zs):
    acc = C0
    for z in zs:
        acc = cadd(acc, z)
    return acc

def mat(rows, cols, f): return {(a, b): f(a, b) for a in rows for b in cols}
def dagger(A): return {(b, a): cconj(v) for (a, b), v in A.items()}
def mcomp(mid, A, B):
    rows = sorted({a for (a, _) in A})
    cols = sorted({b for (_, b) in B})
    return {(a, c): sumL([cmul(A[(a, m)], B[(m, c)]) for m in mid])
            for a in rows for c in cols}
def matid(idx): return {(a, b): C1 if a == b else C0 for a in idx for b in idx}

# ---- the stage-2 definitions ---------------------------------------------

def tp_sum(mid, ops):
    """Σᵢ Kᵢ†Kᵢ, as a matrix on the source index (the ops' columns)."""
    K0 = next(iter(ops.values()))
    src = sorted({k[1] for k in K0})
    acc = {p: C0 for p in [(a, b) for a in src for b in src]}
    for K in ops.values():
        prod = mcomp(mid, dagger(K), K)
        for p in prod:
            acc[p] = cadd(acc[p], prod[p])
    return acc

def is_tp(mid, ops, src):
    return tp_sum(mid, ops) == matid(src)

def choi(ops):
    """The Choi matrix on the PRODUCT index beta x alpha (output x source):
    J[(b,a),(b',a')] = Σᵢ Kᵢ[b,a]·conj(Kᵢ[b',a'])."""
    K0 = next(iter(ops.values()))
    rows = sorted({k[0] for k in K0})
    cols = sorted({k[1] for k in K0})
    idx = [(b, a) for b in rows for a in cols]
    return {(p, q): sumL([cmul(K[p], cconj(K[q])) for K in ops.values()])
            for p in idx for q in idx}

def quadratic_form(J, rows, v):
    """v† J v."""
    return sumL([cmul(cconj(v[p]), sumL([cmul(J[(p, q)], v[q]) for q in rows]))
                 for p in rows])

def is_sum_of_squares(J, rows, shapes):
    """∃ B, J = B†B — brute-forced over the given candidate witness shapes
    (a finite search; a `None` answer means only 'no small witness found')."""
    import itertools
    for B in shapes:
        if mcomp(rows, dagger(B), B) == J:
            return B
    return None

fails = []
def check(name, cond):
    print(("PASS  " if cond else "FAIL  ") + name)
    if not cond:
        fails.append(name)

# ---- (1) the ℚ(i) gap: J = [[3]] ------------------------------------------

I2 = [0, 1]
J3 = {(0, 0): (F(3), F(0))}          # the 1×1 Choi-shaped matrix [[3]]
rows1 = [0]
zs = [(F(0), F(0)), (F(1), F(1)), (F(-2), F(3)), (F(5), F(-1))]
qfs = [quadratic_form(J3, rows1, {0: z}) for z in zs]
check("J=[[3]]: v†Jv = 3|z|^2 is a NON-NEGATIVE REAL on every witness",
      all(q[1] == 0 and q[0] >= 0 for q in qfs))
check("J=[[3]]: the quadratic form is not identically zero (the test has content)",
      any(q[0] > 0 for q in qfs))

def has_odd_valuation_3(n):
    """3-adic valuation of n is odd."""
    n = abs(n)
    if n == 0:
        return False
    v = 0
    while n % 3 == 0:
        n //= 3
        v += 1
    return v % 2 == 1

# 3 = x² + y² would need 3n² = a² + b² with gcd(a,b,n)=1; the 3-valuation of
# the left side is odd, of a sum of two squares it must be even.
bad = []
for n in range(1, 60):
    for a in range(0, 400):
        b2 = 3*n*n - a*a
        if b2 < 0:
            break
        b = int(round(b2 ** 0.5))
        for bb in (b - 1, b, b + 1):
            if bb >= 0 and a*a + bb*bb == 3*n*n:
                bad.append((a, bb, n))
check("3 is NOT a sum of two rational squares (no a²+b² = 3n² for n < 60)",
      bad == [])
check("the valuation obstruction is the real reason (3 has ODD 3-valuation)",
      has_odd_valuation_3(3) and not has_odd_valuation_3(9) and not has_odd_valuation_3(1))
check("so J=[[3]] has NO 1x1 witness B with B†B = J (the Choi⟺Kraus converse is false)",
      is_sum_of_squares(J3, rows1,
                        [{(0, 0): (F(x), F(y))} for x in range(-4, 5) for y in range(-4, 5)]) is None)

# ---- (2) tiny {0,1} channels over the two-element basis -------------------

B2 = [0, 1]
SWAP = mat(B2, B2, lambda i, j: C0 if i == j else C1)          # [[0,1],[1,0]]
HAD = mat(B2, B2, lambda i, j: C1 if i == 0 else (C1 if j == 0 else cneg(C1)))
DIAG = mat(B2, B2, lambda i, j: (C1 if i == j == 0 else (C1 if i == j == 1 else C0)))

check("swap IS TP (a permutation unitary: the dictionary's `swap` clause)",
      is_tp(B2, {(): SWAP}, B2))
check("the identity IS TP", is_tp(B2, {(): matid(B2)}, B2))
check("the diagonal measure channel {diag(1,0), diag(0,1)} IS TP",
      is_tp(B2, {0: mat(B2, B2, lambda i, j: C1 if i == j == 0 else C0),
                 1: mat(B2, B2, lambda i, j: C1 if i == j == 1 else C0)}, B2))
# wrong-TP refutations
check("the UNNORMALISED Hadamard is NOT TP (ΣK†K = 2·I) — a wrong-TP channel",
      not is_tp(B2, {(): HAD}, B2))
check("the diagonal measure channel with the second op DUPLICATED is NOT TP",
      not is_tp(B2, {0: mat(B2, B2, lambda i, j: C1 if i == j == 0 else C0),
                     1: mat(B2, B2, lambda i, j: C1 if i == j == 0 else C0)}, B2))

# trace_out at d=2 and its adjoint prepare(I); the ops are Mat alpha (alpha x gamma),
# i.e. rows = the source factor, columns = the product index.
PAIRS = [(a, c) for a in B2 for c in B2]
TRACE_OUT = {c: {(a, q): (C1 if q == (a, c) else C0) for a in B2 for q in PAIRS}
             for c in B2}
check("trace_out IS TP (Σ_c K_c†K_c = I on the source)",
      is_tp(B2, TRACE_OUT, PAIRS))
PREPARE = {c: dagger(K) for c, K in TRACE_OUT.items()}
check("trace_out† = prepare(I) is NOT TP: its TP sum is d·I with d = 2",
      not is_tp(PAIRS, PREPARE, B2))
check("... and it is that for the stated reason: 1+1 ≠ 1 in ℚ",
      cadd(C1, C1) != C1)

# ---- (3) composition and the partial trace ------------------------------

for name, ops in [("swap", {(): SWAP}), ("diag", {0: mat(B2, B2, lambda i, j: C1 if i == j == 0 else C0),
                                                1: mat(B2, B2, lambda i, j: C1 if i == j == 1 else C0)})]:
    for name2, ops2 in [("swap", {(): SWAP}), ("id", {(): matid(B2)})]:
        comp = {(i, j): mcomp(B2, ops2[j], ops[i]) for i in ops for j in ops2}
        check(f"composition of TP channels is TP ({name} then {name2})",
              is_tp(B2, comp, B2))

def ptrace1(J):
    """Trace out the FIRST component of the pair index (the output factor)."""
    out = sorted({k[0][0] for k in J})
    src = sorted({k[0][1] for k in J})
    return {(a, b): sumL([J[((c, a), (c, b))] for c in out]) for a in src for b in src}

J_swap = choi({(): SWAP})
s = tp_sum(B2, {(): SWAP})
check("partial_trace: the output-trace of the Choi matrix is conj(ΣK†K)",
      ptrace1(J_swap) == {p: cconj(v) for p, v in s.items()})
check("... and for a TP channel that is the identity on the source",
      ptrace1(J_swap) == matid(B2))

print()
print("FALSIFY RESULT:", "ALL WRONG VARIANTS REFUTED" if not fails else f"{len(fails)} FAILURES: {fails}")
raise SystemExit(0 if not fails else 1)
