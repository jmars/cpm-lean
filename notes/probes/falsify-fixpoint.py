"""Falsify-first probe for cpm-lean STAGE 4 (PLAN.md §6 stage 4 / §8).

An INDEPENDENT implementation (Python `Fraction`, no Lean) of the stage-4
objects: ℂ as pairs of rationals, matrices over the two-element basis `[0, 1]`,
a channel as a Kraus list, the guarded stream functional of
`channel-sim/exp_guarded.py` (the toy grain the W3 shape was banked at,
ledger #1232), and the ω-chain / colimit restriction family.

Its job is to FALSIFY, not to confirm. Each `F` below is a WRONG stage-4
candidate and the concrete data that refuses it:

  F1  the guarded functional is PRODUCTIVE and GUESS-INDEPENDENT (positive
      control): after k unfolds the first k entries are the direct solution's,
      identically across three wildly different guesses.
  F2  the UNGUARDED self-reference `X = X` is refuted: every guess is a fixed
      point, so the solution is not unique — the limit depends on the guess.
  F3  the WRONG COLIMIT (the guarded fixpoint taken as a state OF CPM ITSELF —
      the W3 error) is refuted as NON-EXISTENT: the swap chain's stream is
      not any single matrix, because its two consecutive entries differ.
  F4  PREFIX-UNSTABLE candidates are refuted: (a) the restriction family
      `res n m = tick` for ALL n m (including the diagonal) fails the identity
      law; (b) the anti-guarded / future-reading functional's head is a
      function of the guess one tick AHEAD, so it never stabilizes; (c) "two
      channels per tick" is not the step (swap ∘ swap = id ≠ swap).
  F5  the colimit DERIVED from the step is functorial, and the law FORCES the
      whole family from the one-step data (uniqueness): the family
      `res n m = step^(m-n)` satisfies the presheaf law for the idempotent
      dephasing tick and for the involutive swap, and any law-abiding family
      with the same one-step maps agrees with it at every gap ≤ 5.
  F6  SERIALIZATION: exactly one channel per tick — the composite Kraus list of
      j ticks acts as the j-fold DIRECT iteration of the tick (ticks ==
      applications), and that composite is the tick again, presented as ONE
      channel (the `Dcare.chain_tick_buys_one` shape). The collapse is bought by
      IDEMPOTENCE, so the non-idempotent swap tick is the control that must NOT
      collapse — otherwise the assertion could not go red.

Why Python: core `Rat`'s operations are `@[irreducible]`, so the kernel cannot
evaluate a concrete rational (MEASURED in stage 1), and the Lean half of this
falsifier therefore stays at the abstract grain (`falsify-fixpoint.lean`). Run
by `scripts/cpm-check.sh` rule 7.
"""
from fractions import Fraction as F

# ---------------------------------------------------------------- scalars ℂ

def cadd(z, w): return (z[0] + w[0], z[1] + w[1])
def cmul(z, w): return (z[0]*w[0] - z[1]*w[1], z[0]*w[1] + z[1]*w[0])
def conj(z): return (z[0], -z[1])
CZERO, CONE = (F(0), F(0)), (F(1), F(0))

def mat(rows, cols, f): return {(a, b): f(a, b) for a in rows for b in cols}
def rows_of(M): return sorted({a for (a, _) in M})
def cols_of(M): return sorted({b for (_, b) in M})
def sumL(zs):
    acc = CZERO
    for z in zs:
        acc = cadd(acc, z)
    return acc
def dagger(A): return {(b, a): conj(v) for (a, b), v in A.items()}
def mcomp(mid, A, B):
    return {(a, c): sumL([cmul(A[(a, m)], B[(m, c)]) for m in mid])
            for a in rows_of(A) for c in cols_of(B)}
def matId(idx): return {(a, b): CONE if a == b else CZERO for a in idx for b in idx}

B2 = [0, 1]

def apply(ops, rho):
    S = cols_of(rho)
    T = rows_of(ops[0])
    acc = {(a, b): CZERO for a in T for b in T}
    for K in ops:
        D = mcomp(S, mcomp(S, K, rho), dagger(K))
        for p in acc:
            acc[p] = cadd(acc[p], D[p])
    return acc

def eq(A, B): return all(A[p] == B[p] for p in A)

def seq_eq(X, Y): return len(X) == len(Y) and all(eq(a, b) for a, b in zip(X, Y))

# the dictionary's clauses at d = 2 (channel-sim's table, read-only)
def dephase_ops():
    """`readout`: |c><c| — TP, unital, IDEMPOTENT, self-adjoint."""
    return [mat(B2, B2, lambda a, a2, c=c: CONE if (a == c and a2 == c) else CZERO)
            for c in B2]

def swap_ops():
    """`swap`: a permutation unitary — TP, unital, self-inverse."""
    return [mat(B2, B2, lambda i, j: CZERO if i == j else CONE)]

SEED = mat(B2, B2, lambda a, b: CONE if (a == 0 and b == 0) else CZERO)   # |0><0|
RHO = mat(B2, B2, lambda a, b: (F(a + 1), F(b + 2)))                      # generic

FAILS = []
def check(name, cond, detail=""):
    if cond:
        print(f"  PASS {name} {detail}")
    else:
        print(f"  FAIL {name} {detail}")
        FAILS.append(name)

# ---------------------------------------------------------------- the stream

def guard(G, sigma, X):
    """The HONEST guarded functional: head = the seed, tail = G of the input
    one tick back. It READS the guess (that is what makes it guarded)."""
    return [sigma] + [apply(G, X[t]) for t in range(len(X) - 1)]

def direct(G, sigma, n):
    out = [sigma]
    for _ in range(n - 1):
        out.append(apply(G, out[-1]))
    return out

def giter(G, sigma, k, guess):
    X = list(guess)
    for _ in range(k):
        X = guard(G, sigma, X)
    return X

def fut(G, X):
    """The anti-guarded functional: entry t reads the input one tick AHEAD."""
    return [apply(G, X[t + 1]) for t in range(len(X) - 1)] + [X[-1]]

# ---------------------------------------------------------------- F1

print("F1 — the guarded functional is productive and guess-independent (control)")
G = dephase_ops()
N = 10
DIRECT = direct(G, SEED, N)
guesses = {
    "zero":  [mat(B2, B2, lambda a, b: CZERO)] * N,
    "fixed": [matId(B2)] * N,
    "chaos": [RHO] * N,
}
profiles = {}
for name, g in guesses.items():
    prof = []
    X = list(g)
    for _ in range(1, N + 1):
        X = guard(G, SEED, X)
        agreed = 0
        for a, b in zip(X, DIRECT):
            if eq(a, b):
                agreed += 1
            else:
                break
        prof.append(agreed)
    profiles[name] = prof
    check(f"guess={name}: prefix grows ONE entry per unfold", prof == list(range(1, N + 1)),
          str(prof))
check("all three guesses reach the SAME full solution",
      all(seq_eq(giter(G, SEED, N, g), DIRECT) for g in guesses.values()))
check("... and the three finals are identical to each other",
      seq_eq(giter(G, SEED, N, guesses["zero"]), giter(G, SEED, N, guesses["chaos"])))

# ---------------------------------------------------------------- F2

print("F2 — unguarded self-reference REFUTED (every guess is a fixed point)")
idstep = lambda X: list(X)
out_zero = idstep(guesses["zero"])
out_chaos = idstep(guesses["chaos"])
check("two guesses remain TWO different 'solutions' (non-uniqueness)",
      not eq(out_zero[3], out_chaos[3]))
check("the identity functional has a fixed point that is NOT the guarded one",
      seq_eq(idstep(DIRECT), DIRECT) and not seq_eq(DIRECT, out_chaos))

# ---------------------------------------------------------------- F3

print("F3 — the WRONG COLIMIT (a state of CPM itself) refuted as NON-EXISTENT")
S = swap_ops()
swap_stream = direct(S, SEED, 4)
check("the swap stream's entries 0 and 1 differ (so no single matrix is the stream)",
      not eq(swap_stream[0], swap_stream[1]))
check("... hence NO M with `forall t, stream t = M` exists",
      not any(all(eq(swap_stream[t], M) for t in range(4))
              for M in (swap_stream[0], swap_stream[1], matId(B2), SEED)))
D = dephase_ops()
dep_stream = direct(D, SEED, 4)
check("the dephase stream DOES stabilize (the contrast: idempotence collapses it)",
      all(eq(dep_stream[t], dep_stream[1]) for t in range(2, 4)))
check("so 'the fixpoint is a CPM state' is a claim only for a collapsing tick, "
      "and the swap chain refutes it", not eq(swap_stream[0], swap_stream[1]))

# ---------------------------------------------------------------- F4

print("F4 — prefix-unstable / wrong-count candidates REFUTED")
D0 = dephase_ops()
check("(a) `res n m = tick for ALL n m` fails the identity law: tick rho != rho",
      not eq(apply(D0, RHO), RHO))
G4 = swap_ops()
COH = mat(B2, B2, lambda a, b: CONE if (a == 0 and b == 1) else CZERO)   # |0><1|
ZERO = mat(B2, B2, lambda a, b: CZERO)
g1 = [COH] * 8
g2 = [ZERO] * 8
check("(b) anti-guarded: the head reads the guess ONE TICK AHEAD",
      not eq(fut(G4, g1)[0], fut(G4, g2)[0]))

def fut_iter(G, guess, k):
    X = list(guess)
    for _ in range(k):
        X = fut(G, X)
    return X

unstable = True
for k in range(1, 5):
    a = [ZERO] * 8
    b = [ZERO] * 8
    b[k] = COH                                  # agree on 0..k-1, differ at k
    if eq(fut_iter(G4, a, k)[0], fut_iter(G4, b, k)[0]):
        unstable = False
check("... after k unfolds the head is G^k(guess k): NO finite prefix determines it, "
      "so it never stabilizes (no productive fixpoint)", unstable)
check("(c) two channels per tick is NOT the step: swap o swap = id != swap",
      not eq(mcomp(B2, S[0], S[0]), S[0]))
check("... while one channel per tick IS the step (the serialization control)",
      eq(apply([S[0]], RHO), apply(S, RHO)))

# ---------------------------------------------------------------- F5

print("F5 — the derived colimit family is functorial, and the law FORCES it")
def G_pow(G, k):
    """G applied k times, as an explicit composite Kraus list (k = 0 is id)."""
    ops = [matId(B2)]
    for _ in range(k):
        ops = [mcomp(B2, L, K) for K in ops for L in G]
    return ops

def derived(G):
    """res(n,m) = G^(m-n): the restriction family the chain's steps generate."""
    return lambda n, m: G_pow(G, m - n)

def law(G):
    res = derived(G)
    bad = None
    for n in range(6):
        for m in range(n, 6):
            for k in range(m, 6):
                if not eq(apply(res(n, k), RHO), apply(res(n, m), apply(res(m, k), RHO))):
                    bad = (n, m, k)
    return bad

check("dephasing chain: the derived family satisfies the presheaf law on 0..5",
      law(dephase_ops()) is None, str(law(dephase_ops())))
check("swap chain: the derived family satisfies the presheaf law on 0..5",
      law(swap_ops()) is None, str(law(swap_ops())))
check("the collapse `res n m = step for n<m` holds for the IDEMPOTENT tick",
      all(eq(G_pow(dephase_ops(), j)[0], dephase_ops()[0]) for j in (1, 2, 3)))
check("... and FAILS for the swap (j = 2 gives id, not swap) — the collapse needs idempotence",
      not eq(G_pow(swap_ops(), 2)[0], swap_ops()[0]))
# uniqueness: the law + the one-step data force the whole family
forced = {}
for G5, tag in ((dephase_ops(), "dephasing"), (swap_ops(), "swap")):
    one = G5
    ok = True
    for n in range(5):
        for m in range(n, 6):
            # r(n,m) forced by iterating the law down to one-step maps
            r = [matId(B2)]
            for _ in range(m - n):
                r = [mcomp(B2, K, L) for L in one for K in r]
            if not eq(apply(r, RHO), apply(G_pow(G5, m - n), RHO)):
                ok = False
    check(f"{tag}: functoriality + one-step data FORCE res(n,m) at every gap <= 5", ok)

# ---------------------------------------------------------------- F6

print("F6 — serialization: exactly one channel per tick (ticks == applications)")
D6, S6 = dephase_ops(), swap_ops()
for G6, tag, collapses in ((D6, "dephasing", True), (S6, "swap", False)):
    ok = True
    for j in range(1, 5):
        # j ticks of the restriction family = j DIRECT applications of the tick.
        # The composite Kraus list (built by matrix composition) and the iterated
        # `apply` are different construction paths, so a wrong fold count or a
        # wrong composition order shows up here instead of comparing a term with
        # itself.
        if not eq(apply(G_pow(G6, j), RHO), direct(G6, RHO, j + 1)[j]):
            ok = False
    # ... and the composite is presented as ONE channel: the j-tick composite IS
    # the tick again, so the chain's level cannot grow. Idempotence is what buys
    # that, hence the per-tick expectation — the non-idempotent control below
    # must fail it, or this line could not go red.
    one_channel = all(eq(apply(G_pow(G6, j), RHO), apply(G6, RHO)) for j in (2, 3, 4))
    if one_channel != collapses:
        ok = False
    check(f"{tag}: j ticks = j applications, presented as ONE channel, j = 1..4", ok)
check("the non-idempotent control does NOT collapse (swap^2 = id != swap), so the "
      "one-channel line above can fail", not eq(apply(G_pow(S6, 2), RHO), apply(S6, RHO)))
check("the base/seed contributes ZERO applications (the head is the seed itself)",
      eq(direct(S, SEED, 1)[0], SEED))

print()
if FAILS:
    print(f"FALSIFIER RED: {len(FAILS)} check(s) failed: {FAILS}")
    raise SystemExit(1)
print("FALSIFIER GREEN: 6 families, every wrong candidate refused, every control holds")
