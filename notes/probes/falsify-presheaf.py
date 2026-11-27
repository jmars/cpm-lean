"""Falsify-first probe for cpm-lean STAGE 3 (PLAN.md §8, the w287 nice-to-have).

An INDEPENDENT implementation (Python `Fraction`, no Lean) of the stage-3
definitions: ℂ as pairs of rationals, matrices over the two-element basis
`[0, 1]`, a channel as a Kraus list, the presheaf restriction family
`res n m = tick if n != m else id`, natural transformations, the shift `▷` and
the dagger.

Its job is to FALSIFY, not to confirm. Every `*_bad` / `assert not` below is a
deliberately wrong variant or a trap this stage could have walked into, and the
probe exits non-zero unless each one really disagrees on concrete data:

  F1  the tick-or-id restriction family is functorial for an IDEMPOTENT tick
      (the dephasing/readout channel), and NOT functorial for a
      non-idempotent one (the swap) — the trap: "the Hadamard tick at every
      step" is not a presheaf unless the tick is idempotent.
  F2  a candidate natural transformation must commute with the tick: the
      constant dephasing family is natural, the constant ROTATION family is
      not (a non-commuting tick is refused for naturality); the swap family
      IS natural, so the refusal is not vacuous.
  F3  the wall-2 commutation `(▷Φ)† = ▷(Φ†)` holds pointwise, 8/8 levels.
  F4  the discard tower is TP at every level (8/8) and its daggered family is
      NOT TP at ANY level: the forward guardedness square for the daggered
      family is therefore not a square of CHANNELS (the measured
      contravariance, ledger #1088/#1226) — while the TRANSPOSED square does
      hold.
  F5  the ℚ(i) gap that decides the tick: the normalised Hadamard needs
      `1/sqrt 2`, which is not a pair of rationals (so the probe's Hadamard
      tick has no ℚ(i) representative — the divergence PLAN.md §6 records).

Why Python: core `Rat`'s operations are `@[irreducible]`, so the kernel cannot
evaluate a concrete rational (MEASURED in stage 1), and the Lean half of this
falsifier therefore stays on 0/±1 entries (`falsify-shift.lean`). Run by
`scripts/cpm-check.sh` rule 7.
"""
from fractions import Fraction as F

# ---------------------------------------------------------------- scalars ℂ

def cadd(z, w): return (z[0] + w[0], z[1] + w[1])
def cmul(z, w): return (z[0]*w[0] - z[1]*w[1], z[0]*w[1] + z[1]*w[0])
def cneg(z): return (-z[0], -z[1])
def conj(z): return (z[0], -z[1])
CZERO, CONE = (F(0), F(0)), (F(1), F(0))

def mat(rows, cols, f): return {(a, b): f(a, b) for a in rows for b in cols}
def rows_of(M): return sorted({a for (a, _) in M})
def cols_of(M): return sorted({b for (_, b) in M})
def sumL(zs):
    acc = CZERO
    for z in zs: acc = cadd(acc, z)
    return acc
def dagger(A): return {(b, a): conj(v) for (a, b), v in A.items()}
def mcomp(mid, A, B):
    return {(a, c): sumL([cmul(A[(a, m)], B[(m, c)]) for m in mid])
            for a in rows_of(A) for c in cols_of(B)}
def matId(idx): return {(a, b): CONE if a == b else CZERO for a in idx for b in idx}
def trace(enum, A): return sumL([A[(a, a)] for a in enum])

# ---------------------------------------------------------------- channels

B2 = [0, 1]                             # the two-element basis, as in the Lean lane
B4 = [(a, c) for a in B2 for c in B2]   # the product basis of the tensor square

def apply(ops, rho):
    """ρ ↦ Σ K ρ K† — the channel's action. Both products contract the SOURCE
    basis (`K·ρ` over the columns of `K`, then `(Kρ)·K†` over the same)."""
    S = cols_of(rho)
    T = rows_of(ops[0])
    acc = {(a, b): CZERO for a in T for b in T}
    for K in ops:
        D = mcomp(S, mcomp(S, K, rho), dagger(K))
        for p in acc: acc[p] = cadd(acc[p], D[p])
    return acc

def tp_sum(ops):
    """Σ K†K — the TP matrix of a Kraus list, on the SOURCE basis."""
    S = cols_of(ops[0])
    T = rows_of(ops[0])
    acc = {(a, b): CZERO for a in S for b in S}
    for K in ops:
        D = mcomp(T, dagger(K), K)
        for p in acc: acc[p] = cadd(acc[p], D[p])
    return acc

def is_tp(ops):
    I = matId(cols_of(ops[0]))
    T = tp_sum(ops)
    return all(T[p] == I[p] for p in I)

def is_unital(ops):
    """Σ K K† = I on the TARGET."""
    return is_tp([dagger(K) for K in ops])

# the dictionary's clauses at d = 2 (channel-sim's table, read-only)
def swap_ops():
    """`swap`: a permutation unitary — TP, unital, self-inverse."""
    return [mat(B2, B2, lambda i, j: CZERO if i == j else CONE)]

def dephase_ops():
    """`readout`: |c><c| — TP, unital, IDEMPOTENT, self-adjoint."""
    return [mat(B2, B2, lambda a, a2, c=c: CONE if (a == c and a2 == c) else CZERO)
            for c in B2]

def discard_ops():
    """`trace_out` at d = 2: K_c[a, (a',c')] = δ_{aa'}δ_{cc'} — TP, NOT unital."""
    return [mat(B2, B4, lambda a, p, c=c: CONE if (p[0] == a and p[1] == c) else CZERO)
            for c in B2]

def rot_ops():
    """The rational rotation [[3/5,4/5],[-4/5,3/5]]: a UNITARY over ℚ (det = 1),
    a ℚ(i)-representable stand-in for the probe's Hadamard tick."""
    R = mat(B2, B2, lambda i, j: (F(3, 5), F(0)) if (i, j) == (0, 0) else
                                 (F(4, 5), F(0)) if (i, j) == (0, 1) else
                                 (F(-4, 5), F(0)) if (i, j) == (1, 0) else (F(3, 5), F(0)))
    return [R]

# the concrete tower's index family: res n m = tick if n != m else id
def restriction_family(tick):
    return lambda n, m: tick() if n != m else [matId(B2)]

RHO = mat(B2, B2, lambda a, b: (F(a + 1), F(b + 2)))   # a generic 2x2 matrix

def functorial(tick, nmax):
    """The presheaf law res(n,k) = res(n,m) ∘ res(m,k) for all n <= m <= k."""
    res = restriction_family(tick)
    for n in range(nmax):
        for m in range(n, nmax):
            for k in range(m, nmax):
                lhs = apply(res(n, k), RHO)
                rhs = apply(res(n, m), apply(res(m, k), RHO))
                if any(lhs[p] != rhs[p] for p in lhs):
                    return False, (n, m, k)
    return True, None

def natural(fam, tick, nmax):
    """Φ_n ∘ res(n,m) = res(n,m) ∘ Φ_m — the naturality square."""
    res = restriction_family(tick)
    for n in range(nmax):
        for m in range(n, nmax):
            lhs = apply(fam, apply(res(n, m), RHO))
            rhs = apply(res(n, m), apply(fam, RHO))
            if any(lhs[p] != rhs[p] for p in lhs):
                return False, (n, m)
    return True, None

# ---------------------------------------------------------------- the checks

FAILS = []
def check(name, cond, detail=""):
    if cond:
        print(f"  PASS {name} {detail}")
    else:
        print(f"  FAIL {name} {detail}")
        FAILS.append(name)

print("F1 — the tick-or-id restriction family IS functorial iff the tick is idempotent")
ok, w = functorial(dephase_ops, 5)
check("dephasing tick: presheaf law holds for all n<=m<=k in 0..4", ok, w or "")
ok_bad, w_bad = functorial(swap_ops, 5)
check("swap tick (non-idempotent): presheaf law REFUTED", not ok_bad,
      f"first failure at (n,m,k)={w_bad}")
S = swap_ops()
check("swap^2 = id, so res(0,2) = swap but res(0,1) ∘ res(1,2) = id",
      all(mcomp(B2, S[0], S[0])[p] == matId(B2)[p] for p in matId(B2)))
D = dephase_ops()
check("the dephasing tick is idempotent (Φ∘Φ = Φ on the generic matrix)",
      all(apply(D, apply(D, RHO))[p] == apply(D, RHO)[p] for p in RHO))

print("F2 — naturality refuses a non-commuting tick")
ok, w = natural(dephase_ops(), dephase_ops, 5)
check("constant dephasing family is natural against the dephasing tick", ok, w or "")
ok_bad, w_bad = natural(rot_ops(), dephase_ops, 5)
check("constant ROTATION family REFUTED against the dephasing tick", not ok_bad,
      f"first failure at (n,m)={w_bad}")
check("the rotation and the tick really do not commute (the refusal is not vacuous)",
      any(apply(rot_ops(), apply([d], RHO))[p] != apply([d], apply(rot_ops(), RHO))[p]
          for d in D for p in RHO))
check("the SWAP family IS natural (a control: not every family is refused)",
      natural(swap_ops(), dephase_ops, 5)[0])

print("F3 — the wall-2 commutation (▷Φ)† = ▷(Φ†), pointwise")
fam = [discard_ops() for _ in range(10)]                  # one level per tick
fam_dag = [[dagger(K) for K in level] for level in fam]   # Φ†, built separately
shift = lambda F: F[1:]                                   # (▷F) n = F (n+1)
hits = 0
for n in range(8):
    lhs = apply(shift(fam_dag)[n], RHO)                   # ▷(Φ†) at n
    rhs = apply([dagger(K) for K in shift(fam)[n]], RHO)  # (▷Φ)† at n
    if all(lhs[p] == rhs[p] for p in lhs): hits += 1
check("pointwise commutation at 8 levels", hits == 8, f"{hits}/8")

print("F4 — the discard tower: TP at every level, NO TP daggered level")
tps = sum(1 for n in range(8) if is_tp(fam[n]))
check("every level is TP (8/8)", tps == 8, f"{tps}/8")
tpd = sum(1 for n in range(8) if is_tp([dagger(K) for K in fam[n]]))
check("NO daggered level is TP (0/8)", tpd == 0, f"{tpd}/8")
T = tp_sum([dagger(K) for K in fam[0]])
check("daggered TP sum entry (0,0) = 1+1 != 1", T[(0, 0)] == (F(2), F(0)), str(T[(0, 0)]))
check("the discard tower is NOT unital (so the dagger exchange bites)",
      not is_unital(fam[0]))
P = [[dagger(K) for K in fam[n]] for n in range(3)]       # Ψ = Φ†
ok_t = True
for n in range(2):
    lhs = apply([matId(B4)], apply(P[n + 1], RHO))        # Ψ_{n+1} then T_A†
    rhs = apply(P[n], apply([matId(B2)], RHO))            # T_B† then Ψ_n
    if any(lhs[p] != rhs[p] for p in lhs): ok_t = False
check("the TRANSPOSED square holds for the daggered family", ok_t)
check("so the FORWARD square for the daggered family is not a square of channels",
      not is_tp(P[0]))

print("F5 — the ℚ(i) gap that decides the tick")
check("1/sqrt(2) is not a pair of rationals (the normalised Hadamard is outside ℚ(i))",
      not any(F(p, q) ** 2 == F(1, 2) for q in range(1, 200) for p in range(0, 200)))
H = mat(B2, B2, lambda i, j: CONE if i == 0 else (CONE if j == 0 else cneg(CONE)))
check("the unnormalised Hadamard is not a channel: H†H = 2I != I", not is_tp([H]))

print()
if FAILS:
    print(f"FALSIFIER RED: {len(FAILS)} check(s) failed: {FAILS}")
    raise SystemExit(1)
print("FALSIFIER GREEN: 5 families, every wrong variant refused, every positive control holds")
