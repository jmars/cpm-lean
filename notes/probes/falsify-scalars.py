"""Falsify-first probe for the cpm-lean stage-1 skeleton (PLAN.md §8).

An INDEPENDENT implementation (Python `Fraction`, no Lean) of exactly the
definitions in Cpm/C.lean, Cpm/Mat.lean and Cpm/Dagger.lean: scalars as pairs
of rationals, `Mat α β = α → β → C`, sums over an explicit enumeration list,
`kron` on the product index type.

Its job is to FALSIFY, not to confirm: every `*_bad` variant below is a
deliberately wrong sign or orientation, and the probe exits non-zero unless
every wrong variant really disagrees with the right one on concrete data.

It exists because the Lean side cannot do this: core `Rat`'s operations are
`@[irreducible]`, so the kernel cannot evaluate a concrete rational, and
`List.finRange` reduces through `List.ofFn` (MEASURED). The Lean half of the
same falsifier is `falsify-orientation.lean`, which stays on 0/1/-1 entries.
Run by `scripts/cpm-check.sh` rule 7.
"""
from fractions import Fraction as F

def cadd(z, w): return (z[0] + w[0], z[1] + w[1])
def cmul(z, w): return (z[0]*w[0] - z[1]*w[1], z[0]*w[1] + z[1]*w[0])
def cneg(z): return (-z[0], -z[1])
def conj(z): return (z[0], -z[1])
def conj_bad(z): return (-z[0], z[1])        # the sign error: flips re, not im
CZERO, CONE = (F(0), F(0)), (F(1), F(0))

def mat(rows, cols, f): return {(a, b): f(a, b) for a in rows for b in cols}
def sumL(zs):
    acc = CZERO
    for z in zs: acc = cadd(acc, z)
    return acc
def dagger(A): return {(b, a): conj(v) for (a, b), v in A.items()}
def mcomp(mid, A, B):
    idx = sorted({a for (a, _) in A})
    out = sorted({b for (_, b) in B})
    return {(a, c): sumL([cmul(A[(a, m)], B[(m, c)]) for m in mid]) for a in idx for c in out}
def matId(idx): return {(a, b): CONE if a == b else CZERO for a in idx for b in idx}
def trace(enum, A): return sumL([A[(a, a)] for a in enum])
def kron(A, B):
    return {((a, c), (b, d)): cmul(v, w) for (a, b), v in A.items() for (c, d), w in B.items()}
def kronElems(xs, ys): return [(x, y) for x in xs for y in ys]

fails = []
def check(name, cond):
    print(("PASS  " if cond else "FAIL  ") + name)
    if not cond: fails.append(name)

# ---- (1) the scalar field -------------------------------------------------
z, w = (F(1), F(2)), (F(3), F(4))
check("conj(conj z) = z", conj(conj(z)) == z)
check("conj(z*w) = conj z * conj w", conj(cmul(z, w)) == cmul(conj(z), conj(w)))
check("conj_bad is NOT multiplicative (a sign error would be caught)",
      conj_bad(cmul(z, w)) != cmul(conj_bad(z), conj_bad(w)))
check("conj z * z = |z|^2 is a non-negative real",
      cmul(conj(z), z) == (z[0]*z[0] + z[1]*z[1], F(0)))
check("conj_bad z * z is NOT |z|^2 (a sign error would be caught)",
      cmul(conj_bad(z), z) != (z[0]*z[0] + z[1]*z[1], F(0)))
check("i * i = -1", cmul((F(0), F(1)), (F(0), F(1))) == cneg(CONE))
check("(1+i)(1-i) = 2", cmul((F(1), F(1)), (F(1), F(-1))) == (F(2), F(0)))

# ---- (2) the dagger laws and the ORIENTATION (the plan's named risk) ------
I2 = [0, 1]
H = mat(I2, I2, lambda i, j: CONE if i == 0 else (CONE if j == 0 else cneg(CONE)))
S = mat(I2, I2, lambda i, j: CONE if i != j else CZERO)
D = mat(I2, I2, lambda i, j: (F(1) if i == j == 0 else (F(2) if i == j == 1 else F(0)), F(0)))
HS, SH = mcomp(I2, H, S), mcomp(I2, S, H)
check("H and S do not commute (the orientation question is not vacuous)", HS != SH)
check("(H*S)dagger = Sdagger*Hdagger  [contravariant: the TRUE law]",
      dagger(HS) == mcomp(I2, dagger(S), dagger(H)))
check("(H*S)dagger != Hdagger*Sdagger [the FORWARD orientation is FALSE]",
      dagger(HS) != mcomp(I2, dagger(H), dagger(S)))
check("dagger(dagger A) = A", dagger(dagger(H)) == H)
check("dagger(I) = I", dagger(matId(I2)) == matId(I2))
check("(H*S)*D = H*(S*D)", mcomp(I2, mcomp(I2, H, S), D) == mcomp(I2, H, mcomp(I2, S, D)))
check("Id*H = H", mcomp(I2, matId(I2), H) == H)
check("H*Id = H", mcomp(I2, H, matId(I2)) == H)
check("id over the EMPTY enumeration is NOT H (id_left needs completeness)",
      mcomp([], mat([], I2, lambda i, j: CZERO), H) != H)

# ---- (3) the tensor and the trace -----------------------------------------
check("dagger(A kron B) = dagger A kron dagger B", dagger(kron(H, S)) == kron(dagger(H), dagger(S)))
KD = kron(D, D)
check("Tr(D kron D) = Tr D * Tr D = 9", trace(kronElems(I2, I2), KD) == cmul(trace(I2, D), trace(I2, D))
      and trace(kronElems(I2, I2), KD) == (F(9), F(0)))
check("Tr(D kron D) != 3", trace(kronElems(I2, I2), KD) != (F(3), F(0)))
check("Tr(A dagger) = conj (Tr A)", trace(I2, dagger(H)) == conj(trace(I2, H)))
KA = kron(kron(H, S), D)          # ((i,c),e)
KB = kron(H, kron(S, D))          # (i,(c,e))
check("kron associativity holds up to the index reassociation",
      all(KA[((i, c), e), ((i2, c2), e2)] == KB[(i, (c, e)), (i2, (c2, e2))]
          for i in I2 for i2 in I2 for c in I2 for c2 in I2 for e in I2 for e2 in I2))

# ---- (4) positivity: Tr(B^dag B) >= 0, and diag(-1,0) is not PSD ----------
def psd_trace(entries):
    B = mat(I2, I2, lambda i, j: entries[i][j])
    return trace(I2, mcomp(I2, dagger(B), B))
witnesses = [
    [[(F(1), F(0)), (F(0), F(0))], [(F(0), F(0)), (F(2), F(0))]],
    [[(F(1), F(2)), (F(3), F(-1))], [(F(0), F(5)), (F(-2), F(1))]],
    [[(F(0), F(0)), (F(0), F(0))], [(F(0), F(0)), (F(0), F(0))]],
    [[(F(-3), F(1)), (F(2), F(2))], [(F(1), F(-1)), (F(4), F(0))]],
]
check("Tr(B^dag B) is real and >= 0 for every witness (PSD has content)",
      all(psd_trace(W)[1] == 0 and psd_trace(W)[0] >= 0 for W in witnesses))
N = mat(I2, I2, lambda i, j: (F(-1) if i == j == 0 else F(0), F(0)))
check("Tr diag(-1,0) = -1 < 0, so a negative matrix is NOT PSD", trace(I2, N)[0] < 0)

print()
print("FALSIFY RESULT:", "ALL WRONG VARIANTS REFUTED" if not fails else f"{len(fails)} FAILURES: {fails}")
raise SystemExit(0 if not fails else 1)
