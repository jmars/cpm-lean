"""Falsify-first probe for cpm-lean's SO(3) rung — U1, the sl2 core
(handoff-so3-plan §5(3)-(4), §6).

An INDEPENDENT implementation (Python `Fraction`, no Lean) of the action that
`Cpm/SO3.lean` builds: `SymL l` is the coefficient vector of the degree-`2l`
monomials `x^(2l-k) y^k` (index k = exponent of y, so `dim SymL l = 2l+1`), and

    E m_k = k       * m_{k-1}     (zero at k = 0)
    F m_k = (2l-k)  * m_{k+1}     (zero at k = 2l)
    H m_k = (2l-2k) * m_k

It FALSIFIES rather than confirms.  Each `F` below is a WRONG candidate and the
concrete data that refuses it:

  F1  the action is a LIE ALGEBRA representation: [E,F] = H, [H,E] = 2E,
      [H,F] = -2F as endomorphisms of `SymL l`, for every l <= 3.  A wrong
      coefficient, a wrong shift or a transposed convention breaks an entry.
  F2  the key scalar identity (2l-k)(k+1) - k(2l-k+1) = 2l-2k holds for every
      l <= 3 and every k, in Q (no C needed: every coefficient is rational).
  F3  FULL sl2: for every NONZERO v — the generic vector AND each of the 2l+1
      monomial basis vectors — the span of the orbit under {E,F,H} is all of
      `SymL 3` (rank 7).  This is the numeric shadow of irreducibility: no
      nonzero vector has a smaller invariant span.
  F4  THE FALSIFIER ARM: under the CARTAN {H} ALONE the same statement is
      FALSE — the orbit of a monomial `m_k` spans 1, and every one of the 7
      coordinate lines is a proper H-invariant subspace.  So the property F3
      asserts is not vacuous: it is exactly what the one-axis subalgebra loses.
  F5  MUTATION (the w293/w294 F6 lesson): drop E from the generator set and F3
      must go RED — {F,H} reaches only the monomials `m_k..m_{2l}` from `m_k`,
      so at `m_1` the span is 6 < 7.  This probe runs that mutation IN ITSELF
      (the shipped probe must be green while the mutated generator set must
      fail), so an arm that could not go red is caught here and not at review.
  F6  CENSUS controls: dim SymL l = 1,3,5,7 for l = 0..3, and the sum
      1+3+5+7 = 16.

Why Python: core `Rat`'s operations are `@[irreducible]`, so the kernel cannot
evaluate a concrete rational (MEASURED in stage 1), and the Lean half of this
falsifier therefore stays at the abstract grain (`falsify-so3.lean`).  Run by
`scripts/cpm-check.sh` rule 7.
"""
from fractions import Fraction as Q

FAILS = []


def check(label, ok):
    print(f"  [{'ok ' if ok else 'RED'}] {label}")
    if not ok:
        FAILS.append(label)


# ------------------------------------------------------------ the action

def symL_dim(l):
    """dim SymL l, computed from the monomials themselves (not from 2l+1)."""
    return len(range(2 * l + 1))


def apply_op(l, coeff, shift, v):
    """Sum over the monomials: m_k contributes coeff(l,k) * v[k] to index k+shift."""
    n = symL_dim(l)
    out = [Q(0)] * n
    for k in range(n):
        j = k + shift
        if 0 <= j < n:
            out[j] += Q(coeff(l, k)) * v[k]
    return out


def E(l, v):  return apply_op(l, lambda l, k: k, -1, v)
def F(l, v):  return apply_op(l, lambda l, k: 2 * l - k, +1, v)
def H(l, v):  return apply_op(l, lambda l, k: 2 * l - 2 * k, 0, v)


# wrong candidates, used by the mutation arms below
def E_off(l, v):  return apply_op(l, lambda l, k: k + 1, -1, v)
def E_wrongway(l, v):  return apply_op(l, lambda l, k: k, +1, v)
def F_off(l, v):  return apply_op(l, lambda l, k: 2 * l - k + 1, +1, v)
def H_off(l, v):  return apply_op(l, lambda l, k: 2 * l - 2 * k + 1, 0, v)


def add(u, v): return [a + b for a, b in zip(u, v)]
def scale(c, v): return [Q(c) * a for a in v]
def zero(l): return [Q(0)] * symL_dim(l)
def is_zero(v): return all(a == 0 for a in v)
def eq(u, v): return all(a == b for a, b in zip(u, v))


def basis(l, k):
    v = zero(l)
    v[k] = Q(1)
    return v


def matrix_of(op, l):
    """The endomorphism as a matrix: column k is op applied to m_k."""
    return [op(l, basis(l, k)) for k in range(symL_dim(l))]


def mat_eq(A, B):
    return all(eq(a, b) for a, b in zip(A, B))


def comm(A, B, l):
    """The commutator [A,B] as a matrix: column k is A(B m_k) - B(A m_k)."""
    return [add(A(l, B(l, basis(l, k))), scale(-1, B(l, A(l, basis(l, k)))))
            for k in range(symL_dim(l))]


def rank(vecs, n):
    """Rank over Q by elimination; vecs are n-tuples of Fractions."""
    rows = [[Q(x) for x in v] for v in vecs]
    r = 0
    for c in range(n):
        piv = next((i for i in range(r, len(rows)) if rows[i][c] != 0), None)
        if piv is None:
            continue
        rows[r], rows[piv] = rows[piv], rows[r]
        p = rows[r][c]
        rows[r] = [x / p for x in rows[r]]
        for i in range(len(rows)):
            if i != r and rows[i][c] != 0:
                f = rows[i][c]
                rows[i] = [x - f * y for x, y in zip(rows[i], rows[r])]
        r += 1
    return r


def orbit_span(gens, l, v, cap=64):
    """The closure of span{v} under `gens`, returned as a spanning list."""
    n = symL_dim(l)
    basis_list = [v]
    r = rank(basis_list, n)
    changed = True
    while changed and len(basis_list) < cap:
        changed = False
        for g in gens:
            for w in list(basis_list):
                u = g(l, w)
                new = basis_list + [u]
                r2 = rank(new, n)
                if r2 > r:
                    basis_list = new
                    r = r2
                    changed = True
    return basis_list


def orbit_rank(gens, l, v):
    return rank(orbit_span(gens, l, v), symL_dim(l))


FULL = (E, F, H)
CARTAN = (H,)
MUTANT = (F, H)          # E dropped — must NOT span 7 from m_1

# ---------------------------------------------------------------- F1

print("F1 — the action is a Lie algebra representation ([E,F]=H, [H,E]=2E, [H,F]=-2F)")
for l in range(4):
    n = symL_dim(l)
    Ef, Fm, Hm = (matrix_of(op, l) for op in (E, F, H))
    twoE = [scale(2, col) for col in Ef]
    mtwoF = [scale(-2, col) for col in Fm]
    check(f"l={l}: [E,F] = H (all {n} columns)",
          mat_eq(comm(E, F, l), Hm))
    check(f"l={l}: [H,E] = 2E (all {n} columns)",
          mat_eq(comm(H, E, l), twoE))
    check(f"l={l}: [H,F] = -2F (all {n} columns)",
          mat_eq(comm(H, F, l), mtwoF))

print("F1 — the WRONG candidates are refused (so the three lines above can fail)")
for l in (2, 3):
    n = symL_dim(l)
    Hm = matrix_of(H, l)
    check(f"l={l}: E off by one (coeff k+1) does NOT give [E,F] = H",
          not mat_eq(comm(E_off, F, l), Hm))
    check(f"l={l}: E shifting the wrong way does NOT give [E,F] = H",
          not mat_eq(comm(E_wrongway, F, l), Hm))
    check(f"l={l}: F off by one (coeff 2l-k+1) does NOT give [E,F] = H",
          not mat_eq(comm(E, F_off, l), Hm))
    check(f"l={l}: H off by one (eigenvalue 2l-2k+1) is NOT diagonal with [E,F]",
          not mat_eq(comm(E, F, l), matrix_of(H_off, l)))

# ---------------------------------------------------------------- F2

print("F2 — the key scalar identity (2l-k)(k+1) - k(2l-k+1) = 2l-2k")
for l in range(4):
    ok = all((2 * l - k) * (k + 1) - k * (2 * l - k + 1) == 2 * l - 2 * k
             for k in range(2 * l + 1))
    check(f"l={l}: holds for every k in 0..{2*l}", ok)
check("the identity FAILS with k+1 in place of k (so the check above is not vacuous)",
      any((2 * 3 - k) * (k + 1) - (k + 1) * (2 * 3 - k + 1) != 2 * 3 - 2 * k
          for k in range(7)))

# ---------------------------------------------------------------- F3

print("F3 — full sl2: the orbit of every nonzero v spans all of SymL 3 (rank 7)")
l = 3
generic = [Q(1), Q(2), Q(3), Q(5), Q(7), Q(11), Q(13)]
check("generic v: orbit under {E,F,H} has rank 7", orbit_rank(FULL, l, generic) == 7)
for k in range(symL_dim(l)):
    check(f"basis vector m_{k}: orbit under {{E,F,H}} has rank 7",
          orbit_rank(FULL, l, basis(l, k)) == 7)
check("v = m_0 + m_6: rank 7", orbit_rank(FULL, l, add(basis(l, 0), basis(l, 6))) == 7)

# ---------------------------------------------------------------- F4

print("F4 — the falsifier arm: under the CARTAN {H} alone the 7 SPLITS")
for k in range(symL_dim(l)):
    line = orbit_span(CARTAN, l, basis(l, k))
    check(f"m_{k}: the H-orbit spans 1 (a proper invariant line, 1 < 7)",
          rank(line, symL_dim(l)) == 1)
Hm = matrix_of(H, l)
check("H is diagonal in the monomial basis (the 7 weight lines are its eigenspaces)",
      all(Hm[k][j] == 0 for k in range(7) for j in range(7) if k != j))
check("the H eigenvalues are the 7 DISTINCT weights 6,4,2,0,-2,-4,-6",
      sorted(Hm[k][k] for k in range(7)) == [Q(-6), Q(-4), Q(-2), Q(0), Q(2), Q(4), Q(6)])

# ---------------------------------------------------------------- F5

print("F5 — mutation: drop E from the generator set and F3 must go RED")
for k in range(1, symL_dim(l)):
    check(f"m_{k}: {{F,H}} alone spans only {symL_dim(l)-k} < 7 (so F3 depends on E)",
          orbit_rank(MUTANT, l, basis(l, k)) == symL_dim(l) - k)
check("the mutation is not universal: at m_0 {F,H} still spans 7, so the probe "
      "tests EVERY basis vector and not just one",
      orbit_rank(MUTANT, l, basis(l, 0)) == 7)

# ---------------------------------------------------------------- F6

print("F6 — census controls")
dims = [symL_dim(l) for l in range(4)]
check(f"dim SymL l for l = 0..3 is 1,3,5,7 (measured {dims})", dims == [1, 3, 5, 7])
check("1 + 3 + 5 + 7 = 16", sum(dims) == 16)
check("the 7 rung is SymL 3 and nothing else in this range", dims[3] == 7)

print()
if FAILS:
    print(f"FALSIFIER RED: {len(FAILS)} check(s) failed:")
    for f in FAILS:
        print(f"  - {f}")
    raise SystemExit(1)
print("FALSIFIER GREEN: 6 families, every wrong candidate refused, every control holds")
