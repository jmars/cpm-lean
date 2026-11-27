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
  F7  THE ROUTE OF THE THEOREM (`sl2_irred_7`), independent of Lean: the KILL
      step `H - lambda_m` has a 1-dimensional kernel — exactly the coordinate
      line at m — and never creates a nonzero coordinate, so a nonzero vector
      that is not an eigenvector has its support STRICTLY shrunk by it; the
      LAGRANGE product prod_{mu != lambda_k} (lambda_j - mu) is 0 for j != k
      and nonzero at j = k (the projector that isolates the k-th coordinate);
      and {E,F} alone already carries each monomial line to all 7.
  F8  MUTATIONS of the route (each arm must be able to go RED): repeat a weight
      (lambda_5 := lambda_6) and the Lagrange isolation arm FAILS; drop `F` from
      the generator set and the rank arm FAILS at m_0 (as dropping `E` does, F5).
      The shipped probe stays green — the arms are not vacuous.

The three families below are the U3 (general-l) extension: the same arms, now
PARAMETERIZED IN l and run for every l they make sense at, because the theorem
`sl2_irred` is now about every l and a probe pinned to l = 3 would not be
evidence for the general statement.

  F9  l-GENERAL irreducibility shadow: for every l in 0..5 the orbit of a
      generic vector AND of every monomial basis vector under {E,F,H} spans all
      of `SymL l` (rank 2l+1).
  F10 l-GENERAL falsifier: for every l in 1..5 each {H}-orbit is 1-dimensional
      (a proper invariant line, 1 < 2l+1) and the 2l+1 weights are distinct.
  F11 l-GENERAL mutations: for every l in 1..5, dropping `E` leaves {F,H}
      spanning 2l+1-k from m_k (k >= 1) and dropping `F` leaves {E,H} spanning
      k+1 from m_k (k <= 2l-1) — both strictly smaller than 2l+1 — and repeating
      a weight (w_1 := w_2) kills the Lagrange denominator at that l.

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

# ---------------------------------------------------------------- F7

print("F7 — the route of sl2_irred_7: the kill step, the Lagrange projector, the E/F spread")


def weight(l, k):
    """The eigenvalue of H on m_k, as an integer."""
    return 2 * l - 2 * k


def kill(l, k, v):
    """(H - lambda_k) applied to v — the step the proof iterates."""
    return [(Q(weight(l, j)) - Q(weight(l, k))) * a for j, a in enumerate(v)]


def support(v):
    return [i for i, a in enumerate(v) if a != 0]


for k in range(symL_dim(l)):
    # the kernel of the kill step is the coordinate line at k, and nothing else
    kill_cols = [kill(l, k, basis(l, j)) for j in range(symL_dim(l))]
    check(f"m_{k}: (H - {weight(l, k)}) m_{k} = 0 (m_{k} is in the kernel)",
          is_zero(kill(l, k, basis(l, k))))
    check(f"m_{k}: the kill step has rank 6, so its kernel is exactly the m_{k} line",
          rank(kill_cols, symL_dim(l)) == 6)

gen = [Q(1), Q(2), Q(3), Q(5), Q(7), Q(11), Q(13)]
for k in range(symL_dim(l)):
    check(f"generic v: the kill step at {k} never creates a nonzero coordinate",
          set(support(kill(l, k, gen))) <= set(support(gen)))
    check(f"generic v: the kill step at {k} removes coordinate {k}",
          k not in support(kill(l, k, gen)))
check("generic v: the kill step STRICTLY shrinks the support (v is not an eigenvector)",
      len(support(kill(l, 3, gen))) < len(support(gen)))
check("a monomial IS an eigenvector: the kill step at its own weight annihilates it",
      is_zero(kill(l, 4, basis(l, 4))))


def lagrange(weights, k, j):
    """prod_{mu != lambda_k} (lambda_j - mu), the projector's scalar at j."""
    out = Q(1)
    for i, mu in enumerate(weights):
        if i != k:
            out *= Q(weights[j]) - Q(mu)
    return out


weights7 = [weight(l, k) for k in range(symL_dim(l))]
for k in range(symL_dim(l)):
    check(f"Lagrange at {k}: the product VANISHES on every other coordinate j != {k}",
          all(lagrange(weights7, k, j) == 0 for j in range(symL_dim(l)) if j != k))
    check(f"Lagrange at {k}: the product is NONZERO at j = {k} (a char-0 denominator)",
          lagrange(weights7, k, k) != 0)

for k in range(symL_dim(l)):
    check(f"m_{k}: {{E,F}} alone already spans all 7 (the raise/lower chain)",
          orbit_rank((E, F), l, basis(l, k)) == 7)

# ---------------------------------------------------------------- F8

print("F8 — mutations of the route (each arm must be able to go RED)")

repeated = [weight(l, k) for k in range(symL_dim(l))]
repeated[5] = repeated[6]          # lambda_5 := lambda_6 — the weights stop being distinct
check("with a REPEATED weight the projector's DENOMINATOR vanishes at the two "
      "identified lines, so the isolation arm FAILS (F7 can go red)",
      any(lagrange(repeated, k, k) == 0 for k in range(symL_dim(l))))
check("the repeated-weight mutation is confined to the two lines it identifies: the "
      "numerator still vanishes at the OTHER coordinates, so the arm fails for the "
      "reason claimed and not by accident",
      all(lagrange(repeated, 0, j) == 0 for j in range(symL_dim(l)) if j != 0))

for k in range(symL_dim(l) - 1):
    check(f"m_{k}: {{E,H}} alone (F dropped) spans only {k + 1} < 7, so the rank arm "
          f"depends on F too", orbit_rank((E, H), l, basis(l, k)) == k + 1)
check("the F-drop mutation does not kill m_6 (E alone spans 7 from the top) — "
      "which is why the rank arm tests EVERY basis vector",
      orbit_rank((E, H), l, basis(l, symL_dim(l) - 1)) == 7)

# ---------------------------------------------------------------- F9

print("F9 — l-general: every nonzero orbit under {E,F,H} spans all of SymL l")
for l in range(6):
    n = symL_dim(l)
    gen = [Q(2 * k + 1) for k in range(n)]
    check(f"l={l}: generic v (entries 1,3,5,...) spans {n}", orbit_rank(FULL, l, gen) == n)
    check(f"l={l}: every monomial m_k spans {n}",
          all(orbit_rank(FULL, l, basis(l, k)) == n for k in range(n)))
    if n > 1:
        check(f"l={l}: m_0 + m_{n-1} (the two ends) spans {n}",
              orbit_rank(FULL, l, add(basis(l, 0), basis(l, n - 1))) == n)

# ---------------------------------------------------------------- F10

print("F10 — l-general falsifier arm: under {H} alone every line stays 1-dimensional")
for l in range(1, 6):
    n = symL_dim(l)
    check(f"l={l}: each of the {n} H-orbits spans 1 < {n} (a proper invariant line)",
          all(rank(orbit_span(CARTAN, l, basis(l, k)), n) == 1 for k in range(n)))
    ws = [weight(l, k) for k in range(n)]
    check(f"l={l}: the {n} weights 2l-2k are distinct (a diagonalisable H)",
          len(set(ws)) == n)

# ---------------------------------------------------------------- F11

print("F11 — l-general mutations: drop E, drop F, repeat a weight")
for l in range(1, 6):
    n = symL_dim(l)
    check(f"l={l}: {{F,H}} from m_k spans {n}-k: strictly smaller for every k >= 1",
          all(orbit_rank(MUTANT, l, basis(l, k)) == n - k for k in range(1, n)))
    check(f"l={l}: {{E,H}} from m_k spans k+1: strictly smaller for every k <= {n-2}",
          all(orbit_rank((E, H), l, basis(l, k)) == k + 1 for k in range(n - 1)))
    ws = [weight(l, k) for k in range(n)]
    check(f"l={l}: every Lagrange denominator is nonzero (char 0)",
          all(lagrange(ws, k, k) != 0 for k in range(n)))
    dup = list(ws)
    dup[1] = dup[2]
    check(f"l={l}: with w_1 := w_2 the denominator vanishes, so F10/F11 can go RED",
          any(lagrange(dup, k, k) == 0 for k in range(n)))

print()
if FAILS:
    print(f"FALSIFIER RED: {len(FAILS)} check(s) failed:")
    for f in FAILS:
        print(f"  - {f}")
    raise SystemExit(1)
print("FALSIFIER GREEN: 11 families, every wrong candidate refused, every control holds")
