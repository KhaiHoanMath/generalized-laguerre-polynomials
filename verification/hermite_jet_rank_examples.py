#!/usr/bin/env python3
"""Exact finite checks of the concrete Hermite odd-jet matrix (standard library).

This is finite computational evidence, NOT a Lean proof of the universal
`HermiteOddJetSurjectivity` proposition. It is deliberately optional and
is not run by verification/check.sh. Run from any directory with Python 3:

    python verification/hermite_jet_rank_examples.py

The definitions checked are those in these repository-relative sources:
* [HermiteFormalTaylor.lean](../Laguerre/HermiteFormalTaylor.lean):
  `scaledHermiteValue`, `HermiteDiskBranch.formalSeries_isRoot`.
* [HermiteOddJetMatrix.lean](../Laguerre/HermiteOddJetMatrix.lean):
  `fullJetColumnPolynomial`, `fullOddJetIndex`, `fullOddJetRationalMatrix`.
* [HermiteJetDenominator.lean](../Laguerre/HermiteJetDenominator.lean):
  `hermiteJetDenominator n = (n!)^(4*n^2+2)`.

The exact recurrence is F_0=1, F_1=T and
F_(k+2)=(T+(k+1)*v)*F_(k+1)+(k+1)*(1-v*T)*F_k.
Let h_n(T)=F_n(T,0). In Q[T]/(h_n), solve F_n(f(v),v)=0 with f(0)=T.
The derivative inverse is computed over Q by extended Euclid. The formal
solution is unique and its coefficients are constructed using only sums,
products, and this fixed derivative inverse. At each coefficient order,
the complete polynomial equation is checked again.

For D=2*n^2 the entry in row (r,a), column (i,j), is
  [T^(2*a+1)] [v^(2*r+1-D+i+2*j)] f(v)^i,
with zero entry if i+2*j>D or the Taylor index is negative. These are
exactly the Lean matrix entries A/q: the common denominator q cancels.
The represented polynomials have degree<n; evaluation at all distinct
Hermite roots identifies them uniquely with the actual branch coefficients.

All arithmetic used for the matrix is exact modulo a checked prime p>n.
Every denominator of the rational derivative inverse is a p-unit, and
q is nonzero modulo p. Thus reduction commutes with the unique formal
recursion and the nonzero modular minor certifies a rational rank lower
bound. The upper bound is min(number of rows, admissible nonconstant
columns): i=0 columns have no odd cleared coefficient. For n=2,4,6 the
lower and upper bounds agree, certifying the stated exact rational ranks.
The complete pivot-column list and its determinant modulo p are printed.
"""
from fractions import Fraction
from hashlib import sha256
from math import factorial, isqrt
import json

PRIME = 1000003
DEGREES = (2, 4, 6)


def trim(a):
    a = list(a)
    while len(a) > 1 and not a[-1]:
        a.pop()
    return a


def poly_sub(a, b):
    return trim([(a[i] if i < len(a) else 0) -
                 (b[i] if i < len(b) else 0) for i in range(max(len(a), len(b)))])


def poly_mul(a, b):
    c = [Fraction(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            c[i+j] += x*y
    return trim(c)


def poly_divmod(a, b):
    a, b = trim(a), trim(b)
    assert any(b)
    q = [Fraction(0)] * max(1, len(a)-len(b)+1)
    while any(a) and len(a) >= len(b):
        k, c = len(a)-len(b), a[-1]/b[-1]
        q[k] += c
        for i in range(len(b)):
            a[i+k] -= c*b[i]
        a = trim(a)
    return trim(q), a


def derivative_inverse(h):
    """Return the exact rational inverse of h' modulo the monic h."""
    derivative = [Fraction(i)*h[i] for i in range(1, len(h))]
    r0, r1, t0, t1 = h, derivative, [Fraction(0)], [Fraction(1)]
    while any(r1):
        q, r2 = poly_divmod(r0, r1)
        r0, r1, t0, t1 = r1, r2, t1, poly_sub(t0, poly_mul(q, t1))
    assert len(r0) == 1 and r0[0], "Hermite polynomial must be squarefree"
    inverse = poly_divmod([x/r0[0] for x in t0], h)[1]
    assert poly_divmod(poly_mul(inverse, derivative), h)[1] == [Fraction(1)]
    return inverse + [Fraction(0)]*(len(h)-1-len(inverse))


def scaled_recurrence(n):
    """Integer bivariate polynomials, stored by (T degree, v degree)."""
    previous, current = {(0, 0): 1}, {(1, 0): 1}
    for k in range(n-1):
        result = {}
        for source, di, dj, scale in ((current, 1, 0, 1),
                                     (current, 0, 1, k+1),
                                     (previous, 0, 0, k+1),
                                     (previous, 1, 1, -(k+1))):
            for (i, j), c in source.items():
                key = (i+di, j+dj)
                result[key] = result.get(key, 0) + scale*c
        previous, current = current, {key: c for key, c in result.items() if c}
    return current


def rank_certificate(matrix, p):
    """Exact elimination: rank, pivot columns, original pivot-minor determinant."""
    a = [row[:] for row in matrix]
    rank, pivots, determinant = 0, [], 1
    for col in range(len(a[0])):
        pivot = next((r for r in range(rank, len(a)) if a[r][col]), None)
        if pivot is None:
            continue
        if pivot != rank:
            a[pivot], a[rank] = a[rank], a[pivot]
            determinant = -determinant
        lead = a[rank][col]
        determinant = determinant*lead % p
        inverse = pow(lead, -1, p)
        for r in range(rank+1, len(a)):
            multiplier = a[r][col]*inverse % p
            if multiplier:
                for j in range(col, len(a[0])):
                    a[r][j] = (a[r][j]-multiplier*a[rank][j]) % p
        pivots.append(col)
        rank += 1
        if rank == len(a):
            break
    return rank, pivots, determinant % p


def check_degree(n, p):
    assert n >= 2 and n % 2 == 0
    assert p > n and all(p % d for d in range(2, isqrt(p)+1)), "bad prime"
    equation = scaled_recurrence(n)
    h = [Fraction(equation.get((i, 0), 0)) for i in range(n+1)]
    assert h[-1] == 1
    inverse = derivative_inverse(h)
    assert all(c.denominator % p for c in inverse), "nonunit inverse denominator"
    denominator_mod_p = pow(factorial(n), 4*n*n+2, p)
    assert denominator_mod_p, "the Lean common denominator must be a p-unit"

    def cast(c):
        c = Fraction(c)
        assert c.denominator % p
        return c.numerator*pow(c.denominator, -1, p) % p

    zero, one = (0,)*n, (1,)+(0,)*(n-1)
    z = (0, 1)+(0,)*(n-2)
    hlow = tuple(map(cast, h[:-1]))

    def add(a, b):
        return tuple((x+y) % p for x, y in zip(a, b))

    def scale(a, c):
        return tuple(x*c % p for x in a)

    def mul(a, b):
        coefficients = [0]*(2*n-1)
        for i, x in enumerate(a):
            if x:
                for j, y in enumerate(b):
                    coefficients[i+j] += x*y
        for k in range(2*n-2, n-1, -1):
            c = coefficients[k] % p
            if c:
                for j in range(n):
                    coefficients[k-n+j] -= c*hlow[j]
        return tuple(c % p for c in coefficients[:n])

    inverse_mod = tuple(map(cast, inverse))
    assert mul(inverse_mod, tuple(cast((i+1)*h[i+1]) for i in range(n))) == one
    D, K, b = 2*n*n, 2*n*n+1, n//2
    z_powers = [one]
    for _ in range(n):
        z_powers.append(mul(z_powers[-1], z))
    powers = [[zero]*(K+1) for _ in range(n+1)]
    for i in range(n+1):
        powers[i][0] = z_powers[i]

    def residual(k):
        value = zero
        for (i, j), c in equation.items():
            if j <= k:
                value = add(value, scale(powers[i][k-j], c))
        return value

    assert residual(0) == zero
    for k in range(1, K+1):
        # Provisional kth power coefficients with [v^k]f set to zero.
        for i in range(2, n+1):
            value = zero
            for j in range(k):
                value = add(value, mul(powers[1][j], powers[i-1][k-j]))
            powers[i][k] = value
        coefficient = scale(mul(inverse_mod, residual(k)), -1)
        for i in range(1, n+1):
            powers[i][k] = add(powers[i][k], scale(mul(z_powers[i-1], coefficient), i))
        assert residual(k) == zero, ("formal equation", n, k)
    for i in range(n):
        for k in range(K+1):
            assert all(not c for a, c in enumerate(powers[i][k]) if (a-i-k) % 2)

    rows = [(r, a) for r in range(n*n+1) for a in range(b)]
    columns = [(i, j) for i in range(n) for j in range(D+1)]
    matrix = []
    for r, a in rows:
        row = []
        for i, j in columns:
            order = 2*r+1-(D-i-2*j)
            row.append(powers[i][order][2*a+1]
                       if i+2*j <= D and order >= 0 else 0)
        matrix.append(row)
    structural_columns = [k for k, (i, j) in enumerate(columns) if i and i+2*j <= D]
    assert all(not row[k] for row in matrix for k in range(len(columns))
               if k not in structural_columns)
    rank, pivots, determinant = rank_certificate(matrix, p)
    rational_upper_bound = min(len(rows), len(structural_columns))
    assert rank == rational_upper_bound, "modular rank does not certify the exact Q rank"
    if rank == len(rows):
        minor = [[row[k] for k in pivots] for row in matrix]
        minor_rank, _, minor_determinant = rank_certificate(minor, p)
        assert minor_rank == rank and minor_determinant == determinant != 0
    print(json.dumps({
        "n": n, "b": b, "D": D, "prime": p,
        "hermite_coefficients_ascending": [int(c) for c in h],
        "derivative_inverse_coefficients_ascending": [str(c) for c in inverse],
        "common_denominator_mod_prime": denominator_mod_p,
        "matrix_shape": [len(rows), len(columns)],
        "admissible_nonconstant_columns": len(structural_columns),
        "exact_rational_rank": rank, "full_row_rank": rank == len(rows),
        "pivot_columns_zero_based": pivots,
        "full_row_minor_determinant_mod_prime": determinant if rank == len(rows) else None,
        "matrix_mod_prime_sha256": sha256(json.dumps(matrix).encode()).hexdigest(),
        "checks": "prime, denominator units, exact derivative inverse, formal equation through D+1, parity, structural zero columns, and full-row minor"
    }, sort_keys=True))


if __name__ == "__main__":
    for degree in DEGREES:
        check_degree(degree, PRIME)
