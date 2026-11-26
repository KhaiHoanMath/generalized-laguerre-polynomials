#!/usr/bin/env python3
"""Reconstruct the two Appell resultant checks in Appendix B with Python 3.9+.

Run `python3 verification/appell_certificate.py` from the repository root.
Only Python's standard library is required. A disagreement with any entry
of the manuscript's table or any failure of the certificate raises an error.
"""

from itertools import combinations
from math import perm, prod


P = 479
EXPECTED = [
    (12, 442, 466), (54, 442, 222), (72, 222, 452), (120, 391, 238),
    (126, 78, 27), (180, 181, 347), (192, 382, 320), (252, 313, 457),
    (293, 313, 60), (353, 382, 112), (365, 181, 74), (419, 78, 151),
    (425, 391, 262), (473, 222, 53),
]


def residual(n, c, m):
    """Descending coefficients of R_{m,c}(n,X) over the integers."""
    coefficients = [1]
    for _ in range(m):
        next_coefficients = [0] * (len(coefficients) + 2)
        for k, a in enumerate(coefficients):
            next_coefficients[k] += a
            next_coefficients[k + 1] -= (1 + c) * a
            next_coefficients[k + 2] += c * a
        coefficients = next_coefficients
    return [perm(n, k) * a for k, a in enumerate(coefficients)]


def evaluate(coefficients, x):
    result = 0
    for a in coefficients:
        result = (x * result + a) % P
    return result


def companion(coefficients):
    """Matrix of multiplication by X in the ascending monomial basis."""
    if coefficients[0] != 1:
        raise ValueError("a monic polynomial is required")
    n = len(coefficients) - 1
    matrix = [[0] * n for _ in range(n)]
    for j in range(n - 1):
        matrix[j + 1][j] = 1
    for i, a in enumerate(reversed(coefficients[1:])):
        matrix[i][-1] = -a % P
    return matrix


def exterior_action(matrix, k):
    """Matrix of the additive action on the kth exterior power."""
    n = len(matrix)
    indices = list(combinations(range(n), k))
    index_of = {index: row for row, index in enumerate(indices)}
    result = [[0] * len(indices) for _ in indices]
    for column, source in enumerate(indices):
        for position, old in enumerate(source):
            for new in range(n):
                entry = matrix[new][old]
                if not entry or new in source[:position] + source[position + 1:]:
                    continue
                target = source[:position] + (new,) + source[position + 1:]
                inversions = sum(a > b for a, b in combinations(target, 2))
                row = index_of[tuple(sorted(target))]
                result[row][column] += (-1) ** inversions * entry
    return result


def determinant(matrix):
    """Gaussian elimination over F_479."""
    rows = [[a % P for a in row] for row in matrix]
    result = 1
    for j in range(len(rows)):
        pivot = next((i for i in range(j, len(rows)) if rows[i][j]), None)
        if pivot is None:
            return 0
        if j != pivot:
            rows[j], rows[pivot] = rows[pivot], rows[j]
            result = -result
        leading = rows[j][j]
        result = result * leading % P
        inverse = pow(leading, -1, P)
        for i in range(j + 1, len(rows)):
            multiplier = rows[i][j] * inverse % P
            if multiplier:
                for k in range(j + 1, len(rows)):
                    rows[i][k] = (rows[i][k] - multiplier * rows[j][k]) % P
                rows[i][j] = 0
    return result


def char_value(matrix, x):
    return determinant([[(x if i == j else 0) - a for j, a in enumerate(row)]
                        for i, row in enumerate(matrix)])


def main():
    quartic, sextic = (residual(11, 2, m) for m in (2, 3))
    roots = [x for x in range(P) if evaluate(quartic, x) == 0]
    if roots != [72, 180, 353, 419]:
        raise ValueError(f"unexpected quartic roots: {roots}")
    sums = sorted(sum(subset) % P for k in range(1, 4)
                  for subset in combinations(roots, k))
    matrix = companion(sextic)
    powers = [exterior_action(matrix, k) for k in range(1, 6)]

    def v3(x):
        return prod(char_value(a, x) for a in powers) % P

    rows = [(z, v3(3 * z * pow(2, -1, P) % P), v3(2 * z % P)) for z in sums]
    if rows != EXPECTED:
        raise ValueError(f"disagreement with Appendix B: {rows}")
    if any(a == 0 or b == 0 for _, a, b in rows):
        raise ValueError("a common root was found")
    if any(pow(a, d, P) == 0 for a, d in [(6, 14), (9, 62), (3, 14), (6, 62)]):
        raise ValueError("a leading coefficient vanishes")
    print(" z   V3(3z/2)   V3(2z)")
    for z, a, b in rows:
        print(f"{z:3} {a:10} {b:8}")
    print("Both resultants are nonzero modulo 479.")


if __name__ == "__main__":
    main()
