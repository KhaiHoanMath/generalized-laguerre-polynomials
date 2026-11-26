# Uniform irreducibility and Galois groups of generalized Laguerre polynomials

A Lean 4 companion to Khai-Hoan Nguyen-Dang’s paper on the monic polynomials
`H n s = ∑ k ≤ n, binom(n,k) (s)_k X^(n-k)`, where `(s)_k` denotes the rising factorial.

The verified development includes Schur’s discriminant in every degree, the strict centered partial-trace bound, the signed Padé Wronskian, the prime-square obstruction, and irreducibility in degrees three and four for every positive integer parameter. The uniform theorem in arbitrary degree still has outstanding proof obligations. In particular, the assumptions in `Laguerre.Uniformity` must be read as hypotheses.

## Verification

The Lean version and mathlib revision are pinned. With Lean installed through elan and Python 3 available, run the following from the repository root.

```sh
bash verification/check.sh --fetch-cache
```

The script builds the Lean library, audits the transitive axioms of the imported project declarations, and verifies the 28 residues of Appendix B with exact modular arithmetic. The Lean audit permits propositional extensionality, classical choice, and quotient soundness.

## Manuscript

The original preprint is available on [Hexagon](https://hexagonmath.org/pdf/2611.00087v1).
