# Provenance of the elementary double-transitive support bound

The proof in `Laguerre/PrimitiveDoubleTransitive.lean` follows the commutator-counting argument in Bernd Schomburg, *Bochert's results on the minimal degree of multiply transitive permutation groups*, Theorem 3.1 (2022), [arXiv:2209.12049](https://arxiv.org/abs/2209.12049). This repository proves the convenient coarse consequence `degree ≤ 6 * minimumSupport` when the minimum support is at least four. The full counting inequality is also exported. The argument does not invoke the classification of finite simple groups.

Two preliminary modules adapt elementary proofs from [AxiomMath/CFSG](https://github.com/AxiomMath/CFSG), pinned to commit [`965a0775e82217494217503621b843e1b0e1e337`](https://github.com/AxiomMath/CFSG/commit/965a0775e82217494217503621b843e1b0e1e337). The upstream Apache License 2.0 is retained in [AxiomMath_CFSG_LICENSE](AxiomMath_CFSG_LICENSE).

| Local module | Pinned upstream source | Adaptation |
| --- | --- | --- |
| `PrimitiveCommutatorIntersection.lean` | `CFSG/Permutation/FiveTransitive/CommutatorSupportIntersection.lean` | Retains the disagreement-set argument and derives the cardinal inequality bounding commutator support by three times the support intersection. Imports and namespace were localized. |
| `PrimitiveConjugateCounting.lean` | `CFSG/Permutation/FiveTransitive/SupportEightInvolutionClosure.lean`; `CFSG/Permutation/FiveTransitive/ConjugateCounting.lean` | Retains the stabilizer-fiber equivalence and uniform orbit counts. Adds the explicit moved/fixed counts for conjugation by a point stabilizer in a doubly transitive action. |

`PrimitiveDoubleTransitive.lean` combines those counts with a minimum-support argument and Mathlib's proved swap and three-cycle Jordan theorems. `PrimitiveDoubleTransitiveLaguerre.lean` applies the result to the actual complex-root action, using this project's unconditional small-support and cubic-range theorems. No theorem in these four modules assumes a classification estimate or adds an axiom.
