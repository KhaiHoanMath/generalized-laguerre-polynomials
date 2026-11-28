# Provenance of the elementary socle product-action reduction

The modules `Laguerre/PrimitiveSocleCoordinates.lean` and `Laguerre/PrimitiveSocleProduct.lean` adapt proved elementary arguments from two pinned source repositories:

| Source | Pinned revision | Adapted material |
| --- | --- | --- |
| [AxiomMath/CFSG](https://github.com/AxiomMath/CFSG) | [`965a0775e82217494217503621b843e1b0e1e337`](https://github.com/AxiomMath/CFSG/commit/965a0775e82217494217503621b843e1b0e1e337) | [`CFSG/Holt/General/AltRecPrimitiveONanScott.lean`](https://github.com/AxiomMath/CFSG/blob/965a0775e82217494217503621b843e1b0e1e337/CFSG/Holt/General/AltRecPrimitiveONanScott.lean): simple-factor coordinates, conjugation, and uniqueness of factors. |
| [mahdi-jfri/MarotiOrdersOfPrimitiveGroups](https://github.com/mahdi-jfri/MarotiOrdersOfPrimitiveGroups) | [`631aba5d4bdd9bbbbdc6659fd404f0263ab64c76`](https://github.com/mahdi-jfri/MarotiOrdersOfPrimitiveGroups/commit/631aba5d4bdd9bbbbdc6659fd404f0263ab64c76) | [`Maroti/Reduction/Socle.lean`](https://github.com/mahdi-jfri/MarotiOrdersOfPrimitiveGroups/blob/631aba5d4bdd9bbbbdc6659fd404f0263ab64c76/Maroti/Reduction/Socle.lean): action on factor indices and the full/proper projection dichotomy. [`Maroti/Reduction/ProductType.lean`](https://github.com/mahdi-jfri/MarotiOrdersOfPrimitiveGroups/blob/631aba5d4bdd9bbbbdc6659fd404f0263ab64c76/Maroti/Reduction/ProductType.lean): product stabilizer and quotient-coordinate action. |

Both sources are licensed under Apache License 2.0. Their licenses are retained in [AxiomMath_CFSG_LICENSE](AxiomMath_CFSG_LICENSE) and [MarotiOrdersOfPrimitiveGroups_LICENSE](MarotiOrdersOfPrimitiveGroups_LICENSE).

## Adaptations

The elementary proof bodies are retained, with namespace `Laguerre.Primitive.SocleFactors`. The source helper record is instantiated from this project's existing checked `SimpleSocleData`. The product-action argument is generalized from subgroups of a permutation group to arbitrary faithful group actions. Its quotient coordinates are then converted into this project's explicit `CartesianActionModel`, including both the coordinate permutations and the letter bijections.

All external project imports have been replaced by this repository's elementary group modules and pinned Mathlib. In particular, the upstream order bounds, sporadic-group results, automorphism bounds, and finite-simple-group classification are not imported. `PrimitiveAlmostSimple.lean` combines these elementary constructions with the project's regular, diagonal, and Cartesian exclusions to force a rank-one nonabelian simple socle.

## Mathematical scope

This reuse proves the structural reduction to almost-simple primitive actions. The additional module `PrimitiveSocleInnerWitness.lean` uses this project's proved commutator support bound to place a prime-order witness inside the simple socle itself. `PrimitiveClassificationAlmostSimple.lean` records the resulting restricted classification input and proves that it suffices for the actual Laguerre alternating-containment conclusion.

All five group modules are checked with Lean 4.33.1 and this repository's pinned Mathlib revision. The principal endpoint audits use only `propext`, `Classical.choice`, and `Quot.sound`.

The fixed-point-ratio classification for the remaining almost-simple actions is still an explicit hypothesis. These modules do not close the universal Burness–Guralnick input or the unrestricted parameter conclusion of Theorem 1.1.
