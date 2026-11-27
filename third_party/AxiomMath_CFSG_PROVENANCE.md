# Provenance of the minimal-normal decomposition

`Laguerre/PrimitiveSimpleFactors.lean` adapts the elementary minimal-normal-subgroup decomposition from **AxiomMath/CFSG**, pinned to commit [`965a0775e82217494217503621b843e1b0e1e337`](https://github.com/AxiomMath/CFSG/commit/965a0775e82217494217503621b843e1b0e1e337).

- Original source: [`CFSG/GroupTheory/LocalCores/MinimalNormal.lean`](https://github.com/AxiomMath/CFSG/blob/965a0775e82217494217503621b843e1b0e1e337/CFSG/GroupTheory/LocalCores/MinimalNormal.lean).
- License: Apache License 2.0. The upstream root license is retained in [`AxiomMath_CFSG_LICENSE`](AxiomMath_CFSG_LICENSE).
- Local namespace: `Laguerre.Primitive.SimpleFactorsProof`.
- Principal adapted declaration: `minimal_normal_simple_factors`.

## Adaptations

The proof of the decomposition is retained. Its CFSG-project imports were replaced by the specific Mathlib modules needed by this argument. The inverse-conjugation definition `conjugate` and the elementary inverse-map lemma `map_map_symm` were included locally, so the file requires no CFSG library installation. The namespace and section wrappers were adjusted to this repository, and the source header records the pinned origin and these changes.

The adapted module is checked with this repository's Lean 4.33.1 toolchain and pinned Mathlib revision. It proves that a nontrivial minimal normal subgroup of a finite group is a direct product of conjugate simple subgroups, with explicit compatibility of the isomorphism with each single coordinate.

## Scope of the reuse

This is an elementary structural theorem. Its proof does **not** invoke the classification of finite simple groups, the Burness–Guralnick theorem, or any added axiom. The additional modules `PrimitiveSocleStructure.lean` and `PrimitiveSocleRootAction.lean` combine it with this project's proved centralizer and support bounds to obtain a unique perfect socle, nonabelian simple factors, and proper stabilizer projections for the remaining primitive Laguerre actions.

No claim is made that the universal Burness–Guralnick classification has been imported or completed. Its restricted remaining input is explicitly stated in `PrimitiveClassificationNondiagonal.lean`.
