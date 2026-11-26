# Prime-cycle Jordan proof: provenance and adaptation

This directory contains the two-module proof closure of the general
prime-cycle Jordan theorem by **Yawara Ishida**, from
[AxiomMath/CFSG](https://github.com/AxiomMath/CFSG), pinned at commit
`965a0775e82217494217503621b843e1b0e1e337`.

The original source paths are under
`CFSG/ThirdParty/OddOrder/Isaacs/PermutationGroups/`.

| Original file | Original Git blob SHA-1 |
| --- | --- |
| `CycleCommutators.lean` | `28b391d8476eb5a5515eac2a6b262f9a8126a9ab` |
| `PCycleJordan.lean` | `f172293d1d9a9176bf77c312336c7021fcf8ed1e` |
| Repository `LICENSE` | `d645695673349e3947e8e5ae42332d0ac3164cd7` |

The original copyright and author notices are preserved. The full
[Apache 2.0 license](LICENSE) is included. All original Git blob hashes
were verified, and the adapted source files were compared programmatically
with the following exact transformations:

1. Remove the `module` declaration.
2. Remove `public section`.
3. Replace `public import` by `import`.
4. Rename the internal import to `PrimeCycleJordan.CycleCommutators`.
5. Normalize trailing newlines in the source and license files.

No mathematical proof body, theorem hypothesis, conclusion, namespace,
or Mathlib API is changed. Upstream uses Lean `4.35.0-rc3` and Mathlib
`074063781836922cb02701cd12943c9f51731afa`; this adaptation compiles with
the Laguerre project's pinned Lean `4.33.1` and Mathlib revision.

The proof has only Mathlib dependencies beyond these two modules.
The full CFSG project and its classification results are not imported.
The central declaration is
`CFSG.FiveTransitive.OddOrder.Isaacs.Ch08.alternatingGroup_le_of_isPreprimitive_of_isCycle_mem`.
It proves that a primitive permutation subgroup containing a prime cycle
of length `p`, with at least three fixed points, contains the alternating
group. Its proof uses multiple transitivity, Sylow conjugation, cyclic
automorphisms, and a three-cycle commutator.

[CubicAlternating.lean](../Laguerre/CubicAlternating.lean) applies the
theorem to the actual Laguerre Galois action. Every declaration in both
vendored modules is included in the transitive axiom audit, with only
`propext`, `Classical.choice`, and `Quot.sound` permitted. The theorem
does not supply the broader primitive-group estimate still needed for
arbitrary parameters in Theorem 1.1.
